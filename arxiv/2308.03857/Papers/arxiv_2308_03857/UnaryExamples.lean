module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran R. Bhutani, Ravi Kalpathy, Hosam
   Mahmoud, "Degrees in random $m$-ary hooking networks", arXiv:2308.03857 (v1),
   https://arxiv.org/abs/2308.03857v1, DOI: https://doi.org/10.32408/compositionality-5-6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.PolyaUrn.Lyapunov
public import Papers.arxiv_2308_03857.LimitLaws
public import Papers.arxiv_2308_03857.Seeds
import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Unary $m$-ary Hooking Network Examples and Degeneracy Errata

Formalization of Sections 5.1--5.3 of Bhutani, Kalpathy, and Mahmoud (`arXiv:2308.03857v1`, lines
1440--1835), including `\label{Subsec:unarydegen}` and Remark 5.1, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & formalization notes

Source file: `main.tex` (`arXiv:2308.03857v1`):
* Section 5.1 (lines 1451--1453): `unary_degenerate_hook_conservation`,
  `unary_degenerate_hook_ae_eventually_inactive`.
* Section 5.2 (`\label{Fig:admit}`, lines 1454--1561) & `\label{Eq:Smythe}` (line 808):
  `loopedK4Seed_unary_covs`, `loopedK4Seed_unary_pathwise_relations`,
  `loopedK4Seed_unary_plain_slln_and_clt`, and disproofs of uncentered CLTs at line 1548
  (`loopedK4Seed_unary_clt_uncentered_disproof`) and line 808 (`eq_smythe_uncentered_disproof`).
* Section 5.3 (`\label{Subsec:unarydegen}`,
  `\label{Eq:Yn1}`--`\label{Eq:Yn3}`, Remark 5.1, lines 1562--1826): `pawSeed_unary_covs`,
  `pawSeed_unary_pathwise_relations`, `pawSeed_unary_6d_and_draw_slln_clt`,
  `pawSeed_unary_plain_slln_and_clt`, and disproofs of the uncentered CLT at line 1805
  (`pawSeed_unary_clt_uncentered_disproof`), printed `6 × 6` at line 1776
  (`pawSeed_printed_6x6_not_posSemidef`), printed `4 × 4` at line 1814
  (`pawSeed_printed_4x4_not_posSemidef`), and Remark 5.1 at line 1820
  (`pawSeed_remark51_disproof`).
-/

public section

namespace Papers.arxiv_2308_03857

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### 1. Section 5.1: Degenerate Unary Hook Conservation and Eventual Fusion -/

section UnaryDegenerateHook

private lemma unary_degenerate_hook_active_add_draw {V E : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (hdeg : S.mult S.hookIdx = 1) :
    ∀ {n : ℕ} (h : NetworkHistory S 1 n),
      h.hookingState.activeCount 0 S.hookIdx + h.hookingState.drawCount 0 S.hookIdx = 1 := by
  intro n; induction n with
  | zero =>
    intro h; rw [h.eq_init, NetworkHistory.hookingState_init S (by decide : 0 < 1)]; simp [hdeg]
  | succ n ih =>
    intro h; have hp := ih h.prev
    have hc := NetworkHistory.activeCount_pos_of_recCount_lt h.prev h.chosenLatch
      h.chosenLatch_recCount_lt
    have hs0 : (⟨h.prev.recCount h.chosenLatch, h.chosenLatch_recCount_lt⟩ : Fin 1) = 0 :=
      Subsingleton.elim _ _
    rw [hs0] at hc
    have hst : h.hookingState = hookingStep S.mult S.hookIdx h.prev.hookingState
        (0, origClass S h.chosenLatch) := by
      conv_lhs => rw [← h.step_prev_chosenLatch]
      rw [NetworkHistory.hookingState_step (by decide : 0 < 1), hs0]
    rw [hst]
    simp only [hookingStep_activeCount, hookingStep_drawCount, Fin.val_zero, ↓reduceIte, hdeg,
      tsub_self]
    by_cases hj : origClass S h.chosenLatch = S.hookIdx
    · rw [hj] at hc ⊢; simp only [Nat.zero_ne_add_one, false_and, ↓reduceIte, true_and]; omega
    · have h2 : S.hookIdx ≠ origClass S h.chosenLatch := Ne.symm hj
      simp only [Nat.zero_ne_add_one, false_and, ↓reduceIte, h2, add_zero]; exact hp

/-- Pathwise conservation of the unique initial hook vertex in any degenerate unary network
(`m = 1`, `S.mult S.hookIdx = 1`, Section 5.1, lines 1451--1453). -/
theorem unary_degenerate_hook_conservation {V E : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (hdeg : S.mult S.hookIdx = 1) {n : ℕ}
    (h : NetworkHistory S 1 n) :
    h.hookingState.activeCount 0 S.hookIdx + h.hookingState.inactiveCount S.hookIdx = 1 ∧
      h.hookingState.inactiveCount S.hookIdx = h.hookingState.drawCount 0 S.hookIdx ∧
      h.hookingState.activeCount 0 S.hookIdx ≤ 1 ∧
      h.hookingState.inactiveCount S.hookIdx ≤ 1 ∧
      S.admissibleDegree S.hookIdx 1 = 2 * S.hookDegree := by
  have hsum := unary_degenerate_hook_active_add_draw S hdeg h
  have hin := h.inactiveCount_eq_drawCount (by decide : 0 < 1) S.hookIdx
  rw [show (⟨1 - 1, Nat.sub_lt (by decide : 0 < 1) zero_lt_one⟩ : Fin 1) = 0 from by
    decide] at hin
  refine ⟨by omega, hin, by omega, by omega, ?_⟩
  rw [S.admissibleDegree_apply, S.hookDegree_def]; ring

/-- Almost-sure eventual fusion in any degenerate unary network (`m = 1`, `3 ≤ S.tau0`,
`S.mult S.hookIdx = 1`, Section 5.1, lines 1451--1453). -/
theorem unary_degenerate_hook_ae_eventually_inactive {V E : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau3 : 3 ≤ S.tau0) (hdeg : S.mult S.hookIdx = 1) :
    ∀ᵐ ω ∂hookingNetworkMeasure S (by omega) (by decide : 0 < 1),
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (ω n).hookingState.activeCount 0 S.hookIdx = 0 ∧
          (ω n).hookingState.inactiveCount S.hookIdx = 1 := by
  have htau2 : 2 ≤ S.tau0 := by omega
  let P := hookingNetworkMeasure S htau2 (by decide : 0 < 1)
  let E : ℕ → Set (NetworkSampleSpace S 1) :=
    fun n ↦ {ω | (ω n).hookingState.drawCount 0 S.hookIdx = 0}
  have hEm : ∀ n, MeasurableSet[Filtration.piLE n] (E n) := fun n ↦
    (measurable_piLE_of_le (S := S) (m := 1) le_rfl
      (fun h : NetworkHistory S 1 n ↦ h.hookingState.drawCount 0 S.hookIdx))
      (MeasurableSet.singleton 0)
  have hEtop : ∀ n, MeasurableSet (E n) := fun n ↦ (Filtration.piLE.le n) _ (hEm n)
  let T : ℕ → ℝ := fun n ↦ balanceFactor (R := ℝ) S.mult 1 * (n : ℝ) + (S.tau0 : ℝ)
  have hbal : balanceFactor (R := ℝ) S.mult 1 = (S.tau0 : ℝ) - 2 := balanceFactor_unary S
  have h3 : (3 : ℝ) ≤ (S.tau0 : ℝ) := Nat.cast_le.mpr htau3
  have hT1 : ∀ n, 1 ≤ T n := fun n ↦ by dsimp [T]; rw [hbal]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hrec : ∀ n, P.real (E (n + 1)) = (1 - 1 / T n) * P.real (E n) := fun n ↦ by
    let f : NetworkSampleSpace S 1 → ℝ :=
      fun ω ↦ if (ω (n + 1)).chosenColor = (0, S.hookIdx) then 1 else 0
    have hf : Integrable f P := Integrable.of_bound
      (((Measurable.of_discrete (f := fun h' : NetworkHistory S 1 (n + 1) ↦
        if h'.chosenColor = (0, S.hookIdx) then (1 : ℝ) else 0)).comp
        (measurable_pi_apply (n + 1))).aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun ω ↦ by dsimp [f]; split_ifs <;> norm_num)
    have hcond : P[f | Filtration.piLE n] =ᵐ[P] fun ω ↦
        (ω n).hookingState.virtualVec (0, S.hookIdx) / T n := by
      filter_upwards [condExp_chosenColor_indicator S htau2 (by decide : 0 < 1) n
        (0, S.hookIdx)] with ω hω
      have hsum := (ω n).sum_virtualVec_eq (by decide : 0 < 1)
      rw [Nat.cast_one, one_mul] at hsum; dsimp only [f, T]; rwa [hsum] at hω
    have hset : ∫ ω in E n, f ω ∂P = (1 / T n) * P.real (E n) := by
      rw [← setIntegral_condExp (Filtration.piLE.le n) hf (hEm n)]
      have hc : ∫ ω in E n, P[f | Filtration.piLE n] ω ∂P = ∫ ω in E n, (1 / T n) ∂P := by
        refine setIntegral_congr_ae (hEtop n) ?_
        filter_upwards [hcond] with ω hω (hmem : (ω n).hookingState.drawCount 0 S.hookIdx = 0)
        have ha1 : (ω n).hookingState.activeCount 0 S.hookIdx = 1 := by
          have := unary_degenerate_hook_active_add_draw S hdeg (ω n); omega
        rw [hω, HookingState.virtualVec_apply, ha1, Fin.val_zero, tsub_zero, Nat.cast_one, mul_one,
          one_div]
      rw [hc, setIntegral_const, smul_eq_mul, mul_comm]
    have hind : (E (n + 1)).indicator (1 : NetworkSampleSpace S 1 → ℝ) =ᵐ[P]
        (E n).indicator (fun ω ↦ 1 - f ω) := by
      filter_upwards [ae_step_hookingState S htau2 (by decide : 0 < 1) n] with ω hst
      have hdraw : (ω (n + 1)).hookingState.drawCount 0 S.hookIdx =
          (ω n).hookingState.drawCount 0 S.hookIdx +
            if (ω (n + 1)).chosenColor = (0, S.hookIdx) then 1 else 0 := by
        rw [hst.2.2, hookingStep_drawCount]
        exact congrArg _ (if_congr ⟨fun h ↦ Prod.ext h.1.symm h.2.symm,
          fun h ↦ ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩⟩ rfl rfl)
      dsimp only [Set.indicator, Pi.one_apply, E, f]
      simp only [Set.mem_ofPred_eq, hdraw]
      by_cases hcol : (ω (n + 1)).chosenColor = (0, S.hookIdx) <;> simp [hcol]
    have hPs : P.real (E (n + 1)) = ∫ ω in E n, (1 - f ω) ∂P := by
      rw [← integral_indicator_one (hEtop (n + 1)), integral_congr_ae hind,
        integral_indicator (hEtop n)]
    rw [hPs, integral_sub integrableOn_const hf.integrableOn, setIntegral_const,
      smul_eq_mul, mul_one, hset]; ring
  have hbound : ∀ n, P.real (E n) ≤ Real.exp (-∑ k ∈ Finset.range n, (T k)⁻¹) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hrec n, Finset.sum_range_succ, neg_add, Real.exp_add]
      have h1x : 1 - 1 / T n ≤ Real.exp (-(T n)⁻¹) := by
        linarith [Real.add_one_le_exp (-(T n)⁻¹),
          show 1 - 1 / T n = -(T n)⁻¹ + 1 by rw [one_div]; ring]
      exact (mul_le_mul h1x ih measureReal_nonneg (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hdiv : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (T k)⁻¹) atTop atTop := by
    have hτp : (0 : ℝ) < (S.tau0 : ℝ) := by exact_mod_cast (by omega : 0 < S.tau0)
    have hle : ∀ k : ℕ, (S.tau0 : ℝ)⁻¹ * (1 / ((k : ℝ) + 1)) ≤ (T k)⁻¹ := fun k ↦ by
      rw [one_div, ← mul_inv]; refine inv_anti₀ (by linarith [hT1 k]) ?_
      dsimp [T]; rw [hbal]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    exact tendsto_atTop_mono
      (fun n ↦ by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ hle k)
      (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (inv_pos.mpr hτp))
  have hE_lim : Tendsto (fun n ↦ P.real (E n)) atTop (𝓝 0) := squeeze_zero
    (fun _ ↦ measureReal_nonneg) hbound
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv))
  have hanti : ∀ᵐ ω ∂P, ∀ {m n : ℕ}, m ≤ n → ω ∈ E n → ω ∈ E m := by
    have hall : ∀ k, ∀ᵐ ω ∂P, (ω k).hookingState.drawCount 0 S.hookIdx ≤
        (ω (k + 1)).hookingState.drawCount 0 S.hookIdx := fun k ↦ by
      filter_upwards [ae_step_hookingState S htau2 (by decide : 0 < 1) k] with ω hst
      rw [hst.2.2, hookingStep_drawCount]; exact Nat.le_add_right _ _
    filter_upwards [ae_all_iff.mpr hall] with ω hmono m n hmn hn
    have hle : ∀ {a b : ℕ}, a ≤ b →
        (ω a).hookingState.drawCount 0 S.hookIdx ≤ (ω b).hookingState.drawCount 0 S.hookIdx := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | step _ ih => exact ih.trans (hmono _)
    exact Nat.eq_zero_of_le_zero ((hle hmn).trans (le_of_eq hn))
  have hIz : P (⋂ n, E n) = 0 := by
    have hr : P.real (⋂ k, E k) = 0 := le_antisymm (ge_of_tendsto' hE_lim fun n ↦
      ENNReal.toReal_mono (measure_ne_top P (E n)) (measure_mono (Set.iInter_subset E n)))
      measureReal_nonneg
    rwa [Measure.real, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top P _)] at hr
  have hna : ∀ᵐ ω ∂P, ∃ N, ω ∉ E N := by
    rw [ae_iff, show {a | ¬ ∃ N, a ∉ E N} = ⋂ n, E n by ext; simp]; exact hIz
  filter_upwards [hna, hanti] with ω ⟨N, hN⟩ ha
  refine ⟨N, fun n hNn ↦ ?_⟩
  have hcons := unary_degenerate_hook_conservation S hdeg (ω n)
  have hpos : 0 < (ω n).hookingState.drawCount 0 S.hookIdx :=
    Nat.pos_of_ne_zero fun hn ↦ hN (ha hNn hn)
  exact ⟨by omega, by omega⟩

end UnaryDegenerateHook

/-! ### 2. Shared Rank-1 Collapse and Uncentered CLT Helpers -/

section CollapseHelper

private lemma mul_vecMulVec_mul_transpose {α β : Type*} [Fintype β]
    (M : Matrix α β ℝ) (u : β → ℝ) :
    M * Matrix.vecMulVec u u * Mᵀ = Matrix.vecMulVec (M *ᵥ u) (M *ᵥ u) := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vecMulVec_apply,
    Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private lemma smul_mul_vecMulVec_mul_transpose {α β : Type*} [Fintype β]
    (c : ℝ) (M : Matrix α β ℝ) (u : β → ℝ) :
    M * (c • Matrix.vecMulVec u u) * Mᵀ = c • Matrix.vecMulVec (M *ᵥ u) (M *ᵥ u) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec_mul_transpose]

private lemma unary_asymptoticVirtualCov_eq {V E : Type*} (S : HookingSeed V E) (htau3 : 3 ≤ S.tau0)
    (Q : Matrix (Fin 1 × Fin S.numDistinctDegrees) (Fin 1 × Fin S.numDistinctDegrees) ℝ)
    (hrow : ∀ p, ∑ q, Q p q = 0) (hcol : ∀ q, ∑ p, Q p q = 0)
    (hlyap : balanceFactor (R := ℝ) S.mult 1 • Q =
      (replacementMatrix (R := ℝ) S.mult S.hookIdx 1)ᵀ * Q +
        Q * replacementMatrix (R := ℝ) S.mult S.hookIdx 1 +
        balanceFactor (R := ℝ) S.mult 1 • ProbabilityTheory.urnStepCovMatrix
          (replacementMatrix (R := ℝ) S.mult S.hookIdx 1)
          (principalEigenvector S.mult S.hookIdx 1)) :
    asymptoticVirtualCov S 1 (by decide) = Q := by
  have htau2 : 2 ≤ S.tau0 := by omega
  have hne : ¬ (1 = 1 ∧ S.tau0 = 2) := by omega
  rw [asymptoticVirtualCov_def]
  exact (ProbabilityTheory.eq_urnAsymptoticCov_of_lyapunov
    (replacementMatrix (R := ℝ) S.mult S.hookIdx 1) Q
    (replacementMatrix_rowSum S.mult S.hookIdx (by decide))
    (balanceFactor_pos_of_ne S.mult (by decide) (S.tau0_def ▸ htau2) (S.tau0_def ▸ hne))
    (sum_principalEigenvector S.mult S.hookIdx (by decide) (S.tau0_def ▸ htau2))
    (fun _ hz ↦ re_lt_half_balanceFactor_of_aeval_urnZeroSumCLM S htau2 (by decide) hne _ hz)
    hrow hcol hlyap).symm

private lemma unary_plain_slln_and_clt_of_collapse {V E : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau3 : 3 ≤ S.tau0)
    (plain : ∀ {n : ℕ}, NetworkHistory S 1 n → Fin 4 → ℝ)
    (Q : Matrix (Fin 4) (Fin (1 + 1) × Fin S.numDistinctDegrees) ℝ)
    (hplain : ∀ {n : ℕ} (h : NetworkHistory S 1 n), plain h = Q *ᵥ h.hookingState.degreeVec)
    (lim : Fin 4 → ℝ) (hlim : Q *ᵥ limitDegreeVec S 1 = lim)
    (Sigma : Matrix (Fin 4) (Fin 4) ℝ)
    (hcov : Q * asymptoticDegreeCov S 1 (by decide) * Qᵀ = Sigma) :
    (∀ᵐ ω ∂hookingNetworkMeasure S (by omega) (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • plain (ω n)) atTop (𝓝 lim)) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace S 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦ plain (ω n) d - (n : ℝ) * lim d))
      atTop (id : EuclideanSpace ℝ (Fin 4) → _)
      (fun _ ↦ hookingNetworkMeasure S (by omega) (by decide : 0 < 1))
      (multivariateGaussian 0 Sigma) := by
  have htau2 : 2 ≤ S.tau0 := by omega
  let P := hookingNetworkMeasure S htau2 (by decide : 0 < 1)
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • plain (ω n)) atTop (𝓝 lim) := by
    have hcont : Continuous (fun v : Fin (1 + 1) × Fin S.numDistinctDegrees → ℝ ↦ Q *ᵥ v) :=
      Q.mulVecLin.continuous_of_finiteDimensional
    filter_upwards [corollary_unary_slln S htau3] with ω hω
    have heq : (fun n : ℕ ↦ (n : ℝ)⁻¹ • plain (ω n)) =
        fun n : ℕ ↦ Q *ᵥ ((n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) := by
      ext n d
      rw [Pi.smul_apply, smul_eq_mul, hplain, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    rw [heq, ← hlim]; exact hcont.continuousAt.tendsto.comp hω
  have hfwd := ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
    (posSemidef_asymptoticDegreeCov S htau2 (by decide) (by omega))
    (corollary_unary_clt S htau3) ⟨aemeasurable_id, Measure.map_id⟩
    (fun _ ↦ aemeasurable_const) (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    (by rw [hcov]; exact ⟨aemeasurable_id, Measure.map_id⟩)
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω : NetworkSampleSpace S 1 ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦ plain (ω n) d - (n : ℝ) * lim d)) P :=
    fun n ↦ ((Measurable.of_discrete (f := fun h : NetworkHistory S 1 n ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦ plain h d - (n : ℝ) * lim d))).comp
      (measurable_pi_apply n)).aemeasurable
  refine ⟨hslln, hfwd.congr_ae_eventually_eq hmeas (Filter.Eventually.of_forall fun ω ↦
    Filter.Eventually.of_forall fun n ↦ ?_)⟩
  ext d
  have hlin : (Q.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 fun p ↦
      (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S 1 p)).ofLp d =
      (Real.sqrt n)⁻¹ *
        (Q *ᵥ fun p ↦ (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S 1 p) d := by
    rw [map_smul, PiLp.smul_apply, smul_eq_mul]; rfl
  have heq_d : (Q *ᵥ fun p ↦ (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S 1 p) d =
      plain (ω n) d - (n : ℝ) * lim d := by
    have h1 := congrFun (hplain (ω n)) d; have h2 := congrFun hlim d
    rw [show (fun p ↦ (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec S 1 p) =
      (ω n).hookingState.degreeVec - (n : ℝ) • limitDegreeVec S 1 by ext p; rfl,
      Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2]
  rw [PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp, ← heq_d, hlin]

private lemma uncentered_clt_disproof_general {V E ι : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] [Finite ι]
    {m : ℕ} (htau : 2 ≤ S.tau0) (hm : 0 < m)
    (f : ∀ {n : ℕ}, NetworkHistory S m n → ι → ℝ)
    (lim : ι → ℝ) (hlim_ne : lim ≠ 0)
    (hslln : ∀ᵐ ω ∂hookingNetworkMeasure S htau hm,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • f (ω n)) atTop (𝓝 lim))
    (c : EuclideanSpace ℝ ι)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ ι} :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace S m) ↦
          (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (f (ω n)) - c))
        atTop Z (fun _ ↦ hookingNetworkMeasure S htau hm) P' := by
  classical
  cases nonempty_fintype ι
  intro hclt
  let P := hookingNetworkMeasure S htau hm
  let Y : ℕ → NetworkSampleSpace S m → EuclideanSpace ℝ ι :=
    fun n ω ↦ (n : ℝ)⁻¹ • (WithLp.toLp 2 (f (ω n)) - c)
  have hclt' : TendstoInDistribution (fun (n : ℕ) ω ↦ Real.sqrt n • (Y n ω - 0)) atTop Z
      (fun _ ↦ P) P' := by
    refine hclt.congr_ae_eventually_eq (fun n ↦ ((Measurable.of_discrete
      (f := fun h : NetworkHistory S m n ↦ Real.sqrt n •
        ((n : ℝ)⁻¹ • (WithLp.toLp 2 (f h) - c) - 0))).comp
      (measurable_pi_apply n)).aemeasurable) (Filter.Eventually.of_forall fun ω ↦ ?_)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsq : Real.sqrt n * (n : ℝ)⁻¹ = (Real.sqrt n)⁻¹ := by
      have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hnp).ne'
      calc Real.sqrt n * (n : ℝ)⁻¹ = Real.sqrt n * (Real.sqrt n * Real.sqrt n)⁻¹ := by
            rw [Real.mul_self_sqrt hnp.le]
        _ = (Real.sqrt n)⁻¹ := by field_simp [hs]
    dsimp only [Y]; rw [sub_zero, smul_smul, hsq]
  let L : EuclideanSpace ℝ ι := WithLp.toLp 2 lim
  have hL0 : L ≠ 0 := fun h0 ↦ hlim_ne (by ext p; exact congrArg (fun v ↦ v.ofLp p) h0)
  let ε : ℝ := ‖L‖ / 2
  have hε : 0 < ε := half_pos (norm_pos_iff.mpr hL0)
  have hp0 := tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop) hclt' hε
  simp only [sub_zero] at hp0
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n ↦
    ((Measurable.of_discrete (f := fun h : NetworkHistory S m n ↦
      (n : ℝ)⁻¹ • (WithLp.toLp 2 (f h) - c))).comp (measurable_pi_apply n)).aemeasurable
  have hY_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Y n ω) atTop (𝓝 L) := by
    filter_upwards [hslln] with ω hω
    have hto : Tendsto (fun n : ℕ ↦ WithLp.toLp 2 ((n : ℝ)⁻¹ • f (ω n))) atTop (𝓝 L) :=
      (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ)).continuousAt.tendsto.comp hω
    have hc0 : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • c) atTop (𝓝 0) := by
      rw [← zero_smul ℝ c]; exact tendsto_natCast_atTop_atTop.inv_tendsto_atTop.smul_const c
    have heq : (fun n : ℕ ↦ Y n ω) = fun n : ℕ ↦
        WithLp.toLp 2 ((n : ℝ)⁻¹ • f (ω n)) - (n : ℝ)⁻¹ • c := by
      ext n p; simp [Y]; ring
    rw [heq]; simpa only [sub_zero] using hto.sub hc0
  have hpL := tendsto_measureReal_dist_ge_of_tendsto_ae hYm hY_ae hε
  simp only [dist_eq_norm] at hpL
  have hsum : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Y n ω‖} + P.real {ω | ε ≤ ‖Y n ω - L‖})
      atTop (𝓝 0) := by simpa only [add_zero] using hp0.add hpL
  have hge := ge_of_tendsto hsum (Filter.Eventually.of_forall fun n ↦ by
    have huniv : Set.univ ⊆ {ω | ε ≤ ‖Y n ω‖} ∪ {ω | ε ≤ ‖Y n ω - L‖} := fun ω _ ↦ by
      by_contra hnot; simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      have htri : ‖L‖ ≤ ‖Y n ω‖ + ‖Y n ω - L‖ := by
        simpa only [norm_sub_rev (Y n ω) L] using norm_le_norm_add_norm_sub' L (Y n ω)
      dsimp only [ε] at hnot; linarith
    exact (probReal_univ.symm.trans_le (measureReal_mono huniv)).trans (measureReal_union_le _ _))
  norm_num at hge

private lemma uncentered_clt_disproof_of_slln {V E : Type*} (S : HookingSeed V E)
    [Fintype V] [DecidableEq V] (htau3 : 3 ≤ S.tau0) (hL_ne : limitDegreeVec S 1 ≠ 0)
    (c : EuclideanSpace ℝ (Fin 2 × Fin S.numDistinctDegrees))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2 × Fin S.numDistinctDegrees)} :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace S 1) ↦
          (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.degreeVec - c))
        atTop Z (fun _ ↦ hookingNetworkMeasure S (by omega) (by decide : 0 < 1)) P' :=
  uncentered_clt_disproof_general S (by omega) (by decide : 0 < 1)
    (fun h ↦ h.hookingState.degreeVec) (limitDegreeVec S 1) hL_ne (corollary_unary_slln S htau3) c

end CollapseHelper

/-! ### 3. Section 5.2: Nondegenerate Unary Network (`loopedK4Seed`, `m = 1`) -/

section LoopedK4Unary

private lemma sum_fin2_k4 {α : Type*} [AddCommMonoid α]
    (f : Fin 1 × Fin loopedK4Seed.numDistinctDegrees → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  exact Fin.sum_univ_two (f := fun j : Fin 2 ↦ f (0, j))

private lemma sum_prod_k4 {α : Type*} [AddCommMonoid α]
    (f : Fin 2 × Fin loopedK4Seed.numDistinctDegrees → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ j : Fin 2, f (0, j)) + ∑ j : Fin 2, f (1, j) = _
  simp only [Fin.sum_univ_two]; ac_rfl

/-- Replacement matrix `A = [[1, 1], [2, 0]]` for the unary `loopedK4Seed` network (`m = 1`). -/
def loopedK4UnaryReplacement : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun p q ↦ match p.2.val, q.2.val with | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | _, _ => 0

theorem loopedK4UnaryReplacement_def :
    loopedK4UnaryReplacement = Matrix.of fun p q : Fin 1 × Fin 2 ↦
      match p.2.val, q.2.val with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | _, _ => 0 := by rfl

@[simp] theorem loopedK4UnaryReplacement_apply (p q : Fin 1 × Fin 2) :
    loopedK4UnaryReplacement p q =
      match p.2.val, q.2.val with
      | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 2 | _, _ => 0 := by rfl

/-- Inverse transpose `(Aᵀ)⁻¹ = [[0, 1], [1/2, -1/2]]` for the unary `loopedK4Seed` network. -/
noncomputable def loopedK4UnaryInvTranspose : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun p q ↦
    match p.2.val, q.2.val with | 0, 1 => 1 | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 | _, _ => 0

theorem loopedK4UnaryInvTranspose_def :
    loopedK4UnaryInvTranspose = Matrix.of fun p q : Fin 1 × Fin 2 ↦
      match p.2.val, q.2.val with
      | 0, 1 => 1 | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 | _, _ => 0 := by rfl

@[simp] theorem loopedK4UnaryInvTranspose_apply (p q : Fin 1 × Fin 2) :
    loopedK4UnaryInvTranspose p q =
      match p.2.val, q.2.val with
      | 0, 1 => 1 | 1, 0 => 1 / 2 | 1, 1 => -1 / 2 | _, _ => 0 := by rfl

/-- Asymptotic `2 × 2` covariance `Σ_X = (1/9) • [[1, -1], [-1, 1]]` for unary `loopedK4Seed`. -/
noncomputable def loopedK4UnaryVirtualCov : Matrix (Fin 1 × Fin 2) (Fin 1 × Fin 2) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun p q : Fin 1 × Fin 2 ↦ if p.2 = q.2 then 1 else -1

theorem loopedK4UnaryVirtualCov_def :
    loopedK4UnaryVirtualCov =
      (1 / 9 : ℝ) • Matrix.of fun p q : Fin 1 × Fin 2 ↦ if p.2 = q.2 then 1 else -1 := by rfl

@[simp] theorem loopedK4UnaryVirtualCov_apply (p q : Fin 1 × Fin 2) :
    loopedK4UnaryVirtualCov p q = (1 / 9 : ℝ) * (if p.2 = q.2 then 1 else -1) := by
  dsimp only [loopedK4UnaryVirtualCov]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Asymptotic `4 × 4` degree covariance `(1/9) • [[1,-1,-1,1],[-1,1,1,-1],...]` for unary
`loopedK4Seed` ordered as `(D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10})`. -/
noncomputable def loopedK4UnaryPlainCov : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
    (if r.val = 0 ∨ r.val = 3 then (1 : ℝ) else -1) *
      (if c.val = 0 ∨ c.val = 3 then (1 : ℝ) else -1)

theorem loopedK4UnaryPlainCov_def :
    loopedK4UnaryPlainCov = (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
      (if r.val = 0 ∨ r.val = 3 then (1 : ℝ) else -1) *
        (if c.val = 0 ∨ c.val = 3 then (1 : ℝ) else -1) := by rfl

@[simp] theorem loopedK4UnaryPlainCov_apply (r c : Fin 4) :
    loopedK4UnaryPlainCov r c =
      (1 / 9 : ℝ) * ((if r.val = 0 ∨ r.val = 3 then (1 : ℝ) else -1) *
        (if c.val = 0 ∨ c.val = 3 then (1 : ℝ) else -1)) := by
  dsimp only [loopedK4UnaryPlainCov]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]

/-- Plain multigraph vertex-degree counts `(D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10})` in `h.graph`. -/
noncomputable def loopedK4PlainDegreeCount {n : ℕ} (h : NetworkHistory loopedK4Seed 1 n) :
    Fin 4 → ℝ :=
  fun i ↦ ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
    h.graph.degree u = (![3, 7, 6, 10] : Fin 4 → ℕ) i).card : ℝ)

theorem loopedK4PlainDegreeCount_def {n : ℕ} (h : NetworkHistory loopedK4Seed 1 n) :
    loopedK4PlainDegreeCount h = fun i ↦ ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
      h.graph.degree u = (![3, 7, 6, 10] : Fin 4 → ℕ) i).card : ℝ) := by rfl

@[simp] theorem loopedK4PlainDegreeCount_apply {n : ℕ} (h : NetworkHistory loopedK4Seed 1 n)
    (i : Fin 4) :
    loopedK4PlainDegreeCount h i = ((Finset.univ.filter fun u : NetworkVertex loopedK4Seed n ↦
      h.graph.degree u = (![3, 7, 6, 10] : Fin 4 → ℕ) i).card : ℝ) := by rfl

/-- Exact parameters, replacement matrix, `(Aᵀ)⁻¹`, eigenvector `v₁`, `limitDegreeVec`, `Σ_X`, and
`4 × 4` `asymptoticDegreeCov` for the unary `loopedK4Seed` network (`m = 1`, Section 5.2). -/
theorem loopedK4Seed_unary_covs :
    balanceFactor (R := ℝ) loopedK4Seed.mult 1 = 2 ∧
      replacementMatrix (R := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
        loopedK4UnaryReplacement ∧
      replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
        loopedK4UnaryInvTranspose ∧
      principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
        (fun p ↦ if p.2 = 0 then 2 / 3 else 1 / 3) ∧
      limitDegreeVec loopedK4Seed 1 =
        (fun p ↦ match p.1.val, p.2.val with
          | 0, 0 => 4 / 3 | 0, 1 => 2 / 3 | 1, 0 => 2 / 3 | 1, 1 => 1 / 3 | _, _ => 0) ∧
      asymptoticVirtualCov loopedK4Seed 1 (by decide) = loopedK4UnaryVirtualCov ∧
      ∀ p q : Fin 2 × Fin 2,
        asymptoticDegreeCov loopedK4Seed 1 (by decide) p q =
          loopedK4UnaryPlainCov (finProdFinEquiv p) (finProdFinEquiv q) := by
  have hbal : balanceFactor (R := ℝ) loopedK4Seed.mult 1 = 2 := by
    rw [balanceFactor_unary, loopedK4Seed_tau0]; norm_num
  have hA : replacementMatrix (R := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
      loopedK4UnaryReplacement := by
    change replacementMatrix (R := ℝ) (![3, 1] : Fin 2 → ℕ) 0 1 = loopedK4UnaryReplacement
    ext ⟨s, r⟩ ⟨t, c⟩; fin_cases s; fin_cases t; fin_cases r <;> fin_cases c <;>
      simp [replacementMatrix_apply, blockH_apply] <;> norm_num
  have hAinv : replacementMatrixTransposeInv (F := ℝ) loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
      loopedK4UnaryInvTranspose := by
    change replacementMatrixTransposeInv (F := ℝ) (![3, 1] : Fin 2 → ℕ) 0 1 =
      loopedK4UnaryInvTranspose
    ext ⟨s, r⟩ ⟨t, c⟩; fin_cases s; fin_cases t; fin_cases r <;> fin_cases c <;>
      · simp [replacementMatrixTransposeInv_apply, balanceFactor_def, Fin.sum_univ_two]
        norm_num
  have hv1 : principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 1 =
      (fun p ↦ if p.2 = 0 then 2 / 3 else 1 / 3) := by
    change principalEigenvector (![3, 1] : Fin 2 → ℕ) 0 1 =
      (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 2 / 3 else 1 / 3)
    ext ⟨s, j⟩; fin_cases s
    (fin_cases j <;> simp [principalEigenvector_apply, topSegment_apply, Fin.sum_univ_two])
    norm_num
  have hlim : limitDegreeVec loopedK4Seed 1 =
      (fun p ↦ match p.1.val, p.2.val with
        | 0, 0 => 4 / 3 | 0, 1 => 2 / 3 | 1, 0 => 2 / 3 | 1, 1 => 1 / 3 | _, _ => 0) := by
    ext ⟨s, j⟩; refine Fin.lastCases ?_ ?_ s
    · rw [limitDegreeVec_inactive loopedK4Seed (by decide : 0 < 1), hv1]
      change (if (j : Fin 2) = 0 then (2 / 3 : ℝ) else 1 / 3) = _
      fin_cases j <;> simp [Fin.ext_iff]
    · intro s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
      rw [limitDegreeVec_active, hbal, hv1]
      change (2 * (if (j : Fin 2) = 0 then (2 / 3 : ℝ) else 1 / 3)) / ((1 - 0 : ℕ) : ℝ) = _
      fin_cases j <;> · simp [Fin.ext_iff]; norm_num
  have htau3 : 3 ≤ loopedK4Seed.tau0 := by rw [loopedK4Seed_tau0]; decide
  have hrow : ∀ p : Fin 1 × Fin 2, ∑ q : Fin 1 × Fin 2, loopedK4UnaryVirtualCov p q = 0 := by
    intro ⟨s, j⟩; fin_cases s; fin_cases j <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hcol : ∀ q : Fin 1 × Fin 2, ∑ p : Fin 1 × Fin 2, loopedK4UnaryVirtualCov p q = 0 := by
    intro ⟨t, l⟩; fin_cases t; fin_cases l <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_two]
  have hlyap : (2 : ℝ) • loopedK4UnaryVirtualCov =
      loopedK4UnaryReplacementᵀ * loopedK4UnaryVirtualCov +
        loopedK4UnaryVirtualCov * loopedK4UnaryReplacement +
        (2 : ℝ) • ProbabilityTheory.urnStepCovMatrix loopedK4UnaryReplacement
          (fun p : Fin 1 × Fin 2 ↦ if p.2 = 0 then 2 / 3 else 1 / 3) := by
    ext ⟨s, j⟩ ⟨t, l⟩; fin_cases s; fin_cases t; fin_cases j <;> fin_cases l <;>
      · simp [ProbabilityTheory.urnStepCovMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type,
          Fin.sum_univ_two, Matrix.diagonal_apply, Matrix.vecMulVec_apply]; norm_num
  have hSigmaX : asymptoticVirtualCov loopedK4Seed 1 (by decide) = loopedK4UnaryVirtualCov := by
    refine unary_asymptoticVirtualCov_eq loopedK4Seed htau3 loopedK4UnaryVirtualCov hrow hcol ?_
    rw [hbal, hA, hv1]; exact hlyap
  refine ⟨hbal, hA, hAinv, hv1, hlim, hSigmaX, fun p q ↦ ?_⟩
  let u2 : Fin 1 × Fin 2 → ℝ := fun a ↦ if a.2 = 0 then 1 else -1
  have hV : loopedK4UnaryVirtualCov = (1 / 9 : ℝ) • Matrix.vecMulVec u2 u2 := by
    ext ⟨sa, ja⟩ ⟨sb, jb⟩; fin_cases sa; fin_cases sb; fin_cases ja <;> fin_cases jb <;>
      simp [u2, Matrix.vecMulVec_apply]
  let DM : Matrix (Fin 2 × Fin 2) (Fin 1 × Fin 2) ℝ := degreeMapMatrix loopedK4Seed 1
  have hDMu : DM *ᵥ u2 = fun a : Fin 2 × Fin 2 ↦
      if a.1.val = 0 then (if a.2.val = 0 then (1 : ℝ) else -1)
      else (if a.2.val = 0 then -1 else 1) := by
    ext ⟨s, j⟩; refine Fin.lastCases ?_ ?_ s
    · have h' : (DM *ᵥ u2) (Fin.last 1, j) = (loopedK4UnaryInvTranspose *ᵥ u2) (0, j) := by
        dsimp only [DM]; rw [← hAinv]
        exact degreeMapMatrix_mulVec_inactive loopedK4Seed (by decide : 0 < 1) u2 j
      rw [h', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      (fin_cases j <;> simp [u2]); norm_num
    · intro s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
      have h' : (DM *ᵥ u2) ((0 : Fin 1).castSucc, j) = u2 (0, j) / ((1 - 0 : ℕ) : ℝ) :=
        degreeMapMatrix_mulVec_active loopedK4Seed 1 u2 0 j
      rw [h']; fin_cases j <;> simp [u2]
  rw [asymptoticDegreeCov_def, hSigmaX]
  change (DM * loopedK4UnaryVirtualCov * DMᵀ) p q = _
  rw [hV, smul_mul_vecMulVec_mul_transpose, hDMu]
  rcases p with ⟨sp, jp⟩; rcases q with ⟨sq, jq⟩
  fin_cases sp <;> fin_cases jp <;> fin_cases sq <;> fin_cases jq <;>
    simp [Matrix.vecMulVec_apply, finProdFinEquiv]

/-- Pathwise degree identities for unary `loopedK4Seed` (`m = 1`, Section 5.2, lines 1534--1540),
linking plain multigraph vertex counts `D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10}`, `Xₙ`, and `Yₙ`. -/
theorem loopedK4Seed_unary_pathwise_relations {n : ℕ} (h : NetworkHistory loopedK4Seed 1 n) :
    (∀ p : Fin 2 × Fin 2,
      loopedK4PlainDegreeCount h (finProdFinEquiv p) = h.hookingState.degreeVec p) ∧
      loopedK4PlainDegreeCount h 0 =
        h.hookingState.drawVec (0, 0) + 2 * h.hookingState.drawVec (0, 1) + 3 ∧
      loopedK4PlainDegreeCount h 0 =
        loopedK4PlainDegreeCount h 2 + 2 * loopedK4PlainDegreeCount h 3 + 3 ∧
      loopedK4PlainDegreeCount h 1 = h.hookingState.drawVec (0, 0) + 1 ∧
      loopedK4PlainDegreeCount h 1 = loopedK4PlainDegreeCount h 2 + 1 ∧
      h.hookingState.virtualVec (0, 0) + h.hookingState.virtualVec (0, 1) = 2 * (n : ℝ) + 4 ∧
      loopedK4PlainDegreeCount h 0 + loopedK4PlainDegreeCount h 1 = 2 * (n : ℝ) + 4 := by
  have hplain : ∀ p : Fin 2 × Fin 2,
      loopedK4PlainDegreeCount h (finProdFinEquiv p) = h.hookingState.degreeVec p := by
    intro ⟨s, j⟩; rw [loopedK4PlainDegreeCount_apply, h.card_filter_degree_eq, sum_prod_k4]
    fin_cases s <;> fin_cases j <;>
      simp [HookingSeed.admissibleDegree_apply, loopedK4Seed_deg, loopedK4Seed_hookDegree,
        finProdFinEquiv] <;> rfl
  have hbal := h.virtualVec_eq_transpose_mulVec_drawVec_add (by decide : 0 < 1)
  rw [loopedK4Seed_unary_covs.2.1] at hbal
  have hin : ∀ j : Fin loopedK4Seed.numDistinctDegrees,
      h.hookingState.inactiveCount j = h.hookingState.drawCount 0 j := fun j ↦ by
    simpa [show (⟨1 - 1, Nat.sub_lt (by decide : 0 < 1) zero_lt_one⟩ : Fin 1) = 0 from by decide]
      using h.inactiveCount_eq_drawCount (by decide : 0 < 1) j
  have hact : ∀ j : Fin loopedK4Seed.numDistinctDegrees,
      h.hookingState.degreeVec ((0 : Fin 1).castSucc, j) =
        h.hookingState.virtualVec (0, j) := fun j ↦ by
    rw [HookingState.degreeVec_active, HookingState.virtualVec_apply, Fin.val_zero, tsub_zero,
      Nat.cast_one, one_mul]
  have hinact : ∀ j : Fin loopedK4Seed.numDistinctDegrees,
      h.hookingState.degreeVec (Fin.last 1, j) = h.hookingState.drawVec (0, j) := fun j ↦ by
    rw [HookingState.degreeVec_inactive, hin j, HookingState.drawVec_apply]
  have hD3 : loopedK4PlainDegreeCount h 0 = h.hookingState.virtualVec (0, 0) := by
    have hp : loopedK4PlainDegreeCount h 0 =
        h.hookingState.degreeVec ((0 : Fin 1).castSucc,
          (0 : Fin loopedK4Seed.numDistinctDegrees)) := by
      have hp0 := hplain (0, 0)
      rw [show finProdFinEquiv ((0 : Fin 2), (0 : Fin 2)) = 0 by decide] at hp0
      exact hp0
    exact hp.trans (hact 0)
  have hD7 : loopedK4PlainDegreeCount h 1 = h.hookingState.virtualVec (0, 1) := by
    have hp : loopedK4PlainDegreeCount h 1 =
        h.hookingState.degreeVec ((0 : Fin 1).castSucc,
          (1 : Fin loopedK4Seed.numDistinctDegrees)) := by
      have hp0 := hplain (0, 1)
      rw [show finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)) = 1 by decide] at hp0
      exact hp0
    exact hp.trans (hact 1)
  have hD6 : loopedK4PlainDegreeCount h 2 = h.hookingState.drawVec (0, 0) := by
    have hp : loopedK4PlainDegreeCount h 2 =
        h.hookingState.degreeVec (Fin.last 1, (0 : Fin loopedK4Seed.numDistinctDegrees)) := by
      have hp0 := hplain (1, 0)
      rw [show finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)) = 2 by decide] at hp0
      exact hp0
    exact hp.trans (hinact 0)
  have hD10 : loopedK4PlainDegreeCount h 3 = h.hookingState.drawVec (0, 1) := by
    have hp : loopedK4PlainDegreeCount h 3 =
        h.hookingState.degreeVec (Fin.last 1, (1 : Fin loopedK4Seed.numDistinctDegrees)) := by
      have hp0 := hplain (1, 1)
      rw [show finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)) = 3 by decide] at hp0
      exact hp0
    exact hp.trans (hinact 1)
  have hX1 : h.hookingState.virtualVec (0, 0) =
      h.hookingState.drawVec (0, 0) + 2 * h.hookingState.drawVec (0, 1) + 3 := by
    have hi0 : (initialState loopedK4Seed.mult 1).virtualVec (0, 0) = 3 := by
      rw [initialState_virtualVec]; simp [loopedK4Seed_mult]
    have he := congrFun hbal (0, 0)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_fin2_k4, hi0] at he
    change _ = (loopedK4UnaryReplacementᵀ (0, 0) (0, 0) * h.hookingState.drawVec (0, 0) +
      loopedK4UnaryReplacementᵀ (0, 0) (0, 1) * h.hookingState.drawVec (0, 1)) + 3 at he
    simp only [Matrix.transpose_apply, loopedK4UnaryReplacement_apply, Fin.val_zero,
      Fin.val_one] at he
    linarith
  have hX2 : h.hookingState.virtualVec (0, 1) = h.hookingState.drawVec (0, 0) + 1 := by
    have hi1 : (initialState loopedK4Seed.mult 1).virtualVec (0, 1) = 1 := by
      rw [initialState_virtualVec]; simp [loopedK4Seed_mult]
    have he := congrFun hbal (0, 1)
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, sum_fin2_k4, hi1] at he
    change _ = (loopedK4UnaryReplacementᵀ (0, 1) (0, 0) * h.hookingState.drawVec (0, 0) +
      loopedK4UnaryReplacementᵀ (0, 1) (0, 1) * h.hookingState.drawVec (0, 1)) + 1 at he
    simp only [Matrix.transpose_apply, loopedK4UnaryReplacement_apply, Fin.val_zero,
      Fin.val_one] at he
    linarith
  have hsum := h.sum_virtualVec_eq (by decide : 0 < 1)
  rw [sum_fin2_k4, loopedK4Seed_unary_covs.1, loopedK4Seed_tau0] at hsum
  have hsum' : h.hookingState.virtualVec (0, 0) + h.hookingState.virtualVec (0, 1) =
      2 * (n : ℝ) + 4 := by rw [hsum]; norm_num
  exact ⟨hplain, hD3.trans hX1, by rw [hD6, hD10]; exact hD3.trans hX1,
    hD7.trans hX2, by rw [hD6]; exact hD7.trans hX2, hsum', by rw [hD3, hD7]; exact hsum'⟩

/-- Strong law and `4 × 4` multivariate Gaussian CLT for plain multigraph degree counts
`(D_{n,3}, D_{n,7}, D_{n,6}, D_{n,10})` in the unary `loopedK4Seed` network (`m = 1`). -/
theorem loopedK4Seed_unary_plain_slln_and_clt :
    (∀ᵐ ω ∂hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
        (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • loopedK4PlainDegreeCount (ω n)) atTop
        (𝓝 ((1 / 3 : ℝ) • ![4, 2, 2, 1]))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun i : Fin 4 ↦
          loopedK4PlainDegreeCount (ω n) i - (n : ℝ) * (((1 / 3 : ℝ) • ![4, 2, 2, 1]) i)))
      atTop (id : EuclideanSpace ℝ (Fin 4) → _)
      (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
        (by decide : 0 < 1))
      (multivariateGaussian 0 loopedK4UnaryPlainCov) := by
  let Q : Matrix (Fin 4) (Fin (1 + 1) × Fin loopedK4Seed.numDistinctDegrees) ℝ :=
    Matrix.of fun i p ↦ if 2 * p.1.val + p.2.val = i.val then 1 else 0
  have htau3 : 3 ≤ loopedK4Seed.tau0 := by rw [loopedK4Seed_tau0]; decide
  have hplain : ∀ {n : ℕ} (h : NetworkHistory loopedK4Seed 1 n),
      loopedK4PlainDegreeCount h = Q *ᵥ h.hookingState.degreeVec := fun h ↦ by
    ext i; rw [Matrix.mulVec, dotProduct, sum_prod_k4]
    have hp := (loopedK4Seed_unary_pathwise_relations h).1
    fin_cases i <;> · simp only [Q, Matrix.of_apply]; norm_num
                      first | exact hp (0, 0) | exact hp (0, 1) | exact hp (1, 0) | exact hp (1, 1)
  have hlim : Q *ᵥ limitDegreeVec loopedK4Seed 1 = (1 / 3 : ℝ) • ![4, 2, 2, 1] := by
    ext i; rw [Matrix.mulVec, dotProduct, sum_prod_k4, loopedK4Seed_unary_covs.2.2.2.2.1]
    fin_cases i <;> · simp only [Q, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]; norm_num
  have hcov : Q * asymptoticDegreeCov loopedK4Seed 1 (by decide) * Qᵀ = loopedK4UnaryPlainCov := by
    let Q' : Matrix (Fin 4) (Fin 2 × Fin 2) ℝ := Q
    let AC : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      asymptoticDegreeCov loopedK4Seed 1 (by decide)
    let u4 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = p.2 then 1 else -1
    have hAC : AC = (1 / 9 : ℝ) • Matrix.vecMulVec u4 u4 := by
      ext ⟨sp, jp⟩ ⟨sq, jq⟩; dsimp only [AC]
      rw [loopedK4Seed_unary_covs.2.2.2.2.2.2 (sp, jp) (sq, jq)]
      fin_cases sp <;> fin_cases jp <;> fin_cases sq <;> fin_cases jq <;>
        simp [u4, finProdFinEquiv, Matrix.vecMulVec_apply]
    have hQu : Q' *ᵥ u4 = fun i : Fin 4 ↦ if i.val = 0 ∨ i.val = 3 then 1 else -1 := by
      have hQ' : ∀ i : Fin 4, ∀ p : Fin 2 × Fin 2,
          Q' i p = if 2 * p.1.val + p.2.val = i.val then 1 else 0 := fun i p ↦ rfl
      ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases i <;> simp [hQ', u4, Fin.sum_univ_two]
    change Q' * AC * Q'ᵀ = loopedK4UnaryPlainCov
    rw [hAC, smul_mul_vecMulVec_mul_transpose, hQu]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.vecMulVec_apply]
  exact unary_plain_slln_and_clt_of_collapse loopedK4Seed htau3 (@loopedK4PlainDegreeCount)
    Q hplain _ hlim loopedK4UnaryPlainCov hcov

/-- Disproof of the uncentered CLT display at `main.tex:1548` for unary `loopedK4Seed`. -/
theorem loopedK4Seed_unary_clt_uncentered_disproof
    (c : EuclideanSpace ℝ (Fin 2 × Fin loopedK4Seed.numDistinctDegrees))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 2 × Fin loopedK4Seed.numDistinctDegrees)} :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 1) ↦
          (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.degreeVec - c))
        atTop Z
        (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
          (by decide : 0 < 1))
        P' := by
  have hne : limitDegreeVec loopedK4Seed 1 ≠ 0 := fun h0 ↦ by
    have h00 : limitDegreeVec loopedK4Seed 1 (0, 0) = 0 := congrFun h0 (0, 0)
    have hval : limitDegreeVec loopedK4Seed 1 (0, 0) = 4 / 3 := by
      rw [loopedK4Seed_unary_covs.2.2.2.2.1]; rfl
    rw [hval] at h00; norm_num at h00
  exact uncentered_clt_disproof_of_slln loopedK4Seed (by rw [loopedK4Seed_tau0]; decide) hne c

/-- Disproof of the uncentered CLT formula `\label{Eq:Smythe}` (`main.tex:808`),
`n⁻¹/² (Xₙ - λ₁ v₁) → N(0, Σ_c)` (missing the factor `n` before `λ₁ v₁`), instantiated on the
nondegenerate unary `loopedK4Seed` network (`m = 1`, where every entry of `v₁` is strictly
positive and `n⁻¹ • Xₙ → θ • v₁` almost surely): convergence fails for every constant centering
vector `c`, including `c = λ₁ v₁`. -/
theorem eq_smythe_uncentered_disproof :
    (∀ p : Fin 1 × Fin loopedK4Seed.numDistinctDegrees,
      0 < principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 1 p) ∧
    (∀ (c : EuclideanSpace ℝ (Fin 1 × Fin loopedK4Seed.numDistinctDegrees))
      {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
      {Z : Ω' → EuclideanSpace ℝ (Fin 1 × Fin loopedK4Seed.numDistinctDegrees)},
      ¬ TendstoInDistribution
          (fun (n : ℕ) (ω : NetworkSampleSpace loopedK4Seed 1) ↦
            (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (ω n).hookingState.virtualVec - c))
          atTop Z
          (fun _ ↦ hookingNetworkMeasure loopedK4Seed (by rw [loopedK4Seed_tau0]; decide)
            (by decide : 0 < 1))
          P') := by
  have hpos : ∀ p : Fin 1 × Fin loopedK4Seed.numDistinctDegrees,
      0 < principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 1 p := by
    intro p; rw [loopedK4Seed_unary_covs.2.2.2.1]; dsimp only; split_ifs <;> norm_num
  have hne : balanceFactor (R := ℝ) loopedK4Seed.mult 1 •
      principalEigenvector loopedK4Seed.mult loopedK4Seed.hookIdx 1 ≠ 0 := fun h0 ↦ by
    have h00 := congrFun h0 (0, 0)
    rw [Pi.smul_apply, smul_eq_mul, loopedK4Seed_unary_covs.1,
      loopedK4Seed_unary_covs.2.2.2.1] at h00
    simp at h00
  have htau2 : 2 ≤ loopedK4Seed.tau0 := by rw [loopedK4Seed_tau0]; decide
  exact ⟨hpos, fun c Ω' _ P' _ Z ↦
    uncentered_clt_disproof_general loopedK4Seed htau2 (by decide : 0 < 1)
      (fun h ↦ h.hookingState.virtualVec) _ hne
      (ae_tendsto_inv_smul_virtualVec loopedK4Seed htau2 (by decide : 0 < 1)
        (by rw [loopedK4Seed_tau0]; decide)) c⟩

end LoopedK4Unary

/-! ### 4. Section 5.3: Degenerate Unary Network (`pawSeed`, `m = 1`) and Remark 5.1 -/

section PawUnary

private lemma sum_fin3_paw {α : Type*} [AddCommMonoid α]
    (f : Fin 1 × Fin pawSeed.numDistinctDegrees → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (0, 2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one]
  exact Fin.sum_univ_three (f := fun j : Fin 3 ↦ f (0, j))

private lemma sum_prod_paw {α : Type*} [AddCommMonoid α]
    (f : Fin 2 × Fin pawSeed.numDistinctDegrees → α) :
    ∑ p, f p = f (0, 0) + f (0, 1) + f (0, 2) + f (1, 0) + f (1, 1) + f (1, 2) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  change (∑ j : Fin 3, f (0, j)) + ∑ j : Fin 3, f (1, j) = _
  simp only [Fin.sum_univ_three]; ac_rfl

/-- Replacement matrix `A = [[-1, 2, 1], [0, 1, 1], [0, 2, 0]]` for unary `pawSeed` (`m = 1`). -/
def pawUnaryReplacement : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ :=
  Matrix.of fun p q ↦ match p.2.val, q.2.val with
    | 0, 0 => -1 | 0, 1 => 2 | 0, 2 => 1 | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 2 | _, _ => 0

theorem pawUnaryReplacement_def :
    pawUnaryReplacement = Matrix.of fun p q : Fin 1 × Fin 3 ↦ match p.2.val, q.2.val with
      | 0, 0 => -1 | 0, 1 => 2 | 0, 2 => 1 | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 2
      | _, _ => 0 := by rfl

@[simp] theorem pawUnaryReplacement_apply (p q : Fin 1 × Fin 3) :
    pawUnaryReplacement p q = match p.2.val, q.2.val with
      | 0, 0 => -1 | 0, 1 => 2 | 0, 2 => 1 | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 2
      | _, _ => 0 := by rfl

/-- Inverse transpose `(Aᵀ)⁻¹ = [[-1, 0, 0], [1, 0, 1], [1/2, 1/2, -1/2]]` for unary `pawSeed`. -/
noncomputable def pawUnaryInvTranspose : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ :=
  Matrix.of fun p q ↦ match p.2.val, q.2.val with
    | 0, 0 => -1 | 1, 0 => 1 | 1, 2 => 1
    | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | 2, 2 => -1 / 2 | _, _ => 0

theorem pawUnaryInvTranspose_def :
    pawUnaryInvTranspose = Matrix.of fun p q : Fin 1 × Fin 3 ↦ match p.2.val, q.2.val with
      | 0, 0 => -1 | 1, 0 => 1 | 1, 2 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | 2, 2 => -1 / 2
      | _, _ => 0 := by rfl

@[simp] theorem pawUnaryInvTranspose_apply (p q : Fin 1 × Fin 3) :
    pawUnaryInvTranspose p q = match p.2.val, q.2.val with
      | 0, 0 => -1 | 1, 0 => 1 | 1, 2 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2 | 2, 2 => -1 / 2
      | _, _ => 0 := by rfl

/-- Shared `3 × 3` asymptotic covariance `(1/9) • [[0, 0, 0], [0, 1, -1], [0, -1, 1]]` of `Xₙ`
and `Yₙ` in the unary `pawSeed` network. -/
noncomputable def pawUnary3Cov : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun p q : Fin 1 × Fin 3 ↦
    (match p.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0) *
      (match q.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0)

theorem pawUnary3Cov_def :
    pawUnary3Cov = (1 / 9 : ℝ) • Matrix.of fun p q : Fin 1 × Fin 3 ↦
      (match p.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0) *
        (match q.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0) := by rfl

@[simp] theorem pawUnary3Cov_apply (p q : Fin 1 × Fin 3) :
    pawUnary3Cov p q = (1 / 9 : ℝ) *
      ((match p.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0) *
        (match q.2.val with | 1 => (1 : ℝ) | 2 => -1 | _ => 0)) := by
  dsimp only [pawUnary3Cov]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rfl

/-- True `6 × 6` asymptotic covariance `G_true = (1/9) u₆ u₆ᵀ` for `u₆ = (0, 1, -1, 0, -1, 1)` on
`(D_{n,1}, D̂_{n,2}, D̂_{n,3}, D̃_{n,2}, D̃_{n,3}, D_{n,4})`,
with `g_{3,5} = 1/9, g_{3,6} = -1/9`. -/
noncomputable def pawUnaryTrue6Cov : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 3 ↦
    (match p.1.val, p.2.val with
      | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0) *
      (match q.1.val, q.2.val with
        | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0)

theorem pawUnaryTrue6Cov_def :
    pawUnaryTrue6Cov = (1 / 9 : ℝ) • Matrix.of fun p q : Fin 2 × Fin 3 ↦
      (match p.1.val, p.2.val with
        | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0) *
        (match q.1.val, q.2.val with
          | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0) := by rfl

@[simp] theorem pawUnaryTrue6Cov_apply (p q : Fin 2 × Fin 3) :
    pawUnaryTrue6Cov p q = (1 / 9 : ℝ) *
      ((match p.1.val, p.2.val with
        | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0) *
        (match q.1.val, q.2.val with
          | 0, 1 => (1 : ℝ) | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0)) := by
  dsimp only [pawUnaryTrue6Cov]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rfl

private lemma pawSeed_deg_eq (j : Fin pawSeed.numDistinctDegrees) :
    pawSeed.deg j = j.val + 1 := by
  rcases j with ⟨j, hj⟩
  have hj3 : j < 3 := hj
  interval_cases j <;> rfl

/-- Collapse matrix `C_plain` mapping `6`-dim degree vector to
`(D_{n,1}, D_{n,2}, D_{n,3}, D_{n,4})`. -/
def pawPlainCollapseMatrix :
    Matrix (Fin 4) (Fin (1 + 1) × Fin pawSeed.numDistinctDegrees) ℝ :=
  Matrix.of fun d p ↦ if pawSeed.deg p.2 + p.1.val = d.val + 1 then 1 else 0

theorem pawPlainCollapseMatrix_def :
    pawPlainCollapseMatrix =
      Matrix.of fun d : Fin 4 ↦ fun p : Fin (1 + 1) × Fin pawSeed.numDistinctDegrees ↦
        if pawSeed.deg p.2 + p.1.val = d.val + 1 then (1 : ℝ) else 0 := by rfl

@[simp] theorem pawPlainCollapseMatrix_apply (d : Fin 4)
    (p : Fin (1 + 1) × Fin pawSeed.numDistinctDegrees) :
    pawPlainCollapseMatrix d p =
      if pawSeed.deg p.2 + p.1.val = d.val + 1 then 1 else 0 := by rfl

/-- True `4 × 4` asymptotic plain-degree covariance
`(1/9) • [[0, 0, 0, 0], [0, 1, -2, 1], [0, -2, 4, -2], [0, 1, -2, 1]]` for unary `pawSeed`. -/
noncomputable def pawUnaryTruePlainCov : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
    (match r.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0) *
      (match c.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0)

theorem pawUnaryTruePlainCov_def :
    pawUnaryTruePlainCov = (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
      (match r.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0) *
        (match c.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0) := by rfl

@[simp] theorem pawUnaryTruePlainCov_apply (r c : Fin 4) :
    pawUnaryTruePlainCov r c = (1 / 9 : ℝ) *
      ((match r.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0) *
        (match c.val with | 1 => (1 : ℝ) | 2 => -2 | 3 => 1 | _ => 0)) := by
  dsimp only [pawUnaryTruePlainCov]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rfl

/-- Plain multigraph vertex-degree counts `(D_{n,1}, D_{n,2}, D_{n,3}, D_{n,4})` in `h.graph`. -/
noncomputable def pawPlainDegreeCount {n : ℕ} (h : NetworkHistory pawSeed 1 n) : Fin 4 → ℝ :=
  fun d ↦ ((Finset.univ.filter fun u : NetworkVertex pawSeed n ↦
    h.graph.degree u = d.val + 1).card : ℝ)

theorem pawPlainDegreeCount_def {n : ℕ} (h : NetworkHistory pawSeed 1 n) :
    pawPlainDegreeCount h = fun d ↦ ((Finset.univ.filter fun u : NetworkVertex pawSeed n ↦
      h.graph.degree u = d.val + 1).card : ℝ) := by rfl

@[simp] theorem pawPlainDegreeCount_apply {n : ℕ} (h : NetworkHistory pawSeed 1 n) (d : Fin 4) :
    pawPlainDegreeCount h d = ((Finset.univ.filter fun u : NetworkVertex pawSeed n ↦
      h.graph.degree u = d.val + 1).card : ℝ) := by rfl

/-- Printed `6 × 6` covariance at `main.tex:1776`
(with erroneous `g_{3,5} = -1/9, g_{3,6} = 1/9`). -/
noncomputable def pawUnaryPaper6Cov : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
  Matrix.of fun p q : Fin 2 × Fin 3 ↦
    let i := finProdFinEquiv p; let j := finProdFinEquiv q
    if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -1 / 9
    else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then 1 / 9 else pawUnaryTrue6Cov p q

theorem pawUnaryPaper6Cov_def :
    pawUnaryPaper6Cov = Matrix.of fun p q : Fin 2 × Fin 3 ↦
      let i := finProdFinEquiv p; let j := finProdFinEquiv q
      if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -1 / 9
      else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then 1 / 9
      else pawUnaryTrue6Cov p q := by rfl

@[simp] theorem pawUnaryPaper6Cov_apply (p q : Fin 2 × Fin 3) :
    pawUnaryPaper6Cov p q =
      let i := finProdFinEquiv p; let j := finProdFinEquiv q
      if (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) then -1 / 9
      else if (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) then 1 / 9 else pawUnaryTrue6Cov p q := by
  dsimp only [pawUnaryPaper6Cov]; simp only [Matrix.of_apply]

/-- Printed `4 × 4` plain-degree covariance at `main.tex:1814` (erroneous zero `(3,3)`, `(3,4)`). -/
noncomputable def pawUnaryPaper4Cov : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
    match r.val, c.val with
    | 1, 1 => (1 : ℝ) | 1, 2 => -2 | 1, 3 => 1 | 2, 1 => -2 | 3, 1 => 1 | 3, 3 => 1 | _, _ => 0

theorem pawUnaryPaper4Cov_def :
    pawUnaryPaper4Cov = (1 / 9 : ℝ) • Matrix.of fun r c : Fin 4 ↦
      match r.val, c.val with
      | 1, 1 => (1 : ℝ) | 1, 2 => -2 | 1, 3 => 1 | 2, 1 => -2 | 3, 1 => 1 | 3, 3 => 1
      | _, _ => 0 := by rfl

@[simp] theorem pawUnaryPaper4Cov_apply (r c : Fin 4) :
    pawUnaryPaper4Cov r c = (1 / 9 : ℝ) * (match r.val, c.val with
      | 1, 1 => (1 : ℝ) | 1, 2 => -2 | 1, 3 => 1 | 2, 1 => -2 | 3, 1 => 1 | 3, 3 => 1
      | _, _ => 0) := by
  dsimp only [pawUnaryPaper4Cov]; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; rfl

/-- Exact parameters, replacement matrix, `(Aᵀ)⁻¹`, `v₁`, `limitDegreeVec`, `Σ_X`, `Σ_Y`, true
`6 × 6` `G_true`, true `4 × 4` `Σ_plain`, and positive semidefiniteness of `Σ_plain` for unary
`pawSeed` (`m = 1`, Section 5.3). -/
theorem pawSeed_unary_covs :
    balanceFactor (R := ℝ) pawSeed.mult 1 = 2 ∧
      replacementMatrix (R := ℝ) pawSeed.mult pawSeed.hookIdx 1 = pawUnaryReplacement ∧
      replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1 =
        pawUnaryInvTranspose ∧
      principalEigenvector pawSeed.mult pawSeed.hookIdx 1 =
        (fun p ↦ match p.2.val with | 0 => 0 | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0) ∧
      limitDegreeVec pawSeed 1 =
        (fun p ↦ match p.1.val, p.2.val with
          | 0, 0 => 0 | 0, 1 => 4 / 3 | 0, 2 => 2 / 3
          | 1, 0 => 0 | 1, 1 => 2 / 3 | 1, 2 => 1 / 3 | _, _ => 0) ∧
      asymptoticVirtualCov pawSeed 1 (by decide) = pawUnary3Cov ∧
      replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1 *
          asymptoticVirtualCov pawSeed 1 (by decide) *
          (replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1)ᵀ =
        pawUnary3Cov ∧
      asymptoticDegreeCov pawSeed 1 (by decide) = pawUnaryTrue6Cov ∧
      pawPlainCollapseMatrix * asymptoticDegreeCov pawSeed 1 (by decide) *
          pawPlainCollapseMatrixᵀ = pawUnaryTruePlainCov ∧
      pawUnaryTruePlainCov.PosSemidef := by
  have hbal : balanceFactor (R := ℝ) pawSeed.mult 1 = 2 := by
    rw [balanceFactor_unary, pawSeed_tau0]; norm_num
  have hA : replacementMatrix (R := ℝ) pawSeed.mult pawSeed.hookIdx 1 = pawUnaryReplacement := by
    change replacementMatrix (R := ℝ) (![1, 2, 1] : Fin 3 → ℕ) 0 1 = pawUnaryReplacement
    ext ⟨s, r⟩ ⟨t, c⟩; fin_cases s; fin_cases t
    (fin_cases r <;> fin_cases c <;> simp [replacementMatrix_apply, blockH_apply]); norm_num
  have hAinv : replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1 =
      pawUnaryInvTranspose := by
    change replacementMatrixTransposeInv (F := ℝ) (![1, 2, 1] : Fin 3 → ℕ) 0 1 =
      pawUnaryInvTranspose
    ext ⟨s, r⟩ ⟨t, c⟩; fin_cases s; fin_cases t
    (fin_cases r <;> fin_cases c <;>
      simp [replacementMatrixTransposeInv_apply, balanceFactor_def, Fin.sum_univ_three])
    norm_num
  have hv1 : principalEigenvector pawSeed.mult pawSeed.hookIdx 1 =
      (fun p ↦ match p.2.val with | 0 => 0 | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0) := by
    change principalEigenvector (![1, 2, 1] : Fin 3 → ℕ) 0 1 =
      (fun p : Fin 1 × Fin 3 ↦ match p.2.val with | 0 => 0 | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0)
    ext ⟨s, j⟩; fin_cases s
    (fin_cases j <;> simp [principalEigenvector_apply, topSegment_apply, Fin.sum_univ_three])
    all_goals norm_num
  have hlim : limitDegreeVec pawSeed 1 =
      (fun p ↦ match p.1.val, p.2.val with
        | 0, 0 => 0 | 0, 1 => 4 / 3 | 0, 2 => 2 / 3
        | 1, 0 => 0 | 1, 1 => 2 / 3 | 1, 2 => 1 / 3 | _, _ => 0) := by
    ext ⟨s, j⟩; refine Fin.lastCases ?_ ?_ s
    · rw [limitDegreeVec_inactive pawSeed (by decide : 0 < 1), hv1]
      change (match (j : Fin 3).val with | 0 => (0 : ℝ) | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0) = _
      fin_cases j <;> simp
    · intro s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
      rw [limitDegreeVec_active, hbal, hv1]
      change (2 * (match (j : Fin 3).val with
        | 0 => (0 : ℝ) | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0)) / ((1 - 0 : ℕ) : ℝ) = _
      (fin_cases j <;> simp); all_goals norm_num
  have htau3 : 3 ≤ pawSeed.tau0 := by rw [pawSeed_tau0]; decide
  have hrow : ∀ p : Fin 1 × Fin 3, ∑ q : Fin 1 × Fin 3, pawUnary3Cov p q = 0 := by
    intro ⟨s, j⟩; fin_cases s; fin_cases j <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hcol : ∀ q : Fin 1 × Fin 3, ∑ p : Fin 1 × Fin 3, pawUnary3Cov p q = 0 := by
    intro ⟨t, l⟩; fin_cases t; fin_cases l <;>
      simp [Fintype.sum_prod_type, Fin.sum_univ_three]
  have hlyap : (2 : ℝ) • pawUnary3Cov =
      pawUnaryReplacementᵀ * pawUnary3Cov + pawUnary3Cov * pawUnaryReplacement +
        (2 : ℝ) • ProbabilityTheory.urnStepCovMatrix pawUnaryReplacement
          (fun p : Fin 1 × Fin 3 ↦
            match p.2.val with | 0 => 0 | 1 => 2 / 3 | 2 => 1 / 3 | _ => 0) := by
    ext ⟨s, j⟩ ⟨t, l⟩; fin_cases s; fin_cases t
    (fin_cases j <;> fin_cases l <;>
      simp [ProbabilityTheory.urnStepCovMatrix_def, Matrix.mul_apply, Fintype.sum_prod_type,
        Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.vecMulVec_apply])
    all_goals norm_num
  have hSigmaX : asymptoticVirtualCov pawSeed 1 (by decide) = pawUnary3Cov := by
    refine unary_asymptoticVirtualCov_eq pawSeed htau3 pawUnary3Cov hrow hcol ?_
    rw [hbal, hA, hv1]; exact hlyap
  let w3 : Fin 1 × Fin 3 → ℝ := fun p ↦ match p.2.val with | 1 => 1 | 2 => -1 | _ => 0
  have hw3 : pawUnary3Cov = (1 / 9 : ℝ) • Matrix.vecMulVec w3 w3 := by
    ext ⟨sa, ja⟩ ⟨sb, jb⟩; fin_cases sa; fin_cases sb; fin_cases ja <;> fin_cases jb <;>
      simp [w3, Matrix.vecMulVec_apply]
  have hSigmaY3 : pawUnaryInvTranspose * pawUnary3Cov * pawUnaryInvTransposeᵀ = pawUnary3Cov := by
    have hMw : pawUnaryInvTranspose *ᵥ w3 = fun p : Fin 1 × Fin 3 ↦ -w3 p := by
      ext ⟨s, j⟩; fin_cases s
      rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three]
      (fin_cases j <;> simp [w3]); norm_num
    rw [hw3, smul_mul_vecMulVec_mul_transpose, hMw]
    ext ⟨sa, ja⟩ ⟨sb, jb⟩; simp [Matrix.vecMulVec_apply]
  have hSigmaY : replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1 *
      asymptoticVirtualCov pawSeed 1 (by decide) *
      (replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1)ᵀ = pawUnary3Cov := by
    rw [hAinv, hSigmaX]; exact hSigmaY3
  let u6 : Fin 2 × Fin 3 → ℝ := fun p ↦
    match p.1.val, p.2.val with | 0, 1 => 1 | 0, 2 => -1 | 1, 1 => -1 | 1, 2 => 1 | _, _ => 0
  have hu6 : pawUnaryTrue6Cov = (1 / 9 : ℝ) • Matrix.vecMulVec u6 u6 := by
    ext ⟨sa, ja⟩ ⟨sb, jb⟩; fin_cases sa <;> fin_cases ja <;> fin_cases sb <;> fin_cases jb <;>
      simp [u6, Matrix.vecMulVec_apply]
  have hG : asymptoticDegreeCov pawSeed 1 (by decide) = pawUnaryTrue6Cov := by
    rw [asymptoticDegreeCov_def, hSigmaX]
    let DM : Matrix (Fin 2 × Fin 3) (Fin 1 × Fin 3) ℝ := degreeMapMatrix pawSeed 1
    change DM * pawUnary3Cov * DMᵀ = pawUnaryTrue6Cov
    have hDMw : DM *ᵥ w3 = u6 := by
      ext ⟨s, j⟩; refine Fin.lastCases ?_ ?_ s
      · have h' : (DM *ᵥ w3) (Fin.last 1, j) = (pawUnaryInvTranspose *ᵥ w3) (0, j) := by
          dsimp only [DM]; rw [← hAinv]
          exact degreeMapMatrix_mulVec_inactive pawSeed (by decide : 0 < 1) w3 j
        rw [h', Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_one,
          Fin.sum_univ_three]
        (fin_cases j <;> simp [w3, u6]); norm_num
      · intro s; have hs : s = 0 := Subsingleton.elim s 0; subst hs
        have h' : (DM *ᵥ w3) ((0 : Fin 1).castSucc, j) = w3 (0, j) / ((1 - 0 : ℕ) : ℝ) :=
          degreeMapMatrix_mulVec_active pawSeed 1 w3 0 j
        rw [h']; fin_cases j <;> simp [w3, u6]
    rw [hw3, smul_mul_vecMulVec_mul_transpose, hDMw, hu6]
  have hPlain : pawPlainCollapseMatrix * asymptoticDegreeCov pawSeed 1 (by decide) *
      pawPlainCollapseMatrixᵀ = pawUnaryTruePlainCov := by
    let C6 : Matrix (Fin 4) (Fin 2 × Fin 3) ℝ := pawPlainCollapseMatrix
    let AC6 : Matrix (Fin 2 × Fin 3) (Fin 2 × Fin 3) ℝ :=
      asymptoticDegreeCov pawSeed 1 (by decide)
    have hAC6 : AC6 = (1 / 9 : ℝ) • Matrix.vecMulVec u6 u6 := by
      change asymptoticDegreeCov pawSeed 1 (by decide) = _
      rw [hG, hu6]
    have hC6 : ∀ d : Fin 4, ∀ p : Fin 2 × Fin 3,
        C6 d p = if p.2.val + 1 + p.1.val = d.val + 1 then 1 else 0 := by
      intro d p
      change pawPlainCollapseMatrix d (p.1, ⟨p.2.val, p.2.isLt⟩) = _
      rw [pawPlainCollapseMatrix_apply, pawSeed_deg_eq]
    have hCMu : C6 *ᵥ u6 = fun d : Fin 4 ↦
        match d.val with | 1 => 1 | 2 => -2 | 3 => 1 | _ => 0 := by
      ext d; rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
      (fin_cases d <;> simp [Fin.sum_univ_three, hC6, u6]); norm_num
    change C6 * AC6 * C6ᵀ = pawUnaryTruePlainCov
    rw [hAC6, smul_mul_vecMulVec_mul_transpose, hCMu]
    ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.vecMulVec_apply]
  exact ⟨hbal, hA, hAinv, hv1, hlim, hSigmaX, hSigmaY, hG, hPlain, hPlain ▸
    ProbabilityTheory.posSemidef_mul_mul_transpose
      (posSemidef_asymptoticDegreeCov pawSeed (by omega) (by decide)
        (by rw [pawSeed_tau0]; decide))
      _⟩

/-- Pathwise balance and degree identities for unary `pawSeed` (`m = 1`, Section 5.3,
`\label{Eq:Yn1}`--`\label{Eq:Yn3}` and Remark 5.1), including
`D_{n,3} = Y_{n,1} + 2 Y_{n,2} + 1`. -/
theorem pawSeed_unary_pathwise_relations {n : ℕ} (h : NetworkHistory pawSeed 1 n) :
    pawPlainDegreeCount h = pawPlainCollapseMatrix *ᵥ h.hookingState.degreeVec ∧
      h.hookingState.virtualVec (0, 0) = -h.hookingState.drawVec (0, 0) + 1 ∧
      h.hookingState.virtualVec (0, 1) = 2 * h.hookingState.drawVec (0, 0) +
        h.hookingState.drawVec (0, 1) + 2 * h.hookingState.drawVec (0, 2) + 2 ∧
      h.hookingState.virtualVec (0, 2) =
        h.hookingState.drawVec (0, 0) + h.hookingState.drawVec (0, 1) + 1 ∧
      pawPlainDegreeCount h 0 = -h.hookingState.drawVec (0, 0) + 1 ∧
      pawPlainDegreeCount h 1 = 3 * h.hookingState.drawVec (0, 0) +
        h.hookingState.drawVec (0, 1) + 2 * h.hookingState.drawVec (0, 2) + 2 ∧
      pawPlainDegreeCount h 2 =
        h.hookingState.drawVec (0, 0) + 2 * h.hookingState.drawVec (0, 1) + 1 ∧
      pawPlainDegreeCount h 3 = h.hookingState.drawVec (0, 2) ∧
      ∑ d : Fin 4, pawPlainDegreeCount h d = 3 * (n : ℝ) + 4 := by
  have hcol : pawPlainDegreeCount h = pawPlainCollapseMatrix *ᵥ h.hookingState.degreeVec := by
    ext d; rw [pawPlainDegreeCount_apply, h.card_filter_degree_eq, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [pawPlainCollapseMatrix_apply, HookingSeed.admissibleDegree_apply,
      pawSeed_hookDegree, mul_one]
    split_ifs <;> simp
  let xv : Fin 1 × Fin pawSeed.numDistinctDegrees → ℝ := h.hookingState.virtualVec
  let dv : Fin 1 × Fin pawSeed.numDistinctDegrees → ℝ := h.hookingState.drawVec
  let x0 : Fin 1 × Fin pawSeed.numDistinctDegrees → ℝ :=
    (initialState pawSeed.mult 1).virtualVec
  let A : Matrix (Fin 1 × Fin pawSeed.numDistinctDegrees)
      (Fin 1 × Fin pawSeed.numDistinctDegrees) ℝ := pawUnaryReplacement
  have hA_eq : replacementMatrix (R := ℝ) pawSeed.mult pawSeed.hookIdx 1 = A :=
    pawSeed_unary_covs.2.1
  have hbal : xv = Aᵀ *ᵥ dv + x0 := by
    have h0 := h.virtualVec_eq_transpose_mulVec_drawVec_add (by decide : 0 < 1)
    rwa [hA_eq] at h0
  have hA_apply : ∀ p q : Fin 1 × Fin pawSeed.numDistinctDegrees,
      A p q = match p.2.val, q.2.val with
        | 0, 0 => -1 | 0, 1 => 2 | 0, 2 => 1
        | 1, 1 => 1 | 1, 2 => 1 | 2, 1 => 2 | _, _ => 0 :=
    fun p q ↦ pawUnaryReplacement_apply (p.1, ⟨p.2.val, p.2.isLt⟩) (q.1, ⟨q.2.val, q.2.isLt⟩)
  have hrow : ∀ j : Fin pawSeed.numDistinctDegrees, (Aᵀ *ᵥ dv) (0, j) = match j.val with
      | 0 => -dv (0, 0) | 1 => 2 * dv (0, 0) + dv (0, 1) + 2 * dv (0, 2)
      | 2 => dv (0, 0) + dv (0, 1) | _ => 0 := fun ⟨j, hj⟩ ↦ by
    have hj3 : j < 3 := hj
    rw [Matrix.mulVec, dotProduct, sum_fin3_paw]
    interval_cases j <;>
      · simp only [Matrix.transpose_apply, hA_apply, Fin.val_zero,
          show (1 : Fin pawSeed.numDistinctDegrees).val = 1 by rfl,
          show (2 : Fin pawSeed.numDistinctDegrees).val = 2 by rfl]
        ring
  have hinit0 : x0 (0, 0) = 1 := by
    dsimp only [x0]; rw [initialState_virtualVec]
    norm_num [show pawSeed.mult 0 = 1 from by rw [pawSeed_mult]; rfl]
  have hinit1 : x0 (0, 1) = 2 := by
    dsimp only [x0]; rw [initialState_virtualVec]
    norm_num [show pawSeed.mult 1 = 2 from by rw [pawSeed_mult]; rfl]
  have hinit2 : x0 (0, 2) = 1 := by
    dsimp only [x0]; rw [initialState_virtualVec]
    norm_num [show pawSeed.mult 2 = 1 from by rw [pawSeed_mult]; rfl]
  have hX1 : xv (0, 0) = -dv (0, 0) + 1 := by
    have he := congrFun hbal (0, 0); rw [Pi.add_apply, hrow 0, hinit0] at he; exact he
  have hX2 : xv (0, 1) = 2 * dv (0, 0) + dv (0, 1) + 2 * dv (0, 2) + 2 := by
    have he := congrFun hbal (0, 1); rw [Pi.add_apply, hrow 1, hinit1] at he; exact he
  have hX3 : xv (0, 2) = dv (0, 0) + dv (0, 1) + 1 := by
    have he := congrFun hbal (0, 2); rw [Pi.add_apply, hrow 2, hinit2] at he; exact he
  have hsub : (⟨1 - 1, Nat.sub_lt (by decide : 0 < 1) zero_lt_one⟩ : Fin 1) = 0 := by decide
  have hin : ∀ j : Fin pawSeed.numDistinctDegrees,
      h.hookingState.inactiveCount j = h.hookingState.drawCount 0 j := fun j ↦ by
    simpa [hsub] using h.inactiveCount_eq_drawCount (by decide : 0 < 1) j
  have hact : ∀ j : Fin pawSeed.numDistinctDegrees,
      h.hookingState.degreeVec ((0 : Fin 1).castSucc, j) =
        h.hookingState.virtualVec (0, j) := fun j ↦ by
    rw [HookingState.degreeVec_active, HookingState.virtualVec_apply, Fin.val_zero, tsub_zero,
      Nat.cast_one, one_mul]
  have hinact : ∀ j : Fin pawSeed.numDistinctDegrees,
      h.hookingState.degreeVec (Fin.last 1, j) = h.hookingState.drawVec (0, j) := fun j ↦ by
    rw [HookingState.degreeVec_inactive, hin j, HookingState.drawVec_apply]
  have hp : ∀ d : Fin 4, pawPlainDegreeCount h d = match d.val with
      | 0 => h.hookingState.degreeVec (0, 0)
      | 1 => h.hookingState.degreeVec (0, 1) + h.hookingState.degreeVec (1, 0)
      | 2 => h.hookingState.degreeVec (0, 2) + h.hookingState.degreeVec (1, 1)
      | 3 => h.hookingState.degreeVec (1, 2) | _ => 0 := fun d ↦ by
    rw [hcol, Matrix.mulVec, dotProduct, sum_prod_paw]
    fin_cases d <;>
      · simp only [pawPlainCollapseMatrix_apply, pawSeed_deg_eq, Fin.val_zero, Fin.val_one,
          show (2 : Fin pawSeed.numDistinctDegrees).val = 2 by rfl]
        norm_num
  have hD0 : pawPlainDegreeCount h 0 = -dv (0, 0) + 1 := by
    have h0 := hp 0
    change pawPlainDegreeCount h 0 = h.hookingState.degreeVec ((0 : Fin 1).castSucc, 0) at h0
    rw [h0, hact 0]; exact hX1
  have hD1 : pawPlainDegreeCount h 1 = 3 * dv (0, 0) + dv (0, 1) + 2 * dv (0, 2) + 2 := by
    have h1 := hp 1
    change pawPlainDegreeCount h 1 =
      h.hookingState.degreeVec ((0 : Fin 1).castSucc, 1) +
        h.hookingState.degreeVec (Fin.last 1, 0) at h1
    rw [h1, hact 1, hinact 0]; dsimp only [xv, dv] at hX2 ⊢; rw [hX2]; ring
  have hD2 : pawPlainDegreeCount h 2 = dv (0, 0) + 2 * dv (0, 1) + 1 := by
    have h2 := hp 2
    change pawPlainDegreeCount h 2 =
      h.hookingState.degreeVec ((0 : Fin 1).castSucc, 2) +
        h.hookingState.degreeVec (Fin.last 1, 1) at h2
    rw [h2, hact 2, hinact 1]; dsimp only [xv, dv] at hX3 ⊢; rw [hX3]; ring
  have hD3 : pawPlainDegreeCount h 3 = dv (0, 2) := by
    have h3 := hp 3
    change pawPlainDegreeCount h 3 = h.hookingState.degreeVec (Fin.last 1, 2) at h3
    rw [h3, hinact 2]
  have htot : ∑ d : Fin 4, pawPlainDegreeCount h d = 3 * (n : ℝ) + 4 := by
    have hv := (h.toValidHookingTrajectory (by decide : 0 < 1)).totalVertices_eq
      pawSeed.mult_pos (by decide : 0 < 1) (Fin.last n)
    rw [NetworkHistory.toValidHookingTrajectory_state_last, ← pawSeed.tau0_def,
      pawSeed_tau0] at hv
    have hsum_deg := ValidHookingTrajectory.sum_degreeVec_eq_totalVertices h.hookingState
    rw [hv] at hsum_deg
    have hs4 : ∑ d : Fin 4, pawPlainDegreeCount h d = ∑ p, h.hookingState.degreeVec p := by
      rw [Fin.sum_univ_four, hp 0, hp 1, hp 2, hp 3, sum_prod_paw]
      simp only [Fin.val_zero, Fin.val_one,
        show (2 : Fin 4).val = 2 by rfl, show (3 : Fin 4).val = 3 by rfl]
      ring
    rw [hs4, hsum_deg]; simp only [Fin.val_last]; push_cast; ring
  exact ⟨hcol, hX1, hX2, hX3, hD0, hD1, hD2, hD3, htot⟩

/-- `6`-component degree SLLN and CLT (`pawUnaryTrue6Cov`), plus cumulative draw vector `Yₙ` CLT
(`Σ_Y = pawUnary3Cov`), in the unary `pawSeed` network (`m = 1`). -/
theorem pawSeed_unary_6d_and_draw_slln_clt :
    (∀ᵐ ω ∂hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • (ω n).hookingState.degreeVec) atTop
        (𝓝 (limitDegreeVec pawSeed 1))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p : Fin 2 × Fin 3 ↦
          (ω n).hookingState.degreeVec p - (n : ℝ) * limitDegreeVec pawSeed 1 p))
      atTop (id : EuclideanSpace ℝ (Fin 2 × Fin 3) → _)
      (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1))
      (multivariateGaussian 0 pawUnaryTrue6Cov) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p : Fin 1 × Fin 3 ↦
          (ω n).hookingState.drawVec p -
            (n : ℝ) * principalEigenvector pawSeed.mult pawSeed.hookIdx 1 p))
      atTop (id : EuclideanSpace ℝ (Fin 1 × Fin 3) → _)
      (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1))
      (multivariateGaussian 0 pawUnary3Cov) := by
  let P := hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1)
  have htau2 : 2 ≤ pawSeed.tau0 := by rw [pawSeed_tau0]; decide
  have hne : ¬ (1 = 1 ∧ pawSeed.tau0 = 2) := by rw [pawSeed_tau0]; decide
  have hlam : balanceFactor (R := ℝ) pawSeed.mult 1 ≠ 0 := by rw [pawSeed_unary_covs.1]; norm_num
  have h6 := pawSeed_unary_slln_and_clt
  refine ⟨h6.2.2.2.2.1, ?_, ?_⟩
  · have h6clt := h6.2.2.2.2.2
    rw [pawSeed_unary_covs.2.2.2.2.2.2.2.1] at h6clt
    exact h6clt
  let Minv : Matrix (Fin 1 × Fin 3) (Fin 1 × Fin pawSeed.numDistinctDegrees) ℝ :=
    replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1
  let θ := balanceFactor (R := ℝ) pawSeed.mult 1
  let v₁ := principalEigenvector pawSeed.mult pawSeed.hookIdx 1
  have hcov_Y : Minv * asymptoticVirtualCov pawSeed 1 (by decide) * Minvᵀ = pawUnary3Cov :=
    pawSeed_unary_covs.2.2.2.2.2.2.1
  have hlin : TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p ↦
          (ω n).hookingState.virtualVec p - (n : ℝ) * θ * v₁ p)))
      atTop (id : EuclideanSpace ℝ (Fin 1 × Fin 3) → _) (fun _ ↦ P)
      (multivariateGaussian 0 pawUnary3Cov) :=
    ProbabilityTheory.tendstoInDistribution_matrix_multivariateGaussian_of_tendsto_ae
      (posSemidef_asymptoticVirtualCov pawSeed htau2 (by decide) hne)
      (tendstoInDistribution_inv_sqrt_sub_virtualVec pawSeed htau2 (by decide) hne)
      HasLaw.id (fun _ ↦ aemeasurable_const)
      (ae_of_all _ fun _ ↦ tendsto_const_nhds)
      (show HasLaw (id : EuclideanSpace ℝ (Fin 1 × Fin 3) → _)
          (multivariateGaussian 0 (Minv * asymptoticVirtualCov pawSeed 1 (by decide) * Minvᵀ))
          (multivariateGaussian 0 pawUnary3Cov) from by
        rw [hcov_Y]; exact HasLaw.id)
  let Y : ℕ → NetworkSampleSpace pawSeed 1 → EuclideanSpace ℝ (Fin 1 × Fin 3) := fun n ω ↦
    (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p : Fin 1 × Fin 3 ↦
      (ω n).hookingState.drawVec p -
        (n : ℝ) * principalEigenvector pawSeed.mult pawSeed.hookIdx 1 p)
  have hYm : ∀ n, AEMeasurable (Y n) P := fun n ↦ ((Measurable.of_discrete
    (f := fun h : NetworkHistory pawSeed 1 n ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun p : Fin 1 × Fin 3 ↦
        h.hookingState.drawVec p -
          (n : ℝ) * principalEigenvector pawSeed.mult pawSeed.hookIdx 1 p))).comp
      (measurable_pi_apply n)).aemeasurable
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin hYm fun ε hε ↦ ?_
  have hdiff : ∀ n ω, Y n ω -
      Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
        (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q)) =
      -((Real.sqrt n)⁻¹ • WithLp.toLp 2 (Minv *ᵥ (initialState pawSeed.mult 1).virtualVec)) :=
    fun n ω ↦ by
      ext p
      have heig : ∀ q : Fin 1 × Fin 3, (Minv *ᵥ (θ • v₁)) q = v₁ q := fun q ↦ by
        have h0 : replacementMatrixTransposeInv (F := ℝ) pawSeed.mult pawSeed.hookIdx 1 *ᵥ
            (θ • v₁) = v₁ := by
          dsimp only [θ, v₁]
          rw [← replacementMatrix_transpose_mulVec_principalEigenvector pawSeed.mult pawSeed.hookIdx
            (by decide) (pawSeed.tau0_def ▸ htau2), Matrix.mulVec_mulVec,
            inv_mul_replacementMatrix_transpose pawSeed.mult pawSeed.hookIdx hlam (by decide),
            Matrix.one_mulVec]
        exact congrFun h0 q
      have hsub : (Minv *ᵥ fun q ↦ (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) p =
          (Minv *ᵥ (ω n).hookingState.virtualVec) p - (n : ℝ) * v₁ p := by
        rw [show (fun q ↦ (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) =
          (ω n).hookingState.virtualVec - (n : ℝ) • (θ • v₁) by ext q; simp [mul_assoc],
          Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heig p]
      have hlp :
          (Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
            (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))).ofLp p =
          (Real.sqrt n)⁻¹ * ((Minv *ᵥ fun q ↦
            (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q) p) := by
        rw [map_smul, PiLp.smul_apply, smul_eq_mul]; rfl
      have hdraw_p : (ω n).hookingState.drawVec p =
          (Minv *ᵥ ((ω n).hookingState.virtualVec -
            (initialState pawSeed.mult 1).virtualVec)) p :=
        congrFun (drawVec_eq_inv_mulVec_virtualVec_sub (ω n) (by decide) hlam) p
      simp only [Y, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hlp, hdraw_p, Matrix.mulVec_sub, Pi.sub_apply, hsub]
      change (Real.sqrt n)⁻¹ * (_ - (n : ℝ) * v₁ p) - _ = _
      ring
  have hlim0 : Tendsto (fun n : ℕ ↦
      -((Real.sqrt n)⁻¹ • WithLp.toLp 2 (Minv *ᵥ (initialState pawSeed.mult 1).virtualVec)))
      atTop (𝓝 0) := by
    have hinv := (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h0 := (hinv.smul_const
      (WithLp.toLp 2 (Minv *ᵥ (initialState pawSeed.mult 1).virtualVec))).neg
    rwa [zero_smul, neg_zero] at h0
  have hdiff_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦
      Y n ω - Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
        (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun ω ↦ by
      have hfn : (fun n : ℕ ↦
          Y n ω - Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
            (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) =
          fun n : ℕ ↦ -((Real.sqrt n)⁻¹ •
            WithLp.toLp 2 (Minv *ᵥ (initialState pawSeed.mult 1).virtualVec)) :=
        funext fun n ↦ hdiff n ω
      rw [hfn]; exact hlim0
  have hdiff_meas : ∀ n : ℕ, AEMeasurable (fun ω ↦
      Y n ω - Minv.toEuclideanLin ((Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun q ↦
        (ω n).hookingState.virtualVec q - (n : ℝ) * θ * v₁ q))) P :=
    fun n ↦ (hYm n).sub (hlin.forall_aemeasurable n)
  have hdist := tendsto_measureReal_dist_ge_of_tendsto_ae hdiff_meas hdiff_ae hε
  refine hdist.congr' (Filter.Eventually.of_forall fun n ↦ congrArg P.real ?_)
  ext ω; simp only [Y, Set.mem_ofPred_eq, dist_eq_norm, sub_zero]

/-- `4`-component plain-degree SLLN, `4 × 4` Gaussian CLT (`pawUnaryTruePlainCov`), and `1`D
non-degenerate `gaussianReal 0 (4/9)` CLT for `D_{n,3}` in unary `pawSeed`. -/
theorem pawSeed_unary_plain_slln_and_clt :
    (∀ᵐ ω ∂hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1),
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ • pawPlainDegreeCount (ω n)) atTop
        (𝓝 ((1 / 3 : ℝ) • ![0, 4, 4, 1]))) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦
          pawPlainDegreeCount (ω n) d - (n : ℝ) * (((1 / 3 : ℝ) • ![0, 4, 4, 1]) d)))
      atTop (id : EuclideanSpace ℝ (Fin 4) → _)
      (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1))
      (multivariateGaussian 0 pawUnaryTruePlainCov) ∧
    TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        (Real.sqrt n)⁻¹ * (pawPlainDegreeCount (ω n) 2 - (n : ℝ) * (4 / 3)))
      atTop (id : ℝ → ℝ)
      (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1))
      (gaussianReal 0 (4 / 9 : ℝ≥0)) := by
  let P := hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide) (by decide : 0 < 1)
  have htau3 : 3 ≤ pawSeed.tau0 := by rw [pawSeed_tau0]; decide
  have hlim :
      pawPlainCollapseMatrix *ᵥ limitDegreeVec pawSeed 1 = (1 / 3 : ℝ) • ![0, 4, 4, 1] := by
    ext d; rw [Matrix.mulVec, dotProduct, sum_prod_paw, pawSeed_unary_covs.2.2.2.2.1]
    fin_cases d <;>
      · simp only [pawPlainCollapseMatrix_apply, pawSeed_deg_eq, Fin.val_zero, Fin.val_one,
          show (2 : Fin pawSeed.numDistinctDegrees).val = 2 by rfl, Pi.smul_apply, smul_eq_mul]
        norm_num
  obtain ⟨hslln, h4clt⟩ := unary_plain_slln_and_clt_of_collapse pawSeed htau3
    (@pawPlainDegreeCount) pawPlainCollapseMatrix
    (fun h ↦ (pawSeed_unary_pathwise_relations h).1) _ hlim pawUnaryTruePlainCov
    pawSeed_unary_covs.2.2.2.2.2.2.2.2.1
  have hmeas : ∀ n : ℕ, AEMeasurable (fun ω : NetworkSampleSpace pawSeed 1 ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦
        pawPlainDegreeCount (ω n) d - (n : ℝ) * (((1 / 3 : ℝ) • ![0, 4, 4, 1]) d))) P :=
    fun n ↦ ((Measurable.of_discrete (f := fun h : NetworkHistory pawSeed 1 n ↦
      (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦
        pawPlainDegreeCount h d - (n : ℝ) * (((1 / 3 : ℝ) • ![0, 4, 4, 1]) d)))).comp
      (measurable_pi_apply n)).aemeasurable
  let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (Pi.single 2 (1 : ℝ))
  have hpsd : pawUnaryTruePlainCov.PosSemidef := pawSeed_unary_covs.2.2.2.2.2.2.2.2.2
  have h1d := (ProbabilityTheory.tendstoInDistribution_multivariateGaussian_iff
    hpsd hmeas HasLaw.id).mp h4clt u
  have h1d_eq : ∀ n : ℕ, (fun ω : NetworkSampleSpace pawSeed 1 ↦
      ⟪(Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun d : Fin 4 ↦
        pawPlainDegreeCount (ω n) d - (n : ℝ) * (((1 / 3 : ℝ) • ![0, 4, 4, 1]) d)), u⟫) =
      fun ω : NetworkSampleSpace pawSeed 1 ↦
        (Real.sqrt n)⁻¹ * (pawPlainDegreeCount (ω n) 2 - (n : ℝ) * (4 / 3)) := fun n ↦ by
    ext ω; rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    simp only [u, PiLp.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single 2 (fun d _ hd ↦ by simp [hd]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have h43 : (((1 / 3 : ℝ) • ![0, 4, 4, 1] : Fin 4 → ℝ) 2) = 4 / 3 := by
      rw [Pi.smul_apply, smul_eq_mul]; norm_num
    simp only [↓reduceIte, h43]; ring
  have hvar_coe : u.ofLp ⬝ᵥ pawUnaryTruePlainCov.mulVec u.ofLp = 4 / 9 := by
    simp only [u, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Finset.sum_eq_single 2 (fun d _ hd ↦ by simp [hd]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single 2 (fun d _ hd ↦ by simp [hd]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [pawUnaryTruePlainCov_apply]; norm_num
  have h1d' : TendstoInDistribution
      (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
        (Real.sqrt n)⁻¹ * (pawPlainDegreeCount (ω n) 2 - (n : ℝ) * (4 / 3)))
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 (4 / 9 : ℝ≥0)) :=
    { forall_aemeasurable := fun i ↦ by rw [← h1d_eq i]; exact h1d.forall_aemeasurable i
      aemeasurable_limit := aemeasurable_id
      tendsto := by
        have ht := h1d.tendsto
        simp_rw [h1d_eq] at ht
        convert ht using 1
        refine congrArg nhds (Subtype.ext ?_)
        dsimp only
        rw [inner_zero_left]
        congr 2
        apply NNReal.coe_injective
        change ((4 / 9 : ℝ≥0) : ℝ) = u.ofLp ⬝ᵥ pawUnaryTruePlainCov *ᵥ u.ofLp
        rw [hvar_coe]; norm_num }
  exact ⟨hslln, h4clt, h1d'⟩

/-- Disproof of the uncentered CLT display at `main.tex:1805` (missing factor `n` before
`(1/3) • (0, 4, 4, 1)`) for unary `pawSeed`. -/
theorem pawSeed_unary_clt_uncentered_disproof (c : EuclideanSpace ℝ (Fin 4))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → EuclideanSpace ℝ (Fin 4)} :
    ¬ TendstoInDistribution
        (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
          (Real.sqrt n)⁻¹ • (WithLp.toLp 2 (pawPlainDegreeCount (ω n)) - c))
        atTop Z
        (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide)
          (by decide : 0 < 1))
        P' := by
  have hne : ((1 / 3 : ℝ) • ![0, 4, 4, 1] : Fin 4 → ℝ) ≠ 0 := fun h0 ↦ by
    have h1 : (((1 / 3 : ℝ) • ![0, 4, 4, 1] : Fin 4 → ℝ) 1) = 0 := congrFun h0 1
    norm_num at h1
  exact uncentered_clt_disproof_general pawSeed (by rw [pawSeed_tau0]; decide)
    (by decide : 0 < 1) (@pawPlainDegreeCount) ((1 / 3 : ℝ) • ![0, 4, 4, 1]) hne
    pawSeed_unary_plain_slln_and_clt.1 c

/-- Disproof of the printed `6 × 6` covariance at `main.tex:1776` (`g_{3,5} = -1/9`,
`g_{3,6} = 1/9`): not positive semidefinite (witnessed by `u = (0, 1, 1, 0, 1, 0)`). -/
theorem pawSeed_printed_6x6_not_posSemidef : ¬ pawUnaryPaper6Cov.PosSemidef := by
  intro hpsd
  let u : Fin 2 × Fin 3 → ℝ := fun p ↦ if p = (0, 1) ∨ p = (0, 2) ∨ p = (1, 1) then 1 else 0
  have hnn := hpsd.dotProduct_mulVec_nonneg u
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_three, u, pawUnaryPaper6Cov_apply, pawUnaryTrue6Cov_apply, finProdFinEquiv] at hnn
  norm_num at hnn

/-- Disproof of the printed `4 × 4` plain-degree covariance at `main.tex:1814`: not positive
semidefinite (witnessed by `u = (0, 1, 1, 0)`). -/
theorem pawSeed_printed_4x4_not_posSemidef : ¬ pawUnaryPaper4Cov.PosSemidef := by
  intro hpsd
  have hnn := hpsd.dotProduct_mulVec_nonneg ![0, 1, 1, 0]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_four, pawUnaryPaper4Cov_apply]
    at hnn
  norm_num at hnn

/-- Disproof of Remark 5.1 (`main.tex:1820--1826`): `D_{n,3} = Y_{n,1} + 2 Y_{n,2} + 1`
pathwise, true asymptotic variance `4 / 9 ≠ 0`, and non-convergence to `gaussianReal 0 0`. -/
theorem pawSeed_remark51_disproof :
    (∀ (n : ℕ) (h : NetworkHistory pawSeed 1 n),
      pawPlainDegreeCount h 2 =
        h.hookingState.drawVec (0, 0) + 2 * h.hookingState.drawVec (0, 1) + 1) ∧
      pawUnaryTruePlainCov 2 2 = 4 / 9 ∧ (4 / 9 : ℝ) ≠ 0 ∧
      ¬ TendstoInDistribution
          (fun (n : ℕ) (ω : NetworkSampleSpace pawSeed 1) ↦
            (Real.sqrt n)⁻¹ * (pawPlainDegreeCount (ω n) 2 - (n : ℝ) * (4 / 3)))
          atTop (id : ℝ → ℝ)
          (fun _ ↦ hookingNetworkMeasure pawSeed (by rw [pawSeed_tau0]; decide)
            (by decide : 0 < 1))
          (gaussianReal 0 0) := by
  refine ⟨fun n h ↦ (pawSeed_unary_pathwise_relations h).2.2.2.2.2.2.1, ?_, by norm_num, ?_⟩
  · simp [pawUnaryTruePlainCov_apply]; norm_num
  · intro hdeg
    have hpm := tendsto_nhds_unique pawSeed_unary_plain_slln_and_clt.2.2.tendsto hdeg.tendsto
    have hm : gaussianReal 0 (4 / 9 : ℝ≥0) = gaussianReal 0 0 := by
      have h' : (gaussianReal 0 (4 / 9 : ℝ≥0)).map id = (gaussianReal 0 0).map id :=
        congrArg (fun (ν : ProbabilityMeasure ℝ) ↦ (ν : Measure ℝ)) hpm
      simpa only [Measure.map_id] using h'
    rw [ProbabilityTheory.gaussianReal_ext_iff] at hm
    have h0 : ((4 / 9 : ℝ≥0) : ℝ) = 0 := congrArg NNReal.toReal hm.2
    norm_num at h0

end PawUnary

end Papers.arxiv_2308_03857
