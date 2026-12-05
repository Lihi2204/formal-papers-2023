module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v1), https://arxiv.org/abs/2303.05607v1, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.PredictorCorrector
public import PaperLib.Statistics.Asymptotic.MEstimator

import PaperLib.Optimization.NonlinearProgramming.FritzJohn
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Predictor–Corrector Uniform Accuracy Bounds and Active-Set Stability

Formalization of Theorem 3 (`thm:MaxD2`, `Eq:Errorbound`), empirical least-squares M-estimation
consistency (`Eq:LSE`), path-following chaining, and active-set preservation remarks from Section
II.C of `arXiv:2303.05607v1`:

1. **Uniform accuracy bound (`thm:MaxD2`, `Eq:Errorbound`)**:
   - Deterministic sublevel bound `predictorCorrector_sublevel_error_bound` independent of `‖Δp‖`
     and `R_i`.
   - Quantitative linear scaling `localKKTRadius_le_mul_eps` (`r_loc(p) ≤ C * ε_tol`) and
     vanishing-tolerance limit `tendsto_localKKTRadius_zero` via
     `Optimization.NonlinearProgram.exists_local_kkt_error_bound_of_ssosc`.
   - Asymptotic in-probability policy error bounds `predictorCorrector_policy_error_in_prob` and
     `predictorCorrector_policy_error_in_prob_le` for consistent parameter estimators, and the
     M-estimation LSE consistency bridge `predictorCorrector_policy_error_of_wellSeparated_lse`
     via `ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer`.
2. **Path-following chaining and active-set preservation remarks**:
   - `chaining_sublevel_bound` for warm-started corrector sequences.
   - `activeSet_preserved_of_norm_sub_lt` and `activeFinset_eq_of_norm_sub_lt` for multiplier and
     inactive-slack stability margins.

## Main declarations

- `Papers.arxiv_2303_05607.predictorCorrector_sublevel_error_bound`,
  `Papers.arxiv_2303_05607.localKKTRadius_le_mul_eps`,
  `Papers.arxiv_2303_05607.tendsto_localKKTRadius_zero`,
  `Papers.arxiv_2303_05607.predictorCorrector_policy_error_in_prob`,
  `Papers.arxiv_2303_05607.predictorCorrector_policy_error_in_prob_le`,
  `Papers.arxiv_2303_05607.predictorCorrector_policy_error_of_wellSeparated_lse`.
- `Papers.arxiv_2303_05607.chaining_sublevel_bound`,
  `Papers.arxiv_2303_05607.activeSet_preserved_of_norm_sub_lt`,
  `Papers.arxiv_2303_05607.activeFinset_eq_of_norm_sub_lt`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v1`,
lines 431–459):
- `\label{thm:MaxD2}`, `\label{Eq:LSE}`:
  `predictorCorrector_sublevel_error_bound`, `localKKTRadius_le_mul_eps`,
  `tendsto_localKKTRadius_zero`, `predictorCorrector_policy_error_in_prob`,
  `predictorCorrector_policy_error_in_prob_le`,
  `predictorCorrector_policy_error_of_wellSeparated_lse`.
- Remarks (`Augmented samples` & `Active constraint set`, lines 452–458):
  `chaining_sublevel_bound`, `activeSet_preserved_of_norm_sub_lt`, `activeFinset_eq_of_norm_sub_lt`.

## Formalization notes

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for mathematical notes on
statement conditions in `arXiv:2303.05607v1`.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. Uniform Accuracy Bound (`thm:MaxD2`, `Eq:Errorbound`) -/

section Theorem3
variable {n_w n_p n_c n_g : ℕ}

/-- Deterministic sublevel error bound (`thm:MaxD2`, `Eq:Errorbound`): any predictor–corrector
iterate `sHat ∈ localKKTSublevelSet P A p sCenter δ ε_tol` satisfies
`‖sHat - sStar‖ ≤ localKKTRadius P A p sStar sCenter δ ε_tol` and
`‖π.extractActiveAction sHat - π.extractActiveAction sStar‖ ≤`
`localKKTRadius P A p sStar sCenter δ ε_tol`, independent of `‖Δp‖` or `R_i`. -/
theorem predictorCorrector_sublevel_error_bound {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    {sStar sCenter sHat : ActiveState n_w n_c A} {δ ε_tol : ℝ}
    (hsHat : sHat ∈ localKKTSublevelSet P A p sCenter δ ε_tol) :
    ‖sHat - sStar‖ ≤ localKKTRadius P A p sStar sCenter δ ε_tol ∧
      ‖π.extractActiveAction sHat - π.extractActiveAction sStar‖ ≤
        localKKTRadius P A p sStar sCenter δ ε_tol := by
  have hstate : ‖sHat - sStar‖ ≤ localKKTRadius P A p sStar sCenter δ ε_tol :=
    norm_sub_le_localKKTRadius P A p hsHat
  exact ⟨hstate, (π.norm_extractActiveAction_sub_le sHat sStar).trans hstate⟩

private lemma norm_activeState_le_sum_components {A : Finset (Fin n_g)}
    (v : ActiveState n_w n_c A) :
    ‖v‖ ≤ (1 + (n_c : ℝ) + (n_g : ℝ)) * (‖stateW v‖ + ‖stateLam v‖ + ‖stateMu v‖) := by
  have hw : 0 ≤ ‖stateW v‖ := norm_nonneg _
  have hlam : 0 ≤ ‖stateLam v‖ := norm_nonneg _
  have hmu : 0 ≤ ‖stateMu v‖ := norm_nonneg _
  have hnc : (0 : ℝ) ≤ n_c := Nat.cast_nonneg _
  have hng : (0 : ℝ) ≤ n_g := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hsumW : ∑ r : Fin n_w, ‖v.ofLp (Sum.inl r)‖ ^ 2 = ‖stateW v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hsumLam : ∑ i : Fin n_c, ‖v.ofLp (Sum.inr (Sum.inl i))‖ ^ 2 ≤
      (n_c : ℝ) * ‖stateLam v‖ ^ 2 := by
    have h1 : ∑ i : Fin n_c, ‖v.ofLp (Sum.inr (Sum.inl i))‖ ^ 2 ≤
        ∑ _i : Fin n_c, ‖stateLam v‖ ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (stateLam v) i) 2
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hsumMu : ∑ j : {j : Fin n_g // j ∈ A}, ‖v.ofLp (Sum.inr (Sum.inr j))‖ ^ 2 ≤
      (n_g : ℝ) * ‖stateMu v‖ ^ 2 := by
    have h1 : ∑ j : {j : Fin n_g // j ∈ A}, ‖v.ofLp (Sum.inr (Sum.inr j))‖ ^ 2 ≤
        ∑ _j : {j : Fin n_g // j ∈ A}, ‖stateMu v‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hj : stateMu v j.1 = v.ofLp (Sum.inr (Sum.inr j)) := stateMu_mem v j.2
      rw [← hj]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (stateMu v) j.1) 2
    have hcard : (A.card : ℝ) ≤ (n_g : ℝ) := by
      simpa using (Nat.cast_le (α := ℝ).mpr (Finset.card_le_univ A))
    calc ∑ j : {j : Fin n_g // j ∈ A}, ‖v.ofLp (Sum.inr (Sum.inr j))‖ ^ 2
        ≤ (A.card : ℝ) * ‖stateMu v‖ ^ 2 := by
          simpa [Finset.sum_const, nsmul_eq_mul] using h1
      _ ≤ (n_g : ℝ) * ‖stateMu v‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
  have hsum3 : ∑ r : Fin n_w, ‖v.ofLp (Sum.inl r)‖ ^ 2 +
      (∑ i : Fin n_c, ‖v.ofLp (Sum.inr (Sum.inl i))‖ ^ 2 +
        ∑ j : {j : Fin n_g // j ∈ A}, ‖v.ofLp (Sum.inr (Sum.inr j))‖ ^ 2) ≤
      ‖stateW v‖ ^ 2 + (n_c : ℝ) * ‖stateLam v‖ ^ 2 + (n_g : ℝ) * ‖stateMu v‖ ^ 2 := by
    linarith [hsumW, hsumLam, hsumMu]
  refine hsum3.trans ?_
  set S : ℝ := ‖stateW v‖ + ‖stateLam v‖ + ‖stateMu v‖
  have hS0 : 0 ≤ S := by positivity
  have hwS : ‖stateW v‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hw (by linarith) 2
  have hlamS : ‖stateLam v‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hlam (by linarith) 2
  have hmuS : ‖stateMu v‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hmu (by linarith) 2
  calc ‖stateW v‖ ^ 2 + (n_c : ℝ) * ‖stateLam v‖ ^ 2 + (n_g : ℝ) * ‖stateMu v‖ ^ 2
      ≤ S ^ 2 + (n_c : ℝ) * S ^ 2 + (n_g : ℝ) * S ^ 2 := by
        gcongr
    _ = (1 + (n_c : ℝ) + (n_g : ℝ)) * S ^ 2 := by ring
    _ ≤ (1 + (n_c : ℝ) + (n_g : ℝ)) ^ 2 * S ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg S)
    _ = ((1 + (n_c : ℝ) + (n_g : ℝ)) * S) ^ 2 := by ring

private lemma toNonlinearProgram_kktResidual_le_norm_compactKKTMap
    (P : ParametricNLP n_w n_p n_c n_g) (p : EuclideanSpace ℝ (Fin n_p))
    {A : Finset (Fin n_g)} (s : ActiveState n_w n_c A)
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW s))
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW s))
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW s))
    (hmu_nonneg : ∀ j ∈ A, 0 ≤ stateMu s j)
    (hineq_nonpos : ∀ j ∉ A, P.ineqCon j (stateW s) p ≤ 0) :
    (P.toNonlinearProgram p).kktResidual (stateW s) (-stateLam s) (stateMu s) ≤
      (1 + (n_c : ℝ) + (n_g : ℝ)) * ‖compactKKTMap P A s p‖ := by
  set φ := compactKKTMap P A s p
  have hφ : 0 ≤ ‖φ‖ := norm_nonneg _
  rw [Optimization.NonlinearProgram.kktResidual_def]
  have hterm1 : ‖fderiv ℝ ((P.toNonlinearProgram p).obj) (stateW s) -
      (∑ i, (-stateLam s i) • fderiv ℝ ((P.toNonlinearProgram p).eqCon i) (stateW s)) -
      (∑ j, stateMu s j • fderiv ℝ ((P.toNonlinearProgram p).ineqCon j) (stateW s))‖ ≤
      ‖φ‖ := by
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w))
        (P.lagrangianGrad (stateW s) (stateLam s) (stateMu s) p) =
        fderiv ℝ ((P.toNonlinearProgram p).obj) (stateW s) -
          (∑ i, (-stateLam s i) • fderiv ℝ ((P.toNonlinearProgram p).eqCon i) (stateW s)) -
          (∑ j, stateMu s j • fderiv ℝ ((P.toNonlinearProgram p).ineqCon j) (stateW s)) := by
      rw [ParametricNLP.lagrangianGrad_def]
      simp_rw [Optimization.ParametricNLP.lagrangian_eq_toNonlinearProgram]
      have hfd := (P.toNonlinearProgram p).fderiv_lagrangian (-stateLam s) (stateMu s)
        hObj hEq (fun j ↦ (hIneq j).neg)
      change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n_w))
        (∇ (fun x ↦ (P.toNonlinearProgram p).lagrangian x (-stateLam s) (stateMu s)) (stateW s)) =
          _
      simp only [Pi.neg_apply] at hfd
      rw [← hfd]
      simp [gradient]
    rw [← hdual, LinearIsometryEquiv.norm_map]
    refine le_of_sq_le_sq ?_ hφ
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
    have hnonneg : 0 ≤ ∑ k : Fin n_c ⊕ {j : Fin n_g // j ∈ A},
        ‖φ.ofLp (Sum.inr k)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hleft : ∑ r : Fin n_w,
        ‖(P.lagrangianGrad (stateW s) (stateLam s) (stateMu s) p).ofLp r‖ ^ 2 =
        ∑ r : Fin n_w, ‖φ.ofLp (Sum.inl r)‖ ^ 2 := rfl
    linarith
  have hterm2 : ∑ i : Fin n_c, |(P.toNonlinearProgram p).eqCon i (stateW s)| ≤
      (n_c : ℝ) * ‖φ‖ := by
    have h1 : ∑ i : Fin n_c, |(P.toNonlinearProgram p).eqCon i (stateW s)| ≤
        ∑ _i : Fin n_c, ‖φ‖ := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Optimization.ParametricNLP.toNonlinearProgram_eqCon, ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le φ (Sum.inr (Sum.inl i))
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  have hterm3 : ∑ j : Fin n_g,
      |min (stateMu s j) ((P.toNonlinearProgram p).ineqCon j (stateW s))| ≤
      (n_g : ℝ) * ‖φ‖ := by
    have h1 : ∑ j : Fin n_g,
        |min (stateMu s j) ((P.toNonlinearProgram p).ineqCon j (stateW s))| ≤
        ∑ _j : Fin n_g, ‖φ‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Optimization.ParametricNLP.toNonlinearProgram_ineqCon]
      by_cases hj : j ∈ A
      · have hle : |min (stateMu s j) (-P.ineqCon j (stateW s) p)| ≤
            |P.ineqCon j (stateW s) p| := by
          rcases le_total 0 (-P.ineqCon j (stateW s) p) with hg | hg
          · rw [abs_of_nonneg (le_min (hmu_nonneg j hj) hg), abs_of_nonpos (by linarith)]
            exact (min_le_right _ _).trans_eq (by ring)
          · rw [min_eq_right (hg.trans (hmu_nonneg j hj)), abs_neg]
        refine hle.trans ?_
        rw [← Real.norm_eq_abs]
        exact PiLp.norm_apply_le φ (Sum.inr (Sum.inr ⟨j, hj⟩))
      · have hmu0 : stateMu s j = 0 := stateMu_notMem s hj
        have hg0 : 0 ≤ -P.ineqCon j (stateW s) p := neg_nonneg.mpr (hineq_nonpos j hj)
        rw [hmu0, min_eq_left hg0, abs_zero]
        exact hφ
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  simp only [Pi.neg_apply]
  linarith [show (1 + (n_c : ℝ) + (n_g : ℝ)) * ‖φ‖ =
    ‖φ‖ + (n_c : ℝ) * ‖φ‖ + (n_g : ℝ) * ‖φ‖ by ring]

/-- Quantitative linear scaling of `localKKTRadius` (`thm:MaxD2`): under $C^2$ regularity, LICQ,
strict complementarity, and SSOSC at `sStar`, for sufficiently small `δ > 0` and all `ε_tol ≥ 0`,
`localKKTRadius P A p sStar sStar δ ε_tol ≤ C * ε_tol`. -/
theorem localKKTRadius_le_mul_eps
    (P : ParametricNLP n_w n_p n_c n_g) (p : EuclideanSpace ℝ (Fin n_p))
    {A : Finset (Fin n_g)} (sStar : ActiveState n_w n_c A)
    (hA : A = P.activeFinset (stateW sStar) p)
    (hf : ContDiffAt ℝ 2 (fun w ↦ P.obj w p) (stateW sStar))
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun w ↦ P.eqCon i w p) (stateW sStar))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun w ↦ P.ineqCon j w p) (stateW sStar))
    (hlicq : P.HasLICQ (stateW sStar) p)
    (hkkt : P.IsKKTPoint (stateW sStar) (stateLam sStar) (stateMu sStar) p)
    (hstrict : P.HasStrictComplementarity (stateW sStar) (stateMu sStar) p)
    (hssosc : P.HasSSOSC (stateW sStar) (stateLam sStar) (stateMu sStar) p) :
    ∃ C > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀, ∀ ε_tol ≥ 0,
      localKKTRadius P A p sStar sStar δ ε_tol ≤ C * ε_tol := by
  have hkkt_nlp : (P.toNonlinearProgram p).IsKKTPoint (stateW sStar) (-stateLam sStar)
    (stateMu sStar) :=
    (Optimization.ParametricNLP.isKKT_iff_toNonlinearProgram P (stateLam sStar) (stateMu sStar)
      (hf.differentiableAt (by norm_num))
      (fun i ↦ (hEq i).differentiableAt (by norm_num))
      (fun j ↦ (hIneq j).differentiableAt (by norm_num))).1 hkkt
  have hlicq_nlp : (P.toNonlinearProgram p).HasLICQ (stateW sStar) :=
    (Optimization.ParametricNLP.hasLICQ_iff_toNonlinearProgram P (stateW sStar) p).1 hlicq
  have hstrict_nlp : (P.toNonlinearProgram p).HasStrictComplementarity (stateW sStar)
    (stateMu sStar) :=
    (Optimization.ParametricNLP.hasStrictComplementarity_iff_toNonlinearProgram P
      (stateW sStar) p (stateMu sStar)).1 hstrict
  have hssosc_nlp : (P.toNonlinearProgram p).HasSSOSC (stateW sStar) (-stateLam sStar)
    (stateMu sStar) :=
    (Optimization.ParametricNLP.hasSOSC_iff_hasSSOSC_toNonlinearProgram hkkt hstrict).1 hssosc
  obtain ⟨C₀, hC₀, δ₁, hδ₁, hbd⟩ :=
    (P.toNonlinearProgram p).exists_local_kkt_error_bound_of_ssosc
      hf hEq (fun j ↦ (hIneq j).neg) hlicq_nlp hkkt_nlp hstrict_nlp hssosc_nlp
  have hkkt' := (P.isKKTPoint_iff (stateW sStar) (stateLam sStar) (stateMu sStar) p).1 hkkt
  have hev_inact : ∀ᶠ w : EuclideanSpace ℝ (Fin n_w) in 𝓝 (stateW sStar),
      ∀ j ∉ A, P.ineqCon j w p ≤ 0 := Filter.eventually_all.2 fun j ↦ by
    by_cases hj : j ∈ A
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · have hneg : P.ineqCon j (stateW sStar) p < 0 :=
        lt_of_le_of_ne (hkkt'.1.2 j) (fun heq ↦ hj (hA ▸ (P.mem_activeFinset_iff).2 heq))
      filter_upwards [((hIneq j).continuousAt).eventually (Iio_mem_nhds hneg)] with w hw _
      exact hw.le
  obtain ⟨δ₂, hδ₂, hinact_ball⟩ := Metric.eventually_nhds_iff.1 hev_inact
  have hev_mu : ∀ᶠ s : ActiveState n_w n_c A in 𝓝 sStar,
      ∀ j ∈ A, 0 ≤ stateMu s j := Filter.eventually_all.2 fun j ↦ by
    by_cases hj : j ∈ A
    · have hjA : j ∈ P.activeFinset (stateW sStar) p := hA ▸ hj
      have hpos : 0 < stateMu sStar j := (P.hasStrictComplementarity_iff _ _ _).1 hstrict j hjA
      have hcont : ContinuousAt (fun s : ActiveState n_w n_c A ↦ stateMu s j) sStar := by
        simp only [hj, stateMu_mem]
        exact (PiLp.continuous_apply (p := 2) (β := fun _ : ActiveIndex n_w n_c A ↦ ℝ)
          (Sum.inr (Sum.inr ⟨j, hj⟩))).continuousAt
      filter_upwards [hcont.eventually (Ioi_mem_nhds hpos)] with s hs _
      exact hs.le
    · exact Eventually.of_forall fun _ h ↦ absurd h hj
  obtain ⟨δ₃, hδ₃, hmu_ball⟩ := Metric.eventually_nhds_iff.1 hev_mu
  have hev_diff : ∀ᶠ w : EuclideanSpace ℝ (Fin n_w) in 𝓝 (stateW sStar),
      DifferentiableAt ℝ (fun x ↦ P.obj x p) w ∧
        (∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) w) ∧
        (∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) w) := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦
        ((hEq i).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦
        ((hIneq j).eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num)]
      with w h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨δ₄, hδ₄, hdiff_ball⟩ := Metric.eventually_nhds_iff.1 hev_diff
  let K : ℝ := 1 + (n_c : ℝ) + (n_g : ℝ)
  have hK : 1 ≤ K := by
    have : (0 : ℝ) ≤ n_c := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ n_g := Nat.cast_nonneg _
    linarith
  let δmin : ℝ := min (min δ₁ δ₂) (min δ₃ δ₄)
  have hδmin : 0 < δmin := lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄)
  let δ₀ : ℝ := δmin / 2
  have hδ₀ : 0 < δ₀ := half_pos hδmin
  refine ⟨K * (C₀ * K), by positivity, δ₀, hδ₀, fun δ hδ ε_tol hε ↦ ?_⟩
  have hzero : compactKKTMap P A sStar p = 0 := by
    rw [compactKKTMap_eq_zero_iff]
    exact ⟨hkkt'.2.2.2, hkkt'.1.1, fun j hj ↦ (P.mem_activeFinset_iff).1 (hA ▸ hj)⟩
  have hne : ((fun s ↦ ‖s - sStar‖) '' localKKTSublevelSet P A p sStar δ ε_tol).Nonempty :=
    ⟨0, sStar, self_mem_localKKTSublevelSet P A p (mem_closedBall_self hδ.1.le) hzero hε, by simp⟩
  rw [localKKTRadius_def]
  refine csSup_le hne ?_
  rintro r ⟨s, hs, rfl⟩
  have hs_lt : dist s sStar < δmin :=
    (Metric.mem_closedBall.mp hs.1).trans_lt (hδ.2.trans_lt (half_lt_self hδmin))
  have hnorm_s : ‖s - sStar‖ < δmin := by
    rwa [← dist_eq_norm]
  have hpd := norm_toPrimalDual_sub_le s sStar
  rw [toPrimalDual_def, toPrimalDual_def, Prod.mk_sub_mk, Prod.mk_sub_mk,
    ← stateW_sub, ← stateLam_sub, ← stateMu_sub] at hpd
  change max ‖stateW (s - sStar)‖ (max ‖stateLam (s - sStar)‖ ‖stateMu (s - sStar)‖) ≤
    ‖s - sStar‖ at hpd
  have hW_le : ‖stateW s - stateW sStar‖ ≤ ‖s - sStar‖ := by
    rw [← stateW_sub]
    exact (le_max_left _ _).trans hpd
  have hLam_le : ‖stateLam s - stateLam sStar‖ ≤ ‖s - sStar‖ := by
    rw [← stateLam_sub]
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans hpd
  have hLam_neg_le : ‖-stateLam s - -stateLam sStar‖ ≤ ‖s - sStar‖ := by
    rw [neg_sub_neg, norm_sub_rev]
    exact hLam_le
  have hMu_le : ‖stateMu s - stateMu sStar‖ ≤ ‖s - sStar‖ := by
    rw [← stateMu_sub]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hpd
  have hδ12 : ‖s - sStar‖ < min δ₁ δ₂ := hnorm_s.trans_le (min_le_left _ _)
  have hδ34 : ‖s - sStar‖ < min δ₃ δ₄ := hnorm_s.trans_le (min_le_right _ _)
  have hW_δ₂ : dist (stateW s) (stateW sStar) < δ₂ := by
    rw [dist_eq_norm]
    exact hW_le.trans_lt (hδ12.trans_le (min_le_right _ _))
  have hW_δ₄ : dist (stateW s) (stateW sStar) < δ₄ := by
    rw [dist_eq_norm]
    exact hW_le.trans_lt (hδ34.trans_le (min_le_right _ _))
  have hs_δ₃ : dist s sStar < δ₃ := by
    rw [dist_eq_norm]
    exact hδ34.trans_le (min_le_left _ _)
  have hkkt_bd := hbd (stateW s) (-stateLam s) (stateMu s)
    (hW_le.trans (hδ12.le.trans (min_le_left _ _)))
    (hLam_neg_le.trans (hδ12.le.trans (min_le_left _ _)))
    (hMu_le.trans (hδ12.le.trans (min_le_left _ _)))
  obtain ⟨hObj_s, hEq_s, hIneq_s⟩ := hdiff_ball hW_δ₄
  have hres_bd := toNonlinearProgram_kktResidual_le_norm_compactKKTMap P p s
    hObj_s hEq_s hIneq_s (hmu_ball hs_δ₃) (hinact_ball hW_δ₂)
  calc ‖s - sStar‖
      ≤ K * (‖stateW (s - sStar)‖ + ‖stateLam (s - sStar)‖ + ‖stateMu (s - sStar)‖) :=
        norm_activeState_le_sum_components (s - sStar)
    _ = K * (‖stateW s - stateW sStar‖ + ‖-stateLam s - -stateLam sStar‖ +
          ‖stateMu s - stateMu sStar‖) := by
        rw [stateW_sub, stateLam_sub, stateMu_sub, neg_sub_neg,
          norm_sub_rev (stateLam sStar) (stateLam s)]
    _ ≤ K * (C₀ * (P.toNonlinearProgram p).kktResidual (stateW s) (-stateLam s) (stateMu s)) :=
        mul_le_mul_of_nonneg_left hkkt_bd (by positivity)
    _ ≤ K * (C₀ * (K * ‖compactKKTMap P A s p‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres_bd hC₀.le) (by positivity)
    _ ≤ K * (C₀ * K) * ε_tol := by
        have h1 : K * (C₀ * (K * ‖compactKKTMap P A s p‖)) =
            (K * (C₀ * K)) * ‖compactKKTMap P A s p‖ := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hs.2 (by positivity)

/-- Vanishing radius limit (`thm:MaxD2`): for `δ ∈ (0, δ₀]`,
`localKKTRadius P A p sStar sStar δ ε_tol → 0` as `ε_tol → 0⁺`. -/
theorem tendsto_localKKTRadius_zero
    (P : ParametricNLP n_w n_p n_c n_g) (p : EuclideanSpace ℝ (Fin n_p))
    {A : Finset (Fin n_g)} (sStar : ActiveState n_w n_c A)
    (hA : A = P.activeFinset (stateW sStar) p)
    (hf : ContDiffAt ℝ 2 (fun w ↦ P.obj w p) (stateW sStar))
    (hEq : ∀ i, ContDiffAt ℝ 2 (fun w ↦ P.eqCon i w p) (stateW sStar))
    (hIneq : ∀ j, ContDiffAt ℝ 2 (fun w ↦ P.ineqCon j w p) (stateW sStar))
    (hlicq : P.HasLICQ (stateW sStar) p)
    (hkkt : P.IsKKTPoint (stateW sStar) (stateLam sStar) (stateMu sStar) p)
    (hstrict : P.HasStrictComplementarity (stateW sStar) (stateMu sStar) p)
    (hssosc : P.HasSSOSC (stateW sStar) (stateLam sStar) (stateMu sStar) p) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioc (0 : ℝ) δ₀,
      Tendsto (fun ε_tol ↦ localKKTRadius P A p sStar sStar δ ε_tol) (𝓝[≥] 0) (𝓝 0) := by
  obtain ⟨C, hC, δ₀, hδ₀, hbd⟩ :=
    localKKTRadius_le_mul_eps P p sStar hA hf hEq hIneq hlicq hkkt hstrict hssosc
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  have hzero : compactKKTMap P A sStar p = 0 := by
    rw [compactKKTMap_eq_zero_iff]
    have hkkt' := (P.isKKTPoint_iff (stateW sStar) (stateLam sStar) (stateMu sStar) p).1 hkkt
    exact ⟨hkkt'.2.2.2, hkkt'.1.1, fun j hj ↦ (P.mem_activeFinset_iff).1 (hA ▸ hj)⟩
  have hlow : ∀ᶠ ε_tol in 𝓝[≥] (0 : ℝ),
      0 ≤ localKKTRadius P A p sStar sStar δ ε_tol := by
    filter_upwards [self_mem_nhdsWithin] with ε_tol (hε : 0 ≤ ε_tol)
    exact localKKTRadius_nonneg P A p
      (self_mem_localKKTSublevelSet P A p (mem_closedBall_self hδ.1.le) hzero hε)
  have hhigh : ∀ᶠ ε_tol in 𝓝[≥] (0 : ℝ),
      localKKTRadius P A p sStar sStar δ ε_tol ≤ C * ε_tol := by
    filter_upwards [self_mem_nhdsWithin] with ε_tol (hε : 0 ≤ ε_tol)
    exact hbd δ hδ ε_tol hε
  have hlim : Tendsto (fun ε_tol : ℝ ↦ C * ε_tol) (𝓝[≥] 0) (𝓝 (C * 0)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hhigh

/-- Theorem 3 (`thm:MaxD2`, `Eq:Errorbound`): under rich policy parametrization
(`asm:RichParametrization`: `∃ θHat, ∀ p ∈ C.paramSet, π.eval p θHat = π.extractActiveAction`
`(sHat p)`) and estimator consistency `θ₁^{(M)} → θHat` in probability, for every `p ∈ C.paramSet`
and `δ_prob > 0`, the probability that `‖π(p; θ₁^{(M)}) - π^*(p)‖ > r_loc(p) + δ_prob` vanishes as
`M → ∞`. -/
theorem predictorCorrector_policy_error_in_prob
    {n_u n_theta N_s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P_meas : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P_meas]
    (C : SampleRegionCover n_p N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : EuclideanSpace ℝ (Fin n_p) → Finset (Fin n_g))
    (sStar sCenter sHat : ∀ p : EuclideanSpace ℝ (Fin n_p), ActiveState n_w n_c (A p))
    {δ_loc ε_tol : ℝ}
    (hsHat : ∀ p ∈ C.paramSet,
      sHat p ∈ localKKTSublevelSet P (A p) p (sCenter p) δ_loc ε_tol)
    (θHat : EuclideanSpace ℝ (Fin n_theta))
    (hrich : ∀ p ∈ C.paramSet, π.eval p θHat = π.extractActiveAction (sHat p))
    (hcont : ∀ p ∈ C.paramSet, ContinuousAt (fun θ ↦ π.eval p θ) θHat)
    (θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta))
    (hcons : ∀ η > 0, Tendsto (fun M ↦ P_meas.real {ω | η ≤ ‖θ₁ M ω - θHat‖}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    {δ_prob : ℝ} (hδ_prob : 0 < δ_prob) :
    Tendsto
      (fun M ↦ P_meas.real {ω |
        localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
          ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖})
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (hcont p hp) δ_prob hδ_prob
  have hsub : ∀ M : ℕ,
      {ω | localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
        ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖} ⊆
      {ω | η ≤ ‖θ₁ M ω - θHat‖} := by
    intro M ω hω
    change localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
      ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ at hω
    change η ≤ ‖θ₁ M ω - θHat‖
    by_contra hlt
    push Not at hlt
    have hdist : dist (θ₁ M ω) θHat < η := by rwa [dist_eq_norm]
    have hπ_dist : ‖π.eval p (θ₁ M ω) - π.eval p θHat‖ < δ_prob := by
      simpa [dist_eq_norm] using hη_ball hdist
    have haug_bd :=
      (predictorCorrector_sublevel_error_bound π P (A p) p (sStar := sStar p) (hsHat p hp)).2
    rw [← hrich p hp] at haug_bd
    have htri : ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ ≤
        ‖π.eval p (θ₁ M ω) - π.eval p θHat‖ +
          ‖π.eval p θHat - π.extractActiveAction (sStar p)‖ := by
      simpa only [sub_add_sub_cancel] using
        norm_add_le (π.eval p (θ₁ M ω) - π.eval p θHat)
          (π.eval p θHat - π.extractActiveAction (sStar p))
    linarith
  refine squeeze_zero (fun _ ↦ MeasureTheory.measureReal_nonneg) (fun M ↦ ?_) (hcons η hη)
  exact MeasureTheory.measureReal_mono (hsub M)

/-- Complementary probability-1 formulation of `predictorCorrector_policy_error_in_prob` when the
estimators `θ₁ M` are measurable. -/
theorem predictorCorrector_policy_error_in_prob_le
    {n_u n_theta N_s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P_meas : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P_meas]
    (C : SampleRegionCover n_p N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : EuclideanSpace ℝ (Fin n_p) → Finset (Fin n_g))
    (sStar sCenter sHat : ∀ p : EuclideanSpace ℝ (Fin n_p), ActiveState n_w n_c (A p))
    {δ_loc ε_tol : ℝ}
    (hsHat : ∀ p ∈ C.paramSet,
      sHat p ∈ localKKTSublevelSet P (A p) p (sCenter p) δ_loc ε_tol)
    (θHat : EuclideanSpace ℝ (Fin n_theta))
    (hrich : ∀ p ∈ C.paramSet, π.eval p θHat = π.extractActiveAction (sHat p))
    (θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta))
    (hmeas : ∀ M : ℕ, Measurable (θ₁ M))
    (hcons : ∀ η > 0, Tendsto (fun M ↦ P_meas.real {ω | η ≤ ‖θ₁ M ω - θHat‖}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    (hcont : ∀ p ∈ C.paramSet, Continuous (fun θ ↦ π.eval p θ))
    {δ_prob : ℝ} (hδ_prob : 0 < δ_prob) :
    Tendsto
      (fun M ↦ P_meas.real {ω |
        ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ ≤
          localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob})
      atTop (𝓝 1) := by
  have htail := predictorCorrector_policy_error_in_prob P_meas C π P A sStar sCenter sHat hsHat
    θHat hrich (fun q hq ↦ (hcont q hq).continuousAt) θ₁ hcons hp hδ_prob
  have hmeas_set (M : ℕ) :
      MeasurableSet
        {ω | ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ ≤
          localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob} :=
    isClosed_Iic.measurableSet.preimage
      (((hcont p hp).sub continuous_const).norm.measurable.comp (hmeas M))
  have hcompl (M : ℕ) :
      P_meas.real
        {ω | ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ ≤
          localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob} =
      1 - P_meas.real
        {ω | localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
          ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖} := by
    have hset :
        {ω | localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
          ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖} =
        {ω | ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖ ≤
          localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob}ᶜ := by
      ext ω; simp [not_le]
    have hsum := measureReal_add_measureReal_compl (μ := P_meas) (hmeas_set M)
    rw [probReal_univ, ← hset] at hsum
    linarith
  simp_rw [hcompl]
  simpa only [sub_zero] using tendsto_const_nhds.sub htail

/-- **M-estimator LSE consistency bridge (`Eq:LSE` + `thm:MaxD2`)**: if `θHat` is a well-separated
minimizer of the population least-squares risk `R_pop` and realizes `π.extractActiveAction (sHat ·)`
on `C.paramSet`, and `θ₁ M` is an approximate minimizer of the sample-averaged empirical
least-squares risk `(K M : ℝ)⁻¹ * π.empiricalLSE (samples M ω) (targets M ω) θ` (`Eq:LSE`) with a
measurable uniform risk convergence envelope `U M → 0` in probability, then `θ₁ M` is consistent for
`θHat` and satisfies the in-probability policy error bound `Eq:Errorbound`. -/
theorem predictorCorrector_policy_error_of_wellSeparated_lse
    {n_u n_theta N_s : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P_meas : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P_meas]
    (C : SampleRegionCover n_p N_s)
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : EuclideanSpace ℝ (Fin n_p) → Finset (Fin n_g))
    (sStar sCenter sHat : ∀ p : EuclideanSpace ℝ (Fin n_p), ActiveState n_w n_c (A p))
    {δ_loc ε_tol : ℝ}
    (hsHat : ∀ p ∈ C.paramSet,
      sHat p ∈ localKKTSublevelSet P (A p) p (sCenter p) δ_loc ε_tol)
    {K : ℕ → ℕ}
    {samples : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_p)}
    {targets : (M : ℕ) → Ω → Fin (K M) → EuclideanSpace ℝ (Fin n_u)}
    {R_pop : EuclideanSpace ℝ (Fin n_theta) → ℝ}
    (θHat : EuclideanSpace ℝ (Fin n_theta))
    (hrich : ∀ p ∈ C.paramSet, π.eval p θHat = π.extractActiveAction (sHat p))
    (hcont : ∀ p ∈ C.paramSet, ContinuousAt (fun θ ↦ π.eval p θ) θHat)
    (θ₁ : ℕ → Ω → EuclideanSpace ℝ (Fin n_theta))
    {U : ℕ → Ω → ℝ}
    (hsep : ProbabilityTheory.IsWellSeparatedMaximizer (fun θ ↦ -R_pop θ) θHat)
    (hmax : ProbabilityTheory.IsApproxMaximizer atTop (fun _ : ℕ ↦ P_meas)
      (fun M ω θ ↦ -((K M : ℝ)⁻¹ * π.empiricalLSE (samples M ω) (targets M ω) θ))
      θHat θ₁)
    (hU_meas : ∀ M : ℕ, Measurable (U M))
    (hU_bound : ∀ (M : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin n_theta)),
      |(K M : ℝ)⁻¹ * π.empiricalLSE (samples M ω) (targets M ω) θ - R_pop θ| ≤ U M ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun M ↦ P_meas.real {ω | c ≤ U M ω}) atTop (𝓝 0))
    {p : EuclideanSpace ℝ (Fin n_p)} (hp : p ∈ C.paramSet)
    {δ_prob : ℝ} (hδ_prob : 0 < δ_prob) :
    Tendsto
      (fun M ↦ P_meas.real {ω |
        localKKTRadius P (A p) p (sStar p) (sCenter p) δ_loc ε_tol + δ_prob <
          ‖π.eval p (θ₁ M ω) - π.extractActiveAction (sStar p)‖})
      atTop (𝓝 0) := by
  have hU_bound_neg :
      ∀ (M : ℕ) (ω : Ω) (θ : EuclideanSpace ℝ (Fin n_theta)),
        |-((K M : ℝ)⁻¹ * π.empiricalLSE (samples M ω) (targets M ω) θ) - (-R_pop θ)| ≤ U M ω := by
    intro M ω θ
    rw [neg_sub_neg, abs_sub_comm]
    exact hU_bound M ω θ
  have hcons : ∀ η > 0,
      Tendsto (fun M ↦ P_meas.real {ω | η ≤ ‖θ₁ M ω - θHat‖}) atTop (𝓝 0) := by
    intro η hη
    simpa only [dist_eq_norm] using
      ProbabilityTheory.tendsto_measureReal_dist_ge_of_isApproxMaximizer
        hsep hmax hU_meas hU_bound_neg hU_tend hη
  exact predictorCorrector_policy_error_in_prob P_meas C π P A sStar sCenter sHat hsHat
    θHat hrich hcont θ₁ hcons hp hδ_prob

end Theorem3

/-! ### 2. Path-Following Chaining and Active-Set Preservation Remarks -/

section Remarks
variable {n_w n_p n_c n_g : ℕ}

/-- Remark (`Augmented samples`, lines 452–454): initializing the Newton corrector from any
previously augmented sample `s_prev` yields the exact same `localKKTRadius` error bound once
`k` corrector steps reduce the KKT residual below `ε_tol` inside `closedBall sCenter δ`. -/
theorem chaining_sublevel_bound {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    {sStar sCenter s_prev : ActiveState n_w n_c A} {δ ε_tol : ℝ} {k : ℕ}
    (hball : predictorCorrectorIter P A p s_prev k ∈ Metric.closedBall sCenter δ)
    (hres : ‖compactKKTMap P A (predictorCorrectorIter P A p s_prev k) p‖ ≤ ε_tol) :
    ‖predictorCorrectorIter P A p s_prev k - sStar‖ ≤
        localKKTRadius P A p sStar sCenter δ ε_tol ∧
      ‖π.extractActiveAction (predictorCorrectorIter P A p s_prev k) -
          π.extractActiveAction sStar‖ ≤
        localKKTRadius P A p sStar sCenter δ ε_tol :=
  predictorCorrector_sublevel_error_bound π P A p ⟨hball, hres⟩

/-- Remark (`Active constraint set`, lines 455–458): if `‖sHat - sStar‖` stays strictly below
the active multiplier margin `min_{j ∈ A} μ_j^*` and the Lipschitz-scaled inactive constraint
slack margin `min_{j ∉ A} (-g_j(w^*, p)) / L_g`, then all active multipliers remain strictly
positive and all inactive inequalities remain strictly negative at `sHat`. -/
theorem activeSet_preserved_of_norm_sub_lt
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar sHat : ActiveState n_w n_c A} {L_g : ℝ}
    (hLip : ∀ j ∉ A,
      |P.ineqCon j (stateW sHat) p - P.ineqCon j (stateW sStar) p| ≤
        L_g * ‖stateW sHat - stateW sStar‖)
    (hL_nonneg : 0 ≤ L_g)
    (hmargin_mu : ∀ j ∈ A, ‖sHat - sStar‖ < stateMu sStar j)
    (hmargin_g : ∀ j ∉ A, L_g * ‖sHat - sStar‖ < -P.ineqCon j (stateW sStar) p) :
    (∀ j ∈ A, 0 < stateMu sHat j) ∧ (∀ j ∉ A, P.ineqCon j (stateW sHat) p < 0) := by
  have hpd := norm_toPrimalDual_sub_le sHat sStar
  rw [toPrimalDual_def, toPrimalDual_def, Prod.mk_sub_mk, Prod.mk_sub_mk,
    ← stateW_sub, ← stateLam_sub, ← stateMu_sub] at hpd
  change max ‖stateW (sHat - sStar)‖ (max ‖stateLam (sHat - sStar)‖ ‖stateMu (sHat - sStar)‖) ≤
    ‖sHat - sStar‖ at hpd
  have hW_le : ‖stateW sHat - stateW sStar‖ ≤ ‖sHat - sStar‖ := by
    rw [← stateW_sub]
    exact le_max_left _ _ |>.trans hpd
  have hMu_le : ‖stateMu sHat - stateMu sStar‖ ≤ ‖sHat - sStar‖ := by
    rw [← stateMu_sub]
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans hpd
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have hcoord : |stateMu sHat j - stateMu sStar j| ≤ ‖sHat - sStar‖ := by
      rw [← Pi.sub_apply, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (stateMu sHat - stateMu sStar) j).trans hMu_le
    linarith [(abs_sub_le_iff.mp hcoord).2, hmargin_mu j hj]
  · have hdiff : P.ineqCon j (stateW sHat) p - P.ineqCon j (stateW sStar) p ≤
        L_g * ‖sHat - sStar‖ :=
      (le_abs_self _).trans ((hLip j hj).trans (mul_le_mul_of_nonneg_left hW_le hL_nonneg))
    linarith [hmargin_g j hj]

/-- Active-set equality corollary: under the multiplier and inactive-slack margins of
`activeSet_preserved_of_norm_sub_lt`, any point `sHat` satisfying `P.ineqCon j (stateW sHat) p = 0`
for all `j ∈ A` has exact active finset `P.activeFinset (stateW sHat) p = A` and strictly positive
active multipliers `∀ j ∈ A, 0 < stateMu sHat j`. -/
theorem activeFinset_eq_of_norm_sub_lt
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar sHat : ActiveState n_w n_c A} {L_g : ℝ}
    (hact : ∀ j ∈ A, P.ineqCon j (stateW sHat) p = 0)
    (hLip : ∀ j ∉ A,
      |P.ineqCon j (stateW sHat) p - P.ineqCon j (stateW sStar) p| ≤
        L_g * ‖stateW sHat - stateW sStar‖)
    (hL_nonneg : 0 ≤ L_g)
    (hmargin_mu : ∀ j ∈ A, ‖sHat - sStar‖ < stateMu sStar j)
    (hmargin_g : ∀ j ∉ A, L_g * ‖sHat - sStar‖ < -P.ineqCon j (stateW sStar) p) :
    P.activeFinset (stateW sHat) p = A ∧ ∀ j ∈ A, 0 < stateMu sHat j := by
  have hpres := activeSet_preserved_of_norm_sub_lt P A p hLip hL_nonneg hmargin_mu hmargin_g
  refine ⟨?_, hpres.1⟩
  ext j
  rw [P.mem_activeFinset_iff]
  exact ⟨fun heq ↦ by_contra fun hj ↦ (hpres.2 j hj).ne heq, fun hj ↦ hact j hj⟩

end Remarks

end Papers.arxiv_2303_05607
