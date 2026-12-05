module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyra Gan, Esmaeil Keyvanshokooh, Xueqing
   Liu, Susan Murphy, "Contextual Bandits with Budgeted Information Reveal", arXiv:2305.18511
   (v1), https://arxiv.org/abs/2305.18511. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18511.JointWitness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Diagonal

/-!
# Contextual Bandits with Budgeted Information Reveal: Proposition 3 and 4 Counterexamples

Formalizes genuine intended-domain counterexamples refuting the covariate-mismatch omission and
ellipsoid reward/bias assumptions in Propositions 3 and 4 of `arXiv:2305.18511v1` (see
`ErrataAlphaBridge.lean` for Errata 1 and 2):

1. `erratum_prop3_covariate_mismatch`: omitted covariate-mismatch penalty and `√2` factor in
   Proposition 3 (`UCB.tex:17-33`, `proofs.tex:427-433`).
2. `erratum_prop4_ellipsoid_reward_and_bias_bound`: unwarranted uniform-ellipsoid reward bound
   `⟨φ(s, a), θ⟩ ≤ 1` and collapsed context-mismatch bias sums in the proof of Proposition 4
   (`UCB.tex:120-137`, `proof_with_learing_context.tex:168,251,259`).

## Source correspondence
- `UCB.tex:17-33`, `proofs.tex:427-433`, `UCB.tex:120-137`,
  `proof_with_learing_context.tex:168,251,259`.

## Formalization Notes
Logs compiling counterexamples for Errata 3 and 4 in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_18511

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ProbabilityTheory RealInnerProductSpace

/-! ### 1. Erratum 3: Covariate Mismatch & `√2` Factor (`UCB.tex:17-33`, `proofs.tex:427-433`) -/

section Erratum3

private noncomputable def prop3Eps : ℝ := 1 / (10 : ℝ) ^ 10

/-- Feature norm bound `L = 2 * 10^10` for the Proposition 3 counterexample bandit. -/
noncomputable def prop3L : ℝ := 2 * (10 : ℝ) ^ 10

private noncomputable def prop3Phi : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 3)
  | 0, 0 => WithLp.toLp 2 ![1, 0, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 1, 0]
  | 1, 0 => WithLp.toLp 2 ![0, 0, prop3L]
  | 1, 1 => WithLp.toLp 2 ![0, 1, 0]

/-- `2 × 2 × 3` `[0, 1]`-reward linear contextual bandit refuting Proposition 3's omitted
covariate-mismatch penalty and `√2` factor (`UCB.tex:17-33`, `proofs.tex:427-433`). -/
noncomputable def prop3Bandit : LinearContextualBandit 2 2 3 where
  phi := prop3Phi
  thetaStar := WithLp.toLp 2 ![0, 1, 0]
  pStar := ![1 - prop3Eps, prop3Eps]
  pStar_nonneg k := by fin_cases k <;> norm_num [prop3Eps]
  pStar_sum_one := by simp [Fin.sum_univ_two]

private lemma prop3_inner (k a : Fin 2) :
    inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi k a) = prop3Phi k a 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [prop3Bandit, RCLike.inner_apply]

private lemma prop3_uStar (k : Fin 2) : prop3Bandit.uStar k = 1 := by
  rw [LinearContextualBandit.uStar_eq_sup', sup'_fin_two, prop3_inner, prop3_inner]
  fin_cases k <;> norm_num [prop3Phi]

private lemma prop3_barPhi_zero :
    prop3Bandit.barPhi 0 = WithLp.toLp 2 ![1 - prop3Eps, 0, 2] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, prop3Bandit, prop3Phi]
  · simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, prop3Bandit, prop3Phi]
  · simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, prop3Bandit, prop3Phi, prop3Eps,
      prop3L]
    norm_num

private lemma prop3_barPhi_one : prop3Bandit.barPhi 1 = WithLp.toLp 2 ![0, 1, 0] := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
    simp [LinearContextualBandit.barPhi_def, Fin.sum_univ_two, prop3Bandit, prop3Phi]

private lemma prop3_vStar : prop3Bandit.vStar = 1 := by
  have h0 : inner ℝ prop3Bandit.thetaStar (prop3Bandit.barPhi 0) = 0 := by
    rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two, prop3_inner, prop3_inner]
    norm_num [prop3Phi]
  have h1 : inner ℝ prop3Bandit.thetaStar (prop3Bandit.barPhi 1) = 1 := by
    rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two, prop3_inner, prop3_inner]
    norm_num [prop3Phi, prop3Bandit]
  rw [LinearContextualBandit.vStar_eq_sup', sup'_fin_two, h0, h1]
  norm_num

private lemma prop3_learnDiff_le (a₁ a₂ : Fin 2) : prop3Bandit.learnDiff a₁ a₂ ≤ 3 := by
  rw [LinearContextualBandit.learnDiff_eq_norm]
  fin_cases a₁ <;> fin_cases a₂
  · simp
  · change ‖prop3Bandit.barPhi 0 - prop3Bandit.barPhi 1‖ ≤ 3
    have h1 : ‖prop3Bandit.barPhi 0 - prop3Bandit.barPhi 1‖ ^ 2 ≤ 9 := by
      rw [prop3_barPhi_zero, prop3_barPhi_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      norm_num [prop3Eps]
    nlinarith [norm_nonneg (prop3Bandit.barPhi 0 - prop3Bandit.barPhi 1)]
  · change ‖prop3Bandit.barPhi 1 - prop3Bandit.barPhi 0‖ ≤ 3
    have h1 : ‖prop3Bandit.barPhi 1 - prop3Bandit.barPhi 0‖ ^ 2 ≤ 9 := by
      rw [prop3_barPhi_zero, prop3_barPhi_one, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      norm_num [prop3Eps]
    nlinarith [norm_nonneg (prop3Bandit.barPhi 1 - prop3Bandit.barPhi 0)]
  · simp

private lemma prop3_log_bound (T : ℕ) (hT : (T : ℝ) ≤ 10000000) :
    Real.log (((3 : ℝ) + T * 5 ^ 2 * prop3L ^ 2) / 3) ≤ 66 := by
  have hle : ((3 : ℝ) + T * 5 ^ 2 * prop3L ^ 2) / 3 ≤ 2 ^ 95 := by
    have hnum : (3 : ℝ) + T * 5 ^ 2 * prop3L ^ 2 ≤ 3 * 2 ^ 95 := by
      have h1 : (T : ℝ) * 5 ^ 2 * prop3L ^ 2 ≤ 10000000 * 5 ^ 2 * prop3L ^ 2 := by gcongr
      have h2 : (3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2 ≤ 3 * 2 ^ 95 := by
        norm_num [prop3L]
      linarith
    linarith
  have hlog2 : Real.log 2 < 0.6932 := Real.log_two_lt_d9.trans (by norm_num)
  calc
    Real.log (((3 : ℝ) + T * 5 ^ 2 * prop3L ^ 2) / 3)
        ≤ Real.log ((2 : ℝ) ^ 95) := Real.log_le_log (by positivity) hle
    _ = 95 * Real.log 2 := by rw [Real.log_pow]; norm_num
    _ ≤ 66 := by linarith

private noncomputable def prop3P : Measure (WitnessOmega 2) :=
  witnessMeasure prop3Bandit.pStar

private noncomputable def prop3Eta : ℕ → WitnessOmega 2 → ℝ := fun _ _ ↦ 0

private noncomputable def prop3O : ℕ → WitnessOmega 2 → ℝ :=
  witnessAlg3Reveal prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) prop3Eta

private lemma prop3O_spec :
    (∀ t, Measurable[witnessFiltration 2 t] (prop3O t)) ∧
      (∀ t ω, prop3O t ω =
        if witnessU t ω ≤ alg3RevealProb prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta t ω then 1 else 0) ∧
      (∀ t ω, prop3O t ω = 0 ∨ prop3O t ω = 1) ∧
      (∀ t, prop3P[prop3O t | witnessCtx 2 t] =ᵐ[prop3P]
        alg3RevealProb prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta t) :=
  witnessAlg3Reveal_spec prop3Bandit 5 (by norm_num) 5 (1 / 2) (fun _ ↦ le_rfl)
    (fun _ ↦ measurable_const (a := (0 : ℝ)))

private def prop3E (T : ℕ) : Set (WitnessOmega 2) :=
  (⋂ k : Fin T, {ω | witnessS k.1 ω = 0}) ∩
    (⋂ k : Fin T, {ω | witnessU k.1 ω ∈ Set.Ioc (0 : ℝ) 1})

private lemma prop3E_meas (T : ℕ) : MeasurableSet (prop3E T) :=
  (MeasurableSet.iInter fun k : Fin T ↦
    (measurable_witnessS k.1).mono ((witness_ctx_le_act 2 k.1).trans (witness_act_le_top 2 k.1))
      le_rfl (measurableSet_singleton 0)).inter
  (MeasurableSet.iInter fun k : Fin T ↦
    (measurable_witnessU k.1).mono (witness_act_le_top 2 k.1) le_rfl measurableSet_Ioc)

private lemma prop3E_prob (T : ℕ) : 1 - (T : ℝ) * prop3Eps ≤ prop3P.real (prop3E T) := by
  have hp0 := prop3Bandit.pStar_nonneg
  have hp1 := prop3Bandit.pStar_sum_one
  have : IsProbabilityMeasure prop3P := isProbabilityMeasure_witnessMeasure hp0 hp1
  have hU_ae : ∀ᵐ ω ∂prop3P,
      ω ∈ ⋂ k : Fin T, {ω | witnessU k.1 ω ∈ Set.Ioc (0 : ℝ) 1} := by
    simp only [Set.mem_iInter]
    exact Filter.eventually_all.mpr fun k ↦ ae_witnessU_mem_Ioc hp0 hp1 k.1
  have hS_prob : 1 - (T : ℝ) * prop3Eps ≤
      prop3P.real (⋂ k : Fin T, {ω | witnessS (K := 2) k.1 ω = 0}) := by
    have hcompl : (⋂ k : Fin T, {ω | witnessS (K := 2) k.1 ω = 0})ᶜ =
        ⋃ k : Fin T, {ω | witnessS (K := 2) k.1 ω = 1} := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, not_forall]
      constructor
      · rintro ⟨k, hk⟩
        by_cases h0 : witnessS (K := 2) k.1 ω = 0
        · exact absurd h0 hk
        · exact ⟨k, Fin.ext (by
            have := (witnessS (K := 2) k.1 ω).isLt
            have := Fin.val_ne_of_ne h0
            omega)⟩
      · rintro ⟨k, hk⟩; exact ⟨k, by simp [hk]⟩
    have hle : prop3P.real (⋂ k : Fin T, {ω | witnessS (K := 2) k.1 ω = 0})ᶜ ≤
        (T : ℝ) * prop3Eps := by
      rw [hcompl]
      refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
      calc ∑ k : Fin T, prop3P.real {ω | witnessS (K := 2) k.1 ω = 1}
          = ∑ _ : Fin T, prop3Eps := Finset.sum_congr rfl fun k _ ↦ by
              rw [prop3P, measureReal_witnessS_eq hp0 hp1 k.1 1]; simp [prop3Bandit]
        _ = (T : ℝ) * prop3Eps := by simp
    have hmS : MeasurableSet (⋂ k : Fin T, {ω | witnessS (K := 2) k.1 ω = 0}) :=
      MeasurableSet.iInter fun k : Fin T ↦ (measurable_witnessS k.1).mono
        ((witness_ctx_le_act 2 k.1).trans (witness_act_le_top 2 k.1)) le_rfl
        (measurableSet_singleton 0)
    rw [measureReal_compl hmS, probReal_univ] at hle
    linarith
  have hU_null : prop3P (⋂ k : Fin T, {ω | witnessU k.1 ω ∈ Set.Ioc (0 : ℝ) 1})ᶜ = 0 :=
    ae_iff.mp hU_ae
  have hEq : prop3P (prop3E T) = prop3P (⋂ k : Fin T, {ω | witnessS k.1 ω = 0}) := by
    have hmU : MeasurableSet (⋂ k : Fin T, {ω | witnessU k.1 ω ∈ Set.Ioc (0 : ℝ) 1}) :=
      MeasurableSet.iInter fun k : Fin T ↦ (measurable_witnessU k.1).mono
        (witness_act_le_top 2 k.1) le_rfl measurableSet_Ioc
    have h1 := measure_inter_add_sdiff (⋂ k : Fin T, {ω | witnessS k.1 ω = 0}) hmU (μ := prop3P)
    have hdiff0 : prop3P ((⋂ k : Fin T, {ω | witnessS k.1 ω = 0}) \
        (⋂ k : Fin T, {ω | witnessU k.1 ω ∈ Set.Ioc (0 : ℝ) 1})) = 0 :=
      measure_mono_null (Set.sdiff_subset_compl _ _) hU_null
    rw [hdiff0, add_zero] at h1
    exact h1
  rw [measureReal_def, hEq]
  exact hS_prob

private lemma prop3_diag_step (n : ℕ) (r : ℝ) (hr : 1 ≤ r) :
    let D : Fin 3 → ℝ := ![1 / 25 + (n : ℝ), 1 / 25, 1 / 25]
    let V := Matrix.diagonal D
    (ucbBestPair V 0 r prop3Bandit.barPhi).1 = 0 ∧
      ((ucbBestPair V 0 r (prop3Bandit.phi 0)).1 : ℕ) ≠ 2 ∧
      (ucbBestPair V 0 r (prop3Bandit.phi 0)).2 =
        ucbBestTheta V 0 (prop3Bandit.phi 0 (ucbBestPair V 0 r (prop3Bandit.phi 0)).1) r ∧
      Matrix.quadNorm V⁻¹ (prop3Bandit.barPhi 0 - prop3Bandit.phi 0 0) ≥ 10 ∧
      inner ℝ (prop3Bandit.phi 0 (ucbBestPair V 0 r (prop3Bandit.phi 0)).1)
          (ucbBestTheta V 0 (prop3Bandit.phi 0 (ucbBestPair V 0 r (prop3Bandit.phi 0)).1) r) <
        inner ℝ (prop3Bandit.barPhi 0) (ucbBestPair V 0 r prop3Bandit.barPhi).2 := by
  intro D V
  have hD_pos : ∀ i : Fin 3, 0 < D i := fun i ↦ by fin_cases i <;> · dsimp [D]; positivity
  have hV_pd : V.PosDef := Matrix.PosDef.diagonal hD_pos
  have hV_inv : V⁻¹ = Matrix.diagonal fun i ↦ (D i)⁻¹ :=
    inv_diagonal_of_ne_zero fun i ↦ (hD_pos i).ne'
  have hq_bar0 : 10 ≤ Matrix.quadNorm V⁻¹ (prop3Bandit.barPhi 0) := by
    rw [Matrix.quadNorm_def, hV_inv, quadNormSq_diagonal, Fin.sum_univ_three, prop3_barPhi_zero]
    refine Real.le_sqrt_of_sq_le ?_
    have ht0 : 0 ≤ (D 0)⁻¹ * (1 - prop3Eps) ^ 2 := mul_nonneg (inv_nonneg.mpr (hD_pos 0).le)
      (sq_nonneg _)
    have ht2 : (D 2)⁻¹ * (2 : ℝ) ^ 2 = 100 := by simp [D]; norm_num
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero,
      zero_pow (by norm_num : 2 ≠ 0), add_zero]
    linarith
  have hq_bar1 : Matrix.quadNorm V⁻¹ (prop3Bandit.barPhi 1) = 5 := by
    rw [Matrix.quadNorm_def, hV_inv, quadNormSq_diagonal, Fin.sum_univ_three, prop3_barPhi_one]
    have hsq : (D 0)⁻¹ * (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 +
        (D 1)⁻¹ * (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
        (D 2)⁻¹ * (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 5 ^ 2 := by
      simp [D]; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hq_phi00 : Matrix.quadNorm V⁻¹ (prop3Bandit.phi 0 0) ≤ 5 := by
    rw [Matrix.quadNorm_def, hV_inv, quadNormSq_diagonal, Fin.sum_univ_three]
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    simp only [prop3Bandit, prop3Phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      one_pow, mul_one, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    have h01 : (D 0)⁻¹ ≤ 25 := by
      simp only [D, Matrix.cons_val_zero]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 25) (by linarith)).trans_eq (by norm_num)
    linarith
  have hq_phi01 : Matrix.quadNorm V⁻¹ (prop3Bandit.phi 0 1) = 5 := by
    rw [Matrix.quadNorm_def, hV_inv, quadNormSq_diagonal, Fin.sum_univ_three]
    have hsq : (D 0)⁻¹ * prop3Bandit.phi 0 1 0 ^ 2 + (D 1)⁻¹ * prop3Bandit.phi 0 1 1 ^ 2 +
        (D 2)⁻¹ * prop3Bandit.phi 0 1 2 ^ 2 = 5 ^ 2 := by
      simp [prop3Bandit, prop3Phi, D]; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
  have hbar0_best : (ucbBestPair V 0 r prop3Bandit.barPhi).1 = 0 := by
    rw [ucbBestPair_fst, ucbBestAction_fin_two, ite_eq_right_iff]
    intro hlt
    simp only [ucbIndex_def, inner_zero_right, zero_add] at hlt
    nlinarith [hlt, hr, hq_bar0, hq_bar1]
  have hbar_val : inner ℝ (prop3Bandit.barPhi 0) (ucbBestPair V 0 r prop3Bandit.barPhi).2 =
      r * Matrix.quadNorm V⁻¹ (prop3Bandit.barPhi 0) := by
    rw [ucbBestPair_snd, ← ucbBestPair_fst, hbar0_best, inner_ucbBestTheta_eq hV_pd]
    simp
  have hphi_val : inner ℝ (prop3Bandit.phi 0 (ucbBestPair V 0 r (prop3Bandit.phi 0)).1)
      (ucbBestTheta V 0 (prop3Bandit.phi 0 (ucbBestPair V 0 r (prop3Bandit.phi 0)).1) r) ≤
        5 * r := by
    rw [ucbBestPair_fst, inner_ucbBestTheta_eq hV_pd]; simp only [inner_zero_right, zero_add]
    by_cases ha : ucbBestAction V 0 r (prop3Bandit.phi 0) = 0
    · rw [ha]; nlinarith [hq_phi00, hr]
    · have ha1 : ucbBestAction V 0 r (prop3Bandit.phi 0) = 1 :=
        Fin.ext (by
          have := (ucbBestAction V 0 r (prop3Bandit.phi 0)).isLt
          have := Fin.val_ne_of_ne ha
          omega)
      rw [ha1]; nlinarith [hq_phi01, hr]
  have hmis : Matrix.quadNorm V⁻¹ (prop3Bandit.barPhi 0 - prop3Bandit.phi 0 0) ≥ 10 := by
    rw [Matrix.quadNorm_def, hV_inv, quadNormSq_diagonal, Fin.sum_univ_three, prop3_barPhi_zero]
    refine Real.le_sqrt_of_sq_le ?_
    have ht0 : 0 ≤ (D 0)⁻¹ * (-prop3Eps) ^ 2 := mul_nonneg (inv_nonneg.mpr (hD_pos 0).le)
      (sq_nonneg _)
    simp only [prop3Bandit, prop3Phi, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_self, sub_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero]
    have ht2 : (D 2)⁻¹ * (2 : ℝ) ^ 2 = 100 := by simp [D]; norm_num
    nlinarith [ht0, ht2]
  refine ⟨hbar0_best, (ucbBestPair V 0 r (prop3Bandit.phi 0)).1.isLt.ne,
    by rw [ucbBestPair_snd, ucbBestPair_fst], hmis, ?_⟩
  rw [hbar_val]
  nlinarith [hq_bar0, hr, hphi_val]

private lemma prop3_hr_hat (k : ℕ) (ω : WitnessOmega 2) :
    1 ≤ alg3HatRadius prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta k ω := by
  rw [alg3HatRadius_def]; exact one_le_alg3Radius _ _ _ _

private lemma prop3_diag0 :
    ((1 / (5 : ℝ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      Matrix.diagonal ![1 / 25 + ((0 : ℕ) : ℝ), 1 / 25, 1 / 25] := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma prop3_Vtilde_of_acts (T n : ℕ) (hn : n ≤ T) {ω : WitnessOmega 2} (hω : ω ∈ prop3E T)
    (hacts : ∀ k < n, (alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta n ω).1 k = 0) :
    alg3TildeV prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω =
      Matrix.diagonal ![1 / 25 + (n : ℝ), 1 / 25, 1 / 25] := by
  have hS_lt : ∀ k < T, witnessS k ω = 0 := fun k hk ↦ Set.mem_iInter.mp hω.1 ⟨k, hk⟩
  rw [alg3TildeV_def, Matrix.ridgeDesign_def]
  have hx : ∀ k ∈ Finset.range n,
      Matrix.vecMulVec (prop3Bandit.phi (witnessS k ω)
        ((alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta n ω).1 k)).ofLp
        (prop3Bandit.phi (witnessS k ω)
        ((alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta n ω).1 k)).ofLp =
      Matrix.diagonal ![1, 0, 0] := fun k hk ↦ by
    have hklt := Finset.mem_range.mp hk
    rw [hS_lt k (hklt.trans_le hn), hacts k hklt]
    ext i j; fin_cases i <;> fin_cases j <;> simp [prop3Bandit, prop3Phi]
  rw [Finset.sum_congr rfl hx, Finset.sum_const, Finset.card_range]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  rw [nsmul_eq_mul]
  fin_cases i <;> fin_cases j <;> simp
  all_goals ring

private lemma prop3_Th_of_acts (T n : ℕ) (hn : n ≤ T) {ω : WitnessOmega 2} (hω : ω ∈ prop3E T)
    (hacts : ∀ k < n, (alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta n ω).1 k = 0) :
    alg3TildeThetaBar prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω = 0 := by
  have hS_lt : ∀ k < T, witnessS k ω = 0 := fun k hk ↦ Set.mem_iInter.mp hω.1 ⟨k, hk⟩
  rw [alg3TildeThetaBar_def, Matrix.ridgeEstimator_def]
  have hy : ∑ k ∈ Finset.range n,
      (inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi (witnessS k ω)
        ((alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω).1 k)) +
        prop3Eta k ω) • prop3Bandit.phi (witnessS k ω)
        ((alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta n ω).1 k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hklt := Finset.mem_range.mp hk
      rw [hS_lt k (hklt.trans_le hn), hacts k hklt, prop3_inner]
      simp [prop3Phi, prop3Eta]
  rw [hy, map_zero]

private lemma prop3_path (T n : ℕ) (hn : n ≤ T) {ω : WitnessOmega 2} (hω : ω ∈ prop3E T) :
    (∀ k < n, (alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta n ω).1 k = 0) ∧
    (alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω).2.1 = ⟨0, 0⟩ ∧
    (alg3Prefix prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω).2.2 = 0 := by
  have hS_lt : ∀ k < T, witnessS k ω = 0 := fun k hk ↦ Set.mem_iInter.mp hω.1 ⟨k, hk⟩
  have hU_lt : ∀ k < T, witnessU k ω ∈ Set.Ioc (0 : ℝ) 1 := fun k hk ↦
    Set.mem_iInter.mp hω.2 ⟨k, hk⟩
  induction n with
  | zero =>
    exact ⟨fun _ hk ↦ absurd hk (Nat.not_lt_zero _),
      by simp [alg3Prefix_zero], by simp [alg3Prefix_zero]⟩
  | succ n ih =>
    obtain ⟨hacts, hpd, hlast⟩ := ih (Nat.le_of_succ_le hn)
    have hnT : n < T := hn
    have hSn : witnessS n ω = 0 := hS_lt n hnT
    have hUn : witnessU n ω ∈ Set.Ioc (0 : ℝ) 1 := hU_lt n hnT
    have hVtilde := prop3_Vtilde_of_acts T n (Nat.le_of_succ_le hn) hω hacts
    have hTh_tilde := prop3_Th_of_acts T n (Nat.le_of_succ_le hn) hω hacts
    have hVhat : alg3HatV prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta n ω =
        Matrix.diagonal ![1 / 25 + ((0 : ℕ) : ℝ), 1 / 25, 1 / 25] := by
      rw [alg3HatV_def]; dsimp only; rw [hlast, Matrix.ridgeDesign_zero, prop3_diag0]
    have hTh_hat : alg3HatThetaBar prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta n ω = 0 := by
      rw [alg3HatThetaBar_def]; dsimp only; rw [hlast, Matrix.ridgeEstimator_zero]
    have hd_tilde := prop3_diag_step n (alg3TildeRadius prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta n ω) (by rw [alg3TildeRadius_def]; exact one_le_alg3Radius _ _ _ _)
    have hd_hat := prop3_diag_step 0 _ (prop3_hr_hat n ω)
    have htp : (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta n ω).1 = 0 := by
      rw [alg3TildePair_def, hVtilde, hTh_tilde]; exact hd_tilde.1
    have hhp : (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta n ω).1 = 0 := by
      rw [alg3HatPair_def, hVhat, hTh_hat]; exact hd_hat.1
    have hdlt : inner ℝ (prop3Bandit.phi (witnessS n ω)
          (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta n ω).1)
          (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta n ω).2 -
        inner ℝ (prop3Bandit.barPhi (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta n ω).1) (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
          witnessS prop3O prop3Eta n ω).2 < 0 := by
      rw [hSn, htp, alg3TildePrimePair_def, alg3TildePair_def, hSn, hVtilde, hTh_tilde,
        ucbBestPair_snd, ← ucbBestPair_fst]
      exact sub_neg.mpr hd_tilde.2.2.2.2
    have hprob0 : alg3RevealProb prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta n ω = 0 := by
      classical
      rw [alg3RevealProb_def, alg3PDStep_def, primalDualLearnStep_def]; dsimp only
      rw [htp, hhp, hpd, LinearContextualBandit.learnDiff_self]
      split_ifs with hcond
      · exfalso
        have hdlt0 := hdlt
        rw [htp] at hdlt0
        dsimp only at hcond
        simp only [zero_mul, sub_zero, add_zero] at hcond
        linarith [hcond.2, hdlt0]
      · rfl
    have hOn : prop3O n ω = 0 := by
      rw [prop3O_spec.2.1 n ω]
      split_ifs with hcond
      · exfalso; linarith [hprob0, hUn.1]
      · rfl
    have hpd_step : (alg3PDStep prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta n ω).1 = ⟨0, 0⟩ := by
      classical
      rw [alg3PDStep_def, primalDualLearnStep_def]; dsimp only
      rw [htp, hhp, hpd, LinearContextualBandit.learnDiff_self]
      split_ifs with hcond
      · exfalso
        have hdlt0 := hdlt
        rw [htp] at hdlt0
        dsimp only at hcond
        simp only [zero_mul, sub_zero, add_zero] at hcond
        linarith [hcond.2, hdlt0]
      · rfl
    refine ⟨fun k hk ↦ ?_, ?_, ?_⟩
    · rw [alg3Prefix_succ_fst]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hklt | rfl
      · rw [Function.update_of_ne hklt.ne, hacts k hklt]
      · rw [Function.update_self, alg3Action_def, hOn]
        split_ifs with h
        · exact absurd h zero_ne_one
        · exact hhp
    · rw [alg3Prefix_succ_pd, hpd_step]
    · rw [alg3Prefix_succ_lastIdx, hOn]
      split_ifs with h
      · exact absurd h zero_ne_one
      · exact hlast

private lemma prop3_Ot_of_mem (T t : ℕ) (ht : t < T) {ω : WitnessOmega 2} (hω : ω ∈ prop3E T) :
    prop3O t ω = 0 := by
  obtain ⟨hacts, hpd, hlast⟩ := prop3_path T t ht.le hω
  have hS_t : witnessS t ω = 0 := Set.mem_iInter.mp hω.1 ⟨t, ht⟩
  have hU_t : witnessU t ω ∈ Set.Ioc (0 : ℝ) 1 := Set.mem_iInter.mp hω.2 ⟨t, ht⟩
  have hVtilde := prop3_Vtilde_of_acts T t ht.le hω hacts
  have hTh_tilde := prop3_Th_of_acts T t ht.le hω hacts
  have hd := prop3_diag_step t (alg3TildeRadius prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
    witnessS prop3O prop3Eta t ω) (by rw [alg3TildeRadius_def]; exact one_le_alg3Radius _ _ _ _)
  have htp : (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta t ω).1 = 0 := by
    rw [alg3TildePair_def, hVtilde, hTh_tilde]; exact hd.1
  have hhp : (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta t ω).1 = 0 := by
    rw [alg3HatPair_def, alg3HatV_def, alg3HatThetaBar_def]
    dsimp only
    rw [hlast, Matrix.ridgeDesign_zero, Matrix.ridgeEstimator_zero, prop3_diag0]
    exact (prop3_diag_step 0 _ (prop3_hr_hat t ω)).1
  have hprob0 : alg3RevealProb prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta t ω = 0 := by
    classical
    rw [alg3RevealProb_def, alg3PDStep_def, primalDualLearnStep_def]; dsimp only
    rw [htp, hhp, hpd, LinearContextualBandit.learnDiff_self]
    have hdlt : inner ℝ (prop3Bandit.phi (witnessS t ω)
          (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta t ω).1)
          (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta t ω).2 -
        inner ℝ (prop3Bandit.barPhi 0) (alg3TildePair prop3Bandit 5 5 (1 / 2)
          (fun _ ↦ 0) witnessS prop3O prop3Eta t ω).2 < 0 := by
      rw [hS_t, alg3TildePrimePair_def, alg3TildePair_def, hS_t, hVtilde, hTh_tilde,
        ucbBestPair_snd, ← ucbBestPair_fst]
      exact sub_neg.mpr hd.2.2.2.2
    split_ifs with hcond
    · exfalso
      dsimp only at hcond
      simp only [zero_mul, sub_zero, add_zero] at hcond
      linarith [hcond.2, hdlt]
    · rfl
  rw [prop3O_spec.2.1 t ω]
  split_ifs with hcond
  · exfalso; linarith [hprob0, hU_t.1]
  · rfl

private lemma prop3_det_m {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {A : Ω → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i j, Measurable[m] (fun ω ↦ A ω i j)) :
    Measurable[m] (fun ω ↦ (A ω).det) := by
  rw [show (fun ω ↦ (A ω).det) = fun ω ↦ ∑ σ : Equiv.Perm (Fin d),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin d, A ω (σ i) i from
    funext fun ω ↦ Matrix.det_apply' (A ω)]
  exact Finset.measurable_sum Finset.univ fun σ _ ↦
    measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦ hA (σ i) i)

private lemma prop3_matrix_inv_entry {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} (hV : Measurable[m] V) (i j : Fin d) :
    Measurable[m] (fun ω ↦ (V ω)⁻¹ i j) := by
  have hVe : ∀ r c : Fin d, Measurable[m] (fun ω ↦ V ω r c) := fun r c ↦
    (@Matrix.measurable_apply (Fin d) (Fin d) ℝ _ r c).comp hV
  have hadj : Measurable[m] (fun ω ↦ (V ω).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]
    refine prop3_det_m fun r c ↦ ?_
    by_cases hr : r = j
    · subst hr; simp [measurable_const]
    · simpa [Matrix.updateRow_ne hr] using hVe r c
  rw [show (fun ω ↦ (V ω)⁻¹ i j) = fun ω ↦ (V ω).det⁻¹ * (V ω).adjugate i j from by
    ext ω; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
  exact (prop3_det_m hVe).inv.mul hadj

private lemma prop3_quadNorm_inv {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {V : Ω → Matrix (Fin d) (Fin d) ℝ} {w : Ω → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable[m] V) (hw : Measurable[m] w) :
    Measurable[m] (fun ω ↦ Matrix.quadNorm (V ω)⁻¹ (w ω)) := by
  have hw_i : ∀ i : Fin d, Measurable[m] (fun ω ↦ w ω i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp hw
  simp only [Matrix.quadNorm_def, Matrix.quadNormSq_def, dotProduct, Matrix.mulVec]
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ (hw_i i).mul ?_).sqrt
  exact Finset.measurable_sum Finset.univ fun j _ ↦ (prop3_matrix_inv_entry hV i j).mul (hw_i j)

private lemma prop3_measurable_of_fin_triple {Ω α : Type*} {m : MeasurableSpace Ω} {K A B : ℕ}
    [MeasurableSpace α] {X : Ω → Fin K} {Y : Ω → Fin A}
    {Z : Ω → Fin B} (hX : Measurable[m] X) (hY : Measurable[m] Y) (hZ : Measurable[m] Z)
    (f : Fin K → Fin A → Fin B → α) :
    Measurable[m] (fun ω ↦ f (X ω) (Y ω) (Z ω)) :=
  (Measurable.of_discrete (f := fun p : Fin K × Fin A × Fin B ↦ f p.1 p.2.1 p.2.2)).comp
    (hX.prodMk (hY.prodMk hZ))

private lemma prop3_measurable_covMis_term {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) (t : ℕ) :
    Measurable (fun ω ↦ (1 - O t ω) * min 1 (Matrix.quadNorm
      (alg3TildeV M B W δ beta0 S O η t ω)⁻¹
      (M.barPhi (alg3TildePair M B W δ beta0 S O η t ω).1 -
        M.phi (S t ω) (alg3Action M B W δ beta0 S O η t ω)))) := by
  have hm := alg3_measurable h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t
  have hpre_le : ℱ_pre t ≤ mΩ := (h_pre_ctx t).trans ((h_ctx_act t).trans (ℱ_act.le t))
  have hctx_le : ℱ_ctx t ≤ mΩ := (h_ctx_act t).trans (ℱ_act.le t)
  have hV_m := hm.1.mono hpre_le le_rfl
  have hS_m := (hS t).mono hctx_le le_rfl
  have htP_m := hm.2.2.2.1.mono hpre_le le_rfl
  have hact_m := hm.2.2.2.2.2.2.2.2.2.2.2.1.mono (ℱ_act.le t) le_rfl
  have hO_m := (hO t).mono (ℱ_act.le t) le_rfl
  have hdiff_m := prop3_measurable_of_fin_triple htP_m hS_m hact_m
    (fun a₁ k a₂ ↦ M.barPhi a₁ - M.phi k a₂)
  exact ((measurable_const (a := (1 : ℝ))).sub hO_m).mul
    ((measurable_const (a := (1 : ℝ))).min (prop3_quadNorm_inv hV_m hdiff_m))

private lemma prop3_measurable_covMis_gen {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω} {ℱ_act : Filtration ℕ mΩ}
    (h_pre_ctx : ∀ t, ℱ_pre t ≤ ℱ_ctx t) (h_ctx_act : ∀ t, ℱ_ctx t ≤ ℱ_act t)
    (h_act_pre : ∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) {K A d : ℕ} [NeZero A]
    (M : LinearContextualBandit K A d) (T : ℕ) (B W δ : ℝ) (beta0 : ℕ → ℝ)
    {S : ℕ → Ω → Fin K} {O η : ℕ → Ω → ℝ}
    (hS : ∀ t, Measurable[ℱ_ctx t] (S t)) (hO : ∀ t, Measurable[ℱ_act t] (O t))
    (hη_meas : ∀ t, Measurable[ℱ_pre (t + 1)] (η t)) :
    Measurable (alg3CovariateMismatch M T B W δ beta0 S O η) := by
  rw [show alg3CovariateMismatch M T B W δ beta0 S O η = fun ω ↦
      ∑ t : Fin T, (1 - O t.1 ω) * min 1 (Matrix.quadNorm
        (alg3TildeV M B W δ beta0 S O η t.1 ω)⁻¹
        (M.barPhi (alg3TildePair M B W δ beta0 S O η t.1 ω).1 -
          M.phi (S t.1 ω) (alg3Action M B W δ beta0 S O η t.1 ω))) from
    funext (alg3CovariateMismatch_def M T B W δ beta0 S O η)]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    prop3_measurable_covMis_term h_pre_ctx h_ctx_act h_act_pre M B W δ beta0 hS hO hη_meas t.1

private lemma prop3_measurable_covMis :
    Measurable (alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta) :=
  prop3_measurable_covMis_gen (witness_pre_le_ctx 2) (witness_ctx_le_filtration 2)
    (witness_filtration_le_pre_succ 2) prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
    measurable_witnessS prop3O_spec.1 (fun _ ↦ measurable_const (a := (0 : ℝ)))

private lemma prop3_mismatch_gt :
    2 * (3 : ℝ) * Real.log (((3 : ℝ) + 1000 * 5 ^ 2 * prop3L ^ 2) / 3) <
      ∫ ω, alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta ω ∂prop3P := by
  have : IsProbabilityMeasure prop3P :=
    isProbabilityMeasure_witnessMeasure prop3Bandit.pStar_nonneg prop3Bandit.pStar_sum_one
  have hO_bin := prop3O_spec.2.2.1
  have hmis_nn : ∀ ω, 0 ≤ alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta ω := fun ω ↦ by
    rw [alg3CovariateMismatch_def]
    refine Finset.sum_nonneg fun t _ ↦
      mul_nonneg ?_ (le_min zero_le_one (Matrix.quadNorm_nonneg _ _))
    rcases hO_bin t.1 ω with h0 | h1 <;> linarith
  have hmis_bd : ∀ ω, alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta ω ≤ 1000 := fun ω ↦ by
    rw [alg3CovariateMismatch_def]
    calc ∑ t : Fin 1000, (1 - prop3O t.1 ω) * min 1 (Matrix.quadNorm
            (alg3TildeV prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω)⁻¹
            (prop3Bandit.barPhi (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
              witnessS prop3O prop3Eta t.1 ω).1 -
              prop3Bandit.phi (witnessS t.1 ω) (alg3Action prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                witnessS prop3O prop3Eta t.1 ω)))
        ≤ ∑ _ : Fin 1000, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
          rcases hO_bin t.1 ω with h0 | h1
          · rw [h0, sub_zero, one_mul]; exact min_le_left _ _
          · rw [h1, sub_self, zero_mul]; exact zero_le_one
      _ = 1000 := by simp
  have hmis_int : Integrable (alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta) prop3P :=
    Integrable.of_bound prop3_measurable_covMis.aestronglyMeasurable 1000 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (hmis_nn ω)]; exact hmis_bd ω)
  have hm_ind : Integrable ((prop3E 1000).indicator fun _ ↦ (1000 : ℝ)) prop3P :=
    (integrable_const _).indicator (prop3E_meas 1000)
  have hpw : ∀ ω, (prop3E 1000).indicator (fun _ ↦ (1000 : ℝ)) ω ≤
      alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta ω := fun ω ↦ by
    by_cases hω : ω ∈ prop3E 1000
    · rw [Set.indicator_of_mem hω, alg3CovariateMismatch_def]
      calc (1000 : ℝ) = ∑ _ : Fin 1000, (1 : ℝ) := by simp
        _ ≤ ∑ t : Fin 1000, (1 - prop3O t.1 ω) * min 1 _ := Finset.sum_le_sum fun t _ ↦ by
            obtain ⟨hacts, _, hlast⟩ := prop3_path 1000 t.1 t.isLt.le hω
            have hS_t : witnessS t.1 ω = 0 := Set.mem_iInter.mp hω.1 t
            have hVtilde := prop3_Vtilde_of_acts 1000 t.1 t.isLt.le hω hacts
            have hTh_tilde := prop3_Th_of_acts 1000 t.1 t.isLt.le hω hacts
            have hd := prop3_diag_step t.1 (alg3TildeRadius prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
              witnessS prop3O prop3Eta t.1 ω) (by
              rw [alg3TildeRadius_def]; exact one_le_alg3Radius _ _ _ _)
            have htp : (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                witnessS prop3O prop3Eta t.1 ω).1 = 0 := by
              rw [alg3TildePair_def, hVtilde, hTh_tilde]; exact hd.1
            have hOt := prop3_Ot_of_mem 1000 t.1 t.isLt hω
            have hact0 : alg3Action prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                witnessS prop3O prop3Eta t.1 ω = 0 := by
              rw [alg3Action_def, hOt, ite_eq_right_iff.mpr fun h ↦ absurd h zero_ne_one,
                alg3HatPair_def, alg3HatV_def, alg3HatThetaBar_def]
              dsimp only
              rw [hlast, Matrix.ridgeDesign_zero, Matrix.ridgeEstimator_zero, prop3_diag0]
              exact (prop3_diag_step 0 _ (prop3_hr_hat t.1 ω)).1
            rw [hOt, sub_zero, one_mul, htp, hact0, hS_t, hVtilde]
            exact le_min le_rfl ((by norm_num : (1 : ℝ) ≤ 10).trans hd.2.2.2.1)
    · rw [Set.indicator_of_notMem hω]
      exact hmis_nn ω
  have hint_ge := integral_mono hm_ind hmis_int hpw
  rw [integral_indicator (prop3E_meas 1000), setIntegral_const, smul_eq_mul] at hint_ge
  have h999 : (999 : ℝ) ≤ prop3P.real (prop3E 1000) * 1000 := by
    have hp := prop3E_prob 1000; norm_num [prop3Eps] at hp; linarith
  have hlog1 : 2 * (3 : ℝ) * Real.log (((3 : ℝ) + 1000 * 5 ^ 2 * prop3L ^ 2) / 3) ≤ 396 := by
    linarith [prop3_log_bound 1000 (by norm_num)]
  linarith

private lemma prop3_beta_term_le :
    5 * ∑ t : Fin 10000000, ∫ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2)
      (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω ∂prop3P ≤ 150000 := by
  have : IsProbabilityMeasure prop3P :=
    isProbabilityMeasure_witnessMeasure prop3Bandit.pStar_nonneg prop3Bandit.pStar_sum_one
  have hO_m := prop3O_spec.1
  have hE_prob7 := prop3E_prob 10000000
  norm_num [prop3Eps] at hE_prob7
  have hstep_bd : ∀ t : Fin 10000000, ∫ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2)
      (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω ∂prop3P ≤ (3 : ℝ) * (1 / 1000 : ℝ) := fun t ↦ by
    have hm_b : Measurable (alg3BetaFinal prop3Bandit 5 5 (1 / 2)
        (fun _ ↦ 0) witnessS prop3O prop3Eta t.1) :=
      ((alg3_measurable (ℱ_act := witnessFiltration 2) (witness_pre_le_ctx 2)
        (witness_ctx_le_filtration 2) (witness_filtration_le_pre_succ 2) prop3Bandit 5 5 (1 / 2)
        (fun _ ↦ 0) (η := prop3Eta) measurable_witnessS hO_m
        (fun _ ↦ measurable_const (a := (0 : ℝ))) t.1).2.2.2.2.2.2.2.2.2.2.1).mono
        ((witness_ctx_le_act 2 t.1).trans (witness_act_le_top 2 t.1)) le_rfl
    have hint_b : Integrable (alg3BetaFinal prop3Bandit 5 5 (1 / 2)
        (fun _ ↦ 0) witnessS prop3O prop3Eta t.1) prop3P :=
      Integrable.of_bound hm_b.aestronglyMeasurable 3 (ae_of_all _ fun ω ↦ by
        have hinv := alg3Prefix_pd_invariants prop3Bandit (B := 5) (by norm_num) 5 (1 / 2)
          (fun _ ↦ le_rfl) witnessS prop3O prop3Eta t.1 ω
        rw [Real.norm_of_nonneg hinv.2.2.2.2.2.2.1]
        exact hinv.2.2.2.2.2.2.2.trans (prop3_learnDiff_le _ _))
    have hind_c : Integrable ((prop3E 10000000)ᶜ.indicator fun _ ↦ (3 : ℝ)) prop3P :=
      (integrable_const _).indicator (prop3E_meas 10000000).compl
    have hpw_b : ∀ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta t.1 ω ≤
          (prop3E 10000000)ᶜ.indicator (fun _ ↦ (3 : ℝ)) ω := fun ω ↦ by
      by_cases hω : ω ∈ prop3E 10000000
      · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω)]
        obtain ⟨hacts, _, hlast⟩ := prop3_path 10000000 t.1 t.isLt.le hω
        have hinv := alg3Prefix_pd_invariants prop3Bandit (B := 5) (by norm_num) 5 (1 / 2)
          (fun _ ↦ le_rfl) witnessS prop3O prop3Eta t.1 ω
        have hVtilde := prop3_Vtilde_of_acts 10000000 t.1 t.isLt.le hω hacts
        have hTh_tilde := prop3_Th_of_acts 10000000 t.1 t.isLt.le hω hacts
        have htp : (alg3TildePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta t.1 ω).1 = 0 := by
          rw [alg3TildePair_def, hVtilde, hTh_tilde]
          exact (prop3_diag_step t.1 _ (by
            rw [alg3TildeRadius_def]; exact one_le_alg3Radius _ _ _ _)).1
        have hhp : (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta t.1 ω).1 = 0 := by
          rw [alg3HatPair_def, alg3HatV_def, alg3HatThetaBar_def]
          dsimp only
          rw [hlast, Matrix.ridgeDesign_zero, Matrix.ridgeEstimator_zero, prop3_diag0]
          exact (prop3_diag_step 0 _ (prop3_hr_hat t.1 ω)).1
        rw [htp, hhp, LinearContextualBandit.learnDiff_self] at hinv
        exact hinv.2.2.2.2.2.2.2
      · rw [Set.indicator_of_mem (Set.mem_compl hω)]
        have hinv := alg3Prefix_pd_invariants prop3Bandit (B := 5) (by norm_num) 5 (1 / 2)
          (fun _ ↦ le_rfl) witnessS prop3O prop3Eta t.1 ω
        exact hinv.2.2.2.2.2.2.2.trans (prop3_learnDiff_le _ _)
    have := integral_mono hint_b hind_c hpw_b
    rw [integral_indicator (prop3E_meas 10000000).compl, setIntegral_const, smul_eq_mul] at this
    have hc : prop3P.real (prop3E 10000000)ᶜ ≤ 1 / 1000 := by
      rw [measureReal_compl (prop3E_meas 10000000), probReal_univ]; linarith
    nlinarith [this, hc]
  calc 5 * ∑ t : Fin 10000000, ∫ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2)
          (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω ∂prop3P
      ≤ 5 * ∑ _ : Fin 10000000, ((3 : ℝ) * (1 / 1000 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep_bd t) (by norm_num)
    _ = 150000 := by simp; norm_num

private lemma prop3_measurable_loss :
    Measurable (alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta) := by
  have hO_m := prop3O_spec.1
  have : alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0) witnessS prop3O prop3Eta =
      fun ω ↦ ∑ t : Fin 10000000, (prop3Bandit.uStar (witnessS t.1 ω) -
          inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi (witnessS t.1 ω)
            (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
              witnessS prop3O prop3Eta t.1 ω).1)) * prop3O t.1 ω +
        ∑ t : Fin 10000000, (prop3Bandit.vStar - inner ℝ prop3Bandit.thetaStar
          (prop3Bandit.barPhi (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
            witnessS prop3O prop3Eta t.1 ω).1)) * (1 - prop3O t.1 ω) :=
    funext fun ω ↦ alg3BanditLoss_def _ _ _ _ _ _ _ _ _ ω
  rw [this]
  refine (Finset.measurable_sum Finset.univ fun t _ ↦ ?_).add
    (Finset.measurable_sum Finset.univ fun t _ ↦ ?_)
  · have hm' := alg3_measurable (ℱ_act := witnessFiltration 2) (witness_pre_le_ctx 2)
      (witness_ctx_le_filtration 2) (witness_filtration_le_pre_succ 2) prop3Bandit 5 5 (1 / 2)
      (fun _ ↦ 0) (η := prop3Eta) measurable_witnessS hO_m
      (fun _ ↦ measurable_const (a := (0 : ℝ))) t.1
    have hSt := (measurable_witnessS (K := 2) t.1).mono
      ((witness_ctx_le_act 2 t.1).trans (witness_act_le_top 2 t.1)) le_rfl
    have htp := hm'.2.2.2.2.2.2.2.1.mono
      ((witness_ctx_le_act 2 t.1).trans (witness_act_le_top 2 t.1)) le_rfl
    have hOt := (hO_m t.1).mono ((witnessFiltration 2).le t.1) le_rfl
    exact (((Measurable.of_discrete (f := prop3Bandit.uStar)).comp hSt).sub
      ((Measurable.of_discrete (f := fun p : Fin 2 × Fin 2 ↦
        inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi p.1 p.2))).comp
        (hSt.prodMk htp))).mul hOt
  · have hm' := alg3_measurable (ℱ_act := witnessFiltration 2) (witness_pre_le_ctx 2)
      (witness_ctx_le_filtration 2) (witness_filtration_le_pre_succ 2) prop3Bandit 5 5 (1 / 2)
      (fun _ ↦ 0) (η := prop3Eta) measurable_witnessS hO_m
      (fun _ ↦ measurable_const (a := (0 : ℝ))) t.1
    have hht := hm'.2.2.2.2.2.1.mono ((witness_pre_le_ctx 2 t.1).trans
      ((witness_ctx_le_act 2 t.1).trans (witness_act_le_top 2 t.1))) le_rfl
    have hOt := (hO_m t.1).mono ((witnessFiltration 2).le t.1) le_rfl
    exact (measurable_const.sub ((Measurable.of_discrete (f := fun a : Fin 2 ↦
      inner ℝ prop3Bandit.thetaStar (prop3Bandit.barPhi a))).comp hht)).mul
        (measurable_const.sub hOt)

private lemma prop3_loss_gt
    (hRew : ∀ k a, inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi k a) ∈ Set.Icc 0 1) :
    Real.sqrt (8 * 10000000 * 3 * alg3Gamma 3 10000000 5 prop3L (1 / 2) ^ 2 *
      Real.log (((3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2) / 3)) +
      5 * ∑ t : Fin 10000000, ∫ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2)
        (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω ∂prop3P <
      ∫ ω, alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta ω ∂prop3P := by
  have : IsProbabilityMeasure prop3P :=
    isProbabilityMeasure_witnessMeasure prop3Bandit.pStar_nonneg prop3Bandit.pStar_sum_one
  have hO_bin := prop3O_spec.2.2.1
  have hE_prob7 := prop3E_prob 10000000
  norm_num [prop3Eps] at hE_prob7
  have hgamma : alg3Gamma 3 10000000 5 prop3L (1 / 2) ≤ 16 := by
    rw [alg3Gamma_def]
    have hlog2 : Real.log (1 / (1 / 2 : ℝ)) ≤ 1 := by
      rw [show (1 / (1 / 2 : ℝ) : ℝ) = 2 by norm_num]
      exact (Real.log_le_sub_one_of_pos zero_lt_two).trans_eq (by norm_num)
    have hlogL : Real.log (1 + (10000000 : ℝ) * 5 ^ 2 * prop3L ^ 2 / 3) ≤ 66 := by
      rw [show (1 : ℝ) + (10000000 : ℝ) * 5 ^ 2 * prop3L ^ 2 / 3 =
          ((3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2) / 3 by ring]
      exact prop3_log_bound 10000000 le_rfl
    have hsq : Real.sqrt (2 * Real.log (1 / (1 / 2 : ℝ)) +
        3 * Real.log (1 + (10000000 : ℝ) * 5 ^ 2 * prop3L ^ 2 / 3)) ≤ 15 := by
      refine Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    linarith
  have hsqrt : Real.sqrt (8 * 10000000 * 3 * alg3Gamma 3 10000000 5 prop3L (1 / 2) ^ 2 *
      Real.log (((3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2) / 3)) ≤ 2100000 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hγ_nn : 0 ≤ alg3Gamma 3 10000000 5 prop3L (1 / 2) :=
      zero_le_one.trans (one_le_alg3Gamma _ _ _ _ _)
    have hlogL := prop3_log_bound 10000000 le_rfl
    have hlog_nn : 0 ≤ Real.log (((3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2) / 3) :=
      Real.log_nonneg (by norm_num [prop3L])
    nlinarith [sq_nonneg (alg3Gamma 3 10000000 5 prop3L (1 / 2)), hgamma, hlogL, hlog_nn]
  have hbeta_term := prop3_beta_term_le
  have hint_loss : Integrable (alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0)
      witnessS prop3O prop3Eta) prop3P :=
    Integrable.of_bound prop3_measurable_loss.aestronglyMeasurable 10000000 (ae_of_all _ fun ω ↦ by
      rw [alg3BanditLoss_def, Real.norm_of_nonneg (add_nonneg
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
          (prop3Bandit.inner_phi_le_uStar _ _))
          (by rcases hO_bin t.1 ω with h | h <;> simp [h]))
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
          (prop3Bandit.inner_barPhi_le_vStar _))
          (by rcases hO_bin t.1 ω with h | h <;> simp [h])))]
      rw [← Finset.sum_add_distrib]
      calc ∑ t : Fin 10000000, ((prop3Bandit.uStar (witnessS t.1 ω) -
              inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi (witnessS t.1 ω)
                (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                  witnessS prop3O prop3Eta t.1 ω).1)) * prop3O t.1 ω +
            (prop3Bandit.vStar - inner ℝ prop3Bandit.thetaStar
              (prop3Bandit.barPhi (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                witnessS prop3O prop3Eta t.1 ω).1)) * (1 - prop3O t.1 ω))
          ≤ ∑ _ : Fin 10000000, (1 : ℝ) := Finset.sum_le_sum fun t _ ↦ by
            have hu := prop3Bandit.uStar_mem_Icc_of_unit_rewards hRew (witnessS t.1 ω)
            have hv := prop3Bandit.vStar_mem_Icc_of_unit_rewards hRew
            have hr1 := hRew (witnessS t.1 ω) (alg3TildePrimePair prop3Bandit 5 5 (1 / 2)
              (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω).1
            have hr2 := prop3Bandit.inner_thetaStar_barPhi_mem_Icc hRew
              (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                witnessS prop3O prop3Eta t.1 ω).1
            rcases hO_bin t.1 ω with h0 | h1
            · simp [h0]; linarith [hv.2, hr2.1]
            · simp [h1]; linarith [hu.2, hr1.1]
        _ = 10000000 := by simp)
  have hind_loss : Integrable ((prop3E 10000000).indicator fun _ ↦ (10000000 : ℝ)) prop3P :=
    (integrable_const _).indicator (prop3E_meas 10000000)
  have hpw_loss : ∀ ω, (prop3E 10000000).indicator (fun _ ↦ (10000000 : ℝ)) ω ≤
      alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0)
        witnessS prop3O prop3Eta ω := fun ω ↦ by
    by_cases hω : ω ∈ prop3E 10000000
    · rw [Set.indicator_of_mem hω, alg3BanditLoss_def]
      have h1 : 0 ≤ ∑ t : Fin 10000000, (prop3Bandit.uStar (witnessS t.1 ω) -
          inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi (witnessS t.1 ω)
            (alg3TildePrimePair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
              witnessS prop3O prop3Eta t.1 ω).1)) * prop3O t.1 ω :=
        Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
          (prop3Bandit.inner_phi_le_uStar _ _))
          (by rcases hO_bin t.1 ω with h | h <;> simp [h])
      have h2 : (10000000 : ℝ) ≤ ∑ t : Fin 10000000, (prop3Bandit.vStar -
          inner ℝ prop3Bandit.thetaStar (prop3Bandit.barPhi (alg3HatPair prop3Bandit 5 5 (1 / 2)
            (fun _ ↦ 0) witnessS prop3O prop3Eta t.1 ω).1)) * (1 - prop3O t.1 ω) := by
        calc (10000000 : ℝ) = ∑ _ : Fin 10000000, (1 : ℝ) := by simp
          _ ≤ _ := Finset.sum_le_sum fun t _ ↦ by
              obtain ⟨_, _, hlast⟩ := prop3_path 10000000 t.1 t.isLt.le hω
              have hhp : (alg3HatPair prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0)
                  witnessS prop3O prop3Eta t.1 ω).1 = 0 := by
                rw [alg3HatPair_def, alg3HatV_def, alg3HatThetaBar_def]
                dsimp only
                rw [hlast, Matrix.ridgeDesign_zero, Matrix.ridgeEstimator_zero, prop3_diag0]
                exact (prop3_diag_step 0 _ (prop3_hr_hat t.1 ω)).1
              have hOt := prop3_Ot_of_mem 10000000 t.1 t.isLt hω
              have hin0 : inner ℝ prop3Bandit.thetaStar (prop3Bandit.barPhi 0) = 0 := by
                rw [LinearContextualBandit.inner_thetaStar_barPhi, Fin.sum_univ_two,
                  prop3_inner, prop3_inner]
                norm_num [prop3Phi]
              rw [hOt, hhp, prop3_vStar, hin0]; norm_num
      linarith
    · rw [Set.indicator_of_notMem hω, alg3BanditLoss_def]
      refine add_nonneg (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
        (prop3Bandit.inner_phi_le_uStar _ _)) (by rcases hO_bin t.1 ω with h | h <;> simp [h]))
        (Finset.sum_nonneg fun t _ ↦ mul_nonneg (sub_nonneg.mpr
          (prop3Bandit.inner_barPhi_le_vStar _))
          (by rcases hO_bin t.1 ω with h | h <;> simp [h]))
  have := integral_mono hind_loss hint_loss hpw_loss
  rw [integral_indicator (prop3E_meas 10000000), setIntegral_const, smul_eq_mul] at this
  have hloss_ge : (9990000 : ℝ) ≤ ∫ ω, alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2)
      (fun _ ↦ 0) witnessS prop3O prop3Eta ω ∂prop3P := by nlinarith [this, hE_prob7]
  linarith

/-- Erratum 3 (`UCB.tex:17-33`, `proofs.tex:427-433`): on a `2 × 2 × 3` `[0, 1]`-reward bandit
with `0 ≤ u^*_s - v^* ≤ 1`, `B = 5 > 2|A|`, `W = 5`, `L = 2 * 10^10`, `δ = 1 / 2`, and `beta0 = 0`,
both the implicitly claimed elliptical-potential bound `E[alg3CovariateMismatch] ≤ 2 d log(...)`
(at `T = 1000`) and Proposition 3's literal `E[BLL_T]` bound (at `T = 10000000`) fail strictly. -/
theorem erratum_prop3_covariate_mismatch :
    (∀ k a, inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi k a) ∈ Set.Icc 0 1) ∧
      (∀ s, 0 ≤ prop3Bandit.uStar s - prop3Bandit.vStar ∧
        prop3Bandit.uStar s - prop3Bandit.vStar ≤ 1) ∧
      (∀ k a, ‖prop3Bandit.phi k a‖ ≤ prop3L) ∧
      ‖prop3Bandit.thetaStar‖ ≤ 5 ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ_pre ℱ_ctx : ℕ → MeasurableSpace Ω)
        (ℱ_act : Filtration ℕ mΩ) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : ℕ → Ω → Fin 2) (O η : ℕ → Ω → ℝ),
        (∀ t, ℱ_pre t ≤ ℱ_ctx t) ∧ (∀ t, ℱ_ctx t ≤ ℱ_act t) ∧ (∀ t, ℱ_act t ≤ ℱ_pre (t + 1)) ∧
        (∀ t, Measurable[ℱ_ctx t] (S t)) ∧ iIndepFun S P ∧
        (∀ t k, P.real {ω | S t ω = k} = prop3Bandit.pStar k) ∧
        (∀ t, Measurable[ℱ_pre (t + 1)] (η t)) ∧
        IsCondSubgaussian ℱ_act P η 1 ∧
        (∀ t, Measurable[ℱ_act t] (O t)) ∧ (∀ t ω, O t ω = 0 ∨ O t ω = 1) ∧
        (∀ t, P[O t | ℱ_ctx t] =ᵐ[P]
          alg3RevealProb prop3Bandit 5 5 (1 / 2) (fun _ ↦ 0) S O η t) ∧
        2 * (3 : ℝ) * Real.log (((3 : ℝ) + 1000 * 5 ^ 2 * prop3L ^ 2) / 3) <
          ∫ ω, alg3CovariateMismatch prop3Bandit 1000 5 5 (1 / 2) (fun _ ↦ 0) S O η ω ∂P ∧
        Real.sqrt (8 * 10000000 * 3 * alg3Gamma 3 10000000 5 prop3L (1 / 2) ^ 2 *
          Real.log (((3 : ℝ) + 10000000 * 5 ^ 2 * prop3L ^ 2) / 3)) +
          5 * ∑ t : Fin 10000000, ∫ ω, alg3BetaFinal prop3Bandit 5 5 (1 / 2)
            (fun _ ↦ 0) S O η t.1 ω ∂P <
          ∫ ω, alg3BanditLoss prop3Bandit 10000000 5 5 (1 / 2) (fun _ ↦ 0) S O η ω ∂P := by
  have hRew : ∀ k a, inner ℝ prop3Bandit.thetaStar (prop3Bandit.phi k a) ∈ Set.Icc 0 1 :=
    fun k a ↦ by rw [prop3_inner]; fin_cases k <;> fin_cases a <;> norm_num [prop3Phi]
  have hGap : ∀ s, 0 ≤ prop3Bandit.uStar s - prop3Bandit.vStar ∧
      prop3Bandit.uStar s - prop3Bandit.vStar ≤ 1 := fun s ↦ by
    rw [prop3_uStar, prop3_vStar]; norm_num
  have hPhi : ∀ k a, ‖prop3Bandit.phi k a‖ ≤ prop3L := fun k a ↦ by
    have hsq : ‖prop3Bandit.phi k a‖ ^ 2 ≤ prop3L ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases k <;> fin_cases a <;>
        simp [prop3Bandit, prop3Phi, Fin.sum_univ_three] <;> norm_num [prop3L]
    nlinarith [norm_nonneg (prop3Bandit.phi k a), show (0 : ℝ) ≤ prop3L by norm_num [prop3L]]
  have hTh : ‖prop3Bandit.thetaStar‖ ≤ 5 := by
    have hsq : ‖prop3Bandit.thetaStar‖ ^ 2 ≤ 5 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [prop3Bandit, Fin.sum_univ_three]
    nlinarith [norm_nonneg prop3Bandit.thetaStar]
  have hp0 := prop3Bandit.pStar_nonneg
  have hp1 := prop3Bandit.pStar_sum_one
  have : IsProbabilityMeasure prop3P := isProbabilityMeasure_witnessMeasure hp0 hp1
  exact ⟨hRew, hGap, hPhi, hTh, WitnessOmega 2, inferInstance, witnessPre 2, witnessCtx 2,
    witnessFiltration 2, prop3P, inferInstance, witnessS, prop3O, prop3Eta, witness_pre_le_ctx 2,
    witness_ctx_le_filtration 2, witness_filtration_le_pre_succ 2, measurable_witnessS,
    iIndepFun_witnessS hp0 hp1, measureReal_witnessS_eq hp0 hp1, fun _ ↦ measurable_const,
    zeroEta_isCondSubgaussianSeq hp0 hp1, prop3O_spec.1, prop3O_spec.2.2.1,
    prop3O_spec.2.2.2, prop3_mismatch_gt, prop3_loss_gt hRew⟩

end Erratum3

/-! ### 2. Erratum 4: Ellipsoid Reward & Context Bias (`proof_with_learing_context.tex`) -/

section Erratum4

private noncomputable def prop4Phi : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1)
  | 0, 0 => WithLp.toLp 2 ![1]
  | 0, 1 => WithLp.toLp 2 ![0]
  | 1, 0 => WithLp.toLp 2 ![0]
  | 1, 1 => WithLp.toLp 2 ![1]

/-- `2 × 2 × 1` `[0, 1]`-reward linear contextual bandit refuting the uniform-ellipsoid reward
bound and collapsed context-mismatch bounds in the proof of Proposition 4
(`UCB.tex:120-137`, `proof_with_learing_context.tex:168,251,259`). -/
noncomputable def prop4Bandit : LinearContextualBandit 2 2 1 where
  phi := prop4Phi
  thetaStar := WithLp.toLp 2 ![1]
  pStar := ![1 / 2, 1 / 2]
  pStar_nonneg k := by fin_cases k <;> norm_num
  pStar_sum_one := by simp [Fin.sum_univ_two]; norm_num

private lemma prop4_inner (k a : Fin 2) :
    inner ℝ prop4Bandit.thetaStar (prop4Bandit.phi k a) = prop4Phi k a 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [prop4Bandit, RCLike.inner_apply]

/-- Erratum 4 (`UCB.tex:120-137`, `proof_with_learing_context.tex:168,251,259`): on a `2 × 2 × 1`
`[0, 1]`-reward bandit with `W = 1`, `L = 1`, `T = 1`, and `δ = 1 / 2`, there exist parameters
`θ ∈ C̃_0` and `p̃ ∈ P̃_0` violating `⟨φ(s, a), θ⟩ ≤ 1`, violating the collapsed bias bound
`∑ k (p̃_k - p^*_k) ⟨φ(k, a), θ⟩ ≤ ∑ k (p̃_k - p^*_k)`, and violating the collapsed learning-loss
bound `‖∑ k (φ(k, a₁) - φ(k, a₂)) (p^*_k - p̃_k)‖ ‖θ_*‖ ≤ W L |∑ k (p^*_k - p̃_k)|`. -/
theorem erratum_prop4_ellipsoid_reward_and_bias_bound :
    (∀ k a, inner ℝ prop4Bandit.thetaStar (prop4Bandit.phi k a) ∈ Set.Icc 0 1) ∧
      (∀ k a, ‖prop4Bandit.phi k a‖ ≤ 1) ∧
      ‖prop4Bandit.thetaStar‖ ≤ 1 ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (S : ℕ → Ω → Fin 2) (O η : ℕ → Ω → ℝ)
        (θ : EuclideanSpace ℝ (Fin 1)) (pTilde : Fin 2 → ℝ),
        (∀ ω : Ω,
          θ ∈ ellipsoid (alg4TildeV prop4Bandit 1 5 1 (1 / 2) (fun _ ↦ 0) S O η 0 ω)
            (alg4TildeThetaBar prop4Bandit 1 5 1 (1 / 2) (fun _ ↦ 0) S O η 0 ω)
            (alg4TildeRadius prop4Bandit 1 5 1 (1 / 2) (fun _ ↦ 0) S O η 0 ω) ∧
          pTilde ∈ contextConfSet (alg4PHat prop4Bandit S 0 ω)
            (alg4Zeta prop4Bandit 1 (1 / 2) S 0 ω)) ∧
        (1 : ℝ) < inner ℝ (prop4Bandit.phi 0 0) θ ∧
        (∑ k : Fin 2, (pTilde k - prop4Bandit.pStar k)) <
          ∑ k : Fin 2, (pTilde k - prop4Bandit.pStar k) * inner ℝ (prop4Bandit.phi k 0) θ ∧
        1 * 1 * |∑ k : Fin 2, (prop4Bandit.pStar k - pTilde k)| <
          ‖∑ k : Fin 2, (prop4Bandit.pStar k - pTilde k) •
              (prop4Bandit.phi k 0 - prop4Bandit.phi k 1)‖ *
            ‖prop4Bandit.thetaStar‖ := by
  have hRew : ∀ k a, inner ℝ prop4Bandit.thetaStar (prop4Bandit.phi k a) ∈ Set.Icc 0 1 :=
    fun k a ↦ by rw [prop4_inner]; fin_cases k <;> fin_cases a <;> norm_num [prop4Phi]
  have hPhi : ∀ k a, ‖prop4Bandit.phi k a‖ ≤ 1 := fun k a ↦ by
    have hsq : ‖prop4Bandit.phi k a‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      fin_cases k <;> fin_cases a <;> simp [prop4Bandit, prop4Phi]
    nlinarith [norm_nonneg (prop4Bandit.phi k a)]
  have hTh : ‖prop4Bandit.thetaStar‖ ≤ 1 := by
    have hsq : ‖prop4Bandit.thetaStar‖ ^ 2 ≤ 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]; simp [prop4Bandit]
    nlinarith [norm_nonneg prop4Bandit.thetaStar]
  let p := prop4Bandit.pStar
  have hp0 : ∀ k, 0 ≤ p k := prop4Bandit.pStar_nonneg
  have hp1 : ∑ k, p k = 1 := prop4Bandit.pStar_sum_one
  let P := witnessMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_witnessMeasure hp0 hp1
  let θ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  let pTilde : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  refine ⟨hRew, hPhi, hTh, WitnessOmega 2, inferInstance, P, inferInstance,
    witnessS, (fun _ _ ↦ 0), witnessEta, θ, pTilde, fun ω ↦ ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_ellipsoid_iff, alg4TildeRadius_def, alg4TildeV_def, alg4TildeThetaBar_def,
      Matrix.ridgeDesign_zero, Matrix.ridgeEstimator_zero, alg3Radius_def]
    simp only [one_pow, pow_one, div_one, one_smul, sub_zero,
      Matrix.quadNorm_one, Matrix.det_one, Real.log_one, add_zero, one_div, inv_inv]
    have hnorm : ‖θ‖ = 2 := by
      have hsq : ‖θ‖ ^ 2 = 2 ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [θ]
      nlinarith [norm_nonneg θ]
    have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hsqrt : (1 : ℝ) < Real.sqrt (2 * Real.log (2 : ℝ)) := by
      rw [Real.lt_sqrt zero_le_one]; linarith
    linarith [hnorm]
  · rw [mem_contextConfSet_iff]
    refine ⟨fun k ↦ by fin_cases k <;> norm_num [pTilde],
      by simp [pTilde, Fin.sum_univ_two]; norm_num, fun k ↦ ?_⟩
    rw [alg4Zeta_def, alg4PHat_def]
    dsimp only
    rw [empContextDist_zero, contextConfRadius_def, contextCount_zero]
    have hlog8 : (2 : ℝ) < Real.log (2 * 2 * 1 / (1 / 2)) := by
      have h8 : (2 * 2 * 1 / (1 / 2) : ℝ) = 2 ^ 3 := by norm_num
      have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
      rw [h8, Real.log_pow]; norm_num; linarith
    fin_cases k <;> simp [pTilde] <;> norm_num <;> linarith
  · rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [prop4Bandit, prop4Phi, θ, RCLike.inner_apply]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hi0 : inner ℝ (prop4Bandit.phi 0 0) θ = 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [prop4Bandit, prop4Phi, θ, RCLike.inner_apply]
    have hi1 : inner ℝ (prop4Bandit.phi 1 0) θ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [prop4Bandit, prop4Phi, θ, RCLike.inner_apply]
    rw [hi0, hi1]
    norm_num [pTilde, prop4Bandit]
  · have hsum_p : ∑ k : Fin 2, (prop4Bandit.pStar k - pTilde k) = 0 := by
      simp [Fin.sum_univ_two, prop4Bandit, pTilde]; norm_num
    have hnorm_th : ‖prop4Bandit.thetaStar‖ = 1 := by
      have hsq : ‖prop4Bandit.thetaStar‖ ^ 2 = 1 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [prop4Bandit]
      nlinarith [norm_nonneg prop4Bandit.thetaStar]
    have hnorm_diff : ‖∑ k : Fin 2, (prop4Bandit.pStar k - pTilde k) •
        (prop4Bandit.phi k 0 - prop4Bandit.phi k 1)‖ = 1 / 2 := by
      have hvec : (∑ k : Fin 2, (prop4Bandit.pStar k - pTilde k) •
          (prop4Bandit.phi k 0 - prop4Bandit.phi k 1)) = WithLp.toLp 2 ![-(1 / 2 : ℝ)] := by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i
        simp [Fin.sum_univ_two, prop4Bandit, prop4Phi, pTilde]; norm_num
      rw [hvec]
      have hsq : ‖(WithLp.toLp 2 ![-(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
          (1 / 2 : ℝ) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; norm_num
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-(1 / 2 : ℝ)] : EuclideanSpace ℝ (Fin 1))]
    rw [hsum_p, abs_zero, mul_zero, hnorm_diff, hnorm_th]
    norm_num

end Erratum4

end Papers.arxiv_2305_18511

end
