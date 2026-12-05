module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Dykhovychnyi, Alexander
   Panchenko, "Energy-efficient flocking with nonlinear navigational feedback",
   arXiv:2311.05181, https://arxiv.org/abs/2311.05181, DOI:
   https://doi.org/10.1007/s11071-024-10527-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_05181.NonDissipativeBoundedness

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantitative Non-Dissipative Bounds

Formalizes the repaired effective-force bound and exact second-order linear Duhamel bounds in
all three damping regimes for Section 5.1 of Dykhovychnyi and
Panchenko (`arXiv:2311.05181`), under standard Lean axioms. The smooth parameter constructor and
seven counterexamples to the un-repaired claims live in
`NonDissipativeBoundsCounterexamples.lean`.

## Main declarations

- **Repaired effective-force bounds**: `C2Lyap`, `C2Paper`,
  `norm_dissipativeForce_le_sqrt`, and `norm_agentEffectiveForce_le` (repaired
  `\label{non-diss:eq:c-h}`).
- **Repaired Theorems 3, 4, and Corollary 1 (second claim)**: `repaired_thm3_overdamped_single`,
  `repaired_thm3_overdamped`, `repaired_thm3_overdamped_paper_bounds`,
  `repaired_thm3_underdamped_single`, `repaired_thm3_underdamped`,
  `repaired_thm4_critically_damped_single`, `repaired_thm4_critically_damped`,
  `tendsto_vel_zero_of_forcing_tendsto_zero`, and
  `repaired_corollary1_proper_of_forcing_tendsto_zero`.
-/

namespace Papers.arxiv_2311_05181

open Filter Topology MeasureTheory intervalIntegral Set

public section

/-! ### 1. Repaired effective-force bound and `C_2` constants -/

/-- Repaired asymptotic forcing constant `C_{2,\mathrm{lyap}}` obtained from the modified
Lyapunov `L^2` velocity bound in `full_system_lyapunov_eventual_bounds`. -/
noncomputable def C2Lyap (N : ℕ) (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) : ℝ :=
  let μ := lyapunovRate P Kp Kv
  let Clyap := lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl)
  P.M⁻¹ * (((N - 1 : ℕ) : ℝ) * P.A * P.rC +
    Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt ((4 / P.M) * (Clyap / μ)) +
    (Cp + Cv + P.M * Cl))

lemma C2Lyap_def (N : ℕ) (P : FlockingParams) (Kp Cp Kv Cv Cl : ℝ) :
    C2Lyap N P Kp Cp Kv Cv Cl =
      P.M⁻¹ * (((N - 1 : ℕ) : ℝ) * P.A * P.rC +
        Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B *
          Real.sqrt ((4 / P.M) *
            (lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl) / lyapunovRate P Kp Kv)) +
        (Cp + Cv + P.M * Cl)) := by rfl

lemma C2Lyap_nonneg (N : ℕ) (P : FlockingParams) {Kp Cp Kv Cv Cl : ℝ}
    (hCp : 0 ≤ Cp) (hCv : 0 ≤ Cv) (hCl : 0 ≤ Cl) :
    0 ≤ C2Lyap N P Kp Cp Kv Cv Cl := by
  rw [C2Lyap_def]
  have hM := P.hM; have hA := P.hA; have hrC := P.hrC; have hB := P.hB; positivity

/-- The paper's stated constant `C_2` from Theorem 3. -/
noncomputable def C2Paper (N : ℕ) (P : FlockingParams) (Cp Kv Cv Cl : ℝ) : ℝ :=
  P.M⁻¹ * (Real.sqrt ((N - 1 : ℕ) : ℝ) * P.A * P.rC +
    Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * (C1Const N P.M Cp Cv Cl / Kv) +
    (Real.sqrt (N : ℝ))⁻¹ * C1Const N P.M Cp Cv Cl)

lemma C2Paper_def (N : ℕ) (P : FlockingParams) (Cp Kv Cv Cl : ℝ) :
    C2Paper N P Cp Kv Cv Cl =
      P.M⁻¹ * (Real.sqrt ((N - 1 : ℕ) : ℝ) * P.A * P.rC +
        Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * (C1Const N P.M Cp Cv Cl / Kv) +
        (Real.sqrt (N : ℝ))⁻¹ * C1Const N P.M Cp Cv Cl) := by rfl

/-- Sharp Cauchy-Schwarz bound for the pairwise dissipative force
`‖f_i^D(X, W)‖ ≤ (N^2 - N)^{1/2} B (∑_j ‖W_j‖^2)^{1/2}`. -/
theorem norm_dissipativeForce_le_sqrt {N d : ℕ} (P : FlockingParams)
    (X W : AgentConfig N d) (i : Fin N) :
    ‖dissipativeForce P X W i‖ ≤
      Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt (∑ j : Fin N, ‖W j‖ ^ 2) := by
  classical
  have hN1 : 1 ≤ N := Fin.pos i
  let w : Fin N → ℝ := fun j ↦ if j = i then ((N - 1 : ℕ) : ℝ) else 1
  have hsum_bound : ‖dissipativeForce P X W i‖ ≤ P.B * ∑ j : Fin N, w j * ‖W j‖ := by
    rw [dissipativeForce_def]
    calc ‖∑ j ∈ Finset.univ.erase i, pairDissipativeForce P (X i) (X j) (W i) (W j)‖
        ≤ ∑ j ∈ Finset.univ.erase i,
            ‖pairDissipativeForce P (X i) (X j) (W i) (W j)‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, P.B * (‖W i‖ + ‖W j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [pairDissipativeForce_def, norm_smul, norm_neg,
            Real.norm_of_nonneg (mul_nonneg P.hB.le (P.hwD_nonneg _ (norm_nonneg _)))]
          calc P.B * P.wD ‖X i - X j‖ * ‖W i - W j‖
              ≤ P.B * 1 * ‖W i - W j‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (P.hwD_le_one _ (norm_nonneg _)) P.hB.le)
                  (norm_nonneg _)
            _ ≤ P.B * (‖W i‖ + ‖W j‖) := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) P.hB.le
      _ = P.B * ∑ j : Fin N, w j * ‖W j‖ := by
          have hcard : (Finset.univ.erase i : Finset (Fin N)).card = N - 1 := by simp
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
          congr 1
          rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j * ‖W j‖) (Finset.mem_univ i)]
          have hwi : w i = ((N - 1 : ℕ) : ℝ) := by simp [w]
          rw [hwi]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [w, hji]
  have hsq_w : ∑ j : Fin N, w j ^ 2 = ((N ^ 2 - N : ℕ) : ℝ) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ w j ^ 2) (Finset.mem_univ i)]
    have hwi : w i = ((N - 1 : ℕ) : ℝ) := by simp [w]
    have hrest : ∑ j ∈ Finset.univ.erase i, w j ^ 2 = ((N - 1 : ℕ) : ℝ) := by
      have h1 : ∀ j ∈ Finset.univ.erase i, w j ^ 2 = (1 : ℝ) := fun j hj ↦ by
        have hji : j ≠ i := Finset.ne_of_mem_erase hj
        simp [w, hji]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hwi, hrest]
    have hnat : (N - 1) ^ 2 + (N - 1) = N ^ 2 - N := by
      cases N with
      | zero => exact False.elim (Nat.not_succ_le_zero 0 hN1)
      | succ n =>
        rw [Nat.add_sub_cancel]
        exact (Nat.sub_eq_of_eq_add (by ring : (n + 1) ^ 2 = (n ^ 2 + n) + (n + 1))).symm
    have hcast : (((N - 1) ^ 2 + (N - 1) : ℕ) : ℝ) = ((N ^ 2 - N : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sub hN1] using hcast
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j ↦ ‖W j‖)
  rw [hsq_w] at hcs
  have hsqrt_le : ∑ j : Fin N, w j * ‖W j‖ ≤
      Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * Real.sqrt (∑ j : Fin N, ‖W j‖ ^ 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
    exact Real.le_sqrt_of_sq_le hcs
  exact hsum_bound.trans ((mul_le_mul_of_nonneg_left hsqrt_le P.hB.le).trans_eq (by ring))

/-- Repaired effective-force bound `\label{non-diss:eq:c-h}`:
`‖f_i^C + f_i^D + F_i(t)‖ ≤ (N - 1) A r_C + (N^2 - N)^{1/2} B (∑ ‖W_j‖^2)^{1/2}`
`+ (C_p + C_v + M C_l)`. -/
theorem norm_agentEffectiveForce_le {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (X W : ℝ → AgentConfig N d) {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        totalPerturbation P Kp Kv fL X W t i‖ ≤
      ((N - 1 : ℕ) : ℝ) * P.A * P.rC +
        Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt (∑ j : Fin N, ‖W t j‖ ^ 2) +
        (Cp + Cv + P.M * Cl) := by
  have h1 := norm_conservativeForce_le P (X t) i
  have h2 := norm_dissipativeForce_le_sqrt P (X t) (W t) i
  have h3 := norm_totalPerturbation_le hfL hal X W ht i
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) h3)).trans (by linarith)

/-! ### 2. Second-order ODE Duhamel FTC and exact regime bounds -/

private lemma intervalIntegrable_smul_of_hasDerivAt {d : ℕ} {x w f : ℝ → AgentVec d}
    {t₀ t KtP KtV Cf : ℝ} {K : ℝ → ℝ} (ht : t₀ ≤ t) (hK : Continuous K)
    (hode : ∀ τ ≥ t₀, HasDerivAt x (w τ) τ ∧ HasDerivAt w (-KtP • x τ - KtV • w τ + f τ) τ)
    (hf : ∀ τ ≥ t₀, ‖f τ‖ ≤ Cf) :
    IntervalIntegrable (fun τ ↦ K (t - τ) • f τ) volume t₀ t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  let g : ℝ → AgentVec d := fun τ ↦ deriv w τ + KtP • x τ + KtV • w τ
  have hsub : Ioc t₀ t ⊆ Ici t₀ := fun _ hτ ↦ hτ.1.le
  have hxw_cont : ContinuousOn x (Ici t₀) ∧ ContinuousOn w (Ici t₀) :=
    ⟨fun τ hτ ↦ (hode τ hτ).1.continuousAt.continuousWithinAt,
      fun τ hτ ↦ (hode τ hτ).2.continuousAt.continuousWithinAt⟩
  have hx_mble : AEStronglyMeasurable x (volume.restrict (Ioc t₀ t)) :=
    (hxw_cont.1.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hw_mble : AEStronglyMeasurable w (volume.restrict (Ioc t₀ t)) :=
    (hxw_cont.2.aestronglyMeasurable measurableSet_Ici).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hdw_mble : AEStronglyMeasurable (deriv w) (volume.restrict (Ioc t₀ t)) :=
    (aestronglyMeasurable_deriv w volume).mono_measure Measure.restrict_le_self
  have hK_mble : AEStronglyMeasurable (fun τ ↦ K (t - τ)) (volume.restrict (Ioc t₀ t)) :=
    (hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self
  have hg_mble :
      AEStronglyMeasurable (fun τ ↦ K (t - τ) • g τ) (volume.restrict (Ioc t₀ t)) :=
    hK_mble.smul ((hdw_mble.add (hx_mble.const_smul KtP)).add (hw_mble.const_smul KtV))
  have heq : ∀ᵐ τ ∂(volume.restrict (Ioc t₀ t)), K (t - τ) • g τ = K (t - τ) • f τ := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
    have hd := (hode τ hτ.1.le).2.deriv
    simp only [g, hd, sub_eq_add_neg]; module
  have hf_mble :
      AEStronglyMeasurable (fun τ ↦ K (t - τ) • f τ) (volume.restrict (Ioc t₀ t)) :=
    hg_mble.congr heq
  obtain ⟨CK, hCK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hK.comp (continuous_const.sub continuous_id)).continuousOn (s := Icc t₀ t))
  have hbdd : ∀ᵐ τ ∂(volume.restrict (Ioc t₀ t)), ‖K (t - τ) • f τ‖ ≤ max CK 0 * Cf := by
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
    rw [norm_smul]
    exact mul_le_mul ((hCK τ ⟨hτ.1.le, hτ.2⟩).trans (le_max_left CK 0)) (hf τ hτ.1.le)
      (norm_nonneg _) (le_max_right CK 0)
  have : IsFiniteMeasure (volume.restrict (Ioc t₀ t)) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact measure_Ioc_lt_top⟩
  exact Integrable.of_bound hf_mble (max CK 0 * Cf) hbdd

private lemma duhamel_secondOrder_norm_bounds {d : ℕ} {x w f : ℝ → AgentVec d}
    {t₀ t KtP KtV Cf : ℝ} {G G' G'' : ℝ → ℝ}
    (hG0 : G 0 = 0) (hG'0 : G' 0 = 1)
    (hG : ∀ s, HasDerivAt G (G' s) s) (hG' : ∀ s, HasDerivAt G' (G'' s) s)
    (hG_ode : ∀ s, G'' s + KtV * G' s + KtP * G s = 0)
    (hode : ∀ τ ≥ t₀, HasDerivAt x (w τ) τ ∧ HasDerivAt w (-KtP • x τ - KtV • w τ + f τ) τ)
    (hf : ∀ τ ≥ t₀, ‖f τ‖ ≤ Cf) (ht : t₀ ≤ t) :
    ‖x t‖ ≤ |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖ +
        Cf * ∫ s in (0 : ℝ)..(t - t₀), |G s| ∧
      ‖w t‖ ≤ |KtP * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖ +
        Cf * ∫ s in (0 : ℝ)..(t - t₀), |G' s| := by
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG s).continuousAt
  have hG'_cont : Continuous G' := continuous_iff_continuousAt.mpr fun s ↦ (hG' s).continuousAt
  let φx : ℝ → AgentVec d := fun τ ↦ G (t - τ) • w τ + (G' (t - τ) + KtV * G (t - τ)) • x τ
  let φw : ℝ → AgentVec d := fun τ ↦ G' (t - τ) • w τ - (KtP * G (t - τ)) • x τ
  have hsub : ∀ τ : ℝ, HasDerivAt (fun u : ℝ ↦ t - u) (-1) τ := fun τ ↦
    ((hasDerivAt_const τ t).sub (hasDerivAt_id' τ)).congr_deriv (by ring)
  have hφx_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivAt φx (G (t - τ) • f τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le ht] at hτ
    obtain ⟨hx, hw⟩ := hode τ hτ.1
    have hdG : HasDerivAt (fun u ↦ G (t - u)) (-G' (t - τ)) τ :=
      ((hG (t - τ)).comp τ (hsub τ)).congr_deriv (by ring)
    have hdG' : HasDerivAt (fun u ↦ G' (t - u) + KtV * G (t - u)) (KtP * G (t - τ)) τ := by
      refine (((hG' (t - τ)).comp τ (hsub τ)).fun_add
        (((hG (t - τ)).comp τ (hsub τ)).const_mul KtV)).congr_deriv ?_
      linarith [hG_ode (t - τ)]
    refine ((hdG.smul hw).add (hdG'.smul hx)).congr_deriv ?_
    simp only [smul_add, smul_sub, smul_smul, neg_smul]
    module
  have hφw_deriv : ∀ τ ∈ uIcc t₀ t, HasDerivAt φw (G' (t - τ) • f τ) τ := fun τ hτ ↦ by
    rw [uIcc_of_le ht] at hτ
    obtain ⟨hx, hw⟩ := hode τ hτ.1
    have hdG' : HasDerivAt (fun u ↦ G' (t - u)) (-G'' (t - τ)) τ :=
      ((hG' (t - τ)).comp τ (hsub τ)).congr_deriv (by ring)
    have hdKtPG : HasDerivAt (fun u ↦ KtP * G (t - u)) (-(KtP * G' (t - τ))) τ :=
      (((hG (t - τ)).comp τ (hsub τ)).const_mul KtP).congr_deriv (by ring)
    refine ((hdG'.smul hw).sub (hdKtPG.smul hx)).congr_deriv ?_
    have hcoeff : -G'' (t - τ) - G' (t - τ) * KtV - KtP * G (t - τ) = 0 := by
      linarith [hG_ode (t - τ)]
    have halg : G' (t - τ) • (-KtP • x τ - KtV • w τ + f τ) + (-G'' (t - τ)) • w τ -
        ((KtP * G (t - τ)) • w τ + (-(KtP * G' (t - τ))) • x τ) =
        (-G'' (t - τ) - G' (t - τ) * KtV - KtP * G (t - τ)) • w τ + G' (t - τ) • f τ := by
      simp only [smul_add, smul_neg, smul_smul, sub_eq_add_neg]; module
    rw [halg, hcoeff, zero_smul, zero_add]
  have hintG := intervalIntegrable_smul_of_hasDerivAt ht hG_cont hode hf
  have hintG' := intervalIntegrable_smul_of_hasDerivAt ht hG'_cont hode hf
  have hftc_x := integral_eq_sub_of_hasDerivAt hφx_deriv hintG
  have hftc_w := integral_eq_sub_of_hasDerivAt hφw_deriv hintG'
  have hφx_t : φx t = x t := by simp [φx, hG0, hG'0]
  have hφw_t : φw t = w t := by simp [φw, hG0, hG'0]
  have hx_eq : x t = φx t₀ + ∫ τ in t₀..t, G (t - τ) • f τ := by rw [← hφx_t, hftc_x]; abel
  have hw_eq : w t = φw t₀ + ∫ τ in t₀..t, G' (t - τ) • f τ := by rw [← hφw_t, hftc_w]; abel
  have hint_absG : IntervalIntegrable (fun τ ↦ Cf * |G (t - τ)|) volume t₀ t :=
    ((hG_cont.comp (continuous_const.sub continuous_id)).abs.const_mul Cf).intervalIntegrable t₀ t
  have hint_absG' : IntervalIntegrable (fun τ ↦ Cf * |G' (t - τ)|) volume t₀ t :=
    ((hG'_cont.comp
      (continuous_const.sub continuous_id)).abs.const_mul Cf).intervalIntegrable t₀ t
  have hbound_x : ‖∫ τ in t₀..t, G (t - τ) • f τ‖ ≤ Cf * ∫ s in (0 : ℝ)..(t - t₀), |G s| := by
    have h1 : ‖∫ τ in t₀..t, G (t - τ) • f τ‖ ≤ ∫ τ in t₀..t, Cf * |G (t - τ)| :=
      norm_integral_le_of_norm_le ht (ae_of_all volume fun τ hτ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hf τ hτ.1.le) (abs_nonneg _)).trans_eq (mul_comm _ _))
        hint_absG
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ |G s|) t, sub_self] at h1
    exact h1
  have hbound_w : ‖∫ τ in t₀..t, G' (t - τ) • f τ‖ ≤ Cf * ∫ s in (0 : ℝ)..(t - t₀), |G' s| := by
    have h1 : ‖∫ τ in t₀..t, G' (t - τ) • f τ‖ ≤ ∫ τ in t₀..t, Cf * |G' (t - τ)| :=
      norm_integral_le_of_norm_le ht (ae_of_all volume fun τ hτ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hf τ hτ.1.le) (abs_nonneg _)).trans_eq (mul_comm _ _))
        hint_absG'
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s ↦ |G' s|) t, sub_self] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · rw [hx_eq]
    have htrans :
        ‖φx t₀‖ ≤ |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    exact (norm_add_le _ _).trans (add_le_add htrans hbound_x)
  · rw [hw_eq]
    have htrans : ‖φw t₀‖ ≤ |KtP * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
    exact (norm_add_le _ _).trans (add_le_add htrans hbound_w)

private lemma tendsto_exp_neg_mul_atTop {a t₀ : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ Real.exp (-a * (t - t₀))) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (((tendsto_atTop_add_const_right atTop (-t₀) tendsto_id).congr
      (fun x ↦ (sub_eq_add_neg x t₀).symm)).const_mul_atTop_of_neg (neg_lt_zero.mpr ha))

private lemma tendsto_mul_exp_neg_mul_atTop {a t₀ : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (t - t₀) * Real.exp (-a * (t - t₀))) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun t : ℝ ↦ (2 / a) * Real.exp (-(a / 2) * (t - t₀))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_mul_atTop (half_pos ha) (t₀ := t₀)).const_mul (2 / a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhalf ?_ ?_
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact mul_nonneg (sub_nonneg.mpr ht) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    have hexp := Real.add_one_le_exp ((a / 2) * (t - t₀))
    have h1 : (a / 2) * (t - t₀) ≤ Real.exp ((a / 2) * (t - t₀)) := by linarith
    have hmul : t - t₀ ≤ (2 / a) * Real.exp ((a / 2) * (t - t₀)) := by
      have h2 := mul_le_mul_of_nonneg_left h1 (div_pos two_pos ha).le
      have heq : (2 / a) * ((a / 2) * (t - t₀)) = t - t₀ := by field_simp [ha.ne']
      linarith
    have hpow := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-a * (t - t₀))).le
    rw [mul_assoc, ← Real.exp_add,
      show (a / 2) * (t - t₀) + -a * (t - t₀) = -(a / 2) * (t - t₀) by ring] at hpow
    exact hpow

/-- Repaired Theorem 3 (overdamped single-agent regime, `K̃_v^2 > 4 K̃_p`): exact `L^1` kernel
bounds yield `‖x(t)‖ ≤ ε₁ + C_H / K_p` and
`‖w(t)‖ ≤ ε₁ + (2 / r₁)(r₂ / r₁)^{r₂/(r₁ - r₂)} (C_H / M) < ε₁ + (4 / K̃_v)(C_H / M)`. -/
theorem repaired_thm3_overdamped_single {d : ℕ} {P : FlockingParams} {Kp Kv CH t₀ : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) (hCH : 0 ≤ CH)
    (hover : 4 * (Kp / P.M) < (Kv / P.M) ^ 2)
    {x w H : ℝ → AgentVec d}
    (hode : ∀ t ≥ t₀, HasDerivAt x (w t) t ∧
      HasDerivAt w (-(Kp / P.M) • x t - (Kv / P.M) • w t + P.M⁻¹ • H t) t)
    (hH : ∀ t ≥ t₀, ‖H t‖ ≤ CH) :
    let KtP := Kp / P.M
    let KtV := Kv / P.M
    let Δ := Real.sqrt (KtV ^ 2 - 4 * KtP)
    let r₁ := (KtV + Δ) / 2
    let r₂ := (KtV - Δ) / 2
    ∀ ε₁ > 0, ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
      ‖x t‖ ≤ ε₁ + CH / Kp ∧
      ‖w t‖ ≤ ε₁ + (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) * (CH / P.M) ∧
      ‖w t‖ ≤ ε₁ + (4 / KtV) * (CH / P.M) := by
  intro KtP KtV Δ r₁ r₂ ε₁ hε₁
  have hM := P.hM
  have hKtP_pos : 0 < KtP := div_pos hKp hM
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  have hΔ_sq : Δ ^ 2 = KtV ^ 2 - 4 * KtP := Real.sq_sqrt (by linarith)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by linarith)
  have hΔ_lt : Δ < KtV := by nlinarith
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; linarith
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
  have hr_diff : r₁ - r₂ = Δ := by dsimp [r₁, r₂]; ring
  have hdiff_ne : r₁ - r₂ ≠ 0 := by rw [hr_diff]; exact hΔ_pos.ne'
  have hr_prod : r₁ * r₂ = KtP := by dsimp [r₁, r₂]; nlinarith [hΔ_sq]
  have hr₁_root : r₁ ^ 2 - KtV * r₁ + KtP = 0 := by dsimp [r₁]; nlinarith [hΔ_sq]
  have hr₂_root : r₂ ^ 2 - KtV * r₂ + KtP = 0 := by dsimp [r₂]; nlinarith [hΔ_sq]
  let G : ℝ → ℝ := fun s ↦ (Real.exp (-r₂ * s) - Real.exp (-r₁ * s)) / Δ
  let G' : ℝ → ℝ := fun s ↦ (r₁ * Real.exp (-r₁ * s) - r₂ * Real.exp (-r₂ * s)) / Δ
  let G'' : ℝ → ℝ := fun s ↦ (r₂ ^ 2 * Real.exp (-r₂ * s) - r₁ ^ 2 * Real.exp (-r₁ * s)) / Δ
  have hG0 : G 0 = 0 := by simp [G]
  have hG'0 : G' 0 = 1 := by
    simp only [G', mul_zero, Real.exp_zero, mul_one, hr_diff, div_self hΔ_pos.ne']
  have hG_deriv : ∀ s, HasDerivAt G (G' s) s := fun s ↦ by
    have h1 := ((hasDerivAt_id' s).const_mul (-r₂)).exp
    have h2 := ((hasDerivAt_id' s).const_mul (-r₁)).exp
    refine ((h1.fun_sub h2).div_const Δ).congr_deriv ?_
    simp only [G']; ring
  have hG'_deriv : ∀ s, HasDerivAt G' (G'' s) s := fun s ↦ by
    have h1 := (((hasDerivAt_id' s).const_mul (-r₁)).exp).const_mul r₁
    have h2 := (((hasDerivAt_id' s).const_mul (-r₂)).exp).const_mul r₂
    refine ((h1.fun_sub h2).div_const Δ).congr_deriv ?_
    simp only [G'']; ring
  have hG_ode : ∀ s, G'' s + KtV * G' s + KtP * G s = 0 := fun s ↦ by
    have heq : G'' s + KtV * G' s + KtP * G s =
        ((r₂ ^ 2 - KtV * r₂ + KtP) * Real.exp (-r₂ * s) -
          (r₁ ^ 2 - KtV * r₁ + KtP) * Real.exp (-r₁ * s)) / Δ := by
      simp only [G, G', G'']; ring
    rw [heq, hr₁_root, hr₂_root]; ring
  have hG_nonneg : ∀ s ≥ 0, 0 ≤ G s := fun s hs ↦
    div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))) hΔ_pos.le
  have hIntG_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G s| ≤ 1 / KtP := fun T hT ↦ by
    have heq : ∫ s in (0 : ℝ)..T, |G s| = ∫ s in (0 : ℝ)..T, G s :=
      integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT] at hs; exact abs_of_nonneg (hG_nonneg s hs.1)
    let IG : ℝ → ℝ := fun s ↦ (Real.exp (-r₁ * s) / r₁ - Real.exp (-r₂ * s) / r₂) / Δ
    have hIG_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt IG (G s) s := fun s _ ↦ by
      have h1 := (((hasDerivAt_id' s).const_mul (-r₁)).exp).div_const r₁
      have h2 := (((hasDerivAt_id' s).const_mul (-r₂)).exp).div_const r₂
      refine ((h1.fun_sub h2).div_const Δ).congr_deriv ?_
      simp only [G]; field_simp [hr₁_pos.ne', hr₂_pos.ne', hΔ_pos.ne']; ring
    have hG_cont : Continuous G :=
      continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
    rw [heq, integral_eq_sub_of_hasDerivAt hIG_deriv (hG_cont.intervalIntegrable 0 T)]
    have hIG_T : IG T ≤ 0 := by
      refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) hΔ_pos.le
      rw [div_le_div_iff₀ hr₁_pos hr₂_pos]
      have hle1 : r₂ ≤ r₁ := by linarith
      have hle2 : Real.exp (-r₁ * T) ≤ Real.exp (-r₂ * T) := Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul hle2 hle1 hr₂_pos.le (Real.exp_pos _).le
    have hIG_0 : IG 0 = -(1 / KtP) := by
      simp only [IG, mul_zero, Real.exp_zero]
      rw [← hr_prod, ← hr_diff]; field_simp [hr₁_pos.ne', hr₂_pos.ne', hdiff_ne]; ring
    linarith
  let sStar := Real.log (r₁ / r₂) / Δ
  have hsStar_pos : 0 < sStar :=
    div_pos (Real.log_pos ((one_lt_div hr₂_pos).mpr (by linarith))) hΔ_pos
  have hexp_star : Real.exp (Δ * sStar) = r₁ / r₂ := by
    rw [show Δ * sStar = Real.log (r₁ / r₂) by dsimp [sStar]; field_simp [hΔ_pos.ne']]
    exact Real.exp_log (div_pos hr₁_pos hr₂_pos)
  have hG_star : G sStar = (1 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := by
    have h1 : Real.exp (-r₁ * sStar) = (r₂ / r₁) * Real.exp (-r₂ * sStar) := by
      rw [show -r₁ * sStar = -(Δ * sStar) + (-r₂ * sStar) by rw [← hr_diff]; ring,
        Real.exp_add, Real.exp_neg, hexp_star, inv_div]
    have h2 : Real.exp (-r₂ * sStar) = (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := by
      rw [Real.rpow_def_of_pos (div_pos hr₂_pos hr₁_pos),
        show Real.log (r₂ / r₁) = -Real.log (r₁ / r₂) by rw [← Real.log_inv, inv_div], hr_diff]
      congr 1; dsimp [sStar]; ring
    have h3 : (Real.exp (-r₂ * sStar) - r₂ / r₁ * Real.exp (-r₂ * sStar)) / Δ =
        (1 / r₁) * Real.exp (-r₂ * sStar) := by
      rw [← hr_diff]; field_simp [hr₁_pos.ne', hdiff_ne]
    dsimp [G]
    rw [h1, h3, h2]
  have hG'_sign : ∀ s, (s ≤ sStar → 0 ≤ G' s) ∧ (sStar ≤ s → G' s ≤ 0) := fun s ↦ by
    have hcond : Real.exp (Δ * s) ≤ r₁ / r₂ ↔ s ≤ sStar := by
      rw [← hexp_star, Real.exp_le_exp, mul_le_mul_iff_right₀ hΔ_pos]
    have hcond2 : r₁ / r₂ ≤ Real.exp (Δ * s) ↔ sStar ≤ s := by
      rw [← hexp_star, Real.exp_le_exp, mul_le_mul_iff_right₀ hΔ_pos]
    have hG'_eq : G' s = Real.exp (-r₁ * s) * r₂ * (r₁ / r₂ - Real.exp (Δ * s)) / Δ := by
      have he : Real.exp (-r₂ * s) = Real.exp (-r₁ * s) * Real.exp (Δ * s) := by
        rw [← Real.exp_add, show -r₁ * s + Δ * s = -r₂ * s by rw [← hr_diff]; ring]
      simp only [G', he]; field_simp [hr₂_pos.ne', hΔ_pos.ne']
    rw [hG'_eq]
    constructor <;> intro hs
    · have := hcond.mpr hs
      exact div_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hr₂_pos.le) (by linarith))
        hΔ_pos.le
    · have := hcond2.mpr hs
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le hr₂_pos.le) (by linarith))
        hΔ_pos.le
  have hG'_cont : Continuous G' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hG'_deriv s).continuousAt
  have hIntG'_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G' s| ≤
      (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := fun T hT ↦ by
    rcases le_or_gt T sStar with hle | hgt
    · have heq : ∫ s in (0 : ℝ)..T, |G' s| = ∫ s in (0 : ℝ)..T, G' s :=
        integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT] at hs; exact abs_of_nonneg ((hG'_sign s).1 (hs.2.trans hle))
      rw [heq, integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
        (hG'_cont.intervalIntegrable 0 T), hG0, sub_zero]
      have hmono : MonotoneOn G (Icc 0 sStar) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 sStar)
          (continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt).continuousOn
          (fun s _ ↦ (hG_deriv s).differentiableAt.differentiableWithinAt)
          fun s hs ↦ by
            rw [interior_Icc] at hs; rw [(hG_deriv s).deriv]; exact (hG'_sign s).1 hs.2.le
      have hGT : G T ≤ G sStar := hmono ⟨hT, hle⟩ ⟨hsStar_pos.le, le_rfl⟩ hle
      have hG_star_nn : 0 ≤ G sStar := hG_nonneg sStar hsStar_pos.le
      have hX_nn : 0 ≤ (1 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := by positivity
      calc G T ≤ G sStar := hGT
        _ = (1 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := hG_star
        _ ≤ 2 * ((1 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂))) := by linarith
        _ = (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := by ring
    · have hsplit := (integral_add_adjacent_intervals
          (hG'_cont.abs.intervalIntegrable (μ := volume) 0 sStar)
          (hG'_cont.abs.intervalIntegrable (μ := volume) sStar T)).symm
      have h1 : ∫ s in (0 : ℝ)..sStar, |G' s| = G sStar := by
        have h1_eq : ∫ s in (0 : ℝ)..sStar, |G' s| = ∫ s in (0 : ℝ)..sStar, G' s :=
          integral_congr fun s hs ↦ by
            rw [uIcc_of_le hsStar_pos.le] at hs; exact abs_of_nonneg ((hG'_sign s).1 hs.2)
        rw [h1_eq, integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
          (hG'_cont.intervalIntegrable 0 sStar), hG0, sub_zero]
      have h2 : ∫ s in sStar..T, |G' s| = G sStar - G T := by
        have h2_eq : ∫ s in sStar..T, |G' s| = ∫ s in sStar..T, -G' s :=
          integral_congr fun s hs ↦ by
            rw [uIcc_of_le hgt.le] at hs; exact abs_of_nonpos ((hG'_sign s).2 hs.1)
        rw [h2_eq, intervalIntegral.integral_neg, integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hG_deriv s) (hG'_cont.intervalIntegrable sStar T)]
        ring
      rw [hsplit, h1, h2]
      have hGT_nn := hG_nonneg T hT
      calc G sStar + (G sStar - G T) ≤ 2 * G sStar := by linarith
        _ = 2 * ((1 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂))) := by rw [hG_star]
        _ = (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) := by ring
  have hrpow_lt_one : (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) < 1 :=
    Real.rpow_lt_one (div_pos hr₂_pos hr₁_pos).le ((div_lt_one hr₁_pos).mpr (by linarith))
      (div_pos hr₂_pos (by linarith))
  have hcoeff_lt : (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) < 4 / KtV := by
    have h2r : 2 / r₁ < 4 / KtV := by
      rw [div_lt_div_iff₀ hr₁_pos hKtV_pos]; dsimp [r₁]; nlinarith
    calc (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) < (2 / r₁) * 1 :=
          mul_lt_mul_of_pos_left hrpow_lt_one (div_pos two_pos hr₁_pos)
      _ = 2 / r₁ := mul_one _
      _ < 4 / KtV := h2r
  have htend_G : Tendsto (fun t : ℝ ↦ G (t - t₀)) atTop (𝓝 0) := by
    have := ((tendsto_exp_neg_mul_atTop hr₂_pos (t₀ := t₀)).sub
      (tendsto_exp_neg_mul_atTop hr₁_pos (t₀ := t₀))).div_const Δ
    simpa [G] using this
  have htend_G' : Tendsto (fun t : ℝ ↦ G' (t - t₀)) atTop (𝓝 0) := by
    have := (((tendsto_exp_neg_mul_atTop hr₁_pos (t₀ := t₀)).const_mul r₁).sub
      ((tendsto_exp_neg_mul_atTop hr₂_pos (t₀ := t₀)).const_mul r₂)).div_const Δ
    simpa [G'] using this
  have htend_tx : Tendsto (fun t : ℝ ↦
      |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G'.add (htend_G.const_mul KtV)).abs.mul_const ‖x t₀‖).add
      (htend_G.abs.mul_const ‖w t₀‖))
  have htend_tw : Tendsto (fun t : ℝ ↦
      |KtP * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G.const_mul KtP).abs.mul_const ‖x t₀‖).add
      (htend_G'.abs.mul_const ‖w t₀‖))
  obtain ⟨Tx, hTx⟩ := eventually_atTop.mp (htend_tx.eventually (ge_mem_nhds hε₁))
  obtain ⟨Tw, hTw⟩ := eventually_atTop.mp (htend_tw.eventually (ge_mem_nhds hε₁))
  refine ⟨max t₀ (max Tx Tw), le_max_left _ _, fun t ht ↦ ?_⟩
  have htt₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htx : |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖ ≤ ε₁ :=
    hTx t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have htw : |KtP * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖ ≤ ε₁ :=
    hTw t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  have hf_bound : ∀ τ ≥ t₀, ‖P.M⁻¹ • H τ‖ ≤ CH / P.M := fun τ hτ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hH τ hτ) hM.le
  obtain ⟨hx_du, hw_du⟩ := duhamel_secondOrder_norm_bounds hG0 hG'0 hG_deriv hG'_deriv hG_ode
    hode hf_bound htt₀
  have hIG := mul_le_mul_of_nonneg_left (hIntG_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  have hIG' := mul_le_mul_of_nonneg_left (hIntG'_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  have hCH_eq : (CH / P.M) * (1 / KtP) = CH / Kp := by
    dsimp [KtP]; field_simp [hM.ne', hKp.ne']
  have hx_bound : ‖x t‖ ≤ ε₁ + CH / Kp := by linarith
  have hw_exact : ‖w t‖ ≤ ε₁ + (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) * (CH / P.M) := by linarith
  have hw_4 : ‖w t‖ ≤ ε₁ + (4 / KtV) * (CH / P.M) := by
    have hmul := mul_le_mul_of_nonneg_right hcoeff_lt.le (div_nonneg hCH hM.le)
    linarith
  exact ⟨hx_bound, hw_exact, hw_4⟩

/-- Repaired Theorem 3 (underdamped single-agent regime, `K̃_v^2 < 4 K̃_p`): exact exponential
oscillatory kernel bounds. -/
theorem repaired_thm3_underdamped_single {d : ℕ} {P : FlockingParams} {Kp Kv CH t₀ : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) (hCH : 0 ≤ CH)
    (hunder : (Kv / P.M) ^ 2 < 4 * (Kp / P.M))
    {x w H : ℝ → AgentVec d}
    (hode : ∀ t ≥ t₀, HasDerivAt x (w t) t ∧
      HasDerivAt w (-(Kp / P.M) • x t - (Kv / P.M) • w t + P.M⁻¹ • H t) t)
    (hH : ∀ t ≥ t₀, ‖H t‖ ≤ CH) :
    let KtP := Kp / P.M
    let KtV := Kv / P.M
    ∀ ε₁ > 0, ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
      ‖x t‖ ≤ ε₁ + (4 / (KtV * Real.sqrt (4 * KtP - KtV ^ 2))) * (CH / P.M) ∧
      ‖w t‖ ≤ ε₁ + (4 * Real.sqrt KtP / (KtV * Real.sqrt (4 * KtP - KtV ^ 2))) * (CH / P.M) := by
  intro KtP KtV ε₁ hε₁
  have hM := P.hM
  have hKtP_pos : 0 < KtP := div_pos hKp hM
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  let α := KtV / 2
  have hsq_pos : 0 < Real.sqrt (4 * KtP - KtV ^ 2) := Real.sqrt_pos.mpr (by linarith)
  let ω := Real.sqrt (4 * KtP - KtV ^ 2) / 2
  have hα_pos : 0 < α := half_pos hKtV_pos
  have hω_pos : 0 < ω := half_pos hsq_pos
  have hαω_sq : α ^ 2 + ω ^ 2 = KtP := by
    have hs : Real.sqrt (4 * KtP - KtV ^ 2) ^ 2 = 4 * KtP - KtV ^ 2 := Real.sq_sqrt (by linarith)
    dsimp [α, ω]; nlinarith
  let G : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * Real.sin (ω * s) / ω
  let G' : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (Real.cos (ω * s) - (α / ω) * Real.sin (ω * s))
  let G'' : ℝ → ℝ := fun s ↦
    Real.exp (-α * s) * (-2 * α * Real.cos (ω * s) + (α ^ 2 / ω - ω) * Real.sin (ω * s))
  have hG0 : G 0 = 0 := by simp [G]
  have hG'0 : G' 0 = 1 := by simp [G']
  have hG_deriv : ∀ s, HasDerivAt G (G' s) s := fun s ↦ by
    have he := ((hasDerivAt_id' s).const_mul (-α)).exp
    have hs := ((hasDerivAt_id' s).const_mul ω).sin
    refine ((he.mul hs).div_const ω).congr_deriv ?_
    simp only [G']; field_simp [hω_pos.ne']; ring
  have hG'_deriv : ∀ s, HasDerivAt G' (G'' s) s := fun s ↦ by
    have he := ((hasDerivAt_id' s).const_mul (-α)).exp
    have hc := ((hasDerivAt_id' s).const_mul ω).cos
    have hs := ((hasDerivAt_id' s).const_mul ω).sin
    refine (he.mul (hc.fun_sub (hs.const_mul (α / ω)))).congr_deriv ?_
    simp only [G'']; field_simp [hω_pos.ne']; ring
  have hG_ode : ∀ s, G'' s + KtV * G' s + KtP * G s = 0 := fun s ↦ by
    simp only [G, G', G'']
    have hKtV_eq : KtV = 2 * α := by dsimp [α]; ring
    rw [hKtV_eq, ← hαω_sq]; field_simp [hω_pos.ne']; ring
  have hG_abs : ∀ s, |G s| ≤ Real.exp (-α * s) / ω := fun s ↦ by
    simp only [G, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos hω_pos]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_sin_le_one _)) hω_pos.le
  have hG'_abs : ∀ s, |G' s| ≤ Real.exp (-α * s) * (Real.sqrt KtP / ω) := fun s ↦ by
    simp only [G', abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hcs : (Real.cos (ω * s) - (α / ω) * Real.sin (ω * s)) ^ 2 ≤ KtP / ω ^ 2 := by
      have hid : (Real.cos (ω * s) - (α / ω) * Real.sin (ω * s)) ^ 2 +
          ((α / ω) * Real.cos (ω * s) + Real.sin (ω * s)) ^ 2 =
          (1 + (α / ω) ^ 2) * (Real.cos (ω * s) ^ 2 + Real.sin (ω * s) ^ 2) := by ring
      rw [Real.cos_sq_add_sin_sq, mul_one] at hid
      have hsq : 1 + (α / ω) ^ 2 = KtP / ω ^ 2 := by
        rw [← hαω_sq]; field_simp [hω_pos.ne']; ring
      nlinarith [sq_nonneg ((α / ω) * Real.cos (ω * s) + Real.sin (ω * s))]
    have hsq_eq : Real.sqrt (KtP / ω ^ 2) = Real.sqrt KtP / ω := by
      rw [Real.sqrt_div hKtP_pos.le, Real.sqrt_sq hω_pos.le]
    rw [← hsq_eq]
    exact Real.abs_le_sqrt hcs
  have hIntExp : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, Real.exp (-α * s) ≤ 1 / α := fun T hT ↦ by
    have hd : ∀ s ∈ uIcc 0 T,
        HasDerivAt (fun u ↦ -Real.exp (-α * u) / α) (Real.exp (-α * s)) s := fun s _ ↦
      ((((hasDerivAt_id' s).const_mul (-α)).exp).fun_neg.div_const α).congr_deriv
        (by field_simp [hα_pos.ne'])
    have hcont : Continuous (fun s ↦ Real.exp (-α * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    rw [integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable 0 T)]
    have hle : -Real.exp (-α * T) / α ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [Real.exp_pos (-α * T)]) hα_pos.le
    have h0 : -Real.exp (-α * 0) / α = -(1 / α) := by simp [neg_div, one_div]
    linarith
  have hIntG_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G s| ≤
      4 / (KtV * Real.sqrt (4 * KtP - KtV ^ 2)) := fun T hT ↦ by
    have hG_cont : Continuous G :=
      continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
    have he_cont : Continuous (fun s ↦ Real.exp (-α * s) / ω) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const ω
    have hmono := integral_mono_on (μ := volume) hT (hG_cont.abs.intervalIntegrable 0 T)
      (he_cont.intervalIntegrable 0 T) fun s _ ↦ hG_abs s
    rw [intervalIntegral.integral_div] at hmono
    have h2 : (∫ s in (0 : ℝ)..T, Real.exp (-α * s)) / ω ≤ (1 / α) / ω :=
      div_le_div_of_nonneg_right (hIntExp T hT) hω_pos.le
    have heq : (1 / α) / ω = 4 / (KtV * Real.sqrt (4 * KtP - KtV ^ 2)) := by
      dsimp [α, ω]; field_simp [hKtV_pos.ne', hsq_pos.ne']; ring
    exact hmono.trans (h2.trans_eq heq)
  have hIntG'_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G' s| ≤
      4 * Real.sqrt KtP / (KtV * Real.sqrt (4 * KtP - KtV ^ 2)) := fun T hT ↦ by
    have hG'_cont : Continuous G' :=
      continuous_iff_continuousAt.mpr fun s ↦ (hG'_deriv s).continuousAt
    have he_cont : Continuous (fun s ↦ Real.exp (-α * s) * (Real.sqrt KtP / ω)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    have hmono := integral_mono_on (μ := volume) hT (hG'_cont.abs.intervalIntegrable 0 T)
      (he_cont.intervalIntegrable 0 T) fun s _ ↦ hG'_abs s
    rw [intervalIntegral.integral_mul_const] at hmono
    have h2 := mul_le_mul_of_nonneg_right (hIntExp T hT)
      (div_nonneg (Real.sqrt_nonneg KtP) hω_pos.le)
    have heq : (1 / α) * (Real.sqrt KtP / ω) =
        4 * Real.sqrt KtP / (KtV * Real.sqrt (4 * KtP - KtV ^ 2)) := by
      dsimp [α, ω]; field_simp [hKtV_pos.ne', hsq_pos.ne']; ring
    exact hmono.trans (h2.trans_eq heq)
  have htend_G : Tendsto (fun t : ℝ ↦ |G (t - t₀)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ hG_abs (t - t₀))
      (by simpa using (tendsto_exp_neg_mul_atTop hα_pos (t₀ := t₀)).div_const ω)
  have htend_G' : Tendsto (fun t : ℝ ↦ |G' (t - t₀)|) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _) (fun t ↦ hG'_abs (t - t₀))
      (by simpa using (tendsto_exp_neg_mul_atTop hα_pos (t₀ := t₀)).mul_const (Real.sqrt KtP / ω))
  have htend_tx : Tendsto (fun t : ℝ ↦
      (|G' (t - t₀)| + KtV * |G (t - t₀)|) * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G'.add (htend_G.const_mul KtV)).mul_const ‖x t₀‖).add
      (htend_G.mul_const ‖w t₀‖))
  have htend_tw : Tendsto (fun t : ℝ ↦
      (KtP * |G (t - t₀)|) * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G.const_mul KtP).mul_const ‖x t₀‖).add (htend_G'.mul_const ‖w t₀‖))
  obtain ⟨Tx, hTx⟩ := eventually_atTop.mp (htend_tx.eventually (ge_mem_nhds hε₁))
  obtain ⟨Tw, hTw⟩ := eventually_atTop.mp (htend_tw.eventually (ge_mem_nhds hε₁))
  refine ⟨max t₀ (max Tx Tw), le_max_left _ _, fun t ht ↦ ?_⟩
  have htt₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htx : |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖ ≤ ε₁ := by
    have hktv : |KtV * G (t - t₀)| = KtV * |G (t - t₀)| := by rw [abs_mul, abs_of_pos hKtV_pos]
    have htri : |G' (t - t₀) + KtV * G (t - t₀)| ≤ |G' (t - t₀)| + KtV * |G (t - t₀)| := by
      rw [← hktv]; exact abs_add_le _ _
    have hmul := mul_le_mul_of_nonneg_right htri (norm_nonneg (x t₀))
    have hbound := hTx t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
    linarith
  have htw : |KtP * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖ ≤ ε₁ := by
    have hktp : |KtP * G (t - t₀)| = KtP * |G (t - t₀)| := by rw [abs_mul, abs_of_pos hKtP_pos]
    rw [hktp]
    exact hTw t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  obtain ⟨hx_du, hw_du⟩ := duhamel_secondOrder_norm_bounds hG0 hG'0 hG_deriv hG'_deriv hG_ode
    hode (fun τ hτ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hH τ hτ) hM.le) htt₀
  have hIG := mul_le_mul_of_nonneg_left (hIntG_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  have hIG' := mul_le_mul_of_nonneg_left (hIntG'_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  exact ⟨by linarith, by linarith⟩

/-- Repaired Theorem 4 (critically damped single-agent regime, `K̃_v^2 = 4 K̃_p`): repairs both
the missing square in `(4 / K̃_v^2)(C_H / M)` and the false velocity-decay claim to
`(4 / (e K̃_v))(C_H / M)`. -/
theorem repaired_thm4_critically_damped_single {d : ℕ} {P : FlockingParams} {Kp Kv CH t₀ : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) (hCH : 0 ≤ CH)
    (hcrit : (Kv / P.M) ^ 2 = 4 * (Kp / P.M))
    {x w H : ℝ → AgentVec d}
    (hode : ∀ t ≥ t₀, HasDerivAt x (w t) t ∧
      HasDerivAt w (-(Kp / P.M) • x t - (Kv / P.M) • w t + P.M⁻¹ • H t) t)
    (hH : ∀ t ≥ t₀, ‖H t‖ ≤ CH) :
    let KtV := Kv / P.M
    ∀ ε₁ > 0, ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
      ‖x t‖ ≤ ε₁ + (4 / KtV ^ 2) * (CH / P.M) ∧
      ‖w t‖ ≤ ε₁ + (4 / (Real.exp 1 * KtV)) * (CH / P.M) := by
  intro KtV ε₁ hε₁
  have hM := P.hM
  have hKtP_pos : 0 < Kp / P.M := div_pos hKp hM
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  let α := KtV / 2
  have hα_pos : 0 < α := half_pos hKtV_pos
  have hKtP_eq : Kp / P.M = α ^ 2 := by dsimp [α]; linarith
  have hKtV_eq : KtV = 2 * α := by dsimp [α]; ring
  let G : ℝ → ℝ := fun s ↦ s * Real.exp (-α * s)
  let G' : ℝ → ℝ := fun s ↦ (1 - α * s) * Real.exp (-α * s)
  let G'' : ℝ → ℝ := fun s ↦ (α ^ 2 * s - 2 * α) * Real.exp (-α * s)
  have hG0 : G 0 = 0 := by simp [G]
  have hG'0 : G' 0 = 1 := by simp [G']
  have hG_deriv : ∀ s, HasDerivAt G (G' s) s := fun s ↦ by
    have he := ((hasDerivAt_id' s).const_mul (-α)).exp
    refine ((hasDerivAt_id' s).mul he).congr_deriv ?_
    simp only [G']; ring
  have hG'_deriv : ∀ s, HasDerivAt G' (G'' s) s := fun s ↦ by
    have he := ((hasDerivAt_id' s).const_mul (-α)).exp
    have hl := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_id' s).const_mul α)
    refine (hl.mul he).congr_deriv ?_
    simp only [G'']; ring
  have hG_ode : ∀ s, G'' s + KtV * G' s + (Kp / P.M) * G s = 0 := fun s ↦ by
    simp only [G, G', G'', hKtP_eq, hKtV_eq]; ring
  have hG_nonneg : ∀ s ≥ 0, 0 ≤ G s := fun s hs ↦ mul_nonneg hs (Real.exp_pos _).le
  have hG_peak : ∀ s, G s ≤ (α * Real.exp 1)⁻¹ := fun s ↦ by
    have hexp := Real.add_one_le_exp (α * s - 1)
    have h1 : α * s ≤ Real.exp (α * s - 1) := by linarith
    have h2 : α * s * Real.exp (-α * s) ≤ Real.exp (-1) := by
      calc α * s * Real.exp (-α * s)
          ≤ Real.exp (α * s - 1) * Real.exp (-α * s) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf
    rw [Real.exp_neg] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hα_pos.le)
    have h4 : α⁻¹ * (α * s * Real.exp (-α * s)) = G s := by
      dsimp [G]; field_simp [hα_pos.ne']
    rw [h4] at h3
    exact h3.trans_eq (by rw [mul_inv, mul_comm])
  have hIntG_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G s| ≤ 4 / KtV ^ 2 := fun T hT ↦ by
    have heq : ∫ s in (0 : ℝ)..T, |G s| = ∫ s in (0 : ℝ)..T, G s :=
      integral_congr fun s hs ↦ by
        rw [uIcc_of_le hT] at hs; exact abs_of_nonneg (hG_nonneg s hs.1)
    let IG : ℝ → ℝ := fun s ↦ -(α * s + 1) / α ^ 2 * Real.exp (-α * s)
    have hIG_deriv : ∀ s ∈ uIcc 0 T, HasDerivAt IG (G s) s := fun s _ ↦ by
      have he := ((hasDerivAt_id' s).const_mul (-α)).exp
      have hl := (((hasDerivAt_id' s).const_mul α).add_const (1 : ℝ)).fun_neg.div_const (α ^ 2)
      refine (hl.mul he).congr_deriv ?_
      simp only [G]; field_simp [hα_pos.ne']; ring
    have hG_cont : Continuous G :=
      continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
    rw [heq, integral_eq_sub_of_hasDerivAt hIG_deriv (hG_cont.intervalIntegrable 0 T)]
    have hIG_T : IG T ≤ 0 := by
      refine mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by nlinarith)
        (sq_nonneg α)) (Real.exp_pos _).le
    have hIG_0 : IG 0 = -(4 / KtV ^ 2) := by
      simp only [IG, hKtV_eq, mul_zero, zero_add, Real.exp_zero, mul_one]
      field_simp [hα_pos.ne']; ring
    linarith
  have hG'_cont : Continuous G' :=
    continuous_iff_continuousAt.mpr fun s ↦ (hG'_deriv s).continuousAt
  have hIntG'_le : ∀ T ≥ 0, ∫ s in (0 : ℝ)..T, |G' s| ≤ 4 / (Real.exp 1 * KtV) := fun T hT ↦ by
    let sStar := 1 / α
    have hsStar_pos : 0 < sStar := div_pos one_pos hα_pos
    have hG'_pos : ∀ s ≤ sStar, 0 ≤ G' s := fun s hs ↦ by
      have hαs : α * s ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hs hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
      exact mul_nonneg (by linarith) (Real.exp_pos _).le
    have hG'_neg : ∀ s, sStar ≤ s → G' s ≤ 0 := fun s hs ↦ by
      have hαs : 1 ≤ α * s := by
        have := mul_le_mul_of_nonneg_left hs hα_pos.le
        rwa [mul_div_cancel₀ _ hα_pos.ne'] at this
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_pos _).le
    have hbound_peak : 2 * (α * Real.exp 1)⁻¹ = 4 / (Real.exp 1 * KtV) := by
      rw [hKtV_eq]; field_simp [hα_pos.ne', (Real.exp_pos 1).ne']; ring
    rcases le_or_gt T sStar with hle | hgt
    · have heq : ∫ s in (0 : ℝ)..T, |G' s| = ∫ s in (0 : ℝ)..T, G' s :=
        integral_congr fun s hs ↦ by
          rw [uIcc_of_le hT] at hs; exact abs_of_nonneg (hG'_pos s (hs.2.trans hle))
      rw [heq, integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
        (hG'_cont.intervalIntegrable 0 T), hG0, sub_zero]
      have h1 := hG_peak T
      have h2 : 0 ≤ (α * Real.exp 1)⁻¹ := by positivity
      linarith [hbound_peak]
    · have hsplit := (integral_add_adjacent_intervals
          (hG'_cont.abs.intervalIntegrable (μ := volume) 0 sStar)
          (hG'_cont.abs.intervalIntegrable (μ := volume) sStar T)).symm
      have h1 : ∫ s in (0 : ℝ)..sStar, |G' s| = G sStar := by
        have h1_eq : ∫ s in (0 : ℝ)..sStar, |G' s| = ∫ s in (0 : ℝ)..sStar, G' s :=
          integral_congr fun s hs ↦ by
            rw [uIcc_of_le hsStar_pos.le] at hs; exact abs_of_nonneg (hG'_pos s hs.2)
        rw [h1_eq, integral_eq_sub_of_hasDerivAt (fun s _ ↦ hG_deriv s)
          (hG'_cont.intervalIntegrable 0 sStar), hG0, sub_zero]
      have h2 : ∫ s in sStar..T, |G' s| = G sStar - G T := by
        have h2_eq : ∫ s in sStar..T, |G' s| = ∫ s in sStar..T, -G' s :=
          integral_congr fun s hs ↦ by
            rw [uIcc_of_le hgt.le] at hs; exact abs_of_nonpos (hG'_neg s hs.1)
        rw [h2_eq, intervalIntegral.integral_neg, integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hG_deriv s) (hG'_cont.intervalIntegrable sStar T)]
        ring
      rw [hsplit, h1, h2]
      have hGs : G sStar = (α * Real.exp 1)⁻¹ := by
        simp only [G, sStar]
        rw [show -α * (1 / α) = -1 by field_simp [hα_pos.ne'], Real.exp_neg, one_div, mul_inv]
      have hGT_nn := hG_nonneg T hT
      linarith [hGs, hbound_peak]
  have htend_G : Tendsto (fun t : ℝ ↦ G (t - t₀)) atTop (𝓝 0) :=
    tendsto_mul_exp_neg_mul_atTop hα_pos (t₀ := t₀)
  have htend_G' : Tendsto (fun t : ℝ ↦ G' (t - t₀)) atTop (𝓝 0) := by
    have heq : (fun t : ℝ ↦ G' (t - t₀)) =
        fun t ↦ Real.exp (-α * (t - t₀)) - α * G (t - t₀) := by
      ext t; simp only [G', G]; ring
    rw [heq]
    simpa using (tendsto_exp_neg_mul_atTop hα_pos (t₀ := t₀)).sub (htend_G.const_mul α)
  have htend_tx : Tendsto (fun t : ℝ ↦
      |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G'.add (htend_G.const_mul KtV)).abs.mul_const ‖x t₀‖).add
      (htend_G.abs.mul_const ‖w t₀‖))
  have htend_tw : Tendsto (fun t : ℝ ↦
      |(Kp / P.M) * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖) atTop (𝓝 0) := by
    simpa using (((htend_G.const_mul (Kp / P.M)).abs.mul_const ‖x t₀‖).add
      (htend_G'.abs.mul_const ‖w t₀‖))
  obtain ⟨Tx, hTx⟩ := eventually_atTop.mp (htend_tx.eventually (ge_mem_nhds hε₁))
  obtain ⟨Tw, hTw⟩ := eventually_atTop.mp (htend_tw.eventually (ge_mem_nhds hε₁))
  refine ⟨max t₀ (max Tx Tw), le_max_left _ _, fun t ht ↦ ?_⟩
  have htt₀ : t₀ ≤ t := le_trans (le_max_left _ _) ht
  have htx : |G' (t - t₀) + KtV * G (t - t₀)| * ‖x t₀‖ + |G (t - t₀)| * ‖w t₀‖ ≤ ε₁ :=
    hTx t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have htw : |(Kp / P.M) * G (t - t₀)| * ‖x t₀‖ + |G' (t - t₀)| * ‖w t₀‖ ≤ ε₁ :=
    hTw t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  obtain ⟨hx_du, hw_du⟩ := duhamel_secondOrder_norm_bounds hG0 hG'0 hG_deriv hG'_deriv hG_ode
    hode (fun τ hτ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hM.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hH τ hτ) hM.le) htt₀
  have hIG := mul_le_mul_of_nonneg_left (hIntG_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  have hIG' := mul_le_mul_of_nonneg_left (hIntG'_le (t - t₀) (sub_nonneg.mpr htt₀))
    (div_nonneg hCH hM.le)
  exact ⟨by linarith, by linarith⟩

private lemma isMovingFrameSolution_single_ode {N d : ℕ} {P : FlockingParams} {Kp Kv : ℝ}
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (i : Fin N) :
    ∀ t ≥ 0, HasDerivAt (fun τ ↦ X τ i) (W t i) t ∧
      HasDerivAt (fun τ ↦ W τ i)
        (-(Kp / P.M) • X t i - (Kv / P.M) • W t i +
          P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
            totalPerturbation P Kp Kv fL X W t i)) t := fun t ht ↦ by
  obtain ⟨hx, hw⟩ := (isMovingFrameSolution_iff_perturbed P Kp Kv fL X W).mp hsol t ht i
  refine ⟨hx, ?_⟩
  have heq : P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i -
      Kp • X t i - Kv • W t i + totalPerturbation P Kp Kv fL X W t i) =
      -(Kp / P.M) • X t i - (Kv / P.M) • W t i +
        P.M⁻¹ • (conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
          totalPerturbation P Kp Kv fL X W t i) := by
    simp only [div_eq_mul_inv, smul_add, sub_eq_add_neg, smul_neg, smul_smul]; module
  rwa [heq] at hw

private lemma exists_effectiveForce_bound_of_movingFrame {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₀ ≥ 0, ∀ t ≥ t₀, ∀ i : Fin N,
      ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        totalPerturbation P Kp Kv fL X W t i‖ ≤ P.M * (C2Lyap N P Kp Cp Kv Cv Cl + δ) := by
  have hM := P.hM
  rw [hasApproxLinearForces_iff] at hal
  have hKp := hal.1; have hKv := hal.2.1
  let μ := lyapunovRate P Kp Kv
  let Clyap := lyapunovConst N P Kp Kv (C1Const N P.M Cp Cv Cl)
  let c := P.M⁻¹ * Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt (4 / P.M)
  have hc_nn : 0 ≤ c := by have := P.hB; positivity
  let ε₀ := (δ / (c + 1)) ^ 2
  have hε₀ : 0 < ε₀ := sq_pos_of_pos (div_pos hδ (by linarith))
  obtain ⟨t₀, ht₀, hlyap⟩ := full_system_lyapunov_eventual_bounds hsol hfL
    ((hasApproxLinearForces_iff _ _ _ _ _ _).mpr hal) ε₀ hε₀
  refine ⟨t₀, ht₀, fun t ht i ↦ ?_⟩
  have hW_sq := (hlyap t ht).2
  have hW_sqrt : Real.sqrt (∑ j : Fin N, ‖W t j‖ ^ 2) ≤
      Real.sqrt ((4 / P.M) * (Clyap / μ)) + Real.sqrt (4 / P.M) * Real.sqrt ε₀ := by
    refine (Real.sqrt_le_sqrt hW_sq).trans ?_
    change Real.sqrt ((4 / P.M) * (Clyap / μ + ε₀)) ≤ _
    rw [mul_add]
    have ha_nn : 0 ≤ (4 / P.M) * (Clyap / μ) :=
      mul_nonneg (div_pos (by norm_num) hM).le
        (div_nonneg (lyapunovConst_nonneg N P hKp hKv (C1Const N P.M Cp Cv Cl))
          (lyapunovRate_pos P hKp hKv).le)
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hsq : (Real.sqrt ((4 / P.M) * (Clyap / μ)) + Real.sqrt (4 / P.M) * Real.sqrt ε₀) ^ 2 =
        (4 / P.M) * (Clyap / μ) + (4 / P.M) * ε₀ +
          2 * Real.sqrt ((4 / P.M) * (Clyap / μ)) * (Real.sqrt (4 / P.M) * Real.sqrt ε₀) := by
      calc (Real.sqrt ((4 / P.M) * (Clyap / μ)) + Real.sqrt (4 / P.M) * Real.sqrt ε₀) ^ 2
          = Real.sqrt ((4 / P.M) * (Clyap / μ)) ^ 2 +
              (Real.sqrt (4 / P.M)) ^ 2 * (Real.sqrt ε₀) ^ 2 +
              2 * Real.sqrt ((4 / P.M) * (Clyap / μ)) *
                (Real.sqrt (4 / P.M) * Real.sqrt ε₀) := by ring
        _ = _ := by
          rw [Real.sq_sqrt ha_nn, Real.sq_sqrt (div_pos (by norm_num) hM).le, Real.sq_sqrt hε₀.le]
    have htri : 0 ≤ Real.sqrt ((4 / P.M) * (Clyap / μ)) *
        (Real.sqrt (4 / P.M) * Real.sqrt ε₀) := by positivity
    linarith [hsq, htri]
  have hForce := norm_agentEffectiveForce_le hfL
    ((hasApproxLinearForces_iff _ _ _ _ _ _).mpr hal) X W (le_trans ht₀ ht) i
  have hB_nn : 0 ≤ Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B :=
    mul_nonneg (Real.sqrt_nonneg _) P.hB.le
  have hmul : Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt (∑ j : Fin N, ‖W t j‖ ^ 2) ≤
      Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt ((4 / P.M) * (Clyap / μ)) +
        P.M * c * Real.sqrt ε₀ := by
    have h1 := mul_le_mul_of_nonneg_left hW_sqrt hB_nn
    have h2 : Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * (Real.sqrt (4 / P.M) * Real.sqrt ε₀) =
        P.M * c * Real.sqrt ε₀ := by
      dsimp [c]; field_simp [hM.ne']
    linarith
  have herr : c * Real.sqrt ε₀ ≤ δ := by
    rw [Real.sqrt_sq (div_pos hδ (by linarith)).le]
    calc c * (δ / (c + 1)) = (c / (c + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith)) hδ.le
      _ = δ := one_mul δ
  have hC2_eq : P.M * C2Lyap N P Kp Cp Kv Cv Cl =
      ((N - 1 : ℕ) : ℝ) * P.A * P.rC +
        Real.sqrt ((N ^ 2 - N : ℕ) : ℝ) * P.B * Real.sqrt ((4 / P.M) * (Clyap / μ)) +
        (Cp + Cv + P.M * Cl) := by
    rw [C2Lyap_def, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  have herr_mul := mul_le_mul_of_nonneg_left herr hM.le
  linarith

private lemma fold_max_ge {N : ℕ} (t₀ : ℝ) (f : Fin N → ℝ) (i : Fin N) :
    f i ≤ Finset.univ.fold max t₀ f := by
  have hmem : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
  suffices h : ∀ s : Finset (Fin N), i ∈ s → f i ≤ s.fold max t₀ f from h Finset.univ hmem
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hs)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hs with rfl | hmem'
    · exact le_max_left _ _
    · exact le_trans (ih hmem') (le_max_right _ _)

private lemma fold_max_base {N : ℕ} (t₀ : ℝ) (f : Fin N → ℝ) :
    t₀ ≤ Finset.univ.fold max t₀ f := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private lemma lift_single_bounds_to_movingFrame {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    {Kx Kw₁ Kw₂ ε₁ : ℝ} (hKx : 0 < Kx) (hKw₁₂ : Kw₁ ≤ Kw₂) (hε₁ : 0 < ε₁)
    (hsingle : ∀ {t₀ CH : ℝ}, 0 ≤ t₀ → 0 ≤ CH → ∀ i : Fin N,
      (∀ t ≥ t₀, ‖conservativeForce P (X t) i + dissipativeForce P (X t) (W t) i +
        totalPerturbation P Kp Kv fL X W t i‖ ≤ CH) →
      ∃ t₁ ≥ t₀, ∀ t ≥ t₁,
        ‖X t i‖ ≤ ε₁ / 2 + Kx * (CH / P.M) ∧
        ‖W t i‖ ≤ ε₁ / 2 + Kw₁ * (CH / P.M) ∧
        ‖W t i‖ ≤ ε₁ / 2 + Kw₂ * (CH / P.M)) :
    ∃ t₁ ≥ 0, ∀ t ≥ t₁, ∀ i : Fin N,
      ‖X t i‖ ≤ ε₁ + Kx * C2Lyap N P Kp Cp Kv Cv Cl ∧
      ‖W t i‖ ≤ ε₁ + Kw₁ * C2Lyap N P Kp Cp Kv Cv Cl ∧
      ‖W t i‖ ≤ ε₁ + Kw₂ * C2Lyap N P Kp Cp Kv Cv Cl := by
  have hM := P.hM
  have hal' := (hasApproxLinearForces_iff _ _ _ _ _ _).mp hal
  have hCp := ((isApproxLinear_iff _ _ _).mp hal'.2.2.1).2.1
  have hCv := ((isApproxLinear_iff _ _ _).mp hal'.2.2.2).2.1
  have hCl := ((isBoundedLeaderAcc_iff _ _).mp hfL).1
  let K := max Kx Kw₂
  have hK_pos : 0 < K := lt_max_of_lt_left hKx
  let δ := ε₁ / (2 * K)
  have hδ : 0 < δ := div_pos hε₁ (by positivity)
  obtain ⟨t₀, ht₀, hH⟩ := exists_effectiveForce_bound_of_movingFrame hsol hfL hal hδ
  let C2 := C2Lyap N P Kp Cp Kv Cv Cl
  have hC2_nn : 0 ≤ C2 := C2Lyap_nonneg N P hCp.le hCv.le hCl
  let CH := P.M * (C2 + δ)
  have hCH_nn : 0 ≤ CH := mul_nonneg hM.le (by linarith)
  have hper : ∀ i : Fin N, ∃ ti ≥ t₀, ∀ t ≥ ti,
      ‖X t i‖ ≤ ε₁ / 2 + Kx * (CH / P.M) ∧
      ‖W t i‖ ≤ ε₁ / 2 + Kw₁ * (CH / P.M) ∧
      ‖W t i‖ ≤ ε₁ / 2 + Kw₂ * (CH / P.M) := fun i ↦
    hsingle ht₀ hCH_nn i (fun t ht ↦ hH t ht i)
  classical
  let tf : Fin N → ℝ := fun i ↦ (hper i).choose
  refine ⟨Finset.univ.fold max t₀ tf, le_trans ht₀ (fold_max_base t₀ tf), fun t ht i ↦ ?_⟩
  obtain ⟨hx, hw1, hw2⟩ := (hper i).choose_spec.2 t (le_trans (fold_max_ge t₀ tf i) ht)
  have hMeq : CH / P.M = C2 + δ := by dsimp [CH]; field_simp [hM.ne']
  have hδx : Kx * δ ≤ ε₁ / 2 := by
    calc Kx * δ ≤ K * (ε₁ / (2 * K)) := mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
      _ = ε₁ / 2 := by field_simp [hK_pos.ne']
  have hδw2 : Kw₂ * δ ≤ ε₁ / 2 := by
    calc Kw₂ * δ ≤ K * (ε₁ / (2 * K)) := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le
      _ = ε₁ / 2 := by field_simp [hK_pos.ne']
  have hδw1 : Kw₁ * δ ≤ ε₁ / 2 :=
    (mul_le_mul_of_nonneg_right hKw₁₂ hδ.le).trans hδw2
  rw [hMeq] at hx hw1 hw2
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma overdamped_roots_props {M Kp Kv : ℝ} (hM : 0 < M) (hKp : 0 < Kp) (hKv : 0 < Kv)
    (hover : 4 * (Kp / M) < (Kv / M) ^ 2) :
    let KtP := Kp / M
    let KtV := Kv / M
    let Δ := Real.sqrt (KtV ^ 2 - 4 * KtP)
    let r₁ := (KtV + Δ) / 2
    let r₂ := (KtV - Δ) / 2
    0 < KtP ∧ 0 < KtV ∧ Δ ^ 2 = KtV ^ 2 - 4 * KtP ∧ 0 < Δ ∧ Δ < KtV ∧
      0 < r₁ ∧ 0 < r₂ ∧ r₁ - r₂ = Δ := by
  intro KtP KtV Δ r₁ r₂
  have hKtP_pos : 0 < KtP := div_pos hKp hM
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  have hΔ_sq : Δ ^ 2 = KtV ^ 2 - 4 * KtP := Real.sq_sqrt (by linarith)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by linarith)
  have hΔ_lt : Δ < KtV := by nlinarith
  exact ⟨hKtP_pos, hKtV_pos, hΔ_sq, hΔ_pos, hΔ_lt,
    by dsimp [r₁]; linarith, by dsimp [r₂]; linarith, by dsimp [r₁, r₂]; ring⟩

/-- Repaired Theorem 3 (overdamped full-system lift, `K̃_v^2 > 4 K̃_p`): bounds every agent's
position and velocity using `C2Lyap`. -/
theorem repaired_thm3_overdamped {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hover : 4 * (Kp / P.M) < (Kv / P.M) ^ 2) :
    let KtP := Kp / P.M
    let KtV := Kv / P.M
    let Δ := Real.sqrt (KtV ^ 2 - 4 * KtP)
    let r₁ := (KtV + Δ) / 2
    let r₂ := (KtV - Δ) / 2
    let C2 := C2Lyap N P Kp Cp Kv Cv Cl
    ∀ ε₁ > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, ∀ i : Fin N,
      ‖X t i‖ ≤ ε₁ + C2 / KtP ∧
      ‖W t i‖ ≤ ε₁ + (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) * C2 ∧
      ‖W t i‖ ≤ ε₁ + (4 / KtV) * C2 := by
  intro KtP KtV Δ r₁ r₂ C2 ε₁ hε₁
  have hM := P.hM
  have hal' := (hasApproxLinearForces_iff _ _ _ _ _ _).mp hal
  have hKp := hal'.1; have hKv := hal'.2.1
  have hroots :
      0 < KtP ∧ 0 < KtV ∧ Δ ^ 2 = KtV ^ 2 - 4 * KtP ∧ 0 < Δ ∧ Δ < KtV ∧
        0 < r₁ ∧ 0 < r₂ ∧ r₁ - r₂ = Δ :=
    overdamped_roots_props hM hKp hKv hover
  obtain ⟨hKtP_pos, hKtV_pos, _, hΔ_pos, _, hr₁_pos, hr₂_pos, hr_diff⟩ := hroots
  have hrpow_lt : (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) ≤ 4 / KtV := by
    have h1 : (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) ≤ 1 :=
      (Real.rpow_lt_one (div_pos hr₂_pos hr₁_pos).le
        ((div_lt_one hr₁_pos).mpr (by linarith [hr_diff]))
        (div_pos hr₂_pos (by linarith [hr_diff]))).le
    have h2 : 2 / r₁ ≤ 4 / KtV := by
      rw [div_le_div_iff₀ hr₁_pos hKtV_pos]; dsimp [r₁]; nlinarith
    exact (mul_le_of_le_one_right (div_pos two_pos hr₁_pos).le h1).trans h2
  obtain ⟨t₁, ht₁, h⟩ := lift_single_bounds_to_movingFrame hsol hfL hal
    (div_pos one_pos hKtP_pos) hrpow_lt hε₁ fun {t₀ CH} ht₀ hCH i hi ↦ by
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm3_overdamped_single hKp hKv hCH hover
        (fun t ht ↦ isMovingFrameSolution_single_ode hsol i t (le_trans ht₀ ht)) hi
        (ε₁ / 2) (half_pos hε₁)
      refine ⟨t₁, ht₁, fun t ht ↦ ?_⟩
      obtain ⟨hx, hw1, hw2⟩ := hbd t ht
      have hKpeq : CH / Kp = (1 / KtP) * (CH / P.M) := by
        dsimp [KtP]; field_simp [hM.ne', hKp.ne']
      exact ⟨hKpeq ▸ hx, hw1, hw2⟩
  exact ⟨t₁, ht₁, fun t ht i ↦ by
    obtain ⟨hx, hw1, hw2⟩ := h t ht i
    exact ⟨hx.trans_eq (by ring), hw1, hw2⟩⟩

/-- Literal paper symbolic bounds in Theorem 3 hold in the
overdamped regime (`K̃_v^2 > 4 K̃_p`) once `C2Paper` is replaced by `C2Lyap`:
`‖X t i‖ ≤ ε₁ + (2 K̃_v / (K̃_p Δ)) C₂` and `‖W t i‖ ≤ ε₁ + (2 / Δ) C₂`. -/
theorem repaired_thm3_overdamped_paper_bounds {N d : ℕ} {P : FlockingParams}
    {Kp Cp Kv Cv Cl : ℝ} {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hover : 4 * (Kp / P.M) < (Kv / P.M) ^ 2) :
    let KtP := Kp / P.M
    let KtV := Kv / P.M
    let Δ := Real.sqrt (KtV ^ 2 - 4 * KtP)
    let C2 := C2Lyap N P Kp Cp Kv Cv Cl
    ∀ ε₁ > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, ∀ i : Fin N,
      ‖X t i‖ ≤ ε₁ + (2 * KtV / (KtP * Δ)) * C2 ∧
      ‖W t i‖ ≤ ε₁ + (2 / Δ) * C2 := by
  intro KtP KtV Δ C2 ε₁ hε₁
  have hM := P.hM
  have hal' := (hasApproxLinearForces_iff _ _ _ _ _ _).mp hal
  have hKp := hal'.1; have hKv := hal'.2.1
  have hCp : 0 < Cp := ((isApproxLinear_iff _ _ _).mp hal'.2.2.1).2.1
  have hCv : 0 < Cv := ((isApproxLinear_iff _ _ _).mp hal'.2.2.2).2.1
  have hCl : 0 ≤ Cl := ((isBoundedLeaderAcc_iff _ _).mp hfL).1
  have hC2_nn : 0 ≤ C2 := C2Lyap_nonneg N P hCp.le hCv.le hCl
  let r₁ := (KtV + Δ) / 2
  let r₂ := (KtV - Δ) / 2
  have hroots :
      0 < KtP ∧ 0 < KtV ∧ Δ ^ 2 = KtV ^ 2 - 4 * KtP ∧ 0 < Δ ∧ Δ < KtV ∧
        0 < r₁ ∧ 0 < r₂ ∧ r₁ - r₂ = Δ :=
    overdamped_roots_props hM hKp hKv hover
  obtain ⟨hKtP_pos, _, _, hΔ_pos, hΔ_lt, hr₁_pos, hr₂_pos, hr_diff⟩ := hroots
  have hrpow_le : (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) ≤ 1 :=
    Real.rpow_le_one (div_pos hr₂_pos hr₁_pos).le
      ((div_le_one hr₁_pos).mpr (by dsimp [r₁, r₂]; linarith))
      (div_nonneg hr₂_pos.le (by linarith [hr_diff]))
  have hr₁_gt_Δ : Δ < r₁ := by dsimp [r₁]; linarith
  have h2r₁_le : 2 / r₁ ≤ 2 / Δ := div_le_div_of_nonneg_left (by norm_num) hΔ_pos hr₁_gt_Δ.le
  have hKtP_le : 1 / KtP ≤ 2 * KtV / (KtP * Δ) := by
    rw [div_le_div_iff₀ hKtP_pos (mul_pos hKtP_pos hΔ_pos)]
    nlinarith
  obtain ⟨t₁, ht₁, h⟩ := repaired_thm3_overdamped hsol hfL hal hover ε₁ hε₁
  refine ⟨t₁, ht₁, fun t ht i ↦ ?_⟩
  obtain ⟨hx, hw1, _⟩ := h t ht i
  refine ⟨?_, ?_⟩
  · have hmul : C2 / KtP ≤ (2 * KtV / (KtP * Δ)) * C2 := by
      rw [div_eq_mul_one_div, mul_comm C2 (1 / KtP)]
      exact mul_le_mul_of_nonneg_right hKtP_le hC2_nn
    exact hx.trans (by dsimp only [C2, KtP, KtV, Δ] at hmul ⊢; linarith)
  · have hw_coeff : (2 / r₁) * (r₂ / r₁) ^ (r₂ / (r₁ - r₂)) ≤ 2 / Δ :=
      (mul_le_of_le_one_right (div_pos two_pos hr₁_pos).le hrpow_le).trans h2r₁_le
    have hmul := mul_le_mul_of_nonneg_right hw_coeff hC2_nn
    exact hw1.trans (by dsimp only [C2, KtP, KtV, Δ, r₁, r₂] at hmul ⊢; linarith)

/-- Repaired Theorem 3 (underdamped full-system lift, `K̃_v^2 < 4 K̃_p`): bounds every agent's
position and velocity using `C2Lyap`. -/
theorem repaired_thm3_underdamped {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hunder : (Kv / P.M) ^ 2 < 4 * (Kp / P.M)) :
    let KtP := Kp / P.M
    let KtV := Kv / P.M
    let C2 := C2Lyap N P Kp Cp Kv Cv Cl
    ∀ ε₁ > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, ∀ i : Fin N,
      ‖X t i‖ ≤ ε₁ + (4 / (KtV * Real.sqrt (4 * KtP - KtV ^ 2))) * C2 ∧
      ‖W t i‖ ≤ ε₁ + (4 * Real.sqrt KtP / (KtV * Real.sqrt (4 * KtP - KtV ^ 2))) * C2 := by
  intro KtP KtV C2 ε₁ hε₁
  have hM := P.hM
  have hal' := (hasApproxLinearForces_iff _ _ _ _ _ _).mp hal
  have hKp := hal'.1; have hKv := hal'.2.1
  have hKtP_pos : 0 < KtP := div_pos hKp hM
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  have hKx_pos : 0 < 4 / (KtV * Real.sqrt (4 * KtP - KtV ^ 2)) :=
    div_pos (by norm_num) (mul_pos hKtV_pos (Real.sqrt_pos.mpr (by linarith)))
  obtain ⟨t₁, ht₁, h⟩ := lift_single_bounds_to_movingFrame hsol hfL hal hKx_pos le_rfl hε₁
    fun {t₀ CH} ht₀ hCH i hi ↦ by
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm3_underdamped_single hKp hKv hCH hunder
        (fun t ht ↦ isMovingFrameSolution_single_ode hsol i t (le_trans ht₀ ht)) hi
        (ε₁ / 2) (half_pos hε₁)
      exact ⟨t₁, ht₁, fun t ht ↦ ⟨(hbd t ht).1, (hbd t ht).2, (hbd t ht).2⟩⟩
  exact ⟨t₁, ht₁, fun t ht i ↦ ⟨(h t ht i).1, (h t ht i).2.1⟩⟩

/-- Repaired Theorem 4 (critically damped full-system lift, `K̃_v^2 = 4 K̃_p`): bounds every
agent's position and velocity using `C2Lyap`. -/
theorem repaired_thm4_critically_damped {N d : ℕ} {P : FlockingParams} {Kp Cp Kv Cv Cl : ℝ}
    {fL : ℝ → AgentVec d} {X W : ℝ → AgentConfig N d}
    (hsol : IsMovingFrameSolution P fL X W) (hfL : IsBoundedLeaderAcc fL Cl)
    (hal : HasApproxLinearForces P d Kp Cp Kv Cv)
    (hcrit : (Kv / P.M) ^ 2 = 4 * (Kp / P.M)) :
    let KtV := Kv / P.M
    let C2 := C2Lyap N P Kp Cp Kv Cv Cl
    ∀ ε₁ > 0, ∃ t₁ ≥ 0, ∀ t ≥ t₁, ∀ i : Fin N,
      ‖X t i‖ ≤ ε₁ + (4 / KtV ^ 2) * C2 ∧
      ‖W t i‖ ≤ ε₁ + (4 / (Real.exp 1 * KtV)) * C2 := by
  intro KtV C2 ε₁ hε₁
  have hM := P.hM
  have hal' := (hasApproxLinearForces_iff _ _ _ _ _ _).mp hal
  have hKp := hal'.1; have hKv := hal'.2.1
  have hKtV_pos : 0 < KtV := div_pos hKv hM
  have hKx_pos : 0 < 4 / KtV ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hKtV_pos)
  obtain ⟨t₁, ht₁, h⟩ := lift_single_bounds_to_movingFrame hsol hfL hal hKx_pos le_rfl hε₁
    fun {t₀ CH} ht₀ hCH i hi ↦ by
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm4_critically_damped_single hKp hKv hCH hcrit
        (fun t ht ↦ isMovingFrameSolution_single_ode hsol i t (le_trans ht₀ ht)) hi
        (ε₁ / 2) (half_pos hε₁)
      exact ⟨t₁, ht₁, fun t ht ↦ ⟨(hbd t ht).1, (hbd t ht).2, (hbd t ht).2⟩⟩
  exact ⟨t₁, ht₁, fun t ht i ↦ ⟨(h t ht i).1, (h t ht i).2.1⟩⟩

/-- Vanishing effective forcing implies vanishing position and velocity in all three damping
regimes (`K_p, K_v > 0`). -/
theorem tendsto_vel_zero_of_forcing_tendsto_zero {d : ℕ} {P : FlockingParams} {Kp Kv t₀₀ : ℝ}
    (hKp : 0 < Kp) (hKv : 0 < Kv) {x w H : ℝ → AgentVec d}
    (hode : ∀ t ≥ t₀₀, HasDerivAt x (w t) t ∧
      HasDerivAt w (-(Kp / P.M) • x t - (Kv / P.M) • w t + P.M⁻¹ • H t) t)
    (hH_lim : Tendsto (fun t ↦ ‖H t‖) atTop (𝓝 0)) :
    Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) ∧ Tendsto (fun t ↦ ‖w t‖) atTop (𝓝 0) := by
  have hM := P.hM
  have hKtP_pos : 0 < Kp / P.M := div_pos hKp hM
  have hKtV_pos : 0 < Kv / P.M := div_pos hKv hM
  have hgoal : ∀ ε > 0, ∃ t₁ ≥ t₀₀, ∀ t ≥ t₁, ‖x t‖ < ε ∧ ‖w t‖ < ε := fun ε hε ↦ by
    rcases lt_trichotomy ((Kv / P.M) ^ 2) (4 * (Kp / P.M)) with hunder | hcrit | hover
    · let Kx := 4 / ((Kv / P.M) * Real.sqrt (4 * (Kp / P.M) - (Kv / P.M) ^ 2))
      let Kw := 4 * Real.sqrt (Kp / P.M) /
        ((Kv / P.M) * Real.sqrt (4 * (Kp / P.M) - (Kv / P.M) ^ 2))
      let K := max Kx Kw + 1
      let CH := ε * P.M / (4 * K)
      have hCH : 0 < CH := div_pos (mul_pos hε hM) (by positivity)
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hH_lim.eventually (ge_mem_nhds hCH))
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm3_underdamped_single hKp hKv hCH.le hunder
        (fun t ht ↦ hode t (le_trans (le_max_left t₀₀ t₀) ht))
        (fun t ht ↦ ht₀ t (le_trans (le_max_right t₀₀ t₀) ht)) (ε / 4) (by linarith)
      refine ⟨t₁, le_trans (le_max_left t₀₀ t₀) ht₁, fun t ht ↦ ?_⟩
      obtain ⟨hx, hw⟩ := hbd t ht
      have h1 : CH / P.M = ε / (4 * K) := by dsimp [CH]; field_simp [hM.ne']
      have hKx : Kx * (CH / P.M) ≤ ε / 4 := by
        rw [h1]; calc Kx * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      have hKw : Kw * (CH / P.M) ≤ ε / 4 := by
        rw [h1]; calc Kw * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      exact ⟨by linarith, by linarith⟩
    · let Kx := 4 / (Kv / P.M) ^ 2
      let Kw := 4 / (Real.exp 1 * (Kv / P.M))
      let K := max Kx Kw + 1
      let CH := ε * P.M / (4 * K)
      have hCH : 0 < CH := div_pos (mul_pos hε hM) (by positivity)
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hH_lim.eventually (ge_mem_nhds hCH))
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm4_critically_damped_single hKp hKv hCH.le hcrit
        (fun t ht ↦ hode t (le_trans (le_max_left t₀₀ t₀) ht))
        (fun t ht ↦ ht₀ t (le_trans (le_max_right t₀₀ t₀) ht)) (ε / 4) (by linarith)
      refine ⟨t₁, le_trans (le_max_left t₀₀ t₀) ht₁, fun t ht ↦ ?_⟩
      obtain ⟨hx, hw⟩ := hbd t ht
      have h1 : CH / P.M = ε / (4 * K) := by dsimp [CH]; field_simp [hM.ne']
      have hKx : Kx * (CH / P.M) ≤ ε / 4 := by
        rw [h1]; calc Kx * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      have hKw : Kw * (CH / P.M) ≤ ε / 4 := by
        rw [h1]; calc Kw * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      exact ⟨by linarith, by linarith⟩
    · let Kx := 1 / Kp
      let Kw := 4 / Kv
      let K := max Kx Kw + 1
      let CH := ε / (4 * K)
      have hCH : 0 < CH := div_pos hε (by positivity)
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp (hH_lim.eventually (ge_mem_nhds hCH))
      obtain ⟨t₁, ht₁, hbd⟩ := repaired_thm3_overdamped_single hKp hKv hCH.le hover
        (fun t ht ↦ hode t (le_trans (le_max_left t₀₀ t₀) ht))
        (fun t ht ↦ ht₀ t (le_trans (le_max_right t₀₀ t₀) ht)) (ε / 4) (by linarith)
      refine ⟨t₁, le_trans (le_max_left t₀₀ t₀) ht₁, fun t ht ↦ ?_⟩
      obtain ⟨hx, _, hw⟩ := hbd t ht
      have hKx : CH / Kp ≤ ε / 4 := by
        have h1 : CH / Kp = Kx * CH := by dsimp [Kx]; ring
        rw [h1]
        calc Kx * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_left Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      have hKw : (4 / (Kv / P.M)) * (CH / P.M) ≤ ε / 4 := by
        have h1 : (4 / (Kv / P.M)) * (CH / P.M) = Kw * CH := by
          dsimp [Kw]; field_simp [hM.ne', hKv.ne']
        rw [h1]
        calc Kw * (ε / (4 * K)) ≤ K * (ε / (4 * K)) :=
          mul_le_mul_of_nonneg_right (by linarith [le_max_right Kx Kw]) (by positivity)
          _ = ε / 4 := by field_simp [show K ≠ 0 by positivity]
      exact ⟨by linarith, by linarith⟩
  rw [Metric.tendsto_atTop, Metric.tendsto_atTop]
  constructor <;> intro ε hε
  · obtain ⟨t₁, _, ht₁⟩ := hgoal ε hε
    exact ⟨t₁, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (ht₁ t ht).1⟩
  · obtain ⟨t₁, _, ht₁⟩ := hgoal ε hε
    exact ⟨t₁, fun t ht ↦ by
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (ht₁ t ht).2⟩

/-- Repaired Corollary 1 (second claim): if every agent's effective forcing vanishes as
`t → ∞`, then the system exhibits proper exact flocking (`MovingFrameProperExactFlocking`)
regardless of the damping regime. -/
theorem repaired_corollary1_proper_of_forcing_tendsto_zero {N d : ℕ} {P : FlockingParams}
    {Kp Kv : ℝ} (hKp : 0 < Kp) (hKv : 0 < Kv) {fL : ℝ → AgentVec d}
    {X W : ℝ → AgentConfig N d} (hsol : IsMovingFrameSolution P fL X W)
    (hH_lim : ∀ i : Fin N, Tendsto (fun t ↦ ‖conservativeForce P (X t) i +
      dissipativeForce P (X t) (W t) i + totalPerturbation P Kp Kv fL X W t i‖)
      atTop (𝓝 0)) :
    MovingFrameProperExactFlocking X W := by
  have hlim : ∀ i : Fin N,
      Tendsto (fun t ↦ ‖X t i‖) atTop (𝓝 0) ∧ Tendsto (fun t ↦ ‖W t i‖) atTop (𝓝 0) :=
    fun i ↦ tendsto_vel_zero_of_forcing_tendsto_zero hKp hKv
      (isMovingFrameSolution_single_ode hsol i) (hH_lim i)
  have hX_ev : ∀ᶠ t in atTop, ∀ i : Fin N, ‖X t i‖ ≤ 1 :=
    Filter.eventually_all.mpr fun i ↦ (hlim i).1.eventually (ge_mem_nhds zero_lt_one)
  obtain ⟨T, hT⟩ := eventually_atTop.mp hX_ev
  exact movingFrameProperExactFlocking_of_tendsto_zero
    ⟨1, zero_lt_one, max T 0, le_max_right _ _,
      fun t ht i ↦ hT t (le_trans (le_max_left _ _) ht) i⟩
    fun i ↦ (hlim i).2

end

end Papers.arxiv_2311_05181
