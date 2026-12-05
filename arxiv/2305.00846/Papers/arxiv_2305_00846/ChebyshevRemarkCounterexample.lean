module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.ChebyshevConvergence

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Counterexample to the Printed Upper Endpoint $3 + 8\sqrt{8}$ in the Chebyshev Remark

This module formalizes the counterexample refuting the printed upper endpoint $3 + 8\sqrt{8}$ in
the Remark following Theorem 2 (`beta_distribution_in_simplex.tex:850`, `arXiv:2305.00846v1`),
where $3 + 8\sqrt{8}$ appears as a typographical misprint for $3 + \sqrt{8}$:
for $n = 1$, $a = (1)$, $b = (1/2)$, and $\rho = 9 \in (3 + \sqrt{8}, 3 + 8\sqrt{8})$,
$\max_{0 \le k \le N} |\hat{\xi}_k^{(1)} - \xi_k^{(1)}|$ cannot be bounded by $C \rho^{-N}$
(`thm_Chebyshev_remark_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2305_00846

open MeasureTheory Set Filter
open scoped BigOperators Topology

private def remarkA : Fin 1 → ℝ := fun _ ↦ 1
private noncomputable def remarkB : Fin 1 → ℝ := fun _ ↦ 1 / 2
private noncomputable def remarkH (z : ℝ) : ℝ := (1 - z) ^ (-(1 / 2 : ℝ))
private noncomputable def remarkF (z : ℝ) : ℝ := (genBetaRegComplex remarkA remarkB (z : ℂ)).re
private noncomputable def remarkF' (z : ℝ) : ℝ :=
  (deriv (genBetaRegComplex remarkA remarkB) (z : ℂ)).re
private noncomputable def remarkTheta (k : ℕ) : ℝ := chebCoeff remarkH k
private noncomputable def remarkNu (k : ℕ) : ℝ := chebCoeff remarkF' k
private noncomputable def remarkC (m : ℕ) : ℝ :=
  (ascPochhammer ℝ m).eval (1 / 2) / (m.factorial : ℝ)

private lemma remarkA_pos : ∀ i, 0 < remarkA i := fun _ ↦ zero_lt_one
private lemma remarkB_pos : ∀ i, 0 < remarkB i := fun _ ↦ by dsimp [remarkB]; norm_num

private lemma cos_map_mem_Icc_r (φ : ℝ) : (1 + Real.cos φ) / 4 ∈ Set.Icc (0 : ℝ) (1 / 2) :=
  ⟨by linarith [Real.neg_one_le_cos φ], by linarith [Real.cos_le_one φ]⟩

private lemma cos_map_mem_Ioo_r {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    (1 + Real.cos φ) / 4 ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  ⟨by linarith [Real.cos_pi ▸ Real.cos_lt_cos_of_nonneg_of_le_pi hφ.1.le le_rfl hφ.2],
   by linarith [Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hφ.2.le hφ.1]⟩

private lemma chebCoeff_congr_on_Ioo_r {f g : ℝ → ℝ}
    (hfg : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), f z = g z) (k : ℕ) :
    chebCoeff f k = chebCoeff g k := by
  rw [chebCoeff_def, chebCoeff_def]; congr 1
  rw [intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_of_le Real.pi_pos.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ by rw [hfg _ (cos_map_mem_Ioo_r hφ)]

private lemma mem_compl_Ici_one_iff_slitPlane_r {w : ℂ} :
    w ∉ (Complex.ofReal '' Set.Ici (1 : ℝ)) ↔ 1 - w ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  simp only [mem_image, mem_Ici, Complex.ext_iff, Complex.ofReal_re, Complex.ofReal_im,
    mem_union, mem_ofPred_eq, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    zero_sub, neg_ne_zero]
  refine ⟨fun h ↦ ?_, fun h ⟨x, hx, hxr, hxi⟩ ↦ ?_⟩
  · by_cases him : w.im = 0
    · left; have : ¬ (1 ≤ w.re) := fun hre ↦ h ⟨w.re, hre, rfl, him.symm⟩; linarith
    · exact Or.inr him
  · rcases h with hre | him <;> [linarith; exact him hxi.symm]

private lemma isOpen_compl_Ici_one_r :
    IsOpen {w : ℂ | w ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))} := by
  rw [show {w : ℂ | w ∉ (Complex.ofReal '' Set.Ici (1 : ℝ))} =
      (fun w : ℂ ↦ 1 - w) ⁻¹' Complex.slitPlane from
    Set.ext fun _ ↦ mem_compl_Ici_one_iff_slitPlane_r]
  exact Complex.isOpen_slitPlane.preimage (by fun_prop)

private lemma ofReal_mem_compl_Ici_one_r {z : ℝ} (hz : z < 1) :
    (z : ℂ) ∉ (Complex.ofReal '' Set.Ici (1 : ℝ)) := by
  rw [mem_compl_Ici_one_iff_slitPlane_r, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.ofReal_mem_slitPlane]; exact sub_pos.mpr hz

private lemma remarkH_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, |remarkTheta k| ≤ C * (2 : ℝ) ^ (-(k : ℤ)) :=
  chebCoeff_decay_of_analytic_slit
    (fun _ hw ↦ ((differentiableAt_id.const_sub 1).cpow_const
      (mem_compl_Ici_one_iff_slitPlane_r.mp hw)).differentiableWithinAt)
    (fun z hz ↦ by
      have hcp := Complex.ofReal_cpow (by linarith [hz.2] : 0 ≤ 1 - z) (-(1 / 2 : ℝ))
      push_cast at hcp ⊢; exact hcp.symm)
    ⟨by norm_num, by linarith [Real.sqrt_nonneg 8]⟩

private lemma tendsto_remarkTheta_zero : Tendsto remarkTheta atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := remarkH_decay
  have hlim : Tendsto (fun k : ℕ ↦ C * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = C * 0 by ring]
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul C
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hlim
  have hk := hC k; rwa [zpow_neg, zpow_natCast, ← inv_pow, ← one_div] at hk

private lemma hasSum_remarkTheta {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasSum (fun k : ℕ ↦
      (if k = 0 then (1 / 2 : ℝ) else 1) * remarkTheta k * shiftedChebyshevT k z) (remarkH z) :=
  hasSum_chebCoeff_shiftedChebyshevT
    (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun _ ht ↦ Or.inl (by dsimp; linarith [ht.2]))
    (by norm_num : (1 : ℝ) < 2) remarkH_decay.choose_spec.2 hz

/-! ### Step 1: Exact Formula at $k = N$ -/

private noncomputable def remarkEta (N : ℕ) : Fin (N + 1) → ℝ :=
  chebAlgoStep2 N (1 / 2) (fun _ ↦ 1)

private lemma chebAlgoApprox_remark_last {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 1) * chebAlgoApprox remarkA remarkB N ⟨N, Nat.lt_succ_self N⟩ =
      remarkEta N ⟨N, Nat.lt_succ_self N⟩ := by
  have hstep1 : chebAlgoStep1 N (chebAlgoInit N) = fun _ ↦ 1 := by
    ext j; rw [chebAlgoStep1_def, Fin.sum_univ_succ]
    simp
  rw [chebAlgoApprox_succ, show ∑ i : Fin 1, remarkA i = 1 by simp [remarkA],
    show remarkB (Fin.last 0) = 1 / 2 from rfl, chebAlgoApprox_zero, chebAlgoStep_def, hstep1]
  change ((N : ℝ) + 1) * chebAlgoStep4 N 1 (remarkEta N) (chebAlgoStep3 N 1 (remarkEta N))
      ⟨N, Nat.lt_succ_self N⟩ = remarkEta N ⟨N, Nat.lt_succ_self N⟩
  rw [chebAlgoStep4_of_pos N 1 (remarkEta N) (chebAlgoStep3 N 1 (remarkEta N))
    ⟨N, Nat.lt_succ_self N⟩ hN]
  have hstep3 := chebAlgoStep3_step N 1 (remarkEta N) hN le_rfl
  rw [chebAlgoStep3_self, chebAlgoStep3_succ_self] at hstep3
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [chebAlgoStep3_succ_self, hstep3]
  field_simp [hN_pos.ne', (by positivity : (N : ℝ) + 1 ≠ 0),
    (by positivity : 1 + 1 / (N : ℝ) ≠ 0)]; ring

private lemma remarkF_hasDerivAt_complex {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ genBetaRegComplex remarkA remarkB (t : ℂ))
      (deriv (genBetaRegComplex remarkA remarkB) (z : ℂ) * 1) z :=
  ((differentiableOn_genBetaRegComplex_compl_Ici remarkA_pos).differentiableAt
    (isOpen_compl_Ici_one_r.mem_nhds (ofReal_mem_compl_Ici_one_r hz.2))).hasDerivAt.comp z
    Complex.ofRealCLM.hasDerivAt

private lemma remarkF_ode_on_Ioo {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    remarkF z + z * remarkF' z = remarkH z := by
  have hz01 : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hz.1, by linarith [hz.2]⟩
  have hd_real : HasDerivAt (genBetaReg remarkA remarkB) (deriv (genBetaReg remarkA remarkB) z) z :=
    have hd := hasDerivAt_genBetaReg remarkA_pos remarkB_pos hz01; by rwa [← hd.deriv] at hd
  have hdR : HasDerivAt (fun t : ℝ ↦ genBetaRegComplex remarkA remarkB (t : ℂ))
      ((deriv (genBetaReg remarkA remarkB) z : ℝ) : ℂ) z :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z hd_real).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioo.mem_nhds hz01)
        fun _ ht ↦ genBetaRegComplex_eq_genBetaReg remarkA_pos remarkB_pos ht)
  have hF' : remarkF' z = deriv (genBetaReg remarkA remarkB) z := by
    have heq : deriv (genBetaRegComplex remarkA remarkB) (z : ℂ) =
        ((deriv (genBetaReg remarkA remarkB) z : ℝ) : ℂ) := by
      simpa using (remarkF_hasDerivAt_complex hz01).unique hdR
    dsimp [remarkF']; rw [heq, Complex.ofReal_re]
  have hF : remarkF z = genBetaReg remarkA remarkB z := by
    dsimp [remarkF]; rw [genBetaRegComplex_eq_genBetaReg remarkA_pos remarkB_pos hz01,
      Complex.ofReal_re]
  have hode := genBetaReg_ode remarkA_pos remarkB_pos hz01
  rw [show ∑ i : Fin 1, remarkA i = 1 by simp [remarkA], one_mul,
    show remarkB (Fin.last 0) - 1 = -(1 / 2 : ℝ) by dsimp [remarkB]; norm_num,
    genBetaReg_zero, mul_one, ← hF, ← hF'] at hode
  exact hode

private lemma remark_diff_formula {N : ℕ} (hN : 1 ≤ N) :
    ((N : ℝ) + 1) * (chebAlgoApprox remarkA remarkB N ⟨N, Nat.lt_succ_self N⟩ -
        chebBetaCoeff remarkA remarkB N) =
      (remarkEta N ⟨N, Nat.lt_succ_self N⟩ - remarkTheta N) +
        (remarkNu N + remarkNu (N + 1)) / 4 := by
  have hF_holo := differentiableOn_genBetaRegComplex_compl_Ici (b := remarkB) remarkA_pos
  have hF_cont : ContinuousOn remarkF (Set.Icc (0 : ℝ) (1 / 2)) := fun z hz ↦
    (Complex.continuous_re.continuousAt.comp ((hF_holo.continuousOn.continuousAt
      (isOpen_compl_Ici_one_r.mem_nhds (ofReal_mem_compl_Ici_one_r (by linarith [hz.2])))).comp
      Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hF'_cont : ContinuousOn remarkF' (Set.Icc (0 : ℝ) (1 / 2)) := fun z hz ↦
    (Complex.continuous_re.continuousAt.comp
      (((hF_holo.deriv isOpen_compl_Ici_one_r).continuousOn.continuousAt
        (isOpen_compl_Ici_one_r.mem_nhds (ofReal_mem_compl_Ici_one_r (by linarith [hz.2])))).comp
        Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hF_deriv : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt remarkF (remarkF' z) z := fun z hz ↦
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt z
      (remarkF_hasDerivAt_complex ⟨hz.1, by linarith [hz.2]⟩)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [remarkF'])
  have hxi_eq : chebBetaCoeff remarkA remarkB N = chebCoeff remarkF N := by
    rw [chebBetaCoeff_def]
    exact chebCoeff_congr_on_Ioo_r (fun z hz ↦ by
      dsimp [remarkF]
      rw [genBetaRegComplex_eq_genBetaReg remarkA_pos remarkB_pos ⟨hz.1, by linarith [hz.2]⟩,
        Complex.ofReal_re]) N
  have hantideriv := chebCoeff_antideriv_rel hF_cont hF_deriv hF'_cont hN
  rw [← hxi_eq] at hantideriv
  have hode_coeff : remarkTheta N =
      chebBetaCoeff remarkA remarkB N +
        (remarkNu (N - 1) + 2 * remarkNu N + remarkNu (N + 1)) / 8 := by
    have hmul_cont : ContinuousOn (fun z : ℝ ↦ z * remarkF' z) (Set.Icc (0 : ℝ) (1 / 2)) :=
      continuousOn_id.mul hF'_cont
    rw [remarkTheta, chebCoeff_congr_on_Ioo_r (fun z hz ↦ (remarkF_ode_on_Ioo hz).symm) N,
      chebCoeff_add hF_cont hmul_cont N, ← hxi_eq]
    change chebBetaCoeff remarkA remarkB N + chebCoeff (fun z ↦ z * remarkF' z) N = _
    rw [chebCoeff_mul_id_succ hF'_cont hN]; rfl
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hnu_prev : remarkNu (N - 1) =
      8 * (N : ℝ) * chebBetaCoeff remarkA remarkB N + remarkNu (N + 1) := by
    dsimp [remarkNu]
    linarith [(eq_div_iff (by positivity : 8 * (N : ℝ) ≠ 0)).mp hantideriv]
  rw [mul_sub, chebAlgoApprox_remark_last hN, hode_coeff, hnu_prev]; ring

/-! ### Step 2: Positivity and Leading Coefficient of $\mathrm{chebCoeff}(z \mapsto z^m)$ -/

private noncomputable def stepChebBasis (m : ℕ) (r : Fin (m + 1)) (s : Fin (m + 2)) : ℝ :=
  if r.1 = 0 then (if s.1 = 0 then 1 / 4 else 0) + (if s.1 = 1 then 1 / 4 else 0)
  else (if s.1 = r.1 + 1 then 1 / 8 else 0) + (if s.1 = r.1 then 1 / 4 else 0) +
    (if s.1 = r.1 - 1 then 1 / 8 else 0)

private lemma pow_eq_sum_nonneg_shiftedChebyshevT (m : ℕ) :
    ∃ a : Fin (m + 1) → ℝ, (∀ r, 0 ≤ a r) ∧
      a (Fin.last m) = (if m = 0 then 1 else 2 * (1 / 8 : ℝ) ^ m) ∧
      ∀ z, z ^ m = ∑ r : Fin (m + 1), a r * shiftedChebyshevT r.1 z := by
  induction m with
  | zero => exact ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, by simp, fun z ↦ by simp⟩
  | succ m ih =>
    obtain ⟨a, ha_nn, ha_last, ha_sum⟩ := ih
    refine ⟨fun s ↦ ∑ r : Fin (m + 1), a r * stepChebBasis m r s,
      fun s ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha_nn r)
        (by dsimp [stepChebBasis]; split_ifs <;> positivity),
      ?_, fun z ↦ ?_⟩
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hterm : ∀ r : Fin (m + 1), a r * stepChebBasis m r (Fin.last (m + 1)) =
          if r = Fin.last m then (if m = 0 then 1 / 4 else 2 * (1 / 8 : ℝ) ^ (m + 1))
          else 0 := by
        intro r; by_cases hrl : r = Fin.last m
        · subst hrl; rcases eq_or_ne m 0 with rfl | hm0
          · rw [ha_last]; simp [stepChebBasis]
          · have hne2 : m + 1 ≠ m - 1 := by omega
            rw [ha_last]
            simp [stepChebBasis, hm0, hne2, pow_succ]
            ring
        · have hr_lt : r.1 < m :=
            lt_of_le_of_ne (Nat.lt_succ_iff.mp r.2) (fun h ↦ hrl (Fin.ext h))
          have hzero : stepChebBasis m r (Fin.last (m + 1)) = 0 := by
            dsimp [stepChebBasis]
            by_cases hr0 : r.1 = 0
            · have hm_ne : m ≠ 0 := by omega
              simp [hr0, hm_ne]
            · have h1 : m ≠ r.1 := by omega
              have h2 : m + 1 ≠ r.1 := by omega
              have h3 : m + 1 ≠ r.1 - 1 := by omega
              simp [hr0, h1, h2, h3]
          rw [hzero, mul_zero, ite_eq_right hrl]
      rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hm0 <;> [subst hm0; skip] <;> norm_num
    · have hpick : ∀ (c : ℝ) (k : ℕ), k < m + 2 →
          (∑ s : Fin (m + 2), (if s.1 = k then c else 0) * shiftedChebyshevT s.1 z) =
            c * shiftedChebyshevT k z := fun c k hk ↦ by
        rw [Finset.sum_eq_single ⟨k, hk⟩ (fun s _ hs ↦ by simp [Fin.ext_iff.not.mp hs])
          (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
      have hstep : ∀ r : Fin (m + 1),
          ∑ s : Fin (m + 2), stepChebBasis m r s * shiftedChebyshevT s.1 z =
            z * shiftedChebyshevT r.1 z := fun r ↦ by
        dsimp [stepChebBasis]; by_cases hr0 : r.1 = 0
        · simp only [hr0, ↓reduceIte, add_mul, Finset.sum_add_distrib]
          rw [hpick (1 / 4) 0 (by omega), hpick (1 / 4) 1 (by omega), shiftedChebyshevT_zero,
            mul_one]
          conv_rhs => rw [z_eq_shiftedChebyshevT z]
          ring
        · simp only [hr0, ↓reduceIte, add_mul, Finset.sum_add_distrib]
          rw [hpick (1 / 8) (r.1 + 1) (by omega), hpick (1 / 4) r.1 (by omega),
            hpick (1 / 8) (r.1 - 1) (by omega),
            z_mul_shiftedChebyshevT r.1 (Nat.one_le_iff_ne_zero.mpr hr0) z]; ring
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; symm
      calc ∑ r : Fin (m + 1),
            ∑ s : Fin (m + 2), a r * stepChebBasis m r s * shiftedChebyshevT s.1 z
          = ∑ r : Fin (m + 1), a r * ∑ s : Fin (m + 2),
              stepChebBasis m r s * shiftedChebyshevT s.1 z :=
            Finset.sum_congr rfl fun r _ ↦ by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
        _ = z * ∑ r : Fin (m + 1), a r * shiftedChebyshevT r.1 z := by
            simp_rw [hstep]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
        _ = z ^ (m + 1) := by rw [← ha_sum z]; ring

private lemma chebCoeff_sum_shiftedChebyshevT {n : ℕ} (a : Fin n → ℝ) (k : ℕ) :
    chebCoeff (fun z : ℝ ↦ ∑ r : Fin n, a r * shiftedChebyshevT r.1 z) k =
      ∑ r : Fin n, a r * chebCoeff (shiftedChebyshevT r.1) k := by
  rw [chebCoeff_def]; simp_rw [shiftedChebyshevT_cos, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum (fun r _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 Real.pi), Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [chebCoeff_def]; simp_rw [shiftedChebyshevT_cos]
  have h1 : (∫ φ in (0 : ℝ)..Real.pi,
      a r * Real.cos ((r.1 : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      a r * ∫ φ in (0 : ℝ)..Real.pi, Real.cos ((r.1 : ℝ) * φ) * Real.cos ((k : ℝ) * φ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun φ _ ↦ by ring
  rw [h1]; ring

private lemma chebCoeff_pow_nonneg (m k : ℕ) : 0 ≤ chebCoeff (fun z : ℝ ↦ z ^ m) k := by
  obtain ⟨a, ha_nn, _, ha_sum⟩ := pow_eq_sum_nonneg_shiftedChebyshevT m
  rw [show (fun z : ℝ ↦ z ^ m) = fun z ↦ ∑ r : Fin (m + 1), a r * shiftedChebyshevT r.1 z from
    funext ha_sum, chebCoeff_sum_shiftedChebyshevT]
  exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ha_nn r)
    (by rw [chebCoeff_shiftedChebyshevT]; split_ifs <;> norm_num)

private lemma chebCoeff_pow_self (k : ℕ) :
    chebCoeff (fun z : ℝ ↦ z ^ k) k = 2 * (1 / 8 : ℝ) ^ k := by
  obtain ⟨a, _, ha_last, ha_sum⟩ := pow_eq_sum_nonneg_shiftedChebyshevT k
  rw [show (fun z : ℝ ↦ z ^ k) = fun z ↦ ∑ r : Fin (k + 1), a r * shiftedChebyshevT r.1 z from
    funext ha_sum, chebCoeff_sum_shiftedChebyshevT,
    Finset.sum_eq_single (Fin.last k)
      (fun r _ hr ↦ by
        have hrk : r.1 ≠ k := fun h ↦ hr (Fin.ext (h.trans (Fin.val_last k).symm))
        rw [chebCoeff_shiftedChebyshevT, ite_eq_right hrk, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [chebCoeff_shiftedChebyshevT, ha_last]
  simp only [Fin.val_last, ↓reduceIte]
  split_ifs with hk0 <;> [subst hk0; skip] <;> norm_num

/-! ### Step 3: Power Series of $h$ and $F'$, Positivity, and Lower Bounds -/

private lemma remarkC_succ (m : ℕ) :
    remarkC (m + 1) = remarkC m * (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) := by
  dsimp [remarkC]
  rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]; ring

private lemma remarkC_bounds (m : ℕ) :
    0 < remarkC m ∧ 1 / (2 * ((m : ℝ) + 1)) ≤ remarkC m ∧ remarkC m ≤ 1 := by
  induction m with
  | zero => simp [remarkC]; norm_num
  | succ m ih =>
    rcases ih with ⟨hpos, hlow, hhigh⟩; rw [remarkC_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfac_pos : 0 < ((m : ℝ) + 1 / 2) / ((m : ℝ) + 1) := by positivity
    refine ⟨mul_pos hpos hfac_pos, ?_, (mul_le_mul_of_nonneg_right hhigh hfac_pos.le).trans
      (by rw [one_mul, div_le_one hm1]; linarith)⟩
    have h2 : 1 / (2 * (((m + 1 : ℕ) : ℝ) + 1)) ≤
        (1 / (2 * ((m : ℝ) + 1))) * (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1)) := by
      push_cast; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
    exact h2.trans (mul_le_mul_of_nonneg_right hlow hfac_pos.le)

private lemma ring_choose_half_eq_remarkC (m : ℕ) :
    Ring.choose ((1 / 2 : ℝ) + m - 1) m = remarkC m := by
  induction m with
  | zero => simp [Ring.choose, remarkC]
  | succ m ih =>
    have h1 := Ring.choose_add_smul_choose ((1 / 2 : ℝ) + m - 1) m 1
    rw [show (1 / 2 : ℝ) + (m : ℝ) - 1 + (1 : ℕ) = (1 / 2 : ℝ) + (m : ℝ) by push_cast; ring,
      Nat.choose_one_right, Ring.choose_one_right, nsmul_eq_mul] at h1
    have hm1 : (((m + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [show (1 / 2 : ℝ) + ((m + 1 : ℕ) : ℝ) - 1 = (1 / 2 : ℝ) + (m : ℝ) by push_cast; ring,
      ← mul_left_inj' hm1, mul_comm _ (((m + 1 : ℕ) : ℝ)), h1, ih, remarkC_succ]
    push_cast; field_simp [hm1]; ring

private lemma hasSum_remarkH_pow {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ ↦ remarkC m * z ^ m) (remarkH z) := by
  have hz_ball : z ∈ Metric.eball 0 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hz.1]
    exact ENNReal.ofReal_lt_one.mpr (by linarith [hz.2])
  have hfps := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2 : ℝ)).hasSum hz_ball
  simp only [zero_add] at hfps
  rw [show 1 / (1 - z) ^ (1 / 2 : ℝ) = remarkH z by
    rw [remarkH, one_div, ← Real.rpow_neg (by linarith [hz.2] : 0 ≤ 1 - z)]] at hfps
  refine hfps.congr_fun fun m ↦ ?_
  simp only [FormalMultilinearSeries.ofScalars, smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
    smul_eq_mul, ring_choose_half_eq_remarkC]

private lemma hasSum_remarkF'_pow {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasSum (fun m : ℕ ↦ (((m : ℝ) + 1) * remarkC (m + 1) / ((m : ℝ) + 2)) * z ^ m)
      (remarkF' z) := by
  have hz_norm : ‖(z : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hz.1.le]; linarith [hz.2]
  have hsF : HasSum (fun m : ℕ ↦ (remarkC m / ((m : ℝ) + 1)) * z ^ m) (remarkF z) := by
    refine (Complex.reCLM.hasSum
      (hasSum_taylorBetaCoeff_one_complex remarkA_pos remarkB_pos hz_norm)).congr_fun fun m ↦ ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      show 1 - remarkB 0 = 1 / 2 by dsimp [remarkB]; norm_num, show remarkA 0 = 1 from rfl]
    dsimp [remarkC]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]; ring
  have hsub := (hasSum_remarkH_pow (Set.Ioo_subset_Icc_self hz)).sub hsF
  rw [show remarkH z - remarkF z = z * remarkF' z by linarith [remarkF_ode_on_Ioo hz]] at hsub
  have hsub' : HasSum (fun m : ℕ ↦ remarkC m * z ^ m - (remarkC m / ((m : ℝ) + 1)) * z ^ m)
      (z * remarkF' z + ∑ i ∈ Finset.range 1,
        (remarkC i * z ^ i - (remarkC i / ((i : ℝ) + 1)) * z ^ i)) := by simpa using hsub
  have hmul := ((hasSum_nat_add_iff 1).mpr hsub').mul_left z⁻¹
  rw [inv_mul_cancel_left₀ hz.1.ne'] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  rw [pow_succ', Nat.cast_add, Nat.cast_one]
  field_simp [hz.1.ne', (by positivity : (m : ℝ) + 1 ≠ 0),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]; ring

private lemma hasSum_chebCoeff_of_hasSum_pow {g : ℝ → ℝ} {d : ℕ → ℝ} (hd : ∀ m, |d m| ≤ 1)
    (hg : ∀ z ∈ Set.Ioo (0 : ℝ) (1 / 2), HasSum (fun m : ℕ ↦ d m * z ^ m) (g z)) (k : ℕ) :
    HasSum (fun m : ℕ ↦ d m * chebCoeff (fun z ↦ z ^ m) k) (chebCoeff g k) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 Real.pi)
  let G : ℕ → ℝ → ℝ := fun m φ ↦ d m * ((1 + Real.cos φ) / 4) ^ m * Real.cos ((k : ℝ) * φ)
  let bound : ℕ → ℝ → ℝ := fun m _ ↦ (1 / 2 : ℝ) ^ m
  have hae : ∀ᵐ φ ∂μ, φ ∈ Set.Ioo (0 : ℝ) Real.pi := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_iff.mpr (measure_mono_null (t := ({Real.pi} : Set ℝ)) (fun φ hφ ↦ ?_)
      Real.volume_singleton)
    simp only [Set.mem_ofPred_eq, not_imp, Set.mem_Ioc, Set.mem_Ioo, not_and, not_lt] at hφ
    exact Set.mem_singleton_iff.mpr (le_antisymm hφ.1.2 (hφ.2 hφ.1.1))
  have h_bound : ∀ m : ℕ, ∀ᵐ φ ∂μ, ‖G m φ‖ ≤ bound m φ := fun m ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with φ _
    have hmem := cos_map_mem_Icc_r φ
    dsimp only [G, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hmem.1 m)]
    exact (mul_le_mul (mul_le_mul (hd m) (pow_le_pow_left₀ hmem.1 hmem.2 m)
        (pow_nonneg hmem.1 m) zero_le_one) (Real.abs_cos_le_one _)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h_integrable : Integrable (fun φ : ℝ ↦ ∑' m : ℕ, bound m φ) μ := by
    have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
    exact integrable_const (∑' m : ℕ, (1 / 2 : ℝ) ^ m)
  have hint := (MeasureTheory.hasSum_integral_of_dominated_convergence bound
    (fun m ↦ (by fun_prop : Continuous (G m)).aestronglyMeasurable) h_bound
    (Filter.Eventually.of_forall fun _ ↦ summable_geometric_of_lt_one (by norm_num) (by norm_num))
    h_integrable (hae.mono fun φ hφ ↦
      (hg ((1 + Real.cos φ) / 4) (cos_map_mem_Ioo_r hφ)).mul_right
        (Real.cos ((k : ℝ) * φ)))).mul_left (2 / Real.pi)
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le, ← chebCoeff_def] at hint
  refine hint.congr_fun fun m ↦ ?_
  rw [← intervalIntegral.integral_of_le Real.pi_pos.le,
    show (fun φ : ℝ ↦ G m φ) = fun φ ↦ d m * (((1 + Real.cos φ) / 4) ^ m * Real.cos ((k : ℝ) * φ))
      by ext φ; dsimp [G]; ring, intervalIntegral.integral_const_mul, chebCoeff_def]
  ring

private lemma hasSum_remarkTheta_pow (k : ℕ) :
    HasSum (fun m : ℕ ↦ remarkC m * chebCoeff (fun z : ℝ ↦ z ^ m) k) (remarkTheta k) :=
  hasSum_chebCoeff_of_hasSum_pow
    (fun m ↦ by have hb := remarkC_bounds m; rw [abs_of_pos hb.1]; exact hb.2.2)
    (fun z hz ↦ hasSum_remarkH_pow (Set.Ioo_subset_Icc_self hz)) k

private lemma hasSum_remarkNu_pow (k : ℕ) :
    HasSum (fun m : ℕ ↦
        (((m : ℝ) + 1) * remarkC (m + 1) / ((m : ℝ) + 2)) * chebCoeff (fun z : ℝ ↦ z ^ m) k)
      (remarkNu k) :=
  hasSum_chebCoeff_of_hasSum_pow
    (fun m ↦ by
      have hb := remarkC_bounds (m + 1); have hb1 := hb.1
      rw [abs_of_pos (by positivity)]
      exact (div_le_one (by positivity)).mpr
        (by nlinarith [hb.2.2, show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]))
    (fun z hz ↦ hasSum_remarkF'_pow hz) k

private lemma remarkTheta_nonneg (k : ℕ) : 0 ≤ remarkTheta k :=
  (hasSum_remarkTheta_pow k).nonneg fun m ↦
    mul_nonneg (remarkC_bounds m).1.le (chebCoeff_pow_nonneg m k)

private lemma remarkNu_nonneg (k : ℕ) : 0 ≤ remarkNu k :=
  (hasSum_remarkNu_pow k).nonneg fun m ↦
    have hb1 := (remarkC_bounds (m + 1)).1
    mul_nonneg (by positivity) (chebCoeff_pow_nonneg m k)

private lemma remarkTheta_lower_bound (k : ℕ) :
    (1 / ((k : ℝ) + 1)) * (1 / 8 : ℝ) ^ k ≤ remarkTheta k := by
  have hs := hasSum_remarkTheta_pow k
  have hle : remarkC k * chebCoeff (fun z : ℝ ↦ z ^ k) k ≤ remarkTheta k := by
    rw [← hs.tsum_eq]
    exact hs.summable.le_tsum k (fun m _ ↦
      mul_nonneg (remarkC_bounds m).1.le (chebCoeff_pow_nonneg m k))
  rw [chebCoeff_pow_self] at hle
  have hmul := mul_le_mul_of_nonneg_right (remarkC_bounds k).2.1
    (by positivity : 0 ≤ 2 * (1 / 8 : ℝ) ^ k)
  have heq : (1 / (2 * ((k : ℝ) + 1))) * (2 * (1 / 8 : ℝ) ^ k) =
      (1 / ((k : ℝ) + 1)) * (1 / 8 : ℝ) ^ k := by
    field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)]
  linarith

private lemma remarkNu_ge_half_remarkTheta {k : ℕ} (hk : 1 ≤ k) :
    (1 / 2 : ℝ) * remarkTheta k ≤ remarkNu k := by
  have hs_th := (hasSum_remarkTheta_pow k).mul_left (1 / 2 : ℝ)
  have hs_nu := hasSum_remarkNu_pow k
  rw [← hs_th.tsum_eq, ← hs_nu.tsum_eq]
  refine hs_th.summable.tsum_le_tsum (fun m ↦ ?_) hs_nu.summable
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [chebCoeff_one, show k ≠ 0 by omega]
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hc_pos : 0 < remarkC m := (remarkC_bounds m).1
    have hmul : (1 / 2 : ℝ) * remarkC m ≤
        ((m : ℝ) + 1) * remarkC (m + 1) / ((m : ℝ) + 2) := by
      rw [remarkC_succ]
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
      have hdiv : (1 / 2 : ℝ) ≤ ((m : ℝ) + 1 / 2) / ((m : ℝ) + 2) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      have heq : ((m : ℝ) + 1) * (remarkC m * (((m : ℝ) + 1 / 2) / ((m : ℝ) + 1))) /
          ((m : ℝ) + 2) = (((m : ℝ) + 1 / 2) / ((m : ℝ) + 2)) * remarkC m := by
        field_simp [(by positivity : (m : ℝ) + 1 ≠ 0), (by positivity : (m : ℝ) + 2 ≠ 0)]
      rw [heq]; exact mul_le_mul_of_nonneg_right hdiv hc_pos.le
    calc (1 / 2 : ℝ) * (remarkC m * chebCoeff (fun z : ℝ ↦ z ^ m) k)
        = ((1 / 2 : ℝ) * remarkC m) * chebCoeff (fun z : ℝ ↦ z ^ m) k := by ring
      _ ≤ (((m : ℝ) + 1) * remarkC (m + 1) / ((m : ℝ) + 2)) *
            chebCoeff (fun z : ℝ ↦ z ^ m) k :=
          mul_le_mul_of_nonneg_right hmul (chebCoeff_pow_nonneg m k)

/-! ### Step 4: Three-Term ODE Recurrence and Ratio Bound $\theta_{k+1} \le \theta_k / 5$ -/

private lemma remarkTheta_rec {k : ℕ} (hk : 1 ≤ k) :
    (2 * (k : ℝ) + 1) * remarkTheta (k + 1) + (2 * (k : ℝ) - 1) * remarkTheta (k - 1) =
      12 * (k : ℝ) * remarkTheta k := by
  let g : ℝ → ℝ := fun φ ↦ (3 - Real.cos φ) / 4
  have hg_pos : ∀ φ : ℝ, 0 < g φ := fun φ ↦ by dsimp [g]; linarith [Real.cos_le_one φ]
  let u : ℝ → ℝ := fun φ ↦ remarkH ((1 + Real.cos φ) / 4)
  have hu_eq : ∀ φ : ℝ, u φ = (g φ) ^ (-(1 / 2 : ℝ)) := fun φ ↦ by
    dsimp [u, remarkH, g]; congr 1; ring
  let u' : ℝ → ℝ := fun φ ↦ -(1 / 2 : ℝ) * (g φ) ^ (-(1 / 2 : ℝ) - 1) * (Real.sin φ / 4)
  have hu_deriv : ∀ φ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi), HasDerivAt u (u' φ) φ :=
    fun φ _ ↦ by
      have hg_deriv : HasDerivAt g (Real.sin φ / 4) φ := by
        simpa using ((hasDerivAt_const φ 3).sub (Real.hasDerivAt_cos φ)).div_const 4
      exact ((Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl (hg_pos φ).ne')).comp φ hg_deriv).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hu_eq)
  have hu_ode : ∀ φ : ℝ, 2 * (3 - Real.cos φ) * u' φ = -Real.sin φ * u φ := fun φ ↦ by
    rw [hu_eq φ]; dsimp [u']
    have hpow : g φ * (g φ) ^ (-(1 / 2 : ℝ) - 1) = (g φ) ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (g φ)]
      rw [← Real.rpow_add (hg_pos φ)]; congr 1; ring
    have h23 : 2 * (3 - Real.cos φ) = 8 * g φ := by dsimp [g]; ring
    rw [h23, show (8 * g φ) * (-(1 / 2 : ℝ) * (g φ) ^ (-(1 / 2 : ℝ) - 1) * (Real.sin φ / 4)) =
      -Real.sin φ * (g φ * (g φ) ^ (-(1 / 2 : ℝ) - 1)) by ring, hpow]
  let v : ℝ → ℝ := fun φ ↦ 2 * (3 - Real.cos φ) * Real.sin ((k : ℝ) * φ)
  let v' : ℝ → ℝ := fun φ ↦ 2 * Real.sin φ * Real.sin ((k : ℝ) * φ) +
    2 * (3 - Real.cos φ) * ((k : ℝ) * Real.cos ((k : ℝ) * φ))
  have hv_deriv : ∀ φ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max 0 Real.pi), HasDerivAt v (v' φ) φ :=
    fun φ _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (3 - Real.cos t)) (2 * Real.sin φ) φ := by
        simpa using ((hasDerivAt_const φ 3).sub (Real.hasDerivAt_cos φ)).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t))
        (Real.cos ((k : ℝ) * φ) * (k : ℝ)) φ :=
        (Real.hasDerivAt_sin ((k : ℝ) * φ)).comp φ
          (by simpa using (hasDerivAt_id φ).const_mul (k : ℝ))
      convert h1.mul h2 using 1; dsimp [v']; ring
  have hu_cont' : Continuous u :=
    (Continuous.rpow_const (by fun_prop) fun φ ↦ Or.inl (hg_pos φ).ne').congr
      fun φ ↦ (hu_eq φ).symm
  have hu'_cont : Continuous u' :=
    (continuous_const.mul (Continuous.rpow_const (by fun_prop)
      fun φ ↦ Or.inl (hg_pos φ).ne')).mul (by fun_prop)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont'.continuousOn (by fun_prop : ContinuousOn v (Set.uIcc 0 Real.pi))
    hu_deriv hv_deriv (hu'_cont.intervalIntegrable 0 Real.pi)
    (Continuous.intervalIntegrable (by fun_prop) 0 Real.pi)
  have hv_pi : v Real.pi = 0 := by dsimp [v]; rw [Real.sin_nat_mul_pi, mul_zero]
  have hv_0 : v 0 = 0 := by dsimp [v]; simp
  rw [hv_pi, hv_0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hint_zero : (∫ φ in (0 : ℝ)..Real.pi, u φ * v' φ + u' φ * v φ) = 0 := by
    rw [intervalIntegral.integral_add (f := fun φ ↦ u φ * v' φ) (g := fun φ ↦ u' φ * v φ)
      (Continuous.intervalIntegrable (hu_cont'.mul (by fun_prop)) 0 Real.pi)
      (Continuous.intervalIntegrable (hu'_cont.mul (by fun_prop)) 0 Real.pi), hibp, neg_add_cancel]
  have htrig : ∀ φ : ℝ, u φ * v' φ + u' φ * v φ =
      6 * (k : ℝ) * (u φ * Real.cos ((k : ℝ) * φ)) -
        (1 / 2 : ℝ) * ((2 * (k : ℝ) + 1) * (u φ * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) +
          (2 * (k : ℝ) - 1) * (u φ * Real.cos (((k - 1 : ℕ) : ℝ) * φ))) := fun φ ↦ by
    have huv : u' φ * v φ = -u φ * (Real.sin φ * Real.sin ((k : ℝ) * φ)) := by
      dsimp [v]; rw [show u' φ * (2 * (3 - Real.cos φ) * Real.sin ((k : ℝ) * φ)) =
        (2 * (3 - Real.cos φ) * u' φ) * Real.sin ((k : ℝ) * φ) by ring, hu_ode φ]; ring
    have hcos_add : Real.cos (((k + 1 : ℕ) : ℝ) * φ) =
        Real.cos ((k : ℝ) * φ) * Real.cos φ - Real.sin ((k : ℝ) * φ) * Real.sin φ := by
      rw [Nat.cast_add, Nat.cast_one, show ((k : ℝ) + 1) * φ =
        (k : ℝ) * φ + φ by ring, Real.cos_add]
    have hcos_sub : Real.cos (((k - 1 : ℕ) : ℝ) * φ) =
        Real.cos ((k : ℝ) * φ) * Real.cos φ + Real.sin ((k : ℝ) * φ) * Real.sin φ := by
      rw [Nat.cast_sub hk, Nat.cast_one, show ((k : ℝ) - 1) * φ =
        (k : ℝ) * φ - φ by ring, Real.cos_sub]
    rw [huv, hcos_add, hcos_sub]; dsimp [v']; ring
  have hint_m : ∀ m : ℕ,
    IntervalIntegrable (fun φ : ℝ ↦ u φ * Real.cos ((m : ℝ) * φ)) volume 0 Real.pi :=
    fun m ↦ Continuous.intervalIntegrable (hu_cont'.mul (by fun_prop)) 0 Real.pi
  rw [intervalIntegral.integral_congr (fun φ _ ↦ htrig φ),
    intervalIntegral.integral_sub ((hint_m k).const_mul (6 * (k : ℝ)))
      ((((hint_m (k + 1)).const_mul (2 * (k : ℝ) + 1)).add
        ((hint_m (k - 1)).const_mul (2 * (k : ℝ) - 1))).const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((hint_m (k + 1)).const_mul (2 * (k : ℝ) + 1))
      ((hint_m (k - 1)).const_mul (2 * (k : ℝ) - 1)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_zero
  have hscale := congr_arg (fun x : ℝ ↦ (2 / Real.pi) * x) hint_zero
  rw [mul_zero] at hscale
  simp only [remarkTheta, chebCoeff_def] at hscale ⊢; linarith [hscale]

private lemma remarkTheta_succ_le (k : ℕ) :
    remarkTheta (k + 1) ≤ (1 / 5 : ℝ) * remarkTheta k := by
  by_contra hlt; push Not at hlt
  have hpos1 : 0 < remarkTheta (k + 1) := by linarith [remarkTheta_nonneg k]
  have hstep : ∀ n : ℕ, 1 ≤ n → 0 < remarkTheta n → remarkTheta (n - 1) < 5 * remarkTheta n →
      remarkTheta n < remarkTheta (n + 1) := fun n hn hpn hprev ↦ by
    have hrec := remarkTheta_rec hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    have h1 : (2 * (n : ℝ) + 1) * remarkTheta n < (2 * (n : ℝ) + 1) * remarkTheta (n + 1) := by
      nlinarith
    exact (mul_lt_mul_iff_right₀ (by linarith : 0 < 2 * (n : ℝ) + 1)).mp h1
  have hinc : ∀ m : ℕ, 0 < remarkTheta (k + 1 + m) ∧
    remarkTheta (k + m) < 5 * remarkTheta (k + 1 + m) := by
    intro m; induction m with
    | zero => simp only [add_zero]; exact ⟨hpos1, by linarith⟩
    | succ m ih =>
      have hlt_next := hstep (k + 1 + m) (by omega) ih.1 (by simpa using ih.2)
      have hpos_next := ih.1.trans hlt_next
      rw [show k + (m + 1) = k + 1 + m by omega,
        show k + 1 + (m + 1) = k + 1 + m + 1 by omega]
      exact ⟨hpos_next, by linarith⟩
  have hge : ∀ m : ℕ, remarkTheta (k + 1) ≤ remarkTheta (k + 1 + m) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => exact ih.trans (hstep (k + 1 +
      m) (by omega) (hinc m).1 (by simpa using (hinc m).2)).le
  have hlim : Tendsto (fun m : ℕ ↦ remarkTheta (k + 1 + m)) atTop (𝓝 0) :=
    ((tendsto_add_atTop_iff_nat (k +
      1)).mpr tendsto_remarkTheta_zero).congr fun m ↦ by rw [add_comm]
  linarith [ge_of_tendsto hlim (Filter.Eventually.of_forall hge)]

private lemma remarkTheta_add_le (k d : ℕ) :
    remarkTheta (k + d) ≤ (1 / 5 : ℝ) ^ d * remarkTheta k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, pow_succ']
    exact (remarkTheta_succ_le (k + d)).trans
      ((mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring))

/-! ### Step 5: Quadrature Remainder Bound $|\eta_N - \theta_N| \le \theta_N / 10$ -/

private lemma sum_cos_chebNode_zero_r {N : ℕ} {m : ℤ} (hm : ¬ (2 * ((N + 1 : ℕ) : ℤ)) ∣ m) :
    ∑ j : Fin (N + 1), Real.cos ((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) = 0 := by
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  set α : ℝ := Real.pi * (m : ℝ) / ((N + 1 : ℕ) : ℝ)
  set w : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hw_ne : w ≠ 1 := by
    intro hw1; rw [Complex.exp_eq_one_iff] at hw1; obtain ⟨q, hq⟩ := hw1
    have hq' : ((m : ℂ) * (Real.pi : ℂ)) * Complex.I =
        ((2 * ((N + 1 : ℕ) : ℤ) * q : ℤ) : ℂ) * (Real.pi : ℂ) * Complex.I := by
      have hmul := congr_arg (fun z : ℂ ↦ z * ((N : ℂ) + 1)) hq
      dsimp [α] at hmul; push_cast at hmul ⊢
      calc ((m : ℂ) * (Real.pi : ℂ)) * Complex.I
          = ((Real.pi : ℂ) * (m : ℂ) / ((N : ℂ) + 1) * Complex.I) * ((N : ℂ) + 1) := by
              field_simp [(by exact_mod_cast hN1 : (N : ℂ) + 1 ≠ 0)]
        _ = ((q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) * ((N : ℂ) + 1) := hmul
        _ = 2 * ((N : ℂ) + 1) * (q : ℂ) * (Real.pi : ℂ) * Complex.I := by ring
    have hc : (m : ℂ) = ((2 * ((N + 1 : ℕ) : ℤ) * q : ℤ) : ℂ) :=
      mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (mul_right_cancel₀ Complex.I_ne_zero hq')
    exact hm ⟨q, Int.cast_injective hc⟩
  set u : ℂ := Complex.exp (((α / 2 : ℝ) : ℂ) * Complex.I)
  have hu_sq : u ^ 2 = w := by dsimp [u, w]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hterm : ∀ j : Fin (N + 1),
      Real.cos ((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) = (u * w ^ j.1).re :=
    fun j ↦ by
      dsimp [u, w]; rw [← Complex.exp_nat_mul, ← Complex.exp_add,
        show (((α / 2 : ℝ) : ℂ) * Complex.I + (j.1 : ℂ) * ((α : ℂ) * Complex.I)) =
          (((m : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) : ℝ) : ℂ) * Complex.I by
          dsimp [α]; push_cast; field_simp [hN1]; ring, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm]
  rw [← Complex.re_sum, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range, geom_sum_eq hw_ne (N + 1),
    show w ^ (N + 1) = (-1 : ℂ) ^ m by
      dsimp [w]; rw [← Complex.exp_nat_mul,
        show ((N + 1 : ℕ) : ℂ) * ((α : ℂ) * Complex.I) = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by
          dsimp [α]; push_cast; field_simp [hN1], Complex.exp_int_mul, Complex.exp_pi_mul_I]]
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [show (-1 : ℂ) ^ (k + k) = 1 by rw [← two_mul, zpow_mul]; norm_num]
  · rw [show (-1 : ℂ) ^ (2 * k + 1) = -1 by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num, ← hu_sq]
    have hsub_ne : u ^ 2 - 1 ≠ 0 := by rw [hu_sq]; exact sub_ne_zero.mpr hw_ne
    have hsin_eq : u - u⁻¹ = (2 * (Real.sin (α / 2) : ℂ)) * Complex.I := by
      dsimp [u]; rw [← Complex.exp_neg, Complex.ofReal_sin]; push_cast
      rw [show -((α : ℂ) / 2 * Complex.I) = -((α : ℂ) / 2) * Complex.I by ring]
      linear_combination -(Complex.I * Complex.two_sin ((α : ℂ) / 2)) +
        (Complex.exp ((α : ℂ) / 2 * Complex.I) - Complex.exp (-((α : ℂ) / 2) * Complex.I)) *
          Complex.I_sq
    have hsin_ne : (Real.sin (α / 2) : ℂ) ≠ 0 := fun hs ↦ hsub_ne (by
      have h1 := congr_arg (· * u) (by rw [hsin_eq, hs]; simp : u - u⁻¹ = 0)
      rwa [sub_mul, zero_mul, inv_mul_cancel₀ (Complex.exp_ne_zero _), ← sq] at h1)
    have hquot : u * ((-1 - 1) / (u ^ 2 - 1)) = Complex.I / (Real.sin (α / 2) : ℂ) := by
      rw [mul_div, div_eq_div_iff hsub_ne hsin_ne]
      have hid : (u - u⁻¹) * u = u ^ 2 - 1 := by
        rw [sub_mul, inv_mul_cancel₀ (Complex.exp_ne_zero _), sq]
      calc u * (-1 - 1) * (Real.sin (α / 2) : ℂ)
          = Complex.I * ((2 * (Real.sin (α / 2) : ℂ) * Complex.I) * u) := by
              linear_combination -2 * u * (Real.sin (α / 2) : ℂ) * Complex.I_sq
        _ = Complex.I * (u ^ 2 - 1) := by rw [← hsin_eq, hid]
    rw [hquot]
    simp only [Complex.div_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, one_mul, zero_add, zero_div]

private lemma chebNode_sum_poly_last {N : ℕ} (hN : 1 ≤ N) (c : ℕ → ℝ) :
    (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
        (∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (1 / 2 : ℝ) else 1) * c r *
            shiftedChebyshevT r ((1 + chebNode N j) / 4)) *
          Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) = c N := by
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have horth : ∀ r ∈ Finset.range (N + 1),
      (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
          shiftedChebyshevT r ((1 + chebNode N j) / 4) *
            Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
        if r = N then 1 else 0 := fun r hr ↦ by
    have hrN : r ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hterm : ∀ j : Fin (N + 1), shiftedChebyshevT r ((1 + chebNode N j) / 4) *
          Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
        (1 / 2 : ℝ) * (Real.cos ((((r : ℤ) + (N : ℤ) : ℤ) : ℝ) *
              (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) +
            Real.cos ((((r : ℤ) - (N : ℤ) : ℤ) : ℝ) *
              (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)))) := fun j ↦ by
      set α := Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)
      rw [chebNode_def, shiftedChebyshevT_cos,
        show (r : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) = (r : ℝ) * α by rfl,
        show Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ) = (N : ℝ) * α by dsimp [α]; ring,
        show (((r : ℤ) + (N : ℤ) : ℤ) : ℝ) * α = (r : ℝ) * α + (N : ℝ) * α by push_cast; ring,
        show (((r : ℤ) - (N : ℤ) : ℤ) : ℝ) * α = (r : ℝ) * α - (N : ℝ) * α by push_cast; ring,
        Real.cos_add, Real.cos_sub]; ring
    simp_rw [hterm]; rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hnot_dvd : ∀ {x d : ℤ}, 0 < x → x < d → ¬ d ∣ x := by
      rintro x d hx hxd ⟨q, rfl⟩
      have : 0 < d := by nlinarith
      have : 1 ≤ q := by nlinarith
      nlinarith
    rw [sum_cos_chebNode_zero_r (hnot_dvd (by omega) (by push_cast; omega)), zero_add]
    by_cases hrN_eq : r = N
    · subst hrN_eq
      simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ↓reduceIte]
      push_cast; field_simp [hN1_pos.ne']
    · have hndvd_sub : ¬ (2 * ((N + 1 : ℕ) : ℤ)) ∣ ((r : ℤ) - (N : ℤ)) := by
        rw [← dvd_neg]; exact hnot_dvd (by omega) (by push_cast; omega)
      rw [sum_cos_chebNode_zero_r hndvd_sub]; simp [hrN_eq]
  have hswap : (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
        (∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (1 / 2 : ℝ) else 1) * c r *
            shiftedChebyshevT r ((1 + chebNode N j) / 4)) *
          Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
      ∑ r ∈ Finset.range (N + 1), (if r = 0 then (1 / 2 : ℝ) else 1) * c r *
        ((2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
          shiftedChebyshevT r ((1 + chebNode N j) / 4) *
            Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, Finset.sum_eq_single N
      (fun r hr hrN ↦ by rw [horth r hr, ite_eq_right hrN, mul_zero])
      (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h),
    horth N (Finset.mem_range.mpr (Nat.lt_succ_self N)), ite_eq_left rfl,
    ite_eq_right (by omega : N ≠ 0), one_mul, mul_one]

private lemma hasSum_split_nat_r {f : ℕ → ℝ} {s : ℝ} (hf : HasSum f s) (K : ℕ) :
    s = (∑ i ∈ Finset.range K, f i) + ∑' m : ℕ, f (m + K) :=
  eq_add_of_sub_eq' ((hasSum_nat_add_iff K).mpr (by rwa [sub_add_cancel (a := s)])).tsum_eq.symm

private noncomputable def remarkTail (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  ∑' m : ℕ, remarkTheta (m + (N + 2)) * shiftedChebyshevT (m + (N + 2)) ((1 + chebNode N j) / 4)

private lemma remarkTail_abs_le {N : ℕ} (j : Fin (N + 1)) :
    |remarkTail N j| ≤ (1 / 20 : ℝ) * remarkTheta N := by
  have hgeom : Summable (fun m : ℕ ↦ (1 / 25 : ℝ) * remarkTheta N * (1 / 5 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hterm_le : ∀ m : ℕ,
      ‖remarkTheta (m + (N + 2)) * shiftedChebyshevT (m + (N + 2)) ((1 + chebNode N j) / 4)‖ ≤
        (1 / 25 : ℝ) * remarkTheta N * (1 / 5 : ℝ) ^ m := fun m ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (remarkTheta_nonneg _),
      chebNode_def, shiftedChebyshevT_cos]
    have hth_le : remarkTheta (m + (N + 2)) ≤ (1 / 25 : ℝ) * remarkTheta N * (1 / 5 : ℝ) ^ m := by
      rw [show m + (N + 2) = N + (m + 2) by omega]
      exact (remarkTheta_add_le N (m + 2)).trans_eq (by ring)
    exact (mul_le_mul hth_le (Real.abs_cos_le_one _) (abs_nonneg _)
      (by have := remarkTheta_nonneg N; positivity)).trans_eq (mul_one _)
  have hsum_norm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hgeom
  have htsum_eq : (∑' m : ℕ, (1 / 25 : ℝ) * remarkTheta N * (1 / 5 : ℝ) ^ m) =
      (1 / 20 : ℝ) * remarkTheta N := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_le_tsum hterm_le hgeom).trans (le_of_eq htsum_eq))

private lemma remarkEta_last_sub_remarkTheta_abs {N : ℕ} (hN : 1 ≤ N) :
    |remarkEta N ⟨N, Nat.lt_succ_self N⟩ - remarkTheta N| ≤ (1 / 10 : ℝ) * remarkTheta N := by
  have hN1_ne : (N : ℝ) + 1 ≠ 0 := by positivity
  have hsplit_h : ∀ j : Fin (N + 1),
      remarkH ((1 + chebNode N j) / 4) =
        (∑ r ∈ Finset.range (N + 1),
          (if r = 0 then (1 / 2 : ℝ) else 1) * remarkTheta r *
            shiftedChebyshevT r ((1 + chebNode N j) / 4)) + remarkTail N j := fun j ↦ by
    have hn := Set.mem_Ioo.mp (chebNode_mem_Ioo N j)
    have hsp := hasSum_split_nat_r
      (hasSum_remarkTheta (z := (1 + chebNode N j) / 4)
        ⟨by linarith [hn.1], by linarith [hn.2]⟩) (N + 2)
    have hsucc : shiftedChebyshevT (N + 1) ((1 + chebNode N j) / 4) = 0 := by
      rw [chebNode_def, shiftedChebyshevT_cos,
        show ((N + 1 : ℕ) : ℝ) * (Real.pi * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) =
          (j : ℕ) * Real.pi + Real.pi / 2 by push_cast; field_simp [hN1_ne],
        Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero]
    rw [hsp, show (∑' m : ℕ, (if m + (N + 2) = 0 then (1 / 2 : ℝ) else 1) *
      remarkTheta (m + (N + 2)) * shiftedChebyshevT (m + (N + 2)) ((1 + chebNode N j) / 4)) =
      remarkTail N j by simp [remarkTail], Finset.sum_range_succ, hsucc, mul_zero, add_zero]
  have hdiff_eq : remarkEta N ⟨N, Nat.lt_succ_self N⟩ - remarkTheta N =
      (2 / (N + 1 : ℝ)) * ∑ j : Fin (N + 1),
        remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) := by
    rw [remarkEta, chebAlgoStep2_def]
    have hsum_split : (∑ j : Fin (N + 1),
        (1 - (1 + chebNode N j) / 4) ^ ((1 / 2 : ℝ) - 1) * 1 *
          Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) =
        (∑ j : Fin (N + 1),
          (∑ r ∈ Finset.range (N + 1),
            (if r = 0 then (1 / 2 : ℝ) else 1) * remarkTheta r *
              shiftedChebyshevT r ((1 + chebNode N j) / 4)) *
            Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))) +
        ∑ j : Fin (N + 1),
          remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_one, show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
      change remarkH ((1 + chebNode N j) / 4) * _ = _
      rw [hsplit_h j, add_mul]
    rw [hsum_split, mul_add, chebNode_sum_poly_last hN remarkTheta, add_sub_cancel_left]
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (N + 1 : ℝ))]
  have hsum_le : |∑ j : Fin (N + 1),
      remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))| ≤
      ((N + 1 : ℕ) : ℝ) * ((1 / 20 : ℝ) * remarkTheta N) := by
    calc |∑ j : Fin (N + 1),
          remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))|
        ≤ ∑ j : Fin (N + 1),
            |remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin (N + 1), (1 / 20 : ℝ) * remarkTheta N := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact (mul_le_mul (remarkTail_abs_le j) (Real.abs_cos_le_one _) (abs_nonneg _)
            (by have := remarkTheta_nonneg N; positivity)).trans_eq (mul_one _)
      _ ≤ ((N + 1 : ℕ) : ℝ) * ((1 / 20 : ℝ) * remarkTheta N) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          exact le_rfl
  calc (2 / (N + 1 : ℝ)) * |∑ j : Fin (N + 1),
        remarkTail N j * Real.cos (Real.pi * (N : ℝ) * ((j : ℝ) + 1 / 2) / (N + 1 : ℝ))|
      ≤ (2 / (N + 1 : ℝ)) * (((N + 1 : ℕ) : ℝ) * ((1 / 20 : ℝ) * remarkTheta N)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (1 / 10 : ℝ) * remarkTheta N := by push_cast; field_simp [hN1_ne]; ring

/-! ### Step 6: Main Counterexample Theorem -/

/-- Counterexample refuting the printed upper endpoint $3 + 8\sqrt{8}$ in the Remark following
Theorem 2 (`beta_distribution_in_simplex.tex:850`, `arXiv:2305.00846v1`): for $n = 1$,
$a = (1)$, $b = (1/2)$, and $\rho = 9 \in (3 + \sqrt{8}, 3 + 8\sqrt{8})$, there is no
constant $C > 0$ such that
$\max_{0 \le k \le N} |\hat{\xi}_k^{(1)} - \xi_k^{(1)}| \le C \cdot \rho^{-N}$ for all
$N \ge 1$. -/
theorem thm_Chebyshev_remark_printed_counterexample :
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1 / 2
    let ρ : ℝ := 9
    (0 < ρ ∧ ρ < 3 + 8 * Real.sqrt 8) ∧
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ k : Fin (N + 1),
        |chebAlgoApprox a b N k - chebBetaCoeff a b k.1| ≤ C * ρ ^ (-(N : ℤ)) := by
  intro a b ρ
  change (0 < (9 : ℝ) ∧ (9 : ℝ) < 3 + 8 * Real.sqrt 8) ∧
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N → ∀ k : Fin (N + 1),
      |chebAlgoApprox remarkA remarkB N k - chebBetaCoeff remarkA remarkB k.1| ≤
        C * (9 : ℝ) ^ (-(N : ℤ))
  refine ⟨⟨by norm_num, by linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (2 : ℝ) ^ 2 < 8)]⟩, ?_⟩
  rintro ⟨C, hC_pos, hC⟩
  have hlow : ∀ N : ℕ, 1 ≤ N →
      (1 / (40 * ((N : ℝ) + 1) ^ 2)) * (1 / 8 : ℝ) ^ N ≤ C * (9 : ℝ) ^ (-(N : ℤ)) := by
    intro N hN
    let kN : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
    have hdiff := remark_diff_formula hN
    have heta := (abs_le.mp (remarkEta_last_sub_remarkTheta_abs hN)).1
    have hnuN := remarkNu_ge_half_remarkTheta hN
    have hnuN1 := remarkNu_nonneg (N + 1)
    have hth_low := remarkTheta_lower_bound N
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hmul_low : (1 / (40 * ((N : ℝ) + 1))) * (1 / 8 : ℝ) ^ N ≤
        ((N : ℝ) + 1) * (chebAlgoApprox remarkA remarkB N kN -
          chebBetaCoeff remarkA remarkB N) := by
      calc (1 / (40 * ((N : ℝ) + 1))) * (1 / 8 : ℝ) ^ N
          = (1 / 40 : ℝ) * ((1 / ((N : ℝ) + 1)) * (1 / 8 : ℝ) ^ N) := by field_simp [hN1_pos.ne']
        _ ≤ (1 / 40 : ℝ) * remarkTheta N := by gcongr
        _ ≤ -((1 / 10 : ℝ) * remarkTheta N) + ((1 / 2 : ℝ) * remarkTheta N + 0) / 4 := by
            ring_nf; rfl
        _ ≤ (remarkEta N kN - remarkTheta N) + (remarkNu N + remarkNu (N + 1)) / 4 := by gcongr
        _ = ((N : ℝ) + 1) *
              (chebAlgoApprox remarkA remarkB N kN - chebBetaCoeff remarkA remarkB N) := hdiff.symm
    have hsub_low : (1 / (40 * ((N : ℝ) + 1) ^ 2)) * (1 / 8 : ℝ) ^ N ≤
        chebAlgoApprox remarkA remarkB N kN - chebBetaCoeff remarkA remarkB N := by
      refine le_of_mul_le_mul_left ?_ hN1_pos
      calc ((N : ℝ) + 1) * ((1 / (40 * ((N : ℝ) + 1) ^ 2)) * (1 / 8 : ℝ) ^ N)
          = (1 / (40 * ((N : ℝ) + 1))) * (1 / 8 : ℝ) ^ N := by field_simp [hN1_pos.ne']
        _ ≤ ((N : ℝ) + 1) *
              (chebAlgoApprox remarkA remarkB N kN - chebBetaCoeff remarkA remarkB N) := hmul_low
    exact hsub_low.trans ((le_abs_self _).trans (hC N hN kN))
  have hlim : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ N) atTop (𝓝 0) := by
    have h2 := tendsto_pow_const_mul_const_pow_of_lt_one (r := (8 / 9 : ℝ)) 2
      (by norm_num) (by norm_num)
    have h1 := tendsto_pow_const_mul_const_pow_of_lt_one (r := (8 / 9 : ℝ)) 1
      (by norm_num) (by norm_num)
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (8 / 9 : ℝ)) (by norm_num) (by norm_num)
    have hsum := (h2.add (h1.const_mul 2)).add h0
    rw [add_zero, mul_zero, add_zero] at hsum
    exact hsum.congr fun N ↦ by ring
  have hge : ∀ᶠ N : ℕ in atTop, (40 * C)⁻¹ ≤ ((N : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ N := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN_ineq := hlow N hN
    rw [zpow_neg, zpow_natCast] at hN_ineq
    rw [inv_le_iff_one_le_mul₀' (by positivity : 0 < 40 * C)]
    calc (1 : ℝ)
        = ((1 / (40 * ((N : ℝ) + 1) ^ 2)) * (1 / 8 : ℝ) ^ N) *
            (40 * ((N : ℝ) + 1) ^ 2 * (8 : ℝ) ^ N) := by
            rw [show ((1 / (40 * ((N : ℝ) + 1) ^ 2)) * (1 / 8 : ℝ) ^ N) *
                (40 * ((N : ℝ) + 1) ^ 2 * (8 : ℝ) ^ N) =
                ((40 * ((N : ℝ) + 1) ^ 2)⁻¹ * (40 * ((N : ℝ) + 1) ^ 2)) *
                  ((1 / 8 : ℝ) * 8) ^ N by rw [mul_pow]; ring,
              inv_mul_cancel₀ (by positivity), one_div_mul_cancel (by norm_num), one_pow, mul_one]
      _ ≤ (C * ((9 : ℝ) ^ N)⁻¹) * (40 * ((N : ℝ) + 1) ^ 2 * (8 : ℝ) ^ N) :=
            mul_le_mul_of_nonneg_right hN_ineq (by positivity)
      _ = (40 * C) * (((N : ℝ) + 1) ^ 2 * (8 / 9 : ℝ) ^ N) := by
            rw [div_pow, div_eq_mul_inv]; ring
  have hle0 : (40 * C)⁻¹ ≤ 0 := ge_of_tendsto hlim hge
  have hpos_inv : 0 < (40 * C)⁻¹ := by positivity
  linarith

end Papers.arxiv_2305_00846
