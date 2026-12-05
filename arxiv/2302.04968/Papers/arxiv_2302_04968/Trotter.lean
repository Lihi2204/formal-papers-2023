module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Binkowski, Gereon Koßmann, Timo
   Ziegler, René Schwonnek, "Elementary Proof of QAOA Convergence", arXiv:2302.04968,
   https://arxiv.org/abs/2302.04968, DOI: https://doi.org/10.1088/1367-2630/ad59bb. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04968.Defs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2302_04968.Adiabatic

/-!
# Unitary Product Approximation, Time Discretization, and Lie–Trotter Product Formula

This module proves the operator-approximation ingredients used in Section IV of
`arXiv:2302.04968` to pass from the continuous-time QAA evolution `U_T(1)` to finite-depth
QAOA circuits:

* `Papers.arxiv_2302_04968.unitary_prod_approx`: **Lemma 11**
  (`\label{lemma:ProductApproximation}`, `main.tex:490-514`), proving
  `‖∏_j V_j - ∏_j W_j‖ < (1 + ε)^m - 1` for unitary families with `‖V_j - W_j‖ < ε`.
* `Papers.arxiv_2302_04968.tendsto_timeDiscretization`: operator-norm convergence of the
  time-ordered Riemann-step exponential product to `quasiAdiabaticEvolution H T 1`
  (`main.tex:540-543`).
* `Papers.arxiv_2302_04968.tendsto_multivariate_lie_product`: the multivariate Lie–Trotter
  product formula `((∏_j exp((1/n) A_j))^n) → exp(∑_j A_j)` (`main.tex:551-565`, Bhatia
  Problem IX.8.5).
-/

public section

noncomputable section

open scoped InnerProductSpace
open Set Filter Topology

namespace Papers.arxiv_2302_04968

/-! ### Lemma 11: Product approximation for unitary operators -/

section ProductApproximation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Lemma 11 (Product Approximation)** (`\label{lemma:ProductApproximation}`, `main.tex:490-514`):
for `ε > 0`, `m > 0`, and unitary operator families `{V_j}`, `{W_j}` with `‖V_j - W_j‖ < ε`,
`‖∏_j V_j - ∏_j W_j‖ < (1 + ε)^m - 1`. -/
theorem unitary_prod_approx {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m)
    {V W : Fin m → E →L[ℂ] E}
    (hV : ∀ j, V j ∈ unitary (E →L[ℂ] E))
    (hW : ∀ j, W j ∈ unitary (E →L[ℂ] E))
    (hclose : ∀ j, ‖V j - W j‖ < ε) :
    ‖(List.ofFn V).prod - (List.ofFn W).prod‖ < (1 + ε) ^ m - 1 := by
  induction m with
  | zero => exact (Nat.lt_irrefl 0 hm).elim
  | succ m ih =>
    rcases m with _ | m'
    · simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
      simpa using hclose 0
    · have hm'_pos : 0 < m' + 1 := Nat.succ_pos m'
      let V' : Fin (m' + 1) → E →L[ℂ] E := fun j ↦ V j.succ
      let W' : Fin (m' + 1) → E →L[ℂ] E := fun j ↦ W j.succ
      have hih : ‖(List.ofFn V').prod - (List.ofFn W').prod‖ < (1 + ε) ^ (m' + 1) - 1 :=
        ih hm'_pos (fun j ↦ hV j.succ) (fun j ↦ hW j.succ) (fun j ↦ hclose j.succ)
      have hprod_unit : ∀ (k : ℕ) (U : Fin k → E →L[ℂ] E),
          (∀ j, U j ∈ unitary (E →L[ℂ] E)) → (List.ofFn U).prod ∈ unitary (E →L[ℂ] E) := by
        intro k
        induction k with
        | zero => intro _ _; simp
        | succ k ihk =>
          intro U hU
          rw [List.ofFn_succ, List.prod_cons]
          exact Submonoid.mul_mem _ (hU 0) (ihk (fun j ↦ U j.succ) (fun j ↦ hU j.succ))
      have hV0_le : ‖V 0‖ ≤ 1 := norm_le_one_of_mem_unitary (hV 0)
      have hW'_le : ‖(List.ofFn W').prod‖ ≤ 1 :=
        norm_le_one_of_mem_unitary (hprod_unit (m' + 1) W' (fun j ↦ hW j.succ))
      have hsplit : (List.ofFn V).prod - (List.ofFn W).prod =
          V 0 * ((List.ofFn V').prod - (List.ofFn W').prod) +
            (V 0 - W 0) * (List.ofFn W').prod := by
        rw [List.ofFn_succ (f := V), List.ofFn_succ (f := W), List.prod_cons, List.prod_cons]
        change V 0 * (List.ofFn V').prod - W 0 * (List.ofFn W').prod =
          V 0 * ((List.ofFn V').prod - (List.ofFn W').prod) +
            (V 0 - W 0) * (List.ofFn W').prod
        simp only [mul_sub, sub_mul]
        abel
      have hpow_ge : 1 ≤ (1 + ε) ^ (m' + 1) := one_le_pow₀ (by linarith)
      calc ‖(List.ofFn V).prod - (List.ofFn W).prod‖
          ≤ ‖V 0 * ((List.ofFn V').prod - (List.ofFn W').prod)‖ +
              ‖(V 0 - W 0) * (List.ofFn W').prod‖ := by rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖V 0‖ * ‖(List.ofFn V').prod - (List.ofFn W').prod‖ +
              ‖V 0 - W 0‖ * ‖(List.ofFn W').prod‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ 1 * ‖(List.ofFn V').prod - (List.ofFn W').prod‖ + ‖V 0 - W 0‖ * 1 :=
            add_le_add (mul_le_mul_of_nonneg_right hV0_le (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hW'_le (norm_nonneg _))
        _ = ‖(List.ofFn V').prod - (List.ofFn W').prod‖ + ‖V 0 - W 0‖ := by ring
        _ < ((1 + ε) ^ (m' + 1) - 1) + ε := add_lt_add hih (hclose 0)
        _ ≤ ((1 + ε) ^ (m' + 1) - 1) + ε * (1 + ε) ^ (m' + 1) := by nlinarith
        _ = (1 + ε) ^ (m' + 2) - 1 := by rw [pow_succ]; ring

/-- Linear telescoping norm estimate for products of unitary operators:
`‖∏_j V_j - ∏_j W_j‖ ≤ ∑_j ‖V_j - W_j‖`. -/
private theorem norm_unitary_prod_sub_le {m : ℕ} {V W : Fin m → E →L[ℂ] E}
    (hV : ∀ j, V j ∈ unitary (E →L[ℂ] E))
    (hW : ∀ j, W j ∈ unitary (E →L[ℂ] E)) :
    ‖(List.ofFn V).prod - (List.ofFn W).prod‖ ≤ ∑ j : Fin m, ‖V j - W j‖ := by
  have hprod_unit : ∀ (k : ℕ) (U : Fin k → E →L[ℂ] E),
      (∀ j, U j ∈ unitary (E →L[ℂ] E)) → (List.ofFn U).prod ∈ unitary (E →L[ℂ] E) := by
    intro k
    induction k with
    | zero => intro _ _; simp
    | succ k ihk =>
      intro U hU
      rw [List.ofFn_succ, List.prod_cons]
      exact Submonoid.mul_mem _ (hU 0) (ihk (fun j ↦ U j.succ) (fun j ↦ hU j.succ))
  induction m with
  | zero => simp
  | succ m ih =>
    let V' : Fin m → E →L[ℂ] E := fun j ↦ V j.succ
    let W' : Fin m → E →L[ℂ] E := fun j ↦ W j.succ
    have hsplit : (List.ofFn V).prod - (List.ofFn W).prod =
        V 0 * ((List.ofFn V').prod - (List.ofFn W').prod) +
          (V 0 - W 0) * (List.ofFn W').prod := by
      rw [List.ofFn_succ (f := V), List.ofFn_succ (f := W), List.prod_cons, List.prod_cons]
      change V 0 * (List.ofFn V').prod - W 0 * (List.ofFn W').prod =
        V 0 * ((List.ofFn V').prod - (List.ofFn W').prod) +
          (V 0 - W 0) * (List.ofFn W').prod
      simp only [mul_sub, sub_mul]
      abel
    have hV0_le : ‖V 0‖ ≤ 1 := norm_le_one_of_mem_unitary (hV 0)
    have hW'_le : ‖(List.ofFn W').prod‖ ≤ 1 :=
      norm_le_one_of_mem_unitary (hprod_unit m W' (fun j ↦ hW j.succ))
    have htri : ‖(List.ofFn V).prod - (List.ofFn W).prod‖ ≤
        ‖V 0 * ((List.ofFn V').prod - (List.ofFn W').prod)‖ +
          ‖(V 0 - W 0) * (List.ofFn W').prod‖ := by
      rw [hsplit]; exact norm_add_le _ _
    calc ‖(List.ofFn V).prod - (List.ofFn W).prod‖
        ≤ ‖V 0‖ * ‖(List.ofFn V').prod - (List.ofFn W').prod‖ +
            ‖V 0 - W 0‖ * ‖(List.ofFn W').prod‖ :=
          htri.trans (add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
            (ContinuousLinearMap.opNorm_comp_le _ _))
      _ ≤ 1 * (∑ j : Fin m, ‖V j.succ - W j.succ‖) + ‖V 0 - W 0‖ * 1 :=
          add_le_add (mul_le_mul hV0_le (ih (fun j ↦ hV j.succ) (fun j ↦ hW j.succ))
              (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hW'_le (norm_nonneg _))
      _ = ∑ j : Fin (m + 1), ‖V j - W j‖ := by
          rw [Fin.sum_univ_succ]; ring

end ProductApproximation

/-! ### Time discretization and Multivariate Lie–Trotter product formula -/

section DiscretizationAndLieTrotter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Time discretization of quasi-adiabatic evolution** (`main.tex:540-543`):
for a continuous self-adjoint Hamiltonian family `H` on `[0, 1]` and `T > 0`, the time-ordered
product `∏_{k=0}^{m-1} exp(-i (T/m) H((m - k) / m))` converges in operator norm to
`quasiAdiabaticEvolution H T 1` as `m → ∞`. -/
theorem tendsto_timeDiscretization {H : ℝ → E →L[ℂ] E}
    (hH_cont : ContinuousOn H (Icc 0 1))
    (hH_sa : ∀ t ∈ Icc (0 : ℝ) 1, IsSelfAdjoint (H t))
    {T : ℝ} (hT : 0 < T) :
    Tendsto (fun m : ℕ ↦
      (List.ofFn fun k : Fin m ↦
        NormedSpace.exp ((-Complex.I * ((T / (m : ℝ) : ℝ) : ℂ)) •
          H (((m - k.1 : ℕ) : ℝ) / (m : ℝ)))).prod)
      atTop (𝓝 (quasiAdiabaticEvolution H T 1)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn H (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hH_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * T)) (by positivity)
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max m₀ 1, fun m hm ↦ ?_⟩
  have hm_pos : 0 < m := lt_of_lt_of_le Nat.one_pos (le_of_max_le_right hm)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hstep_lt : 1 / (m : ℝ) < δ := by
    have hm_gt : 1 / δ < (m : ℝ) := lt_of_lt_of_le hm₀ (Nat.cast_le.mpr (le_of_max_le_left hm))
    exact (div_lt_iff₀ hm_real).mpr ((div_lt_iff₀ hδ_pos).mp hm_gt |>.trans_eq (mul_comm _ _))
  let UT : ℝ → E →L[ℂ] E := fun s ↦ quasiAdiabaticEvolution H T s
  have hUT_cont : Continuous UT := continuous_quasiAdiabaticEvolution hH_cont T
  have hUT_unit : ∀ s, UT s ∈ unitary (E →L[ℂ] E) := fun s ↦
    quasiAdiabaticEvolution_mem_unitary hH_cont hH_sa s
  let tpt : ℕ → ℝ := fun j ↦ (j : ℝ) / (m : ℝ)
  let V : Fin m → E →L[ℂ] E := fun k ↦ UT (tpt (m - k.1)) * star (UT (tpt (m - k.1 - 1)))
  let W : Fin m → E →L[ℂ] E := fun k ↦
    NormedSpace.exp ((-Complex.I * ((T / (m : ℝ) : ℝ) : ℂ)) • H (tpt (m - k.1)))
  have hV_prod : (List.ofFn V).prod = UT 1 := by
    have htele : ∀ r : ℕ, (hr : r ≤ m) →
        (List.ofFn fun k : Fin r ↦
          UT (tpt (r - k.1)) * star (UT (tpt (r - k.1 - 1)))).prod = UT (tpt r) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp [tpt, UT, quasiAdiabaticEvolution_zero]
      | succ r ihr =>
        intro hr
        rw [List.ofFn_succ, List.prod_cons]
        have htail : (List.ofFn fun k : Fin r ↦
            UT (tpt (r + 1 - k.succ.1)) * star (UT (tpt (r + 1 - k.succ.1 - 1)))).prod =
            UT (tpt r) := by
          convert ihr (Nat.le_of_succ_le hr) using 2
          ext k
          simp [Nat.succ_sub_succ]
        rw [htail, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, mul_assoc,
          (Unitary.mem_iff.mp (hUT_unit (tpt r))).1, mul_one]
    have h1 := htele m le_rfl
    simpa [V, tpt, div_self hm_real.ne'] using h1
  have hV_unit : ∀ k : Fin m, V k ∈ unitary (E →L[ℂ] E) := fun k ↦
    Submonoid.mul_mem _ (hUT_unit _) (Unitary.star_mem (hUT_unit _))
  have hW_unit : ∀ k : Fin m, W k ∈ unitary (E →L[ℂ] E) := fun k ↦ by
    have hb : tpt (m - k.1) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hm_real).mpr (Nat.cast_le.mpr (Nat.sub_le m k.1))⟩
    exact exp_neg_I_smul_mem_unitary (hH_sa _ hb) (T / (m : ℝ))
  have hstep : ∀ k : Fin m, ‖W k - V k‖ ≤ (T / (m : ℝ)) * (ε / (2 * T)) := by
    intro k
    let a : ℝ := tpt (m - k.1 - 1)
    let b : ℝ := tpt (m - k.1)
    have hba : b - a = 1 / (m : ℝ) := by
      have hsub : m - k.1 - 1 + 1 = m - k.1 := Nat.sub_add_cancel (Nat.sub_pos_of_lt k.2)
      simp only [a, b, tpt, ← sub_div]
      have hnat : ((m - k.1 : ℕ) : ℝ) - ((m - k.1 - 1 : ℕ) : ℝ) = 1 := by
        have := congrArg (Nat.cast (R := ℝ)) hsub
        push_cast at this
        linarith
      rw [hnat]
    have hab : a ≤ b := by linarith [show (0 : ℝ) < 1 / (m : ℝ) by positivity]
    have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_real).mpr
        (Nat.cast_le.mpr ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_real).mpr (Nat.cast_le.mpr (Nat.sub_le m k.1))⟩
    let F : ℝ → E →L[ℂ] E := fun s ↦ UT s * star (UT a)
    let G : ℝ → E →L[ℂ] E := fun s ↦
      NormedSpace.exp ((s - a) • ((-Complex.I * (T : ℂ)) • H b))
    let h : ℝ → E →L[ℂ] E := fun s ↦ star (G s) * F s
    have hG_unit : ∀ s : ℝ, G s ∈ unitary (E →L[ℂ] E) := fun s ↦ by
      have harg : (s - a) • ((-Complex.I * (T : ℂ)) • H b) =
          (-Complex.I * (((T * (s - a) : ℝ) : ℂ))) • H b := by
        rw [← Complex.coe_smul, smul_smul]; congr 1; push_cast; ring
      rw [show G s = NormedSpace.exp ((s - a) • ((-Complex.I * (T : ℂ)) • H b)) from rfl, harg]
      exact exp_neg_I_smul_mem_unitary (hH_sa b hb_mem) (T * (s - a))
    have hG_deriv : ∀ s : ℝ, HasDerivAt G (((-Complex.I * (T : ℂ)) • H b) * G s) s := fun s ↦ by
      have h1 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I * (T : ℂ)) • H b) (s - a)
      have h2 : HasDerivAt (fun r : ℝ ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
      simpa [G, Function.comp_def] using h1.scomp s h2
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s ↦ (hG_deriv s).continuousAt
    have hh_cont : ContinuousOn h (Icc a b) :=
      (hG_cont.star.mul (hUT_cont.mul continuous_const)).continuousOn
    have hh_deriv : ∀ s ∈ Ioo a b,
        HasDerivAt h ((Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s)) s := fun s hs ↦ by
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hs.1.le, hs.2.le.trans hb_mem.2⟩
      have hd1 : HasDerivAt (fun r ↦ star (G r))
          ((Complex.I * (T : ℂ)) • (star (G s) * H b)) s := by
        refine (hG_deriv s).star.congr_deriv ?_
        rw [star_mul, star_smul, Complex.star_def, map_mul, map_neg, Complex.conj_I,
          Complex.conj_ofReal, (hH_sa b hb_mem).star_eq]
        simp [neg_neg]
      have hd2 : HasDerivAt F (((-Complex.I * (T : ℂ)) • H s) * F s) s := by
        refine ((hasDerivAt_quasiAdiabaticEvolution hH_cont hT hs_icc).mul_const
          (star (UT a))).congr_deriv ?_
        simp [F, UT, mul_assoc]
      refine (hd1.mul hd2).congr_deriv ?_
      set uG : E →L[ℂ] E := G s
      set uF : E →L[ℂ] E := F s
      change (Complex.I * (T : ℂ)) • (star uG * H b) * uF +
          star uG * (((-Complex.I * (T : ℂ)) • H s) * uF) =
        (Complex.I * (T : ℂ)) • (star uG * (H b - H s) * uF)
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, mul_assoc, neg_mul, neg_smul,
        mul_neg, smul_sub]
      abel
    have hint : IntervalIntegrable
        (fun s ↦ (Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s))
        MeasureTheory.volume a b := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hab]
      have hcore : ContinuousOn (fun s ↦ star (G s) * (H b - H s) * F s) (Icc a b) :=
        ((hG_cont.star.continuousOn).mul
          (continuousOn_const.sub (hH_cont.mono (Icc_subset_Icc ha_mem.1 hb_mem.2)))).mul
          ((hUT_cont.mul continuous_const).continuousOn)
      exact hcore.const_smul (Complex.I * (T : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hh_cont hh_deriv hint
    have hha : h a = 1 := by
      simp only [h, G, F, sub_self, zero_smul, NormedSpace.exp_zero, star_one, one_mul,
        (Unitary.mem_iff.mp (hUT_unit a)).2]
    rw [hha] at hftc
    have hGb : G b = W k := by
      simp only [G, W, hba]
      congr 1
      rw [← Complex.coe_smul, smul_smul]
      congr 1
      push_cast; ring
    have hFb : F b = V k := rfl
    have hdiff : W k - V k = -(G b * (h b - 1)) := by
      have hGmul : G b * h b = V k := by
        calc G b * h b = (G b * star (G b)) * F b := by simp only [h, mul_assoc]
          _ = 1 * F b := by rw [(Unitary.mem_iff.mp (hG_unit b)).2]
          _ = V k := by rw [one_mul, hFb]
      rw [mul_sub, mul_one, hGmul, hGb]
      abel
    have hnorm_eq : ‖W k - V k‖ ≤ ‖h b - 1‖ := by
      rw [hdiff, norm_neg]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_mem_unitary (hG_unit b)))
    have h1 : ‖∫ s in a..b, (Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s)‖ ≤
        ∫ s in a..b, ‖(Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    have h2 : (∫ s in a..b, ‖(Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s)‖) ≤
        ∫ _ in a..b, T * (ε / (2 * T)) := by
      refine intervalIntegral.integral_mono_on hab hint.norm intervalIntegrable_const fun s hs ↦ ?_
      rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hT]
      have hsand : ‖star (G s) * (H b - H s) * F s‖ ≤ ‖H b - H s‖ := by
        have hFs : F s ∈ unitary (E →L[ℂ] E) :=
          Submonoid.mul_mem _ (hUT_unit s) (Unitary.star_mem (hUT_unit a))
        calc ‖star (G s) * (H b - H s) * F s‖
            ≤ ‖star (G s) * (H b - H s)‖ * ‖F s‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ (‖star (G s)‖ * ‖H b - H s‖) * 1 :=
              mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_le_one_of_mem_unitary hFs) (norm_nonneg _) (by positivity)
          _ ≤ 1 * ‖H b - H s‖ := by
              rw [mul_one]
              exact mul_le_mul_of_nonneg_right
                (norm_le_one_of_mem_unitary (Unitary.star_mem (hG_unit s))) (norm_nonneg _)
          _ = ‖H b - H s‖ := one_mul _
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hs.1, hs.2.trans hb_mem.2⟩
      have hdist_lt : dist b s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2)]
        linarith [hs.1, hba, hstep_lt]
      have hH_lt : ‖H b - H s‖ < ε / (2 * T) := by
        simpa [dist_eq_norm] using hδ b hb_mem s hs_icc hdist_lt
      exact mul_le_mul_of_nonneg_left (hsand.trans hH_lt.le) hT.le
    rw [intervalIntegral.integral_const, smul_eq_mul, hba] at h2
    calc ‖W k - V k‖ ≤ ‖h b - 1‖ := hnorm_eq
      _ = ‖∫ s in a..b, (Complex.I * (T : ℂ)) • (star (G s) * (H b - H s) * F s)‖ := by rw [← hftc]
      _ ≤ (1 / (m : ℝ)) * (T * (ε / (2 * T))) := h1.trans h2
      _ = (T / (m : ℝ)) * (ε / (2 * T)) := by ring
  rw [dist_eq_norm]
  change ‖(List.ofFn W).prod - UT 1‖ < ε
  rw [← hV_prod]
  calc ‖(List.ofFn W).prod - (List.ofFn V).prod‖
      ≤ ∑ k : Fin m, ‖W k - V k‖ := norm_unitary_prod_sub_le hW_unit hV_unit
    _ ≤ ∑ _k : Fin m, (T / (m : ℝ)) * (ε / (2 * T)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = (m : ℝ) * ((T / (m : ℝ)) * (ε / (2 * T))) := by simp
    _ = ε / 2 := by field_simp [hm_real.ne', hT.ne']
    _ < ε := half_lt_self hε

private theorem exp_nat_mul_clm (X : E →L[ℂ] E) (n : ℕ) :
    NormedSpace.exp ((n : ℂ) • X) = NormedSpace.exp X ^ n := by
  have hrad : ∀ Y : E →L[ℂ] E, Y ∈ Metric.eball (0 : E →L[ℂ] E)
      (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := fun Y ↦ by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)]
    exact edist_lt_top _ _
  induction n with
  | zero => simp [NormedSpace.exp_zero]
  | succ n ih =>
    rw [Nat.cast_succ, add_smul, one_smul,
      NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Commute.smul_left (Commute.refl X) _)
        (hrad _) (hrad _), ih, pow_succ]

omit [CompleteSpace E] in
private theorem norm_one_clm_le : ‖(1 : E →L[ℂ] E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp

omit [CompleteSpace E] in
private theorem norm_pow_le_clm (X : E →L[ℂ] E) (n : ℕ) : ‖X ^ n‖ ≤ ‖X‖ ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact norm_one_clm_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih le_rfl (norm_nonneg _) (by positivity))

omit [CompleteSpace E] in
private theorem norm_pow_le_of_one_le (X : E →L[ℂ] E) {C : ℝ} (hC1 : 1 ≤ C) (hX : ‖X‖ ≤ C)
    (n : ℕ) : ‖X ^ n‖ ≤ C ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact norm_one_clm_le
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ih hX (norm_nonneg _) (by positivity))

omit [CompleteSpace E] in
private theorem norm_pow_sub_pow_le {X Y : E →L[ℂ] E} {C : ℝ} (hC1 : 1 ≤ C)
    (hX : ‖X‖ ≤ C) (hY : ‖Y‖ ≤ C) (n : ℕ) :
    ‖X ^ n - Y ^ n‖ ≤ (n : ℝ) * C ^ (n - 1) * ‖X - Y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases n with _ | n'
    · simp
    · have hsplit : X ^ (n' + 2) - Y ^ (n' + 2) =
          X * (X ^ (n' + 1) - Y ^ (n' + 1)) + (X - Y) * Y ^ (n' + 1) := by
        simp only [pow_succ', mul_sub, sub_mul]; abel
      have h1 : ‖X * (X ^ (n' + 1) - Y ^ (n' + 1))‖ ≤
          C * (((n' + 1 : ℕ) : ℝ) * C ^ n' * ‖X - Y‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hX ih (norm_nonneg _) (by positivity))
      have h2 : ‖(X - Y) * Y ^ (n' + 1)‖ ≤ ‖X - Y‖ * C ^ (n' + 1) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (norm_pow_le_of_one_le Y hC1 hY (n' + 1)) (norm_nonneg _))
      have htri : ‖X ^ (n' + 2) - Y ^ (n' + 2)‖ ≤
          ‖X * (X ^ (n' + 1) - Y ^ (n' + 1))‖ + ‖(X - Y) * Y ^ (n' + 1)‖ := by
        rw [hsplit]; exact norm_add_le _ _
      have hsum := htri.trans (add_le_add h1 h2)
      refine hsum.trans_eq ?_
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [pow_succ]
      ring

private theorem norm_exp_le_exp_norm_clm (Z : E →L[ℂ] E) :
    ‖NormedSpace.exp Z‖ ≤ Real.exp ‖Z‖ := by
  have hrad : Z ∈ Metric.eball (0 : E →L[ℂ] E)
      (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)]; exact edist_lt_top _ _
  have hts : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • Z ^ n) (NormedSpace.exp Z) := by
    have h0 := (NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos
      (NormedSpace.expSeries_radius_pos ℂ (E →L[ℂ] E))).hasSum (by simpa using hrad)
    simpa only [zero_add, NormedSpace.expSeries_apply_eq] using h0
  have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖Z‖ ^ n) (Real.exp ‖Z‖) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖Z‖
    rw [← Real.exp_eq_exp_ℝ] at h0
    exact h0.congr_fun fun n ↦ by rw [div_eq_inv_mul]
  have hterm : ∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ • Z ^ n‖ ≤ (n.factorial : ℝ)⁻¹ * ‖Z‖ ^ n := fun n ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_clm Z n) (by positivity)
  rw [← hts.tsum_eq, ← hreal.tsum_eq]
  have hsum_norm : Summable (fun n : ℕ ↦ ‖(n.factorial : ℂ)⁻¹ • Z ^ n‖) :=
    hreal.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm hreal.summable)

private theorem norm_exp_sub_one_sub_le (Z : E →L[ℂ] E) :
    ‖NormedSpace.exp Z - (1 + Z)‖ ≤ Real.exp ‖Z‖ - 1 - ‖Z‖ := by
  have hrad : Z ∈ Metric.eball (0 : E →L[ℂ] E)
      (NormedSpace.expSeries ℂ (E →L[ℂ] E)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)]; exact edist_lt_top _ _
  have hts : HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • Z ^ n) (NormedSpace.exp Z) := by
    have h0 := (NormedSpace.hasFPowerSeriesOnBall_exp_of_radius_pos
      (NormedSpace.expSeries_radius_pos ℂ (E →L[ℂ] E))).hasSum (by simpa using hrad)
    simpa only [zero_add, NormedSpace.expSeries_apply_eq] using h0
  have hshiftC : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℂ)⁻¹ • Z ^ (k + 2))
      (NormedSpace.exp Z - (1 + Z)) := by
    have h := (hasSum_nat_add_iff' 2).mpr hts
    simpa [Finset.sum_range_succ] using h
  have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖Z‖ ^ n) (Real.exp ‖Z‖) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖Z‖
    rw [← Real.exp_eq_exp_ℝ] at h0
    exact h0.congr_fun fun n ↦ by rw [div_eq_inv_mul]
  have hshiftR : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + 2))
      (Real.exp ‖Z‖ - 1 - ‖Z‖) := by
    have h := (hasSum_nat_add_iff' 2).mpr hreal
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hterm : ∀ k : ℕ, ‖((k + 2).factorial : ℂ)⁻¹ • Z ^ (k + 2)‖ ≤
      ((k + 2).factorial : ℝ)⁻¹ * ‖Z‖ ^ (k + 2) := fun k ↦ by
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_clm Z (k + 2)) (by positivity)
  rw [← hshiftC.tsum_eq, ← hshiftR.tsum_eq]
  have hsum_norm : Summable (fun k : ℕ ↦ ‖((k + 2).factorial : ℂ)⁻¹ • Z ^ (k + 2)‖) :=
    hshiftR.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm hshiftR.summable)

private theorem real_exp_sub_one_sub_le_sq_mul_exp {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 * Real.exp x := by
  have hreal : HasSum (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * x ^ n) (Real.exp x) := by
    have h0 := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
    rw [← Real.exp_eq_exp_ℝ] at h0
    exact h0.congr_fun fun n ↦ by rw [div_eq_inv_mul]
  have hshift : HasSum (fun k : ℕ ↦ ((k + 2).factorial : ℝ)⁻¹ * x ^ (k + 2))
      (Real.exp x - 1 - x) := by
    have h := (hasSum_nat_add_iff' 2).mpr hreal
    simpa [Finset.sum_range_succ, sub_sub] using h
  have hmul : HasSum (fun k : ℕ ↦ x ^ 2 * ((k.factorial : ℝ)⁻¹ * x ^ k)) (x ^ 2 * Real.exp x) :=
    hreal.mul_left (x ^ 2)
  rw [← hshift.tsum_eq, ← hmul.tsum_eq]
  refine hshift.summable.tsum_le_tsum (fun k ↦ ?_) hmul.summable
  have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) :=
    Nat.cast_le.mpr (Nat.factorial_le (by omega))
  have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac
  calc ((k + 2).factorial : ℝ)⁻¹ * x ^ (k + 2)
      = ((k + 2).factorial : ℝ)⁻¹ * (x ^ 2 * x ^ k) := by rw [pow_add, mul_comm (x ^ k)]
    _ ≤ (k.factorial : ℝ)⁻¹ * (x ^ 2 * x ^ k) :=
        mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = x ^ 2 * ((k.factorial : ℝ)⁻¹ * x ^ k) := by ring

private theorem norm_prod_exp_sub_one_sub_sum_le {r : ℕ} (B : Fin r → E →L[ℂ] E) :
    ‖(List.ofFn fun j : Fin r ↦ NormedSpace.exp (B j)).prod - (1 + ∑ j : Fin r, B j)‖ ≤
      Real.exp (∑ j : Fin r, ‖B j‖) - 1 - ∑ j : Fin r, ‖B j‖ := by
  induction r with
  | zero => simp
  | succ r ih =>
    let B' : Fin r → E →L[ℂ] E := fun j ↦ B j.succ
    let E₀ := NormedSpace.exp (B 0)
    let P := (List.ofFn fun j : Fin r ↦ NormedSpace.exp (B' j)).prod
    let S := ∑ j : Fin r, B' j
    let b : ℝ := ‖B 0‖
    let L : ℝ := ∑ j : Fin r, ‖B' j‖
    have hP_norm : ‖P‖ ≤ Real.exp L := by
      have hprod_le : ∀ (k : ℕ) (f : Fin k → E →L[ℂ] E),
          ‖(List.ofFn fun j : Fin k ↦ NormedSpace.exp (f j)).prod‖ ≤
            Real.exp (∑ j : Fin k, ‖f j‖) := by
        intro k
        induction k with
        | zero => intro _; simpa using norm_one_clm_le (E := E)
        | succ k ihk =>
          intro f
          rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Real.exp_add]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul (norm_exp_le_exp_norm_clm (f 0)) (ihk (fun j ↦ f j.succ))
              (norm_nonneg _) (Real.exp_pos _).le)
      exact hprod_le r B'
    have hS_norm : ‖S‖ ≤ L := norm_sum_le _ _
    have hsplit : (List.ofFn fun j : Fin (r + 1) ↦ NormedSpace.exp (B j)).prod -
          (1 + ∑ j : Fin (r + 1), B j) =
        (E₀ - (1 + B 0)) * P + (1 + B 0) * (P - (1 + S)) + B 0 * S := by
      rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ]
      change E₀ * P - (1 + (B 0 + S)) =
        (E₀ - (1 + B 0)) * P + (1 + B 0) * (P - (1 + S)) + B 0 * S
      simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one]
      abel
    have h1 : ‖(E₀ - (1 + B 0)) * P‖ ≤ (Real.exp b - 1 - b) * Real.exp L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_exp_sub_one_sub_le (B 0)) hP_norm (norm_nonneg _)
          (by linarith [Real.add_one_le_exp b]))
    have h1B0 : ‖(1 : E →L[ℂ] E) + B 0‖ ≤ 1 + b :=
      (norm_add_le _ _).trans (add_le_add (norm_one_clm_le (E := E)) le_rfl)
    have h2 : ‖(1 + B 0) * (P - (1 + S))‖ ≤ (1 + b) * (Real.exp L - 1 - L) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h1B0 (ih B') (norm_nonneg _) (by positivity))
    have h3 : ‖B 0 * S‖ ≤ b * L :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _))
    have htri : ‖(List.ofFn fun j : Fin (r + 1) ↦ NormedSpace.exp (B j)).prod -
          (1 + ∑ j : Fin (r + 1), B j)‖ ≤
        ‖(E₀ - (1 + B 0)) * P‖ + ‖(1 + B 0) * (P - (1 + S))‖ + ‖B 0 * S‖ := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have htot := htri.trans (add_le_add (add_le_add h1 h2) h3)
    refine htot.trans_eq ?_
    rw [Fin.sum_univ_succ]
    change (Real.exp b - 1 - b) * Real.exp L + (1 + b) * (Real.exp L - 1 - L) + b * L =
      Real.exp (b + L) - 1 - (b + L)
    rw [Real.exp_add]
    ring

/-- **Multivariate Lie–Trotter product formula** (`main.tex:551-565`, Bhatia Problem IX.8.5):
for any finite tuple of bounded operators `A : Fin r → E →L[ℂ] E`,
`((∏_j exp((1/n) A_j)) ^ n) → exp(∑_j A_j)` in operator norm as `n → ∞`. -/
theorem tendsto_multivariate_lie_product {r : ℕ} (A : Fin r → E →L[ℂ] E) :
    Tendsto (fun n : ℕ ↦
      ((List.ofFn fun j : Fin r ↦ NormedSpace.exp (((n : ℂ)⁻¹) • A j)).prod) ^ n)
      atTop (𝓝 (NormedSpace.exp (∑ j : Fin r, A j))) := by
  let M : ℝ := ∑ j : Fin r, ‖A j‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * Real.exp (2 * M) * M ^ 2 / ε)
  refine ⟨max n₀ 1, fun n hn ↦ ?_⟩
  have hn_ge1 : 1 ≤ n := le_of_max_le_right hn
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos hn_ge1
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_neC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let X : E →L[ℂ] E := (List.ofFn fun j : Fin r ↦ NormedSpace.exp (((n : ℂ)⁻¹) • A j)).prod
  let Z : E →L[ℂ] E := ((n : ℂ)⁻¹) • ∑ j : Fin r, A j
  let Y : E →L[ℂ] E := NormedSpace.exp Z
  have hYn : Y ^ n = NormedSpace.exp (∑ j : Fin r, A j) := by
    rw [← exp_nat_mul_clm Z n]
    congr 1
    simp only [Z, smul_smul, mul_inv_cancel₀ hn_neC, one_smul]
  have hX_norm : ‖X‖ ≤ Real.exp (M / (n : ℝ)) := by
    have hprod_le : ∀ (k : ℕ) (f : Fin k → E →L[ℂ] E),
        ‖(List.ofFn fun j : Fin k ↦ NormedSpace.exp (f j)).prod‖ ≤
          Real.exp (∑ j : Fin k, ‖f j‖) := by
      intro k
      induction k with
      | zero => intro _; simpa using norm_one_clm_le (E := E)
      | succ k ihk =>
        intro f
        rw [List.ofFn_succ, List.prod_cons, Fin.sum_univ_succ, Real.exp_add]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_exp_le_exp_norm_clm (f 0)) (ihk (fun j ↦ f j.succ))
            (norm_nonneg _) (Real.exp_pos _).le)
    refine (hprod_le r fun j ↦ ((n : ℂ)⁻¹) • A j).trans_eq ?_
    congr 1
    simp only [norm_smul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum, M, div_eq_inv_mul]
  have hZ_norm : ‖Z‖ ≤ M / (n : ℝ) := by
    rw [show Z = ((n : ℂ)⁻¹) • ∑ j : Fin r, A j from rfl, norm_smul, norm_inv,
      Complex.norm_natCast, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
  have hY_norm : ‖Y‖ ≤ Real.exp (M / (n : ℝ)) :=
    (norm_exp_le_exp_norm_clm Z).trans (Real.exp_le_exp.mpr hZ_norm)
  have hXY : ‖X - Y‖ ≤ 2 * (Real.exp (M / (n : ℝ)) - 1 - M / (n : ℝ)) := by
    have hX1 : ‖X - (1 + Z)‖ ≤ Real.exp (M / (n : ℝ)) - 1 - M / (n : ℝ) := by
      have h := norm_prod_exp_sub_one_sub_sum_le (fun j : Fin r ↦ ((n : ℂ)⁻¹) • A j)
      have hsum_eq : ∑ j : Fin r, ((n : ℂ)⁻¹) • A j = Z := (Finset.smul_sum).symm
      have hnorm_sum : ∑ j : Fin r, ‖((n : ℂ)⁻¹) • A j‖ = M / (n : ℝ) := by
        simp only [norm_smul, norm_inv, Complex.norm_natCast, ← Finset.mul_sum, M, div_eq_inv_mul]
      simpa only [X, hsum_eq, hnorm_sum] using h
    have hY1 : ‖Y - (1 + Z)‖ ≤ Real.exp (M / (n : ℝ)) - 1 - M / (n : ℝ) := by
      have hmono : Real.exp ‖Z‖ - 1 - ‖Z‖ ≤ Real.exp (M / (n : ℝ)) - 1 - M / (n : ℝ) := by
        have hdiff_nn : 0 ≤ M / (n : ℝ) - ‖Z‖ := sub_nonneg.mpr hZ_norm
        have hexp_ge : 1 + (M / (n : ℝ) - ‖Z‖) ≤ Real.exp (M / (n : ℝ) - ‖Z‖) := by
          linarith [Real.add_one_le_exp (M / (n : ℝ) - ‖Z‖)]
        have hmul := mul_le_mul_of_nonneg_left hexp_ge (Real.exp_pos ‖Z‖).le
        rw [← Real.exp_add, add_sub_cancel] at hmul
        have h1e : 1 ≤ Real.exp ‖Z‖ := Real.one_le_exp (norm_nonneg Z)
        nlinarith
      exact (norm_exp_sub_one_sub_le Z).trans hmono
    have htri : X - Y = (X - (1 + Z)) - (Y - (1 + Z)) := by abel
    rw [htri]
    linarith [norm_sub_le (X - (1 + Z)) (Y - (1 + Z))]
  have hC1 : 1 ≤ Real.exp (M / (n : ℝ)) := Real.one_le_exp (by positivity)
  have hCpow : (Real.exp (M / (n : ℝ))) ^ (n - 1) ≤ Real.exp M := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Nat.sub_le n 1)
    calc ((n - 1 : ℕ) : ℝ) * (M / (n : ℝ)) ≤ (n : ℝ) * (M / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = M := mul_div_cancel₀ M hn_real.ne'
  have hC1_le : Real.exp (M / (n : ℝ)) ≤ Real.exp M :=
    Real.exp_le_exp.mpr (div_le_self hM_nn (Nat.one_le_cast.mpr hn_ge1))
  rw [dist_eq_norm, ← hYn]
  have hpow_bd := norm_pow_sub_pow_le hC1 hX_norm hY_norm n
  have htail := real_exp_sub_one_sub_le_sq_mul_exp (div_nonneg hM_nn hn_real.le)
  have hfinal : ‖X ^ n - Y ^ n‖ ≤ 2 * Real.exp (2 * M) * M ^ 2 / (n : ℝ) := by
    calc ‖X ^ n - Y ^ n‖
        ≤ (n : ℝ) * (Real.exp (M / (n : ℝ))) ^ (n - 1) * ‖X - Y‖ := hpow_bd
      _ ≤ (n : ℝ) * Real.exp M * (2 * ((M / (n : ℝ)) ^ 2 * Real.exp (M / (n : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hCpow hn_real.le)
            (hXY.trans (mul_le_mul_of_nonneg_left htail two_pos.le))
            (norm_nonneg _) (by positivity)
      _ ≤ (n : ℝ) * Real.exp M * (2 * ((M / (n : ℝ)) ^ 2 * Real.exp M)) := by
          gcongr
      _ = 2 * (Real.exp M * Real.exp M) * M ^ 2 / (n : ℝ) := by
          field_simp [hn_real.ne']
      _ = 2 * Real.exp (2 * M) * M ^ 2 / (n : ℝ) := by
          rw [← Real.exp_add, ← two_mul]
  have hn_gt : 2 * Real.exp (2 * M) * M ^ 2 / ε < (n : ℝ) :=
    lt_of_lt_of_le hn₀ (Nat.cast_le.mpr (le_of_max_le_left hn))
  exact hfinal.trans_lt ((div_lt_iff₀ hn_real).mpr
    ((div_lt_iff₀ hε).mp hn_gt |>.trans_eq (mul_comm _ _)))

end DiscretizationAndLieTrotter

end Papers.arxiv_2302_04968
