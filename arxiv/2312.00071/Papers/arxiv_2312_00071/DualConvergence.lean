module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.CascadeContinuity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Convergent-Parameter Dual Limits, Closed-Form `Θ_k` Recurrence, and Derivatives

Under standard Lean axioms, this module provides the analytic convergence and calculus tools shared
by the positive (`s = +1`) and negative (`s = -1`) Hopfield evaluations in Section 3 of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`):

- `tendsto_phiBin_of_tendsto` and `tendsto_sflRdtDual_hopfield_of_tendsto`: continuity of
  `phiBin` under convergent `(q_n, c_n) → (qHat, cHat)` and unconditional `n → ∞` convergence of
  `sflRdtDual ... (p_n n) (q_n n) (c_n n)` to `barPsiRd α d pHat qHat cHat γSq s`;
- `thetaSeq`, `thetaSeq_eq_parisiThetaSeq`, `sum_log_thetaSeq_eq_parisiThetaLogSum`, and
  `barPsiRd_eq_thetaSeq`: the `Θ_k` variance recurrence (`eq:prac30`, `eq:negprac30`) and exact
  closed-form representation of `barPsiRd` (`eq:prac29`, `eq:negprac29`);
- `hasDerivAt_barPsiRd_gammaSq_iff` and `hasDerivAt_barPsiRd_p`: exact `γ_{sq}` and `p_k`
  stationarity derivatives of `barPsiRd`.

## Main declarations

- `Papers.«arxiv-2312.00071».tendsto_phiBin_of_tendsto`,
  `Papers.«arxiv-2312.00071».tendsto_sflRdtDual_hopfield_of_tendsto`.
- `Papers.«arxiv-2312.00071».thetaSeq`,
  `Papers.«arxiv-2312.00071».thetaSeq_eq_parisiThetaSeq`,
  `Papers.«arxiv-2312.00071».sum_log_thetaSeq_eq_parisiThetaLogSum`,
  `Papers.«arxiv-2312.00071».barPsiRd_eq_thetaSeq`.
- `Papers.«arxiv-2312.00071».hasDerivAt_barPsiRd_gammaSq_iff`,
  `Papers.«arxiv-2312.00071».hasDerivAt_barPsiRd_p`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Convergent-parameter continuity of `phiBin` and `sflRdtDual` -/

private lemma integrable_exp_mul_abs_std (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (t * |u|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-t * u)]
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * u)]

private lemma parisiCascade_abs_coord_sum :
    ∀ {k : ℕ} (m : Fin k → ℝ) (_ : ∀ l, m l ≠ 0) (B : Fin k → ℝ)
      (_ : ∀ l, Integrable (fun x : ℝ ↦ Real.exp (m l * (B l * |x|))) (gaussianReal 0 1)),
      ParisiCascadeIntegrable (fun _ : Fin k ↦ gaussianReal 0 1) m
          (fun v : Fin k → ℝ ↦ ∑ l : Fin k, B l * |v l|) ∧
        parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
            (fun v : Fin k → ℝ ↦ ∑ l : Fin k, B l * |v l|) =
          ∑ l : Fin k, parisiLogMoment (gaussianReal 0 1) (m l) (fun x ↦ B l * |x|)
  | 0, _, _, _, _ => ⟨trivial, by simp⟩
  | k + 1, m, hm, B, hB => by
      let m' := fun i : Fin k ↦ m i.succ
      let B' := fun i : Fin k ↦ B i.succ
      have ih := parisiCascade_abs_coord_sum m' (fun i ↦ hm i.succ) B' (fun i ↦ hB i.succ)
      have hsplit (u : ℝ) :
          (fun w : Fin k → ℝ ↦
            ∑ l : Fin (k + 1), B l * |Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) u w l|) =
            fun w : Fin k → ℝ ↦ (∑ i : Fin k, B' i * |w i|) + B 0 * |u| := by
        ext w; rw [Fin.sum_univ_succ, Fin.cons_zero, add_comm]; rfl
      have hadd (u : ℝ) := parisiCascadeSeq_add_const
        (fun _ : Fin k ↦ gaussianReal 0 1) m' (fun i ↦ hm i.succ) ih.1 (B 0 * |u|)
      have hadd_int (u : ℝ) := parisiCascadeIntegrable_add_const
        (fun _ : Fin k ↦ gaussianReal 0 1) m' (fun i ↦ hm i.succ) ih.1 (B 0 * |u|)
      have hint_u : Integrable (fun u : ℝ ↦ Real.exp (m 0 *
          parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
            (fun w ↦ ∑ l : Fin (k + 1),
              B l * |Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) u w l|)))
          (gaussianReal 0 1) := by
        rw [show (fun u : ℝ ↦ Real.exp (m 0 *
            parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
              (fun w ↦ ∑ l : Fin (k + 1),
                B l * |Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) u w l|))) =
            fun u : ℝ ↦ Real.exp (m 0 * (B 0 * |u|)) *
              Real.exp (m 0 * parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
                (fun w ↦ ∑ i : Fin k, B' i * |w i|)) by
          ext u; rw [hsplit u, hadd u, mul_add, add_comm, Real.exp_add]]
        exact (hB 0).mul_const _
      refine ⟨⟨fun u ↦ by dsimp only; rw [hsplit u]; exact hadd_int u, hint_u⟩, ?_⟩
      rw [parisiCascadeSeq_succ, Fin.sum_univ_succ]
      simp_rw [hsplit]
      rw [show (fun u : ℝ ↦ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
          (fun w ↦ (∑ i : Fin k, B' i * |w i|) + B 0 * |u|)) =
        fun u ↦ B 0 * |u| + parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
          (fun w ↦ ∑ i : Fin k, B' i * |w i|) from funext fun u ↦ by rw [hadd u, add_comm]]
      rw [parisiLogMoment_add_const (hm 0) (hB 0), ih.2, add_comm]

private lemma parisiCascade_abs_linear_bound {k : ℕ} (m M : Fin k → ℝ)
    (hm : ∀ l, 0 < m l) (hmM : ∀ l, m l ≤ M l) (a A : ℝ) (ha : |a| ≤ A)
    (b B : Fin k → ℝ) (hb : ∀ l, |b l| ≤ B l) :
    ParisiCascadeIntegrable (fun _ : Fin k ↦ gaussianReal 0 1) m
        (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) ∧
      0 ≤ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
        (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) ∧
      parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
        (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) ≤
        A + ∑ l : Fin k, parisiLogMoment (gaussianReal 0 1) (M l) (fun x ↦ B l * |x|) := by
  have hM_pos : ∀ l, 0 < M l := fun l ↦ lt_of_lt_of_le (hm l) (hmM l)
  have hBm (l : Fin k) :
      Integrable (fun x : ℝ ↦ Real.exp (m l * (B l * |x|))) (gaussianReal 0 1) := by
    convert integrable_exp_mul_abs_std (m l * B l) using 3; ring
  have hBM (l : Fin k) :
      Integrable (fun x : ℝ ↦ Real.exp (M l * (B l * |x|))) (gaussianReal 0 1) := by
    convert integrable_exp_mul_abs_std (M l * B l) using 3; ring
  have hsum_m := parisiCascade_abs_coord_sum m (fun l ↦ (hm l).ne') B hBm
  have hsum_M := parisiCascade_abs_coord_sum M (fun l ↦ (hM_pos l).ne') B hBM
  have hub_m := parisiCascadeIntegrable_add_const (fun _ : Fin k ↦ gaussianReal 0 1) m
    (fun l ↦ (hm l).ne') hsum_m.1 A
  have hub_M := parisiCascadeIntegrable_add_const (fun _ : Fin k ↦ gaussianReal 0 1) M
    (fun l ↦ (hM_pos l).ne') hsum_M.1 A
  have hle_pt (v : Fin k → ℝ) :
      |a + ∑ l : Fin k, b l * v l| ≤ (∑ l : Fin k, B l * |v l|) + A := by
    calc |a + ∑ l : Fin k, b l * v l|
        ≤ |a| + |∑ l : Fin k, b l * v l| := abs_add_le _ _
      _ ≤ A + ∑ l : Fin k, |b l * v l| :=
          add_le_add ha (Finset.abs_sum_le_sum_abs _ Finset.univ)
      _ = (∑ l : Fin k, |b l| * |v l|) + A := by simp_rw [abs_mul]; ring
      _ ≤ (∑ l : Fin k, B l * |v l|) + A :=
          add_le_add (Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_right (hb l) (abs_nonneg _)) le_rfl
  have hint : ParisiCascadeIntegrable (fun _ : Fin k ↦ gaussianReal 0 1) m
      (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) :=
    parisiCascadeIntegrable_of_le (fun _ : Fin k ↦ gaussianReal 0 1) m hm (by fun_prop)
      hle_pt hub_m
  have h0 : 0 ≤ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
      (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) := by
    refine le_trans (le_of_eq (parisiCascadeSeq_const (fun _ : Fin k ↦ gaussianReal 0 1) m
      (fun l ↦ (hm l).ne') 0).symm) ?_
    exact parisiCascadeSeq_mono (fun _ : Fin k ↦ gaussianReal 0 1) m hm
      (fun _ ↦ abs_nonneg _) (parisiCascadeIntegrable_const _ m (fun l ↦ (hm l).ne') 0) hint
  have hup : parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
      (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|) ≤
      A + ∑ l : Fin k, parisiLogMoment (gaussianReal 0 1) (M l) (fun x ↦ B l * |x|) := by
    calc parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
            (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|)
        ≤ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
            (fun v : Fin k → ℝ ↦ (∑ l : Fin k, B l * |v l|) + A) :=
          parisiCascadeSeq_mono (fun _ : Fin k ↦ gaussianReal 0 1) m hm hle_pt hint hub_m
      _ ≤ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) M
            (fun v : Fin k → ℝ ↦ (∑ l : Fin k, B l * |v l|) + A) :=
          parisiCascadeSeq_mono_exponent (fun _ : Fin k ↦ gaussianReal 0 1) m M hm hmM hub_m hub_M
      _ = A + ∑ l : Fin k, parisiLogMoment (gaussianReal 0 1) (M l) (fun x ↦ B l * |x|) := by
          rw [parisiCascadeSeq_add_const _ M (fun l ↦ (hM_pos l).ne') hsum_M.1 A, hsum_M.2]
          ring
  exact ⟨hint, h0, hup⟩

private lemma tendsto_parisiCascadeSeq_abs_linear :
    ∀ {k : ℕ} {a : ℝ} {b m : Fin k → ℝ} (_ : ∀ l, 0 < m l)
      {a_n : ℕ → ℝ} {b_n m_n : ℕ → Fin k → ℝ}
      (_ : Tendsto a_n atTop (𝓝 a))
      (_ : Tendsto b_n atTop (𝓝 b))
      (_ : Tendsto m_n atTop (𝓝 m)),
      Tendsto (fun n : ℕ ↦ parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) (m_n n)
          (fun v : Fin k → ℝ ↦ |a_n n + ∑ l : Fin k, b_n n l * v l|))
        atTop
        (𝓝 (parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m
          (fun v : Fin k → ℝ ↦ |a + ∑ l : Fin k, b l * v l|)))
  | 0, a, b, m, _, a_n, b_n, m_n, ha, _, _ => by
      simp only [parisiCascadeSeq_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact continuous_abs.continuousAt.tendsto.comp ha
  | k + 1, a, b, m, hm, a_n, b_n, m_n, ha, hb, hm_lim => by
      let a' (v₀ : ℝ) : ℝ := a + b 0 * v₀
      let a'_n (v₀ : ℝ) (n : ℕ) : ℝ := a_n n + b_n n 0 * v₀
      let b' : Fin k → ℝ := fun i ↦ b i.succ
      let b'_n (n : ℕ) : Fin k → ℝ := fun i ↦ b_n n i.succ
      let m' : Fin k → ℝ := fun i ↦ m i.succ
      let m'_n (n : ℕ) : Fin k → ℝ := fun i ↦ m_n n i.succ
      have hb_comp (i : Fin (k + 1)) : Tendsto (fun n ↦ b_n n i) atTop (𝓝 (b i)) :=
        (tendsto_pi_nhds.mp hb) i
      have hm_comp (i : Fin (k + 1)) : Tendsto (fun n ↦ m_n n i) atTop (𝓝 (m i)) :=
        (tendsto_pi_nhds.mp hm_lim) i
      have hb'_lim : Tendsto b'_n atTop (𝓝 b') := tendsto_pi_nhds.mpr fun i ↦ hb_comp i.succ
      have hm'_lim : Tendsto m'_n atTop (𝓝 m') := tendsto_pi_nhds.mpr fun i ↦ hm_comp i.succ
      let g (v₀ : ℝ) : ℝ := parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
        (fun w ↦ |a' v₀ + ∑ i : Fin k, b' i * w i|)
      let g_n (n : ℕ) (v₀ : ℝ) : ℝ := parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) (m'_n n)
        (fun w ↦ |a'_n v₀ n + ∑ i : Fin k, b'_n n i * w i|)
      have hpoint (v₀ : ℝ) : Tendsto (fun n ↦ Real.exp (m_n n 0 * g_n n v₀)) atTop
          (𝓝 (Real.exp (m 0 * g v₀))) := by
        have ha'_lim : Tendsto (a'_n v₀) atTop (𝓝 (a' v₀)) :=
          ha.add ((hb_comp 0).mul tendsto_const_nhds)
        have hg := tendsto_parisiCascadeSeq_abs_linear (fun i ↦ hm i.succ)
          ha'_lim hb'_lim hm'_lim
        exact (Real.continuous_exp.continuousAt.tendsto).comp ((hm_comp 0).mul hg)
      have ha_ev : ∀ᶠ n in atTop, |a_n n| ≤ |a| + 1 := by
        filter_upwards [(continuous_abs.continuousAt.tendsto.comp ha).eventually
          (eventually_lt_nhds (lt_add_one |a|))] with n hn
        exact hn.le
      have hb_ev : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), |b_n n i| ≤ |b i| + 1 := by
        rw [eventually_all]
        intro i
        filter_upwards [(continuous_abs.continuousAt.tendsto.comp (hb_comp i)).eventually
          (eventually_lt_nhds (lt_add_one |b i|))] with n hn
        exact hn.le
      have hm_pos_ev : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), 0 < m_n n i := by
        rw [eventually_all]
        intro i
        exact (hm_comp i).eventually (eventually_gt_nhds (hm i))
      have hm_le_ev : ∀ᶠ n in atTop, ∀ i : Fin (k + 1), m_n n i ≤ m i + 1 := by
        rw [eventually_all]
        intro i
        filter_upwards [(hm_comp i).eventually (eventually_lt_nhds (lt_add_one (m i)))] with n hn
        exact hn.le
      let C_tail : ℝ := ∑ i : Fin k,
        parisiLogMoment (gaussianReal 0 1) (m i.succ + 1) (fun x ↦ (|b i.succ| + 1) * |x|)
      let bound : ℝ → ℝ := fun v₀ ↦
        Real.exp ((m 0 + 1) * (|a| + 1 + C_tail)) *
          Real.exp (((m 0 + 1) * (|b 0| + 1)) * |v₀|)
      have hbound_int : Integrable bound (gaussianReal 0 1) :=
        (integrable_exp_mul_abs_std ((m 0 + 1) * (|b 0| + 1))).const_mul _
      have hmeas (n : ℕ) :
          AEStronglyMeasurable (fun v₀ ↦ Real.exp (m_n n 0 * g_n n v₀)) (gaussianReal 0 1) := by
        have hm_g : Measurable (g_n n) := by
          refine measurable_parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) (m'_n n)
            (F := fun q : ℝ × (Fin k → ℝ) ↦ |a'_n q.1 n + ∑ i : Fin k, b'_n n i * q.2 i|) ?_
          dsimp only [a'_n]
          fun_prop
        exact (Real.continuous_exp.measurable.comp (measurable_const.mul hm_g)).aestronglyMeasurable
      have hdom : ∀ᶠ n in atTop, ∀ᵐ v₀ ∂(gaussianReal 0 1),
          ‖Real.exp (m_n n 0 * g_n n v₀)‖ ≤ bound v₀ := by
        filter_upwards [ha_ev, hb_ev, hm_pos_ev, hm_le_ev] with n hna hnb hmpos hmle
        refine ae_of_all _ fun v₀ ↦ ?_
        have ha'_le : |a'_n v₀ n| ≤ |a| + 1 + (|b 0| + 1) * |v₀| := by
          calc |a_n n + b_n n 0 * v₀|
              ≤ |a_n n| + |b_n n 0 * v₀| := abs_add_le _ _
            _ = |a_n n| + |b_n n 0| * |v₀| := by rw [abs_mul]
            _ ≤ |a| + 1 + (|b 0| + 1) * |v₀| :=
                add_le_add hna (mul_le_mul_of_nonneg_right (hnb 0) (abs_nonneg _))
        have hbd := parisiCascade_abs_linear_bound (m'_n n) (fun i ↦ m i.succ + 1)
          (fun i ↦ hmpos i.succ) (fun i ↦ hmle i.succ) (a'_n v₀ n)
          (|a| + 1 + (|b 0| + 1) * |v₀|) ha'_le (b'_n n) (fun i ↦ |b i.succ| + 1)
          (fun i ↦ hnb i.succ)
        have hg_le : g_n n v₀ ≤ |a| + 1 + (|b 0| + 1) * |v₀| + C_tail := by
          dsimp only [g_n, C_tail]
          linarith [hbd.2.2]
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        dsimp only [bound]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        calc m_n n 0 * g_n n v₀
            ≤ (m 0 + 1) * g_n n v₀ := mul_le_mul_of_nonneg_right (hmle 0) hbd.2.1
          _ ≤ (m 0 + 1) * (|a| + 1 + (|b 0| + 1) * |v₀| + C_tail) :=
              mul_le_mul_of_nonneg_left hg_le (by linarith [hm 0])
          _ = (m 0 + 1) * (|a| + 1 + C_tail) + (m 0 + 1) * (|b 0| + 1) * |v₀| := by ring
      have hint_lim : Tendsto (fun n ↦ ∫ v₀ : ℝ, Real.exp (m_n n 0 * g_n n v₀) ∂(gaussianReal 0 1))
          atTop (𝓝 (∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1))) :=
        tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hmeas)
          hdom hbound_int (ae_of_all _ hpoint)
      have hlim_int_pos : 0 < ∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1) := by
        have hbd_lim (v₀ : ℝ) := parisiCascade_abs_linear_bound m' m' (fun i ↦ hm i.succ)
          (fun _ ↦ le_rfl) (a' v₀) (|a| + |b 0| * |v₀|)
          (by calc |a + b 0 * v₀| ≤ |a| + |b 0 * v₀| := abs_add_le _ _
                _ = |a| + |b 0| * |v₀| := by rw [abs_mul])
          b' (fun i ↦ |b i.succ|) (fun _ ↦ le_rfl)
        have hdom_lim : Integrable (fun v₀ : ℝ ↦
            Real.exp (m 0 * (|a| + ∑ i : Fin k,
              parisiLogMoment (gaussianReal 0 1) (m i.succ) (fun x ↦ |b i.succ| * |x|))) *
              Real.exp ((m 0 * |b 0|) * |v₀|)) (gaussianReal 0 1) :=
          (integrable_exp_mul_abs_std (m 0 * |b 0|)).const_mul _
        have hint_g : Integrable (fun v₀ : ℝ ↦ Real.exp (m 0 * g v₀)) (gaussianReal 0 1) := by
          have hm_g : Measurable g := by
            refine measurable_parisiCascadeSeq (fun _ : Fin k ↦ gaussianReal 0 1) m'
              (F := fun q : ℝ × (Fin k → ℝ) ↦ |a' q.1 + ∑ i : Fin k, b' i * q.2 i|) ?_
            dsimp only [a']
            fun_prop
          refine hdom_lim.mono'
            (Real.continuous_exp.measurable.comp (measurable_const.mul hm_g)).aestronglyMeasurable
            (ae_of_all _ fun v₀ ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have h1 : m 0 * g v₀ ≤ m 0 * (|a| + |b 0| * |v₀| + ∑ i : Fin k,
              parisiLogMoment (gaussianReal 0 1) (m i.succ) (fun x ↦ |b i.succ| * |x|)) :=
            mul_le_mul_of_nonneg_left (hbd_lim v₀).2.2 (hm 0).le
          linarith
        have hge : 1 ≤ ∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1) := by
          calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
                rw [integral_const, probReal_univ, one_smul]
            _ ≤ ∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1) :=
                integral_mono (integrable_const _) hint_g fun v₀ ↦
                  Real.one_le_exp (mul_nonneg (hm 0).le (hbd_lim v₀).2.1)
        linarith
      have hlog : Tendsto (fun n ↦ (m_n n 0)⁻¹ *
          Real.log (∫ v₀ : ℝ, Real.exp (m_n n 0 * g_n n v₀) ∂(gaussianReal 0 1))) atTop
          (𝓝 ((m 0)⁻¹ * Real.log (∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1)))) :=
        ((hm_comp 0).inv₀ (hm 0).ne').mul
          ((Real.continuousAt_log hlim_int_pos.ne').tendsto.comp hint_lim)
      have hcongr_n (n : ℕ) :
          parisiCascadeSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) (m_n n)
              (fun v : Fin (k + 1) → ℝ ↦ |a_n n + ∑ l : Fin (k + 1), b_n n l * v l|) =
            (m_n n 0)⁻¹ *
              Real.log (∫ v₀ : ℝ, Real.exp (m_n n 0 * g_n n v₀) ∂(gaussianReal 0 1)) := by
        have hfn (v₀ : ℝ) :
            (fun w : Fin k → ℝ ↦
              |a_n n + ∑ l : Fin (k + 1),
                b_n n l * Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) v₀ w l|) =
              fun w ↦ |a'_n v₀ n + ∑ i : Fin k, b'_n n i * w i| := by
          ext w; rw [Fin.sum_univ_succ]; simp [a'_n, b'_n, add_assoc]
        rw [parisiCascadeSeq_succ, parisiLogMoment_def]
        simp_rw [hfn]
        rfl
      have hcongr :
          parisiCascadeSeq (fun _ : Fin (k + 1) ↦ gaussianReal 0 1) m
              (fun v : Fin (k + 1) → ℝ ↦ |a + ∑ l : Fin (k + 1), b l * v l|) =
            (m 0)⁻¹ * Real.log (∫ v₀ : ℝ, Real.exp (m 0 * g v₀) ∂(gaussianReal 0 1)) := by
        have hfn (v₀ : ℝ) :
            (fun w : Fin k → ℝ ↦
              |a + ∑ l : Fin (k + 1), b l * Fin.cons (α := fun _ : Fin (k + 1) ↦ ℝ) v₀ w l|) =
              fun w ↦ |a' v₀ + ∑ i : Fin k, b' i * w i| := by
          ext w; rw [Fin.sum_univ_succ]; simp [a', b', add_assoc]
        rw [parisiCascadeSeq_succ, parisiLogMoment_def]
        simp_rw [hfn]
        rfl
      rw [hcongr]
      exact hlog.congr (fun n ↦ (hcongr_n n).symm)

/-- Continuity of `phiBin d q c` along convergent sequences `q_n → qHat` and `c_n → cHat`
whose limit inner cascade exponents `cHat k` (`1 ≤ k ≤ d`) are strictly positive. -/
theorem tendsto_phiBin_of_tendsto {d : ℕ} {qHat cHat : Fin (d + 2) → ℝ}
    (hcHat : ∀ k : Fin d, 0 < cHat k.castSucc.succ)
    {q_n c_n : ℕ → Fin (d + 2) → ℝ}
    (hq : Tendsto q_n atTop (𝓝 qHat)) (hc : Tendsto c_n atTop (𝓝 cHat)) :
    Tendsto (fun n ↦ phiBin d (q_n n) (c_n n)) atTop (𝓝 (phiBin d qHat cHat)) := by
  have hq_comp (i : Fin (d + 2)) : Tendsto (fun n ↦ q_n n i) atTop (𝓝 (qHat i)) :=
    (tendsto_pi_nhds.mp hq) i
  have hc_comp (i : Fin (d + 2)) : Tendsto (fun n ↦ c_n n i) atTop (𝓝 (cHat i)) :=
    (tendsto_pi_nhds.mp hc) i
  have hck_lim (k : Fin (d + 1)) : Tendsto (fun n ↦ sflCk (q_n n) k) atTop (𝓝 (sflCk qHat k)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp ((hq_comp k.castSucc).sub (hq_comp k.succ))
  have hm_lim : Tendsto (fun n ↦ sflRdtInnerExp (c_n n)) atTop (𝓝 (sflRdtInnerExp cHat)) :=
    tendsto_pi_nhds.mpr fun l ↦ hc_comp (Fin.rev l).castSucc.succ
  have hm_pos : ∀ l : Fin d, 0 < sflRdtInnerExp cHat l := fun l ↦ hcHat (Fin.rev l)
  have hpoint (z_out : ℝ) : Tendsto (fun n : ℕ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp (c_n n))
        (binCoordInner d (q_n n) z_out)) atTop
      (𝓝 (parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp cHat)
        (binCoordInner d qHat z_out))) := by
    have ha_lim : Tendsto (fun n ↦ sflCk (q_n n) (Fin.last d) * z_out) atTop
        (𝓝 (sflCk qHat (Fin.last d) * z_out)) := (hck_lim _).mul tendsto_const_nhds
    have hb_lim : Tendsto (fun n (l : Fin d) ↦ sflCk (q_n n) (Fin.rev l).castSucc) atTop
        (𝓝 (fun l : Fin d ↦ sflCk qHat (Fin.rev l).castSucc)) :=
      tendsto_pi_nhds.mpr fun l ↦ hck_lim (Fin.rev l).castSucc
    exact tendsto_parisiCascadeSeq_abs_linear hm_pos ha_lim hb_lim hm_lim
  have hck_ev : ∀ᶠ n in atTop, ∀ k : Fin (d + 1), |sflCk (q_n n) k| ≤ |sflCk qHat k| + 1 := by
    rw [eventually_all]
    intro k
    filter_upwards [(continuous_abs.continuousAt.tendsto.comp (hck_lim k)).eventually
      (eventually_lt_nhds (lt_add_one |sflCk qHat k|))] with n hn
    exact hn.le
  have hm_pos_ev : ∀ᶠ n in atTop, ∀ l : Fin d, 0 < sflRdtInnerExp (c_n n) l := by
    rw [eventually_all]
    intro l
    exact (tendsto_pi_nhds.mp hm_lim l).eventually (eventually_gt_nhds (hm_pos l))
  have hm_le_ev : ∀ᶠ n in atTop, ∀ l : Fin d,
      sflRdtInnerExp (c_n n) l ≤ sflRdtInnerExp cHat l + 1 := by
    rw [eventually_all]
    intro l
    filter_upwards [(tendsto_pi_nhds.mp hm_lim l).eventually
      (eventually_lt_nhds (lt_add_one (sflRdtInnerExp cHat l)))] with n hn
    exact hn.le
  let C_tail : ℝ := ∑ l : Fin d,
    parisiLogMoment (gaussianReal 0 1) (sflRdtInnerExp cHat l + 1)
      (fun x ↦ (|sflCk qHat (Fin.rev l).castSucc| + 1) * |x|)
  let bound : ℝ → ℝ := fun z_out ↦ (|sflCk qHat (Fin.last d)| + 1) * |z_out| + C_tail
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    ((TauCeti.Probability.integrable_abs_gaussianReal 0 1).const_mul _).add (integrable_const _)
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z_out : ℝ ↦
      parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp (c_n n))
        (binCoordInner d (q_n n) z_out)) (gaussianReal 0 1) := by
    refine (measurable_parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp (c_n n))
      (F := fun q : ℝ × (Fin d → ℝ) ↦ binCoordInner d (q_n n) q.1 q.2) ?_).aestronglyMeasurable
    simp_rw [binCoordInner_def]
    fun_prop
  have hdom : ∀ᶠ n in atTop, ∀ᵐ z_out ∂(gaussianReal 0 1),
      ‖parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp (c_n n))
        (binCoordInner d (q_n n) z_out)‖ ≤ bound z_out := by
    filter_upwards [hck_ev, hm_pos_ev, hm_le_ev] with n hqle hmpos hmle
    refine ae_of_all _ fun z_out ↦ ?_
    have ha_le : |sflCk (q_n n) (Fin.last d) * z_out| ≤
        (|sflCk qHat (Fin.last d)| + 1) * |z_out| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hqle (Fin.last d)) (abs_nonneg _)
    have hbd := parisiCascade_abs_linear_bound (sflRdtInnerExp (c_n n))
      (fun l ↦ sflRdtInnerExp cHat l + 1) hmpos hmle
      (sflCk (q_n n) (Fin.last d) * z_out) ((|sflCk qHat (Fin.last d)| + 1) * |z_out|) ha_le
      (fun l ↦ sflCk (q_n n) (Fin.rev l).castSucc)
      (fun l ↦ |sflCk qHat (Fin.rev l).castSucc| + 1)
      (fun l ↦ hqle (Fin.rev l).castSucc)
    have hbin_eq : binCoordInner d (q_n n) z_out = fun v ↦
        |sflCk (q_n n) (Fin.last d) * z_out +
          ∑ l : Fin d, sflCk (q_n n) (Fin.rev l).castSucc * v l| :=
      rfl
    rw [hbin_eq, Real.norm_eq_abs, abs_of_nonneg hbd.2.1]
    exact hbd.2.2
  exact tendsto_integral_filter_of_dominated_convergence bound (Eventually.of_forall hmeas)
    hdom hbound_int (ae_of_all _ hpoint)

/-- Unconditional `n → ∞` convergence of `sflRdtDual` along convergent admissible parameter
sequences `(p_n, q_n, c_n) → (pHat, qHat, cHat)` at stationary `γSq > 0`. -/
theorem tendsto_sflRdtDual_hopfield_of_tendsto {m : ℕ → ℕ} {α : ℝ}
    (hα_pos : 0 < α)
    (hα : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 α))
    (hm_pos : ∀ᶠ n in atTop, 0 < m n)
    (d : ℕ) {pHat qHat cHat : Fin (d + 2) → ℝ}
    (hHat : HasSflRdtAdmissibleParams d pHat qHat cHat)
    {γSq : ℝ} (hγ : 0 < γSq) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hadm : ParisiThetaAdmissible (s * (2 * γSq)) (sflRdtInnerB pHat) (sflRdtInnerExp cHat))
    (hderiv : HasDerivAt (fun γ : ℝ ↦ sflRdtSphQuad α d pHat cHat γ s) 0 γSq)
    {p_n q_n c_n : ℕ → Fin (d + 2) → ℝ}
    (h_n : ∀ᶠ n in atTop, HasSflRdtAdmissibleParams d (p_n n) (q_n n) (c_n n))
    (hp : Tendsto p_n atTop (𝓝 pHat))
    (hq : Tendsto q_n atTop (𝓝 qHat))
    (hc : Tendsto c_n atTop (𝓝 cHat)) :
    Tendsto (fun n : ℕ ↦
      sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
        (p_n n) (q_n n) (c_n n) 1 1 s) atTop (𝓝 (barPsiRd α d pHat qHat cHat γSq s)) := by
  have hp_comp (i : Fin (d + 2)) : Tendsto (fun n ↦ p_n n i) atTop (𝓝 (pHat i)) :=
    (tendsto_pi_nhds.mp hp) i
  have hq_comp (i : Fin (d + 2)) : Tendsto (fun n ↦ q_n n i) atTop (𝓝 (qHat i)) :=
    (tendsto_pi_nhds.mp hq) i
  have hc_comp (i : Fin (d + 2)) : Tendsto (fun n ↦ c_n n i) atTop (𝓝 (cHat i)) :=
    (tendsto_pi_nhds.mp hc) i
  have hbilin : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
      (p_n n k.castSucc * q_n n k.castSucc - p_n n k.succ * q_n n k.succ) * c_n n k.succ) atTop
      (𝓝 ((1 / 2 : ℝ) * ∑ k : Fin (d + 1),
        (pHat k.castSucc * qHat k.castSucc - pHat k.succ * qHat k.succ) * cHat k.succ)) := by
    refine tendsto_const_nhds.mul ?_
    induction (Finset.univ : Finset (Fin (d + 1))) using Finset.induction_on with
    | empty => simp
    | insert k S hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact ((((hp_comp k.castSucc).mul (hq_comp k.castSucc)).sub
          ((hp_comp k.succ).mul (hq_comp k.succ))).mul (hc_comp k.succ)).add ih
  have hbin : Tendsto (fun n : ℕ ↦ phiBin d (q_n n) (c_n n)) atTop (𝓝 (phiBin d qHat cHat)) :=
    tendsto_phiBin_of_tendsto hHat.c_inner_pos hq hc
  have hsph : Tendsto (fun n : ℕ ↦ sflRdtSphPhi d (m n) n (p_n n) (c_n n) s) atTop
      (𝓝 (sflRdtSphQuad α d pHat cHat γSq s)) :=
    ProbabilityTheory.tendsto_sflRdtSphPhi_of_tendsto hα_pos hα
      ⟨hHat.1, hHat.2.1, hHat.2.2.1⟩ hHat.cParams hγ hs hadm hderiv
      (h_n.mono fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩) (h_n.mono fun _ hn ↦ hn.cParams) hp hc
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
        (p_n n k.castSucc * q_n n k.castSucc - p_n n k.succ * q_n n k.succ) * c_n n k.succ -
      phiBin d (q_n n) (c_n n) - sflRdtSphPhi d (m n) n (p_n n) (c_n n) s) atTop
      (𝓝 (barPsiRd α d pHat qHat cHat γSq s)) := by
    rw [barPsiRd_def]
    exact (hbilin.sub hbin).sub hsph
  have heq : ∀ᶠ n : ℕ in atTop,
      sflRdtDual d (m n) n (fun _ ↦ 0) (hopfieldHypercubeSet n) (hopfieldSphere (m n))
        (p_n n) (q_n n) (c_n n) 1 1 s =
      (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (p_n n k.castSucc * q_n n k.castSucc - p_n n k.succ * q_n n k.succ) * c_n n k.succ -
        phiBin d (q_n n) (c_n n) - sflRdtSphPhi d (m n) n (p_n n) (c_n n) s := by
    filter_upwards [hm_pos, eventually_gt_atTop (0 : ℕ), h_n] with n hmn hn hpn
    exact sflRdtDual_hopfield_eq hmn hn hpn hs
  exact hlim.congr' (heq.mono fun _ h ↦ h.symm)

/-! ### 2. Closed-form `Θ_k` variance recurrence (`eq:prac30`, `eq:negprac30`) and derivatives -/

/-- Forward sfl RDT variance sequence `Θ_k` (`eq:prac30`, `eq:negprac30`):
`Θ_0 = θ₁` (`2 γ_{sq}` for `s = 1` and `-2 γ_{sq}` for `s = -1`), and
`Θ_{k+1} = Θ_k - c_{k+2} (p_{k+1} - p_{k+2})` (`c_{k+1} (p_k - p_{k+1})` in 0-based `Fin`). -/
@[expose] def thetaSeq :
    ∀ {d : ℕ}, ℝ → (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → Fin (d + 1) → ℝ
  | 0, θ₁, _, _, _ => θ₁
  | d + 1, θ₁, p, c, k =>
      Fin.lastCases
        (thetaSeq θ₁ (fun j ↦ p j.castSucc) (fun j ↦ c j.castSucc) (Fin.last d) -
          c (Fin.last d).castSucc.succ *
            (p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ))
        (fun j ↦ thetaSeq θ₁ (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) j)
        k

@[simp] lemma thetaSeq_zero_level (θ₁ : ℝ) (p c : Fin 2 → ℝ) (k : Fin 1) :
    thetaSeq θ₁ p c k = θ₁ := rfl

lemma thetaSeq_zero {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) :
    thetaSeq θ₁ p c 0 = θ₁ := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Fin.castSucc_zero, thetaSeq, Fin.lastCases_castSucc]
      exact ih _ _

lemma thetaSeq_succ {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 3) → ℝ) (k : Fin (d + 1)) :
    thetaSeq θ₁ p c k.castSucc =
      thetaSeq θ₁ (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) k := by
  rw [thetaSeq, Fin.lastCases_castSucc]

lemma thetaSeq_step {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) (k : Fin d) :
    thetaSeq θ₁ p c k.succ =
      thetaSeq θ₁ p c k.castSucc -
        c k.castSucc.succ * (p k.castSucc.castSucc - p k.castSucc.succ) := by
  induction d with
  | zero => exact k.elim0
  | succ d ih =>
      refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · change thetaSeq θ₁ p c (Fin.last (d + 1)) =
          thetaSeq θ₁ p c (Fin.last d).castSucc - _
        rw [thetaSeq_succ, thetaSeq, Fin.lastCases_last]
      · simp only [Fin.succ_castSucc]
        rw [thetaSeq_succ, thetaSeq_succ]
        exact ih (fun i ↦ p i.castSucc) (fun i ↦ c i.castSucc) j

private lemma sflRdtInnerB_shift {d : ℕ} (p : Fin (d + 3) → ℝ) (i : Fin d) :
    sflRdtInnerB p i.succ = sflRdtInnerB (fun j ↦ p j.castSucc) i := by
  change ProbabilityTheory.sflRdtB p (Fin.rev i.succ).castSucc =
    ProbabilityTheory.sflRdtB (fun j ↦ p j.castSucc) (Fin.rev i).castSucc
  rw [Fin.rev_succ, ProbabilityTheory.sflRdtB_def, ProbabilityTheory.sflRdtB_def]
  rfl

private lemma sflRdtInnerExp_shift {d : ℕ} (c : Fin (d + 3) → ℝ) (i : Fin d) :
    sflRdtInnerExp c i.succ = sflRdtInnerExp (fun j ↦ c j.castSucc) i := by
  change c (Fin.rev i.succ).castSucc.succ = c ((Fin.rev i).castSucc.succ).castSucc
  rw [Fin.rev_succ]
  rfl

private lemma sflRdtInnerExp_zero_eq {d : ℕ} (c : Fin (d + 3) → ℝ) :
    sflRdtInnerExp c 0 = c (Fin.last d).castSucc.succ := by
  change c (Fin.rev (0 : Fin (d + 1))).castSucc.succ = c (Fin.last d).castSucc.succ
  rw [Fin.rev_zero]

private lemma thetaSeq_eq_parisiThetaSeq_aux :
    ∀ {d : ℕ} (θ₁ : ℝ) {p c : Fin (d + 2) → ℝ},
      Antitone p →
      thetaSeq θ₁ p c (Fin.last d) =
        parisiThetaSeq θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)
  | 0, θ₁, _, _, _ => by simp [thetaSeq, parisiThetaSeq_zero]
  | d + 1, θ₁, p, c, hp => by
      let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hp' : Antitone p' := fun i j hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hb0_sq : sflRdtInnerB p 0 ^ 2 =
          p (Fin.last d).castSucc.castSucc - p (Fin.last d).castSucc.succ := by
        change ProbabilityTheory.sflRdtB p (Fin.rev (0 : Fin (d + 1))).castSucc ^ 2 = _
        rw [Fin.rev_zero, ProbabilityTheory.sflRdtB_def]
        exact Real.sq_sqrt (sub_nonneg.mpr (hp (Fin.castSucc_le_succ _)))
      have hb_eq : (fun i : Fin d ↦ sflRdtInnerB p i.succ) = sflRdtInnerB p' :=
        funext (sflRdtInnerB_shift p)
      have hc_eq : (fun i : Fin d ↦ sflRdtInnerExp c i.succ) = sflRdtInnerExp c' :=
        funext (sflRdtInnerExp_shift c)
      have ih := thetaSeq_eq_parisiThetaSeq_aux θ₁ (p := p') (c := c') hp'
      rw [parisiThetaSeq_succ, hb_eq, hc_eq, ← ih, sflRdtInnerExp_zero_eq c, hb0_sq]
      rw [thetaSeq, Fin.lastCases_last]

theorem thetaSeq_eq_parisiThetaSeq {d : ℕ} (θ₁ : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) :
    thetaSeq θ₁ p c (Fin.last d) =
      parisiThetaSeq θ₁ (sflRdtInnerB p) (sflRdtInnerExp c) :=
  thetaSeq_eq_parisiThetaSeq_aux θ₁ h.2.2.1

private lemma sum_log_thetaSeq_eq_aux :
    ∀ {d : ℕ} (θ₁ : ℝ) {p c : Fin (d + 2) → ℝ},
      Antitone p →
      (∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
          Real.log (thetaSeq θ₁ p c k.succ / thetaSeq θ₁ p c k.castSucc)) =
        parisiThetaLogSum θ₁ (sflRdtInnerB p) (sflRdtInnerExp c)
  | 0, θ₁, _, _, _ => by simp [parisiThetaLogSum_zero]
  | d + 1, θ₁, p, c, hp => by
      let p' : Fin (d + 2) → ℝ := fun i ↦ p i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hp' : Antitone p' := fun i j hij ↦ hp (Fin.castSucc_le_castSucc_iff.mpr hij)
      have hb_eq : (fun i : Fin d ↦ sflRdtInnerB p i.succ) = sflRdtInnerB p' :=
        funext (sflRdtInnerB_shift p)
      have hc_eq : (fun i : Fin d ↦ sflRdtInnerExp c i.succ) = sflRdtInnerExp c' :=
        funext (sflRdtInnerExp_shift c)
      have ih_seq := thetaSeq_eq_parisiThetaSeq_aux θ₁ (p := p') (c := c') hp'
      have full_seq := thetaSeq_eq_parisiThetaSeq_aux θ₁ (p := p) (c := c) hp
      have ih_log := sum_log_thetaSeq_eq_aux θ₁ (p := p') (c := c') hp'
      rw [parisiThetaLogSum_succ, hb_eq, hc_eq, sflRdtInnerExp_zero_eq c,
        ← ih_log, ← ih_seq, ← full_seq]
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      · rw [thetaSeq_succ]
        rfl
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : thetaSeq θ₁ p c k.castSucc.succ = thetaSeq θ₁ p' c' k.succ := by
          rw [Fin.succ_castSucc, thetaSeq_succ]
        have h2 : thetaSeq θ₁ p c k.castSucc.castSucc = thetaSeq θ₁ p' c' k.castSucc :=
          thetaSeq_succ θ₁ p c k.castSucc
        have h3 : c k.castSucc.castSucc.succ = c' k.castSucc.succ := by
          rw [Fin.succ_castSucc]
        rw [h1, h2, h3]

theorem sum_log_thetaSeq_eq_parisiThetaLogSum {d : ℕ} (θ₁ : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) :
    (∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
        Real.log (thetaSeq θ₁ p c k.succ / thetaSeq θ₁ p c k.castSucc)) =
      parisiThetaLogSum θ₁ (sflRdtInnerB p) (sflRdtInnerExp c) :=
  sum_log_thetaSeq_eq_aux θ₁ h.2.2.1

/-- Explicit smooth `Θ_k` closed-form representation of `barPsiRd` (`eq:prac29`, `eq:negprac29`). -/
@[expose] def barPsiRdTheta (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
      (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
    phiBin d q c - s * γSq -
    α * ((∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
        Real.log (thetaSeq (s * (2 * γSq)) p c k.succ /
          thetaSeq (s * (2 * γSq)) p c k.castSucc)) +
      p (Fin.castSucc (Fin.last d)) /
        (2 * thetaSeq (s * (2 * γSq)) p c (Fin.last d)))

lemma barPsiRdTheta_def (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    barPsiRdTheta α d p q c γSq s =
      (1 / 2 : ℝ) *
          (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
        phiBin d q c - s * γSq -
        α * ((∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
            Real.log (thetaSeq (s * (2 * γSq)) p c k.succ /
              thetaSeq (s * (2 * γSq)) p c k.castSucc)) +
          p (Fin.castSucc (Fin.last d)) /
            (2 * thetaSeq (s * (2 * γSq)) p c (Fin.last d))) := rfl

/-- Exact equality `barPsiRd = barPsiRdTheta` whenever `p` is antitone. -/
theorem barPsiRd_eq_thetaSeq {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (hp : Antitone p) (γSq s : ℝ) :
    barPsiRd α d p q c γSq s = barPsiRdTheta α d p q c γSq s := by
  rw [barPsiRd_def, sflRdtSphQuad_eq_add_phiSph, phiSph_def, barPsiRdTheta_def,
    ← sum_log_thetaSeq_eq_aux (s * (2 * γSq)) hp,
    ← thetaSeq_eq_parisiThetaSeq_aux (s * (2 * γSq)) hp]
  ring

/-- Stationarity of `barPsiRd` with respect to `γSq` is equivalent to stationarity of
`sflRdtSphQuad` (`eq:prac16`, `eq:negthmprac1eq1`). -/
theorem hasDerivAt_barPsiRd_gammaSq_iff (α : ℝ) (d : ℕ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) :
    HasDerivAt (fun γ ↦ barPsiRd α d p q c γ s) 0 γSq ↔
      HasDerivAt (fun γ ↦ sflRdtSphQuad α d p c γ s) 0 γSq := by
  let C : ℝ := (1 / 2 : ℝ) *
      (∑ k : Fin (d + 1), (p k.castSucc * q k.castSucc - p k.succ * q k.succ) * c k.succ) -
    phiBin d q c
  have hfn : (fun γ ↦ barPsiRd α d p q c γ s) = fun γ ↦ C - sflRdtSphQuad α d p c γ s := by
    ext γ; rw [barPsiRd_def]
  rw [hfn]
  constructor
  · intro h
    convert h.const_sub C using 1
    · ext γ; ring
    · ring
  · intro h
    convert h.const_sub C using 1
    ring

/-- Exact dependence of `thetaSeq` on perturbing inner coordinate `p (j.castSucc.succ)`. -/
theorem thetaSeq_update_p {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) (j : Fin d) (t : ℝ)
    (k : Fin (d + 1)) :
    thetaSeq θ₁ (Function.update p j.castSucc.succ t) c k =
      if k.1 ≤ j.1 then thetaSeq θ₁ p c k
      else if k.1 = j.1 + 1 then
        thetaSeq θ₁ p c k + c j.castSucc.succ * (t - p j.castSucc.succ)
      else
        thetaSeq θ₁ p c k + (c j.castSucc.succ - c j.succ.succ) * (t - p j.castSucc.succ) := by
  induction k using Fin.induction with
  | zero =>
      simp [thetaSeq_zero]
  | succ m ih =>
      rw [thetaSeq_step, thetaSeq_step, ih]
      simp only [Fin.val_castSucc, Fin.val_succ]
      by_cases hm1 : m.1 < j.1
      · have h1 : m.1 ≤ j.1 := hm1.le
        have h2 : m.1 + 1 ≤ j.1 := hm1
        have hne1 : m.castSucc.castSucc ≠ j.castSucc.succ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : m.castSucc.succ ≠ j.castSucc.succ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp only [h1, h2, ↓reduceIte, Function.update_of_ne hne1, Function.update_of_ne hne2]
      · by_cases hm2 : m.1 = j.1
        · have hmj : m = j := Fin.ext hm2
          subst hmj
          have h1 : m.1 ≤ m.1 := le_rfl
          have h2n : ¬ m.1 + 1 ≤ m.1 := by omega
          have hne1 : m.castSucc.castSucc ≠ m.castSucc.succ := by
            intro h; have := congrArg Fin.val h; simp at this
          simp only [h1, h2n, ↓reduceIte, Function.update_of_ne hne1, Function.update_self]
          ring
        · have hm_gt : j.1 < m.1 := lt_of_le_of_ne (not_lt.mp hm1) (Ne.symm hm2)
          have h1n : ¬ m.1 ≤ j.1 := by omega
          have h2n : ¬ m.1 + 1 ≤ j.1 := by omega
          have h2e : m.1 + 1 ≠ j.1 + 1 := by omega
          simp only [h1n, h2n, h2e, ↓reduceIte]
          by_cases hm3 : m.1 = j.1 + 1
          · have h1e : m.1 = j.1 + 1 := hm3
            have heq1 : m.castSucc.castSucc = j.castSucc.succ := Fin.ext (by simp [hm3])
            have hne2 : m.castSucc.succ ≠ j.castSucc.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hc_eq : c m.castSucc.succ = c j.succ.succ := congrArg c (Fin.ext (by simp [hm3]))
            simp only [h1e, ↓reduceIte, heq1, Function.update_self, Function.update_of_ne hne2,
              hc_eq]
            ring
          · have h1e : m.1 ≠ j.1 + 1 := hm3
            have hne1 : m.castSucc.castSucc ≠ j.castSucc.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            have hne2 : m.castSucc.succ ≠ j.castSucc.succ := by
              intro h; have := congrArg Fin.val h; simp at this; omega
            simp only [h1e, ↓reduceIte, Function.update_of_ne hne1, Function.update_of_ne hne2]
            ring

private lemma hasDerivAt_thetaSeq_update_p {d : ℕ} (θ₁ : ℝ) (p c : Fin (d + 2) → ℝ) (j : Fin d)
    (k : Fin (d + 1)) :
    HasDerivAt (fun t ↦ thetaSeq θ₁ (Function.update p j.castSucc.succ t) c k)
      (if k.1 ≤ j.1 then 0 else if k.1 = j.1 + 1 then c j.castSucc.succ
        else c j.castSucc.succ - c j.succ.succ)
      (p j.castSucc.succ) := by
  have hfn : (fun t ↦ thetaSeq θ₁ (Function.update p j.castSucc.succ t) c k) =
      if k.1 ≤ j.1 then fun _ ↦ thetaSeq θ₁ p c k
      else if k.1 = j.1 + 1 then
        fun t ↦ thetaSeq θ₁ p c k + c j.castSucc.succ * (t - p j.castSucc.succ)
      else
        fun t ↦ thetaSeq θ₁ p c k +
          (c j.castSucc.succ - c j.succ.succ) * (t - p j.castSucc.succ) := by
    ext t
    rw [thetaSeq_update_p]
    split_ifs <;> rfl
  rw [hfn]
  split_ifs
  · exact hasDerivAt_const _ _
  · simpa using (((hasDerivAt_id (p j.castSucc.succ)).sub_const
      (p j.castSucc.succ)).const_mul (c j.castSucc.succ)).const_add (thetaSeq θ₁ p c k)
  · simpa using (((hasDerivAt_id (p j.castSucc.succ)).sub_const
      (p j.castSucc.succ)).const_mul (c j.castSucc.succ - c j.succ.succ)).const_add
      (thetaSeq θ₁ p c k)

/-- Explicit `p_{j+1}` partial derivative value of `barPsiRd` in the smooth `Θ_k` region. -/
@[expose] def barPsiRdPDeriv (α : ℝ) {d : ℕ} (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ)
    (j : Fin d) : ℝ :=
  let θ₁ := s * (2 * γSq)
  ((c j.castSucc.succ - c j.succ.succ) / 2) *
    (α * (p (Fin.castSucc (Fin.last d)) / (thetaSeq θ₁ p c (Fin.last d)) ^ 2 +
      ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
        (p m.castSucc.castSucc - p m.castSucc.succ) /
          (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ)) -
      q j.castSucc.succ)

lemma barPsiRdPDeriv_def (α : ℝ) {d : ℕ} (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ) (j : Fin d) :
    barPsiRdPDeriv α p q c γSq s j =
      ((c j.castSucc.succ - c j.succ.succ) / 2) *
        (α * (p (Fin.castSucc (Fin.last d)) / (thetaSeq (s * (2 * γSq)) p c (Fin.last d)) ^ 2 +
          ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq (s * (2 * γSq)) p c m.castSucc *
                thetaSeq (s * (2 * γSq)) p c m.succ)) -
          q j.castSucc.succ) := rfl

/-- Exact `p_j` derivative formula for `barPsiRdTheta`:
`∂(barPsiRdTheta)/∂p_{j+1} = ((c_{j+1} - c_{j+2})/2) * (α * (p_r / Θ_r^2 + ... ) - q_{j+1})`. -/
theorem hasDerivAt_barPsiRdTheta_p {d : ℕ} (α : ℝ) (p q c : Fin (d + 2) → ℝ) (γSq s : ℝ)
    (j : Fin d) (hc : ∀ k : Fin d, c k.castSucc.succ ≠ 0) (hc_last : c (Fin.last (d + 1)) = 0)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (s * (2 * γSq)) p c k ≠ 0) :
    HasDerivAt (fun t ↦ barPsiRdTheta α d (Function.update p j.castSucc.succ t) q c γSq s)
      (barPsiRdPDeriv α p q c γSq s j) (p j.castSucc.succ) := by
  let θ₁ := s * (2 * γSq)
  let idx := j.castSucc.succ
  let q_deriv : ℝ := ((c j.succ.succ - c idx) / 2) * q idx
  dsimp only [barPsiRdPDeriv]
  have hbilin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
      (Function.update p idx t k.castSucc * q k.castSucc -
        Function.update p idx t k.succ * q k.succ) * c k.succ) q_deriv (p idx) := by
    have hterm (k : Fin (d + 1)) : HasDerivAt (fun t ↦
        (Function.update p idx t k.castSucc * q k.castSucc -
          Function.update p idx t k.succ * q k.succ) * c k.succ)
        (((if k.castSucc = idx then q k.castSucc else 0) -
          (if k.succ = idx then q k.succ else 0)) * c k.succ) (p idx) := by
      have hk1 : HasDerivAt (fun t ↦ Function.update p idx t k.castSucc)
          (if k.castSucc = idx then 1 else 0) (p idx) := by
        by_cases h : k.castSucc = idx
        · simp only [h, ↓reduceIte, Function.update_self]; exact hasDerivAt_id _
        · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const _ _
      have hk2 : HasDerivAt (fun t ↦ Function.update p idx t k.succ)
          (if k.succ = idx then 1 else 0) (p idx) := by
        by_cases h : k.succ = idx
        · simp only [h, ↓reduceIte, Function.update_self]; exact hasDerivAt_id _
        · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const _ _
      have h1 := hk1.mul_const (q k.castSucc)
      have h2 := hk2.mul_const (q k.succ)
      convert (h1.sub h2).mul_const (c k.succ) using 1
      split_ifs <;> ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
    convert hsum.const_mul (1 / 2 : ℝ) using 1
    have hsum_eval : ∑ k : Fin (d + 1),
        (((if k.castSucc = idx then q k.castSucc else 0) -
          (if k.succ = idx then q k.succ else 0)) * c k.succ) =
        (c j.succ.succ - c idx) * q idx := by
      have hs1 : ∑ k : Fin (d + 1),
          (if k.castSucc = idx then q k.castSucc else 0) * c k.succ = q idx * c j.succ.succ := by
        rw [Finset.sum_eq_single j.succ]
        · have heq : (j.succ : Fin (d + 1)).castSucc = idx := rfl
          simp [heq]
        · intro k _ hk
          have hne : k.castSucc ≠ idx := by
            intro h; apply hk; exact Fin.ext (by have := congrArg Fin.val h; simpa [idx] using this)
          simp [hne]
        · simp
      have hs2 : ∑ k : Fin (d + 1), (if k.succ = idx then q k.succ else 0) * c k.succ =
          q idx * c idx := by
        rw [Finset.sum_eq_single j.castSucc]
        · have heq : (j.castSucc : Fin (d + 1)).succ = idx := rfl
          simp [heq]
        · intro k _ hk
          have hne : k.succ ≠ idx := by
            intro h; apply hk; exact Fin.ext (by have := congrArg Fin.val h; simpa [idx] using this)
          simp [hne]
        · simp
      simp_rw [sub_mul, Finset.sum_sub_distrib, hs1, hs2]
      ring
    rw [hsum_eval]
    dsimp only [q_deriv]
    ring
  have hlog_term (k : Fin d) :
      HasDerivAt (fun t ↦ -(2 * c k.castSucc.succ)⁻¹ *
          Real.log (thetaSeq θ₁ (Function.update p idx t) c k.succ /
            thetaSeq θ₁ (Function.update p idx t) c k.castSucc))
        (-(2 * c k.castSucc.succ)⁻¹ *
          ((if k.1 + 1 ≤ j.1 then 0 else if k.1 + 1 = j.1 + 1 then c idx
              else c idx - c j.succ.succ) / thetaSeq θ₁ p c k.succ -
            (if k.1 ≤ j.1 then 0 else if k.1 = j.1 + 1 then c idx
              else c idx - c j.succ.succ) / thetaSeq θ₁ p c k.castSucc))
        (p idx) := by
    have hnum := hasDerivAt_thetaSeq_update_p θ₁ p c j k.succ
    have hden := hasDerivAt_thetaSeq_update_p θ₁ p c j k.castSucc
    have hnum_val :
        thetaSeq θ₁ (Function.update p idx (p idx)) c k.succ = thetaSeq θ₁ p c k.succ := by
      simp [Function.update_eq_self]
    have hden_val : thetaSeq θ₁ (Function.update p idx (p idx)) c k.castSucc =
        thetaSeq θ₁ p c k.castSucc := by
      simp [Function.update_eq_self]
    have hdiv_pos_ne : thetaSeq θ₁ (Function.update p idx (p idx)) c k.succ /
        thetaSeq θ₁ (Function.update p idx (p idx)) c k.castSucc ≠ 0 := by
      rw [hnum_val, hden_val]
      exact div_ne_zero (htheta _) (htheta _)
    have hdiv := (hnum.div hden (by rw [hden_val]; exact htheta _)).log hdiv_pos_ne
    dsimp only [Pi.div_apply] at hdiv
    refine (hdiv.const_mul (-(2 * c k.castSucc.succ)⁻¹)).congr_deriv ?_
    rw [hnum_val, hden_val]
    have hks : (k.succ : Fin (d + 1)).1 = k.1 + 1 := rfl
    have hkc : (k.castSucc : Fin (d + 1)).1 = k.1 := rfl
    rw [hks, hkc]
    have ht1 : thetaSeq θ₁ p c k.succ ≠ 0 := htheta k.succ
    have ht0 : thetaSeq θ₁ p c k.castSucc ≠ 0 := htheta k.castSucc
    dsimp only [idx]
    field_simp [ht1, ht0]
  have hlast : HasDerivAt (fun t ↦
      Function.update p idx t (Fin.castSucc (Fin.last d)) /
        (2 * thetaSeq θ₁ (Function.update p idx t) c (Fin.last d)))
      (if j.1 + 1 = d then -(c idx * p (Fin.castSucc (Fin.last d))) /
          (2 * thetaSeq θ₁ p c (Fin.last d) ^ 2) + 1 / (2 * thetaSeq θ₁ p c (Fin.last d))
        else -((c idx - c j.succ.succ) * p (Fin.castSucc (Fin.last d))) /
          (2 * thetaSeq θ₁ p c (Fin.last d) ^ 2))
      (p idx) := by
    have hp_d : HasDerivAt (fun t ↦ Function.update p idx t (Fin.castSucc (Fin.last d)))
        (if j.1 + 1 = d then 1 else 0) (p idx) := by
      by_cases h : j.1 + 1 = d
      · have heq : Fin.castSucc (Fin.last d) = idx := Fin.ext (by simp [idx, h])
        simp only [h, ↓reduceIte, heq, Function.update_self]
        exact hasDerivAt_id _
      · have hne : Fin.castSucc (Fin.last d) ≠ idx := by
          intro h0; apply h; have := congrArg Fin.val h0; simpa [idx] using this.symm
        simp only [h, ↓reduceIte, Function.update_of_ne hne]
        exact hasDerivAt_const _ _
    have hth_d := hasDerivAt_thetaSeq_update_p θ₁ p c j (Fin.last d)
    have hth_val : thetaSeq θ₁ (Function.update p idx (p idx)) c (Fin.last d) =
        thetaSeq θ₁ p c (Fin.last d) := by simp [Function.update_eq_self]
    have hp_val : Function.update p idx (p idx) (Fin.castSucc (Fin.last d)) =
        p (Fin.castSucc (Fin.last d)) := by simp [Function.update_eq_self]
    have h2th := (hth_d.const_mul (2 : ℝ))
    have hq_div := hp_d.div h2th (by rw [hth_val]; exact mul_ne_zero two_ne_zero (htheta _))
    refine hq_div.congr_deriv ?_
    rw [hth_val, hp_val]
    have hfl : (Fin.last d : Fin (d + 1)).1 = d := rfl
    have hj_not_le : ¬ d ≤ j.1 := by omega
    rw [hfl]
    by_cases hd : j.1 + 1 = d
    · simp only [hd, hj_not_le, ↓reduceIte]
      have ht := htheta (Fin.last d)
      field_simp [ht]
      ring
    · have hd' : d ≠ j.1 + 1 := Ne.symm hd
      simp only [hd, hd', hj_not_le, ↓reduceIte]
      have ht := htheta (Fin.last d)
      field_simp [ht]
      ring
  have hsphere := ((HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hlog_term k).add
    hlast).const_mul α
  have hfull := ((hbilin.sub (hasDerivAt_const _ (phiBin d q c))).sub
    (hasDerivAt_const _ (s * γSq))).sub hsphere
  have hfn_eq : (fun t ↦ barPsiRdTheta α d (Function.update p idx t) q c γSq s) =
      fun t ↦ (1 / 2 : ℝ) * ∑ k : Fin (d + 1),
          (Function.update p idx t k.castSucc * q k.castSucc -
            Function.update p idx t k.succ * q k.succ) * c k.succ -
        phiBin d q c - s * γSq -
        α * ((∑ k : Fin d, -(2 * c k.castSucc.succ)⁻¹ *
            Real.log (thetaSeq θ₁ (Function.update p idx t) c k.succ /
              thetaSeq θ₁ (Function.update p idx t) c k.castSucc)) +
          Function.update p idx t (Fin.castSucc (Fin.last d)) /
            (2 * thetaSeq θ₁ (Function.update p idx t) c (Fin.last d))) := by
    ext t; rw [barPsiRdTheta_def]
  rw [hfn_eq]
  convert hfull using 1
  have hterm_simp (k : Fin d) :
      -(2 * c k.castSucc.succ)⁻¹ *
        ((if k.1 + 1 ≤ j.1 then 0 else if k.1 + 1 = j.1 + 1 then c idx
            else c idx - c j.succ.succ) / thetaSeq θ₁ p c k.succ -
          (if k.1 ≤ j.1 then 0 else if k.1 = j.1 + 1 then c idx
            else c idx - c j.succ.succ) / thetaSeq θ₁ p c k.castSucc) =
      if k.1 < j.1 then 0
      else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
      else if k.1 = j.1 + 1 then
        c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
          (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
      else -((c idx - c j.succ.succ) / 2) *
          ((p k.castSucc.castSucc - p k.castSucc.succ) /
            (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ)) := by
    by_cases hlt : k.1 < j.1
    · have h1 : k.1 + 1 ≤ j.1 := hlt
      have h2 : k.1 ≤ j.1 := hlt.le
      simp [hlt, h1, h2]
    · by_cases heq : k.1 = j.1
      · have hkj : k = j := Fin.ext heq
        subst hkj
        have h1n : ¬ k.1 + 1 ≤ k.1 := by omega
        have h2 : k.1 ≤ k.1 := le_rfl
        have hck : c k.castSucc.succ = c idx := rfl
        simp only [h1n, h2, lt_irrefl, ↓reduceIte, hck]
        have hci := hc k
        rw [← hck]
        field_simp [hci]
        ring
      · have hgt : j.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have h1n : ¬ k.1 + 1 ≤ j.1 := by omega
        have h1e : k.1 + 1 ≠ j.1 + 1 := by omega
        have h2n : ¬ k.1 ≤ j.1 := by omega
        simp only [h1n, h1e, h2n, hlt, heq, ↓reduceIte]
        by_cases heq1 : k.1 = j.1 + 1
        · simp only [heq1, ↓reduceIte]
          have hck := hc k
          have ht0 : thetaSeq θ₁ p c k.castSucc ≠ 0 := htheta k.castSucc
          have ht1 : thetaSeq θ₁ p c k.succ ≠ 0 := htheta k.succ
          field_simp [hck, ht0, ht1]
          ring
        · simp only [heq1, ↓reduceIte]
          have hstep := thetaSeq_step θ₁ p c k
          have hp_sub : p k.castSucc.castSucc - p k.castSucc.succ =
              (thetaSeq θ₁ p c k.castSucc - thetaSeq θ₁ p c k.succ) / c k.castSucc.succ := by
            have hck := hc k
            field_simp [hck]
            linarith
          rw [hp_sub]
          have hck := hc k
          have ht0 : thetaSeq θ₁ p c k.castSucc ≠ 0 := htheta k.castSucc
          have ht1 : thetaSeq θ₁ p c k.succ ≠ 0 := htheta k.succ
          field_simp [hck, ht0, ht1]
  simp_rw [hterm_simp]
  have hj_succ_split :
      (∑ k : Fin d,
        if k.1 < j.1 then (0 : ℝ)
        else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
        else if k.1 = j.1 + 1 then
          c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
            (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
        else -((c idx - c j.succ.succ) / 2) *
            ((p k.castSucc.castSucc - p k.castSucc.succ) /
              (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) +
      (if j.1 + 1 = d then -(c idx * p (Fin.castSucc (Fin.last d))) /
          (2 * thetaSeq θ₁ p c (Fin.last d) ^ 2) + 1 / (2 * thetaSeq θ₁ p c (Fin.last d))
        else -((c idx - c j.succ.succ) * p (Fin.castSucc (Fin.last d))) /
          (2 * thetaSeq θ₁ p c (Fin.last d) ^ 2)) =
      -((c idx - c j.succ.succ) / 2) *
        (p (Fin.castSucc (Fin.last d)) / thetaSeq θ₁ p c (Fin.last d) ^ 2 +
          ∑ m ∈ Finset.univ.filter (fun m : Fin d ↦ j < m),
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ)) := by
    rw [Finset.sum_filter]
    by_cases hd : j.1 + 1 = d
    · have hcj_last : j.succ.succ = Fin.last (d + 1) := Fin.ext (by simp [hd])
      have hc0 : c j.succ.succ = 0 := hcj_last ▸ hc_last
      have hjs_last : j.succ = Fin.last d := Fin.ext (by simp [hd])
      have hsum_lhs : (∑ k : Fin d,
          if k.1 < j.1 then (0 : ℝ)
          else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
          else if k.1 = j.1 + 1 then
            c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
              (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
          else -((c idx - c j.succ.succ) / 2) *
              ((p k.castSucc.castSucc - p k.castSucc.succ) /
                (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) =
          -(1 / (2 * thetaSeq θ₁ p c (Fin.last d))) := by
        rw [Finset.sum_eq_single j]
        · simp [hjs_last]
        · intro k _ hkj
          have hklt : k.1 < j.1 := lt_of_le_of_ne (by omega) (fun h ↦ hkj (Fin.ext h))
          simp [hklt]
        · simp
      have hsum_rhs : (∑ m : Fin d, if j < m then
          (p m.castSucc.castSucc - p m.castSucc.succ) /
            (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hnot : ¬ j < m := by
          intro hlt; have : j.1 < m.1 := hlt; omega
        simp [hnot]
      rw [hsum_lhs, hsum_rhs]
      simp only [hd, ↓reduceIte, hc0, sub_zero, add_zero]
      ring
    · have hj1_lt : j.1 + 1 < d := lt_of_le_of_ne j.isLt hd
      let j₁ : Fin d := ⟨j.1 + 1, hj1_lt⟩
      have hne_jj₁ : j ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this
      let A : ℝ := 1 / (2 * thetaSeq θ₁ p c j.succ)
      have hzero_shift : ∑ k : Fin d,
          (if k = j then A else if k = j₁ then -A else 0) = 0 := by
        have h1 : ∑ k : Fin d, (if k = j then A else 0) = A := by simp
        have h2 : ∑ k : Fin d, (if k = j₁ then -A else 0) = -A := by simp
        have hcomb : (fun k : Fin d ↦ (if k = j then A else if k = j₁ then -A else 0)) =
            fun k ↦ (if k = j then A else 0) + (if k = j₁ then -A else 0) := by
          ext k
          by_cases hkj : k = j
          · subst hkj; simp [hne_jj₁]
          · by_cases hkj1 : k = j₁
            · subst hkj1; simp [hne_jj₁.symm]
            · simp [hkj, hkj1]
        rw [hcomb, Finset.sum_add_distrib, h1, h2, add_neg_eq_zero]
      have hsum_match : (∑ k : Fin d,
          if k.1 < j.1 then (0 : ℝ)
          else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
          else if k.1 = j.1 + 1 then
            c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
              (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
          else -((c idx - c j.succ.succ) / 2) *
              ((p k.castSucc.castSucc - p k.castSucc.succ) /
                (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) =
          ∑ m : Fin d, if j < m then
            -((c idx - c j.succ.succ) / 2) *
              ((p m.castSucc.castSucc - p m.castSucc.succ) /
                (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ))
          else 0 := by
        have hlhs_add :
            (∑ k : Fin d,
              if k.1 < j.1 then (0 : ℝ)
              else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
              else if k.1 = j.1 + 1 then
                c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
                  (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
              else -((c idx - c j.succ.succ) / 2) *
                  ((p k.castSucc.castSucc - p k.castSucc.succ) /
                    (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) =
            (∑ k : Fin d,
              if k.1 < j.1 then (0 : ℝ)
              else if k.1 = j.1 then -(1 / (2 * thetaSeq θ₁ p c k.succ))
              else if k.1 = j.1 + 1 then
                c idx / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.castSucc) -
                  (c idx - c j.succ.succ) / (2 * c k.castSucc.succ * thetaSeq θ₁ p c k.succ)
              else -((c idx - c j.succ.succ) / 2) *
                  ((p k.castSucc.castSucc - p k.castSucc.succ) /
                    (thetaSeq θ₁ p c k.castSucc * thetaSeq θ₁ p c k.succ))) +
              ∑ k : Fin d, (if k = j then A else if k = j₁ then -A else 0) := by
          rw [hzero_shift, add_zero]
        rw [hlhs_add, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hlt : k.1 < j.1
        · have hkj : k ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
          have hkj1 : k ≠ j₁ := fun h ↦ by have := congrArg Fin.val h; simp [j₁] at this; omega
          have hnot : ¬ j < k := fun h ↦ lt_asymm h hlt
          simp [hlt, hkj, hkj1, hnot]
        · by_cases heq : k = j
          · subst heq
            simp [A]
          · by_cases heq1 : k = j₁
            · subst heq1
              have hval1 : j₁.1 = j.1 + 1 := rfl
              have hgt : j < j₁ := by change j.1 < j.1 + 1; omega
              have hj1_cast : j₁.castSucc = j.succ := Fin.ext rfl
              have hj1_c : j₁.castSucc.succ = j.succ.succ := Fin.ext rfl
              simp only [hval1, hne_jj₁.symm, ↓reduceIte, hgt]
              have hlt1 : ¬ j.1 + 1 < j.1 := by omega
              have hne1 : j.1 + 1 ≠ j.1 := by omega
              simp only [hlt1, hne1, ↓reduceIte]
              have hstep := thetaSeq_step θ₁ p c j₁
              have hp_sub : p j₁.castSucc.castSucc - p j₁.castSucc.succ =
                  (thetaSeq θ₁ p c j₁.castSucc - thetaSeq θ₁ p c j₁.succ) /
                    c j₁.castSucc.succ := by
                have hcj₁ := hc j₁
                field_simp [hcj₁]
                linarith
              rw [hp_sub, hj1_c, hj1_cast]
              have hc_next : c j.succ.succ ≠ 0 := by rw [← hj1_c]; exact hc j₁
              have ht0 : thetaSeq θ₁ p c j.succ ≠ 0 := htheta j.succ
              have ht1 : thetaSeq θ₁ p c j₁.succ ≠ 0 := htheta j₁.succ
              dsimp only [A]
              field_simp [hc_next, ht0, ht1]
              ring
            · have hlt' : ¬ k.1 < j.1 := hlt
              have hne' : k.1 ≠ j.1 := fun h ↦ heq (Fin.ext h)
              have hne1' : k.1 ≠ j.1 + 1 := fun h ↦ heq1 (Fin.ext (by simp [j₁, h]))
              have hgt_val : j.1 < k.1 := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne')
              have hgt : j < k := hgt_val
              simp only [hlt', hne', hne1', heq, heq1, ↓reduceIte, hgt]
              ring
      rw [hsum_match]
      simp only [hd, ↓reduceIte]
      have hpull : (∑ m : Fin d, if j < m then
            -((c idx - c j.succ.succ) / 2) *
              ((p m.castSucc.castSucc - p m.castSucc.succ) /
                (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ)) else 0) =
          -((c idx - c j.succ.succ) / 2) * ∑ m : Fin d, if j < m then
            (p m.castSucc.castSucc - p m.castSucc.succ) /
              (thetaSeq θ₁ p c m.castSucc * thetaSeq θ₁ p c m.succ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        split_ifs <;> ring
      rw [hpull]
      ring
  rw [hj_succ_split]
  dsimp only [q_deriv]
  ring

private lemma antitone_update_p {d : ℕ} {p : Fin (d + 2) → ℝ} (hp : Antitone p) (j : Fin d)
    {t : ℝ} (ht_lo : p j.succ.succ ≤ t) (ht_hi : t ≤ p j.castSucc.castSucc) :
    Antitone (Function.update p j.castSucc.succ t) := by
  let idx := j.castSucc.succ
  intro a b hab
  by_cases ha : a = idx <;> by_cases hb : b = idx
  · subst ha hb; exact le_rfl
  · subst ha
    rw [Function.update_self, Function.update_of_ne hb]
    have hlt : j.castSucc.succ < b := lt_of_le_of_ne hab (Ne.symm hb)
    have hle_next : j.succ.succ ≤ b := Fin.le_def.mpr (Nat.succ_le_of_lt hlt)
    exact (hp hle_next).trans ht_lo
  · subst hb
    rw [Function.update_of_ne ha, Function.update_self]
    have hlt : a < j.castSucc.succ := lt_of_le_of_ne hab ha
    have hle_prev : a ≤ j.castSucc.castSucc := Fin.le_castSucc_iff.mpr hlt
    exact ht_hi.trans (hp hle_prev)
  · rw [Function.update_of_ne ha, Function.update_of_ne hb]
    exact hp hab

/-- Exact `p_j` derivative of `barPsiRd` at any strictly interior overlap coordinate
`p (j.succ.succ) < p (j.castSucc.succ) < p (j.castSucc.castSucc)`. -/
theorem hasDerivAt_barPsiRd_p {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (hlo : p j.succ.succ < p j.castSucc.succ)
    (hhi : p j.castSucc.succ < p j.castSucc.castSucc)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (s * (2 * γSq)) p c k ≠ 0) :
    HasDerivAt (fun t ↦ barPsiRd α d (Function.update p j.castSucc.succ t) q c γSq s)
      (barPsiRdPDeriv α p q c γSq s j) (p j.castSucc.succ) := by
  let idx := j.castSucc.succ
  have hev : (fun t ↦ barPsiRd α d (Function.update p idx t) q c γSq s) =ᶠ[𝓝 (p idx)]
      fun t ↦ barPsiRdTheta α d (Function.update p idx t) q c γSq s := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with t ht
    exact barPsiRd_eq_thetaSeq α (antitone_update_p h.2.2.1 j ht.1.le ht.2.le) γSq s
  exact (hasDerivAt_barPsiRdTheta_p α p q c γSq s j (fun k ↦ (h.c_inner_pos k).ne')
    h.2.2.2.2.2.2.2.1 htheta).congr_of_eventuallyEq hev

/-- One-sided interval derivative of `barPsiRd` with respect to `p (j.castSucc.succ)` on the
admissible monotone interval `[p (j.succ.succ), p (j.castSucc.castSucc)]` (including boundaries). -/
theorem hasDerivWithinAt_barPsiRd_p {d : ℕ} (α : ℝ) {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (γSq s : ℝ) (j : Fin d)
    (htheta : ∀ k : Fin (d + 1), thetaSeq (s * (2 * γSq)) p c k ≠ 0) :
    HasDerivWithinAt (fun t ↦ barPsiRd α d (Function.update p j.castSucc.succ t) q c γSq s)
      (barPsiRdPDeriv α p q c γSq s j)
      (Icc (p j.succ.succ) (p j.castSucc.castSucc))
      (p j.castSucc.succ) := by
  let idx := j.castSucc.succ
  have heq_on : Set.EqOn
      (fun t ↦ barPsiRd α d (Function.update p idx t) q c γSq s)
      (fun t ↦ barPsiRdTheta α d (Function.update p idx t) q c γSq s)
      (Icc (p j.succ.succ) (p j.castSucc.castSucc)) := by
    intro t ht
    exact barPsiRd_eq_thetaSeq α (antitone_update_p h.2.2.1 j ht.1 ht.2) γSq s
  have hmem : p idx ∈ Icc (p j.succ.succ) (p j.castSucc.castSucc) :=
    ⟨h.2.2.1 (Fin.succ_le_succ_iff.mpr (Fin.castSucc_le_succ j)),
      h.2.2.1 (Fin.castSucc_le_succ j.castSucc)⟩
  exact ((hasDerivAt_barPsiRdTheta_p α p q c γSq s j (fun k ↦ (h.c_inner_pos k).ne')
    h.2.2.2.2.2.2.2.1 htheta).hasDerivWithinAt).congr heq_on (heq_on hmem)

end Papers.arxiv_2312_00071


