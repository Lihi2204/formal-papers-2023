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

public import Papers.arxiv_2312_00071.DualConvergence

import Mathlib.Analysis.Calculus.Deriv.Abs
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Binary Cascade Operators, Log-Partition Potential, and Overlap Continuity

Under standard Lean axioms, this module develops the single-coordinate binary Parisi cascade
operators, Gibbs weights, Lipschitz bounds, `[0, 1]` overlap bounds, and parameter continuity
shared across the derivative, positive/negative Hopfield, and overlap modules of Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`):

1. **Single-coordinate binary operators (`eq:thm3eq6`, `eq:rthlev2genanal7bb1`, `eq:thm3eq3b1`,
   `eq:ovlpeq1`)**: `barXOpt`, `zetaBinSeq`, `phiOpBin`, `phiOpBinLevel`, `ovlpPKernel`, and
   `ovlpPFormula`.
2. **Positivity, Lipschitz log-potential `wBinSeq`, and uniform Gibbs-weight domination**:
   `zetaBinSeq_pos_cont_bound`, `one_le_zetaBinSeq`, `wBinSeq_eq_parisiCascadeSeq`,
   `phiBin_eq_integral_wBinSeq`, `wBinSeq_lipschitzWith`, and `gibbsWeightBin_le_exp`.
3. **Normalization and `[0, 1]` bounds**: `phiOpBin_const_mul`, `phiOpBin_norm`,
   `zero_le_ovlpPFormula`, and `ovlpPFormula_le_one`.
4. **Sequential parameter continuity**: `tendsto_zetaBinSeq_of_tendsto`,
   `tendsto_phiOpBin_barXOpt_of_tendsto`, `tendsto_ovlpPKernel_of_tendsto`,
   `tendsto_ovlpPFormula_of_tendsto`, and `continuousOn_ovlpPFormula_update_q`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Single-coordinate binary cascade definitions (`eq:rthlev2genanal7bb1`–`eq:ovlpeq1`) -/

/-- Optimal single-coordinate binary spin `x̄_1 = sign(h_comb)` (`eq:thm3eq6`). -/
@[expose] def barXOpt (h_comb : ℝ) : ℝ := SignType.sign h_comb

@[simp] lemma barXOpt_def (h_comb : ℝ) : barXOpt h_comb = (SignType.sign h_comb : ℝ) := rfl

lemma abs_barXOpt_le_one (h_comb : ℝ) : |barXOpt h_comb| ≤ 1 := by
  rw [barXOpt_def]; cases SignType.sign h_comb <;> simp

lemma measurable_barXOpt : Measurable barXOpt := by
  have hfn : barXOpt = fun h : ℝ ↦ if 0 < h then (1 : ℝ) else if h < 0 then -1 else 0 := by
    ext h; rw [barXOpt_def]
    rcases lt_trichotomy 0 h with hp | rfl | hn
    · simp [hp, sign_pos hp]
    · simp
    · simp [not_lt_of_gt hn, hn, sign_neg hn]
  rw [hfn]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const)

lemma continuousAt_barXOpt {h : ℝ} (hh : h ≠ 0) : ContinuousAt barXOpt h := by
  have hfn : barXOpt =ᶠ[𝓝 h] fun _ ↦ barXOpt h := by
    rcases lt_or_gt_of_ne hh with hn | hp
    · filter_upwards [Iio_mem_nhds hn] with x hx
      simp [barXOpt_def, sign_neg hn, sign_neg (mem_Iio.mp hx)]
    · filter_upwards [Ioi_mem_nhds hp] with x hx
      simp [barXOpt_def, sign_pos hp, sign_pos (mem_Ioi.mp hx)]
  exact continuousAt_const.congr hfn.symm

lemma hasDerivAt_abs_barXOpt {h : ℝ} (hh : h ≠ 0) : HasDerivAt (|·|) (barXOpt h) h :=
  hasDerivAt_abs hh

/-- Single-coordinate binary cascade partition sequence `ζ^{(bin)}` (`eq:rthlev2genanal7bb1`). -/
@[expose] def zetaBinSeq : ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → ℝ
  | 0, _, c, h_comb => Real.exp (c 0 * |h_comb|)
  | d + 1, q, c, h_comb => ∫ z : ℝ,
      (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1)

lemma zetaBinSeq_zero (q c : Fin 2 → ℝ) (h_comb : ℝ) :
    zetaBinSeq 0 q c h_comb = Real.exp (c 0 * |h_comb|) := rfl

lemma zetaBinSeq_succ (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) :
    zetaBinSeq (d + 1) q c h_comb = ∫ z : ℝ,
      (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1) :=
  rfl

/-- Binary single-coordinate level expectation operator `Φ_{U}^{(bin)}` (`eq:thm3eq3b1`). -/
@[expose] def phiOpBin : ∀ (d : ℕ), (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → ℝ → (ℝ → ℝ) → ℝ
  | 0, _, _, h_comb, F => F h_comb
  | d + 1, q, c, h_comb, F => ∫ z : ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h_comb) *
        phiOpBin d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1)

lemma phiOpBin_zero (q c : Fin 2 → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) :
    phiOpBin 0 q c h_comb F = F h_comb := rfl

lemma phiOpBin_succ (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) :
    phiOpBin (d + 1) q c h_comb F = ∫ z : ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h_comb) *
        phiOpBin d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z) F ∂(gaussianReal 0 1) := rfl

/-- Single-step level-`(d+1)` binary Gibbs expectation operator `Φ_{U_{d+2}}^{(bin)}(F)`. -/
@[expose] def phiOpBinLevel (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ z : ℝ, ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
      (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
      zetaBinSeq (d + 1) q c h_comb) *
    F (h_comb + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1)

lemma phiOpBinLevel_def (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) :
    phiOpBinLevel d q c h_comb F = ∫ z : ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h_comb) *
      F (h_comb + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1) := rfl

lemma phiOpBin_succ_eq_level (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) (F : ℝ → ℝ) :
    phiOpBin (d + 1) q c h_comb F =
      phiOpBinLevel d q c h_comb (fun y ↦ phiOpBin d (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) y F) := rfl

/-- Recursive inner kernel for `ovlpPFormula` (`eq:ovlpeq1`, `hopflrdt.tex:1580–1586`). -/
@[expose] def ovlpPKernel : ∀ {d : ℕ}, (Fin (d + 2) → ℝ) → (Fin (d + 2) → ℝ) → Fin d → ℝ → ℝ
  | 0, _, _, j, _ => Fin.elim0 j
  | d + 1, q, c, j, h_comb => Fin.lastCases ((phiOpBin (d + 1) q c h_comb barXOpt) ^ 2)
      (fun i : Fin d ↦ ∫ z : ℝ,
        ((zetaBinSeq d (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
            (h_comb + sflCk q (Fin.last d).castSucc * z)) ^
          (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
          zetaBinSeq (d + 1) q c h_comb) *
          ovlpPKernel (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i
            (h_comb + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1)) j

lemma ovlpPKernel_last (d : ℕ) (q c : Fin (d + 3) → ℝ) (h_comb : ℝ) :
    ovlpPKernel q c (Fin.last d) h_comb = (phiOpBin (d + 1) q c h_comb barXOpt) ^ 2 := by
  rw [ovlpPKernel, Fin.lastCases_last]

lemma ovlpPKernel_castSucc_eq_level (d : ℕ) (q c : Fin (d + 3) → ℝ) (i : Fin d) (h_comb : ℝ) :
    ovlpPKernel q c i.castSucc h_comb =
      phiOpBinLevel d q c h_comb
        (ovlpPKernel (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i) := by
  rw [ovlpPKernel, Fin.lastCases_castSucc, phiOpBinLevel_def]

/-- Asymptotic binary overlap formula `p̂_{j+2}` (`eq:ovlpeq1`, `hopflrdt.tex:1580–1586`). -/
@[expose] def ovlpPFormula (d : ℕ) (q c : Fin (d + 2) → ℝ) (j : Fin d) : ℝ :=
  ∫ z_out : ℝ, ovlpPKernel q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1)

lemma ovlpPFormula_def (d : ℕ) (q c : Fin (d + 2) → ℝ) (j : Fin d) :
    ovlpPFormula d q c j =
      ∫ z_out : ℝ, ovlpPKernel q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1) := rfl

/-! ### 2. Positivity, exponential growth, Lipschitz log-potential `wBinSeq`, and Gibbs weights -/

lemma integrable_exp_mul_abs_gaussianReal (t : ℝ) :
    Integrable (fun u : ℝ ↦ Real.exp (t * |u|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).mono'
    (by fun_prop) (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; linarith [Real.exp_pos (-t * u)]
  · rw [abs_of_nonpos hu, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * u)]

lemma zetaBinSeq_rpow_integrable {d : ℕ} {q' c' : Fin (d + 2) → ℝ}
    (hcont' : Continuous (zetaBinSeq d q' c')) (hpos' : ∀ h, 0 < zetaBinSeq d q' c' h)
    {A' B' m : ℝ} (hB'_nn : 0 ≤ B') (hm_pos : 0 < m)
    (hle' : ∀ h, zetaBinSeq d q' c' h ≤ Real.exp (A' + B' * |h|)) (a h : ℝ) :
    Integrable (fun z : ℝ ↦ (zetaBinSeq d q' c' (h + a * z)) ^ m) (gaussianReal 0 1) ∧
      ∀ z : ℝ, (zetaBinSeq d q' c' (h + a * z)) ^ m ≤
        Real.exp (m * A' + m * B' * |h|) * Real.exp ((m * B' * |a|) * |z|) := by
  have hpt (z : ℝ) : (zetaBinSeq d q' c' (h + a * z)) ^ m ≤
      Real.exp (m * A' + m * B' * |h|) * Real.exp ((m * B' * |a|) * |z|) := by
    have h1 : (zetaBinSeq d q' c' (h + a * z)) ^ m ≤ (Real.exp (A' + B' * |h + a * z|)) ^ m :=
      Real.rpow_le_rpow (hpos' _).le (hle' _) hm_pos.le
    rw [← Real.exp_mul] at h1; refine h1.trans ?_; rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have htri : |h + a * z| ≤ |h| + |a| * |z| := (abs_add_le h (a * z)).trans_eq (by rw [abs_mul])
    nlinarith [mul_nonneg hm_pos.le hB'_nn]
  have hm_cont : Continuous (fun z : ℝ ↦ (zetaBinSeq d q' c' (h + a * z)) ^ m) :=
    (hcont'.comp (by fun_prop)).rpow_const (fun _ ↦ Or.inl (hpos' _).ne')
  refine ⟨((integrable_exp_mul_abs_gaussianReal (m * B' * |a|)).const_mul
    (Real.exp (m * A' + m * B' * |h|))).mono' hm_cont.aestronglyMeasurable
    (ae_of_all _ fun z ↦ ?_), hpt⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos' _) _)]; exact hpt z

lemma zetaBinSeq_pos_cont_bound :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ),
      Continuous (zetaBinSeq d q c) ∧ (∀ h : ℝ, 0 < zetaBinSeq d q c h) ∧
      ∃ A B : ℝ, 0 ≤ B ∧ ∀ h : ℝ, zetaBinSeq d q c h ≤ Real.exp (A + B * |h|)
  | 0, q, c, hc0, _ => by
      have hfn : zetaBinSeq 0 q c = fun h ↦ Real.exp (c 0 * |h|) := funext (zetaBinSeq_zero q c)
      refine ⟨by rw [hfn]; fun_prop, fun h ↦ by rw [zetaBinSeq_zero]; exact Real.exp_pos _,
        0, c 0, hc0.le, fun h ↦ by rw [zetaBinSeq_zero, zero_add]⟩
  | d + 1, q, c, hc0, hc_in => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      obtain ⟨hcont', hpos', A', B', hB'_nn, hle'⟩ :=
        zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)
      set m : ℝ := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
      have hm_pos : 0 < m := by
        have hden : 0 < c (Fin.last d).castSucc.castSucc := by
          cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
        exact div_pos (hc_in (Fin.last d)) hden
      set a : ℝ := sflCk q (Fin.last d).castSucc
      have hstep (h : ℝ) := zetaBinSeq_rpow_integrable hcont' hpos' hB'_nn hm_pos hle' a h
      have hcont : Continuous (zetaBinSeq (d + 1) q c) := by
        refine continuous_iff_continuousAt.mpr fun h₀ ↦ ?_
        have h_lim : Continuous (fun h : Set.Ioo (h₀ - 1) (h₀ + 1) ↦
            ∫ z : ℝ, (zetaBinSeq d q' c' (h.1 + a * z)) ^ m ∂(gaussianReal 0 1)) := by
          refine MeasureTheory.continuous_of_dominated
            (bound := fun z : ℝ ↦ Real.exp (m * A' + m * B' * (|h₀| + 1)) *
              Real.exp ((m * B' * |a|) * |z|))
            (fun h ↦ ((hcont'.comp (by fun_prop)).rpow_const
              (fun _ ↦ Or.inl (hpos' _).ne')).aestronglyMeasurable)
            (fun h ↦ ae_of_all _ fun z ↦ ?_)
            ((integrable_exp_mul_abs_gaussianReal (m * B' * |a|)).const_mul _)
            (ae_of_all _ fun z ↦
              (hcont'.comp (continuous_subtype_val.add continuous_const)).rpow_const
                (fun _ ↦ Or.inl (hpos' _).ne'))
          rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos (hpos' _) _)]
          refine ((hstep h.1).2 z).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
            (Real.exp_pos _).le)
          have hsub : |h.1 - h₀| ≤ 1 := abs_le.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
          have hh : |h.1| ≤ |h₀| + 1 := by linarith [abs_sub_abs_le_abs_sub h.1 h₀]
          nlinarith [mul_nonneg hm_pos.le hB'_nn]
        have hfn_res : (Set.Ioo (h₀ - 1) (h₀ + 1)).domRestrict (zetaBinSeq (d + 1) q c) =
            fun h : Set.Ioo (h₀ - 1) (h₀ + 1) ↦
              ∫ z : ℝ, (zetaBinSeq d q' c' (h.1 + a * z)) ^ m ∂(gaussianReal 0 1) :=
          funext fun h ↦ zetaBinSeq_succ d q c h.1
        exact (continuousOn_iff_continuous_domRestrict.mpr (hfn_res ▸ h_lim)).continuousAt
          (Ioo_mem_nhds (by linarith) (by linarith))
      have hpos : ∀ h : ℝ, 0 < zetaBinSeq (d + 1) q c h := fun h ↦ by
        rw [zetaBinSeq_succ]
        have hzp (z : ℝ) : 0 < (zetaBinSeq d q' c' (h + a * z)) ^ m :=
          Real.rpow_pos_of_pos (hpos' _) _
        rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (hzp z).le) (hstep h).1,
          show Function.support (fun z : ℝ ↦ (zetaBinSeq d q' c' (h + a * z)) ^ m) = Set.univ
            from by ext z; simp [(hzp z).ne'], measure_univ]
        exact zero_lt_one
      set I : ℝ := ∫ z : ℝ, Real.exp ((m * B' * |a|) * |z|) ∂(gaussianReal 0 1)
      have hI_ge : 1 ≤ I :=
        (by rw [integral_const, probReal_univ, one_smul] :
          (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)).trans_le
          (integral_mono (integrable_const _) (integrable_exp_mul_abs_gaussianReal _)
            fun _ ↦ Real.one_le_exp (by positivity))
      refine ⟨hcont, hpos, m * A' + Real.log I, m * B', mul_nonneg hm_pos.le hB'_nn, fun h ↦ ?_⟩
      calc zetaBinSeq (d + 1) q c h
          ≤ ∫ z : ℝ, Real.exp (m * A' + m * B' * |h|) * Real.exp ((m * B' * |a|) * |z|)
              ∂(gaussianReal 0 1) := by
            rw [zetaBinSeq_succ]; exact integral_mono (hstep h).1
              ((integrable_exp_mul_abs_gaussianReal _).const_mul _) (hstep h).2
        _ = Real.exp (m * A' + m * B' * |h|) * I := integral_const_mul _ _
        _ = Real.exp ((m * A' + Real.log I) + m * B' * |h|) := by
            conv_lhs => rw [← Real.exp_log (by linarith : 0 < I)]
            rw [← Real.exp_add]; ring_nf

lemma zetaBinSeq_step_integrable {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ) :
    Integrable (fun z : ℝ ↦ (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h + sflCk q (Fin.last d).castSucc * z)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc))
      (gaussianReal 0 1) := by
  obtain ⟨hc', hp', _, _, hB', hl'⟩ := zetaBinSeq_pos_cont_bound d (fun i ↦ q i.castSucc)
    (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc)
  have hden : 0 < c (Fin.last d).castSucc.castSucc := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
  exact (zetaBinSeq_rpow_integrable hc' hp' hB' (div_pos (hc_in (Fin.last d)) hden) hl' _ h).1

lemma one_le_zetaBinSeq :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (h : ℝ), 1 ≤ zetaBinSeq d q c h
  | 0, q, c, hc0, _, h => by
      rw [zetaBinSeq_zero]; exact Real.one_le_exp (mul_nonneg hc0.le (abs_nonneg _))
  | d + 1, q, c, hc0, hc_in, h => by
      have ih (y : ℝ) := one_le_zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        hc0 (fun k ↦ hc_in k.castSucc) y
      have hden : 0 < c (Fin.last d).castSucc.castSucc := by
        cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
      have hm_nn : 0 ≤ c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc :=
        (div_pos (hc_in (Fin.last d)) hden).le
      rw [zetaBinSeq_succ]
      calc (1 : ℝ) = ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) := by
            rw [integral_const, probReal_univ, one_smul]
        _ ≤ ∫ z : ℝ, (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
              (h + sflCk q (Fin.last d).castSucc * z)) ^
              (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc)
              ∂(gaussianReal 0 1) :=
            integral_mono (integrable_const 1) (zetaBinSeq_step_integrable q c hc0 hc_in h)
              fun z ↦ Real.one_le_rpow (ih _) hm_nn

/-- Log-partition binary potential `w_d(h) = c_d⁻¹ * log(ζ_d^{(bin)}(h))`. -/
@[expose] def wBinSeq (d : ℕ) (q c : Fin (d + 2) → ℝ) (h : ℝ) : ℝ :=
  (c (Fin.last d).castSucc)⁻¹ * Real.log (zetaBinSeq d q c h)

lemma wBinSeq_def (d : ℕ) (q c : Fin (d + 2) → ℝ) (h : ℝ) :
    wBinSeq d q c h = (c (Fin.last d).castSucc)⁻¹ * Real.log (zetaBinSeq d q c h) := rfl

lemma wBinSeq_zero (q c : Fin 2 → ℝ) (hc0 : c 0 ≠ 0) (h : ℝ) : wBinSeq 0 q c h = |h| := by
  rw [wBinSeq_def, zetaBinSeq_zero, Real.log_exp]
  change (c 0)⁻¹ * (c 0 * |h|) = |h|
  rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]

lemma wBinSeq_nonneg {d : ℕ} {q c : Fin (d + 2) → ℝ} (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (h : ℝ) : 0 ≤ wBinSeq d q c h := by
  have hc_pos : 0 < c (Fin.last d).castSucc := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d')
  exact mul_nonneg (inv_nonneg.mpr hc_pos.le)
    (Real.log_nonneg (one_le_zetaBinSeq d q c hc0 hc_in h))

lemma wBinSeq_succ (d : ℕ) (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ) :
    wBinSeq (d + 1) q c h = parisiLogMoment (gaussianReal 0 1) (c (Fin.last d).succ.castSucc)
      (fun z ↦ wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
        (h + sflCk q (Fin.last d).castSucc * z)) := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
    cases d with | zero => simpa using hc0.ne' | succ d' => exact (hc_in (Fin.last d').castSucc).ne'
  have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hrew (z : ℝ) :
      Real.exp (c (Fin.last d).succ.castSucc *
        wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) =
      (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) := by
    rw [wBinSeq_def, show c' (Fin.last d).castSucc = c (Fin.last d).castSucc.castSucc from rfl,
      Real.rpow_def_of_pos (hzp _)]
    congr 1; field_simp [hc_in_ne]
  rw [wBinSeq_def, parisiLogMoment_def,
    show (Fin.last (d + 1) : Fin (d + 2)).castSucc = (Fin.last d).succ.castSucc from rfl,
    zetaBinSeq_succ]
  congr 1; congr 1
  exact integral_congr_ae (ae_of_all _ fun z ↦ (hrew z).symm)

lemma wBinSeq_eq_parisiCascadeSeq :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (h : ℝ),
      wBinSeq d q c h = parisiCascadeSeq (fun _ : Fin d ↦ gaussianReal 0 1) (sflRdtInnerExp c)
        (fun v ↦ |h + ∑ l : Fin d, sflCk q (Fin.rev l).castSucc * v l|)
  | 0, q, c, hc0, _, h => by
      simp [wBinSeq_zero q c hc0.ne', parisiCascadeSeq_zero]
  | d + 1, q, c, hc0, hc_in, h => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have ih (z : ℝ) := wBinSeq_eq_parisiCascadeSeq d q' c' hc0 (fun k ↦ hc_in k.castSucc)
        (h + sflCk q (Fin.last d).castSucc * z)
      rw [wBinSeq_succ d q c hc0 hc_in h, parisiCascadeSeq_succ,
        show sflRdtInnerExp c 0 = c (Fin.last d).succ.castSucc from by
          change c (Fin.rev (0 : Fin (d + 1))).castSucc.succ = _; rw [Fin.rev_zero]; rfl]
      congr 1; ext z; rw [ih z]
      have hce : (fun i : Fin d ↦ sflRdtInnerExp c i.succ) = sflRdtInnerExp c' := by
        ext i; change c (Fin.rev i.succ).castSucc.succ = c ((Fin.rev i).castSucc.succ).castSucc
        rw [Fin.rev_succ]; rfl
      rw [hce]; congr 1; ext v; congr 1
      rw [Fin.sum_univ_succ, Fin.cons_zero, show (Fin.rev (0 : Fin (d + 1))).castSucc =
        (Fin.last d).castSucc from by rw [Fin.rev_zero]]
      have htail : ∑ i : Fin d, sflCk q (Fin.rev i.succ).castSucc *
            (Fin.cons (α := fun _ : Fin (d + 1) ↦ ℝ) z v i.succ) =
          ∑ l : Fin d, sflCk q' (Fin.rev l).castSucc * v l := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.cons_succ, Fin.rev_succ]; rfl
      rw [htail]; ring

lemma phiBin_eq_integral_wBinSeq {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) :
    phiBin d q c =
      ∫ z_out : ℝ, wBinSeq d q c (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1) := by
  rw [phiBin_def]; refine integral_congr_ae (ae_of_all _ fun z_out ↦ ?_)
  exact (wBinSeq_eq_parisiCascadeSeq d q c hc0 hc_in (sflCk q (Fin.last d) * z_out)).symm

lemma wBinSeq_continuous {d : ℕ} {q c : Fin (d + 2) → ℝ} (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) : Continuous (wBinSeq d q c) :=
  continuous_const.mul ((zetaBinSeq_pos_cont_bound d q c hc0 hc_in).1.log
    fun h ↦ ((zetaBinSeq_pos_cont_bound d q c hc0 hc_in).2.1 h).ne')

lemma wBinSeq_lipschitzWith :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ),
      LipschitzWith 1 (wBinSeq d q c)
  | 0, q, c, hc0, _ => by
      have hfn : wBinSeq 0 q c = fun h ↦ |h| := funext (wBinSeq_zero q c hc0.ne')
      rw [hfn, LipschitzWith]; intro x y
      simpa [edist_dist, Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  | d + 1, q, c, hc0, hc_in => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have ih := wBinSeq_lipschitzWith d q' c' hc0 (fun k ↦ hc_in k.castSucc)
      have hc_out : 0 < c (Fin.last d).succ.castSucc := hc_in (Fin.last d)
      have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
      have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
        cases d with
        | zero => simpa using hc0.ne'
        | succ d' => exact (hc_in (Fin.last d').castSucc).ne'
      have hrpow (x z : ℝ) : (zetaBinSeq d q' c' (x + sflCk q (Fin.last d).castSucc * z)) ^
          (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) =
          Real.exp (c (Fin.last d).succ.castSucc *
            wBinSeq d q' c' (x + sflCk q (Fin.last d).castSucc * z)) := by
        rw [wBinSeq_def, show c' (Fin.last d).castSucc = c (Fin.last d).castSucc.castSucc from rfl,
          Real.rpow_def_of_pos (hzp' _)]
        congr 1; field_simp [hc_in_ne]
      have hint (x : ℝ) : Integrable (fun z : ℝ ↦
          Real.exp (c (Fin.last d).succ.castSucc *
            wBinSeq d q' c' (x + sflCk q (Fin.last d).castSucc * z))) (gaussianReal 0 1) :=
        (zetaBinSeq_step_integrable q c hc0 hc_in x).congr (ae_of_all _ fun z ↦ hrpow x z)
      have hle_pt (x y : ℝ) : wBinSeq (d + 1) q c x ≤ wBinSeq (d + 1) q c y + |x - y| := by
        have hstep (z : ℝ) : wBinSeq d q' c' (x + sflCk q (Fin.last d).castSucc * z) ≤
            wBinSeq d q' c' (y + sflCk q (Fin.last d).castSucc * z) + |x - y| := by
          have hl := ih.dist_le_mul (x + sflCk q (Fin.last d).castSucc * z)
            (y + sflCk q (Fin.last d).castSucc * z)
          simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
          rw [show x + sflCk q (Fin.last d).castSucc * z -
            (y + sflCk q (Fin.last d).castSucc * z) = x - y by ring] at hl
          linarith [(abs_le.mp hl).2]
        have hint_rhs : Integrable (fun z : ℝ ↦ Real.exp (c (Fin.last d).succ.castSucc *
            (wBinSeq d q' c' (y + sflCk q (Fin.last d).castSucc * z) + |x - y|)))
            (gaussianReal 0 1) :=
          ((hint y).mul_const (Real.exp (c (Fin.last d).succ.castSucc * |x - y|))).congr
            (ae_of_all _ fun z ↦ by dsimp only; rw [← Real.exp_add]; congr 1; ring)
        have hmono := parisiLogMoment_mono_ae hc_out (ae_of_all _ hstep) (hint x) hint_rhs
        rw [parisiLogMoment_add_const hc_out.ne' (hint y),
          ← wBinSeq_succ d q c hc0 hc_in x, ← wBinSeq_succ d q c hc0 hc_in y] at hmono
        exact hmono
      rw [lipschitzWith_iff_dist_le_mul]; intro x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hle_pt y x, abs_sub_comm y x], by linarith [hle_pt x y]⟩

lemma abs_wBinSeq_sub_le {d : ℕ} {q c : Fin (d + 2) → ℝ} (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (x y : ℝ) :
    |wBinSeq d q c x - wBinSeq d q c y| ≤ |x - y| := by
  simpa [Real.dist_eq] using (wBinSeq_lipschitzWith d q c hc0 hc_in).dist_le_mul x y

lemma wBinSeq_le_add_abs :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {C_hi A_hi : ℝ} (_ : 0 < C_hi) (_ : 0 ≤ A_hi)
      (_ : ∀ k : Fin d, c k.castSucc.succ ≤ C_hi)
      (_ : ∀ k : Fin d, |sflCk q k.castSucc| ≤ A_hi) (h : ℝ),
      wBinSeq d q c h ≤
        (d : ℝ) * parisiLogMoment (gaussianReal 0 1) C_hi (fun z ↦ A_hi * |z|) + |h|
  | 0, q, c, hc0, _, _, _, _, _, _, _, h => by
      rw [wBinSeq_zero q c hc0.ne']; simp
  | d + 1, q, c, hc0, hc_in, C_hi, A_hi, hC_pos, hA_nn, hc_le, ha_le, h => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      have hc_out : 0 < c (Fin.last d).succ.castSucc := hc_in (Fin.last d)
      have hc_out_le : c (Fin.last d).succ.castSucc ≤ C_hi := hc_le (Fin.last d)
      have ha_out_le : |sflCk q (Fin.last d).castSucc| ≤ A_hi := ha_le (Fin.last d)
      have ih := wBinSeq_le_add_abs d q' c' hc0 (fun (k : Fin d) ↦ hc_in k.castSucc) hC_pos hA_nn
        (fun k ↦ hc_le k.castSucc) (fun k ↦ ha_le k.castSucc) 0
      rw [abs_zero, add_zero] at ih
      have hlip_h : wBinSeq (d + 1) q c h ≤ wBinSeq (d + 1) q c 0 + |h| := by
        have h1 := abs_wBinSeq_sub_le (q := q) (c := c) hc0 hc_in h 0
        rw [sub_zero] at h1
        linarith [(abs_le.mp h1).2]
      have hlip_z (z : ℝ) :
          wBinSeq d q' c' (0 + sflCk q (Fin.last d).castSucc * z) ≤
            A_hi * |z| + wBinSeq d q' c' 0 := by
        have h1 := abs_wBinSeq_sub_le (q := q') (c := c') hc0 (fun (k : Fin d) ↦ hc_in k.castSucc)
          (0 + sflCk q (Fin.last d).castSucc * z) 0
        rw [zero_add, sub_zero, abs_mul] at h1
        have h2 : |sflCk q (Fin.last d).castSucc| * |z| ≤ A_hi * |z| :=
          mul_le_mul_of_nonneg_right ha_out_le (abs_nonneg z)
        rw [zero_add]
        linarith [(abs_le.mp h1).2]
      have hint_w : Integrable (fun z : ℝ ↦ Real.exp (c (Fin.last d).succ.castSucc *
          wBinSeq d q' c' (0 + sflCk q (Fin.last d).castSucc * z))) (gaussianReal 0 1) := by
        refine ((integrable_exp_mul_abs_gaussianReal
            (c (Fin.last d).succ.castSucc * A_hi)).const_mul
          (Real.exp (c (Fin.last d).succ.castSucc * wBinSeq d q' c' 0))).mono' ?_ ?_
        · exact (Real.continuous_exp.measurable.comp (measurable_const.mul
            ((wBinSeq_continuous (q := q') (c := c') hc0
              (fun (k : Fin d) ↦ hc_in k.castSucc)).measurable.comp
              (by fun_prop)))).aestronglyMeasurable
        · refine ae_of_all _ fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hlip_z z, hc_out.le])
      have hint_A (t : ℝ) : Integrable (fun z : ℝ ↦ Real.exp (t * (A_hi * |z|)))
          (gaussianReal 0 1) := by
        convert integrable_exp_mul_abs_gaussianReal (t * A_hi) using 3; ring
      have hint_add : Integrable (fun z : ℝ ↦ Real.exp (c (Fin.last d).succ.castSucc *
          (A_hi * |z| + wBinSeq d q' c' 0))) (gaussianReal 0 1) := by
        simpa [mul_add, Real.exp_add] using (hint_A (c (Fin.last d).succ.castSucc)).mul_const _
      have h0_le : wBinSeq (d + 1) q c 0 ≤
          wBinSeq d q' c' 0 + parisiLogMoment (gaussianReal 0 1) C_hi (fun z ↦ A_hi * |z|) := by
        calc wBinSeq (d + 1) q c 0
            = parisiLogMoment (gaussianReal 0 1) (c (Fin.last d).succ.castSucc)
                (fun z ↦ wBinSeq d q' c' (0 + sflCk q (Fin.last d).castSucc * z)) :=
              wBinSeq_succ d q c hc0 hc_in 0
          _ ≤ parisiLogMoment (gaussianReal 0 1) (c (Fin.last d).succ.castSucc)
                (fun z ↦ A_hi * |z| + wBinSeq d q' c' 0) :=
              parisiLogMoment_mono_ae hc_out (ae_of_all _ hlip_z) hint_w hint_add
          _ = wBinSeq d q' c' 0 + parisiLogMoment (gaussianReal 0 1)
                (c (Fin.last d).succ.castSucc) (fun z ↦ A_hi * |z|) := by
              rw [parisiLogMoment_add_const hc_out.ne' (hint_A _)]; ring
          _ ≤ wBinSeq d q' c' 0 +
                parisiLogMoment (gaussianReal 0 1) C_hi (fun z ↦ A_hi * |z|) :=
              add_le_add le_rfl (parisiLogMoment_mono_exponent hc_out hc_out_le (hint_A _)
                (hint_A _))
      have hcast : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := Nat.cast_succ d
      rw [hcast]; linarith

/-- Single-level binary Gibbs transition density `ρ_{d+1}(h, z)` on `gaussianReal 0 1`. -/
@[expose] def gibbsWeightBin (d : ℕ) (q c : Fin (d + 3) → ℝ) (h z : ℝ) : ℝ :=
  (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
      (h + sflCk q (Fin.last d).castSucc * z)) ^
    (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
  zetaBinSeq (d + 1) q c h

lemma gibbsWeightBin_def (d : ℕ) (q c : Fin (d + 3) → ℝ) (h z : ℝ) :
    gibbsWeightBin d q c h z =
      (zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
      zetaBinSeq (d + 1) q c h := rfl

lemma gibbsWeightBin_nonneg {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h z : ℝ) :
    0 ≤ gibbsWeightBin d q c h z := by
  have hz' := (zetaBinSeq_pos_cont_bound d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
    hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hz := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h
  exact div_nonneg (Real.rpow_nonneg (hz' _).le _) hz.le

lemma gibbsWeightBin_integral_eq_one {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h : ℝ) :
    ∫ z : ℝ, gibbsWeightBin d q c h z ∂(gaussianReal 0 1) = 1 := by
  simp only [gibbsWeightBin, integral_div]
  rw [← zetaBinSeq_succ d q c h,
    div_self ((zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h).ne']

lemma gibbsWeightBin_eq_wBinSeq {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) (h z : ℝ) :
    gibbsWeightBin d q c h z =
      Real.exp (c (Fin.last d).succ.castSucc *
        (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h + sflCk q (Fin.last d).castSucc * z) -
          wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) h)) /
      ∫ w : ℝ, Real.exp (c (Fin.last d).succ.castSucc *
        (wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h + sflCk q (Fin.last d).castSucc * w) -
          wBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) h)) ∂(gaussianReal 0 1) := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hc_in_ne : c (Fin.last d).castSucc.castSucc ≠ 0 := by
    cases d with | zero => simpa using hc0.ne' | succ d' => exact (hc_in (Fin.last d').castSucc).ne'
  have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hrpow (x : ℝ) : (zetaBinSeq d q' c' x) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) =
      Real.exp (c (Fin.last d).succ.castSucc * wBinSeq d q' c' x) := by
    rw [wBinSeq_def, show c' (Fin.last d).castSucc = c (Fin.last d).castSucc.castSucc from rfl,
      Real.rpow_def_of_pos (hzp' _)]
    congr 1; field_simp [hc_in_ne]
  have hscale : ∀ x : ℝ,
      Real.exp (c (Fin.last d).succ.castSucc * (wBinSeq d q' c' x - wBinSeq d q' c' h)) =
      Real.exp (-(c (Fin.last d).succ.castSucc * wBinSeq d q' c' h)) *
        Real.exp (c (Fin.last d).succ.castSucc * wBinSeq d q' c' x) := fun x ↦ by
    rw [← Real.exp_add]; congr 1; ring
  have hne : Real.exp (-(c (Fin.last d).succ.castSucc * wBinSeq d q' c' h)) ≠ 0 :=
    Real.exp_ne_zero _
  have hden : (∫ w : ℝ, Real.exp (c (Fin.last d).succ.castSucc *
      (wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * w) - wBinSeq d q' c' h))
      ∂(gaussianReal 0 1)) =
      Real.exp (-(c (Fin.last d).succ.castSucc * wBinSeq d q' c' h)) *
        ∫ w : ℝ, Real.exp (c (Fin.last d).succ.castSucc *
          wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * w)) ∂(gaussianReal 0 1) := by
    simp_rw [hscale, integral_const_mul]
  rw [gibbsWeightBin, zetaBinSeq_succ, hden, hscale]
  change (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
    (∫ x : ℝ, (zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * x)) ^
      (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) ∂(gaussianReal 0 1)) = _
  simp_rw [hrpow]
  rw [mul_div_mul_left _ _ hne]

lemma gibbsWeightBin_le_exp {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ)
    {C_hi A_hi : ℝ} (hC : c (Fin.last d).succ.castSucc ≤ C_hi)
    (hA : |sflCk q (Fin.last d).castSucc| ≤ A_hi) (h z : ℝ) :
    gibbsWeightBin d q c h z ≤
      (∫ w : ℝ, Real.exp (-(C_hi * A_hi) * |w|) ∂(gaussianReal 0 1))⁻¹ *
        Real.exp ((C_hi * A_hi) * |z|) := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hc_out : 0 < c (Fin.last d).succ.castSucc := hc_in (Fin.last d)
  have hA_nn : 0 ≤ A_hi := le_trans (abs_nonneg _) hA
  have hdiff (w : ℝ) : |wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * w) -
      wBinSeq d q' c' h| ≤ A_hi * |w| := by
    have h1 := abs_wBinSeq_sub_le (q := q') (c := c') hc0 (fun (k : Fin d) ↦ hc_in k.castSucc)
      (h + sflCk q (Fin.last d).castSucc * w) h
    rw [add_sub_cancel_left, abs_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hA (abs_nonneg w))
  have hnum : Real.exp (c (Fin.last d).succ.castSucc *
      (wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z) - wBinSeq d q' c' h)) ≤
      Real.exp ((C_hi * A_hi) * |z|) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hdiff z)).2
    have h2 : c (Fin.last d).succ.castSucc * (A_hi * |z|) ≤ (C_hi * A_hi) * |z| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA_nn) (abs_nonneg z)
    nlinarith [hc_out.le]
  have hint_lo : Integrable (fun w : ℝ ↦ Real.exp (-(C_hi * A_hi) * |w|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal (-(C_hi * A_hi))
  have hint_hi : Integrable (fun w : ℝ ↦ Real.exp (c (Fin.last d).succ.castSucc *
      (wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * w) - wBinSeq d q' c' h)))
      (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_gaussianReal (C_hi * A_hi))).mono' ?_ ?_
    · exact (Real.continuous_exp.measurable.comp (measurable_const.mul
        (((wBinSeq_continuous (q := q') (c := c') hc0
          (fun (k : Fin d) ↦ hc_in k.castSucc)).measurable.comp (by fun_prop)).sub
          measurable_const))).aestronglyMeasurable
    · refine ae_of_all _ fun w ↦ ?_
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      have h1 := (abs_le.mp (hdiff w)).2
      have h2 : c (Fin.last d).succ.castSucc * (A_hi * |w|) ≤ (C_hi * A_hi) * |w| := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA_nn) (abs_nonneg w)
      nlinarith [hc_out.le]
  have hden_ge : ∫ w : ℝ, Real.exp (-(C_hi * A_hi) * |w|) ∂(gaussianReal 0 1) ≤
      ∫ w : ℝ, Real.exp (c (Fin.last d).succ.castSucc *
        (wBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * w) - wBinSeq d q' c' h))
        ∂(gaussianReal 0 1) := by
    refine integral_mono hint_lo hint_hi fun w ↦ Real.exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (hdiff w)).1
    have h2 : c (Fin.last d).succ.castSucc * (A_hi * |w|) ≤ (C_hi * A_hi) * |w| := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hA_nn) (abs_nonneg w)
    nlinarith [hc_out.le]
  have hden_lo_pos : 0 < ∫ w : ℝ, Real.exp (-(C_hi * A_hi) * |w|) ∂(gaussianReal 0 1) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le) hint_lo,
      show Function.support (fun w : ℝ ↦ Real.exp (-(C_hi * A_hi) * |w|)) = Set.univ from by
        ext w; simp [(Real.exp_pos _).ne'], measure_univ]
    exact zero_lt_one
  rw [gibbsWeightBin_eq_wBinSeq q c hc0 hc_in, div_eq_mul_inv, mul_comm]
  exact mul_le_mul (inv_anti₀ hden_lo_pos hden_ge) hnum (Real.exp_pos _).le (by positivity)

/-! ### 3. Scaling, normalization, and `[0, 1]` overlap bounds -/

/-- Scaling linearity of `phiOpBin`. -/
theorem phiOpBin_const_mul :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (h_comb a : ℝ) (F : ℝ → ℝ),
      phiOpBin d q c h_comb (fun x ↦ a * F x) = a * phiOpBin d q c h_comb F
  | 0, _, _, _, _, _ => rfl
  | d + 1, q, c, h_comb, a, F => by
      rw [phiOpBin_succ, phiOpBin_succ]
      simp_rw [phiOpBin_const_mul d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) _ a F,
        mul_left_comm _ a, integral_const_mul]

/-- Normalization `Φ_{U}^{(bin)}(1) = 1`. -/
theorem phiOpBin_norm :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (h_comb : ℝ), phiOpBin d q c h_comb (fun _ ↦ 1) = 1
  | 0, _, _, _, _, _ => rfl
  | d + 1, q, c, hc0, hc_in, h_comb => by
      rw [phiOpBin_succ]
      simp_rw [phiOpBin_norm d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc) hc0
        (fun k ↦ hc_in k.castSucc), mul_one, integral_div]
      rw [← zetaBinSeq_succ d q c h_comb,
        div_self ((zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h_comb).ne']

lemma phiOpBin_step_meas_bounds {d : ℕ} (q c : Fin (d + 3) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {g : ℝ → ℝ} (hgm : Measurable g)
    {lo hi : ℝ} (hbd : ∀ x, lo ≤ g x ∧ g x ≤ hi) :
    let F : ℝ → ℝ := fun h ↦ ∫ z : ℝ,
      ((zetaBinSeq d (fun i ↦ q i.castSucc) (fun i ↦ c i.castSucc)
          (h + sflCk q (Fin.last d).castSucc * z)) ^
        (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
        zetaBinSeq (d + 1) q c h) * g (h + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1)
    Measurable F ∧ ∀ h, lo ≤ F h ∧ F h ≤ hi := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hzc := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).1
  have hzp := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hZc := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).1
  have hZp := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1
  set m : ℝ := c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc
  set a : ℝ := sflCk q (Fin.last d).castSucc
  let w : ℝ → ℝ → ℝ := fun h z ↦ (zetaBinSeq d q' c' (h + a * z)) ^ m / zetaBinSeq (d + 1) q c h
  have hw_meas : Measurable (Function.uncurry w) :=
    ((hzc.measurable.comp (by fun_prop)).pow_const _).div (hZc.measurable.comp measurable_fst)
  refine ⟨(hw_meas.mul
      (hgm.comp (by fun_prop))).stronglyMeasurable.integral_prod_right.measurable, fun h ↦ ?_⟩
  have hw_nn (z : ℝ) : 0 ≤ w h z := div_nonneg (Real.rpow_nonneg (hzp _).le _) (hZp h).le
  have hw_int : Integrable (w h) (gaussianReal 0 1) :=
    (zetaBinSeq_step_integrable q c hc0 hc_in h).div_const _
  have hw_sum : ∫ z : ℝ, w h z ∂(gaussianReal 0 1) = 1 := by
    simp only [w, integral_div]; rw [← zetaBinSeq_succ d q c h, div_self (hZp h).ne']
  have hint : Integrable (fun z ↦ w h z * g (h + a * z)) (gaussianReal 0 1) := by
    refine (hw_int.const_mul (max |lo| |hi|)).mono' (((hw_meas.comp
      (measurable_const.prodMk measurable_id)).mul (hgm.comp (by fun_prop))).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hab : |g (h + a * z)| ≤ max |lo| |hi| :=
      abs_le.mpr ⟨by linarith [(hbd (h + a * z)).1, neg_abs_le lo, le_max_left |lo| |hi|],
        by linarith [(hbd (h + a * z)).2, le_abs_self hi, le_max_right |lo| |hi|]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn z), mul_comm (max |lo| |hi|)]
    exact mul_le_mul_of_nonneg_left hab (hw_nn z)
  refine ⟨?_, ?_⟩
  · calc lo = ∫ z : ℝ, lo * w h z ∂(gaussianReal 0 1) := by
          rw [integral_const_mul, hw_sum, mul_one]
      _ ≤ ∫ z : ℝ, w h z * g (h + a * z) ∂(gaussianReal 0 1) :=
          integral_mono (hw_int.const_mul lo) hint fun z ↦ by
            rw [mul_comm lo]; exact mul_le_mul_of_nonneg_left (hbd _).1 (hw_nn z)
  · calc ∫ z : ℝ, w h z * g (h + a * z) ∂(gaussianReal 0 1)
        ≤ ∫ z : ℝ, hi * w h z ∂(gaussianReal 0 1) :=
          integral_mono hint (hw_int.const_mul hi) fun z ↦ by
            rw [mul_comm hi]; exact mul_le_mul_of_nonneg_left (hbd _).2 (hw_nn z)
      _ = hi := by rw [integral_const_mul, hw_sum, mul_one]

lemma phiOpBin_meas_bounds :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {F : ℝ → ℝ} (_ : Measurable F) {lo hi : ℝ} (_ : ∀ x, lo ≤ F x ∧ F x ≤ hi),
      Measurable (fun h ↦ phiOpBin d q c h F) ∧
        ∀ h, lo ≤ phiOpBin d q c h F ∧ phiOpBin d q c h F ≤ hi
  | 0, _, _, _, _, _, hFm, _, _, hbd => ⟨hFm, hbd⟩
  | d + 1, q, c, hc0, hc_in, F, hFm, lo, hi, hbd => by
      obtain ⟨hgm, hg_bd⟩ := phiOpBin_meas_bounds d (fun i ↦ q i.castSucc)
        (fun i ↦ c i.castSucc) hc0 (fun k ↦ hc_in k.castSucc) hFm hbd
      have hres := phiOpBin_step_meas_bounds q c hc0 hc_in hgm hg_bd
      simpa only [← phiOpBin_succ] using hres

lemma ovlpPKernel_meas_bounds :
    ∀ (d : ℕ) (q c : Fin (d + 2) → ℝ) (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      (j : Fin d), Measurable (ovlpPKernel q c j) ∧
        ∀ h, 0 ≤ ovlpPKernel q c j h ∧ ovlpPKernel q c j h ≤ 1
  | 0, _, _, _, _, j => Fin.elim0 j
  | d + 1, q, c, hc0, hc_in, j => by
      refine Fin.lastCases ?_ (fun i : Fin d ↦ ?_) j
      · have hfn : ovlpPKernel q c (Fin.last d) =
            fun h ↦ (phiOpBin (d + 1) q c h barXOpt) ^ 2 := by
          ext h; rw [ovlpPKernel, Fin.lastCases_last]
        obtain ⟨hm, hbd⟩ := phiOpBin_meas_bounds (d + 1) q c hc0 hc_in measurable_barXOpt
          (fun x ↦ abs_le.mp (abs_barXOpt_le_one x))
        rw [hfn]; refine ⟨hm.pow_const 2, fun h ↦ ⟨sq_nonneg _, ?_⟩⟩
        dsimp only; rw [← sq_abs]
        have hab : |phiOpBin (d + 1) q c h barXOpt| ≤ 1 := abs_le.mpr (hbd h)
        nlinarith [abs_nonneg (phiOpBin (d + 1) q c h barXOpt)]
      · obtain ⟨hkm, hk_bd⟩ := ovlpPKernel_meas_bounds d (fun k ↦ q k.castSucc)
          (fun k ↦ c k.castSucc) hc0 (fun k ↦ hc_in k.castSucc) i
        obtain ⟨hm, hbd⟩ := phiOpBin_step_meas_bounds q c hc0 hc_in hkm hk_bd
        have hpt (h : ℝ) : ovlpPKernel q c i.castSucc h = ∫ z : ℝ,
            ((zetaBinSeq d (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc)
                (h + sflCk q (Fin.last d).castSucc * z)) ^
              (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc) /
              zetaBinSeq (d + 1) q c h) *
              ovlpPKernel (fun k ↦ q k.castSucc) (fun k ↦ c k.castSucc) i
                (h + sflCk q (Fin.last d).castSucc * z) ∂(gaussianReal 0 1) := by
          rw [ovlpPKernel, Fin.lastCases_castSucc]
        exact ⟨by rw [show ovlpPKernel q c i.castSucc = _ from funext hpt]; exact hm,
          fun h ↦ by rw [hpt h]; exact hbd h⟩

/-- Lower bound `0 ≤ p̂_{j+2}` (`eq:ovlpeq1`). -/
theorem zero_le_ovlpPFormula {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (j : Fin d) :
    0 ≤ ovlpPFormula d q c j := by
  rw [ovlpPFormula_def]
  exact integral_nonneg fun z ↦ (ovlpPKernel_meas_bounds d q c hc0 hc_in j).2 _ |>.1

/-- Upper bound `p̂_{j+2} ≤ 1` (`eq:ovlpeq1`). -/
theorem ovlpPFormula_le_one {d : ℕ} (q c : Fin (d + 2) → ℝ) (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (j : Fin d) :
    ovlpPFormula d q c j ≤ 1 := by
  obtain ⟨hkm, hbd⟩ := ovlpPKernel_meas_bounds d q c hc0 hc_in j
  have hint : Integrable (fun z_out : ℝ ↦ ovlpPKernel q c j (sflCk q (Fin.last d) * z_out))
      (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono' (hkm.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hbd _).1]; exact (hbd _).2
  rw [ovlpPFormula_def]
  calc ∫ z_out : ℝ, ovlpPKernel q c j (sflCk q (Fin.last d) * z_out) ∂(gaussianReal 0 1)
      ≤ ∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) :=
        integral_mono hint (integrable_const 1) fun z ↦ (hbd _).2
    _ = 1 := by rw [integral_const, probReal_univ, one_smul]

/-! ### 4. Sequential parameter continuity for `zetaBinSeq`, `phiOpBin`, and `ovlpPFormula` -/

private lemma ae_add_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (h : ℝ) :
    ∀ᵐ z : ℝ ∂(gaussianReal 0 1), h + a * z ≠ 0 := by
  have hnull : gaussianReal (0 : ℝ) 1 {-(h / a)} = 0 := by
    have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton _
  filter_upwards [compl_mem_ae_iff.mpr hnull] with z hz h0
  apply hz
  change z = -(h / a)
  field_simp [ha]
  linarith

private lemma tendsto_sflCk_of_tendsto {d : ℕ} {q : Fin (d + 2) → ℝ} {q_n : ℕ → Fin (d + 2) → ℝ}
    (hq : Tendsto q_n atTop (𝓝 q)) (k : Fin (d + 1)) :
    Tendsto (fun n ↦ sflCk (q_n n) k) atTop (𝓝 (sflCk q k)) :=
  Real.continuous_sqrt.continuousAt.tendsto.comp
    (((tendsto_pi_nhds.mp hq) k.castSucc).sub ((tendsto_pi_nhds.mp hq) k.succ))

private lemma eventually_bound_pi_norm {ι : Type*} [Finite ι] [Nonempty ι] {f : ι → ℝ}
    {f_n : ℕ → ι → ℝ} (hf : Tendsto f_n atTop (𝓝 f)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop, ∀ i : ι, |f_n n i| ≤ M := by
  have : Fintype ι := Fintype.ofFinite ι
  let M : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun i ↦ |f i|) + 1
  have hM : 0 < M := lt_of_le_of_lt
    (le_trans (abs_nonneg _)
      (Finset.le_sup' (fun i ↦ |f i|) (Finset.mem_univ (Classical.arbitrary ι))))
    (lt_add_one _)
  refine ⟨M, hM, ?_⟩
  rw [eventually_all]
  intro i
  have hcomp := (continuous_abs.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hf) i))
  have hlt : |f i| < M := lt_of_le_of_lt
    (Finset.le_sup' (fun i' ↦ |f i'|) (Finset.mem_univ i)) (lt_add_one _)
  filter_upwards [hcomp.eventually (eventually_lt_nhds hlt)] with n hn
  exact hn.le

private lemma tendsto_zetaBinSeq_of_tendsto :
    ∀ (d : ℕ) {q c : Fin (d + 2) → ℝ} (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {h : ℝ} {q_n c_n : ℕ → Fin (d + 2) → ℝ} {h_n : ℕ → ℝ}
      (_ : Tendsto q_n atTop (𝓝 q)) (_ : Tendsto c_n atTop (𝓝 c))
      (_ : Tendsto h_n atTop (𝓝 h)),
      Tendsto (fun n ↦ zetaBinSeq d (q_n n) (c_n n) (h_n n)) atTop (𝓝 (zetaBinSeq d q c h))
  | 0, q, c, _, _, h, q_n, c_n, h_n, _, hc, hh => by
      simp_rw [zetaBinSeq_zero]
      exact Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_pi_nhds.mp hc) 0).mul (continuous_abs.continuousAt.tendsto.comp hh))
  | d + 1, q, c, hc0, hc_in, h, q_n, c_n, h_n, hq, hc, hh => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      let q'_n (n : ℕ) : Fin (d + 2) → ℝ := fun i ↦ q_n n i.castSucc
      let c'_n (n : ℕ) : Fin (d + 2) → ℝ := fun i ↦ c_n n i.castSucc
      have hq' : Tendsto q'_n atTop (𝓝 q') := tendsto_pi_nhds.mpr fun i ↦
        (tendsto_pi_nhds.mp hq) i.castSucc
      have hc' : Tendsto c'_n atTop (𝓝 c') := tendsto_pi_nhds.mpr fun i ↦
        (tendsto_pi_nhds.mp hc) i.castSucc
      have ha_lim : Tendsto (fun n ↦ sflCk (q_n n) (Fin.last d).castSucc) atTop
          (𝓝 (sflCk q (Fin.last d).castSucc)) := tendsto_sflCk_of_tendsto hq _
      have hc_out_lim : Tendsto (fun n ↦ c_n n (Fin.last d).succ.castSucc) atTop
          (𝓝 (c (Fin.last d).succ.castSucc)) := (tendsto_pi_nhds.mp hc) _
      have hc_in_lim : Tendsto (fun n ↦ c_n n (Fin.last d).castSucc.castSucc) atTop
          (𝓝 (c (Fin.last d).castSucc.castSucc)) := (tendsto_pi_nhds.mp hc) _
      have hc_in_pos : 0 < c (Fin.last d).castSucc.castSucc := by
        cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
      have hm_lim : Tendsto (fun n ↦ c_n n (Fin.last d).succ.castSucc /
          c_n n (Fin.last d).castSucc.castSucc) atTop
          (𝓝 (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc)) :=
        hc_out_lim.div hc_in_lim hc_in_pos.ne'
      have hc0_ev : ∀ᶠ n in atTop, 0 < c'_n n 0 :=
        ((tendsto_pi_nhds.mp hc') 0).eventually (eventually_gt_nhds hc0)
      have hc_ev : ∀ᶠ n in atTop, ∀ k : Fin (d + 1), 0 < c_n n k.castSucc.succ := by
        rw [eventually_all]; intro k
        exact ((tendsto_pi_nhds.mp hc) k.castSucc.succ).eventually (eventually_gt_nhds (hc_in k))
      obtain ⟨C_hi, hC_pos, hC_ev⟩ := eventually_bound_pi_norm hc
      have ha_ev : ∀ᶠ n in atTop, ∀ k : Fin (d + 2),
          |sflCk (q_n n) k| ≤ |sflCk q k| + 1 := by
        rw [eventually_all]; intro k
        filter_upwards [(continuous_abs.continuousAt.tendsto.comp
          (tendsto_sflCk_of_tendsto hq k)).eventually
          (eventually_lt_nhds (lt_add_one |sflCk q k|))] with n hn
        exact hn.le
      let A_hi : ℝ := (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (d + 2) ↦ |sflCk q k|) + 1
      have hA_pos : 0 < A_hi := lt_of_le_of_lt
        (le_trans (abs_nonneg _) (Finset.le_sup' (fun k : Fin (d + 2) ↦ |sflCk q k|)
          (Finset.mem_univ (0 : Fin (d + 2)))))
        (lt_add_one _)
      have hh_ev : ∀ᶠ n in atTop, |h_n n| ≤ |h| + 1 := by
        filter_upwards [(continuous_abs.continuousAt.tendsto.comp hh).eventually
          (eventually_lt_nhds (lt_add_one |h|))] with n hn
        exact hn.le
      have hpoint (z : ℝ) : Tendsto (fun n ↦ (zetaBinSeq d (q'_n n) (c'_n n)
            (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) ^
          (c_n n (Fin.last d).succ.castSucc / c_n n (Fin.last d).castSucc.castSucc)) atTop
          (𝓝 ((zetaBinSeq d q' c' (h + sflCk q (Fin.last d).castSucc * z)) ^
            (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc))) := by
        have hzeta_pt := tendsto_zetaBinSeq_of_tendsto d hc0 (fun k ↦ hc_in k.castSucc)
          hq' hc' (hh.add (ha_lim.mul (tendsto_const_nhds (x := z))))
        have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
        exact hzeta_pt.rpow hm_lim (Or.inl (hzp' _).ne')
      let K_bd : ℝ := C_hi * ((d : ℝ) * parisiLogMoment (gaussianReal 0 1) C_hi
        (fun z ↦ A_hi * |z|) + |h| + 1)
      let bound : ℝ → ℝ := fun z ↦ Real.exp K_bd * Real.exp ((C_hi * A_hi) * |z|)
      have hbound_int : Integrable bound (gaussianReal 0 1) :=
        (integrable_exp_mul_abs_gaussianReal (C_hi * A_hi)).const_mul _
      have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun z : ℝ ↦
          (zetaBinSeq d (q'_n n) (c'_n n) (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) ^
            (c_n n (Fin.last d).succ.castSucc / c_n n (Fin.last d).castSucc.castSucc))
          (gaussianReal 0 1) := by
        filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
        have hzc := (zetaBinSeq_pos_cont_bound d (q'_n n) (c'_n n) hn0
          (fun k ↦ hnc k.castSucc)).1
        have hzp := (zetaBinSeq_pos_cont_bound d (q'_n n) (c'_n n) hn0
          (fun k ↦ hnc k.castSucc)).2.1
        exact ((hzc.comp (by fun_prop)).rpow_const
          (fun _ ↦ Or.inl (hzp _).ne')).aestronglyMeasurable
      have hdom : ∀ᶠ n in atTop, ∀ᵐ z ∂(gaussianReal 0 1),
          ‖(zetaBinSeq d (q'_n n) (c'_n n) (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) ^
            (c_n n (Fin.last d).succ.castSucc / c_n n (Fin.last d).castSucc.castSucc)‖ ≤
          bound z := by
        filter_upwards [hc0_ev, hc_ev, hC_ev, ha_ev, hh_ev] with n hn0 hnc hnC hna hnh
        refine ae_of_all _ fun z ↦ ?_
        have hzp := (zetaBinSeq_pos_cont_bound d (q'_n n) (c'_n n) hn0
          (fun k ↦ hnc k.castSucc)).2.1
        have hc_in_ne : c_n n (Fin.last d).castSucc.castSucc ≠ 0 := by
          cases d with
          | zero => simpa [c'_n] using hn0.ne'
          | succ d' => exact (hnc (Fin.last d').castSucc).ne'
        have hrpow : (zetaBinSeq d (q'_n n) (c'_n n)
              (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) ^
              (c_n n (Fin.last d).succ.castSucc / c_n n (Fin.last d).castSucc.castSucc) =
            Real.exp (c_n n (Fin.last d).succ.castSucc *
              wBinSeq d (q'_n n) (c'_n n) (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) := by
          rw [wBinSeq_def, show c'_n n (Fin.last d).castSucc =
            c_n n (Fin.last d).castSucc.castSucc from rfl, Real.rpow_def_of_pos (hzp _)]
          congr 1; field_simp [hc_in_ne]
        have ha_le_k : ∀ k : Fin d, |sflCk (q'_n n) k.castSucc| ≤ A_hi := fun k ↦
          (hna k.castSucc.castSucc).trans (add_le_add
            (Finset.le_sup' (fun k' : Fin (d + 2) ↦ |sflCk q k'|)
              (Finset.mem_univ k.castSucc.castSucc)) le_rfl)
        have hc_le_k : ∀ k : Fin d, c'_n n k.castSucc.succ ≤ C_hi := fun k ↦
          (le_abs_self _).trans (hnC k.castSucc.succ.castSucc)
        have hw_le := wBinSeq_le_add_abs d (q'_n n) (c'_n n) hn0 (fun k ↦ hnc k.castSucc)
          hC_pos hA_pos.le hc_le_k ha_le_k (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)
        have htri : |h_n n + sflCk (q_n n) (Fin.last d).castSucc * z| ≤
            (|h| + 1) + A_hi * |z| := by
          calc |h_n n + sflCk (q_n n) (Fin.last d).castSucc * z|
              ≤ |h_n n| + |sflCk (q_n n) (Fin.last d).castSucc| * |z| :=
                (abs_add_le _ _).trans_eq (by rw [abs_mul])
            _ ≤ (|h| + 1) + A_hi * |z| :=
                add_le_add hnh (mul_le_mul_of_nonneg_right
                  ((hna (Fin.last d).castSucc).trans (add_le_add
                    (Finset.le_sup' (fun k' : Fin (d + 2) ↦ |sflCk q k'|)
                      (Finset.mem_univ (Fin.last d).castSucc)) le_rfl)) (abs_nonneg z))
        have hw_nn := wBinSeq_nonneg (q := q'_n n) hn0 (fun k ↦ hnc k.castSucc)
          (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)
        have hc_nn : 0 ≤ c_n n (Fin.last d).succ.castSucc := (hnc (Fin.last d)).le
        have hc_le_C : c_n n (Fin.last d).succ.castSucc ≤ C_hi :=
          (le_abs_self _).trans (hnC (Fin.last d).succ.castSucc)
        rw [hrpow, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        dsimp only [bound]
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h1 : c_n n (Fin.last d).succ.castSucc *
            wBinSeq d (q'_n n) (c'_n n) (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z) ≤
            C_hi * wBinSeq d (q'_n n) (c'_n n) (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z) :=
          mul_le_mul_of_nonneg_right hc_le_C hw_nn
        have h2 : C_hi * wBinSeq d (q'_n n) (c'_n n)
              (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z) ≤
            K_bd + (C_hi * A_hi) * |z| := by
          dsimp only [K_bd]
          nlinarith [hw_le, htri, hC_pos.le]
        exact h1.trans h2
      simpa only [zetaBinSeq_succ] using tendsto_integral_filter_of_dominated_convergence bound
        hmeas hdom hbound_int (ae_of_all _ hpoint)

private lemma tendsto_gibbsWeightBin_of_tendsto {d : ℕ} {q c : Fin (d + 3) → ℝ} (hc0 : 0 < c 0)
    (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {h : ℝ}
    {q_n c_n : ℕ → Fin (d + 3) → ℝ} {h_n : ℕ → ℝ}
    (hq : Tendsto q_n atTop (𝓝 q)) (hc : Tendsto c_n atTop (𝓝 c))
    (hh : Tendsto h_n atTop (𝓝 h)) (z : ℝ) :
    Tendsto (fun n ↦ gibbsWeightBin d (q_n n) (c_n n) (h_n n) z) atTop
      (𝓝 (gibbsWeightBin d q c h z)) := by
  let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
  let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
  have hq' : Tendsto (fun n (i : Fin (d + 2)) ↦ q_n n i.castSucc) atTop (𝓝 q') :=
    tendsto_pi_nhds.mpr fun i ↦ (tendsto_pi_nhds.mp hq) i.castSucc
  have hc' : Tendsto (fun n (i : Fin (d + 2)) ↦ c_n n i.castSucc) atTop (𝓝 c') :=
    tendsto_pi_nhds.mpr fun i ↦ (tendsto_pi_nhds.mp hc) i.castSucc
  have ha_lim := tendsto_sflCk_of_tendsto hq (Fin.last d).castSucc
  have hnum_z := tendsto_zetaBinSeq_of_tendsto d hc0 (fun k ↦ hc_in k.castSucc) hq' hc'
    (hh.add (ha_lim.mul (tendsto_const_nhds (x := z))))
  have hc_in_pos : 0 < c (Fin.last d).castSucc.castSucc := by
    cases d with | zero => simpa using hc0 | succ d' => exact hc_in (Fin.last d').castSucc
  have hm_lim : Tendsto (fun n ↦ c_n n (Fin.last d).succ.castSucc /
      c_n n (Fin.last d).castSucc.castSucc) atTop
      (𝓝 (c (Fin.last d).succ.castSucc / c (Fin.last d).castSucc.castSucc)) :=
    ((tendsto_pi_nhds.mp hc) _).div ((tendsto_pi_nhds.mp hc) _) hc_in_pos.ne'
  have hzp' := (zetaBinSeq_pos_cont_bound d q' c' hc0 (fun k ↦ hc_in k.castSucc)).2.1
  have hnum := hnum_z.rpow hm_lim (Or.inl (hzp' _).ne')
  have hden := tendsto_zetaBinSeq_of_tendsto (d + 1) hc0 hc_in hq hc hh
  have hZp := (zetaBinSeq_pos_cont_bound (d + 1) q c hc0 hc_in).2.1 h
  exact hnum.div hden hZp.ne'

private lemma tendsto_phiOpBinLevel_of_tendsto {d : ℕ} {q c : Fin (d + 3) → ℝ}
    (hc0 : 0 < c 0) (hc_in : ∀ k : Fin (d + 1), 0 < c k.castSucc.succ) {h : ℝ}
    {q_n c_n : ℕ → Fin (d + 3) → ℝ} {h_n : ℕ → ℝ}
    {F : ℝ → ℝ} {F_n : ℕ → ℝ → ℝ}
    (hq : Tendsto q_n atTop (𝓝 q)) (hc : Tendsto c_n atTop (𝓝 c))
    (hh : Tendsto h_n atTop (𝓝 h))
    (hFm : ∀ᶠ n in atTop, Measurable (F_n n))
    (hFbd : ∀ᶠ n in atTop, ∀ x, |F_n n x| ≤ 1)
    (hF_ae : ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun n ↦ F_n n (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) atTop
        (𝓝 (F (h + sflCk q (Fin.last d).castSucc * z)))) :
    Tendsto (fun n ↦ phiOpBinLevel d (q_n n) (c_n n) (h_n n) (F_n n)) atTop
      (𝓝 (phiOpBinLevel d q c h F)) := by
  have hc0_ev : ∀ᶠ n in atTop, 0 < c_n n 0 :=
    ((tendsto_pi_nhds.mp hc) 0).eventually (eventually_gt_nhds hc0)
  have hc_ev : ∀ᶠ n in atTop, ∀ k : Fin (d + 1), 0 < c_n n k.castSucc.succ := by
    rw [eventually_all]; intro k
    exact ((tendsto_pi_nhds.mp hc) k.castSucc.succ).eventually (eventually_gt_nhds (hc_in k))
  obtain ⟨C_hi, hC_pos, hC_ev⟩ := eventually_bound_pi_norm hc
  have ha_ev : ∀ᶠ n in atTop, |sflCk (q_n n) (Fin.last d).castSucc| ≤
      |sflCk q (Fin.last d).castSucc| + 1 := by
    filter_upwards [(continuous_abs.continuousAt.tendsto.comp
      (tendsto_sflCk_of_tendsto hq (Fin.last d).castSucc)).eventually
      (eventually_lt_nhds (lt_add_one _))] with n hn
    exact hn.le
  let A_hi : ℝ := |sflCk q (Fin.last d).castSucc| + 1
  let K_inv : ℝ := (∫ w : ℝ, Real.exp (-(C_hi * A_hi) * |w|) ∂(gaussianReal 0 1))⁻¹
  let bound : ℝ → ℝ := fun z ↦ K_inv * Real.exp ((C_hi * A_hi) * |z|)
  have hbound_int : Integrable bound (gaussianReal 0 1) :=
    (integrable_exp_mul_abs_gaussianReal (C_hi * A_hi)).const_mul _
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (fun z : ℝ ↦
      gibbsWeightBin d (q_n n) (c_n n) (h_n n) z *
        F_n n (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) (gaussianReal 0 1) := by
    filter_upwards [hc0_ev, hc_ev, hFm] with n hn0 hnc hnF
    have hzc := (zetaBinSeq_pos_cont_bound d (fun i ↦ q_n n i.castSucc)
      (fun i ↦ c_n n i.castSucc) hn0 (fun k ↦ hnc k.castSucc)).1
    have hw_m : Measurable (fun z : ℝ ↦ gibbsWeightBin d (q_n n) (c_n n) (h_n n) z) :=
      ((hzc.measurable.comp (by fun_prop)).pow_const _).div measurable_const
    exact (hw_m.mul (hnF.comp (by fun_prop))).aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ z ∂(gaussianReal 0 1),
      ‖gibbsWeightBin d (q_n n) (c_n n) (h_n n) z *
          F_n n (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)‖ ≤ bound z := by
    filter_upwards [hc0_ev, hc_ev, hC_ev, ha_ev, hFbd] with n hn0 hnc hnC hna hnF
    refine ae_of_all _ fun z ↦ ?_
    have hw_nn := gibbsWeightBin_nonneg (q_n n) (c_n n) hn0 hnc (h_n n) z
    have hw_le := gibbsWeightBin_le_exp (q_n n) (c_n n) hn0 hnc
      ((le_abs_self _).trans (hnC (Fin.last d).succ.castSucc)) hna (h_n n) z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left (hnF _) hw_nn).trans (by simpa only [mul_one] using hw_le)
  have hpoint : ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun n ↦ gibbsWeightBin d (q_n n) (c_n n) (h_n n) z *
          F_n n (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) atTop
        (𝓝 (gibbsWeightBin d q c h z * F (h + sflCk q (Fin.last d).castSucc * z))) := by
    filter_upwards [hF_ae] with z hz
    exact (tendsto_gibbsWeightBin_of_tendsto hc0 hc_in hq hc hh z).mul hz
  simpa only [phiOpBinLevel_def, gibbsWeightBin] using
    tendsto_integral_filter_of_dominated_convergence bound hmeas hdom hbound_int hpoint

private lemma sflCk_pos_of_lt_last {d : ℕ} {q : Fin (d + 3) → ℝ}
    (hq_in : q (Fin.last d).castSucc.castSucc = 1)
    (hq_out : q (Fin.last (d + 1)).castSucc < 1) :
    0 < sflCk q (Fin.last d).castSucc := by
  rw [show sflCk q (Fin.last d).castSucc =
      √(q (Fin.last d).castSucc.castSucc - q (Fin.last d).castSucc.succ) from
      ProbabilityTheory.sflRdtC_def q _,
    Real.sqrt_pos, hq_in]
  exact sub_pos.mpr hq_out

lemma tendsto_phiOpBin_barXOpt_of_tendsto :
    ∀ (d : ℕ) {q c : Fin (d + 2) → ℝ} (_ : q 0 = 1) (_ : Antitone q)
      (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ)
      {h : ℝ} {q_n c_n : ℕ → Fin (d + 2) → ℝ} {h_n : ℕ → ℝ}
      (_ : Tendsto q_n atTop (𝓝 q)) (_ : Tendsto c_n atTop (𝓝 c))
      (_ : Tendsto h_n atTop (𝓝 h))
      (_ : q (Fin.last d).castSucc < 1 ∨ h ≠ 0),
      Tendsto (fun n ↦ phiOpBin d (q_n n) (c_n n) (h_n n) barXOpt) atTop
        (𝓝 (phiOpBin d q c h barXOpt))
  | 0, q, c, hq0, _, _, _, h, q_n, c_n, h_n, _, _, hh, hcase => by
      have hne : h ≠ 0 := by
        rcases hcase with hlt | hne
        · exfalso; change q 0 < 1 at hlt; linarith
        · exact hne
      rw [show (fun n ↦ phiOpBin 0 (q_n n) (c_n n) (h_n n) barXOpt) =
            fun n ↦ barXOpt (h_n n) from rfl, phiOpBin_zero]
      exact (continuousAt_barXOpt hne).tendsto.comp hh
  | d + 1, q, c, hq0, hq_anti, hc0, hc_in, h, q_n, c_n, h_n, hq, hc, hh, hcase => by
      let q' : Fin (d + 2) → ℝ := fun i ↦ q i.castSucc
      let c' : Fin (d + 2) → ℝ := fun i ↦ c i.castSucc
      let q'_n (n : ℕ) : Fin (d + 2) → ℝ := fun i ↦ q_n n i.castSucc
      let c'_n (n : ℕ) : Fin (d + 2) → ℝ := fun i ↦ c_n n i.castSucc
      have hq' : Tendsto q'_n atTop (𝓝 q') := tendsto_pi_nhds.mpr fun i ↦
        (tendsto_pi_nhds.mp hq) i.castSucc
      have hc' : Tendsto c'_n atTop (𝓝 c') := tendsto_pi_nhds.mpr fun i ↦
        (tendsto_pi_nhds.mp hc) i.castSucc
      have hq'_anti : Antitone q' := fun _ _ hij ↦ hq_anti (Fin.castSucc_le_castSucc_iff.mpr hij)
      have ha_lim := tendsto_sflCk_of_tendsto hq (Fin.last d).castSucc
      have hc0_ev : ∀ᶠ n in atTop, 0 < c'_n n 0 :=
        ((tendsto_pi_nhds.mp hc') 0).eventually (eventually_gt_nhds hc0)
      have hc_ev : ∀ᶠ n in atTop, ∀ k : Fin d, 0 < c'_n n k.castSucc.succ := by
        rw [eventually_all]; intro k
        exact ((tendsto_pi_nhds.mp hc') k.castSucc.succ).eventually
          (eventually_gt_nhds (hc_in k.castSucc))
      have hFm : ∀ᶠ n in atTop, Measurable (fun y ↦ phiOpBin d (q'_n n) (c'_n n) y barXOpt) := by
        filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
        exact (phiOpBin_meas_bounds d (q'_n n) (c'_n n) hn0 hnc measurable_barXOpt
          (fun x ↦ abs_le.mp (abs_barXOpt_le_one x))).1
      have hFbd : ∀ᶠ n in atTop, ∀ y, |phiOpBin d (q'_n n) (c'_n n) y barXOpt| ≤ 1 := by
        filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
        intro y
        exact abs_le.mpr ((phiOpBin_meas_bounds d (q'_n n) (c'_n n) hn0 hnc measurable_barXOpt
          (fun x ↦ abs_le.mp (abs_barXOpt_le_one x))).2 y)
      have hF_ae : ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
          Tendsto (fun n ↦ phiOpBin d (q'_n n) (c'_n n)
              (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z) barXOpt) atTop
            (𝓝 (phiOpBin d q' c' (h + sflCk q (Fin.last d).castSucc * z) barXOpt)) := by
        by_cases hlt : q' (Fin.last d).castSucc < 1
        · refine ae_of_all _ fun z ↦ ?_
          exact tendsto_phiOpBin_barXOpt_of_tendsto d hq0 hq'_anti hc0 (fun k ↦ hc_in k.castSucc)
            hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds)) (Or.inl hlt)
        · have hq_in1 : q (Fin.last d).castSucc.castSucc = 1 :=
            le_antisymm (hq0 ▸ hq_anti (Fin.zero_le _)) (not_lt.mp hlt)
          rcases hcase with hlt_out | hh_ne
          · have ha_pos := sflCk_pos_of_lt_last hq_in1 hlt_out
            filter_upwards [ae_add_mul_ne_zero ha_pos.ne' h] with z hz
            exact tendsto_phiOpBin_barXOpt_of_tendsto d hq0 hq'_anti hc0 (fun k ↦ hc_in k.castSucc)
              hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds)) (Or.inr hz)
          · by_cases hlt_out : q (Fin.last (d + 1)).castSucc < 1
            · have ha_pos := sflCk_pos_of_lt_last hq_in1 hlt_out
              filter_upwards [ae_add_mul_ne_zero ha_pos.ne' h] with z hz
              exact tendsto_phiOpBin_barXOpt_of_tendsto d hq0 hq'_anti hc0
                (fun k ↦ hc_in k.castSucc) hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds))
                (Or.inr hz)
            · have hq_out1 : q (Fin.last (d + 1)).castSucc = 1 :=
                le_antisymm (hq0 ▸ hq_anti (Fin.zero_le _)) (not_lt.mp hlt_out)
              have ha0 : sflCk q (Fin.last d).castSucc = 0 := by
                rw [show sflCk q (Fin.last d).castSucc =
                    √(q (Fin.last d).castSucc.castSucc - q (Fin.last d).castSucc.succ) from
                    ProbabilityTheory.sflRdtC_def q _,
                  show q (Fin.last d).castSucc.castSucc = 1 from hq_in1,
                  show q (Fin.last d).castSucc.succ = 1 from hq_out1, sub_self, Real.sqrt_zero]
              refine ae_of_all _ fun z ↦ ?_
              have hne_z : h + sflCk q (Fin.last d).castSucc * z ≠ 0 := by
                simpa [ha0] using hh_ne
              exact tendsto_phiOpBin_barXOpt_of_tendsto d hq0 hq'_anti hc0
                (fun k ↦ hc_in k.castSucc) hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds))
                (Or.inr hne_z)
      simpa only [phiOpBin_succ_eq_level] using
        tendsto_phiOpBinLevel_of_tendsto hc0 hc_in hq hc hh hFm hFbd hF_ae

lemma tendsto_ovlpPKernel_of_tendsto :
    ∀ (d : ℕ) {q c : Fin (d + 2) → ℝ} (_ : q 0 = 1) (_ : Antitone q)
      (_ : 0 < c 0) (_ : ∀ k : Fin d, 0 < c k.castSucc.succ) (j : Fin d)
      {h : ℝ} {q_n c_n : ℕ → Fin (d + 2) → ℝ} {h_n : ℕ → ℝ}
      (_ : Tendsto q_n atTop (𝓝 q)) (_ : Tendsto c_n atTop (𝓝 c))
      (_ : Tendsto h_n atTop (𝓝 h))
      (_ : q (Fin.last d).castSucc < 1 ∨ h ≠ 0),
      Tendsto (fun n ↦ ovlpPKernel (q_n n) (c_n n) j (h_n n)) atTop
        (𝓝 (ovlpPKernel q c j h))
  | 0, _, _, _, _, _, _, j, _, _, _, _, _, _, _, _ => Fin.elim0 j
  | d + 1, q, c, hq0, hq_anti, hc0, hc_in, j, h, q_n, c_n, h_n, hq, hc, hh, hcase => by
      refine Fin.lastCases (motive := fun j ↦
          Tendsto (fun n ↦ ovlpPKernel (q_n n) (c_n n) j (h_n n)) atTop (𝓝 (ovlpPKernel q c j h)))
        ?_ (fun i : Fin d ↦ ?_) j
      · simp_rw [ovlpPKernel_last]
        exact (tendsto_phiOpBin_barXOpt_of_tendsto (d + 1) hq0 hq_anti hc0 hc_in hq hc hh
          hcase).pow 2
      · let q' : Fin (d + 2) → ℝ := fun k ↦ q k.castSucc
        let c' : Fin (d + 2) → ℝ := fun k ↦ c k.castSucc
        let q'_n (n : ℕ) : Fin (d + 2) → ℝ := fun k ↦ q_n n k.castSucc
        let c'_n (n : ℕ) : Fin (d + 2) → ℝ := fun k ↦ c_n n k.castSucc
        have hq' : Tendsto q'_n atTop (𝓝 q') := tendsto_pi_nhds.mpr fun k ↦
          (tendsto_pi_nhds.mp hq) k.castSucc
        have hc' : Tendsto c'_n atTop (𝓝 c') := tendsto_pi_nhds.mpr fun k ↦
          (tendsto_pi_nhds.mp hc) k.castSucc
        have hq'_anti : Antitone q' := fun _ _ hij ↦ hq_anti (Fin.castSucc_le_castSucc_iff.mpr hij)
        have ha_lim := tendsto_sflCk_of_tendsto hq (Fin.last d).castSucc
        have hc0_ev : ∀ᶠ n in atTop, 0 < c'_n n 0 :=
          ((tendsto_pi_nhds.mp hc') 0).eventually (eventually_gt_nhds hc0)
        have hc_ev : ∀ᶠ n in atTop, ∀ k : Fin d, 0 < c'_n n k.castSucc.succ := by
          rw [eventually_all]; intro k
          exact ((tendsto_pi_nhds.mp hc') k.castSucc.succ).eventually
            (eventually_gt_nhds (hc_in k.castSucc))
        have hFm : ∀ᶠ n in atTop, Measurable (ovlpPKernel (q'_n n) (c'_n n) i) := by
          filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
          exact (ovlpPKernel_meas_bounds d (q'_n n) (c'_n n) hn0 hnc i).1
        have hFbd : ∀ᶠ n in atTop, ∀ y, |ovlpPKernel (q'_n n) (c'_n n) i y| ≤ 1 := by
          filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
          intro y
          have hbd := (ovlpPKernel_meas_bounds d (q'_n n) (c'_n n) hn0 hnc i).2 y
          exact abs_le.mpr ⟨by linarith, hbd.2⟩
        have hF_ae : ∀ᵐ z : ℝ ∂(gaussianReal 0 1),
            Tendsto (fun n ↦ ovlpPKernel (q'_n n) (c'_n n) i
                (h_n n + sflCk (q_n n) (Fin.last d).castSucc * z)) atTop
              (𝓝 (ovlpPKernel q' c' i (h + sflCk q (Fin.last d).castSucc * z))) := by
          by_cases hlt : q' (Fin.last d).castSucc < 1
          · refine ae_of_all _ fun z ↦ ?_
            exact tendsto_ovlpPKernel_of_tendsto d hq0 hq'_anti hc0 (fun k ↦ hc_in k.castSucc) i
              hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds)) (Or.inl hlt)
          · have hq_in1 : q (Fin.last d).castSucc.castSucc = 1 :=
              le_antisymm (hq0 ▸ hq_anti (Fin.zero_le _)) (not_lt.mp hlt)
            rcases hcase with hlt_out | hh_ne
            · have ha_pos := sflCk_pos_of_lt_last hq_in1 hlt_out
              filter_upwards [ae_add_mul_ne_zero ha_pos.ne' h] with z hz
              exact tendsto_ovlpPKernel_of_tendsto d hq0 hq'_anti hc0 (fun k ↦ hc_in k.castSucc) i
                hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds)) (Or.inr hz)
            · by_cases hlt_out : q (Fin.last (d + 1)).castSucc < 1
              · have ha_pos := sflCk_pos_of_lt_last hq_in1 hlt_out
                filter_upwards [ae_add_mul_ne_zero ha_pos.ne' h] with z hz
                exact tendsto_ovlpPKernel_of_tendsto d hq0 hq'_anti hc0
                  (fun k ↦ hc_in k.castSucc) i hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds))
                  (Or.inr hz)
              · have hq_out1 : q (Fin.last (d + 1)).castSucc = 1 :=
                  le_antisymm (hq0 ▸ hq_anti (Fin.zero_le _)) (not_lt.mp hlt_out)
                have ha0 : sflCk q (Fin.last d).castSucc = 0 := by
                  rw [show sflCk q (Fin.last d).castSucc =
                      √(q (Fin.last d).castSucc.castSucc - q (Fin.last d).castSucc.succ) from
                      ProbabilityTheory.sflRdtC_def q _,
                    show q (Fin.last d).castSucc.castSucc = 1 from hq_in1,
                    show q (Fin.last d).castSucc.succ = 1 from hq_out1, sub_self, Real.sqrt_zero]
                refine ae_of_all _ fun z ↦ ?_
                have hne_z : h + sflCk q (Fin.last d).castSucc * z ≠ 0 := by
                  simpa [ha0] using hh_ne
                exact tendsto_ovlpPKernel_of_tendsto d hq0 hq'_anti hc0
                  (fun k ↦ hc_in k.castSucc) i hq' hc' (hh.add (ha_lim.mul tendsto_const_nhds))
                  (Or.inr hne_z)
        simpa only [ovlpPKernel_castSucc_eq_level] using
          tendsto_phiOpBinLevel_of_tendsto hc0 hc_in hq hc hh hFm hFbd hF_ae

/-- Sequential continuity of `ovlpPFormula d q c j` along `(q_n, c_n) → (q, c)` whenever
`q 0 = 1`, `q (Fin.last (d + 1)) = 0`, `Antitone q`, `0 < c 0`, and `∀ k, 0 < c k.castSucc.succ`.
-/
theorem tendsto_ovlpPFormula_of_tendsto {d : ℕ} {q c : Fin (d + 2) → ℝ}
    (hq0 : q 0 = 1) (hq_last : q (Fin.last (d + 1)) = 0) (hq_anti : Antitone q)
    (hc0 : 0 < c 0) (hc_in : ∀ k : Fin d, 0 < c k.castSucc.succ) (j : Fin d)
    {q_n c_n : ℕ → Fin (d + 2) → ℝ}
    (hq : Tendsto q_n atTop (𝓝 q)) (hc : Tendsto c_n atTop (𝓝 c)) :
    Tendsto (fun n ↦ ovlpPFormula d (q_n n) (c_n n) j) atTop (𝓝 (ovlpPFormula d q c j)) := by
  have ha_lim := tendsto_sflCk_of_tendsto hq (Fin.last d)
  have hc0_ev : ∀ᶠ n in atTop, 0 < c_n n 0 :=
    ((tendsto_pi_nhds.mp hc) 0).eventually (eventually_gt_nhds hc0)
  have hc_ev : ∀ᶠ n in atTop, ∀ k : Fin d, 0 < c_n n k.castSucc.succ := by
    rw [eventually_all]; intro k
    exact ((tendsto_pi_nhds.mp hc) k.castSucc.succ).eventually (eventually_gt_nhds (hc_in k))
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun z_out : ℝ ↦ ovlpPKernel (q_n n) (c_n n) j (sflCk (q_n n) (Fin.last d) * z_out))
      (gaussianReal 0 1) := by
    filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
    exact ((ovlpPKernel_meas_bounds d (q_n n) (c_n n) hn0 hnc j).1.comp
      (by fun_prop)).aestronglyMeasurable
  have hdom : ∀ᶠ n in atTop, ∀ᵐ z_out ∂(gaussianReal 0 1),
      ‖ovlpPKernel (q_n n) (c_n n) j (sflCk (q_n n) (Fin.last d) * z_out)‖ ≤ 1 := by
    filter_upwards [hc0_ev, hc_ev] with n hn0 hnc
    refine ae_of_all _ fun z_out ↦ ?_
    have hbd := (ovlpPKernel_meas_bounds d (q_n n) (c_n n) hn0 hnc j).2
      (sflCk (q_n n) (Fin.last d) * z_out)
    rw [Real.norm_eq_abs, abs_of_nonneg hbd.1]; exact hbd.2
  have hpoint : ∀ᵐ z_out : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun n ↦ ovlpPKernel (q_n n) (c_n n) j (sflCk (q_n n) (Fin.last d) * z_out)) atTop
        (𝓝 (ovlpPKernel q c j (sflCk q (Fin.last d) * z_out))) := by
    by_cases hlt : q (Fin.last d).castSucc < 1
    · refine ae_of_all _ fun z_out ↦ ?_
      exact tendsto_ovlpPKernel_of_tendsto d hq0 hq_anti hc0 hc_in j hq hc
        (ha_lim.mul tendsto_const_nhds) (Or.inl hlt)
    · have hq1 : q (Fin.last d).castSucc = 1 :=
        le_antisymm (hq0 ▸ hq_anti (Fin.zero_le _)) (not_lt.mp hlt)
      have ha_pos : 0 < sflCk q (Fin.last d) := by
        rw [show sflCk q (Fin.last d) = √(q (Fin.last d).castSucc - q (Fin.last d).succ) from
            ProbabilityTheory.sflRdtC_def q _,
          Real.sqrt_pos, Fin.succ_last, hq1, hq_last, sub_zero]
        exact zero_lt_one
      filter_upwards [ae_add_mul_ne_zero ha_pos.ne' 0] with z_out hz
      rw [zero_add] at hz
      exact tendsto_ovlpPKernel_of_tendsto d hq0 hq_anti hc0 hc_in j hq hc
        (ha_lim.mul tendsto_const_nhds) (Or.inr hz)
  simpa only [ovlpPFormula_def] using tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ (1 : ℝ)) hmeas hdom (integrable_const 1) hpoint

lemma antitone_update_mid_bin {d : ℕ} {f : Fin (d + 2) → ℝ} (hf : Antitone f) (j : Fin d)
    {t : ℝ} (ht_lo : f j.succ.succ ≤ t) (ht_hi : t ≤ f j.castSucc.castSucc) :
    Antitone (Function.update f j.castSucc.succ t) := by
  let idx := j.castSucc.succ
  intro a b hab
  by_cases ha : a = idx <;> by_cases hb : b = idx
  · subst ha hb; exact le_rfl
  · subst ha; rw [Function.update_self, Function.update_of_ne hb]
    have hlt : j.castSucc.succ < b := lt_of_le_of_ne hab (Ne.symm hb)
    exact (hf (Fin.le_def.mpr (Nat.succ_le_of_lt hlt))).trans ht_lo
  · subst hb; rw [Function.update_of_ne ha, Function.update_self]
    exact ht_hi.trans (hf (Fin.le_castSucc_iff.mpr (lt_of_le_of_ne hab ha)))
  · rw [Function.update_of_ne ha, Function.update_of_ne hb]; exact hf hab

/-- Continuity of `t ↦ ovlpPFormula d (Function.update q j.castSucc.succ t) c j` on the entire
admissible interval `Icc (q j.succ.succ) (q j.castSucc.castSucc)` (including endpoints). -/
theorem continuousOn_ovlpPFormula_update_q {d : ℕ} {p q c : Fin (d + 2) → ℝ}
    (h : HasSflRdtAdmissibleParams d p q c) (j : Fin d) :
    ContinuousOn (fun t ↦ ovlpPFormula d (Function.update q j.castSucc.succ t) c j)
      (Icc (q j.succ.succ) (q j.castSucc.castSucc)) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u x hu
  let idx := j.castSucc.succ
  have hx_mem : x.1 ∈ Icc (q j.succ.succ) (q j.castSucc.castSucc) := x.2
  have hq0_upd : Function.update q idx x.1 0 = 1 := by
    rw [Function.update_of_ne (by intro h0; have := congrArg Fin.val h0; simp [idx] at this),
      h.2.2.2.1]
  have hql_upd : Function.update q idx x.1 (Fin.last (d + 1)) = 0 := by
    rw [Function.update_of_ne (by intro h0; have := congrArg Fin.val h0; simp [idx] at this; omega),
      h.2.2.2.2.1]
  have hq_anti_upd : Antitone (Function.update q idx x.1) :=
    antitone_update_mid_bin h.2.2.2.2.2.1 j hx_mem.1 hx_mem.2
  have hc0 : 0 < c 0 := by rw [h.2.2.2.2.2.2.1]; exact zero_lt_one
  have hu_val : Tendsto (fun n ↦ (u n).1) atTop (𝓝 x.1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hu
  have hq_lim : Tendsto (fun n ↦ Function.update q idx (u n).1) atTop
      (𝓝 (Function.update q idx x.1)) := by
    rw [tendsto_pi_nhds]; intro i
    by_cases hi : i = idx
    · subst hi; simpa [Function.update_self] using hu_val
    · simp [Function.update_of_ne hi]
  exact tendsto_ovlpPFormula_of_tendsto hq0_upd hql_upd hq_anti_upd hc0 h.c_inner_pos j
    hq_lim tendsto_const_nhds

end Papers.arxiv_2312_00071

