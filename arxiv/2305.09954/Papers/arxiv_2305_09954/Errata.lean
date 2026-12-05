module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Papers.arxiv_2305_09954.MatchedFilter
public import Papers.arxiv_2305_09954.MeanFieldMessages

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Statement Discrepancies and Repaired Theorems (`arXiv:2305.09954`)

Formalizes the four mathematical statement discrepancies identified in Zhaoji Zhang, Yuhao Chi,
Qinghua Guo, Ying Li, Guanghui Song, and Chongwen Huang, *"Asynchronous Grant-Free Random Access:
Receiver Design with Partially Uni-Directional Message Passing and Interference Suppression
Analysis"*, `arXiv:2305.09954v1` (`WCL.tex`, CC0 1.0), together with
their repaired theorems and concrete compiling counterexamples on the paper's canonical definitions:

1. **Later-user effective pilot subscript transposition** (`WCL.tex`, Section II-B, Eq. (2)(b)
   line 152 and Eq. (3) line 161): for `k < k'` (`0 ≤ τ k' - τ k < T_s`), the printed formula
   swaps the two auto-correlation subscripts, writing
   `pilotExt (p k') ((l : ℤ) - 1) * w.autocorr (τ k' - τ k) + pilotExt (p k') (l : ℤ) *
   w.autocorr (T_s - (τ k' - τ k))`
   instead of
   `pilotExt (p k') ((l : ℤ) - 1) * w.autocorr (T_s - (τ k' - τ k)) + pilotExt (p k') (l : ℤ) *
   w.autocorr (τ k' - τ k)`.
2. **Backward cavity message mean scaling factor** (`WCL.tex`, Section III-C.2, Eq. (19), line
   330): dividing the channel belief `cnormalPDF muH vH h` by the three excluded forward messages
   `∏ ζ ∈ pudExclWindow L_p l, cnormalPDF (muFwd ζ) (vFwd ζ) h` yields a density proportional to
   `cnormalPDF muBwd vBwd h`, where the precision-weighted difference is scaled by the cavity
   variance `vBwd = bwdHToDeltaVar vH vFwd l` rather than the full belief variance `vH` printed on
   line 330.
3. **Shape-belief exponent factorization at $\epsilon$** (`WCL.tex`, Section III-C.3, Eq. (25),
   line 373): multiplying
   $I^t_{f^k_\gamma \to \epsilon}(\epsilon) = (\eta^\epsilon / \Gamma(\epsilon))
   \exp((\epsilon - 1)\mathbb{E}[\ln \gamma_k] - \eta \hat{\gamma}_k)$ across $k = 1, \dots, K$
   leaves $-\sum_k \eta \hat{\gamma}_k$ outside $(\epsilon - 1)$, whereas line 373 factors
   $(\epsilon - 1)$ outside $\sum_k (\mathbb{E}[\ln \gamma_k] - \eta \hat{\gamma}_k)$, altering the
   $\epsilon$-dependence whenever $\eta \sum_k \hat{\gamma}_k \ne 0$.
4. **Mean-field forward message from $f^{m,k}_{y(l)}$ to $\lambda_k$** (`WCL.tex`, Section III-C.4,
   Eq. (32), line 419): evaluating
   `Real.exp (∫ z : ℂ, cnormalPDF muZ vZ z * Real.log (fnObs y z lam))` yields
   `(lam / Real.pi) * Real.exp (-lam * (Complex.normSq (y - muZ) + vZ))` as a function of
   `lam > 0`, whereas line 419 printed `∝ CN(z; y, lamHat⁻¹)` (independent of `lam`).

## Main declarations

* `Papers.arxiv_2305_09954.effPilotPrintedGt`,
  `Papers.arxiv_2305_09954.erratum_effPilot_gt_repaired`,
  `Papers.arxiv_2305_09954.erratum_effPilot_gt_counterexample`: printed formula, repaired
  matched-filter theorem, and concrete unit-energy interior-symbol counterexample on
  `rectWaveform 1 one_pos` for lines 152 and 161.
* `Papers.arxiv_2305_09954.bwdHToDeltaMeanWritten`,
  `Papers.arxiv_2305_09954.erratum_backward_mean_repaired`,
  `Papers.arxiv_2305_09954.erratum_backward_mean_counterexample`: printed formula, repaired
  cavity proportionality theorem, and concrete counterexample for Eq. (19) (line 330).
* `Papers.arxiv_2305_09954.beliefEpsPrinted`,
  `Papers.arxiv_2305_09954.erratum_belief_eps_repaired`,
  `Papers.arxiv_2305_09954.erratum_belief_eps_counterexample`: printed formula, repaired $K$-user
  product theorem, and concrete counterexample for Eq. (25) (line 373).
* `Papers.arxiv_2305_09954.erratum_mf_lambda_message_repaired`,
  `Papers.arxiv_2305_09954.erratum_mf_lambda_message_counterexample`: repaired mean-field
  forward message theorem and concrete counterexample for Eq. (32) (line 419).

## Source correspondence

* `WCL.tex` (`arXiv:2305.09954v1`):
  * Section II-B (Eqs. (2)(b), (3), lines 152, 161):
    `effPilotPrintedGt`, `erratum_effPilot_gt_repaired`, `erratum_effPilot_gt_counterexample`.
  * Section III-C.2 (Eq. (19), line 330): `bwdHToDeltaMeanWritten`,
    `erratum_backward_mean_repaired`, `erratum_backward_mean_counterexample`.
  * Section III-C.3 (Eq. (25), line 373): `beliefEpsPrinted`, `erratum_belief_eps_repaired`,
    `erratum_belief_eps_counterexample`.
  * Section III-C.4 (Eq. (32), line 419): `erratum_mf_lambda_message_repaired`,
    `erratum_mf_lambda_message_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

open MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder

/-! ### 1. Later-User Effective Pilot Subscript Transposition (Lines 152 and 161) -/

/-- Printed effective pilot formula for `k < k'` on lines 152 and 161 of `WCL.tex`, which
transposes the auto-correlation arguments `τ k' - τ k` and `T_s - (τ k' - τ k)`. -/
noncomputable def effPilotPrintedGt {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) : ℂ :=
  pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (τ k' - τ k) : ℂ) +
    pilotExt (p k') (l : ℤ) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ)

/-- Definitional unfolding of `effPilotPrintedGt`. -/
theorem effPilotPrintedGt_def {K L_p : ℕ} {T_s : ℝ} (w : PulseWaveform T_s)
    (p : Fin K → Fin L_p → ℂ) (τ : Fin K → ℝ) (k k' : Fin K) (l : Fin L_p) :
    effPilotPrintedGt w p τ k k' l =
      pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (τ k' - τ k) : ℂ) +
        pilotExt (p k') (l : ℤ) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) :=
  rfl

/-- Repaired matched-filter evaluation for a single active later-arriving user `k < k'`
(Section II-B, Eq. (2)(b) and Eq. (3)):
the matched-filter sample equals `g k' * effPilot w p τ k k' l`, matching Fig. 3
and the zero-delay-error specialization of Eq. (41)(e). -/
theorem erratum_effPilot_gt_repaired {K L_p : ℕ} {T_s : ℝ}
    (w : PulseWaveform T_s) (g : Fin K → ℂ) (p : Fin K → Fin L_p → ℂ)
    (τ : Fin K → ℝ) (hmono : Monotone τ)
    (hspread : ∀ k₁ k₂ : Fin K, |τ k₁ - τ k₂| < T_s)
    {k k' : Fin K} (hk : k < k') (l : Fin L_p) :
    matchedFilterSample w (τ k) l
        (noiselessSignal w (fun i ↦ decide (i = k')) g p τ) =
      g k' *
        (pilotExt (p k') ((l : ℤ) - 1) * (w.autocorr (T_s - (τ k' - τ k)) : ℂ) +
          pilotExt (p k') (l : ℤ) * (w.autocorr (τ k' - τ k) : ℂ)) := by
  rw [← effPilot_of_gt w p τ hk l,
    matchedFilterSample_noiselessSignal_eq w (fun i ↦ decide (i = k')) g p τ hmono hspread k l,
    Finset.sum_eq_single k']
  · simp [effChannelGain_def]
  · intro i _ hi
    simp [effChannelGain_def, hi]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

/-- Concrete counterexample refuting the printed `k < k'` formula `effPilotPrintedGt` on lines
152 and 161 of `WCL.tex` under all standing system assumptions: for `rectWaveform 1 one_pos`,
`K = 2` active users (`α = ![true, true]`), `L_p = 3` pilot symbols, strictly monotone delays
`τ = ![0, 1 / 4]` (`|τ i - τ j| < 1`), unit-magnitude channels `g = ![1, 1]`, unit-energy pilots
`p = ![![1, 1, 1], ![1, -1, 1]]` (`∀ k l, |p^l_k|^2 = 1`), matched filter `k = 0 < k' = 1`, and
strictly interior pilot index `l = ⟨1, _⟩` (`0 < l` and `l + 1 < 3`), the true matched-filter
output equals `1 / 2`, whereas substituting `effPilotPrintedGt` gives `3 / 2 ≠ 1 / 2`. -/
theorem erratum_effPilot_gt_counterexample :
    let w := rectWaveform 1 one_pos
    let τ : Fin 2 → ℝ := ![0, 1 / 4]
    let α : Fin 2 → Bool := ![true, true]
    let g : Fin 2 → ℂ := ![1, 1]
    let p : Fin 2 → Fin 3 → ℂ := ![![1, 1, 1], ![1, -1, 1]]
    let l : Fin 3 := ⟨1, by decide⟩
    StrictMono τ ∧
      (∀ k₁ k₂ : Fin 2, |τ k₁ - τ k₂| < 1) ∧
      (∀ k' : Fin 2, ∀ l' : Fin 3, Complex.normSq (p k' l') = 1) ∧
      0 < (l : ℕ) ∧ (l : ℕ) + 1 < 3 ∧
      matchedFilterSample w (τ 0) l (noiselessSignal w α g p τ) = (1 / 2 : ℂ) ∧
      effChannelGain (α 0) (g 0) * p 0 l +
        effChannelGain (α 1) (g 1) * effPilotPrintedGt w p τ 0 1 l = (3 / 2 : ℂ) ∧
      effChannelGain (α 0) (g 0) * p 0 l +
          effChannelGain (α 1) (g 1) * effPilotPrintedGt w p τ 0 1 l ≠
        matchedFilterSample w (τ 0) l (noiselessSignal w α g p τ) := by
  intro w τ α g p l
  have hmono : StrictMono τ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [τ]
  have hspread : ∀ k₁ k₂ : Fin 2, |τ k₁ - τ k₂| < 1 := by
    intro k₁ k₂
    fin_cases k₁ <;> fin_cases k₂ <;> simp [τ] <;> norm_num
  have hunit : ∀ k' : Fin 2, ∀ l' : Fin 3, Complex.normSq (p k' l') = 1 := by
    intro k' l'
    fin_cases k' <;> fin_cases l' <;> simp [p]
  have hsample : matchedFilterSample w (τ 0) l (noiselessSignal w α g p τ) = (1 / 2 : ℂ) := by
    rw [show ((l : ℕ) : ℕ) = (l : ℕ) from rfl,
      matchedFilterSample_noiselessSignal_eq w α g p τ hmono.monotone hspread 0 l,
      Fin.sum_univ_two, effPilot_self, effPilot_of_gt w p τ (by decide : (0 : Fin 2) < 1) l]
    have h0 : ((l : ℤ) - 1) = ((0 : ℕ) : ℤ) := rfl
    have h1 : (l : ℤ) = ((1 : ℕ) : ℤ) := rfl
    rw [h0, h1, pilotExt_natCast (p 1) (by decide), pilotExt_natCast (p 1) (by decide)]
    have hτdiff : τ 1 - τ 0 = 1 / 4 := by simp [τ]
    have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [hτdiff, hsub,
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num),
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    simp only [α, g, p, l, effChannelGain_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte]
    norm_num
  have hprinted : effChannelGain (α 0) (g 0) * p 0 l +
      effChannelGain (α 1) (g 1) * effPilotPrintedGt w p τ 0 1 l = (3 / 2 : ℂ) := by
    rw [effPilotPrintedGt_def]
    have h0 : ((l : ℤ) - 1) = ((0 : ℕ) : ℤ) := rfl
    have h1 : (l : ℤ) = ((1 : ℕ) : ℤ) := rfl
    rw [h0, h1, pilotExt_natCast (p 1) (by decide), pilotExt_natCast (p 1) (by decide)]
    have hτdiff : τ 1 - τ 0 = 1 / 4 := by simp [τ]
    have hsub : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [hτdiff, hsub,
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num),
      rectWaveform_autocorr_of_nonneg_of_le 1 one_pos (by norm_num) (by norm_num)]
    simp only [α, g, p, l, effChannelGain_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      ↓reduceIte]
    norm_num
  refine ⟨hmono, hspread, hunit, by decide, by decide, hsample, hprinted, ?_⟩
  rw [hsample, hprinted]
  norm_num

/-! ### 2. Backward Message Mean Scaling Factor at $h^m_k$ (Line 330) -/

/-- Printed backward message mean formula on line 330 of `WCL.tex` (second line of Eq. (19)),
which multiplies the precision-weighted residual by the full belief variance `vH` instead of the
cavity variance `bwdHToDeltaVar vH vFwd l`. -/
noncomputable def bwdHToDeltaMeanWritten {L_p : ℕ} (vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (l : Fin L_p) : ℂ :=
  (vH : ℂ) * (muH / (vH : ℂ) - ∑ ζ ∈ pudExclWindow L_p l, muFwd ζ / (vFwd ζ : ℂ))

/-- Definitional unfolding of `bwdHToDeltaMeanWritten`. -/
theorem bwdHToDeltaMeanWritten_def {L_p : ℕ} (vH : ℝ) (muH : ℂ)
    (muFwd : Fin L_p → ℂ) (vFwd : Fin L_p → ℝ) (l : Fin L_p) :
    bwdHToDeltaMeanWritten vH muH muFwd vFwd l =
      (vH : ℂ) * (muH / (vH : ℂ) - ∑ ζ ∈ pudExclWindow L_p l, muFwd ζ / (vFwd ζ : ℂ)) :=
  rfl

/-- Repaired proportionality theorem for the backward message at variable node $h^m_k$
(`WCL.tex`, Section III-C.2, Eqs. (18)–(19), lines 320–332) using `bwdHToDeltaMean`. -/
theorem erratum_backward_mean_repaired {L_p : ℕ} {gammaHat : ℝ} (hgamma : 0 < gammaHat)
    (muFwd : Fin L_p → ℂ) {vFwd : Fin L_p → ℝ} (hv : ∀ ζ, 0 < vFwd ζ) (l : Fin L_p) :
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let vBwd := bwdHToDeltaVar vH vFwd l
    let muBwd := bwdHToDeltaMean vBwd vH muH muFwd vFwd l
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℂ,
      cnormalPDF muH vH h /
        (∏ ζ ∈ pudExclWindow L_p l, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
      C * cnormalPDF muBwd vBwd h :=
  cnormalPDF_bwd_cavity_eq hgamma muFwd hv l

/-- Concrete counterexample refuting the printed backward message mean formula on line 330 of
`WCL.tex` (Eq. (19)): for `L_p = 4`, `gammaHat = 1`, `vFwd = fun _ ↦ 1`,
`muFwd = fun _ ↦ 1`, and interior index `l = ⟨1, by decide⟩`, all standing positivity assumptions
hold, `bwdHToDeltaMean = 1 / 2`, `bwdHToDeltaMeanWritten = 1 / 5`, the two means differ, and
no constant `C : ℝ` makes the quotient equal `C * cnormalPDF muBwdWritten vBwd h` for all
`h : ℂ`. -/
theorem erratum_backward_mean_counterexample :
    let vFwd : Fin 4 → ℝ := fun _ ↦ 1
    let muFwd : Fin 4 → ℂ := fun _ ↦ 1
    let gammaHat : ℝ := 1
    let l : Fin 4 := ⟨1, by decide⟩
    let vH := beliefHVar vFwd gammaHat
    let muH := beliefHMean vH muFwd vFwd
    let vBwd := bwdHToDeltaVar vH vFwd l
    let muRep := bwdHToDeltaMean vBwd vH muH muFwd vFwd l
    let muWrit := bwdHToDeltaMeanWritten vH muH muFwd vFwd l
    0 < (l : ℕ) ∧ (l : ℕ) + 1 < 4 ∧ (pudExclWindow 4 l).card = 3 ∧
      0 < gammaHat ∧ (∀ ζ : Fin 4, 0 < vFwd ζ) ∧ 0 < vH ∧ 0 < vBwd ∧
      muRep = 1 / 2 ∧ muWrit = 1 / 5 ∧ muWrit ≠ muRep ∧
      ¬ ∃ C : ℝ, ∀ h : ℂ,
        cnormalPDF muH vH h / (∏ ζ ∈ pudExclWindow 4 l, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
          C * cnormalPDF muWrit vBwd h := by
  intro vFwd muFwd gammaHat l vH muH vBwd muRep muWrit
  have hS : pudExclWindow 4 l = {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by
    ext x
    fin_cases x <;> simp [l, pudExclWindow_def]
  have hcard : (pudExclWindow 4 l).card = 3 := by
    rw [hS]
    decide
  have hvH : vH = 1 / 5 := by
    simp only [vH, beliefHVar_def, vFwd, gammaHat]
    norm_num
  have hmuH : muH = 4 / 5 := by
    simp only [muH, beliefHMean_def, hvH, muFwd, vFwd]
    norm_num
  have hvBwd : vBwd = 1 / 2 := by
    simp only [vBwd, bwdHToDeltaVar_def, hvH, hS, vFwd]
    norm_num
  have hmuRep : muRep = 1 / 2 := by
    simp only [muRep, bwdHToDeltaMean_def, hvBwd, hmuH, hvH, hS, muFwd, vFwd]
    norm_num
  have hmuWrit : muWrit = 1 / 5 := by
    simp only [muWrit, bwdHToDeltaMeanWritten_def, hvH, hmuH, hS, muFwd, vFwd]
    norm_num
  refine ⟨by decide, by decide, hcard, by norm_num, fun _ ↦ by norm_num,
    by rw [hvH]; norm_num, by rw [hvBwd]; norm_num, hmuRep, hmuWrit, ?_, ?_⟩
  · rw [hmuWrit, hmuRep]
    norm_num
  · rintro ⟨C, hC⟩
    obtain ⟨C₀, hC₀Pos, hrep⟩ :=
      erratum_backward_mean_repaired (L_p := 4) (gammaHat := 1) (by norm_num) muFwd
        (vFwd := vFwd) (fun _ ↦ by norm_num) l
    change ∀ h : ℂ, cnormalPDF muH vH h /
      (∏ ζ ∈ pudExclWindow 4 l, cnormalPDF (muFwd ζ) (vFwd ζ) h) =
      C₀ * cnormalPDF muRep vBwd h at hrep
    have h0 := (hrep 0).symm.trans (hC 0)
    have h1 := (hrep 1).symm.trans (hC 1)
    rw [hmuRep, hvBwd, hmuWrit] at h0 h1
    have hv12 : (0 : ℝ) < 1 / 2 := by norm_num
    rw [cnormalPDF_eq hv12, cnormalPDF_eq hv12] at h0 h1
    simp only [Complex.normSq_apply] at h0 h1
    norm_num at h0 h1
    have hCNe : C ≠ 0 := by
      intro hCz
      rw [hCz, zero_mul] at h0
      have hpos : 0 < C₀ * (Real.exp (-(1 / 2 : ℝ)) / (Real.pi * (1 / 2))) := by positivity
      linarith
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hCEq : C * (Real.exp (-(2 / 25 : ℝ)) / (Real.pi * (1 / 2))) =
        C * (Real.exp (-(32 / 25 : ℝ)) / (Real.pi * (1 / 2))) :=
      h0.symm.trans h1
    have hexpEq : Real.exp (-(2 / 25 : ℝ)) = Real.exp (-(32 / 25 : ℝ)) := by
      have h01 : (C / (Real.pi * (1 / 2))) * Real.exp (-(2 / 25 : ℝ)) =
          (C / (Real.pi * (1 / 2))) * Real.exp (-(32 / 25 : ℝ)) := by
        linear_combination hCEq
      exact mul_left_cancel₀ (by simp [hCNe, hpi]) h01
    rw [Real.exp_eq_exp] at hexpEq
    norm_num at hexpEq

/-! ### 3. Shape-Belief Exponent Factorization at $\epsilon$ (Line 373) -/

/-- Printed right-hand side for the shape-parameter belief $b^t(\epsilon)$ on line 373 of `WCL.tex`
(Eq. (25)), which factors $(\epsilon - 1)$ outside $-\eta \hat{\gamma}_k$. -/
noncomputable def beliefEpsPrinted {K : ℕ} (a r : Fin K → ℝ) (eps eta : ℝ) : ℝ :=
  (eta ^ eps / Real.Gamma eps) ^ K *
    Real.exp
      ((eps - 1) *
        ∑ k : Fin K,
          ((∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure (a k) (r k)) -
            eta * (a k / r k)))

/-- Definitional unfolding of `beliefEpsPrinted`. -/
theorem beliefEpsPrinted_def {K : ℕ} (a r : Fin K → ℝ) (eps eta : ℝ) :
    beliefEpsPrinted a r eps eta =
      (eta ^ eps / Real.Gamma eps) ^ K *
        Real.exp
          ((eps - 1) *
            ∑ k : Fin K,
              ((∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure (a k) (r k)) -
                eta * (a k / r k))) :=
  rfl

/-- Repaired $K$-user product theorem for $b^t(\epsilon) \propto
\prod_{k=1}^K I^t_{f^k_\gamma \to \epsilon}(\epsilon)$ (`WCL.tex`, Section III-C.3, Eq. (25),
lines 370–375). -/
theorem erratum_belief_eps_repaired {K : ℕ} {a r : Fin K → ℝ}
    (ha : ∀ k, 0 < a k) (hr : ∀ k, 0 < r k)
    {eps eta : ℝ} (heps : 0 < eps) (heta : 0 < eta) :
    (∏ k : Fin K,
      Real.exp (∫ γ : ℝ, Real.log (fnPriorGamma γ eps eta)
        ∂ProbabilityTheory.gammaMeasure (a k) (r k))) =
      (eta ^ eps / Real.Gamma eps) ^ K *
        Real.exp
          ((eps - 1) *
            (∑ k : Fin K, ∫ γ : ℝ, Real.log γ
              ∂ProbabilityTheory.gammaMeasure (a k) (r k)) -
            ∑ k : Fin K, eta * (a k / r k)) :=
  belief_eps_prod_eq ha hr heps heta

/-- Concrete counterexample refuting the printed exponent factorization on line 373 of `WCL.tex`
(Eq. (25)): for `K = 2` users with positive Gamma belief parameters `a = ![1, 2]`, `r = ![1, 1]`,
and prior rate `eta = 1 > 0`, no proportionality constant `C : ℝ` makes the product
$\prod_k I^t_{f^k_\gamma \to \epsilon}(\epsilon)$ equal `C * beliefEpsPrinted a r eps eta` for all
`eps > 0`. -/
theorem erratum_belief_eps_counterexample :
    let a : Fin 2 → ℝ := ![1, 2]
    let r : Fin 2 → ℝ := ![1, 1]
    let eta : ℝ := 1
    (∀ k : Fin 2, 0 < a k) ∧ (∀ k : Fin 2, 0 < r k) ∧ 0 < eta ∧
      ¬ ∃ C : ℝ, ∀ eps : ℝ, 0 < eps →
        (∏ k : Fin 2,
          Real.exp (∫ γ : ℝ, Real.log (fnPriorGamma γ eps eta)
            ∂ProbabilityTheory.gammaMeasure (a k) (r k))) =
          C * beliefEpsPrinted a r eps eta := by
  intro a r eta
  have ha : ∀ k : Fin 2, 0 < a k := by
    intro k; fin_cases k <;> simp [a]
  have hr : ∀ k : Fin 2, 0 < r k := by
    intro k; fin_cases k <;> simp [r]
  refine ⟨ha, hr, zero_lt_one, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hC 1 zero_lt_one
  have h2 := hC 2 zero_lt_two
  rw [erratum_belief_eps_repaired ha hr zero_lt_one zero_lt_one, beliefEpsPrinted_def] at h1
  rw [erratum_belief_eps_repaired ha hr zero_lt_two zero_lt_one, beliefEpsPrinted_def] at h2
  have hsum_ar : ∑ k : Fin 2, eta * (a k / r k) = 3 := by
    rw [Fin.sum_univ_two]
    simp [a, r, eta]
    norm_num
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [Finset.sum_sub_distrib, hsum_ar] at h1 h2
  simp only [eta, Real.one_rpow, Real.Gamma_one, hG2, div_self one_ne_zero, one_pow,
    one_mul, sub_self, zero_mul, zero_sub] at h1 h2
  norm_num at h1 h2
  have hC1 : C = 1 := by
    have hpos : 0 < Real.exp ((∑ x : Fin 2,
        ∫ γ : ℝ, Real.log γ ∂ProbabilityTheory.gammaMeasure (a x) (r x)) - 3) :=
      Real.exp_pos _
    nlinarith
  rw [hC1] at h1
  have hexp0 : Real.exp (-3 : ℝ) = Real.exp 0 := by simp [h1]
  have hbad := Real.exp_injective hexp0
  norm_num at hbad

/-! ### 4. Mean-Field Forward Message from $f^{m,k}_{y(l)}$ to $\lambda_k$ (Line 419) -/

/-- Repaired mean-field forward message theorem for Eq. (32) (`WCL.tex`, Section III-C.4,
lines 416–421): evaluating $\exp\big(\int b^t(z)\,\ln f^{m,k}_{y(l)}(z, \lambda)\,dz\big)$ with
$b^t(z) = \mathcal{CN}(z; \mu_z, v_z)$ and
$f^{m,k}_{y(l)}(z, \lambda) = \mathrm{fnObs}\,y\,z\,\lambda$
gives $(\lambda / \pi)\exp(-\lambda(|y - \mu_z|^2 + v_z))$. -/
theorem erratum_mf_lambda_message_repaired
    (y muZ : ℂ) {vZ lam : ℝ} (hv : 0 < vZ) (hlam : 0 < lam) :
    Real.exp (∫ z : ℂ, cnormalPDF muZ vZ z * Real.log (fnObs y z lam)) =
      (lam / Real.pi) * Real.exp (-lam * (Complex.normSq (y - muZ) + vZ)) :=
  mf_fy_to_lam_eq y muZ hv hlam

/-- Concrete counterexample refuting line 419 of `WCL.tex` (Eq. (32)), which prints that
$I^t_{f^{m,k}_{y(l)} \to \lambda_k}(\lambda_k) \propto \mathcal{CN}(z^{m,k}_l; y^m_k(l),
\hat{\lambda}_k^{-1})$: for `y = 1`, `muZ = 1`, `vZ = 1 > 0`, `lamHat = 1 > 0`, and any `z₀ : ℂ`,
no constant `c : ℝ` satisfies `cnormalPDF y lamHat⁻¹ z₀ = c * exp(...)` for all `lam > 0`. -/
theorem erratum_mf_lambda_message_counterexample (z₀ : ℂ) :
    let y : ℂ := 1
    let muZ : ℂ := 1
    let vZ : ℝ := 1
    let lamHat : ℝ := 1
    0 < vZ ∧ 0 < lamHat ∧
      ¬ ∃ c : ℝ, ∀ lam : ℝ, 0 < lam →
        cnormalPDF y lamHat⁻¹ z₀ =
          c * Real.exp
            (∫ z : ℂ, cnormalPDF muZ vZ z * Real.log (fnObs y z lam)) := by
  intro y muZ vZ lamHat
  refine ⟨zero_lt_one, zero_lt_one, ?_⟩
  rintro ⟨c, hc⟩
  have h1 := hc 1 zero_lt_one
  have h2 := hc 2 zero_lt_two
  rw [erratum_mf_lambda_message_repaired y muZ zero_lt_one zero_lt_one] at h1
  rw [erratum_mf_lambda_message_repaired y muZ zero_lt_one zero_lt_two] at h2
  have hns : Complex.normSq (y - muZ) + vZ = 1 := by simp [y, muZ, vZ]
  rw [hns] at h1 h2
  simp only [mul_one] at h1 h2
  have hlhs_pos : 0 < cnormalPDF y lamHat⁻¹ z₀ :=
    cnormalPDF_pos (by simp [lamHat]) z₀
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcNe : c ≠ 0 := by
    intro hcz
    rw [hcz, zero_mul] at h1
    exact hlhs_pos.ne' h1
  have hexpEq : Real.exp (-(1 : ℝ)) = 2 * Real.exp (-(2 : ℝ)) := by
    have h12 := h1.symm.trans h2
    have hrew : (c / Real.pi) * Real.exp (-(1 : ℝ)) =
        (c / Real.pi) * (2 * Real.exp (-(2 : ℝ))) := by
      linear_combination h12
    exact mul_left_cancel₀ (div_ne_zero hcNe hpi) hrew
  have h2Lt : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hexp1 : Real.exp 1 = 2 := by
    have h2' : Real.exp (-(2 : ℝ)) = (Real.exp 1)⁻¹ * (Real.exp 1)⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]
      ring_nf
    have h1' : Real.exp (-(1 : ℝ)) = (Real.exp 1)⁻¹ := Real.exp_neg 1
    rw [h1', h2'] at hexpEq
    have hexpNe : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp at hexpEq
    exact hexpEq
  linarith

end Papers.arxiv_2305_09954
