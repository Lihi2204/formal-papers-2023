module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong-Min Shin, Won-Yong Shin, "Unveiling
   the Unseen Potential of Graph Learning through MLPs: Effective Graph Learners Using
   Propagation-Embracing MLPs", arXiv:2311.11759 (v1), https://arxiv.org/abs/2311.11759v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11759.HomophilyPropagation

/-!
# Self-Correction Intervals and Acceptable Error Bounds for P&D Propagation

Formalization of Section 7 (`\label{section:theoreticalanalysis}`, Theorem 2
`\label{theorem:smoothingcorrectionwitherror}`, Equation (9)
`\label{equation:smoothingcorrectionwitherror}`, and Equation (10)), the Appendix A margin
derivation (Equation (A.10)), and Appendix B (Corollary 3 `\label{corollary:appendix}`, Equation
(B.1), and Equations (B.3)–(B.4) `\label{eq:intermediate}`) of
Yong-Min Shin and Won-Yong Shin, *Unveiling the Unseen Potential of Graph Learning through MLPs:
Effective Graph Learners Using Propagation-Embracing MLPs* (`arXiv:2311.11759v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_11759.IsCorrectedAt`, `Papers.arxiv_2311_11759.isCorrectedAt_init_iff`,
  `Papers.arxiv_2311_11759.isCorrectedAt_pdStep_iff_exact`: strict argmax correctness at `v₀`
  and exact necessary-and-sufficient threshold after one step of P&D propagation.
- `Papers.arxiv_2311_11759.selfCorrectionExactConst`,
  `Papers.arxiv_2311_11759.selfCorrectionApproxConst`,
  `Papers.arxiv_2311_11759.selfCorrectionErrorShift`,
  `Papers.arxiv_2311_11759.betaQEps_sub_betaPrimeQEps`,
  `Papers.arxiv_2311_11759.exact_margin_sub_approx_margin`,
  `Papers.arxiv_2311_11759.exact_threshold_le_approx_threshold`,
  `Papers.arxiv_2311_11759.exact_threshold_lt_approx_threshold`: exact vs. approximate
  homophily-confidence constants, error shift `b(ε)`, and nonnegative remainder identity.
- `Papers.arxiv_2311_11759.self_correction_with_error_open_left`,
  `Papers.arxiv_2311_11759.self_correction_with_error`,
  `Papers.arxiv_2311_11759.self_correction_expected_with_error_open_left`,
  `Papers.arxiv_2311_11759.self_correction_expected_with_error`: Theorem 2
  for both deterministic neighbor-group predictions and independent-error expectations.
- `Papers.arxiv_2311_11759.self_correction_single_error_open_left`,
  `self_correction_single_error`: Corollary 3 for single-node teacher error (`ε = 0`).
- `Papers.arxiv_2311_11759.strictMono_exact_threshold_eps`,
  `Papers.arxiv_2311_11759.strictMono_approx_threshold_eps`,
  `Papers.arxiv_2311_11759.maxErrorTolerance`,
  `Papers.arxiv_2311_11759.approx_margin_pos_at_p_one_iff`,
  `Papers.arxiv_2311_11759.lt_maxErrorTolerance_of_approx_margin_pos`,
  `Papers.arxiv_2311_11759.strictMonoOn_maxErrorTolerance`,
  `Papers.arxiv_2311_11759.exactMaxErrorTolerance`,
  `Papers.arxiv_2311_11759.maxErrorTolerance_lt_exactMaxErrorTolerance`,
  `Papers.arxiv_2311_11759.exact_margin_pos_iff_lt_exactMaxErrorTolerance`: monotonicity of the
  lower `q`-threshold in `ε`, the approximate-margin error upper bound (Equation (10)), its strict
  monotonicity in homophily `h`, and the sharp exact-margin error bound `ε < (|Y| - 1) / |Y|`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.11759v1`):
- Section 7 (`\label{section:theoreticalanalysis}`,
  Equation (9) `\label{equation:smoothingcorrectionwitherror}`, and Equation (10), `main.tex`
  lines 779–796): `selfCorrectionApproxConst`, `selfCorrectionErrorShift`,
  `self_correction_with_error_open_left`, `self_correction_with_error`,
  `self_correction_expected_with_error_open_left`, `self_correction_expected_with_error`,
  `strictMono_exact_threshold_eps`, `strictMono_approx_threshold_eps`, `maxErrorTolerance`,
  `approx_margin_pos_at_p_one_iff`, `lt_maxErrorTolerance_of_approx_margin_pos`,
  `strictMonoOn_maxErrorTolerance`, `exactMaxErrorTolerance`,
  `maxErrorTolerance_lt_exactMaxErrorTolerance`,
  `exact_margin_pos_iff_lt_exactMaxErrorTolerance`.
- Appendix A (`\label{section:SupplHomophily}`, Equation (A.10), `main.tex` lines 978–983):
  `betaQEps_sub_betaPrimeQEps`, `exact_margin_sub_approx_margin`,
  `isCorrectedAt_pdStep_iff_exact`, `exact_threshold_le_approx_threshold`,
  `exact_threshold_lt_approx_threshold`.
- Appendix B (`\label{corollary:appendix}`, Equation (B.1), and Equations (B.3)–(B.4)
  `\label{eq:intermediate}`, `main.tex` lines 992–1031):
  `self_correction_single_error_open_left`, `self_correction_single_error`.

## Formalization Notes

1. Left-endpoint strictness in `\label{theorem:smoothingcorrectionwitherror}` (Equation (9)) and
   `\label{corollary:appendix}` (Equation (B.1)): strict dominance
   `\beta_{q,\epsilon} > \beta'_{q,\epsilon}` in Equations (A.10) and (B.4) holds unconditionally
   on the half-open interval `(\max(0, \dots), 1/|\mathcal{Y}|]`
   (`self_correction_with_error_open_left`, `self_correction_single_error_open_left`) and on the
   closed interval `[\max(0, \dots), 1/|\mathcal{Y}|]` whenever `h < 1 ∨ p < 1` (for `0 < ε < 1`)
   or `h < 1 ∧ p < 1` (for `ε = 0`) or the approximate threshold is negative
   (`self_correction_with_error`, `self_correction_single_error`). At `h = p = 1` (or `p = 1` when
   `ε = 0`) with nonnegative threshold, the exact and approximate thresholds coincide and produce a
   tie `\beta_{q,\epsilon} = \beta'_{q,\epsilon}` at the left endpoint (see `Examples.lean` and
   `README.md#formalization-notes`).
2. Exact vs. approximate error tolerance in Equation (10) (`main.tex` lines 792–796):
   `\epsilon < (|\mathcal{Y}| h - 1) / ((|\mathcal{Y}| + 1) h - 1)` is the necessary upper bound on
   `\epsilon` for the approximate margin `C - b(\epsilon)` to be positive
   (`lt_maxErrorTolerance_of_approx_margin_pos`, sharp at `p = 1` by
   `approx_margin_pos_at_p_one_iff`); however, for `1 / |\mathcal{Y}| < h < 1`, exact one-step
   self-correction from `q < 1 / |\mathcal{Y}|` remains possible up to the strictly larger bound
   `\epsilon < (|\mathcal{Y}| - 1) / |\mathcal{Y}|`
   (`exact_margin_pos_iff_lt_exactMaxErrorTolerance`, `Examples.lean`, and
   `README.md#formalization-notes`).
-/

public section

noncomputable section

open Finset Matrix

namespace Papers.arxiv_2311_11759

/-! ### 1. Exact Margin Factorization and Threshold Comparison -/

/-- Strict argmax correctness at `v₀` for ground-truth class `c₀`:
`∀ c ≠ c₀, P v₀ c < P v₀ c₀`. -/
def IsCorrectedAt {V Y : Type*} (P : Matrix V Y ℝ) (v₀ : V) (c₀ : Y) : Prop :=
  ∀ c : Y, c ≠ c₀ → P v₀ c < P v₀ c₀

/-- Definitional expansion of `IsCorrectedAt`. -/
theorem isCorrectedAt_def {V Y : Type*} (P : Matrix V Y ℝ) (v₀ : V) (c₀ : Y) :
    IsCorrectedAt P v₀ c₀ ↔ ∀ c : Y, c ≠ c₀ → P v₀ c < P v₀ c₀ := by rfl

/-- Pre-propagation correctness characterization at `v₀`: `IsCorrectedAt P v₀ c₀ ↔ 1 / |Y| < q`. -/
theorem isCorrectedAt_init_iff {V Y : Type*} [Fintype V] [Fintype Y]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {h p ε : ℝ} {v₀ : V} {c₀ : Y}
    {q : ℝ} {P : Matrix V Y ℝ} (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P) :
    IsCorrectedAt P v₀ c₀ ↔ 1 / (Fintype.card Y : ℝ) < q := by
  rcases (isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht with
    ⟨_, _, hY, hP₀, hP_ne, _, _⟩
  have hY_nt : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, hc₁⟩ := exists_ne c₀
  have hY' : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
  have hK_pos : (0 : ℝ) < Fintype.card Y := by linarith
  have hK1_pos : (0 : ℝ) < (Fintype.card Y : ℝ) - 1 := by linarith
  have hq_iff : (1 - q) / ((Fintype.card Y : ℝ) - 1) < q ↔ 1 / (Fintype.card Y : ℝ) < q := by
    rw [div_lt_iff₀ hK1_pos, div_lt_iff₀ hK_pos]
    constructor <;> intro hlt <;> nlinarith
  rw [isCorrectedAt_def]
  refine ⟨fun hcorr ↦ ?_, fun hlt c hc ↦ ?_⟩
  · have h1 := hcorr c₁ hc₁
    rwa [hP_ne c₁ hc₁, hP₀, hq_iff] at h1
  · rw [hP_ne c hc, hP₀]
    exact hq_iff.mpr hlt

/-- Exact homophily-confidence constant `(K / (K - 1)) * (h - 1 / K) * (p - 1 / K)`. -/
def selfCorrectionExactConst (K : ℕ) (h p : ℝ) : ℝ :=
  (K : ℝ) / ((K : ℝ) - 1) * (h - 1 / (K : ℝ)) * (p - 1 / (K : ℝ))

/-- Definitional expansion of `selfCorrectionExactConst`. -/
theorem selfCorrectionExactConst_def (K : ℕ) (h p : ℝ) :
    selfCorrectionExactConst K h p =
      (K : ℝ) / ((K : ℝ) - 1) * (h - 1 / (K : ℝ)) * (p - 1 / (K : ℝ)) := by rfl

/-- Approximate homophily-confidence constant `C = (1 + 1 / K) * h * p - (h + p) / K`. -/
def selfCorrectionApproxConst (K : ℕ) (h p : ℝ) : ℝ :=
  (1 + 1 / (K : ℝ)) * h * p - (h + p) / (K : ℝ)

/-- Definitional expansion of `selfCorrectionApproxConst`. -/
theorem selfCorrectionApproxConst_def (K : ℕ) (h p : ℝ) :
    selfCorrectionApproxConst K h p = (1 + 1 / (K : ℝ)) * h * p - (h + p) / (K : ℝ) := by rfl

/-- Error-induced threshold penalty `b(ε) = (C + h * p / K) * ε`. -/
def selfCorrectionErrorShift (K : ℕ) (h p ε : ℝ) : ℝ :=
  (selfCorrectionApproxConst K h p + h * p / (K : ℝ)) * ε

/-- Definitional expansion of `selfCorrectionErrorShift`. -/
theorem selfCorrectionErrorShift_def (K : ℕ) (h p ε : ℝ) :
    selfCorrectionErrorShift K h p ε =
      (selfCorrectionApproxConst K h p + h * p / (K : ℝ)) * ε := by rfl

@[simp]
theorem selfCorrectionErrorShift_zero (K : ℕ) (h p : ℝ) :
    selfCorrectionErrorShift K h p 0 = 0 := by
  simp [selfCorrectionErrorShift_def]

/-- Exact score difference `\beta_{q, \epsilon} - \beta'_{q, \epsilon}` for `2 ≤ K`. -/
theorem betaQEps_sub_betaPrimeQEps {K : ℕ} (hK : 2 ≤ K) (γ h p ε q : ℝ) :
    betaQEps K γ h p ε q - betaPrimeQEps K γ h p ε q =
      (1 - γ) * ((K : ℝ) / ((K : ℝ) - 1)) * (q - 1 / (K : ℝ)) +
        γ * ((K : ℝ) / ((K : ℝ) - 1)) * (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) *
          selfCorrectionExactConst K h p := by
  have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [betaQEps_def, betaPrimeQEps_def, selfCorrectionExactConst_def]
  field_simp [hK0, hK1]
  ring

/-- Closed-form decomposition of the gap between the exact post-propagation margin
`(1 - K / (K - 1) * ε) * C_exact` and the approximate margin `C - b(ε)`. -/
theorem exact_margin_sub_approx_margin {K : ℕ} (hK : 2 ≤ K) (h p ε : ℝ) :
    (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p -
      (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) =
    (((K : ℝ) - 1) * (1 - ε) * (1 - h) * (1 - p) +
      ε * (((K : ℝ) * p - 1) * (1 - h) + ((K : ℝ) * h - 1) * (1 - p) + (1 - h) * (1 - p))) /
      ((K : ℝ) * ((K : ℝ) - 1) ^ 2) := by
  have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK0 : (K : ℝ) ≠ 0 := by linarith
  have hK1 : (K : ℝ) - 1 ≠ 0 := by linarith
  rw [selfCorrectionExactConst_def, selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
  field_simp [hK0, hK1]
  ring

/-- On `h, p ∈ (1 / K, 1]`, `ε ∈ [0, 1]`, and `γ ∈ (0, 1)`, the exact self-correction lower
threshold never exceeds the approximate threshold `1 / K - γ / (1 - γ) * (C - b(ε))`. -/
theorem exact_threshold_le_approx_threshold {K : ℕ} {γ h p ε : ℝ}
    (hK : 2 ≤ K) (hh₀ : 1 / (K : ℝ) < h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (K : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    1 / (K : ℝ) -
        γ / (1 - γ) * (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p ≤
      1 / (K : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hKh : 0 < (K : ℝ) * h - 1 := by have := (div_lt_iff₀ hK_pos).mp hh₀; linarith
  have hKp : 0 < (K : ℝ) * p - 1 := by have := (div_lt_iff₀ hK_pos).mp hp₀; linarith
  have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh₁
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hgap : 0 ≤ (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p -
      (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) := by
    rw [exact_margin_sub_approx_margin hK]
    positivity
  have := mul_nonneg (div_pos hγ₀ (sub_pos.mpr hγ₁)).le hgap
  linarith

/-- Strict inequality between the exact and approximate self-correction lower thresholds holds
whenever `0 < (1 - h) * (1 - p)` or `0 < ε ∧ (h < 1 ∨ p < 1)`. -/
theorem exact_threshold_lt_approx_threshold {K : ℕ} {γ h p ε : ℝ}
    (hK : 2 ≤ K) (hh₀ : 1 / (K : ℝ) < h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (K : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (hstrict : 0 < (1 - h) * (1 - p) ∨ (0 < ε ∧ (h < 1 ∨ p < 1))) :
    1 / (K : ℝ) -
        γ / (1 - γ) * (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p <
      1 / (K : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK1_ge1 : (1 : ℝ) ≤ (K : ℝ) - 1 := by linarith
  have hKh : 0 < (K : ℝ) * h - 1 := by have := (div_lt_iff₀ hK_pos).mp hh₀; linarith
  have hKp : 0 < (K : ℝ) * p - 1 := by have := (div_lt_iff₀ hK_pos).mp hp₀; linarith
  have h1h : 0 ≤ 1 - h := sub_nonneg.mpr hh₁
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁
  have h1ε : 0 ≤ 1 - ε := sub_nonneg.mpr hε₁
  have hnum_pos : 0 < ((K : ℝ) - 1) * (1 - ε) * (1 - h) * (1 - p) +
      ε * (((K : ℝ) * p - 1) * (1 - h) + ((K : ℝ) * h - 1) * (1 - p) + (1 - h) * (1 - p)) := by
    rcases hstrict with hhp | ⟨hε_pos, hh_lt | hp_lt⟩
    · have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left h1ε hK1_ge1) hhp.le
      have : 0 ≤ ε * (((K : ℝ) * p - 1) * (1 - h) + ((K : ℝ) * h - 1) * (1 - p)) := by positivity
      linarith
    · have : 0 ≤ ((K : ℝ) - 1) * (1 - ε) * (1 - h) * (1 - p) := by positivity
      have := mul_pos hε_pos (mul_pos hKp (sub_pos.mpr hh_lt))
      have : 0 ≤ ε * (((K : ℝ) * h - 1) * (1 - p) + (1 - h) * (1 - p)) := by positivity
      linarith
    · have : 0 ≤ ((K : ℝ) - 1) * (1 - ε) * (1 - h) * (1 - p) := by positivity
      have := mul_pos hε_pos (mul_pos hKh (sub_pos.mpr hp_lt))
      have : 0 ≤ ε * (((K : ℝ) * p - 1) * (1 - h) + (1 - h) * (1 - p)) := by positivity
      linarith
  have hgap : 0 < (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p -
      (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) := by
    rw [exact_margin_sub_approx_margin hK]
    exact div_pos hnum_pos (by positivity)
  have := mul_pos (div_pos hγ₀ (sub_pos.mpr hγ₁)) hgap
  linarith

private lemma approx_margin_neg_of_le_inv_card {K : ℕ} {h p ε : ℝ}
    (hK : 2 ≤ K) (hh₀ : 0 ≤ h) (hh_le : h ≤ 1 / (K : ℝ))
    (hp₀ : 1 / (K : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε < 0 := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hK_pos) hp₀
  have hKh : (K : ℝ) * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hh_le hK_pos.le
    rwa [mul_one_div_cancel hK_pos.ne'] at this
  have hrew : (K : ℝ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) =
      (1 - ε) * (p * ((K : ℝ) * h - 1) - h * (1 - p)) - ε * h * p := by
    rw [selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    field_simp [hK_pos.ne']
    ring
  have hprod_neg :
      (K : ℝ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) < 0 := by
    rw [hrew]
    rcases eq_or_lt_of_le hh₀ with rfl | hh_pos
    · have := mul_pos (sub_pos.mpr hε₁) hp_pos
      linarith
    · have hterm1 : (1 - ε) * (p * ((K : ℝ) * h - 1) - h * (1 - p)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hε₁).le
          (by nlinarith [sub_nonneg.mpr hp₁])
      have hterm2 : 0 < ε * h * p := mul_pos (mul_pos hε₀ hh_pos) hp_pos
      linarith
  nlinarith

private lemma approxConst_neg_of_le_inv_card {K : ℕ} {h p : ℝ}
    (hK : 2 ≤ K) (hh₀ : 0 ≤ h) (hh_le : h ≤ 1 / (K : ℝ))
    (hp₀ : 1 / (K : ℝ) < p) (hp₁ : p ≤ 1) (hstrict : h < 1 / (K : ℝ) ∨ p < 1) :
    selfCorrectionApproxConst K h p < 0 := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hK_pos) hp₀
  have hKh : (K : ℝ) * h ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hh_le hK_pos.le
    rwa [mul_one_div_cancel hK_pos.ne'] at this
  have hrew : (K : ℝ) * selfCorrectionApproxConst K h p =
      p * ((K : ℝ) * h - 1) - h * (1 - p) := by
    rw [selfCorrectionApproxConst_def]
    field_simp [hK_pos.ne']
    ring
  have hprod_neg : (K : ℝ) * selfCorrectionApproxConst K h p < 0 := by
    rw [hrew]
    rcases hstrict with hh_lt | hp_lt
    · have hKh_lt : (K : ℝ) * h < 1 := by
        have := mul_lt_mul_of_pos_left hh_lt hK_pos
        rwa [mul_one_div_cancel hK_pos.ne'] at this
      have : p * ((K : ℝ) * h - 1) < 0 := mul_neg_of_pos_of_neg hp_pos (by linarith)
      have : 0 ≤ h * (1 - p) := mul_nonneg hh₀ (sub_nonneg.mpr hp₁)
      linarith
    · rcases eq_or_lt_of_le hh₀ with rfl | hh_pos
      · linarith
      · have : p * ((K : ℝ) * h - 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hp_pos.le (by linarith)
        have : 0 < h * (1 - p) := mul_pos hh_pos (sub_pos.mpr hp_lt)
        linarith
  nlinarith

/-! ### 2. Self-Correction Theorems (Theorem 2 and Corollary 3) -/

section SelfCorrectionTheorems

variable {V Y : Type*} [Fintype V] [DecidableEq V] [Fintype Y]
variable {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} {γ h p ε : ℝ}
variable {v₀ : V} {c₀ : Y} {q : ℝ} {P : Matrix V Y ℝ}

/-- Necessary and sufficient exact threshold condition for one-step P&D self-correction at `v₀`
when `γ < 1` under `IsImperfectTeacherAt`. -/
theorem isCorrectedAt_pdStep_iff_exact (hγ : γ < 1)
    (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ ↔
      1 / (Fintype.card Y : ℝ) - γ / (1 - γ) *
        (1 - (Fintype.card Y : ℝ) / ((Fintype.card Y : ℝ) - 1) * ε) *
        selfCorrectionExactConst (Fintype.card Y) h p < q := by
  let K : ℝ := Fintype.card Y
  have hY : 2 ≤ Fintype.card Y := ((isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht).2.2.1
  have hY_nt : Nontrivial Y := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c₁, hc₁⟩ := exists_ne c₀
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ
  have hY' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hY
  have hfac_pos : 0 < (1 - γ) * (K / (K - 1)) :=
    mul_pos h1γ_pos (div_pos (by linarith) (by linarith))
  have hdiff_iff :
      betaPrimeQEps (Fintype.card Y) γ h p ε q < betaQEps (Fintype.card Y) γ h p ε q ↔
        1 / K - γ / (1 - γ) * (1 - K / (K - 1) * ε) *
          selfCorrectionExactConst (Fintype.card Y) h p < q := by
    rw [← sub_pos, betaQEps_sub_betaPrimeQEps hY]
    have hrew : (1 - γ) * (K / (K - 1)) * (q - 1 / K) +
        γ * (K / (K - 1)) * (1 - K / (K - 1) * ε) * selfCorrectionExactConst (Fintype.card Y) h p =
        (1 - γ) * (K / (K - 1)) * (q - (1 / K - γ / (1 - γ) * (1 - K / (K - 1) * ε) *
          selfCorrectionExactConst (Fintype.card Y) h p)) := by
      have h1γ_ne : 1 - γ ≠ 0 := h1γ_pos.ne'
      field_simp [h1γ_ne]
      ring
    dsimp only [K] at hrew ⊢
    rw [hrew, mul_pos_iff_of_pos_left hfac_pos, sub_pos]
  rw [isCorrectedAt_def]
  refine ⟨fun hcorr ↦ ?_, fun hlt c hc ↦ ?_⟩
  · have h1 := hcorr c₁ hc₁
    rwa [pdStep_imperfect_other_apply ht γ hc₁, pdStep_imperfect_true_apply ht γ, hdiff_iff] at h1
  · rw [pdStep_imperfect_other_apply ht γ hc, pdStep_imperfect_true_apply ht γ]
    exact hdiff_iff.mpr hlt

private theorem self_correction_with_error_open_left_of_imperfect
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P)
    (hq : q ∈ Set.Ioc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ))) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ := by
  have hY : 2 ≤ Fintype.card Y := ((isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht).2.2.1
  rcases le_or_gt h (1 / (Fintype.card Y : ℝ)) with hh_le | hh_gt
  · exfalso
    have hm_neg := approx_margin_neg_of_le_inv_card hY hh₀ hh_le hp₀ hp₁ hε₀ hε₁
    have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hm_neg
    have := (le_max_right 0 _).trans hq.1.le
    linarith [hq.2]
  · rw [isCorrectedAt_pdStep_iff_exact hγ₁ ht]
    exact lt_of_le_of_lt ((exact_threshold_le_approx_threshold hY hh_gt hh₁ hp₀ hp₁
      hε₀.le hε₁.le hγ₀ hγ₁).trans (le_max_right 0 _)) hq.1

private theorem self_correction_with_error_of_imperfect
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (ht : IsImperfectTeacherAt G d h p ε v₀ c₀ q P)
    (hq : q ∈ Set.Icc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ)))
    (hdeg : h < 1 ∨ p < 1 ∨ 1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε) < 0) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ := by
  have hY : 2 ≤ Fintype.card Y := ((isImperfectTeacherAt_def G d h p ε v₀ c₀ q P).mp ht).2.2.1
  rcases le_or_gt h (1 / (Fintype.card Y : ℝ)) with hh_le | hh_gt
  · exfalso
    have hm_neg := approx_margin_neg_of_le_inv_card hY hh₀ hh_le hp₀ hp₁ hε₀ hε₁
    have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hm_neg
    have := (le_max_right 0 _).trans hq.1
    linarith [hq.2]
  · rw [isCorrectedAt_pdStep_iff_exact hγ₁ ht]
    rcases hdeg with hh_lt | hp_lt | hneg
    · exact lt_of_lt_of_le (exact_threshold_lt_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        hε₀.le hε₁.le hγ₀ hγ₁ (Or.inr ⟨hε₀, Or.inl hh_lt⟩)) ((le_max_right 0 _).trans hq.1)
    · exact lt_of_lt_of_le (exact_threshold_lt_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        hε₀.le hε₁.le hγ₀ hγ₁ (Or.inr ⟨hε₀, Or.inr hp_lt⟩)) ((le_max_right 0 _).trans hq.1)
    · exact lt_of_le_of_lt (exact_threshold_le_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        hε₀.le hε₁.le hγ₀ hγ₁) (lt_of_lt_of_le hneg ((le_max_left 0 _).trans hq.1))

/-- Under the neighbor-group prediction model `HasGroupPredictionDecomposition` with `h ∈ [0, 1]`,
`p ∈ (1 / |Y|, 1]`, `ε ∈ (0, 1)`, and `γ ∈ (0, 1)`, one iteration of P&D propagation corrects
`v₀` unconditionally for every
`q ∈ (max(0, 1 / |Y| - γ / (1 - γ) * (C - b(ε))), 1 / |Y|]`. -/
theorem self_correction_with_error_open_left [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hg : HasGroupPredictionDecomposition G d y h p ε v₀ c₀ q P)
    (hq : q ∈ Set.Ioc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ))) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ :=
  self_correction_with_error_open_left_of_imperfect hγ₀ hγ₁ hh₀ hh₁ hp₀ hp₁ hε₀ hε₁
    hg.toIsImperfectTeacherAt hq

/-- Under `HasGroupPredictionDecomposition` with `h ∈ [0, 1]`, `p ∈ (1 / |Y|, 1]`, `ε ∈ (0, 1)`,
and `γ ∈ (0, 1)`, one iteration of P&D propagation corrects `v₀` on the closed interval
`q ∈ [max(0, 1 / |Y| - γ / (1 - γ) * (C - b(ε))), 1 / |Y|]` whenever `h < 1`, `p < 1`, or the
approximate threshold lies strictly below `0`. -/
theorem self_correction_with_error [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hg : HasGroupPredictionDecomposition G d y h p ε v₀ c₀ q P)
    (hq : q ∈ Set.Icc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ)))
    (hdeg : h < 1 ∨ p < 1 ∨ 1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε) < 0) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ :=
  self_correction_with_error_of_imperfect hγ₀ hγ₁ hh₀ hh₁ hp₀ hp₁ hε₀ hε₁
    hg.toIsImperfectTeacherAt hq hdeg

/-- On any `d`-regular uniform homophilous graph `G` with `y v₀ = c₀`, one iteration of P&D
propagation applied to `expectedImperfectSoftLabelMatrix y p ε v₀ q` corrects `v₀` on
`q ∈ (max(0, 1 / |Y| - γ / (1 - γ) * (C - b(ε))), 1 / |Y|]`. -/
theorem self_correction_expected_with_error_open_left [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hy₀ : y v₀ = c₀) (hunif : IsUniformHomophilousGraph G d y h)
    (hq : q ∈ Set.Ioc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ))) :
    IsCorrectedAt (pdStep G γ (expectedImperfectSoftLabelMatrix y p ε v₀ q)) v₀ c₀ :=
  self_correction_with_error_open_left_of_imperfect hγ₀ hγ₁ hh₀ hh₁ hp₀ hp₁ hε₀ hε₁
    (isImperfectTeacherAt_expectedImperfectSoftLabelMatrix hy₀ hunif) hq

/-- Closed-interval self-correction for `expectedImperfectSoftLabelMatrix y p ε v₀ q` on any
`d`-regular uniform homophilous graph `G` whenever `h < 1`, `p < 1`, or the approximate threshold
lies strictly below `0`. -/
theorem self_correction_expected_with_error [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1) (hε₀ : 0 < ε) (hε₁ : ε < 1)
    (hy₀ : y v₀ = c₀) (hunif : IsUniformHomophilousGraph G d y h)
    (hq : q ∈ Set.Icc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε))) (1 / (Fintype.card Y : ℝ)))
    (hdeg : h < 1 ∨ p < 1 ∨ 1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * (selfCorrectionApproxConst (Fintype.card Y) h p -
        selfCorrectionErrorShift (Fintype.card Y) h p ε) < 0) :
    IsCorrectedAt (pdStep G γ (expectedImperfectSoftLabelMatrix y p ε v₀ q)) v₀ c₀ :=
  self_correction_with_error_of_imperfect hγ₀ hγ₁ hh₀ hh₁ hp₀ hp₁ hε₀ hε₁
    (isImperfectTeacherAt_expectedImperfectSoftLabelMatrix hy₀ hunif) hq hdeg

/-- When the teacher predicts `uniformSoftLabelMatrix y p` on every vertex `u ≠ v₀` (`ε = 0`) and
assigns `q` to `(v₀, c₀)` with `y v₀ = c₀` on a `d`-regular uniform homophilous graph (`h ∈ [0, 1]`,
`p ∈ (1 / |Y|, 1]`, `γ ∈ (0, 1)`), one iteration of P&D propagation corrects `v₀` unconditionally
for every `q ∈ (max(0, 1 / |Y| - γ / (1 - γ) * C), 1 / |Y|]`. -/
theorem self_correction_single_error_open_left [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hy₀ : y v₀ = c₀) (hunif : IsUniformHomophilousGraph G d y h)
    (hP₀ : P v₀ c₀ = q)
    (hP_ne : ∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1))
    (hP_other : ∀ u : V, u ≠ v₀ → P u = uniformSoftLabelMatrix y p u)
    (hq : q ∈ Set.Ioc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * selfCorrectionApproxConst (Fintype.card Y) h p))
      (1 / (Fintype.card Y : ℝ))) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ := by
  have ht := isImperfectTeacherAt_of_single_error hy₀ hunif hP₀ hP_ne hP_other
  have hY : 2 ≤ Fintype.card Y := ((isUniformHomophilousGraph_def G d y h).mp hunif).2.2.1
  rcases lt_or_ge h (1 / (Fintype.card Y : ℝ)) with hh_lt | hh_ge
  · exfalso
    have hc_neg := approxConst_neg_of_le_inv_card hY hh₀ hh_lt.le hp₀ hp₁ (Or.inl hh_lt)
    have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hc_neg
    have := (le_max_right 0 _).trans hq.1.le
    linarith [hq.2]
  · rcases eq_or_lt_of_le hh_ge with hh_eq | hh_gt
    · exfalso
      rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
      · have hK_ge2 : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
        have hK_ne : (Fintype.card Y : ℝ) ≠ 0 := by linarith
        have hc_zero : selfCorrectionApproxConst (Fintype.card Y) h 1 = 0 := by
          rw [selfCorrectionApproxConst_def, ← hh_eq]
          field_simp [hK_ne]
          ring
        have hlt := hq.1
        rw [hc_zero, mul_zero, sub_zero] at hlt
        have := (le_max_right 0 (1 / (Fintype.card Y : ℝ))).trans_lt hlt
        linarith [hq.2]
      · have hc_neg := approxConst_neg_of_le_inv_card hY hh₀ hh_eq.symm.le hp₀ hp₁ (Or.inr hp_lt)
        have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hc_neg
        have := (le_max_right 0 _).trans hq.1.le
        linarith [hq.2]
    · rw [isCorrectedAt_pdStep_iff_exact hγ₁ ht]
      have hle := exact_threshold_le_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        (le_refl 0) zero_le_one hγ₀ hγ₁
      simp only [selfCorrectionErrorShift_zero, sub_zero] at hle
      exact lt_of_le_of_lt (hle.trans (le_max_right 0 _)) hq.1

/-- Closed-interval single-node error (`ε = 0`) self-correction: one step of P&D propagation
corrects `v₀` for every `q ∈ [max(0, 1 / |Y| - γ / (1 - γ) * C), 1 / |Y|]` whenever
`h < 1 ∧ p < 1` or `1 / |Y| - γ / (1 - γ) * C < 0`. -/
theorem self_correction_single_error [DecidableEq Y] {y : V → Y}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hh₀ : 0 ≤ h) (hh₁ : h ≤ 1)
    (hp₀ : 1 / (Fintype.card Y : ℝ) < p) (hp₁ : p ≤ 1)
    (hy₀ : y v₀ = c₀) (hunif : IsUniformHomophilousGraph G d y h)
    (hP₀ : P v₀ c₀ = q)
    (hP_ne : ∀ c : Y, c ≠ c₀ → P v₀ c = (1 - q) / ((Fintype.card Y : ℝ) - 1))
    (hP_other : ∀ u : V, u ≠ v₀ → P u = uniformSoftLabelMatrix y p u)
    (hq : q ∈ Set.Icc (max 0 (1 / (Fintype.card Y : ℝ) -
      γ / (1 - γ) * selfCorrectionApproxConst (Fintype.card Y) h p))
      (1 / (Fintype.card Y : ℝ)))
    (hdeg : (h < 1 ∧ p < 1) ∨
      1 / (Fintype.card Y : ℝ) - γ / (1 - γ) * selfCorrectionApproxConst (Fintype.card Y) h p < 0) :
    IsCorrectedAt (pdStep G γ P) v₀ c₀ := by
  have ht := isImperfectTeacherAt_of_single_error hy₀ hunif hP₀ hP_ne hP_other
  have hY : 2 ≤ Fintype.card Y := ((isUniformHomophilousGraph_def G d y h).mp hunif).2.2.1
  rcases le_or_gt h (1 / (Fintype.card Y : ℝ)) with hh_le | hh_gt
  · exfalso
    rcases hdeg with ⟨_, hp_lt⟩ | hneg
    · have hc_neg := approxConst_neg_of_le_inv_card hY hh₀ hh_le hp₀ hp₁ (Or.inr hp_lt)
      have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hc_neg
      have := (le_max_right 0 _).trans hq.1
      linarith [hq.2]
    · rcases eq_or_lt_of_le hh_le with hh_eq | hh_lt
      · rcases eq_or_lt_of_le hp₁ with rfl | hp_lt
        · have hK_ge2 : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
          have hK_pos : (0 : ℝ) < Fintype.card Y := by linarith
          have hc_zero : selfCorrectionApproxConst (Fintype.card Y) h 1 = 0 := by
            rw [selfCorrectionApproxConst_def, hh_eq]
            field_simp [hK_pos.ne']
            ring
          rw [hc_zero, mul_zero, sub_zero] at hneg
          linarith [one_div_pos.mpr hK_pos]
        · have hc_neg := approxConst_neg_of_le_inv_card hY hh₀ hh_le hp₀ hp₁ (Or.inr hp_lt)
          have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hc_neg
          have hK_ge2 : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
          have hK_pos : (0 : ℝ) < Fintype.card Y := by linarith
          linarith [one_div_pos.mpr hK_pos]
      · have hc_neg := approxConst_neg_of_le_inv_card hY hh₀ hh_le hp₀ hp₁ (Or.inl hh_lt)
        have hmul_neg := mul_neg_of_pos_of_neg (div_pos hγ₀ (sub_pos.mpr hγ₁)) hc_neg
        have hK_ge2 : (2 : ℝ) ≤ Fintype.card Y := Nat.ofNat_le_cast.mpr hY
        have hK_pos : (0 : ℝ) < Fintype.card Y := by linarith
        linarith [one_div_pos.mpr hK_pos]
  · rw [isCorrectedAt_pdStep_iff_exact hγ₁ ht]
    rcases hdeg with ⟨hh_lt, hp_lt⟩ | hneg
    · have hhp : 0 < (1 - h) * (1 - p) := mul_pos (sub_pos.mpr hh_lt) (sub_pos.mpr hp_lt)
      have hlt := exact_threshold_lt_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        (le_refl 0) zero_le_one hγ₀ hγ₁ (Or.inl hhp)
      simp only [selfCorrectionErrorShift_zero, sub_zero] at hlt
      exact lt_of_lt_of_le hlt ((le_max_right 0 _).trans hq.1)
    · have hle := exact_threshold_le_approx_threshold hY hh_gt hh₁ hp₀ hp₁
        (le_refl 0) zero_le_one hγ₀ hγ₁
      simp only [selfCorrectionErrorShift_zero, sub_zero] at hle
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hneg ((le_max_left 0 _).trans hq.1))

end SelfCorrectionTheorems

/-! ### 3. Threshold Monotonicity in `ε` and Acceptable Error Bounds (Section 7, Eq. (10)) -/

/-- For `2 ≤ K`, `1 / K < h`, `1 / K < p`, and `γ ∈ (0, 1)`, the exact self-correction lower
threshold strictly increases with teacher error rate `ε` (shrinking the range of `q`). -/
theorem strictMono_exact_threshold_eps {K : ℕ} {γ h p : ℝ}
    (hK : 2 ≤ K) (hh : 1 / (K : ℝ) < h) (hp : 1 / (K : ℝ) < p)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictMono (fun ε : ℝ ↦
      1 / (K : ℝ) -
        γ / (1 - γ) * (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p) := by
  intro ε₁ ε₂ hlt
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hC_pos : 0 < selfCorrectionExactConst K h p := by
    rw [selfCorrectionExactConst_def]
    exact mul_pos (mul_pos (div_pos hK_pos hK1_pos) (sub_pos.mpr hh)) (sub_pos.mpr hp)
  have hslope_pos : 0 < γ / (1 - γ) * ((K : ℝ) / ((K : ℝ) - 1)) * selfCorrectionExactConst K h p :=
    mul_pos (mul_pos (div_pos hγ₀ (sub_pos.mpr hγ₁)) (div_pos hK_pos hK1_pos)) hC_pos
  have := mul_lt_mul_of_pos_left hlt hslope_pos
  linarith

/-- Whenever `0 ≤ selfCorrectionApproxConst K h p`, `0 < h`, `0 < p`, `0 < K`, and `γ ∈ (0, 1)`,
the approximate self-correction lower threshold strictly increases with teacher error rate `ε`. -/
theorem strictMono_approx_threshold_eps {K : ℕ} {γ h p : ℝ}
    (hK : 0 < K) (hh : 0 < h) (hp : 0 < p) (hC : 0 ≤ selfCorrectionApproxConst K h p)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    StrictMono (fun ε : ℝ ↦
      1 / (K : ℝ) -
        γ / (1 - γ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε)) := by
  intro ε₁ ε₂ hlt
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hcoeff_pos : 0 < selfCorrectionApproxConst K h p + h * p / (K : ℝ) :=
    add_pos_of_nonneg_of_pos hC (div_pos (mul_pos hh hp) hK_pos)
  have hslope_pos :
      0 < γ / (1 - γ) * (selfCorrectionApproxConst K h p + h * p / (K : ℝ)) :=
    mul_pos (div_pos hγ₀ (sub_pos.mpr hγ₁)) hcoeff_pos
  have hmul := mul_lt_mul_of_pos_left hlt hslope_pos
  simp only [selfCorrectionErrorShift_def]
  linarith

/-- Approximate-margin teacher-error upper bound `(K * h - 1) / ((K + 1) * h - 1)`. -/
def maxErrorTolerance (K : ℕ) (h : ℝ) : ℝ :=
  ((K : ℝ) * h - 1) / (((K : ℝ) + 1) * h - 1)

/-- Definitional expansion of `maxErrorTolerance`. -/
theorem maxErrorTolerance_def (K : ℕ) (h : ℝ) :
    maxErrorTolerance K h = ((K : ℝ) * h - 1) / (((K : ℝ) + 1) * h - 1) := by rfl

/-- At `p = 1` and `1 / K < h` (`2 ≤ K`), the approximate post-propagation margin
`C - b(ε)` is strictly positive if and only if `ε < maxErrorTolerance K h`. -/
theorem approx_margin_pos_at_p_one_iff {K : ℕ} {h ε : ℝ}
    (hK : 2 ≤ K) (hh : 1 / (K : ℝ) < h) :
    0 < selfCorrectionApproxConst K h 1 - selfCorrectionErrorShift K h 1 ε ↔
      ε < maxErrorTolerance K h := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hKh : 1 < (K : ℝ) * h := by have := (div_lt_iff₀ hK_pos).mp hh; linarith
  have hh_pos : 0 < h := lt_trans (one_div_pos.mpr hK_pos) hh
  have hden_pos : 0 < ((K : ℝ) + 1) * h - 1 := by linarith
  have hrew : selfCorrectionApproxConst K h 1 - selfCorrectionErrorShift K h 1 ε =
      (((K : ℝ) * h - 1) - (((K : ℝ) + 1) * h - 1) * ε) / (K : ℝ) := by
    rw [selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    field_simp [hK_pos.ne']
    ring
  rw [hrew, maxErrorTolerance_def, div_pos_iff_of_pos_right hK_pos, sub_pos,
    lt_div_iff₀ hden_pos, mul_comm]

/-- For every `p ∈ (1 / K, 1]`, `1 / K < h` (`2 ≤ K`), and `ε < 1`, positivity of the approximate
self-correction margin `C - b(ε)` requires `ε < maxErrorTolerance K h`. -/
theorem lt_maxErrorTolerance_of_approx_margin_pos {K : ℕ} {h p ε : ℝ}
    (hK : 2 ≤ K) (hh : 1 / (K : ℝ) < h) (hp₀ : 1 / (K : ℝ) < p) (hp₁ : p ≤ 1) (hε₁ : ε < 1)
    (hpos : 0 < selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) :
    ε < maxErrorTolerance K h := by
  rw [← approx_margin_pos_at_p_one_iff hK hh]
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hh_pos : 0 < h := lt_trans (one_div_pos.mpr hK_pos) hh
  have hp_pos : 0 < p := lt_trans (one_div_pos.mpr hK_pos) hp₀
  have hKm_pos := mul_pos hK_pos hpos
  have hexp_p : (K : ℝ) * (selfCorrectionApproxConst K h p - selfCorrectionErrorShift K h p ε) =
      ((1 - ε) * (((K : ℝ) + 1) * h - 1) - ε * h) * p - (1 - ε) * h := by
    rw [selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    field_simp [hK_pos.ne']
    ring
  have hexp_1 : (K : ℝ) * (selfCorrectionApproxConst K h 1 - selfCorrectionErrorShift K h 1 ε) =
      ((1 - ε) * (((K : ℝ) + 1) * h - 1) - ε * h) - (1 - ε) * h := by
    rw [selfCorrectionErrorShift_def, selfCorrectionApproxConst_def]
    field_simp [hK_pos.ne']
    ring
  have hslope_mul_pos : 0 < ((1 - ε) * (((K : ℝ) + 1) * h - 1) - ε * h) * p := by
    have := mul_pos (sub_pos.mpr hε₁) hh_pos
    linarith
  have := pos_of_mul_pos_left hslope_mul_pos hp_pos.le
  have hKm1_pos : 0 < (K : ℝ) *
      (selfCorrectionApproxConst K h 1 - selfCorrectionErrorShift K h 1 ε) := by
    have : ((1 - ε) * (((K : ℝ) + 1) * h - 1) - ε * h) * p ≤
        (1 - ε) * (((K : ℝ) + 1) * h - 1) - ε * h := by nlinarith
    linarith
  exact pos_of_mul_pos_right hKm1_pos hK_pos.le

/-- `maxErrorTolerance K` is strictly increasing in homophily `h` on `(1 / K, 1]` (`2 ≤ K`). -/
theorem strictMonoOn_maxErrorTolerance {K : ℕ} (hK : 2 ≤ K) :
    StrictMonoOn (maxErrorTolerance K) (Set.Ioc (1 / (K : ℝ)) 1) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hh₁_pos : 0 < h₁ := lt_trans (one_div_pos.mpr hK_pos) hh₁.1
  have hh₂_pos : 0 < h₂ := lt_trans (one_div_pos.mpr hK_pos) hh₂.1
  have hKh₁ : 1 < (K : ℝ) * h₁ := by have := (div_lt_iff₀ hK_pos).mp hh₁.1; linarith
  have hKh₂ : 1 < (K : ℝ) * h₂ := by have := (div_lt_iff₀ hK_pos).mp hh₂.1; linarith
  have hden₁ : 0 < ((K : ℝ) + 1) * h₁ - 1 := by linarith
  have hden₂ : 0 < ((K : ℝ) + 1) * h₂ - 1 := by linarith
  rw [← sub_pos, maxErrorTolerance_def, maxErrorTolerance_def,
    div_sub_div _ _ hden₂.ne' hden₁.ne']
  exact div_pos (by nlinarith) (mul_pos hden₂ hden₁)

/-- Exact maximum teacher-error rate `((K : ℝ) - 1) / K` below which one-step P&D self-correction
from `q < 1 / K` is achievable when `1 / K < h` and `1 / K < p`. -/
def exactMaxErrorTolerance (K : ℕ) : ℝ :=
  ((K : ℝ) - 1) / (K : ℝ)

/-- Definitional expansion of `exactMaxErrorTolerance`. -/
theorem exactMaxErrorTolerance_def (K : ℕ) :
    exactMaxErrorTolerance K = ((K : ℝ) - 1) / (K : ℝ) := by rfl

/-- At `h = 1` (`1 ≤ K`), `maxErrorTolerance K 1` equals `exactMaxErrorTolerance K`. -/
theorem maxErrorTolerance_one {K : ℕ} (hK : 1 ≤ K) :
    maxErrorTolerance K 1 = exactMaxErrorTolerance K := by
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := by linarith
  rw [maxErrorTolerance_def, exactMaxErrorTolerance_def]
  field_simp [hK_ne]
  ring

/-- For `2 ≤ K` and `h ∈ (1 / K, 1)`, `maxErrorTolerance K h` is strictly smaller than
`exactMaxErrorTolerance K`. -/
theorem maxErrorTolerance_lt_exactMaxErrorTolerance {K : ℕ} {h : ℝ}
    (hK : 2 ≤ K) (hh₀ : 1 / (K : ℝ) < h) (hh₁ : h < 1) :
    maxErrorTolerance K h < exactMaxErrorTolerance K := by
  have h1 := strictMonoOn_maxErrorTolerance hK ⟨hh₀, hh₁.le⟩
    ⟨by have hK' : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
        have hK_pos : (0 : ℝ) < K := by linarith
        exact (div_lt_one hK_pos).mpr (by linarith), le_rfl⟩ hh₁
  rwa [maxErrorTolerance_one (by omega)] at h1

/-- For `2 ≤ K`, `1 / K < h`, and `1 / K < p`, the exact post-propagation margin
`(1 - K / (K - 1) * ε) * C_exact` is strictly positive if and only if
`ε < exactMaxErrorTolerance K`. -/
theorem exact_margin_pos_iff_lt_exactMaxErrorTolerance {K : ℕ} {h p ε : ℝ}
    (hK : 2 ≤ K) (hh : 1 / (K : ℝ) < h) (hp : 1 / (K : ℝ) < p) :
    0 < (1 - (K : ℝ) / ((K : ℝ) - 1) * ε) * selfCorrectionExactConst K h p ↔
      ε < exactMaxErrorTolerance K := by
  have hK_ge2 : (2 : ℝ) ≤ K := Nat.ofNat_le_cast.mpr hK
  have hK_pos : (0 : ℝ) < K := by linarith
  have hK1_pos : (0 : ℝ) < (K : ℝ) - 1 := by linarith
  have hC_pos : 0 < selfCorrectionExactConst K h p := by
    rw [selfCorrectionExactConst_def]
    exact mul_pos (mul_pos (div_pos hK_pos hK1_pos) (sub_pos.mpr hh)) (sub_pos.mpr hp)
  rw [mul_pos_iff_of_pos_right hC_pos, sub_pos, exactMaxErrorTolerance_def,
    div_mul_eq_mul_div, div_lt_one hK1_pos, lt_div_iff₀ hK_pos, mul_comm]

end Papers.arxiv_2311_11759
