module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.PrandtlMeyerEikonal
public import Papers.arxiv_2312_17408.ShockAndSonicBlowup

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Case-2 Refutation of `Theorem \ref{thm:main}` via Exact Global Prandtl–Meyer Wave

Uses the globally $C^3$ Prandtl–Meyer simple-wave velocity potential `pmWavePhi η M` and its
exact $C^2$ eikonal function `pmWaveEikonal η M` (constructed in `PrandtlMeyerEikonal.lean`) to
evaluate null frame derivatives on $\Sigma = \{y = 0\}$ and refute `Theorem \ref{thm:main}`
(`supersonic.tex`, lines 423–487). For every `ε > 0`, `δ > 0`, and `A > 0`, taking
`η = min (1 / 2) (ε / 20)`, `M = max 2 (200 * max A 1)`, and `T₀ = M / (20 * η)` satisfies all
repaired initial-data bounds of `Theorem \ref{thm:main}` with `δ₁ = sSup [ω₁]_-` defined via
`omega1True` (`(7 / 32) * η ≤ δ₁ ≤ (21 / 4) * η`, and `δ₁ ≤ (7 / 3) * η` for `η ≤ 1 / 4`),
`(35 / 32) * η ≤ δ₂`, `(qMinSq - qCr^2) / (2 * δ₂) < 1 / δ₁`,
`(qMinSq - qCr^2) / (2 * δ₂) < T₀`, `A * ((qMinSq - qCr^2) / (2 * δ₂)) < T₀`, `2 / δ₁ < T₀`,
and `A * (2 / δ₁) < T₀` (omitting `T₀ < 1 / δ₁`, which fails for `ω₁` since `δ₁ = Θ(η)`
independent of `M`), refuting both lifespan bounds and sonic-line formation simultaneously.

## Main declarations

- `Papers.arxiv_2312_17408.refutation_thm_main_lifespan_and_sonic_line`,
  `Papers.arxiv_2312_17408.thm_main_repaired_hypotheses_nonvacuous` (using `δ₁ = sSup [ω₁]_-`
  via `omega1True`, without `T₀ < 1 / δ₁`).

## Source correspondence

Refutes `Theorem \ref{thm:main}` (`supersonic.tex`, lines 423–487, `arXiv:2312.17408v1`) under
standard Lean axioms only; see `Papers/arxiv_2312_17408/README.md` (`## Refuted Key Results` and
`## Formalization Notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Set Filter Topology

/-! ### 3. Null Derivatives and Initial-Data Estimates on $\Sigma = \{y = 0\}$ -/

private lemma LBarCheck_deriv_pmWavePhi_eq_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ)
    {p : ℝ × ℝ} (hp : p.2 ∈ I) :
    let φ := pmWavePhi η M; let u := pmWaveEikonal η M
    let gInv := acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p))
      (partialY φ p) (partialX φ p)
    let μ := invFoliationDensity gInv (partialY u p) (partialX u p)
    let L_vec := nullL gInv μ (partialY u p) (partialX u p)
    let LBarCheck_vec := nullLBarCheck μ (nullLBar L_vec (radialXRaw gInv L_vec))
    LBarCheck_vec 0 * partialY (partialY φ) p + LBarCheck_vec 1 * partialX (partialY φ) p = 0 ∧
    LBarCheck_vec 0 * partialY (partialX φ) p + LBarCheck_vec 1 * partialX (partialX φ) p = 0 := by
  intro φ u gInv μ L_vec LBarCheck_vec
  obtain ⟨_, _, _, _, _, hLB0, hLB1⟩ :=
    eikonalResidual_pmWaveEikonal_eq_zero hI hη0 hη1 hM hc hjac hp
  have hJ := (lt_of_lt_of_le hc (hjac p.2 hp (xiL η M p))).ne'
  obtain ⟨hyx, hyy⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac hp
    (fun _ hq ↦ partialY_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU1 _)
  obtain ⟨hxx, hxy⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac hp
    (fun _ hq ↦ partialX_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU2 _)
  dsimp only [LBarCheck_vec, L_vec, μ, gInv, φ, u]
  rw [hLB0, hLB1, hyy, hyx, hxy, hxx, lamL_def]; constructor <;> · field_simp [hJ]; ring

private lemma L_deriv_pmWavePhi_at_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) (x : ℝ) :
    let φ := pmWavePhi η M; let u := pmWaveEikonal η M
    let gInv := acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ (x, 0)))
      (partialY φ (x, 0)) (partialX φ (x, 0))
    let μ := invFoliationDensity gInv (partialY u (x, 0)) (partialX u (x, 0))
    let L_vec := nullL gInv μ (partialY u (x, 0)) (partialX u (x, 0))
    L_vec 0 * partialY (partialY φ) (x, 0) + L_vec 1 * partialX (partialY φ) (x, 0) =
      gapL η M x * pmU1Deriv (wL η M x) * (-η * deriv (bumpM M) x) ∧
    L_vec 0 * partialY (partialX φ) (x, 0) + L_vec 1 * partialX (partialX φ) (x, 0) =
      gapL η M x * pmU2Deriv (wL η M x) * (-η * deriv (bumpM M) x) := by
  intro φ u gInv μ L_vec
  obtain ⟨_, _, _, hL0, hL1, _, _⟩ :=
    eikonalResidual_pmWaveEikonal_eq_zero hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
  have hxi0 : xiL η M (x, 0) = x := by rw [xiL_def, charInv_zero]
  obtain ⟨hyx, hyy⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
    (fun _ hq ↦ partialY_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU1 _)
  obtain ⟨hxx, hxy⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
    (fun _ hq ↦ partialX_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU2 _)
  dsimp only [L_vec, μ, gInv, φ, u]
  rw [hL0, hL1, hyy, hyx, hxy, hxx, hxi0, gapL_def, lamL_def]
  simp only [zero_mul, add_zero, div_one]; constructor <;> ring

private lemma pmU1_eq' (w : ℝ) :
    pmU1 w = 2 * (7 * w ^ 3 - 3 * w ^ 2 - 4) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [pmU1_def, pmV1_def, pmV2_def]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity,
    (Real.rpow_pos_of_pos (by positivity : 0 < 4 + w ^ 2) _).ne']; ring

private lemma pmU2_eq' (w : ℝ) :
    pmU2 w = 2 * (w ^ 3 + 21 * w ^ 2 + 28) / (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) := by
  rw [pmU2_def, pmV1_def, pmV2_def]
  field_simp [show Real.sqrt 2 ≠ 0 by positivity,
    (Real.rpow_pos_of_pos (by positivity : 0 < 4 + w ^ 2) _).ne']; ring

private lemma pmDenom32_sq' (w : ℝ) :
    (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((3 : ℝ) / 2)) ^ 2 = 50 * (4 + w ^ 2) ^ 3 := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_natCast ((4 + w ^ 2) ^ ((3 : ℝ) / 2)) 2,
    ← Real.rpow_mul (by positivity : 0 ≤ 4 + w ^ 2),
    show ((3 : ℝ) / 2) * (2 : ℕ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num

private lemma pmU1_sq_eq' (w : ℝ) :
    pmU1 w ^ 2 = 4 * (7 * w ^ 3 - 3 * w ^ 2 - 4) ^ 2 / (50 * (4 + w ^ 2) ^ 3) := by
  rw [pmU1_eq', div_pow, pmDenom32_sq']; ring

private lemma pmU2_sq_eq' (w : ℝ) :
    pmU2 w ^ 2 = 4 * (w ^ 3 + 21 * w ^ 2 + 28) ^ 2 / (50 * (4 + w ^ 2) ^ 3) := by
  rw [pmU2_eq', div_pow, pmDenom32_sq']; ring

private lemma pmU1_mul_pmU2_eq' (w : ℝ) :
    pmU1 w * pmU2 w =
      4 * (7 * w ^ 3 - 3 * w ^ 2 - 4) * (w ^ 3 + 21 * w ^ 2 + 28) / (50 * (4 + w ^ 2) ^ 3) := by
  rw [pmU1_eq', pmU2_eq', div_mul_div_comm, ← sq, pmDenom32_sq']; ring

private lemma pmQ_ge_24 (w : ℝ) : 24 ≤ 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28 := by
  nlinarith [sq_nonneg (w ^ 2), sq_nonneg (w * (w - 1)), sq_nonneg (w - 2), sq_nonneg w]

private lemma pmDenom1_pos_Ioo {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    0 < 4 / (4 + w ^ 2) - pmU1 w ^ 2 := by
  have h4 : 0 < 4 + w ^ 2 := by positivity
  have hB : 0 < 28 + 4 * w - 7 * w ^ 2 := by nlinarith [hw.1, hw.2]
  have hQ : 0 < 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28 := by linarith [pmQ_ge_24 w]
  rw [show 4 / (4 + w ^ 2) - pmU1 w ^ 2 = 4 * (28 + 4 * w - 7 * w ^ 2) *
      (7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28) / (50 * (4 + w ^ 2) ^ 3) by
    rw [pmU1_sq_eq']; field_simp [h4.ne']; ring]; positivity

private lemma pmLambdaPlus_eq_rat {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    pmLambdaPlus w =
      (w ^ 4 + 14 * w ^ 3 + 3 * w ^ 2 + 28 * w + 4) /
        (7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28) := by
  have h4 : 4 + w ^ 2 ≠ 0 := by positivity
  set B := 28 + 4 * w - 7 * w ^ 2
  set Q := 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28
  have hB : B ≠ 0 := by dsimp only [B]; nlinarith [hw.1, hw.2]
  have hQ : Q ≠ 0 := by dsimp only [Q]; linarith [pmQ_ge_24 w]
  have hden : 4 / (4 + w ^ 2) - pmU1 w ^ 2 = 4 * B * Q / (50 * (4 + w ^ 2) ^ 3) := by
    rw [pmU1_sq_eq']; dsimp only [B, Q]; field_simp [h4]; ring
  rw [pmLambdaPlus_def, pmLambdaMinus_def,
    show -2 * pmU1 w * pmU2 w = -2 * (pmU1 w * pmU2 w) by ring, pmU1_mul_pmU2_eq', hden]
  change _ / _ - (4 - 28 * w - w ^ 2) / B = _ / Q
  field_simp [h4, hB, hQ]; dsimp only [B, Q]; ring

private lemma hasDerivAt_pmLambdaPlus {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    HasDerivAt pmLambdaPlus
      (100 * (2 - w ^ 2) * (w ^ 2 + 1) * (w ^ 2 + 4) /
        (7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28) ^ 2) w := by
  have hQ : 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28 ≠ 0 := by linarith [pmQ_ge_24 w]
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 14 * t ^ 3 + 3 * t ^ 2 + 28 * t + 4)
      (4 * w ^ 3 + 42 * w ^ 2 + 6 * w + 28) w :=
    (((((hasDerivAt_pow 4 w).add ((hasDerivAt_pow 3 w).const_mul 14)).add
      ((hasDerivAt_pow 2 w).const_mul 3)).add ((hasDerivAt_id w).const_mul 28)).add
      (hasDerivAt_const w (4 : ℝ))).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ 7 * t ^ 4 - 2 * t ^ 3 + 21 * t ^ 2 - 4 * t + 28)
      (28 * w ^ 3 - 6 * w ^ 2 + 42 * w - 4) w :=
    ((((((hasDerivAt_pow 4 w).const_mul 7).sub ((hasDerivAt_pow 3 w).const_mul 2)).add
      ((hasDerivAt_pow 2 w).const_mul 21)).sub ((hasDerivAt_id w).const_mul 4)).add
      (hasDerivAt_const w (28 : ℝ))).congr_deriv (by ring)
  refine ((hnum.div hden hQ).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hw)
      fun _ hs ↦ pmLambdaPlus_eq_rat hs)).congr_deriv (by field_simp [hQ]; ring)

private lemma pm_lorentzInner_null_Ioo {w : ℝ} (hw : w ∈ Ioo (1 / 4) (3 / 2)) :
    lorentzInner (acousticMetricOfPhi monatomicBernoulliEOS (pmU1 w, pmU2 w))
      (fun i : Fin 2 ↦ if i = 0 then 1 else pmLambdaPlus w)
      (fun i : Fin 2 ↦ if i = 0 then 1 else pmLambdaPlus w) = 0 := by
  have h4 : 0 < 4 + w ^ 2 := by positivity
  have h4' : 0 < w ^ 2 + 4 := by positivity
  have hq_sq : flowSpeed (pmU1 w) (pmU2 w) ^ 2 = 4 * (w ^ 2 + 1) / (w ^ 2 + 4) := by
    rw [flowSpeed_sq, pmU1_sq_add_pmU2_sq]
  have hq1 : 1 < flowSpeed (pmU1 w) (pmU2 w) ^ 2 := by
    rw [hq_sq, one_lt_div h4']; nlinarith [hw.1]
  have hq4 : flowSpeed (pmU1 w) (pmU2 w) ^ 2 < 4 := by rw [hq_sq, div_lt_iff₀ h4']; nlinarith
  have hq_mem : flowSpeed (pmU1 w) (pmU2 w) ∈ Ioo 0 2 :=
    ⟨by nlinarith [flowSpeed_nonneg (pmU1 w) (pmU2 w)],
      by nlinarith [flowSpeed_nonneg (pmU1 w) (pmU2 w)]⟩
  have hc2 : monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)) ^ 2 =
      4 / (4 + w ^ 2) := by
    rw [monatomicBernoulliEOS_soundSpeed_sq hq_mem, hq_sq]; field_simp [h4.ne', h4'.ne']; ring
  set c := monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w))
  set Q := 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28
  have hQ : Q ≠ 0 := by dsimp only [Q]; linarith [pmQ_ge_24 w]
  have hrat : pmLambdaPlus w = (w ^ 4 + 14 * w ^ 3 + 3 * w ^ 2 + 28 * w + 4) / Q :=
    pmLambdaPlus_eq_rat hw
  rw [lorentzInner_def, acousticMetricOfPhi_def, acousticMetric_def]
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, ↓reduceIte,
    show (1 : Fin 2) ≠ 0 by decide]
  suffices hquad : (c ^ 2 - pmU2 w ^ 2) + 2 * (pmU1 w * pmU2 w) * pmLambdaPlus w +
      (c ^ 2 - pmU1 w ^ 2) * pmLambdaPlus w ^ 2 = 0 by
    linear_combination -(c ^ 2 - pmU1 w ^ 2) / (c ^ 2 * (c ^ 2 - pmU1 w ^ 2 - pmU2 w ^ 2)) * hquad
  rw [hc2, pmU1_sq_eq', pmU2_sq_eq', pmU1_mul_pmU2_eq', hrat]
  field_simp [h4.ne', hQ]; dsimp only [Q]; ring

private lemma mu_pmWave_at_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) (x : ℝ) :
    let φ := pmWavePhi η M; let u := pmWaveEikonal η M
    let gInv := acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ (x, 0)))
      (partialY φ (x, 0)) (partialX φ (x, 0))
    invFoliationDensity gInv (partialY u (x, 0)) (partialX u (x, 0)) = 2 / gapL η M x := by
  intro φ u gInv
  have hμ := (eikonalResidual_pmWaveEikonal_eq_zero hI hη0 hη1 hM hc hjac (p := (x, 0)) h0).2.2.1
  have hux := (partialX_pmWaveEikonal hI hη0 hη1 hM hc hjac (p := (x, 0)) h0).1
  have hxi0 : xiL η M (x, 0) = x := by rw [xiL_def, charInv_zero]
  have hz0 : Function.invFun (eikonalMapF η M) (eikonalJ η M (x, 0)) = x := by
    rw [eikonalJ_def, hxi0, mul_zero, sub_zero,
      Function.leftInverse_invFun (eikonalMapF_bijective hη0 hη1 hM).1 x]
  rw [hxi0, hz0] at hux
  have hux1 : partialX u (x, 0) = -1 := by
    rw [hux]; field_simp [(intFactorA_pos η M x).ne',
      show gapL η M x ≠ 0 by linarith [(gapL_bounds hη0 hη1 hM x).1]]
  dsimp only [gInv, φ, u] at hμ ⊢
  rw [hμ, hxi0, hux1]; ring

private lemma omega1_pmWave_at_zero {η M c : ℝ} {I : Set ℝ}
    (hI : IsOpen I) (h0 : (0 : ℝ) ∈ I) (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M)
    (hc : 0 < c) (hjac : ∀ y ∈ I, ∀ ξ, c ≤ 1 + y * deriv (lamL η M) ξ) (x : ℝ) :
    let φ := pmWavePhi η M; let u := pmWaveEikonal η M
    let Φ₁ := partialY φ; let Φ₂ := partialX φ
    let gInv := acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ (x, 0)))
      (Φ₁ (x, 0)) (Φ₂ (x, 0))
    let μ := invFoliationDensity gInv (partialY u (x, 0)) (partialX u (x, 0))
    let L_vec := nullL gInv μ (partialY u (x, 0)) (partialX u (x, 0))
    let X_vec := μ • radialXRaw gInv L_vec
    let X_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
      X_vec 0 * partialY f p + X_vec 1 * partialX f p
    omega1True (acousticMetricDeriv monatomicBernoulliEOS (Φ₁ (x, 0), Φ₂ (x, 0))) L_vec
      (fun i ↦ if i = 0 then X_deriv Φ₁ (x, 0) else X_deriv Φ₂ (x, 0)) =
      -μ * η * deriv (bumpM M) x * deriv pmLambdaPlus (wL η M x) := by
  intro φ u Φ₁ Φ₂ gInv μ L_vec X_vec X_deriv; set w := wL η M x
  have hw := wL_mem_Icc hη0 hη1 hM x; have hw_Ioo := wL_mem_Ioo hη0 hη1 hM x
  have hxi0 : xiL η M (x, 0) = x := by rw [xiL_def, charInv_zero]
  have hΦ₁0 : Φ₁ (x, 0) = pmU1 w := by
    dsimp only [Φ₁, φ]; rw [partialY_pmWavePhi hI hη0 hη1 hM hc hjac h0, hxi0]
  have hΦ₂0 : Φ₂ (x, 0) = pmU2 w := by
    dsimp only [Φ₂, φ]; rw [partialX_pmWavePhi hI hη0 hη1 hM hc hjac h0, hxi0]
  have hspd : potentialSpeed φ (x, 0) = flowSpeed (pmU1 w) (pmU2 w) := by
    rw [potentialSpeed_def, ← hΦ₂0, ← hΦ₁0, flowSpeed_def, flowSpeed_def, add_comm]
  obtain ⟨_, _, _, hL0, hL1, _, _⟩ :=
    eikonalResidual_pmWaveEikonal_eq_zero hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
  rw [hxi0] at hL1
  have hL_fn : L_vec = fun i : Fin 2 ↦ if i = 0 then 1 else pmLambdaPlus w := by
    ext i; fin_cases i; exacts [hL0, hL1]
  have hX0 : X_vec 0 = 0 := by
    dsimp only [X_vec]; rw [hL_fn]
    simp only [Pi.smul_apply, smul_eq_mul, radialXRaw_def, ↓reduceIte, gInv,
      acousticInvMetric_def, mat2_zero_zero]; ring
  have hX1 : X_vec 1 = μ * (-pmLambdaPlus w - pmU1 w * pmU2 w /
      (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)) ^ 2 - pmU1 w ^ 2)) := by
    dsimp only [X_vec]; rw [hL_fn]
    simp only [Pi.smul_apply, smul_eq_mul, radialXRaw_def, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte, gInv, acousticInvMetric_def, mat2_zero_one, hspd, hΦ₁0, hΦ₂0]
  obtain ⟨hΦ₁x, _⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
    (fun _ hq ↦ partialY_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU1 _)
  obtain ⟨hΦ₂x, _⟩ := partial_comp_wL_xiL hI hη0 hη1 hM hc hjac (p := (x, 0)) h0
    (fun _ hq ↦ partialX_pmWavePhi hI hη0 hη1 hM hc hjac hq) (hasDerivAt_pmU2 _)
  rw [hxi0] at hΦ₁x hΦ₂x; simp only [zero_mul, add_zero, div_one, mul_one] at hΦ₁x hΦ₂x
  have hd1 := (hasDerivAt_pmU1 w).deriv.symm; have hd2 := (hasDerivAt_pmU2 w).deriv.symm
  set XRaw1 : ℝ := -pmLambdaPlus w - pmU1 w * pmU2 w /
    (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)) ^ 2 - pmU1 w ^ 2)
  have hXΦ₁ : X_deriv Φ₁ (x, 0) = (μ * (-η * deriv (bumpM M) x) * XRaw1) * deriv pmU1 w := by
    dsimp only [X_deriv]; rw [hX0, hX1, hΦ₁x, hd1]; ring
  have hXΦ₂ : X_deriv Φ₂ (x, 0) = (μ * (-η * deriv (bumpM M) x) * XRaw1) * deriv pmU2 w := by
    dsimp only [X_deriv]; rw [hX0, hX1, hΦ₂x, hd2]; ring
  have hqIoo : flowSpeed (pmU1 w) (pmU2 w) ∈
      Set.Ioo monatomicBernoulliEOS.qCr monatomicBernoulliEOS.qMax := by
    rw [monatomicBernoulliEOS_qCr, monatomicBernoulliEOS_qMax]; exact pmSpeed_mem_Ioo hw
  have hc_sub : monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)) ^ 2 -
      pmU1 w ^ 2 ≠ 0 := by rw [pmSoundSpeed_sq hw]; exact (pmSoundSpeed_sq_sub_pmU1_sq_pos hw).ne'
  have htr := transport_L1_eq_transportL1RHS (hasDerivAt_pmU1 w).differentiableAt
    (hasDerivAt_pmU2 w).differentiableAt (hasDerivAt_pmLambdaPlus hw_Ioo).differentiableAt
    hqIoo hc_sub (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hw_Ioo)
      fun _ hs ↦ pm_lorentzInner_null_Ioo hs)
  rw [hΦ₁0, hΦ₂0, hL_fn]
  have hω : omega1True (acousticMetricDeriv monatomicBernoulliEOS (pmU1 w, pmU2 w))
      (fun i : Fin 2 ↦ if i = 0 then 1 else pmLambdaPlus w)
      (fun i ↦ if i = 0 then X_deriv Φ₁ (x, 0) else X_deriv Φ₂ (x, 0)) =
      μ * (-η * deriv (bumpM M) x) *
        transportL1RHS (monatomicBernoulliEOS.soundSpeed (flowSpeed (pmU1 w) (pmU2 w)))
          (pmU1 w) (pmU2 w) (pmLambdaPlus w)
          (acousticMetricDeriv monatomicBernoulliEOS (pmU1 w, pmU2 w))
          (fun i : Fin 2 ↦ if i = 0 then 1 else pmLambdaPlus w)
          (fun i : Fin 2 ↦ if i = 0 then deriv pmU1 w else deriv pmU2 w) := by
    rw [omega1True_def, transportL1RHS_def]
    simp only [Fin.sum_univ_two, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hXΦ₁, hXΦ₂]
    dsimp only [XRaw1]; ring
  rw [hω, ← htr]; ring

private lemma gapL_ge_two_wL {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (x : ℝ) :
    2 * wL η M x ≤ gapL η M x := by
  set w := wL η M x
  have hw := wL_mem_Icc hη0 hη1 hM x
  set B := 28 + 4 * w - 7 * w ^ 2
  set Q := 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28
  have hB : 0 < B := by dsimp only [B]; nlinarith [hw.1, hw.2]
  have hQ : 0 < Q := by dsimp only [Q]; linarith [pmQ_ge_24 w]
  have hgap : gapL η M x = 100 * w * (w ^ 2 + 4) ^ 2 / (B * Q) := by
    rw [gapL_def, show wL η M x = w from rfl, pmLambdaPlus_eq_rat (wL_mem_Ioo hη0 hη1 hM x),
      pmLambdaMinus_def]
    change _ / Q - (4 - 28 * w - w ^ 2) / B = _ / (B * Q)
    field_simp [hB.ne', hQ.ne']; dsimp only [B, Q]; ring
  rw [hgap, le_div_iff₀ (mul_pos hB hQ)]
  have hid : 50 * (w ^ 2 + 4) ^ 2 - B * Q = (w - 1) ^ 2 * (7 * w ^ 2 + 4 * w + 4) ^ 2 := by
    dsimp only [B, Q]; ring
  have hnn : 0 ≤ (w - 1) ^ 2 * (7 * w ^ 2 + 4 * w + 4) ^ 2 := by positivity
  nlinarith [hw.1]

private lemma pmNum_ub {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    100 * (2 - w ^ 2) * (w ^ 2 + 1) * (w ^ 2 + 4) ≤ 1125 := by
  have h1 : (2 - w ^ 2) * (w ^ 2 + 1) ≤ 9 / 4 := by nlinarith [sq_nonneg (w ^ 2 - 1 / 2)]
  have h2 : 0 ≤ (2 - w ^ 2) * (w ^ 2 + 1) := mul_nonneg (by nlinarith [hw.1, hw.2]) (by positivity)
  have h3 : w ^ 2 + 4 ≤ 5 := by nlinarith [hw.1, hw.2]
  nlinarith

private lemma deriv_pmLambdaPlus_bounds_half {w : ℝ} (hw : w ∈ Icc (1 / 2) 1) :
    1 / 5 ≤ deriv pmLambdaPlus w ∧ deriv pmLambdaPlus w ≤ 6 / 5 := by
  rw [(hasDerivAt_pmLambdaPlus ⟨by linarith [hw.1], by linarith [hw.2]⟩).deriv]
  set Q := 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28
  have hw0 : 0 ≤ w := by linarith [hw.1]
  have hQ31 : 31 ≤ Q := by
    nlinarith [mul_nonneg (pow_nonneg hw0 3) (by linarith [hw.1] : 0 ≤ 7 * w - 2),
      mul_nonneg (by linarith [hw.1] : 0 ≤ w - 1 / 2) (by linarith [hw.1] : 0 ≤ 21 * w + 13 / 2)]
  have hQ50 : Q ≤ 50 := by
    have : 0 ≤ (1 - w) * (7 * w ^ 3 + 5 * w ^ 2 + 26 * w + 22) :=
      mul_nonneg (by linarith [hw.2]) (by positivity)
    dsimp only [Q]; linarith
  have hnum_ub := pmNum_ub hw
  have hnum_lb : 500 ≤ 100 * (2 - w ^ 2) * (w ^ 2 + 1) * (w ^ 2 + 4) := by
    have h1 : 1 ≤ 2 - w ^ 2 := by nlinarith [hw.1, hw.2]
    have h2 : 5 / 4 ≤ w ^ 2 + 1 := by nlinarith [hw.1]
    have h3 : 17 / 4 ≤ w ^ 2 + 4 := by nlinarith [hw.1]
    have h12 : 5 / 4 ≤ (2 - w ^ 2) * (w ^ 2 + 1) := by nlinarith
    nlinarith
  exact ⟨by rw [le_div_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith [sq_nonneg Q],
    by rw [div_le_iff₀ (sq_pos_of_pos (by linarith))]; nlinarith⟩

private lemma deriv_pmLambdaPlus_le_four_fifths {w : ℝ} (hw : w ∈ Icc (3 / 4) 1) :
    deriv pmLambdaPlus w ≤ 4 / 5 := by
  rw [(hasDerivAt_pmLambdaPlus ⟨by linarith [hw.1], by linarith [hw.2]⟩).deriv]
  set Q := 7 * w ^ 4 - 2 * w ^ 3 + 21 * w ^ 2 - 4 * w + 28
  have hQ38 : 38 ≤ Q := by
    have hw2 : 9 / 16 ≤ w ^ 2 := by nlinarith [hw.1]
    have : 27 / 64 ≤ w ^ 3 := by nlinarith [hw.1, hw2]
    have : 351 / 256 ≤ w ^ 3 * (7 * w - 2) := by nlinarith [hw.1]
    have : 0 ≤ (w - 3 / 4) * (21 * w + 47 / 4) :=
      mul_nonneg (by linarith [hw.1]) (by linarith [hw.1])
    dsimp only [Q]; linarith
  have hnum_ub := pmNum_ub ⟨by linarith [hw.1], hw.2⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma pmU2Deriv_ge_third {w : ℝ} (hw : w ∈ Icc (3 / 4) 1) : 1 / 3 ≤ pmU2Deriv w := by
  rw [pmU2Deriv_def]
  have h4 : 0 < 4 + w ^ 2 := by positivity
  have hden : 0 < 5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2) := by positivity
  have hB : 25 ≤ 28 + 4 * w - 7 * w ^ 2 := by nlinarith [hw.1, hw.2]
  have hw0 : 0 < w := by linarith [hw.1]
  rw [le_div_iff₀ hden]
  suffices hsq : (1 / 3 * (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))) ^ 2 ≤
      (6 * w * (28 + 4 * w - 7 * w ^ 2)) ^ 2 by
    nlinarith [show 0 ≤ 6 * w * (28 + 4 * w - 7 * w ^ 2) by positivity]
  have hpow5 : ((4 + w ^ 2) ^ ((5 : ℝ) / 2)) ^ 2 = (4 + w ^ 2) ^ 5 := by
    rw [← Real.rpow_natCast ((4 + w ^ 2) ^ ((5 : ℝ) / 2)) 2, ← Real.rpow_mul h4.le,
      show ((5 : ℝ) / 2) * (2 : ℕ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlsq : (1 / 3 * (5 * Real.sqrt 2 * (4 + w ^ 2) ^ ((5 : ℝ) / 2))) ^ 2 =
      (50 / 9) * (4 + w ^ 2) ^ 5 := by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hpow5]; ring
  have hw2_lb : 9 / 16 ≤ w ^ 2 := by nlinarith [hw.1]
  have hw2_ub : w ^ 2 ≤ 1 := by nlinarith [hw.1, hw.2]
  have hpoly : (4 + w ^ 2) ^ 5 ≤ 1024 + 2101 * w ^ 2 := by
    have : 0 ≤ w ^ 2 * (1 - w ^ 2) * (821 + 181 * w ^ 2 + 21 * (w ^ 2) ^ 2 + (w ^ 2) ^ 3) := by
      positivity
    linarith [show (1024 + 2101 * w ^ 2) - (4 + w ^ 2) ^ 5 =
      w ^ 2 * (1 - w ^ 2) * (821 + 181 * w ^ 2 + 21 * (w ^ 2) ^ 2 + (w ^ 2) ^ 3) by ring]
  rw [hlsq]; nlinarith [show (625 : ℝ) ≤ (28 + 4 * w - 7 * w ^ 2) ^ 2 by nlinarith]

private lemma bumpM_mid {M : ℝ} (hM : 1 ≤ M) : bumpM M (-M - 1 / 2) = 1 / 2 := by
  have hM0 : 0 < M := by linarith
  have h2 : 1 ≤ -(-M - 1 / 2) / M := (le_div_iff₀ hM0).mpr (by linarith)
  have h2not : ¬ -(-M - 1 / 2) / M ≤ 0 := by linarith
  rw [bumpM_def, show -M - 1 / 2 + M + 1 = 1 / 2 by ring,
    hermiteStep_def (1 / 2), hermiteStep_def (-(-M - 1 / 2) / M), hermitePoly_def]
  simp only [h2not, h2, ↓reduceIte]; norm_num

/-! ### 4. Main Case-2 Refutation and Concrete Non-Vacuity Theorem -/

private lemma pm_sub_one_abs_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (1 / 2) 1, |f' t| ≤ 2) {η M : ℝ}
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1 / 2) (hM : 1 ≤ M) (x : ℝ) :
    |f (wL η M x) - f 1| ≤ 2 * η := by
  have hw := wL_mem_Icc hη0 hη1 hM x
  have hdiff : 1 - wL η M x ≤ η := by rw [wL_def]; nlinarith [(bumpM_mem_Icc hM x).2]
  rcases eq_or_lt_of_le hw.2 with heq | hlt
  · rw [heq, sub_self, abs_zero]; linarith
  · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t _ ↦ (hf t).continuousAt.continuousWithinAt) fun t _ ↦ hf t
    rw [abs_sub_comm, (div_eq_iff (sub_pos.mpr hlt).ne').mp hslope.symm, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr hw.2)]
    exact mul_le_mul (hf' ξ ⟨hw.1.trans (Ioo_subset_Icc_self hξ).1, (Ioo_subset_Icc_self hξ).2⟩)
      hdiff (sub_nonneg.mpr hw.2) (by norm_num)

private lemma bumpM_at_neg_M {M : ℝ} (hM : 1 ≤ M) : bumpM M (-M) = 1 := by
  rw [bumpM_def, show -M + M + 1 = 1 by ring,
    show -(-M) / M = 1 by field_simp [(by linarith : M ≠ 0)], hermiteStep_def 1]
  simp [show ¬ (1 : ℝ) ≤ 0 by norm_num]

private lemma qSq_monotone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    4 * (a ^ 2 + 1) / (a ^ 2 + 4) ≤ 4 * (b ^ 2 + 1) / (b ^ 2 + 4) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg a, sq_nonneg b, show a ^ 2 ≤ b ^ 2 by nlinarith]

private lemma pmWave_jac_half {η M : ℝ} (hη_pos : 0 < η) (hη1 : η ≤ 1 / 2) (hM2 : 2 ≤ M)
    {y : ℝ} (hy : y ∈ Ioo (-(1 / (20 * η))) (M / (20 * η) + 1 / (20 * η))) (ξ : ℝ) :
    (1 / 2 : ℝ) ≤ 1 + y * deriv (lamL η M) ξ := by
  have hdl := deriv_lamL_bounds hη_pos.le hη1 (by linarith) ξ
  by_cases hy0 : 0 ≤ y
  · by_cases hd : 0 ≤ deriv (lamL η M) ξ
    · linarith [mul_nonneg hy0 hd]
    · push Not at hd
      have h1 : 1 / (20 * η) ≤ M / (40 * η) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have h2 : M / (20 * η) + M / (40 * η) = 3 * M / (40 * η) := by ring
      have hmul := mul_le_mul (by linarith [hy.2] : y ≤ 3 * M / (40 * η))
        (by linarith [hdl.1] : -deriv (lamL η M) ξ ≤ 35 * η / (8 * M)) (by linarith) (by positivity)
      have hcalc : (3 * M / (40 * η)) * (35 * η / (8 * M)) = 21 / 64 := by
        field_simp [hη_pos.ne', (show M ≠ 0 by linarith)]; ring
      linarith
  · push Not at hy0
    by_cases hd : deriv (lamL η M) ξ ≤ 0
    · linarith [mul_nonneg_of_nonpos_of_nonpos hy0.le hd]
    · push Not at hd
      have hmul := mul_le_mul (by linarith [hy.1] : -y ≤ 1 / (20 * η)) hdl.2 (by linarith)
        (by positivity)
      have hcalc : (1 / (20 * η)) * (35 * η / 8) = 7 / 32 := by field_simp [hη_pos.ne']; ring
      linarith

private lemma pmWave_lifespan_bounds {η M A δ₁ δ₂ : ℝ} (hη_pos : 0 < η) (hη_half : η ≤ 1 / 2)
    (hA : 0 < A) (hM_big : 200 * max A 1 ≤ M) (hδ₁_lb : (7 / 32) * η ≤ δ₁)
    (hδ₁_ub : δ₁ ≤ (21 / 4) * η) (hδ₁_ub4 : η ≤ 1 / 4 → δ₁ ≤ (7 / 3) * η)
    (hδ₂_lb : (35 / 32) * η ≤ δ₂) :
    let qMinSq := 4 * ((1 - η) ^ 2 + 1) / ((1 - η) ^ 2 + 4)
    let T₀ := M / (20 * η)
    (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < 1 / δ₁ ∧
    (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < T₀ ∧
    A * ((qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂)) < T₀ ∧
    2 / δ₁ < T₀ ∧ A * (2 / δ₁) < T₀ := by
  intro qMinSq T₀
  have hδ₁_pos : 0 < δ₁ := by linarith
  have hδ₂_pos : 0 < δ₂ := by linarith
  have hq_ub : qMinSq - monatomicBernoulliEOS.qCr ^ 2 < 3 / 5 := by
    rw [monatomicBernoulliEOS_qCr, one_pow]; dsimp only [qMinSq]
    have hsq : (1 - η) ^ 2 < 1 := by nlinarith
    have h85 : 4 * ((1 - η) ^ 2 + 1) / ((1 - η) ^ 2 + 4) < 8 / 5 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hsonic : (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < 1 / δ₁ := by
    by_cases hη4 : η ≤ 1 / 4
    · have hδ₁_4 := hδ₁_ub4 hη4
      have h1 : (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < (3 / 5) / (2 * δ₂) :=
        div_lt_div_of_pos_right hq_ub (by positivity)
      have h2 : (3 / 5 : ℝ) / (2 * δ₂) ≤ (3 / 5) / (2 * ((35 / 32) * η)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h3 : (48 : ℝ) / (175 * η) < 3 / (7 * η) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have h4 : (3 : ℝ) / (7 * η) ≤ 1 / δ₁ := by
        rw [div_le_div_iff₀ (by positivity) hδ₁_pos]; nlinarith
      linarith [show (3 / 5 : ℝ) / (2 * ((35 / 32) * η)) = 48 / (175 * η) by ring]
    · push Not at hη4
      have hq_ub4 : qMinSq - monatomicBernoulliEOS.qCr ^ 2 < 3 / 8 := by
        rw [monatomicBernoulliEOS_qCr, one_pow]; dsimp only [qMinSq]
        have hsq : (1 - η) ^ 2 < 9 / 16 := by nlinarith
        have h118 : 4 * ((1 - η) ^ 2 + 1) / ((1 - η) ^ 2 + 4) < 11 / 8 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have h1 : (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < (3 / 8) / (2 * δ₂) :=
        div_lt_div_of_pos_right hq_ub4 (by positivity)
      have h2 : (3 / 8 : ℝ) / (2 * δ₂) ≤ (3 / 8) / (2 * ((35 / 32) * η)) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      have h3 : (6 : ℝ) / (35 * η) < 4 / (21 * η) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      have h4 : (4 : ℝ) / (21 * η) ≤ 1 / δ₁ := by
        rw [div_le_div_iff₀ (by positivity) hδ₁_pos]; nlinarith
      linarith [show (3 / 8 : ℝ) / (2 * ((35 / 32) * η)) = 6 / (35 * η) by ring]
  have hratio : (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < 1 / η := by
    have h1 := div_lt_div_of_pos_right hq_ub (by positivity : 0 < 2 * δ₂)
    have h2 : (3 / 5 : ℝ) / (2 * δ₂) ≤ (3 / 5) / (2 * ((35 / 32) * η)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have h3 : (3 / 5 : ℝ) / (2 * ((35 / 32) * η)) < 1 / η := by
      rw [show (3 / 5 : ℝ) / (2 * ((35 / 32) * η)) = 48 / (175 * η) by ring,
        div_lt_div_iff₀ (by positivity) hη_pos]; linarith
    linarith
  have hmax1 : 1 ≤ max A 1 := le_max_right A 1
  have hT₀_ge : 10 * max A 1 / η ≤ T₀ := by
    dsimp only [T₀]; rw [div_le_div_iff₀ hη_pos (by positivity)]; nlinarith
  have hT₀_1 : 1 / η ≤ T₀ := by
    have : 1 / η ≤ 10 * max A 1 / η := div_le_div_of_nonneg_right (by linarith) hη_pos.le
    linarith
  have hAT₀ : A * ((qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂)) < T₀ := by
    have h1 := mul_lt_mul_of_pos_left hratio hA
    have h2 : A * (1 / η) ≤ 10 * max A 1 / η := by
      rw [show A * (1 / η) = A / η by ring]
      exact div_le_div_of_nonneg_right (by linarith [le_max_left A 1]) hη_pos.le
    linarith
  have h2_ub : 2 / δ₁ ≤ 64 / (7 * η) := by
    rw [div_le_div_iff₀ hδ₁_pos (by positivity)]; linarith
  have h2_T₀ : 2 / δ₁ < T₀ := by
    have h1 : 64 / (7 * η) < 10 * max A 1 / η := by
      rw [div_lt_div_iff₀ (by positivity) hη_pos]; nlinarith
    linarith
  have hA2_T₀ : A * (2 / δ₁) < T₀ := by
    have h1 : A * (2 / δ₁) ≤ max A 1 * (64 / (7 * η)) :=
      mul_le_mul (le_max_left A 1) h2_ub (by positivity) (by linarith)
    have h2 : max A 1 * (64 / (7 * η)) < 10 * max A 1 / η := by
      rw [show max A 1 * (64 / (7 * η)) = (64 * max A 1) / (7 * η) by ring,
        div_lt_div_iff₀ (by positivity) hη_pos]; nlinarith
    linarith
  exact ⟨hsonic, lt_of_lt_of_le hratio hT₀_1, hAT₀, h2_T₀, hA2_T₀⟩

/-- **Case-2 Refutation of `Theorem \ref{thm:main}`**:
for every `ε > 0`, `δ > 0`, and `A > 0`, there exist an exact $C^3$ simple-wave potential
`φ = pmWavePhi η M` and $C^2$ eikonal function `u = pmWaveEikonal η M` on `ℝ × [0, T₀]`
satisfying `steadyPotentialOp monatomicBernoulliEOS φ = 0`, `eikonalResidual = 0`,
`0 < partialY u`, `0 < μ`, `qCr < q`, `1 < machNumber`, all repaired initial-data hypotheses
of `Theorem \ref{thm:main}` at `Σ = {y = 0}`, and `0 < δ₁`, `0 < δ₂` (with `δ₁ = sSup [ω₁]_-`
defined via `omega1True`) satisfying `(qMinSq - qCr ^ 2) / (2 * δ₂) < 1 / δ₁`,
`(qMinSq - qCr ^ 2) / (2 * δ₂) < T₀`, `A * ((qMinSq - qCr ^ 2) / (2 * δ₂)) < T₀`, `2 / δ₁ < T₀`,
and `A * (2 / δ₁) < T₀`, refuting both lifespan bounds and sonic-line formation simultaneously. -/
theorem refutation_thm_main_lifespan_and_sonic_line
    {ε δ A : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ (T₀ δy U_c qMinSq δ₁ δ₂ : ℝ) (φ u : ℝ × ℝ → ℝ),
      0 < T₀ ∧ 0 < δy ∧
      let Φ₁ := partialY φ; let Φ₂ := partialX φ
      let gInv := fun p ↦
        acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p)) (Φ₁ p) (Φ₂ p)
      let μ := fun p ↦ invFoliationDensity (gInv p) (partialY u p) (partialX u p)
      let L_vec := fun p ↦ nullL (gInv p) (μ p) (partialY u p) (partialX u p)
      let LBarCheck_vec := fun p ↦
        nullLBarCheck (μ p) (nullLBar (L_vec p) (radialXRaw (gInv p) (L_vec p)))
      let X_vec := fun p ↦ μ p • radialXRaw (gInv p) (L_vec p)
      let L_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        L_vec p 0 * partialY f p + L_vec p 1 * partialX f p
      let LBarCheck_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        LBarCheck_vec p 0 * partialY f p + LBarCheck_vec p 1 * partialX f p
      let X_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        X_vec p 0 * partialY f p + X_vec p 1 * partialX f p
      let ω₁ := fun p ↦
        omega1True (acousticMetricDeriv monatomicBernoulliEOS (Φ₁ p, Φ₂ p))
          (L_vec p) (fun i ↦ if i = 0 then X_deriv Φ₁ p else X_deriv Φ₂ p)
      ContDiffOn ℝ 3 φ (Set.univ ×ˢ Set.Ioo (-δy) (T₀ + δy)) ∧
      ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Ioo (-δy) (T₀ + δy)) ∧
      (∀ p ∈ Set.univ ×ˢ Set.Icc 0 T₀, steadyPotentialOp monatomicBernoulliEOS φ p = 0) ∧
      (∀ x : ℝ, u (x, 0) = 1 - x) ∧
      (∀ p ∈ Set.univ ×ˢ Set.Icc 0 T₀,
        eikonalResidual (gInv p) (partialY u p) (partialX u p) = 0 ∧
        0 < partialY u p ∧ 0 < μ p ∧
        monatomicBernoulliEOS.qCr < potentialSpeed φ p ∧
        1 < machNumber monatomicBernoulliEOS φ p) ∧
      (∀ x : ℝ, |Φ₁ (x, 0)| ≤ ε ∧ |L_deriv Φ₁ (x, 0)| ≤ ε ∧ |L_deriv Φ₂ (x, 0)| ≤ ε) ∧
      (∀ x : ℝ, |LBarCheck_deriv Φ₁ (x, 0)| ≤ δ ∧ |LBarCheck_deriv Φ₂ (x, 0)| ≤ δ) ∧
      ((∀ x : ℝ, |Φ₂ (x, 0)| ≤ pmK) ∧ (∃ x : ℝ, |Φ₂ (x, 0)| = pmK) ∧
        (∀ x : ℝ, pmK - ε ≤ |Φ₂ (x, 0)|)) ∧
      (∀ x : ℝ, u (x, 0) ≤ U_c →
        Φ₁ (x, 0) = 0 ∧ Φ₂ (x, 0) - pmK = 0 ∧
        L_deriv Φ₁ (x, 0) = 0 ∧ L_deriv Φ₂ (x, 0) = 0) ∧
      (monatomicBernoulliEOS.qCr ^ 2 < qMinSq ∧
        (∀ x : ℝ, qMinSq ≤ potentialSpeed φ (x, 0) ^ 2) ∧
        (∃ x : ℝ, potentialSpeed φ (x, 0) ^ 2 = qMinSq)) ∧
      0 < δ₁ ∧ 0 < δ₂ ∧
      δ₁ = sSup (Set.range fun x ↦ negPart (ω₁ (x, 0))) ∧
      δ₂ = sSup (Set.range fun x ↦ negPart (Φ₂ (x, 0) * L_deriv Φ₂ (x, 0))) ∧
      (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < 1 / δ₁ ∧
      (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < T₀ ∧
      A * ((qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂)) < T₀ ∧
      2 / δ₁ < T₀ ∧
      A * (2 / δ₁) < T₀ := by
  let η : ℝ := min (1 / 2) (ε / 20); let M : ℝ := max 2 (200 * max A 1)
  let T₀ : ℝ := M / (20 * η); let δy : ℝ := 1 / (20 * η)
  let qMinSq : ℝ := 4 * ((1 - η) ^ 2 + 1) / ((1 - η) ^ 2 + 4)
  let φ : ℝ × ℝ → ℝ := pmWavePhi η M; let u : ℝ × ℝ → ℝ := pmWaveEikonal η M
  let Φ₁ := partialY φ; let Φ₂ := partialX φ
  let gInv : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
    acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p)) (Φ₁ p) (Φ₂ p)
  let μ : ℝ × ℝ → ℝ := fun p ↦ invFoliationDensity (gInv p) (partialY u p) (partialX u p)
  let L_vec : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ nullL (gInv p) (μ p) (partialY u p) (partialX u p)
  let LBarCheck_vec : ℝ × ℝ → Fin 2 → ℝ := fun p ↦
    nullLBarCheck (μ p) (nullLBar (L_vec p) (radialXRaw (gInv p) (L_vec p)))
  let X_vec : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ μ p • radialXRaw (gInv p) (L_vec p)
  let L_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
    L_vec p 0 * partialY f p + L_vec p 1 * partialX f p
  let LBarCheck_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
    LBarCheck_vec p 0 * partialY f p + LBarCheck_vec p 1 * partialX f p
  let X_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
    X_vec p 0 * partialY f p + X_vec p 1 * partialX f p
  let ω₁ := fun p ↦
    omega1True (acousticMetricDeriv monatomicBernoulliEOS (Φ₁ p, Φ₂ p))
      (L_vec p) (fun i ↦ if i = 0 then X_deriv Φ₁ p else X_deriv Φ₂ p)
  let δ₁ : ℝ := sSup (Set.range fun x ↦ negPart (ω₁ (x, 0)))
  let δ₂ : ℝ := sSup (Set.range fun x ↦ negPart (Φ₂ (x, 0) * L_deriv Φ₂ (x, 0)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η ≤ 1 / 2 := min_le_left _ _; have hη_eps : η ≤ ε / 20 := min_le_right _ _
  have hM_two : 2 ≤ M := le_max_left _ _; have hM_one : 1 ≤ M := by linarith
  have hM_big : 200 * max A 1 ≤ M := le_max_right _ _
  have hT₀_pos : 0 < T₀ := by positivity
  have hδy_pos : 0 < δy := by positivity
  let I : Set ℝ := Ioo (-δy) (T₀ + δy)
  have hI_open : IsOpen I := isOpen_Ioo; have h0I : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have hjac : ∀ y ∈ I, ∀ ξ, (1 / 2 : ℝ) ≤ 1 + y * deriv (lamL η M) ξ := fun y hy ξ ↦
    pmWave_jac_half hη_pos hη_half hM_two hy ξ
  have hIcc_sub : (Set.univ : Set ℝ) ×ˢ Set.Icc 0 T₀ ⊆ Set.univ ×ˢ I := by
    rintro ⟨x, y⟩ ⟨_, hy0, hyT⟩; exact ⟨mem_univ x, ⟨by linarith, by linarith⟩⟩
  have hLPhi_zero := fun x ↦ L_deriv_pmWavePhi_at_zero hI_open h0I hη_pos.le hη_half hM_one
    (by norm_num) hjac x
  have hμ_zero : ∀ x, μ (x, 0) = 2 / gapL η M x := fun x ↦
    mu_pmWave_at_zero hI_open h0I hη_pos.le hη_half hM_one (by norm_num) hjac x
  have hω₁_zero : ∀ x, ω₁ (x, 0) =
      -μ (x, 0) * η * deriv (bumpM M) x * deriv pmLambdaPlus (wL η M x) := fun x ↦
    omega1_pmWave_at_zero hI_open h0I hη_pos.le hη_half hM_one (by norm_num) hjac x
  have hx_zero : ∀ x : ℝ, partialX φ (x, 0) = pmU2 (wL η M x) := fun x ↦ by
    dsimp only [φ]
    rw [partialX_pmWavePhi hI_open hη_pos.le hη_half hM_one (by norm_num) hjac h0I,
      xiL_def, charInv_zero]
  have hy_zero : ∀ x : ℝ, partialY φ (x, 0) = pmU1 (wL η M x) := fun x ↦ by
    dsimp only [φ]
    rw [partialY_pmWavePhi hI_open hη_pos.le hη_half hM_one (by norm_num) hjac h0I,
      xiL_def, charInv_zero]
  have hdb_abs : ∀ x : ℝ, |deriv (bumpM M) x| ≤ 35 / 16 := fun x ↦ by
    have hdb := deriv_bumpM_bounds hM_one x
    have : 35 / (16 * M) ≤ 35 / 16 := div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (by linarith)
    exact abs_le.mpr ⟨by linarith [hdb.1], hdb.2⟩
  have hL2_abs : ∀ x : ℝ, |L_deriv Φ₂ (x, 0)| ≤ 35 * η / 2 := fun x ↦ by
    have hgap := gapL_bounds hη_pos.le hη_half hM_one x
    have hu2d := pmU2Deriv_bounds (wL_mem_Icc hη_pos.le hη_half hM_one x)
    dsimp only [L_deriv, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]
    rw [(hLPhi_zero x).2, show -η * deriv (bumpM M) x = -(η * deriv (bumpM M) x) by ring,
      abs_mul, abs_mul, abs_of_pos (by linarith [hgap.1]), abs_neg, abs_mul, abs_of_pos hη_pos]
    calc gapL η M x * |pmU2Deriv (wL η M x)| * (η * |deriv (bumpM M) x|)
        ≤ 4 * 2 * (η * (35 / 16)) := by
          gcongr; exacts [hgap.2, abs_le.mpr ⟨by linarith [hu2d.1], hu2d.2⟩, hdb_abs x]
      _ = 35 * η / 2 := by ring
  have hδ₁_ub_all : ∀ x : ℝ, negPart (ω₁ (x, 0)) ≤ (21 / 4) * η := fun x ↦ by
    have hgap := (gapL_bounds hη_pos.le hη_half hM_one x).1
    have hdp := deriv_pmLambdaPlus_bounds_half (wL_mem_Icc hη_pos.le hη_half hM_one x)
    have hμ_ub : μ (x, 0) ≤ 2 := by rw [hμ_zero x]; exact div_le_self (by norm_num) hgap
    have hμ_nn : 0 ≤ μ (x, 0) := by rw [hμ_zero x]; exact div_nonneg (by norm_num) (by linarith)
    have hneg : -ω₁ (x, 0) ≤ (21 / 4) * η := by
      rw [hω₁_zero x, show -(-μ (x, 0) * η * deriv (bumpM M) x * deriv pmLambdaPlus (wL η M x)) =
        (μ (x, 0) * η * deriv pmLambdaPlus (wL η M x)) * deriv (bumpM M) x by ring]
      have hfac_nn : 0 ≤ μ (x, 0) * η * deriv pmLambdaPlus (wL η M x) :=
        mul_nonneg (mul_nonneg hμ_nn hη_pos.le) (by linarith [hdp.1])
      have hfac_ub : μ (x, 0) * η * deriv pmLambdaPlus (wL η M x) ≤ 2 * η * (6 / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hμ_ub hη_pos.le) hdp.2 (by linarith [hdp.1])
          (by positivity)
      by_cases hdb0 : 0 ≤ deriv (bumpM M) x
      · calc (μ (x, 0) * η * deriv pmLambdaPlus (wL η M x)) * deriv (bumpM M) x
            ≤ (2 * η * (6 / 5)) * (35 / 16) :=
              mul_le_mul hfac_ub (deriv_bumpM_bounds hM_one x).2 hdb0 (by positivity)
          _ = (21 / 4) * η := by ring
      · exact (mul_nonpos_of_nonneg_of_nonpos hfac_nn (le_of_not_ge hdb0)).trans (by positivity)
    rw [negPart_eq_max_neg_zero]; exact max_le hneg (by positivity)
  have hbdd₁ : BddAbove (Set.range fun x ↦ negPart (ω₁ (x, 0))) :=
    ⟨(21 / 4) * η, by rintro _ ⟨x, rfl⟩; exact hδ₁_ub_all x⟩
  have hδ₁_le_all : δ₁ ≤ (21 / 4) * η :=
    csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hδ₁_ub_all x)
  have hδ₁_lb : (7 / 32) * η ≤ δ₁ := by
    refine le_trans ?_ (le_csSup hbdd₁ ⟨-M - 1 / 2, rfl⟩)
    have hgap := gapL_bounds hη_pos.le hη_half hM_one (-M - 1 / 2)
    have hdp :=
      (deriv_pmLambdaPlus_bounds_half (wL_mem_Icc hη_pos.le hη_half hM_one (-M - 1 / 2))).1
    have hμ_lb : 1 / 2 ≤ μ (-M - 1 / 2, 0) := by
      rw [hμ_zero (-M - 1 / 2), le_div_iff₀ (by linarith [hgap.1])]; linarith [hgap.2]
    have hneg : ω₁ (-M - 1 / 2, 0) ≤ -((7 / 32) * η) := by
      rw [hω₁_zero (-M - 1 / 2), deriv_bumpM_mid hM_one]
      have h1 : (1 / 2 : ℝ) * η * (35 / 16) * (1 / 5) ≤
          μ (-M - 1 / 2, 0) * η * (35 / 16) * deriv pmLambdaPlus (wL η M (-M - 1 / 2)) := by
        gcongr
      linarith
    dsimp only; rw [negPart_of_neg (by linarith [show 0 < (7 / 32) * η by positivity])]; linarith
  have hδ₁_pos : 0 < δ₁ := by linarith [show 0 < (7 / 32) * η by positivity]
  have hbdd₂ : BddAbove (Set.range fun x ↦ negPart (Φ₂ (x, 0) * L_deriv Φ₂ (x, 0))) := by
    refine ⟨35 * η, ?_⟩; rintro _ ⟨x, rfl⟩
    have hu2 := pmU2_bounds (wL_mem_Icc hη_pos.le hη_half hM_one x)
    have hpmK2 : pmK ≤ 2 := by rw [pmK_def]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hprod : |Φ₂ (x, 0) * L_deriv Φ₂ (x, 0)| ≤ 35 * η := by
      dsimp only [Φ₂]; rw [abs_mul, hx_zero x, abs_of_nonneg (by linarith [hu2.1])]
      calc pmU2 (wL η M x) * |L_deriv Φ₂ (x, 0)|
          ≤ 2 * (35 * η / 2) := mul_le_mul (hu2.2.trans hpmK2) (hL2_abs x) (abs_nonneg _)
            (by norm_num)
        _ = 35 * η := by ring
    dsimp only; rw [negPart_eq_max_neg_zero]
    exact max_le (by linarith [(abs_le.mp hprod).1]) (by positivity)
  have hδ₂_lb : (35 / 32) * η ≤ δ₂ := by
    refine le_trans ?_ (le_csSup hbdd₂ ⟨-M - 1 / 2, rfl⟩)
    have hw_eq : wL η M (-M - 1 / 2) = 1 - η / 2 := by rw [wL_def, bumpM_mid hM_one]; ring
    have hw34 : wL η M (-M - 1 / 2) ∈ Icc (3 / 4) 1 := by
      rw [hw_eq]; exact ⟨by linarith, by linarith⟩
    have hu2 := (pmU2_bounds (wL_mem_Icc hη_pos.le hη_half hM_one (-M - 1 / 2))).1
    have hu2d := pmU2Deriv_ge_third hw34
    have hgap32 : 3 / 2 ≤ gapL η M (-M - 1 / 2) := by
      have hg := gapL_ge_two_wL hη_pos.le hη_half hM_one (-M - 1 / 2); linarith [hw34.1]
    have hL2_mid : L_deriv Φ₂ (-M - 1 / 2, 0) ≤ -((35 / 32) * η) := by
      dsimp only [L_deriv, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]
      rw [(hLPhi_zero (-M - 1 / 2)).2, deriv_bumpM_mid hM_one]
      have hprod : 1 / 2 ≤ gapL η M (-M - 1 / 2) * pmU2Deriv (wL η M (-M - 1 / 2)) := by nlinarith
      nlinarith
    have hprod_mid : Φ₂ (-M - 1 / 2, 0) * L_deriv Φ₂ (-M - 1 / 2, 0) ≤ -((35 / 32) * η) := by
      dsimp only [Φ₂]; rw [hx_zero (-M - 1 / 2)]; nlinarith
    dsimp only; rw [negPart_of_neg (by linarith [show 0 < (35 / 32) * η by positivity])]; linarith
  have hδ₂_pos : 0 < δ₂ := by linarith [show 0 < (35 / 32) * η by positivity]
  have hδ₁_ub4 : η ≤ 1 / 4 → δ₁ ≤ (7 / 3) * η := fun hη4 ↦ by
    refine csSup_le (Set.range_nonempty _) ?_; rintro _ ⟨x, rfl⟩
    have hw34 : wL η M x ∈ Icc (3 / 4) 1 := by
      have hb := bumpM_mem_Icc hM_one x
      rw [wL_def]; exact ⟨by nlinarith [hb.2], by nlinarith [hb.1]⟩
    have hgap32 : 3 / 2 ≤ gapL η M x := by
      have hg := gapL_ge_two_wL hη_pos.le hη_half hM_one x; linarith [hw34.1]
    have hμ_ub : μ (x, 0) ≤ 4 / 3 := by rw [hμ_zero x, div_le_iff₀ (by linarith)]; linarith
    have hμ_nn : 0 ≤ μ (x, 0) := by rw [hμ_zero x]; exact div_nonneg (by norm_num) (by linarith)
    have hdp_lb := (deriv_pmLambdaPlus_bounds_half (wL_mem_Icc hη_pos.le hη_half hM_one x)).1
    have hdp_ub := deriv_pmLambdaPlus_le_four_fifths hw34
    have hneg : -ω₁ (x, 0) ≤ (7 / 3) * η := by
      rw [hω₁_zero x, show -(-μ (x, 0) * η * deriv (bumpM M) x * deriv pmLambdaPlus (wL η M x)) =
        (μ (x, 0) * η * deriv pmLambdaPlus (wL η M x)) * deriv (bumpM M) x by ring]
      have hfac_nn : 0 ≤ μ (x, 0) * η * deriv pmLambdaPlus (wL η M x) :=
        mul_nonneg (mul_nonneg hμ_nn hη_pos.le) (by linarith [hdp_lb])
      have hfac_ub : μ (x, 0) * η * deriv pmLambdaPlus (wL η M x) ≤ (4 / 3) * η * (4 / 5) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hμ_ub hη_pos.le) hdp_ub
          (by linarith [hdp_lb]) (by positivity)
      by_cases hdb0 : 0 ≤ deriv (bumpM M) x
      · calc (μ (x, 0) * η * deriv pmLambdaPlus (wL η M x)) * deriv (bumpM M) x
            ≤ ((4 / 3) * η * (4 / 5)) * (35 / 16) :=
              mul_le_mul hfac_ub (deriv_bumpM_bounds hM_one x).2 hdb0 (by positivity)
          _ = (7 / 3) * η := by ring
      · exact (mul_nonpos_of_nonneg_of_nonpos hfac_nn (le_of_not_ge hdb0)).trans (by positivity)
    dsimp only; rw [negPart_eq_max_neg_zero]; exact max_le hneg (by positivity)
  obtain ⟨hsonic_regime, hratio_T₀, hAT₀, h2_δ₁_T₀, hA2_δ₁_T₀⟩ :=
    pmWave_lifespan_bounds hη_pos hη_half hA hM_big hδ₁_lb hδ₁_le_all hδ₁_ub4 hδ₂_lb
  refine ⟨T₀, δy, 1, qMinSq, δ₁, δ₂, φ, u, hT₀_pos, hδy_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, hδ₁_pos, hδ₂_pos, rfl, rfl, hsonic_regime, hratio_T₀, hAT₀, h2_δ₁_T₀, hA2_δ₁_T₀⟩
  · exact contDiffOn_pmWavePhi hI_open hη_pos.le hη_half hM_one (by norm_num) hjac
  · exact contDiffOn_pmWaveEikonal hI_open hη_pos.le hη_half hM_one (by norm_num) hjac
  · exact fun p hp ↦ steadyPotentialOp_pmWavePhi_eq_zero hI_open hη_pos.le hη_half hM_one
      (by norm_num) hjac (hIcc_sub hp).2
  · exact fun x ↦ pmWaveEikonal_zero hη_pos.le hη_half hM_one x
  · intro p hp; have hpI := (hIcc_sub hp).2
    have heik := eikonalResidual_pmWaveEikonal_eq_zero hI_open hη_pos.le hη_half hM_one
      (by norm_num) hjac hpI
    have huy := (partialY_pmWaveEikonal hI_open hη_pos.le hη_half hM_one (by norm_num) hjac hpI).2
    have hw := wL_mem_Icc hη_pos.le hη_half hM_one (xiL η M p)
    have hspd : potentialSpeed φ p = flowSpeed (pmU1 (wL η M (xiL η M p)))
        (pmU2 (wL η M (xiL η M p))) := by
      rw [potentialSpeed_def, partialX_pmWavePhi hI_open hη_pos.le hη_half hM_one (by norm_num)
        hjac hpI, partialY_pmWavePhi hI_open hη_pos.le hη_half hM_one (by norm_num) hjac hpI,
        flowSpeed_def, flowSpeed_def, add_comm]
    have hm := pmSpeed_mem_Ioo hw
    have hq_gt : monatomicBernoulliEOS.qCr < potentialSpeed φ p := by
      rw [monatomicBernoulliEOS_qCr, hspd]; exact hm.1
    exact ⟨heik.1, huy, heik.2.1, hq_gt,
      (monatomicBernoulliEOS.supersonic_iff _ ⟨by linarith [hm.1, hspd], by
        rw [monatomicBernoulliEOS_qMax, hspd]; exact hm.2⟩).mpr hq_gt⟩
  · intro x
    have hgap := gapL_bounds hη_pos.le hη_half hM_one x
    have hw := wL_mem_Icc hη_pos.le hη_half hM_one x
    refine ⟨?_, ?_, (hL2_abs x).trans (by linarith)⟩
    · rw [hy_zero x]
      have h1 := pm_sub_one_abs_le hasDerivAt_pmU1 (fun _ ↦ pmU1Deriv_abs_le)
        hη_pos.le hη_half hM_one x
      rw [pmU1_one, sub_zero] at h1; exact h1.trans (by linarith)
    · dsimp only [L_deriv, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]
      rw [(hLPhi_zero x).1, show -η * deriv (bumpM M) x = -(η * deriv (bumpM M) x) by ring,
        abs_mul, abs_mul, abs_of_pos (by linarith [hgap.1]), abs_neg, abs_mul, abs_of_pos hη_pos]
      calc gapL η M x * |pmU1Deriv (wL η M x)| * (η * |deriv (bumpM M) x|)
          ≤ 4 * 2 * (η * (35 / 16)) := by
            gcongr
            · exact hgap.2
            · exact pmU1Deriv_abs_le hw
            · exact hdb_abs x
        _ ≤ ε := by linarith
  · intro x
    obtain ⟨h1, h2⟩ := LBarCheck_deriv_pmWavePhi_eq_zero hI_open hη_pos.le hη_half hM_one
      (by norm_num) hjac (p := (x, 0)) h0I
    dsimp only [LBarCheck_deriv, LBarCheck_vec, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]
    rw [h1, h2, abs_zero]; exact ⟨hδ.le, hδ.le⟩
  · have h0_val : partialX φ (0, 0) = pmK := by
      rw [hx_zero 0, wL_def, bumpM_eq_zero_of_nonneg hM_one le_rfl, mul_zero, sub_zero, pmU2_one]
    have hpmK_pos : 0 ≤ pmK := by rw [pmK_def]; positivity
    refine ⟨fun x ↦ ?_, ⟨0, by rw [h0_val, abs_of_nonneg hpmK_pos]⟩, fun x ↦ ?_⟩
    · rw [hx_zero x]; have hu2 := pmU2_bounds (wL_mem_Icc hη_pos.le hη_half hM_one x)
      rw [abs_of_nonneg (by linarith [hu2.1])]; exact hu2.2
    · rw [hx_zero x]; have hu2 := pmU2_bounds (wL_mem_Icc hη_pos.le hη_half hM_one x)
      rw [abs_of_nonneg (by linarith [hu2.1])]
      have h2 := pm_sub_one_abs_le hasDerivAt_pmU2 (fun _ ht ↦ abs_le.mpr
        ⟨by linarith [(pmU2Deriv_bounds ht).1], (pmU2Deriv_bounds ht).2⟩)
        hη_pos.le hη_half hM_one x
      rw [pmU2_one] at h2; linarith [(abs_le.mp h2).1]
  · intro x hux
    have hx0 : 0 ≤ x := by
      dsimp only [u] at hux; rw [pmWaveEikonal_zero hη_pos.le hη_half hM_one] at hux; linarith
    have hw1 : wL η M x = 1 := by
      rw [wL_def, bumpM_eq_zero_of_nonneg hM_one hx0, mul_zero, sub_zero]
    have hdb0 := deriv_bumpM_eq_zero_of_nonneg hM_one hx0
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hy_zero x, hw1, pmU1_one]
    · rw [hx_zero x, hw1, pmU2_one, sub_self]
    · dsimp only [L_deriv, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]; rw [(hLPhi_zero x).1, hdb0]; ring
    · dsimp only [L_deriv, L_vec, μ, gInv, Φ₁, Φ₂, φ, u]; rw [(hLPhi_zero x).2, hdb0]; ring
  · have hq_eq : ∀ x, potentialSpeed φ (x, 0) ^ 2 =
        4 * (wL η M x ^ 2 + 1) / (wL η M x ^ 2 + 4) := fun x ↦ by
      rw [potentialSpeed_sq, hx_zero x, hy_zero x, add_comm, pmU1_sq_add_pmU2_sq]
    have hq_lb : monatomicBernoulliEOS.qCr ^ 2 < qMinSq := by
      rw [monatomicBernoulliEOS_qCr, one_pow]; dsimp only [qMinSq]; rw [one_lt_div (by positivity)]
      nlinarith [show (1 / 2 : ℝ) ≤ 1 - η by linarith]
    refine ⟨hq_lb, fun x ↦ ?_, ⟨-M, ?_⟩⟩
    · rw [hq_eq x]; apply qSq_monotone (by linarith)
      rw [wL_def]; nlinarith [(bumpM_mem_Icc hM_one x).2]
    · rw [hq_eq (-M), wL_def, bumpM_at_neg_M hM_one, mul_one]

/-- Concrete parameter-free standing-hypothesis non-vacuity witness for `Theorem \ref{thm:main}`
at `ε = 1 / 10`, `δ = 1`, `A = 10` on `monatomicBernoulliEOS`. -/
theorem thm_main_repaired_hypotheses_nonvacuous :
    let ε : ℝ := 1 / 10; let δ : ℝ := 1; let A : ℝ := 10
    ∃ (T₀ δy U_c qMinSq δ₁ δ₂ : ℝ) (φ u : ℝ × ℝ → ℝ),
      0 < T₀ ∧ 0 < δy ∧
      let Φ₁ := partialY φ; let Φ₂ := partialX φ
      let gInv := fun p ↦
        acousticInvMetric (monatomicBernoulliEOS.soundSpeed (potentialSpeed φ p)) (Φ₁ p) (Φ₂ p)
      let μ := fun p ↦ invFoliationDensity (gInv p) (partialY u p) (partialX u p)
      let L_vec := fun p ↦ nullL (gInv p) (μ p) (partialY u p) (partialX u p)
      let LBarCheck_vec := fun p ↦
        nullLBarCheck (μ p) (nullLBar (L_vec p) (radialXRaw (gInv p) (L_vec p)))
      let X_vec := fun p ↦ μ p • radialXRaw (gInv p) (L_vec p)
      let L_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        L_vec p 0 * partialY f p + L_vec p 1 * partialX f p
      let LBarCheck_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        LBarCheck_vec p 0 * partialY f p + LBarCheck_vec p 1 * partialX f p
      let X_deriv := fun (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) ↦
        X_vec p 0 * partialY f p + X_vec p 1 * partialX f p
      let ω₁ := fun p ↦
        omega1True (acousticMetricDeriv monatomicBernoulliEOS (Φ₁ p, Φ₂ p))
          (L_vec p) (fun i ↦ if i = 0 then X_deriv Φ₁ p else X_deriv Φ₂ p)
      ContDiffOn ℝ 3 φ (Set.univ ×ˢ Set.Ioo (-δy) (T₀ + δy)) ∧
      ContDiffOn ℝ 2 u (Set.univ ×ˢ Set.Ioo (-δy) (T₀ + δy)) ∧
      (∀ p ∈ Set.univ ×ˢ Set.Icc 0 T₀, steadyPotentialOp monatomicBernoulliEOS φ p = 0) ∧
      (∀ x : ℝ, u (x, 0) = 1 - x) ∧
      (∀ p ∈ Set.univ ×ˢ Set.Icc 0 T₀,
        eikonalResidual (gInv p) (partialY u p) (partialX u p) = 0 ∧
        0 < partialY u p ∧ 0 < μ p ∧
        monatomicBernoulliEOS.qCr < potentialSpeed φ p ∧
        1 < machNumber monatomicBernoulliEOS φ p) ∧
      (∀ x : ℝ, |Φ₁ (x, 0)| ≤ ε ∧ |L_deriv Φ₁ (x, 0)| ≤ ε ∧ |L_deriv Φ₂ (x, 0)| ≤ ε) ∧
      (∀ x : ℝ, |LBarCheck_deriv Φ₁ (x, 0)| ≤ δ ∧ |LBarCheck_deriv Φ₂ (x, 0)| ≤ δ) ∧
      ((∀ x : ℝ, |Φ₂ (x, 0)| ≤ pmK) ∧ (∃ x : ℝ, |Φ₂ (x, 0)| = pmK) ∧
        (∀ x : ℝ, pmK - ε ≤ |Φ₂ (x, 0)|)) ∧
      (∀ x : ℝ, u (x, 0) ≤ U_c →
        Φ₁ (x, 0) = 0 ∧ Φ₂ (x, 0) - pmK = 0 ∧
        L_deriv Φ₁ (x, 0) = 0 ∧ L_deriv Φ₂ (x, 0) = 0) ∧
      (monatomicBernoulliEOS.qCr ^ 2 < qMinSq ∧
        (∀ x : ℝ, qMinSq ≤ potentialSpeed φ (x, 0) ^ 2) ∧
        (∃ x : ℝ, potentialSpeed φ (x, 0) ^ 2 = qMinSq)) ∧
      0 < δ₁ ∧ 0 < δ₂ ∧
      δ₁ = sSup (Set.range fun x ↦ negPart (ω₁ (x, 0))) ∧
      δ₂ = sSup (Set.range fun x ↦ negPart (Φ₂ (x, 0) * L_deriv Φ₂ (x, 0))) ∧
      (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < 1 / δ₁ ∧
      (qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂) < T₀ ∧
      A * ((qMinSq - monatomicBernoulliEOS.qCr ^ 2) / (2 * δ₂)) < T₀ ∧
      2 / δ₁ < T₀ ∧
      A * (2 / δ₁) < T₀ :=
  refutation_thm_main_lifespan_and_sonic_line (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2312_17408
