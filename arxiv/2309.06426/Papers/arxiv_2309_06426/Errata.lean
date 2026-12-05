module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Coti Zelati, Augusto Del Zotto,
   "Suppression of lift-up effect in the 3D Boussinesq equations around a stably stratified
   Couette flow", arXiv:2309.06426v1, https://arxiv.org/abs/2309.06426v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06426.NonzeroMain
public import Papers.arxiv_2309_06426.StreakBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes: Counterexamples and Sharp Repaired Statements

Formal counterexamples on genuine paper carriers and sharp repaired theorems corresponding to the
items recorded in `README.md#formalization-notes` for `CZDZ-Linear3DBoussinesq.tex`
(`arXiv:2309.06426`):

1. **Cross-term sign in the augmented energy functional (`def:pointwise-functional-Couette`,
   eq. (2.16), line 263)**: `paperPointwiseEnergy` with a `+` sign doubles the shear-stretching
   term $\frac{1}{4}\frac{p'}{p}(|\Gamma|^2 - |G|^2)$ and violates the energy inequality
   eq. (2.23) (line 302), whereas subtracting the cross-term (`pointwiseEnergy`) cancels it
   identically.
2. **Total variation of $p'/(|k,l|p^{1/2})$ (`eq:energyboundP`, eqs. (1.7), (2.24), (2.26),
   lines 126, 307, 315)**: $r(s) = p'(s)/(|k,l|p(s)^{1/2}) \in (-2, 2)$ has total variation $4$
   rather than $2$, yielding $\exp(2/(2\beta - 1))$ (`repairedBetaConst`) rather than
   $\exp(1/(2\beta - 1))$ (`paperBetaConst`).
3. **Omission of the $z$-mean-free hypothesis ($l \neq 0$) in Theorem 2 (`thm:noliftup`,
   eq. (1.11), line 158)**: at $l = 0$, $u^1_{0,0}$ solves the 1D heat equation
   $\partial_t u^1_{0,0} = -\nu \eta^2 u^1_{0,0}$ (`zeroModeHeatSolution`), whose uniform-in-$\eta$
   amplitude does not decay exponentially as $e^{-\min\{\nu,\kappa\} t}$.
4. **$(\nu, \kappa)$-dependence in the Theorem 2 prefactor (`thm:noliftup`, eqs. (1.11)–(1.12),
   lines 158–164)**: in `eq:stimecoshsinh2` (line 573), $\mathfrak{m}_{11}(t)$ carries the
   factor $\frac{\nu - \kappa}{\mathfrak{b}^2}|\eta, l|^2$, so `streakNoLiftUpConst β ν κ`
   scales as $\frac{4|\nu - \kappa|}{\beta^2} + \frac{2}{\beta}$ rather than being a
   $(\nu, \kappa)$-independent $O(1/\beta)$ prefactor.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

namespace Papers.arxiv_2309_06426

private lemma hasDerivAt_ofReal_comp_e {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ ↦ (f s : ℂ)) (f' : ℂ) t :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_conj_comp_e {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (z s)) (starRingEnd ℂ z') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hz

private lemma hasDerivAt_re_comp_e {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s : ℝ ↦ (z s).re) z'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hz

/-! ### Erratum 1: Cross-term sign in eq. (2.16) (`def:pointwise-functional-Couette`) -/

/-- The unamended augmented energy functional written in eq. (2.16) (line 263) with a `+` sign on
the cross-term $\frac{1}{2\beta}\frac{p'}{|k,l|p^{1/2}}\mathrm{Re}(G\overline{\Gamma})$. -/
noncomputable def paperPointwiseEnergy (β : ℝ) (k : ℤ) (η : ℝ) (l : ℤ)
    (G Γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖G t‖ ^ 2 + ‖Γ t‖ ^ 2 +
      (1 / (2 * β)) * symbolAngleRatio t k η l * (G t * starRingEnd ℂ (Γ t)).re)

/-- **Counterexample to eq. (2.16) / eq. (2.23)**: at $\beta = 1 > 1/2$,
$\nu = \kappa = 1/100 > 0$ ($\max\{\nu,\kappa\}/\min\{\nu,\kappa\} = 1 < 4\beta - 1 = 3$), and
mode $(k, \eta, l) = (1, -2, 0)$, the explicit linear curve
$G(t) = t/\sqrt{5}$, $\Gamma(t) = 1 + \frac{3}{20} t$ satisfies the symmetrized system
eqs. (2.14)–(2.15) at $t = 0$ with $(G(0), \Gamma(0)) = (0, 1)$, yet
$\frac{\mathrm{d}}{\mathrm{d}t}\mathsf{E}_{\mathrm{paper}}(0) = \frac{7}{20} > 0$, strictly
violating eq. (2.23) ($\frac{\mathrm{d}}{\mathrm{d}t}\mathsf{E}(0) \le
\frac{1}{2(2\beta-1)}\dot{r}(0)\mathsf{E}(0) - \frac{4\beta}{2\beta+1}\lambda_{\nu,\kappa}
p(0)\mathsf{E}(0)$), whereas the subtracted-cross-term functional `pointwiseEnergy` satisfies
$\frac{\mathrm{d}}{\mathrm{d}t}\mathsf{E}(0) = -\frac{1}{20} < 0$. -/
theorem erratum_eq213_sign_counterexample :
    let β : ℝ := 1
    let ν : ℝ := 1 / 100
    let κ : ℝ := 1 / 100
    let k : ℤ := 1
    let η : ℝ := -2
    let l : ℤ := 0
    let G : ℝ → ℂ := fun t ↦ ((t / Real.sqrt 5 : ℝ) : ℂ)
    let Γ : ℝ → ℂ := fun t ↦ ((1 + (3 / 20 : ℝ) * t : ℝ) : ℂ)
    1 / 2 < β ∧ 0 < ν ∧ 0 < κ ∧ max ν κ / min ν κ < 4 * β - 1 ∧ k ≠ 0 ∧
    HasDerivAt G
      (-(1 / 4 : ℂ) * ((movingSymbolDeriv 0 k η l / movingSymbol 0 k η l : ℝ) : ℂ) * G 0 +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ 0 -
        (ν : ℂ) * (movingSymbol 0 k η l : ℂ) * G 0) 0 ∧
    HasDerivAt Γ
      ((1 / 4 : ℂ) * ((movingSymbolDeriv 0 k η l / movingSymbol 0 k η l : ℝ) : ℂ) * Γ 0 -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G 0 -
        (κ : ℂ) * (movingSymbol 0 k η l : ℂ) * Γ 0) 0 ∧
    HasDerivAt (paperPointwiseEnergy β k η l G Γ) (7 / 20 : ℝ) 0 ∧
    (1 / (2 * (2 * β - 1))) *
        (2 * (k : ℝ) ^ 2 * horizNorm k l /
          (movingSymbol 0 k η l * Real.sqrt (movingSymbol 0 k η l))) *
        paperPointwiseEnergy β k η l G Γ 0 -
      (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol 0 k η l *
        paperPointwiseEnergy β k η l G Γ 0 < (7 / 20 : ℝ) ∧
    HasDerivAt (pointwiseEnergy β k η l G Γ) (-(1 / 20 : ℝ)) 0 := by
  intro β ν κ k η l G Γ
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_ne : Real.sqrt 5 ≠ 0 := ne_of_gt hsqrt5_pos
  have hsqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hp0 : movingSymbol 0 k η l = 5 := by
    rw [movingSymbol_def]
    dsimp only [k, η, l]
    norm_num
  have hp'0 : movingSymbolDeriv 0 k η l = 4 := by
    rw [movingSymbolDeriv_def]
    dsimp only [k, η]
    norm_num
  have hkl : horizNorm k l = 1 := by
    rw [horizNorm_def, horizNormSq_def]
    dsimp only [k, l]
    norm_num
  have hr0 : symbolAngleRatio 0 k η l = 4 / Real.sqrt 5 := by
    rw [symbolAngleRatio_def, hp0, hp'0, hkl]
    ring
  have hG0 : G 0 = 0 := by simp [G]
  have hΓ0 : Γ 0 = 1 := by simp [Γ]
  have hp0_rpow : (movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 5 := by
    rw [hp0, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div]
  have hG_deriv : HasDerivAt G ((1 / Real.sqrt 5 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / Real.sqrt 5) (1 / Real.sqrt 5) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const (Real.sqrt 5)
    exact hasDerivAt_ofReal_comp_e h1
  have hΓ_deriv : HasDerivAt Γ ((3 / 20 : ℝ) : ℂ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + (3 / 20 : ℝ) * t) (3 / 20) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (3 / 20 : ℝ)).const_add 1
    exact hasDerivAt_ofReal_comp_e h1
  have hG_ode :
      HasDerivAt G
        (-(1 / 4 : ℂ) * ((movingSymbolDeriv 0 k η l / movingSymbol 0 k η l : ℝ) : ℂ) * G 0 +
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ 0 -
          (ν : ℂ) * (movingSymbol 0 k η l : ℂ) * G 0) 0 := by
    refine hG_deriv.congr_deriv ?_
    rw [hG0, hΓ0, hkl, hp0_rpow]
    dsimp only [β]
    push_cast
    ring
  have hΓ_ode :
      HasDerivAt Γ
        ((1 / 4 : ℂ) * ((movingSymbolDeriv 0 k η l / movingSymbol 0 k η l : ℝ) : ℂ) * Γ 0 -
          (β : ℂ) * (horizNorm k l : ℂ) *
            (((movingSymbol 0 k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G 0 -
          (κ : ℂ) * (movingSymbol 0 k η l : ℂ) * Γ 0) 0 := by
    refine hΓ_deriv.congr_deriv ?_
    rw [hG0, hΓ0, hp0, hp'0]
    dsimp only [κ]
    push_cast
    ring
  have hE_neg := hasDerivAt_pointwiseEnergy (by norm_num : β ≠ 0) (by decide : k ≠ 0)
    (η := η) (l := l) hG_ode hΓ_ode
  have hE_neg_val :
      HasDerivAt (pointwiseEnergy β k η l G Γ) (-(1 / 20 : ℝ)) 0 := by
    refine hE_neg.congr_deriv ?_
    rw [hG0, hΓ0, hp0, hkl, hr0]
    dsimp only [β, ν, κ, k]
    norm_num [hsqrt5_ne]
  have hcross_re : HasDerivAt (fun s : ℝ ↦ (G s * starRingEnd ℂ (Γ s)).re) (1 / Real.sqrt 5) 0 := by
    have hprod := hG_deriv.mul (hasDerivAt_conj_comp_e hΓ_deriv)
    have hre := hasDerivAt_re_comp_e hprod
    refine hre.congr_deriv ?_
    rw [hG0, hΓ0]
    simp only [zero_mul, add_zero, map_one, mul_one, Complex.ofReal_re]
  have hr_deriv := hasDerivAt_symbolAngleRatio 0 (by decide : k ≠ 0) η l
  have hG_sq : HasDerivAt (fun s : ℝ ↦ ‖G s‖ ^ 2) 0 0 := by
    have h := hasDerivAt_norm_sq_complex hG_deriv
    refine h.congr_deriv ?_
    rw [hG0]
    simp
  have hΓ_sq : HasDerivAt (fun s : ℝ ↦ ‖Γ s‖ ^ 2) (3 / 10 : ℝ) 0 := by
    have h := hasDerivAt_norm_sq_complex hΓ_deriv
    refine h.congr_deriv ?_
    rw [hΓ0]
    norm_num
  have hE_paper : HasDerivAt (paperPointwiseEnergy β k η l G Γ) (7 / 20 : ℝ) 0 := by
    have hterm3 := (hr_deriv.const_mul (1 / (2 * β))).mul hcross_re
    have htot := ((hG_sq.add hΓ_sq).add hterm3).const_mul (1 / 2 : ℝ)
    refine htot.congr_deriv ?_
    rw [hG0, hΓ0, hp0, hkl, hr0]
    dsimp only [β, k]
    norm_num
    field_simp [hsqrt5_ne]
    rw [hsqrt5_sq]
    ring
  have hE_paper_0 : paperPointwiseEnergy β k η l G Γ 0 = 1 / 2 := by
    unfold paperPointwiseEnergy
    rw [hG0, hΓ0]
    norm_num
  have hlam : enhancedRate β ν κ = 1 / 200 := by
    rw [enhancedRate_eq_min (by norm_num : (1 / 2 : ℝ) < β)
      (by norm_num : (0 : ℝ) < ν) (by norm_num : (0 : ℝ) < κ)]
    dsimp only [β, ν, κ]
    norm_num
  have hrhs_lt :
      (1 / (2 * (2 * β - 1))) *
          (2 * (k : ℝ) ^ 2 * horizNorm k l /
            (movingSymbol 0 k η l * Real.sqrt (movingSymbol 0 k η l))) *
          paperPointwiseEnergy β k η l G Γ 0 -
        (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol 0 k η l *
          paperPointwiseEnergy β k η l G Γ 0 < (7 / 20 : ℝ) := by
    rw [hE_paper_0, hp0, hkl, hlam]
    dsimp only [β, k]
    norm_num
    have h1 : (1 : ℝ) ≤ Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h2 : 2 / (5 * Real.sqrt 5) ≤ 2 / 5 := by
      have : (5 : ℝ) ≤ 5 * Real.sqrt 5 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, hG_ode, hΓ_ode, hE_paper, hrhs_lt, hE_neg_val⟩
  · dsimp only [β]; norm_num
  · dsimp only [ν]; norm_num
  · dsimp only [κ]; norm_num
  · dsimp only [β, ν, κ]; norm_num
  · decide

/-- **Sharp repaired statement for eq. (2.16) / eq. (2.23)**: with the subtracted cross-term in
`pointwiseEnergy`, the shear-stretching term cancels identically and the Grönwall differential
inequality (`deriv_pointwiseEnergy_le`) holds for every solution of eqs. (2.14)–(2.15). -/
theorem erratum_eq213_sign_repaired {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    {G Γ : ℝ → ℂ} {t : ℝ}
    (hG : HasDerivAt G
      (-(1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * G t +
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Γ t -
        (ν : ℂ) * (movingSymbol t k η l : ℂ) * G t) t)
    (hΓ : HasDerivAt Γ
      ((1 / 4 : ℂ) * ((movingSymbolDeriv t k η l / movingSymbol t k η l : ℝ) : ℂ) * Γ t -
        (β : ℂ) * (horizNorm k l : ℂ) *
          (((movingSymbol t k η l) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * G t -
        (κ : ℂ) * (movingSymbol t k η l : ℂ) * Γ t) t) :
    ∃ E' : ℝ,
      HasDerivAt (pointwiseEnergy β k η l G Γ) E' t ∧
      E' ≤
        (1 / (2 * (2 * β - 1))) *
            (2 * (k : ℝ) ^ 2 * horizNorm k l /
              (movingSymbol t k η l * Real.sqrt (movingSymbol t k η l))) *
            pointwiseEnergy β k η l G Γ t -
          (4 * β / (2 * β + 1)) * enhancedRate β ν κ * movingSymbol t k η l *
            pointwiseEnergy β k η l G Γ t := by
  have hd := deriv_pointwiseEnergy_le hβ hν hκ hratio hk η l G Γ t
  refine ⟨_, hasDerivAt_pointwiseEnergy (by linarith) hk hG hΓ, ?_⟩
  linarith

/-! ### Erratum 2: Variation integral of $p'/(|k,l|p^{1/2})$ in eq. (2.24) (`eq:energyboundP`) -/

/-- **Counterexample to eq. (2.24) (line 307)**: at $k = 1 \neq 0, l = 0, \eta = 2, t = 4 \ge 0$,
$r(4) - r(0) = \frac{8}{\sqrt{5}} > 3 > 2$, so for every $\beta > 1/2$,
$\int_0^4 \frac{1}{2(2\beta-1)}\partial_s\left(\frac{p'}{|k,l|p^{1/2}}\right)\,\mathrm{d}s >
\frac{1}{2\beta - 1}$ and `paperBetaConst β < repairedBetaConst β`. -/
theorem erratum_eq223_variation_counterexample {β : ℝ} (hβ : 1 / 2 < β) :
    (1 : ℤ) ≠ 0 ∧ (0 : ℝ) ≤ 4 ∧
    1 / (2 * β - 1) <
      1 / (2 * (2 * β - 1)) * (symbolAngleRatio 4 1 2 0 - symbolAngleRatio 0 1 2 0) ∧
    paperBetaConst β < repairedBetaConst β := by
  have h2β1 : 0 < 2 * β - 1 := by linarith
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_lt : Real.sqrt 5 < 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hr4 : symbolAngleRatio 4 1 2 0 = 4 / Real.sqrt 5 := by
    rw [symbolAngleRatio_def, movingSymbolDeriv_def, movingSymbol_def,
      horizNorm_def, horizNormSq_def]
    norm_num
  have hr0 : symbolAngleRatio 0 1 2 0 = -(4 / Real.sqrt 5) := by
    rw [symbolAngleRatio_def, movingSymbolDeriv_def, movingSymbol_def,
      horizNorm_def, horizNormSq_def]
    norm_num
    ring
  have hdiff : 3 < symbolAngleRatio 4 1 2 0 - symbolAngleRatio 0 1 2 0 := by
    rw [hr4, hr0, sub_neg_eq_add]
    have : 4 / Real.sqrt 5 + 4 / Real.sqrt 5 = 16 / (2 * Real.sqrt 5) := by ring
    rw [this, lt_div_iff₀ (by positivity)]
    linarith
  have hbound :
      1 / (2 * β - 1) <
        1 / (2 * (2 * β - 1)) * (symbolAngleRatio 4 1 2 0 - symbolAngleRatio 0 1 2 0) := by
    have h1 : 1 / (2 * β - 1) = 1 / (2 * (2 * β - 1)) * 2 := by
      field_simp [ne_of_gt h2β1]
    rw [h1]
    have hpos : 0 < 1 / (2 * (2 * β - 1)) := by positivity
    nlinarith
  have hcβ : paperBetaConst β < repairedBetaConst β := by
    rw [paperBetaConst_def, repairedBetaConst_def]
    apply Real.sqrt_lt_sqrt (by positivity)
    have hfrac : 0 < (2 * β + 1) / (2 * β - 1) := by positivity
    have hexp : Real.exp (1 / (2 * β - 1)) < Real.exp (2 / (2 * β - 1)) := by
      apply Real.exp_lt_exp.mpr
      rw [div_lt_div_iff₀ h2β1 h2β1]
      linarith
    nlinarith
  exact ⟨by decide, by norm_num, hbound, hcβ⟩

/-- **Sharp repaired statement for eq. (2.24) (`eq:energyboundP`) and Proposition 2.1**: because
$r(s) = p'(s)/(|k,l|p(s)^{1/2}) \in [-2, 2]$ has variation at most $4$, the prefactor in
eq. (2.24) is $\exp(2/(2\beta - 1))$ and Proposition 2.1 (`eq:energenhanced`, eq. (2.19)) holds
with `repairedBetaConst`. -/
theorem erratum_eq223_variation_repaired {β ν κ : ℝ} (hβ : 1 / 2 < β) (hν : 0 < ν) (hκ : 0 < κ)
    (hratio : max ν κ / min ν κ < 4 * β - 1) {k : ℤ} (hk : k ≠ 0) (η : ℝ) (l : ℤ)
    {U1 U2 U3 Q Θ : ℝ → ℂ}
    (hsol : IsNonzeroFourierSol β ν κ k η l U1 U2 U3 Q Θ)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / (2 * (2 * β - 1)) * (symbolAngleRatio t k η l - symbolAngleRatio 0 k η l) ≤
      2 / (2 * β - 1) ∧
    ‖symG k η l Q t‖ ^ 2 + ‖symGamma k η l Θ t‖ ^ 2 ≤
      repairedBetaConst β ^ 2 *
        Real.exp (-(1 / 12 : ℝ) * enhancedRate β ν κ * (k : ℝ) ^ 2 * t ^ 3) *
        (‖symG k η l Q 0‖ ^ 2 + ‖symGamma k η l Θ 0‖ ^ 2) := by
  have h2β1 : 0 < 2 * β - 1 := by linarith
  have hr_var :
      1 / (2 * (2 * β - 1)) * (symbolAngleRatio t k η l - symbolAngleRatio 0 k η l) ≤
        2 / (2 * β - 1) := by
    have ht_b := (abs_le.mp (abs_symbolAngleRatio_le_two t hk η l)).2
    have h0_b := (abs_le.mp (abs_symbolAngleRatio_le_two 0 hk η l)).1
    have hpos : 0 < 1 / (2 * (2 * β - 1)) := by positivity
    calc
      1 / (2 * (2 * β - 1)) * (symbolAngleRatio t k η l - symbolAngleRatio 0 k η l)
        ≤ 1 / (2 * (2 * β - 1)) * 4 := by nlinarith
      _ = 2 / (2 * β - 1) := by field_simp [ne_of_gt h2β1]; ring
  exact ⟨hr_var, prop_enhancedQT hβ hν hκ hratio hk hsol ht⟩

/-! ### Erratum 3: Omission of $l \neq 0$ ($z$-mean-free) in Theorem 2 (`thm:noliftup`, eq. (1.11))
-/

/-- **Counterexample to Theorem 2 (`thm:noliftup`, eq. (1.11)) without $l \neq 0$**: for any
$\beta, \nu, \kappa > 0$ and any constant $C > 0$, the $l = 0$ streak solution
`zeroModeHeatSolution ν κ η 1 0 0` solves `IsZeroFourierSol β ν κ η 0` for every
$\eta \in \mathbb{R}$ with $u^2_{0,0} = u^3_{0,0} = \theta_{0,0} = 0$, yet at $\eta = 0$ we have
$\|u^1_{0,0}(t, 0)\| = 1$ for all $t \ge 0$, exceeding
$C e^{-\min\{\nu,\kappa\} t} \langle (0, 0) \rangle^4 \|u^1_{0,0}(0, 0)\|$
for $t = \max(0, \log(C + 1) / \min\{\nu,\kappa\}) + 1$. -/
theorem erratum_thm2_l_zero_counterexample {β ν κ : ℝ} (_hβ : 0 < β) (hν : 0 < ν) (hκ : 0 < κ)
    {C : ℝ} (hC : 0 < C) :
    let u1 : ℝ → ℝ → ℂ := fun t η ↦ (zeroModeHeatSolution ν κ η 1 0 0 t).1
    let u2 : ℝ → ℝ → ℂ := fun t η ↦ (zeroModeHeatSolution ν κ η 1 0 0 t).2.1
    let u3 : ℝ → ℝ → ℂ := fun t η ↦ (zeroModeHeatSolution ν κ η 1 0 0 t).2.2.1
    let θ : ℝ → ℝ → ℂ := fun t η ↦ (zeroModeHeatSolution ν κ η 1 0 0 t).2.2.2
    let t : ℝ := max 0 (Real.log (C + 1) / min ν κ) + 1
    0 ≤ t ∧
    (∀ η : ℝ, IsZeroFourierSol β ν κ η 0
      (fun s ↦ u1 s η) (fun s ↦ u2 s η) (fun s ↦ u3 s η) (fun s ↦ θ s η)) ∧
    C * Real.exp (-min ν κ * t) * (yzBracket 0 0 ^ 4 * ‖u1 0 0‖) < ‖u1 t 0‖ := by
  intro u1 u2 u3 θ t
  have hmin : 0 < min ν κ := lt_min hν hκ
  have ht_pos : 0 < t := by
    dsimp only [t]
    linarith [le_max_left (0 : ℝ) (Real.log (C + 1) / min ν κ)]
  have hsol : ∀ η : ℝ, IsZeroFourierSol β ν κ η 0
      (fun s ↦ u1 s η) (fun s ↦ u2 s η) (fun s ↦ u3 s η) (fun s ↦ θ s η) :=
    fun η ↦ isZeroFourierSol_zeroModeHeatSolution β ν κ η 1 0 0
  have hu1_t0 : ‖u1 t 0‖ = 1 := by
    dsimp only [u1]
    rw [zeroModeHeatSolution_def]
    simp
  have hu1_00 : ‖u1 0 0‖ = 1 := by
    dsimp only [u1]
    rw [zeroModeHeatSolution_def]
    simp
  have hbr0 : yzBracket 0 0 = 1 := by
    rw [yzBracket_def, yzNormSq_def]
    norm_num
  have ht_gt_log : Real.log (C + 1) < min ν κ * t := by
    have h1 : Real.log (C + 1) / min ν κ < t := by
      dsimp only [t]
      linarith [le_max_right (0 : ℝ) (Real.log (C + 1) / min ν κ)]
    have h2 := (div_lt_iff₀ hmin).mp h1
    linarith
  have hexp_gt : C + 1 < Real.exp (min ν κ * t) := by
    calc
      C + 1 = Real.exp (Real.log (C + 1)) := (Real.exp_log (by linarith)).symm
      _ < Real.exp (min ν κ * t) := Real.exp_lt_exp.mpr ht_gt_log
  have hexp_neg_lt : C * Real.exp (-min ν κ * t) < 1 := by
    have hmul : Real.exp (-min ν κ * t) * (C + 1) <
        Real.exp (-min ν κ * t) * Real.exp (min ν κ * t) := by gcongr
    rw [← Real.exp_add] at hmul
    have h0 : -min ν κ * t + min ν κ * t = 0 := by ring
    rw [h0, Real.exp_zero] at hmul
    have hexp_pos : 0 < Real.exp (-min ν κ * t) := Real.exp_pos _
    linarith
  refine ⟨ht_pos.le, hsol, ?_⟩
  rw [hu1_t0, hu1_00, hbr0]
  linarith

/-- **Sharp repaired statement for Theorem 2 (`thm:noliftup`, eq. (1.11))**: restricting to
$z$-mean-free streak modes ($l \neq 0$) eliminates the decoupled 1D heat mode at $l = 0$ and
yields exponential decay at rate $\min\{\nu, \kappa\}$ with explicit prefactor
`streakNoLiftUpConst β ν κ` scaling as $\frac{4|\nu - \kappa|}{\beta^2} + \frac{2}{\beta}$
(replacing the paper's $(\nu, \kappa)$-independent $O(1/\beta)$ claim in eqs. (1.11)–(1.12)). -/
theorem erratum_thm2_l_zero_repaired {β ν κ : ℝ} (hβ : 0 < β) (hν : 0 < ν) (hκ : 0 < κ)
    {u1 u2 u3 θ : ℝ → ℤ → ℝ → ℂ}
    (hsol : ∀ (η : ℝ) {l : ℤ}, l ≠ 0 →
      IsZeroFourierSol β ν κ η l
        (fun t ↦ u1 t l η) (fun t ↦ u2 t l η) (fun t ↦ u3 t l η) (fun t ↦ θ t l η))
    (hint_u1 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u1 0 l η‖ ^ 2))
    (hint_u2 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u2 0 l η‖ ^ 2))
    (hint_u3 : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖u3 0 l η‖ ^ 2))
    (hint_θ : ∀ l : ℤ, l ≠ 0 → Integrable (fun η ↦ yzBracket η l ^ 8 * ‖θ 0 l η‖ ^ 2))
    (hint_t_u1 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u1 t l η‖ ^ 2))
    (hint_t_u2 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u2 t l η‖ ^ 2))
    (hint_t_u3 : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖u3 t l η‖ ^ 2))
    (hint_t_θ : ∀ (t : ℝ) (l : ℤ), 0 ≤ t → l ≠ 0 → Integrable (fun η ↦ ‖θ t l η‖ ^ 2))
    (hsum_u1 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u1 0 l.1 η‖ ^ 2))
    (hsum_u2 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u2 0 l.1 η‖ ^ 2))
    (hsum_u3 : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖u3 0 l.1 η‖ ^ 2))
    (hsum_θ : Summable (fun l : {l : ℤ // l ≠ 0} ↦
      ∫ η : ℝ, yzBracket η l.1 ^ 8 * ‖θ 0 l.1 η‖ ^ 2))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (streakNonzeroL2NormSq (u1 t)) + Real.sqrt (streakNonzeroL2NormSq (u2 t)) +
        Real.sqrt (streakNonzeroL2NormSq (u3 t)) + Real.sqrt (streakNonzeroL2NormSq (θ t)) ≤
      streakNoLiftUpConst β ν κ * Real.exp (-min ν κ * t) *
        (Real.sqrt (streakNonzeroSobolevNormSq 4 (u1 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (u2 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (u3 0)) +
          Real.sqrt (streakNonzeroSobolevNormSq 4 (θ 0))) :=
  thm_noliftup hβ hν hκ hsol hint_u1 hint_u2 hint_u3 hint_θ hint_t_u1 hint_t_u2 hint_t_u3 hint_t_θ
    hsum_u1 hsum_u2 hsum_u3 hsum_θ ht

end Papers.arxiv_2309_06426
