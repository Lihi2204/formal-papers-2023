module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sercan Kazımoğlu, Erhan Deniz, Hari Mohan
   Srivastava, "Sharp coefficients bounds for Starlike functions associated with Gregory
   coefficients", arXiv:2306.02431, https://arxiv.org/abs/2306.02431. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02431/README.md.
-/

public import PaperLib.Analysis.Complex.PositiveRealPart
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.HankelDeterminant
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff
public import Papers.arxiv_2306_02431.GregoryKernel

import PaperLib.Analysis.UnivalentFunctions.CaratheodoryFourCoeff
import PaperLib.Analysis.UnivalentFunctions.LogarithmicHankel
import PaperLib.Analysis.UnivalentFunctions.Subordination
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Carathéodory Bridges and Taylor, Logarithmic, and Inverse Coefficients for $\mathcal{S}_G^*$

Develops the Carathéodory–Schwarz correspondence and explicit low-order coefficient expansions
for the Gregory-starlike class $\mathcal{S}_G^*$ (`IsGregoryStarlike`):
- the Schwarz–Carathéodory bridge and unimodular rotation normalizing $p_1 \ge 0$;
- Taylor coefficients of the Schwarz map $w = (p - 1)/(p + 1)$, the composed kernel
  $\Psi \circ w$, and the logarithmic derivative $z f'(z) / f(z)$ up to order five;
- explicit formulas for $a_2, \dots, a_6$, logarithmic coefficients $\beta_1, \dots, \beta_4$,
  and inverse Taylor coefficients $A_2, A_3, A_4$ in terms of Carathéodory coefficients
  $p_1, \dots, p_5$;
- explicit counterexamples and repairs for two printed intermediate coefficient typos in
  `Gregory1.tex` ((3.3) and (3.28)).

All results are proved under standard Lean axioms.

## Source correspondence

In `Gregory1.tex`:
- Section 3 (`Gregory1.tex:378-399`, `\label{2.1}`, `\label{2.2}`):
  `exists_schwarz_and_caratheodory_of_isGregoryStarlike`, `schwarz_coeff_one_to_five`.
- Section 3 (`Gregory1.tex:401-426`, `\label{2.3}`, `\label{2.4}`):
  `taylorCoeffZero_gregoryKernel_comp_schwarz`, `taylorCoeffZero_logDerivNormalized_zero_to_five`.
- Section 3 (`Gregory1.tex:427-442`, `\label{aa2}`–`\label{aa6}`):
  `gregoryStarlike_taylorCoeffs`, `exists_caratheodory_taylorCoeffs_of_isGregoryStarlike`.
- Section 3.1 (`Gregory1.tex:673-687`, `\label{eq315}`–`\label{eq318}`):
  `IsNormalizedAnalytic.logCoeff_four`, `normalizedAnalytic_logCoeffs`.
- Section 3.1 (`Gregory1.tex:700-732`, `\label{ba1}`–`\label{ba4}`, `\label{eq324}`):
  `gregoryStarlike_logCoeffs`, `gregory_ba4_literal_counterexample`,
  `not_forall_gregory_ba4_literal`.
- Section 3.2 (`Gregory1.tex:778-808`, `\label{eqson}`, `\label{eq334}`–`\label{eq336}`):
  `schlicht_invCoeffs`, `gregoryStarlike_invCoeffs`.

## Algebraic corrections to intermediate expansions

- In the $z^5$ expansion of $\Psi(w(z))$ (Theorem 3.1, (3.3)), the $p_1 p_4$ term has actual
  coefficient `- 13440 p_1 p_4` rather than `+ 13440 p_1 p_4` (consistent with the downstream
  formula (3.9) for $a_6$, which uses `- 29520 p_1 p_4`). Formalized in
  `taylorCoeffZero_gregoryKernel_comp_schwarz` and contrasted with the literal sign in
  `not_forall_gregory_eq23_literal`.
- In the unfactored formula for $\beta_4$ (Theorem 3.5, (3.28)), the $p_4$ term inside the
  parentheses has actual coefficient `- 2880 p_4` rather than `- 2280 p_4` (consistent with the
  scaled expression (3.29)). Formalized in `gregoryStarlike_logCoeffs` and contrasted with the
  literal digit in `gregory_ba4_literal_counterexample` and `not_forall_gregory_ba4_literal`.
-/

public section

open Complex Metric Set Filter Topology

namespace Papers.arxiv_2306_02431

/-! ### Private Taylor-coefficient algebra helpers -/

section Helpers

private lemma taylorCoeffZero_const_mul (c : ℂ) (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (fun z ↦ c * f z) n = c * taylorCoeffZero f n := by
  simp only [taylorCoeffZero_def, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeffZero_add_const (f : ℂ → ℂ) (c : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    taylorCoeffZero (fun z ↦ f z + c) n = taylorCoeffZero f n := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  simp only [taylorCoeffZero_def, iteratedDeriv_succ']
  rw [show deriv (fun z ↦ f z + c) = deriv f from funext fun _ ↦ deriv_add_const c]

private lemma taylorCoeffZero_add_of_analyticAt {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ f z + g z) n = taylorCoeffZero f n + taylorCoeffZero g n := by
  simp only [taylorCoeffZero_def]
  change iteratedDeriv n (f + g) 0 / (n.factorial : ℂ) = _
  rw [iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

private lemma taylorCoeffZero_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℂ → ℂ)
    (hF : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (n : ℕ) :
    taylorCoeffZero (fun z ↦ ∑ i ∈ s, F i z) n = ∑ i ∈ s, taylorCoeffZero (F i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorCoeffZero_def]
  | @insert a s ha ih =>
    have hs_an : AnalyticAt ℂ (fun z ↦ ∑ i ∈ s, F i z) 0 :=
      Finset.analyticAt_fun_sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [taylorCoeffZero_add_of_analyticAt (hF a (Finset.mem_insert_self a s)) hs_an n,
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

private lemma sum_Ico_one_succ (g : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ Finset.Ico 1 (n + 1), g k = ∑ k ∈ Finset.range n, g (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ]

private lemma sum_range_2 (g : ℕ → ℂ) : ∑ k ∈ Finset.range 2, g k = g 0 + g 1 := by
  simp [Finset.sum_range_succ]

private lemma sum_range_3 (g : ℕ → ℂ) : ∑ k ∈ Finset.range 3, g k = g 0 + g 1 + g 2 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma sum_range_4 (g : ℕ → ℂ) :
    ∑ k ∈ Finset.range 4, g k = g 0 + g 1 + g 2 + g 3 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma sum_range_5 (g : ℕ → ℂ) :
    ∑ k ∈ Finset.range 5, g k = g 0 + g 1 + g 2 + g 3 + g 4 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma taylorCoeffZero_deriv (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero (deriv f) n = ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]

private lemma isSchwarzMap_cayleySchwarzMap {p : ℂ → ℂ} (hp : IsNormalizedCaratheodory p) :
    IsSchwarzMap (cayleySchwarzMap p) := by
  obtain ⟨hd, h0, hle, _⟩ := hp.cayleySchwarzMap_spec
  exact isSchwarzMap_iff.mpr ⟨hd, fun z hz ↦ by
    rw [mem_ball_zero_iff]; exact (hle z hz).trans_lt (mem_ball_zero_iff.mp hz), h0⟩

private lemma logDerivNormalized_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {u : ℂ}
    (hu : ‖u‖ = 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    logDerivNormalized (fun w ↦ u⁻¹ * f (u * w)) z = logDerivNormalized f (u * z) := by
  have hu0 : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu; norm_num at hu
  have humaps : MapsTo (fun w : ℂ ↦ u * w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hw
  let g : ℂ → ℂ := fun w ↦ u⁻¹ * f (u * w)
  have hgA : IsNormalizedAnalytic g := hf.conj_unit hu
  have hds : ∀ w : ℂ, dslope g 0 w = dslope f 0 (u * w) := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0; rw [mul_zero, dslope_same, dslope_same, hgA.deriv_zero, hf.deriv_zero]
    · rw [hgA.dslope_eq_div hw0, hf.dslope_eq_div (mul_ne_zero hu0 hw0)]
      dsimp only [g]; field_simp [hu0, hw0]
  have hfd : HasDerivAt (dslope f 0) (deriv (dslope f 0) (u * z)) (u * z) :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds (humaps hz))).hasDerivAt
  have hgd : HasDerivAt (dslope g 0) (deriv (dslope f 0) (u * z) * u) z := by
    rw [show dslope g 0 = fun w ↦ dslope f 0 (u * w) from funext hds]
    exact hfd.comp z (by simpa using (hasDerivAt_id' z).const_mul u)
  rw [logDerivNormalized_def, logDerivNormalized_def, hgd.deriv, hds z]; ring

end Helpers

/-! ### 1. Carathéodory–Schwarz bridge for $\mathcal{S}_G^*$ -/

section CaratheodorySchwarzBridge

/-- Carathéodory–Schwarz representation for `IsGregoryStarlike f`: produces a Schwarz map `ω`
and normalized Carathéodory map `p` satisfying `p z = (1 + ω z) / (1 - ω z)`,
`ω z = cayleySchwarzMap p z`, and `logDerivNormalized f z = gregoryKernel (ω z)` on `ball 0 1`.
-/
theorem exists_schwarz_and_caratheodory_of_isGregoryStarlike {f : ℂ → ℂ}
    (hf : IsGregoryStarlike f) :
    ∃ ω p : ℂ → ℂ, IsSchwarzMap ω ∧ IsNormalizedCaratheodory p ∧
      (∀ z ∈ ball (0 : ℂ) 1, p z = (1 + ω z) / (1 - ω z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ω z = cayleySchwarzMap p z) ∧
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (ω z)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → z * deriv f z / f z = gregoryKernel (ω z)) := by
  obtain ⟨ω, hω, hsub⟩ := isSubordinate_iff.mp hf.isSubordinate
  let p : ℂ → ℂ := fun z ↦ (1 + ω z) / (1 - ω z)
  have hp : IsNormalizedCaratheodory p :=
    isNormalizedCaratheodory_iff_exists_schwarz.mpr
      ⟨ω, hω.differentiableOn, hω.map_zero, fun _ hz ↦ hω.norm_le_norm hz, fun _ _ ↦ rfl⟩
  refine ⟨ω, p, hω, hp, fun _ _ ↦ rfl, fun z hz ↦ ?_, fun _ hz ↦ hsub hz, fun z hz hz0 ↦ ?_⟩
  · have hsub0 : (1 : ℂ) - ω z ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp (hω.mapsTo hz))).ne_zero
    have hadd0 : p z + 1 ≠ 0 := by
      rw [show p z + 1 = 2 / (1 - ω z) by dsimp only [p]; field_simp [hsub0]; ring]
      exact div_ne_zero two_ne_zero hsub0
    rw [cayleySchwarzMap_apply]; dsimp only [p]; field_simp [hsub0, hadd0]; ring
  · rw [← hf.isSchlicht.logDerivNormalized_eq_mul_deriv_div hz hz0]; exact hsub hz

/-- Rotational Carathéodory–Schwarz bridge for `IsGregoryStarlike f`: produces a unimodular
rotation `u` (`‖u‖ = 1`) and normalized Carathéodory map `p` for `z ↦ u⁻¹ * f (u * z)` with real
nonnegative first Taylor coefficient `taylorCoeffZero p 1 ∈ [0, 2]`. -/
theorem isGregoryStarlike_conj_unit_caratheodory_nonneg {f : ℂ → ℂ} (hf : IsGregoryStarlike f) :
    ∃ (u : ℂ) (p : ℂ → ℂ), ‖u‖ = 1 ∧ IsGregoryStarlike (fun z ↦ u⁻¹ * f (u * z)) ∧
      IsNormalizedCaratheodory p ∧ (∃ r : ℝ, 0 ≤ r ∧ r ≤ 2 ∧ taylorCoeffZero p 1 = (r : ℂ)) ∧
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized (fun w ↦ u⁻¹ * f (u * w)) z =
        gregoryKernel (cayleySchwarzMap p z)) := by
  obtain ⟨_, p₀, _, hp₀, _, hωeq, hlog, _⟩ :=
    exists_schwarz_and_caratheodory_of_isGregoryStarlike hf
  let c₁ : ℂ := taylorCoeffZero p₀ 1
  have hc₁_le : ‖c₁‖ ≤ 2 := by
    simpa [c₁, taylorCoeffZero_def] using
      hp₀.norm_iteratedDeriv_zero_div_factorial_le (by decide : 1 ≤ 1)
  let u : ℂ := if c₁ = 0 then 1 else starRingEnd ℂ c₁ / (‖c₁‖ : ℂ)
  have hu : ‖u‖ = 1 := by by_cases h0 : c₁ = 0 <;> simp [u, h0]
  have humaps : MapsTo (fun z : ℂ ↦ u * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hz
  let p : ℂ → ℂ := fun z ↦ p₀ (u * z)
  have hp₀_disc := isNormalizedCaratheodory_iff.mp hp₀
  have hp_car : IsNormalizedCaratheodory p := isNormalizedCaratheodory_iff.mpr
    ⟨hp₀_disc.1.comp_mapsTo ((differentiableOn_const u).mul differentiableOn_id) humaps,
      by simp [p, hp₀_disc.2]⟩
  have hp_an : AnalyticAt ℂ p₀ 0 := (isCaratheodoryOnDisc_iff.mp hp₀_disc.1).1.analyticAt
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp_deriv : taylorCoeffZero p 1 = (‖c₁‖ : ℂ) := by
    have hp0d : HasDerivAt p₀ (deriv p₀ 0) (u * 0) := by
      simpa only [mul_zero] using hp_an.differentiableAt.hasDerivAt
    have hcomp : HasDerivAt p (deriv p₀ 0 * u) 0 :=
      hp0d.comp (0 : ℂ) (by simpa using (hasDerivAt_id' (0 : ℂ)).const_mul u)
    rw [taylorCoeffZero_one, hcomp.deriv, ← taylorCoeffZero_one p₀]
    change c₁ * u = (‖c₁‖ : ℂ)
    by_cases h0 : c₁ = 0
    · simp [h0, u]
    · have hcoe : ((‖c₁‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      simp only [u, h0, ↓reduceIte, mul_div_assoc']
      rw [mul_comm c₁ _, conj_mul', sq, mul_div_cancel_right₀ _ hcoe]
  refine ⟨u, p, hu, hf.conj_unit hu, hp_car, ⟨‖c₁‖, norm_nonneg _, hc₁_le, hp_deriv⟩,
    fun z hz ↦ ?_⟩
  rw [logDerivNormalized_conj_unit hf.isNormalizedAnalytic hu hz, hlog _ (humaps hz),
    hωeq _ (humaps hz), cayleySchwarzMap_apply, cayleySchwarzMap_apply]

/-- First- through fifth-order Taylor coefficients of a Schwarz map `ω` at `0` in terms of
its normalized Carathéodory transform `p`. -/
theorem schwarz_coeff_one_to_five {ω p : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hp : IsNormalizedCaratheodory p) (hωeq : ∀ z ∈ ball (0 : ℂ) 1, ω z = cayleySchwarzMap p z) :
    taylorCoeffZero ω 0 = 0 ∧ taylorCoeffZero ω 1 = taylorCoeffZero p 1 / 2 ∧
      taylorCoeffZero ω 2 = (taylorCoeffZero p 2 - taylorCoeffZero p 1 ^ 2 / 2) / 2 ∧
      taylorCoeffZero ω 3 = (taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 2 +
        taylorCoeffZero p 1 ^ 3 / 4) / 2 ∧
      taylorCoeffZero ω 4 = (taylorCoeffZero p 4 - taylorCoeffZero p 1 * taylorCoeffZero p 3 +
        (3 / 4 : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        taylorCoeffZero p 2 ^ 2 / 2 - taylorCoeffZero p 1 ^ 4 / 8) / 2 ∧
      taylorCoeffZero ω 5 = (taylorCoeffZero p 5 -
        (1 / 2 : ℂ) * taylorCoeffZero p 1 ^ 3 * taylorCoeffZero p 2 +
        (3 / 4 : ℂ) * taylorCoeffZero p 1 * taylorCoeffZero p 2 ^ 2 +
        (3 / 4 : ℂ) * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 3 -
        taylorCoeffZero p 2 * taylorCoeffZero p 3 - taylorCoeffZero p 1 * taylorCoeffZero p 4 +
        (1 / 16 : ℂ) * taylorCoeffZero p 1 ^ 5) / 2 := by
  let D : ℂ → ℂ := fun z ↦ (p z + 1) / 2
  let N : ℂ → ℂ := fun z ↦ (p z - 1) / 2
  let c : ℕ → ℂ := taylorCoeffZero p
  have hp_disc := isNormalizedCaratheodory_iff.mp hp
  have hp_an : AnalyticAt ℂ p 0 :=
    (isCaratheodoryOnDisc_iff.mp hp_disc.1).1.analyticAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD_an : AnalyticAt ℂ D 0 := (hp_an.fun_add (analyticAt_const (v := (1 : ℂ)))).div_const
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hD0 : D 0 = 1 := by simp [D, hp_disc.2]
  have heq : (fun z ↦ D z * ω z) =ᶠ[𝓝 (0 : ℂ)] N := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with z hz
    have hre : 0 < (p z + 1).re := by
      simpa only [add_re, one_re] using add_pos (hp.re_pos hz) one_pos
    have hp1 : p z + 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hre; exact lt_irrefl 0 hre
    rw [hωeq z hz, cayleySchwarzMap_apply]; dsimp only [D, N]; field_simp [hp1]
  have hD_c : ∀ k : ℕ, taylorCoeffZero D (k + 1) = c (k + 1) / 2 := fun k ↦ by
    have hDfun : D = fun z ↦ (1 / 2 : ℂ) * (p z + 1) := funext fun z ↦ by dsimp [D]; ring
    rw [hDfun, taylorCoeffZero_const_mul, taylorCoeffZero_add_const p 1 (by omega)]
    dsimp [c]; ring
  have hN_c : ∀ {k : ℕ}, 1 ≤ k → taylorCoeffZero N k = c k / 2 := fun hk ↦ by
    have hNfun : N = fun z ↦ (1 / 2 : ℂ) * (p z + (-1)) := funext fun z ↦ by dsimp [N]; ring
    rw [hNfun, taylorCoeffZero_const_mul, taylorCoeffZero_add_const p (-1) hk]
    dsimp [c]; ring
  have hrec := fun (n : ℕ) (hn : 1 ≤ n) ↦ by
    have h := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hD_an hω_an hD0 heq n
    rw [sum_Ico_one_succ, hN_c hn] at h; simpa only [hD_c] using h
  have hw0 : taylorCoeffZero ω 0 = 0 := by rw [taylorCoeffZero_zero, hω.map_zero]
  have hw1 : taylorCoeffZero ω 1 = c 1 / 2 := by
    rw [hrec 1 (by decide), Finset.sum_range_one, Nat.sub_self, hw0, mul_zero, sub_zero]
  have hw2 : taylorCoeffZero ω 2 = (c 2 - c 1 ^ 2 / 2) / 2 := by
    rw [hrec 2 (by decide), sum_range_2]; simp only [Nat.reduceAdd, Nat.reduceSub, hw0, hw1]; ring
  have hw3 : taylorCoeffZero ω 3 = (c 3 - c 1 * c 2 + c 1 ^ 3 / 4) / 2 := by
    rw [hrec 3 (by decide), sum_range_3]
    simp only [Nat.reduceAdd, Nat.reduceSub, hw0, hw1, hw2]; ring
  have hw4 : taylorCoeffZero ω 4 =
      (c 4 - c 1 * c 3 + (3 / 4 : ℂ) * c 1 ^ 2 * c 2 - c 2 ^ 2 / 2 - c 1 ^ 4 / 8) / 2 := by
    rw [hrec 4 (by decide), sum_range_4]
    simp only [Nat.reduceAdd, Nat.reduceSub, hw0, hw1, hw2, hw3]; ring
  have hw5 : taylorCoeffZero ω 5 = (c 5 - (1 / 2 : ℂ) * c 1 ^ 3 * c 2 +
      (3 / 4 : ℂ) * c 1 * c 2 ^ 2 + (3 / 4 : ℂ) * c 1 ^ 2 * c 3 - c 2 * c 3 -
      c 1 * c 4 + (1 / 16 : ℂ) * c 1 ^ 5) / 2 := by
    rw [hrec 5 (by decide), sum_range_5]
    simp only [Nat.reduceAdd, Nat.reduceSub, hw0, hw1, hw2, hw3, hw4]; ring
  exact ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩

end CaratheodorySchwarzBridge

/-! ### 2. Subordination expansion of $\Psi \circ w$ and logarithmic derivative $z f' / f$ -/

section SubordinationExpansion

private lemma taylorCoeffZero_pow_mul_eq_zero {m n : ℕ} (hnm : n < m) {G : ℂ → ℂ}
    (hG : AnalyticAt ℂ G 0) :
    taylorCoeffZero (fun z ↦ z ^ m * G z) n = 0 := by
  have hprod : AnalyticAt ℂ (fun z ↦ z ^ m * G z) 0 := (analyticAt_id.pow m).mul hG
  have hord : (m : ℕ∞) ≤ analyticOrderAt (fun z ↦ z ^ m * G z) 0 :=
    (natCast_le_analyticOrderAt hprod).mpr ⟨G, hG, Eventually.of_forall fun z ↦ by simp⟩
  rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hprod] at hord
  simp [taylorCoeffZero_def, hord n hnm]

private lemma analyticAt_dslope_of_isSchwarzMap {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    AnalyticAt ℂ (dslope ω 0) 0 :=
  ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
    hω.differentiableOn).analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))

private lemma schwarz_pow_mul_eq_zero {ω G : ℂ → ℂ} (hω : IsSchwarzMap ω) {m n : ℕ}
    (hnm : n < m) (hG : AnalyticAt ℂ G 0) :
    taylorCoeffZero (fun z ↦ ω z ^ m * G z) n = 0 := by
  have heq : (fun z ↦ ω z ^ m * G z) = fun z ↦ z ^ m * ((dslope ω 0 z) ^ m * G z) :=
    funext fun z ↦ by
      have h1 := sub_smul_dslope ω 0 z
      rw [sub_zero, smul_eq_mul, hω.map_zero, sub_zero] at h1; rw [← h1, mul_pow, mul_assoc]
  rw [heq]
  exact taylorCoeffZero_pow_mul_eq_zero hnm
    (((analyticAt_dslope_of_isSchwarzMap hω).fun_pow m).fun_mul hG)

private lemma taylorCoeffZero_schwarz_pow_lt {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {k n : ℕ}
    (hnk : n < k) : taylorCoeffZero (fun z ↦ ω z ^ k) n = 0 := by
  simpa only [mul_one] using schwarz_pow_mul_eq_zero hω hnk (analyticAt_const (v := (1 : ℂ)))

private lemma taylorCoeffZero_schwarz_pow_mul {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) (k n : ℕ) :
    taylorCoeffZero (fun z ↦ ω z ^ (k + 1)) n =
      ∑ j ∈ Finset.range (n + 1),
        taylorCoeffZero ω j * taylorCoeffZero (fun z ↦ ω z ^ k) (n - j) := by
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [show (fun z ↦ ω z ^ (k + 1)) = fun z ↦ ω z * ω z ^ k from funext fun _ ↦ pow_succ' _ _]
  exact taylorCoeffZero_mul_of_analyticAt hω_an (hω_an.pow k) n

private lemma taylorCoeffZero_schwarz_pow_two_to_five {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    (taylorCoeffZero (fun z ↦ ω z ^ 2) 2 = taylorCoeffZero ω 1 ^ 2 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 2) 3 = 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 2) 4 =
        taylorCoeffZero ω 2 ^ 2 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 2) 5 =
        2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 4 +
          2 * taylorCoeffZero ω 2 * taylorCoeffZero ω 3) ∧
    (taylorCoeffZero (fun z ↦ ω z ^ 3) 3 = taylorCoeffZero ω 1 ^ 3 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 3) 4 = 3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 3) 5 = 3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 3 +
        3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 ^ 2) ∧
    (taylorCoeffZero (fun z ↦ ω z ^ 4) 4 = taylorCoeffZero ω 1 ^ 4 ∧
      taylorCoeffZero (fun z ↦ ω z ^ 4) 5 = 4 * taylorCoeffZero ω 1 ^ 3 * taylorCoeffZero ω 2) ∧
    taylorCoeffZero (fun z ↦ ω z ^ 5) 5 = taylorCoeffZero ω 1 ^ 5 := by
  have hw0 : taylorCoeffZero ω 0 = 0 := by rw [taylorCoeffZero_zero, hω.map_zero]
  have hlt := fun {k n : ℕ} (h : n < k) ↦ taylorCoeffZero_schwarz_pow_lt hω h
  have hmul := fun k n ↦ taylorCoeffZero_schwarz_pow_mul hω k n
  have h22 : taylorCoeffZero (fun z ↦ ω z ^ 2) 2 = taylorCoeffZero ω 1 ^ 2 := by
    rw [hmul 1 2]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0]; ring
  have h23 : taylorCoeffZero (fun z ↦ ω z ^ 2) 3 =
      2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 := by
    rw [hmul 1 3]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0]; ring
  have h24 : taylorCoeffZero (fun z ↦ ω z ^ 2) 4 =
      taylorCoeffZero ω 2 ^ 2 + 2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 3 := by
    rw [hmul 1 4]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0]; ring
  have h25 : taylorCoeffZero (fun z ↦ ω z ^ 2) 5 =
      2 * taylorCoeffZero ω 1 * taylorCoeffZero ω 4 +
        2 * taylorCoeffZero ω 2 * taylorCoeffZero ω 3 := by
    rw [hmul 1 5]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0]; ring
  have h33 : taylorCoeffZero (fun z ↦ ω z ^ 3) 3 = taylorCoeffZero ω 1 ^ 3 := by
    rw [hmul 2 3]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 2), hlt (by decide : 1 < 2), h22]; ring
  have h34 : taylorCoeffZero (fun z ↦ ω z ^ 3) 4 =
      3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 2 := by
    rw [hmul 2 4]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 2), hlt (by decide : 1 < 2), h22, h23]; ring
  have h35 : taylorCoeffZero (fun z ↦ ω z ^ 3) 5 =
      3 * taylorCoeffZero ω 1 ^ 2 * taylorCoeffZero ω 3 +
        3 * taylorCoeffZero ω 1 * taylorCoeffZero ω 2 ^ 2 := by
    rw [hmul 2 5]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 2), hlt (by decide : 1 < 2), h22, h23, h24]; ring
  have h44 : taylorCoeffZero (fun z ↦ ω z ^ 4) 4 = taylorCoeffZero ω 1 ^ 4 := by
    rw [hmul 3 4]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 3), hlt (by decide : 1 < 3), hlt (by decide : 2 < 3), h33]; ring
  have h45 : taylorCoeffZero (fun z ↦ ω z ^ 4) 5 =
      4 * taylorCoeffZero ω 1 ^ 3 * taylorCoeffZero ω 2 := by
    rw [hmul 3 5]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 3), hlt (by decide : 1 < 3), hlt (by decide : 2 < 3), h33, h34]; ring
  have h55 : taylorCoeffZero (fun z ↦ ω z ^ 5) 5 = taylorCoeffZero ω 1 ^ 5 := by
    rw [hmul 4 5]; simp [-taylorCoeffZero_one, Finset.sum_range_succ, hw0,
      hlt (by decide : 0 < 4), hlt (by decide : 1 < 4), hlt (by decide : 2 < 4),
      hlt (by decide : 3 < 4), h44]; ring
  exact ⟨⟨h22, h23, h24, h25⟩, ⟨h33, h34, h35⟩, ⟨h44, h45⟩, h55⟩

/-- Zeroth- through fifth-order Taylor coefficients of `gregoryKernel ∘ ω` at `0` in terms of the
Carathéodory coefficients `p₁..p₅`. Note the repaired `- 13440 * p₁ * p₄` term at order five. -/
theorem taylorCoeffZero_gregoryKernel_comp_schwarz {ω p : ℂ → ℂ} (hω : IsSchwarzMap ω)
    (hp : IsNormalizedCaratheodory p) (hωeq : ∀ z ∈ ball (0 : ℂ) 1, ω z = cayleySchwarzMap p z) :
    taylorCoeffZero (gregoryKernel ∘ ω) 0 = 1 ∧
      taylorCoeffZero (gregoryKernel ∘ ω) 1 = taylorCoeffZero p 1 / 4 ∧
      taylorCoeffZero (gregoryKernel ∘ ω) 2 =
        (-7 * taylorCoeffZero p 1 ^ 2 + 12 * taylorCoeffZero p 2) / 48 ∧
      taylorCoeffZero (gregoryKernel ∘ ω) 3 = (17 * taylorCoeffZero p 1 ^ 3 -
        56 * taylorCoeffZero p 1 * taylorCoeffZero p 2 + 48 * taylorCoeffZero p 3) / 192 ∧
      taylorCoeffZero (gregoryKernel ∘ ω) 4 = (-649 * taylorCoeffZero p 1 ^ 4 +
        3060 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 -
        3360 * taylorCoeffZero p 1 * taylorCoeffZero p 3 - 1680 * taylorCoeffZero p 2 ^ 2 +
        2880 * taylorCoeffZero p 4) / 11520 ∧
      taylorCoeffZero (gregoryKernel ∘ ω) 5 = (1739 * taylorCoeffZero p 1 ^ 5 -
        10384 * taylorCoeffZero p 1 ^ 3 * taylorCoeffZero p 2 +
        12240 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 3 +
        12240 * taylorCoeffZero p 1 * taylorCoeffZero p 2 ^ 2 -
        13440 * taylorCoeffZero p 2 * taylorCoeffZero p 3 -
        13440 * taylorCoeffZero p 1 * taylorCoeffZero p 4 + 11520 * taylorCoeffZero p 5) /
        46080 := by
  obtain ⟨R, hR_an, hR_eq⟩ := analyticAt_gregoryKernel.exists_eq_sum_add_pow_mul 6
  have hω_an : AnalyticAt ℂ ω 0 :=
    hω.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hcomp_eq : gregoryKernel ∘ ω = fun z ↦
      (∑ i ∈ Finset.range 6, taylorCoeffZero gregoryKernel i * ω z ^ i) + ω z ^ 6 * R (ω z) := by
    ext z; rw [Function.comp_apply, hR_eq (ω z)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [smul_eq_mul, taylorCoeffZero_def]; ring
  have hRw_an : AnalyticAt ℂ (fun z ↦ R (ω z)) 0 := hR_an.comp_of_eq hω_an hω.map_zero
  have hsplit : ∀ {n : ℕ}, n < 6 →
      taylorCoeffZero (gregoryKernel ∘ ω) n =
        taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n + (1 / 2 : ℂ) * taylorCoeffZero ω n +
        (-1 / 12 : ℂ) * taylorCoeffZero (fun z ↦ ω z ^ 2) n +
        (1 / 24 : ℂ) * taylorCoeffZero (fun z ↦ ω z ^ 3) n +
        (-19 / 720 : ℂ) * taylorCoeffZero (fun z ↦ ω z ^ 4) n +
        (3 / 160 : ℂ) * taylorCoeffZero (fun z ↦ ω z ^ 5) n := fun {n} hn6 ↦ by
    rw [hcomp_eq, taylorCoeffZero_add_of_analyticAt
        (Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.fun_mul (hω_an.fun_pow i))
        ((hω_an.fun_pow 6).fun_mul hRw_an) n, schwarz_pow_mul_eq_zero hω hn6 hRw_an, add_zero,
      taylorCoeffZero_finset_sum (Finset.range 6)
        (fun i z ↦ taylorCoeffZero gregoryKernel i * ω z ^ i)
        (fun i _ ↦ analyticAt_const.fun_mul (hω_an.fun_pow i)) n,
      Finset.sum_range_succ, sum_range_5]
    simp only [taylorCoeffZero_const_mul, taylorCoeffZero_gregoryKernel_zero,
      taylorCoeffZero_gregoryKernel_one, taylorCoeffZero_gregoryKernel_two,
      taylorCoeffZero_gregoryKernel_three, taylorCoeffZero_gregoryKernel_four,
      taylorCoeffZero_gregoryKernel_five, pow_zero, pow_one, one_mul]
  obtain ⟨_, hw1, hw2, hw3, hw4, hw5⟩ := schwarz_coeff_one_to_five hω hp hωeq
  obtain ⟨⟨hp22, hp23, hp24, hp25⟩, ⟨hp33, hp34, hp35⟩, ⟨hp44, hp45⟩, hp55⟩ :=
    taylorCoeffZero_schwarz_pow_two_to_five hω
  have hlt := fun {k n : ℕ} (h : n < k) ↦ taylorCoeffZero_schwarz_pow_lt hω h
  have hc1 : ∀ {n : ℕ}, 1 ≤ n → taylorCoeffZero (fun _ : ℂ ↦ (1 : ℂ)) n = 0 := fun {n} hn ↦ by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
    simp [taylorCoeffZero_def, iteratedDeriv_const]
  refine ⟨by rw [taylorCoeffZero_zero, Function.comp_apply, hω.map_zero, gregoryKernel_zero],
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [hsplit (by decide), hc1 (by decide), hw1, hlt (by decide : 1 < 2),
      hlt (by decide : 1 < 3), hlt (by decide : 1 < 4), hlt (by decide : 1 < 5)]; ring
  · rw [hsplit (by decide), hc1 (by decide), hw2, hp22, hlt (by decide : 2 < 3),
      hlt (by decide : 2 < 4), hlt (by decide : 2 < 5), hw1]; ring
  · rw [hsplit (by decide), hc1 (by decide), hw3, hp23, hp33, hlt (by decide : 3 < 4),
      hlt (by decide : 3 < 5), hw1, hw2]; ring
  · rw [hsplit (by decide), hc1 (by decide), hw4, hp24, hp34, hp44, hlt (by decide : 4 < 5),
      hw1, hw2, hw3]; ring
  · rw [hsplit (by decide), hc1 (by decide), hw5, hp25, hp35, hp45, hp55, hw1, hw2, hw3, hw4]; ring

/-- Universal negation of the literal order-five expansion printed with `+ 13440 * p₁ * p₄`
under all standing hypotheses (`f ∈ IsGregoryStarlike`, `ω` Schwarz, `p ∈ IsNormalizedCaratheodory`,
`p₁ ≥ 0`, and subordination), witnessed by `gregoryExtremal 1`, `ω = id`, and
`p = cayleyCaratheodoryKernel` (true `3 / 160` vs. literal `1129 / 480`). -/
theorem not_forall_gregory_eq23_literal :
    ¬ ∀ f ω p : ℂ → ℂ, IsGregoryStarlike f → IsSchwarzMap ω → IsNormalizedCaratheodory p →
      (∃ r : ℝ, 0 ≤ r ∧ taylorCoeffZero p 1 = (r : ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1, ω z = cayleySchwarzMap p z) →
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (ω z)) →
      taylorCoeffZero (gregoryKernel ∘ ω) 5 = (1739 * taylorCoeffZero p 1 ^ 5 -
        10384 * taylorCoeffZero p 1 ^ 3 * taylorCoeffZero p 2 +
        12240 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 3 +
        12240 * taylorCoeffZero p 1 * taylorCoeffZero p 2 ^ 2 -
        13440 * taylorCoeffZero p 2 * taylorCoeffZero p 3 +
        13440 * taylorCoeffZero p 1 * taylorCoeffZero p 4 + 11520 * taylorCoeffZero p 5) /
        46080 := by
  intro hall
  have hid : ∀ z ∈ ball (0 : ℂ) 1, id z = cayleySchwarzMap cayleyCaratheodoryKernel z :=
    fun z hz ↦ by
      have h1 : (1 : ℂ) - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
      have h2 : cayleyCaratheodoryKernel z + 1 ≠ 0 := by
        rw [cayleyCaratheodoryKernel_apply,
          show (1 + z) / (1 - z) + 1 = 2 / (1 - z) by field_simp [h1]; ring]
        exact div_ne_zero two_ne_zero h1
      rw [id_eq, cayleySchwarzMap_apply, cayleyCaratheodoryKernel_apply]; field_simp [h1, h2]; ring
  have hf1 : ∀ z ∈ ball (0 : ℂ) 1,
      logDerivNormalized (gregoryExtremal 1) z = gregoryKernel (id z) :=
    fun z hz ↦ by simpa using logDerivNormalized_gregoryExtremal (by decide : 1 ≤ 1) hz
  have hck : ∀ {k : ℕ}, 1 ≤ k → taylorCoeffZero cayleyCaratheodoryKernel k = 2 := fun hk ↦ by
    rw [taylorCoeffZero_def, iteratedDeriv_cayleyCaratheodoryKernel_zero hk]
  have h5 := hall (gregoryExtremal 1) id cayleyCaratheodoryKernel
    (isGregoryStarlike_gregoryExtremal (by decide)) isSchwarzMap_id
    isNormalizedCaratheodory_cayleyCaratheodoryKernel
    ⟨2, by norm_num, by rw [hck (by decide : 1 ≤ 1)]; norm_num⟩ hid hf1
  rw [show gregoryKernel ∘ id = gregoryKernel from rfl, taylorCoeffZero_gregoryKernel_five,
    hck (by decide : 1 ≤ 1), hck (by decide : 1 ≤ 2), hck (by decide : 1 ≤ 3),
    hck (by decide : 1 ≤ 4), hck (by decide : 1 ≤ 5)] at h5
  norm_num at h5

/-- Zeroth- through fifth-order Taylor coefficients of `logDerivNormalized f` at `0` for any
`f ∈ Complex.IsNormalizedAnalytic`. -/
theorem taylorCoeffZero_logDerivNormalized_zero_to_five {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (logDerivNormalized f) 0 = 1 ∧
      taylorCoeffZero (logDerivNormalized f) 1 = taylorCoeffZero f 2 ∧
      taylorCoeffZero (logDerivNormalized f) 2 =
        -(taylorCoeffZero f 2 ^ 2) + 2 * taylorCoeffZero f 3 ∧
      taylorCoeffZero (logDerivNormalized f) 3 = taylorCoeffZero f 2 ^ 3 -
        3 * taylorCoeffZero f 2 * taylorCoeffZero f 3 + 3 * taylorCoeffZero f 4 ∧
      taylorCoeffZero (logDerivNormalized f) 4 = -(taylorCoeffZero f 2 ^ 4) +
        4 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 - 2 * taylorCoeffZero f 3 ^ 2 -
        4 * taylorCoeffZero f 2 * taylorCoeffZero f 4 + 4 * taylorCoeffZero f 5 ∧
      taylorCoeffZero (logDerivNormalized f) 5 = taylorCoeffZero f 2 ^ 5 -
        5 * taylorCoeffZero f 2 ^ 3 * taylorCoeffZero f 3 +
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 ^ 2 +
        5 * taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 4 -
        5 * taylorCoeffZero f 3 * taylorCoeffZero f 4 -
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 5 + 5 * taylorCoeffZero f 6 := by
  let q : ℂ → ℂ := dslope f 0
  let a : ℕ → ℂ := taylorCoeffZero f
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) := hf.differentiableOn_dslope
  have hq_an : AnalyticAt ℂ q 0 := hq_diff.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hq0 : q 0 = 1 := hf.dslope_zero
  have hlog_an : AnalyticAt ℂ (logDerivNormalized f) 0 := by
    rw [show logDerivNormalized f = fun z ↦ 1 + z * deriv q z / q z from
      funext (logDerivNormalized_def f)]
    exact analyticAt_const.add ((analyticAt_id.mul hq_an.deriv).div hq_an (by simp [hq0]))
  have hq_ne : ∀ᶠ z in 𝓝 (0 : ℂ), q z ≠ 0 := hq_an.continuousAt.eventually_ne (by simp [hq0])
  have hf_eq : f = fun z ↦ z * q z := funext hf.eq_mul_dslope
  have heq : (fun z ↦ q z * logDerivNormalized f z) =ᶠ[𝓝 (0 : ℂ)] deriv f := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos), hq_ne] with z hz hqz
    have hqd : HasDerivAt q (deriv q z) z :=
      (hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hfd : HasDerivAt f (1 * q z + z * deriv q z) z := by
      rw [hf_eq]; exact (hasDerivAt_id' z).fun_mul hqd
    dsimp only [q] at hqz ⊢; rw [logDerivNormalized_def, hfd.deriv]; field_simp [hqz]; ring
  have hq_c : ∀ k : ℕ, taylorCoeffZero q k = a (k + 1) := fun k ↦ by
    rw [← taylorCoeffZero_id_mul hq_an k, ← hf_eq]
  have hf_a : taylorCoeffZero f = a := rfl
  have hrec := fun n ↦ by
    have h := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hq_an hlog_an hq0 heq n
    rw [sum_Ico_one_succ, taylorCoeffZero_deriv, hf_a] at h; simpa only [hq_c] using h
  have hc0 : taylorCoeffZero (logDerivNormalized f) 0 = 1 := by
    rw [taylorCoeffZero_zero, logDerivNormalized_zero]
  have hc1 : taylorCoeffZero (logDerivNormalized f) 1 = a 2 := by
    rw [hrec 1, Finset.sum_range_one]; simp only [Nat.reduceAdd, Nat.reduceSub, hc0]
    norm_num; ring
  have hc2 : taylorCoeffZero (logDerivNormalized f) 2 = -(a 2 ^ 2) + 2 * a 3 := by
    rw [hrec 2, sum_range_2]; simp only [Nat.reduceAdd, Nat.reduceSub, hc0, hc1]; norm_num; ring
  have hc3 : taylorCoeffZero (logDerivNormalized f) 3 = a 2 ^ 3 - 3 * a 2 * a 3 + 3 * a 4 := by
    rw [hrec 3, sum_range_3]; simp only [Nat.reduceAdd, Nat.reduceSub, hc0, hc1, hc2]
    norm_num; ring
  have hc4 : taylorCoeffZero (logDerivNormalized f) 4 =
      -(a 2 ^ 4) + 4 * a 2 ^ 2 * a 3 - 2 * a 3 ^ 2 - 4 * a 2 * a 4 + 4 * a 5 := by
    rw [hrec 4, sum_range_4]; simp only [Nat.reduceAdd, Nat.reduceSub, hc0, hc1, hc2, hc3]
    norm_num; ring
  have hc5 : taylorCoeffZero (logDerivNormalized f) 5 = a 2 ^ 5 - 5 * a 2 ^ 3 * a 3 +
      5 * a 2 * a 3 ^ 2 + 5 * a 2 ^ 2 * a 4 - 5 * a 3 * a 4 - 5 * a 2 * a 5 + 5 * a 6 := by
    rw [hrec 5, sum_range_5]; simp only [Nat.reduceAdd, Nat.reduceSub, hc0, hc1, hc2, hc3, hc4]
    norm_num; ring
  exact ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩

end SubordinationExpansion

/-! ### 3. Explicit Taylor coefficients $a_2, \dots, a_6$ for $\mathcal{S}_G^*$ -/

section TaylorCoefficients

/-- Explicit Taylor coefficients `a₂..a₆` of `f ∈ IsGregoryStarlike` in terms of the Carathéodory
map `p` realizing `logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)`. -/
theorem gregoryStarlike_taylorCoeffs {f p : ℂ → ℂ} (hf : IsGregoryStarlike f)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)) :
    taylorCoeffZero f 2 = taylorCoeffZero p 1 / 4 ∧
      taylorCoeffZero f 3 = (-taylorCoeffZero p 1 ^ 2 + 3 * taylorCoeffZero p 2) / 24 ∧
      taylorCoeffZero f 4 = (4 * taylorCoeffZero p 1 ^ 3 -
        19 * taylorCoeffZero p 1 * taylorCoeffZero p 2 + 24 * taylorCoeffZero p 3) / 288 ∧
      taylorCoeffZero f 5 = -(1 / 16 : ℂ) * (71 / 720 * taylorCoeffZero p 1 ^ 4 +
        11 / 24 * taylorCoeffZero p 2 ^ 2 + 5 / 6 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        85 / 144 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 - taylorCoeffZero p 4) ∧
      taylorCoeffZero f 6 = (2267 * taylorCoeffZero p 1 ^ 5 -
        15677 * taylorCoeffZero p 1 ^ 3 * taylorCoeffZero p 2 +
        21720 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 3 +
        23370 * taylorCoeffZero p 2 ^ 2 * taylorCoeffZero p 1 -
        29520 * taylorCoeffZero p 1 * taylorCoeffZero p 4 -
        33120 * taylorCoeffZero p 2 * taylorCoeffZero p 3 + 34560 * taylorCoeffZero p 5) /
        691200 := by
  let c : ℕ → ℂ := taylorCoeffZero p
  have hev : logDerivNormalized f =ᶠ[𝓝 (0 : ℂ)] gregoryKernel ∘ cayleySchwarzMap p :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos)) heq
  have htc : ∀ n : ℕ, taylorCoeffZero (logDerivNormalized f) n =
      taylorCoeffZero (gregoryKernel ∘ cayleySchwarzMap p) n := fun n ↦ by
    simp only [taylorCoeffZero_def, hev.iteratedDeriv_eq n]
  obtain ⟨_, hl1, hl2, hl3, hl4, hl5⟩ :=
    taylorCoeffZero_logDerivNormalized_zero_to_five hf.isNormalizedAnalytic
  obtain ⟨_, hr1, hr2, hr3, hr4, hr5⟩ :=
    taylorCoeffZero_gregoryKernel_comp_schwarz (isSchwarzMap_cayleySchwarzMap hp) hp fun _ _ ↦ rfl
  have ha2 : taylorCoeffZero f 2 = c 1 / 4 := by rw [← hl1, htc 1, hr1]
  have ha3 : taylorCoeffZero f 3 = (-c 1 ^ 2 + 3 * c 2) / 24 := by
    have h := (htc 2).trans hr2; rw [hl2, ha2] at h; linear_combination h / 2
  have ha4 : taylorCoeffZero f 4 = (4 * c 1 ^ 3 - 19 * c 1 * c 2 + 24 * c 3) / 288 := by
    have h := (htc 3).trans hr3; rw [hl3, ha2, ha3] at h; linear_combination h / 3
  have ha5 : taylorCoeffZero f 5 = -(1 / 16 : ℂ) * (71 / 720 * c 1 ^ 4 + 11 / 24 * c 2 ^ 2 +
      5 / 6 * c 1 * c 3 - 85 / 144 * c 1 ^ 2 * c 2 - c 4) := by
    have h := (htc 4).trans hr4; rw [hl4, ha2, ha3, ha4] at h; linear_combination h / 4
  have ha6 : taylorCoeffZero f 6 = (2267 * c 1 ^ 5 - 15677 * c 1 ^ 3 * c 2 +
      21720 * c 1 ^ 2 * c 3 + 23370 * c 2 ^ 2 * c 1 - 29520 * c 1 * c 4 -
      33120 * c 2 * c 3 + 34560 * c 5) / 691200 := by
    have h := (htc 5).trans hr5; rw [hl5, ha2, ha3, ha4, ha5] at h; linear_combination h / 5
  exact ⟨ha2, ha3, ha4, ha5, ha6⟩

/-- Existence of a normalized Carathéodory witness `p` realizing both the subordination identity
and the explicit Taylor coefficient formulas `a₂..a₆` for any `f ∈ IsGregoryStarlike`. -/
theorem exists_caratheodory_taylorCoeffs_of_isGregoryStarlike {f : ℂ → ℂ}
    (hf : IsGregoryStarlike f) :
    ∃ p : ℂ → ℂ, IsNormalizedCaratheodory p ∧
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)) ∧
      taylorCoeffZero f 2 = taylorCoeffZero p 1 / 4 ∧
      taylorCoeffZero f 3 = (-taylorCoeffZero p 1 ^ 2 + 3 * taylorCoeffZero p 2) / 24 ∧
      taylorCoeffZero f 4 = (4 * taylorCoeffZero p 1 ^ 3 -
        19 * taylorCoeffZero p 1 * taylorCoeffZero p 2 + 24 * taylorCoeffZero p 3) / 288 ∧
      taylorCoeffZero f 5 = -(1 / 16 : ℂ) * (71 / 720 * taylorCoeffZero p 1 ^ 4 +
        11 / 24 * taylorCoeffZero p 2 ^ 2 + 5 / 6 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        85 / 144 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 - taylorCoeffZero p 4) ∧
      taylorCoeffZero f 6 = (2267 * taylorCoeffZero p 1 ^ 5 -
        15677 * taylorCoeffZero p 1 ^ 3 * taylorCoeffZero p 2 +
        21720 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 3 +
        23370 * taylorCoeffZero p 2 ^ 2 * taylorCoeffZero p 1 -
        29520 * taylorCoeffZero p 1 * taylorCoeffZero p 4 -
        33120 * taylorCoeffZero p 2 * taylorCoeffZero p 3 + 34560 * taylorCoeffZero p 5) /
        691200 := by
  obtain ⟨_, p, _, hp, _, hωeq, hlog, _⟩ :=
    exists_schwarz_and_caratheodory_of_isGregoryStarlike hf
  have heq : ∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z) :=
    fun z hz ↦ by rw [hlog z hz, hωeq z hz]
  exact ⟨p, hp, heq, gregoryStarlike_taylorCoeffs hf hp heq⟩

end TaylorCoefficients

/-! ### 4. Logarithmic coefficients $\beta_1, \dots, \beta_4$ and correction to $\beta_4$ -/

section LogarithmicCoefficients

/-- Fourth logarithmic coefficient of any `f ∈ Complex.IsNormalizedAnalytic` in terms of
`Complex.taylorCoeffZero f 2..5`. -/
theorem IsNormalizedAnalytic.logCoeff_four {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 4 = (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
      taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 - taylorCoeffZero f 3 ^ 2 / 2 -
      taylorCoeffZero f 2 ^ 4 / 4) / 2 := by
  let q : ℂ → ℂ := dslope f 0
  have hq_an : AnalyticAt ℂ q 0 :=
    hf.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hq0 : q 0 = 1 := hf.dslope_zero
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * Complex.log (q z)
  have hL_an : AnalyticAt ℂ L 0 :=
    analyticAt_const.mul (hq_an.clog (hq0.symm ▸ Complex.one_mem_slitPlane))
  have hexp : (fun z ↦ Complex.exp (2 * L z)) =ᶠ[𝓝 (0 : ℂ)] q := by
    filter_upwards [hq_an.continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (hq0.symm ▸ Complex.one_mem_slitPlane))] with z hz
    dsimp only [L]; rw [show 2 * ((1 / 2 : ℂ) * Complex.log (q z)) = Complex.log (q z) by ring,
      Complex.exp_log (Complex.slitPlane_ne_zero hz)]
  have hrel : (fun z ↦ q z * (2 * deriv L z)) =ᶠ[𝓝 (0 : ℂ)] deriv q := by
    filter_upwards [hL_an.eventually_analyticAt, hexp, hexp.eventuallyEq_nhds] with z hLa hpx hev
    have hd := ((hLa.differentiableAt.hasDerivAt.const_mul 2).cexp).deriv.symm.trans hev.deriv_eq
    rw [hpx] at hd; linear_combination hd
  have hrec := taylorCoeffZero_eq_sub_sum_of_mul_eventuallyEq hq_an
    (analyticAt_const.fun_mul hL_an.deriv) hq0 hrel 3
  have hf_eq : f = fun z ↦ z * q z := funext hf.eq_mul_dslope
  have hq_c : ∀ k : ℕ, taylorCoeffZero q k = taylorCoeffZero f (k + 1) := fun k ↦ by
    rw [← taylorCoeffZero_id_mul hq_an k, ← hf_eq]
  have hL_c : ∀ m : ℕ, taylorCoeffZero (fun z ↦ 2 * deriv L z) m =
      2 * ((m + 1 : ℕ) : ℂ) * logCoeff f (m + 1) := fun m ↦ by
    rw [taylorCoeffZero_const_mul, taylorCoeffZero_deriv, logCoeff_def, taylorCoeffZero_def]; ring
  rw [sum_Ico_one_succ, sum_range_3] at hrec
  simp only [Nat.reduceAdd, Nat.reduceSub, hL_c, hq_c,
    Complex.IsNormalizedAnalytic.logCoeff_one_eq_taylorCoeffZero hf,
    Complex.IsNormalizedAnalytic.logCoeff_two_eq_taylorCoeffZero hf,
    Complex.IsNormalizedAnalytic.logCoeff_three hf, taylorCoeffZero_deriv] at hrec
  norm_num at hrec; linear_combination hrec / 8

/-- First four logarithmic coefficients of any `f ∈ Complex.IsNormalizedAnalytic` in terms of
`Complex.taylorCoeffZero`. -/
theorem normalizedAnalytic_logCoeffs {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    logCoeff f 1 = taylorCoeffZero f 2 / 2 ∧
      logCoeff f 2 = (taylorCoeffZero f 3 - taylorCoeffZero f 2 ^ 2 / 2) / 2 ∧
      logCoeff f 3 = (taylorCoeffZero f 4 - taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 2 ^ 3 / 3) / 2 ∧
      logCoeff f 4 = (taylorCoeffZero f 5 - taylorCoeffZero f 2 * taylorCoeffZero f 4 +
        taylorCoeffZero f 2 ^ 2 * taylorCoeffZero f 3 - taylorCoeffZero f 3 ^ 2 / 2 -
        taylorCoeffZero f 2 ^ 4 / 4) / 2 :=
  ⟨Complex.IsNormalizedAnalytic.logCoeff_one_eq_taylorCoeffZero hf,
    Complex.IsNormalizedAnalytic.logCoeff_two_eq_taylorCoeffZero hf,
    Complex.IsNormalizedAnalytic.logCoeff_three hf, IsNormalizedAnalytic.logCoeff_four hf⟩

/-- Explicit first four logarithmic coefficients `β₁..β₄` of `f ∈ IsGregoryStarlike` in terms
of the Carathéodory map `p`, including both the repaired `- 2880 * p₄` formula and its scaled
form. -/
theorem gregoryStarlike_logCoeffs {f p : ℂ → ℂ} (hf : IsGregoryStarlike f)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)) :
    logCoeff f 1 = taylorCoeffZero p 1 / 8 ∧
      logCoeff f 2 = (-7 * taylorCoeffZero p 1 ^ 2 + 12 * taylorCoeffZero p 2) / 192 ∧
      logCoeff f 3 = (17 * taylorCoeffZero p 1 ^ 3 -
        56 * taylorCoeffZero p 1 * taylorCoeffZero p 2 + 48 * taylorCoeffZero p 3) / 1152 ∧
      logCoeff f 4 = -(1 / 92160 : ℂ) * (649 * taylorCoeffZero p 1 ^ 4 +
        1680 * taylorCoeffZero p 2 ^ 2 + 3360 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        3060 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 - 2880 * taylorCoeffZero p 4) ∧
      logCoeff f 4 = -(1 / 32 : ℂ) * (649 / 2880 * taylorCoeffZero p 1 ^ 4 +
        7 / 12 * taylorCoeffZero p 2 ^ 2 + 7 / 6 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        17 / 16 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 - taylorCoeffZero p 4) := by
  obtain ⟨ha2, ha3, ha4, ha5, _⟩ := gregoryStarlike_taylorCoeffs hf hp heq
  obtain ⟨hb1, hb2, hb3, hb4⟩ := normalizedAnalytic_logCoeffs hf.isNormalizedAnalytic
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> [rw [hb1, ha2]; rw [hb2, ha2, ha3]; rw [hb3, ha2, ha3, ha4];
    rw [hb4, ha2, ha3, ha4, ha5]; rw [hb4, ha2, ha3, ha4, ha5]] <;> ring

/-- Explicit counterexample refuting the literal printed `- 2280 * p₄` formula for `β₄`
on `gregoryExtremal 4` and `p z = (1 + z ^ 4) / (1 - z ^ 4)` (where `logCoeff = 1 / 16` while the
literal formula evaluates to `19 / 384`). -/
theorem gregory_ba4_literal_counterexample :
    IsGregoryStarlike (gregoryExtremal 4) ∧
      IsNormalizedCaratheodory (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) ∧
      0 ≤ (taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1).re ∧
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized (gregoryExtremal 4) z =
        gregoryKernel (cayleySchwarzMap (fun w : ℂ ↦ (1 + w ^ 4) / (1 - w ^ 4)) z)) ∧
      logCoeff (gregoryExtremal 4) 4 = 1 / 16 ∧
      logCoeff (gregoryExtremal 4) 4 ≠ -(1 / 92160 : ℂ) *
        (649 * taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 ^ 4 +
          1680 * taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 ^ 2 +
          3360 * taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 *
            taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 3 -
          3060 * taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 1 ^ 2 *
            taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 2 -
          2280 * taylorCoeffZero (fun z : ℂ ↦ (1 + z ^ 4) / (1 - z ^ 4)) 4) := by
  refine ⟨isGregoryStarlike_gregoryExtremal (by decide),
    isNormalizedCaratheodory_cayleyKernel_four, ?_,
    fun _ hz ↦ gregoryExtremal_logDeriv_eq_caratheodory (by decide) hz,
    logCoeff_gregoryExtremal_four_four, ?_⟩
  · rw [taylorCoeffZero_cayleyKernel_four_one]; simp
  · rw [logCoeff_gregoryExtremal_four_four, taylorCoeffZero_cayleyKernel_four_one,
      taylorCoeffZero_cayleyKernel_four_two, taylorCoeffZero_cayleyKernel_four_three,
      taylorCoeffZero_cayleyKernel_four_four]; norm_num

/-- Universal negation of the literal printed `- 2280 * p₄` formula for `β₄` under all standing
hypotheses (`IsGregoryStarlike f`, `IsNormalizedCaratheodory p`, `p₁ ≥ 0`, and subordination). -/
theorem not_forall_gregory_ba4_literal :
    ¬ ∀ f p : ℂ → ℂ, IsGregoryStarlike f → IsNormalizedCaratheodory p →
      (∃ r : ℝ, 0 ≤ r ∧ taylorCoeffZero p 1 = (r : ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)) →
      logCoeff f 4 = -(1 / 92160 : ℂ) * (649 * taylorCoeffZero p 1 ^ 4 +
        1680 * taylorCoeffZero p 2 ^ 2 + 3360 * taylorCoeffZero p 1 * taylorCoeffZero p 3 -
        3060 * taylorCoeffZero p 1 ^ 2 * taylorCoeffZero p 2 - 2280 * taylorCoeffZero p 4) := by
  intro hall
  obtain ⟨hf, hp, _, heq, _, hne⟩ := gregory_ba4_literal_counterexample
  exact hne (hall (gregoryExtremal 4) (fun z ↦ (1 + z ^ 4) / (1 - z ^ 4)) hf hp
    ⟨0, le_rfl, by rw [taylorCoeffZero_cayleyKernel_four_one]; norm_num⟩ heq)

end LogarithmicCoefficients

/-! ### 5. Inverse coefficients $A_2, A_3, A_4$ -/

section InverseCoefficients

/-- Inverse Taylor coefficients `A₂, A₃, A₄` of any `f ∈ Complex.IsSchlicht`, stated both for
`Complex.invTaylorCoeff` and for `Function.invFunOn f (Metric.ball 0 1)`. -/
theorem schlicht_invCoeffs {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (invTaylorCoeff f 2 = -taylorCoeffZero f 2 ∧
      invTaylorCoeff f 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ∧
      invTaylorCoeff f 4 = 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 -
        5 * taylorCoeffZero f 2 ^ 3 - taylorCoeffZero f 4) ∧
    (taylorCoeffZero (Function.invFunOn f (ball 0 1)) 2 = -taylorCoeffZero f 2 ∧
      taylorCoeffZero (Function.invFunOn f (ball 0 1)) 3 =
        2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 ∧
      taylorCoeffZero (Function.invFunOn f (ball 0 1)) 4 =
        5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 - 5 * taylorCoeffZero f 2 ^ 3 -
          taylorCoeffZero f 4) := by
  have hfA := hf.isNormalizedAnalytic
  refine ⟨⟨hfA.invTaylorCoeff_two, hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four⟩, ?_⟩
  simpa only [← hf.invTaylorCoeff_eq_invFunOn] using
    ⟨hfA.invTaylorCoeff_two, hfA.invTaylorCoeff_three, hfA.invTaylorCoeff_four⟩

/-- Explicit inverse Taylor coefficients `A₂, A₃, A₄` of `f ∈ IsGregoryStarlike` in terms of
the Carathéodory map `p`. -/
theorem gregoryStarlike_invCoeffs {f p : ℂ → ℂ} (hf : IsGregoryStarlike f)
    (hp : IsNormalizedCaratheodory p)
    (heq : ∀ z ∈ ball (0 : ℂ) 1, logDerivNormalized f z = gregoryKernel (cayleySchwarzMap p z)) :
    invTaylorCoeff f 2 = -taylorCoeffZero p 1 / 4 ∧
      invTaylorCoeff f 3 = taylorCoeffZero p 1 ^ 2 / 6 - taylorCoeffZero p 2 / 8 ∧
      invTaylorCoeff f 4 = -(1 / 576 : ℂ) * (48 * taylorCoeffZero p 3 -
        128 * taylorCoeffZero p 1 * taylorCoeffZero p 2 + 83 * taylorCoeffZero p 1 ^ 3) := by
  obtain ⟨ha2, ha3, ha4, _, _⟩ := gregoryStarlike_taylorCoeffs hf hp heq
  obtain ⟨⟨hA2, hA3, hA4⟩, _⟩ := schlicht_invCoeffs hf.isSchlicht
  refine ⟨?_, ?_, ?_⟩ <;> [rw [hA2, ha2]; rw [hA3, ha2, ha3]; rw [hA4, ha2, ha3, ha4]] <;> ring

end InverseCoefficients

end Papers.arxiv_2306_02431
