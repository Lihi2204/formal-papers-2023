module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_02383.FiniteLattice

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite-Lattice DGL Asymptotics and Finite-Time Collapse (`Theorem FAP`)

Asymptotic behavior, sharp Bernoulli decay/saturation bounds, and finite-time blow-up horizon
estimates for finite-lattice periodic (`ZMod N → ℂ`, `N ≥ 1`) and Dirichlet
(`DirichletLattice N`, `N ≥ 2`) discrete Ginzburg–Landau (DGL) evolutions in
`arXiv:2303.02383v1`:

1. Barrier, Bernoulli upper comparison, and Riccati finite-time blow-up threshold
   (`riccatiBlowUpTime`).
2. `Theorem \ref{FAP}` Case 1 (`ε₁ > 0, ε₂ > 0, ε₃ > 0`): global existence and sharp saturation
   `limsup_{t → ∞} χ(t) ≤ ε₁ / ε₃` (`fap_case1_periodic`, `fap_case1_periodic_chiH`,
   `fap_case1_dirichlet`, `fap_case1_dirichlet_chiH`).
3. `Theorem \ref{FAP}` Case 2 (`ε₁ = -e₁ < 0, ε₂ > 0, ε₃ > 0`): global existence, repaired
   exponential decay bound (`e^{2 e₁ t} - 1`), and `lim_{t → ∞} χ(t) = 0` (`fap_case2_periodic`,
   `fap_case2_periodic_chiH`, `fap_case2_dirichlet`, `fap_case2_dirichlet_chiH`).
4. `Theorem \ref{FAP}` Case 3 (`ε₃ = -e₃ < 0`, `ε₁ > 4 ε₂ - e₃ χ(0)`, `u₀ ≠ 0`) and small-`ε₂`
   collapse regime (`ε₂ ≤ 0`): finite-time blow-up with sharp `T_max ≤ riccatiBlowUpTime ...`
   (`fap_case3_periodic`, `fap_case3_dirichlet`, `enes_blowup_periodic`, `enes_blowup_dirichlet`).

## Main declarations

* `Papers.arxiv_2303_02383.riccatiBlowUpTime`,
  `Papers.arxiv_2303_02383.riccatiBlowUpTime_pos`
* `Papers.arxiv_2303_02383.GlobalCase1Alt`, `Papers.arxiv_2303_02383.GlobalCase2Alt`,
  `Papers.arxiv_2303_02383.FiniteTimeBlowUp`
* `Papers.arxiv_2303_02383.fap_case1_periodic`,
  `Papers.arxiv_2303_02383.fap_case1_periodic_chiH`,
  `Papers.arxiv_2303_02383.fap_case1_dirichlet`,
  `Papers.arxiv_2303_02383.fap_case1_dirichlet_chiH`
* `Papers.arxiv_2303_02383.fap_case2_periodic`,
  `Papers.arxiv_2303_02383.fap_case2_periodic_chiH`,
  `Papers.arxiv_2303_02383.fap_case2_dirichlet`,
  `Papers.arxiv_2303_02383.fap_case2_dirichlet_chiH`
* `Papers.arxiv_2303_02383.fap_case3_periodic`,
  `Papers.arxiv_2303_02383.fap_case3_dirichlet`
* `Papers.arxiv_2303_02383.enes_blowup_periodic`,
  `Papers.arxiv_2303_02383.enes_blowup_dirichlet`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Section III.A:
  - `Theorem \ref{FAP}` (L492–516) and Eqs. `\eqref{est1}`–`\eqref{estim3a}`,
    `\eqref{feq1}`–`\eqref{feq6}` (L517–568).
  - Eqs. `\eqref{enes1}`–`\eqref{enes2}` (L572–580).

## Formalization Notes

- Repairs documented in `README.md#formalization-notes` for `\eqref{est1}` (`ε₃ / h`),
  `\eqref{est2}` (`e^{2 e₁ t} - 1`), `\eqref{estim3}` (strict inequality `> ε₁^crit`, `u₀ ≠ 0`,
  and spatial average `χ(0)` in place of `‖u₀‖_2^2`), and `\eqref{estim3a}` / `\eqref{enes2}`
  (sharp factor `1 / (2 e₃ χ(0))`).
-/

noncomputable section

open Complex Filter Metric Set Topology
open scoped ComplexConjugate NNReal

namespace Papers.arxiv_2303_02383

public section

/-! ## Asymptotic Behavior and Finite-Time Collapse (`Theorem FAP`) -/

section FiniteLatticeAsymptotics

private lemma barrier_nonpos_of_deriv_le {T C : ℝ} (hC : 0 ≤ C) {w : ℝ → ℝ}
    (hw0 : w 0 ≤ 0) (hw_cont : ContinuousOn w (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, 0 < w t →
      ∃ w' : ℝ, HasDerivWithinAt w w' (Icc 0 T) t ∧ w' ≤ C * w t) :
    ∀ t ∈ Icc 0 T, w t ≤ 0 := by
  have hδ : ∀ δ > (0 : ℝ), ∀ t ∈ Icc 0 T, w t ≤ δ * Real.exp ((C + 1) * t) := by
    intro δ hδ; let g : ℝ → ℝ := fun t ↦ w t - δ * Real.exp ((C + 1) * t)
    have hg_cont : ContinuousOn g (Icc 0 T) := hw_cont.sub (by fun_prop)
    have hg0 : g 0 < 0 := by dsimp [g]; simp; linarith
    by_contra! hex; obtain ⟨t₁, ht₁, hgt₁⟩ := hex
    let S : Set ℝ := {t ∈ Icc 0 T | 0 ≤ g t}; let ts : ℝ := sInf S
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    have hts_S : ts ∈ S :=
      (hg_cont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))).csInf_mem
        ⟨t₁, ht₁, sub_nonneg.mpr hgt₁.le⟩ hS_bdd
    have hts_pos : 0 < ts := by
      rcases hts_S.1.1.eq_or_lt with h0 | hpos
      · exact absurd (h0 ▸ hts_S.2 : 0 ≤ g 0) (not_le.mpr hg0)
      · exact hpos
    have hg_lt_left : ∀ s ∈ Ico 0 ts, g s < 0 := fun s hs ↦ by
      by_contra! hge; linarith [hs.2, csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans hts_S.1.2⟩, hge⟩]
    let seq : ℕ → ℝ := fun n ↦ ts - ts / ((n : ℝ) + 2)
    have hseq_Ico : ∀ n : ℕ, seq n ∈ Ico 0 ts := fun n ↦
      ⟨sub_nonneg.mpr (div_le_self hts_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])),
        sub_lt_self ts (div_pos hts_pos (by positivity))⟩
    have hseq_tendsto : Tendsto seq atTop (𝓝 ts) := by
      simpa [seq] using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hg_ts_eq : g ts = 0 := le_antisymm
      (le_of_tendsto' ((hg_cont ts hts_S.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Icc 0 T) seq hseq_tendsto
          (Eventually.of_forall fun n ↦ ⟨(hseq_Ico n).1, (hseq_Ico n).2.le.trans hts_S.1.2⟩)))
        fun n ↦ (hg_lt_left (seq n) (hseq_Ico n)).le) hts_S.2
    obtain ⟨w', hw', hw'_le⟩ :=
      hd ts hts_S.1 ((sub_eq_zero.mp hg_ts_eq) ▸ mul_pos hδ (Real.exp_pos _))
    have he' : HasDerivAt (fun τ : ℝ ↦ δ * Real.exp ((C + 1) * τ))
        (δ * (Real.exp ((C + 1) * ts) * ((C + 1) * 1))) ts :=
      ((Real.hasDerivAt_exp _).comp ts ((hasDerivAt_id' ts).const_mul (C + 1))).const_mul δ
    have hslope_lim := (hasDerivWithinAt_iff_tendsto_slope.mp (hw'.sub he'.hasDerivWithinAt)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Icc 0 T \ {ts})
        seq hseq_tendsto (Eventually.of_forall fun n ↦
          ⟨⟨(hseq_Ico n).1, (hseq_Ico n).2.le.trans hts_S.1.2⟩, (hseq_Ico n).2.ne⟩))
    have hderiv_nn : 0 ≤ w' - δ * (Real.exp ((C + 1) * ts) * ((C + 1) * 1)) :=
      ge_of_tendsto' hslope_lim fun n ↦ by
        simp only [Function.comp_apply, slope_def_field, Pi.sub_apply]
        have hnum : w (seq n) - δ * Real.exp ((C + 1) * seq n) -
            (w ts - δ * Real.exp ((C + 1) * ts)) = g (seq n) - g ts := by dsimp [g]
        rw [hnum, hg_ts_eq, sub_zero]
        exact div_nonneg_of_nonpos (hg_lt_left (seq n) (hseq_Ico n)).le
          (sub_nonpos.mpr (hseq_Ico n).2.le)
    nlinarith [Real.exp_pos ((C + 1) * ts)]
  intro t ht
  have hlim : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) * Real.exp ((C + 1) * t)) atTop (𝓝 0) := by
    simpa using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.exp ((C + 1) * t))
  exact ge_of_tendsto' hlim fun n ↦ hδ (1 / ((n : ℝ) + 1)) (by positivity) t ht

private lemma bernoulli_denom_pos {a b y₀ t : ℝ} (hb : 0 < b) (hy₀ : 0 < y₀) (ht : 0 ≤ t)
    (ha : a ≠ 0) : 0 < Real.exp (-2 * a * t) / y₀ + (b / a) * (1 - Real.exp (-2 * a * t)) := by
  have h1 : 0 < Real.exp (-2 * a * t) / y₀ := div_pos (Real.exp_pos _) hy₀
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have h2 : 0 ≤ (b / a) * (1 - Real.exp (-2 * a * t)) := mul_nonneg_of_nonpos_of_nonpos
      (div_nonpos_of_nonneg_of_nonpos hb.le hneg.le)
      (sub_nonpos.mpr (Real.one_le_exp (by nlinarith)))
    linarith
  · have h2 : 0 ≤ (b / a) * (1 - Real.exp (-2 * a * t)) := mul_nonneg
      (div_nonneg hb.le hpos.le) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)))
    linarith

private lemma bernoulli_upper_bound {T a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) {y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hy_nonneg : ∀ t ∈ Icc 0 T, 0 ≤ y t) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Icc 0 T,
      ∃ y' : ℝ, HasDerivWithinAt y y' (Icc 0 T) t ∧ y' ≤ 2 * a * y t - 2 * b * (y t) ^ 2) :
    ∀ t ∈ Icc 0 T,
      y t ≤ (Real.exp (-2 * a * t) / y 0 + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹ := by
  let D : ℝ → ℝ := fun t ↦ Real.exp (-2 * a * t) / y 0 + (b / a) * (1 - Real.exp (-2 * a * t))
  let w : ℝ → ℝ := fun t ↦ y t * D t - 1
  have hD_deriv : ∀ t : ℝ, HasDerivAt D (-2 * a * D t + 2 * b) t := fun t ↦ by
    have he := HasDerivAt.exp ((hasDerivAt_id' t).const_mul (-2 * a))
    convert (he.div_const (y 0)).add (((hasDerivAt_const t (1 : ℝ)).sub he).const_mul (b / a))
      using 1; dsimp [D]; field_simp [ha]; ring
  have hw0 : w 0 ≤ 0 := by
    dsimp [w, D]; rw [mul_zero, Real.exp_zero, sub_self, mul_zero, add_zero, one_div,
      mul_inv_cancel₀ hy0.ne', sub_self]
  have hw_nonpos := barrier_nonpos_of_deriv_le le_rfl hw0
    ((hy_cont.mul (fun t _ ↦ (hD_deriv t).continuousAt.continuousWithinAt)).sub continuousOn_const)
    fun t ht hwt ↦ by
      obtain ⟨y', hy', hy'_le⟩ := hy_deriv t ht
      refine ⟨y' * D t + y t * (-2 * a * D t + 2 * b),
        (hy'.mul (hD_deriv t).hasDerivWithinAt).sub_const 1, ?_⟩
      have h1 := mul_le_mul_of_nonneg_right hy'_le (bernoulli_denom_pos hb hy0 ht.1 ha).le
      have h2 : 0 ≤ (2 * b * y t) * w t :=
        mul_nonneg (mul_nonneg (by positivity) (hy_nonneg t ht)) hwt.le
      dsimp [w] at h2 ⊢
      linarith [show (2 * a * y t - 2 * b * (y t) ^ 2) * D t + y t * (-2 * a * D t + 2 * b) =
        -(2 * b * y t) * (y t * D t - 1) by ring]
  intro t ht; rw [← one_div]
  exact (le_div_iff₀ (bernoulli_denom_pos hb hy0 ht.1 ha)).mpr (by linarith [hw_nonpos t ht])

/-- Explicit finite-time blow-up threshold for `y' ≥ 2 a y + 2 b y^2`. -/
def riccatiBlowUpTime (a b y₀ : ℝ) : ℝ :=
  if a = 0 then 1 / (2 * b * y₀) else 1 / (2 * a) * Real.log (1 + a / (b * y₀))

theorem riccatiBlowUpTime_def (a b y₀ : ℝ) :
    riccatiBlowUpTime a b y₀ =
      if a = 0 then 1 / (2 * b * y₀) else 1 / (2 * a) * Real.log (1 + a / (b * y₀)) := by rfl

/-- Positivity of `riccatiBlowUpTime a b y₀` when `0 < b`, `0 < y₀`, and `0 < a + b * y₀`. -/
theorem riccatiBlowUpTime_pos {a b y₀ : ℝ} (hb : 0 < b) (hy₀ : 0 < y₀) (hcrit : 0 < a + b * y₀) :
    0 < riccatiBlowUpTime a b y₀ := by
  rw [riccatiBlowUpTime]; split_ifs with ha0
  · positivity
  · have harg : 0 < 1 + a / (b * y₀) := by
      rw [one_add_div (by positivity)]; exact div_pos (by linarith) (by positivity)
    rcases lt_or_gt_of_ne ha0 with hneg | hpos
    · exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg zero_lt_one (by linarith))
        (Real.log_neg harg (by linarith [div_neg_of_neg_of_pos hneg (mul_pos hb hy₀)]))
    · exact mul_pos (by positivity) (Real.log_pos (by linarith [div_pos hpos (mul_pos hb hy₀)]))

private lemma riccati_not_local_sol {T a b : ℝ} (hb : 0 < b) {y : ℝ → ℝ}
    (hy0 : 0 < y 0) (hcrit : 0 < a + b * y 0) (hy_cont : ContinuousOn y (Icc 0 T))
    (hy_deriv : ∀ t ∈ Icc 0 T,
      ∃ y' : ℝ, HasDerivWithinAt y y' (Icc 0 T) t ∧ 2 * a * y t + 2 * b * (y t) ^ 2 ≤ y') :
    T < riccatiBlowUpTime a b (y 0) := by
  by_contra! hge; set Ts : ℝ := riccatiBlowUpTime a b (y 0)
  have hTs_pos : 0 < Ts := riccatiBlowUpTime_pos hb hy0 hcrit
  let B : ℝ → ℝ := fun t ↦
    if a = 0 then 1 / y 0 - 2 * b * t else (1 / y 0 + b / a) * Real.exp (-2 * a * t) - b / a
  have hB0 : B 0 = 1 / y 0 := by dsimp [B]; split_ifs <;> simp
  have hB_Ts : B Ts = 0 := by
    dsimp [B, Ts, riccatiBlowUpTime]; split_ifs with ha0
    · field_simp [hb.ne', hy0.ne']; ring
    · have harg : 0 < 1 + a / (b * y 0) := by
        rw [one_add_div (by positivity)]; exact div_pos (by linarith) (by positivity)
      have hexp : Real.exp (-2 * a * (1 / (2 * a) * Real.log (1 + a / (b * y 0)))) =
          (1 + a / (b * y 0))⁻¹ := by
        rw [show -2 * a * (1 / (2 * a) * Real.log (1 + a / (b * y 0))) =
          -Real.log (1 + a / (b * y 0)) by field_simp [ha0], Real.exp_neg, Real.exp_log harg]
      rw [hexp, one_div]; have h2 : b * y 0 + a ≠ 0 := by linarith
      have hinv : (b * y 0 + a) * (b * y 0 + a)⁻¹ = 1 := mul_inv_cancel₀ h2
      field_simp [ha0, hb.ne', hy0.ne', harg.ne', h2]; linear_combination b * hinv
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (-2 * a * B t - 2 * b) t := fun t ↦ by
    dsimp [B]; split_ifs with ha0
    · subst ha0
      convert (hasDerivAt_const t (1 / y 0)).sub ((hasDerivAt_id' t).const_mul (2 * b)) using 1
      ring
    · have he := HasDerivAt.exp ((hasDerivAt_id' t).const_mul (-2 * a))
      convert (he.const_mul (1 / y 0 + b / a)).sub_const (b / a) using 1; field_simp [ha0]; ring
  have hB_nonneg : ∀ t ∈ Icc 0 Ts, 0 ≤ B t := by
    intro t ht; rw [← hB_Ts]; dsimp [B]; split_ifs with ha0
    · linarith [mul_nonneg (by positivity : 0 ≤ 2 * b) (sub_nonneg.mpr ht.2)]
    · rcases lt_or_gt_of_ne ha0 with hneg | hpos
      · have hprod : (1 / y 0 + b / a) * (y 0 * a) = a + b * y 0 := by field_simp [hy0.ne', ha0]
        have hcoef : 1 / y 0 + b / a < 0 := by nlinarith [mul_neg_of_pos_of_neg hy0 hneg]
        linarith [mul_le_mul_of_nonpos_left
          (Real.exp_le_exp.mpr (by nlinarith [ht.2] : -2 * a * t ≤ -2 * a * Ts)) hcoef.le]
      · have hcoef : 0 ≤ 1 / y 0 + b / a := by positivity
        linarith [mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [ht.2] : -2 * a * Ts ≤ -2 * a * t)) hcoef]
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy_cont.mono (Icc_subset_Icc_right hge))
  set M : ℝ := max M0 0; let w : ℝ → ℝ := fun t ↦ 1 - y t * B t
  have hw0 : w 0 ≤ 0 := by dsimp [w]; rw [hB0, mul_one_div_cancel hy0.ne', sub_self]
  have hw_nonpos := barrier_nonpos_of_deriv_le (C := 2 * b * M) (by positivity) hw0
    (continuousOn_const.sub ((hy_cont.mono (Icc_subset_Icc_right hge)).mul
      (fun t _ ↦ (hB_deriv t).continuousAt.continuousWithinAt)))
    fun t ht hwt ↦ by
      obtain ⟨y', hy', hy'_ge⟩ := hy_deriv t ⟨ht.1, ht.2.trans hge⟩
      refine ⟨0 - (y' * B t + y t * (-2 * a * B t - 2 * b)),
        (hasDerivWithinAt_const t (Icc 0 Ts) (1 : ℝ)).sub
          ((hy'.mono (Icc_subset_Icc_right hge)).mul (hB_deriv t).hasDerivWithinAt), ?_⟩
      have h1 := mul_le_mul_of_nonneg_right hy'_ge (hB_nonneg t ht)
      have hyM : y t ≤ M := (le_abs_self (y t)).trans ((hM0 t ht).trans (le_max_left _ _))
      have h2 : (2 * b * y t) * w t ≤ (2 * b * M) * w t := by gcongr
      have h3 : 0 - (y' * B t + y t * (-2 * a * B t - 2 * b)) ≤ (2 * b * y t) * w t := by
        dsimp [w]; linarith [show 0 - ((2 * a * y t + 2 * b * (y t) ^ 2) * B t +
          y t * (-2 * a * B t - 2 * b)) = (2 * b * y t) * (1 - y t * B t) by ring]
      exact h3.trans h2
  have hcontra := hw_nonpos Ts ⟨hTs_pos.le, le_rfl⟩
  dsimp [w] at hcontra; rw [hB_Ts, mul_zero, sub_zero] at hcontra; linarith

private lemma zero_isLocalForwardODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf0 : f 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    ODE.IsLocalForwardODESol f univ (0 : E) T 0 :=
  ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
    simp only [Pi.zero_apply, hf0]; exact hasDerivWithinAt_const s (Icc 0 T) (0 : E)⟩

private lemma zero_isGlobalForwardODESol {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf0 : f 0 = 0) : ODE.IsGlobalForwardODESol f univ (0 : E) 0 :=
  ⟨rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
    simp only [Pi.zero_apply, hf0]; exact hasDerivWithinAt_const s (Ici 0) (0 : E)⟩

private lemma chi_bern_bound_of_local {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} (hf_lip : LocallyLipschitz f) (hf0 : f 0 = 0)
    {χ : E → ℝ} (hχ0 : ∀ u, 0 ≤ χ u) (hχ_eq0 : ∀ u, χ u = 0 ↔ u = 0)
    {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b)
    (hχ_bern : ∀ {T : ℝ} {u₀ : E} {u : ℝ → E}, ODE.IsLocalForwardODESol f univ u₀ T u →
      ∀ t ∈ Icc 0 T, ∃ y' : ℝ, HasDerivWithinAt (fun τ ↦ χ (u τ)) y' (Icc 0 T) t ∧
        y' ≤ 2 * a * χ (u t) - 2 * b * (χ (u t)) ^ 2)
    {T : ℝ} {u₀ : E} {u : ℝ → E} (hu : ODE.IsLocalForwardODESol f univ u₀ T u) :
    ∀ t ∈ Icc 0 T,
      χ (u t) ≤ if χ u₀ = 0 then 0 else
        (Real.exp (-2 * a * t) / χ u₀ + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹ := by
  rcases (hχ0 u₀).eq_or_lt with hy0_eq | hy0_pos
  · obtain rfl : u₀ = 0 := (hχ_eq0 u₀).mp hy0_eq.symm
    have heq := ODE.eqOn_Icc_of_locallyLipschitzOn hf_lip.locallyLipschitzOn hu
      (zero_isLocalForwardODESol hf0 hu.nonneg)
    intro t ht
    rw [ite_eq_left hy0_eq.symm, heq ht, Pi.zero_apply, ← hy0_eq]
  · have hy0 : 0 < χ (u 0) := by rwa [hu.apply_zero]
    have hbound := bernoulli_upper_bound (T := T) ha hb hy0 (fun t _ ↦ hχ0 (u t))
      (fun t ht ↦ let ⟨_, hd, _⟩ := hχ_bern hu t ht; hd.continuousWithinAt) (hχ_bern hu)
    intro t ht
    rw [ite_eq_right hy0_pos.ne']
    simpa only [hu.apply_zero] using hbound t ht

private lemma bern_case1_le_max {ε₁ ε₃ y₀ t : ℝ} (hε₁ : 0 < ε₁) (hε₃ : 0 < ε₃) (hy₀ : 0 < y₀)
    (ht : 0 ≤ t) :
    (Real.exp (-2 * ε₁ * t) / y₀ + (ε₃ / ε₁) * (1 - Real.exp (-2 * ε₁ * t)))⁻¹ ≤
      max y₀ (ε₁ / ε₃) := by
  set e : ℝ := Real.exp (-2 * ε₁ * t)
  have he0 : 0 ≤ e := Real.exp_nonneg _; have he1 : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  set m : ℝ := min (1 / y₀) (ε₃ / ε₁); have hm_pos : 0 < m := lt_min (by positivity) (by positivity)
  have hden : m ≤ e / y₀ + (ε₃ / ε₁) * (1 - e) := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (1 / y₀) (ε₃ / ε₁)) he0
    have h2 := mul_le_mul_of_nonneg_right (min_le_right (1 / y₀) (ε₃ / ε₁)) (sub_nonneg.mpr he1)
    linarith [show m = m * e + m * (1 - e) by ring, show (1 / y₀) * e = e / y₀ by ring]
  rw [← one_div]; refine (div_le_iff₀ (hm_pos.trans_le hden)).mpr ?_
  rcases le_total y₀ (ε₁ / ε₃) with hle | hge
  · rw [max_eq_right hle]
    have hdiv : ε₃ / ε₁ ≤ 1 / y₀ := (div_le_div_iff₀ hε₁ hy₀).mpr (by
      have hm := mul_le_mul_of_nonneg_right hle hε₃.le; rw [div_mul_cancel₀ _ hε₃.ne'] at hm
      linarith)
    have hm_eq : (ε₁ / ε₃) * m = 1 := by
      dsimp [m]; rw [min_eq_right hdiv]; field_simp [hε₁.ne', hε₃.ne']
    linarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ ε₁ / ε₃)]
  · rw [max_eq_left hge]
    have hdiv : 1 / y₀ ≤ ε₃ / ε₁ := (div_le_div_iff₀ hy₀ hε₁).mpr (by
      have hm := mul_le_mul_of_nonneg_right hge hε₃.le; rw [div_mul_cancel₀ _ hε₃.ne'] at hm
      linarith)
    have hm_eq : y₀ * m = 1 := by dsimp [m]; rw [min_eq_left hdiv]; field_simp [hy₀.ne']
    linarith [mul_le_mul_of_nonneg_left hden hy₀.le]

private lemma isCoboundedUnder_le_of_nonneg {f : ℝ → ℝ} (hf : ∀ t ≥ (0 : ℝ), 0 ≤ f t) :
    IsCoboundedUnder (· ≤ ·) atTop f :=
  ⟨0, fun a ha ↦ by
    obtain ⟨t, ht1, ht2⟩ := ((Filter.eventually_map.mp ha).and (eventually_ge_atTop (0 : ℝ))).exists
    exact (hf t ht2).trans ht1⟩

private lemma bern_case2_le_exp {e1 ε₃ y₀ t : ℝ} (he1 : 0 < e1) (hε₃ : 0 < ε₃) (hy₀ : 0 < y₀)
    (ht : 0 ≤ t) :
    (Real.exp (2 * e1 * t) / y₀ + (ε₃ / e1) * (Real.exp (2 * e1 * t) - 1))⁻¹ ≤
      y₀ * Real.exp (-2 * e1 * t) := by
  have hden : Real.exp (2 * e1 * t) / y₀ ≤
      Real.exp (2 * e1 * t) / y₀ + (ε₃ / e1) * (Real.exp (2 * e1 * t) - 1) :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg hε₃.le he1.le)
      (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))))
  rw [← one_div]; refine (div_le_iff₀ ((div_pos (Real.exp_pos _) hy₀).trans_le hden)).mpr ?_
  have hexp_inv : Real.exp (-2 * e1 * t) * Real.exp (2 * e1 * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have h1 : (y₀ * Real.exp (-2 * e1 * t)) * (Real.exp (2 * e1 * t) / y₀) = 1 := by
    rw [show (y₀ * Real.exp (-2 * e1 * t)) * (Real.exp (2 * e1 * t) / y₀) =
      (y₀ / y₀) * (Real.exp (-2 * e1 * t) * Real.exp (2 * e1 * t)) by ring,
      div_self hy₀.ne', hexp_inv, mul_one]
  linarith [mul_le_mul_of_nonneg_left hden (by positivity : (0 : ℝ) ≤ y₀ * Real.exp (-2 * e1 * t))]

private lemma isGlobalForwardODESol_of_apriori_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [ProperSpace E] {f : E → E}
    (hf_lip : LocallyLipschitz f) {χ : E → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hχ_norm : ∀ u, ‖u‖ ^ 2 ≤ C * χ u) (u₀ : E)
    (hunif : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
      ODE.IsLocalForwardODESol f univ u₀ T x → ∀ t ∈ Icc 0 T, χ (x t) ≤ B) :
    ∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u ∧
      ∀ w : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ w → EqOn w u (Ici 0) := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      hf_lip.locallyLipschitzOn (mem_univ u₀) with h | ⟨T_max, hT, x, _, hx, _, hexit⟩
  · exact h
  · exfalso; let M : ℝ := Real.sqrt (C * B)
    have hblow := ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K)
    have hev : ∀ᶠ t in 𝓝[<] T_max, ‖x t‖ ≤ M := by
      filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact Real.le_sqrt_of_sq_le ((hχ_norm (x t)).trans (mul_le_mul_of_nonneg_left
        (hunif t ht.1.le x (hx.restrict_Icc ht.1.le ht.2) t ⟨ht.1.le, le_rfl⟩) hC))
    obtain ⟨s, hs1, hs2⟩ := ((hblow.eventually (eventually_gt_atTop M)).and hev).exists; linarith

/-- Global existence, uniqueness, sharp Bernoulli bound (guarded at `χ u₀ = 0`), and `limsup`
bound for Case 1. -/
abbrev GlobalCase1Alt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (χ : E → ℝ) (a b : ℝ) (u₀ : E) : Prop :=
  ∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u ∧
    (∀ w : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ w → EqOn w u (Ici 0)) ∧
    (∀ t ≥ (0 : ℝ), χ (u t) ≤ if χ u₀ = 0 then 0 else
      (Real.exp (-2 * a * t) / χ u₀ + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹) ∧
    Filter.limsup (fun t ↦ χ (u t)) atTop ≤ a / b

/-- Global existence, uniqueness, exponential decay bound (guarded at `χ u₀ = 0`), and zero limit
for Case 2. -/
abbrev GlobalCase2Alt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (χ : E → ℝ) (e1 b : ℝ) (u₀ : E) : Prop :=
  ∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u ∧
    (∀ w : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ w → EqOn w u (Ici 0)) ∧
    (∀ t ≥ (0 : ℝ), χ (u t) ≤ if χ u₀ = 0 then 0 else
      (Real.exp (2 * e1 * t) / χ u₀ + (b / e1) * (Real.exp (2 * e1 * t) - 1))⁻¹) ∧
    Tendsto (fun t ↦ χ (u t)) atTop (𝓝 0)

private lemma chi_global_of_bern_case1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {f : E → E} (hf_lip : LocallyLipschitz f) (hf0 : f 0 = 0)
    {χ : E → ℝ} (hχ0 : ∀ u, 0 ≤ χ u) (hχ_eq0 : ∀ u, χ u = 0 ↔ u = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχ_norm : ∀ u, ‖u‖ ^ 2 ≤ C * χ u) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hχ_bound : ∀ {T : ℝ} {u₀ : E} {u : ℝ → E}, ODE.IsLocalForwardODESol f univ u₀ T u →
      ∀ t ∈ Icc 0 T, χ (u t) ≤ if χ u₀ = 0 then 0 else
        (Real.exp (-2 * a * t) / χ u₀ + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹)
    (u₀ : E) : GlobalCase1Alt f χ a b u₀ := by
  obtain ⟨u, hu, huniq⟩ := isGlobalForwardODESol_of_apriori_bound hf_lip hC hχ_norm u₀
    (B := max (χ u₀) (a / b)) fun T _ x hx t ht ↦ by
      rcases (hχ0 u₀).eq_or_lt with hy0 | hy0
      · exact (hχ_bound hx t ht).trans (by
          rw [ite_eq_left hy0.symm, hy0]; exact le_max_of_le_left le_rfl)
      · have hb' := hχ_bound hx t ht
        rw [ite_eq_right hy0.ne'] at hb'
        exact hb'.trans (bern_case1_le_max ha hb hy0 ht.1)
  have hbound : ∀ t ≥ (0 : ℝ), χ (u t) ≤ if χ u₀ = 0 then 0 else
      (Real.exp (-2 * a * t) / χ u₀ + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹ :=
    fun t ht ↦ hχ_bound (hu.restrict_Icc ht) t ⟨ht, le_rfl⟩
  refine ⟨u, hu, huniq, hbound, ?_⟩
  rcases (hχ0 u₀).eq_or_lt with hy0 | hy0
  · obtain rfl : u₀ = 0 := (hχ_eq0 u₀).mp hy0.symm
    refine Filter.limsup_le_of_le (isCoboundedUnder_le_of_nonneg fun t _ ↦ hχ0 (u t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(huniq 0 (zero_isGlobalForwardODESol hf0) ht).symm, Pi.zero_apply, ← hy0]
    exact div_nonneg ha.le hb.le
  · have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-2 * a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    have hU_lim : Tendsto
        (fun t : ℝ ↦ (Real.exp (-2 * a * t) / χ u₀ + (b / a) * (1 - Real.exp (-2 * a * t)))⁻¹)
        atTop (𝓝 (a / b)) := by
      convert ((hexp0.div_const (χ u₀)).add
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp0).const_mul (b / a))).inv₀
        (by positivity) using 2; field_simp [ha.ne', hb.ne']; ring
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦
      Filter.limsup_le_of_le (isCoboundedUnder_le_of_nonneg fun t _ ↦ hχ0 (u t)) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ), hU_lim.eventually (gt_mem_nhds hc)] with t ht hUc
    have hbt := hbound t ht
    rw [ite_eq_right hy0.ne'] at hbt
    exact hbt.trans hUc.le

private lemma chi_global_of_bern_case2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {f : E → E} (hf_lip : LocallyLipschitz f) (hf0 : f 0 = 0)
    {χ : E → ℝ} (hχ0 : ∀ u, 0 ≤ χ u) (hχ_eq0 : ∀ u, χ u = 0 ↔ u = 0)
    {C : ℝ} (hC : 0 ≤ C) (hχ_norm : ∀ u, ‖u‖ ^ 2 ≤ C * χ u) {e1 b : ℝ} (he1 : 0 < e1) (hb : 0 < b)
    (hχ_bound : ∀ {T : ℝ} {u₀ : E} {u : ℝ → E}, ODE.IsLocalForwardODESol f univ u₀ T u →
      ∀ t ∈ Icc 0 T, χ (u t) ≤ if χ u₀ = 0 then 0 else
        (Real.exp (-2 * (-e1) * t) / χ u₀ + (b / (-e1)) * (1 - Real.exp (-2 * (-e1) * t)))⁻¹)
    (u₀ : E) : GlobalCase2Alt f χ e1 b u₀ := by
  have hrew : ∀ t : ℝ,
      Real.exp (-2 * (-e1) * t) / χ u₀ + (b / (-e1)) * (1 - Real.exp (-2 * (-e1) * t)) =
      Real.exp (2 * e1 * t) / χ u₀ + (b / e1) * (Real.exp (2 * e1 * t) - 1) := fun t ↦ by
    rw [show -2 * (-e1) * t = 2 * e1 * t by ring]; field_simp [he1.ne']; ring
  have hlocal_le : ∀ T ≥ (0 : ℝ), ∀ x : ℝ → E,
      ODE.IsLocalForwardODESol f univ u₀ T x → ∀ t ∈ Icc 0 T,
        χ (x t) ≤ χ u₀ * Real.exp (-2 * e1 * t) := fun T _ x hx t ht ↦ by
    rcases (hχ0 u₀).eq_or_lt with hy0 | hy0
    · obtain rfl : u₀ = 0 := (hχ_eq0 u₀).mp hy0.symm
      rw [ODE.eqOn_Icc_of_locallyLipschitzOn hf_lip.locallyLipschitzOn hx
        (zero_isLocalForwardODESol hf0 hx.nonneg) ht, Pi.zero_apply, ← hy0, zero_mul]
    · have hb' := hχ_bound hx t ht
      rw [ite_eq_right hy0.ne', hrew] at hb'
      exact hb'.trans (bern_case2_le_exp he1 hb hy0 ht.1)
  obtain ⟨u, hu, huniq⟩ := isGlobalForwardODESol_of_apriori_bound hf_lip hC hχ_norm u₀
    (B := χ u₀) fun T hT x hx t ht ↦ (hlocal_le T hT x hx t ht).trans
      (mul_le_of_le_one_right (hχ0 u₀) (Real.exp_le_one_iff.mpr (by nlinarith [ht.1])))
  have hbound : ∀ t ≥ (0 : ℝ), χ (u t) ≤ if χ u₀ = 0 then 0 else
      (Real.exp (2 * e1 * t) / χ u₀ + (b / e1) * (Real.exp (2 * e1 * t) - 1))⁻¹ := by
    intro t ht
    have hb' := hχ_bound (hu.restrict_Icc ht) t ⟨ht, le_rfl⟩
    by_cases hy0 : χ u₀ = 0
    · simpa only [hy0, ↓reduceIte] using hb'
    · simpa only [hy0, ↓reduceIte, hrew] using hb'
  have hexp_lim : Tendsto (fun t : ℝ ↦ χ u₀ * Real.exp (-2 * e1 * t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * e1 < 0))).const_mul (χ u₀)
  refine ⟨u, hu, huniq, hbound,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _; exact hχ0 (u t)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact hlocal_le t ht u (hu.restrict_Icc ht) t ⟨ht, le_rfl⟩

/-- Finite-time norm blow-up before a sharp horizon bound `T_bound`. -/
abbrev FiniteTimeBlowUp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (u₀ : E) (T_bound : ℝ) : Prop :=
  (¬ ∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u) ∧
  ∃ T_max > (0 : ℝ), ∃ u : ℝ → E, ODE.forwardExistenceSet f univ u₀ = Ico 0 T_max ∧
    ODE.IsForwardODESolIco f univ u₀ T_max u ∧
    Tendsto (fun t ↦ ‖u t‖) (𝓝[<] T_max) atTop ∧ T_max ≤ T_bound

private lemma chi_blowup_of_riccati {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [ProperSpace E] {f : E → E} (hf_lip : LocallyLipschitz f)
    {χ : E → ℝ} (hχ0 : ∀ u, 0 ≤ χ u) (hχ_eq0 : ∀ u, χ u = 0 ↔ u = 0) {a b : ℝ} (hb : 0 < b)
    (hχ_riccati : ∀ {T : ℝ} {u₀ : E} {x : ℝ → E}, ODE.IsLocalForwardODESol f univ u₀ T x →
      ∀ t ∈ Icc 0 T, ∃ y' : ℝ, HasDerivWithinAt (fun τ ↦ χ (x τ)) y' (Icc 0 T) t ∧
        2 * a * χ (x t) + 2 * b * (χ (x t)) ^ 2 ≤ y')
    {u₀ : E} (hu₀ : u₀ ≠ 0) (hcrit : 0 < a + b * χ u₀) :
    FiniteTimeBlowUp f u₀ (riccatiBlowUpTime a b (χ u₀)) := by
  have hy₀_pos : 0 < χ u₀ := lt_of_le_of_ne (hχ0 u₀) (Ne.symm (mt (hχ_eq0 u₀).mp hu₀))
  have hlt_ts : ∀ T ∈ ODE.forwardExistenceSet f univ u₀, T < riccatiBlowUpTime a b (χ u₀) := by
    rintro T ⟨x, hx⟩; have hy0 : 0 < χ (x 0) := by rwa [hx.apply_zero]
    have hres := riccati_not_local_sol (T := T) hb hy0 (by rw [hx.apply_zero]; exact hcrit)
      (fun t ht ↦ let ⟨_, hd, _⟩ := hχ_riccati hx t ht; hd.continuousWithinAt) (hχ_riccati hx)
    rwa [hx.apply_zero] at hres
  have hnoglob : ¬ ∃ u : ℝ → E, ODE.IsGlobalForwardODESol f univ u₀ u := fun ⟨u, hu⟩ ↦
    lt_irrefl _ (hlt_ts _ ⟨u, hu.restrict_Icc (riccatiBlowUpTime_pos hb hy₀_pos hcrit).le⟩)
  refine ⟨hnoglob, ?_⟩
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_univ
      hf_lip.locallyLipschitzOn (mem_univ u₀) with ⟨u, hu, _⟩ | ⟨T_max, hT, u, hS, hsol, _, hexit⟩
  · exact False.elim (hnoglob ⟨u, hu⟩)
  · refine ⟨T_max, hT, u, hS, hsol,
      ODE.tendsto_norm_atTop_of_compact_exit fun K hK ↦ hexit K hK (subset_univ K), ?_⟩
    rw [← show sSup (ODE.forwardExistenceSet f univ u₀) = T_max by rw [hS, csSup_Ico hT]]
    exact csSup_le ⟨0, ODE.zero_mem_forwardExistenceSet (mem_univ u₀)⟩
      fun T hTmem ↦ (hlt_ts T hTmem).le

private lemma energy_bern_ineq {N ε₁ ε₂ ε₃ c g q : ℝ} (hN : 0 < N) (hε₂ : 0 ≤ ε₂)
    (hε₃ : 0 < ε₃) (hg : 0 ≤ g) (hq : c ^ 2 ≤ q / N) :
    2 * ε₁ * c - (2 * ε₂ / N) * g - (2 * ε₃ / N) * q ≤ 2 * ε₁ * c - 2 * ε₃ * c ^ 2 := by
  have hgrad : 0 ≤ (2 * ε₂ / N) * g := mul_nonneg (by positivity) hg
  have h4 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * ε₃)
  linarith [show (2 * ε₃) * (q / N) = (2 * ε₃ / N) * q by ring]

private lemma energy_riccati_pos_diff {N ε₁ ε₂ e3 c g q : ℝ} (hN : 0 < N) (hε₂ : 0 < ε₂)
    (he3 : 0 < e3) (hg : g ≤ 4 * (N * c)) (hq : c ^ 2 ≤ q / N) :
    2 * (ε₁ - 4 * ε₂) * c + 2 * e3 * c ^ 2 ≤
      2 * ε₁ * c - (2 * ε₂ / N) * g - (2 * (-e3) / N) * q := by
  have hgrad := mul_le_mul_of_nonneg_left hg (by positivity : (0 : ℝ) ≤ 2 * ε₂ / N)
  have h4 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * e3)
  have h1 : (2 * ε₂ / N) * (4 * (N * c)) = 8 * ε₂ * c := by field_simp [hN.ne']; ring
  linarith [show (2 * e3) * (q / N) = (2 * e3 / N) * q by ring,
    show -(2 * (-e3) / N) * q = (2 * e3 / N) * q by ring]

private lemma energy_riccati_nonpos_diff {N ε₁ ε₂ e3 c g q : ℝ} (hN : 0 < N) (hε₂ : ε₂ ≤ 0)
    (he3 : 0 < e3) (hg : 0 ≤ g) (hq : c ^ 2 ≤ q / N) :
    2 * ε₁ * c + 2 * e3 * c ^ 2 ≤ 2 * ε₁ * c - (2 * ε₂ / N) * g - (2 * (-e3) / N) * q := by
  have hgrad : (2 * ε₂ / N) * g ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (by linarith) hN.le) hg
  have h4 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 * e3)
  linarith [show (2 * e3) * (q / N) = (2 * e3 / N) * q by ring,
    show -(2 * (-e3) / N) * q = (2 * e3 / N) * q by ring]

private lemma periodic_chi_bern {N : ℕ} [NeZero N] {ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (ha : ε₁ ≠ 0) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 < ε₃) {T : ℝ} {u₀ : ZMod N → ℂ} {u : ℝ → ZMod N → ℂ}
    (hu : ODE.IsLocalForwardODESol (periodicDglField N ε₁ ε₂ ε₃ κ) univ u₀ T u) :
    ∀ t ∈ Icc 0 T, periodicChiAvg N (u t) ≤ if periodicChiAvg N u₀ = 0 then 0 else
      (Real.exp (-2 * ε₁ * t) / periodicChiAvg N u₀ +
        (ε₃ / ε₁) * (1 - Real.exp (-2 * ε₁ * t)))⁻¹ :=
  chi_bern_bound_of_local (locallyLipschitz_periodicDglField N ε₁ ε₂ ε₃ κ)
    (periodicDglField_zero N ε₁ ε₂ ε₃ κ) (periodicChiAvg_nonneg N) (periodicChiAvg_eq_zero_iff N)
    ha hε₃ (fun hx _ ht ↦ ⟨_, periodicChiAvg_hasDerivWithinAt N ε₁ ε₂ ε₃ κ (hx.hasDerivWithinAt ht),
      energy_bern_ineq (Nat.cast_pos.mpr (NeZero.pos N)) hε₂ hε₃
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (periodicChiAvg_sq_le_fourth N _)⟩) hu

private lemma dirichlet_chi_bern {N : ℕ} (hN : 1 ≤ N) {ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (ha : ε₁ ≠ 0) (hε₂ : 0 ≤ ε₂) (hε₃ : 0 < ε₃) {T : ℝ} {u₀ : DirichletLattice N}
    {u : ℝ → DirichletLattice N}
    (hu : ODE.IsLocalForwardODESol (dirichletDglField N ε₁ ε₂ ε₃ κ) univ u₀ T u) :
    ∀ t ∈ Icc 0 T, dirichletChiAvg N (u t) ≤ if dirichletChiAvg N u₀ = 0 then 0 else
      (Real.exp (-2 * ε₁ * t) / dirichletChiAvg N u₀ +
        (ε₃ / ε₁) * (1 - Real.exp (-2 * ε₁ * t)))⁻¹ :=
  chi_bern_bound_of_local (locallyLipschitz_dirichletDglField N ε₁ ε₂ ε₃ κ)
    (dirichletDglField_zero N ε₁ ε₂ ε₃ κ) (dirichletChiAvg_nonneg N)
    (dirichletChiAvg_eq_zero_iff hN) ha hε₃ (fun hx _ ht ↦
      ⟨_, dirichletChiAvg_hasDerivWithinAt hN ε₁ ε₂ ε₃ κ (hx.hasDerivWithinAt ht),
        energy_bern_ineq (Nat.cast_pos.mpr hN) hε₂ hε₃
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (dirichletChiAvg_sq_le_fourth hN _)⟩) hu

/-- **Theorem FAP, Case 1 (Periodic BC)**: global existence, sharp Bernoulli bound, and
`limsup_{t → ∞} periodicChiAvg N (u t) ≤ ε₁ / ε₃` for `ε₁ > 0, ε₂ > 0, ε₃ > 0`. -/
theorem fap_case1_periodic (N : ℕ) [NeZero N] {ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : ZMod N → ℂ) :
    GlobalCase1Alt (periodicDglField N ε₁ ε₂ ε₃ κ) (periodicChiAvg N) ε₁ ε₃ u₀ :=
  chi_global_of_bern_case1 (locallyLipschitz_periodicDglField N ε₁ ε₂ ε₃ κ)
    (periodicDglField_zero N ε₁ ε₂ ε₃ κ) (periodicChiAvg_nonneg N) (periodicChiAvg_eq_zero_iff N)
    (Nat.cast_nonneg N) (norm_sq_le_mul_periodicChiAvg N) hε₁ hε₃
    (periodic_chi_bern κ hε₁.ne' hε₂.le hε₃) u₀

/-- Repaired Case 1 upper bound for `periodicChiH` (`ε₃ / h` factor for general `h > 0`, guarded
at `periodicChiH N h u₀ = 0`). -/
theorem fap_case1_periodic_chiH (N : ℕ) [NeZero N] {h ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (hh : 0 < h) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : ZMod N → ℂ) :
    ∃ u : ℝ → ZMod N → ℂ, ODE.IsGlobalForwardODESol (periodicDglField N ε₁ ε₂ ε₃ κ) univ u₀ u ∧
      (∀ t ≥ (0 : ℝ), periodicChiH N h (u t) ≤ if periodicChiH N h u₀ = 0 then 0 else
        (Real.exp (-2 * ε₁ * t) / periodicChiH N h u₀ +
          ((ε₃ / h) / ε₁) * (1 - Real.exp (-2 * ε₁ * t)))⁻¹) ∧
      Filter.limsup (fun t ↦ periodicChiH N h (u t)) atTop ≤ h * ε₁ / ε₃ := by
  obtain ⟨u, hu, huniq, hbound, hlim⟩ := fap_case1_periodic N κ hε₁ hε₂ hε₃ u₀
  have hcobnd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ periodicChiH N h (u t)) :=
    isCoboundedUnder_le_of_nonneg fun t _ ↦ by
      rw [periodicChiH_def]; exact mul_nonneg hh.le (periodicChiAvg_nonneg N (u t))
  rcases (periodicChiAvg_nonneg N u₀).eq_or_lt with hy₀0 | hy₀_pos
  · obtain rfl : u₀ = 0 := (periodicChiAvg_eq_zero_iff N u₀).mp hy₀0.symm
    have hu0 : ∀ t ≥ (0 : ℝ), u t = 0 := fun t ht ↦
      (huniq 0 (zero_isGlobalForwardODESol (periodicDglField_zero N ε₁ ε₂ ε₃ κ)) ht).symm
    have hchi0 : periodicChiH N h 0 = 0 := by rw [periodicChiH_def, ← hy₀0, mul_zero]
    refine ⟨u, hu, fun t ht ↦ ?_, Filter.limsup_le_of_le hcobnd ?_⟩
    · rw [ite_eq_left hchi0, periodicChiH_def, hu0 t ht, ← hy₀0, mul_zero]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [periodicChiH_def, hu0 t ht, ← hy₀0, mul_zero]; positivity
  · have hchi_ne : periodicChiH N h u₀ ≠ 0 := by
      rw [periodicChiH_def]; exact (mul_pos hh hy₀_pos).ne'
    refine ⟨u, hu, fun t ht ↦ ?_, ?_⟩
    · have hb' := hbound t ht
      rw [ite_eq_right hy₀_pos.ne'] at hb'
      have hb := mul_le_mul_of_nonneg_left hb' hh.le
      rw [← periodicChiH_def] at hb
      rw [ite_eq_right hchi_ne]
      refine hb.trans_eq ?_
      have hpos1 := bernoulli_denom_pos hε₃ hy₀_pos ht hε₁.ne'
      have hpos2 := bernoulli_denom_pos (div_pos hε₃ hh) (mul_pos hh hy₀_pos) ht hε₁.ne'
      rw [periodicChiH_def, ← one_div, ← one_div, mul_one_div, div_eq_div_iff hpos1.ne' hpos2.ne']
      field_simp [hh.ne', hε₁.ne', hy₀_pos.ne']
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ Filter.limsup_le_of_le hcobnd ?_
      have hc' : ε₁ / ε₃ < c / h := (lt_div_iff₀' hh).mpr (by linarith [mul_div_assoc h ε₁ ε₃])
      have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ periodicChiAvg N (u t)) :=
        ⟨max (periodicChiAvg N u₀) (ε₁ / ε₃), eventually_map.mpr
          ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
            have hb' := hbound _ ht
            rw [ite_eq_right hy₀_pos.ne'] at hb'
            exact hb'.trans (bern_case1_le_max hε₁ hε₃ hy₀_pos ht))⟩
      filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hc') hbdd] with t ht
      simp only [periodicChiH_def]; exact ((lt_div_iff₀' hh).mp ht).le

/-- **Theorem FAP, Case 1 (Dirichlet BC)**: global existence, sharp Bernoulli bound, and
`limsup_{t → ∞} dirichletChiAvg N (u t) ≤ ε₁ / ε₃` for `ε₁ > 0, ε₂ > 0, ε₃ > 0` (`N ≥ 2`). -/
theorem fap_case1_dirichlet {N : ℕ} (hN : 2 ≤ N) {ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : DirichletLattice N) :
    GlobalCase1Alt (dirichletDglField N ε₁ ε₂ ε₃ κ) (dirichletChiAvg N) ε₁ ε₃ u₀ :=
  have hN1 : 1 ≤ N := by omega
  chi_global_of_bern_case1 (locallyLipschitz_dirichletDglField N ε₁ ε₂ ε₃ κ)
    (dirichletDglField_zero N ε₁ ε₂ ε₃ κ) (dirichletChiAvg_nonneg N)
    (dirichletChiAvg_eq_zero_iff hN1) (Nat.cast_nonneg N) (norm_sq_le_mul_dirichletChiAvg hN1)
    hε₁ hε₃ (dirichlet_chi_bern hN1 κ hε₁.ne' hε₂.le hε₃) u₀

/-- Repaired Case 1 upper bound for `dirichletChiH` (`ε₃ / h` factor for general `h > 0`, guarded
at `dirichletChiH N h u₀ = 0`). -/
theorem fap_case1_dirichlet_chiH {N : ℕ} (hN : 2 ≤ N) {h ε₁ ε₂ ε₃ : ℝ} (κ : ℝ)
    (hh : 0 < h) (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : DirichletLattice N) :
    ∃ u : ℝ → DirichletLattice N,
      ODE.IsGlobalForwardODESol (dirichletDglField N ε₁ ε₂ ε₃ κ) univ u₀ u ∧
      (∀ t ≥ (0 : ℝ), dirichletChiH N h (u t) ≤ if dirichletChiH N h u₀ = 0 then 0 else
        (Real.exp (-2 * ε₁ * t) / dirichletChiH N h u₀ +
          ((ε₃ / h) / ε₁) * (1 - Real.exp (-2 * ε₁ * t)))⁻¹) ∧
      Filter.limsup (fun t ↦ dirichletChiH N h (u t)) atTop ≤ h * ε₁ / ε₃ := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨u, hu, huniq, hbound, hlim⟩ := fap_case1_dirichlet hN κ hε₁ hε₂ hε₃ u₀
  have hcobnd : IsCoboundedUnder (· ≤ ·) atTop (fun t ↦ dirichletChiH N h (u t)) :=
    isCoboundedUnder_le_of_nonneg fun t _ ↦ by
      rw [dirichletChiH_def]; exact mul_nonneg hh.le (dirichletChiAvg_nonneg N (u t))
  rcases (dirichletChiAvg_nonneg N u₀).eq_or_lt with hy₀0 | hy₀_pos
  · obtain rfl : u₀ = 0 := (dirichletChiAvg_eq_zero_iff hN1 u₀).mp hy₀0.symm
    have hu0 : ∀ t ≥ (0 : ℝ), u t = 0 := fun t ht ↦
      (huniq 0 (zero_isGlobalForwardODESol (dirichletDglField_zero N ε₁ ε₂ ε₃ κ)) ht).symm
    have hchi0 : dirichletChiH N h 0 = 0 := by rw [dirichletChiH_def, ← hy₀0, mul_zero]
    refine ⟨u, hu, fun t ht ↦ ?_, Filter.limsup_le_of_le hcobnd ?_⟩
    · rw [ite_eq_left hchi0, dirichletChiH_def, hu0 t ht, ← hy₀0, mul_zero]
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [dirichletChiH_def, hu0 t ht, ← hy₀0, mul_zero]; positivity
  · have hchi_ne : dirichletChiH N h u₀ ≠ 0 := by
      rw [dirichletChiH_def]; exact (mul_pos hh hy₀_pos).ne'
    refine ⟨u, hu, fun t ht ↦ ?_, ?_⟩
    · have hb' := hbound t ht
      rw [ite_eq_right hy₀_pos.ne'] at hb'
      have hb := mul_le_mul_of_nonneg_left hb' hh.le
      rw [← dirichletChiH_def] at hb
      rw [ite_eq_right hchi_ne]
      refine hb.trans_eq ?_
      have hpos1 := bernoulli_denom_pos hε₃ hy₀_pos ht hε₁.ne'
      have hpos2 := bernoulli_denom_pos (div_pos hε₃ hh) (mul_pos hh hy₀_pos) ht hε₁.ne'
      rw [dirichletChiH_def, ← one_div, ← one_div, mul_one_div, div_eq_div_iff hpos1.ne' hpos2.ne']
      field_simp [hh.ne', hε₁.ne', hy₀_pos.ne']
    · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ Filter.limsup_le_of_le hcobnd ?_
      have hc' : ε₁ / ε₃ < c / h := (lt_div_iff₀' hh).mpr (by linarith [mul_div_assoc h ε₁ ε₃])
      have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ dirichletChiAvg N (u t)) :=
        ⟨max (dirichletChiAvg N u₀) (ε₁ / ε₃), eventually_map.mpr
          ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ by
            have hb' := hbound _ ht
            rw [ite_eq_right hy₀_pos.ne'] at hb'
            exact hb'.trans (bern_case1_le_max hε₁ hε₃ hy₀_pos ht))⟩
      filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim.trans_lt hc') hbdd] with t ht
      simp only [dirichletChiH_def]; exact ((lt_div_iff₀' hh).mp ht).le

/-- **Theorem FAP, Case 2 (Periodic BC)**: global existence, repaired exponential decay bound,
and `lim_{t → ∞} periodicChiAvg N (u t) = 0` for `ε₁ = -e1 < 0, ε₂ > 0, ε₃ > 0`. -/
theorem fap_case2_periodic (N : ℕ) [NeZero N] {e1 ε₂ ε₃ : ℝ} (κ : ℝ)
    (he1 : 0 < e1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : ZMod N → ℂ) :
    GlobalCase2Alt (periodicDglField N (-e1) ε₂ ε₃ κ) (periodicChiAvg N) e1 ε₃ u₀ :=
  chi_global_of_bern_case2 (locallyLipschitz_periodicDglField N (-e1) ε₂ ε₃ κ)
    (periodicDglField_zero N (-e1) ε₂ ε₃ κ) (periodicChiAvg_nonneg N) (periodicChiAvg_eq_zero_iff N)
    (Nat.cast_nonneg N) (norm_sq_le_mul_periodicChiAvg N) he1 hε₃
    (periodic_chi_bern κ (by linarith) hε₂.le hε₃) u₀

/-- Repaired Case 2 exponential decay bound for `periodicChiH` (`ε₃ / h` factor for general
`h > 0`, guarded at `periodicChiH N h u₀ = 0`). -/
theorem fap_case2_periodic_chiH (N : ℕ) [NeZero N] {h e1 ε₂ ε₃ : ℝ} (κ : ℝ)
    (hh : 0 < h) (he1 : 0 < e1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : ZMod N → ℂ) :
    ∃ u : ℝ → ZMod N → ℂ,
      ODE.IsGlobalForwardODESol (periodicDglField N (-e1) ε₂ ε₃ κ) univ u₀ u ∧
      (∀ t ≥ (0 : ℝ), periodicChiH N h (u t) ≤ if periodicChiH N h u₀ = 0 then 0 else
        (Real.exp (2 * e1 * t) / periodicChiH N h u₀ +
          ((ε₃ / h) / e1) * (Real.exp (2 * e1 * t) - 1))⁻¹) ∧
      Tendsto (fun t ↦ periodicChiH N h (u t)) atTop (𝓝 0) := by
  obtain ⟨u, hu, huniq, hbound, hlim⟩ := fap_case2_periodic N κ he1 hε₂ hε₃ u₀
  refine ⟨u, hu, fun t ht ↦ ?_, by simpa [periodicChiH_def] using hlim.const_mul h⟩
  rcases (periodicChiAvg_nonneg N u₀).eq_or_lt with hy₀0 | hy₀_pos
  · obtain rfl : u₀ = 0 := (periodicChiAvg_eq_zero_iff N u₀).mp hy₀0.symm
    have hu0 : u t = 0 :=
      (huniq 0 (zero_isGlobalForwardODESol (periodicDglField_zero N (-e1) ε₂ ε₃ κ)) ht).symm
    have hchi0 : periodicChiH N h 0 = 0 := by rw [periodicChiH_def, ← hy₀0, mul_zero]
    rw [ite_eq_left hchi0, periodicChiH_def, hu0, ← hy₀0, mul_zero]
  · have hchi_ne : periodicChiH N h u₀ ≠ 0 := by
      rw [periodicChiH_def]; exact (mul_pos hh hy₀_pos).ne'
    have hb' := hbound t ht
    rw [ite_eq_right hy₀_pos.ne'] at hb'
    have hb := mul_le_mul_of_nonneg_left hb' hh.le
    rw [← periodicChiH_def] at hb
    rw [ite_eq_right hchi_ne]
    refine hb.trans_eq ?_
    have hpos1 : 0 < Real.exp (2 * e1 * t) / periodicChiAvg N u₀ +
        (ε₃ / e1) * (Real.exp (2 * e1 * t) - 1) :=
      add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos _) hy₀_pos)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))))
    have hpos2 : 0 < Real.exp (2 * e1 * t) / (h * periodicChiAvg N u₀) +
        ((ε₃ / h) / e1) * (Real.exp (2 * e1 * t) - 1) :=
      add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos _) (mul_pos hh hy₀_pos))
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))))
    rw [periodicChiH_def, ← one_div, ← one_div, mul_one_div, div_eq_div_iff hpos1.ne' hpos2.ne']
    field_simp [hh.ne', he1.ne', hy₀_pos.ne']

/-- **Theorem FAP, Case 2 (Dirichlet BC)**: global existence, repaired exponential decay bound,
and `lim_{t → ∞} dirichletChiAvg N (u t) = 0` for `ε₁ = -e1 < 0, ε₂ > 0, ε₃ > 0` (`N ≥ 2`). -/
theorem fap_case2_dirichlet {N : ℕ} (hN : 2 ≤ N) {e1 ε₂ ε₃ : ℝ} (κ : ℝ)
    (he1 : 0 < e1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : DirichletLattice N) :
    GlobalCase2Alt (dirichletDglField N (-e1) ε₂ ε₃ κ) (dirichletChiAvg N) e1 ε₃ u₀ :=
  have hN1 : 1 ≤ N := by omega
  chi_global_of_bern_case2 (locallyLipschitz_dirichletDglField N (-e1) ε₂ ε₃ κ)
    (dirichletDglField_zero N (-e1) ε₂ ε₃ κ) (dirichletChiAvg_nonneg N)
    (dirichletChiAvg_eq_zero_iff hN1) (Nat.cast_nonneg N) (norm_sq_le_mul_dirichletChiAvg hN1)
    he1 hε₃ (dirichlet_chi_bern hN1 κ (by linarith) hε₂.le hε₃) u₀

/-- Repaired Case 2 exponential decay bound for `dirichletChiH` (`ε₃ / h` factor for general
`h > 0`, guarded at `dirichletChiH N h u₀ = 0`). -/
theorem fap_case2_dirichlet_chiH {N : ℕ} (hN : 2 ≤ N) {h e1 ε₂ ε₃ : ℝ} (κ : ℝ)
    (hh : 0 < h) (he1 : 0 < e1) (hε₂ : 0 < ε₂) (hε₃ : 0 < ε₃) (u₀ : DirichletLattice N) :
    ∃ u : ℝ → DirichletLattice N,
      ODE.IsGlobalForwardODESol (dirichletDglField N (-e1) ε₂ ε₃ κ) univ u₀ u ∧
      (∀ t ≥ (0 : ℝ), dirichletChiH N h (u t) ≤ if dirichletChiH N h u₀ = 0 then 0 else
        (Real.exp (2 * e1 * t) / dirichletChiH N h u₀ +
          ((ε₃ / h) / e1) * (Real.exp (2 * e1 * t) - 1))⁻¹) ∧
      Tendsto (fun t ↦ dirichletChiH N h (u t)) atTop (𝓝 0) := by
  have hN1 : 1 ≤ N := by omega
  obtain ⟨u, hu, huniq, hbound, hlim⟩ := fap_case2_dirichlet hN κ he1 hε₂ hε₃ u₀
  refine ⟨u, hu, fun t ht ↦ ?_, by simpa [dirichletChiH_def] using hlim.const_mul h⟩
  rcases (dirichletChiAvg_nonneg N u₀).eq_or_lt with hy₀0 | hy₀_pos
  · obtain rfl : u₀ = 0 := (dirichletChiAvg_eq_zero_iff hN1 u₀).mp hy₀0.symm
    have hu0 : u t = 0 :=
      (huniq 0 (zero_isGlobalForwardODESol (dirichletDglField_zero N (-e1) ε₂ ε₃ κ)) ht).symm
    have hchi0 : dirichletChiH N h 0 = 0 := by rw [dirichletChiH_def, ← hy₀0, mul_zero]
    rw [ite_eq_left hchi0, dirichletChiH_def, hu0, ← hy₀0, mul_zero]
  · have hchi_ne : dirichletChiH N h u₀ ≠ 0 := by
      rw [dirichletChiH_def]; exact (mul_pos hh hy₀_pos).ne'
    have hb' := hbound t ht
    rw [ite_eq_right hy₀_pos.ne'] at hb'
    have hb := mul_le_mul_of_nonneg_left hb' hh.le
    rw [← dirichletChiH_def] at hb
    rw [ite_eq_right hchi_ne]
    refine hb.trans_eq ?_
    have hpos1 : 0 < Real.exp (2 * e1 * t) / dirichletChiAvg N u₀ +
        (ε₃ / e1) * (Real.exp (2 * e1 * t) - 1) :=
      add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos _) hy₀_pos)
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))))
    have hpos2 : 0 < Real.exp (2 * e1 * t) / (h * dirichletChiAvg N u₀) +
        ((ε₃ / h) / e1) * (Real.exp (2 * e1 * t) - 1) :=
      add_pos_of_pos_of_nonneg (div_pos (Real.exp_pos _) (mul_pos hh hy₀_pos))
        (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))))
    rw [dirichletChiH_def, ← one_div, ← one_div, mul_one_div, div_eq_div_iff hpos1.ne' hpos2.ne']
    field_simp [hh.ne', he1.ne', hy₀_pos.ne']

/-- **Theorem FAP, Case 3 (Periodic BC)**: finite-time norm collapse and sharp horizon bound
`T_max ≤ riccatiBlowUpTime (ε₁ - 4 * ε₂) e3 (periodicChiAvg N u₀)`. -/
theorem fap_case3_periodic (N : ℕ) [NeZero N] {ε₁ ε₂ e3 : ℝ} (κ : ℝ)
    (hε₂ : 0 < ε₂) (he3 : 0 < e3) {u₀ : ZMod N → ℂ} (hu₀ : u₀ ≠ 0)
    (hcrit : 4 * ε₂ - e3 * periodicChiAvg N u₀ < ε₁) :
    FiniteTimeBlowUp (periodicDglField N ε₁ ε₂ (-e3) κ) u₀
      (riccatiBlowUpTime (ε₁ - 4 * ε₂) e3 (periodicChiAvg N u₀)) :=
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  chi_blowup_of_riccati (locallyLipschitz_periodicDglField N ε₁ ε₂ (-e3) κ)
    (periodicChiAvg_nonneg N) (periodicChiAvg_eq_zero_iff N) he3
    (fun hx _ ht ↦ ⟨_, periodicChiAvg_hasDerivWithinAt N ε₁ ε₂ (-e3) κ (hx.hasDerivWithinAt ht),
      energy_riccati_pos_diff hNpos hε₂ he3
        ((periodic_sum_diff_sq_le N _).trans_eq (by rw [periodicChiAvg_def,
          mul_div_cancel₀ _ hNpos.ne'])) (periodicChiAvg_sq_le_fourth N _)⟩) hu₀ (by linarith)

/-- **Theorem FAP, Case 3 (Dirichlet BC)**: finite-time norm collapse and sharp horizon bound
`T_max ≤ riccatiBlowUpTime (ε₁ - 4 * ε₂) e3 (dirichletChiAvg N u₀)`. -/
theorem fap_case3_dirichlet {N : ℕ} (hN : 2 ≤ N) {ε₁ ε₂ e3 : ℝ} (κ : ℝ)
    (hε₂ : 0 < ε₂) (he3 : 0 < e3) {u₀ : DirichletLattice N} (hu₀ : u₀ ≠ 0)
    (hcrit : 4 * ε₂ - e3 * dirichletChiAvg N u₀ < ε₁) :
    FiniteTimeBlowUp (dirichletDglField N ε₁ ε₂ (-e3) κ) u₀
      (riccatiBlowUpTime (ε₁ - 4 * ε₂) e3 (dirichletChiAvg N u₀)) :=
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  chi_blowup_of_riccati (locallyLipschitz_dirichletDglField N ε₁ ε₂ (-e3) κ)
    (dirichletChiAvg_nonneg N) (dirichletChiAvg_eq_zero_iff hN1) he3
    (fun hx _ ht ↦ ⟨_, dirichletChiAvg_hasDerivWithinAt hN1 ε₁ ε₂ (-e3) κ (hx.hasDerivWithinAt ht),
      energy_riccati_pos_diff hNpos hε₂ he3
        ((dirichlet_sum_diff_sq_le N _).trans_eq (by rw [dirichletChiAvg_def,
          mul_div_cancel₀ _ hNpos.ne'])) (dirichletChiAvg_sq_le_fourth hN1 _)⟩) hu₀ (by linarith)

/-- Non-positive diffusion (`ε₂ ≤ 0`) finite-time collapse bound for periodic BC. -/
theorem enes_blowup_periodic (N : ℕ) [NeZero N] {ε₁ ε₂ e3 : ℝ} (κ : ℝ)
    (hε₂ : ε₂ ≤ 0) (he3 : 0 < e3) {u₀ : ZMod N → ℂ} (hu₀ : u₀ ≠ 0)
    (hcrit : -e3 * periodicChiAvg N u₀ < ε₁) :
    FiniteTimeBlowUp (periodicDglField N ε₁ ε₂ (-e3) κ) u₀
      (riccatiBlowUpTime ε₁ e3 (periodicChiAvg N u₀)) :=
  chi_blowup_of_riccati (locallyLipschitz_periodicDglField N ε₁ ε₂ (-e3) κ)
    (periodicChiAvg_nonneg N) (periodicChiAvg_eq_zero_iff N) he3
    (fun hx _ ht ↦ ⟨_, periodicChiAvg_hasDerivWithinAt N ε₁ ε₂ (-e3) κ (hx.hasDerivWithinAt ht),
      energy_riccati_nonpos_diff (Nat.cast_pos.mpr (NeZero.pos N)) hε₂ he3
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (periodicChiAvg_sq_le_fourth N _)⟩)
    hu₀ (by linarith)

/-- Non-positive diffusion (`ε₂ ≤ 0`) finite-time collapse bound for Dirichlet BC. -/
theorem enes_blowup_dirichlet {N : ℕ} (hN : 2 ≤ N) {ε₁ ε₂ e3 : ℝ} (κ : ℝ)
    (hε₂ : ε₂ ≤ 0) (he3 : 0 < e3) {u₀ : DirichletLattice N} (hu₀ : u₀ ≠ 0)
    (hcrit : -e3 * dirichletChiAvg N u₀ < ε₁) :
    FiniteTimeBlowUp (dirichletDglField N ε₁ ε₂ (-e3) κ) u₀
      (riccatiBlowUpTime ε₁ e3 (dirichletChiAvg N u₀)) :=
  have hN1 : 1 ≤ N := by omega
  chi_blowup_of_riccati (locallyLipschitz_dirichletDglField N ε₁ ε₂ (-e3) κ)
    (dirichletChiAvg_nonneg N) (dirichletChiAvg_eq_zero_iff hN1) he3
    (fun hx _ ht ↦ ⟨_, dirichletChiAvg_hasDerivWithinAt hN1 ε₁ ε₂ (-e3) κ (hx.hasDerivWithinAt ht),
      energy_riccati_nonpos_diff (Nat.cast_pos.mpr hN1) hε₂ he3
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (dirichletChiAvg_sq_le_fourth hN1 _)⟩)
    hu₀ (by linarith)

end FiniteLatticeAsymptotics

end

end Papers.arxiv_2303_02383
