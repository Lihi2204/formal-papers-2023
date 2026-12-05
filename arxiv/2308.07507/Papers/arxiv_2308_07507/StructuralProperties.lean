module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Joachim Arts,
   "Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and
   Learning", arXiv:2308.07507, https://arxiv.org/abs/2308.07507. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MonotoneCoupling
public import Papers.arxiv_2308_07507.Model
public import TauCeti.Order.Lattice.Submodular

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv

/-!
# Structural Properties of the HJB Value Function and Optimal Production Policy

Formalization of structural properties of the optimal value function $J^*_\lambda(x, t)$ and
monotone optimal condition-based production policies, proved directly from the global $C^1$ HJB
ODE solution `hjbValue` defined in `Papers.arxiv-2308.07507.Model`: monotonicity, discrete
`x`-concavity, `t`-concavity, submodularity preservation, scaled `(x, λ)` submodularity, and Topkis
monotonicity of extremal optimal production rate selectors.

## Main declarations

- `Papers.arxiv_2308_07507.hjbDelta_nonneg`,
  `Papers.arxiv_2308_07507.hjbValue_antitone_x`,
  `Papers.arxiv_2308_07507.hjbValue_monotone_t`,
  `Papers.arxiv_2308_07507.hjbValue_antitone_lam`.
- `Papers.arxiv_2308_07507.hjbDelta2_nonpos`,
  `Papers.arxiv_2308_07507.hjbValue_discreteConcave_x`.
- `Papers.arxiv_2308_07507.hjbDelta_monotoneOn_t`.
- `Papers.arxiv_2308_07507.hjbValue_concaveOn_t`.
- `Papers.arxiv_2308_07507.IsSubmodular2On`,
  `Papers.arxiv_2308_07507.IsSubmodular2`,
  `Papers.arxiv_2308_07507.isSubmodular2_iff_tauCeti`,
  `Papers.arxiv_2308_07507.isSubmodular2On_mul_right`.
- `Papers.arxiv_2308_07507.isSubmodular2On_expect_add`.
- `Papers.arxiv_2308_07507.scaledHjbDelta_monotoneOn_lam`,
  `Papers.arxiv_2308_07507.scaledHjbValue_submodular`.
- `Papers.arxiv_2308_07507.optRateMin_antitone_x`,
  `Papers.arxiv_2308_07507.optRateMin_antitoneOn_t`,
  `Papers.arxiv_2308_07507.optRateMin_antitoneOn_lam`, and `optRateMax_*`.

## Source correspondence

- `\label{lemmaIncreasing}`,
  `\label{optPolicy}` in `settings.tex` (lines 317–376, 879–1135).

## Formalization Notes

- Value monotonicity and discrete `x`-concavity require $r(0) = 0$ (under the relaxed assumption
  $r(0) < 0$, both can fail; see `ErrataAndWitnesses.lean`).
- Unweighted submodularity of $J^*_\lambda(x, t)$ in $(x, \lambda)$ does not hold in general; what
  holds unconditionally for $r(0) = 0$ and drives optimal policy monotonicity in $\lambda$ is
  submodularity of the scaled value $\lambda J^*_\lambda(x, t)$ in $(x, \lambda)$
  (`scaledHjbValue_submodular`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2308_07507

section ODEComparisonHelpers

/-- If `u : ℝ → ℝ` is continuous and has derivative `du s` everywhere with `u 0 ≤ 0` and
`du s ≤ 0` whenever `0 < s` and `0 < u s`, then `u t ≤ 0` for all `t ≥ 0`. -/
private lemma nonpos_of_hasDerivAt_nonpos_on_pos {u du : ℝ → ℝ}
    (hu_cont : Continuous u) (hu_deriv : ∀ t, HasDerivAt u (du t) t)
    (hu0 : u 0 ≤ 0) (hderiv : ∀ s > 0, 0 < u s → du s ≤ 0) {t : ℝ} (ht : 0 ≤ t) :
    u t ≤ 0 := by
  by_contra! hpos
  let Z : Set ℝ := {s ∈ Icc 0 t | u s ≤ 0}
  have hZ_ne : Z.Nonempty := ⟨0, ⟨le_rfl, ht⟩, hu0⟩
  have hZ_cl : IsClosed Z :=
    hu_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hZ_bdd : BddAbove Z := ⟨t, fun _ h ↦ h.1.2⟩
  let s₀ : ℝ := sSup Z
  have hs₀_mem : s₀ ∈ Z := hZ_cl.csSup_mem hZ_ne hZ_bdd
  have hs₀_lt : s₀ < t := by
    rcases hs₀_mem.1.2.eq_or_lt with heq | hlt
    · have : u t ≤ 0 := heq ▸ hs₀_mem.2
      linarith
    · exact hlt
  have hs₀_u : u s₀ ≤ 0 := hs₀_mem.2
  have hu_pos_gt : ∀ w ∈ Ioc s₀ t, 0 < u w := by
    intro w hw
    by_contra! hwle
    have hwZ : w ∈ Z := ⟨⟨hs₀_mem.1.1.trans hw.1.le, hw.2⟩, hwle⟩
    exact (le_csSup hZ_bdd hwZ).not_gt hw.1
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope u du hs₀_lt
    (hu_cont.continuousOn.mono (Icc_subset_Icc hs₀_mem.1.1 le_rfl))
    (fun w _ ↦ hu_deriv w)
  have hc_pos : 0 < c := hs₀_mem.1.1.trans_lt hc_mem.1
  have huc_pos : 0 < u c := hu_pos_gt c ⟨hc_mem.1, hc_mem.2.le⟩
  have hdc_le : du c ≤ 0 := hderiv c hc_pos huc_pos
  have hslope_pos : 0 < (u t - u s₀) / (t - s₀) :=
    div_pos (by linarith) (sub_pos.mpr hs₀_lt)
  linarith

private lemma hjbHam_eq_one (r f : ℝ → ℝ) (sBar lam d : ℝ) :
    hjbHam r f sBar lam d = hjbHam r f sBar 1 (lam * d) := by
  simp only [hjbHam_def]
  congr 1; ext v; simp only [Set.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by simp only [hjbStage_def, one_mul]; ring⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, by simp only [hjbStage_def, one_mul]; ring⟩

end ODEComparisonHelpers

section FirstOrderMonotonicity

/-- Nonnegativity of `hjbDelta`: under `P.r 0 = 0`, `lam ≥ 0`, and `t ≥ 0`, we have
`0 ≤ hjbDelta P hA lam x t` for every `x : ℕ`. -/
theorem hjbDelta_nonneg {P : SystemParams} (hA : IsAssumptionOne P) (hC : IsCostAssumptions P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ hjbDelta P hA lam x t := by
  have hstep : ∀ k : ℕ, k ≤ P.xi → ∀ s ≥ 0, 0 ≤ hjbDelta P hA lam (P.xi - k) s := by
    intro k
    induction k with
    | zero =>
        intro _ s _
        simp only [Nat.sub_zero, hjbDelta_def, hjbValue_top P hA lam le_rfl,
          hjbValue_top P hA lam (Nat.le_succ P.xi), sub_self, le_rfl]
    | succ k ih =>
        intro hk s hs
        have hxm : P.xi - (k + 1) < P.xi := by omega
        have hxm1 : P.xi - (k + 1) + 1 = P.xi - k := by omega
        let u : ℝ → ℝ := fun τ ↦ -hjbDelta P hA lam (P.xi - (k + 1)) τ
        let du : ℝ → ℝ := fun τ ↦
          -((if P.xi - (k + 1) < P.xi then
              hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - (k + 1)) τ) else 0) -
            (if P.xi - (k + 1) + 1 < P.xi then
              hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - (k + 1) + 1) τ) else 0))
        have hu_cont : Continuous u := (continuous_hjbDelta P hA lam _).neg
        have hu_deriv : ∀ τ, HasDerivAt u (du τ) τ := fun τ ↦
          (hasDerivAt_hjbDelta P hA lam (P.xi - (k + 1)) τ).neg
        have hu0 : u 0 ≤ 0 := by
          simp only [u, hjbDelta_def, hjbValue_zero P hA lam hxm.le,
            hjbValue_zero P hA lam (Nat.succ_le_of_lt hxm), neg_sub_neg, Left.neg_nonpos_iff]
          have hmono := hC.mono (Nat.le_succ _) (Nat.succ_le_of_lt hxm)
          linarith
        have hderiv : ∀ τ > 0, 0 < u τ → du τ ≤ 0 := fun τ hτ hpos ↦ by
          have hneg_d : hjbDelta P hA lam (P.xi - (k + 1)) τ < 0 := by
            dsimp only [u] at hpos; linarith
          have hanti := antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
            (fun r hr ↦ hA.f_nonneg hr) hlam
          dsimp only [du]
          rw [ite_eq_left hxm]
          by_cases hx1 : P.xi - (k + 1) + 1 < P.xi
          · rw [ite_eq_left hx1]
            have hnext_nn : 0 ≤ hjbDelta P hA lam (P.xi - (k + 1) + 1) τ := by
              rw [hxm1]; exact ih (by omega) τ hτ.le
            have hle := hanti (hneg_d.le.trans hnext_nn)
            linarith
          · rw [ite_eq_right hx1, sub_zero, neg_nonpos, ← hr0]
            exact r_zero_le_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f hA.f_zero
              lam _
        have hres := nonpos_of_hasDerivAt_nonpos_on_pos hu_cont hu_deriv hu0 hderiv hs
        dsimp only [u] at hres
        linarith
  by_cases hx : x ≤ P.xi
  · simpa [Nat.sub_sub_self hx] using hstep (P.xi - x) (Nat.sub_le _ _) t ht
  · have hge : P.xi ≤ x := by omega
    simp only [hjbDelta_def, hjbValue_top P hA lam hge,
      hjbValue_top P hA lam (hge.trans (Nat.le_succ x)), sub_self, le_rfl]

/-- Antitonicity of `hjbValue` in deterioration level `x`: when `P.r 0 = 0`, `lam ≥ 0`, and
`t ≥ 0`, `x ↦ hjbValue P hA lam x t` is antitone. -/
theorem hjbValue_antitone_x {P : SystemParams} (hA : IsAssumptionOne P) (hC : IsCostAssumptions P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun x : ℕ ↦ hjbValue P hA lam x t) :=
  antitone_nat_of_succ_le fun x ↦ by
    have hnn := hjbDelta_nonneg hA hC hr0 hlam x ht
    rw [hjbDelta_def] at hnn
    linarith

/-- Monotonicity of `hjbValue` in remaining time `t`: when `P.r 0 = 0`,
`t ↦ hjbValue P hA lam x t` is monotone on `ℝ` (and hence on `[0, ∞)`). -/
theorem hjbValue_monotone_t {P : SystemParams} (hA : IsAssumptionOne P) (hr0 : P.r 0 = 0)
    (lam : ℝ) (x : ℕ) :
    Monotone (fun t : ℝ ↦ hjbValue P hA lam x t) := by
  refine monotone_of_deriv_nonneg (fun t ↦ (hasDerivAt_hjbValue P hA lam x t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_hjbValue P hA lam x t).deriv]
  split_ifs
  · rw [← hr0]
    exact r_zero_le_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f hA.f_zero lam _
  · exact le_rfl

/-- Antitonicity of `hjbValue` in base rate `lam ≥ 0`: when `P.r 0 = 0` and `t ≥ 0`,
`0 ≤ lam₁ ≤ lam₂` implies `hjbValue P hA lam₂ x t ≤ hjbValue P hA lam₁ x t`. -/
theorem hjbValue_antitone_lam {P : SystemParams} (hA : IsAssumptionOne P) (hC : IsCostAssumptions P)
    (hr0 : P.r 0 = 0) (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun lam ↦ hjbValue P hA lam x t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  have hstep : ∀ k : ℕ, k ≤ P.xi → ∀ s ≥ 0,
      hjbValue P hA lam₂ (P.xi - k) s ≤ hjbValue P hA lam₁ (P.xi - k) s := by
    intro k
    induction k with
    | zero =>
        intro _ s _
        simp only [Nat.sub_zero, hjbValue_top P hA lam₂ le_rfl, hjbValue_top P hA lam₁ le_rfl,
          le_rfl]
    | succ k ih =>
        intro hk s hs
        have hxm : P.xi - (k + 1) < P.xi := by omega
        have hxm1 : P.xi - (k + 1) + 1 = P.xi - k := by omega
        let u : ℝ → ℝ := fun τ ↦
          hjbValue P hA lam₂ (P.xi - (k + 1)) τ - hjbValue P hA lam₁ (P.xi - (k + 1)) τ
        let du : ℝ → ℝ := fun τ ↦
          hjbHam P.r P.f P.sBar lam₂ (hjbDelta P hA lam₂ (P.xi - (k + 1)) τ) -
            hjbHam P.r P.f P.sBar lam₁ (hjbDelta P hA lam₁ (P.xi - (k + 1)) τ)
        have hu_cont : Continuous u :=
          (continuous_hjbValue P hA lam₂ _).sub (continuous_hjbValue P hA lam₁ _)
        have hu_deriv : ∀ τ, HasDerivAt u (du τ) τ := fun τ ↦ by
          have h2 := hasDerivAt_hjbValue P hA lam₂ (P.xi - (k + 1)) τ
          have h1 := hasDerivAt_hjbValue P hA lam₁ (P.xi - (k + 1)) τ
          rw [ite_eq_left hxm] at h2 h1
          exact h2.sub h1
        have hu0 : u 0 ≤ 0 := by
          simp only [u, hjbValue_zero P hA lam₂ hxm.le, hjbValue_zero P hA lam₁ hxm.le, sub_self,
            le_rfl]
        have hderiv : ∀ τ > 0, 0 < u τ → du τ ≤ 0 := fun τ hτ hpos ↦ by
          have hnext : hjbValue P hA lam₂ (P.xi - (k + 1) + 1) τ ≤
              hjbValue P hA lam₁ (P.xi - (k + 1) + 1) τ := by
            rw [hxm1]; exact ih (by omega) τ hτ.le
          have hcur : hjbValue P hA lam₁ (P.xi - (k + 1)) τ <
              hjbValue P hA lam₂ (P.xi - (k + 1)) τ := by
            dsimp only [u] at hpos; linarith
          have hd_le : hjbDelta P hA lam₁ (P.xi - (k + 1)) τ ≤
              hjbDelta P hA lam₂ (P.xi - (k + 1)) τ := by
            simp only [hjbDelta_def]; linarith
          have hd1_nn : 0 ≤ hjbDelta P hA lam₁ (P.xi - (k + 1)) τ :=
            hjbDelta_nonneg hA hC hr0 hlam₁ _ hτ.le
          have hmul_le : lam₁ * hjbDelta P hA lam₁ (P.xi - (k + 1)) τ ≤
              lam₂ * hjbDelta P hA lam₂ (P.xi - (k + 1)) τ :=
            mul_le_mul hlam hd_le hd1_nn (hlam₁.trans hlam)
          have hanti1 := antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
            (fun r hr ↦ hA.f_nonneg hr) zero_le_one
          dsimp only [du]
          rw [hjbHam_eq_one, hjbHam_eq_one (lam := lam₁)]
          linarith [hanti1 hmul_le]
        have hres := nonpos_of_hasDerivAt_nonpos_on_pos hu_cont hu_deriv hu0 hderiv hs
        dsimp only [u] at hres
        linarith
  by_cases hx : x ≤ P.xi
  · simpa [Nat.sub_sub_self hx] using hstep (P.xi - x) (Nat.sub_le _ _) t ht
  · have hge : P.xi ≤ x := by omega
    simp only [hjbValue_top P hA lam₂ hge, hjbValue_top P hA lam₁ hge, le_rfl]

end FirstOrderMonotonicity

section HigherOrderProperties

/-- Discrete concavity of `hjbValue` in deterioration level `x`: when `P.r 0 = 0`, `lam ≥ 0`,
`t ≥ 0`, and `x + 2 ≤ P.xi`, we have `hjbDelta2 P hA lam x t ≤ 0`. -/
theorem hjbDelta2_nonpos {P : SystemParams} (hA : IsAssumptionOne P) (hC : IsCostAssumptions P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {x : ℕ} (hx : x + 2 ≤ P.xi)
    {t : ℝ} (ht : 0 ≤ t) :
    hjbDelta2 P hA lam x t ≤ 0 := by
  have hstep : ∀ m : ℕ, m + 2 ≤ P.xi → ∀ s ≥ 0,
      hjbDelta2 P hA lam (P.xi - 2 - m) s ≤ 0 := by
    intro m
    induction m with
    | zero =>
        intro hm s hs
        have hx2 : P.xi - 2 - 0 + 2 = P.xi := by omega
        have hx1 : P.xi - 2 - 0 + 1 < P.xi := by omega
        have hx0 : P.xi - 2 - 0 < P.xi := by omega
        let u : ℝ → ℝ := fun τ ↦ hjbDelta2 P hA lam (P.xi - 2 - 0) τ
        let du : ℝ → ℝ := fun τ ↦
          (hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - 0) τ) -
            hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - 0 + 1) τ)) -
          hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - 0 + 1) τ)
        have hu_cont : Continuous u := continuous_hjbDelta2 P hA lam _
        have hu_deriv : ∀ τ, HasDerivAt u (du τ) τ := fun τ ↦ by
          have hd0 := hasDerivAt_hjbDelta P hA lam (P.xi - 2 - 0) τ
          have hd1 := hasDerivAt_hjbDelta P hA lam (P.xi - 2 - 0 + 1) τ
          rw [ite_eq_left hx0, ite_eq_left hx1] at hd0
          rw [ite_eq_left hx1, ite_eq_right (by omega : ¬(P.xi - 2 - 0 + 1 + 1 < P.xi)),
            sub_zero] at hd1
          exact hd0.sub hd1
        have hu0 : u 0 ≤ 0 := by
          simp only [u, hjbDelta2_def, hjbDelta_def,
            hjbValue_zero P hA lam (by omega : P.xi - 2 - 0 ≤ P.xi),
            hjbValue_zero P hA lam (by omega : P.xi - 2 - 0 + 1 ≤ P.xi),
            hjbValue_zero P hA lam (by omega : P.xi - 2 - 0 + 2 ≤ P.xi)]
          have hconv := hC.convex (x := P.xi - 2 - 0) (by omega)
          linarith
        have hderiv : ∀ τ > 0, 0 < u τ → du τ ≤ 0 := fun τ _ hpos ↦ by
          let s₀ := optRateMin P hA lam (P.xi - 2 - 0) τ
          have hs₀_mem : s₀ ∈ Icc 0 P.sBar := optRateMin_mem_Icc P hA lam _ τ
          have hmax0 := hjbHam_eq_stage_optRateMin P hA lam hx0 τ
          have hle1 := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam
            (hjbDelta P hA lam (P.xi - 2 - 0 + 1) τ) hs₀_mem
          have hr_nonneg : 0 ≤ hjbHam P.r P.f P.sBar lam
              (hjbDelta P hA lam (P.xi - 2 - 0 + 1) τ) := by
            rw [← hr0]
            exact r_zero_le_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f hA.f_zero
              lam _
          have hmul_nonpos : -(lam * P.f s₀ * u τ) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam (hA.f_nonneg hs₀_mem)) hpos.le)
          simp only [hjbStage_def] at hmax0 hle1
          dsimp only [u, du, hjbDelta2_def] at hmul_nonpos ⊢
          linarith
        exact nonpos_of_hasDerivAt_nonpos_on_pos hu_cont hu_deriv hu0 hderiv hs
    | succ m ih =>
        intro hm s hs
        have hx2 : P.xi - 2 - (m + 1) + 2 < P.xi := by omega
        have hx1 : P.xi - 2 - (m + 1) + 1 < P.xi := by omega
        have hx0 : P.xi - 2 - (m + 1) < P.xi := by omega
        have hshift : P.xi - 2 - (m + 1) + 1 = P.xi - 2 - m := by omega
        let u : ℝ → ℝ := fun τ ↦ hjbDelta2 P hA lam (P.xi - 2 - (m + 1)) τ
        let du : ℝ → ℝ := fun τ ↦
          (hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - (m + 1)) τ) -
            hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - (m + 1) + 1) τ)) -
          (hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - (m + 1) + 1) τ) -
            hjbHam P.r P.f P.sBar lam (hjbDelta P hA lam (P.xi - 2 - (m + 1) + 2) τ))
        have hu_cont : Continuous u := continuous_hjbDelta2 P hA lam _
        have hu_deriv : ∀ τ, HasDerivAt u (du τ) τ := fun τ ↦ by
          have hd0 := hasDerivAt_hjbDelta P hA lam (P.xi - 2 - (m + 1)) τ
          have hd1 := hasDerivAt_hjbDelta P hA lam (P.xi - 2 - (m + 1) + 1) τ
          rw [ite_eq_left hx0, ite_eq_left hx1] at hd0
          rw [ite_eq_left hx1, ite_eq_left hx2] at hd1
          exact hd0.sub hd1
        have hu0 : u 0 ≤ 0 := by
          simp only [u, hjbDelta2_def, hjbDelta_def,
            hjbValue_zero P hA lam (by omega : P.xi - 2 - (m + 1) ≤ P.xi),
            hjbValue_zero P hA lam (by omega : P.xi - 2 - (m + 1) + 1 ≤ P.xi),
            hjbValue_zero P hA lam (by omega : P.xi - 2 - (m + 1) + 2 ≤ P.xi)]
          have hconv := hC.convex (x := P.xi - 2 - (m + 1)) (by omega)
          linarith
        have hderiv : ∀ τ > 0, 0 < u τ → du τ ≤ 0 := fun τ hτ hpos ↦ by
          let s₀ := optRateMin P hA lam (P.xi - 2 - (m + 1)) τ
          have hs₀_mem : s₀ ∈ Icc 0 P.sBar := optRateMin_mem_Icc P hA lam _ τ
          have hmax0 := hjbHam_eq_stage_optRateMin P hA lam hx0 τ
          have hle1 := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam
            (hjbDelta P hA lam (P.xi - 2 - (m + 1) + 1) τ) hs₀_mem
          let s₂ := optRateMin P hA lam (P.xi - 2 - (m + 1) + 2) τ
          have hs₂_mem : s₂ ∈ Icc 0 P.sBar := optRateMin_mem_Icc P hA lam _ τ
          have hmax2 := hjbHam_eq_stage_optRateMin P hA lam hx2 τ
          have hle1' := hjbStage_le_hjbHam hA.continuousOn_r hA.continuousOn_f lam
            (hjbDelta P hA lam (P.xi - 2 - (m + 1) + 1) τ) hs₂_mem
          have hih : hjbDelta2 P hA lam (P.xi - 2 - (m + 1) + 1) τ ≤ 0 := by
            rw [hshift]
            exact ih (by omega) τ hτ.le
          have hmul0_nonpos : -(lam * P.f s₀ * u τ) ≤ 0 :=
            neg_nonpos.mpr (mul_nonneg (mul_nonneg hlam (hA.f_nonneg hs₀_mem)) hpos.le)
          have hmul2_nonneg : 0 ≤ -(lam * P.f s₂ *
              hjbDelta2 P hA lam (P.xi - 2 - (m + 1) + 1) τ) := by
            rw [neg_nonneg]
            exact mul_nonpos_of_nonneg_of_nonpos
              (mul_nonneg hlam (hA.f_nonneg hs₂_mem)) hih
          simp only [hjbStage_def] at hmax0 hle1 hmax2 hle1'
          dsimp only [u, du, hjbDelta2_def] at hmul0_nonpos ⊢
          rw [hjbDelta2_def] at hmul2_nonneg
          linarith
        exact nonpos_of_hasDerivAt_nonpos_on_pos hu_cont hu_deriv hu0 hderiv hs
  have hreidx : P.xi - 2 - (P.xi - 2 - x) = x := by omega
  simpa only [hreidx] using hstep (P.xi - 2 - x) (by omega) t ht

/-- Discrete concavity of `hjbValue` in `x`: when `P.r 0 = 0`, `lam ≥ 0`, `t ≥ 0`, and
`x + 2 ≤ P.xi`,
`hjbValue P hA lam x t + hjbValue P hA lam (x + 2) t ≤ 2 * hjbValue P hA lam (x + 1) t`. -/
theorem hjbValue_discreteConcave_x {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {x : ℕ} (hx : x + 2 ≤ P.xi) {t : ℝ} (ht : 0 ≤ t) :
    hjbValue P hA lam x t + hjbValue P hA lam (x + 2) t ≤ 2 * hjbValue P hA lam (x + 1) t := by
  have h := hjbDelta2_nonpos hA hC hr0 hlam hx ht
  simp only [hjbDelta2_def, hjbDelta_def] at h
  linarith

/-- Monotonicity of `hjbDelta` on `{x | x < P.xi}` induced by `hjbDelta2_nonpos`. -/
theorem hjbDelta_mono_x {P : SystemParams} (hA : IsAssumptionOne P) (hC : IsCostAssumptions P)
    (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) {t : ℝ} (ht : 0 ≤ t)
    {x₁ x₂ : ℕ} (hx₁₂ : x₁ ≤ x₂) (hx₂ : x₂ < P.xi) :
    hjbDelta P hA lam x₁ t ≤ hjbDelta P hA lam x₂ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx₁₂
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
      have hprev := ih (Nat.le_add_right x₁ k) (by omega)
      have h2 := hjbDelta2_nonpos hA hC hr0 hlam (x := x₁ + k) (by omega) ht
      rw [hjbDelta2_def] at h2
      rw [← add_assoc]
      linarith

/-- Monotonicity of `hjbDelta` in remaining time `t ≥ 0`: when `P.r 0 = 0` and `lam ≥ 0`,
`t ↦ hjbDelta P hA lam x t` is monotone on `[0, ∞)`. -/
theorem hjbDelta_monotoneOn_t {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ) :
    MonotoneOn (fun t : ℝ ↦ hjbDelta P hA lam x t) (Ici 0) := by
  by_cases hx : x < P.xi
  · refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_hjbDelta P hA lam x).continuousOn
      (fun t _ ↦ (hasDerivAt_hjbDelta P hA lam x t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hasDerivAt_hjbDelta P hA lam x t).deriv, ite_eq_left hx]
    by_cases hx1 : x + 1 < P.xi
    · rw [ite_eq_left hx1]
      have h2 : hjbDelta2 P hA lam x t ≤ 0 := hjbDelta2_nonpos hA hC hr0 hlam (by omega) ht.le
      rw [hjbDelta2_def] at h2
      have hanti := antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
        (fun r hr ↦ hA.f_nonneg hr) hlam
      linarith [hanti (show hjbDelta P hA lam x t ≤ hjbDelta P hA lam (x + 1) t by linarith)]
    · rw [ite_eq_right hx1, sub_zero, ← hr0]
      exact r_zero_le_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f hA.f_zero lam _
  · have hge : P.xi ≤ x := by omega
    intro t₁ _ t₂ _ _
    simp only [hjbDelta_def, hjbValue_top P hA lam hge,
      hjbValue_top P hA lam (hge.trans (Nat.le_succ x)), le_rfl]

/-- Concavity of `hjbValue` in remaining time `t ≥ 0`: when `P.r 0 = 0` and `lam ≥ 0`,
`t ↦ hjbValue P hA lam x t` is concave on `[0, ∞)`. -/
theorem hjbValue_concaveOn_t {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ) :
    ConcaveOn ℝ (Ici 0) (fun t : ℝ ↦ hjbValue P hA lam x t) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (continuous_hjbValue P hA lam x).continuousOn
    (fun t _ ↦ (hasDerivAt_hjbValue P hA lam x t).differentiableAt.differentiableWithinAt) ?_
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  rw [interior_Ici] at ht₁ ht₂
  rw [(hasDerivAt_hjbValue P hA lam x t₁).deriv, (hasDerivAt_hjbValue P hA lam x t₂).deriv]
  by_cases hx : x < P.xi
  · rw [ite_eq_left hx, ite_eq_left hx]
    have hanti := antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
      (fun r hr ↦ hA.f_nonneg hr) hlam
    exact hanti (hjbDelta_monotoneOn_t hA hC hr0 hlam x ht₁.le ht₂.le ht₁₂)
  · rw [ite_eq_right hx, ite_eq_right hx]

end HigherOrderProperties

section SubmodularityTheory

/-- Submodularity of a bivariate real function `g : α → β → ℝ` on domain `S ×ˢ T`: decreasing
differences `g x₂ y₁ - g x₁ y₁ ≥ g x₂ y₂ - g x₁ y₂` for `x₁ ≤ x₂` in `S` and `y₁ ≤ y₂` in `T`.
-/
def IsSubmodular2On {α β : Type*} [LE α] [LE β] (g : α → β → ℝ) (S : Set α) (T : Set β) :
    Prop :=
  ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ S → x₂ ∈ S → x₁ ≤ x₂ →
    ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ T → y₂ ∈ T → y₁ ≤ y₂ →
      g x₂ y₂ - g x₁ y₂ ≤ g x₂ y₁ - g x₁ y₁

/-- Unrestricted bivariate submodularity (`IsSubmodular2On g Set.univ Set.univ`). -/
def IsSubmodular2 {α β : Type*} [LE α] [LE β] (g : α → β → ℝ) : Prop :=
  IsSubmodular2On g Set.univ Set.univ

theorem isSubmodular2On_def {α β : Type*} [LE α] [LE β] (g : α → β → ℝ) (S : Set α)
    (T : Set β) :
    IsSubmodular2On g S T ↔
      ∀ ⦃x₁ x₂ : α⦄, x₁ ∈ S → x₂ ∈ S → x₁ ≤ x₂ →
        ∀ ⦃y₁ y₂ : β⦄, y₁ ∈ T → y₂ ∈ T → y₁ ≤ y₂ →
          g x₂ y₂ - g x₁ y₂ ≤ g x₂ y₁ - g x₁ y₁ :=
  Iff.rfl

theorem isSubmodular2_def {α β : Type*} [LE α] [LE β] (g : α → β → ℝ) :
    IsSubmodular2 g ↔
      ∀ ⦃x₁ x₂ : α⦄, x₁ ≤ x₂ → ∀ ⦃y₁ y₂ : β⦄, y₁ ≤ y₂ →
        g x₂ y₂ - g x₁ y₂ ≤ g x₂ y₁ - g x₁ y₁ := by
  simp only [IsSubmodular2, isSubmodular2On_def, mem_univ, forall_true_left]

/-- Equivalence between `IsSubmodular2` on linearly ordered spaces and lattice submodularity
`TauCeti.IsSubmodular` of `Function.uncurry g` on `α × β`. -/
theorem isSubmodular2_iff_tauCeti {α β : Type*} [LinearOrder α] [LinearOrder β]
    (g : α → β → ℝ) :
    IsSubmodular2 g ↔ TauCeti.IsSubmodular (Function.uncurry g) := by
  rw [isSubmodular2_def, TauCeti.isSubmodular_def]
  constructor
  · intro hg ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    change g (max x₁ x₂) (max y₁ y₂) + g (min x₁ x₂) (min y₁ y₂) ≤ g x₁ y₁ + g x₂ y₂
    rcases le_total x₁ x₂ with hx | hx <;> rcases le_total y₁ y₂ with hy | hy
    · rw [max_eq_right hx, min_eq_left hx, max_eq_right hy, min_eq_left hy]
      rw [add_comm]
    · rw [max_eq_right hx, min_eq_left hx, max_eq_left hy, min_eq_right hy]
      linarith [hg hx hy]
    · rw [max_eq_left hx, min_eq_right hx, max_eq_right hy, min_eq_left hy]
      linarith [hg hx hy]
    · rw [max_eq_left hx, min_eq_right hx, max_eq_left hy, min_eq_right hy]
  · intro hg x₁ x₂ hx y₁ y₂ hy
    have h := hg (x₁, y₂) (x₂, y₁)
    change g (max x₁ x₂) (max y₂ y₁) + g (min x₁ x₂) (min y₂ y₁) ≤ g x₁ y₂ + g x₂ y₁ at h
    rw [max_eq_right hx, min_eq_left hx, max_eq_left hy, min_eq_right hy] at h
    linarith

/-- Preservation of submodularity under scaling by an increasing nonnegative multiplier in the
second argument. Note: nonnegativity of `f` is not needed. -/
theorem isSubmodular2On_mul_right {α β : Type*} [LE α] [LE β]
    {g : β → ℝ} {f : α → β → ℝ} {S : Set α} {T : Set β}
    (hg_nn : ∀ y ∈ T, 0 ≤ g y)
    (hg_mono : ∀ ⦃y₁ y₂⦄, y₁ ∈ T → y₂ ∈ T → y₁ ≤ y₂ → g y₁ ≤ g y₂)
    (hf_sub : IsSubmodular2On f S T)
    (hf_anti : ∀ y ∈ T, ∀ ⦃x₁ x₂⦄, x₁ ∈ S → x₂ ∈ S → x₁ ≤ x₂ → f x₂ y ≤ f x₁ y) :
    IsSubmodular2On (fun x y ↦ g y * f x y) S T := by
  intro x₁ x₂ hx₁ hx₂ hx y₁ y₂ hy₁ hy₂ hy
  have h1 : g y₁ * (f x₁ y₁ - f x₂ y₁) ≤ g y₂ * (f x₁ y₁ - f x₂ y₁) :=
    mul_le_mul_of_nonneg_right (hg_mono hy₁ hy₂ hy) (sub_nonneg.mpr (hf_anti y₁ hy₁ hx₁ hx₂ hx))
  have hsub := hf_sub hx₁ hx₂ hx hy₁ hy₂ hy
  have hdiff : f x₁ y₁ - f x₂ y₁ ≤ f x₁ y₂ - f x₂ y₂ := by linarith
  have h2 : g y₂ * (f x₁ y₁ - f x₂ y₁) ≤ g y₂ * (f x₁ y₂ - f x₂ y₂) :=
    mul_le_mul_of_nonneg_left hdiff (hg_nn y₂ hy₂)
  change g y₂ * f x₂ y₂ - g y₂ * f x₁ y₂ ≤ g y₁ * f x₂ y₁ - g y₁ * f x₁ y₁
  linarith [h1, h2]

private lemma concaveOn_quad_diff_le {S : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ S φ)
    {x₁ x₂ z₁ z₂ : ℝ} (hx₁₂ : x₁ ≤ x₂) (hz₁₂ : z₁ ≤ z₂)
    (h11 : x₁ + z₁ ∈ S) (h22 : x₂ + z₂ ∈ S) :
    φ (x₂ + z₂) - φ (x₁ + z₂) ≤ φ (x₂ + z₁) - φ (x₁ + z₁) := by
  set δ := x₂ - x₁
  set h := z₂ - z₁
  have hδ : 0 ≤ δ := sub_nonneg.mpr hx₁₂
  have hh : 0 ≤ h := sub_nonneg.mpr hz₁₂
  rcases (add_nonneg hδ hh).eq_or_lt with hzero | hpos
  · have hδ0 : δ = 0 := by linarith
    have hh0 : h = 0 := by linarith
    have hx_eq : x₁ = x₂ := by linarith
    have hz_eq : z₁ = z₂ := by linarith
    subst hx_eq hz_eq; exact le_rfl
  · let t := δ / (δ + h)
    have ht0 : 0 ≤ t := div_nonneg hδ hpos.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hpos).mpr (by linarith))
    have ht_sum : (1 - t) + t = 1 := by ring
    have hc1 : (1 - t) • (x₁ + z₁) + t • (x₂ + z₂) = x₂ + z₁ := by
      simp only [smul_eq_mul, t]
      field_simp [hpos.ne']
      simp only [δ, h]; ring
    have hc2 : t • (x₁ + z₁) + (1 - t) • (x₂ + z₂) = x₁ + z₂ := by
      simp only [smul_eq_mul, t]
      field_simp [hpos.ne']
      simp only [δ, h]; ring
    have hineq1 := hφ.2 h11 h22 ht1 ht0 ht_sum
    have hineq2 := hφ.2 h11 h22 ht0 ht1 (by linarith)
    rw [hc1] at hineq1
    rw [hc2] at hineq2
    simp only [smul_eq_mul] at hineq1 hineq2
    linarith

/-- Preservation of bivariate submodularity and concavity under expectation with a stochastically
increasing random shift, stated via `IsStochasticallyDominated` and Strassen monotone couplings
(`exists_isMonotoneCoupling_iff_isStochasticallyDominated_real`). -/
theorem isSubmodular2On_expect_add {Θ : Type*} [LE Θ] {T : Set Θ}
    {f : ℝ → Θ → ℝ} {ν : Θ → Measure ℝ} [∀ θ, IsProbabilityMeasure (ν θ)]
    (hf_sub : IsSubmodular2On f Set.univ T)
    (hf_conc : ∀ θ ∈ T, ConcaveOn ℝ Set.univ (fun x ↦ f x θ))
    (hν_st : ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ∈ T → θ₂ ∈ T → θ₁ ≤ θ₂ →
      ProbabilityTheory.IsStochasticallyDominated (ν θ₁) (ν θ₂))
    (hf_int : ∀ x : ℝ, ∀ θ₁ ∈ T, ∀ θ₂ ∈ T, Integrable (fun z ↦ f (x + z) θ₂) (ν θ₁)) :
    IsSubmodular2On (fun x θ ↦ ∫ z, f (x + z) θ ∂ν θ) Set.univ T ∧
      ∀ θ ∈ T, ConcaveOn ℝ Set.univ (fun x ↦ ∫ z, f (x + z) θ ∂ν θ) := by
  refine ⟨fun x₁ x₂ _ _ hx θ₁ θ₂ hθ₁ hθ₂ hθ ↦ ?_, fun θ hθ ↦ ?_⟩
  · obtain ⟨π, hπ⟩ :=
      (ProbabilityTheory.exists_isMonotoneCoupling_iff_isStochasticallyDominated_real
        (ν θ₁) (ν θ₂)).mpr (hν_st hθ₁ hθ₂ hθ)
    have hfst₁ := hπ.isCoupling.integrable_comp_fst (hf_int x₁ θ₁ hθ₁ θ₁ hθ₁)
    have hfst₂ := hπ.isCoupling.integrable_comp_fst (hf_int x₂ θ₁ hθ₁ θ₁ hθ₁)
    have hfst₁₂ := hπ.isCoupling.integrable_comp_fst (hf_int x₁ θ₁ hθ₁ θ₂ hθ₂)
    have hfst₂₂ := hπ.isCoupling.integrable_comp_fst (hf_int x₂ θ₁ hθ₁ θ₂ hθ₂)
    have hsnd₁ := hπ.isCoupling.integrable_comp_snd (hf_int x₁ θ₂ hθ₂ θ₂ hθ₂)
    have hsnd₂ := hπ.isCoupling.integrable_comp_snd (hf_int x₂ θ₂ hθ₂ θ₂ hθ₂)
    have hint1 : (∫ z, f (x₂ + z) θ₁ ∂ν θ₁) - (∫ z, f (x₁ + z) θ₁ ∂ν θ₁) =
        ∫ p : ℝ × ℝ, (f (x₂ + p.1) θ₁ - f (x₁ + p.1) θ₁) ∂π := by
      rw [← hπ.isCoupling.integral_comp_fst (hf_int x₂ θ₁ hθ₁ θ₁ hθ₁).aestronglyMeasurable,
        ← hπ.isCoupling.integral_comp_fst (hf_int x₁ θ₁ hθ₁ θ₁ hθ₁).aestronglyMeasurable,
        ← integral_sub hfst₂ hfst₁]
    have hint2 : (∫ z, f (x₂ + z) θ₂ ∂ν θ₂) - (∫ z, f (x₁ + z) θ₂ ∂ν θ₂) =
        ∫ p : ℝ × ℝ, (f (x₂ + p.2) θ₂ - f (x₁ + p.2) θ₂) ∂π := by
      rw [← hπ.isCoupling.integral_comp_snd (hf_int x₂ θ₂ hθ₂ θ₂ hθ₂).aestronglyMeasurable,
        ← hπ.isCoupling.integral_comp_snd (hf_int x₁ θ₂ hθ₂ θ₂ hθ₂).aestronglyMeasurable,
        ← integral_sub hsnd₂ hsnd₁]
    have hstep1 : ∫ p : ℝ × ℝ, (f (x₂ + p.1) θ₂ - f (x₁ + p.1) θ₂) ∂π ≤
        ∫ p : ℝ × ℝ, (f (x₂ + p.1) θ₁ - f (x₁ + p.1) θ₁) ∂π := by
      refine integral_mono (hfst₂₂.sub hfst₁₂) (hfst₂.sub hfst₁) fun p ↦ ?_
      exact hf_sub (mem_univ _) (mem_univ _) (by linarith) hθ₁ hθ₂ hθ
    have hstep2 : ∫ p : ℝ × ℝ, (f (x₂ + p.2) θ₂ - f (x₁ + p.2) θ₂) ∂π ≤
        ∫ p : ℝ × ℝ, (f (x₂ + p.1) θ₂ - f (x₁ + p.1) θ₂) ∂π := by
      refine integral_mono_ae (hsnd₂.sub hsnd₁) (hfst₂₂.sub hfst₁₂) ?_
      filter_upwards [hπ.ae_le] with p hp
      exact concaveOn_quad_diff_le (hf_conc θ₂ hθ₂) hx hp (mem_univ _) (mem_univ _)
    linarith
  · refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    have hmono : a * (∫ z, f (x₁ + z) θ ∂ν θ) + b * (∫ z, f (x₂ + z) θ ∂ν θ) ≤
        ∫ z, f ((a • x₁ + b • x₂) + z) θ ∂ν θ := by
      have hi1 := (hf_int x₁ θ hθ θ hθ).const_mul a
      have hi2 := (hf_int x₂ θ hθ θ hθ).const_mul b
      have hi3 := hf_int (a • x₁ + b • x₂) θ hθ θ hθ
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
      refine integral_mono (hi1.add hi2) hi3 fun z ↦ ?_
      have hconc := (hf_conc θ hθ).2 (mem_univ (x₁ + z)) (mem_univ (x₂ + z)) ha hb hab
      have harg : a * (x₁ + z) + b * (x₂ + z) = (a * x₁ + b * x₂) + z := by
        calc a * (x₁ + z) + b * (x₂ + z) = (a * x₁ + b * x₂) + (a + b) * z := by ring
          _ = (a * x₁ + b * x₂) + z := by rw [hab, one_mul]
      simp only [smul_eq_mul] at hconc ⊢
      rw [harg] at hconc
      exact hconc
    simpa only [smul_eq_mul] using hmono

end SubmodularityTheory

section ScaledSubmodularityAndTheorem1

/-- Scaled marginal value `lam * hjbDelta P hA lam x t` is monotone increasing in `lam ≥ 0` under
`P.r 0 = 0` and `0 ≤ t`. -/
theorem scaledHjbDelta_monotoneOn_lam {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    MonotoneOn (fun lam : ℝ ↦ lam * hjbDelta P hA lam x t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  rcases eq_or_lt_of_le (hlam₁ : 0 ≤ lam₁) with rfl | hlam₁_pos
  · dsimp only
    rw [zero_mul]
    exact mul_nonneg hlam₂ (hjbDelta_nonneg hA hC hr0 hlam₂ x ht)
  · have hlam₂_pos : 0 < lam₂ := hlam₁_pos.trans_le hlam
    obtain ⟨K, hK⟩ := lipschitzWith_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f 1
    have hanti1 := antitone_hjbHam hA.sBar_nonneg hA.continuousOn_r hA.continuousOn_f
      (fun r hr ↦ hA.f_nonneg hr) zero_le_one
    let d₁ : ℕ → ℝ → ℝ := fun y τ ↦ lam₁ * hjbDelta P hA lam₁ y (τ / lam₁)
    let d₂ : ℕ → ℝ → ℝ := fun y τ ↦ lam₂ * hjbDelta P hA lam₂ y (τ / lam₂)
    have hd_deriv : ∀ {lam : ℝ} (hpos : 0 < lam) (y : ℕ) (τ : ℝ),
        HasDerivAt (fun s ↦ lam * hjbDelta P hA lam y (s / lam))
          ((if y < P.xi then hjbHam P.r P.f P.sBar 1 (lam * hjbDelta P hA lam y (τ / lam))
            else 0) -
           (if y + 1 < P.xi then hjbHam P.r P.f P.sBar 1
              (lam * hjbDelta P hA lam (y + 1) (τ / lam)) else 0)) τ := by
      intro lam hpos y τ
      have hdiv : HasDerivAt (fun s : ℝ ↦ s / lam) (1 / lam) τ :=
        (hasDerivAt_id' τ).div_const lam
      have hc := ((hasDerivAt_hjbDelta P hA lam y (τ / lam)).comp τ hdiv).const_mul lam
      refine hc.congr_deriv ?_
      have hne : lam ≠ 0 := hpos.ne'
      by_cases hy : y < P.xi <;> by_cases hy1 : y + 1 < P.xi
      · simp only [hy, hy1, ↓reduceIte,
          hjbHam_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam y (τ / lam)),
          hjbHam_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam (y + 1) (τ / lam))]
        field_simp
      · simp only [hy, hy1, ↓reduceIte,
          hjbHam_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam y (τ / lam))]
        field_simp
      · simp only [hy, hy1, ↓reduceIte,
          hjbHam_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam (y + 1) (τ / lam))]
        field_simp
      · simp only [hy, hy1, ↓reduceIte]
        ring
    have hd_cont : ∀ {lam : ℝ} (y : ℕ),
        Continuous (fun τ ↦ lam * hjbDelta P hA lam y (τ / lam)) := fun y ↦
      continuous_const.mul ((continuous_hjbDelta P hA _ y).comp (continuous_id.div_const _))
    have hcomp_eps : ∀ ε > 0, ∀ τ ≥ 0, ∀ y ≤ P.xi,
        d₁ y τ - d₂ y τ ≤ ε * Real.exp (((K : ℝ) + 1) * τ) := by
      intro ε hε τ hτ y hy
      by_contra! hbad
      let S : Set ℝ := {s ∈ Icc (0 : ℝ) τ | ∃ z : Fin (P.xi + 1),
        ε * Real.exp (((K : ℝ) + 1) * s) ≤ d₁ z.val s - d₂ z.val s}
      have hS_ne : S.Nonempty := ⟨τ, ⟨hτ, le_rfl⟩, ⟨y, Nat.lt_succ_of_le hy⟩, hbad.le⟩
      have hS_cl : IsClosed S := by
        have hunion : S = ⋃ z : Fin (P.xi + 1), Icc (0 : ℝ) τ ∩
            (fun s ↦ (d₁ z.val s - d₂ z.val s) - ε * Real.exp (((K : ℝ) + 1) * s)) ⁻¹' Ici 0 := by
          ext s; simp only [S, mem_iUnion, mem_inter_iff, mem_preimage, mem_Ici,
            mem_ofPred_eq, sub_nonneg]; tauto
        rw [hunion]
        refine isClosed_iUnion_of_finite fun z ↦
          ContinuousOn.preimage_isClosed_of_isClosed ?_ isClosed_Icc isClosed_Ici
        exact (((hd_cont z.val).sub (hd_cont z.val)).sub
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul continuous_id)))).continuousOn
      have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
      let s₀ : ℝ := sInf S
      have hs₀_mem : s₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
      have hs₀_pos : 0 < s₀ := by
        refine lt_of_le_of_ne hs₀_mem.1.1 (fun h0 ↦ ?_)
        obtain ⟨z, hz⟩ := hs₀_mem.2
        rw [← h0, mul_zero, Real.exp_zero, mul_one] at hz
        have h1_0 : d₁ z.val 0 ≤ d₂ z.val 0 := by
          simp only [d₁, d₂, zero_div]
          by_cases hzx : z.val < P.xi
          · simp only [hjbDelta_def, hjbValue_zero P hA lam₁ hzx.le,
              hjbValue_zero P hA lam₂ hzx.le, hjbValue_zero P hA lam₁ (Nat.succ_le_of_lt hzx),
              hjbValue_zero P hA lam₂ (Nat.succ_le_of_lt hzx)]
            have hcm : 0 ≤ P.cm (z.val + 1) - P.cm z.val :=
              sub_nonneg.mpr (hC.mono (Nat.le_succ _) (Nat.succ_le_of_lt hzx))
            nlinarith
          · have hge : P.xi ≤ z.val := by omega
            simp only [hjbDelta_def, hjbValue_top P hA lam₁ hge, hjbValue_top P hA lam₂ hge,
              hjbValue_top P hA lam₁ (hge.trans (Nat.le_succ _)),
              hjbValue_top P hA lam₂ (hge.trans (Nat.le_succ _)), sub_self, mul_zero, le_rfl]
        linarith
      obtain ⟨z, hz_ge⟩ := hs₀_mem.2
      let φ : ℝ → ℝ := fun s ↦
        (d₁ z.val s - d₂ z.val s) - ε * Real.exp (((K : ℝ) + 1) * s)
      have hφ_lt : ∀ s ∈ Ico 0 s₀, φ s < 0 := by
        intro s hs
        by_contra! hle
        have hsS : s ∈ S :=
          ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, z, by dsimp only [φ] at hle; linarith⟩
        exact (csInf_le hS_bdd hsS).not_gt hs.2
      have hφ_cont : Continuous φ :=
        ((hd_cont z.val).sub (hd_cont z.val)).sub
          (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      have hφ_s₀ : φ s₀ = 0 := by
        refine le_antisymm ?_ (sub_nonneg.mpr hz_ge)
        have htend := hφ_cont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[Iio s₀] s₀ ≤ 𝓝 s₀)
        have hev : ∀ᶠ s in 𝓝[Iio s₀] s₀, φ s ≤ 0 := by
          filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
          exact (hφ_lt s ⟨hs.1.le, hs.2⟩).le
        exact le_of_tendsto htend hev
      have hφ_deriv : HasDerivAt φ
          (((if z.val < P.xi then hjbHam P.r P.f P.sBar 1 (d₁ z.val s₀) else 0) -
            (if z.val + 1 < P.xi then hjbHam P.r P.f P.sBar 1 (d₁ (z.val + 1) s₀) else 0)) -
           ((if z.val < P.xi then hjbHam P.r P.f P.sBar 1 (d₂ z.val s₀) else 0) -
            (if z.val + 1 < P.xi then hjbHam P.r P.f P.sBar 1 (d₂ (z.val + 1) s₀) else 0)) -
           ε * (((K : ℝ) + 1) * Real.exp (((K : ℝ) + 1) * s₀))) s₀ := by
        have h1 := hd_deriv hlam₁_pos z.val s₀
        have h2 := hd_deriv hlam₂_pos z.val s₀
        have h3 := ((Real.hasDerivAt_exp (((K : ℝ) + 1) * s₀)).comp s₀
          ((hasDerivAt_id' s₀).const_mul ((K : ℝ) + 1))).const_mul ε
        refine ((h1.sub h2).sub h3).congr_deriv ?_
        dsimp only [d₁, d₂]; ring
      have hφ_deriv_nn : 0 ≤ deriv φ s₀ := by
        by_contra! hdneg
        have hsmall := hasDerivAt_iff_tendsto_slope.mp hφ_deriv
        have hev : ∀ᶠ s in 𝓝[<] s₀, (φ s - φ s₀) / (s - s₀) < 0 := by
          have htend : Tendsto (slope φ s₀) (𝓝[<] s₀) (𝓝 (deriv φ s₀)) := by
            rw [hφ_deriv.deriv]
            exact hsmall.mono_left (nhdsLT_le_nhdsNE s₀)
          simpa only [slope_def_field] using htend.eventually (gt_mem_nhds hdneg)
        obtain ⟨s, hs_ratio, hs_mem⟩ :=
          (hev.and (Ioo_mem_nhdsLT hs₀_pos)).exists
        have hs_lt_0 : φ s < 0 := hφ_lt s ⟨hs_mem.1.le, hs_mem.2⟩
        have hs_neg : s - s₀ < 0 := sub_neg.mpr hs_mem.2
        have hpos_ratio : 0 < (φ s - φ s₀) / (s - s₀) := by
          rw [hφ_s₀, sub_zero]
          exact div_pos_of_neg_of_neg hs_lt_0 hs_neg
        linarith
      have hz_lt : z.val < P.xi := by
        by_contra! hge
        have hd1z : d₁ z.val s₀ = 0 := by
          simp only [d₁, hjbDelta_def, hjbValue_top P hA lam₁ hge,
            hjbValue_top P hA lam₁ (hge.trans (Nat.le_succ _)), sub_self, mul_zero]
        have hd2z : d₂ z.val s₀ = 0 := by
          simp only [d₂, hjbDelta_def, hjbValue_top P hA lam₂ hge,
            hjbValue_top P hA lam₂ (hge.trans (Nat.le_succ _)), sub_self, mul_zero]
        have hexp_pos : 0 < ε * Real.exp (((K : ℝ) + 1) * s₀) := mul_pos hε (Real.exp_pos _)
        linarith
      have hdiff_z : d₂ z.val s₀ < d₁ z.val s₀ := by
        have hexp_pos : 0 < ε * Real.exp (((K : ℝ) + 1) * s₀) := mul_pos hε (Real.exp_pos _)
        linarith [hφ_s₀]
      have hH_cur : hjbHam P.r P.f P.sBar 1 (d₁ z.val s₀) -
          hjbHam P.r P.f P.sBar 1 (d₂ z.val s₀) ≤ 0 :=
        sub_nonpos.mpr (hanti1 hdiff_z.le)
      have hH_next : -(hjbHam P.r P.f P.sBar 1 (d₁ (z.val + 1) s₀) -
            hjbHam P.r P.f P.sBar 1 (d₂ (z.val + 1) s₀)) ≤
          (K : ℝ) * (ε * Real.exp (((K : ℝ) + 1) * s₀)) := by
        let zNext : Fin (P.xi + 1) := ⟨z.val + 1, by omega⟩
        let ψ : ℝ → ℝ := fun s ↦
          (d₁ zNext.val s - d₂ zNext.val s) - ε * Real.exp (((K : ℝ) + 1) * s)
        have hψ_cont : Continuous ψ :=
          ((hd_cont zNext.val).sub (hd_cont zNext.val)).sub
            (continuous_const.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id)))
        have hψ_le : ψ s₀ ≤ 0 := by
          have htend := hψ_cont.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[Iio s₀] s₀ ≤ 𝓝 s₀)
          have hev : ∀ᶠ s in 𝓝[Iio s₀] s₀, ψ s ≤ 0 := by
            filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with s hs
            by_contra! hgt
            have hsS : s ∈ S :=
              ⟨⟨hs.1.le, hs.2.le.trans hs₀_mem.1.2⟩, zNext, by dsimp only [ψ] at hgt; linarith⟩
            exact (csInf_le hS_bdd hsS).not_gt hs.2
          exact le_of_tendsto htend hev
        have hbd_next : d₁ (z.val + 1) s₀ - d₂ (z.val + 1) s₀ ≤
            ε * Real.exp (((K : ℝ) + 1) * s₀) := by
          dsimp only [ψ, zNext] at hψ_le; linarith
        rcases le_or_gt (d₁ (z.val + 1) s₀) (d₂ (z.val + 1) s₀) with hle_n | hgt_n
        · have := hanti1 hle_n
          have hnn : 0 ≤ (K : ℝ) * (ε * Real.exp (((K : ℝ) + 1) * s₀)) :=
            mul_nonneg K.coe_nonneg (mul_pos hε (Real.exp_pos _)).le
          linarith
        · have hdist := hK.dist_le_mul (d₂ (z.val + 1) s₀) (d₁ (z.val + 1) s₀)
          rw [Real.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hgt_n)] at hdist
          have hle_abs := (le_abs_self _).trans hdist
          have hKbd : (K : ℝ) * (d₁ (z.val + 1) s₀ - d₂ (z.val + 1) s₀) ≤
              (K : ℝ) * (ε * Real.exp (((K : ℝ) + 1) * s₀)) :=
            mul_le_mul_of_nonneg_left hbd_next K.coe_nonneg
          linarith
      rw [hφ_deriv.deriv, ite_eq_left hz_lt, ite_eq_left hz_lt] at hφ_deriv_nn
      have hexp_pos : 0 < ε * Real.exp (((K : ℝ) + 1) * s₀) := mul_pos hε (Real.exp_pos _)
      by_cases hz1 : z.val + 1 < P.xi
      · rw [ite_eq_left hz1, ite_eq_left hz1] at hφ_deriv_nn
        linarith
      · rw [ite_eq_right hz1, ite_eq_right hz1] at hφ_deriv_nn
        have hnn : 0 ≤ (K : ℝ) * (ε * Real.exp (((K : ℝ) + 1) * s₀)) :=
          mul_nonneg K.coe_nonneg hexp_pos.le
        linarith
    have hcomp_tau : ∀ τ ≥ 0, d₁ x τ ≤ d₂ x τ := by
      intro τ hτ
      by_cases hx : x ≤ P.xi
      · have hlim : Tendsto (fun ε : ℝ ↦ d₂ x τ + ε * Real.exp (((K : ℝ) + 1) * τ))
            (𝓝[>] (0 : ℝ)) (𝓝 (d₂ x τ + 0 * Real.exp (((K : ℝ) + 1) * τ))) :=
          (tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
        rw [zero_mul, add_zero] at hlim
        refine ge_of_tendsto hlim ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        linarith [hcomp_eps ε hε τ hτ x hx]
      · have hge : P.xi ≤ x := by omega
        simp only [d₁, d₂, hjbDelta_def, hjbValue_top P hA lam₁ hge, hjbValue_top P hA lam₂ hge,
          hjbValue_top P hA lam₁ (hge.trans (Nat.le_succ _)),
          hjbValue_top P hA lam₂ (hge.trans (Nat.le_succ _)), sub_self, mul_zero, le_rfl]
    have htau_nn : 0 ≤ lam₁ * t := mul_nonneg hlam₁ ht
    have h1 := hcomp_tau (lam₁ * t) htau_nn
    have harg1 : (lam₁ * t) / lam₁ = t := by field_simp [hlam₁_pos.ne']
    have htime_le : (lam₁ * t) / lam₂ ≤ t :=
      (div_le_iff₀ hlam₂_pos).mpr (by nlinarith)
    have h2 : d₂ x (lam₁ * t) ≤ lam₂ * hjbDelta P hA lam₂ x t := by
      dsimp only [d₂]
      refine mul_le_mul_of_nonneg_left ?_ hlam₂
      exact hjbDelta_monotoneOn_t hA hC hr0 hlam₂ x
        (div_nonneg htau_nn hlam₂_pos.le) ht htime_le
    dsimp only [d₁] at h1
    rw [harg1] at h1
    exact h1.trans h2

/-- Scaled submodularity of `lam * hjbValue P hA lam x t` in `(x, lam)` on `ℕ × [0, ∞)`
(repaired `Proposition \ref{submodvalue}`). -/
theorem scaledHjbValue_submodular {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {t : ℝ} (ht : 0 ≤ t) :
    IsSubmodular2On (fun (x : ℕ) (lam : ℝ) ↦ lam * hjbValue P hA lam x t) Set.univ (Ici 0) := by
  intro x₁ x₂ _ _ hx lam₁ lam₂ hlam₁ hlam₂ hlam
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => simp only [add_zero, sub_self, le_rfl]
  | succ k ih =>
      have ih' := ih (mem_univ _) (Nat.le_add_right x₁ k)
      have hdelta := scaledHjbDelta_monotoneOn_lam hA hC hr0 (x₁ + k) ht hlam₁ hlam₂ hlam
      simp only [hjbDelta_def] at hdelta
      change lam₂ * hjbValue P hA lam₂ (x₁ + (k + 1)) t - lam₂ * hjbValue P hA lam₂ x₁ t ≤
        lam₁ * hjbValue P hA lam₁ (x₁ + (k + 1)) t - lam₁ * hjbValue P hA lam₁ x₁ t
      change lam₂ * hjbValue P hA lam₂ (x₁ + k) t - lam₂ * hjbValue P hA lam₂ x₁ t ≤
        lam₁ * hjbValue P hA lam₁ (x₁ + k) t - lam₁ * hjbValue P hA lam₁ x₁ t at ih'
      rw [← add_assoc]
      linarith

/-- Monotonicity of `optRateMin` in `x` (`Theorem \ref{optPolicy}`, part 1): under `P.r 0 = 0`,
`lam ≥ 0`, and `t ≥ 0`, `x ↦ optRateMin P hA lam x t` is antitone. -/
theorem optRateMin_antitone_x {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun x : ℕ ↦ optRateMin P hA lam x t) := by
  intro x₁ x₂ hx
  change optRateMin P hA lam x₂ t ≤ optRateMin P hA lam x₁ t
  rw [optRateMin_def, optRateMin_def]
  by_cases hx₂ : x₂ < P.xi
  · have hx₁ : x₁ < P.xi := hx.trans_lt hx₂
    rw [ite_eq_left hx₁, ite_eq_left hx₂]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x₁ t)]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x₂ t)]
    have hanti := antitone_optRateSelectorMin_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (mul_le_mul_of_nonneg_left (hjbDelta_mono_x hA hC hr0 hlam ht hx hx₂) hlam)
  · rw [ite_eq_right hx₂]
    split_ifs with hx₁
    · exact (optRateSelectorMin_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r
        hA.continuousOn_f lam _).1.1
    · exact le_rfl

/-- Monotonicity of `optRateMax` in `x` (`Theorem \ref{optPolicy}`, part 1). -/
theorem optRateMax_antitone_x {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    Antitone (fun x : ℕ ↦ optRateMax P hA lam x t) := by
  intro x₁ x₂ hx
  change optRateMax P hA lam x₂ t ≤ optRateMax P hA lam x₁ t
  rw [optRateMax_def, optRateMax_def]
  by_cases hx₂ : x₂ < P.xi
  · have hx₁ : x₁ < P.xi := hx.trans_lt hx₂
    rw [ite_eq_left hx₁, ite_eq_left hx₂]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x₁ t)]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x₂ t)]
    have hanti := antitone_optRateSelectorMax_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (mul_le_mul_of_nonneg_left (hjbDelta_mono_x hA hC hr0 hlam ht hx hx₂) hlam)
  · rw [ite_eq_right hx₂]
    split_ifs with hx₁
    · exact (optRateSelectorMax_mem_and_isMaxOn hA.sBar_nonneg hA.continuousOn_r
        hA.continuousOn_f lam _).1.1
    · exact le_rfl

/-- Monotonicity of `optRateMin` in remaining time `t ≥ 0` (`Theorem \ref{optPolicy}`, part 2). -/
theorem optRateMin_antitoneOn_t {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ) :
    AntitoneOn (fun t : ℝ ↦ optRateMin P hA lam x t) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  change optRateMin P hA lam x t₂ ≤ optRateMin P hA lam x t₁
  rw [optRateMin_def, optRateMin_def]
  by_cases hx : x < P.xi
  · rw [ite_eq_left hx, ite_eq_left hx]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₁)]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₂)]
    have hanti := antitone_optRateSelectorMin_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (mul_le_mul_of_nonneg_left
      (hjbDelta_monotoneOn_t hA hC hr0 hlam x ht₁ ht₂ ht) hlam)
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Monotonicity of `optRateMax` in remaining time `t ≥ 0` (`Theorem \ref{optPolicy}`, part 2). -/
theorem optRateMax_antitoneOn_t {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) {lam : ℝ} (hlam : 0 ≤ lam) (x : ℕ) :
    AntitoneOn (fun t : ℝ ↦ optRateMax P hA lam x t) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ ht
  change optRateMax P hA lam x t₂ ≤ optRateMax P hA lam x t₁
  rw [optRateMax_def, optRateMax_def]
  by_cases hx : x < P.xi
  · rw [ite_eq_left hx, ite_eq_left hx]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₁)]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam (hjbDelta P hA lam x t₂)]
    have hanti := antitone_optRateSelectorMax_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (mul_le_mul_of_nonneg_left
      (hjbDelta_monotoneOn_t hA hC hr0 hlam x ht₁ ht₂ ht) hlam)
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Monotonicity of `optRateMin` in base rate `lam ≥ 0` (`Theorem \ref{optPolicy}`, part 3). -/
theorem optRateMin_antitoneOn_lam {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun lam : ℝ ↦ optRateMin P hA lam x t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  change optRateMin P hA lam₂ x t ≤ optRateMin P hA lam₁ x t
  rw [optRateMin_def, optRateMin_def]
  by_cases hx : x < P.xi
  · rw [ite_eq_left hx, ite_eq_left hx]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam₁ (hjbDelta P hA lam₁ x t)]
    rw [optRateSelectorMin_eq_one P.r P.f P.sBar lam₂ (hjbDelta P hA lam₂ x t)]
    have hanti := antitone_optRateSelectorMin_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (scaledHjbDelta_monotoneOn_lam hA hC hr0 x ht hlam₁ hlam₂ hlam)
  · rw [ite_eq_right hx, ite_eq_right hx]

/-- Monotonicity of `optRateMax` in base rate `lam ≥ 0` (`Theorem \ref{optPolicy}`, part 3). -/
theorem optRateMax_antitoneOn_lam {P : SystemParams} (hA : IsAssumptionOne P)
    (hC : IsCostAssumptions P) (hr0 : P.r 0 = 0) (x : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    AntitoneOn (fun lam : ℝ ↦ optRateMax P hA lam x t) (Ici 0) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlam
  change optRateMax P hA lam₂ x t ≤ optRateMax P hA lam₁ x t
  rw [optRateMax_def, optRateMax_def]
  by_cases hx : x < P.xi
  · rw [ite_eq_left hx, ite_eq_left hx]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam₁ (hjbDelta P hA lam₁ x t)]
    rw [optRateSelectorMax_eq_one P.r P.f P.sBar lam₂ (hjbDelta P hA lam₂ x t)]
    have hanti := antitone_optRateSelectorMax_one hA.sBar_nonneg hA.continuousOn_r
      hA.continuousOn_f hA.monotoneOn_f
    exact hanti (scaledHjbDelta_monotoneOn_lam hA hC hr0 x ht hlam₁ hlam₂ hlam)
  · rw [ite_eq_right hx, ite_eq_right hx]

end ScaledSubmodularityAndTheorem1

end Papers.arxiv_2308_07507
