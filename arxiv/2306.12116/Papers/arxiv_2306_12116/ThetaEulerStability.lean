module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangqiang Lan, Qi Liu, "Mean square
   exponential stability of numerical methods for stochastic differential delay equations",
   arXiv:2306.12116v1, https://arxiv.org/abs/2306.12116. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_12116/README.md.
-/


public import Papers.arxiv_2306_12116.ThetaEulerScheme
public import PaperLib.Probability.BrownianMotion.BesselProcess

import Papers.arxiv_2306_12116.ThetaEulerCore
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Mean Square and Almost-Sure Exponential Stability of the θ-EM Method (`arXiv:2306.12116v1`)

Formalizes `Theorem 21` (`main.tex:213-360`) and
`Theorem num1` (`main.tex:364-424`) from Section 3 of Guangqiang Lan and
Qi Liu, *"Mean square exponential stability of numerical methods for stochastic differential
delay equations"* (`arXiv:2306.12116v1`), both in scheme-level form and combined with unique
solvability under either a uniform delay lower bound or `DiagonalOneSidedLipschitz`.

## Formalization notes

* `main.tex:213-218` omits requiring stepsize `Δ > 0` to be sufficiently
  small (used at `main.tex:262, 316, 348`) and omits either a uniform delay lower bound
  `τ(t) ≥ τ₀ ≥ Δ` or `DiagonalOneSidedLipschitz f` for unique solvability when
  `τ((k + 1)Δ) < Δ`.
* `main.tex:277` starts the `l`-sums at `l = 1` instead of `l = 0` (the geometric sum on line 302
  uses `l = 0, ..., k - 1`), `main.tex:283` writes `+α e^{αΔ}` in `R'(Δ)` instead of
  `-C + α e^{-αΔ}`, and `main.tex:404-405, 414` contain index/factor typos corrected in the
  formalization.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2306_12116

/-! ### 4. Mean-Square and Almost-Sure Exponential Stability: Theorem 21 and Theorem num1 -/

section ThetaEulerStabilityTheorems

private lemma exists_delta_step_exp {d : ℕ} [NeZero d] (a : Fin d → Fin d → ℝ)
    {ε ε' α β : ℝ} (hα_pos : 0 < α) (_hβ_pos : 0 < β) (hβα : β < α) (hε'_pos : 0 < ε')
    (hstep_lt : ∀ i : Fin d, (-ε' * β - ε * a i i) < ε' * (α - β)) :
    ∃ δ_exp > 0, ∀ Δ ∈ Set.Ioc 0 δ_exp,
      ∀ i : Fin d, (-ε' * β - ε * a i i) * Real.exp (α * Δ) ≤ ε' * (α - β) := by
  let S_i := Finset.univ.sup' Finset.univ_nonempty fun i ↦ (-ε' * β - ε * a i i)
  let U : ℝ := max S_i (ε' * (α - β) / 2)
  have hS_lt : S_i < ε' * (α - β) :=
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hstep_lt i
  have hRHS_pos : 0 < ε' * (α - β) := mul_pos hε'_pos (sub_pos.mpr hβα)
  have hU_pos : 0 < U := lt_of_lt_of_le (half_pos hRHS_pos) (le_max_right _ _)
  have hU_lt : U < ε' * (α - β) := max_lt hS_lt (half_lt_self hRHS_pos)
  have hratio : 1 < ε' * (α - β) / U := (one_lt_div hU_pos).mpr hU_lt
  refine ⟨Real.log (ε' * (α - β) / U) / α, div_pos (Real.log_pos hratio) hα_pos, fun Δ hΔ i ↦ ?_⟩
  have hexp_le : Real.exp (α * Δ) ≤ ε' * (α - β) / U := by
    have h1 : α * Δ ≤ Real.log (ε' * (α - β) / U) :=
      (mul_le_mul_of_nonneg_left hΔ.2 hα_pos.le).trans_eq (mul_div_cancel₀ _ hα_pos.ne')
    calc Real.exp (α * Δ) ≤ Real.exp (Real.log (ε' * (α - β) / U)) := Real.exp_le_exp.mpr h1
      _ = ε' * (α - β) / U := Real.exp_log (div_pos hRHS_pos hU_pos)
  have hi_le : -ε' * β - ε * a i i ≤ U :=
    (Finset.le_sup' (fun r ↦ -ε' * β - ε * a r r) (Finset.mem_univ i)).trans (le_max_left _ _)
  calc (-ε' * β - ε * a i i) * Real.exp (α * Δ)
      ≤ U * Real.exp (α * Δ) := mul_le_mul_of_nonneg_right hi_le (Real.exp_pos _).le
    _ ≤ U * (ε' * (α - β) / U) := mul_le_mul_of_nonneg_left hexp_le hU_pos.le
    _ = ε' * (α - β) := mul_div_cancel₀ _ hU_pos.ne'

/-- **Theorem 21 (`main.tex:213-360`, scheme-level):** For any
`θ ∈ (1/2, 1]` and any sufficiently small stepsize `Δ > 0`, every `θ`-EM scheme under
`Assumption21`, `ComponentwiseKhasminskiiMatrix`, and `ConditionChangshu3` is mean-square and
almost-surely exponentially stable with a uniform rate `β > 0`. -/
theorem theorem21_of_scheme {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {a b : Fin d → Fin d → ℝ}
    (h22 : ComponentwiseKhasminskiiMatrix f g a b) {ε : ℝ} {p : Fin d → ℝ}
    (hcs3 : ConditionChangshu3 a b ε p) {θ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      ∀ X : ℤ → Ω → EuclideanSpace ℝ (Fin d),
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X := by
  have := hB.isProbabilityMeasure
  obtain ⟨ha_nn, hb_nn, hmain⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  obtain ⟨_, _, _, hp_pos, _⟩ := conditionChangshu3_iff.mp hcs3
  have ha_neg : ∀ i, a i i < 0 := (conditionChangshu3_implies_conditionChangshu h22 hcs3).2
  obtain ⟨hm_pos, _, ha_bounds, hε'_pos, hε'_lt, hα_lo, hαC, hCm, β, εtilde,
      hβ_pos, hβα, hεt_pos, hstep_lt, hcs_margin_eps⟩ :=
    exists_changshu3_margin a b hcs3 ha_neg τ
  let m_a := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|
  let M_a := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|
  let ε' := (ε * (M_a / m_a) + 1 / (d : ℝ)) / 2
  let α := (2 * ((ε / ε') * M_a) + m_a) / 3
  let C := ((ε / ε') * M_a + 2 * m_a) / 3
  have hα_pos : 0 < α := by
    have h1 : 0 ≤ (ε / ε') * M_a := by
      have := (conditionChangshu3_iff.mp hcs3).2.1
      have hM : 0 < M_a := hm_pos.trans_le (Finset.inf'_le (fun i ↦ |a i i|)
        (Finset.mem_univ 0) |>.trans (Finset.le_sup' (fun i ↦ |a i i|) (Finset.mem_univ 0)))
      positivity
    dsimp [α]; linarith
  have hC_pos : 0 < C := hα_pos.trans hαC
  have hcs_margin (i : Fin d) :
      ε * a i i * p i + ∑ r ∈ Finset.univ.erase i, a i r * p r +
        ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b i r * p r ≤ -ε' * β * p i := by
    have hs1 : ∑ r ∈ Finset.univ.erase i, a i r * p r ≤
        ∑ r ∈ Finset.univ.erase i, (a i r + εtilde) * p r :=
      Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (by linarith) (hp_pos r).le
    have hs2 : ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * b i r * p r ≤
        ∑ r : Fin d, Real.exp (β * (τ : ℝ)) * (b i r + εtilde) * p r :=
      Finset.sum_le_sum fun r _ ↦ by
        nlinarith [mul_pos (Real.exp_pos (β * (τ : ℝ))) (hp_pos r)]
    dsimp only [ε', M_a, m_a]
    linarith [hcs_margin_eps i]
  obtain ⟨δ_exp, hδ_exp_pos, hδ_exp_bd⟩ :=
    exists_delta_step_exp a hα_pos hβ_pos hβα hε'_pos hstep_lt
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  let δ_rec : ℝ := (1 - (d : ℝ) * ε') / (C_a + Real.exp (β * (τ : ℝ)) * C_b + 1)
  obtain ⟨_, _, hδ_rec_pos, hrec_props⟩ :=
    thetaEuler_recovery_constants ha_nn hb_nn hp_pos hε'_pos hε'_lt hβ_pos τ
  have hθ_lo : 1 / 2 < θ := hθ.1
  have hθ_pos : 0 < θ := by linarith
  have hθ2_pos : 0 < 2 * θ - 1 := by linarith
  let δ_quad : ℝ := min ((2 * θ - 1) / (2 * C * θ ^ 2))
    ((m_a - C) * (2 * θ - 1) / (2 * C ^ 2 * θ ^ 2))
  have hδ_quad_pos : 0 < δ_quad :=
    lt_min (by positivity) (div_pos (mul_pos (sub_pos.mpr hCm) hθ2_pos)
    (by positivity))
  refine ⟨β, hβ_pos, min δ_exp (min δ_rec δ_quad),
    lt_min hδ_exp_pos (lt_min hδ_rec_pos hδ_quad_pos),
    fun Δ hΔ mBar hτ_eq X hX ↦ ?_⟩
  have hΔ_pos : 0 < Δ := hΔ.1
  have hΔ_exp : Δ ≤ δ_exp := hΔ.2.trans (min_le_left _ _)
  have hΔ_rec : Δ ≤ δ_rec := hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_quad1 : Δ ≤ (2 * θ - 1) / (2 * C * θ ^ 2) :=
    hΔ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΔ_quad2 : Δ ≤ (m_a - C) * (2 * θ - 1) / (2 * C ^ 2 * θ ^ 2) :=
    hΔ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hrec_Δ, hCaCb_pos⟩ := hrec_props hθ_pos.le hθ.2 hΔ_pos hΔ_rec
  have hstep_pt (k : ℕ) (i : Fin d) (ω : Ω) :
      let f_k := f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      let g_k := g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      2 * (X (k : ℤ) ω).ofLp i * f_k.ofLp i + ∑ l : Fin m, ((g_k l).ofLp i) ^ 2 +
          (1 - 2 * θ) * Δ * (f_k.ofLp i) ^ 2 ≤
        -C * ((thetaEulerAux τf f θ Δ X k ω).ofLp i) ^ 2 +
          ∑ r ∈ Finset.univ.erase i, a i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          ∑ r : Fin d, b i r * ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2 := by
    let x := X (k : ℤ) ω; let y := X (delayGridIdx τf Δ (k : ℤ)) ω
    let A_Δ := (2 * θ - 1) * Δ - C * θ ^ 2 * Δ ^ 2
    have hA_low : Δ * ((2 * θ - 1) / 2) ≤ A_Δ := by
      have hCθ : C * θ ^ 2 * Δ ≤ (2 * θ - 1) / 2 := by
        have h1 := (le_div_iff₀ (show 0 < 2 * C * θ ^ 2 by positivity)).mp hΔ_quad1
        linarith
      dsimp [A_Δ]; nlinarith
    have hA_pos : 0 < A_Δ := lt_of_lt_of_le (mul_pos hΔ_pos (half_pos hθ2_pos)) hA_low
    have hB_le : (C * θ * Δ) ^ 2 / A_Δ ≤ m_a - C := by
      have hfrac : (C * θ * Δ) ^ 2 / A_Δ ≤ (C * θ * Δ) ^ 2 / (Δ * ((2 * θ - 1) / 2)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hΔ_pos (half_pos hθ2_pos)) hA_low
      have heq : (C * θ * Δ) ^ 2 / (Δ * ((2 * θ - 1) / 2)) =
          (2 * C ^ 2 * θ ^ 2 * Δ) / (2 * θ - 1) := by
        field_simp [hΔ_pos.ne', hθ2_pos.ne']
      have h2 := (le_div_iff₀ (show 0 < 2 * C ^ 2 * θ ^ 2 by positivity)).mp hΔ_quad2
      have h3 : (2 * C ^ 2 * θ ^ 2 * Δ) / (2 * θ - 1) ≤ m_a - C :=
        (div_le_iff₀ hθ2_pos).mpr (by linarith)
      exact hfrac.trans (heq.le.trans h3)
    have hsq_id : (2 * θ - 1) * Δ * ((f x y).ofLp i) ^ 2 -
        C * (x.ofLp i - θ * Δ * (f x y).ofLp i) ^ 2 - a i i * (x.ofLp i) ^ 2 =
        A_Δ * ((f x y).ofLp i + (C * θ * Δ / A_Δ) * x.ofLp i) ^ 2 +
          (-a i i - C - (C * θ * Δ) ^ 2 / A_Δ) * (x.ofLp i) ^ 2 := by
      have hA_ne : A_Δ ≠ 0 := hA_pos.ne'
      field_simp [hA_ne]; dsimp [A_Δ]; ring
    have hquad_nn : 0 ≤ (2 * θ - 1) * Δ * ((f x y).ofLp i) ^ 2 -
        C * (x.ofLp i - θ * Δ * (f x y).ofLp i) ^ 2 - a i i * (x.ofLp i) ^ 2 := by
      rw [hsq_id]
      have h1 : 0 ≤ A_Δ * ((f x y).ofLp i + (C * θ * Δ / A_Δ) * x.ofLp i) ^ 2 :=
        mul_nonneg hA_pos.le (sq_nonneg _)
      have h2 : 0 ≤ -a i i - C - (C * θ * Δ) ^ 2 / A_Δ := by linarith [(ha_bounds i).1]
      exact add_nonneg h1 (mul_nonneg h2 (sq_nonneg _))
    have hF_coord : (thetaEulerAux τf f θ Δ X k ω).ofLp i = x.ofLp i - θ * Δ * (f x y).ofLp i := by
      simp [thetaEulerAux_apply, x, y]
    have hsum_er := Finset.add_sum_erase Finset.univ (fun r ↦ a i r * (x.ofLp r) ^ 2)
      (Finset.mem_univ i)
    have hkh := hmain x y i
    rw [hF_coord]; linarith
  have hMem : ∀ k : ℕ, MemLp (X (k : ℤ)) 2 P ∧ MemLp (thetaEulerAux τf f θ Δ X k) 2 P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        exact ⟨(thetaEuler_nonpos_props (P := P) hξ hX (by omega) le_rfl).2.1,
          thetaEuler_F0_memLp hτf hξ h21 hΔ_pos hτ_eq hX⟩
      | succ k =>
        obtain ⟨hxk_lp, hFk_lp⟩ := ih k (Nat.lt_succ_self k)
        let j := delayGridIdx τf Δ (k : ℤ)
        obtain ⟨hj_lo, hj_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq k
        have hX_sm := (isThetaEulerScheme_iff.mp hX).1
        have hXj : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P := by
          by_cases hj0 : j ≤ 0
          · obtain ⟨hsm0, hlp0, _⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj_lo hj0
            exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
          · have hj_eq : (j.toNat : ℤ) = j := by omega
            have hle_t : gridTime Δ j.toNat ≤ gridTime Δ k := by
              rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.toNat ≤ k))
                hΔ_pos.le
            rw [← hj_eq]
            exact ⟨(hX_sm j.toNat).mono (ℱ.mono hle_t), (ih j.toNat (by omega)).1⟩
        have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)]
            (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) :=
          (continuous_of_assumption21 h21).1.stronglyMeasurable.comp_measurable
            ((hX_sm k).prodMk hXj.1).measurable
        have hf_eq : (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) =
            fun ω ↦ (θ * Δ)⁻¹ • (X (k : ℤ) ω - thetaEulerAux τf f θ Δ X k ω) := funext fun ω ↦ by
          have hne : θ * Δ ≠ 0 := (mul_pos hθ_pos hΔ_pos).ne'
          rw [thetaEulerAux_apply, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hf_lp : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) 2 P := by
          rw [hf_eq]; exact (hxk_lp.sub hFk_lp).const_smul (θ * Δ)⁻¹
        have hFeq : thetaEulerAux τf f θ Δ X k =
            fun ω ↦ X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X j ω) :=
          funext fun ω ↦ thetaEulerAux_apply _ _ _ _ _ _ ω
        have hFk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (thetaEulerAux τf f θ Δ X k) := by
          rw [hFeq]; exact (hX_sm k).sub (hf_sm.const_smul (θ * Δ))
        have hg_props := thetaEuler_gk_memLp h21 h22 k j (hX_sm k) hxk_lp hXj.1 hXj.2 hf_lp
        obtain ⟨_, hFn1_lp, _⟩ := thetaEuler_step_F_props hB hΔ_pos hX k (hX_sm k) hxk_lp
          hFk_sm hFk_lp hf_sm hf_lp hg_props
        have hXn1_lp := thetaEuler_X_memLp_of_F (fun t ↦ ((boundedDelay_iff.mp hτf).2 t).1) h22
          ha_neg hp_pos hθ_pos.le hΔ_pos hCaCb_pos (hX_sm (k + 1)) hFn1_lp fun hj'k ↦ by
            let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
            obtain ⟨hj'_lo, _⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq (k + 1)
            by_cases hj'0 : j' ≤ 0
            · exact (thetaEuler_nonpos_props (P := P) hξ hX hj'_lo hj'0).2.1
            · have hj'_eq : (j'.toNat : ℤ) = j' := by omega
              change MemLp (X j') 2 P
              rw [← hj'_eq]; exact (ih j'.toNat (by omega)).1
        exact ⟨hXn1_lp, hFn1_lp⟩
  have hf_lp (k : ℕ) : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) 2 P := by
    have heq : (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) =
        fun ω ↦ (θ * Δ)⁻¹ • (X (k : ℤ) ω - thetaEulerAux τf f θ Δ X k ω) := funext fun ω ↦ by
      have hne : θ * Δ ≠ 0 := (mul_pos hθ_pos hΔ_pos).ne'
      rw [thetaEulerAux_apply, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [heq]; exact ((hMem k).1.sub (hMem k).2).const_smul (θ * Δ)⁻¹
  exact thetaEuler_mses_of_step_bound hB hτf hξ h21 h22 ha_neg hcs3 ha_nn hb_nn hθ_pos.le
    hΔ_pos hτ_eq hX hε'_pos hαC hβ_pos (hδ_exp_bd Δ ⟨hΔ_pos, hΔ_exp⟩) hcs_margin hrec_Δ
    (fun k ↦ (hMem k).1) hf_lp hstep_pt

/-- **Theorem 21 (`main.tex:213-360`):** Under uniform delay
lower bound `0 < τ₀ ≤ τf t`, `Assumption21`, `AssumptionDanbian`, `ComponentwiseKhasminskiiMatrix`,
and `ConditionChangshu3`, for any `θ ∈ (1/2, 1]` and sufficiently small `Δ > 0`, the `θ`-EM scheme
exists uniquely and is mean-square and almost-surely exponentially stable. -/
theorem theorem21 {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ_low : ∀ t : ℝ≥0, τ₀ ≤ τf t)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (hdb : AssumptionDanbian f)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X ∧
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨L, hL_pos, hdb'⟩ := assumptionDanbian_iff.mp hdb
  obtain ⟨β, hβ, Δ₁, hΔ₁, hstab⟩ := theorem21_of_scheme hB hτf hξ h21 h22 hcs3 hθ
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  let Δ₀ : ℝ := min Δ₁ (min τ₀ (1 / (2 * L * θ)))
  refine ⟨β, hβ, Δ₀, lt_min hΔ₁ (lt_min hτ₀ (by positivity)), fun Δ hΔ mBar hτ_eq ↦ ?_⟩
  have hΔ_stab : Δ ∈ Set.Ioc 0 Δ₁ := ⟨hΔ.1, hΔ.2.trans (min_le_left _ _)⟩
  have hΔτ : Δ ≤ τ₀ := hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLθΔ : L * θ * Δ < 1 := by
    have h1 : Δ ≤ 1 / (2 * L * θ) :=
      hΔ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : 2 * L * θ * Δ ≤ 1 := by
      rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith [mul_pos (mul_pos hL_pos hθ_pos) hΔ.1]
  obtain ⟨⟨X, hX⟩, huniq⟩ := existsUnique_isThetaEulerScheme_of_delayLowerBound hB hτf hτ_low
    hΔ.1 hΔτ hτ_eq hξ h21 hL_pos hdb' hθ_pos.le hLθΔ
  exact ⟨⟨X, hX, hstab Δ hΔ_stab mBar hτ_eq X hX⟩, huniq⟩

/-- **Theorem 21 with Diagonal One-Sided Lipschitz:** Same well-posedness and exponential
stability conclusion without requiring a positive delay lower bound `τ₀`, assuming
`DiagonalOneSidedLipschitz f`. -/
theorem theorem21_of_diagonalOneSided {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (hdb : AssumptionDanbian f)
    (hdiag : DiagonalOneSidedLipschitz f)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (1 / 2 : ℝ) 1) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X ∧
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨L, hL_pos, hdb'⟩ := assumptionDanbian_iff.mp hdb
  obtain ⟨L_diag, hLd_pos, hdiag'⟩ := diagonalOneSidedLipschitz_iff.mp hdiag
  obtain ⟨β, hβ, Δ₁, hΔ₁, hstab⟩ := theorem21_of_scheme hB hτf hξ h21 h22 hcs3 hθ
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  let Δ₀ : ℝ := min Δ₁ (min (1 / (2 * L * θ)) (1 / (2 * L_diag * θ)))
  refine ⟨β, hβ, Δ₀, lt_min hΔ₁ (lt_min (by positivity) (by positivity)), fun Δ hΔ mBar hτ_eq ↦ ?_⟩
  have hΔ_stab : Δ ∈ Set.Ioc 0 Δ₁ := ⟨hΔ.1, hΔ.2.trans (min_le_left _ _)⟩
  have hLθΔ : L * θ * Δ < 1 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * L * θ by positivity)).mp
      (hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [mul_pos (mul_pos hL_pos hθ_pos) hΔ.1]
  have hLdθΔ : L_diag * θ * Δ < 1 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * L_diag * θ by positivity)).mp
      (hΔ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [mul_pos (mul_pos hLd_pos hθ_pos) hΔ.1]
  obtain ⟨⟨X, hX⟩, huniq⟩ := existsUnique_isThetaEulerScheme_of_diagonalOneSided hB hτf hΔ.1
    hτ_eq hξ h21 hL_pos hdb' hLd_pos hdiag' hθ_pos.le hLθΔ hLdθΔ
  exact ⟨⟨X, hX, hstab Δ hΔ_stab mBar hτ_eq X hX⟩, huniq⟩

private lemma linearGrowthDrift_comp_memLp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {K : ℝ} (hK_pos : 0 < K) (hK_bd : ∀ x y, ‖f x y‖ ≤ K * (‖x‖ + ‖y‖))
    {U V : Ω → EuclideanSpace ℝ (Fin d)}
    (hf_ae : AEStronglyMeasurable (fun ω ↦ f (U ω) (V ω)) P)
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    MemLp (fun ω ↦ f (U ω) (V ω)) 2 P :=
  ((hU.norm.add hV.norm).const_mul K).mono hf_ae (.of_forall fun ω ↦ by
    have hnn : 0 ≤ K * (‖U ω‖ + ‖V ω‖) :=
      mul_nonneg hK_pos.le (add_nonneg (norm_nonneg _) (norm_nonneg _))
    change ‖f (U ω) (V ω)‖ ≤ ‖K * (‖U ω‖ + ‖V ω‖)‖
    rw [Real.norm_of_nonneg hnn]
    exact hK_bd (U ω) (V ω))

private lemma thetaEuler_num1_step_pt {d m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    {a b : Fin d → Fin d → ℝ}
    (hmain : ∀ x y (i : Fin d),
      2 * x.ofLp i * (f x y).ofLp i + ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 ≤
        ∑ j : Fin d, a i j * (x.ofLp j) ^ 2 + ∑ j : Fin d, b i j * (y.ofLp j) ^ 2)
    {K C m_a M_a εtilde θ Δ : ℝ} (hK_pos : 0 < K)
    (hK_bd : ∀ x y, ‖f x y‖ ≤ K * (‖x‖ + ‖y‖))
    (hC_pos : 0 < C) (hM_pos : 0 < M_a)
    (ha_bounds : ∀ i : Fin d, a i i ≤ -m_a ∧ -M_a ≤ a i i)
    (hθ_nn : 0 ≤ θ) (hθ_half : θ ≤ 1 / 2) (hΔ_pos : 0 < Δ) (hΔ_le1 : Δ ≤ 1)
    (hΔ_c1 : Δ ≤ (m_a - C) / (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2) + 1))
    (hΔ_c2 : Δ ≤ εtilde / (2 * K ^ 2 + M_a * (K + 2 * K ^ 2) + 1))
    (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    2 * x.ofLp i * (f x y).ofLp i + ∑ l : Fin m, ((g x y l).ofLp i) ^ 2 +
        (1 - 2 * θ) * Δ * ((f x y).ofLp i) ^ 2 ≤
      -C * ((x - (θ * Δ) • f x y).ofLp i) ^ 2 +
        ∑ r ∈ Finset.univ.erase i, (a i r + εtilde) * (x.ofLp r) ^ 2 +
        ∑ r : Fin d, (b i r + εtilde) * (y.ofLp r) ^ 2 := by
  let z := x - (θ * Δ) • f x y
  have hθ_le1 : θ ≤ 1 := by linarith
  have hz_coord : z.ofLp i = x.ofLp i - θ * Δ * (f x y).ofLp i := by
    simp [z]
  have hnorm_split (v : EuclideanSpace ℝ (Fin d)) :
      ‖v‖ ^ 2 = (v.ofLp i) ^ 2 + ∑ r ∈ Finset.univ.erase i, (v.ofLp r) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact (Finset.add_sum_erase Finset.univ (fun r ↦ (v.ofLp r) ^ 2) (Finset.mem_univ i)).symm
  have hy_split : ‖y‖ ^ 2 = ∑ r : Fin d, (y.ofLp r) ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq]
  have hfi_abs : |(f x y).ofLp i| ≤ K * (‖x‖ + ‖y‖) :=
    (show |(f x y).ofLp i| ≤ ‖f x y‖ from PiLp.norm_apply_le (f x y) i).trans (hK_bd x y)
  have hfi_sq : ((f x y).ofLp i) ^ 2 ≤ 2 * K ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
    have h1 : ((f x y).ofLp i) ^ 2 ≤ (K * (‖x‖ + ‖y‖)) ^ 2 := by
      rw [← sq_abs ((f x y).ofLp i)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfi_abs 2
    have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
    calc ((f x y).ofLp i) ^ 2 ≤ K ^ 2 * (‖x‖ + ‖y‖) ^ 2 := h1.trans_eq (by ring)
      _ ≤ K ^ 2 * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have h2xf : -2 * x.ofLp i * (f x y).ofLp i ≤
      3 * K * (x.ofLp i) ^ 2 + K * ∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 +
        K * ∑ r : Fin d, (y.ofLp r) ^ 2 := by
    have h1 : -2 * x.ofLp i * (f x y).ofLp i ≤ 2 * |x.ofLp i| * |(f x y).ofLp i| := by
      have hneg := neg_abs_le (x.ofLp i * (f x y).ofLp i)
      rw [abs_mul] at hneg; linarith
    have h2 : 2 * |x.ofLp i| * |(f x y).ofLp i| ≤ 2 * K * |x.ofLp i| * ‖x‖ +
        2 * K * |x.ofLp i| * ‖y‖ := by
      have := mul_le_mul_of_nonneg_left hfi_abs (show 0 ≤ 2 * |x.ofLp i| by positivity)
      linarith
    have hax : 2 * |x.ofLp i| * ‖x‖ ≤ (x.ofLp i) ^ 2 + ‖x‖ ^ 2 := by
      have hsq := sq_nonneg (|x.ofLp i| - ‖x‖)
      rw [sub_sq, sq_abs] at hsq; linarith
    have hay : 2 * |x.ofLp i| * ‖y‖ ≤ (x.ofLp i) ^ 2 + ‖y‖ ^ 2 := by
      have hsq := sq_nonneg (|x.ofLp i| - ‖y‖)
      rw [sub_sq, sq_abs] at hsq; linarith
    have hK1 : 2 * K * |x.ofLp i| * ‖x‖ ≤ K * ((x.ofLp i) ^ 2 + ‖x‖ ^ 2) :=
      calc 2 * K * |x.ofLp i| * ‖x‖ = K * (2 * |x.ofLp i| * ‖x‖) := by ring
        _ ≤ K * ((x.ofLp i) ^ 2 + ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hax hK_pos.le
    have hK2 : 2 * K * |x.ofLp i| * ‖y‖ ≤ K * ((x.ofLp i) ^ 2 + ‖y‖ ^ 2) :=
      calc 2 * K * |x.ofLp i| * ‖y‖ = K * (2 * |x.ofLp i| * ‖y‖) := by ring
        _ ≤ K * ((x.ofLp i) ^ 2 + ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hay hK_pos.le
    rw [hnorm_split x] at hK1
    rw [hy_split] at hK2
    linarith
  let q₁ : ℝ := 1 + 3 * θ * Δ * K + 2 * θ ^ 2 * Δ ^ 2 * K ^ 2
  let q₂ : ℝ := θ * Δ * K + 2 * θ ^ 2 * Δ ^ 2 * K ^ 2
  let s_i : ℝ := a i i + 2 * (1 - 2 * θ) * K ^ 2 * Δ
  have hq₁_ge : 1 ≤ q₁ := by
    dsimp [q₁]
    have h1 : 0 ≤ 3 * θ * Δ * K := by positivity
    have h2 : 0 ≤ 2 * θ ^ 2 * Δ ^ 2 * K ^ 2 := by positivity
    linarith
  have hq₁_pos : 0 < q₁ := by linarith
  have hfi_sq_split : ((f x y).ofLp i) ^ 2 ≤ 2 * K ^ 2 *
      ((x.ofLp i) ^ 2 + ∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 +
        ∑ r : Fin d, (y.ofLp r) ^ 2) := by
    have htmp := hfi_sq
    rw [hnorm_split x, hy_split] at htmp
    exact htmp
  have hz_bd : (z.ofLp i) ^ 2 ≤ q₁ * (x.ofLp i) ^ 2 +
      q₂ * (∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 + ∑ r : Fin d, (y.ofLp r) ^ 2) := by
    have h1 : (z.ofLp i) ^ 2 = (x.ofLp i) ^ 2 + (θ * Δ) * (-2 * x.ofLp i * (f x y).ofLp i) +
        (θ * Δ) ^ 2 * ((f x y).ofLp i) ^ 2 := by rw [hz_coord]; ring
    have h2 := mul_le_mul_of_nonneg_left h2xf (mul_nonneg hθ_nn hΔ_pos.le)
    have h3 := mul_le_mul_of_nonneg_left hfi_sq_split (sq_nonneg (θ * Δ))
    dsimp [q₁, q₂]; linarith
  have hΔ2 : Δ ^ 2 ≤ Δ := by
    calc Δ ^ 2 = Δ * Δ := sq Δ
      _ ≤ Δ * 1 := mul_le_mul_of_nonneg_left hΔ_le1 hΔ_pos.le
      _ = Δ := mul_one Δ
  have hθsq : θ ^ 2 ≤ 1 := by
    calc θ ^ 2 = θ * θ := sq θ
      _ ≤ 1 * 1 := mul_le_mul hθ_le1 hθ_le1 hθ_nn zero_le_one
      _ = 1 := mul_one 1
  have ht2_bd : 2 * θ ^ 2 * Δ ^ 2 * K ^ 2 ≤ 2 * K ^ 2 * Δ :=
    calc 2 * θ ^ 2 * Δ ^ 2 * K ^ 2 = 2 * K ^ 2 * (θ ^ 2 * Δ ^ 2) := by ring
      _ ≤ 2 * K ^ 2 * (1 * Δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hθsq hΔ2 (sq_nonneg Δ) zero_le_one)
            (by positivity)
      _ = 2 * K ^ 2 * Δ := by ring
  have h12θ : 2 * (1 - 2 * θ) * K ^ 2 * Δ ≤ 2 * K ^ 2 * Δ := by
    have h1 : 0 ≤ 4 * θ * K ^ 2 * Δ := by positivity
    linarith
  have hs_C : s_i ≤ -C * q₁ := by
    have h3K : 3 * θ * Δ * K + 2 * θ ^ 2 * Δ ^ 2 * K ^ 2 ≤ (3 * K + 2 * K ^ 2) * Δ := by
      have ht1 : 3 * θ * Δ * K ≤ 3 * 1 * Δ * K := by gcongr
      linarith
    have hCq : C * q₁ ≤ C + C * (3 * K + 2 * K ^ 2) * Δ := by
      have hmul := mul_le_mul_of_nonneg_left h3K hC_pos.le
      dsimp [q₁]; linarith
    have hden_pos : 0 < 2 * K ^ 2 + C * (3 * K + 2 * K ^ 2) + 1 := by positivity
    have hc1 : Δ * (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2) + 1) ≤ m_a - C :=
      (le_div_iff₀ hden_pos).mp hΔ_c1
    have hc1_exp : Δ * (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2) + 1) =
        (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2)) * Δ + Δ := by ring
    have hc1' : 2 * K ^ 2 * Δ + C * (3 * K + 2 * K ^ 2) * Δ ≤ m_a - C := by
      have : (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2)) * Δ =
          2 * K ^ 2 * Δ + C * (3 * K + 2 * K ^ 2) * Δ := by ring
      linarith
    dsimp [s_i]
    linarith [(ha_bounds i).1]
  have hs_neg : s_i ≤ 0 := hs_C.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hq₁_pos.le)
  have hneg_s_le : -s_i ≤ M_a := by
    have h1 : 0 ≤ 2 * (1 - 2 * θ) * K ^ 2 * Δ := mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (by linarith)) (sq_nonneg K)) hΔ_pos.le
    dsimp [s_i]; linarith [(ha_bounds i).2]
  have hrat_le : s_i / q₁ ≤ -C := (div_le_iff₀ hq₁_pos).mpr hs_C
  have hrat_neg_le' : -(s_i / q₁) ≤ M_a := by
    have : -s_i / q₁ ≤ -s_i := div_le_self (by linarith) hq₁_ge
    rw [neg_div] at this
    linarith
  have hsi_x : s_i * (x.ofLp i) ^ 2 ≤ (s_i / q₁) * (z.ofLp i) ^ 2 +
      (-(s_i / q₁) * q₂) *
        (∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 + ∑ r : Fin d, (y.ofLp r) ^ 2) := by
    have hmul := mul_le_mul_of_nonpos_left hz_bd
      (div_nonpos_of_nonpos_of_nonneg hs_neg hq₁_pos.le)
    have heq : (s_i / q₁) * (q₁ * (x.ofLp i) ^ 2) = s_i * (x.ofLp i) ^ 2 := by
      field_simp [hq₁_pos.ne']
    linarith
  have h_extra : 2 * (1 - 2 * θ) * K ^ 2 * Δ + (-(s_i / q₁) * q₂) ≤ εtilde := by
    have hq2_bd : q₂ ≤ (K + 2 * K ^ 2) * Δ := by
      have ht1 : θ * Δ * K ≤ 1 * Δ * K := by gcongr
      dsimp [q₂]; linarith
    have hden_pos : 0 < 2 * K ^ 2 + M_a * (K + 2 * K ^ 2) + 1 := by positivity
    have hc2 : Δ * (2 * K ^ 2 + M_a * (K + 2 * K ^ 2) + 1) ≤ εtilde :=
      (le_div_iff₀ hden_pos).mp hΔ_c2
    have hc2_exp : Δ * (2 * K ^ 2 + M_a * (K + 2 * K ^ 2) + 1) =
        2 * K ^ 2 * Δ + M_a * ((K + 2 * K ^ 2) * Δ) + Δ := by ring
    have hq2_nn : 0 ≤ q₂ := by dsimp [q₂]; positivity
    have hm1 : -(s_i / q₁) * q₂ ≤ M_a * ((K + 2 * K ^ 2) * Δ) :=
      mul_le_mul hrat_neg_le' hq2_bd hq2_nn hM_pos.le
    linarith
  have hkh := hmain x y i
  have hsum_er := Finset.add_sum_erase Finset.univ (fun r ↦ a i r * (x.ofLp r) ^ 2)
    (Finset.mem_univ i)
  have h12_nn : 0 ≤ (1 - 2 * θ) * Δ := mul_nonneg (by linarith) hΔ_pos.le
  have hfi_mul := mul_le_mul_of_nonneg_left hfi_sq_split h12_nn
  have hs_split :
      (2 * (1 - 2 * θ) * K ^ 2 * Δ + -(s_i / q₁) * q₂) *
          (∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 + ∑ r : Fin d, (y.ofLp r) ^ 2) ≤
        εtilde * ∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 +
          εtilde * ∑ r : Fin d, (y.ofLp r) ^ 2 := by
    have hnn : 0 ≤ ∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 + ∑ r : Fin d, (y.ofLp r) ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right h_extra hnn).trans_eq (mul_add _ _ _)
  have hz_nn : 0 ≤ (z.ofLp i) ^ 2 := sq_nonneg _
  have hz_term : (s_i / q₁) * (z.ofLp i) ^ 2 ≤ -C * (z.ofLp i) ^ 2 :=
    mul_le_mul_of_nonneg_right hrat_le hz_nn
  have ha'_sum : ∑ r ∈ Finset.univ.erase i, a i r * (x.ofLp r) ^ 2 +
      εtilde * ∑ r ∈ Finset.univ.erase i, (x.ofLp r) ^ 2 =
      ∑ r ∈ Finset.univ.erase i, (a i r + εtilde) * (x.ofLp r) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hb'_sum : ∑ r : Fin d, b i r * (y.ofLp r) ^ 2 + εtilde * ∑ r : Fin d, (y.ofLp r) ^ 2 =
      ∑ r : Fin d, (b i r + εtilde) * (y.ofLp r) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  exact by change _ ≤ -C * (z.ofLp i) ^ 2 + _ + _; linarith

/-- **Theorem num1 (`main.tex:364-424`, scheme-level):** For any
`θ ∈ [0, 1/2]` under `Assumption21`, `ComponentwiseKhasminskiiMatrix`, `ConditionChangshu3`, and
`LinearGrowthDrift K f`, every `θ`-EM scheme with sufficiently small stepsize `Δ > 0` is
mean-square and almost-surely exponentially stable. -/
theorem theorem_num1_of_scheme {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) {a b : Fin d → Fin d → ℝ}
    (h22 : ComponentwiseKhasminskiiMatrix f g a b) {ε : ℝ} {p : Fin d → ℝ}
    (hcs3 : ConditionChangshu3 a b ε p) {K : ℝ} (hK : LinearGrowthDrift K f)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      ∀ X : ℤ → Ω → EuclideanSpace ℝ (Fin d),
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X := by
  have := hB.isProbabilityMeasure
  obtain ⟨ha_nn, hb_nn, hmain⟩ := componentwiseKhasminskiiMatrix_iff.mp h22
  obtain ⟨_, _, _, hp_pos, _⟩ := conditionChangshu3_iff.mp hcs3
  obtain ⟨hK_pos, hK_bd⟩ := linearGrowthDrift_iff.mp hK
  have ha_neg : ∀ i, a i i < 0 := (conditionChangshu3_implies_conditionChangshu h22 hcs3).2
  obtain ⟨hm_pos, hm_le_M, ha_bounds, hε'_pos, hε'_lt, hα_lo, hαC, hCm, β, εtilde,
      hβ_pos, hβα, hεt_pos, hstep_lt, hcs_margin_eps⟩ :=
    exists_changshu3_margin a b hcs3 ha_neg τ
  let m_a := Finset.univ.inf' Finset.univ_nonempty fun i ↦ |a i i|
  let M_a := Finset.univ.sup' Finset.univ_nonempty fun i ↦ |a i i|
  let ε' := (ε * (M_a / m_a) + 1 / (d : ℝ)) / 2
  let α := (2 * ((ε / ε') * M_a) + m_a) / 3
  let C := ((ε / ε') * M_a + 2 * m_a) / 3
  have hM_pos : 0 < M_a := hm_pos.trans_le hm_le_M
  have hα_pos : 0 < α := by
    have h1 : 0 ≤ (ε / ε') * M_a := by
      have := (conditionChangshu3_iff.mp hcs3).2.1; positivity
    dsimp [α]; linarith
  have hC_pos : 0 < C := hα_pos.trans hαC
  obtain ⟨δ_exp, hδ_exp_pos, hδ_exp_bd⟩ :=
    exists_delta_step_exp a hα_pos hβ_pos hβα hε'_pos hstep_lt
  let C_a := ∑ i : Fin d, ∑ r ∈ Finset.univ.erase i, a i r * p r / p i
  let C_b := ∑ i : Fin d, ∑ r : Fin d, b i r * p r / p i
  let δ_rec : ℝ := (1 - (d : ℝ) * ε') / (C_a + Real.exp (β * (τ : ℝ)) * C_b + 1)
  let δ_c1 : ℝ := (m_a - C) / (2 * K ^ 2 + C * (3 * K + 2 * K ^ 2) + 1)
  let δ_c2 : ℝ := εtilde / (2 * K ^ 2 + M_a * (K + 2 * K ^ 2) + 1)
  obtain ⟨_, _, hδ_rec_pos, hrec_props⟩ :=
    thetaEuler_recovery_constants ha_nn hb_nn hp_pos hε'_pos hε'_lt hβ_pos τ
  have hδ_c1_pos : 0 < δ_c1 := div_pos (sub_pos.mpr hCm) (by positivity)
  have hδ_c2_pos : 0 < δ_c2 := div_pos hεt_pos (by positivity)
  let Δ₀ : ℝ := min 1 (min δ_exp (min δ_rec (min δ_c1 δ_c2)))
  refine ⟨β, hβ_pos, Δ₀, lt_min zero_lt_one (lt_min hδ_exp_pos (lt_min hδ_rec_pos
    (lt_min hδ_c1_pos hδ_c2_pos))), fun Δ hΔ mBar hτ_eq X hX ↦ ?_⟩
  have hΔ_pos : 0 < Δ := hΔ.1
  have hΔ_le1 : Δ ≤ 1 := hΔ.2.trans (min_le_left _ _)
  have hΔ_exp : Δ ≤ δ_exp := hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔ_rec : Δ ≤ δ_rec :=
    hΔ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hΔ_c1 : Δ ≤ δ_c1 := hΔ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))))
  have hΔ_c2 : Δ ≤ δ_c2 := hΔ.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hθ_nn : 0 ≤ θ := hθ.1
  have hθ_half : θ ≤ 1 / 2 := hθ.2
  have hθ_le1 : θ ≤ 1 := by linarith
  obtain ⟨hrec_Δ, hCaCb_pos⟩ := hrec_props hθ_nn hθ_le1 hΔ_pos hΔ_rec
  let a' : Fin d → Fin d → ℝ := fun i r ↦ a i r + εtilde
  let b' : Fin d → Fin d → ℝ := fun i r ↦ b i r + εtilde
  have ha'_nn (i r : Fin d) (hir : i ≠ r) : 0 ≤ a' i r := by linarith [ha_nn i r hir]
  have hb'_nn (i r : Fin d) : 0 ≤ b' i r := by linarith [hb_nn i r]
  have hstep_pt (k : ℕ) (i : Fin d) (ω : Ω) :
      let f_k := f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      let g_k := g (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)
      2 * (X (k : ℤ) ω).ofLp i * f_k.ofLp i + ∑ l : Fin m, ((g_k l).ofLp i) ^ 2 +
          (1 - 2 * θ) * Δ * (f_k.ofLp i) ^ 2 ≤
        -C * ((thetaEulerAux τf f θ Δ X k ω).ofLp i) ^ 2 +
          ∑ r ∈ Finset.univ.erase i, a' i r * ((X (k : ℤ) ω).ofLp r) ^ 2 +
          ∑ r : Fin d, b' i r * ((X (delayGridIdx τf Δ (k : ℤ)) ω).ofLp r) ^ 2 := by
    rw [thetaEulerAux_apply]
    exact thetaEuler_num1_step_pt hmain hK_pos hK_bd hC_pos hM_pos ha_bounds hθ_nn hθ_half
      hΔ_pos hΔ_le1 hΔ_c1 hΔ_c2 _ _ i
  have hMem : ∀ k : ℕ, MemLp (X (k : ℤ)) 2 P := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => exact (thetaEuler_nonpos_props (P := P) hξ hX (by omega) le_rfl).2.1
      | succ k =>
        let j := delayGridIdx τf Δ (k : ℤ)
        obtain ⟨hj_lo, hj_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq k
        have hX_sm := (isThetaEulerScheme_iff.mp hX).1
        have hxk_lp := ih k (Nat.lt_succ_self k)
        have hXj : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P := by
          by_cases hj0 : j ≤ 0
          · obtain ⟨hsm0, hlp0, _⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj_lo hj0
            exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
          · have hj_eq : (j.toNat : ℤ) = j := by omega
            have hle_t : gridTime Δ j.toNat ≤ gridTime Δ k := by
              rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.toNat ≤ k))
                hΔ_pos.le
            have hj_lt : j.toNat < k + 1 := by omega
            change StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P
            rw [← hj_eq]
            exact ⟨(hX_sm j.toNat).mono (ℱ.mono hle_t), ih j.toNat hj_lt⟩
        have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)]
            (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) :=
          (continuous_of_assumption21 h21).1.stronglyMeasurable.comp_measurable
            ((hX_sm k).prodMk hXj.1).measurable
        have hf_lp : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) 2 P :=
          linearGrowthDrift_comp_memLp hK_pos hK_bd
            (hf_sm.mono (ℱ.le _)).aestronglyMeasurable hxk_lp hXj.2
        have hFeq : thetaEulerAux τf f θ Δ X k =
            fun ω ↦ X (k : ℤ) ω - (θ * Δ) • f (X (k : ℤ) ω) (X j ω) :=
          funext fun ω ↦ thetaEulerAux_apply τf f θ Δ X k ω
        have hFk_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (thetaEulerAux τf f θ Δ X k) := by
          rw [hFeq]; exact (hX_sm k).sub (hf_sm.const_smul (θ * Δ))
        have hFk_lp : MemLp (thetaEulerAux τf f θ Δ X k) 2 P := by
          rw [hFeq]; exact hxk_lp.sub (hf_lp.const_smul (θ * Δ))
        have hg_props := thetaEuler_gk_memLp h21 h22 k j (hX_sm k) hxk_lp hXj.1 hXj.2 hf_lp
        obtain ⟨_, hFn1_lp, _⟩ := thetaEuler_step_F_props hB hΔ_pos hX k (hX_sm k) hxk_lp
          hFk_sm hFk_lp hf_sm hf_lp hg_props
        exact thetaEuler_X_memLp_of_F (fun t ↦ ((boundedDelay_iff.mp hτf).2 t).1) h22
          ha_neg hp_pos hθ_nn hΔ_pos hCaCb_pos (hX_sm (k + 1)) hFn1_lp fun hj'k ↦ by
            let j' := delayGridIdx τf Δ ((k : ℤ) + 1)
            obtain ⟨hj'_lo, _⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq (k + 1)
            by_cases hj'0 : j' ≤ 0
            · exact (thetaEuler_nonpos_props (P := P) hξ hX hj'_lo hj'0).2.1
            · have hj'_eq : (j'.toNat : ℤ) = j' := by omega
              change MemLp (X j') 2 P
              rw [← hj'_eq]; exact ih j'.toNat (by omega)
  have hf_lp (k : ℕ) : MemLp (fun ω ↦ f (X (k : ℤ) ω) (X (delayGridIdx τf Δ (k : ℤ)) ω)) 2 P := by
    let j := delayGridIdx τf Δ (k : ℤ)
    obtain ⟨hj_lo, hj_hi⟩ := delayGridIdx_bounds hτf hΔ_pos hτ_eq k
    have hX_sm := (isThetaEulerScheme_iff.mp hX).1
    have hXj : StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P := by
      by_cases hj0 : j ≤ 0
      · obtain ⟨hsm0, hlp0, _⟩ := thetaEuler_nonpos_props (P := P) hξ hX hj_lo hj0
        exact ⟨hsm0.mono (ℱ.mono zero_le), hlp0⟩
      · have hj_eq : (j.toNat : ℤ) = j := by omega
        have hle_t : gridTime Δ j.toNat ≤ gridTime Δ k := by
          rw [← NNReal.coe_le_coe, coe_gridTime hΔ_pos.le, coe_gridTime hΔ_pos.le]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.toNat ≤ k)) hΔ_pos.le
        change StronglyMeasurable[ℱ (gridTime Δ k)] (X j) ∧ MemLp (X j) 2 P
        rw [← hj_eq]
        exact ⟨(hX_sm j.toNat).mono (ℱ.mono hle_t), hMem j.toNat⟩
    have hf_sm : StronglyMeasurable[ℱ (gridTime Δ k)] (fun ω ↦ f (X (k : ℤ) ω) (X j ω)) :=
      (continuous_of_assumption21 h21).1.stronglyMeasurable.comp_measurable
        ((hX_sm k).prodMk hXj.1).measurable
    exact linearGrowthDrift_comp_memLp hK_pos hK_bd
      (hf_sm.mono (ℱ.le _)).aestronglyMeasurable (hMem k) hXj.2
  exact thetaEuler_mses_of_step_bound hB hτf hξ h21 h22 ha_neg hcs3 ha'_nn hb'_nn hθ_nn hΔ_pos
    hτ_eq hX hε'_pos hαC hβ_pos (hδ_exp_bd Δ ⟨hΔ_pos, hΔ_exp⟩) hcs_margin_eps hrec_Δ hMem hf_lp
    hstep_pt

/-- **Theorem num1 (`main.tex:364-424`):** Under uniform delay lower bound
`0 < τ₀ ≤ τf t`, `Assumption21`, `AssumptionDanbian`, `ComponentwiseKhasminskiiMatrix`,
`ConditionChangshu3`, and `LinearGrowthDrift K f`, for any `θ ∈ [0, 1/2]` and sufficiently small
`Δ > 0`, the `θ`-EM scheme exists uniquely and is mean-square and almost-surely exponentially
stable. -/
theorem theorem_num1 {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) (hτ_low : ∀ t : ℝ≥0, τ₀ ≤ τf t)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (hdb : AssumptionDanbian f)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p)
    {K : ℝ} (hK : LinearGrowthDrift K f) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X ∧
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨L, hL_pos, hdb'⟩ := assumptionDanbian_iff.mp hdb
  obtain ⟨β, hβ, Δ₁, hΔ₁, hstab⟩ := theorem_num1_of_scheme hB hτf hξ h21 h22 hcs3 hK hθ
  let Δ₀ : ℝ := min Δ₁ (min τ₀ (1 / (2 * L + 1)))
  refine ⟨β, hβ, Δ₀, lt_min hΔ₁ (lt_min hτ₀ (by positivity)), fun Δ hΔ mBar hτ_eq ↦ ?_⟩
  have hΔ_stab : Δ ∈ Set.Ioc 0 Δ₁ := ⟨hΔ.1, hΔ.2.trans (min_le_left _ _)⟩
  have hΔτ : Δ ≤ τ₀ := hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hLθΔ : L * θ * Δ < 1 := by
    have h1 : Δ ≤ 1 / (2 * L + 1) := hΔ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : (2 * L + 1) * Δ ≤ 1 := by rwa [le_div_iff₀ (by positivity), mul_comm] at h1
    nlinarith [hθ.1, hθ.2, hΔ.1]
  obtain ⟨⟨X, hX⟩, huniq⟩ := existsUnique_isThetaEulerScheme_of_delayLowerBound hB hτf hτ_low
    hΔ.1 hΔτ hτ_eq hξ h21 hL_pos hdb' hθ.1 hLθΔ
  exact ⟨⟨X, hX, hstab Δ hΔ_stab mBar hτ_eq X hX⟩, huniq⟩

/-- **Theorem num1 with Diagonal One-Sided Lipschitz:** Same well-posedness and exponential
stability conclusion for `θ ∈ [0, 1/2]` without a uniform delay lower bound, assuming
`DiagonalOneSidedLipschitz f`. -/
theorem theorem_num1_of_diagonalOneSided {d m : ℕ} [NeZero d] {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin m → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) {τ : ℝ≥0} {τf : ℝ≥0 → ℝ} (hτf : BoundedDelay τ τf)
    {ξ : Ω → C(Set.Icc (-(τ : ℝ)) 0, EuclideanSpace ℝ (Fin d))}
    (hξ : BoundedInitialHistory ℱ τ ξ)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin m → EuclideanSpace ℝ (Fin d)}
    (h21 : Assumption21 f g) (hdb : AssumptionDanbian f)
    (hdiag : DiagonalOneSidedLipschitz f)
    {a b : Fin d → Fin d → ℝ} (h22 : ComponentwiseKhasminskiiMatrix f g a b)
    {ε : ℝ} {p : Fin d → ℝ} (hcs3 : ConditionChangshu3 a b ε p)
    {K : ℝ} (hK : LinearGrowthDrift K f) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ∃ β > 0, ∃ Δ₀ > 0, ∀ Δ ∈ Set.Ioc 0 Δ₀, ∀ mBar : ℕ, (τ : ℝ) = (mBar : ℝ) * Δ →
      (∃ X, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X ∧
        IsDiscreteMSES P Δ β X ∧ IsDiscreteASES P Δ β X) ∧
      ∀ X Y, IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar X →
        IsThetaEulerScheme ℱ B τ τf ξ f g θ Δ mBar Y →
        ∀ k : ℤ, -(mBar : ℤ) ≤ k → ∀ ω, X k ω = Y k ω := by
  obtain ⟨L, hL_pos, hdb'⟩ := assumptionDanbian_iff.mp hdb
  obtain ⟨L_diag, hLd_pos, hdiag'⟩ := diagonalOneSidedLipschitz_iff.mp hdiag
  obtain ⟨β, hβ, Δ₁, hΔ₁, hstab⟩ := theorem_num1_of_scheme hB hτf hξ h21 h22 hcs3 hK hθ
  let Δ₀ : ℝ := min Δ₁ (min (1 / (2 * L + 1)) (1 / (2 * L_diag + 1)))
  refine ⟨β, hβ, Δ₀, lt_min hΔ₁ (lt_min (by positivity) (by positivity)), fun Δ hΔ mBar hτ_eq ↦ ?_⟩
  have hΔ_stab : Δ ∈ Set.Ioc 0 Δ₁ := ⟨hΔ.1, hΔ.2.trans (min_le_left _ _)⟩
  have hLθΔ : L * θ * Δ < 1 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * L + 1 by positivity)).mp
      (hΔ.2.trans ((min_le_right _ _).trans (min_le_left _ _)))
    nlinarith [hθ.1, hθ.2, hΔ.1]
  have hLdθΔ : L_diag * θ * Δ < 1 := by
    have h1 := (le_div_iff₀ (show 0 < 2 * L_diag + 1 by positivity)).mp
      (hΔ.2.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith [hθ.1, hθ.2, hΔ.1]
  obtain ⟨⟨X, hX⟩, huniq⟩ := existsUnique_isThetaEulerScheme_of_diagonalOneSided hB hτf hΔ.1
    hτ_eq hξ h21 hL_pos hdb' hLd_pos hdiag' hθ.1 hLθΔ hLdθΔ
  exact ⟨⟨X, hX, hstab Δ hΔ_stab mBar hτ_eq X hX⟩, huniq⟩

end ThetaEulerStabilityTheorems

end Papers.arxiv_2306_12116

end
end
