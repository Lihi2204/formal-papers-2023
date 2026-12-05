module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daria Bolbot, Dimitrios Mitsotakis,
   Athanasios E. Tzavaras, "Dispersive shocks in diffusive-dispersive approximations of
   elasticity and quantum-hydrodynamics", arXiv:2301.00197, https://arxiv.org/abs/2301.00197.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00197.WeakFrictionGronwall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Weak-Friction Cycle Decay, Length Scale `O(1/c)`, and Sharp Lower Energy Dissipation

Formalizes the large-energy cycle decay and length-scale part of Section 3.2 Part 2 of
Bolbot–Mitsotakis–Tzavaras (`arXiv:2301.00197`, `mod-disp.tex` lines 1002–1110):

1. **Convex well**: `exists_bistable_convex_well_params` and `exists_bistable_convex_well_le`.
2. **Large-energy oscillations**: `bistable_large_energy_cycle_bounds` (Lemma 5 `LNE`,
   `\eqref{decay0}`, `\eqref{decay}`) and `bistable_large_energy_length_scale`
   (`\eqref{length-scale}`).
3. **Sharp lower energy dissipation**: `bistableEnergy_deriv_ge_neg_two_mul` and
   `bistableEnergy_ge_exp_neg_two_mul` (repairing `mod-disp.tex` lines 1107–1110).
-/

public section
noncomputable section
open Filter MeasureTheory Set Topology

namespace Papers.arxiv_2301_00197

/-! ### 1. Elementary Calculus, ODE Time-Bound, and Energy Helpers -/

private lemma contPhiStress_local {φ : ℝ → ℝ} {S : Set ℝ} {uₗ uᵣ : ℝ}
    (hφ : ContinuousOn φ S) : ContinuousOn (phiStress φ uₗ uᵣ) S := by
  rw [phiStress_def]
  exact (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).sub
    (hφ.sub continuousOn_const)

private lemma sq_div_ten_le_add_exp_neg_sub_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3 / 2) :
    x ^ 2 / 10 ≤ x + Real.exp (-x) - 1 := by
  have hexp3 : Real.exp (3 : ℝ) < 25 := by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have hexp32 : Real.exp (3 / 2 : ℝ) < 5 := by
    nlinarith [Real.exp_pos (3 / 2 : ℝ),
      show (Real.exp (3 / 2 : ℝ)) ^ 2 = Real.exp 3 by rw [sq, ← Real.exp_add]; norm_num]
  have h15 : (1 / 5 : ℝ) ≤ Real.exp (-(3 / 2 : ℝ)) := by
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) hexp32.le
  let h : ℝ → ℝ := fun t ↦ t + Real.exp (-t) - 1 - t ^ 2 / 10
  let h' : ℝ → ℝ := fun t ↦ 1 - Real.exp (-t) - t / 5
  have hd_h' : ∀ t, HasDerivAt h' (Real.exp (-t) - 1 / 5) t := fun t ↦
    (((hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_id' t).fun_neg).exp).fun_sub
      ((hasDerivAt_id' t).div_const 5)).congr_deriv (by ring)
  have hh'_nn : ∀ t ∈ Icc (0 : ℝ) (3 / 2), 0 ≤ h' t := fun t ht ↦ by
    have hmono : MonotoneOn h' (Icc 0 (3 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
      (by fun_prop) (fun s _ ↦ (hd_h' s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hd_h' s).deriv]
        have hs' : s ≤ 3 / 2 := (interior_Icc (a := (0 : ℝ)) (b := 3 / 2) ▸ hs).2.le
        linarith [h15, Real.exp_le_exp.mpr (by linarith : -(3 / 2 : ℝ) ≤ -s)]
    simpa [h'] using hmono (left_mem_Icc.mpr (by norm_num)) ht ht.1
  have hd_h : ∀ t, HasDerivAt h (h' t) t := fun t ↦
    ((((hasDerivAt_id' t).fun_add ((hasDerivAt_id' t).fun_neg).exp).sub_const 1).fun_sub
      ((hasDerivAt_pow 2 t).div_const 10)).congr_deriv (by dsimp [h']; ring)
  have hmono_h : MonotoneOn h (Icc 0 (3 / 2)) := monotoneOn_of_deriv_nonneg (convex_Icc 0 (3 / 2))
    (by fun_prop) (fun s _ ↦ (hd_h s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [(hd_h s).deriv]; exact hh'_nn s (interior_subset hs)
  have hx := hmono_h (left_mem_Icc.mpr (by norm_num)) ⟨hx0, hx1⟩ hx0
  simp only [h, zero_add, neg_zero, Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hx
  linarith

private lemma exp_int_lower_bound {w v f : ℝ → ℝ} {c p q B : ℝ}
    (hc : 0 < c) (_hpq : p ≤ q) (_hB : 0 ≤ B)
    (hw : ∀ t ∈ Icc p q, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Icc p q, HasDerivAt v (-c * v t + f t) t)
    (hv_cont : ContinuousOn v (Icc p q)) (hf_cont : ContinuousOn f (Icc p q))
    (hvp : 0 ≤ v p) (hf_lb : ∀ t ∈ Icc p q, B ≤ f t) :
    ∀ τ ∈ Icc p q,
      (B / c ^ 2) * (c * (τ - p) + Real.exp (-(c * (τ - p))) - 1) ≤ w τ - w p := by
  intro τ hτ
  let g : ℝ → ℝ := fun s ↦ Real.exp (c * s) * v s
  have hg_deriv : ∀ s ∈ Icc p q, HasDerivAt g (Real.exp (c * s) * f s) s := fun s hs ↦
    ((((hasDerivAt_id' s).const_mul c).exp).fun_mul (hv s hs)).congr_deriv (by ring)
  have hcont_ef : ContinuousOn (fun s ↦ Real.exp (c * s) * f s) (Icc p q) :=
    (Continuous.continuousOn (by fun_prop)).mul hf_cont
  have hv_lb : ∀ t ∈ Icc p τ, (B / c) * (1 - Real.exp (-(c * (t - p)))) ≤ v t := fun t ht ↦ by
    have hsub_icc : uIcc p t ⊆ Icc p q :=
      uIcc_of_le ht.1 ▸ Icc_subset_Icc_right (ht.2.trans hτ.2)
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hg_deriv s (hsub_icc hs)) ((hcont_ef.mono hsub_icc).intervalIntegrable)
    have hB_cont : Continuous (fun s : ℝ ↦ B * Real.exp (c * s)) := by fun_prop
    have hint_B : ∫ s in p..t, B * Real.exp (c * s) =
        (B / c) * (Real.exp (c * t) - Real.exp (c * p)) := by
      have hd : ∀ s ∈ uIcc p t,
          HasDerivAt (fun r ↦ (B / c) * Real.exp (c * r)) (B * Real.exp (c * s)) s := fun s _ ↦
        ((((hasDerivAt_id' s).const_mul c).exp).const_mul (B / c)).congr_deriv
          (by field_simp [hc.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hB_cont.intervalIntegrable p t)]; ring
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
      (hB_cont.intervalIntegrable p t) ((hcont_ef.mono hsub_icc).intervalIntegrable) fun s hs ↦ by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (hf_lb s ⟨hs.1, hs.2.trans (ht.2.trans hτ.2)⟩)
          (Real.exp_pos _).le
    rw [hint_B, hsub] at hmono
    have hgt : (B / c) * (Real.exp (c * t) - Real.exp (c * p)) ≤ Real.exp (c * t) * v t := by
      have h0 : 0 ≤ Real.exp (c * p) * v p := mul_nonneg (Real.exp_pos _).le hvp
      dsimp [g] at hmono; linarith
    have hmul := mul_le_mul_of_nonneg_left hgt (Real.exp_pos (-(c * t))).le
    have h1 : Real.exp (-(c * t)) * ((B / c) * (Real.exp (c * t) - Real.exp (c * p))) =
        (B / c) * (1 - Real.exp (-(c * (t - p)))) := by
      rw [mul_left_comm, mul_sub, ← Real.exp_add, ← Real.exp_add]; ring_nf; simp
    have h2 : Real.exp (-(c * t)) * (Real.exp (c * t) * v t) = v t := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    linarith
  have hsub_τ : uIcc p τ ⊆ Icc p q := uIcc_of_le hτ.1 ▸ Icc_subset_Icc_right hτ.2
  have hw_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hw t (hsub_τ ht)) ((hv_cont.mono hsub_τ).intervalIntegrable)
  have hint_cont : Continuous (fun t ↦ (B / c) * (1 - Real.exp (-(c * (t - p))))) := by fun_prop
  have hint_rhs : ∫ t in p..τ, (B / c) * (1 - Real.exp (-(c * (t - p)))) =
      (B / c ^ 2) * (c * (τ - p) + Real.exp (-(c * (τ - p))) - 1) := by
    have hd : ∀ t ∈ uIcc p τ, HasDerivAt
        (fun s ↦ (B / c ^ 2) * (c * (s - p) + Real.exp (-(c * (s - p))) - 1))
        ((B / c) * (1 - Real.exp (-(c * (t - p))))) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s ↦ c * (s - p)) c t :=
        (((hasDerivAt_id' t).sub_const p).const_mul c).congr_deriv (by ring)
      have h2 : HasDerivAt (fun s ↦ Real.exp (-(c * (s - p))))
          (-c * Real.exp (-(c * (t - p)))) t :=
        ((h1.fun_neg).exp).congr_deriv (by ring)
      refine (((h1.fun_add h2).sub_const 1).const_mul (B / c ^ 2)).congr_deriv ?_
      field_simp [hc.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_cont.intervalIntegrable p τ)]
    simp [sub_self, Real.exp_zero]
  have hmono2 := intervalIntegral.integral_mono_on (μ := volume) hτ.1
    (hint_cont.intervalIntegrable p τ) ((hv_cont.mono hsub_τ).intervalIntegrable) hv_lb
  rw [hint_rhs, hw_sub] at hmono2; exact hmono2

private lemma exp_int_time_bound_of_small {w v f : ℝ → ℝ} {c p q B D : ℝ}
    (hc : 0 < c) (hpq : p ≤ q) (hB : 0 < B)
    (hw : ∀ t ∈ Icc p q, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Icc p q, HasDerivAt v (-c * v t + f t) t)
    (hv_cont : ContinuousOn v (Icc p q)) (hf_cont : ContinuousOn f (Icc p q))
    (hvp : 0 ≤ v p) (hv_nn : ∀ t ∈ Icc p q, 0 ≤ v t) (hf_lb : ∀ t ∈ Icc p q, B ≤ f t)
    (hw_bd : w q - w p ≤ D) (hsmall : 2 * D < B / c ^ 2) :
    q - p ≤ Real.sqrt (10 * D / B) := by
  have hexp := exp_int_lower_bound hc hpq hB.le hw hv hv_cont hf_cont hvp hf_lb
  have hc_dt : c * (q - p) < 3 / 2 := by
    by_contra hge; push Not at hge
    let τ := p + 3 / (2 * c)
    have hτp : p ≤ τ := by
      have hpos : 0 < 3 / (2 * c) := div_pos (by norm_num) (by positivity)
      dsimp [τ]; linarith
    have hτq : τ ≤ q := by
      have h1 : 3 / (2 * c) ≤ q - p := (div_le_iff₀ (by positivity)).mpr (by linarith)
      dsimp [τ]; linarith
    have hmono_w := monotoneOn_of_deriv_nonneg (convex_Icc p q)
      (fun t ht ↦ (hw t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hw t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hw t (interior_subset ht)).deriv]; exact hv_nn t (interior_subset ht)
    have hstep := hexp τ ⟨hτp, hτq⟩
    have hcτ : c * (τ - p) = 3 / 2 := by dsimp [τ]; field_simp [hc.ne']; ring
    rw [hcτ] at hstep
    have hhalf : (B / c ^ 2) * (1 / 2) ≤ w τ - w p :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-(3 / 2 : ℝ))]) (by positivity)).trans
        hstep
    have hwτ : w τ - w p ≤ D := (sub_le_sub_right (hmono_w ⟨hτp, hτq⟩
      (right_mem_Icc.mpr hpq) hτq) (w p)).trans hw_bd
    have hle : B / (2 * c ^ 2) ≤ D := by
      linarith [show B / c ^ 2 * (1 / 2) = B / (2 * c ^ 2) by ring]
    rw [lt_div_iff₀ (sq_pos_of_pos hc)] at hsmall
    rw [div_le_iff₀ (by positivity)] at hle; linarith
  have hsq10 := sq_div_ten_le_add_exp_neg_sub_one (mul_nonneg hc.le (sub_nonneg.mpr hpq)) hc_dt.le
  have hlow := (mul_le_mul_of_nonneg_left hsq10 (by positivity : 0 ≤ B / c ^ 2)).trans
    ((hexp q (right_mem_Icc.mpr hpq)).trans hw_bd)
  have heq : (B / c ^ 2) * ((c * (q - p)) ^ 2 / 10) = (B / 10) * (q - p) ^ 2 := by
    field_simp [hc.ne']
  rw [heq] at hlow
  have hsq_le : (q - p) ^ 2 ≤ 10 * D / B := by rw [le_div_iff₀ hB]; linarith
  rw [← Real.sqrt_sq (sub_nonneg.mpr hpq)]; exact Real.sqrt_le_sqrt hsq_le

private lemma quad_time_bound_of_deriv_le_neg {w v f : ℝ → ℝ} {c p q B D : ℝ}
    (hc : 0 ≤ c) (hpq : p ≤ q) (hB : 0 < B)
    (hw : ∀ t ∈ Icc p q, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Icc p q, HasDerivAt v (-c * v t + f t) t)
    (hv_cont : ContinuousOn v (Icc p q)) (hv_nn : ∀ t ∈ Icc p q, 0 ≤ v t)
    (hf_ub : ∀ t ∈ Icc p q, f t ≤ -B) (hw_bd : w q - w p ≤ D) :
    q - p ≤ Real.sqrt (2 * D / B) := by
  have hanti : AntitoneOn (fun s ↦ v s + B * s) (Icc p q) := antitoneOn_of_deriv_nonpos
    (convex_Icc p q) (hv_cont.add (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ ((hv s (interior_subset hs)).fun_add ((hasDerivAt_id' s).const_mul B)
      ).differentiableAt.differentiableWithinAt)
    fun s hs ↦ by
      have hs' := interior_subset hs
      have hd : HasDerivAt (fun t ↦ v t + B * t) (-c * v s + f s + B) s :=
        ((hv s hs').fun_add ((hasDerivAt_id' s).const_mul B)).congr_deriv (by ring)
      rw [hd.deriv]; nlinarith [hv_nn s hs', hf_ub s hs']
  have hv_lb : ∀ t ∈ Icc p q, B * (q - t) ≤ v t := fun t ht ↦ by
    have h1 := hanti ht (right_mem_Icc.mpr hpq) ht.2
    dsimp only at h1; linarith [hv_nn q (right_mem_Icc.mpr hpq)]
  have hw_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hw t (uIcc_of_le hpq ▸ ht)) ((uIcc_of_le hpq ▸ hv_cont).intervalIntegrable)
  have hi_B : IntervalIntegrable (fun t ↦ B * (q - t)) volume p q :=
    (continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable p q
  have hint_B : ∫ t in p..q, B * (q - t) = (B / 2) * (q - p) ^ 2 := by
    have hd : ∀ t ∈ uIcc p q, HasDerivAt (fun s ↦ -(B / 2) * (q - s) ^ 2) (B * (q - t)) t :=
      fun t _ ↦ ((((hasDerivAt_id' t).const_sub q).pow 2).const_mul (-(B / 2))).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi_B]; ring
  have hmono := intervalIntegral.integral_mono_on hpq hi_B
    ((uIcc_of_le hpq ▸ hv_cont).intervalIntegrable) hv_lb
  rw [hint_B, hw_sub] at hmono
  have hsq : (q - p) ^ 2 ≤ 2 * D / B := by rw [le_div_iff₀ hB]; linarith
  rw [← Real.sqrt_sq (sub_nonneg.mpr hpq)]; exact Real.sqrt_le_sqrt hsq

private lemma mid_region_time_bound {w v : ℝ → ℝ} {p q : ℝ} (v_min : ℝ)
    (hpq : p ≤ q) (hv_min : 0 < v_min)
    (hw : ∀ t ∈ Icc p q, HasDerivAt w (v t) t)
    (hv_cont : ContinuousOn v (Icc p q)) (hv_lb : ∀ t ∈ Icc p q, v_min ≤ v t) :
    q - p ≤ (w q - w p) / v_min := by
  have hw_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hw t (uIcc_of_le hpq ▸ ht)) ((uIcc_of_le hpq ▸ hv_cont).intervalIntegrable)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hpq intervalIntegrable_const
    ((uIcc_of_le hpq ▸ hv_cont).intervalIntegrable) hv_lb
  rw [intervalIntegral.integral_const, smul_eq_mul, hw_sub] at hmono
  exact (le_div_iff₀ hv_min).mpr hmono

private lemma inv_sqrt_nat_le_two_sub (k : ℕ) :
    1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
  have hn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hnp : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hsq : (2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))) ^ 2 < (2 * (k : ℝ) + 1) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; ring_nf; linarith
  have hlt : 2 * Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) < 2 * (k : ℝ) + 1 :=
    (sq_lt_sq₀ (by positivity) (by positivity)).mp hsq
  have hmul : 1 ≤ 2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) *
      Real.sqrt ((k + 1 : ℕ) : ℝ) := by
    rw [mul_assoc, sub_mul, Real.mul_self_sqrt hnp.le, ← Real.sqrt_mul hn, hcast]; linarith
  rwa [div_le_iff₀ (Real.sqrt_pos.mpr hnp)]

private lemma bistableEnergy_drop_from_atBot_gen {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c : ℝ}
    {u_c : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Icc uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ)) :
    Tendsto (fun R ↦ c * ∫ t in (-R)..0, (deriv u_c t) ^ 2) atTop
      (𝓝 (bistableMaxEnergy φ uₗ uᵣ - bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0))) := by
  obtain ⟨_, _, _, _, _, _, hE_bot, _⟩ :=
    bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu hu_mem hbot htop
  refine ((hE_bot.comp tendsto_neg_atTop_atBot).sub tendsto_const_nhds).congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun R _ ↦ ?_)
  have hsub := bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
    (hu.on (uIcc (-R) 0)) (fun t _ ↦ hu_mem t)
  dsimp only [Function.comp_def]; linarith

/-! ### 2. Convex Well Parameters and Quadratic Potential Bounds -/

private lemma strictAntiOn_bistablePotential_left {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    StrictAntiOn (bistablePotential φ uᵣ) (Icc uₗ uᵣ) := by
  obtain ⟨_, _, hsE, _, _⟩ := h.elasticity_embedding
  have hst := strictAntiOn_twPotential_left h.lt_mid hsE
    (contPhiStress_local (hφ.mono (Icc_subset_Icc_right h.lt_barrier.le)))
  exact fun x hx y hy hxy ↦ by
    have h1 := hst hx hy hxy
    rwa [twPotential_phiStress h.left_zero, twPotential_phiStress h.left_zero] at h1

private lemma strictMonoOn_bistablePotential_right {φ : ℝ → ℝ} {uₗ uᵣ u_s : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s)) :
    StrictMonoOn (bistablePotential φ uᵣ) (Icc uᵣ u_s) := by
  obtain ⟨hrh, _, _, hoE, _⟩ := h.elasticity_embedding
  have hst := strictMonoOn_twPotential_right hoE hrh
    (contPhiStress_local (hφ.mono (Icc_subset_Icc_left h.lt_mid.le)))
  exact fun x hx y hy hxy ↦ by
    have h1 := hst hx hy hxy
    rwa [twPotential_phiStress h.left_zero, twPotential_phiStress h.left_zero] at h1

private lemma mem_Icc_well_of_bistablePotential_le {φ : ℝ → ℝ} {uₗ uᵣ u_s α β E_w u : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ : ContinuousOn φ (Icc uₗ u_s))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : bistablePotential φ uᵣ (uᵣ - α) = E_w)
    (hΦβ : bistablePotential φ uᵣ (uᵣ + β) = E_w)
    (hu : u ∈ Icc uₗ u_s) (hΦu : bistablePotential φ uᵣ u ≤ E_w) :
    u ∈ Icc (uᵣ - α) (uᵣ + β) := by
  refine ⟨by_contra fun hlt ↦ ?_, by_contra fun hgt ↦ ?_⟩
  · push Not at hlt
    have hs := strictAntiOn_bistablePotential_left h hφ ⟨hu.1, by linarith⟩
      ⟨hα_lo, by linarith⟩ hlt
    linarith
  · push Not at hgt
    have hs := strictMonoOn_bistablePotential_right h hφ ⟨by linarith, hβ_hi⟩
      ⟨by linarith, hu.2⟩ hgt
    linarith

private lemma bistablePotential_quad_bounds_of_deriv_bounds {φ : ℝ → ℝ} {U : Set ℝ}
    {uᵣ a b m M : ℝ} (hU_open : IsOpen U) (hU_sub : Icc a b ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (ha : a ≤ uᵣ) (hb : uᵣ ≤ b) (hφr : φ uᵣ = 0)
    (hderiv : ∀ z ∈ Icc a b, m ≤ deriv φ z ∧ deriv φ z ≤ M) :
    (∀ u ∈ Icc a b,
      m / 2 * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
      bistablePotential φ uᵣ u ≤ M / 2 * (u - uᵣ) ^ 2) ∧
    (∀ u ∈ Icc uᵣ b, m * (u - uᵣ) ≤ φ u ∧ φ u ≤ M * (u - uᵣ)) ∧
    (∀ u ∈ Icc a uᵣ, m * (uᵣ - u) ≤ -φ u ∧ -φ u ≤ M * (uᵣ - u)) := by
  have hdiff : ∀ z ∈ Icc a b, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.differentiableOn one_ne_zero z (hU_sub hz)).differentiableAt (hU_open.mem_nhds (hU_sub hz))
  have hφ_cont : ContinuousOn φ (Icc a b) := hφ.continuousOn.mono hU_sub
  have hsec_R : ∀ u ∈ Icc uᵣ b, m * (u - uᵣ) ≤ φ u ∧ φ u ≤ M * (u - uᵣ) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · simp [hφr]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
        (hφ_cont.mono (Icc_subset_Icc ha hu.2))
        fun z hz ↦ (hdiff z ⟨ha.trans hz.1.le, hz.2.le.trans hu.2⟩).hasDerivAt
      have hdξ := hderiv ξ ⟨ha.trans hξ.1.le, hξ.2.le.trans hu.2⟩
      have hφ_eq : φ u = deriv φ ξ * (u - uᵣ) := by
        have := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm; rwa [hφr, sub_zero] at this
      rw [hφ_eq]
      exact ⟨mul_le_mul_of_nonneg_right hdξ.1 (sub_nonneg.mpr hu.1),
        mul_le_mul_of_nonneg_right hdξ.2 (sub_nonneg.mpr hu.1)⟩
  have hsec_L : ∀ u ∈ Icc a uᵣ, m * (uᵣ - u) ≤ -φ u ∧ -φ u ≤ M * (uᵣ - u) := fun u hu ↦ by
    rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · simp [hφr]
    · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (deriv φ) hlt
        (hφ_cont.mono (Icc_subset_Icc hu.1 hb))
        fun z hz ↦ (hdiff z ⟨hu.1.trans hz.1.le, hz.2.le.trans hb⟩).hasDerivAt
      have hdξ := hderiv ξ ⟨hu.1.trans hξ.1.le, hξ.2.le.trans hb⟩
      have hφ_eq : -φ u = deriv φ ξ * (uᵣ - u) := by
        have := (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm; rwa [hφr, zero_sub] at this
      rw [hφ_eq]
      exact ⟨mul_le_mul_of_nonneg_right hdξ.1 (sub_nonneg.mpr hu.2),
        mul_le_mul_of_nonneg_right hdξ.2 (sub_nonneg.mpr hu.2)⟩
  refine ⟨fun u hu ↦ ?_, hsec_R, hsec_L⟩
  rcases le_or_gt uᵣ u with hur | hru
  · have hlin : ∫ z in uᵣ..u, (z - uᵣ) = (u - uᵣ) ^ 2 / 2 := by
      have hd : ∀ z ∈ uIcc uᵣ u, HasDerivAt (fun x ↦ (x - uᵣ) ^ 2 / 2) (z - uᵣ) z := fun z _ ↦
        (((hasDerivAt_id' z).sub_const uᵣ).pow 2 |>.div_const 2).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_id.sub continuous_const).intervalIntegrable uᵣ u)]; simp
    have hi_φ : IntervalIntegrable φ volume uᵣ u :=
      (hφ_cont.mono (uIcc_of_le hur ▸ Icc_subset_Icc ha hu.2)).intervalIntegrable
    have hi_lin : IntervalIntegrable (fun z ↦ z - uᵣ) volume uᵣ u :=
      (continuous_id.sub continuous_const).intervalIntegrable uᵣ u
    have hlo := intervalIntegral.integral_mono_on hur (hi_lin.const_mul m) hi_φ
      fun z hz ↦ (hsec_R z ⟨hz.1, hz.2.trans hu.2⟩).1
    have hhi := intervalIntegral.integral_mono_on hur hi_φ (hi_lin.const_mul M)
      fun z hz ↦ (hsec_R z ⟨hz.1, hz.2.trans hu.2⟩).2
    rw [intervalIntegral.integral_const_mul, hlin, ← bistablePotential_apply] at hlo hhi
    exact ⟨by linarith, by linarith⟩
  · have hlin : ∫ z in u..uᵣ, (uᵣ - z) = (u - uᵣ) ^ 2 / 2 := by
      have hd : ∀ z ∈ uIcc u uᵣ, HasDerivAt (fun x ↦ -((uᵣ - x) ^ 2 / 2)) (uᵣ - z) z :=
        fun z _ ↦
          ((((hasDerivAt_id' z).const_sub uᵣ).pow 2 |>.div_const 2).neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub continuous_id).intervalIntegrable u uᵣ)]; ring
    have hi_negφ : IntervalIntegrable (fun z ↦ -φ z) volume u uᵣ :=
      (hφ_cont.neg.mono (uIcc_of_le hru.le ▸ Icc_subset_Icc hu.1 hb)).intervalIntegrable
    have hi_lin : IntervalIntegrable (fun z ↦ uᵣ - z) volume u uᵣ :=
      (continuous_const.sub continuous_id).intervalIntegrable u uᵣ
    have hlo := intervalIntegral.integral_mono_on hru.le (hi_lin.const_mul m) hi_negφ
      fun z hz ↦ (hsec_L z ⟨hu.1.trans hz.1, hz.2⟩).1
    have hhi := intervalIntegral.integral_mono_on hru.le hi_negφ (hi_lin.const_mul M)
      fun z hz ↦ (hsec_L z ⟨hu.1.trans hz.1, hz.2⟩).2
    rw [intervalIntegral.integral_const_mul, hlin, intervalIntegral.integral_neg,
      ← intervalIntegral.integral_symm, ← bistablePotential_apply] at hlo hhi
    exact ⟨by linarith, by linarith⟩

/-- Existence of a convex potential well `[uᵣ - α, uᵣ + β] ⊆ (uₗ, u_s)` with uniform positive
derivative bounds `0 < m ≤ φ'(u) ≤ M` and quadratic potential bounds
`(m/2)(u - uᵣ)² ≤ Φ(u) ≤ (M/2)(u - uᵣ)²`. -/
theorem exists_bistable_convex_well_params {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) :
    ∃ α β E_m m M : ℝ, 0 < α ∧ 0 < β ∧ 0 < E_m ∧ 0 < m ∧ m < M ∧
      uₗ < uᵣ - α ∧ uᵣ + β < u_s ∧
      bistablePotential φ uᵣ (uᵣ - α) = E_m ∧
      bistablePotential φ uᵣ (uᵣ + β) = E_m ∧
      E_m < bistableMaxEnergy φ uₗ uᵣ ∧
      (∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m ≤ deriv φ u ∧ deriv φ u ≤ M) ∧
      (∀ u ∈ Icc (uᵣ - α) (uᵣ + β),
        m / 2 * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
        bistablePotential φ uᵣ u ≤ M / 2 * (u - uᵣ) ^ 2) := by
  obtain ⟨hrh, hL, hsE, hoE, _⟩ := h.elasticity_embedding
  have hσ_cd := contDiffOn_phiStress uₗ uᵣ hφ
  obtain ⟨α, β, E_m, hα, hβ, hEm, hα_lo, hβ_hi, hΦα, hΦβ, hEm_max, hwell_lt⟩ :=
    exists_convex_well_params h.lt_mid hL hsE hoE hrh hU_open hU_sub hσ_cd
  have hwell_sub : Icc (uᵣ - α) (uᵣ + β) ⊆ U :=
    (Icc_subset_Icc hα_lo.le hβ_hi.le).trans hU_sub
  obtain ⟨m, M, hm, hmM, hwell⟩ := exists_convex_well_deriv_bounds (by linarith : uᵣ - α ≤ uᵣ + β)
    hU_open hwell_sub hσ_cd hwell_lt
  have hderiv : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m ≤ deriv φ u ∧ deriv φ u ≤ M := fun u hu ↦ by
    have hd_φ : DifferentiableAt ℝ φ u :=
      (hφ.differentiableOn one_ne_zero u (hwell_sub hu)).differentiableAt
        (hU_open.mem_nhds (hwell_sub hu))
    have h1 := hwell u hu; rw [deriv_phiStress hd_φ] at h1; exact ⟨by linarith, by linarith⟩
  have hquad := bistablePotential_quad_bounds_of_deriv_bounds hU_open hwell_sub hφ
    (by linarith) (by linarith) h.right_zero hderiv
  rw [twPotential_phiStress h.left_zero] at hΦα hΦβ
  rw [potentialMaxEnergy_phiStress h.left_zero] at hEm_max
  exact ⟨α, β, E_m, m, M, hα, hβ, hEm, hm, hmM, hα_lo, hβ_hi, hΦα, hΦβ, hEm_max, hderiv, hquad.1⟩

/-- Convex potential well at an energy level `E_w ≤ E_req` for any `E_req > 0`. -/
theorem exists_bistable_convex_well_le {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s E_req : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hE_req : 0 < E_req) :
    ∃ α β E_w m M : ℝ, 0 < α ∧ 0 < β ∧ 0 < E_w ∧ E_w ≤ E_req ∧ 0 < m ∧ m < M ∧
      uₗ < uᵣ - α ∧ uᵣ + β < u_s ∧
      bistablePotential φ uᵣ (uᵣ - α) = E_w ∧
      bistablePotential φ uᵣ (uᵣ + β) = E_w ∧
      E_w < bistableMaxEnergy φ uₗ uᵣ ∧
      (∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m ≤ deriv φ u ∧ deriv φ u ≤ M) ∧
      (∀ u ∈ Icc (uᵣ - α) (uᵣ + β),
        m / 2 * (u - uᵣ) ^ 2 ≤ bistablePotential φ uᵣ u ∧
        bistablePotential φ uᵣ u ≤ M / 2 * (u - uᵣ) ^ 2) := by
  obtain ⟨α₀, β₀, E_c, m, M, hα₀, hβ₀, hEc, hm, hmM, hα_lo, hβ_hi, hΦα₀, hΦβ₀, hEc_max, hderiv₀,
    _⟩ := exists_bistable_convex_well_params hU_open hU_sub hφ h
  let E_w := min E_req E_c
  have hEw_pos : 0 < E_w := lt_min hE_req hEc
  have hEw_le_req : E_w ≤ E_req := min_le_left _ _
  have hEw_le_c : E_w ≤ E_c := min_le_right _ _
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hΦ_cont : ContinuousOn (bistablePotential φ uᵣ) (Icc uₗ u_s) := by
    have hc := continuous_twPotential_of_continuousOn (σ := phiStress φ uₗ uᵣ)
      (uₗ := uₗ) (s := phiSpeed φ uᵣ) (convex_Icc uₗ u_s) ⟨h.lt_mid.le, h.lt_barrier.le⟩
      (contPhiStress_local (uₗ := uₗ) (uᵣ := uᵣ) hφ_cont)
    exact hc.congr fun x _ ↦ (twPotential_phiStress h.left_zero uᵣ x).symm
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc' (by linarith : uᵣ - α₀ ≤ uᵣ)
    (hΦ_cont.mono (Icc_subset_Icc hα_lo.le h.lt_barrier.le))
    (by rw [bistablePotential_right, hΦα₀]; exact ⟨hEw_pos.le, hEw_le_c⟩)
  obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Icc (by linarith : uᵣ ≤ uᵣ + β₀)
    (hΦ_cont.mono (Icc_subset_Icc h.lt_mid.le hβ_hi.le))
    (by rw [bistablePotential_right, hΦβ₀]; exact ⟨hEw_pos.le, hEw_le_c⟩)
  have ha_lt : a < uᵣ := by
    by_contra hge; push Not at hge
    rw [le_antisymm ha_mem.2 hge, bistablePotential_right] at ha_eq; linarith
  have hb_gt : uᵣ < b := by
    by_contra hle; push Not at hle
    rw [le_antisymm hle hb_mem.1, bistablePotential_right] at hb_eq; linarith
  let α := uᵣ - a; let β := b - uᵣ
  have hsub : Icc (uᵣ - α) (uᵣ + β) ⊆ Icc (uᵣ - α₀) (uᵣ + β₀) :=
    Icc_subset_Icc (by dsimp [α]; linarith [ha_mem.1]) (by dsimp [β]; linarith [hb_mem.2])
  have hderiv : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), m ≤ deriv φ u ∧ deriv φ u ≤ M :=
    fun u hu ↦ hderiv₀ u (hsub hu)
  have hquad := bistablePotential_quad_bounds_of_deriv_bounds hU_open
    (hsub.trans ((Icc_subset_Icc hα_lo.le hβ_hi.le).trans hU_sub)) hφ
    (by dsimp [α]; linarith [ha_lt]) (by dsimp [β]; linarith [hb_gt]) h.right_zero hderiv
  exact ⟨α, β, E_w, m, M, sub_pos.mpr ha_lt, sub_pos.mpr hb_gt, hEw_pos, hEw_le_req, hm, hmM,
    by dsimp [α]; linarith [hα_lo, ha_mem.1], by dsimp [β]; linarith [hβ_hi, hb_mem.2],
    by simpa [α] using ha_eq, by simpa [β] using hb_eq, hEw_le_c.trans_lt hEc_max, hderiv,
    hquad.1⟩

/-! ### 3. Large-Energy Cycle Bounds (Lemma 5 `LNE`) and Length Scale `\eqref{length-scale}` -/

private lemma bistablePotential_sub_left_le {φ : ℝ → ℝ} {uₗ uᵣ u_s M_φ u : ℝ}
    (hφ : ContinuousOn φ (Icc uₗ u_s)) (hu : u ∈ Icc uₗ uᵣ) (hur : uᵣ ≤ u_s)
    (hMφ_ub : ∀ z ∈ Icc uₗ u_s, |φ z| ≤ M_φ) :
    bistableMaxEnergy φ uₗ uᵣ - bistablePotential φ uᵣ u ≤ M_φ * (u - uₗ) := by
  rw [bistableMaxEnergy_apply, bistablePotential_apply, bistablePotential_apply,
    intervalIntegral.integral_symm uₗ uᵣ, intervalIntegral.integral_symm u uᵣ,
    ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
  have hi₁ : IntervalIntegrable (fun z ↦ -φ z) volume uₗ u :=
    (hφ.neg.mono (uIcc_of_le hu.1 ▸ Icc_subset_Icc_right (hu.2.trans hur))).intervalIntegrable
  have hi₂ : IntervalIntegrable (fun z ↦ -φ z) volume u uᵣ :=
    (hφ.neg.mono (uIcc_of_le hu.2 ▸ Icc_subset_Icc hu.1 hur)).intervalIntegrable
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hu.1 hi₁ intervalIntegrable_const
    fun z hz ↦ (neg_le_abs (φ z)).trans (hMφ_ub z ⟨hz.1, hz.2.trans (hu.2.trans hur)⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono; linarith

private lemma three_region_half_cycle_bounds {w v f : ℝ → ℝ}
    {c p t₁ t₂ q B₁ D₁ v_min v_max B₂ D₂ : ℝ}
    (hc : 0 < c) (hp1 : p ≤ t₁) (h12 : t₁ ≤ t₂) (h2q : t₂ ≤ q)
    (hB1 : 0 < B₁) (hv_min : 0 < v_min) (hv_max : 0 < v_max) (hB2 : 0 < B₂)
    (hw : ∀ t ∈ Icc p q, HasDerivAt w (v t) t)
    (hv : ∀ t ∈ Icc p q, HasDerivAt v (-c * v t + f t) t)
    (hv_cont : ContinuousOn v (Icc p q)) (hf_cont : ContinuousOn f (Icc p q))
    (hvp : 0 ≤ v p) (hv_nn : ∀ t ∈ Icc p q, 0 ≤ v t)
    (hf1 : ∀ t ∈ Icc p t₁, B₁ ≤ f t) (hD1 : w t₁ - w p ≤ D₁) (hsm : 2 * D₁ < B₁ / c ^ 2)
    (hvmid : ∀ t ∈ Icc t₁ t₂, v_min ≤ v t ∧ v t ≤ v_max)
    (hf2 : ∀ t ∈ Icc t₂ q, f t ≤ -B₂) (hD2 : w q - w t₂ ≤ D₂) :
    (w t₂ - w t₁) / v_max ≤ q - p ∧
      v_min ^ 2 * (w t₂ - w t₁) / v_max ≤ ∫ t in p..q, (v t) ^ 2 ∧
      q - p ≤ Real.sqrt (10 * D₁ / B₁) + (w t₂ - w t₁) / v_min + Real.sqrt (2 * D₂ / B₂) := by
  have h1q : t₁ ≤ q := h12.trans h2q
  have hp2 : p ≤ t₂ := hp1.trans h12
  have hdt1 := exp_int_time_bound_of_small hc hp1 hB1
    (fun t ht ↦ hw t ⟨ht.1, ht.2.trans h1q⟩) (fun t ht ↦ hv t ⟨ht.1, ht.2.trans h1q⟩)
    (hv_cont.mono (Icc_subset_Icc_right h1q)) (hf_cont.mono (Icc_subset_Icc_right h1q))
    hvp (fun t ht ↦ hv_nn t ⟨ht.1, ht.2.trans h1q⟩) hf1 hD1 hsm
  have hdt2_ub := mid_region_time_bound v_min h12 hv_min
    (fun t ht ↦ hw t ⟨hp1.trans ht.1, ht.2.trans h2q⟩)
    (hv_cont.mono (Icc_subset_Icc hp1 h2q)) (fun t ht ↦ (hvmid t ht).1)
  have hdt3 := quad_time_bound_of_deriv_le_neg hc.le h2q hB2
    (fun t ht ↦ hw t ⟨hp2.trans ht.1, ht.2⟩) (fun t ht ↦ hv t ⟨hp2.trans ht.1, ht.2⟩)
    (hv_cont.mono (Icc_subset_Icc_left hp2)) (fun t ht ↦ hv_nn t ⟨hp2.trans ht.1, ht.2⟩) hf2 hD2
  have hv_int_12 : IntervalIntegrable v volume t₁ t₂ :=
    (hv_cont.mono (by rw [uIcc_of_le h12]; exact Icc_subset_Icc hp1 h2q)).intervalIntegrable
  have hw_sub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hw t (by rw [uIcc_of_le h12] at ht; exact ⟨hp1.trans ht.1, ht.2.trans h2q⟩))
    hv_int_12
  have hmono_ub := intervalIntegral.integral_mono_on (μ := volume) h12 hv_int_12
    intervalIntegrable_const fun t ht ↦ (hvmid t ht).2
  rw [hw_sub, intervalIntegral.integral_const, smul_eq_mul] at hmono_ub
  have hdt2_lb : (w t₂ - w t₁) / v_max ≤ t₂ - t₁ := (div_le_iff₀ hv_max).mpr hmono_ub
  have hv2_int : ∀ a b, p ≤ a → a ≤ b → b ≤ q →
      IntervalIntegrable (fun t ↦ (v t) ^ 2) volume a b := fun a b ha hab hb ↦
    ((hv_cont.pow 2).mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  have hi1 := intervalIntegral.integral_add_adjacent_intervals
    (hv2_int p t₁ le_rfl hp1 h1q) (hv2_int t₁ t₂ hp1 h12 h2q)
  have hi2 := intervalIntegral.integral_add_adjacent_intervals
    (hv2_int p t₂ le_rfl hp2 h2q) (hv2_int t₂ q hp2 h2q le_rfl)
  have hnn1 := intervalIntegral.integral_nonneg (μ := volume) hp1 fun t _ ↦ sq_nonneg (v t)
  have hnn2 := intervalIntegral.integral_nonneg (μ := volume) h2q fun t _ ↦ sq_nonneg (v t)
  have hmono_sq := intervalIntegral.integral_mono_on (μ := volume) h12 intervalIntegrable_const
    (hv2_int t₁ t₂ hp1 h12 h2q) fun t ht ↦
      (sq_le_sq₀ hv_min.le (hv_nn t ⟨hp1.trans ht.1, ht.2.trans h2q⟩)).mpr (hvmid t ht).1
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono_sq
  have hmul : v_min ^ 2 * ((w t₂ - w t₁) / v_max) ≤ (t₂ - t₁) * v_min ^ 2 :=
    (mul_le_mul_of_nonneg_left hdt2_lb (sq_nonneg v_min)).trans_eq (mul_comm _ _)
  have heq : v_min ^ 2 * (w t₂ - w t₁) / v_max = v_min ^ 2 * ((w t₂ - w t₁) / v_max) := by ring
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma bistable_well_crossing_bounds {φ : ℝ → ℝ} {uₗ uᵣ u_s α β E_in u : ℝ}
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hφ_cont : ContinuousOn φ (Icc uₗ u_s))
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ ≤ uᵣ - α) (hβ_hi : uᵣ + β ≤ u_s)
    (hΦα : bistablePotential φ uᵣ (uᵣ - α) = E_in)
    (hΦβ : bistablePotential φ uᵣ (uᵣ + β) = E_in) (hEin : 0 < E_in)
    (hE_lo : 2 * E_in ≤ bistablePotential φ uᵣ u) :
    (u ∈ Icc uₗ uᵣ → u < uᵣ - α) ∧ (u ∈ Icc uᵣ u_s → uᵣ + β < u) := by
  refine ⟨fun hu ↦ by_contra fun hge ↦ ?_, fun hu ↦ by_contra fun hle ↦ ?_⟩
  · push Not at hge
    have h1 := (strictAntiOn_bistablePotential_left h hφ_cont).antitoneOn
      ⟨hα_lo, by linarith⟩ hu hge
    linarith [hΦα]
  · push Not at hle
    have h1 := (strictMonoOn_bistablePotential_right h hφ_cont).monotoneOn
      hu ⟨by linarith, hβ_hi⟩ hle
    linarith [hΦβ]

private lemma large_energy_half_cycle_core {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s α β E_in A η M_φ c : ℝ} {u_c : ℝ → ℝ} {p q B_e : ℝ} (upstroke : Bool)
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s)
    (hc : 0 < c) (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hα_pos : 0 < α) (hβ_pos : 0 < β) (hα_lo : uₗ < uᵣ - α) (hβ_hi : uᵣ + β < u_s)
    (hΦα : bistablePotential φ uᵣ (uᵣ - α) = E_in)
    (hΦβ : bistablePotential φ uᵣ (uᵣ + β) = E_in) (hEin_pos : 0 < E_in)
    (hA : 0 < A) (hA_lb : ∀ u ∈ Icc (uᵣ + β) u_s, A ≤ φ u)
    (hη : 0 < η) (hη_lb : ∀ u ∈ Ioc uₗ (uᵣ - α), η * (u - uₗ) ≤ -φ u)
    (hMφ : 0 < M_φ) (hMφ_ub : ∀ u ∈ Icc uₗ u_s, |φ u| ≤ M_φ)
    (hpq : p < q) (hdp : deriv u_c p = 0) (hdq : deriv u_c q = 0)
    (hsign : if upstroke then ∀ t ∈ Ioo p q, 0 < deriv u_c t
      else ∀ t ∈ Ioo p q, deriv u_c t < 0)
    (hup : if upstroke then u_c p ∈ Ioo uₗ uᵣ else u_c p ∈ Ioo uᵣ u_s)
    (huq : if upstroke then u_c q ∈ Ioo uᵣ u_s else u_c q ∈ Ioo uₗ uᵣ)
    (hE_lo : 2 * E_in ≤ bistableEnergy φ uᵣ (u_c q) (deriv u_c q))
    (hBe_pos : 0 < B_e)
    (hE_hi : bistableEnergy φ uᵣ (u_c (if upstroke then p else q))
      (deriv u_c (if upstroke then p else q)) ≤ bistableMaxEnergy φ uₗ uᵣ - B_e)
    (hsmall : if upstroke then 2 * (u_s - uₗ) < (η * B_e / M_φ) / c ^ 2
      else c ^ 2 < A / (4 * (u_s - uₗ))) :
    (if upstroke then (α + β) / Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ) ≤ q - p ∧
        2 * E_in * (α + β) / Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ) ≤
          ∫ t in p..q, (deriv u_c t) ^ 2
      else True) ∧
      q - p ≤ (if upstroke then Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * B_e)) +
          (α + β) / Real.sqrt (2 * E_in) + Real.sqrt (2 * (u_s - uₗ) / A)
        else Real.sqrt (10 * (u_s - uₗ) / A) +
          (α + β) / Real.sqrt (2 * E_in) + Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * B_e))) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hEmax_pos := bistableMaxEnergy_pos h hφ_cont
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  have hwell_Φ : ∀ u ∈ Icc (uᵣ - α) (uᵣ + β), bistablePotential φ uᵣ u ≤ E_in := fun u hu ↦
    (le_or_gt u uᵣ).elim
      (fun hle ↦ hΦα ▸ (strictAntiOn_bistablePotential_left h hφ_cont).antitoneOn
        ⟨hα_lo.le, by linarith⟩ ⟨hα_lo.le.trans hu.1, hle⟩ hu.1)
      (fun hgt ↦ hΦβ ▸ (strictMonoOn_bistablePotential_right h hφ_cont).monotoneOn
        ⟨hgt.le, hu.2.trans hβ_hi.le⟩ ⟨by linarith, hβ_hi.le⟩ hu.2)
  have hgap_bd : ∀ {t}, u_c t ∈ Ioo uₗ uᵣ →
      bistableEnergy φ uᵣ (u_c t) 0 ≤ bistableMaxEnergy φ uₗ uᵣ - B_e →
      B_e / M_φ ≤ u_c t - uₗ := fun {t} hut hEt ↦ by
    have h1 := bistablePotential_sub_left_le hφ_cont (Ioo_subset_Icc_self hut)
      h.lt_barrier.le hMφ_ub
    rw [bistableEnergy_apply, zero_pow two_ne_zero, zero_div, zero_add] at hEt
    rw [div_le_iff₀ hMφ]; linarith
  have hE_mid_bd : ∀ t ∈ Icc p q, u_c t ∈ Icc (uᵣ - α) (uᵣ + β) →
      bistableEnergy φ uᵣ (u_c t) (deriv u_c t) ≤ bistableMaxEnergy φ uₗ uᵣ →
      Real.sqrt (2 * E_in) ≤ |deriv u_c t| ∧
        |deriv u_c t| ≤ Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ) := fun t ht hu_well hEt_hi ↦ by
    have hΦ_nn := bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem t))
    have hEt_lo := hE_lo.trans (hE_anti t q ht.2)
    have hΦ_le := hwell_Φ (u_c t) hu_well
    rw [bistableEnergy_apply] at hEt_lo hEt_hi
    rw [← Real.sqrt_sq_eq_abs]
    exact ⟨Real.sqrt_le_sqrt (by nlinarith), Real.sqrt_le_sqrt (by linarith)⟩
  have hΦ_lt_max : ∀ u ∈ Ioo uₗ u_s, bistablePotential φ uᵣ u < bistableMaxEnergy φ uₗ uᵣ :=
    fun u hu ↦ (h.eq_zero_iff_and_potential_bounds hφ_cont).2.2 u hu
  have hE_p_ub : bistableEnergy φ uᵣ (u_c p) (deriv u_c p) ≤ bistableMaxEnergy φ uₗ uᵣ := by
    rw [bistableEnergy_apply, hdp, zero_pow two_ne_zero, zero_div, zero_add]
    exact (hΦ_lt_max (u_c p) (hu_mem p)).le
  let v_lo := Real.sqrt (2 * E_in)
  let v_hi := Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ)
  have hv_lo : 0 < v_lo := Real.sqrt_pos.mpr (by positivity)
  have hv_hi : 0 < v_hi := Real.sqrt_pos.mpr (by positivity)
  rcases upstroke with _ | _
  · simp only [Bool.false_eq_true, ↓reduceIte] at hsign hup huq hE_hi hsmall ⊢
    have hup_gt : uᵣ + β < u_c p := (bistable_well_crossing_bounds h hφ_cont hα_pos hβ_pos hα_lo.le
      hβ_hi.le hΦα hΦβ hEin_pos (by
        have h1 := hE_lo.trans (hE_anti p q hpq.le)
        rwa [bistableEnergy_apply, hdp, zero_pow two_ne_zero, zero_div, zero_add] at h1)).2
      (Ioo_subset_Icc_self hup)
    have huq_lt : u_c q < uᵣ - α := (bistable_well_crossing_bounds h hφ_cont hα_pos hβ_pos hα_lo.le
      hβ_hi.le hΦα hΦβ hEin_pos (by
        rwa [bistableEnergy_apply, hdq, zero_pow two_ne_zero, zero_div, zero_add] at hE_lo)).1
      (Ioo_subset_Icc_self huq)
    obtain ⟨b', hb'_mem, hb'_eq⟩ := intermediate_value_Ioo' hpq.le hu.continuous.continuousOn
      ⟨huq_lt.trans (by linarith : uᵣ - α < uᵣ + β), hup_gt⟩
    obtain ⟨a', ha'_mem, ha'_eq⟩ := intermediate_value_Ioo' hb'_mem.2.le hu.continuous.continuousOn
      ⟨huq_lt, hb'_eq.symm ▸ (by linarith : uᵣ - α < uᵣ + β)⟩
    have hanti_u : AntitoneOn u_c (Icc p q) := antitoneOn_of_deriv_nonpos (convex_Icc p q)
      hu.continuous.continuousOn hu.differentiable.differentiableOn
      fun t ht ↦ (hsign t (interior_Icc (a := p) (b := q) ▸ ht)).le
    have hdn_pq : ∀ t ∈ Icc p q, 0 ≤ -deriv u_c t := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun e ↦ by rw [← e, hdp, neg_zero]) fun h1 ↦
        (eq_or_lt_of_le ht.2).elim (fun e ↦ by rw [e, hdq, neg_zero]) fun h2 ↦
          neg_nonneg.mpr (hsign t ⟨h1, h2⟩).le
    have huq_gap := hgap_bd huq (by rwa [← hdq])
    have hsmall_A : 2 * (u_s - uₗ) < A / c ^ 2 := by
      have hlu : 0 < u_s - uₗ := sub_pos.mpr h.lt_outer
      rw [lt_div_iff₀ (sq_pos_of_pos hc)]
      rw [lt_div_iff₀ (by positivity)] at hsmall
      nlinarith
    have htri := three_region_half_cycle_bounds (w := fun s ↦ -u_c s) (v := fun s ↦ -deriv u_c s)
      (f := fun s ↦ φ (u_c s)) (D₁ := u_s - uₗ) (D₂ := u_s - uₗ) (v_min := v_lo) (v_max := v_hi)
      hc hb'_mem.1.le ha'_mem.1.le ha'_mem.2.le hA hv_lo hv_hi (by positivity : 0 < η * B_e / M_φ)
      (fun t _ ↦ (hu.hasDerivAt t).fun_neg)
      (fun t _ ↦ ((hu.hasDerivAt_deriv t).fun_neg).congr_deriv (by ring))
      hu.continuous_deriv.neg.continuousOn
      (hφ_cont.comp hu.continuous.continuousOn fun t _ ↦ Ioo_subset_Icc_self (hu_mem t))
      (by simp [hdp]) hdn_pq
      (fun t ht ↦ hA_lb (u_c t) ⟨hb'_eq ▸ hanti_u ⟨ht.1, ht.2.trans hb'_mem.2.le⟩
        ⟨hb'_mem.1.le, hb'_mem.2.le⟩ ht.2, (hu_mem t).2.le⟩)
      (by linarith [(hu_mem p).2, (hu_mem b').1]) hsmall_A
      (fun t ht ↦ by
        have htw := hE_mid_bd t ⟨hb'_mem.1.le.trans ht.1, ht.2.trans ha'_mem.2.le⟩
          ⟨ha'_eq ▸ hanti_u ⟨hb'_mem.1.le.trans ht.1, ht.2.trans ha'_mem.2.le⟩
              ⟨hb'_mem.1.le.trans ha'_mem.1.le, ha'_mem.2.le⟩ ht.2,
            hb'_eq ▸ hanti_u ⟨hb'_mem.1.le, hb'_mem.2.le⟩
              ⟨hb'_mem.1.le.trans ht.1, ht.2.trans ha'_mem.2.le⟩ ht.1⟩
          ((hE_anti p t (hb'_mem.1.le.trans ht.1)).trans hE_p_ub)
        rw [← abs_neg (deriv u_c t), abs_of_nonneg (hdn_pq t
          ⟨hb'_mem.1.le.trans ht.1, ht.2.trans ha'_mem.2.le⟩)] at htw
        exact htw)
      (fun t ht ↦ by
        have hu_le : u_c t ≤ uᵣ - α := ha'_eq ▸ hanti_u
          ⟨hb'_mem.1.le.trans ha'_mem.1.le, ha'_mem.2.le⟩
          ⟨hb'_mem.1.le.trans (ha'_mem.1.le.trans ht.1), ht.2⟩ ht.1
        have hu_ge : u_c q ≤ u_c t := hanti_u
          ⟨hb'_mem.1.le.trans (ha'_mem.1.le.trans ht.1), ht.2⟩ (right_mem_Icc.mpr hpq.le) ht.2
        have h1 := hη_lb (u_c t) ⟨(hu_mem t).1, hu_le⟩
        have h2 : η * (B_e / M_φ) ≤ η * (u_c t - uₗ) :=
          mul_le_mul_of_nonneg_left (by linarith) hη.le
        rw [show η * B_e / M_φ = η * (B_e / M_φ) by ring]; linarith)
      (by linarith [(hu_mem a').2, (hu_mem q).1])
    refine ⟨trivial, ?_⟩
    rw [show -u_c a' - -u_c b' = α + β by rw [ha'_eq, hb'_eq]; ring,
      show 2 * (u_s - uₗ) / (η * B_e / M_φ) = 2 * (u_s - uₗ) * M_φ / (η * B_e) by
        field_simp [hMφ.ne', hη.ne', hBe_pos.ne']] at htri
    exact htri.2.2
  · simp only [↓reduceIte] at hsign hup huq hE_hi hsmall ⊢
    have hup_lt : u_c p < uᵣ - α := (bistable_well_crossing_bounds h hφ_cont hα_pos hβ_pos hα_lo.le
      hβ_hi.le hΦα hΦβ hEin_pos (by
        have h1 := hE_lo.trans (hE_anti p q hpq.le)
        rwa [bistableEnergy_apply, hdp, zero_pow two_ne_zero, zero_div, zero_add] at h1)).1
      (Ioo_subset_Icc_self hup)
    have huq_gt : uᵣ + β < u_c q := (bistable_well_crossing_bounds h hφ_cont hα_pos hβ_pos hα_lo.le
      hβ_hi.le hΦα hΦβ hEin_pos (by
        rwa [bistableEnergy_apply, hdq, zero_pow two_ne_zero, zero_div, zero_add] at hE_lo)).2
      (Ioo_subset_Icc_self huq)
    obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Ioo hpq.le hu.continuous.continuousOn
      ⟨hup_lt, (by linarith : uᵣ - α < uᵣ + β).trans huq_gt⟩
    obtain ⟨b, hb_mem, hb_eq⟩ := intermediate_value_Ioo ha_mem.2.le hu.continuous.continuousOn
      ⟨ha_eq.symm ▸ (by linarith : uᵣ - α < uᵣ + β), huq_gt⟩
    have hmono_u : MonotoneOn u_c (Icc p q) := monotoneOn_of_deriv_nonneg (convex_Icc p q)
      hu.continuous.continuousOn hu.differentiable.differentiableOn
      fun t ht ↦ (hsign t (interior_Icc (a := p) (b := q) ▸ ht)).le
    have hdn_pq : ∀ t ∈ Icc p q, 0 ≤ deriv u_c t := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun e ↦ by rw [← e, hdp]) fun h1 ↦
        (eq_or_lt_of_le ht.2).elim (fun e ↦ by rw [e, hdq]) fun h2 ↦ (hsign t ⟨h1, h2⟩).le
    have hup_gap := hgap_bd hup (by rwa [← hdp])
    have htri := three_region_half_cycle_bounds (w := u_c) (v := deriv u_c)
      (f := fun s ↦ -φ (u_c s)) (D₁ := u_s - uₗ) (D₂ := u_s - uₗ) (v_min := v_lo) (v_max := v_hi)
      hc ha_mem.1.le hb_mem.1.le hb_mem.2.le (by positivity : 0 < η * B_e / M_φ)
      hv_lo hv_hi hA
      (fun t _ ↦ hu.hasDerivAt t) (fun t _ ↦ (hu.hasDerivAt_deriv t).congr_deriv (by ring))
      hu.continuous_deriv.continuousOn
      ((hφ_cont.neg).comp hu.continuous.continuousOn fun t _ ↦ Ioo_subset_Icc_self (hu_mem t))
      (by rw [hdp]) hdn_pq
      (fun t ht ↦ by
        have hu_le : u_c t ≤ uᵣ - α := ha_eq ▸ hmono_u ⟨ht.1, ht.2.trans ha_mem.2.le⟩
          ⟨ha_mem.1.le, ha_mem.2.le⟩ ht.2
        have hu_ge : u_c p ≤ u_c t := hmono_u (left_mem_Icc.mpr hpq.le)
          ⟨ht.1, ht.2.trans ha_mem.2.le⟩ ht.1
        have h1 := hη_lb (u_c t) ⟨(hu_mem t).1, hu_le⟩
        have h2 : η * (B_e / M_φ) ≤ η * (u_c t - uₗ) :=
          mul_le_mul_of_nonneg_left (by linarith) hη.le
        change η * B_e / M_φ ≤ -φ (u_c t)
        rw [show η * B_e / M_φ = η * (B_e / M_φ) by ring]; exact h2.trans h1)
      (by linarith [(hu_mem a).2, (hu_mem p).1]) hsmall
      (fun t ht ↦ by
        have htw := hE_mid_bd t ⟨ha_mem.1.le.trans ht.1, ht.2.trans hb_mem.2.le⟩
          ⟨ha_eq ▸ hmono_u ⟨ha_mem.1.le, ha_mem.2.le⟩
              ⟨ha_mem.1.le.trans ht.1, ht.2.trans hb_mem.2.le⟩ ht.1,
            hb_eq ▸ hmono_u ⟨ha_mem.1.le.trans ht.1, ht.2.trans hb_mem.2.le⟩
              ⟨ha_mem.1.le.trans hb_mem.1.le, hb_mem.2.le⟩ ht.2⟩
          ((hE_anti p t (ha_mem.1.le.trans ht.1)).trans hE_p_ub)
        rwa [abs_of_nonneg (hdn_pq t ⟨ha_mem.1.le.trans ht.1, ht.2.trans hb_mem.2.le⟩)] at htw)
      (fun t ht ↦ by
        have h1 := hA_lb (u_c t) ⟨hb_eq ▸ hmono_u ⟨ha_mem.1.le.trans hb_mem.1.le, hb_mem.2.le⟩
          ⟨ha_mem.1.le.trans (hb_mem.1.le.trans ht.1), ht.2⟩ ht.1, (hu_mem t).2.le⟩
        change -φ (u_c t) ≤ -A; linarith)
      (by linarith [(hu_mem q).2, (hu_mem b).1])
    have hdiff_ab : u_c b - u_c a = α + β := by rw [hb_eq, ha_eq]; ring
    have h10 : 10 * (u_s - uₗ) / (η * B_e / M_φ) = 10 * (u_s - uₗ) * M_φ / (η * B_e) := by
      field_simp [hMφ.ne', hη.ne', hBe_pos.ne']
    have hsq2 : v_lo ^ 2 = 2 * E_in := Real.sq_sqrt (by positivity)
    rw [hdiff_ab, h10, hsq2] at htri
    exact ⟨⟨htri.1, htri.2.1⟩, htri.2.2⟩

private lemma large_energy_half_drop {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s M_v c p q : ℝ}
    {u_c : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c) (hMv : 0 < M_v)
    (hMv_eq : M_v = Real.sqrt (2 * bistableMaxEnergy φ uₗ uᵣ))
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ)) (hpq : p ≤ q)
    (hsign : (∀ t ∈ Icc p q, deriv u_c t ≤ 0) ∨ (∀ t ∈ Icc p q, 0 ≤ deriv u_c t)) :
    bistableEnergy φ uᵣ (u_c p) (deriv u_c p) - bistableEnergy φ uᵣ (u_c q) (deriv u_c q) ≤
      c * M_v * (u_s - uₗ) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hsub := bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le
    h.lt_barrier.le (by rw [uIcc_of_le hpq]; exact hu.on (Icc p q))
    fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  have hvel_bd : ∀ t ∈ Icc p q, |deriv u_c t| ≤ M_v := fun t ht ↦ by
    have hEt := (hE_anti p t ht.1).trans
      ((bistable_heteroclinic_confinement_and_limits hU_open hU_sub hφ h hc hu
        (fun τ ↦ Ioo_subset_Icc_self (hu_mem τ)) hbot htop).2.1 p).le
    have hΦ := bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem t))
    rw [bistableEnergy_apply] at hEt; rw [hMv_eq, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hc_sq : Continuous (fun t ↦ (deriv u_c t) ^ 2) := hu.continuous_deriv.pow 2
  have hint_le : ∫ t in p..q, (deriv u_c t) ^ 2 ≤ M_v * (u_s - uₗ) := by
    rcases hsign with hneg | hpos
    · have hc_neg : Continuous (fun t ↦ M_v * (-deriv u_c t)) :=
        continuous_const.mul hu.continuous_deriv.neg
      have hint := intervalIntegral.integral_mono_on (μ := volume) hpq
        (hc_sq.intervalIntegrable p q) (hc_neg.intervalIntegrable p q) fun t ht ↦ by
          have hdn : 0 ≤ -deriv u_c t := neg_nonneg.mpr (hneg t ht)
          have habs : -deriv u_c t ≤ M_v := by
            have h0 := hvel_bd t ht; rw [← abs_neg, abs_of_nonneg hdn] at h0; exact h0
          nlinarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hu.hasDerivAt t).fun_neg) (hu.continuous_deriv.neg.intervalIntegrable p q)
      rw [intervalIntegral.integral_const_mul, hftc] at hint
      exact hint.trans (mul_le_mul_of_nonneg_left (by linarith [(hu_mem p).2, (hu_mem q).1])
        hMv.le)
    · have hc_pos : Continuous (fun t ↦ M_v * deriv u_c t) :=
        continuous_const.mul hu.continuous_deriv
      have hint := intervalIntegral.integral_mono_on (μ := volume) hpq
        (hc_sq.intervalIntegrable p q) (hc_pos.intervalIntegrable p q) fun t ht ↦ by
          have hdn : 0 ≤ deriv u_c t := hpos t ht
          have habs : deriv u_c t ≤ M_v := by
            have h0 := hvel_bd t ht; rw [abs_of_nonneg hdn] at h0; exact h0
          nlinarith
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hu.hasDerivAt t) (hu.continuous_deriv.intervalIntegrable p q)
      rw [intervalIntegral.integral_const_mul, hftc] at hint
      exact hint.trans (mul_le_mul_of_nonneg_left (by linarith [(hu_mem q).2, (hu_mem p).1])
        hMv.le)
  nlinarith [hc]

private lemma large_energy_cycle_step {φ : ℝ → ℝ} {U : Set ℝ}
    {uₗ uᵣ u_s α β E_in E_m E_max M_v A η M_φ K_e T₀ C_const c B₁ B₂ : ℝ} {u_c : ℝ → ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 < c)
    (hEmax_eq : E_max = bistableMaxEnergy φ uₗ uᵣ)
    (hMv : 0 < M_v) (hMv_eq : M_v = Real.sqrt (2 * E_max))
    (hα : 0 < α) (hβ : 0 < β) (hα_lo : uₗ < uᵣ - α) (hβ_hi : uᵣ + β < u_s)
    (hΦα : bistablePotential φ uᵣ (uᵣ - α) = E_in)
    (hΦβ : bistablePotential φ uᵣ (uᵣ + β) = E_in) (hEin : 0 < E_in) (hEin_q : 4 * E_in ≤ E_m)
    (hA : 0 < A) (hA_lb : ∀ u ∈ Icc (uᵣ + β) u_s, A ≤ φ u)
    (hη : 0 < η) (hη_lb : ∀ u ∈ Ioc uₗ (uᵣ - α), η * (u - uₗ) ≤ -φ u)
    (hMφ : 0 < M_φ) (hMφ_ub : ∀ u ∈ Icc uₗ u_s, |φ u| ≤ M_φ)
    (hKe : 0 < K_e) (hKe_drop : K_e ≤ 2 * E_in * (α + β) / M_v)
    (hT₀_eq : T₀ = (α + β) / M_v)
    (hC_eq : C_const = Real.sqrt (10 * (u_s - uₗ) / A) + (α + β) / Real.sqrt (2 * E_in))
    (hu : ODE.IsDampedSecondOrderSolution φ c u_c) (hu_mem : ∀ τ, u_c τ ∈ Ioo uₗ u_s)
    (hbot : Tendsto u_c atBot (𝓝 uₗ)) (htop : Tendsto u_c atTop (𝓝 uᵣ))
    (hc_star : c ∈ Ioo 0 (bistableCritDamping φ uᵣ))
    (hd0 : deriv u_c 0 = 0) (hu0 : u_c 0 ∈ Ioo uᵣ u_s)
    (hc_drop_bd : c * M_v * (u_s - uₗ) < E_m / 4)
    (hc_A_bd : c ^ 2 < A / (4 * (u_s - uₗ)))
    (hc_eta_1 : 2 * (u_s - uₗ) < (η * (K_e * c) / M_φ) / c ^ 2)
    (k : ℕ) (hB1 : K_e * c ≤ B₁) (hB2 : K_e * c ≤ B₂)
    (hEk : E_m ≤ bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
      (deriv u_c (bistableMinSeq u_c (k + 1))))
    (hEy1_hi : bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
      (deriv u_c (bistableMinSeq u_c (k + 1))) ≤ E_max - B₁)
    (hEy2_hi : bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 2)))
      (deriv u_c (bistableMinSeq u_c (k + 2))) ≤ E_max - B₂) :
    bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 2)))
        (deriv u_c (bistableMinSeq u_c (k + 2))) -
      bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
        (deriv u_c (bistableMinSeq u_c (k + 1))) ≤ -K_e * c ∧
    T₀ ≤ bistableMinSeq u_c (k + 2) - bistableMinSeq u_c (k + 1) ∧
    bistableMinSeq u_c (k + 2) - bistableMinSeq u_c (k + 1) ≤
      2 * C_const +
        (Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * B₁)) +
          Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * B₂))) := by
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  obtain ⟨hextr, _, _, _, _⟩ := bistableExtrema_properties hU_open hU_sub hφ h hc_star hu
    hu_mem hbot htop hd0 hu0
  let y1 := bistableMinSeq u_c (k + 1)
  let x1 := bistableMaxSeq u_c (k + 1)
  let y2 := bistableMinSeq u_c (k + 2)
  obtain ⟨_, hy1_x1, _, _, hd_y1, huy1, _, hpos1⟩ := hextr k
  obtain ⟨hx1_y2, _, hd_x1, hux1, hd_y2, huy2, hneg2, _⟩ := hextr (k + 1)
  have hge_Icc : ∀ t ∈ Icc y1 x1, 0 ≤ deriv u_c t := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (· ▸ hd_y1.ge) fun h1 ↦
      (eq_or_lt_of_le ht.2).elim (· ▸ hd_x1.ge) fun h2 ↦ (hpos1 t ⟨h1, h2⟩).le
  have hle_Icc : ∀ t ∈ Icc x1 y2, deriv u_c t ≤ 0 := fun t ht ↦
    (eq_or_lt_of_le ht.1).elim (· ▸ hd_x1.le) fun h1 ↦
      (eq_or_lt_of_le ht.2).elim (· ▸ hd_y2.le) fun h2 ↦ (hneg2 t ⟨h1, h2⟩).le
  have hdrop_up := large_energy_half_drop hU_open hU_sub hφ h hc hMv (hEmax_eq ▸ hMv_eq) hu hu_mem
    hbot htop hy1_x1.le (Or.inr hge_Icc)
  have hdrop_dn := large_energy_half_drop hU_open hU_sub hφ h hc hMv (hEmax_eq ▸ hMv_eq) hu hu_mem
    hbot htop hx1_y2.le (Or.inl hle_Icc)
  have hEy2_lo : 2 * E_in ≤ bistableEnergy φ uᵣ (u_c y2) (deriv u_c y2) := by
    linarith only [hEk, hdrop_up, hdrop_dn, hc_drop_bd, hEin_q]
  have hEx1_lo : 2 * E_in ≤ bistableEnergy φ uᵣ (u_c x1) (deriv u_c x1) :=
    hEy2_lo.trans (hE_anti x1 y2 hx1_y2.le)
  have hB1_pos : 0 < B₁ := lt_of_lt_of_le (mul_pos hKe hc) hB1
  have hB2_pos : 0 < B₂ := lt_of_lt_of_le (mul_pos hKe hc) hB2
  have hc_B1 : 2 * (u_s - uₗ) < (η * B₁ / M_φ) / c ^ 2 :=
    hc_eta_1.trans_le (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB1 hη.le) hMφ.le) (sq_nonneg c))
  have hup := large_energy_half_cycle_core true hU_open hU_sub hφ h hc hu hu_mem hα hβ hα_lo
    hβ_hi hΦα hΦβ hEin hA hA_lb hη hη_lb hMφ hMφ_ub hy1_x1 hd_y1 hd_x1 hpos1 huy1 hux1
    hEx1_lo hB1_pos (hEmax_eq ▸ hEy1_hi) hc_B1
  have hdn := large_energy_half_cycle_core false hU_open hU_sub hφ h hc hu hu_mem hα hβ hα_lo
    hβ_hi hΦα hΦβ hEin hA hA_lb hη hη_lb hMφ hMφ_ub hx1_y2 hd_x1 hd_y2 hneg2 hux1 huy2
    hEy2_lo hB2_pos (hEmax_eq ▸ hEy2_hi) hc_A_bd
  simp only [↓reduceIte] at hup
  simp only [Bool.false_eq_true, ↓reduceIte] at hdn
  have hsub_y12 := bistableEnergy_sub_eq_on hU_open hU_sub hφ.continuousOn h.lt_mid.le
    h.lt_barrier.le (by rw [uIcc_of_le (hy1_x1.trans hx1_y2).le]; exact hu.on (Icc y1 y2))
    fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  have hi12 := intervalIntegral.integral_add_adjacent_intervals
    ((hu.continuous_deriv.pow 2).intervalIntegrable (μ := volume) y1 x1)
    ((hu.continuous_deriv.pow 2).intervalIntegrable (μ := volume) x1 y2)
  have hnn2 := intervalIntegral.integral_nonneg (μ := volume) hx1_y2.le
    fun t _ ↦ sq_nonneg (deriv u_c t)
  have hint_ge : K_e ≤ ∫ t in y1..y2, (deriv u_c t) ^ 2 := by
    have hup_int : 2 * E_in * (α + β) / M_v ≤ ∫ t in y1..x1, (deriv u_c t) ^ 2 := by
      rw [hMv_eq, hEmax_eq]; exact hup.1.2
    change (∫ x in y1..x1, (deriv u_c x) ^ 2) + ∫ x in x1..y2, (deriv u_c x) ^ 2 =
      ∫ x in y1..y2, (deriv u_c x) ^ 2 at hi12
    exact hKe_drop.trans (hup_int.trans (by linarith only [hi12, hnn2]))
  have hlu_s : 0 < u_s - uₗ := sub_pos.mpr h.lt_outer
  have hA2 : Real.sqrt (2 * (u_s - uₗ) / A) ≤ Real.sqrt (10 * (u_s - uₗ) / A) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith only [hlu_s]) hA.le)
  have hT_split : y2 - y1 = (x1 - y1) + (y2 - x1) := by ring
  have hT_ge : T₀ ≤ y2 - y1 := by
    have hup_lb : T₀ ≤ x1 - y1 := by rw [hT₀_eq, hMv_eq, hEmax_eq]; exact hup.1.1
    change T₀ ≤ y2 - y1; linarith only [hup_lb, hx1_y2, hT_split]
  refine ⟨by nlinarith only [hc, hsub_y12, hint_ge], hT_ge, ?_⟩
  change y2 - y1 ≤ 2 * C_const +
    (Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * B₁)) + Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * B₂)))
  linarith only [hT_split, hup.2, hdn.2, hA2, hC_eq]

/-- **Large-energy cycle bounds (Lemma 5 `LNE`, `\eqref{decay0}`, `\eqref{decay}`)** for any
energy threshold `E_m ∈ (0, E_max)`. -/
theorem bistable_large_energy_cycle_bounds {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s E_m : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s)
    (hEm : E_m ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ)) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping φ uᵣ), ∃ K_e > 0, ∃ K_t > 0, ∃ T₀ > 0,
      ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
        ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
        Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
        deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
        (∀ n : ℕ, 1 ≤ n →
          E_m ≤ bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c n))
            (deriv u_c (bistableMinSeq u_c n)) →
          bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (n + 1)))
              (deriv u_c (bistableMinSeq u_c (n + 1))) -
            bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c n))
              (deriv u_c (bistableMinSeq u_c n)) ≤ -K_e * c ∧
          bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c n))
              (deriv u_c (bistableMinSeq u_c n)) ≤
            bistableMaxEnergy φ uₗ uᵣ - K_e * c * (n : ℝ) ∧
          T₀ ≤ bistableMinSeq u_c (n + 1) - bistableMinSeq u_c n ∧
          bistableMinSeq u_c (n + 1) - bistableMinSeq u_c n ≤ K_t / Real.sqrt (c * (n : ℝ))) ∧
        (E_m ≤ bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) →
          bistableMinSeq u_c 1 ≤ K_t / Real.sqrt c) := by
  have hφ_cont : ContinuousOn φ (Icc uₗ u_s) := hφ.continuousOn.mono hU_sub
  have hEmax_pos := bistableMaxEnergy_pos h hφ_cont
  have hcstar_pos := bistableCritDamping_pos h
  obtain ⟨E_max, hEmax_eq⟩ : ∃ E_max : ℝ, E_max = bistableMaxEnergy φ uₗ uᵣ := ⟨_, rfl⟩
  obtain ⟨M_v, hMv_eq⟩ : ∃ M_v : ℝ, M_v = Real.sqrt (2 * E_max) := ⟨_, rfl⟩
  have hMv : 0 < M_v := by rw [hMv_eq, hEmax_eq]; exact Real.sqrt_pos.mpr (by positivity)
  obtain ⟨α, β, E_in, _, _, hα, hβ, hEin, hEin_le, _, _, hα_lo, hβ_hi, hΦα, hΦβ, _⟩ :=
    exists_bistable_convex_well_le hU_open hU_sub hφ h (by linarith [hEm.1] : 0 < E_m / 4)
  obtain ⟨u_A, huA, hminA⟩ := isCompact_Icc.exists_isMinOn
    ⟨uᵣ + β, left_mem_Icc.mpr hβ_hi.le⟩
    (hφ_cont.mono (Icc_subset_Icc (by linarith [h.lt_mid]) le_rfl))
  obtain ⟨A, hA_eq⟩ : ∃ A : ℝ, A = φ u_A := ⟨_, rfl⟩
  have hA : 0 < A := by rw [hA_eq]; exact h.pos_on_Ioc u_A ⟨by linarith [huA.1], huA.2⟩
  have hA_lb : ∀ u ∈ Icc (uᵣ + β) u_s, A ≤ φ u := fun u hu ↦ hA_eq ▸ hminA hu
  obtain ⟨_, hL, hsE, _, _⟩ := h.elasticity_embedding
  obtain ⟨η, _, hη, _, hsec⟩ := exists_twForce_secant_bounds_left hL hsE
    (contPhiStress_local (hφ_cont.mono (Icc_subset_Icc_right h.lt_barrier.le))) hα hα_lo
  have hη_lb : ∀ u ∈ Ioc uₗ (uᵣ - α), η * (u - uₗ) ≤ -φ u := fun u hu ↦ by
    have h1 := (hsec u hu).1
    rw [twForce_left, twForce_phiStress h.left_zero, zero_sub] at h1; exact h1.le
  obtain ⟨M_φ_raw, hMφ_raw⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ_cont
  obtain ⟨M_φ, hMφ_eq⟩ : ∃ M_φ : ℝ, M_φ = max M_φ_raw 1 := ⟨_, rfl⟩
  have hMφ : 0 < M_φ := by rw [hMφ_eq]; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hMφ_ub : ∀ u ∈ Icc uₗ u_s, |φ u| ≤ M_φ := fun u hu ↦ by
    rw [hMφ_eq]
    exact (by simpa [Real.norm_eq_abs] using hMφ_raw u hu : |φ u| ≤ M_φ_raw).trans
      (le_max_left _ _)
  obtain ⟨⟨κ_all, hκ_all, hdrop0⟩, _⟩ := firstMax_energy_zero_drop hU_open hU_sub hφ h
  obtain ⟨K_drop, hKdrop_eq⟩ : ∃ K_drop : ℝ, K_drop = 2 * E_in * (α + β) / M_v := ⟨_, rfl⟩
  obtain ⟨K_e, hKe_eq⟩ : ∃ K_e : ℝ, K_e = min K_drop κ_all := ⟨_, rfl⟩
  have hKe : 0 < K_e := by rw [hKe_eq]; exact lt_min (by rw [hKdrop_eq]; positivity) hκ_all
  obtain ⟨T₀, hT₀_eq⟩ : ∃ T₀ : ℝ, T₀ = (α + β) / M_v := ⟨_, rfl⟩
  have hT₀ : 0 < T₀ := by rw [hT₀_eq]; positivity
  obtain ⟨C_const, hC_eq⟩ : ∃ C_const : ℝ,
      C_const = Real.sqrt (10 * (u_s - uₗ) / A) + (α + β) / Real.sqrt (2 * E_in) := ⟨_, rfl⟩
  obtain ⟨C_inv, hCinv_eq⟩ : ∃ C_inv : ℝ,
      C_inv = Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * K_e)) +
        Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * K_e)) := ⟨_, rfl⟩
  obtain ⟨K_t, hKt_eq⟩ : ∃ K_t : ℝ,
      K_t = 2 * C_const * Real.sqrt (E_max / K_e) + C_inv := ⟨_, rfl⟩
  have hC1 : 0 < C_const := by rw [hC_eq]; positivity
  have hCinv_nn : 0 ≤ C_inv := by rw [hCinv_eq]; positivity
  have hKt : 0 < K_t := by
    rw [hKt_eq, hEmax_eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity)))
      hCinv_nn
  obtain ⟨c_drop, hcdrop_eq⟩ : ∃ c_drop : ℝ, c_drop = E_m / (4 * M_v * (u_s - uₗ) + 1) :=
    ⟨_, rfl⟩
  obtain ⟨c_A, hcA_eq⟩ : ∃ c_A : ℝ, c_A = Real.sqrt (A / (4 * (u_s - uₗ))) := ⟨_, rfl⟩
  obtain ⟨c_eta, hceta_eq⟩ : ∃ c_eta : ℝ,
      c_eta = (η * K_e) / (4 * M_φ * (u_s - uₗ)) := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀_eq⟩ : ∃ c₀ : ℝ,
      c₀ = min (bistableCritDamping φ uᵣ / 2) (min c_drop (min c_A c_eta)) := ⟨_, rfl⟩
  have hc_drop : 0 < c_drop := by
    rw [hcdrop_eq]; exact div_pos hEm.1 (by have := sub_pos.mpr h.lt_outer; positivity)
  have hc_A : 0 < c_A := by
    rw [hcA_eq]
    exact Real.sqrt_pos.mpr (div_pos hA (by have := sub_pos.mpr h.lt_outer; positivity))
  have hc_eta : 0 < c_eta := by
    rw [hceta_eq]; exact div_pos (mul_pos hη hKe) (by have := sub_pos.mpr h.lt_outer; positivity)
  have hc₀_pos : 0 < c₀ := by
    rw [hc₀_eq]; exact lt_min (half_pos hcstar_pos) (lt_min hc_drop (lt_min hc_A hc_eta))
  have hc₀_lt : c₀ < bistableCritDamping φ uᵣ := by
    rw [hc₀_eq]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hcstar_pos)
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt⟩, K_e, hKe, K_t, hKt, T₀, hT₀,
    fun {c u_c} hc_mem hu hu_mem hbot htop hd0 hu0 hd_neg_before ↦ ?_⟩
  have hc : 0 < c := hc_mem.1
  have hc_star : c ∈ Ioo 0 (bistableCritDamping φ uᵣ) := ⟨hc, hc_mem.2.trans hc₀_lt⟩
  have hc₀_le_drop : c₀ ≤ c_drop := by
    rw [hc₀_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hc₀_le_A : c₀ ≤ c_A := by
    rw [hc₀_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hc₀_le_eta : c₀ ≤ c_eta := by
    rw [hc₀_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  have hE0_drop := hdrop0 hc_star hu hu_mem hbot htop hd0 hu0 hd_neg_before
  obtain ⟨hextr, _, _, _, _⟩ := bistableExtrema_properties hU_open hU_sub hφ h hc_star hu
    hu_mem hbot htop hd0 hu0
  have hlu_s : 0 < u_s - uₗ := sub_pos.mpr h.lt_outer
  have hc_drop_bd : c * M_v * (u_s - uₗ) < E_m / 4 := by
    have hc_le : c < E_m / (4 * M_v * (u_s - uₗ) + 1) := by
      rw [← hcdrop_eq]; exact hc_mem.2.trans_le hc₀_le_drop
    rw [lt_div_iff₀ (by positivity : 0 < 4 * M_v * (u_s - uₗ) + 1)] at hc_le; nlinarith [hc]
  have hc_A_bd : c ^ 2 < A / (4 * (u_s - uₗ)) := by
    have hc_le : c < c_A := hc_mem.2.trans_le hc₀_le_A
    have hsq := (sq_lt_sq₀ hc.le hc_A.le).mpr hc_le
    rw [hcA_eq, Real.sq_sqrt (div_pos hA (by positivity)).le] at hsq; exact hsq
  have hc_eta_1 : 2 * (u_s - uₗ) < (η * (K_e * c) / M_φ) / c ^ 2 := by
    have hc_le : c < c_eta := hc_mem.2.trans_le hc₀_le_eta
    have h1 : 4 * M_φ * (u_s - uₗ) * c < η * K_e := by
      have hdiv : c < (η * K_e) / (4 * M_φ * (u_s - uₗ)) := by rw [← hceta_eq]; exact hc_le
      rw [lt_div_iff₀ (by positivity)] at hdiv; linarith
    rw [lt_div_iff₀ (sq_pos_of_pos hc), lt_div_iff₀ hMφ]
    have h3 : 0 < M_φ * (u_s - uₗ) * c := by positivity
    have h4 : 2 * (u_s - uₗ) * M_φ * c < 4 * M_φ * (u_s - uₗ) * c := by linarith only [h3]
    have h5 := mul_lt_mul_of_pos_right (h4.trans h1) hc
    linarith only [h5]
  have hKe_drop : K_e ≤ 2 * E_in * (α + β) / M_v := by
    rw [hKe_eq, ← hKdrop_eq]; exact min_le_left _ _
  have hstep : ∀ {k : ℕ} {B₁ B₂ : ℝ}, K_e * c ≤ B₁ → K_e * c ≤ B₂ →
      E_m ≤ bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
        (deriv u_c (bistableMinSeq u_c (k + 1))) →
      bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
        (deriv u_c (bistableMinSeq u_c (k + 1))) ≤ E_max - B₁ →
      bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 2)))
        (deriv u_c (bistableMinSeq u_c (k + 2))) ≤ E_max - B₂ → _ :=
    fun {k B₁ B₂} hB1 hB2 hEk hEy1 hEy2 ↦ large_energy_cycle_step hU_open hU_sub hφ h hc hEmax_eq
      hMv hMv_eq hα hβ hα_lo hβ_hi hΦα hΦβ hEin (by linarith) hA hA_lb hη hη_lb hMφ hMφ_ub hKe
      hKe_drop hT₀_eq hC_eq hu hu_mem hbot htop hc_star hd0 hu0 hc_drop_bd hc_A_bd hc_eta_1 k
      hB1 hB2 hEk hEy1 hEy2
  have hE_ind : ∀ n : ℕ, 1 ≤ n →
      E_m ≤ bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c n))
        (deriv u_c (bistableMinSeq u_c n)) →
      bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c n))
        (deriv u_c (bistableMinSeq u_c n)) ≤ E_max - K_e * c * (n : ℝ) := by
    intro n; induction n with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hEm_m1; rcases m with _ | k
      · have hy1_pos : (0 : ℝ) ≤ bistableMinSeq u_c 1 := by
          simpa [bistableMaxSeq_zero] using (hextr 0).1.le
        have h1 := hE_anti 0 (bistableMinSeq u_c 1) hy1_pos
        have hke_le : K_e ≤ κ_all := by rw [hKe_eq]; exact min_le_right _ _
        rw [hd0] at h1; rw [show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num, hEmax_eq]
        nlinarith only [hc, h1, hE0_drop, hke_le]
      · have hle_k : bistableMinSeq u_c (k + 1) ≤ bistableMinSeq u_c (k + 2) :=
          ((hextr k).2.1.trans (hextr (k + 1)).1).le
        have hEm_k := hEm_m1.trans (hE_anti _ _ hle_k)
        have hih := ih (by omega) hEm_k
        have hke_c_le : K_e * c ≤ K_e * c * ((k + 1 : ℕ) : ℝ) :=
          le_mul_of_one_le_right (mul_pos hKe hc).le (by exact_mod_cast (by omega : 1 ≤ k + 1))
        have hEy1_hi : bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
            (deriv u_c (bistableMinSeq u_c (k + 1))) ≤ E_max - K_e * c :=
          hih.trans (by linarith only [hke_c_le])
        have hEy2_hi : bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 2)))
            (deriv u_c (bistableMinSeq u_c (k + 2))) ≤ E_max - K_e * c :=
          (hE_anti _ _ hle_k).trans hEy1_hi
        have hcore := hstep le_rfl le_rfl hEm_k hEy1_hi hEy2_hi
        rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring]
        linarith only [hcore.1, hih, hke_c_le]
  refine ⟨fun n hn hEn ↦ ?_, fun hE0_ge ↦ ?_⟩
  · rcases n with _ | k
    · omega
    · have hEn_ub := hE_ind (k + 1) hn hEn
      have hhle : bistableMinSeq u_c (k + 1) ≤ bistableMinSeq u_c (k + 2) :=
        ((hextr k).2.1.trans (hextr (k + 1)).1).le
      have hB_ge : K_e * c ≤ K_e * c * ((k + 1 : ℕ) : ℝ) :=
        le_mul_of_one_le_right (mul_pos hKe hc).le (by exact_mod_cast hn)
      have hcore := hstep hB_ge hB_ge hEn hEn_ub ((hE_anti _ _ hhle).trans hEn_ub)
      have hcn_pos : 0 < c * ((k + 1 : ℕ) : ℝ) := by positivity
      have hcn_ub : c * ((k + 1 : ℕ) : ℝ) ≤ E_max / K_e := by
        have hnn : 0 ≤ bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
            (deriv u_c (bistableMinSeq u_c (k + 1))) := by
          rw [bistableEnergy_apply]
          exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
            (bistablePotential_nonneg_of_mem_Icc h hφ_cont
              (Ioo_subset_Icc_self (hu_mem (bistableMinSeq u_c (k + 1)))))
        have h1 : K_e * (c * ((k + 1 : ℕ) : ℝ)) ≤ E_max := by linarith only [hnn, hEn_ub]
        exact (le_div_iff₀ hKe).mpr (by linarith only [h1])
      have hrt_cn : 0 < Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := Real.sqrt_pos.mpr hcn_pos
      have h1_le : (1 : ℝ) ≤ Real.sqrt (E_max / K_e) / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := by
        rw [one_le_div hrt_cn]; exact Real.sqrt_le_sqrt hcn_ub
      have hconst_le : 2 * C_const ≤
          2 * C_const * Real.sqrt (E_max / K_e) / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := by
        have h2 := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * C_const)
        rw [mul_one, ← mul_div_assoc] at h2; exact h2
      have hsqrt_div_mul : ∀ a : ℝ, 0 ≤ a →
          Real.sqrt (a / (η * (K_e * c * ((k + 1 : ℕ) : ℝ)))) =
          Real.sqrt (a / (η * K_e)) / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := fun a ha ↦ by
        have h1 : a / (η * (K_e * c * ((k + 1 : ℕ) : ℝ))) =
            (a / (η * K_e)) / (c * ((k + 1 : ℕ) : ℝ)) := by
          rw [show η * (K_e * c * ((k + 1 : ℕ) : ℝ)) = (η * K_e) * (c * ((k + 1 : ℕ) : ℝ)) by
            ring, ← div_div]
        rw [h1, Real.sqrt_div (div_nonneg ha (mul_pos hη hKe).le)]
      have hinv_eq : Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * (K_e * c * ((k + 1 : ℕ) : ℝ)))) +
          Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * (K_e * c * ((k + 1 : ℕ) : ℝ)))) =
          C_inv / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := by
        rw [hsqrt_div_mul _ (by positivity), hsqrt_div_mul _ (by positivity), ← add_div, hCinv_eq]
      have hkt_split : K_t / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) =
          2 * C_const * Real.sqrt (E_max / K_e) / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) +
            C_inv / Real.sqrt (c * ((k + 1 : ℕ) : ℝ)) := by
        rw [hKt_eq, add_div]
      refine ⟨hcore.1, hEmax_eq ▸ hEn_ub, hcore.2.1, ?_⟩
      linarith only [hcore.2.2, hinv_eq, hconst_le, hkt_split]
  · let y1 := bistableMinSeq u_c 1
    obtain ⟨hy1_pos, _, _, _, hd_y1, huy1, hneg0, _⟩ := hextr 0
    rw [bistableMaxSeq_zero] at hy1_pos hneg0
    have hle_01 : ∀ t ∈ Icc 0 y1, deriv u_c t ≤ 0 := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (· ▸ hd0.le) fun h1 ↦
        (eq_or_lt_of_le ht.2).elim (· ▸ hd_y1.le) fun h2 ↦ (hneg0 t ⟨h1, h2⟩).le
    have hdrop01 := large_energy_half_drop hU_open hU_sub hφ h hc hMv (hEmax_eq ▸ hMv_eq) hu hu_mem
      hbot htop hy1_pos.le (Or.inl hle_01)
    change bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) - bistableEnergy φ uᵣ (u_c y1) (deriv u_c y1) ≤
      c * M_v * (u_s - uₗ) at hdrop01
    have hEy1_lo : 2 * E_in ≤ bistableEnergy φ uᵣ (u_c y1) (deriv u_c y1) := by
      have hEin_q : 4 * E_in ≤ E_m := by linarith
      linarith only [hE0_ge, hdrop01, hc_drop_bd, hEin_q, hEin]
    have hEy1_ub : bistableEnergy φ uᵣ (u_c y1) (deriv u_c y1) ≤ E_max - K_e * c := by
      have hke_le : K_e ≤ κ_all := by rw [hKe_eq]; exact min_le_right _ _
      have h1 := hE_anti 0 y1 hy1_pos.le
      rw [hd0] at h1; rw [hEmax_eq]; nlinarith only [hc, h1, hE0_drop, hke_le]
    have hdn01 := (large_energy_half_cycle_core false hU_open hU_sub hφ h hc hu hu_mem hα hβ
      hα_lo hβ_hi hΦα hΦβ hEin hA hA_lb hη hη_lb hMφ hMφ_ub hy1_pos hd0 hd_y1 hneg0 hu0 huy1
      hEy1_lo (mul_pos hKe hc) (hEmax_eq ▸ hEy1_ub) hc_A_bd).2
    simp only [Bool.false_eq_true, ↓reduceIte] at hdn01
    have hc_ub : c ≤ E_max / K_e := by
      have hnn : 0 ≤ bistableEnergy φ uᵣ (u_c y1) (deriv u_c y1) := by
        rw [bistableEnergy_apply]
        exact add_nonneg (div_nonneg (sq_nonneg _) zero_le_two)
          (bistablePotential_nonneg_of_mem_Icc h hφ_cont (Ioo_subset_Icc_self (hu_mem y1)))
      exact (le_div_iff₀ hKe).mpr (by linarith only [hnn, hEy1_ub])
    have h1_le : (1 : ℝ) ≤ Real.sqrt (E_max / K_e) / Real.sqrt c := by
      rw [one_le_div (Real.sqrt_pos.mpr hc)]; exact Real.sqrt_le_sqrt hc_ub
    have hconst_le : C_const ≤ C_const * Real.sqrt (E_max / K_e) / Real.sqrt c := by
      have h2 := mul_le_mul_of_nonneg_left h1_le hC1.le
      rw [mul_one, ← mul_div_assoc] at h2; exact h2
    have hinv_le : Real.sqrt (2 * (u_s - uₗ) * M_φ / (η * (K_e * c))) ≤ C_inv / Real.sqrt c := by
      have hlu_s : 0 < u_s - uₗ := sub_pos.mpr h.lt_outer
      rw [show 2 * (u_s - uₗ) * M_φ / (η * (K_e * c)) =
          (2 * (u_s - uₗ) * M_φ / (η * K_e)) / c by field_simp [hη.ne', hKe.ne', hc.ne'],
        Real.sqrt_div (by positivity)]
      have h1 : 0 ≤ Real.sqrt (10 * (u_s - uₗ) * M_φ / (η * K_e)) := Real.sqrt_nonneg _
      rw [hCinv_eq, add_div]
      linarith [div_nonneg h1 (Real.sqrt_nonneg c)]
    have hC_pos : 0 ≤ C_const * Real.sqrt (E_max / K_e) / Real.sqrt c := by positivity
    have hkt_split : K_t / Real.sqrt c =
        2 * (C_const * Real.sqrt (E_max / K_e) / Real.sqrt c) + C_inv / Real.sqrt c := by
      rw [hKt_eq, add_div]; ring
    rw [← hC_eq, zero_add, sub_zero] at hdn01
    linarith only [hdn01, hconst_le, hinv_le, hC_pos, hkt_split]

/-- **Large-energy length scale `\eqref{length-scale}`**: for any threshold `E_m ∈ (0, E_max)`,
there exist `c₀ ∈ (0, c*)` and `L_hi > 0` such that `E(τ) ≤ E_m` for all `τ ≥ L_hi / c`. -/
theorem bistable_large_energy_length_scale {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s E_m : ℝ}
    (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContDiffOn ℝ 1 φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s)
    (hEm : E_m ∈ Ioo 0 (bistableMaxEnergy φ uₗ uᵣ)) :
    ∃ c₀ ∈ Ioo 0 (bistableCritDamping φ uᵣ), ∃ L_hi > 0,
      ∀ {c : ℝ} {u_c : ℝ → ℝ}, c ∈ Ioo 0 c₀ →
        ODE.IsDampedSecondOrderSolution φ c u_c → (∀ τ, u_c τ ∈ Ioo uₗ u_s) →
        Tendsto u_c atBot (𝓝 uₗ) → Tendsto u_c atTop (𝓝 uᵣ) →
        deriv u_c 0 = 0 → u_c 0 ∈ Ioo uᵣ u_s → (∀ τ < 0, 0 < deriv u_c τ) →
        ∀ τ ≥ L_hi / c, bistableEnergy φ uᵣ (u_c τ) (deriv u_c τ) ≤ E_m := by
  obtain ⟨c₀, hc₀, K_e, hKe, K_t, _, _, _, hcyc⟩ :=
    bistable_large_energy_cycle_bounds hU_open hU_sub hφ h hEm
  let E_max := bistableMaxEnergy φ uₗ uᵣ
  let L_hi := K_t * Real.sqrt c₀ + 2 * K_t * Real.sqrt (E_max / K_e)
  have hEmax_pos := bistableMaxEnergy_pos h (hφ.continuousOn.mono hU_sub)
  have hLhi : 0 < L_hi := by positivity
  refine ⟨c₀, hc₀, L_hi, hLhi, fun {c u_c} hc_mem hu hu_mem hbot htop hd0 hu0 hd_neg τ hτ ↦ ?_⟩
  have hc : 0 < c := hc_mem.1
  have hc_star : c ∈ Ioo 0 (bistableCritDamping φ uᵣ) := ⟨hc, hc_mem.2.trans hc₀.2⟩
  obtain ⟨hbd, hy1_bd⟩ := hcyc hc_mem hu hu_mem hbot htop hd0 hu0 hd_neg
  have hE_anti : ∀ t₁ t₂, t₁ ≤ t₂ → bistableEnergy φ uᵣ (u_c t₂) (deriv u_c t₂) ≤
      bistableEnergy φ uᵣ (u_c t₁) (deriv u_c t₁) := fun t₁ t₂ h12 ↦
    bistableEnergy_antitone_on hU_open hU_sub hφ.continuousOn h.lt_mid.le h.lt_barrier.le
      hc.le h12 (hu.on (Icc t₁ t₂)) fun t _ ↦ Ioo_subset_Icc_self (hu_mem t)
  by_cases hE0 : bistableEnergy φ uᵣ (u_c 0) (deriv u_c 0) ≤ E_m
  · exact (hE_anti 0 τ ((div_pos hLhi hc).le.trans hτ)).trans hE0
  · push Not at hE0
    have hex : ∃ k : ℕ, bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c (k + 1)))
        (deriv u_c (bistableMinSeq u_c (k + 1))) ≤ E_m := by
      let N := Nat.ceil (E_max / (K_e * c)) + 1
      refine ⟨N, by_contra fun hgt ↦ ?_⟩; push Not at hgt
      have hN_ub := (hbd (N + 1) (by omega) hgt.le).2.1
      have hN_ge : E_max / (K_e * c) < ((N + 1 : ℕ) : ℝ) := by
        have := Nat.le_ceil (E_max / (K_e * c))
        have hcast : ((N + 1 : ℕ) : ℝ) = (Nat.ceil (E_max / (K_e * c)) : ℝ) + 2 := by
          dsimp [N]; push_cast; ring
        linarith
      have hmul := mul_lt_mul_of_pos_left hN_ge (mul_pos hKe hc)
      rw [mul_div_cancel₀ _ (mul_pos hKe hc).ne'] at hmul; linarith [hEm.1]
    let k₀ := Nat.find hex
    have hk₀_le := Nat.find_spec hex
    have hy1_le : bistableMinSeq u_c 1 ≤ K_t * Real.sqrt c₀ / c := by
      have h1 := hy1_bd hE0.le
      have hrt_le : Real.sqrt c ≤ Real.sqrt c₀ := Real.sqrt_le_sqrt hc_mem.2.le
      calc bistableMinSeq u_c 1 ≤ K_t / Real.sqrt c := h1
        _ = K_t * Real.sqrt c / c := by rw [div_eq_div_iff (Real.sqrt_pos.mpr hc).ne' hc.ne',
            mul_assoc, Real.mul_self_sqrt hc.le]
        _ ≤ K_t * Real.sqrt c₀ / c := by gcongr
    have hk₀_time : bistableMinSeq u_c (k₀ + 1) ≤ L_hi / c := by
      by_cases hk0 : k₀ = 0
      · rw [hk0, zero_add]
        refine hy1_le.trans (div_le_div_of_nonneg_right ?_ hc.le)
        dsimp [L_hi]; linarith [show 0 ≤ 2 * K_t * Real.sqrt (E_max / K_e) by positivity]
      · have hk₀_gt : E_m < bistableEnergy φ uᵣ (u_c (bistableMinSeq u_c k₀))
            (deriv u_c (bistableMinSeq u_c k₀)) := by
          have hlt := Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
          push Not at hlt
          rw [show k₀ = Nat.find hex - 1 + 1 from
            (Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)).symm]
          exact hlt
        have hk0_ub := (hbd k₀ (Nat.pos_of_ne_zero hk0) hk₀_gt.le).2.1
        have hk₀_le_Emax : (k₀ : ℝ) ≤ E_max / (K_e * c) := by
          rw [le_div_iff₀ (mul_pos hKe hc)]; linarith [hEm.1]
        have hsum_eq : bistableMinSeq u_c (k₀ + 1) - bistableMinSeq u_c 1 =
            ∑ i ∈ Finset.range k₀,
              (bistableMinSeq u_c (i + 1 + 1) - bistableMinSeq u_c (i + 1)) := by
          simpa using (Finset.sum_range_sub (fun i ↦ bistableMinSeq u_c (i + 1)) k₀).symm
        have hsum_le : bistableMinSeq u_c (k₀ + 1) - bistableMinSeq u_c 1 ≤
            ∑ i ∈ Finset.range k₀, (K_t / Real.sqrt c) *
              (2 * (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ))) := by
          rw [hsum_eq]; refine Finset.sum_le_sum fun i hi ↦ ?_
          have hik : i < k₀ := Finset.mem_range.mp hi
          have hle_i : bistableMinSeq u_c (i + 1) ≤ bistableMinSeq u_c k₀ := by
            obtain ⟨_, _, hmono_y, _, _⟩ := bistableExtrema_properties hU_open hU_sub hφ h hc_star
              hu hu_mem hbot htop hd0 hu0
            exact (hmono_y.monotone (show i ≤ k₀ - 1 by omega)).trans_eq (by congr 1; omega)
          have hEi_ge := hk₀_gt.le.trans (hE_anti _ _ hle_i)
          have hi_bd := (hbd (i + 1) (by omega) hEi_ge).2.2.2
          calc bistableMinSeq u_c (i + 1 + 1) - bistableMinSeq u_c (i + 1)
              ≤ K_t / Real.sqrt (c * ((i + 1 : ℕ) : ℝ)) := hi_bd
            _ = (K_t / Real.sqrt c) * (1 / Real.sqrt ((i + 1 : ℕ) : ℝ)) := by
                rw [Real.sqrt_mul hc.le _, div_mul_div_comm, mul_one]
            _ ≤ (K_t / Real.sqrt c) * (2 * (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ))) :=
                mul_le_mul_of_nonneg_left (inv_sqrt_nat_le_two_sub i) (by positivity)
        have htele : ∑ i ∈ Finset.range k₀,
            (K_t / Real.sqrt c) * (2 * (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ))) =
            2 * K_t / Real.sqrt c * Real.sqrt (k₀ : ℝ) := by
          have hsub : ∑ i ∈ Finset.range k₀,
              (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ)) = Real.sqrt (k₀ : ℝ) := by
            simpa using Finset.sum_range_sub (fun i ↦ Real.sqrt (i : ℝ)) k₀
          simp_rw [← mul_assoc]; rw [← Finset.mul_sum, hsub]; ring
        rw [htele] at hsum_le
        have hsqrt_k0 : Real.sqrt (k₀ : ℝ) ≤ Real.sqrt (E_max / K_e) / Real.sqrt c := by
          rw [← Real.sqrt_div (by positivity), show (E_max / K_e) / c = E_max / (K_e * c) by
            field_simp [hKe.ne', hc.ne']]
          exact Real.sqrt_le_sqrt hk₀_le_Emax
        have hdiff_le : bistableMinSeq u_c (k₀ + 1) - bistableMinSeq u_c 1 ≤
            2 * K_t * Real.sqrt (E_max / K_e) / c := by
          calc bistableMinSeq u_c (k₀ + 1) - bistableMinSeq u_c 1
              ≤ 2 * K_t / Real.sqrt c * Real.sqrt (k₀ : ℝ) := hsum_le
            _ ≤ 2 * K_t / Real.sqrt c * (Real.sqrt (E_max / K_e) / Real.sqrt c) :=
                mul_le_mul_of_nonneg_left hsqrt_k0 (by positivity)
            _ = 2 * K_t * Real.sqrt (E_max / K_e) / c := by
                rw [div_mul_div_comm, Real.mul_self_sqrt hc.le]
        dsimp [L_hi]; rw [add_div]; linarith
    exact (hE_anti _ τ (hk₀_time.trans hτ)).trans hk₀_le

/-! ### 4. Small-Energy Exponential Decay (Sharp Repair of Lines 1107–1110 and L1117–1129) -/

/-- Sharp lower energy dissipation bound `E'(τ) ≥ -2 c E(τ)` (repairing `E' ≥ -c E` at
`mod-disp.tex` lines 1107–1110). -/
theorem bistableEnergy_deriv_ge_neg_two_mul {φ : ℝ → ℝ} {U S : Set ℝ} {uₗ uᵣ u_s c τ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContinuousOn φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 ≤ c)
    (hu_sol : ODE.IsDampedSecondOrderSolutionOn φ c u S) (hτ : τ ∈ S)
    (hu_mem : u τ ∈ Icc uₗ u_s) :
    -2 * c * bistableEnergy φ uᵣ (u τ) (deriv u τ) ≤
      deriv (fun t ↦ bistableEnergy φ uᵣ (u t) (deriv u t)) τ := by
  have hd := hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ h.lt_mid.le h.lt_barrier.le
    hu_sol hτ hu_mem
  rw [hd.deriv, bistableEnergy_apply]
  have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.mono hU_sub) hu_mem
  nlinarith

/-- Sharp lower exponential bound `E(τ) ≥ E(τ₀) exp(-2 c (τ - τ₀))` for `τ ≥ τ₀` and `c ≥ 0`
(repairing `E(τ) ≥ E(τ₀) exp(-c (τ - τ₀))` at lines 1109–1110). -/
theorem bistableEnergy_ge_exp_neg_two_mul {φ : ℝ → ℝ} {U : Set ℝ} {uₗ uᵣ u_s c τ₀ τ : ℝ}
    {u : ℝ → ℝ} (hU_open : IsOpen U) (hU_sub : Icc uₗ u_s ⊆ U) (hφ : ContinuousOn φ U)
    (h : HasBistableForceHyp φ uₗ uᵣ u_s) (hc : 0 ≤ c) (hτ : τ₀ ≤ τ)
    (hu_sol : ODE.IsDampedSecondOrderSolutionOn φ c u (Icc τ₀ τ))
    (hu_mem : ∀ t ∈ Icc τ₀ τ, u t ∈ Icc uₗ u_s) :
    bistableEnergy φ uᵣ (u τ₀) (deriv u τ₀) * Real.exp (-2 * c * (τ - τ₀)) ≤
      bistableEnergy φ uᵣ (u τ) (deriv u τ) := by
  let E : ℝ → ℝ := fun t ↦ bistableEnergy φ uᵣ (u t) (deriv u t)
  let g : ℝ → ℝ := fun t ↦ Real.exp (2 * c * t) * E t
  have hg_deriv : ∀ t ∈ Icc τ₀ τ,
      HasDerivAt g (Real.exp (2 * c * t) * (2 * c * E t - c * (deriv u t) ^ 2)) t := fun t ht ↦ by
    have hdE := hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ h.lt_mid.le
      h.lt_barrier.le hu_sol ht (hu_mem t ht)
    exact ((((hasDerivAt_id' t).const_mul (2 * c)).exp).fun_mul hdE).congr_deriv
      (by dsimp [E]; ring)
  have hmono : MonotoneOn g (Icc τ₀ τ) := monotoneOn_of_deriv_nonneg (convex_Icc τ₀ τ)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (fun t ht ↦ (hasDerivAt_bistableEnergy_along_sol hU_open hU_sub hφ h.lt_mid.le
        h.lt_barrier.le hu_sol ht (hu_mem t ht)).continuousAt.continuousWithinAt))
    (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      have ht' := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      have hΦ := bistablePotential_nonneg_of_mem_Icc h (hφ.mono hU_sub) (hu_mem t ht')
      have hge : 0 ≤ 2 * c * E t - c * (deriv u t) ^ 2 := by
        dsimp [E]; rw [bistableEnergy_apply]; nlinarith
      exact mul_nonneg (Real.exp_pos _).le hge
  have h1 := hmono (left_mem_Icc.mpr hτ) (right_mem_Icc.mpr hτ) hτ
  have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-2 * c * τ)).le
  have hlhs : Real.exp (-2 * c * τ) * g τ₀ = E τ₀ * Real.exp (-2 * c * (τ - τ₀)) := by
    dsimp [g]
    calc Real.exp (-2 * c * τ) * (Real.exp (2 * c * τ₀) * E τ₀)
        = E τ₀ * (Real.exp (-2 * c * τ) * Real.exp (2 * c * τ₀)) := by ring
      _ = E τ₀ * Real.exp (-2 * c * (τ - τ₀)) := by rw [← Real.exp_add]; ring_nf
  have hrhs : Real.exp (-2 * c * τ) * g τ = E τ := by
    dsimp [g]; rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
  linarith

end Papers.arxiv_2301_00197

