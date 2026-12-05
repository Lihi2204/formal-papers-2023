module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09114.LongServedio

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Repaired Quasi-Convex Robustness on the Long–Servedio Dataset

This module formalizes the repaired large-$\alpha$ existence and strict local-optimality theorem
(`Papers.arxiv_2302_09114.theorem_1_repaired_local_min`) for
`Theorem \ref{thm:LSmarginalphalossrobust}` on the two-dimensional Long–Servedio dataset from
Section 3.2 and Appendix A.1 of Sypherd, Stromberg, Nock, Berisha, and Sankar
(`arXiv:2302.09114v1`).

## Main declarations

- `Papers.arxiv_2302_09114.theorem_1_repaired_local_min`: for every noise rate $0 < p < 1/2$
  and margin $0 < \gamma < 1/6$, there exists a threshold $a_0 > 1$ such that for all $a > a_0$
  ($\alpha = \mathrm{ENNReal.ofReal}\,a$), the noisy risk $R_\alpha^p$ admits a genuine
  critical point $\theta$ inside the perfect-classification cone with
  $0 < \theta_2 < \theta_1 / 5$ and $\theta_1 < a \gamma^{-1} \log((1 - p)/p)$ that is a
  strict local minimizer of $R_\alpha^p$ and achieves $100\%$ clean classification accuracy.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 3.2 & Appendix A.1,
  `Theorem \ref{thm:LSmarginalphalossrobust}` and `\eqref{eq:LSapproximatedsolution}`:
  `theorem_1_repaired_local_min`.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2302_09114

section Theorem1Robustness

private lemma not_isMinOn_Icc_right_of_deriv_pos {ψ : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hderiv : HasDerivAt ψ d b) (hd : 0 < d) : ¬IsMinOn ψ (Set.Icc a b) b := by
  intro hmin
  have hsl : Tendsto (slope ψ b) (𝓝[<] b) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono b (s := Set.Iio b) (t := {b}ᶜ) fun _ ht ↦ ne_of_lt ht)
  obtain ⟨x, hx_pos, hx_mem⟩ :=
    ((hsl.eventually (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field] at hx_pos
  have hlt : ψ x < ψ b := by
    by_contra! hge
    have hle := div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hge) (sub_neg.mpr hx_mem.2).le
    linarith
  exact not_lt_of_ge (hmin (Set.Ioo_subset_Icc_self hx_mem)) hlt

private lemma not_isMinOn_Icc_left_of_deriv_neg {ψ : ℝ → ℝ} {a b d : ℝ} (hab : a < b)
    (hderiv : HasDerivAt ψ d a) (hd : d < 0) : ¬IsMinOn ψ (Set.Icc a b) a := by
  intro hmin
  have hsl : Tendsto (slope ψ a) (𝓝[>] a) (𝓝 d) :=
    (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono a (s := Set.Ioi a) (t := {a}ᶜ) fun _ ht ↦ (ne_of_lt ht).symm)
  obtain ⟨x, hx_neg, hx_mem⟩ :=
    ((hsl.eventually (Iio_mem_nhds hd)).and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field] at hx_neg
  have hlt : ψ x < ψ a := by
    by_contra! hge
    have hnn := div_nonneg (sub_nonneg.mpr hge) (sub_pos.mpr hx_mem.1).le
    linarith
  exact not_lt_of_ge (hmin (Set.Ioo_subset_Icc_self hx_mem)) hlt

private lemma fderiv_lsNoisyRisk_eq_zero_of_partials {N γ : ℝ} (hN : 1 < N)
    {α : ℝ≥0∞} (hα : 0 < α) {θ : EuclideanSpace ℝ (Fin 2)}
    (hp1 : lsPartial1 N α γ (θ.ofLp 0) (θ.ofLp 1) = 0)
    (hp2 : lsPartial2 N α γ (θ.ofLp 0) (θ.ofLp 1) = 0) :
    fderiv ℝ (lsNoisyRisk α (1 / (N + 1)) γ) θ = 0 := by
  let p := 1 / (N + 1)
  let L : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := fun x ↦
    x.ofLp 0 • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      x.ofLp 1 • (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have hL : ∀ (x ψ : EuclideanSpace ℝ (Fin 2)), L x ψ = lsLinearScore ψ x := by
    intro x ψ; dsimp only [L]; simp [lsLinearScore_eq]; ring
  have hterm : ∀ i : Fin 4,
      ∃ f' : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
        HasFDerivAt (fun ψ : EuclideanSpace ℝ (Fin 2) ↦
          (1 - p) * ProbabilityTheory.marginAlphaLoss α (lsLinearScore ψ (lsExample γ i)) +
            p * ProbabilityTheory.marginAlphaLoss α (-lsLinearScore ψ (lsExample γ i))) f' θ := by
    intro i
    let x := lsExample γ i
    have hlin : HasFDerivAt (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ lsLinearScore ψ x) (L x) θ := by
      have heq : (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ lsLinearScore ψ x) = ⇑(L x) :=
        funext fun ψ ↦ (hL x ψ).symm
      rw [heq]; exact (L x).hasFDerivAt
    have hd1 :=
      (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (lsLinearScore θ x)).comp_hasFDerivAt
        θ hlin
    have hd2 :=
      (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (-lsLinearScore θ x)).comp_hasFDerivAt
        θ hlin.neg
    exact ⟨_, (hd1.const_mul (1 - p)).add (hd2.const_mul p)⟩
  choose f_i hf_i using hterm
  have hsum : HasFDerivAt (lsNoisyRisk α p γ) ((1 / 4 : ℝ) • ∑ i : Fin 4, f_i i) θ := by
    have hs := HasFDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) ↦ hf_i i
    have heq :
        (fun ψ : EuclideanSpace ℝ (Fin 2) ↦
          (1 / 4 : ℝ) * ∑ i : Fin 4,
            ((1 - p) * ProbabilityTheory.marginAlphaLoss α (lsLinearScore ψ (lsExample γ i)) +
              p * ProbabilityTheory.marginAlphaLoss α (-lsLinearScore ψ (lsExample γ i)))) =
          lsNoisyRisk α p γ := by ext ψ; rw [lsNoisyRisk_def]
    rw [← heq]; exact hs.const_smul (1 / 4 : ℝ)
  set F' := (1 / 4 : ℝ) • ∑ i : Fin 4, f_i i
  have hF'_zero : F' = 0 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have hN1 : 4 * (N + 1) ≠ 0 := by linarith
    have he₀ : F' e₀ = 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ θ + t • e₀) e₀ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₀).const_add θ
      have hsum0 : HasFDerivAt (lsNoisyRisk α p γ) F' (θ + (0 : ℝ) • e₀) := by simpa using hsum
      have hd1 := (hsum0.comp_hasDerivAt 0 hc).const_mul (4 * (N + 1))
      have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * (N + 1) * lsNoisyRisk α p γ (θ + t • e₀))
          (lsPartial1 N α γ (θ.ofLp 0) (θ.ofLp 1)) 0 := by
        have hadd0 : HasDerivAt (fun t : ℝ ↦ θ.ofLp 0 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp 0)
        have hcomp : HasDerivAt (fun t : ℝ ↦ lsScaledRisk N α γ (θ.ofLp 0 + t) (θ.ofLp 1))
            (lsPartial1 N α γ (θ.ofLp 0) (θ.ofLp 1)) 0 := by
          have hc0 :=
            (hasDerivAt_lsScaledRisk_fst hα N γ (θ.ofLp 0 + 0) (θ.ofLp 1)).comp (0 : ℝ) hadd0
          rw [add_zero, mul_one] at hc0; exact hc0
        have heq : (fun t : ℝ ↦ lsScaledRisk N α γ (θ.ofLp 0 + t) (θ.ofLp 1)) =
            fun t : ℝ ↦ 4 * (N + 1) * lsNoisyRisk α p γ (θ + t • e₀) := by
          ext t
          rw [four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk hN α γ (θ + t • e₀)]
          have h0 : (θ + t • e₀).ofLp 0 = θ.ofLp 0 + t := by simp [e₀]
          have h1 : (θ + t • e₀).ofLp 1 = θ.ofLp 1 := by simp [e₀]
          rw [h0, h1]
        rwa [← heq]
      have huniq := hd1.unique hd2; rw [hp1] at huniq
      exact (mul_eq_zero.mp huniq).resolve_left hN1
    have he₁ : F' e₁ = 0 := by
      have hc : HasDerivAt (fun t : ℝ ↦ θ + t • e₁) e₁ 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e₁).const_add θ
      have hsum0 : HasFDerivAt (lsNoisyRisk α p γ) F' (θ + (0 : ℝ) • e₁) := by simpa using hsum
      have hd1 := (hsum0.comp_hasDerivAt 0 hc).const_mul (4 * (N + 1))
      have hd2 : HasDerivAt (fun t : ℝ ↦ 4 * (N + 1) * lsNoisyRisk α p γ (θ + t • e₁))
          (lsPartial2 N α γ (θ.ofLp 0) (θ.ofLp 1)) 0 := by
        have hadd1 : HasDerivAt (fun t : ℝ ↦ θ.ofLp 1 + t) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add (θ.ofLp 1)
        have hcomp : HasDerivAt (fun t : ℝ ↦ lsScaledRisk N α γ (θ.ofLp 0) (θ.ofLp 1 + t))
            (lsPartial2 N α γ (θ.ofLp 0) (θ.ofLp 1)) 0 := by
          have hc1 :=
            (hasDerivAt_lsScaledRisk_snd hα N γ (θ.ofLp 0) (θ.ofLp 1 + 0)).comp (0 : ℝ) hadd1
          rw [add_zero, mul_one] at hc1; exact hc1
        have heq : (fun t : ℝ ↦ lsScaledRisk N α γ (θ.ofLp 0) (θ.ofLp 1 + t)) =
            fun t : ℝ ↦ 4 * (N + 1) * lsNoisyRisk α p γ (θ + t • e₁) := by
          ext t
          rw [four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk hN α γ (θ + t • e₁)]
          have h0 : (θ + t • e₁).ofLp 0 = θ.ofLp 0 := by simp [e₁]
          have h1 : (θ + t • e₁).ofLp 1 = θ.ofLp 1 + t := by simp [e₁]
          rw [h0, h1]
        rwa [← heq]
      have huniq := hd1.unique hd2; rw [hp2] at huniq
      exact (mul_eq_zero.mp huniq).resolve_left hN1
    ext v
    have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
      ext j; fin_cases j <;> simp [e₀, e₁]
    rw [hv, map_add, map_smul, map_smul, he₀, he₁, smul_zero, smul_zero, add_zero, zero_apply]
  rw [hsum.fderiv, hF'_zero]

private lemma deriv2_lsBN_bounds {N a : ℝ} (hN : 1 < N) (ha : 2 ≤ a)
    (hlog : Real.log (2 * a) ≤ a * Real.log N - 1 / 2) :
    let z₀ := a * Real.log N
    let α := ENNReal.ofReal a
    (∀ w ∈ Set.Icc (z₀ - 1 / 2) z₀,
      (N * (N ^ a)⁻¹) / (16 * a) ≤ N * ProbabilityTheory.marginAlphaLossDeriv2 α w +
        ProbabilityTheory.marginAlphaLossDeriv2 α (-w)) ∧
    (∀ x : ℝ, 4 * z₀ ≤ x →
      |N * ProbabilityTheory.marginAlphaLossDeriv2 α x +
        ProbabilityTheory.marginAlphaLossDeriv2 α (-x)| ≤ 2 * N * (N ^ a)⁻¹ ^ 2) := by
  dsimp only
  let z₀ := a * Real.log N
  let α := ENNReal.ofReal a
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hNa : N ^ a = Real.exp z₀ := by rw [Real.rpow_def_of_pos hN0, mul_comm]
  have h3a_pos : 0 < 3 - a⁻¹ := by
    have : a⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith
    linarith
  have ha_inv_lt1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ha_inv_pos : 0 < a⁻¹ := inv_pos.mpr ha0
  have hformula : ∀ w : ℝ,
      N * ProbabilityTheory.marginAlphaLossDeriv2 α w +
        ProbabilityTheory.marginAlphaLossDeriv2 α (-w) =
        (N * Real.exp (-w) * (1 - (1 - a⁻¹) * Real.exp (-w)) +
          Real.exp (-w * (1 - a⁻¹)) * (Real.exp (-w) - (1 - a⁻¹))) /
          (1 + Real.exp (-w)) ^ (3 - a⁻¹) := by
    intro w
    rw [ProbabilityTheory.marginAlphaLossDeriv2_eq_exp ha0 w,
      ProbabilityTheory.marginAlphaLossDeriv2_eq_exp ha0 (-w), neg_neg]
    have h1ew : 0 < 1 + Real.exp (-w) := by positivity
    have hden_eq : (1 + Real.exp w) ^ (3 - a⁻¹) =
        Real.exp (w * (3 - a⁻¹)) * (1 + Real.exp (-w)) ^ (3 - a⁻¹) := by
      have : 1 + Real.exp w = Real.exp w * (1 + Real.exp (-w)) := by
        rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
      rw [this, Real.mul_rpow (Real.exp_pos w).le h1ew.le, Real.exp_mul]
    have hterm2 :
        Real.exp w * (1 - (1 - a⁻¹) * Real.exp w) / (1 + Real.exp w) ^ (3 - a⁻¹) =
          Real.exp (-w * (1 - a⁻¹)) * (Real.exp (-w) - (1 - a⁻¹)) /
            (1 + Real.exp (-w)) ^ (3 - a⁻¹) := by
      rw [hden_eq, ← div_div, div_right_comm, div_eq_iff (Real.exp_pos _).ne', div_mul_eq_mul_div]
      refine congrArg (· / (1 + Real.exp (-w)) ^ (3 - a⁻¹)) ?_
      have hexp1 : Real.exp (w * (3 - a⁻¹)) * Real.exp (-w * (1 - a⁻¹)) =
          Real.exp w * Real.exp w := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp w * Real.exp (-w) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        Real.exp w * (1 - (1 - a⁻¹) * Real.exp w)
          = Real.exp w * Real.exp w * (Real.exp (-w) - (1 - a⁻¹)) := by
            have : Real.exp w * Real.exp w * Real.exp (-w) = Real.exp w := by
              rw [mul_assoc, hexp2, mul_one]
            linarith
        _ = Real.exp (-w * (1 - a⁻¹)) * (Real.exp (-w) - (1 - a⁻¹)) *
              Real.exp (w * (3 - a⁻¹)) := by rw [← hexp1]; ring
    rw [hterm2, mul_div_assoc', ← add_div]; ring
  refine ⟨fun w hw ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hformula w]
    have hw_gt_log : Real.log (2 * a) ≤ w := hlog.trans hw.1
    have hw_pos : 0 < w := (Real.log_pos (by linarith)).trans_le hw_gt_log
    let u := Real.exp (-w)
    let E := Real.exp (w / a)
    have hu_pos : 0 < u := Real.exp_pos (-w)
    have hE_pos : 0 < E := Real.exp_pos (w / a)
    have hu_le_inv : u ≤ (2 * a)⁻¹ := by
      dsimp only [u]; rw [Real.exp_neg]
      have : 2 * a ≤ Real.exp w := by
        simpa [Real.exp_log (by positivity : (0 : ℝ) < 2 * a)] using Real.exp_le_exp.mpr hw_gt_log
      exact inv_anti₀ (by positivity) this
    have hu_lt1 : u < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hw_pos)
    have hE_leN : E ≤ N := by
      dsimp only [E]
      have hw_div : w / a ≤ Real.log N := by
        rw [div_le_iff₀ ha0]; linarith [hw.2]
      simpa [Real.exp_log hN0] using Real.exp_le_exp.mpr hw_div
    have hsplit : Real.exp (-w * (1 - a⁻¹)) = u * E := by
      dsimp only [u, E]; rw [← Real.exp_add]; congr 1; ring
    have h1a_nonneg : 0 ≤ 1 - a⁻¹ := by linarith
    have hbrack : N / (2 * a) ≤ N - N * (1 - a⁻¹) * u + E * u - E * (1 - a⁻¹) := by
      have hEu : 0 ≤ E * u := mul_nonneg hE_pos.le hu_pos.le
      have hEN : E * (1 - a⁻¹) ≤ N * (1 - a⁻¹) := mul_le_mul_of_nonneg_right hE_leN h1a_nonneg
      have hNu : N * (1 - a⁻¹) * u ≤ N * (1 - a⁻¹) * (2 * a)⁻¹ :=
        mul_le_mul_of_nonneg_left hu_le_inv (mul_nonneg hN0.le h1a_nonneg)
      have hid : N - N * (1 - a⁻¹) * (2 * a)⁻¹ - N * (1 - a⁻¹) = N * (a + 1) / (2 * a ^ 2) := by
        field_simp [ha0.ne']; ring
      have hle : N / (2 * a) ≤ N * (a + 1) / (2 * a ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    have hu_ge_Na : (N ^ a)⁻¹ ≤ u := by
      dsimp only [u]; rw [hNa, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith [hw.2])
    have hnum_ge : (N * (N ^ a)⁻¹) / (2 * a) ≤
        N * u * (1 - (1 - a⁻¹) * u) + Real.exp (-w * (1 - a⁻¹)) * (u - (1 - a⁻¹)) := by
      rw [hsplit]
      have halg : N * u * (1 - (1 - a⁻¹) * u) + u * E * (u - (1 - a⁻¹)) =
          u * (N - N * (1 - a⁻¹) * u + E * u - E * (1 - a⁻¹)) := by ring
      rw [halg]
      calc
        (N * (N ^ a)⁻¹) / (2 * a) = (N ^ a)⁻¹ * (N / (2 * a)) := by ring
        _ ≤ u * (N / (2 * a)) := mul_le_mul_of_nonneg_right hu_ge_Na (by positivity)
        _ ≤ u * (N - N * (1 - a⁻¹) * u + E * u - E * (1 - a⁻¹)) :=
          mul_le_mul_of_nonneg_left hbrack hu_pos.le
    have hden_le : (1 + u) ^ (3 - a⁻¹) ≤ 8 := by
      calc
        (1 + u) ^ (3 - a⁻¹) ≤ 2 ^ (3 - a⁻¹) :=
          Real.rpow_le_rpow (by positivity) (by linarith) h3a_pos.le
        _ ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 8 := by norm_num
    have hden_pos : 0 < (1 + u) ^ (3 - a⁻¹) := by positivity
    have hnum_nonneg :
        0 ≤ N * u * (1 - (1 - a⁻¹) * u) + Real.exp (-w * (1 - a⁻¹)) * (u - (1 - a⁻¹)) :=
      (by positivity : 0 ≤ (N * (N ^ a)⁻¹) / (2 * a)).trans hnum_ge
    calc
      (N * (N ^ a)⁻¹) / (16 * a) = ((N * (N ^ a)⁻¹) / (2 * a)) / 8 := by ring
      _ ≤ (N * u * (1 - (1 - a⁻¹) * u) + Real.exp (-w * (1 - a⁻¹)) * (u - (1 - a⁻¹))) /
            (1 + u) ^ (3 - a⁻¹) :=
        div_le_div₀ hnum_nonneg hnum_ge hden_pos hden_le
  · rw [hformula x]
    have hx_pos : 0 < x := by linarith [mul_pos ha0 (Real.log_pos hN)]
    have hden_ge1 : 1 ≤ (1 + Real.exp (-x)) ^ (3 - a⁻¹) :=
      Real.one_le_rpow (by linarith [Real.exp_pos (-x)]) h3a_pos.le
    have hexp_lt1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx_pos)
    have hf1 : |1 - (1 - a⁻¹) * Real.exp (-x)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [(Real.exp_pos (-x)).le]
    have hf2 : |Real.exp (-x) - (1 - a⁻¹)| ≤ 1 := by
      rw [abs_le]; constructor <;> nlinarith [(Real.exp_pos (-x)).le]
    have hNa_gt1 : 1 < N ^ a := by
      rw [hNa]; exact Real.one_lt_exp_iff.mpr (mul_pos ha0 (Real.log_pos hN))
    have hinv_pos : 0 < (N ^ a)⁻¹ := inv_pos.mpr (by positivity)
    have hinv_le1 : (N ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hNa_gt1.le
    have hinv_sq_le1 : (N ^ a)⁻¹ ^ 2 ≤ 1 := by nlinarith
    have hexp_x_le : Real.exp (-x) ≤ (N ^ a)⁻¹ ^ 2 := by
      calc
        Real.exp (-x) ≤ Real.exp (-(4 * z₀)) := Real.exp_le_exp.mpr (by linarith)
        _ = (N ^ a)⁻¹ ^ 2 * (N ^ a)⁻¹ ^ 2 := by
          rw [hNa, ← Real.exp_neg, show -(4 * z₀) = ((-z₀) + (-z₀)) + ((-z₀) + (-z₀)) by ring,
            Real.exp_add, Real.exp_add]
          ring
        _ ≤ (N ^ a)⁻¹ ^ 2 * 1 := mul_le_mul_of_nonneg_left hinv_sq_le1 (sq_nonneg _)
        _ = (N ^ a)⁻¹ ^ 2 := mul_one _
    have hNq_le : Real.exp (-x * (1 - a⁻¹)) ≤ (N ^ a)⁻¹ ^ 2 := by
      have hq_ge : 1 / 2 ≤ 1 - a⁻¹ := by
        have : a⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith
        linarith
      have harg_le : -x * (1 - a⁻¹) ≤ -(2 * z₀) := by nlinarith [mul_pos ha0 (Real.log_pos hN)]
      calc
        Real.exp (-x * (1 - a⁻¹)) ≤ Real.exp (-(2 * z₀)) := Real.exp_le_exp.mpr harg_le
        _ = (N ^ a)⁻¹ ^ 2 := by
          rw [hNa, ← Real.exp_neg, show -(2 * z₀) = (-z₀) + (-z₀) by ring, Real.exp_add]
          ring
    have hnum_abs :
        |N * Real.exp (-x) * (1 - (1 - a⁻¹) * Real.exp (-x)) +
          Real.exp (-x * (1 - a⁻¹)) * (Real.exp (-x) - (1 - a⁻¹))| ≤ 2 * N * (N ^ a)⁻¹ ^ 2 := by
      calc
        |N * Real.exp (-x) * (1 - (1 - a⁻¹) * Real.exp (-x)) +
            Real.exp (-x * (1 - a⁻¹)) * (Real.exp (-x) - (1 - a⁻¹))|
          ≤ |N * Real.exp (-x) * (1 - (1 - a⁻¹) * Real.exp (-x))| +
              |Real.exp (-x * (1 - a⁻¹)) * (Real.exp (-x) - (1 - a⁻¹))| := abs_add_le _ _
        _ = N * Real.exp (-x) * |1 - (1 - a⁻¹) * Real.exp (-x)| +
              Real.exp (-x * (1 - a⁻¹)) * |Real.exp (-x) - (1 - a⁻¹)| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos hN0, abs_of_pos (Real.exp_pos (-x)),
              abs_of_pos (Real.exp_pos (-x * (1 - a⁻¹)))]
        _ ≤ N * Real.exp (-x) * 1 + Real.exp (-x * (1 - a⁻¹)) * 1 := by gcongr
        _ ≤ N * (N ^ a)⁻¹ ^ 2 + (N ^ a)⁻¹ ^ 2 := by nlinarith
        _ ≤ 2 * N * (N ^ a)⁻¹ ^ 2 := by nlinarith [sq_nonneg (N ^ a)⁻¹]
    have hden_pos : 0 < (1 + Real.exp (-x)) ^ (3 - a⁻¹) := by positivity
    rw [abs_div, abs_of_pos hden_pos]
    exact (div_le_self (abs_nonneg _) hden_ge1).trans hnum_abs

private noncomputable def lsPhi (N : ℝ) (α : ℝ≥0∞) (γ u v : ℝ) : ℝ :=
  (N * ProbabilityTheory.marginAlphaLoss α ((5 * u + v) / (6 * γ)) +
      ProbabilityTheory.marginAlphaLoss α (-((5 * u + v) / (6 * γ)))) +
    2 * (N * ProbabilityTheory.marginAlphaLoss α u +
      ProbabilityTheory.marginAlphaLoss α (-u)) +
    (N * ProbabilityTheory.marginAlphaLoss α v +
      ProbabilityTheory.marginAlphaLoss α (-v))

private lemma lsPhi_eq_lsScaledRisk {N γ : ℝ} (hγ : γ ≠ 0) (α : ℝ≥0∞) (u v : ℝ) :
    lsPhi N α γ u v = lsScaledRisk N α γ ((5 * u + v) / (6 * γ)) ((v - u) / (6 * γ)) := by
  dsimp only [lsPhi]; rw [lsScaledRisk_def]
  have h1 : γ * ((5 * u + v) / (6 * γ) - (v - u) / (6 * γ)) = u := by field_simp [hγ]; ring
  have h2 : -γ * ((5 * u + v) / (6 * γ) - (v - u) / (6 * γ)) = -u := by linarith
  have h3 : γ * ((5 * u + v) / (6 * γ) + 5 * ((v - u) / (6 * γ))) = v := by field_simp [hγ]; ring
  have h4 : -γ * ((5 * u + v) / (6 * γ) + 5 * ((v - u) / (6 * γ))) = -v := by linarith
  rw [h1, h2, h3, h4]; ring

private lemma continuous_lsPhi (N : ℝ) {α : ℝ≥0∞} (hα : 0 < α) (γ : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ lsPhi N α γ q.1 q.2) := by
  have hg : Continuous (fun w : ℝ ↦ N * ProbabilityTheory.marginAlphaLoss α w +
      ProbabilityTheory.marginAlphaLoss α (-w)) :=
    (continuous_const.mul (ProbabilityTheory.continuous_marginAlphaLoss hα)).add
      ((ProbabilityTheory.continuous_marginAlphaLoss hα).comp continuous_neg)
  exact ((hg.comp ((continuous_const.mul continuous_fst |>.add continuous_snd).div_const _)).add
    (continuous_const.mul (hg.comp continuous_fst))).add (hg.comp continuous_snd)

private lemma hasDerivAt_pairLossSym (N : ℝ) {α : ℝ≥0∞} (hα : 0 < α) (w : ℝ) :
    HasDerivAt (fun z : ℝ ↦ N * ProbabilityTheory.marginAlphaLoss α z +
      ProbabilityTheory.marginAlphaLoss α (-z)) (lsBN N α w) w := by
  have h1 := (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα w).const_mul N
  have h2 : HasDerivAt (fun z : ℝ ↦ ProbabilityTheory.marginAlphaLoss α (-z))
      (-ProbabilityTheory.marginAlphaLossDeriv α (-w)) w := by
    change HasDerivAt (ProbabilityTheory.marginAlphaLoss α ∘ Neg.neg) _ w
    simpa using (ProbabilityTheory.hasDerivAt_marginAlphaLoss hα (-w)).comp w (hasDerivAt_neg w)
  refine (h1.add h2).congr_deriv ?_; rw [lsBN_eq_deriv_marginAlphaLoss]; ring

private lemma hasDerivAt_lsPhi_fst {N γ : ℝ} {α : ℝ≥0∞} (hα : 0 < α) (u v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lsPhi N α γ t v)
      ((5 / (6 * γ)) * lsBN N α ((5 * u + v) / (6 * γ)) + 2 * lsBN N α u) u := by
  have haff : HasDerivAt (fun t : ℝ ↦ (5 * t + v) / (6 * γ)) (5 / (6 * γ)) u := by
    have : (fun t : ℝ ↦ (5 * t + v) / (6 * γ)) = fun t : ℝ ↦ (5 / (6 * γ)) * t + v / (6 * γ) := by
      ext t; ring
    rw [this]; simpa using ((hasDerivAt_id u).const_mul (5 / (6 * γ))).add_const (v / (6 * γ))
  have hc := (hasDerivAt_pairLossSym N hα ((5 * u + v) / (6 * γ))).comp u haff
  refine ((hc.add ((hasDerivAt_pairLossSym N hα u).const_mul 2)).add
    (hasDerivAt_const u _)).congr_deriv ?_; ring

private lemma hasDerivAt_lsPhi_snd {N γ : ℝ} {α : ℝ≥0∞} (hα : 0 < α) (u v : ℝ) :
    HasDerivAt (fun t : ℝ ↦ lsPhi N α γ u t)
      ((1 / (6 * γ)) * lsBN N α ((5 * u + v) / (6 * γ)) + lsBN N α v) v := by
  have haff : HasDerivAt (fun t : ℝ ↦ (5 * u + t) / (6 * γ)) (1 / (6 * γ)) v := by
    have : (fun t : ℝ ↦ (5 * u + t) / (6 * γ)) =
        fun t : ℝ ↦ (1 / (6 * γ)) * t + 5 * u / (6 * γ) := by ext t; ring
    rw [this]; simpa using ((hasDerivAt_id v).const_mul (1 / (6 * γ))).add_const (5 * u / (6 * γ))
  have hc := (hasDerivAt_pairLossSym N hα ((5 * u + v) / (6 * γ))).comp v haff
  refine ((hc.add (hasDerivAt_const v _)).add
    (hasDerivAt_pairLossSym N hα v)).congr_deriv ?_; ring

private lemma lsBN_asymptotic_bounds {N a : ℝ} (hN : 1 < N) (ha : 2 ≤ a)
    (hlog : Real.log (2 * a) ≤ a * Real.log N - 1 / 2) :
    let z₀ := a * Real.log N
    let α := ENNReal.ofReal a
    (∀ x : ℝ, 4 * z₀ ≤ x → 0 < lsBN N α x ∧ lsBN N α x ≤ (N ^ a)⁻¹ ^ 2) ∧
    lsBN N α (z₀ - 1 / 2) ≤ -(N * Real.exp (-(1 / 2)) / (8 * a)) * (N ^ a)⁻¹ := by
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hα1 : 1 < ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by linarith)
  have hα_top : ENNReal.ofReal a < ⊤ := ENNReal.ofReal_lt_top
  have htoReal : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0.le
  have h2a_nonneg : 0 ≤ 2 - a⁻¹ := by
    have : a⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith
    linarith
  have hz₀_pos : 0 < a * Real.log N := mul_pos ha0 (Real.log_pos hN)
  have hNa : N ^ a = Real.exp (a * Real.log N) := by rw [Real.rpow_def_of_pos hN0, mul_comm]
  refine ⟨fun x hx ↦ ?_, ?_⟩
  · have hx_gt : (ENNReal.ofReal a).toReal * Real.log N < x := by rw [htoReal]; linarith
    refine ⟨(lsBN_pos_iff hN hα1 hα_top x).mpr hx_gt, ?_⟩
    rw [lsBN_ofReal_eq_w_mul hN0 ha0 x]
    have htail_le1 : 1 - Real.exp (-(x - a * Real.log N) / a) ≤ 1 := by
      linarith [Real.exp_pos (-(x - a * Real.log N) / a)]
    have hpow_ge : Real.exp (x * (2 - a⁻¹)) ≤ (1 + Real.exp x) ^ (2 - a⁻¹) := by
      rw [Real.exp_mul]
      exact Real.rpow_le_rpow (Real.exp_pos x).le (by linarith) h2a_nonneg
    have hdiv_le : Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹) ≤ Real.exp (-x * (1 - a⁻¹)) := by
      rw [div_le_iff₀ (by positivity)]
      calc
        Real.exp x = Real.exp (-x * (1 - a⁻¹)) * Real.exp (x * (2 - a⁻¹)) := by
          rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-x * (1 - a⁻¹)) * (1 + Real.exp x) ^ (2 - a⁻¹) :=
          mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos _).le
    have hexp_le : Real.exp (-x * (1 - a⁻¹)) ≤ (N ^ a)⁻¹ ^ 2 := by
      have hq : 1 / 2 ≤ 1 - a⁻¹ := by
        have : a⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ ha0 (by norm_num)]; linarith
        linarith
      calc
        Real.exp (-x * (1 - a⁻¹)) ≤ Real.exp (-(2 * (a * Real.log N))) :=
          Real.exp_le_exp.mpr (by nlinarith)
        _ = (N ^ a)⁻¹ ^ 2 := by
          rw [hNa, ← Real.exp_neg,
            show -(2 * (a * Real.log N)) = -(a * Real.log N) + -(a * Real.log N) by ring,
            Real.exp_add]
          ring
    have hnonneg : 0 ≤ 1 - Real.exp (-(x - a * Real.log N) / a) := by
      have hpos : 0 < lsBN N (ENNReal.ofReal a) x := (lsBN_pos_iff hN hα1 hα_top x).mpr hx_gt
      rw [lsBN_ofReal_eq_w_mul hN0 ha0 x] at hpos
      exact (pos_of_mul_pos_right hpos (by positivity)).le
    calc
      Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹) * (1 - Real.exp (-(x - a * Real.log N) / a))
        ≤ Real.exp x / (1 + Real.exp x) ^ (2 - a⁻¹) * 1 :=
          mul_le_mul_of_nonneg_left htail_le1 (by positivity)
      _ ≤ (N ^ a)⁻¹ ^ 2 := by linarith
  · let w := a * Real.log N - 1 / 2
    rw [lsBN_ofReal_eq_w_mul hN0 ha0 w]
    have hw_pos : 0 < w := by
      have : 0 < Real.log (2 * a) := Real.log_pos (by linarith)
      dsimp only [w]; linarith
    have hexpw_ge1 : 1 ≤ Real.exp w := Real.one_le_exp hw_pos.le
    have h1ew : 0 < 1 + Real.exp w := by positivity
    have hden_le : (1 + Real.exp w) ^ (2 - a⁻¹) ≤ 4 * Real.exp (w * (2 - a⁻¹)) := by
      calc
        (1 + Real.exp w) ^ (2 - a⁻¹) ≤ (2 * Real.exp w) ^ (2 - a⁻¹) :=
          Real.rpow_le_rpow h1ew.le (by linarith) h2a_nonneg
        _ = (2 : ℝ) ^ (2 - a⁻¹) * (Real.exp w) ^ (2 - a⁻¹) :=
          Real.mul_rpow (by norm_num) (Real.exp_pos w).le
        _ ≤ 2 ^ (2 : ℝ) * Real.exp (w * (2 - a⁻¹)) := by
          rw [Real.exp_mul]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [inv_pos.mpr ha0]))
            (by positivity)
        _ = 4 * Real.exp (w * (2 - a⁻¹)) := by norm_num
    have hpre_ge : (N * Real.exp (-(1 / 2)) / 4) * (N ^ a)⁻¹ ≤
        Real.exp w / (1 + Real.exp w) ^ (2 - a⁻¹) := by
      have hexp_le : (N * Real.exp (-(1 / 2)) / 4) * (N ^ a)⁻¹ ≤
          Real.exp w / (4 * Real.exp (w * (2 - a⁻¹))) := by
        have hNa_inv : (N ^ a)⁻¹ = Real.exp (-(a * Real.log N)) := by rw [hNa, ← Real.exp_neg]
        have hN_mul : N * Real.exp (-(1 / 2)) = Real.exp (Real.log N) * Real.exp (-(1 / 2)) :=
          congrArg (· * Real.exp (-(1 / 2))) (Real.exp_log hN0).symm
        rw [hNa_inv, le_div_iff₀ (by positivity)]
        have hlhs_eq :
            ((N * Real.exp (-(1 / 2)) / 4) * Real.exp (-(a * Real.log N))) *
              (4 * Real.exp (w * (2 - a⁻¹))) =
              Real.exp (Real.log N - 1 / 2 - a * Real.log N + w * (2 - a⁻¹)) := by
          rw [hN_mul]
          have hring :
              (Real.exp (Real.log N) * Real.exp (-(1 / 2)) / 4 *
                Real.exp (-(a * Real.log N))) * (4 * Real.exp (w * (2 - a⁻¹))) =
                (Real.exp (Real.log N) * Real.exp (-(1 / 2))) *
                  Real.exp (-(a * Real.log N)) * Real.exp (w * (2 - a⁻¹)) := by ring
          rw [hring, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
          congr 1
        rw [hlhs_eq]
        refine Real.exp_le_exp.mpr ?_
        have hdiff : w - (Real.log N - 1 / 2 - a * Real.log N + w * (2 - a⁻¹)) =
            (2 * a - 1) / (2 * a) := by
          dsimp only [w]; field_simp [ha0.ne']; ring
        have hnonneg : 0 ≤ (2 * a - 1) / (2 * a) := div_nonneg (by linarith) (by positivity)
        linarith
      exact hexp_le.trans (div_le_div_of_nonneg_left (Real.exp_pos w).le (by positivity) hden_le)
    have htail_le : 1 - Real.exp (-(w - a * Real.log N) / a) ≤ -(1 / (2 * a)) := by
      have harg : -(w - a * Real.log N) / a = 1 / (2 * a) := by dsimp only [w]; ring
      rw [harg]; linarith [Real.add_one_le_exp (1 / (2 * a))]
    have hneg_half : -(1 / (2 * a)) ≤ 0 := by
      have : 0 ≤ 1 / (2 * a) := by positivity
      linarith
    calc
      Real.exp w / (1 + Real.exp w) ^ (2 - a⁻¹) * (1 - Real.exp (-(w - a * Real.log N) / a))
        ≤ Real.exp w / (1 + Real.exp w) ^ (2 - a⁻¹) * (-(1 / (2 * a))) :=
          mul_le_mul_of_nonneg_left htail_le (by positivity)
      _ ≤ ((N * Real.exp (-(1 / 2)) / 4) * (N ^ a)⁻¹) * (-(1 / (2 * a))) :=
          mul_le_mul_of_nonpos_right hpre_ge hneg_half
      _ = -(N * Real.exp (-(1 / 2)) / (8 * a)) * (N ^ a)⁻¹ := by ring

private lemma lt_of_isMinOn_Icc_of_hasDerivAt_pos (f : ℝ → ℝ) {a b x d : ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b) (hmin : IsMinOn f (Set.Icc a b) x)
    (hd : HasDerivAt f d b) (hd_pos : 0 < d) : x < b := by
  refine lt_of_le_of_ne hx.2 fun heq ↦ ?_
  apply not_isMinOn_Icc_right_of_deriv_pos hab hd hd_pos
  intro t ht; have hle := hmin ht; dsimp only at hle; rwa [← heq]

private lemma gt_of_isMinOn_Icc_of_hasDerivAt_neg (f : ℝ → ℝ) {a b x d : ℝ}
    (hab : a < b) (hx : x ∈ Set.Icc a b) (hmin : IsMinOn f (Set.Icc a b) x)
    (hd : HasDerivAt f d a) (hd_neg : d < 0) : a < x := by
  refine lt_of_le_of_ne hx.1 fun heq ↦ ?_
  apply not_isMinOn_Icc_left_of_deriv_neg hab hd hd_neg
  intro t ht; have hle := hmin ht; dsimp only at hle; rwa [heq]

private lemma exists_interior_crit_of_coupled_derivs {Φ : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    {γ z₀ M K : ℝ} (hγ0 : 0 < γ)
    (hΦ_cont : Continuous (fun q : ℝ × ℝ ↦ Φ q.1 q.2))
    (hΦ_fst : ∀ u v : ℝ, HasDerivAt (fun t ↦ Φ t v)
      ((5 / (6 * γ)) * B ((5 * u + v) / (6 * γ)) + 2 * B u) u)
    (hΦ_snd : ∀ u v : ℝ, HasDerivAt (fun t ↦ Φ u t)
      ((1 / (6 * γ)) * B ((5 * u + v) / (6 * γ)) + B v) v)
    (hBz₀ : B z₀ = 0)
    (hBθ : ∀ u v : ℝ, u ∈ Set.Icc (z₀ - 1 / 2) z₀ → v ∈ Set.Icc (z₀ - 1 / 2) z₀ →
      0 < B ((5 * u + v) / (6 * γ)) ∧ B ((5 * u + v) / (6 * γ)) ≤ M)
    (hB_left : B (z₀ - 1 / 2) ≤ -K)
    (hgap : (5 / (6 * γ)) * M < 2 * K) :
    ∃ u_star v_star : ℝ,
      u_star ∈ Set.Ioo (z₀ - 1 / 2) z₀ ∧
      v_star ∈ Set.Ioo (z₀ - 1 / 2) z₀ ∧
      (5 / (6 * γ)) * B ((5 * u_star + v_star) / (6 * γ)) + 2 * B u_star = 0 ∧
      (1 / (6 * γ)) * B ((5 * u_star + v_star) / (6 * γ)) + B v_star = 0 := by
  obtain ⟨⟨u_star, v_star⟩, h_mem, h_min⟩ :=
    (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Set.Icc (z₀ - 1 / 2) z₀ ×ˢ Set.Icc (z₀ - 1 / 2) z₀)).exists_isMinOn
      ⟨(z₀, z₀), ⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩ hΦ_cont.continuousOn
  have hmin_u : IsMinOn (fun t ↦ Φ t v_star) (Set.Icc (z₀ - 1 / 2) z₀) u_star :=
    fun t ht ↦ h_min (Set.mk_mem_prod ht h_mem.2)
  have hmin_v : IsMinOn (fun t ↦ Φ u_star t) (Set.Icc (z₀ - 1 / 2) z₀) v_star :=
    fun t ht ↦ h_min (Set.mk_mem_prod h_mem.1 ht)
  have hu_lt_z₀ : u_star < z₀ := by
    refine lt_of_isMinOn_Icc_of_hasDerivAt_pos (fun t ↦ Φ t v_star)
      (by linarith) h_mem.1 hmin_u (hΦ_fst z₀ v_star) ?_
    have h1 := (hBθ z₀ v_star ⟨by linarith, le_rfl⟩ h_mem.2).1
    rw [hBz₀]; positivity
  have hv_lt_z₀ : v_star < z₀ := by
    refine lt_of_isMinOn_Icc_of_hasDerivAt_pos (fun t ↦ Φ u_star t)
      (by linarith) h_mem.2 hmin_v (hΦ_snd u_star z₀) ?_
    have h1 := (hBθ u_star z₀ h_mem.1 ⟨by linarith, le_rfl⟩).1
    rw [hBz₀]; positivity
  have hu_gt_left : z₀ - 1 / 2 < u_star := by
    refine gt_of_isMinOn_Icc_of_hasDerivAt_neg (fun t ↦ Φ t v_star)
      (by linarith) h_mem.1 hmin_u (hΦ_fst (z₀ - 1 / 2) v_star) ?_
    have h1 := (hBθ (z₀ - 1 / 2) v_star ⟨le_rfl, by linarith⟩ h_mem.2).2
    have h56 : 0 < 5 / (6 * γ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 h56.le
    linarith
  have hv_gt_left : z₀ - 1 / 2 < v_star := by
    refine gt_of_isMinOn_Icc_of_hasDerivAt_neg (fun t ↦ Φ u_star t)
      (by linarith) h_mem.2 hmin_v (hΦ_snd u_star (z₀ - 1 / 2)) ?_
    have h1 := (hBθ u_star (z₀ - 1 / 2) h_mem.1 ⟨le_rfl, by linarith⟩).2
    have hM_pos : 0 < M :=
      (hBθ z₀ z₀ ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩).1.trans_le
        (hBθ z₀ z₀ ⟨by linarith, le_rfl⟩ ⟨by linarith, le_rfl⟩).2
    have h56_pos : 0 < 5 / (6 * γ) := by positivity
    have hK_pos : 0 < K := by have := mul_pos h56_pos hM_pos; linarith
    have h16_pos : 0 < 1 / (6 * γ) := by positivity
    have h16_eq : (1 / (6 * γ)) * M = (1 / 5) * ((5 / (6 * γ)) * M) := by ring
    have hmul := mul_le_mul_of_nonneg_left h1 h16_pos.le
    linarith
  have hdu_zero : (5 / (6 * γ)) * B ((5 * u_star + v_star) / (6 * γ)) + 2 * B u_star = 0 := by
    have hloc : IsLocalMin (fun t ↦ Φ t v_star) u_star :=
      Filter.mem_of_superset (Icc_mem_nhds hu_gt_left hu_lt_z₀) fun t ht ↦ hmin_u ht
    exact (hΦ_fst u_star v_star).deriv.symm.trans hloc.deriv_eq_zero
  have hdv_zero : (1 / (6 * γ)) * B ((5 * u_star + v_star) / (6 * γ)) + B v_star = 0 := by
    have hloc : IsLocalMin (fun t ↦ Φ u_star t) v_star :=
      Filter.mem_of_superset (Icc_mem_nhds hv_gt_left hv_lt_z₀) fun t ht ↦ hmin_v ht
    exact (hΦ_snd u_star v_star).deriv.symm.trans hloc.deriv_eq_zero
  exact ⟨u_star, v_star, ⟨hu_gt_left, hu_lt_z₀⟩, ⟨hv_gt_left, hv_lt_z₀⟩, hdu_zero, hdv_zero⟩

private lemma strictMonoOn_ray_of_second_deriv_pos {g B g'' : ℝ → ℝ}
    {x₀ dx u₀ du v₀ dv : ℝ}
    (hg : ∀ w : ℝ, HasDerivAt g (B w) w) (hB : ∀ w : ℝ, HasDerivAt B (g'' w) w)
    (h0 : dx * B x₀ + 2 * du * B u₀ + dv * B v₀ = 0)
    (hpos : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < dx ^ 2 * g'' (x₀ + t * dx) + 2 * du ^ 2 * g'' (u₀ + t * du) +
        dv ^ 2 * g'' (v₀ + t * dv)) :
    g x₀ + 2 * g u₀ + g v₀ < g (x₀ + dx) + 2 * g (u₀ + du) + g (v₀ + dv) := by
  let h : ℝ → ℝ := fun t ↦ g (x₀ + t * dx) + 2 * g (u₀ + t * du) + g (v₀ + t * dv)
  let h' : ℝ → ℝ := fun t ↦
    dx * B (x₀ + t * dx) + 2 * du * B (u₀ + t * du) + dv * B (v₀ + t * dv)
  let h'' : ℝ → ℝ := fun t ↦
    dx ^ 2 * g'' (x₀ + t * dx) + 2 * du ^ 2 * g'' (u₀ + t * du) + dv ^ 2 * g'' (v₀ + t * dv)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := by
    intro t
    have ha1 : HasDerivAt (fun s : ℝ ↦ x₀ + s * dx) dx t := by
      simpa using ((hasDerivAt_id t).mul_const dx).const_add x₀
    have ha2 : HasDerivAt (fun s : ℝ ↦ u₀ + s * du) du t := by
      simpa using ((hasDerivAt_id t).mul_const du).const_add u₀
    have ha3 : HasDerivAt (fun s : ℝ ↦ v₀ + s * dv) dv t := by
      simpa using ((hasDerivAt_id t).mul_const dv).const_add v₀
    have hc1 : HasDerivAt (fun s : ℝ ↦ g (x₀ + s * dx)) (B (x₀ + t * dx) * dx) t := by
      change HasDerivAt (g ∘ fun s : ℝ ↦ x₀ + s * dx) _ t; exact (hg _).comp t ha1
    have hc2 : HasDerivAt (fun s : ℝ ↦ g (u₀ + s * du)) (B (u₀ + t * du) * du) t := by
      change HasDerivAt (g ∘ fun s : ℝ ↦ u₀ + s * du) _ t; exact (hg _).comp t ha2
    have hc3 : HasDerivAt (fun s : ℝ ↦ g (v₀ + s * dv)) (B (v₀ + t * dv) * dv) t := by
      change HasDerivAt (g ∘ fun s : ℝ ↦ v₀ + s * dv) _ t; exact (hg _).comp t ha3
    refine ((hc1.add (hc2.const_mul 2)).add hc3).congr_deriv ?_; dsimp only [h']; ring
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' (h'' t) t := by
    intro t
    have ha1 : HasDerivAt (fun s : ℝ ↦ x₀ + s * dx) dx t := by
      simpa using ((hasDerivAt_id t).mul_const dx).const_add x₀
    have ha2 : HasDerivAt (fun s : ℝ ↦ u₀ + s * du) du t := by
      simpa using ((hasDerivAt_id t).mul_const du).const_add u₀
    have ha3 : HasDerivAt (fun s : ℝ ↦ v₀ + s * dv) dv t := by
      simpa using ((hasDerivAt_id t).mul_const dv).const_add v₀
    have hc1 : HasDerivAt (fun s : ℝ ↦ B (x₀ + s * dx)) (g'' (x₀ + t * dx) * dx) t := by
      change HasDerivAt (B ∘ fun s : ℝ ↦ x₀ + s * dx) _ t; exact (hB _).comp t ha1
    have hc2 : HasDerivAt (fun s : ℝ ↦ B (u₀ + s * du)) (g'' (u₀ + t * du) * du) t := by
      change HasDerivAt (B ∘ fun s : ℝ ↦ u₀ + s * du) _ t; exact (hB _).comp t ha2
    have hc3 : HasDerivAt (fun s : ℝ ↦ B (v₀ + s * dv)) (g'' (v₀ + t * dv) * dv) t := by
      change HasDerivAt (B ∘ fun s : ℝ ↦ v₀ + s * dv) _ t; exact (hB _).comp t ha3
    refine (((hc1.const_mul dx).add (hc2.const_mul (2 * du))).add (hc3.const_mul dv)).congr_deriv ?_
    dsimp only [h'']; ring
  have hh'0 : h' 0 = 0 := by simpa [h'] using h0
  have hint : interior (Set.Icc (0 : ℝ) 1) = Set.Ioo 0 1 := interior_Icc
  have hstrict' : StrictMonoOn h' (Set.Icc (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hh'_deriv t).continuousAt).continuousOn
      fun t ht ↦ by rw [(hh'_deriv t).deriv]; exact hpos t (hint ▸ ht)
  have hstrict : StrictMonoOn h (Set.Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) 1)
      (continuous_iff_continuousAt.mpr fun t ↦ (hh_deriv t).continuousAt).continuousOn fun t ht ↦ ?_
    rw [(hh_deriv t).deriv, ← hh'0]
    exact hstrict' ⟨le_rfl, zero_le_one⟩ (Set.Ioo_subset_Icc_self (hint ▸ ht))
      (Set.mem_Ioo.mp (hint ▸ ht)).1
  have hh0 : h 0 = g x₀ + 2 * g u₀ + g v₀ := by simp [h]
  have hh1 : h 1 = g (x₀ + dx) + 2 * g (u₀ + du) + g (v₀ + dv) := by simp [h]
  rw [← hh0, ← hh1]
  exact hstrict ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one

private lemma mem_Icc_convex_combo {a b x y t : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : x + t * (y - x) ∈ Set.Icc a b := by
  have heq : x + t * (y - x) = (1 - t) * x + t * y := by ring
  rw [heq]; exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩

private lemma ls_repaired_hessian_margin_pos {N a γ : ℝ} (hN : 1 < N) (ha : 2 ≤ a) (hγ0 : 0 < γ)
    (hC2 : (416 / (9 * γ ^ 2)) * a < N ^ a) :
    0 < (N * (N ^ a)⁻¹) / (16 * a) - (52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2) := by
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hNa_pos : 0 < N ^ a := by positivity
  have hmul : 416 * a < 9 * γ ^ 2 * N ^ a := by
    have : (416 * a) / (9 * γ ^ 2) < N ^ a := by simpa [div_mul_eq_mul_div] using hC2
    have h1 := (div_lt_iff₀ (by positivity : 0 < 9 * γ ^ 2)).mp this
    linarith
  have hfactor :
      (N * (N ^ a)⁻¹) / (16 * a) - (52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2) =
        N * (N ^ a)⁻¹ * (1 / (16 * a) - (104 * (N ^ a)⁻¹) / (36 * γ ^ 2)) := by ring
  rw [hfactor]
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  calc
    104 * (N ^ a)⁻¹ * (16 * a) = 4 * (416 * a) * (N ^ a)⁻¹ := by ring
    _ < 4 * (9 * γ ^ 2 * N ^ a) * (N ^ a)⁻¹ := by gcongr
    _ = 36 * γ ^ 2 * (N ^ a * (N ^ a)⁻¹) := by ring
    _ = 36 * γ ^ 2 := by rw [mul_inv_cancel₀ hNa_pos.ne', mul_one]
    _ = 1 * (36 * γ ^ 2) := (one_mul _).symm

private lemma lsPhi_strict_local_min {N a γ u_star v_star : ℝ} (hN : 1 < N) (ha : 2 ≤ a)
    (hγ0 : 0 < γ) (hγ6 : γ < 1 / 6) (hz₀_ge : 2 ≤ a * Real.log N)
    (hu_mem : u_star ∈ Set.Ioo (a * Real.log N - 1 / 2) (a * Real.log N))
    (hv_mem : v_star ∈ Set.Ioo (a * Real.log N - 1 / 2) (a * Real.log N))
    (hdu_zero : (5 / (6 * γ)) * lsBN N (ENNReal.ofReal a) ((5 * u_star + v_star) / (6 * γ)) +
      2 * lsBN N (ENNReal.ofReal a) u_star = 0)
    (hdv_zero : (1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) ((5 * u_star + v_star) / (6 * γ)) +
      lsBN N (ENNReal.ofReal a) v_star = 0)
    (hderiv2 :
      (∀ w ∈ Set.Icc (a * Real.log N - 1 / 2) (a * Real.log N),
        (N * (N ^ a)⁻¹) / (16 * a) ≤
          N * ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) w +
            ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) (-w)) ∧
      (∀ x : ℝ, 4 * (a * Real.log N) ≤ x →
        |N * ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) x +
          ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) (-x)| ≤
          2 * N * (N ^ a)⁻¹ ^ 2))
    (hC2 : (416 / (9 * γ ^ 2)) * a < N ^ a) :
    let θ₁ := (5 * u_star + v_star) / (6 * γ)
    let θ₂ := (v_star - u_star) / (6 * γ)
    let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, θ₂]
    ∃ δ : ℝ, 0 < δ ∧ ∀ ψ ∈ Metric.ball θ δ, ψ ≠ θ →
      lsNoisyRisk (ENNReal.ofReal a) (1 / (N + 1)) γ θ <
        lsNoisyRisk (ENNReal.ofReal a) (1 / (N + 1)) γ ψ := by
  dsimp only
  have ha0 : 0 < a := by linarith
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hα0 : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha0
  let z₀ := a * Real.log N
  let Q : Set (ℝ × ℝ) := Set.Icc (z₀ - 1 / 2) z₀ ×ˢ Set.Icc (z₀ - 1 / 2) z₀
  let U : Set (ℝ × ℝ) := Set.Ioo (z₀ - 1 / 2) z₀ ×ˢ Set.Ioo (z₀ - 1 / 2) z₀
  let θ₁ := (5 * u_star + v_star) / (6 * γ)
  let θ₂ := (v_star - u_star) / (6 * γ)
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, θ₂]
  have hθ₀ : θ.ofLp 0 = θ₁ := rfl
  have hθ₁ : θ.ofLp 1 = θ₂ := rfl
  have hpen_eq : γ * (θ₁ - θ₂) = u_star := by dsimp only [θ₁, θ₂]; field_simp [hγ0.ne']; ring
  have hpull_eq : γ * (θ₁ + 5 * θ₂) = v_star := by dsimp only [θ₁, θ₂]; field_simp [hγ0.ne']; ring
  let T : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun ψ ↦
    (γ * (ψ.ofLp 0 - ψ.ofLp 1), γ * (ψ.ofLp 0 + 5 * ψ.ofLp 1))
  have hp0 : Continuous (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ ψ.ofLp 0) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hp1 : Continuous (fun ψ : EuclideanSpace ℝ (Fin 2) ↦ ψ.ofLp 1) :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  have hT_cont : Continuous T :=
    (continuous_const.mul (hp0.sub hp1)).prodMk
      (continuous_const.mul (hp0.add (continuous_const.mul hp1)))
  have hTθ : T θ = (u_star, v_star) := by
    ext
    · dsimp only [T]; rw [hθ₀, hθ₁]; exact hpen_eq
    · dsimp only [T]; rw [hθ₀, hθ₁]; exact hpull_eq
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hθ_in_pre : θ ∈ T ⁻¹' U := by rw [Set.mem_preimage, hTθ]; exact ⟨hu_mem, hv_mem⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp (hU_open.preimage hT_cont) θ hθ_in_pre
  refine ⟨δ, hδ_pos, fun ψ hψ_ball hψ_ne ↦ ?_⟩
  have hTψ_U : T ψ ∈ U := hδ_ball hψ_ball
  obtain ⟨u', v', huv'_eq⟩ : ∃ u' v' : ℝ, T ψ = (u', v') := ⟨_, _, rfl⟩
  have huv'_Q : (u', v') ∈ Q :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self (huv'_eq ▸ hTψ_U)
  have huv'_ne : (u', v') ≠ (u_star, v_star) := by
    intro heq; apply hψ_ne
    have h1 : γ * (ψ.ofLp 0 - ψ.ofLp 1) = γ * (θ₁ - θ₂) :=
      (congrArg Prod.fst (huv'_eq.trans heq)).trans hpen_eq.symm
    have h2 : γ * (ψ.ofLp 0 + 5 * ψ.ofLp 1) = γ * (θ₁ + 5 * θ₂) :=
      (congrArg Prod.snd (huv'_eq.trans heq)).trans hpull_eq.symm
    have h1' : ψ.ofLp 0 - ψ.ofLp 1 = θ₁ - θ₂ := (mul_eq_mul_left_iff.mp h1).resolve_right hγ0.ne'
    have h2' : ψ.ofLp 0 + 5 * ψ.ofLp 1 = θ₁ + 5 * θ₂ :=
      (mul_eq_mul_left_iff.mp h2).resolve_right hγ0.ne'
    ext j; fin_cases j
    · change ψ.ofLp 0 = θ₁; linarith
    · change ψ.ofLp 1 = θ₂; linarith
  have hduv_pos : 0 < (u' - u_star) ^ 2 + (v' - v_star) ^ 2 := by
    by_contra! hle
    have hdu0 : u' - u_star = 0 := by nlinarith [sq_nonneg (u' - u_star), sq_nonneg (v' - v_star)]
    have hdv0 : v' - v_star = 0 := by nlinarith [sq_nonneg (u' - u_star), sq_nonneg (v' - v_star)]
    apply huv'_ne; ext <;> dsimp only <;> linarith
  have hcoeff_pos := ls_repaired_hessian_margin_pos hN ha hγ0 hC2
  let dx := (5 * (u' - u_star) + (v' - v_star)) / (6 * γ)
  let g : ℝ → ℝ := fun w ↦ N * ProbabilityTheory.marginAlphaLoss (ENNReal.ofReal a) w +
    ProbabilityTheory.marginAlphaLoss (ENNReal.ofReal a) (-w)
  let g'' : ℝ → ℝ := fun w ↦ N * ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) w +
    ProbabilityTheory.marginAlphaLossDeriv2 (ENNReal.ofReal a) (-w)
  have h0_ray : dx * lsBN N (ENNReal.ofReal a) θ₁ +
      2 * (u' - u_star) * lsBN N (ENNReal.ofReal a) u_star +
      (v' - v_star) * lsBN N (ENNReal.ofReal a) v_star = 0 := by
    have hlin :
        dx * lsBN N (ENNReal.ofReal a) θ₁ +
            2 * (u' - u_star) * lsBN N (ENNReal.ofReal a) u_star +
            (v' - v_star) * lsBN N (ENNReal.ofReal a) v_star =
          (u' - u_star) * ((5 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ +
            2 * lsBN N (ENNReal.ofReal a) u_star) +
          (v' - v_star) * ((1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ +
            lsBN N (ENNReal.ofReal a) v_star) := by dsimp only [dx]; ring
    rw [hlin, hdu_zero, hdv_zero]; ring
  have hpos_ray : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < dx ^ 2 * g'' (θ₁ + t * dx) + 2 * (u' - u_star) ^ 2 * g'' (u_star + t * (u' - u_star)) +
        (v' - v_star) ^ 2 * g'' (v_star + t * (v' - v_star)) := by
    intro t ht
    have hseg_u : u_star + t * (u' - u_star) ∈ Set.Icc (z₀ - 1 / 2) z₀ :=
      mem_Icc_convex_combo (Set.Ioo_subset_Icc_self hu_mem) huv'_Q.1 ht.1.le ht.2.le
    have hseg_v : v_star + t * (v' - v_star) ∈ Set.Icc (z₀ - 1 / 2) z₀ :=
      mem_Icc_convex_combo (Set.Ioo_subset_Icc_self hv_mem) huv'_Q.2 ht.1.le ht.2.le
    have hx_eq : θ₁ + t * dx =
        (5 * (u_star + t * (u' - u_star)) + (v_star + t * (v' - v_star))) / (6 * γ) := by
      dsimp only [θ₁, dx]; ring
    have hx_ge : 4 * z₀ ≤ θ₁ + t * dx := by
      rw [hx_eq, le_div_iff₀ (by positivity)]
      have h6γ : 6 * γ < 1 := by linarith
      have hz₀_pos : 0 < z₀ := by change 0 < a * Real.log N; linarith
      have h4z : 4 * z₀ * (6 * γ) ≤ 4 * z₀ := by nlinarith
      linarith [hseg_u.1, hseg_v.1]
    have hg1 : (N * (N ^ a)⁻¹) / (16 * a) ≤ g'' (u_star + t * (u' - u_star)) := hderiv2.1 _ hseg_u
    have hg2 : (N * (N ^ a)⁻¹) / (16 * a) ≤ g'' (v_star + t * (v' - v_star)) := hderiv2.1 _ hseg_v
    have hgθ : |g'' (θ₁ + t * dx)| ≤ 2 * N * (N ^ a)⁻¹ ^ 2 := hderiv2.2 _ hx_ge
    have hdx_sq : dx ^ 2 ≤ (26 / (36 * γ ^ 2)) * ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) := by
      dsimp only [dx]
      rw [div_pow, show (6 * γ) ^ 2 = 36 * γ ^ 2 by ring, div_mul_eq_mul_div,
        div_le_div_iff_of_pos_right (by positivity)]
      nlinarith [sq_nonneg ((u' - u_star) - 5 * (v' - v_star))]
    have hterm_θ : -((52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2) *
        ((u' - u_star) ^ 2 + (v' - v_star) ^ 2)) ≤ dx ^ 2 * g'' (θ₁ + t * dx) := by
      have h1 : -(2 * N * (N ^ a)⁻¹ ^ 2) ≤ g'' (θ₁ + t * dx) := by
        linarith [neg_abs_le (g'' (θ₁ + t * dx))]
      have hpos2 : 0 ≤ 2 * N * (N ^ a)⁻¹ ^ 2 := by positivity
      have hneg : -(2 * N * (N ^ a)⁻¹ ^ 2) ≤ 0 := by linarith
      have hle_dbl :
          -((52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2) *
              ((u' - u_star) ^ 2 + (v' - v_star) ^ 2)) ≤
            -((52 / (36 * γ ^ 2)) * (N * (N ^ a)⁻¹ ^ 2) *
              ((u' - u_star) ^ 2 + (v' - v_star) ^ 2)) := by
        have hnn : 0 ≤ (52 / (36 * γ ^ 2)) * (N * (N ^ a)⁻¹ ^ 2) *
            ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) := by positivity
        linarith
      calc
        -((52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2) * ((u' - u_star) ^ 2 + (v' - v_star) ^ 2))
          ≤ -((52 / (36 * γ ^ 2)) * (N * (N ^ a)⁻¹ ^ 2) *
              ((u' - u_star) ^ 2 + (v' - v_star) ^ 2)) := hle_dbl
        _ = ((26 / (36 * γ ^ 2)) * ((u' - u_star) ^ 2 + (v' - v_star) ^ 2)) *
              (-(2 * N * (N ^ a)⁻¹ ^ 2)) := by ring
        _ ≤ dx ^ 2 * (-(2 * N * (N ^ a)⁻¹ ^ 2)) := mul_le_mul_of_nonpos_right hdx_sq hneg
        _ ≤ dx ^ 2 * g'' (θ₁ + t * dx) := mul_le_mul_of_nonneg_left h1 (sq_nonneg dx)
    have hterm_uv : ((N * (N ^ a)⁻¹) / (16 * a)) * ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) ≤
        2 * (u' - u_star) ^ 2 * g'' (u_star + t * (u' - u_star)) +
          (v' - v_star) ^ 2 * g'' (v_star + t * (v' - v_star)) := by
      have ha_nonneg : 0 ≤ (N * (N ^ a)⁻¹) / (16 * a) := by positivity
      have h1 : (u' - u_star) ^ 2 * ((N * (N ^ a)⁻¹) / (16 * a)) ≤
          (u' - u_star) ^ 2 * g'' (u_star + t * (u' - u_star)) :=
        mul_le_mul_of_nonneg_left hg1 (sq_nonneg _)
      have h2 : (v' - v_star) ^ 2 * ((N * (N ^ a)⁻¹) / (16 * a)) ≤
          (v' - v_star) ^ 2 * g'' (v_star + t * (v' - v_star)) :=
        mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)
      have h3 : 0 ≤ (u' - u_star) ^ 2 * g'' (u_star + t * (u' - u_star)) :=
        mul_nonneg (sq_nonneg _) (ha_nonneg.trans hg1)
      linarith
    have hprod_pos :
        0 < ((N * (N ^ a)⁻¹) / (16 * a) - (52 / (36 * γ ^ 2)) * (2 * N * (N ^ a)⁻¹ ^ 2)) *
          ((u' - u_star) ^ 2 + (v' - v_star) ^ 2) := mul_pos hcoeff_pos hduv_pos
    linarith
  have hray := strictMonoOn_ray_of_second_deriv_pos
    (hasDerivAt_pairLossSym N hα0) (hasDerivAt_lsBN N (ENNReal.ofReal a)) h0_ray hpos_ray
  have hθ₁_add : θ₁ + dx = (5 * u' + v') / (6 * γ) := by
    dsimp only [θ₁, dx]; field_simp [hγ0.ne']; ring
  have hu_add : u_star + (u' - u_star) = u' := by ring
  have hv_add : v_star + (v' - v_star) = v' := by ring
  rw [hθ₁_add, hu_add, hv_add] at hray
  have hscaled_θ : g θ₁ + 2 * g u_star + g v_star =
      lsScaledRisk N (ENNReal.ofReal a) γ (θ.ofLp 0) (θ.ofLp 1) := by
    have hphi : g θ₁ + 2 * g u_star + g v_star =
        lsPhi N (ENNReal.ofReal a) γ u_star v_star := rfl
    rw [hphi, lsPhi_eq_lsScaledRisk hγ0.ne', hθ₀, hθ₁]
  have hscaled_ψ : g ((5 * u' + v') / (6 * γ)) + 2 * g u' + g v' =
      lsScaledRisk N (ENNReal.ofReal a) γ (ψ.ofLp 0) (ψ.ofLp 1) := by
    have hphi : g ((5 * u' + v') / (6 * γ)) + 2 * g u' + g v' =
        lsPhi N (ENNReal.ofReal a) γ u' v' := rfl
    have hu' : γ * (ψ.ofLp 0 - ψ.ofLp 1) = u' := congrArg Prod.fst huv'_eq
    have hv' : γ * (ψ.ofLp 0 + 5 * ψ.ofLp 1) = v' := congrArg Prod.snd huv'_eq
    rw [hphi, lsPhi_eq_lsScaledRisk hγ0.ne']
    have h1 : (5 * u' + v') / (6 * γ) = ψ.ofLp 0 := by
      rw [← hu', ← hv']; field_simp [hγ0.ne']; ring
    have h2 : (v' - u') / (6 * γ) = ψ.ofLp 1 := by
      rw [← hu', ← hv']; field_simp [hγ0.ne']; ring
    rw [h1, h2]
  rw [hscaled_θ, hscaled_ψ,
    ← four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk hN (ENNReal.ofReal a) γ θ,
    ← four_mul_succ_mul_lsNoisyRisk_eq_lsScaledRisk hN (ENNReal.ofReal a) γ ψ] at hray
  exact lt_of_mul_lt_mul_left hray (by positivity)

private lemma lt_of_max4 {x a b c d e : ℝ}
    (h : max a (max b (max c (max d e))) < x) :
    a < x ∧ b < x ∧ c < x ∧ d < x ∧ e < x := by
  have h1 : a < x := (le_max_left a _).trans_lt h
  have hr1 : max b (max c (max d e)) < x := (le_max_right a _).trans_lt h
  have h2 : b < x := (le_max_left b _).trans_lt hr1
  have hr2 : max c (max d e) < x := (le_max_right b _).trans_lt hr1
  have h3 : c < x := (le_max_left c _).trans_lt hr2
  have hr3 : max d e < x := (le_max_right c _).trans_lt hr2
  exact ⟨h1, h2, h3, (le_max_left d e).trans_lt hr3, (le_max_right d e).trans_lt hr3⟩

private lemma exists_repaired_threshold {N γ : ℝ} (hN : 1 < N) (hγ0 : 0 < γ) :
    ∃ a₀ : ℝ, 1 < a₀ ∧ ∀ a : ℝ, a₀ < a →
      2 ≤ a ∧
      2 ≤ a * Real.log N ∧
      Real.log (2 * a) ≤ a * Real.log N - 1 / 2 ∧
      (416 / (9 * γ ^ 2)) * a < N ^ a ∧
      (5 / (6 * γ)) * (N ^ a)⁻¹ ^ 2 <
        2 * ((N * Real.exp (-(1 / 2)) / (8 * a)) * (N ^ a)⁻¹) := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  let L := Real.log N
  have hL : 0 < L := Real.log_pos hN
  let c := L / 4
  have hc : 0 < c := by positivity
  let C₁ := 4 * Real.exp (1 / 2) / (γ * N)
  let C₂ := 416 / (9 * γ ^ 2)
  let a₀ : ℝ := max (2 : ℝ) (max (2 / L) (max (2 * (|Real.log c| + 1) / L)
    (max (4 * C₁ / L ^ 2) (4 * C₂ / L ^ 2))))
  refine ⟨a₀, lt_of_lt_of_le (by norm_num) (le_max_left (2 : ℝ) _), fun a ha ↦ ?_⟩
  obtain ⟨ha_gt2, h2L, hlogL, hC1L, hC2L⟩ := lt_of_max4 ha
  have ha2 : 2 ≤ a := ha_gt2.le
  have ha0 : 0 < a := by linarith
  have hz₀_ge2 : 2 ≤ a * Real.log N := ((div_lt_iff₀ hL).mp h2L).le
  have hlog_bound : Real.log (2 * a) ≤ a * Real.log N - 1 / 2 := by
    have h1 : Real.log (2 * a) = Real.log (2 * c * a) - Real.log c := by
      rw [show 2 * c * a = c * (2 * a) by ring, Real.log_mul hc.ne' (by positivity)]; ring
    have h2 : Real.log (2 * c * a) ≤ 2 * c * a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h4 : 2 * (|Real.log c| + 1) < a * L := (div_lt_iff₀ hL).mp hlogL
    have habs : -|Real.log c| ≤ Real.log c := neg_abs_le _
    dsimp only [c, L] at h1 h2 h4 ⊢; linarith
  have hNa_quad : (L ^ 2 / 4) * a ^ 2 < N ^ a := by
    have hNa_eq : N ^ a = Real.exp (a * L / 2) ^ 2 := by
      rw [Real.rpow_def_of_pos hN0, sq, ← Real.exp_add]; congr 1; dsimp only [L]; ring
    have hexp_ge : a * L / 2 + 1 ≤ Real.exp (a * L / 2) := Real.add_one_le_exp (a * L / 2)
    rw [hNa_eq]; nlinarith [mul_pos ha0 hL]
  have hC1 : C₁ * a < N ^ a := by
    have h2 : 4 * C₁ < a * L ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hC1L
    nlinarith
  have hC2 : C₂ * a < N ^ a := by
    have h2 : 4 * C₂ < a * L ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hL)).mp hC2L
    nlinarith
  have hleft_gap : (5 / (6 * γ)) * (N ^ a)⁻¹ ^ 2 <
      2 * ((N * Real.exp (-(1 / 2)) / (8 * a)) * (N ^ a)⁻¹) := by
    have hNa_pos : 0 < N ^ a := by positivity
    have hmul : (4 * Real.exp (1 / 2) * a) / (γ * N) < N ^ a := by
      simpa [C₁, div_mul_eq_mul_div] using hC1
    have h1 : 4 * Real.exp (1 / 2) * a < N ^ a * (γ * N) := (div_lt_iff₀ (by positivity)).mp hmul
    have hexp_prod : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : 5 / (6 * γ) < 2 * (N * Real.exp (-(1 / 2)) / (8 * a)) * N ^ a := by
      have hrhs : 2 * (N * Real.exp (-(1 / 2)) / (8 * a)) * N ^ a =
          (N * Real.exp (-(1 / 2)) * N ^ a) / (4 * a) := by ring
      rw [hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hexp_pos : 0 < Real.exp (-(1 / 2)) := Real.exp_pos _
      have hae : 0 < a * Real.exp (1 / 2) := by positivity
      calc
        5 * (4 * a) = 20 * a * 1 := by ring
        _ = 20 * a * (Real.exp (1 / 2) * Real.exp (-(1 / 2))) := by rw [hexp_prod]
        _ < (24 * a * Real.exp (1 / 2)) * Real.exp (-(1 / 2)) := by nlinarith
        _ = 6 * (4 * Real.exp (1 / 2) * a) * Real.exp (-(1 / 2)) := by ring
        _ < 6 * (N ^ a * (γ * N)) * Real.exp (-(1 / 2)) := by nlinarith
        _ = N * Real.exp (-(1 / 2)) * N ^ a * (6 * γ) := by ring
    calc
      (5 / (6 * γ)) * (N ^ a)⁻¹ ^ 2 = ((5 / (6 * γ)) * (N ^ a)⁻¹) * (N ^ a)⁻¹ := by ring
      _ < (2 * (N * Real.exp (-(1 / 2)) / (8 * a))) * (N ^ a)⁻¹ := by
          refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hNa_pos)
          rw [mul_inv_lt_iff₀ hNa_pos]; exact h2
      _ = 2 * ((N * Real.exp (-(1 / 2)) / (8 * a)) * (N ^ a)⁻¹) := by ring
  exact ⟨ha2, hz₀_ge2, hlog_bound, hC2, hleft_gap⟩

/-- Large-$\alpha$ strict local optimality in the clean-accuracy cone: for every noise rate
$0 < p < 1/2$ and margin $0 < \gamma < 1/6$, there exists a threshold $a_0 > 1$ such that for all
$a > a_0$ ($\alpha = \mathrm{ENNReal.ofReal}\,a$), the noisy risk $R_\alpha^p$ admits a genuine
critical point $\theta$ inside the perfect-classification cone (with $0 < \theta_2 < \theta_1 / 5$
and $\theta_1 < a \gamma^{-1} \log((1 - p)/p)$) that is also a strict local minimizer of
$R_\alpha^p$ and achieves $100\%$ clean classification accuracy on $\mathcal{S}$. -/
theorem theorem_1_repaired_local_min {p γ : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hγ0 : 0 < γ) (hγ6 : γ < 1 / 6) :
    ∃ a₀ : ℝ, 1 < a₀ ∧ ∀ a : ℝ, a₀ < a →
      let α := ENNReal.ofReal a
      ∃ θ : EuclideanSpace ℝ (Fin 2),
        IsGoodLSSolution θ ∧
          0 < θ.ofLp 1 ∧
          θ.ofLp 1 < θ.ofLp 0 / 5 ∧
          θ.ofLp 0 < a * γ⁻¹ * Real.log ((1 - p) / p) ∧
          lsPartial1 ((1 - p) / p) α γ (θ.ofLp 0) (θ.ofLp 1) = 0 ∧
          lsPartial2 ((1 - p) / p) α γ (θ.ofLp 0) (θ.ofLp 1) = 0 ∧
          fderiv ℝ (lsNoisyRisk α p γ) θ = 0 ∧
          (∃ δ : ℝ, 0 < δ ∧ ∀ θ' ∈ Metric.ball θ δ, θ' ≠ θ →
            lsNoisyRisk α p γ θ < lsNoisyRisk α p γ θ') ∧
          lsCleanAccuracy γ θ = 1 := by
  let N := (1 - p) / p
  have hN : 1 < N := by dsimp only [N]; rw [one_lt_div hp0]; linarith
  have hp_eq : p = 1 / (N + 1) := by dsimp only [N]; field_simp [hp0.ne']; ring
  obtain ⟨a₀, ha₀_gt1, hthresh⟩ := exists_repaired_threshold hN hγ0
  refine ⟨a₀, ha₀_gt1, fun a ha ↦ ?_⟩
  dsimp only
  obtain ⟨ha2, hz₀_ge2, hlog_bound, hC2, hleft_gap⟩ := hthresh a ha
  have ha0 : 0 < a := by linarith
  have hα0 : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha0
  have hα1 : 1 < ENNReal.ofReal a := by
    rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff ha0).mpr (by linarith)
  have hα_top : ENNReal.ofReal a < ⊤ := ENNReal.ofReal_lt_top
  have htoReal : (ENNReal.ofReal a).toReal = a := ENNReal.toReal_ofReal ha0.le
  have hderiv2 := deriv2_lsBN_bounds hN ha2 hlog_bound
  have hBasym := lsBN_asymptotic_bounds hN ha2 hlog_bound
  have hB_strict_Icc : StrictMonoOn (lsBN N (ENNReal.ofReal a))
      (Set.Icc (a * Real.log N - 1 / 2) (a * Real.log N)) := by
    have hint_Icc :
        interior (Set.Icc (a * Real.log N - 1 / 2) (a * Real.log N)) =
          Set.Ioo (a * Real.log N - 1 / 2) (a * Real.log N) := interior_Icc
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuous_lsBN N (ENNReal.ofReal a)).continuousOn fun w hw ↦ ?_
    rw [(hasDerivAt_lsBN N (ENNReal.ofReal a) w).deriv]
    exact lt_of_lt_of_le (by positivity)
      (hderiv2.1 w (Set.Ioo_subset_Icc_self (hint_Icc ▸ hw)))
  obtain ⟨u_star, v_star, hu_mem, hv_mem, hdu_zero, hdv_zero⟩ :=
    exists_interior_crit_of_coupled_derivs hγ0 (continuous_lsPhi N hα0 γ)
      (hasDerivAt_lsPhi_fst hα0) (hasDerivAt_lsPhi_snd hα0)
      ((lsBN_eq_zero_iff hN hα1 hα_top (a * Real.log N)).mpr (by rw [htoReal]))
      (fun u v hu hv ↦ hBasym.1 _ (by
        rw [le_div_iff₀ (mul_pos (by norm_num) hγ0)]
        have h6γ : 6 * γ < 1 := by linarith
        nlinarith [hu.1, hv.1]))
      (by simpa using hBasym.2) hleft_gap
  let θ₁ := (5 * u_star + v_star) / (6 * γ)
  let θ₂ := (v_star - u_star) / (6 * γ)
  let θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![θ₁, θ₂]
  have hθ₀ : θ.ofLp 0 = θ₁ := rfl
  have hθ₁ : θ.ofLp 1 = θ₂ := rfl
  have hdu' :
      (5 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ + 2 * lsBN N (ENNReal.ofReal a) u_star = 0 :=
    hdu_zero
  have hdv' :
      (1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ + lsBN N (ENNReal.ofReal a) v_star = 0 :=
    hdv_zero
  have hBθ_pos : 0 < lsBN N (ENNReal.ofReal a) θ₁ := (hBasym.1 _ (by
    change 4 * (a * Real.log N) ≤ (5 * u_star + v_star) / (6 * γ)
    rw [le_div_iff₀ (mul_pos (by norm_num) hγ0)]
    have h6γ : 6 * γ < 1 := by linarith
    nlinarith [hu_mem.1, hv_mem.1])).1
  have hu_lt_v : u_star < v_star := by
    have hBu_lt_Bv : lsBN N (ENNReal.ofReal a) u_star < lsBN N (ENNReal.ofReal a) v_star := by
      have h12 : 5 / (6 * γ) = 2 * (5 / (12 * γ)) := by ring
      have hu_eq : lsBN N (ENNReal.ofReal a) u_star =
          -(5 / (12 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ := by
        rw [h12] at hdu'; linarith [hdu']
      have hv_eq : lsBN N (ENNReal.ofReal a) v_star =
          -(1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ := by linarith [hdv']
      rw [hu_eq, hv_eq]
      have hcoef : -(5 / (12 * γ)) < -(1 / (6 * γ)) := by
        have hlt : 1 / (6 * γ) < 5 / (12 * γ) := by
          rw [div_lt_div_iff₀ (mul_pos (by norm_num) hγ0) (mul_pos (by norm_num) hγ0)]; linarith
        linarith
      exact mul_lt_mul_of_pos_right hcoef hBθ_pos
    exact (hB_strict_Icc.lt_iff_lt
      (Set.Ioo_subset_Icc_self hu_mem) (Set.Ioo_subset_Icc_self hv_mem)).mp hBu_lt_Bv
  have hθ₂_pos : 0 < θ₂ := div_pos (sub_pos.mpr hu_lt_v) (by positivity)
  have hθ₂_lt_fifth : θ₂ < θ₁ / 5 := by
    have hdiff : 0 < θ₁ - 5 * θ₂ := by
      have : θ₁ - 5 * θ₂ = (10 * u_star - 4 * v_star) / (6 * γ) := by
        dsimp only [θ₁, θ₂]; field_simp [hγ0.ne']; ring
      rw [this]; exact div_pos (by linarith [hu_mem.1, hv_mem.2, hz₀_ge2]) (by positivity)
    linarith
  have hθ₁_pos : 0 < θ₁ := by linarith
  have hθ₁_lt_hi : θ₁ < a * γ⁻¹ * Real.log N := by
    dsimp only [θ₁]
    have hnum : 5 * u_star + v_star < 6 * (a * Real.log N) := by linarith [hu_mem.2, hv_mem.2]
    calc
      (5 * u_star + v_star) / (6 * γ) < (6 * (a * Real.log N)) / (6 * γ) :=
        div_lt_div_of_pos_right hnum (by positivity)
      _ = a * γ⁻¹ * Real.log N := by field_simp [hγ0.ne']
  have hgood : IsGoodLSSolution θ := by
    rw [isGoodLSSolution_def, hθ₀, hθ₁]; exact ⟨hθ₁_pos, by linarith, by linarith⟩
  have hpen_eq : γ * (θ₁ - θ₂) = u_star := by dsimp only [θ₁, θ₂]; field_simp [hγ0.ne']; ring
  have hpull_eq : γ * (θ₁ + 5 * θ₂) = v_star := by dsimp only [θ₁, θ₂]; field_simp [hγ0.ne']; ring
  have hp2_zero : lsPartial2 N (ENNReal.ofReal a) γ (θ.ofLp 0) (θ.ofLp 1) = 0 := by
    rw [hθ₀, hθ₁, lsPartial2_eq_lsBN, hpen_eq, hpull_eq]
    have hdiff :
        5 * lsBN N (ENNReal.ofReal a) v_star - 2 * lsBN N (ENNReal.ofReal a) u_star = 0 := by
      linear_combination 5 * hdv' - hdu'
    rw [hdiff, mul_zero]
  have hp1_zero : lsPartial1 N (ENNReal.ofReal a) γ (θ.ofLp 0) (θ.ofLp 1) = 0 := by
    have hsum := lsPartial1_add_lsPartial2 N (ENNReal.ofReal a) γ θ₁ θ₂
    rw [← hθ₀, ← hθ₁, hp2_zero, add_zero, hθ₀, hθ₁, hpull_eq] at hsum
    have h1 : lsBN N (ENNReal.ofReal a) θ₁ + 6 * γ * lsBN N (ENNReal.ofReal a) v_star = 0 := by
      have : 6 * γ * ((1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁ +
          lsBN N (ENNReal.ofReal a) v_star) = 0 := by rw [hdv']; ring
      have hcancel : 6 * γ * ((1 / (6 * γ)) * lsBN N (ENNReal.ofReal a) θ₁) =
          lsBN N (ENNReal.ofReal a) θ₁ := by field_simp [hγ0.ne']
      linarith
    rw [hθ₀, hθ₁]; linarith
  have hfderiv : fderiv ℝ (lsNoisyRisk (ENNReal.ofReal a) p γ) θ = 0 := by
    rw [hp_eq]; exact fderiv_lsNoisyRisk_eq_zero_of_partials hN hα0 hp1_zero hp2_zero
  obtain ⟨δ, hδ_pos, hδ_min⟩ :=
    lsPhi_strict_local_min hN ha2 hγ0 hγ6 hz₀_ge2 hu_mem hv_mem hdu_zero hdv_zero hderiv2 hC2
  refine ⟨θ, hgood, hθ₁ ▸ hθ₂_pos, hθ₀ ▸ hθ₁ ▸ hθ₂_lt_fifth, hθ₀ ▸ hθ₁_lt_hi,
    hp1_zero, hp2_zero, hfderiv, ⟨δ, hδ_pos, fun θ' hθ'_ball hθ'_ne ↦ ?_⟩,
    (isGoodLSSolution_iff_cleanAccuracy_eq_one hγ0 θ).mp hgood⟩
  rw [hp_eq]; exact hδ_min θ' hθ'_ball hθ'_ne


end Theorem1Robustness

end Papers.arxiv_2302_09114
