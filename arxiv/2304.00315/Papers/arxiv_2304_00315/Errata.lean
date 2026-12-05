module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamilton P Bueno, Aldo H S Medeiros, "On
   the limiting problems for two eigenvalue systems and variations", arXiv:2304.00315,
   https://arxiv.org/abs/2304.00315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_00315.Defs

import Papers.arxiv_2304_00315.Geometry
import Papers.arxiv_2304_00315.SystemP1
import Papers.arxiv_2304_00315.SystemP1Limit
import Papers.arxiv_2304_00315.SystemP2
import Papers.arxiv_2304_00315.SystemP2Limit
import Papers.arxiv_2304_00315.ViscosityOps
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Non-Vacuity Witness and Disproofs of Literal Source Discrepancies

Non-vacuity witness for the standing assumptions of H. Bueno and A. H. S. Medeiros, *On the
limiting problems for two eigenvalue systems and variations* (`arXiv:2304.00315`), together with
zero-`sorry` standard-Lean-axioms disproofs of the six literal source discrepancies identified in
the compiled LaTeX source:

1. `standing_hypotheses_nonvacuous`: concrete witness on $N = 1$, $\Omega = B_1(0)$,
   $s = t = \theta = 1/2$, $\alpha(p) = \beta(p) = p/2$, $p = 4$, $x_0 = x_1 = 0$,
   $x_2 = (1/2) e_0$.
2. `prop1_literal_false`: literal formula $\Lambda_{1,\infty} = R^{-(s\theta + (1-\theta)t)}$ in
   Lemma `prop1` (`main.tex:462-466`) fails whenever $x_0 \in B_1(0) \setminus \{0\}$.
3. `thm3_literal_false`: literal formulas in Theorem 3 `(ii)` and `(iii)` (`main.tex:323-324`)
   fail whenever $x_0 \in B_1(0) \setminus \{0\}$.
4. `thm32_literal_false`: literal formulas in Theorem `thm32` `(ii)`, `(iii)`, and `(iv)`
   (`main.tex:777-785`) fail on $B_1(0)$ for every pair $x_1 \neq x_2$.
5. `visc_literal_def_false`: literal viscosity supersolution definition using $u(x) - u(y)$
   (Definition 2, `main.tex:356-372`) fails for $u \equiv 0$, $f \equiv 0$ with
   $\varphi(x) = -\chi(x)\|x - x_0\|^2$.
6. `prop_visc_literal_false` (and `prop_visc_literal_rhs_weak_false`): literal omissions in
   Proposition `visc` (`main.tex:597-613`), namely non-integrability of the pointwise
   $C_0^1(\mathbb{R}^N)$ kernel when $N/\sigma < p \le 1/(1 - \sigma)$ (e.g. $N = 1$,
   $\sigma = 3/4$, $p = 2$) and the missing $|v_p(x_0)|^{\beta(p)}$ exponent in `main.tex:601`.
7. `thm4_literal_minus_false`: literal minus sign in Theorem 4 (`main.tex:379, 721`) fails at a
   positive interior maximum of every nontrivial nonnegative $u_\infty \in C_0(\overline{\Omega})$.
-/

namespace Papers.arxiv_2304_00315

open MeasureTheory Filter Set Metric
open scoped ENNReal NNReal Topology

public section

variable {N : ℕ}

/-! ### Private Helpers -/

private noncomputable def basisVec (N : ℕ) [NeZero N] : Rn N :=
  EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne N)⟩ (1 : ℝ)

private theorem norm_basisVec (N : ℕ) [NeZero N] : ‖basisVec N‖ = 1 := by
  simp [basisVec]

private theorem isExponentPair_half :
    IsExponentPair 1 (1 / 2 : ℝ) (fun p ↦ p / 2) (fun p ↦ p / 2) (1 / 2 : ℝ) := by
  rw [isExponentPair_iff]
  refine ⟨by norm_num, by norm_num, fun p hp ↦ ?_, ?_⟩
  · have hp2 : (2 : ℝ) < p := by norm_num at hp; exact hp
    exact ⟨by linarith, by linarith, by ring⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    field_simp [hp.ne']

private theorem unitBall_standing :
    IsOpen (Metric.ball (0 : Rn N) 1) ∧
    Bornology.IsBounded (Metric.ball (0 : Rn N) 1) ∧
    (Metric.ball (0 : Rn N) 1).Nonempty ∧
    IsConnected (Metric.ball (0 : Rn N) 1) := by
  have hne : (Metric.ball (0 : Rn N) 1).Nonempty := ⟨0, by simp⟩
  exact ⟨Metric.isOpen_ball, Metric.isBounded_ball, hne,
    (convex_ball (0 : Rn N) 1).isConnected hne⟩

private theorem one_lt_lambda1Inf_unitBall [NeZero N] {s t θ : ℝ}
    (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Metric.ball (0 : Rn N) 1) (hx₀_ne : x₀ ≠ 0) :
    1 < Lambda1Inf (Metric.ball (0 : Rn N) 1) s t θ x₀ := by
  have ⟨hΩo, hΩb, hΩne, _⟩ := unitBall_standing (N := N)
  rw [lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀, inradius_unitBall]
  have hxn : ‖x₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₀
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  rw [distBoundary_unitBall hxn, Real.one_rpow, one_mul]
  have h1x_pos : 0 < 1 - ‖x₀‖ := by linarith
  have h1x_lt : 1 - ‖x₀‖ < 1 := by linarith
  have hexp : 0 < (1 - θ) * t := mul_pos (sub_pos.mpr hθ1) (hs0.trans_le hst)
  have hpow_lt : (1 - ‖x₀‖) ^ ((1 - θ) * t) < 1 :=
    Real.rpow_lt_one h1x_pos.le h1x_lt hexp
  exact one_lt_one_div (Real.rpow_pos_of_pos h1x_pos _) hpow_lt

private theorem one_lt_lambda1Inf_2_unitBall [NeZero N] {s t θ : ℝ}
    (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₁ x₂ : Rn N} (hx₁ : x₁ ∈ Metric.ball (0 : Rn N) 1) (hx₂ : x₂ ∈ Metric.ball (0 : Rn N) 1)
    (hne : x₁ ≠ x₂) :
    1 < Lambda1Inf_2 (Metric.ball (0 : Rn N) 1) s t θ x₁ x₂ := by
  have ⟨hΩo, hΩb, _, _⟩ := unitBall_standing (N := N)
  rw [lambda1Inf_2_eq hΩo hΩb hs0 hst ht1 hθ0 hθ1 hx₁ hx₂]
  have hx₁n : ‖x₁‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₁
  have hx₂n : ‖x₂‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx₂
  rw [distBoundary_unitBall hx₁n, distBoundary_unitBall hx₂n]
  have hd₁ : 0 < 1 - ‖x₁‖ := by linarith
  have hd₂ : 0 < 1 - ‖x₂‖ := by linarith
  have hle₁ : (1 - ‖x₁‖) ^ (s * θ) ≤ 1 :=
    Real.rpow_le_one hd₁.le (by linarith [norm_nonneg x₁]) (mul_pos hs0 hθ0).le
  have hle₂ : (1 - ‖x₂‖) ^ ((1 - θ) * t) ≤ 1 :=
    Real.rpow_le_one hd₂.le (by linarith [norm_nonneg x₂])
      (mul_pos (sub_pos.mpr hθ1) (hs0.trans_le hst)).le
  have hprod_lt : (1 - ‖x₁‖) ^ (s * θ) * (1 - ‖x₂‖) ^ ((1 - θ) * t) < 1 := by
    by_cases h1 : x₁ = 0
    · have h2 : x₂ ≠ 0 := fun h ↦ hne (h1.trans h.symm)
      have hlt₂ : (1 - ‖x₂‖) ^ ((1 - θ) * t) < 1 :=
        Real.rpow_lt_one hd₂.le (by linarith [norm_pos_iff.mpr h2])
          (mul_pos (sub_pos.mpr hθ1) (hs0.trans_le hst))
      calc (1 - ‖x₁‖) ^ (s * θ) * (1 - ‖x₂‖) ^ ((1 - θ) * t)
          ≤ 1 * (1 - ‖x₂‖) ^ ((1 - θ) * t) :=
            mul_le_mul_of_nonneg_right hle₁ (Real.rpow_nonneg hd₂.le _)
        _ < 1 := by linarith
    · have hlt₁ : (1 - ‖x₁‖) ^ (s * θ) < 1 :=
        Real.rpow_lt_one hd₁.le (by linarith [norm_pos_iff.mpr h1]) (mul_pos hs0 hθ0)
      calc (1 - ‖x₁‖) ^ (s * θ) * (1 - ‖x₂‖) ^ ((1 - θ) * t)
          ≤ (1 - ‖x₁‖) ^ (s * θ) * 1 :=
            mul_le_mul_of_nonneg_left hle₂ (Real.rpow_nonneg hd₁.le _)
        _ < 1 := by linarith
  exact one_lt_one_div
    (mul_pos (Real.rpow_pos_of_pos hd₁ _) (Real.rpow_pos_of_pos hd₂ _)) hprod_lt

private theorem bddBelow_holderQuot_of_lip_bdd [NeZero N] {σ L M : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {φ : Rn N → ℝ} (hφL : ∀ x y, |φ x - φ y| ≤ L * ‖x - y‖) (hφM : ∀ x, |φ x| ≤ M)
    (z₀ : Rn N) :
    BddBelow ((fun y ↦ (φ y - φ z₀) / ‖z₀ - y‖ ^ σ) '' {y : Rn N | y ≠ z₀}) := by
  have hL : 0 ≤ L := by
    have h := hφL (basisVec N) 0
    rw [sub_zero, norm_basisVec, mul_one] at h
    exact (abs_nonneg _).trans h
  have hM : 0 ≤ M := (abs_nonneg (φ 0)).trans (hφM 0)
  refine ⟨-max L (2 * M), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hpos : 0 < ‖z₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
  rcases le_or_gt ‖z₀ - y‖ 1 with hle | hgt
  · have hlip : -(L * ‖z₀ - y‖) ≤ φ y - φ z₀ := by
      have h := (abs_le.mp (hφL y z₀)).1
      rwa [norm_sub_rev] at h
    have h1 : -(L * ‖z₀ - y‖ ^ (1 - σ)) ≤ (φ y - φ z₀) / ‖z₀ - y‖ ^ σ := by
      rw [show -(L * ‖z₀ - y‖ ^ (1 - σ)) = -(L * ‖z₀ - y‖) / ‖z₀ - y‖ ^ σ by
        rw [Real.rpow_sub hpos, Real.rpow_one]; ring]
      exact div_le_div_of_nonneg_right hlip (Real.rpow_nonneg hpos.le _)
    have h2 : ‖z₀ - y‖ ^ (1 - σ) ≤ 1 := Real.rpow_le_one hpos.le hle (by linarith)
    have h3 : -L ≤ -(L * ‖z₀ - y‖ ^ (1 - σ)) := by nlinarith
    linarith [le_max_left L (2 * M)]
  · have hdiff : -(2 * M) ≤ φ y - φ z₀ := by
      have h : |φ y - φ z₀| ≤ 2 * M := (abs_sub (φ y) (φ z₀)).trans (by linarith [hφM y, hφM z₀])
      exact (abs_le.mp h).1
    have h1 : -(2 * M) / ‖z₀ - y‖ ^ σ ≤ (φ y - φ z₀) / ‖z₀ - y‖ ^ σ :=
      div_le_div_of_nonneg_right hdiff (Real.rpow_nonneg hpos.le _)
    have h2 : -(2 * M) ≤ -(2 * M) / ‖z₀ - y‖ ^ σ := by
      rw [neg_div, neg_le_neg_iff]
      exact div_le_self (by linarith) (Real.one_le_rpow hgt.le hσ0.le)
    linarith [le_max_right L (2 * M)]

private noncomputable def halfVec : Rn 1 := (1 / 2 : ℝ) • basisVec 1

private theorem norm_halfVec : ‖halfVec‖ = 1 / 2 := by
  simp [halfVec, norm_smul, norm_basisVec]

private theorem halfVec_mem_unitBall : halfVec ∈ Metric.ball (0 : Rn 1) 1 := by
  simp [Metric.mem_ball, dist_zero_right, norm_halfVec]; norm_num

private theorem halfVec_ne_zero : halfVec ≠ 0 := fun h ↦ by
  have : ‖halfVec‖ = 0 := by rw [h, norm_zero]
  linarith [norm_halfVec]

/-! ### 1. Standing Hypotheses Non-Vacuity Witness -/

/-- Non-vacuity witness for all standing hypotheses of `arXiv:2304.00315` with $N = 1$,
$\Omega = B_1(0)$, $s = t = 1/2$, $\theta = 1/2$, $\alpha(p) = \beta(p) = p/2$, $p = 4$,
$x_0 = x_1 = 0$, and $x_2 = (1/2) e_0$. -/
theorem standing_hypotheses_nonvacuous :
    ∃ (Ω : Set (Rn 1)) (s t θ p : ℝ) (α β : ℝ → ℝ) (x₀ x₁ x₂ : Rn 1),
      NeZero (1 : ℕ) ∧ IsOpen Ω ∧ Bornology.IsBounded Ω ∧ Ω.Nonempty ∧ IsConnected Ω ∧
      0 < s ∧ s ≤ t ∧ t < 1 ∧
      x₀ ∈ Ω ∧ x₁ ∈ Ω ∧ x₂ ∈ Ω ∧ x₁ ≠ x₂ ∧
      ((1 : ℕ) : ℝ) / s < p ∧ ((1 : ℕ) : ℝ) / t < p ∧ 1 / (1 - t) < p ∧
      IsExponentPair 1 s α β θ ∧ α p = 2 ∧ β p = 2 ∧ 0 < θ ∧ θ < 1 := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  refine ⟨Metric.ball (0 : Rn 1) 1, 1 / 2, 1 / 2, 1 / 2, 4,
    (fun p ↦ p / 2), (fun p ↦ p / 2), 0, 0, halfVec,
    inferInstance, hΩo, hΩb, hΩne, hΩc,
    by norm_num, le_rfl, by norm_num,
    by simp, by simp, halfVec_mem_unitBall, halfVec_ne_zero.symm,
    by norm_num, by norm_num, by norm_num, isExponentPair_half, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

/-! ### 2. Disproof of Literal Lemma `prop1` (`main.tex:462-466`) -/

/-- Counterexample to the literal formula in Lemma `prop1` (`main.tex:462-466`): on the smooth
bounded connected unit ball $\Omega = B_1(0) \subset \mathbb{R}^1$ with $s = t = \theta = 1/2$,
$\alpha(p) = \beta(p) = p/2$, and $x_0 = (1/2) e_0 \in B_1(0) \setminus \{0\}$, we have
$\Lambda_{1,\infty} = 2^{1/4} > 1 = R^{-(s\theta + (1-\theta)t)}$. -/
theorem prop1_literal_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ (x₀ : Rn N), x₀ ∈ Ω →
      Lambda1Inf Ω s t θ x₀ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t)) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have heq := hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
    (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half halfVec halfVec_mem_unitBall
  have hgt := one_lt_lambda1Inf_unitBall (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    halfVec_mem_unitBall halfVec_ne_zero
  rw [inradius_unitBall, Real.one_rpow, div_one] at heq
  linarith

/-! ### 3. Disproof of Literal Theorem 3 `(ii)` and `(iii)` (`main.tex:323-324`) -/

/-- Counterexample to the literal $R^{-(s\theta + (1-\theta)t)}$ formulas in Theorem 3 `(ii)`
and `(iii)` (`main.tex:323-324`): on $B_1(0)$ with any $x_0 \in B_1(0) \setminus \{0\}$, neither
$\Lambda_{1,\infty} = R^{-(s\theta + (1-\theta)t)}$ nor the existence of a normalized pair
$(u_\infty, v_\infty) \in C_0^{0,s}(\overline{\Omega}) \times C_0^{0,t}(\overline{\Omega})$ with
$\max\{|u_\infty|_s, |v_\infty|_t\} = R^{-(s\theta + (1-\theta)t)}$ can hold. -/
theorem thm3_literal_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ (x₀ : Rn N), x₀ ∈ Ω →
      Lambda1Inf Ω s t θ x₀ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) ∨
      ∃ uInf vInf : Rn N → ℝ,
        MemXstInf Ω s t uInf vInf ∧
        (∀ x, 0 ≤ uInf x) ∧ (∀ x, 0 ≤ vInf x) ∧
        supNorm uInf ^ θ * |vInf x₀| ^ (1 - θ) = 1 ∧
        max (holderSeminorm s uInf) (holderSeminorm t vInf) =
          1 / inradius Ω ^ (s * θ + (1 - θ) * t)) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have hgt := one_lt_lambda1Inf_unitBall (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    halfVec_mem_unitBall halfVec_ne_zero
  rcases hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
    (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half halfVec halfVec_mem_unitBall with
    h2 | h3
  · rw [inradius_unitBall, Real.one_rpow, div_one] at h2
    linarith
  · obtain ⟨uInf, vInf, hmem, -, -, hnorm, hmax⟩ := h3
    have hsu : supNorm uInf ≠ 0 := fun h0 ↦ by
      rw [h0, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul] at hnorm
      norm_num at hnorm
    have hvx : vInf halfVec ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0), mul_zero] at hnorm
      norm_num at hnorm
    have hadm : MemXstInfStar (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) halfVec uInf vInf :=
      (memXstInfStar_iff _ _ _ _ _ _).mpr ⟨hmem, hsu, hvx⟩
    have hbdd : BddBelow {r : ℝ | ∃ u v,
        MemXstInfStar (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) halfVec u v ∧
          r = GInf (1 / 2) (1 / 2) (1 / 2) halfVec u v} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, v, _, rfl⟩
      rw [GInf_apply]
      exact div_nonneg (le_max_of_le_left (holderSeminorm_nonneg _ _))
        (mul_nonneg (Real.rpow_nonneg (supNorm_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hle : Lambda1Inf (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) (1 / 2) halfVec ≤
        GInf (1 / 2) (1 / 2) (1 / 2) halfVec uInf vInf := by
      rw [Lambda1Inf_def]
      exact csInf_le hbdd ⟨uInf, vInf, hadm, rfl⟩
    rw [GInf_apply, hnorm, div_one, hmax, inradius_unitBall, Real.one_rpow, div_one] at hle
    linarith

/-! ### 4. Disproof of Literal Theorem `thm32` `(ii)`, `(iii)`, and `(iv)` (`main.tex:777-785`) -/

/-- Counterexample to the literal $R$-denominator formulas in Theorem `thm32` `(ii)`, `(iii)`,
and `(iv)` (`main.tex:777-785`): on $\Omega = B_1(0)$, for any distinct $x_1 \neq x_2$ in
$B_1(0)$, at least one point is non-zero, so $\Lambda_{1,\infty}^{(2)} > 1 =
R^{-(s\theta + (1-\theta)t)}$ and the pointwise upper bound $u_\infty(x) \le
\mathrm{dist}(x, \Omega^c)^s / R^s$, $v_\infty(x) \le \mathrm{dist}(x, \Omega^c)^s / R^s$
contradicts $|u_\infty(x_1)|^\theta |v_\infty(x_2)|^{1-\theta} = 1$. -/
theorem thm32_literal_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ (x₁ x₂ : Rn N), x₁ ∈ Ω → x₂ ∈ Ω → x₁ ≠ x₂ →
      Lambda1Inf_2 Ω s t θ x₁ x₂ = 1 / inradius Ω ^ (s * θ + (1 - θ) * t) ∨
      (∃ uInf vInf : Rn N → ℝ,
        MemXstInf Ω s t uInf vInf ∧
        (∀ x, 0 ≤ uInf x) ∧ (∀ x, 0 ≤ vInf x) ∧
        |uInf x₁| ^ θ * |vInf x₂| ^ (1 - θ) = 1 ∧
        max (holderSeminorm s uInf) (holderSeminorm t vInf) =
          1 / inradius Ω ^ (s * θ + (1 - θ) * t)) ∨
      (s = t ∧ ∃ uInf vInf : Rn N → ℝ,
        (∀ x, 0 ≤ uInf x) ∧ (∀ x, 0 ≤ vInf x) ∧
        |uInf x₁| ^ θ * |vInf x₂| ^ (1 - θ) = 1 ∧
        ∀ x ∈ Ω,
          uInf x ≤ distBoundary Ω x ^ s / inradius Ω ^ s ∧
          vInf x ≤ distBoundary Ω x ^ s / inradius Ω ^ s)) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have hx₁ : (0 : Rn 1) ∈ Metric.ball (0 : Rn 1) 1 := by simp
  have hgt := one_lt_lambda1Inf_2_unitBall (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hx₁ halfVec_mem_unitBall halfVec_ne_zero.symm
  rcases hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
    (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half
    0 halfVec hx₁ halfVec_mem_unitBall halfVec_ne_zero.symm with
    h2 | h3 | h4
  · rw [inradius_unitBall, Real.one_rpow, div_one] at h2
    linarith
  · obtain ⟨uInf, vInf, hmem, -, -, hnorm, hmax⟩ := h3
    have hux : uInf 0 ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul] at hnorm
      norm_num at hnorm
    have hvx : vInf halfVec ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, Real.zero_rpow (by norm_num : (1 : ℝ) - 1 / 2 ≠ 0), mul_zero] at hnorm
      norm_num at hnorm
    have hadm : MemXstInfStar2 (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) 0 halfVec uInf vInf :=
      (memXstInfStar2_iff _ _ _ _ _ _ _).mpr ⟨hmem, hux, hvx⟩
    have hbdd : BddBelow {r : ℝ | ∃ u v,
        MemXstInfStar2 (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) 0 halfVec u v ∧
          r = GInf2 (1 / 2) (1 / 2) (1 / 2) 0 halfVec u v} := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u, v, _, rfl⟩
      rw [GInf2_apply]
      exact div_nonneg (le_max_of_le_left (holderSeminorm_nonneg _ _))
        (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))
    have hle : Lambda1Inf_2 (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) (1 / 2) 0 halfVec ≤
        GInf2 (1 / 2) (1 / 2) (1 / 2) 0 halfVec uInf vInf := by
      rw [Lambda1Inf_2_def]
      exact csInf_le hbdd ⟨uInf, vInf, hadm, rfl⟩
    rw [GInf2_apply, hnorm, div_one, hmax, inradius_unitBall, Real.one_rpow, div_one] at hle
    linarith
  · obtain ⟨-, uInf, vInf, hu0, hv0, hnorm, hbd⟩ := h4
    have hu1 : |uInf 0| ≤ 1 := by
      rw [abs_of_nonneg (hu0 0)]
      have h := (hbd 0 hx₁).1
      rw [inradius_unitBall, Real.one_rpow, div_one, distBoundary_unitBall (by simp)] at h
      simpa using h
    have hv2 : |vInf halfVec| ≤ (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [abs_of_nonneg (hv0 halfVec)]
      have h := (hbd halfVec halfVec_mem_unitBall).2
      rw [inradius_unitBall, Real.one_rpow, div_one,
        distBoundary_unitBall (by rw [norm_halfVec]; norm_num), norm_halfVec] at h
      linarith
    have hp1 : |uInf 0| ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hu1 (by norm_num)
    have hp2 : |vInf halfVec| ^ ((1 : ℝ) - 1 / 2) < 1 := by
      have hlt : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) < 1 :=
        Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
      exact (Real.rpow_le_rpow (abs_nonneg _) hv2 (by norm_num)).trans_lt
        (Real.rpow_lt_one (by positivity) hlt (by norm_num))
    have hprod : |uInf 0| ^ (1 / 2 : ℝ) * |vInf halfVec| ^ ((1 : ℝ) - 1 / 2) < 1 :=
      calc |uInf 0| ^ (1 / 2 : ℝ) * |vInf halfVec| ^ ((1 : ℝ) - 1 / 2)
          ≤ 1 * |vInf halfVec| ^ ((1 : ℝ) - 1 / 2) :=
            mul_le_mul_of_nonneg_right hp1 (Real.rpow_nonneg (abs_nonneg _) _)
        _ < 1 := by linarith
    linarith

/-! ### 5. Disproof of Literal Viscosity Solution Definition (`main.tex:356-372`) -/

/-- Counterexample to the literal viscosity supersolution convention in Definition 2
(`main.tex:356-372`) using $\varphi(x) - \varphi(y)$ (`fracPLapPointwise` and `LInfLiteral`):
for any nonempty $\Omega \subset \mathbb{R}^N$, $0 < \sigma < 1$, and $p > 1/(1 - \sigma)$, the
zero function $u \equiv 0$ (which solves $(-\Delta_p)^\sigma u = 0$ identically) fails the literal
supersolution inequality when touched from below at $x_0 \in \Omega$ by
$\varphi(x) = -\chi(x) \|x - x_0\|^2 \in C_0^1(\mathbb{R}^N)$. -/
theorem visc_literal_def_false [NeZero N] {Ω : Set (Rn N)} (hΩne : Ω.Nonempty)
    {σ p : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (hp : 1 / (1 - σ) < p)
    (hclaim :
      IsViscSupersol Ω Ω (fracPLapPointwise σ p) (fun _ ↦ 0) (fun _ ↦ 0) ∨
      IsViscSupersol Ω Ω (LInfLiteral σ) (fun _ ↦ 0) (fun _ ↦ 0)) : False := by
  obtain ⟨x₀, hx₀⟩ := hΩne
  let χ : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
  let φ : Rn N → ℝ := fun x ↦ -χ x * ‖x - x₀‖ ^ 2
  have hφC01 : IsC01 φ := (isC01_iff φ).mpr
    ⟨((χ.contDiff (n := 1)).neg).mul ((contDiff_id.sub contDiff_const).norm_sq ℝ),
      χ.hasCompactSupport.neg.mul_right⟩
  have hφ0 : φ x₀ = 0 := by simp [φ]
  have hφle : ∀ x, φ x ≤ 0 := fun x ↦ by dsimp [φ]; nlinarith [χ.nonneg' x, sq_nonneg ‖x - x₀‖]
  have hp1 : 1 < p := ((one_lt_div (sub_pos.mpr hσ1)).mpr (by linarith)).trans hp
  rcases hclaim with hfin | hinf
  · rw [isViscSupersol_def] at hfin
    have hle0 : fracPLapPointwise σ p φ x₀ ≤ 0 := hfin.2 x₀ hx₀ φ hφC01 hφ0 hφle
    obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφC01
    let g : Rn N → ℝ := fun y ↦ signedPow p (φ x₀ - φ y) / ‖x₀ - y‖ ^ ((N : ℝ) + σ * p)
    have hg_int : Integrable g volume :=
      integrable_fracPLapKernel hσ0 hσ1 hp ((isC01_iff φ).mp hφC01).1.continuous hφL hφM x₀
    have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg
      ((signedPow_nonneg_iff _).mpr (by rw [hφ0, zero_sub]; linarith [hφle y]))
      (Real.rpow_nonneg (norm_nonneg _) _)
    let y₁ : Rn N := x₀ + (3 / 4 : ℝ) • basisVec N
    let B : Set (Rn N) := Metric.ball y₁ (1 / 8)
    have hg_lb : ∀ y ∈ B, (25 / 64 : ℝ) ^ (p - 1) ≤ g y := by
      intro y hy
      have hy1 : ‖y - y₁‖ < 1 / 8 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hy
      have hy1x : ‖y₁ - x₀‖ = 3 / 4 := by simp [y₁, norm_smul, norm_basisVec]
      have hnorm_hi : ‖y - x₀‖ ≤ 1 := by
        have htri : ‖y - x₀‖ ≤ ‖y - y₁‖ + ‖y₁ - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y - y₁) (y₁ - x₀)
        linarith
      have hnorm_lo : 5 / 8 ≤ ‖y - x₀‖ := by
        have htri : ‖y₁ - x₀‖ ≤ ‖y₁ - y‖ + ‖y - x₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (y₁ - y) (y - x₀)
        rw [norm_sub_rev y₁ y] at htri; linarith
      have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (by
        simpa [Metric.mem_closedBall, dist_eq_norm, χ] using hnorm_hi)
      have hdiff_ge : (25 / 64 : ℝ) ≤ φ x₀ - φ y := by
        rw [hφ0]; simp only [φ, hχ1, neg_mul, one_mul, zero_sub, neg_neg]; nlinarith
      have hden_pos : 0 < ‖x₀ - y‖ ^ ((N : ℝ) + σ * p) :=
        Real.rpow_pos_of_pos (by rw [norm_sub_rev]; linarith) _
      have hden_le : ‖x₀ - y‖ ^ ((N : ℝ) + σ * p) ≤ 1 := by
        rw [norm_sub_rev]; exact Real.rpow_le_one (by linarith) hnorm_hi (by positivity)
      dsimp [g]; rw [signedPow_of_pos (by linarith : 0 < φ x₀ - φ y)]
      calc (25 / 64 : ℝ) ^ (p - 1)
          ≤ (φ x₀ - φ y) ^ (p - 1) := Real.rpow_le_rpow (by norm_num) hdiff_ge (by linarith)
        _ = (φ x₀ - φ y) ^ (p - 1) / 1 := (div_one _).symm
        _ ≤ (φ x₀ - φ y) ^ (p - 1) / ‖x₀ - y‖ ^ ((N : ℝ) + σ * p) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) hden_pos hden_le
    have hset := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      hg_int.integrableOn measurableSet_ball hg_lb
    have htot := setIntegral_le_integral (s := B) hg_int (Filter.Eventually.of_forall hg_nn)
    rw [setIntegral_const, smul_eq_mul] at hset
    have hvol : 0 < volume.real B :=
      ENNReal.toReal_pos (measure_ball_pos volume y₁ (by norm_num)).ne' measure_ball_lt_top.ne
    have hpos_int : 0 < ∫ y : Rn N, g y :=
      lt_of_lt_of_le (mul_pos hvol (Real.rpow_pos_of_pos (by norm_num) _)) (hset.trans htot)
    rw [fracPLapPointwise_def] at hle0; linarith
  · rw [isViscSupersol_def] at hinf
    have hle0 : LInfLiteral σ φ x₀ ≤ 0 := hinf.2 x₀ hx₀ φ hφC01 hφ0 hφle
    rw [LInfLiteral_def] at hle0
    have hminus_nn : 0 ≤ LInfMinusLiteral σ φ x₀ := by
      rw [LInfMinusLiteral_def]
      refine Real.sInf_nonneg ?_
      rintro _ ⟨y, _, rfl⟩
      exact div_nonneg (by rw [hφ0, zero_sub]; linarith [hφle y])
        (Real.rpow_nonneg (norm_nonneg _) _)
    have hbdd_up : BddAbove ((fun y ↦ (φ x₀ - φ y) / ‖x₀ - y‖ ^ σ) '' {y : Rn N | y ≠ x₀}) := by
      refine ⟨(2 : ℝ) ^ (2 - σ), ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have hpos : 0 < ‖x₀ - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy))
      by_cases hlt2 : ‖y - x₀‖ < 2
      · rw [hφ0]; dsimp [φ]
        rw [zero_sub, neg_mul, neg_neg, norm_sub_rev x₀ y]
        have hpow : ‖y - x₀‖ ^ 2 / ‖y - x₀‖ ^ σ = ‖y - x₀‖ ^ (2 - σ) := by
          rw [← Real.rpow_natCast ‖y - x₀‖ 2, ← Real.rpow_sub (by rw [norm_sub_rev]; exact hpos)]
          norm_num
        rw [mul_div_assoc, hpow]
        calc χ y * ‖y - x₀‖ ^ (2 - σ)
            ≤ 1 * ‖y - x₀‖ ^ (2 - σ) :=
              mul_le_mul_of_nonneg_right χ.le_one (Real.rpow_nonneg (norm_nonneg _) _)
          _ = ‖y - x₀‖ ^ (2 - σ) := one_mul _
          _ ≤ (2 : ℝ) ^ (2 - σ) :=
              Real.rpow_le_rpow (norm_nonneg _) hlt2.le (by linarith)
      · push Not at hlt2
        have hχ0 : χ y = 0 := χ.zero_of_le_dist (by simpa [dist_eq_norm, χ] using hlt2)
        rw [hφ0]; simp only [φ, hχ0, neg_zero, zero_mul, sub_zero, zero_div]
        exact Real.rpow_nonneg zero_le_two _
    let y₁ : Rn N := x₀ + (1 / 2 : ℝ) • basisVec N
    have hy₁_norm : ‖y₁ - x₀‖ = 1 / 2 := by simp [y₁, norm_smul, norm_basisVec]
    have hy₁_ne : y₁ ≠ x₀ := fun h ↦ by
      rw [h, sub_self, norm_zero] at hy₁_norm; norm_num at hy₁_norm
    have hχ₁ : χ y₁ = 1 := χ.one_of_mem_closedBall (by
      simpa [Metric.mem_closedBall, dist_eq_norm, χ, hy₁_norm] using (by norm_num : (1 / 2 : ℝ) ≤
        1))
    have hplus_pos : 0 < LInfPlusLiteral σ φ x₀ := by
      have hq : 0 < (φ x₀ - φ y₁) / ‖x₀ - y₁‖ ^ σ := by
        rw [hφ0, norm_sub_rev, hy₁_norm]
        simp only [φ, hχ₁, neg_mul, one_mul, zero_sub, neg_neg]
        positivity
      rw [LInfPlusLiteral_def]
      exact lt_of_lt_of_le hq (le_csSup hbdd_up ⟨y₁, hy₁_ne, rfl⟩)
    linarith

/-! ### 6. Disproof of Literal Proposition `visc` Omissions (`main.tex:597-613`) -/

/-- Counterexample to both literal omissions in Proposition `visc` (`main.tex:597-613`):
(1) when $N/\sigma < p \le 1/(1 - \sigma)$ (witnessed by $N = 1$, $\sigma = 3/4$, $p = 2 > 4/3$),
the pointwise fractional $p$-Laplacian kernel is not integrable for $\varphi(y) = \chi(y) y_0 \in
C_0^1(\mathbb{R}^1)$ at $x = 0 \in B_1(0)$; and (2) the omitted $|v_p(x_0)|^{\beta(p)}$ exponent
in `main.tex:601` disagrees with the true $(P_p^1)$ right-hand side whenever $|v(x_0)| \neq 1$. -/
theorem prop_visc_literal_false
    (hclaim :
      (∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
        IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
        ∀ (σ p : ℝ), 0 < σ → σ < 1 → (N : ℝ) / σ < p →
        ∀ (φ : Rn N → ℝ), IsC01 φ → ∀ x ∈ Ω,
        Integrable (fun y : Rn N ↦
          signedPow p (φ x - φ y) / ‖x - y‖ ^ ((N : ℝ) + σ * p)) volume) ∨
      (∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
        IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
        ∀ (s t θ p lam : ℝ) (α β : ℝ → ℝ) (x₀ : Rn N) (u v : Rn N → ℝ),
        0 < s → s ≤ t → t < 1 → (N : ℝ) / s < p → IsExponentPair N s α β θ →
        0 < lam → x₀ ∈ Ω → MemC0 Ω u → MemC0 Ω v →
        (∀ x ∈ Ω, 0 < u x) → 0 < v x₀ →
        ∀ x ∈ Ω,
        lam * α p * signedPow (α p) (u x) * |v x₀| ^ (β p) =
          lam * α p * |u x| ^ (α p - 1) * v x₀)) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  rcases hclaim with hint_all | hrhs_all
  · let χ : ContDiffBump (0 : Rn 1) := ⟨1, 2, one_pos, one_lt_two⟩
    let proj0 : Rn 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    let φ : Rn 1 → ℝ := fun y ↦ χ y * proj0 y
    have hφC01 : IsC01 φ := (isC01_iff φ).mpr
      ⟨(χ.contDiff (n := 1)).mul proj0.contDiff, χ.hasCompactSupport.mul_right⟩
    have hint := hint_all 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
      (3 / 4) 2 (by norm_num) (by norm_num) (by norm_num) φ hφC01 0 (by simp)
    have hint_ball : IntegrableOn (fun y : Rn 1 ↦ ‖y‖ ^ (-(3 / 2 : ℝ)))
        (Metric.ball (0 : Rn 1) 1) volume := by
      refine hint.norm.integrableOn.congr_fun (fun y hy ↦ ?_) measurableSet_ball
      have hχ1 : χ y = 1 := χ.one_of_mem_closedBall (ball_subset_closedBall hy)
      have hφ0 : φ 0 = 0 := by simp [φ, proj0]
      have hproj : proj0 y = y 0 := rfl
      have hy_abs : |y 0| = ‖y‖ := by rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]
      have hnorm0 : ‖(0 : Rn 1) - y‖ = ‖y‖ := by rw [zero_sub, norm_neg]
      dsimp only
      rw [hφ0, zero_sub, hnorm0]
      simp only [φ, hχ1, one_mul, hproj, Real.norm_eq_abs, abs_div,
        abs_signedPow _ (by norm_num : (1 : ℝ) < 2), abs_neg, hy_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
      by_cases hy0 : y = 0
      · subst hy0; norm_num
      · rw [← Real.rpow_sub (norm_pos_iff.mpr hy0)]; congr 1; norm_num
    have hiff := (TauCeti.integrableOn_norm_rpow_ball_iff (E := Rn 1) (mu := volume)
      (s := -(3 / 2 : ℝ)) (R := 1) one_pos).mp hint_ball
    have hfin : (Module.finrank ℝ (Rn 1) : ℝ) = 1 := by
      exact_mod_cast finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
    rw [hfin] at hiff; linarith
  · let u : Rn 1 → ℝ := coneFun (0 : Rn 1) 1 (1 / 2)
    let v : Rn 1 → ℝ := fun x ↦ 2 * u x
    have huC0 : MemC0 (Metric.ball (0 : Rn 1) 1) u :=
      ((memC0Holder_iff _ _ _).mp
        (memC0Holder_coneFun (by norm_num) (by norm_num) Subset.rfl)).1
    have hvC0 : MemC0 (Metric.ball (0 : Rn 1) 1) v := by
      rw [memC0_iff] at huC0 ⊢
      exact ⟨continuous_const.mul huC0.1, fun x hx ↦ by simp [v, huC0.2 x hx]⟩
    have hu_pos : ∀ x ∈ Metric.ball (0 : Rn 1) 1, 0 < u x := fun x hx ↦ by
      have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
      dsimp [u]; rw [coneFun_apply, sub_zero, max_eq_left (by linarith)]
      exact Real.rpow_pos_of_pos (by linarith) _
    have hu0 : u 0 = 1 := by dsimp [u]; rw [coneFun_center one_pos, Real.one_rpow]
    have hv0 : v 0 = 2 := by simp [v, hu0]
    have heq := hrhs_all 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
      (1 / 2) (1 / 2) (1 / 2) 4 1 (fun p ↦ p / 2) (fun p ↦ p / 2) 0 u v
      (by norm_num) le_rfl (by norm_num) (by norm_num) isExponentPair_half
      one_pos (by simp) huC0 hvC0 hu_pos (by linarith) 0 (by simp)
    rw [hu0, hv0, signedPow_of_pos one_pos] at heq
    norm_num at heq

/-- Any positive weak solution $(u, v)$ of $(P_p^1)$ with $v(x_0) \neq 1$ cannot satisfy the
weak equation corresponding to the literal RHS $\lambda \alpha(p) |u|^{\alpha(p)-1} v(x_0)$
printed in Proposition `visc` (`main.tex:601`). -/
theorem prop_visc_literal_rhs_weak_false {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t p lam : ℝ} {α β : ℝ → ℝ} {x₀ : Rn N} {u v : Rn N → ℝ}
    (hp0 : 0 < p) (hlam : 0 < lam) (hα : 1 < α p) (hβ : 1 < β p)
    (hsol : IsWeakSolP1 Ω s t p α β x₀ lam u v)
    (hu_pos : ∀ x ∈ Ω, 0 < u x) (hv_pos : 0 < v x₀) (hv_ne : v x₀ ≠ 1)
    (hlit : ∀ φ, MemW0sp Ω s p φ →
      fracPLapPairing s p u φ = ∫ x in Ω, (lam * α p * |u x| ^ (α p - 1) * v x₀) * φ x) :
    False := by
  rw [isWeakSolP1_def] at hsol
  obtain ⟨hX, hweak⟩ := hsol
  have huW : MemW0sp Ω s p u := ((memXstp_iff _ _ _ _ _ _).mp hX).1
  have hzeroW : MemW0sp Ω t p (fun _ ↦ 0) := by
    rw [memW0sp_iff, memC0_iff]
    refine ⟨⟨continuous_const, fun _ _ ↦ rfl⟩, ?_⟩
    rw [gagliardo_apply, MeasureTheory.gagliardoSeminorm_apply, eLpNorm']
    have h0 : ∀ z : Rn N × Rn N,
        ‖MeasureTheory.gagliardoDiffQuotient N t p (fun _ : Rn N ↦ (0 : ℝ)) z‖ₑ ^ p = 0 := by
      intro z; simp [MeasureTheory.gagliardoDiffQuotient_apply, ENNReal.zero_rpow_of_pos hp0]
    simp_rw [h0]
    rw [lintegral_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp0)]
    exact ENNReal.zero_ne_top
  have hp0' : fracPLapPairing t p v (fun _ ↦ 0) = 0 := by rw [fracPLapPairing_def]; simp
  have h1 := hweak u (fun _ ↦ 0) ((memXstp_iff _ _ _ _ _ _).mpr ⟨huW, hzeroW⟩)
  rw [hp0', add_zero, mul_zero, add_zero] at h1
  have h2 := hlit u huW
  have hint_eq1 : ∫ x in Ω, signedPow (α p) (u x) * u x = ∫ x in Ω, |u x| ^ (α p) := by
    refine setIntegral_congr_fun hΩo.measurableSet fun x hx ↦ ?_
    have hux : 0 < u x := hu_pos x hx
    rw [signedPow_of_pos hux, abs_of_pos hux, ← Real.rpow_add_one hux.ne', sub_add_cancel]
  have hint_eq2 : ∫ x in Ω, (lam * α p * |u x| ^ (α p - 1) * v x₀) * u x =
      lam * α p * (∫ x in Ω, |u x| ^ (α p)) * v x₀ := by
    have hcongr : ∫ x in Ω, (lam * α p * |u x| ^ (α p - 1) * v x₀) * u x =
        ∫ x in Ω, (lam * α p * v x₀) * |u x| ^ (α p) := by
      refine setIntegral_congr_fun hΩo.measurableSet fun x hx ↦ ?_
      have hux : 0 < u x := hu_pos x hx
      rw [abs_of_pos hux, show (lam * α p * u x ^ (α p - 1) * v x₀) * u x =
          (lam * α p * v x₀) * (u x ^ (α p - 1) * u x) by ring,
        ← Real.rpow_add_one hux.ne', sub_add_cancel]
    rw [hcongr, integral_const_mul]; ring
  rw [hint_eq1, abs_of_pos hv_pos] at h1
  rw [hint_eq2] at h2
  have huc : Continuous u := ((memC0_iff _ _).mp ((memW0sp_iff _ _ _ _).mp huW).1).1
  have hint_pos : 0 < ∫ x in Ω, |u x| ^ (α p) := by
    obtain ⟨z, hz⟩ := hΩne
    have hcont : Continuous (fun x ↦ |u x| ^ (α p)) :=
      huc.abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hpos_z : 0 < |u z| ^ (α p) := Real.rpow_pos_of_pos (abs_pos.mpr (hu_pos z hz).ne') _
    obtain ⟨r1, hr1, hballΩ⟩ := Metric.isOpen_iff.mp hΩo z hz
    obtain ⟨r2, hr2, hballPos⟩ := Metric.eventually_nhds_iff.mp
      (hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self hpos_z)))
    set r := min r1 r2
    have hsub : Metric.ball z r ⊆ Ω :=
      (Metric.ball_subset_ball (min_le_left _ _)).trans hballΩ
    have hint_Ω : IntegrableOn (fun x ↦ |u x| ^ (α p)) Ω volume :=
      (hcont.continuousOn.integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure
    have hset := setIntegral_mono_on (integrableOn_const (hs := measure_ball_lt_top.ne))
      (hint_Ω.mono_set hsub) measurableSet_ball fun x hx ↦
        (hballPos (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_right _ _))).le
    have hmono := setIntegral_mono_set hint_Ω
      (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Filter.Eventually.of_forall hsub)
    rw [setIntegral_const, smul_eq_mul] at hset
    have hvol : 0 < volume.real (Metric.ball z r) :=
      ENNReal.toReal_pos (measure_ball_pos volume z (lt_min hr1 hr2)).ne' measure_ball_lt_top.ne
    exact lt_of_lt_of_le (mul_pos hvol (half_pos hpos_z)) (hset.trans hmono)
  have hpow_eq : v x₀ ^ (β p) = v x₀ := mul_left_cancel₀
    (show lam * α p * (∫ x in Ω, |u x| ^ (α p)) ≠ 0 by positivity) (by linarith)
  rcases lt_or_gt_of_ne hv_ne with hlt | hgt
  · have hstrict : v x₀ ^ (β p) < v x₀ ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt hv_pos hlt hβ
    rw [Real.rpow_one] at hstrict; linarith
  · have hstrict : v x₀ ^ (1 : ℝ) < v x₀ ^ (β p) :=
      Real.rpow_lt_rpow_of_exponent_lt hgt hβ
    rw [Real.rpow_one] at hstrict; linarith

/-! ### 7. Disproof of Literal Minus Sign in Theorem 4 (`main.tex:379, 721`) -/

/-- Counterexample to the literal minus sign in Theorem 4 (`main.tex:379, 721`): for any
nonempty bounded open $\Omega \subset \mathbb{R}^N$, $0 < s \le t < 1$, $0 < \theta < 1$,
$x_0 \in \Omega$, and any nonnegative $u_\infty \in C_0(\overline{\Omega})$ satisfying the
Theorem 3 normalization $\|u_\infty\|_\infty^\theta |v_\infty(x_0)|^{1-\theta} = 1$, testing the
viscosity subsolution condition from above at a positive interior maximum $z_0 \in \Omega$ of
$u_\infty$ with $\varphi(x) = \|u_\infty\|_\infty \chi(x)$ yields
$L_{s,\infty} \varphi(z_0) < 0$ and $L_{s,\infty}^- \varphi(z_0) -
\Lambda_{1,\infty} |u_\infty(z_0)|^\theta |v_\infty(x_0)|^{1-\theta} < 0$, contradicting
$\max\{\dots\} \ge 0$. -/
theorem thm4_literal_minus_false [NeZero N] {Ω : Set (Rn N)}
    (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hΩne : Ω.Nonempty)
    {s t θ : ℝ} (hs0 : 0 < s) (hst : s ≤ t) (ht1 : t < 1) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {x₀ : Rn N} (hx₀ : x₀ ∈ Ω)
    {uInf vInf : Rn N → ℝ} (huInf : MemC0 Ω uInf)
    (hu_nonneg : ∀ x, 0 ≤ uInf x)
    (hnorm : supNorm uInf ^ θ * |vInf x₀| ^ (1 - θ) = 1)
    (hsol :
      IsViscSol Ω Ω
        (fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x -
            Lambda1Inf Ω s t θ x₀ * |φ x| ^ θ * |vInf x₀| ^ (1 - θ)))
        (fun _ ↦ 0) uInf ∨
      IsViscSol Ω Ω
        (fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x -
            Lambda1Inf Ω s t θ x₀ * |uInf x| ^ θ * |vInf x₀| ^ (1 - θ)))
        (fun _ ↦ 0) uInf) : False := by
  have hs1 : s < 1 := hst.trans_lt ht1
  have hsup_pos : 0 < supNorm uInf := supNorm_pos_of_ne_zero fun h0 ↦ by
    rw [h0, Real.zero_rpow hθ0.ne', zero_mul] at hnorm; norm_num at hnorm
  obtain ⟨z₀, _, hz₀_eq⟩ := exists_supNorm_attained hΩb hΩne huInf
  have huz₀ : uInf z₀ = supNorm uInf := by rwa [abs_of_nonneg (hu_nonneg z₀)] at hz₀_eq
  have hz₀_mem : z₀ ∈ Ω := by
    by_contra hnot
    linarith [((memC0_iff Ω uInf).mp huInf).2 z₀ hnot]
  obtain ⟨R₀, hR₀⟩ := hΩb.subset_closedBall (0 : Rn N)
  set R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right R₀ 1)
  have hΩ_sub : Ω ⊆ Metric.closedBall (0 : Rn N) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left R₀ 1))
  let χ : ContDiffBump (0 : Rn N) := ⟨R, R + 1, hR_pos, by linarith⟩
  let φ : Rn N → ℝ := fun x ↦ supNorm uInf * χ x
  have hφC01 : IsC01 φ := (isC01_iff φ).mpr
    ⟨contDiff_const.mul (χ.contDiff (n := 1)), χ.hasCompactSupport.mul_left⟩
  have hχ_z₀ : χ z₀ = 1 := χ.one_of_mem_closedBall (hΩ_sub hz₀_mem)
  have hφ_z₀ : φ z₀ = uInf z₀ := by simp [φ, hχ_z₀, huz₀]
  have hφ_ge : ∀ x, uInf x ≤ φ x := fun x ↦ by
    by_cases hx : x ∈ Ω
    · have hχx : χ x = 1 := χ.one_of_mem_closedBall (hΩ_sub hx)
      have habs := abs_le_supNorm_of_memC0 hΩb huInf x
      rw [abs_of_nonneg (hu_nonneg x)] at habs
      simpa [φ, hχx] using habs
    · rw [((memC0_iff Ω uInf).mp huInf).2 x hx]
      exact mul_nonneg hsup_pos.le (χ.nonneg' x)
  have hplus_le : LInfPlus s φ z₀ ≤ 0 := by
    rw [LInfPlus_def]
    refine Real.sSup_nonpos ?_
    rintro _ ⟨y, _, rfl⟩
    refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    dsimp [φ]; rw [hχ_z₀, mul_one]; nlinarith [χ.le_one (x := y)]
  obtain ⟨L, M, hφL, hφM⟩ := isC01_exists_lip_bound hφC01
  have hbdd_lo : BddBelow ((fun y ↦ (φ y - φ z₀) / ‖z₀ - y‖ ^ s) '' {y : Rn N | y ≠ z₀}) :=
    bddBelow_holderQuot_of_lip_bdd hs0 hs1 hφL hφM z₀
  let y₁ : Rn N := (R + 2) • basisVec N
  have hy₁_norm : ‖y₁‖ = R + 2 := by
    rw [norm_smul, norm_basisVec, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hz₀_norm : ‖z₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_sub hz₀_mem
  have hy₁_ne : y₁ ≠ z₀ := fun h ↦ by rw [h] at hy₁_norm; linarith
  have hχ_y₁ : χ y₁ = 0 := χ.zero_of_le_dist (by simp [dist_zero_right, χ, hy₁_norm])
  have hminus_lt : LInfMinus s φ z₀ < 0 := by
    have hq_neg : (φ y₁ - φ z₀) / ‖z₀ - y₁‖ ^ s < 0 := by
      have hden : 0 < ‖z₀ - y₁‖ ^ s :=
        Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy₁_ne.symm)) s
      dsimp [φ]; rw [hχ_y₁, hχ_z₀, mul_zero, mul_one, zero_sub]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hsup_pos) hden
    rw [LInfMinus_def]
    exact lt_of_le_of_lt (csInf_le hbdd_lo ⟨y₁, hy₁_ne, rfl⟩) hq_neg
  have hLInf_lt : LInf s φ z₀ < 0 := by rw [LInf_def]; linarith
  have hLam_nn : 0 ≤ Lambda1Inf Ω s t θ x₀ := by
    rw [lemma_prop1_repaired hΩo hΩb hΩne hs0 hst ht1 hθ0 hθ1 hx₀]
    exact div_nonneg zero_le_one (mul_nonneg (Real.rpow_nonneg (inradius_nonneg Ω) _)
      (Real.rpow_nonneg (distBoundary_nonneg Ω x₀) _))
  have hterm_nn : 0 ≤ Lambda1Inf Ω s t θ x₀ * |uInf z₀| ^ θ * |vInf x₀| ^ (1 - θ) :=
    mul_nonneg (mul_nonneg hLam_nn (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  rcases hsol with hsol1 | hsol2
  · rw [isViscSol_iff, isViscSubsol_def] at hsol1
    have h0le := hsol1.2.2 z₀ hz₀_mem φ hφC01 hφ_z₀ hφ_ge
    rw [hφ_z₀] at h0le
    linarith [max_lt hLInf_lt (show LInfMinus s φ z₀ -
      Lambda1Inf Ω s t θ x₀ * |uInf z₀| ^ θ * |vInf x₀| ^ (1 - θ) < 0 by linarith)]
  · rw [isViscSol_iff, isViscSubsol_def] at hsol2
    have h0le := hsol2.2.2 z₀ hz₀_mem φ hφC01 hφ_z₀ hφ_ge
    linarith [max_lt hLInf_lt (show LInfMinus s φ z₀ -
      Lambda1Inf Ω s t θ x₀ * |uInf z₀| ^ θ * |vInf x₀| ^ (1 - θ) < 0 by linarith)]

/-! ### 8. Direct Limit and Actual-Solution Disproof Corollaries -/

/-- Direct disproof of the literal limit `Tendsto (fun n ↦ Lambda1(...) ^ (1 / p n)) atTop
(𝓝 (1 / inradius Ω ^ (s * θ + (1 - θ) * t)))` in Theorem 3 `(ii)` (`main.tex:323`): by
`lambda1_rpow_tendsto`, the limit equals `Lambda1Inf > 1` on `B_1(0)` at `x₀ = (1/2)e₀`. -/
theorem thm3_limit_literal_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ (x₀ : Rn N), x₀ ∈ Ω → ∀ (p : ℕ → ℝ), Tendsto p atTop atTop →
      Tendsto (fun n ↦ (Lambda1 Ω s t (p n) α β x₀) ^ ((1 : ℝ) / p n))
        atTop (𝓝 (1 / inradius Ω ^ (s * θ + (1 - θ) * t)))) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have ht1 := hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
    (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half halfVec halfVec_mem_unitBall
    (fun n ↦ (n : ℝ) + 4) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 := lambda1_rpow_tendsto hΩo hΩb hΩne (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half halfVec_mem_unitBall
    (p := fun n : ℕ ↦ (n : ℝ) + 4)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq := tendsto_nhds_unique ht2 ht1
  have hgt := one_lt_lambda1Inf_unitBall (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    halfVec_mem_unitBall halfVec_ne_zero
  rw [inradius_unitBall, Real.one_rpow, div_one] at heq
  linarith

/-- Direct disproof of the literal limit `Tendsto (fun n ↦ Lambda1_2(...) ^ (1 / p n)) atTop
(𝓝 (1 / inradius Ω ^ (s * θ + (1 - θ) * t)))` in Theorem `thm32` `(ii)` (`main.tex:781`). -/
theorem thm32_limit_literal_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ (x₁ x₂ : Rn N), x₁ ∈ Ω → x₂ ∈ Ω → x₁ ≠ x₂ →
      ∀ (p : ℕ → ℝ), Tendsto p atTop atTop →
      Tendsto (fun n ↦ (Lambda1_2 Ω s t (p n) α β x₁ x₂) ^ ((1 : ℝ) / p n))
        atTop (𝓝 (1 / inradius Ω ^ (s * θ + (1 - θ) * t)))) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have hx₁ : (0 : Rn 1) ∈ Metric.ball (0 : Rn 1) 1 := by simp
  have ht1 := hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
    (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half 0 halfVec hx₁
    halfVec_mem_unitBall halfVec_ne_zero.symm
    (fun n ↦ (n : ℝ) + 4) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht2 := lambda1_2_rpow_tendsto hΩo hΩb (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half hx₁ halfVec_mem_unitBall
    (p := fun n : ℕ ↦ (n : ℝ) + 4)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have heq := tendsto_nhds_unique ht2 ht1
  have hgt := one_lt_lambda1Inf_2_unitBall (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    hx₁ halfVec_mem_unitBall halfVec_ne_zero.symm
  rw [inradius_unitBall, Real.one_rpow, div_one] at heq
  linarith

/-- Disproof of the literal weak-RHS formula in Proposition `visc` (`main.tex:601`) instantiated on
actual `thm1` ground-state solutions (rescaled to avoid `v(x₀) = 1` via homogeneity of `(P_p^1)`).
-/
theorem prop_visc_literal_rhs_weak_exists_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ p lam : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → (N : ℝ) / s < p → IsExponentPair N s α β θ →
      0 < lam → ∀ x₀ ∈ Ω, ∀ (u v : Rn N → ℝ),
      IsWeakSolP1 Ω s t p α β x₀ lam u v →
      (∀ x ∈ Ω, 0 < u x ∧ 0 < v x) →
      ∀ φ, MemW0sp Ω s p φ →
      fracPLapPairing s p u φ = ∫ x in Ω, (lam * α p * |u x| ^ (α p - 1) * v x₀) * φ x) :
    False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have hx₀ : (0 : Rn 1) ∈ Metric.ball (0 : Rn 1) 1 := by simp
  obtain ⟨hlam, u, v, _, _, hpos, hweak⟩ := thm1 hΩo hΩb hΩne hΩc
    (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2) (p := 4)
    (by norm_num) le_rfl (by norm_num) isExponentPair_half (by norm_num) hx₀
  have hα : (1 : ℝ) < (fun p : ℝ ↦ p / 2) 4 := by norm_num
  have hβ : (1 : ℝ) < (fun p : ℝ ↦ p / 2) 4 := by norm_num
  by_cases hv1 : v 0 = 1
  · let u2 : Rn 1 → ℝ := fun x ↦ 2 * u x
    let v2 : Rn 1 → ℝ := fun x ↦ 2 * v x
    have hweak2 : IsWeakSolP1 (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) 4
        (fun p ↦ p / 2) (fun p ↦ p / 2) 0
        (Lambda1 (Metric.ball (0 : Rn 1) 1) (1 / 2) (1 / 2) 4
          (fun p ↦ p / 2) (fun p ↦ p / 2) 0) u2 v2 := by
      obtain ⟨hX, heq⟩ := (isWeakSolP1_def ..).mp hweak
      obtain ⟨huW, hvW⟩ := (memXstp_iff ..).mp hX
      rw [isWeakSolP1_def]
      refine ⟨(memXstp_iff ..).mpr ⟨memW0sp_smul (by norm_num) 2 huW,
        memW0sp_smul (by norm_num) 2 hvW⟩, fun φ ψ hφψ ↦ ?_⟩
      have hpair_smul : ∀ (r : ℝ) (w χ : Rn 1 → ℝ),
          fracPLapPairing r 4 (fun x ↦ 2 * w x) χ =
            (2 : ℝ) ^ (3 : ℝ) * fracPLapPairing r 4 w χ := fun r w χ ↦ by
        rw [fracPLapPairing_def, fracPLapPairing_def, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
        dsimp only
        by_cases hxy : w x - w y = 0
        · have h0 : 2 * w x - 2 * w y = 0 := by linarith
          simp [hxy, h0]
        · have h2 : 2 * w x - 2 * w y = 2 * (w x - w y) := by ring
          rw [h2, signedPow_def, signedPow_def,
            ite_eq_right_iff.mpr fun h ↦ absurd (mul_eq_zero.mp h |>.resolve_left two_ne_zero) hxy,
            ite_eq_right_iff.mpr fun h ↦ absurd h hxy, abs_mul, abs_of_pos zero_lt_two,
            Real.mul_rpow zero_le_two (abs_nonneg _)]
          ring
      have h1 := heq φ ψ hφψ
      rw [hpair_smul, hpair_smul, ← mul_add, h1]
      have hint_eq : ∫ x in Metric.ball (0 : Rn 1) 1, |u2 x| ^ (4 / 2 : ℝ) =
          (4 : ℝ) * ∫ x in Metric.ball (0 : Rn 1) 1, |u x| ^ (4 / 2 : ℝ) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        dsimp only [u2]; rw [abs_mul, abs_of_pos zero_lt_two,
          Real.mul_rpow zero_le_two (abs_nonneg _)]
        norm_num
      have hint_s : ∫ x in Metric.ball (0 : Rn 1) 1, signedPow (4 / 2 : ℝ) (u2 x) * φ x =
          (2 : ℝ) * ∫ x in Metric.ball (0 : Rn 1) 1, signedPow (4 / 2 : ℝ) (u x) * φ x := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_ball fun x _ ↦ ?_
        dsimp only [u2]
        by_cases hux : u x = 0
        · simp [hux]
        · rw [signedPow_def, signedPow_def,
            ite_eq_right_iff.mpr fun h ↦ absurd (mul_eq_zero.mp h |>.resolve_left two_ne_zero) hux,
            ite_eq_right_iff.mpr fun h ↦ absurd h hux, abs_mul, abs_of_pos zero_lt_two,
            Real.mul_rpow zero_le_two (abs_nonneg _)]
          norm_num; ring
      have hv_s : signedPow (4 / 2 : ℝ) (v2 0) = (2 : ℝ) * signedPow (4 / 2 : ℝ) (v 0) := by
        dsimp only [v2]
        have hv0 : v 0 ≠ 0 := (hpos 0 hx₀).2.ne'
        rw [signedPow_def, signedPow_def,
          ite_eq_right_iff.mpr fun h ↦ absurd (mul_eq_zero.mp h |>.resolve_left two_ne_zero) hv0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hv0, abs_mul, abs_of_pos zero_lt_two,
          Real.mul_rpow zero_le_two (abs_nonneg _)]
        norm_num
      have hv_a : |v2 0| ^ (4 / 2 : ℝ) = (4 : ℝ) * |v 0| ^ (4 / 2 : ℝ) := by
        dsimp only [v2]; rw [abs_mul, abs_of_pos zero_lt_two,
          Real.mul_rpow zero_le_two (abs_nonneg _)]
        norm_num
      rw [hint_s, hv_a, hint_eq, hv_s]; norm_num; ring
    exact prop_visc_literal_rhs_weak_false (s := 1 / 2) (p := 4) hΩo hΩb hΩne (by norm_num) hlam
      hα hβ hweak2 (fun x hx ↦ mul_pos zero_lt_two (hpos x hx).1)
      (mul_pos zero_lt_two (hpos 0 hx₀).2) (by dsimp [v2]; rw [hv1]; norm_num)
      (hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
        (1 / 2) (1 / 2) (1 / 2) 4 _ (fun p ↦ p / 2) (fun p ↦ p / 2)
        (by norm_num) le_rfl (by norm_num) (by norm_num) isExponentPair_half hlam 0 hx₀ u2 v2
        hweak2 (fun x hx ↦ ⟨mul_pos zero_lt_two (hpos x hx).1, mul_pos zero_lt_two (hpos x hx).2⟩))
  · exact prop_visc_literal_rhs_weak_false (s := 1 / 2) (p := 4) hΩo hΩb hΩne (by norm_num) hlam
      hα hβ hweak (fun x hx ↦ (hpos x hx).1) (hpos 0 hx₀).2 hv1
      (hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
        (1 / 2) (1 / 2) (1 / 2) 4 _ (fun p ↦ p / 2) (fun p ↦ p / 2)
        (by norm_num) le_rfl (by norm_num) (by norm_num) isExponentPair_half hlam 0 hx₀ u v
        hweak hpos)

/-- Direct disproof of the literal minus sign in Theorem 4 (`main.tex:379, 721`) instantiated on
actual limit functions $(u_\infty, v_\infty)$ constructed by `thm3_exists`. -/
theorem thm4_literal_minus_exists_false
    (hclaim : ∀ (N : ℕ) [NeZero N] (Ω : Set (Rn N)),
      IsOpen Ω → Bornology.IsBounded Ω → Ω.Nonempty → IsConnected Ω →
      ∀ (s t θ : ℝ) (α β : ℝ → ℝ),
      0 < s → s ≤ t → t < 1 → IsExponentPair N s α β θ →
      ∀ x₀ ∈ Ω, ∀ (uInf vInf : Rn N → ℝ),
      MemC0 Ω uInf → (∀ x, 0 ≤ uInf x) → supNorm uInf ^ θ * |vInf x₀| ^ (1 - θ) = 1 →
      IsViscSol Ω Ω
        (fun φ x ↦ max (LInf s φ x)
          (LInfMinus s φ x -
            Lambda1Inf Ω s t θ x₀ * |uInf x| ^ θ * |vInf x₀| ^ (1 - θ)))
        (fun _ ↦ 0) uInf) : False := by
  have ⟨hΩo, hΩb, hΩne, hΩc⟩ := unitBall_standing (N := 1)
  have hx₀ : (0 : Rn 1) ∈ Metric.ball (0 : Rn 1) 1 := by simp
  obtain ⟨_, _, _, uInf, vInf, _, _, _, _, _, _, hS, _, hnn, hnorm⟩ :=
    thm3_exists hΩo hΩb hΩne hΩc (s := 1 / 2) (t := 1 / 2) (θ := 1 / 2)
      (by norm_num) le_rfl (by norm_num) isExponentPair_half hx₀
      (p := fun n : ℕ ↦ (n : ℝ) + 4)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have huC0 := ((memC0Holder_iff ..).mp ((memXstInf_iff ..).mp ((memSInf_iff ..).mp hS).1).1).1
  have hnorm_abs : supNorm uInf ^ (1 / 2 : ℝ) * |vInf 0| ^ ((1 : ℝ) - 1 / 2) = 1 := by
    rwa [abs_of_nonneg (hnn 0).2]
  exact thm4_literal_minus_false hΩo hΩb hΩne (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num) hx₀ huC0 (fun x ↦ (hnn x).1) hnorm_abs
    (Or.inr (hclaim 1 (Metric.ball (0 : Rn 1) 1) hΩo hΩb hΩne hΩc
      (1 / 2) (1 / 2) (1 / 2) (fun p ↦ p / 2) (fun p ↦ p / 2)
      (by norm_num) le_rfl (by norm_num) isExponentPair_half 0 hx₀ uInf vInf
      huC0 (fun x ↦ (hnn x).1) hnorm_abs))

end

end Papers.arxiv_2304_00315
