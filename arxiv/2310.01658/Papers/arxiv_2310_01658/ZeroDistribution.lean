module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Eterović, Adele Padgett, "Some
   equations involving the gamma function", arXiv:2310.01658, https://arxiv.org/abs/2310.01658,
   DOI: https://doi.org/10.1090/tran/9361. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01658.PlaneCurveBoxes

import PaperLib.Analysis.Complex.MultivariableRouche
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2310_01658.OneVarPuiseux
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Gamma.Log
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Linear Zero-Distribution Lower Bound for `Γ(z) = A(z)`

Formalization of Corollary 3.9 (`\label{DistributionLowerBd}`, lines 804–867) of Sebastian
Eterović and Adele Padgett, *Some equations involving the gamma function*, `arXiv:2310.01658`
(`transAMS.tex`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2310.01658».distribution_lower_bound_Gamma_sub_algBranch`,
  `Papers.«arxiv-2310.01658».distribution_lower_bound_Gamma_irreducible`,
  `Papers.«arxiv-2310.01658».ncard_zeros_Gamma_irreducible_ge`: linear `(2 - ε) R` lower bound on
  the number of solutions of `p(z, Γ(z)) = 0` inside `{z | ‖z‖ ≤ R}` in `Q_{α,0} ∪ Q_{α,0}⁻`.

## Source correspondence

- Corollary 3.9 (`\label{DistributionLowerBd}`, lines 804–867):
  `distribution_lower_bound_Gamma_sub_algBranch`, `distribution_lower_bound_Gamma_irreducible`,
  `ncard_zeros_Gamma_irreducible_ge`.

## Formalization notes

- Proves Corollary 3.9 via disjoint shrinking conformal boxes along concentric circles `‖z‖ = r`
  using the true `Θ(1 / log r)` box diameter rather than the refuted `(log ⌊x⌋ - 1)⁻²` rate; see
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_01658

open Bornology Complex Filter Metric Polynomial Set Topology
open scoped Real

private lemma nonpole_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) : z ≠ -(m : ℂ) := by
  intro h; have hr := congrArg Complex.re h
  simp only [Complex.neg_re, Complex.natCast_re] at hr
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-! ### Part 3: Zero Distribution Lower Bound -/

section ZeroDistribution

private lemma conj_mem_slitPlane_iff {z : ℂ} :
    starRingEnd ℂ z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.conj_re, Complex.conj_im, neg_ne_zero]

private lemma exists_zero_in_thin_annulus_lower {A : ℂ → ℂ} {R₀ c₁ c₂ q : ℝ}
    (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_cont : ContinuousOn A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖})
    (hA_bounds : ∀ z : ℂ, z ∈ Complex.slitPlane → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖A z‖ ∧ ‖A z‖ ≤ c₂ * ‖z‖ ^ q)
    (hA_rel : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.slitPlane → z + w ∈ Complex.slitPlane → |(z + w).arg - z.arg| < π →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖) :
    ∃ R_lo ≥ max R₀ 1, ∀ r : ℝ, R_lo ≤ r →
      ∃ w : ℂ, starRingEnd ℂ w ∈ Complex.gammaQuadrant ∧
        R₀ < ‖w‖ ∧ r - 1 / 4 < ‖w‖ ∧ ‖w‖ < r + 1 / 4 ∧ Complex.Gamma w = A w := by
  let B : ℂ → ℂ := fun z ↦ starRingEnd ℂ (A (starRingEnd ℂ z))
  have hB_cont : ContinuousOn B {z : ℂ | z ∈ Complex.gammaQuadrant ∧ R₀ < ‖z‖} := by
    refine Complex.continuous_conj.comp_continuousOn ?_
    refine hA_cont.comp Complex.continuous_conj.continuousOn fun z hz ↦ ?_
    exact ⟨conj_mem_slitPlane_iff.mpr (Complex.gammaQuadrant_subset_slitPlane hz.1),
      by simpa [Complex.norm_conj] using hz.2⟩
  have hB_bounds : ∀ z : ℂ, z ∈ Complex.gammaQuadrant → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖B z‖ ∧ ‖B z‖ ≤ c₂ * ‖z‖ ^ q := fun z hzQ hznorm ↦ by
    have h := hA_bounds (starRingEnd ℂ z)
      (conj_mem_slitPlane_iff.mpr (Complex.gammaQuadrant_subset_slitPlane hzQ))
      (by simpa [Complex.norm_conj] using hznorm)
    simpa [B, Complex.norm_conj] using h
  have hB_rel : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.gammaQuadrant → z + w ∈ Complex.gammaQuadrant →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖B (z + w) - B z‖ < ε * ‖B z‖ := fun ε D hε hD ↦ by
    obtain ⟨N, hN_ge, hN⟩ := hA_rel ε D hε hD
    refine ⟨N, hN_ge, fun z w hzQ hzwQ hzN hwD ↦ ?_⟩
    have hcz : starRingEnd ℂ z ∈ Complex.slitPlane :=
      conj_mem_slitPlane_iff.mpr (Complex.gammaQuadrant_subset_slitPlane hzQ)
    have hczw : starRingEnd ℂ z + starRingEnd ℂ w ∈ Complex.slitPlane := by
      rw [← map_add]
      exact conj_mem_slitPlane_iff.mpr (Complex.gammaQuadrant_subset_slitPlane hzwQ)
    have harg : |(starRingEnd ℂ z + starRingEnd ℂ w).arg - (starRingEnd ℂ z).arg| < π := by
      rw [← map_add]
      have h1 : 0 < (starRingEnd ℂ (z + w)).re := by
        simpa using Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hzwQ).1
      have h2 : 0 < (starRingEnd ℂ z).re := by
        simpa using Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp hzQ).1
      have ha1 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h1)
      have ha2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h2)
      rw [abs_lt] at ha1 ha2 ⊢; constructor <;> linarith
    have h := hN (starRingEnd ℂ z) (starRingEnd ℂ w) hcz hczw harg
      (by simpa [Complex.norm_conj] using hzN) (by simpa [Complex.norm_conj] using hwD)
    dsimp only [B]
    rw [map_add, ← map_sub, Complex.norm_conj, Complex.norm_conj]
    exact h
  obtain ⟨R_lo, hR_lo_ge, h_lo⟩ :=
    exists_zero_in_thin_annulus_upper hR₀ hc₁ hc₂ hB_cont hB_bounds hB_rel
  refine ⟨R_lo, hR_lo_ge, fun r hr ↦ ?_⟩
  obtain ⟨w, hwQ, hwR₀, hw_lo, hw_hi, hw_eq⟩ := h_lo r hr
  refine ⟨starRingEnd ℂ w, by simpa using hwQ, by simpa using hwR₀, by simpa using hw_lo,
    by simpa using hw_hi, ?_⟩
  rw [Complex.Gamma_conj, hw_eq]; simp [B]

/-- Linear zero-distribution lower bound for $\Gamma - A$ on any nonzero algebraic branch:
let $A : \mathbb{C} \to \mathbb{C}$ be continuous on $\{z \in \mathrm{slitPlane} \mid R_0 < \|z\|\}$
with two-sided power-law bounds $c_1 \|z\|^q \le \|A(z)\| \le c_2 \|z\|^q$ ($c_1 > 0$) and uniform
relative stability on large radii of the slit plane. Then there exists a constant $c \in \mathbb{R}$
depending only on $A$ (in fact $c = 0$) such that for every $\varepsilon > 0$, there exists
$R_\varepsilon > 0$ so that for every $R > R_\varepsilon$ there is a finite set `S : Finset ℂ` of
pole-avoiding zeros of $\Gamma - A$ in `Metric.ball 0 R` (with `R₀ < ‖z‖` and `z ∈ slitPlane`) of
cardinality at least `2 * R / (1 + 2 * ε) - c`. -/
theorem distribution_lower_bound_Gamma_sub_algBranch {A : ℂ → ℂ} {R₀ c₁ c₂ q : ℝ}
    (hR₀ : 0 < R₀) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hA_cont : ContinuousOn A {z : ℂ | z ∈ Complex.slitPlane ∧ R₀ < ‖z‖})
    (hA_bounds : ∀ z : ℂ, z ∈ Complex.slitPlane → R₀ < ‖z‖ →
      c₁ * ‖z‖ ^ q ≤ ‖A z‖ ∧ ‖A z‖ ≤ c₂ * ‖z‖ ^ q)
    (hA_rel : ∀ (ε D : ℝ), 0 < ε → 0 < D → ∃ N ≥ R₀, ∀ z w : ℂ,
      z ∈ Complex.slitPlane → z + w ∈ Complex.slitPlane → |(z + w).arg - z.arg| < π →
      N ≤ ‖z‖ → ‖w‖ ≤ D → ‖A (z + w) - A z‖ < ε * ‖A z‖) :
    ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ R_ε > (0 : ℝ), ∀ R > R_ε,
      ∃ S : Finset ℂ,
        (∀ z ∈ S, z ∈ Metric.ball (0 : ℂ) R ∧ z ∈ Complex.slitPlane ∧ R₀ < ‖z‖ ∧
          (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ Complex.Gamma z = A z) ∧
        2 * R / (1 + 2 * ε) - c ≤ (S.card : ℝ) := by
  obtain ⟨R_up, hR_up_ge, h_up⟩ := exists_zero_in_thin_annulus_upper hR₀ hc₁ hc₂
    (hA_cont.mono fun z hz ↦ ⟨Complex.gammaQuadrant_subset_slitPlane hz.1, hz.2⟩)
    (fun z hzQ hznorm ↦ hA_bounds z (Complex.gammaQuadrant_subset_slitPlane hzQ) hznorm)
    (fun ε D hε hD ↦ by
      obtain ⟨N, hN_ge, hN⟩ := hA_rel ε D hε hD
      exact ⟨N, hN_ge, fun z w hzQ hzwQ hzN hwD ↦
        hN z w (Complex.gammaQuadrant_subset_slitPlane hzQ)
          (Complex.gammaQuadrant_subset_slitPlane hzwQ)
          (abs_arg_sub_lt_pi_of_mem_gammaQuadrant hzwQ hzQ) hzN hwD⟩)
  obtain ⟨R_lo, _, h_lo⟩ :=
    exists_zero_in_thin_annulus_lower hR₀ hc₁ hc₂ hA_cont hA_bounds hA_rel
  set R_base : ℝ := max R_up R_lo
  have hR_base_pos : 0 < R_base := by
    have : (1 : ℝ) ≤ R_up := (le_max_right R₀ 1).trans hR_up_ge
    linarith [le_max_left R_up R_lo]
  have h_up_k : ∀ k : ℕ, ∃ w ∈ Complex.gammaQuadrant,
      R₀ < ‖w‖ ∧ R_base + (k : ℝ) / 2 - 1 / 4 < ‖w‖ ∧ ‖w‖ < R_base + (k : ℝ) / 2 + 1 / 4 ∧
      Complex.Gamma w = A w := fun k ↦
    h_up (R_base + (k : ℝ) / 2) (by linarith [le_max_left R_up R_lo, Nat.cast_nonneg (α := ℝ) k])
  have h_lo_k : ∀ k : ℕ, ∃ w : ℂ, starRingEnd ℂ w ∈ Complex.gammaQuadrant ∧
      R₀ < ‖w‖ ∧ R_base + (k : ℝ) / 2 - 1 / 4 < ‖w‖ ∧ ‖w‖ < R_base + (k : ℝ) / 2 + 1 / 4 ∧
      Complex.Gamma w = A w := fun k ↦
    h_lo (R_base + (k : ℝ) / 2) (by linarith [le_max_right R_up R_lo, Nat.cast_nonneg (α := ℝ) k])
  choose w_up hw_upQ hw_upR₀ hw_up_lo hw_up_hi hw_up_eq using h_up_k
  choose w_lo hw_loQ hw_loR₀ hw_lo_lo hw_lo_hi hw_lo_eq using h_lo_k
  have hw_up_inj : Function.Injective w_up := fun k₁ k₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have h1 := hw_up_hi k₁; have h2 := hw_up_lo k₂; rw [heq] at h1; linarith
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have h1 := hw_up_hi k₂; have h2 := hw_up_lo k₁; rw [← heq] at h1; linarith
  have hw_lo_inj : Function.Injective w_lo := fun k₁ k₂ heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
      have h1 := hw_lo_hi k₁; have h2 := hw_lo_lo k₂; rw [heq] at h1; linarith
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast hgt
      have h1 := hw_lo_hi k₂; have h2 := hw_lo_lo k₁; rw [← heq] at h1; linarith
  refine ⟨0, fun ε hε ↦ ⟨max (4 * R_base + 5) 1, by positivity, fun R hR ↦ ?_⟩⟩
  have hR_big : 4 * R_base + 5 < R := (le_max_left _ _).trans_lt hR
  have hR_pos : 0 < R := lt_trans one_pos ((le_max_right _ _).trans_lt hR)
  let N : ℕ := ⌊2 * (R - R_base - 1 / 4)⌋₊
  let S_up : Finset ℂ := (Finset.range N).image w_up
  let S_lo : Finset ℂ := (Finset.range N).image w_lo
  have hdisj : Disjoint S_up S_lo := by
    rw [Finset.disjoint_left]
    intro z hzu hzl
    rcases Finset.mem_image.mp hzu with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp hzl with ⟨k₂, _, heq⟩
    have him1 : 0 < (w_up k₁).im := (Complex.mem_gammaQuadrant_iff.mp (hw_upQ k₁)).2
    have him2 : (w_lo k₂).im < 0 := by
      have := (Complex.mem_gammaQuadrant_iff.mp (hw_loQ k₂)).2
      simp only [Complex.conj_im, Left.neg_pos_iff] at this; exact this
    rw [← heq] at him1; linarith
  refine ⟨S_up ∪ S_lo, ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hzu | hzl
    · rcases Finset.mem_image.mp hzu with ⟨k, hk, rfl⟩
      have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      have hN_le : (N : ℝ) ≤ 2 * (R - R_base - 1 / 4) := Nat.floor_le (by linarith)
      refine ⟨?_, Complex.gammaQuadrant_subset_slitPlane (hw_upQ k), hw_upR₀ k,
        Complex.nonpole_of_mem_gammaQuadrant (hw_upQ k), hw_up_eq k⟩
      rw [Metric.mem_ball, dist_zero_right]; linarith [hw_up_hi k]
    · rcases Finset.mem_image.mp hzl with ⟨k, hk, rfl⟩
      have hk_lt : (k : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
      have hN_le : (N : ℝ) ≤ 2 * (R - R_base - 1 / 4) := Nat.floor_le (by linarith)
      refine ⟨?_, conj_mem_slitPlane_iff.mp (Complex.gammaQuadrant_subset_slitPlane (hw_loQ k)),
        hw_loR₀ k, nonpole_of_re_pos (by
          have := Real.gammaMinPos_pos.trans (Complex.mem_gammaQuadrant_iff.mp (hw_loQ k)).1
          simpa using this),
        hw_lo_eq k⟩
      rw [Metric.mem_ball, dist_zero_right]; linarith [hw_lo_hi k]
  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hw_up_inj,
      Finset.card_image_of_injective _ hw_lo_inj, Finset.card_range, sub_zero]
    have hN_gt : 2 * (R - R_base - 1 / 4) - 1 < (N : ℝ) := by
      have := Nat.lt_floor_add_one (2 * (R - R_base - 1 / 4))
      dsimp only [N]; linarith
    have hcard : 4 * R - 4 * R_base - 3 < ((N + N : ℕ) : ℝ) := by push_cast; linarith
    have hdiv_lt : 2 * R / (1 + 2 * ε) < 2 * R := by rw [div_lt_iff₀ (by linarith)]; nlinarith
    linarith

/-- Explicit finiteness of pole-avoiding zeros of $p(z, \Gamma(z)) = 0$ in any bounded ball:
for every nonzero bivariate polynomial $p \in \mathbb{C}[X, Y]$ and every $R : \mathbb{R}$, the set
$\{z \in B(0, R) \mid (\forall m : \mathbb{N}, z \neq -m) \land p(z, \Gamma(z)) = 0\}$ is finite.
-/
theorem finite_zeros_Gamma_in_ball {p : MvPolynomial (Fin 2) ℂ} (hp : p ≠ 0) (R : ℝ) :
    {z ∈ Metric.ball (0 : ℂ) R |
      (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ MvPolynomial.eval ![z, Complex.Gamma z] p = 0}.Finite := by
  let M : ℕ := ⌊max R 0⌋₊ + 1
  let Q := toPolyInY p
  set d := Q.natDegree
  let U : Set ℂ := {z : ℂ | -(M : ℝ) < z.re}
  let P_shift : ℂ → ℂ := fun z ↦ ∏ k ∈ Finset.range M, (z + (k : ℂ))
  let g : ℂ → ℂ := fun z ↦
    ∑ j ∈ Finset.range (d + 1),
      (Q.coeff j).eval z * (P_shift z) ^ (d - j) * (Complex.Gamma (z + (M : ℂ))) ^ j
  have hU_preconn : IsPreconnected U := Convex.isPreconnected fun z hz w hw a b ha hb hab ↦ by
    change -(M : ℝ) < (a • z + b • w).re
    simp only [add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    have hz' : -(M : ℝ) < z.re := hz
    have hw' : -(M : ℝ) < w.re := hw
    have hM_eq : -(M : ℝ) = a * -(M : ℝ) + b * -(M : ℝ) := by
      linear_combination -(M : ℝ) * hab.symm
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · have h1s : a * -(M : ℝ) < a * z.re := mul_lt_mul_of_pos_left hz' ha_pos
      have h2 : b * -(M : ℝ) ≤ b * w.re := mul_le_mul_of_nonneg_left hw'.le hb
      linarith
  have hP_an : AnalyticOnNhd ℂ P_shift Set.univ := fun z _ ↦ by
    have hprod : AnalyticAt ℂ (∏ k ∈ Finset.range M, fun w : ℂ ↦ w + (k : ℂ)) z :=
      Finset.analyticAt_prod (Finset.range M) fun k _ ↦ analyticAt_id.add analyticAt_const
    exact hprod.congr (Filter.Eventually.of_forall fun w ↦ by simp [P_shift, Finset.prod_apply])
  have hg_an : AnalyticOnNhd ℂ g U := fun z hz ↦ by
    have hGM : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + (M : ℂ))) z := by
      refine (Complex.analyticAt_Gamma fun m hm ↦ ?_).comp (analyticAt_id.add analyticAt_const)
      have hre := congrArg Complex.re hm
      simp only [add_re, natCast_re, neg_re] at hre
      have hz' : -(M : ℝ) < z.re := hz
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsum := Finset.analyticAt_sum (Finset.range (d + 1)) fun j _ ↦
      (((AnalyticOnNhd.eval_polynomial (Q.coeff j) z (Set.mem_univ z)).mul
        ((hP_an z (Set.mem_univ z)).pow (d - j))).mul (hGM.pow j))
    exact hsum.congr (Filter.Eventually.of_forall fun w ↦ by simp [g, Finset.sum_apply])
  have hGamma_shift : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) →
      Complex.Gamma (z + (M : ℂ)) = P_shift z * Complex.Gamma z := by
    intro z hnp
    have hind : ∀ n : ℕ, Complex.Gamma (z + (n : ℂ)) =
        (∏ k ∈ Finset.range n, (z + (k : ℂ))) * Complex.Gamma z := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one]
        · rw [ih]; ring
        · intro h0
          exact hnp k (eq_neg_of_add_eq_zero_left h0)
    exact hind M
  have hg_eq : ∀ z : ℂ, (∀ m : ℕ, z ≠ -(m : ℂ)) →
      g z = (P_shift z) ^ d * MvPolynomial.eval ![z, Complex.Gamma z] p := by
    intro z hnp
    rw [← toPolyInY_eval p z (Complex.Gamma z),
      Polynomial.eval_eq_sum_range' (n := d + 1) (Nat.lt_succ_of_le Polynomial.natDegree_map_le),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Polynomial.coeff_map, Polynomial.coe_evalRingHom, hGamma_shift z hnp, mul_pow]
    have hpow : (P_shift z) ^ (d - j) * (P_shift z) ^ j = (P_shift z) ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hjd]
    calc (Q.coeff j).eval z * (P_shift z) ^ (d - j) * ((P_shift z) ^ j * Complex.Gamma z ^ j)
        = (Q.coeff j).eval z * ((P_shift z) ^ (d - j) * (P_shift z) ^ j) * Complex.Gamma z ^ j := by
            ring
      _ = (P_shift z) ^ d * ((Q.coeff j).eval z * Complex.Gamma z ^ j) := by rw [hpow]; ring
  have hfin_real := finite_pos_real_zeros_Gamma hp
  have hex_x₀ : ∃ x₀ : ℝ, 0 < x₀ ∧ MvPolynomial.eval ![(x₀ : ℂ), (Real.Gamma x₀ : ℂ)] p ≠ 0 := by
    by_contra hall
    push Not at hall
    have hinf : (Ioi (0 : ℝ)).Infinite := Set.Ioi_infinite 0
    exact hinf (hfin_real.subset fun x hx ↦ ⟨hx, hall x hx⟩)
  obtain ⟨x₀, hx₀_pos, hx₀_ne⟩ := hex_x₀
  have hx₀_U : (x₀ : ℂ) ∈ U := by
    change -(M : ℝ) < ((x₀ : ℂ)).re
    simp only [ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) M]
  have hx₀_np : ∀ m : ℕ, (x₀ : ℂ) ≠ -(m : ℂ) := nonpole_of_re_pos (by simpa using hx₀_pos)
  have hP_x₀_ne : P_shift (x₀ : ℂ) ≠ 0 := by
    dsimp only [P_shift]
    rw [Finset.prod_ne_zero_iff]
    intro k _ h0
    exact hx₀_np k (eq_neg_of_add_eq_zero_left h0)
  have hg_x₀_ne : g (x₀ : ℂ) ≠ 0 := by
    rw [hg_eq (x₀ : ℂ) hx₀_np, Complex.Gamma_ofReal]
    exact mul_ne_zero (pow_ne_zero d hP_x₀_ne) hx₀_ne
  have hcl_sub_U : Metric.closedBall (0 : ℂ) (max R 0) ⊆ U := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hre := (abs_le.mp (Complex.abs_re_le_norm z)).1
    have hM_gt : max R 0 < (M : ℝ) := by
      dsimp only [M]; push_cast; exact Nat.lt_floor_add_one (max R 0)
    change -(M : ℝ) < z.re
    linarith
  have hK_fin : {z ∈ Metric.closedBall (0 : ℂ) (max R 0) | g z = 0}.Finite :=
    hg_an.finite_setOf_mem_and_eq_zero_of_isCompact hU_preconn hx₀_U hg_x₀_ne
      (isCompact_closedBall 0 (max R 0)) hcl_sub_U
  refine hK_fin.subset fun z hz ↦ ?_
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    have hlt : ‖z‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.1
    exact hlt.le.trans (le_max_left R 0)
  · rw [hg_eq z hz.2.1, hz.2.2, mul_zero]

/-- Linear zero-distribution lower bound for irreducible bivariate polynomials: for every
irreducible $p \in \mathbb{C}[X, Y]$ depending on $Y$ and not a scalar multiple of $Y$, there
exists $c \in \mathbb{R}$ (in fact $c = 0$) such that for every $\varepsilon > 0$ there is
$R_\varepsilon > 0$ so that for every $R > R_\varepsilon$, the finite set of pole-avoiding
solutions in `Metric.ball 0 R` has cardinality at least `2 * R / (1 + 2 * ε) - c`. -/
theorem distribution_lower_bound_Gamma_irreducible {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ R_ε > (0 : ℝ), ∀ R > R_ε,
      ∃ S : Finset ℂ,
        (∀ z ∈ S, z ∈ Metric.ball (0 : ℂ) R ∧ (∀ m : ℕ, z ≠ -(m : ℂ)) ∧
          MvPolynomial.eval ![z, Complex.Gamma z] p = 0) ∧
        2 * R / (1 + 2 * ε) - c ≤ (S.card : ℝ) := by
  obtain ⟨R₀, hR₀_pos, A, q, c₀, hc₀_ne, hA_an, hA_root, hA_asymp, hA_rel⟩ :=
    exists_algBranch_at_infinity hp hY hnotY
  have hc₀_pos : 0 < ‖c₀‖ := norm_pos_iff.mpr hc₀_ne
  obtain ⟨R₁, hR₁_ge, hR₁⟩ := hA_asymp (‖c₀‖ / 2) (by positivity)
  have hR₁_pos : 0 < R₁ := hR₀_pos.trans_le hR₁_ge
  obtain ⟨c, hc⟩ := distribution_lower_bound_Gamma_sub_algBranch (A := A) (R₀ := R₁)
    (c₁ := ‖c₀‖ / 2) (c₂ := 3 * ‖c₀‖ / 2) (q := (q : ℝ)) hR₁_pos (by positivity) (by positivity)
    (hA_an.continuousOn.mono fun z hz ↦ ⟨hz.1, hR₁_ge.trans_lt hz.2⟩)
    (fun z hzslit hznorm ↦
      power_bounds_of_puiseux_asymptotic (hR₁_pos.trans hznorm) (hR₁ z hzslit hznorm))
    (fun ε D hε hD ↦ by
      obtain ⟨N, _, hN⟩ := hA_rel ε D hε hD
      exact ⟨max N R₁, le_max_right _ _, fun z w hz hzw harg hzN hwD ↦
        hN z w hz hzw harg ((le_max_left _ _).trans hzN) hwD⟩)
  refine ⟨c, fun ε hε ↦ ?_⟩
  obtain ⟨R_ε, hR_ε_pos, hR_ε⟩ := hc ε hε
  refine ⟨R_ε, hR_ε_pos, fun R hR ↦ ?_⟩
  obtain ⟨S, hS_mem, hS_card⟩ := hR_ε R hR
  refine ⟨S, fun z hz ↦ ?_, hS_card⟩
  obtain ⟨hball, hslit, hnorm, hnp, hGeq⟩ := hS_mem z hz
  refine ⟨hball, hnp, ?_⟩
  rw [hGeq]
  exact (hA_root z hslit (hR₁_ge.trans_lt hnorm)).1

/-- `Set.ncard` form of the linear zero-distribution lower bound: accompanied by the explicit
finiteness guarantee `finite_zeros_Gamma_in_ball`, the exact count
`({z ∈ Metric.ball 0 R | (∀ m : ℕ, z ≠ -m) ∧ p(z, Γ(z)) = 0}).ncard` is at least
`2 * R / (1 + 2 * ε) - c` for all sufficiently large $R > R_\varepsilon$. -/
theorem ncard_zeros_Gamma_irreducible_ge {p : MvPolynomial (Fin 2) ℂ}
    (hp : Irreducible p) (hY : p.degreeOf 1 ≠ 0)
    (hnotY : ¬ ∃ c : ℂ, p = MvPolynomial.C c * MvPolynomial.X 1) :
    ∃ c : ℝ, ∀ ε > (0 : ℝ), ∃ R_ε > (0 : ℝ), ∀ R > R_ε,
      2 * R / (1 + 2 * ε) - c ≤
        (({z ∈ Metric.ball (0 : ℂ) R |
          (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ MvPolynomial.eval ![z, Complex.Gamma z] p = 0}).ncard : ℝ) := by
  obtain ⟨c, hc⟩ := distribution_lower_bound_Gamma_irreducible hp hY hnotY
  refine ⟨c, fun ε hε ↦ ?_⟩
  obtain ⟨R_ε, hR_ε_pos, hR_ε⟩ := hc ε hε
  refine ⟨R_ε, hR_ε_pos, fun R hR ↦ ?_⟩
  obtain ⟨S, hS_mem, hS_card⟩ := hR_ε R hR
  have hfin := finite_zeros_Gamma_in_ball hp.ne_zero R
  have hsub : (S : Set ℂ) ⊆ {z ∈ Metric.ball (0 : ℂ) R |
      (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ MvPolynomial.eval ![z, Complex.Gamma z] p = 0} :=
    fun z hz ↦ hS_mem z hz
  have hle : S.card ≤ ({z ∈ Metric.ball (0 : ℂ) R |
      (∀ m : ℕ, z ≠ -(m : ℂ)) ∧ MvPolynomial.eval ![z, Complex.Gamma z] p = 0}).ncard := by
    rw [← Set.ncard_coe_finset S]
    exact Set.ncard_le_ncard hsub hfin
  exact hS_card.trans (by exact_mod_cast hle)

end ZeroDistribution

end Papers.arxiv_2310_01658
