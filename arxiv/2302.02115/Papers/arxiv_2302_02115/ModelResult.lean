module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Csaba László, "On the convergence
   of an inertial proximal algorithm with a Tikhonov regularization term", arXiv:2302.02115,
   https://arxiv.org/abs/2302.02115v4. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.TikhonovRegularization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.LocallyConvex.WeakSpace
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2302_02115.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2302_02115.UnitStepConvergence
import Papers.arxiv_2302_02115.WeakConvergence

/-!
# Unified Unit-Stepsize Three-Regime Model Theorem and Witnesses for (PIATR)

Formalization of the three-regime model theorem summarizing the behavior of
(PIATR) with constant unit stepsize ($\lambda_k \equiv 1$, $\delta = 0$) from Szilárd Csaba
László's preprint *On the convergence of an inertial proximal algorithm with a Tikhonov
regularization term* (`arXiv:2302.02115v4`), together with concrete Hilbert-space intended-domain
non-vacuity checks on $\mathbb{R}$ and $\ell^2(\mathbb{N}, \mathbb{R})$. All results are proved
under standard Lean axioms.

## Main declarations

- `model_convergence_result`: unified three-regime summary for $\lambda_k \equiv 1$ covering weak
  convergence and fast rates for $q + 1 < p \le 2$ (with $c > q(1 - q)$ if $p = 2$), critical
  $o$-rates and weighted summability for $p = q + 1$, and strong convergence with subcritical rates
  and weighted summability for $1 < p < q + 1$.
- `witness_real_indicatorIciOne`, `witness_lp2_indicatorIciOne`: concrete joint-hypothesis
  witnesses for the half-line indicator on $\mathbb{R}$ and the first-coordinate half-line
  indicator on the infinite-dimensional complete Hilbert space $\ell^2(\mathbb{N}, \mathbb{R})$.

## Source correspondence

- `\label{tmodel}`: `model_convergence_result`.

## Formalization Notes

None (see `README.md#formalization-notes` for a non-substantive typographical note at `main.tex:218`
where
`-\frac{c}{k^p}` omits the $x_k$ vector factor printed in `\label{algo}` and `\label{formx}`).
-/

public section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2302_02115

/-! ### 1. Unified unit-stepsize model theorem -/

section ModelTheorem

/-- Unified three-regime convergence result for the (PIATR) algorithm with constant unit
stepsize ($\lambda_k \equiv 1$, $\delta = 0$) and $0 < q < 1$, $\alpha, c > 0$: weak convergence
and fast rates when $q + 1 < p \le 2$ (with $c > q(1 - q)$ if $p = 2$), critical $o$-rates and
weighted summability when $p = q + 1$, and strong convergence to the minimal-norm minimizer with
subcritical rates when $1 < p < q + 1$. -/
theorem model_convergence_result
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → EReal} (hf_prop : VariationalAnalysis.IsProperPotential f)
    (hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2}) (hf_lsc : LowerSemicontinuous f)
    (hne : {x : H | IsMinOn f Set.univ x}.Nonempty) {α q c p : ℝ} (hα : 0 < α)
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (x₀ x₁ : H) :
    let x := piatrSeq f α q c p 1 0 x₀ x₁
    let u := sdiSubgrad f α q c p 1 0 x
    (q + 1 < p → p ≤ 2 → (p = 2 → q * (1 - q) < c) →
      (∃ xBar : H, IsMinOn f Set.univ xBar ∧
        Tendsto (fun k : ℕ ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xBar))) ∧
      (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-q - 1)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-(q + 1) / 2)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (q + 1) * ‖u k‖ ^ 2)) ∧
    (p = q + 1 → ∀ s : ℝ, 1 / 2 < s → s < (q + 1) / 2 →
      (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =o[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-2 * s)) ∧
      (fun k : ℕ ↦ x k - x (k - 1)) =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) ∧
      u =o[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-s)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - 1) * ((f (x k)).toReal - (⨅ z : H, f z).toReal)) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s - q) * ‖x k - x (k - 1)‖ ^ 2) ∧
      Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * s) * ‖u k‖ ^ 2)) ∧
    (1 < p → p < q + 1 →
      ∃ xStar : H, IsMinOn f Set.univ xStar ∧ (∀ y : H, IsMinOn f Set.univ y → ‖xStar‖ ≤ ‖y‖) ∧
        Tendsto x atTop (𝓝 xStar) ∧
        (p ≤ 2 * q →
          (fun k : ℕ ↦ ‖x k - x (k - 1)‖ ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (q - p - 1)) ∧
          (fun k : ℕ ↦ ‖u k‖ ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (q - p - 1)) ∧
          (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-p))) ∧
        (2 * q < p → p ≤ (3 * q + 1) / 2 →
          (fun k : ℕ ↦ ‖x k - x (k - 1)‖ ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-q - 1)) ∧
          (fun k : ℕ ↦ ‖u k‖ ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (-q - 1)) ∧
          (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-p))) ∧
        ((3 * q + 1) / 2 < p →
          (fun k : ℕ ↦ ‖x k - x (k - 1)‖ ^ 2) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (2 * p - 4 * q - 2)) ∧
          (fun k : ℕ ↦ ‖u k‖ ^ 2) =O[atTop] (fun k : ℕ ↦ (k : ℝ) ^ (2 * p - 4 * q - 2)) ∧
          (p < (4 * q + 2) / 3 →
            (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
              (fun k : ℕ ↦ (k : ℝ) ^ (-p))) ∧
          ((4 * q + 2) / 3 ≤ p →
            (fun k : ℕ ↦ (f (x k)).toReal - (⨅ z : H, f z).toReal) =O[atTop]
              (fun k : ℕ ↦ (k : ℝ) ^ (2 * p - 4 * q - 2)))) ∧
        (2 * q < p →
          Summable (fun k : ℕ ↦ (k : ℝ) ^ (2 * q) * ‖u k‖ ^ 2) ∧
          Summable (fun k : ℕ ↦ (k : ℝ) ^ q * ‖x (k + 1) - x k‖ ^ 2))) := by
  intro x u
  refine ⟨fun hqp hp2 hp2c ↦ ?_, fun hcrit s hs0 hs1 ↦ ?_, fun hp1 hpq ↦ ?_⟩
  · have hw := weak_convergence_algorithm hf_prop hf_conv hf_lsc hne hc zero_lt_one
      (Or.inl ⟨hα, le_rfl, hq0, hq1, hqp, hp2, hp2c⟩) x₀ x₁
    have hc1 := convergence_algorithm_part_one hf_prop hf_conv hf_lsc hne hc zero_lt_one
      (Or.inl ⟨hα, le_rfl, hq0, hq1, hqp, hp2, hp2c⟩) x₀ x₁
    simp only [sub_zero, add_zero, mul_zero] at hc1
    exact ⟨hw, hc1.1, hc1.2.1, hc1.2.2.1, hc1.2.2.2.1, hc1.2.2.2.2.1, hc1.2.2.2.2.2⟩
  · have hc2 := convergence_algorithm_part_two hf_prop hf_conv hf_lsc hne hc zero_lt_one
      (Or.inl ⟨hα, le_rfl, hq0, hq1, hcrit.ge⟩) x₀ x₁ hs0 hs1
    simp only [sub_zero, add_zero, mul_zero] at hc2
    exact ⟨hc2.1, hc2.2.1, hc2.2.2.1, hc2.2.2.2.1, hc2.2.2.2.2.1, hc2.2.2.2.2.2⟩
  · obtain ⟨xStar, hxStar_min, hxStar_norm, h1, h2, h3⟩ :=
      strong_convergence_unit_step hf_prop hf_conv hf_lsc hne hα hq0 hq1 hc hp1 hpq x₀ x₁
    have htend : Tendsto x atTop (𝓝 xStar) := by
      rcases le_or_gt p (2 * q) with hp_le | hp_gt
      · exact (h1 hp_le).2.1
      · rcases le_or_gt p ((3 * q + 1) / 2) with hp_le2 | hp_gt2
        · exact (h2 hp_gt hp_le2).2.1
        · exact (h3 hp_gt2).2.1
    refine ⟨xStar, hxStar_min, hxStar_norm, htend,
      fun hle ↦ ⟨(h1 hle).2.2.1, (h1 hle).2.2.2.1, (h1 hle).2.2.2.2⟩,
      fun hgt hle ↦ ⟨(h2 hgt hle).2.2.2.1, (h2 hgt hle).2.2.2.2.1, (h2 hgt hle).2.2.2.2.2.1⟩,
      fun hgt ↦ ⟨(h3 hgt).2.2.2.1, (h3 hgt).2.2.2.2.1, (h3 hgt).2.2.2.2.2.1,
        (h3 hgt).2.2.2.2.2.2.1⟩, fun h2qp ↦ ?_⟩
    rcases le_or_gt p ((3 * q + 1) / 2) with hp_le | hp_gt
    · exact ⟨(h2 h2qp hp_le).2.2.2.2.2.2.2.1, (h2 h2qp hp_le).2.2.2.2.2.2.2.2⟩
    · exact ⟨(h3 hp_gt).2.2.2.2.2.2.2.2.1, (h3 hp_gt).2.2.2.2.2.2.2.2.2⟩

end ModelTheorem

/-! ### 2. Concrete Hilbert-space intended-domain non-vacuity checks -/

section NonVacuityWitnesses

/-- Concrete intended-domain witness on $\mathbb{R}$ for the nonsmooth half-line indicator
`VariationalAnalysis.indicatorIciOne` (with non-singleton minimizer set $[1, \infty)$ and
minimal-norm minimizer $1$): all hypotheses of `model_convergence_result` and
`strong_convergence_unit_step` are jointly satisfied at $\alpha = 1$, $q = 1/2$, $c = 1$, $p = 5/4$,
$x_0 = 2$, $x_1 = 3$, yielding strong convergence $x_n \to 1$. -/
theorem witness_real_indicatorIciOne :
    Tendsto (piatrSeq VariationalAnalysis.indicatorIciOne 1 (1 / 2) 1 (5 / 4) 1 0 (2 : ℝ) 3)
      atTop (𝓝 (1 : ℝ)) := by
  have h1_min : IsMinOn VariationalAnalysis.indicatorIciOne Set.univ (1 : ℝ) :=
    VariationalAnalysis.isMinOn_indicator_Ici_one_iff.mpr le_rfl
  have hne : {x : ℝ | IsMinOn VariationalAnalysis.indicatorIciOne Set.univ x}.Nonempty :=
    ⟨1, h1_min⟩
  have h1_norm : ∀ y : ℝ, IsMinOn VariationalAnalysis.indicatorIciOne Set.univ y →
      ‖(1 : ℝ)‖ ≤ ‖y‖ := fun y hy ↦ by
    have hy1 := VariationalAnalysis.isMinOn_indicator_Ici_one_iff.mp hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos zero_lt_one,
      abs_of_pos (lt_of_lt_of_le zero_lt_one hy1)]; exact hy1
  obtain ⟨xStar, hxStar_min, hxStar_norm, hlim, _⟩ := (model_convergence_result
    VariationalAnalysis.isProperPotential_indicator_Ici_one
    VariationalAnalysis.convex_epigraph_indicator_Ici_one
    VariationalAnalysis.lowerSemicontinuous_indicator_Ici_one hne (α := 1) (q := 1 / 2)
    (c := 1) (p := 5 / 4) zero_lt_one (by norm_num) (by norm_num) zero_lt_one
    (2 : ℝ) 3).2.2 (by norm_num) (by norm_num)
  obtain ⟨_, _, hz_uniq⟩ := VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal
    VariationalAnalysis.convex_epigraph_indicator_Ici_one
    VariationalAnalysis.lowerSemicontinuous_indicator_Ici_one hne
  rwa [(hz_uniq xStar ⟨hxStar_min, hxStar_norm⟩).trans (hz_uniq 1 ⟨h1_min, h1_norm⟩).symm] at hlim

/-- Concrete intended-domain witness on the infinite-dimensional complete Hilbert space
$\ell^2(\mathbb{N}, \mathbb{R})$ for the nonsmooth first-coordinate half-line indicator
$x \mapsto \iota_{[1, \infty)}(x_0)$ (with non-singleton minimizer set $\{x \mid 1 \le x_0\}$ and
minimal-norm minimizer $e_0 = \mathrm{single}_0(1)$): all hypotheses of
`model_convergence_result` and `strong_convergence_unit_step` are jointly satisfied at $\alpha = 1$,
$q = 1/2$, $c = 1$, $p = 5/4$, $x_0 = 2 e_0$, $x_1 = 3 e_0$, yielding strong convergence
$x_n \to e_0$. -/
theorem witness_lp2_indicatorIciOne :
    let H := lp (fun _ : ℕ ↦ ℝ) 2
    let f : H → EReal := fun x ↦ VariationalAnalysis.indicatorIciOne (x 0)
    let e0 : H := lp.single 2 0 (1 : ℝ)
    Tendsto (piatrSeq f 1 (1 / 2) 1 (5 / 4) 1 0 ((2 : ℝ) • e0) ((3 : ℝ) • e0))
      atTop (𝓝 e0) := by
  intro H f e0
  have hf_prop : VariationalAnalysis.IsProperPotential f := by
    refine ⟨fun z ↦ VariationalAnalysis.isProperPotential_indicator_Ici_one.ne_bot (z 0), e0, ?_⟩
    classical
    simp only [f, e0, lp.single_apply, Pi.single_eq_same,
      VariationalAnalysis.indicatorIciOne_apply, le_refl, ↓reduceIte]
    exact EReal.coe_ne_top 0
  have hf_conv : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
    classical
    have h_eq : {p : H × ℝ | f p.1 ≤ p.2} = {p : H × ℝ | 1 ≤ p.1 0 ∧ 0 ≤ p.2} := by
      ext ⟨x, r⟩; simp only [mem_ofPred_eq, f, VariationalAnalysis.indicatorIciOne_apply]
      by_cases hx : 1 ≤ x 0 <;> simp [hx]
    rw [h_eq]; intro ⟨x, r⟩ hx ⟨y, s⟩ hy a b ha hb hab
    exact ⟨by change 1 ≤ a * x 0 + b * y 0; nlinarith [hx.1, hy.1],
      by change 0 ≤ a * r + b * s; nlinarith [hx.2, hy.2]⟩
  have hf_lsc : LowerSemicontinuous f :=
    VariationalAnalysis.lowerSemicontinuous_indicator_Ici_one.comp
      (lp.lipschitzWith_one_eval 2 0).continuous
  have hmin_iff : ∀ x : H, IsMinOn f Set.univ x ↔ 1 ≤ x 0 := fun x ↦ by
    classical
    rw [isMinOn_univ_iff]; refine ⟨fun h ↦ ?_, fun hx z ↦ ?_⟩
    · by_contra hlt; have h0 := h e0
      simp only [f, e0, lp.single_apply, Pi.single_eq_same,
        VariationalAnalysis.indicatorIciOne_apply, hlt, ↓reduceIte, le_refl] at h0
      exact top_le_iff.mp h0 |> absurd <| EReal.coe_ne_top 0
    · by_cases hz : 1 ≤ z 0 <;> simp [f, VariationalAnalysis.indicatorIciOne_apply, hx, hz]
  have he0_min : IsMinOn f Set.univ e0 := (hmin_iff e0).mpr (by
    simp only [e0, lp.single_apply, Pi.single_eq_same, le_refl])
  have hne : {x : H | IsMinOn f Set.univ x}.Nonempty := ⟨e0, he0_min⟩
  have he0_norm : ∀ y : H, IsMinOn f Set.univ y → ‖e0‖ ≤ ‖y‖ := fun y hy ↦ by
    have hnorm_e0 : ‖e0‖ = 1 := by
      dsimp only [e0]; rw [lp.norm_single (by simp : (0 : ℝ≥0∞) < 2), norm_one]
    have hy_le := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) y 0
    have hy0 : 1 ≤ y 0 := (hmin_iff y).mp hy
    rw [Real.norm_of_nonneg (zero_le_one.trans hy0)] at hy_le
    rw [hnorm_e0]; linarith
  obtain ⟨xStar, hxStar_min, hxStar_norm, hlim, _⟩ := (model_convergence_result hf_prop hf_conv
    hf_lsc hne (α := 1) (q := 1 / 2) (c := 1) (p := 5 / 4) zero_lt_one (by norm_num) (by norm_num)
    zero_lt_one ((2 : ℝ) • e0) ((3 : ℝ) • e0)).2.2 (by norm_num) (by norm_num)
  obtain ⟨_, _, hz_uniq⟩ :=
    VariationalAnalysis.existsUnique_minNorm_isMinOn_ereal hf_conv hf_lsc hne
  rwa [(hz_uniq xStar ⟨hxStar_min, hxStar_norm⟩).trans (hz_uniq e0 ⟨he0_min, he0_norm⟩).symm] at
    hlim

end NonVacuityWitnesses

end Papers.arxiv_2302_02115

end
