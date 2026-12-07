module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anouar Bahrouni, Hlel Missaoui, Hichem
   Ounaies, "On the fractional Musielak-Sobolev spaces in R d : Embedding results &
   applications", arXiv:2302.09073, https://arxiv.org/abs/2302.09073, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128284. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09073.CompactEmbedding

import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Section 7 (Part 1): Variable-Exponent Kernels, Weak Solutions, and `C¹` Energy Calculus

Formalizes the first half of Section 7 (`main.tex:385-395`, `1223-1242`) of
Bahrouni--Missaoui--Ounaies (`arXiv:2302.09073v1`):

* Variable-exponent power densities and $N$-functions `varPowerDensity`, `varPowerNFunction`,
  conjugate exponent `conjExpVar` (`(B)`, `main.tex:393`), and exponent hypotheses
  `AssumesProblemExponents` (`main.tex:389`).
* Subcritical embedding `problemSubcriticalEmbeddingCLM`
  (`\mathbb{E} →L[ℝ] L^{\delta(\cdot)p(\cdot)}`) and weighted `withDensity` operators
  `weightPosCLM`, `weightNegCLM`.
* Weak solution predicate `IsWeakSolution` (`Definition @ main.tex:1224-1229`, `(7.1)`).
* Energy functional `energyFunctional` (`(7.2)`, `main.tex:1232-1234`), Fréchet derivative
  `energyFDeriv` (`(7.3)`, `main.tex:1236-1239`), `hasFDerivAt_energyFunctional`, global
  `C¹` smoothness `contDiff_one_energyFunctional`, and critical-point equivalence
  `fderiv_energyFunctional_eq_zero_iff` (`main.tex:1241`).

## Formalization Notes

* `main.tex:389` writes `\delta^+ p^+ \le g^-_*`; at equality `\delta^+ p^+ = g^-_*`, essential
  slow growth `\widehat{A}_x \prec\prec \widehat{G}_x^*` fails
  (`thmv_critical_exponent_not_slow_growth`), blocking a direct appeal to compact embedding
  `Theorem 1.3` on `L^{\delta(\cdot)p(\cdot)}`. However, `varPowerNFunction (\delta * p)` still
  satisfies uniform pointwise domination by `\widehat{G}_x + \widehat{G}_x^*`
  (`varPower_q_pointwise_dom`), so `problemSubcriticalEmbeddingCLM` and all of Section 7
  (`C¹` calculus, `Lemma 7.4`, `Lemma 7.5`, and `Theorem 1.6`) hold at the stated non-strict
  bound `\delta^+ p^+ \le g^-_*`.
-/

namespace Papers.arxiv_2302_09073

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

noncomputable section
public section

/-! ### 1. Variable-exponent kernels, exponents, and weighted `withDensity` operators -/

/-- Variable-exponent Hölder conjugate `\delta'(x) = \delta(x) / (\delta(x) - 1)`
(`(B)`, `main.tex:393`). -/
@[expose]
def conjExpVar {X : Type*} (δ : X → ℝ) (x : X) : ℝ :=
  δ x / (δ x - 1)

theorem conjExpVar_apply {X : Type*} (δ : X → ℝ) (x : X) :
    conjExpVar δ x = δ x / (δ x - 1) := rfl

/-- Variable-exponent radial density `t ↦ t ^ (r x - 2)` generating `|t| ^ (r x) / r x`. -/
abbrev varPowerDensity {X : Type*} (r : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  t ^ (r x - 2)

/-- Variable-exponent generalized $N$-function `\widehat{B}_x(t) = |t| ^ (r x) / r x`
(`main.tex:1247`), defined via `genNFunctionOfDensity (varPowerDensity r)`. -/
abbrev varPowerNFunction {X : Type*} (r : X → ℝ) : X → ℝ → ℝ :=
  genNFunctionOfDensity (varPowerDensity r)

theorem varPowerNFunction_apply {X : Type*} (r : X → ℝ) {x : X} (hr : 1 < r x) (t : ℝ) :
    varPowerNFunction r x t = |t| ^ r x / r x := by
  rw [varPowerNFunction, genNFunctionOfDensity_apply]
  exact nFunctionOfDensity_rpow_sub_two hr t

theorem genFlux_varPowerDensity {X : Type*} (r : X → ℝ) (x : X) (t : ℝ) :
    genFlux (varPowerDensity r) x t = |t| ^ (r x - 2) * t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.2 ht
    have h1 := genFlux_neg (varPowerDensity r) x (-t)
    rw [neg_neg, genFlux_of_pos _ _ hpos] at h1
    rw [h1, varPowerDensity, abs_of_neg ht]
    ring
  · simp
  · rw [genFlux_of_pos _ _ ht, varPowerDensity, abs_of_pos ht, mul_comm]

theorem genFlux_weightedDiagDensity_apply {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℝ)
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    genFlux (weightedDiagDensity V a) x t = V x * twoPointFlux a x x t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hpos : 0 < -t := neg_pos.2 ht
    have h1 := genFlux_neg (weightedDiagDensity V a) x (-t)
    have h2 := twoPointFlux_neg a x x (-t)
    rw [neg_neg, genFlux_of_pos _ _ hpos] at h1
    rw [neg_neg, twoPointFlux_of_pos _ _ _ hpos] at h2
    rw [h1, h2, weightedDiagDensity_apply, diagTrace_apply]
    ring
  · simp
  · rw [genFlux_of_pos _ _ ht, twoPointFlux_of_pos _ _ _ ht, weightedDiagDensity_apply,
      diagTrace_apply]
    ring

/-- Variable-exponent standing hypotheses for Problem `(\mathcal{P})` (`main.tex:389`):
`1 < p^- ≤ p^+ < g^- ≤ g^+ ≤ δ^- p^- ≤ δ(x) p(x) ≤ δ^+ p^+ ≤ g^-_*` and `1 < δ^- ≤ δ(x) ≤ δ^+`. -/
structure AssumesProblemExponents {d : ℕ} (s gMinus gPlus : ℝ)
    (p δ : EuclideanSpace ℝ (Fin d) → ℝ) (pMinus pPlus δMinus δPlus : ℝ) : Prop where
  hp_meas : Measurable p
  hδ_meas : Measurable δ
  hp_lo : 1 < pMinus
  hp_le : pMinus ≤ pPlus
  hp_lt_g : pPlus < gMinus
  hδ_lo : 1 < δMinus
  hδ_le : δMinus ≤ δPlus
  hg_le_δp : gPlus ≤ δMinus * pMinus
  hδp_le_crit : δPlus * pPlus ≤ fracSobolevConjugateExp d s gMinus
  hp_bd : ∀ x, pMinus ≤ p x ∧ p x ≤ pPlus
  hδ_bd : ∀ x, δMinus ≤ δ x ∧ δ x ≤ δPlus

namespace AssumesProblemExponents

section Props
variable {d : ℕ} {s gMinus gPlus : ℝ} {p δ : EuclideanSpace ℝ (Fin d) → ℝ}
  {pMinus pPlus δMinus δPlus : ℝ}
  (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)

include hexp

theorem hp_pos : 0 < pMinus := zero_lt_one.trans hexp.hp_lo
theorem hpPlus_pos : 0 < pPlus := hexp.hp_pos.trans_le hexp.hp_le
theorem hδ_pos : 0 < δMinus := zero_lt_one.trans hexp.hδ_lo
theorem hδPlus_pos : 0 < δPlus := hexp.hδ_pos.trans_le hexp.hδ_le

theorem hp_gt_one (x : EuclideanSpace ℝ (Fin d)) : 1 < p x :=
  hexp.hp_lo.trans_le (hexp.hp_bd x).1

theorem hδ_gt_one (x : EuclideanSpace ℝ (Fin d)) : 1 < δ x :=
  hexp.hδ_lo.trans_le (hexp.hδ_bd x).1

theorem hq_lo : 1 < δMinus * pMinus :=
  one_lt_mul_of_lt_of_le hexp.hδ_lo hexp.hp_lo.le

theorem hq_le : δMinus * pMinus ≤ δPlus * pPlus :=
  mul_le_mul hexp.hδ_le hexp.hp_le hexp.hp_pos.le hexp.hδPlus_pos.le

theorem hq_bd (x : EuclideanSpace ℝ (Fin d)) :
    δMinus * pMinus ≤ δ x * p x ∧ δ x * p x ≤ δPlus * pPlus :=
  ⟨mul_le_mul (hexp.hδ_bd x).1 (hexp.hp_bd x).1 hexp.hp_pos.le
      (zero_lt_one.trans (hexp.hδ_gt_one x)).le,
   mul_le_mul (hexp.hδ_bd x).2 (hexp.hp_bd x).2
      (zero_lt_one.trans (hexp.hp_gt_one x)).le hexp.hδPlus_pos.le⟩

theorem hq_gt_one (x : EuclideanSpace ℝ (Fin d)) : 1 < δ x * p x :=
  hexp.hq_lo.trans_le (hexp.hq_bd x).1

theorem conjExpVar_meas : Measurable (conjExpVar δ) :=
  hexp.hδ_meas.div (hexp.hδ_meas.sub_const 1)

theorem conjExpVar_lo : 1 < δPlus / (δPlus - 1) := by
  have h1 : 0 < δPlus - 1 := sub_pos.2 (hexp.hδ_lo.trans_le hexp.hδ_le)
  exact (one_lt_div h1).2 (by linarith)

theorem conjExpVar_le : δPlus / (δPlus - 1) ≤ δMinus / (δMinus - 1) := by
  have h1 : 0 < δMinus - 1 := sub_pos.2 hexp.hδ_lo
  have h2 : 0 < δPlus - 1 := sub_pos.2 (hexp.hδ_lo.trans_le hexp.hδ_le)
  rw [div_le_div_iff₀ h2 h1]
  nlinarith [hexp.hδ_le]

theorem conjExpVar_bd (x : EuclideanSpace ℝ (Fin d)) :
    δPlus / (δPlus - 1) ≤ conjExpVar δ x ∧ conjExpVar δ x ≤ δMinus / (δMinus - 1) := by
  obtain ⟨hlo, hhi⟩ := hexp.hδ_bd x
  have hx1 : 0 < δ x - 1 := sub_pos.2 (hexp.hδ_lo.trans_le hlo)
  have hm1 : 0 < δMinus - 1 := sub_pos.2 hexp.hδ_lo
  have hp1 : 0 < δPlus - 1 := sub_pos.2 (hexp.hδ_lo.trans_le hexp.hδ_le)
  dsimp [conjExpVar]
  exact ⟨by rw [div_le_div_iff₀ hp1 hx1]; nlinarith,
    by rw [div_le_div_iff₀ hx1 hm1]; nlinarith⟩

theorem conjExpVar_gt_one (x : EuclideanSpace ℝ (Fin d)) : 1 < conjExpVar δ x :=
  hexp.conjExpVar_lo.trans_le (hexp.conjExpVar_bd x).1

theorem density_p :
    IsGenNFunctionDensity (varPowerDensity p) ∧
      HasUniformSimonenkoBoundsOn Set.univ (varPowerDensity p) (varPowerNFunction p) pMinus pPlus :=
  let h := isGenNFunctionDensity_rpow_var hexp.hp_lo hexp.hp_meas hexp.hp_bd
  ⟨h.1, h.2.1⟩

theorem density_q :
    IsGenNFunctionDensity (varPowerDensity fun x ↦ δ x * p x) ∧
      HasUniformSimonenkoBoundsOn Set.univ (varPowerDensity fun x ↦ δ x * p x)
        (varPowerNFunction fun x ↦ δ x * p x) (δMinus * pMinus) (δPlus * pPlus) :=
  let h := isGenNFunctionDensity_rpow_var hexp.hq_lo (hexp.hδ_meas.mul hexp.hp_meas) hexp.hq_bd
  ⟨h.1, h.2.1⟩

theorem density_conj :
    IsGenNFunctionDensity (varPowerDensity (conjExpVar δ)) ∧
      HasUniformSimonenkoBoundsOn Set.univ (varPowerDensity (conjExpVar δ))
        (varPowerNFunction (conjExpVar δ)) (δPlus / (δPlus - 1)) (δMinus / (δMinus - 1)) :=
  let h := isGenNFunctionDensity_rpow_var hexp.conjExpVar_lo hexp.conjExpVar_meas hexp.conjExpVar_bd
  ⟨h.1, h.2.1⟩

end Props
end AssumesProblemExponents

/-- Uniform pointwise domination
`(δ(x) p(x))⁻¹ |t|^{δ(x) p(x)} ≤ K (\widehat{G}_x(t) + \widehat{G}_x^*(t))` under
`AssumesProblemExponents` (`δ^+ p^+ ≤ g^-_*`), yielding the continuous embedding
`\mathbb{E} →L[ℝ] L^{δ(·)p(·)}(ℝ^d)` even at the critical endpoint `δ^+ p^+ = g^-_*`. -/
theorem varPower_q_pointwise_dom {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus) :
    ∃ K : ℝ, 0 < K ∧ ∀ x t,
      varPowerNFunction (fun y ↦ δ y * p y) x t ≤
        K * (diagTrace (twoPointNFunctionOfDensity a) x t +
          fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t) := by
  let q := fun y ↦ δ y * p y
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hbG : UniformUnitBoundsOn Set.univ (diagTrace (twoPointNFunctionOfDensity a)) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x _ ↦ hbf_bd x (mem_univ x) x (mem_univ x)⟩
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hb_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate_unitBoundsOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hbG
  have hΦstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hgs_le : fracSobolevConjugateExp d s gMinus ≤ fracSobolevConjugateExp d s gPlus :=
    fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let c_star : ℝ :=
    let b_s := fracSobolevConjugateExp d s gPlus * max 1 (C₁⁻¹ ^ (1 / gMinus))
    min 1 (b_s ^ (-fracSobolevConjugateExp d s gPlus))
  have hc_star_pos : 0 < c_star := hb_star.1
  refine ⟨max C₁⁻¹ c_star⁻¹, lt_of_lt_of_le (inv_pos.2 hC₁) (le_max_left _ _), fun x t ↦ ?_⟩
  have hqx_gt1 : 1 < q x := hexp.hq_gt_one x
  have hqx_le_gstar : q x ≤ fracSobolevConjugateExp d s gMinus :=
    (hexp.hq_bd x).2.trans hexp.hδp_le_crit
  have hGx_nn : 0 ≤ diagTrace (twoPointNFunctionOfDensity a) x t :=
    (h.isGenNFunction_univ.diagTrace.isNFunction x).nonneg t
  have hSx_nn : 0 ≤ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t :=
    (hΦstar.isNFunction x).nonneg t
  rw [varPowerNFunction_apply q hqx_gt1]
  have hdiv : |t| ^ q x / q x ≤ |t| ^ q x :=
    div_le_self (Real.rpow_nonneg (abs_nonneg t) _) hqx_gt1.le
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have hGlow := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
      h.isGenNFunction_univ.diagTrace hbG (mem_univ x) t).1
    rw [simonenkoLower_of_le_one h.hg_pos h.hg_le (abs_nonneg t) ht1] at hGlow
    have hpow : |t| ^ q x ≤ |t| ^ gPlus :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht1 h.hgPlus_pos.le
        (hexp.hg_le_δp.trans (hexp.hq_bd x).1)
    have h1 : |t| ^ q x ≤ C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x t :=
      hpow.trans (by
        calc |t| ^ gPlus = C₁⁻¹ * (C₁ * |t| ^ gPlus) := by rw [inv_mul_cancel_left₀ hC₁.ne']
          _ ≤ C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x t :=
              mul_le_mul_of_nonneg_left hGlow (inv_nonneg.2 hC₁.le))
    calc |t| ^ q x / q x ≤ |t| ^ q x := hdiv
      _ ≤ C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x t := h1
      _ ≤ max C₁⁻¹ c_star⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x t :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hGx_nn
      _ ≤ max C₁⁻¹ c_star⁻¹ * (diagTrace (twoPointNFunctionOfDensity a) x t +
            fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hSx_nn) (by positivity)
  · have hSlow := (hsc_star.sandwich_of_unitBounds hΦstar hb_star (mem_univ x) t).1
    rw [simonenkoLower_of_one_le hgs_le ht1.le] at hSlow
    have hpow : |t| ^ q x ≤ |t| ^ fracSobolevConjugateExp d s gMinus :=
      Real.rpow_le_rpow_of_exponent_le ht1.le hqx_le_gstar
    have h1 : |t| ^ q x ≤
        c_star⁻¹ * fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t :=
      hpow.trans (by
        calc |t| ^ fracSobolevConjugateExp d s gMinus
            = c_star⁻¹ * (c_star * |t| ^ fracSobolevConjugateExp d s gMinus) := by
              rw [inv_mul_cancel_left₀ hc_star_pos.ne']
          _ ≤ c_star⁻¹ * fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t :=
              mul_le_mul_of_nonneg_left hSlow (inv_nonneg.2 hc_star_pos.le))
    calc |t| ^ q x / q x ≤ |t| ^ q x := hdiv
      _ ≤ c_star⁻¹ * fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t := h1
      _ ≤ max C₁⁻¹ c_star⁻¹ *
            fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hSx_nn
      _ ≤ max C₁⁻¹ c_star⁻¹ * (diagTrace (twoPointNFunctionOfDensity a) x t +
            fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hGx_nn) (by positivity)

theorem varPower_q_subcritical_props {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ : ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    (hδp_lt : δPlus * pPlus < fracSobolevConjugateExp d s gMinus) :
    let q := fun x ↦ δ x * p x
    AssumesCA Set.univ (varPowerDensity q) (δMinus * pMinus) (δPlus * pPlus) ∧
      UniformUnitBoundsOn Set.univ (varPowerNFunction q)
        (δPlus * pPlus)⁻¹ (δMinus * pMinus)⁻¹ ∧
      EssentialSlowGrowthOn Set.univ (varPowerNFunction q) (fun x ↦
        fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) ∧
      (AssumesG1 Set.univ (varPowerNFunction q)
          (diagTrace (twoPointNFunctionOfDensity a)) ∨
        ∃ a_exp : ℝ, AssumesG2 Set.univ (varPowerNFunction q)
          (diagTrace (twoPointNFunctionOfDensity a))
          (fun x ↦ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x))
          a_exp) := by
  intro q
  obtain ⟨hd_q, hsim_q⟩ := hexp.density_q
  have hq_pos : 0 < δMinus * pMinus := zero_lt_one.trans hexp.hq_lo
  have hqP_pos : 0 < δPlus * pPlus := hq_pos.trans_le hexp.hq_le
  have hca_q : AssumesCA Set.univ (varPowerDensity q) (δMinus * pMinus) (δPlus * pPlus) :=
    ⟨hexp.hq_lo, hexp.hq_le, fun t ht ↦ hd_q.measurable_eval ht, fun x hx ↦
      ⟨hd_q.isNFunctionDensity x, (isGenNFunctionDensity_iff.1 hd_q).2 x |>.2, hsim_q x hx⟩⟩
  have hbf_q : UniformUnitBoundsOn Set.univ (varPowerNFunction q)
      (δPlus * pPlus)⁻¹ (δMinus * pMinus)⁻¹ := by
    refine uniformUnitBoundsOn_iff.2 ⟨inv_pos.2 hqP_pos,
      (inv_le_inv₀ hqP_pos hq_pos).2 hexp.hq_le, fun x _ ↦ ?_⟩
    rw [varPowerNFunction_apply q (hexp.hq_gt_one x), abs_one, Real.one_rpow, one_div]
    have hqx_pos : 0 < q x := hq_pos.trans_le (hexp.hq_bd x).1
    exact ⟨(inv_le_inv₀ hqP_pos hqx_pos).2 (hexp.hq_bd x).2,
      (inv_le_inv₀ hqx_pos hq_pos).2 (hexp.hq_bd x).1⟩
  have hsc_q := hasScalingBounds_of_assumesCA hca_q
  obtain ⟨hC₁, hC₁₂, hbf_bd⟩ := assumesBf_iff.1 hbf
  have hbG : UniformUnitBoundsOn Set.univ (diagTrace (twoPointNFunctionOfDensity a)) C₁ C₂ :=
    uniformUnitBoundsOn_iff.2 ⟨hC₁, hC₁₂, fun x _ ↦ hbf_bd x (mem_univ x) x (mem_univ x)⟩
  have hsc_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi
  have hb_star := h.hasUniformScalingBounds_univ.diagTrace_univ.fracSobolevConjugate_unitBoundsOn
    h.hd_pos h.hs0 h.isGenNFunction_univ.diagTrace h.hg_pos h.hg_le hs_hi hbG
  have hΦstar := isGenNFunction_fracConjugate_univ h hs_hi
  have hgs_pos : 0 < fracSobolevConjugateExp d s gMinus :=
    fracSobolevConjugateExp_pos h.hs0 h.hg_pos h.hs_lo
  have hgs_le : fracSobolevConjugateExp d s gMinus ≤ fracSobolevConjugateExp d s gPlus :=
    fracSobolevConjugateExp_mono h.hs0 h.hg_pos h.hg_le hs_hi
  let c_star : ℝ :=
    let b_s := fracSobolevConjugateExp d s gPlus * max 1 (C₁⁻¹ ^ (1 / gMinus))
    min 1 (b_s ^ (-fracSobolevConjugateExp d s gPlus))
  have hc_star_pos : 0 < c_star := hb_star.1
  let K₁ : ℝ := max 1 (c_star ^ (-1 / fracSobolevConjugateExp d s gMinus))
  have hK₁_ge1 : 1 ≤ K₁ := le_max_left _ _
  have hsg_q : EssentialSlowGrowthOn Set.univ (varPowerNFunction q) (fun x ↦
      fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x)) := by
    refine essentialSlowGrowthOn_of_upperScaling_lt_rpow hd_q.isGenNFunction hq_pos hexp.hq_le
      hsc_q hbf_q hK₁_ge1 hδp_lt fun x hx t ht ↦ ?_
    have ht1 : 1 ≤ |t| := hK₁_ge1.trans ht
    have hlow := (hsc_star.sandwich_of_unitBounds hΦstar hb_star hx t).1
    rw [simonenkoLower_of_one_le hgs_le ht1] at hlow
    have hK₁_pos : 0 < K₁ := zero_lt_one.trans_le hK₁_ge1
    have hK_pow : K₁ ^ (-fracSobolevConjugateExp d s gMinus) ≤ c_star := by
      have hle : c_star ^ (-1 / fracSobolevConjugateExp d s gMinus) ≤ K₁ := le_max_right _ _
      have hr := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hc_star_pos _) hle
        (neg_nonpos.2 hgs_pos.le)
      rwa [← Real.rpow_mul hc_star_pos.le, neg_div, neg_mul_neg,
        one_div_mul_cancel hgs_pos.ne', Real.rpow_one] at hr
    calc (|t| / K₁) ^ fracSobolevConjugateExp d s gMinus
        = K₁ ^ (-fracSobolevConjugateExp d s gMinus) * |t| ^ fracSobolevConjugateExp d s gMinus :=
          by
            rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.2 hK₁_pos.le) (abs_nonneg t),
              Real.inv_rpow hK₁_pos.le, ← Real.rpow_neg hK₁_pos.le]
      _ ≤ c_star * |t| ^ fracSobolevConjugateExp d s gMinus :=
          mul_le_mul_of_nonneg_right hK_pow (Real.rpow_nonneg (abs_nonneg t) _)
      _ ≤ fracSobolevConjugate d s (diagTrace (twoPointNFunctionOfDensity a) x) t := hlow
  have hg1_q : AssumesG1 Set.univ (varPowerNFunction q)
      (diagTrace (twoPointNFunctionOfDensity a)) := by
    refine ⟨C₁⁻¹, inv_nonneg.2 hC₁.le, 1, zero_lt_one, fun x hx t ht ↦ ?_⟩
    rw [varPowerNFunction_apply q (hexp.hq_gt_one x)]
    have hGlow := (h.hasUniformScalingBounds_univ.diagTrace_univ.sandwich_of_unitBounds
      h.isGenNFunction_univ.diagTrace hbG hx t).1
    rw [simonenkoLower_of_le_one h.hg_pos h.hg_le (abs_nonneg t) ht] at hGlow
    have hqx_ge1 : 1 ≤ q x := (hexp.hq_gt_one x).le
    have h1 : |t| ^ q x / q x ≤ |t| ^ q x := div_le_self (Real.rpow_nonneg (abs_nonneg t) _) hqx_ge1
    have h2 : |t| ^ q x ≤ |t| ^ gPlus :=
      Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg t) ht h.hgPlus_pos.le
        (hexp.hg_le_δp.trans (hexp.hq_bd x).1)
    calc |t| ^ q x / q x ≤ |t| ^ gPlus := h1.trans h2
      _ = C₁⁻¹ * (C₁ * |t| ^ gPlus) := by rw [inv_mul_cancel_left₀ hC₁.ne']
      _ ≤ C₁⁻¹ * diagTrace (twoPointNFunctionOfDensity a) x t :=
          mul_le_mul_of_nonneg_left hGlow (inv_nonneg.2 hC₁.le)
  exact ⟨hca_q, hbf_q, hsg_q, Or.inl hg1_q⟩

private lemma young_varPower_weight_le {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_nn : ∀ x, 0 ≤ w_wt x)
    (x : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    w_wt x * varPowerNFunction p x τ ≤
      varPowerNFunction (fun y ↦ δ y * p y) x τ +
        varPowerNFunction (conjExpVar δ) x (w_wt x) := by
  have hp1 : 1 < p x := hexp.hp_gt_one x
  have hp0 : 0 < p x := zero_lt_one.trans hp1
  have hd1 : 1 < δ x := hexp.hδ_gt_one x
  have hd0 : 0 < δ x := zero_lt_one.trans hd1
  have hq1 : 1 < δ x * p x := hexp.hq_gt_one x
  have hc1 : 1 < conjExpVar δ x := hexp.conjExpVar_gt_one x
  have hc0 : 0 < conjExpVar δ x := zero_lt_one.trans hc1
  rw [varPowerNFunction_apply p hp1, varPowerNFunction_apply (fun y ↦ δ y * p y) hq1,
    varPowerNFunction_apply (conjExpVar δ) hc1, abs_of_nonneg (hw_nn x)]
  let α : ℝ := (δ x)⁻¹
  let β : ℝ := (conjExpVar δ x)⁻¹
  have hα_nn : 0 ≤ α := inv_nonneg.2 hd0.le
  have hβ_nn : 0 ≤ β := inv_nonneg.2 hc0.le
  have hαβ : α + β = 1 := by
    dsimp [α, β, conjExpVar]
    have hsub : δ x - 1 ≠ 0 := (sub_pos.2 hd1).ne'
    field_simp [hd0.ne', hsub]
    ring
  let X : ℝ := |τ| ^ (δ x * p x)
  let Y : ℝ := w_wt x ^ conjExpVar δ x
  have hX_nn : 0 ≤ X := Real.rpow_nonneg (abs_nonneg τ) _
  have hY_nn : 0 ≤ Y := Real.rpow_nonneg (hw_nn x) _
  have hXα : X ^ α = |τ| ^ p x := by
    dsimp [X, α]
    rw [← Real.rpow_mul (abs_nonneg τ), mul_comm (δ x) (p x), mul_assoc,
      mul_inv_cancel₀ hd0.ne', mul_one]
  have hYβ : Y ^ β = w_wt x := by
    dsimp [Y, β]
    rw [← Real.rpow_mul (hw_nn x), mul_inv_cancel₀ hc0.ne', Real.rpow_one]
  have ham := Real.geom_mean_le_arith_mean2_weighted hα_nn hβ_nn hX_nn hY_nn hαβ
  rw [hXα, hYβ] at ham
  have hdiv := div_le_div_of_nonneg_right ham hp0.le
  have h1 : α * X / p x = |τ| ^ (δ x * p x) / (δ x * p x) := by
    dsimp [α, X]; rw [inv_mul_eq_div, div_div]
  have h2 : β * Y / p x ≤ w_wt x ^ conjExpVar δ x / conjExpVar δ x := by
    dsimp [β, Y]
    rw [inv_mul_eq_div]
    exact div_le_self (div_nonneg hY_nn hc0.le) hp1.le
  calc w_wt x * (|τ| ^ p x / p x)
      = |τ| ^ p x * w_wt x / p x := by ring
    _ ≤ (α * X + β * Y) / p x := hdiv
    _ = α * X / p x + β * Y / p x := add_div _ _ _
    _ ≤ |τ| ^ (δ x * p x) / (δ x * p x) + w_wt x ^ conjExpVar δ x / conjExpVar δ x :=
        add_le_add (le_of_eq h1) h2

private lemma mem_and_norm_weightedVarPower {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w_wt) (hw_nn : ∀ x, 0 ≤ w_wt x)
    (hw_int : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) volume)
    [hq_fact : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [hp_fact : Fact (IsGenNFunction (varPowerNFunction p))]
    (z : MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume) :
    let μ_wt := volume.withDensity fun x ↦ ENNReal.ofReal (w_wt x)
    let I_wt : ℝ := ∫ x, varPowerNFunction (conjExpVar δ) x ‖w_wt x‖ ∂volume
    MemGenMusielakOrlicz (varPowerNFunction p) z μ_wt ∧
      musielakLuxemburgNorm (varPowerNFunction p) z μ_wt ≤ (1 + I_wt) ^ (1 / pMinus) * ‖z‖ := by
  intro μ_wt I_wt
  have hI_nn : 0 ≤ I_wt := integral_nonneg fun x ↦
    (hexp.density_conj.1.isGenNFunction.isNFunction x).nonneg _
  let K_wt : ℝ := (1 + I_wt) ^ (1 / pMinus)
  have hK_ge1 : 1 ≤ K_wt := Real.one_le_rpow (by linarith) (one_div_pos.2 hexp.hp_pos).le
  have hK_pos : 0 < K_wt := zero_lt_one.trans_le hK_ge1
  have hsc_q := hasScalingBounds_of_assumesCA
    ⟨hexp.hq_lo, hexp.hq_le, fun t ht ↦ hexp.density_q.1.measurable_eval ht, fun x hx ↦
      ⟨hexp.density_q.1.isNFunctionDensity x,
        (isGenNFunctionDensity_iff.1 hexp.density_q.1).2 x |>.2, hexp.density_q.2 x hx⟩⟩
  have hz_ae_wt : AEStronglyMeasurable (⇑z) μ_wt :=
    (MusielakOrliczSpace.stronglyMeasurable z).aestronglyMeasurable
  rcases eq_or_ne z 0 with rfl | hz_ne
  · have hae0 : (⇑(0 : MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume))
        =ᵐ[μ_wt] 0 :=
      (withDensity_absolutelyContinuous volume _).ae_le MusielakOrliczSpace.coeFn_zero
    refine ⟨(MemGenMusielakOrlicz.zero hp_fact.out μ_wt).congr_ae hae0.symm, ?_⟩
    rw [norm_zero, mul_zero, musielakLuxemburgNorm_def,
      eMusielakLuxemburgNorm_congr_ae hae0, eMusielakLuxemburgNorm_zero hp_fact.out,
      ENNReal.toReal_zero]
  · have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz_ne
    let R : ℝ≥0 := ⟨K_wt * ‖z‖, mul_nonneg hK_pos.le hz_pos.le⟩
    have hR_pos : 0 < R := mul_pos hK_pos hz_pos
    have hR_coe : (R : ℝ) = K_wt * ‖z‖ := rfl
    have hmod_q1 : musielakIntegral (varPowerNFunction fun x ↦ δ x * p x)
        ((‖z‖⁻¹ : ℝ) • z) volume = 1 := by
      have := MusielakOrliczSpace.musielakIntegral_div_norm_eq_one hsc_q hz_ne
      refine (musielakIntegral_congr_norm_ae ?_).trans this
      filter_upwards [MusielakOrliczSpace.coeFn_smul ‖z‖⁻¹ z] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le),
        Real.norm_of_nonneg (div_nonneg (norm_nonneg (z x)) hz_pos.le), inv_mul_eq_div]
    have hq_int : Integrable
        (fun x ↦ varPowerNFunction (fun y ↦ δ y * p y) x (‖z x‖ / ‖z‖)) volume := by
      have hi := integrable_of_memGenMusielakOrlicz hq_fact.out hsc_q
        (MusielakOrliczSpace.memGenMusielakOrlicz ((‖z‖⁻¹ : ℝ) • z))
      refine hi.congr ?_
      filter_upwards [MusielakOrliczSpace.coeFn_smul ‖z‖⁻¹ z] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_eq_div]
    have hq_int_val : ∫ x, varPowerNFunction (fun y ↦ δ y * p y) x (‖z x‖ / ‖z‖) ∂volume = 1 := by
      rw [← hmod_q1, musielakIntegral_def]
      refine integral_congr_ae ?_
      filter_upwards [MusielakOrliczSpace.coeFn_smul ‖z‖⁻¹ z] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_eq_div]
    have hmod_le1 : ∫⁻ x, ENNReal.ofReal (varPowerNFunction p x (‖z x‖ / (R : ℝ))) ∂μ_wt ≤ 1 := by
      dsimp only [μ_wt]
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw_meas.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      let M_maj : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        (1 + I_wt)⁻¹ * (varPowerNFunction (fun y ↦ δ y * p y) x (‖z x‖ / ‖z‖) +
          varPowerNFunction (conjExpVar δ) x ‖w_wt x‖)
      have hM_int : Integrable M_maj volume := (hq_int.add hw_int).const_mul _
      have hM_nn : ∀ x, 0 ≤ M_maj x := fun x ↦ mul_nonneg (by positivity) (add_nonneg
        ((hq_fact.out.isNFunction x).nonneg _)
        ((hexp.density_conj.1.isGenNFunction.isNFunction x).nonneg _))
      have hpt : ∀ x, ENNReal.ofReal (w_wt x) *
          ENNReal.ofReal (varPowerNFunction p x (‖z x‖ / (R : ℝ))) ≤
          ENNReal.ofReal (M_maj x) := fun x ↦ by
        rw [← ENNReal.ofReal_mul (hw_nn x)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hp1 : 1 < p x := hexp.hp_gt_one x
        have hp0 : 0 < p x := zero_lt_one.trans hp1
        have hscale : varPowerNFunction p x (‖z x‖ / (K_wt * ‖z‖)) ≤
            (1 + I_wt)⁻¹ * varPowerNFunction p x (‖z x‖ / ‖z‖) := by
          rw [varPowerNFunction_apply p hp1, varPowerNFunction_apply p hp1,
            abs_of_nonneg (div_nonneg (norm_nonneg _) (mul_pos hK_pos hz_pos).le),
            abs_of_nonneg (div_nonneg (norm_nonneg _) hz_pos.le),
            show ‖z x‖ / (K_wt * ‖z‖) = K_wt⁻¹ * (‖z x‖ / ‖z‖) by ring,
            Real.mul_rpow (inv_nonneg.2 hK_pos.le) (div_nonneg (norm_nonneg _) hz_pos.le),
            mul_div_assoc]
          refine mul_le_mul_of_nonneg_right ?_
            (div_nonneg (Real.rpow_nonneg (div_nonneg (norm_nonneg _) hz_pos.le) _) hp0.le)
          have hinv_le1 : K_wt⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hK_ge1
          calc (K_wt⁻¹) ^ p x ≤ (K_wt⁻¹) ^ pMinus :=
                Real.rpow_le_rpow_of_exponent_ge' (inv_nonneg.2 hK_pos.le) hinv_le1
                  hexp.hp_pos.le (hexp.hp_bd x).1
            _ = (1 + I_wt)⁻¹ := by
                dsimp [K_wt]
                rw [Real.inv_rpow hK_pos.le, ← Real.rpow_mul (by linarith),
                  one_div_mul_cancel hexp.hp_pos.ne', Real.rpow_one]
        rw [hR_coe]
        calc w_wt x * varPowerNFunction p x (‖z x‖ / (K_wt * ‖z‖))
            ≤ w_wt x * ((1 + I_wt)⁻¹ * varPowerNFunction p x (‖z x‖ / ‖z‖)) :=
              mul_le_mul_of_nonneg_left hscale (hw_nn x)
          _ = (1 + I_wt)⁻¹ * (w_wt x * varPowerNFunction p x (‖z x‖ / ‖z‖)) := by ring
          _ ≤ M_maj x := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Real.norm_of_nonneg (hw_nn x)]
              exact young_varPower_weight_le hexp hw_nn x (‖z x‖ / ‖z‖)
      calc ∫⁻ x, (fun y ↦ ENNReal.ofReal (w_wt y)) x *
              ENNReal.ofReal (varPowerNFunction p x (‖z x‖ / (R : ℝ))) ∂volume
          ≤ ∫⁻ x, ENNReal.ofReal (M_maj x) ∂volume := lintegral_mono hpt
        _ = ENNReal.ofReal (∫ x, M_maj x ∂volume) :=
            (ofReal_integral_eq_lintegral_ofReal hM_int (Eventually.of_forall hM_nn)).symm
        _ = 1 := by
            have hM_def : M_maj = fun x ↦ (1 + I_wt)⁻¹ *
                (varPowerNFunction (fun y ↦ δ y * p y) x (‖z x‖ / ‖z‖) +
                  varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) := rfl
            rw [hM_def, integral_const_mul, integral_add hq_int hw_int, hq_int_val]
            change ENNReal.ofReal ((1 + I_wt)⁻¹ * (1 + I_wt)) = 1
            rw [inv_mul_cancel₀ (by linarith), ENNReal.ofReal_one]
    have hle_R : eMusielakLuxemburgNorm (varPowerNFunction p) z μ_wt ≤ (R : ℝ≥0∞) :=
      (eMusielakLuxemburgNorm_le_coe_iff hp_fact.out hz_ae_wt hR_pos).2 hmod_le1
    refine ⟨⟨hz_ae_wt, hle_R.trans_lt ENNReal.coe_lt_top⟩, ?_⟩
    rw [musielakLuxemburgNorm_def, ← hR_coe]
    simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle_R

/-- Continuous linear map `L^{δ(·)p(·)}(ℝ^d) →L[ℝ] L^{p(·)}(w_wt dx)` induced by a measurable
nonnegative weight `w_wt` with integrable `δ'(·)`-modular. -/
def weightedVarPowerCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w_wt) (hw_nn : ∀ x, 0 ≤ w_wt x)
    (hw_int : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) volume)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))] :
    MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume →L[ℝ]
      MusielakOrliczSpace ℝ (varPowerNFunction p)
        (volume.withDensity fun x ↦ ENNReal.ofReal (w_wt x)) :=
  let μ_wt := volume.withDensity fun x ↦ ENNReal.ofReal (w_wt x)
  let I_wt : ℝ := ∫ x, varPowerNFunction (conjExpVar δ) x ‖w_wt x‖ ∂volume
  let K_wt : ℝ := (1 + I_wt) ^ (1 / pMinus)
  let hmem := mem_and_norm_weightedVarPower hexp hw_meas hw_nn hw_int
  LinearMap.mkContinuous
    ({ toFun := fun z ↦ (hmem z).1.toMusielakOrliczSpace z
       map_add' := fun z₁ z₂ ↦ by
         apply MusielakOrliczSpace.ext
         have h_add : ⇑(z₁ + z₂) =ᵐ[μ_wt] ⇑z₁ + ⇑z₂ :=
           (withDensity_absolutelyContinuous volume _).ae_le (MusielakOrliczSpace.coeFn_add z₁ z₂)
         filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (z₁ + z₂)).1,
           h_add,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem z₁).1,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem z₂).1,
           MusielakOrliczSpace.coeFn_add ((hmem z₁).1.toMusielakOrliczSpace z₁)
             ((hmem z₂).1.toMusielakOrliczSpace z₂)] with x h1 h2 h3 h4 h5
         rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
       map_smul' := fun c z ↦ by
         apply MusielakOrliczSpace.ext
         have h_sm : ⇑(c • z) =ᵐ[μ_wt] c • ⇑z :=
           (withDensity_absolutelyContinuous volume _).ae_le (MusielakOrliczSpace.coeFn_smul c z)
         filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem (c • z)).1,
           h_sm,
           MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hmem z).1,
           MusielakOrliczSpace.coeFn_smul c ((hmem z).1.toMusielakOrliczSpace z)]
           with x h1 h2 h3 h4
         rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
           h3] } :
      MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume →ₗ[ℝ]
        MusielakOrliczSpace ℝ (varPowerNFunction p) μ_wt)
    K_wt fun z ↦ by
      change ‖(hmem z).1.toMusielakOrliczSpace z‖ ≤ K_wt * ‖z‖
      rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
      exact (hmem z).2

theorem coeFn_weightedVarPowerCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w_wt) (hw_nn : ∀ x, 0 ≤ w_wt x)
    (hw_int : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) volume)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    (z : MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume) :
    (weightedVarPowerCLM hexp hw_meas hw_nn hw_int z : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.withDensity fun x ↦ ENNReal.ofReal (w_wt x)] ⇑z :=
  MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
    (mem_and_norm_weightedVarPower hexp hw_meas hw_nn hw_int z).1

theorem musielakIntegral_weightedVarPowerCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w_wt) (hw_nn : ∀ x, 0 ≤ w_wt x)
    (hw_int : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) volume)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    (z : MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume) :
    Integrable (fun x ↦ w_wt x * ((p x)⁻¹ * |z x| ^ p x)) volume ∧
      musielakIntegral (varPowerNFunction p) (weightedVarPowerCLM hexp hw_meas hw_nn hw_int z)
        (volume.withDensity fun x ↦ ENNReal.ofReal (w_wt x)) =
        ∫ x, w_wt x * ((p x)⁻¹ * |z x| ^ p x) ∂volume := by
  have hsc_q := hasScalingBounds_of_assumesCA
    ⟨hexp.hq_lo, hexp.hq_le, fun t ht ↦ hexp.density_q.1.measurable_eval ht, fun x hx ↦
      ⟨hexp.density_q.1.isNFunctionDensity x,
        (isGenNFunctionDensity_iff.1 hexp.density_q.1).2 x |>.2, hexp.density_q.2 x hx⟩⟩
  have hq_int := integrable_of_memGenMusielakOrlicz hexp.density_q.1.isGenNFunction hsc_q
    (MusielakOrliczSpace.memGenMusielakOrlicz z)
  have hint : Integrable (fun x ↦ w_wt x * ((p x)⁻¹ * |z x| ^ p x)) volume := by
    refine (hq_int.add hw_int).mono'
      (hw_meas.mul (hexp.hp_meas.inv.mul
        ((MusielakOrliczSpace.stronglyMeasurable z).measurable.norm.pow
          hexp.hp_meas))).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hp1 : 1 < p x := hexp.hp_gt_one x
    have hp0 : 0 < p x := zero_lt_one.trans hp1
    have hnn : 0 ≤ w_wt x * ((p x)⁻¹ * |z x| ^ p x) :=
      mul_nonneg (hw_nn x) (mul_nonneg (inv_nonneg.2 hp0.le) (Real.rpow_nonneg (abs_nonneg _) _))
    rw [Real.norm_of_nonneg hnn, show (p x)⁻¹ * |z x| ^ p x = varPowerNFunction p x ‖z x‖ by
      rw [varPowerNFunction_apply p hp1, Real.norm_eq_abs, abs_abs, div_eq_inv_mul]]
    change w_wt x * varPowerNFunction p x ‖z x‖ ≤
      varPowerNFunction (fun y ↦ δ y * p y) x ‖z x‖ +
        varPowerNFunction (conjExpVar δ) x ‖w_wt x‖
    rw [Real.norm_of_nonneg (hw_nn x)]
    exact young_varPower_weight_le hexp hw_nn x ‖z x‖
  refine ⟨hint, ?_⟩
  rw [musielakIntegral_congr_ae (coeFn_weightedVarPowerCLM hexp hw_meas hw_nn hw_int z),
    musielakIntegral_def,
    integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hw_nn x), varPowerNFunction_apply p (hexp.hp_gt_one x),
    Real.norm_eq_abs, abs_abs, div_eq_inv_mul]

theorem musielakModularFDeriv_weightedVarPowerCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    {w_wt : EuclideanSpace ℝ (Fin d) → ℝ} (hw_meas : Measurable w_wt) (hw_nn : ∀ x, 0 ≤ w_wt x)
    (hw_int : Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖w_wt x‖) volume)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    (z v : MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume) :
    Integrable (fun x ↦ w_wt x * |z x| ^ (p x - 2) * z x * v x) volume ∧
      musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
        (weightedVarPowerCLM hexp hw_meas hw_nn hw_int z)
        (weightedVarPowerCLM hexp hw_meas hw_nn hw_int v) =
        ∫ x, w_wt x * |z x| ^ (p x - 2) * z x * v x ∂volume := by
  have hi_z := (musielakIntegral_weightedVarPowerCLM hexp hw_meas hw_nn hw_int z).1
  have hi_v := (musielakIntegral_weightedVarPowerCLM hexp hw_meas hw_nn hw_int v).1
  have hint : Integrable (fun x ↦ w_wt x * |z x| ^ (p x - 2) * z x * v x) volume := by
    refine ((hi_z.add hi_v).const_mul pPlus).mono'
      (((hw_meas.mul ((MusielakOrliczSpace.stronglyMeasurable z).measurable.norm.pow
        (hexp.hp_meas.sub_const 2))).mul
          (MusielakOrliczSpace.stronglyMeasurable z).measurable).mul
            (MusielakOrliczSpace.stronglyMeasurable v).measurable).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    have hp1 : 1 < p x := hexp.hp_gt_one x
    have hp0 : 0 < p x := zero_lt_one.trans hp1
    have hp_le : p x ≤ pPlus := (hexp.hp_bd x).2
    rw [Real.norm_eq_abs]
    rcases eq_or_ne (z x) 0 with hzx | hzx
    · have h0_lhs : |w_wt x * |z x| ^ (p x - 2) * z x * v x| = 0 := by rw [hzx]; simp
      rw [h0_lhs]
      have h1 : 0 ≤ w_wt x * ((p x)⁻¹ * |z x| ^ p x) :=
        mul_nonneg (hw_nn x) (mul_nonneg (inv_nonneg.2 hp0.le) (Real.rpow_nonneg (abs_nonneg _) _))
      have h2 : 0 ≤ w_wt x * ((p x)⁻¹ * |v x| ^ p x) :=
        mul_nonneg (hw_nn x) (mul_nonneg (inv_nonneg.2 hp0.le) (Real.rpow_nonneg (abs_nonneg _) _))
      exact mul_nonneg hexp.hpPlus_pos.le (add_nonneg h1 h2)
    · have hz_pos : 0 < |z x| := abs_pos.2 hzx
      have habs_eq : |w_wt x * |z x| ^ (p x - 2) * z x * v x| =
          w_wt x * (|z x| ^ (p x - 1) * |v x|) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (hw_nn x),
          abs_of_nonneg (Real.rpow_nonneg hz_pos.le _), mul_assoc, mul_assoc,
          ← mul_assoc (|z x| ^ (p x - 2)), ← Real.rpow_add_one hz_pos.ne',
          show p x - 2 + 1 = p x - 1 by ring]
      rw [habs_eq]
      let α : ℝ := (p x - 1) / p x
      let β : ℝ := 1 / p x
      have hα_nn : 0 ≤ α := div_nonneg (sub_pos.2 hp1).le hp0.le
      have hβ_nn : 0 ≤ β := div_nonneg zero_le_one hp0.le
      have hαβ : α + β = 1 := by dsimp [α, β]; rw [← add_div, sub_add_cancel, div_self hp0.ne']
      let X : ℝ := |z x| ^ p x
      let Y : ℝ := |v x| ^ p x
      have hXα : X ^ α = |z x| ^ (p x - 1) := by
        dsimp [X, α]; rw [← Real.rpow_mul hz_pos.le, mul_comm (p x), div_mul_cancel₀ _ hp0.ne']
      have hYβ : Y ^ β = |v x| := by
        dsimp [Y, β]; rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hX_nn : 0 ≤ X := Real.rpow_nonneg hz_pos.le (p x)
      have hY_nn : 0 ≤ Y := Real.rpow_nonneg (abs_nonneg (v x)) (p x)
      have ham := Real.geom_mean_le_arith_mean2_weighted hα_nn hβ_nn hX_nn hY_nn hαβ
      rw [hXα, hYβ] at ham
      have hsum : |z x| ^ (p x - 1) * |v x| ≤
          pPlus * ((p x)⁻¹ * |z x| ^ p x + (p x)⁻¹ * |v x| ^ p x) := by
        have hα_le : α ≤ pPlus * (p x)⁻¹ := by
          dsimp [α]; rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.2 hp0.le)
        have hβ_le : β ≤ pPlus * (p x)⁻¹ := by
          dsimp [β]; rw [one_div]
          exact le_mul_of_one_le_left (inv_nonneg.2 hp0.le) (hexp.hp_lo.le.trans hexp.hp_le)
        calc |z x| ^ (p x - 1) * |v x| ≤ α * X + β * Y := ham
          _ ≤ pPlus * (p x)⁻¹ * X + pPlus * (p x)⁻¹ * Y :=
              add_le_add (mul_le_mul_of_nonneg_right hα_le (Real.rpow_nonneg hz_pos.le _))
                (mul_le_mul_of_nonneg_right hβ_le (Real.rpow_nonneg (abs_nonneg _) _))
          _ = pPlus * ((p x)⁻¹ * |z x| ^ p x + (p x)⁻¹ * |v x| ^ p x) := by dsimp [X, Y]; ring
      calc w_wt x * (|z x| ^ (p x - 1) * |v x|)
          ≤ w_wt x * (pPlus * ((p x)⁻¹ * |z x| ^ p x + (p x)⁻¹ * |v x| ^ p x)) :=
            mul_le_mul_of_nonneg_left hsum (hw_nn x)
        _ = pPlus * (w_wt x * ((p x)⁻¹ * |z x| ^ p x) + w_wt x * ((p x)⁻¹ * |v x| ^ p x)) := by ring
  refine ⟨hint, ?_⟩
  rw [musielakModularFDeriv_apply]
  have hae_z := coeFn_weightedVarPowerCLM hexp hw_meas hw_nn hw_int z
  have hae_v := coeFn_weightedVarPowerCLM hexp hw_meas hw_nn hw_int v
  have hcongr : ∫ x, genFlux (varPowerDensity p) x
        ((weightedVarPowerCLM hexp hw_meas hw_nn hw_int z) x) *
        (weightedVarPowerCLM hexp hw_meas hw_nn hw_int v) x
        ∂(volume.withDensity fun y ↦ ENNReal.ofReal (w_wt y)) =
      ∫ x, genFlux (varPowerDensity p) x (z x) * v x
        ∂(volume.withDensity fun y ↦ ENNReal.ofReal (w_wt y)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae_z, hae_v] with x hxz hxv
    rw [hxz, hxv]
  rw [hcongr, integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hw_nn x), genFlux_varPowerDensity]
  ring

/-! ### 2. Positive/negative weight splitting, weak solutions, and `C¹` energy calculus -/

/-- Positive part `max (b x) 0` of a weight `b ∈ L^{\delta'(\cdot)}(ℝ^d)`. -/
@[expose]
def weightPos {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (b x) 0

/-- Negative part `max (-b x) 0` of a weight `b ∈ L^{\delta'(\cdot)}(ℝ^d)`. -/
@[expose]
def weightNeg {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  max (-b x) 0

theorem measurable_weightPos {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    Measurable (weightPos b) :=
  (MusielakOrliczSpace.stronglyMeasurable b).measurable.max measurable_const

theorem measurable_weightNeg {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    Measurable (weightNeg b) :=
  (MusielakOrliczSpace.stronglyMeasurable b).measurable.neg.max measurable_const

theorem weightPos_nonneg {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weightPos b x :=
  le_max_right _ _

theorem weightNeg_nonneg {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ weightNeg b x :=
  le_max_right _ _

theorem weightPos_sub_weightNeg {d : ℕ} {δ : EuclideanSpace ℝ (Fin d) → ℝ}
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (x : EuclideanSpace ℝ (Fin d)) : weightPos b x - weightNeg b x = b x := by
  dsimp only [weightPos, weightNeg]
  rcases le_total 0 (b x) with h0 | h0
  · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
  · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]

theorem integrable_weightPos {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [hb_fact : Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖weightPos b x‖) volume := by
  have hb_int := integrable_of_memGenMusielakOrlicz hb_fact.out
    (hexp.density_conj.2.hasUniformScalingBoundsOn hexp.density_conj.1
      (zero_lt_one.trans hexp.conjExpVar_lo) hexp.conjExpVar_le)
    (MusielakOrliczSpace.memGenMusielakOrlicz b)
  refine hb_int.mono'
    (hb_fact.out.aestronglyMeasurable_comp (measurable_weightPos b).norm.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg ((hb_fact.out.isNFunction x).nonneg _)]
  refine (hb_fact.out.isNFunction x).strictMonoOn_Ici.monotoneOn (norm_nonneg _) (norm_nonneg _) ?_
  rw [weightPos, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (le_abs_self _) (abs_nonneg _)

theorem integrable_weightNeg {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [hb_fact : Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    Integrable (fun x ↦ varPowerNFunction (conjExpVar δ) x ‖weightNeg b x‖) volume := by
  have hb_int := integrable_of_memGenMusielakOrlicz hb_fact.out
    (hexp.density_conj.2.hasUniformScalingBoundsOn hexp.density_conj.1
      (zero_lt_one.trans hexp.conjExpVar_lo) hexp.conjExpVar_le)
    (MusielakOrliczSpace.memGenMusielakOrlicz b)
  refine hb_int.mono'
    (hb_fact.out.aestronglyMeasurable_comp (measurable_weightNeg b).norm.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg ((hb_fact.out.isNFunction x).nonneg _)]
  refine (hb_fact.out.isNFunction x).strictMonoOn_Ici.monotoneOn (norm_nonneg _) (norm_nonneg _) ?_
  rw [weightNeg, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
  exact max_le (neg_le_abs _) (abs_nonneg _)

/-- Positive-weight operator `L^{δ(·)p(·)}(ℝ^d) →L[ℝ] L^{p(·)}(weightPos b dx)`. -/
def weightPosCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume →L[ℝ]
      MusielakOrliczSpace ℝ (varPowerNFunction p)
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) :=
  weightedVarPowerCLM hexp (measurable_weightPos b) (weightPos_nonneg b)
    (integrable_weightPos hexp b)

/-- Negative-weight operator `L^{δ(·)p(·)}(ℝ^d) →L[ℝ] L^{p(·)}(weightNeg b dx)`. -/
def weightNegCLM {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume →L[ℝ]
      MusielakOrliczSpace ℝ (varPowerNFunction p)
        (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x)) :=
  weightedVarPowerCLM hexp (measurable_weightNeg b) (weightNeg_nonneg b)
    (integrable_weightNeg hexp b)

theorem weightPosCLM_eq {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    weightPosCLM hexp b =
      weightedVarPowerCLM hexp (measurable_weightPos b) (weightPos_nonneg b)
        (integrable_weightPos hexp b) := by rfl

theorem weightNegCLM_eq {d : ℕ} {s gMinus gPlus : ℝ}
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    weightNegCLM hexp b =
      weightedVarPowerCLM hexp (measurable_weightNeg b) (weightNeg_nonneg b)
        (integrable_weightNeg hexp b) := by rfl

/-- Continuous embedding operator `\mathbb{E} →L[ℝ] L^{δ(·)p(·)}(\mathbb{R}^d)` for Problem
`(\mathcal{P})`, holding for all `δ^+ p^+ ≤ g^-_*` via `varPower_q_pointwise_dom` and
`wholeSpace_mem_and_norm_of_pointwise_dom`. -/
def problemSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hq_fact : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))] :
    WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ]
      MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume :=
  let hdom := varPower_q_pointwise_dom h hs_hi hbf hexp
  let hm := wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hq_fact.out
    hdom.choose_spec.1 hdom.choose_spec.2
  let T_sob : FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →L[ℝ]
      MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume :=
    LinearMap.mkContinuous
      ({ toFun := fun w ↦ (hm.choose_spec.2 w).2.1.toMusielakOrliczSpace w
         map_add' := fun u v ↦ by
           apply MusielakOrliczSpace.ext
           have h_add : ⇑(u + v) =ᵐ[volume] ⇑u + ⇑v := by
             simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_add u v
           filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
               (hm.choose_spec.2 (u + v)).2.1,
             h_add,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 v).2.1,
             MusielakOrliczSpace.coeFn_add ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)
               ((hm.choose_spec.2 v).2.1.toMusielakOrliczSpace v)] with x h1 h2 h3 h4 h5
           rw [h1, h2, h5, Pi.add_apply, Pi.add_apply, h3, h4]
         map_smul' := fun c u ↦ by
           apply MusielakOrliczSpace.ext
           have h_sm : ⇑(c • u) =ᵐ[volume] c • ⇑u := by
             simpa [Measure.restrict_univ] using FractionalMusielakSobolev.coeFn_smul c u
           filter_upwards [MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
               (hm.choose_spec.2 (c • u)).2.1,
             h_sm,
             MusielakOrliczSpace.coeFn_toMusielakOrliczSpace (hm.choose_spec.2 u).2.1,
             MusielakOrliczSpace.coeFn_smul c ((hm.choose_spec.2 u).2.1.toMusielakOrliczSpace u)]
             with x h1 h2 h3 h4
           rw [RingHom.id_apply, h1, h2, h4, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
             smul_eq_mul, h3] } :
        FractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) Set.univ →ₗ[ℝ]
          MusielakOrliczSpace ℝ (varPowerNFunction fun x ↦ δ x * p x) volume)
      hm.choose fun w ↦ by
        change ‖(hm.choose_spec.2 w).2.1.toMusielakOrliczSpace w‖ ≤ hm.choose * ‖w‖
        rw [MusielakOrliczSpace.norm_toMusielakOrliczSpace]
        exact (hm.choose_spec.2 w).2.2
  T_sob.comp (toFractionalMusielakSobolevCLM hV₁)

theorem coeFn_problemSubcriticalEmbeddingCLM {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [hq_fact : Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    (problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑u := by
  let hdom := varPower_q_pointwise_dom h hs_hi hbf hexp
  let hm := wholeSpace_mem_and_norm_of_pointwise_dom h hs_hi hbf ha1 hq_fact.out
    hdom.choose_spec.1 hdom.choose_spec.2
  have h1 : (problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp u :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume] ⇑(toFractionalMusielakSobolevCLM hV₁ u) :=
    MusielakOrliczSpace.coeFn_toMusielakOrliczSpace
      (hm.choose_spec.2 (toFractionalMusielakSobolevCLM hV₁ u)).2.1
  have h2 : ⇑(toFractionalMusielakSobolevCLM hV₁ u) =ᵐ[volume] ⇑u := by
    simpa [Measure.restrict_univ] using coeFn_toFractionalMusielakSobolevCLM hV₁ u
  exact h1.trans h2

theorem tendsto_problemSubcriticalEmbeddingCLM_of_weak_tendsto_of_bdd {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV : AssumesV12 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    (hδp_lt : δPlus * pPlus < fracSobolevConjugateExp d s gMinus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    {u : ℕ → WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    {u₀ : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V}
    (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ
      (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) (u n))
      atTop (𝓝 (toWeakSpace ℝ
        (WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) u₀))) :
    Tendsto (fun n ↦ problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp (u n))
      atTop (𝓝 (problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp u₀)) := by
  let hq := varPower_q_subcritical_props h hs_hi hbf hexp hδp_lt
  have heq : ∀ w, problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp w =
      weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 w :=
    fun w ↦ MusielakOrliczSpace.ext
      ((coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1 hexp w).trans
        (coeFn_weightedSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV.1
          hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 w).symm)
  simpa only [heq] using tendsto_weightedSubcriticalEmbeddingCLM_of_weak_tendsto_of_bdd
    h hs_hi hbf ha1 hV hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 hbdd hw

/-- `Definition 7.1` (`(7.1)`, `main.tex:1224-1229`): `u ∈ \mathbb{E}` is a weak solution of
nonlocal Problem `(\mathcal{P})` (`main.tex:387`) if the Euler--Lagrange identity holds for every
test function `v ∈ \mathbb{E}`. -/
@[expose]
def IsWeakSolution {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V p : EuclideanSpace ℝ (Fin d) → ℝ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) : Prop :=
  ∀ v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V,
    (∫ z, twoPointFlux a z.1 z.2 (fracDiffQuot s u z) * fracDiffQuot s v z
        ∂(fracGagliardoMeasure d Set.univ)) +
      (∫ x, V x * twoPointFlux a x x (u x) * v x ∂volume) =
      ∫ x, b x * |u x| ^ (p x - 2) * u x * v x ∂volume

/-- The Euler--Lagrange energy functional `I : \mathbb{E} → ℝ` (`(7.2)`,
`main.tex:1232-1234`):
`I(u) = J_{G_{x,y}}(u) + ∫ V(x) \widehat{G}_x(u) dx - ∫ (1 / p(x)) b(x) |u|^{p(x)} dx`. -/
@[expose]
def energyFunctional {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V p : EuclideanSpace ℝ (Fin d) → ℝ) (b : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) : ℝ :=
  fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u +
    (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume) -
    ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume

theorem energyFunctional_def {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V p b : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    energyFunctional a V p b u =
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u +
        (∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume) -
        ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume := rfl

/-- Continuous linear map sending `u ∈ \mathbb{E}` to its fractional difference quotient in the
density-generated Musielak--Orlicz space on `ℝ^d × ℝ^d`. -/
@[expose]
def weightedDiffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))] :
    WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity (uncurryTwoPoint a))
        (fracGagliardoMeasure d Set.univ) :=
  (MusielakOrliczSpace.congrEquiv
    (uncurryTwoPoint_twoPointNFunctionOfDensity a)).toLinearIsometry.toContinuousLinearMap.comp
    WeightedFractionalMusielakSobolev.diffQuotOrliczCLM

/-- Continuous linear map sending `u ∈ \mathbb{E}` to its diagonal component in the
density-generated weighted Musielak--Orlicz space on `ℝ^d`. -/
@[expose]
def weightedDiagDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a)))] :
    WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ]
      MusielakOrliczSpace ℝ (genNFunctionOfDensity (weightedDiagDensity V a))
        (volume.restrict (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
  let eqv := MusielakOrliczSpace.congrEquiv (genNFunctionOfDensity_weightedDiagDensity V a).symm
  eqv.toLinearIsometry.toContinuousLinearMap.comp
    WeightedFractionalMusielakSobolev.toWeightedOrliczCLM

theorem coeFn_weightedDiffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    ⇑(weightedDiffQuotDensityCLM a V u) =ᵐ[fracGagliardoMeasure d Set.univ] fracDiffQuot s u := by
  dsimp only [weightedDiffQuotDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [MusielakOrliczSpace.coeFn_congrEquiv]
  exact WeightedFractionalMusielakSobolev.coeFn_diffQuotOrlicz u

theorem coeFn_weightedDiagDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    ⇑(weightedDiagDensityCLM a V u) = ⇑u := by
  dsimp only [weightedDiagDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  rw [MusielakOrliczSpace.coeFn_congrEquiv, WeightedFractionalMusielakSobolev.coeFn_def u]; rfl

theorem norm_weightedDiffQuotDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    ‖weightedDiffQuotDensityCLM a V u‖ = ‖u.diffQuotOrlicz‖ := by
  dsimp only [weightedDiffQuotDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  exact LinearIsometryEquiv.norm_map _ u.diffQuotOrlicz

theorem norm_weightedDiagDensityCLM {d : ℕ} {s : ℝ}
    (a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ)
    (V : EuclideanSpace ℝ (Fin d) → ℝ)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a)))]
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    ‖weightedDiagDensityCLM a V u‖ = ‖u.toWeightedOrlicz‖ := by
  dsimp only [weightedDiagDensityCLM, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
  exact LinearIsometryEquiv.norm_map _ u.toWeightedOrlicz

theorem integral_weight_varPower_eq_sub {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
    Integrable (fun x ↦ (p x)⁻¹ * b x * |u x| ^ p x) volume ∧
      ∫ x, (p x)⁻¹ * b x * |u x| ^ p x ∂volume =
        musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q u))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q u))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x)) := by
  intro T_q
  obtain ⟨hip, hep⟩ := musielakIntegral_weightedVarPowerCLM hexp (measurable_weightPos b)
    (fun _ ↦ le_max_right _ _) (integrable_weightPos hexp b) (T_q u)
  obtain ⟨hin, hen⟩ := musielakIntegral_weightedVarPowerCLM hexp (measurable_weightNeg b)
    (fun _ ↦ le_max_right _ _) (integrable_weightNeg hexp b) (T_q u)
  have hae_u := coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp u
  have hsub_ae : (fun x ↦ weightPos b x * ((p x)⁻¹ * |(T_q u) x| ^ p x) -
      weightNeg b x * ((p x)⁻¹ * |(T_q u) x| ^ p x)) =ᵐ[volume]
      fun x ↦ (p x)⁻¹ * b x * |u x| ^ p x := by
    filter_upwards [hae_u] with x hx
    dsimp only [weightPos, weightNeg]
    have hsplit : max (b x) 0 - max (-b x) 0 = b x := by
      rcases le_total 0 (b x) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
    rw [hx]
    calc max (b x) 0 * ((p x)⁻¹ * |u x| ^ p x) - max (-b x) 0 * ((p x)⁻¹ * |u x| ^ p x)
        = (max (b x) 0 - max (-b x) 0) * ((p x)⁻¹ * |u x| ^ p x) := by ring
      _ = (p x)⁻¹ * b x * |u x| ^ p x := by rw [hsplit]; ring
  refine ⟨(hip.sub hin).congr hsub_ae, ?_⟩
  rw [weightPosCLM, weightNegCLM, hep, hen, ← integral_sub hip hin, integral_congr_ae hsub_ae]

theorem energyFunctional_eq_modular_diff {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
    Integrable (fun x ↦ (p x)⁻¹ * b x * |u x| ^ p x) volume ∧
      energyFunctional a V p b u =
        musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
          (weightedDiffQuotDensityCLM a V u) (fracGagliardoMeasure d Set.univ) +
        musielakIntegral (genNFunctionOfDensity (weightedDiagDensity V a))
          (weightedDiagDensityCLM a V u) (volume.restrict Set.univ) -
        (musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (T_q u))
            (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
          musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (T_q u))
            (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x))) := by
  intro T_q
  have h1 : musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
      (weightedDiffQuotDensityCLM a V u) (fracGagliardoMeasure d Set.univ) =
      fracGagliardoIntegral d s (twoPointNFunctionOfDensity a) Set.univ u := by
    rw [musielakIntegral_def, fracGagliardoIntegral_def, musielakIntegral_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedDiffQuotDensityCLM a V u] with z hz
    rw [hz, uncurryTwoPoint_twoPointNFunctionOfDensity]
  have h2 : musielakIntegral (genNFunctionOfDensity (weightedDiagDensity V a))
      (weightedDiagDensityCLM a V u) (volume.restrict Set.univ) =
      ∫ x, V x * diagTrace (twoPointNFunctionOfDensity a) x ‖u x‖ ∂volume := by
    rw [musielakIntegral_def, setIntegral_univ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [coeFn_weightedDiagDensityCLM a V u, genNFunctionOfDensity_weightedDiagDensity,
      weightedDiagNFunction_apply]
  obtain ⟨hint_w, heq_w⟩ := integral_weight_varPower_eq_sub h hs_hi hbf ha1 hV₁ hexp b u
  refine ⟨hint_w, ?_⟩
  rw [energyFunctional_def, h1, h2, heq_w]

/-- Continuous linear Fréchet derivative functional `I'(u) ∈ \mathbb{E}^*` (`(7.3)`,
`main.tex:1236-1239`). -/
def energyFDeriv {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V →L[ℝ] ℝ :=
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  let hdV := isGenNFunctionDensity_weightedDiagDensity h hV₁
  let _ : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨hdV.isGenNFunction⟩
  let _ : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
  let T_pos := (weightPosCLM hexp b).comp T_q
  let T_neg := (weightNegCLM hexp b).comp T_q
  ((musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
      h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u)).comp
        (weightedDiffQuotDensityCLM a V)) +
    ((musielakModularFDeriv hdV h.hg_lo h.hg_le
      (hasUniformSimonenkoBounds_weightedDiag h hV₁) (weightedDiagDensityCLM a V u)).comp
        (weightedDiagDensityCLM a V)) -
    (((musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
        (T_pos u)).comp T_pos) -
      ((musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
        (T_neg u)).comp T_neg))

theorem energyFDeriv_sub_apply_sub {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a)))]
    [Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction p))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    let hdV := isGenNFunctionDensity_weightedDiagDensity h hV₁
    let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
    let T_pos := (weightPosCLM hexp b).comp T_q
    let T_neg := (weightNegCLM hexp b).comp T_q
    (energyFDeriv h hs_hi hbf ha1 hV₁ hexp b u -
        energyFDeriv h hs_hi hbf ha1 hV₁ hexp b v) (u - v) +
      ((musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2 (T_pos u) -
          musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2 (T_pos v))
          (T_pos u - T_pos v) -
        (musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2 (T_neg u) -
          musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2 (T_neg v))
          (T_neg u - T_neg v)) =
      (musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
          h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u) -
        musielakModularFDeriv h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
          h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V v))
          (weightedDiffQuotDensityCLM a V u - weightedDiffQuotDensityCLM a V v) +
      (musielakModularFDeriv hdV h.hg_lo h.hg_le
          (hasUniformSimonenkoBounds_weightedDiag h hV₁) (weightedDiagDensityCLM a V u) -
        musielakModularFDeriv hdV h.hg_lo h.hg_le
          (hasUniformSimonenkoBounds_weightedDiag h hV₁) (weightedDiagDensityCLM a V v))
          (weightedDiagDensityCLM a V u - weightedDiagDensityCLM a V v) := by
  intro hdV T_q T_pos T_neg
  dsimp only [energyFDeriv, T_pos, T_neg, T_q, hdV]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply, map_sub]
  ring

/-- Integral representation `(7.3)` (`main.tex:1236-1239`) of `energyFDeriv`. -/
theorem energyFDeriv_apply {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u v : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    Integrable (fun x ↦ b x * |u x| ^ (p x - 2) * u x * v x) volume ∧
      energyFDeriv h hs_hi hbf ha1 hV₁ hexp b u v =
        (∫ z, twoPointFlux a z.1 z.2 (fracDiffQuot s u z) * fracDiffQuot s v z
            ∂(fracGagliardoMeasure d Set.univ)) +
          (∫ x, V x * twoPointFlux a x x (u x) * v x ∂volume) -
          ∫ x, b x * |u x| ^ (p x - 2) * u x * v x ∂volume := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨(isGenNFunctionDensity_weightedDiagDensity h hV₁).isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let T_q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
  obtain ⟨hip, hep⟩ : Integrable
      (fun x ↦ weightPos b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x) volume ∧
      musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
        (weightPosCLM hexp b (T_q u)) (weightPosCLM hexp b (T_q v)) =
      ∫ x, weightPos b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x ∂volume :=
    musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightPos b)
      (weightPos_nonneg b) (integrable_weightPos hexp b) (T_q u) (T_q v)
  obtain ⟨hin, hen⟩ : Integrable
      (fun x ↦ weightNeg b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x) volume ∧
      musielakModularFDeriv hexp.density_p.1 hexp.hp_lo hexp.hp_le hexp.density_p.2
        (weightNegCLM hexp b (T_q u)) (weightNegCLM hexp b (T_q v)) =
      ∫ x, weightNeg b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x ∂volume :=
    musielakModularFDeriv_weightedVarPowerCLM hexp (measurable_weightNeg b)
      (weightNeg_nonneg b) (integrable_weightNeg hexp b) (T_q u) (T_q v)
  have hae_u := coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp u
  have hae_v := coeFn_problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp v
  have hsub_ae : (fun x ↦ weightPos b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x -
      weightNeg b x * |(T_q u) x| ^ (p x - 2) * (T_q u) x * (T_q v) x) =ᵐ[volume]
      fun x ↦ b x * |u x| ^ (p x - 2) * u x * v x := by
    filter_upwards [hae_u, hae_v] with x hxu hxv
    dsimp only [weightPos, weightNeg]
    have hsplit : max (b x) 0 - max (-b x) 0 = b x := by
      rcases le_total 0 (b x) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (neg_nonpos.2 h0), sub_zero]
      · rw [max_eq_right h0, max_eq_left (neg_nonneg.2 h0), zero_sub, neg_neg]
    rw [hxu, hxv]
    calc max (b x) 0 * |u x| ^ (p x - 2) * u x * v x -
            max (-b x) 0 * |u x| ^ (p x - 2) * u x * v x
        = (max (b x) 0 - max (-b x) 0) * |u x| ^ (p x - 2) * u x * v x := by ring
      _ = b x * |u x| ^ (p x - 2) * u x * v x := by rw [hsplit]
  refine ⟨(hip.sub hin).congr hsub_ae, ?_⟩
  dsimp only [energyFDeriv]
  simp only [sub_apply, add_apply, ContinuousLinearMap.comp_apply]
  rw [hep, hen, ← integral_sub hip hin, integral_congr_ae hsub_ae]
  congr 1; congr 1
  · rw [musielakModularFDeriv_apply]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_weightedDiffQuotDensityCLM a V u,
      coeFn_weightedDiffQuotDensityCLM a V v] with z hzu hzv
    rw [hzu, hzv, twoPointFlux_def]
  · rw [musielakModularFDeriv_apply, setIntegral_univ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [coeFn_weightedDiagDensityCLM a V u, coeFn_weightedDiagDensityCLM a V v,
      genFlux_weightedDiagDensity_apply]

/-- Fréchet differentiability of `energyFunctional` (`(7.2)`--`(7.3)`,
`main.tex:1235-1239`). -/
theorem hasFDerivAt_energyFunctional {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    HasFDerivAt (energyFunctional a V p b) (energyFDeriv h hs_hi hbf ha1 hV₁ hexp b u) u := by
  have : Fact (IsGenNFunction (genNFunctionOfDensity (uncurryTwoPoint a))) :=
    ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  have : Fact (IsGenNFunction (genNFunctionOfDensity (weightedDiagDensity V a))) :=
    ⟨(isGenNFunctionDensity_weightedDiagDensity h hV₁).isGenNFunction⟩
  have : Fact (IsGenNFunction (varPowerNFunction p)) := ⟨hexp.density_p.1.isGenNFunction⟩
  let Q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
  let T_pos := (weightPosCLM hexp b).comp Q
  let T_neg := (weightNegCLM hexp b).comp Q
  have hfun : energyFunctional (d := d) (s := s) a V p b = fun w ↦
      musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
        (weightedDiffQuotDensityCLM a V w) (fracGagliardoMeasure d Set.univ) +
      musielakIntegral (genNFunctionOfDensity (weightedDiagDensity V a))
        (weightedDiagDensityCLM a V w) (volume.restrict Set.univ) -
      (musielakIntegral (varPowerNFunction p) (T_pos w)
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (T_neg w)
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x))) :=
    funext fun w ↦ (energyFunctional_eq_modular_diff h hs_hi hbf ha1 hV₁ hexp b w).2
  rw [hfun]
  have hd1 := (hasFDerivAt_musielakIntegral h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
    h.hasUniformSimonenkoBounds_univ (weightedDiffQuotDensityCLM a V u)).comp u
    (weightedDiffQuotDensityCLM a V).hasFDerivAt
  have hd2 := (hasFDerivAt_musielakIntegral (isGenNFunctionDensity_weightedDiagDensity h hV₁)
    h.hg_lo h.hg_le (hasUniformSimonenkoBounds_weightedDiag h hV₁)
    (weightedDiagDensityCLM a V u)).comp u (weightedDiagDensityCLM a V).hasFDerivAt
  have hd3 := (hasFDerivAt_musielakIntegral hexp.density_p.1 hexp.hp_lo hexp.hp_le
    hexp.density_p.2 (T_pos u)).comp u T_pos.hasFDerivAt
  have hd4 := (hasFDerivAt_musielakIntegral hexp.density_p.1 hexp.hp_lo hexp.hp_le
    hexp.density_p.2 (T_neg u)).comp u T_neg.hasFDerivAt
  exact (hd1.add hd2).sub (hd3.sub hd4)

/-- Global `C¹` smoothness `I ∈ C¹(\mathbb{E}, ℝ)` (`main.tex:1235`). -/
theorem contDiff_one_energyFunctional {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume) :
    ContDiff ℝ 1 (energyFunctional (d := d) (s := s) a V p b) := by
  have : Fact _ := ⟨h.isGenNFunctionDensity_univ.isGenNFunction⟩
  have : Fact _ := ⟨(isGenNFunctionDensity_weightedDiagDensity h hV₁).isGenNFunction⟩
  have : Fact _ := ⟨hexp.density_p.1.isGenNFunction⟩
  let Q := problemSubcriticalEmbeddingCLM h hs_hi hbf ha1 hV₁ hexp
  have hfun : energyFunctional (d := d) (s := s) a V p b = fun w ↦
      musielakIntegral (genNFunctionOfDensity (uncurryTwoPoint a))
        (weightedDiffQuotDensityCLM a V w) (fracGagliardoMeasure d Set.univ) +
      musielakIntegral (genNFunctionOfDensity (weightedDiagDensity V a))
        (weightedDiagDensityCLM a V w) (volume.restrict Set.univ) -
      (musielakIntegral (varPowerNFunction p) (weightPosCLM hexp b (Q w))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightPos b x)) -
        musielakIntegral (varPowerNFunction p) (weightNegCLM hexp b (Q w))
          (volume.withDensity fun x ↦ ENNReal.ofReal (weightNeg b x))) :=
    funext fun w ↦ (energyFunctional_eq_modular_diff h hs_hi hbf ha1 hV₁ hexp b w).2
  rw [hfun]
  have hc1 := (contDiff_one_musielakIntegral h.isGenNFunctionDensity_univ h.hg_lo h.hg_le
    h.hasUniformSimonenkoBounds_univ).comp (weightedDiffQuotDensityCLM (s := s) a V).contDiff
  have hc2 := (contDiff_one_musielakIntegral (isGenNFunctionDensity_weightedDiagDensity h hV₁)
    h.hg_lo h.hg_le (hasUniformSimonenkoBounds_weightedDiag h hV₁)).comp
    (weightedDiagDensityCLM (s := s) a V).contDiff
  have hc3 := (contDiff_one_musielakIntegral hexp.density_p.1 hexp.hp_lo hexp.hp_le
    hexp.density_p.2).comp ((weightPosCLM hexp b).comp Q).contDiff
  have hc4 := (contDiff_one_musielakIntegral hexp.density_p.1 hexp.hp_lo hexp.hp_le
    hexp.density_p.2).comp ((weightNegCLM hexp b).comp Q).contDiff
  exact (hc1.add hc2).sub (hc3.sub hc4)

/-- Critical points of `energyFunctional` coincide with weak solutions of Problem `(\mathcal{P})`
(`main.tex:1241`). -/
theorem fderiv_energyFunctional_eq_zero_iff {d : ℕ} {s : ℝ}
    {a : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    {gMinus gPlus C₁ C₂ β V₀ : ℝ} {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : AssumesG14 d s Set.univ a gMinus gPlus) (hs_hi : s * gPlus < (d : ℝ))
    (hbf : AssumesBf Set.univ (twoPointNFunctionOfDensity a) C₁ C₂)
    (ha1 : TwoPointA1 d Set.univ (twoPointNFunctionOfDensity a) β)
    (hV₁ : AssumesV1 V V₀)
    {p δ : EuclideanSpace ℝ (Fin d) → ℝ} {pMinus pPlus δMinus δPlus : ℝ}
    (hexp : AssumesProblemExponents s gMinus gPlus p δ pMinus pPlus δMinus δPlus)
    [Fact (IsGenNFunction (uncurryTwoPoint (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (weightedDiagNFunction V (twoPointNFunctionOfDensity a)))]
    [Fact (IsGenNFunction (varPowerNFunction fun x ↦ δ x * p x))]
    [Fact (IsGenNFunction (varPowerNFunction (conjExpVar δ)))]
    (b : MusielakOrliczSpace ℝ (varPowerNFunction (conjExpVar δ)) volume)
    (u : WeightedFractionalMusielakSobolev d s (twoPointNFunctionOfDensity a) V) :
    fderiv ℝ (energyFunctional a V p b) u = 0 ↔ IsWeakSolution a V p b u := by
  rw [(hasFDerivAt_energyFunctional h hs_hi hbf ha1 hV₁ hexp b u).fderiv,
    ContinuousLinearMap.ext_iff]
  refine forall_congr' fun v ↦ ?_
  rw [zero_apply, (energyFDeriv_apply h hs_hi hbf ha1 hV₁ hexp b u v).2, sub_eq_zero]

end
end
end Papers.arxiv_2302_09073
