module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Capaldo, Antonio Di Crescenzo,
   Alessandra Meoli, "Cumulative Information Generating Function and Generalized Gini
   Functions", arXiv:2307.14290 (v2), https://arxiv.org/abs/2307.14290v2. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14290.Defs
public import Papers.arxiv_2307_14290.Inequalities
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Basic

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Erlang(2, r) CIGF Series Expansion and Chernoff Infimum

Formalizes Examples 2.1 (`\label{example Erlang}`, Eq. `\eqref{CIGF of Erlang distribution}`) and
3.1 (`paper_arXiv.tex:810-820`) from `paper_arXiv.tex`
(`arXiv:2307.14290v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2307_14290.erlang2Measure`: `Erlang(2, r)` distribution
  `ProbabilityTheory.gammaMeasure 2 r` (coinciding with `ProbabilityTheory.erlangMeasure 2 r`
  from `PaperLib.Probability.RayleighFading.Erlang`), with `cdf_erlang2Measure`,
  `survivalFun_erlang2Measure`, and `supportInterval_erlang2Measure`.
- `Papers.arxiv_2307_14290.cigfDomain_erlang2Measure`: sharp finiteness domain
  $\{(\alpha, \beta) \in \mathbb{R}^2 : -1/2 < \alpha \land 0 < \beta\}$.
- `Papers.arxiv_2307_14290.integral_exp_neg_mul_one_add_rpow_Ioi`: evaluation of
  $\int_0^\infty e^{-c r x} (1 + r x)^c\,\mathrm{d}x$ via `Real.upperIncompleteGamma`
  (`PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma`) for $r, c > 0$.
- `Papers.arxiv_2307_14290.hasSum_cigf_erlang2Measure`: series representation Eq. (6) using
  `Ring.choose` (`Mathlib.RingTheory.Binomial`) and `Real.upperIncompleteGamma`.
- `Papers.arxiv_2307_14290.mgf_id_erlang2Measure`,
  `Papers.arxiv_2307_14290.erlang2_chernoff_bound`,
  `Papers.arxiv_2307_14290.erlang2_chernoff_rhs_ge`,
  `Papers.arxiv_2307_14290.cigf_erlang2Measure_le_chernoff_inf`,
  `Papers.arxiv_2307_14290.sInf_erlang2_chernoff_rhs`: Example 3.1 MGF, Chernoff bound, and
  exact infimum.

## Source notes

In Example 2.1 (`paper_arXiv.tex:337`), the paper states the CIGF domain of
$\mathrm{Erlang}(2, \lambda)$ as
$D_X = \{(\alpha, \beta) \in \mathbb{R}^2 : \beta \in \mathbb{R} \setminus \mathbb{Z}_0^-\}$.
In fact, $[F(x)]^\alpha \sim (\lambda x)^{2\alpha}/2^\alpha$ as $x \to 0^+$ requires
$\alpha > -1/2$, and $[\overline{F}(x)]^\beta \sim (\lambda x)^\beta e^{-\beta\lambda x}$ as
$x \to +\infty$ requires $\beta > 0$. The sharp domain is $(-1/2, +\infty) \times (0, +\infty)$
(`cigfDomain_erlang2Measure`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2307_14290

/-! ### Example 2.1: Erlang(2, r) distribution, domain, and CIGF series -/

section Example21

/-- The `Erlang(2, r)` distribution realized as `ProbabilityTheory.gammaMeasure 2 r`
(which coincides with `ProbabilityTheory.erlangMeasure 2 r` from
`PaperLib.Probability.RayleighFading.Erlang` via `erlangMeasure_succ 1 r`). -/
noncomputable def erlang2Measure (r : ℝ) : Measure ℝ :=
  ProbabilityTheory.gammaMeasure 2 r

/-- Definitional expansion of `erlang2Measure`. -/
theorem erlang2Measure_def (r : ℝ) : erlang2Measure r = ProbabilityTheory.gammaMeasure 2 r := by
  rfl

/-- `erlang2Measure r` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_erlang2Measure {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (erlang2Measure r) :=
  ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) hr

scoped instance instIsProbabilityMeasureErlang2Measure (r : ℝ) [hr : Fact (0 < r)] :
    IsProbabilityMeasure (erlang2Measure r) :=
  isProbabilityMeasure_erlang2Measure hr.out

/-- Explicit CDF of `Erlang(2, r)`:
$F(x) = 1 - e^{-r x} - r x e^{-r x}$ for $x > 0$ and $0$ for $x \le 0$. -/
theorem cdf_erlang2Measure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    cdf (erlang2Measure r) x =
      if x ≤ 0 then 0 else 1 - Real.exp (-r * x) - r * x * Real.exp (-r * x) := by
  rw [erlang2Measure_def, TauCeti.Probability.cdf_gammaMeasure_eq (by norm_num) hr x]
  split_ifs with hx
  · exact TauCeti.regularizedGamma_eq_zero_of_nonpos_right 2
      (mul_nonpos_of_nonneg_of_nonpos hr.le hx)
  · have hx0 : 0 ≤ r * x := mul_nonneg hr.le (not_le.mp hx).le
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      TauCeti.regularizedGamma_natCast (n := 2) (by norm_num) hx0]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, neg_mul]
    ring

/-- Explicit CDF of `Erlang(2, r)` for `x ≤ 0`. -/
theorem cdf_erlang2Measure_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    cdf (erlang2Measure r) x = 0 := by
  rw [cdf_erlang2Measure hr x, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Explicit CDF of `Erlang(2, r)` for `0 ≤ x`. -/
theorem cdf_erlang2Measure_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    cdf (erlang2Measure r) x = 1 - Real.exp (-r * x) - r * x * Real.exp (-r * x) := by
  rw [cdf_erlang2Measure hr x]
  split_ifs with h
  · simp [le_antisymm h hx]
  · rfl

/-- Explicit survival function of `Erlang(2, r)`:
$\overline{F}(x) = (1 + r x) e^{-r x}$ for $x > 0$ and $1$ for $x \le 0$. -/
theorem survivalFun_erlang2Measure {r : ℝ} (hr : 0 < r) (x : ℝ) :
    survivalFun (erlang2Measure r) x =
      if x ≤ 0 then 1 else (1 + r * x) * Real.exp (-r * x) := by
  rw [survivalFun_def, cdf_erlang2Measure hr x]
  split_ifs <;> ring

/-- Explicit survival function of `Erlang(2, r)` for `x ≤ 0`. -/
theorem survivalFun_erlang2Measure_of_nonpos {r x : ℝ} (hr : 0 < r) (hx : x ≤ 0) :
    survivalFun (erlang2Measure r) x = 1 := by
  rw [survivalFun_erlang2Measure hr x, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Explicit survival function of `Erlang(2, r)` for `0 ≤ x`. -/
theorem survivalFun_erlang2Measure_of_nonneg {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    survivalFun (erlang2Measure r) x = (1 + r * x) * Real.exp (-r * x) := by
  rw [survivalFun_erlang2Measure hr x]
  split_ifs with h
  · simp [le_antisymm h hx]
  · rfl

private lemma one_add_mul_exp_neg_lt_one {u : ℝ} (hu : 0 < u) :
    (1 + u) * Real.exp (-u) < 1 := by
  have hlt : 1 + u < Real.exp u := by simpa [add_comm] using Real.add_one_lt_exp hu.ne'
  calc
    (1 + u) * Real.exp (-u) < Real.exp u * Real.exp (-u) :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos (-u))
    _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Support interval of `Erlang(2, r)` is $(0, +\infty)$. -/
theorem supportInterval_erlang2Measure {r : ℝ} (hr : 0 < r) :
    supportInterval (erlang2Measure r) = Set.Ioi 0 := by
  ext x
  simp only [mem_supportInterval_iff, Set.mem_Ioi]
  refine ⟨fun ⟨hcdf, _⟩ ↦ by
      by_contra hx; linarith [cdf_erlang2Measure_of_nonpos hr (not_lt.mp hx)], fun hx ↦ ?_⟩
  rw [cdf_erlang2Measure_of_nonneg hr hx.le, survivalFun_erlang2Measure_of_nonneg hr hx.le]
  have hlt : (1 + r * x) * Real.exp (-r * x) < 1 := by
    simpa [neg_mul] using one_add_mul_exp_neg_lt_one (mul_pos hr hx)
  exact ⟨by linarith, mul_pos (by linarith [mul_pos hr hx]) (Real.exp_pos _)⟩

private lemma exp_sub_one_sub_ge_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 ≤ Real.exp u - 1 - u := by
  let g : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
  have hderiv : ∀ t, HasDerivAt g (Real.exp t - 1 - t) t := fun t ↦ by
    convert (((Real.hasDerivAt_exp t).sub_const 1).sub (hasDerivAt_id t)).sub
      ((hasDerivAt_pow 2 t).div_const 2) using 1
    · ext x; simp [g]
    · ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).hasDerivWithinAt) (fun t _ ↦ by linarith [Real.add_one_le_exp t])
  have hle : g 0 ≤ g u := hmono (by simp) hu hu
  dsimp only [g] at hle; norm_num at hle; linarith

private lemma one_sub_one_add_mul_exp_neg_le_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    1 - (1 + u) * Real.exp (-u) ≤ u ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (1 - (1 + t) * Real.exp (-t))
  have h1 : ∀ t, HasDerivAt (fun x : ℝ ↦ 1 - (1 + x) * Real.exp (-x)) (t * Real.exp (-t)) t :=
    fun t ↦ by
      convert (hasDerivAt_const t 1).sub (((hasDerivAt_id t).const_add 1).mul
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))) using 1
      · ext x; simp
      · simp; ring
  have hderiv : ∀ t, HasDerivAt g (t * (1 - Real.exp (-t))) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).div_const 2).sub (h1 t) using 1
    simp; ring
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (Continuous.continuousOn (by fun_prop))
      (fun t _ ↦ (hderiv t).hasDerivWithinAt)
      (fun t ht ↦ mul_nonneg (interior_subset ht) (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (by linarith [show 0 ≤ t from interior_subset ht]))))
  have hle : g 0 ≤ g u := hmono (by simp) hu hu
  dsimp only [g] at hle; norm_num at hle; linarith

private lemma cdf_erlang2Measure_bounds_near_zero {r x : ℝ} (hr : 0 < r)
    (hx0 : 0 ≤ x) (hx1 : x ≤ r⁻¹) :
    r ^ 2 / (2 * Real.exp 1) * x ^ 2 ≤ cdf (erlang2Measure r) x ∧
      cdf (erlang2Measure r) x ≤ r ^ 2 / 2 * x ^ 2 := by
  have hu0 : 0 ≤ r * x := mul_nonneg hr.le hx0
  have hu1 : r * x ≤ 1 := (mul_le_mul_of_nonneg_left hx1 hr.le).trans_eq (mul_inv_cancel₀ hr.ne')
  rw [cdf_erlang2Measure_of_nonneg hr hx0,
    show 1 - Real.exp (-r * x) - r * x * Real.exp (-r * x) =
      1 - (1 + r * x) * Real.exp (-(r * x)) by rw [neg_mul]; ring]
  refine ⟨?_, (one_sub_one_add_mul_exp_neg_le_sq_div_two hu0).trans_eq (by ring)⟩
  have hmul := mul_le_mul (Real.exp_le_exp.mpr (by linarith : -1 ≤ -(r * x)))
    (exp_sub_one_sub_ge_sq_div_two hu0) (by positivity : 0 ≤ (r * x) ^ 2 / 2)
    (Real.exp_pos _).le
  have hid : Real.exp (-(r * x)) * (Real.exp (r * x) - 1 - r * x) =
      1 - (1 + r * x) * Real.exp (-(r * x)) := by
    rw [mul_sub, mul_sub, ← Real.exp_add, neg_add_cancel, Real.exp_zero]; ring
  rw [hid] at hmul
  exact (show r ^ 2 / (2 * Real.exp 1) * x ^ 2 = Real.exp (-1) * ((r * x) ^ 2 / 2) by
    rw [Real.exp_neg]; ring).trans_le hmul

private lemma survivalFun_erlang2Measure_le_exp {r x : ℝ} (hr : 0 < r) (hx : 0 ≤ x) :
    survivalFun (erlang2Measure r) x ≤ 2 * Real.exp (-(r / 2) * x) := by
  rw [survivalFun_erlang2Measure_of_nonneg hr hx]
  have h1 : 1 + r * x ≤ 2 * Real.exp (r * x / 2) := by linarith [Real.add_one_le_exp (r * x / 2)]
  calc
    (1 + r * x) * Real.exp (-r * x) ≤ (2 * Real.exp (r * x / 2)) * Real.exp (-r * x) :=
      mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp (-(r / 2) * x) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma integrableOn_survivalFun_erlang2Measure_rpow {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    IntegrableOn (fun x ↦ survivalFun (erlang2Measure r) x ^ c) (Set.Ioi 0) := by
  have hdom : IntegrableOn (fun x ↦ (2 : ℝ) ^ c * Real.exp (-(c * (r / 2)) * x)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := -(c * (r / 2)))
      (neg_lt_zero.mpr (by positivity)) 0).const_mul ((2 : ℝ) ^ c)
  refine hdom.mono' (((measurable_survivalFun _).pow_const c).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hsf_nn : 0 ≤ survivalFun (erlang2Measure r) x := survivalFun_nonneg _ _
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hsf_nn _)]
  calc
    survivalFun (erlang2Measure r) x ^ c ≤ (2 * Real.exp (-(r / 2) * x)) ^ c :=
      Real.rpow_le_rpow hsf_nn (survivalFun_erlang2Measure_le_exp hr hx.le) hc.le
    _ = (2 : ℝ) ^ c * Real.exp (-(c * (r / 2)) * x) := by
      rw [Real.mul_rpow zero_le_two (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring

private lemma rpow_mem_Icc_of_Icc {a b y γ : ℝ} (ha : 0 < a) (hay : a ≤ y) (hyb : y ≤ b) :
    min (a ^ γ) (b ^ γ) ≤ y ^ γ ∧ y ^ γ ≤ max (a ^ γ) (b ^ γ) := by
  by_cases hγ : 0 ≤ γ
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow ha.le hay hγ),
      (Real.rpow_le_rpow (ha.le.trans hay) hyb hγ).trans (le_max_right _ _)⟩
  · have hγ' : γ ≤ 0 := (not_le.mp hγ).le
    exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos (ha.trans_le hay) hyb hγ'),
      (Real.rpow_le_rpow_of_nonpos ha hay hγ').trans (le_max_left _ _)⟩

private lemma erlang2_near_zero_integrable_iff {r α β : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (Set.Ioo 0 r⁻¹) ↔ -(1 / 2 : ℝ) < α := by
  let c₁ : ℝ := r ^ 2 / (2 * Real.exp 1)
  let c₂ : ℝ := r ^ 2 / 2
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  let aLo : ℝ := min (c₁ ^ α) (c₂ ^ α) * min (Real.exp (-1) ^ β) (1 ^ β)
  let aHi : ℝ := max (c₁ ^ α) (c₂ ^ α) * max (Real.exp (-1) ^ β) (1 ^ β)
  have haLo : 0 < aLo := mul_pos
    (lt_min (Real.rpow_pos_of_pos hc₁ _) (Real.rpow_pos_of_pos hc₂ _))
    (lt_min (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by simp : (0 : ℝ) < 1 ^ β))
  have hbounds : ∀ x ∈ Set.Ioo (0 : ℝ) r⁻¹,
      aLo * x ^ (2 * α) ≤ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β ∧
      cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β ≤
        aHi * x ^ (2 * α) := by
    intro x hx
    have hF := cdf_erlang2Measure_bounds_near_zero hr hx.1.le hx.2.le
    have hF' := rpow_mem_Icc_of_Icc (γ := α) (mul_pos hc₁ (sq_pos_of_pos hx.1)) hF.1 hF.2
    have hsq : (x ^ 2) ^ α = x ^ (2 * α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le, Nat.cast_ofNat]
    rw [Real.mul_rpow hc₁.le (sq_nonneg x), Real.mul_rpow hc₂.le (sq_nonneg x), hsq] at hF'
    have hF_lo : min (c₁ ^ α) (c₂ ^ α) * x ^ (2 * α) ≤ cdf (erlang2Measure r) x ^ α :=
      (min_mul_of_nonneg (c₁ ^ α) (c₂ ^ α) (Real.rpow_nonneg hx.1.le _)).trans_le hF'.1
    have hF_hi : cdf (erlang2Measure r) x ^ α ≤ max (c₁ ^ α) (c₂ ^ α) * x ^ (2 * α) :=
      hF'.2.trans_eq (max_mul_of_nonneg (c₁ ^ α) (c₂ ^ α) (Real.rpow_nonneg hx.1.le _)).symm
    have hS_bounds : Real.exp (-1) ≤ survivalFun (erlang2Measure r) x ∧
        survivalFun (erlang2Measure r) x ≤ 1 := by
      rw [survivalFun_erlang2Measure_of_nonneg hr hx.1.le]
      have hu1 : r * x < 1 := (mul_lt_mul_of_pos_left hx.2 hr).trans_eq (mul_inv_cancel₀ hr.ne')
      have hlt : (1 + r * x) * Real.exp (-r * x) < 1 := by
        simpa [neg_mul] using one_add_mul_exp_neg_lt_one (mul_pos hr hx.1)
      have hlo : Real.exp (-1) ≤ (1 + r * x) * Real.exp (-r * x) := by
        simpa using mul_le_mul (by linarith [mul_pos hr hx.1] : (1 : ℝ) ≤ 1 + r * x)
          (Real.exp_le_exp.mpr (by linarith : -1 ≤ -r * x)) (Real.exp_pos _).le
          (by linarith [mul_pos hr hx.1])
      exact ⟨hlo, hlt.le⟩
    have hS_pow := rpow_mem_Icc_of_Icc (γ := β) (Real.exp_pos (-1)) hS_bounds.1 hS_bounds.2
    refine ⟨?_, ?_⟩
    · exact (show aLo * x ^ (2 * α) = (min (c₁ ^ α) (c₂ ^ α) * x ^ (2 * α)) *
          min (Real.exp (-1) ^ β) (1 ^ β) by ring).trans_le
        (mul_le_mul hF_lo hS_pow.1
          (lt_min (Real.rpow_pos_of_pos (Real.exp_pos _) _) (by simp : (0 : ℝ) < 1 ^ β)).le
          (Real.rpow_nonneg (cdf_nonneg _ _) _))
    · exact (mul_le_mul hF_hi hS_pow.2 (Real.rpow_nonneg (survivalFun_nonneg _ _) _)
          (mul_nonneg (lt_of_lt_of_le (Real.rpow_pos_of_pos hc₁ _) (le_max_left _ _)).le
            (Real.rpow_nonneg hx.1.le _))).trans_eq (by ring)
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (volume.restrict (Set.Ioo 0 r⁻¹)) :=
    (((monotone_cdf _).measurable.pow_const α).mul
      ((measurable_survivalFun _).pow_const β)).aestronglyMeasurable.restrict
  have heq_int : IntegrableOn
      (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (Set.Ioo 0 r⁻¹) ↔
      IntegrableOn (fun x : ℝ ↦ x ^ (2 * α)) (Set.Ioo 0 r⁻¹) := by
    refine ⟨fun hint ↦ (hint.const_mul aLo⁻¹).mono'
        ((measurable_id.pow_const (2 * α)).aestronglyMeasurable.restrict) ?_,
      fun hint ↦ (hint.const_mul aHi).mono' hmeas_lhs ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _)]
      exact (show x ^ (2 * α) = aLo⁻¹ * (aLo * x ^ (2 * α)) by field_simp [haLo.ne']).trans_le
        (mul_le_mul_of_nonneg_left (hbounds x hx).1 (inv_nonneg.mpr haLo.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (cdf_nonneg _ _) _)
        (Real.rpow_nonneg (survivalFun_nonneg _ _) _))]
      exact (hbounds x hx).2
  rw [heq_int, intervalIntegral.integrableOn_Ioo_rpow_iff (inv_pos.mpr hr)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma erlang2_tail_integrable_iff {r α β : ℝ} (hr : 0 < r) :
    IntegrableOn (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (Set.Ioi r⁻¹) ↔ 0 < β := by
  have hFr_pos : 0 < cdf (erlang2Measure r) r⁻¹ := by
    have hmem : r⁻¹ ∈ supportInterval (erlang2Measure r) := by
      rw [supportInterval_erlang2Measure hr]; exact inv_pos.mpr hr
    exact (mem_supportInterval_iff.mp hmem).1
  let fLo : ℝ := min (cdf (erlang2Measure r) r⁻¹ ^ α) (1 ^ α)
  let fHi : ℝ := max (cdf (erlang2Measure r) r⁻¹ ^ α) (1 ^ α)
  have hfLo_pos : 0 < fLo :=
    lt_min (Real.rpow_pos_of_pos hFr_pos _) (by simp : (0 : ℝ) < 1 ^ α)
  have hf_bounds : ∀ x ∈ Set.Ioi r⁻¹,
      fLo ≤ cdf (erlang2Measure r) x ^ α ∧ cdf (erlang2Measure r) x ^ α ≤ fHi := fun x hx ↦
    rpow_mem_Icc_of_Icc hFr_pos (monotone_cdf _ hx.le) (cdf_le_one _ _)
  have hmeas_lhs : AEStronglyMeasurable
      (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (volume.restrict (Set.Ioi r⁻¹)) :=
    (((monotone_cdf _).measurable.pow_const α).mul
      ((measurable_survivalFun _).pow_const β)).aestronglyMeasurable.restrict
  have hiff_S : IntegrableOn
      (fun x ↦ cdf (erlang2Measure r) x ^ α * survivalFun (erlang2Measure r) x ^ β)
      (Set.Ioi r⁻¹) ↔
      IntegrableOn (fun x ↦ survivalFun (erlang2Measure r) x ^ β) (Set.Ioi r⁻¹) := by
    refine ⟨fun hint ↦ (hint.const_mul fLo⁻¹).mono'
        (((measurable_survivalFun _).pow_const β).aestronglyMeasurable.restrict) ?_,
      fun hint ↦ (hint.const_mul fHi).mono' hmeas_lhs ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (survivalFun_nonneg _ _) _)]
      exact (show survivalFun (erlang2Measure r) x ^ β =
        fLo⁻¹ * (fLo * survivalFun (erlang2Measure r) x ^ β) by
          field_simp [hfLo_pos.ne']).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hf_bounds x hx).1
          (Real.rpow_nonneg (survivalFun_nonneg _ _) _)) (inv_nonneg.mpr hfLo_pos.le))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (cdf_nonneg _ _) _)
        (Real.rpow_nonneg (survivalFun_nonneg _ _) _))]
      exact mul_le_mul_of_nonneg_right (hf_bounds x hx).2
        (Real.rpow_nonneg (survivalFun_nonneg _ _) _)
  rw [hiff_S]
  refine ⟨fun hint ↦ ?_, fun hβ ↦ (integrableOn_survivalFun_erlang2Measure_rpow hr hβ).mono_set
    (Set.Ioi_subset_Ioi (inv_pos.mpr hr).le)⟩
  by_contra hβ_le
  have h1_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi r⁻¹) := by
    refine hint.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hmem : x ∈ supportInterval (erlang2Measure r) := by
      rw [supportInterval_erlang2Measure hr]; exact (inv_pos.mpr hr).trans hx
    have hs_Ioo := survivalFun_mem_Ioo_of_mem_supportInterval hmem
    rw [norm_one]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs_Ioo.1 hs_Ioo.2.le (not_lt.mp hβ_le)
  simp [MeasureTheory.integrableOn_const_iff] at h1_int

/-- Exact CIGF finiteness domain of `Erlang(2, r)`:
$D_X = \{(\alpha, \beta) \in \mathbb{R}^2 : -1/2 < \alpha \land 0 < \beta\}$,
repairing the domain stated in `paper_arXiv.tex:337`. -/
theorem cigfDomain_erlang2Measure {r : ℝ} (hr : 0 < r) :
    cigfDomain (erlang2Measure r) = {p : ℝ × ℝ | -(1 / 2 : ℝ) < p.1 ∧ 0 < p.2} := by
  ext p
  rw [mem_cigfDomain_iff, supportInterval_erlang2Measure hr, Set.mem_ofPred_eq]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 r⁻¹ ∪ Set.Ioi r⁻¹ := by
    ext x; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun hx ↦ (le_or_gt x r⁻¹).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim And.left ((inv_pos.mpr hr).trans)⟩
  rw [hsplit, integrableOn_union, integrableOn_Ioc_iff_integrableOn_Ioo' (by simp),
    erlang2_near_zero_integrable_iff hr, erlang2_tail_integrable_iff hr]

/-- Membership characterization for `cigfDomain (erlang2Measure r)`. -/
theorem mem_cigfDomain_erlang2Measure_iff {r : ℝ} (hr : 0 < r) {p : ℝ × ℝ} :
    p ∈ cigfDomain (erlang2Measure r) ↔ -(1 / 2 : ℝ) < p.1 ∧ 0 < p.2 := by
  rw [cigfDomain_erlang2Measure hr, Set.mem_ofPred_eq]

/-- Counterexample witnessing that the source paper's claimed domain
`β ∈ ℝ \ ℤ_0⁻` (`paper_arXiv.tex:337`) fails whenever `α ≤ -1/2` (e.g. `(-1, 1)`). -/
theorem not_mem_cigfDomain_erlang2Measure_of_le_neg_half {r α β : ℝ} (hr : 0 < r)
    (hα : α ≤ -(1 / 2 : ℝ)) : (α, β) ∉ cigfDomain (erlang2Measure r) := by
  rw [mem_cigfDomain_erlang2Measure_iff hr]; intro h; linarith

/-- Counterexample witnessing that the source paper's claimed domain
`β ∈ ℝ \ ℤ_0⁻` (`paper_arXiv.tex:337`) fails whenever `β ≤ 0` (e.g. `(1, -1/2)`). -/
theorem not_mem_cigfDomain_erlang2Measure_of_nonpos {r α β : ℝ} (hr : 0 < r)
    (hβ : β ≤ 0) : (α, β) ∉ cigfDomain (erlang2Measure r) := by
  rw [mem_cigfDomain_erlang2Measure_iff hr]; intro h; linarith

/-- Integral evaluation (`paper_arXiv.tex:334-335`): for `0 < r` and `0 < c`,
$\int_0^{+\infty} e^{-c r x} (1 + r x)^c\,\mathrm{d}x =
r^{-1} \Gamma(c + 1, c) e^c c^{-(c + 1)}$. -/
theorem integral_exp_neg_mul_one_add_rpow_Ioi {r c : ℝ} (hr : 0 < r) (hc : 0 < c) :
    ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * r * x) * (1 + r * x) ^ c =
      r⁻¹ * Real.upperIncompleteGamma (c + 1) c * Real.exp c * c ^ (-(c + 1)) := by
  have h1 : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-c * r * x) * (1 + r * x) ^ c =
      r⁻¹ * ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * (1 + y) ^ c := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ by ring_nf :
      Set.EqOn (fun x : ℝ ↦ Real.exp (-c * r * x) * (1 + r * x) ^ c)
        (fun x : ℝ ↦ Real.exp (-c * (r * x)) * (1 + r * x) ^ c) (Set.Ioi 0))]
    simpa [smul_eq_mul, mul_zero] using
      MeasureTheory.integral_comp_mul_left_Ioi (fun y : ℝ ↦ Real.exp (-c * y) * (1 + y) ^ c) 0 hr
  have hshift : ∀ k : ℝ → ℝ, ∫ y in Set.Ioi (0 : ℝ), k (1 + y) = ∫ u in Set.Ioi (1 : ℝ), k u := by
    intro k
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
      ← MeasureTheory.integral_indicator measurableSet_Ioi,
      show (fun y : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y ↦ k (1 + y)) y) =
        fun y : ℝ ↦ (Set.Ioi (1 : ℝ)).indicator k (1 + y) from by
        ext y; simp only [Set.indicator, Set.mem_Ioi]; split_ifs <;> linarith]
    exact MeasureTheory.integral_add_left_eq_self ((Set.Ioi (1 : ℝ)).indicator k) 1
  have h2 : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * (1 + y) ^ c =
      Real.exp c * ∫ u in Set.Ioi (1 : ℝ), Real.exp (-c * u) * u ^ c := by
    have hcongr : ∫ y in Set.Ioi (0 : ℝ), Real.exp (-c * y) * (1 + y) ^ c =
        ∫ y in Set.Ioi (0 : ℝ), Real.exp c * (Real.exp (-c * (1 + y)) * (1 + y) ^ c) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hcongr, hshift (fun u ↦ Real.exp c * (Real.exp (-c * u) * u ^ c)),
      MeasureTheory.integral_const_mul]
  have h3 : ∫ u in Set.Ioi (1 : ℝ), Real.exp (-c * u) * u ^ c =
      c ^ (-(c + 1)) * Real.upperIncompleteGamma (c + 1) c := by
    have heq : Set.EqOn (fun u : ℝ ↦ Real.exp (-c * u) * u ^ c)
        (fun u : ℝ ↦ c ^ (-c) * ((c * u) ^ c * Real.exp (-(c * u)))) (Set.Ioi (1 : ℝ)) := by
      intro u hu
      have hu0 : 0 ≤ u := zero_le_one.trans (le_of_lt hu)
      calc
        Real.exp (-c * u) * u ^ c
          = Real.exp (-(c * u)) * (c ^ (-c) * c ^ c * u ^ c) := by
            rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, one_mul]; congr 2; ring
        _ = c ^ (-c) * ((c * u) ^ c * Real.exp (-(c * u))) := by
            rw [Real.mul_rpow hc.le hu0]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul]
    have hscale := MeasureTheory.integral_comp_mul_left_Ioi
      (fun t : ℝ ↦ t ^ c * Real.exp (-t)) 1 hc
    simp only [smul_eq_mul, mul_one] at hscale
    rw [hscale, Real.upperIncompleteGamma_eq_integral hc.le, show (c + 1 : ℝ) - 1 = c by ring,
      ← mul_assoc,
      show c ^ (-c) * c⁻¹ = c ^ (-(c + 1)) by
        rw [← Real.rpow_neg_one c, ← Real.rpow_add hc]; congr 1; ring]
  rw [h1, h2, h3]; ring

private lemma neg_one_pow_mul_ringChoose_recurrence (α : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n + 1) * Ring.choose α (n + 1) =
      ((-1 : ℝ) ^ n * Ring.choose α n) * (((n : ℝ) - α) / ((n : ℝ) + 1)) := by
  rw [ringChoose_succ, pow_succ]; ring

private lemma neg_one_pow_mul_ringChoose_const_sign (α : ℝ) :
    (∀ k : ℕ, 0 ≤ (-1 : ℝ) ^ (k + Nat.ceil α) * Ring.choose α (k + Nat.ceil α)) ∨
      (∀ k : ℕ, (-1 : ℝ) ^ (k + Nat.ceil α) * Ring.choose α (k + Nat.ceil α) ≤ 0) := by
  set N := Nat.ceil α
  have hstep : ∀ k : ℕ, 0 ≤ (((k + N : ℕ) : ℝ) - α) / (((k + N : ℕ) : ℝ) + 1) := fun k ↦ by
    have hNk : (N : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N k
    exact div_nonneg (sub_nonneg.mpr ((Nat.le_ceil α).trans hNk)) (by positivity)
  rcases le_total 0 ((-1 : ℝ) ^ N * Ring.choose α N) with hpos | hneg
  · refine Or.inl fun k ↦ ?_
    induction k with
    | zero => simpa using hpos
    | succ k ih =>
      rw [Nat.succ_add, neg_one_pow_mul_ringChoose_recurrence]
      exact mul_nonneg ih (hstep k)
  · refine Or.inr fun k ↦ ?_
    induction k with
    | zero => simpa using hneg
    | succ k ih =>
      rw [Nat.succ_add, neg_one_pow_mul_ringChoose_recurrence]
      exact mul_nonpos_of_nonpos_of_nonneg ih (hstep k)

private lemma abs_neg_one_pow_mul (α : ℝ) (n : ℕ) :
    |(-1 : ℝ) ^ n * Ring.choose α n| = |Ring.choose α n| := by simp [abs_mul]

private lemma summable_abs_ringChoose_mul_pow {α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ ↦ |Ring.choose α n| * t ^ n) := by
  have hsum := (hasSum_ringChoose_one_sub α (x := t) (by rwa [abs_of_nonneg ht0])).summable
  set N := Nat.ceil α
  have htail := (summable_nat_add_iff N).mpr hsum
  refine (summable_nat_add_iff N).mp ?_
  rcases neg_one_pow_mul_ringChoose_const_sign α with hpos | hneg
  · exact htail.congr fun k ↦ by rw [← abs_neg_one_pow_mul, abs_of_nonneg (hpos k)]
  · exact htail.neg.congr fun k ↦ by rw [← abs_neg_one_pow_mul, abs_of_nonpos (hneg k)]; ring

private lemma tsum_abs_ringChoose_mul_pow_le {α t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' n : ℕ, |Ring.choose α n| * t ^ n ≤
      (1 - t) ^ α + 2 * ∑ n ∈ Finset.range (Nat.ceil α), |Ring.choose α n| * t ^ n := by
  set N := Nat.ceil α
  have hhas := hasSum_ringChoose_one_sub α (x := t) (by rwa [abs_of_nonneg ht0])
  have h1 := hhas.summable.sum_add_tsum_nat_add N
  rw [hhas.tsum_eq] at h1
  have h2 := (summable_abs_ringChoose_mul_pow (α := α) ht0 ht1).sum_add_tsum_nat_add N
  have hrpow_nn : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht1.le) α
  rcases neg_one_pow_mul_ringChoose_const_sign α with hpos | hneg
  · have htail_eq : (∑' k : ℕ, |Ring.choose α (k + N)| * t ^ (k + N)) =
        ∑' k : ℕ, (-1 : ℝ) ^ (k + N) * Ring.choose α (k + N) * t ^ (k + N) := by
      congr 1; ext k; rw [← abs_neg_one_pow_mul, abs_of_nonneg (hpos k)]
    rw [htail_eq] at h2
    have hdiff : ∑ n ∈ Finset.range N, |Ring.choose α n| * t ^ n -
        ∑ n ∈ Finset.range N, (-1) ^ n * Ring.choose α n * t ^ n ≤
        2 * ∑ n ∈ Finset.range N, |Ring.choose α n| * t ^ n := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hneg_le : -((-1 : ℝ) ^ n * Ring.choose α n) ≤ |Ring.choose α n| := by
        rw [← abs_neg_one_pow_mul α n]; exact neg_le_abs _
      nlinarith [pow_nonneg ht0 n]
    linarith
  · have htail_eq : (∑' k : ℕ, |Ring.choose α (k + N)| * t ^ (k + N)) =
        -(∑' k : ℕ, (-1 : ℝ) ^ (k + N) * Ring.choose α (k + N) * t ^ (k + N)) := by
      rw [← tsum_neg]; congr 1; ext k; rw [← abs_neg_one_pow_mul, abs_of_nonpos (hneg k)]; ring
    rw [htail_eq] at h2
    have hsum_le : ∑ n ∈ Finset.range N, |Ring.choose α n| * t ^ n +
        ∑ n ∈ Finset.range N, (-1) ^ n * Ring.choose α n * t ^ n ≤
        2 * ∑ n ∈ Finset.range N, |Ring.choose α n| * t ^ n := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hle_abs : (-1 : ℝ) ^ n * Ring.choose α n ≤ |Ring.choose α n| := by
        rw [← abs_neg_one_pow_mul α n]; exact le_abs_self _
      nlinarith [pow_nonneg ht0 n]
    linarith

/-- Series representation of the CIGF of `Erlang(2, r)` (`paper_arXiv.tex:340`, Eq. (6)):
for `0 < r`, `-(1 / 2) < α`, and `0 < β`,
$G_X(\alpha, \beta) = \frac{1}{r} \sum_{n=0}^{\infty} \binom{\alpha}{n}(-1)^n
\Gamma(n + \beta + 1, n + \beta) e^{n + \beta} (n + \beta)^{-(n + \beta + 1)}$. -/
theorem hasSum_cigf_erlang2Measure {r α β : ℝ} (hr : 0 < r) (hα : -(1 / 2 : ℝ) < α) (hβ : 0 < β) :
    HasSum (fun n : ℕ ↦ r⁻¹ * (Ring.choose α n * (-1 : ℝ) ^ n *
      Real.upperIncompleteGamma ((n : ℝ) + β + 1) ((n : ℝ) + β) * Real.exp ((n : ℝ) + β) *
      ((n : ℝ) + β) ^ (-(((n : ℝ) + β) + 1)))) (cigf (erlang2Measure r) α β) := by
  let s : ℝ → ℝ := fun x ↦ (1 + r * x) * Real.exp (-r * x)
  let F : ℕ → ℝ → ℝ := fun n x ↦ Ring.choose α n * (-1 : ℝ) ^ n * s x ^ ((n : ℝ) + β)
  let f : ℝ → ℝ := fun x ↦ (1 - s x) ^ α * s x ^ β
  let bound : ℕ → ℝ → ℝ := fun n x ↦ |Ring.choose α n| * s x ^ n * s x ^ β
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  have hs_pos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 < s x := fun x hx ↦
    mul_pos (by linarith [mul_pos hr hx]) (Real.exp_pos _)
  have hs_lt : ∀ x ∈ Set.Ioi (0 : ℝ), s x < 1 := fun x hx ↦ by
    simpa [s, neg_mul] using one_add_mul_exp_neg_lt_one (mul_pos hr hx)
  have hs_meas : Measurable s :=
    ((measurable_const.add (measurable_const.mul measurable_id)).mul
      ((measurable_const.mul measurable_id).exp))
  have hF_meas : ∀ n, AEStronglyMeasurable (F n) μ := fun n ↦
    ((hs_meas.pow_const ((n : ℝ) + β)).const_mul _).aestronglyMeasurable
  have h_bound : ∀ n, ∀ᵐ x ∂μ, ‖F n x‖ ≤ bound n x := fun n ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hsx := hs_pos x hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_pos (Real.rpow_pos_of_pos hsx _), Real.rpow_add hsx, Real.rpow_natCast]
    dsimp only [bound]; ring_nf; exact le_rfl
  have h_summable : ∀ᵐ x ∂μ, Summable fun n ↦ bound n x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (summable_abs_ringChoose_mul_pow (hs_pos x hx).le (hs_lt x hx)).mul_right _
  have hbound_meas : AEStronglyMeasurable (fun x ↦ ∑' n, bound n x) μ := by
    have hpart : ∀ k : ℕ, Measurable fun x ↦ ∑ n ∈ Finset.range k, bound n x := fun k ↦
      Finset.measurable_sum (Finset.range k) fun n _ ↦
        (((hs_meas.pow_const n).const_mul _).mul (hs_meas.pow_const β))
    exact aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hpart k).aestronglyMeasurable)
      (h_summable.mono fun x hx ↦ hx.hasSum.tendsto_sum_nat)
  have hf_int : IntegrableOn f (Set.Ioi 0) := by
    have hdom : (α, β) ∈ cigfDomain (erlang2Measure r) :=
      (mem_cigfDomain_erlang2Measure_iff hr).mpr ⟨hα, hβ⟩
    rw [mem_cigfDomain_iff, supportInterval_erlang2Measure hr] at hdom
    refine hdom.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [cdf_erlang2Measure_of_nonneg hr hx.le, survivalFun_erlang2Measure_of_nonneg hr hx.le]
    dsimp only [f, s]; congr 2; ring
  have hsum_part : IntegrableOn
      (fun x ↦ 2 * ∑ n ∈ Finset.range (Nat.ceil α), |Ring.choose α n| * s x ^ ((n : ℝ) + β))
      (Set.Ioi 0) := by
    refine Integrable.const_mul ?_ 2
    induction Finset.range (Nat.ceil α) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (((integrableOn_survivalFun_erlang2Measure_rpow hr
        (by positivity : 0 < (a : ℝ) + β)).congr_fun
        (fun x hx ↦ by rw [survivalFun_erlang2Measure_of_nonneg hr hx.le])
        measurableSet_Ioi).const_mul _).add ih
  have hbound_int : Integrable (fun x ↦ ∑' n, bound n x) μ := by
    refine (hf_int.add hsum_part).mono' hbound_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hsx_pos := hs_pos x hx
    rw [Real.norm_of_nonneg (tsum_nonneg fun n ↦
      mul_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hsx_pos.le _))
        (Real.rpow_nonneg hsx_pos.le _))]
    have htsum_eq : ∑' n, bound n x = (∑' n, |Ring.choose α n| * s x ^ n) * s x ^ β := by
      simpa [bound] using tsum_mul_right (f := fun n ↦ |Ring.choose α n| * s x ^ n) (a := s x ^ β)
    rw [htsum_eq]
    refine (mul_le_mul_of_nonneg_right (tsum_abs_ringChoose_mul_pow_le hsx_pos.le (hs_lt x hx))
      (Real.rpow_nonneg hsx_pos.le _)).trans_eq ?_
    dsimp only [Pi.add_apply, f]
    rw [add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← Real.rpow_natCast (s x) n, ← Real.rpow_add hsx_pos]
  have h_lim : ∀ᵐ x ∂μ, HasSum (fun n ↦ F n x) (f x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hhas := (hasSum_ringChoose_one_sub α (x := s x)
      (by rw [abs_of_pos (hs_pos x hx)]; exact hs_lt x hx)).mul_right (s x ^ β)
    refine hhas.congr_fun fun n ↦ ?_
    dsimp only [F]; rw [Real.rpow_add (hs_pos x hx), Real.rpow_natCast]; ring
  have hmain := MeasureTheory.hasSum_integral_of_dominated_convergence
    bound hF_meas h_bound h_summable hbound_int h_lim
  have hf_eq : ∫ x, f x ∂μ = cigf (erlang2Measure r) α β := by
    rw [cigf_def, supportInterval_erlang2Measure hr]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [cdf_erlang2Measure_of_nonneg hr hx.le, survivalFun_erlang2Measure_of_nonneg hr hx.le]
    dsimp only [f, s]; congr 2; ring
  rw [hf_eq] at hmain
  refine hmain.congr_fun fun n ↦ ?_
  dsimp only [F, μ, s]; rw [MeasureTheory.integral_const_mul]
  have hint_eq :
      ∫ x in Set.Ioi (0 : ℝ), ((1 + r * x) * Real.exp (-r * x)) ^ ((n : ℝ) + β) =
        ∫ x in Set.Ioi (0 : ℝ),
          Real.exp (-((n : ℝ) + β) * r * x) * (1 + r * x) ^ ((n : ℝ) + β) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.mul_rpow (by linarith [mul_pos hr hx]) (Real.exp_pos _).le, ← Real.exp_mul,
      mul_comm ((1 + r * x) ^ _)]
    congr 2; ring
  rw [hint_eq, integral_exp_neg_mul_one_add_rpow_Ioi hr (by positivity)]; ring

/-- Series formula Eq. (6) for `cigf (erlang2Measure r) α β` in `tsum` form. -/
theorem cigf_erlang2Measure_eq_tsum {r α β : ℝ} (hr : 0 < r)
    (hα : -(1 / 2 : ℝ) < α) (hβ : 0 < β) :
    cigf (erlang2Measure r) α β =
      ∑' n : ℕ, r⁻¹ * (Ring.choose α n * (-1 : ℝ) ^ n *
        Real.upperIncompleteGamma ((n : ℝ) + β + 1) ((n : ℝ) + β) * Real.exp ((n : ℝ) + β) *
        ((n : ℝ) + β) ^ (-(((n : ℝ) + β) + 1))) :=
  (hasSum_cigf_erlang2Measure hr hα hβ).tsum_eq.symm

end Example21

/-! ### Example 3.1: Erlang(2, r) Chernoff bound and exact infimum -/

section Example31

/-- Moment generating function of `Erlang(2, r)` (`paper_arXiv.tex:811-812`):
$M_X(s) = \mathbb{E}[e^{s X}] = r^2 (r - s)^{-2}$ for $s \in (-\infty, r)$. -/
theorem mgf_id_erlang2Measure {r : ℝ} (hr : 0 < r) {s : ℝ} (hs : s < r) :
    ProbabilityTheory.mgf id (erlang2Measure r) s = r ^ 2 * (r - s) ^ (-2 : ℝ) := by
  rw [erlang2Measure_def, TauCeti.Probability.mgf_id_gammaMeasure (by norm_num) hr hs]
  have hrs : 0 < r - s := sub_pos.mpr hs
  rw [show 1 - s / r = (r - s) / r by field_simp [hr.ne'],
    Real.rpow_neg (div_nonneg hrs.le hr.le), Real.div_rpow hrs.le hr.le, inv_div,
    div_eq_mul_inv, ← Real.rpow_neg hrs.le]
  norm_cast

/-- Example 3.1 Chernoff upper bound (`paper_arXiv.tex:815-817`): for `0 < r`, `0 < α`, `0 < β`,
$s_1 \in (-r, 0)$, $s_2 \in (0, r)$ with $\alpha s_1 + \beta s_2 > 0$,
$G_X(\alpha, \beta) \le (\alpha s_1 + \beta s_2)^{-1}
\frac{r^{2(\alpha+\beta)}}{(r - s_1)^{2\alpha}(r - s_2)^{2\beta}}$. -/
theorem erlang2_chernoff_bound {r α β s₁ s₂ : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (hs₁ : s₁ ∈ Set.Ioo (-r) 0) (hs₂ : s₂ ∈ Set.Ioo 0 r) (hpos : 0 < α * s₁ + β * s₂) :
    cigf (erlang2Measure r) α β ≤
      (α * s₁ + β * s₂)⁻¹ *
        (r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - s₂) ^ (2 * β))) := by
  have : IsProbabilityMeasure (erlang2Measure r) := isProbabilityMeasure_erlang2Measure hr
  have h0 : erlang2Measure r (Set.Iio 0) = 0 := by
    rw [erlang2Measure_def]
    exact measure_mono_null (fun x hx ↦ not_lt.mpr (le_of_lt hx))
      (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure 2 r))
  have hmgf : ∀ s ∈ Set.Ioo (-r) r,
      Integrable (fun x : ℝ ↦ Real.exp (s * x)) (erlang2Measure r) := fun s hs ↦ by
    rw [erlang2Measure_def]
    exact TauCeti.Probability.integrable_exp_mul_id_gammaMeasure (by norm_num) hr hs.2
  have hle := cigf_le_inv_mul_mgf h0 hmgf hs₁ hs₂ hα hβ hpos
  have hs₁_lt : s₁ < r := hs₁.2.trans (hs₂.1.trans hs₂.2)
  rw [mgf_id_erlang2Measure hr hs₁_lt, mgf_id_erlang2Measure hr hs₂.2] at hle
  have hrs₁ : 0 < r - s₁ := sub_pos.mpr hs₁_lt
  have hrs₂ : 0 < r - s₂ := sub_pos.mpr hs₂.2
  have hmgf_pow : ∀ {d γ : ℝ}, 0 < d →
      (r ^ 2 * d ^ (-2 : ℝ)) ^ γ = r ^ (2 * γ) * d ^ (-(2 * γ)) := fun {d γ} hd ↦ by
    rw [Real.mul_rpow (sq_nonneg r) (Real.rpow_nonneg hd.le _),
      ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_mul hd.le, Nat.cast_ofNat]
    ring_nf
  rw [hmgf_pow hrs₁, hmgf_pow hrs₂] at hle
  refine hle.trans_eq ?_
  rw [mul_assoc, Real.rpow_neg hrs₁.le, Real.rpow_neg hrs₂.le,
    ← show r ^ (2 * α) * r ^ (2 * β) = r ^ (2 * (α + β)) by rw [← Real.rpow_add hr]; ring_nf]
  ring

/-- Lower bound on the Chernoff objective in Example 3.1 (`paper_arXiv.tex:816-818`). -/
theorem erlang2_chernoff_rhs_ge {r α β s₁ s₂ : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β)
    (hs₁ : s₁ ∈ Set.Ioo (-r) 0) (hs₂ : s₂ ∈ Set.Ioo 0 r) (hpos : 0 < α * s₁ + β * s₂) :
    r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β) ≤
      (α * s₁ + β * s₂)⁻¹ *
        (r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - s₂) ^ (2 * β))) := by
  let t : ℝ := -s₁ / r
  let u : ℝ := s₂ / r
  let s : ℝ := β * u - α * t
  have ht_pos : 0 < t := div_pos (neg_pos.mpr hs₁.2) hr
  have ht_lt : t < 1 := (div_lt_one hr).mpr (by linarith [hs₁.1])
  have hu_lt : u < 1 := (div_lt_one hr).mpr hs₂.2
  have hs_pos : 0 < s := by
    have hmul : r * s = α * s₁ + β * s₂ := by dsimp only [s, t, u]; field_simp [hr.ne']; ring
    nlinarith
  have hs_lt : s < β := by dsimp only [s]; nlinarith [div_pos hs₂.1 hr]
  have hβs_pos : 0 < β - s := sub_pos.mpr hs_lt
  have h1t : 0 < 1 + t := by linarith
  have h1u : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1sβ_pos : 0 < 1 - s / β := sub_pos.mpr ((div_lt_one hβ).mpr hs_lt)
  have h1u_factor : 1 - u = (1 - s / β) * (1 - α * t / (β - s)) := by
    have hu_eq : u = (s + α * t) / β := by dsimp only [s]; field_simp [hβ.ne']; ring
    rw [hu_eq]; field_simp [hβ.ne', hβs_pos.ne']; ring
  have hfactor_pos : 0 < 1 - α * t / (β - s) := by nlinarith [h1u, h1u_factor]
  have h1t_exp : (1 + t) ^ (2 * α) ≤ Real.exp (2 * α * t) := by
    refine (Real.rpow_le_rpow h1t.le (by simpa [add_comm] using Real.add_one_le_exp t)
      (by positivity)).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring
  have h1u_exp : (1 - u) ^ (2 * β) ≤ (1 - s / β) ^ (2 * β) * Real.exp (-2 * α * t) := by
    have hfac_exp : 1 - α * t / (β - s) ≤ Real.exp (-α * t / β) := by
      have h1 : 1 - α * t / (β - s) ≤ Real.exp (-(α * t / (β - s))) := by
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(α * t / (β - s)))
      have hdiv := div_le_div_of_nonneg_left (mul_nonneg hα.le ht_pos.le) hβs_pos
        (by linarith : β - s ≤ β)
      exact h1.trans (Real.exp_le_exp.mpr
        (by rw [show -α * t / β = -(α * t / β) by ring]; exact neg_le_neg hdiv))
    have hfac_pow : (1 - α * t / (β - s)) ^ (2 * β) ≤ Real.exp (-2 * α * t) := by
      refine (Real.rpow_le_rpow hfactor_pos.le hfac_exp (by positivity)).trans_eq ?_
      rw [← Real.exp_mul]; congr 1; field_simp [hβ.ne']
    rw [h1u_factor, Real.mul_rpow h1sβ_pos.le hfactor_pos.le]
    exact mul_le_mul_of_nonneg_left hfac_pow (Real.rpow_nonneg h1sβ_pos.le _)
  have hprod_tu : (1 + t) ^ (2 * α) * (1 - u) ^ (2 * β) ≤ (1 - s / β) ^ (2 * β) := by
    refine (mul_le_mul h1t_exp h1u_exp (Real.rpow_nonneg h1u.le _)
      (Real.exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add, show 2 * α * t + -2 * α * t = 0 by ring,
      Real.exp_zero, mul_one]
  have hweighted :
      s * (1 - s / β) ^ (2 * β) ≤ (2 : ℝ) ^ (2 * β) * (β / (1 + 2 * β)) ^ (1 + 2 * β) := by
    let d : ℝ := 1 + 2 * β
    have hd : d ≠ 0 := by dsimp only [d]; positivity
    let w₁ : ℝ := 1 / d; let w₂ : ℝ := (2 * β) / d
    let p₁ : ℝ := d * (s / β); let p₂ : ℝ := d / (2 * β) * (1 - s / β)
    have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := w₁) (w₂ := w₂) (p₁ := p₁) (p₂ := p₂)
      (by positivity) (by positivity) (by positivity) (by positivity)
      (by dsimp only [w₁, w₂, d]; field_simp [hd])
    rw [show w₁ * p₁ + w₂ * p₂ = 1 by dsimp only [w₁, w₂, p₁, p₂]; field_simp [hd, hβ.ne']; ring]
      at hgm
    have hpow := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)) hgm
      (show (0 : ℝ) ≤ d by dsimp only [d]; positivity)
    rw [Real.one_rpow, Real.mul_rpow (Real.rpow_nonneg (by positivity) _)
        (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show w₁ * d = 1 by dsimp only [w₁]; field_simp [hd],
      show w₂ * d = 2 * β by dsimp only [w₂]; field_simp [hd],
      Real.rpow_one, show p₂ ^ (2 * β) = (d / (2 * β)) ^ (2 * β) * (1 - s / β) ^ (2 * β)
        from Real.mul_rpow (by positivity) h1sβ_pos.le] at hpow
    have hcoeff : (d / β) * (d / (2 * β)) ^ (2 * β) * (s * (1 - s / β) ^ (2 * β)) ≤ 1 := by
      refine hpow.trans_eq' ?_; dsimp only [p₁]; ring
    refine ((le_div_iff₀' (by positivity :
      0 < (d / β) * (d / (2 * β)) ^ (2 * β))).mpr hcoeff).trans_eq ?_
    rw [Real.div_rpow (by positivity) (by positivity), Real.div_rpow hβ.le (by positivity),
      Real.rpow_add hβ, Real.rpow_one, Real.rpow_add (by positivity : (0 : ℝ) < d),
      Real.rpow_one, Real.mul_rpow zero_le_two hβ.le]
    have h2b : (0 : ℝ) < (2 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos zero_lt_two _
    have hbb : (0 : ℝ) < β ^ (2 * β) := Real.rpow_pos_of_pos hβ _
    have hdb : (0 : ℝ) < d ^ (2 * β) := Real.rpow_pos_of_pos (by dsimp only [d]; positivity) _
    field_simp [hβ.ne', h2b.ne', hbb.ne', hdb.ne', hd]
  have hdenom_le :
      r * s * ((1 + t) ^ (2 * α) * (1 - u) ^ (2 * β)) ≤
        r * ((2 : ℝ) ^ (2 * β) * (β / (1 + 2 * β)) ^ (1 + 2 * β)) := by
    refine (mul_le_mul_of_nonneg_left hprod_tu (mul_nonneg hr.le hs_pos.le)).trans ?_
    exact (show r * s * (1 - s / β) ^ (2 * β) = r * (s * (1 - s / β) ^ (2 * β)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hweighted hr.le)
  have hlhs_eq : r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β) =
      (r * ((2 : ℝ) ^ (2 * β) * (β / (1 + 2 * β)) ^ (1 + 2 * β)))⁻¹ := by
    rw [Real.div_rpow (by positivity) hβ.le, Real.div_rpow hβ.le (by positivity)]
    have h2b : (0 : ℝ) < (2 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos zero_lt_two _
    have hbb : (0 : ℝ) < β ^ (1 + 2 * β) := Real.rpow_pos_of_pos hβ _
    have h12b : (0 : ℝ) < (1 + 2 * β) ^ (1 + 2 * β) := Real.rpow_pos_of_pos (by positivity) _
    field_simp [hr.ne', h2b.ne', hbb.ne', h12b.ne']
  have hrhs_eq : (α * s₁ + β * s₂)⁻¹ *
      (r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - s₂) ^ (2 * β))) =
      (r * s * ((1 + t) ^ (2 * α) * (1 - u) ^ (2 * β)))⁻¹ := by
    rw [show α * s₁ + β * s₂ = r * s by dsimp only [s, t, u]; field_simp [hr.ne']; ring,
      show r - s₁ = r * (1 + t) by dsimp only [t]; field_simp [hr.ne']; ring,
      show r - s₂ = r * (1 - u) by dsimp only [u]; field_simp [hr.ne'],
      Real.mul_rpow hr.le h1t.le, Real.mul_rpow hr.le h1u.le]
    have hpow_r : r ^ (2 * α) * r ^ (2 * β) = r ^ (2 * (α + β)) := by
      rw [← Real.rpow_add hr]; ring_nf
    have hrpow_pos : 0 < r ^ (2 * (α + β)) := Real.rpow_pos_of_pos hr _
    rw [show r ^ (2 * α) * (1 + t) ^ (2 * α) * (r ^ (2 * β) * (1 - u) ^ (2 * β)) =
        r ^ (2 * (α + β)) * ((1 + t) ^ (2 * α) * (1 - u) ^ (2 * β)) by rw [← hpow_r]; ring,
      div_mul_cancel_left₀ hrpow_pos.ne', ← mul_inv]
  rw [hlhs_eq, hrhs_eq]
  exact inv_anti₀ (by positivity) hdenom_le

/-- Limit of the Chernoff upper bound in Example 3.1 along `s₂ = r / (1 + 2 * β)` as
`s₁ → 0⁻`. -/
theorem tendsto_erlang2_chernoff_rhs {r α β : ℝ} (hr : 0 < r) (hβ : 0 < β) :
    Tendsto (fun s₁ : ℝ ↦
      (α * s₁ + β * (r / (1 + 2 * β)))⁻¹ *
        (r ^ (2 * (α + β)) /
          ((r - s₁) ^ (2 * α) * (r - r / (1 + 2 * β)) ^ (2 * β))))
      (𝓝[<] 0)
      (𝓝 (r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β))) := by
  let g : ℝ → ℝ := fun s₁ ↦
    (α * s₁ + β * (r / (1 + 2 * β)))⁻¹ *
      (r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - r / (1 + 2 * β)) ^ (2 * β)))
  have hcont : ContinuousAt g 0 := by
    have h1 : ContinuousAt (fun s₁ : ℝ ↦ (α * s₁ + β * (r / (1 + 2 * β)))⁻¹) 0 := by
      refine ContinuousAt.inv₀ (by fun_prop) ?_; simp only [mul_zero, zero_add]; positivity
    have h2 : ContinuousAt (fun s₁ : ℝ ↦ (r - s₁) ^ (2 * α)) 0 :=
      ContinuousAt.rpow (by fun_prop) continuousAt_const (Or.inl (by simpa using hr.ne'))
    have h3 : ContinuousAt (fun s₁ : ℝ ↦
        r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - r / (1 + 2 * β)) ^ (2 * β))) 0 := by
      refine ContinuousAt.div continuousAt_const (h2.mul continuousAt_const) ?_
      simp only [sub_zero]
      have hdiff_pos : 0 < r - r / (1 + 2 * β) := sub_pos.mpr (div_lt_self hr (by linarith))
      exact mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.rpow_pos_of_pos hdiff_pos _).ne'
    exact h1.mul h3
  have hval : g 0 = r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β) := by
    dsimp only [g]; simp only [mul_zero, zero_add, sub_zero]
    rw [show r - r / (1 + 2 * β) = (2 * β / (1 + 2 * β)) * r by
        field_simp [show (1 + 2 * β : ℝ) ≠ 0 by positivity]; ring,
      Real.mul_rpow (by positivity) hr.le,
      show r ^ (2 * (α + β)) = r ^ (2 * α) * r ^ (2 * β) by rw [← Real.rpow_add hr]; ring_nf,
      Real.div_rpow (by positivity) (by positivity), Real.div_rpow (by positivity) hβ.le,
      Real.rpow_add (by positivity : (0 : ℝ) < 1 + 2 * β), Real.rpow_one,
      Real.rpow_add hβ, Real.rpow_one, Real.mul_rpow zero_le_two hβ.le]
    have h2b : (0 : ℝ) < (2 : ℝ) ^ (2 * β) := Real.rpow_pos_of_pos zero_lt_two _
    have hbb : (0 : ℝ) < β ^ (2 * β) := Real.rpow_pos_of_pos hβ _
    have h12b : (0 : ℝ) < (1 + 2 * β) ^ (2 * β) := Real.rpow_pos_of_pos (by positivity) _
    have hr2a : (0 : ℝ) < r ^ (2 * α) := Real.rpow_pos_of_pos hr _
    have hr2b : (0 : ℝ) < r ^ (2 * β) := Real.rpow_pos_of_pos hr _
    field_simp [hr.ne', hβ.ne', h2b.ne', hbb.ne', h12b.ne', hr2a.ne', hr2b.ne',
      show (1 + 2 * β : ℝ) ≠ 0 by positivity]
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma eventually_mem_chernoff_nhdsLT {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    ∀ᶠ s₁ in 𝓝[<] 0, s₁ ∈ Set.Ioo (-r) 0 ∧ 0 < α * s₁ + β * (r / (1 + 2 * β)) := by
  let s₂ : ℝ := r / (1 + 2 * β)
  have hs₂ : 0 < s₂ := by positivity
  let δ : ℝ := min r (β * s₂ / α)
  have hδ : 0 < δ := lt_min hr (div_pos (mul_pos hβ hs₂) hα)
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hδ)] with s₁ hs₁
  refine ⟨⟨(neg_le_neg (min_le_left _ _)).trans_lt hs₁.1, hs₁.2⟩, ?_⟩
  have hmul := mul_lt_mul_of_pos_left ((neg_le_neg (min_le_right _ _)).trans_lt hs₁.1) hα
  have heq : α * -(β * s₂ / α) = -(β * s₂) := by field_simp [hα.ne']
  linarith

/-- Example 3.1 CIGF upper bound (`paper_arXiv.tex:815-819`): for `0 < r`, `0 < α`, `0 < β`,
$G_X(\alpha, \beta) \le \frac{1}{r \cdot 2^{2\beta}}
\left(\frac{1 + 2\beta}{\beta}\right)^{1 + 2\beta}$. -/
theorem cigf_erlang2Measure_le_chernoff_inf {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    cigf (erlang2Measure r) α β ≤
      r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β) := by
  have hs₂ : r / (1 + 2 * β) ∈ Set.Ioo 0 r := ⟨by positivity, div_lt_self hr (by linarith)⟩
  have hev : ∀ᶠ s₁ in 𝓝[<] 0,
      cigf (erlang2Measure r) α β ≤
        (α * s₁ + β * (r / (1 + 2 * β)))⁻¹ *
          (r ^ (2 * (α + β)) / ((r - s₁) ^ (2 * α) * (r - r / (1 + 2 * β)) ^ (2 * β))) := by
    filter_upwards [eventually_mem_chernoff_nhdsLT hr hα hβ] with s₁ ⟨hs₁_r, hpos⟩
    exact erlang2_chernoff_bound hr hα hβ hs₁_r hs₂ hpos
  exact ge_of_tendsto (tendsto_erlang2_chernoff_rhs hr hβ) hev

/-- Exact infimum of the Chernoff upper bound in Example 3.1 (`paper_arXiv.tex:816-818`). -/
theorem sInf_erlang2_chernoff_rhs {r α β : ℝ} (hr : 0 < r) (hα : 0 < α) (hβ : 0 < β) :
    sInf ((fun p : ℝ × ℝ ↦
      (α * p.1 + β * p.2)⁻¹ *
        (r ^ (2 * (α + β)) / ((r - p.1) ^ (2 * α) * (r - p.2) ^ (2 * β)))) ''
      {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-r) 0 ∧ p.2 ∈ Set.Ioo 0 r ∧ 0 < α * p.1 + β * p.2}) =
      r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β) := by
  let obj : ℝ × ℝ → ℝ := fun p ↦
    (α * p.1 + β * p.2)⁻¹ *
      (r ^ (2 * (α + β)) / ((r - p.1) ^ (2 * α) * (r - p.2) ^ (2 * β)))
  let dom : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-r) 0 ∧ p.2 ∈ Set.Ioo 0 r ∧ 0 < α * p.1 + β * p.2}
  let c : ℝ := r⁻¹ * (1 / (2 : ℝ) ^ (2 * β)) * ((1 + 2 * β) / β) ^ (1 + 2 * β)
  let s₂ : ℝ := r / (1 + 2 * β)
  have hs₂ : s₂ ∈ Set.Ioo 0 r := ⟨by positivity, div_lt_self hr (by linarith)⟩
  let δ : ℝ := min r (β * s₂ / α)
  have hδ : 0 < δ := lt_min hr (div_pos (mul_pos hβ hs₂.1) hα)
  have hne : (obj '' dom).Nonempty := by
    refine ⟨obj (-δ / 2, s₂), ⟨-δ / 2, s₂⟩, ⟨⟨?_, by linarith⟩, hs₂, ?_⟩, rfl⟩
    · linarith [min_le_left r (β * s₂ / α)]
    · have hlt : -(β * s₂ / α) < -δ / 2 := by
        dsimp only [δ]; linarith [min_le_right r (β * s₂ / α), hs₂.1]
      have hmul := mul_lt_mul_of_pos_left hlt hα
      have heq : α * -(β * s₂ / α) = -(β * s₂) := by field_simp [hα.ne']
      linarith
  have hlower : ∀ y ∈ obj '' dom, c ≤ y := by
    rintro y ⟨p, hp, rfl⟩
    exact erlang2_chernoff_rhs_ge hr hα hβ hp.1 hp.2.1 hp.2.2
  have hbdd : BddBelow (obj '' dom) := ⟨c, hlower⟩
  refine le_antisymm ?_ (le_csInf hne hlower)
  have hev : ∀ᶠ s₁ in 𝓝[<] 0, sInf (obj '' dom) ≤ obj (s₁, s₂) := by
    filter_upwards [eventually_mem_chernoff_nhdsLT hr hα hβ] with s₁ ⟨hs₁_r, hpos⟩
    exact csInf_le hbdd ⟨(s₁, s₂), ⟨hs₁_r, hs₂, hpos⟩, rfl⟩
  exact ge_of_tendsto (tendsto_erlang2_chernoff_rhs hr hβ) hev

end Example31

end Papers.arxiv_2307_14290
