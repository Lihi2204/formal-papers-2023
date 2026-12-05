module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dingyu Wang, "Probabilistic Counting in
   Generalized Turnstile Models", arXiv:2310.14977, https://arxiv.org/abs/2310.14977. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Density
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# The $F$-PCSA Limiting Density $\nu$, Base-2 MGF $\phi$, and Sub-Exponential Tail Bound

This module formalizes Definitions `def:nu` and `def:phi` (`main.tex:505-510`, `541-546`) and
Lemma 4 (`lem:sub_exponential`, `main.tex:723-749`) of Dingyu Wang, *Probabilistic Counting in
Generalized Turnstile Models* (`arXiv:2310.14977`):

* `nu`, `nuTail`, and `nuMeasure`: the density
  $\nu(z, r) = (1 - e^{-2^{-z}}) r \prod_{j=1}^\infty (1 - (1 - e^{-2^{-z-j}}) r)$, its
  telescoping shift identity $\sum_{i \in \mathbb{Z}} \nu(i + u, r) = 1$, and its probability
  measure `nuMeasure r` for $r \in (0, 1]$.
* `phi`: the base-2 moment generating function
  $\phi(t, r) = \int_{-\infty}^\infty 2^{tz} \nu(z, r)\, dz$ (`def:phi`), its integrability, and
  strict positivity on $(0, 1) \times (0, 1]$.
* `tprod_half_one_add_exp_div_two_pow` and `lem_sub_exponential` (`lem:sub_exponential`,
  `main.tex:723-749`): $\mathbb{E}[2^{|X_r|/6}] < 4$ for $r \in [1/2, 1]$, proved via the exact
  telescoping product identity $\prod_{j=1}^\infty \frac{1 + e^{-x/2^j}}{2} = \frac{1 - e^{-x}}{x}$.
-/

public section

namespace Papers.arxiv_2310_14977

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-! ### Definition `def:nu` and Basic Analytical Properties -/

section DensityNu

/-- The $j$-th factor (with $j \in \mathbb{N}$ indexing shift $j + 1 \ge 1$) in the infinite
product defining $\nu(z, r)$ (`def:nu`, `main.tex:505-510`):
`1 - (1 - Real.exp (-(2 : ℝ) ^ (-z - (j + 1)))) * r`. -/
noncomputable def nuFactor (z r : ℝ) (j : ℕ) : ℝ :=
  1 - (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * r

/-- The infinite product tail $\prod_{j=1}^\infty (1 - (1 - e^{-2^{-z-j}}) r)$ in
Definition `def:nu` (`main.tex:505-510`). -/
noncomputable def nuTail (z r : ℝ) : ℝ :=
  ∏' j : ℕ, nuFactor z r j

/-- The density function $\nu : \mathbb{R} \times [0, 1] \to \mathbb{R}$ (`def:nu`,
`main.tex:505-510`):
$$\nu(z, r) = (1 - e^{-2^{-z}}) r \prod_{j=1}^\infty \left(1 - (1 - e^{-2^{-z-j}}) r\right).$$ -/
noncomputable def nu (z r : ℝ) : ℝ :=
  (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r * nuTail z r

/-- The probability measure on $\mathbb{R}$ with density $\nu(\cdot, r)$ with respect to Lebesgue
measure. -/
noncomputable def nuMeasure (r : ℝ) : Measure ℝ :=
  volume.withDensity (fun z ↦ ENNReal.ofReal (nu z r))

/-- Evaluating `nuMeasure r` on a measurable set `s`. -/
theorem nuMeasure_apply (r : ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    nuMeasure r s = ∫⁻ z in s, ENNReal.ofReal (nu z r) := by
  unfold nuMeasure
  exact withDensity_apply _ hs

lemma one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) : 0 < 1 - Real.exp (-x) := by
  have : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

lemma one_sub_exp_neg_le_self {x : ℝ} : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

private lemma two_rpow_neg_sub_nat (z : ℝ) (j : ℕ) :
    (2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-z) * (1 / 2 : ℝ) ^ (j + 1) := by
  rw [sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow, one_div]

lemma nuFactor_pos {z r : ℝ} (hr1 : r ≤ 1) (j : ℕ) : 0 < nuFactor z r j := by
  unfold nuFactor
  have hexp : 0 < Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) := Real.exp_pos _
  have h1 : 0 < 1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) :=
    one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hmul : (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * r ≤
      1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) :=
    mul_le_of_le_one_right h1.le hr1
  linarith

lemma nuFactor_le_one {z r : ℝ} (hr0 : 0 ≤ r) (j : ℕ) : nuFactor z r j ≤ 1 := by
  unfold nuFactor
  have h1 : 0 ≤ 1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) :=
    (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le
  have hmul : 0 ≤ (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * r :=
    mul_nonneg h1 hr0
  linarith

lemma summable_one_sub_nuFactor (z r : ℝ) :
    Summable (fun j : ℕ ↦ -((1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * r)) := by
  apply Summable.neg
  have hgeom : Summable (fun j : ℕ ↦ ((2 : ℝ) ^ (-z) * |r|) * (1 / 2 : ℝ) ^ (j + 1)) := by
    have h0 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (h0.mul_left (1 / 2 : ℝ)).mul_left ((2 : ℝ) ^ (-z) * |r|) |>.congr fun j ↦ by
      rw [pow_succ]; ring
  apply Summable.of_norm_bounded hgeom
  intro j
  rw [Real.norm_eq_abs, abs_mul]
  have h1pos : 0 < 1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) :=
    one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)
  rw [abs_of_pos h1pos]
  calc
    (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * |r|
        ≤ (2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)) * |r| :=
      mul_le_mul_of_nonneg_right one_sub_exp_neg_le_self (abs_nonneg r)
    _ = ((2 : ℝ) ^ (-z) * |r|) * (1 / 2 : ℝ) ^ (j + 1) := by
      rw [two_rpow_neg_sub_nat]; ring

lemma summable_log_nuFactor (z r : ℝ) :
    Summable (fun j : ℕ ↦ Real.log (nuFactor z r j)) := by
  have h := Real.summable_log_one_add_of_summable (summable_one_sub_nuFactor z r)
  exact h.congr fun j ↦ by unfold nuFactor; ring_nf

lemma multipliable_nuFactor {z r : ℝ} (hr1 : r ≤ 1) : Multipliable (nuFactor z r) :=
  Real.multipliable_of_summable_log (nuFactor_pos hr1) (summable_log_nuFactor z r)

/-- Product representation of $\nu(z, r)$ indexed by $\mathbb{N}$: the $0$-th factor is the
head term $(1 - e^{-2^{-z}}) r$ and the $(j + 1)$-st factor is
$1 - (1 - e^{-2^{-z - (j + 1)}}) r$. -/
theorem hasProd_nu_nat {z r : ℝ} (hr1 : r ≤ 1) :
    HasProd
      (fun n : ℕ ↦ if n = 0 then (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r
        else 1 - (1 - Real.exp (-(2 : ℝ) ^ (-z - (n : ℝ)))) * r)
      (nu z r) := by
  let g : ℕ → ℝ := fun n ↦
    if n = 0 then (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r
    else 1 - (1 - Real.exp (-(2 : ℝ) ^ (-z - (n : ℝ)))) * r
  change HasProd g (nu z r)
  have hshift : (fun n : ℕ ↦ g (n + 1)) = nuFactor z r := by
    ext n
    simp [g, nuFactor]
  have h0 : g 0 = (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r := by simp [g]
  unfold nu nuTail
  rw [← h0]
  apply HasProd.zero_mul
  rw [hshift]
  exact (multipliable_nuFactor hr1).hasProd

lemma nuTail_eq_exp_tsum_log {z r : ℝ} (hr1 : r ≤ 1) :
    nuTail z r = Real.exp (∑' j : ℕ, Real.log (nuFactor z r j)) :=
  (Real.rexp_tsum_eq_tprod (nuFactor_pos hr1) (summable_log_nuFactor z r)).symm

lemma nuTail_pos {z r : ℝ} (hr1 : r ≤ 1) : 0 < nuTail z r := by
  rw [nuTail_eq_exp_tsum_log hr1]
  exact Real.exp_pos _

lemma nuTail_le_one {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : nuTail z r ≤ 1 := by
  rw [nuTail_eq_exp_tsum_log hr1, ← Real.exp_zero]
  apply Real.exp_le_exp.mpr
  apply tsum_nonpos
  intro j
  exact Real.log_nonpos (nuFactor_pos hr1 j).le (nuFactor_le_one hr0 j)

lemma nu_pos {z r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) : 0 < nu z r := by
  unfold nu
  exact mul_pos (mul_pos (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)) hr0)
    (nuTail_pos hr1)

lemma nu_nonneg {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : 0 ≤ nu z r := by
  unfold nu
  exact mul_nonneg
    (mul_nonneg (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le hr0)
    (nuTail_pos hr1).le

lemma nu_le_one_sub_exp {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    nu z r ≤ 1 - Real.exp (-(2 : ℝ) ^ (-z)) := by
  unfold nu
  have h1 : 0 ≤ 1 - Real.exp (-(2 : ℝ) ^ (-z)) :=
    (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le
  calc
    (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r * nuTail z r
        ≤ (1 - Real.exp (-(2 : ℝ) ^ (-z))) * 1 * 1 := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hr1 h1
      · exact nuTail_le_one hr0 hr1
      · exact (nuTail_pos hr1).le
      · exact mul_nonneg h1 zero_le_one
    _ = 1 - Real.exp (-(2 : ℝ) ^ (-z)) := by ring

lemma nu_le_nuTail {z r : ℝ} (hr1 : r ≤ 1) : nu z r ≤ nuTail z r := by
  unfold nu
  have h1 : (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r ≤ 1 := by
    have hlt : 1 - Real.exp (-(2 : ℝ) ^ (-z)) ≤ 1 := by
      have := Real.exp_pos (-(2 : ℝ) ^ (-z)); linarith
    have hnn : 0 ≤ 1 - Real.exp (-(2 : ℝ) ^ (-z)) :=
      (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le
    exact (mul_le_of_le_one_right hnn hr1).trans hlt
  exact mul_le_of_le_one_left (nuTail_pos hr1).le h1

lemma nuTail_anti_in_r {z r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (hr₂ : r₂ ≤ 1) :
    nuTail z r₂ ≤ nuTail z r₁ := by
  rw [nuTail_eq_exp_tsum_log hr₂, nuTail_eq_exp_tsum_log (hr.trans hr₂)]
  apply Real.exp_le_exp.mpr
  apply (summable_log_nuFactor z r₂).tsum_le_tsum (fun j ↦ ?_) (summable_log_nuFactor z r₁)
  apply Real.log_le_log (nuFactor_pos hr₂ j)
  unfold nuFactor
  have h1 : 0 ≤ 1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ))) :=
    (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le
  nlinarith

lemma nuTail_sub_one {z r : ℝ} (hr1 : r ≤ 1) :
    nuTail (z - 1) r = (1 - (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r) * nuTail z r := by
  have hshift : (fun j : ℕ ↦ nuFactor (z - 1) r (j + 1)) = nuFactor z r := by
    ext j
    unfold nuFactor
    have : -(z - 1) - ((j + 1 + 1 : ℕ) : ℝ) = -z - ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [this]
  have h0 : nuFactor (z - 1) r 0 = 1 - (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r := by
    unfold nuFactor
    have : -(z - 1) - ((0 + 1 : ℕ) : ℝ) = -z := by push_cast; ring
    rw [this]
  have hprod : HasProd (nuFactor (z - 1) r) (nuFactor (z - 1) r 0 * nuTail z r) := by
    apply HasProd.zero_mul
    rw [hshift]
    exact (multipliable_nuFactor hr1).hasProd
  have ht : nuTail (z - 1) r = nuFactor (z - 1) r 0 * nuTail z r := hprod.tprod_eq
  rw [ht, h0]

/-- Telescoping identity for $\nu$: $\nu(z, r) = \mathrm{nuTail}(z, r) - \mathrm{nuTail}(z - 1, r)$.
-/
theorem nu_eq_nuTail_sub {z r : ℝ} (hr1 : r ≤ 1) :
    nu z r = nuTail z r - nuTail (z - 1) r := by
  rw [nuTail_sub_one hr1]
  unfold nu
  ring

private lemma nuTail_ge_exp_neg_two_mul_rpow {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz : 1 ≤ z) :
    Real.exp (-2 * (2 : ℝ) ^ (-z)) ≤ nuTail z r := by
  rw [nuTail_eq_exp_tsum_log hr1]
  apply Real.exp_le_exp.mpr
  have hsum_geom : HasSum (fun j : ℕ ↦ -2 * ((2 : ℝ) ^ (-z) * (1 / 2 : ℝ) ^ (j + 1)))
      (-2 * (2 : ℝ) ^ (-z)) := by
    have h0 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) 2 := by
      have := hasSum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
      norm_num at this
      exact this
    have h1 : HasSum (fun j : ℕ ↦ (1 / 2 : ℝ) ^ (j + 1)) 1 := by
      have := h0.mul_left (1 / 2 : ℝ)
      norm_num at this
      exact this.congr_fun fun j ↦ by rw [pow_succ]; ring
    simpa using (h1.mul_left ((2 : ℝ) ^ (-z))).mul_left (-2)
  rw [← hsum_geom.tsum_eq]
  apply hsum_geom.summable.tsum_le_tsum (fun j ↦ ?_) (summable_log_nuFactor z r)
  set a := (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * r
  have ha0 : 0 ≤ a :=
    mul_nonneg (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le hr0
  have ha_le : a ≤ (2 : ℝ) ^ (-z) * (1 / 2 : ℝ) ^ (j + 1) := by
    calc
      a ≤ (1 - Real.exp (-(2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)))) * 1 :=
        mul_le_mul_of_nonneg_left hr1
          (one_sub_exp_neg_pos (Real.rpow_pos_of_pos (by norm_num) _)).le
      _ ≤ (2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)) := by simpa using one_sub_exp_neg_le_self
      _ = (2 : ℝ) ^ (-z) * (1 / 2 : ℝ) ^ (j + 1) := two_rpow_neg_sub_nat z j
  have ha_half : a ≤ 1 / 2 := by
    have h2z : (2 : ℝ) ^ (-z) ≤ 1 := by
      rw [Real.rpow_neg (by norm_num)]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ z := Real.one_le_rpow (by norm_num) (by linarith)
      exact inv_le_one_of_one_le₀ this
    have hpow2 : (1 / 2 : ℝ) ^ (j + 1) ≤ 1 / 2 := by
      calc
        (1 / 2 : ℝ) ^ (j + 1) = (1 / 2 : ℝ) ^ j * (1 / 2 : ℝ) := pow_succ _ _
        _ ≤ 1 * (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 2 := one_mul _
    calc
      a ≤ (2 : ℝ) ^ (-z) * (1 / 2 : ℝ) ^ (j + 1) := ha_le
      _ ≤ 1 * (1 / 2 : ℝ) := mul_le_mul h2z hpow2 (by positivity) zero_le_one
      _ = 1 / 2 := one_mul _
  have hlog_ge : -2 * a ≤ Real.log (1 - a) := by
    have h1a : 0 < 1 - a := by linarith
    have hinv : Real.log ((1 - a)⁻¹) ≤ (1 - a)⁻¹ - 1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr h1a)
    rw [Real.log_inv] at hinv
    have hmul1 : 1 ≤ (1 - a) * (2 * a + 1) := by nlinarith
    have hinv_le : (1 - a)⁻¹ ≤ 2 * a + 1 := (inv_le_iff_one_le_mul₀' h1a).mpr hmul1
    linarith
  have hnf : nuFactor z r j = 1 - a := rfl
  rw [hnf]
  linarith

private lemma tendsto_nuTail_atTop {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (u : ℝ) :
    Tendsto (fun M : ℕ ↦ nuTail ((M : ℝ) + u) r) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun M : ℕ ↦ Real.exp (-2 * (2 : ℝ) ^ (-((M : ℝ) + u))))
    (h := fun _ ↦ (1 : ℝ))
  · have hpow : Tendsto (fun M : ℕ ↦ (2 : ℝ) ^ (-((M : ℝ) + u))) atTop (𝓝 0) := by
      have hrew : (fun M : ℕ ↦ (2 : ℝ) ^ (-((M : ℝ) + u))) =
          fun M : ℕ ↦ (2 : ℝ) ^ (-u) * (1 / 2 : ℝ) ^ M := by
        ext M
        rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← inv_pow, one_div,
          mul_comm]
      rw [hrew]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)).const_mul ((2 : ℝ) ^ (-u))
    have hexp : Tendsto (fun M : ℕ ↦ Real.exp (-2 * (2 : ℝ) ^ (-((M : ℝ) + u)))) atTop
        (𝓝 (Real.exp (-2 * 0))) :=
      (Real.continuous_exp.tendsto _).comp (hpow.const_mul (-2))
    simpa using hexp
  · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (Nat.ceil (1 - u))] with M hM
    apply nuTail_ge_exp_neg_two_mul_rpow hr0 hr1
    have h1 : 1 - u ≤ (M : ℝ) := (Nat.le_ceil (1 - u)).trans (by exact_mod_cast hM)
    linarith
  · exact Eventually.of_forall (fun _ ↦ nuTail_le_one hr0 hr1)

private lemma nuTail_le_finset_prod {z r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (k : ℕ) :
    nuTail z r ≤ ∏ j ∈ Finset.range k, nuFactor z r j := by
  have htend := (multipliable_nuFactor (z := z) hr1).tendsto_prod_tprod_nat
  apply le_of_tendsto htend
  filter_upwards [eventually_ge_atTop k] with n hn
  have hsub : Finset.range k ⊆ Finset.range n := Finset.range_mono hn
  rw [← Finset.prod_sdiff hsub]
  apply mul_le_of_le_one_left
  · exact Finset.prod_nonneg (fun j _ ↦ (nuFactor_pos hr1 j).le)
  · calc
      ∏ j ∈ Finset.range n \ Finset.range k, nuFactor z r j
          ≤ ∏ _j ∈ Finset.range n \ Finset.range k, (1 : ℝ) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (nuFactor_pos hr1 j).le)
          (fun j _ ↦ nuFactor_le_one hr0 j)
      _ = 1 := by simp

private lemma tendsto_nuTail_atBot {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (u : ℝ) :
    Tendsto (fun N : ℕ ↦ nuTail (-((N : ℝ)) - 1 + u) r) atTop (𝓝 0) := by
  set q : ℝ := 1 - (1 - Real.exp (-1)) * r
  have hq0 : 0 ≤ q := by
    have h1 : 1 - Real.exp (-1) < 1 := by have := Real.exp_pos (-1 : ℝ); linarith
    have h1pos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_pos zero_lt_one
    have hmul : (1 - Real.exp (-1)) * r ≤ 1 := by nlinarith
    linarith
  have hq1 : q < 1 := by
    have h1pos : 0 < 1 - Real.exp (-1) := one_sub_exp_neg_pos zero_lt_one
    have hmul : 0 < (1 - Real.exp (-1)) * r := mul_pos h1pos hr0
    linarith
  apply squeeze_zero' (Eventually.of_forall fun N ↦ (nuTail_pos hr1).le) _
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1 |>.comp
      (tendsto_sub_atTop_nat (Nat.ceil (max u 0))))
  filter_upwards [eventually_ge_atTop (Nat.ceil (max u 0))] with N hN
  set k := N - Nat.ceil (max u 0)
  calc
    nuTail (-((N : ℝ)) - 1 + u) r
        ≤ ∏ j ∈ Finset.range k, nuFactor (-((N : ℝ)) - 1 + u) r j :=
      nuTail_le_finset_prod hr0.le hr1 k
    _ ≤ ∏ _j ∈ Finset.range k, q := by
      apply Finset.prod_le_prod₀
      · intro j _; exact (nuFactor_pos hr1 j).le
      · intro j hj
        rw [Finset.mem_range] at hj
        unfold nuFactor
        have hexp_ge : 0 ≤ -(-((N : ℝ)) - 1 + u) - ((j + 1 : ℕ) : ℝ) := by
          have h1 : u ≤ (Nat.ceil (max u 0) : ℝ) := (le_max_left u 0).trans (Nat.le_ceil _)
          have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hj
          have hk_cast : (k : ℝ) = (N : ℝ) - (Nat.ceil (max u 0) : ℝ) := by
            exact_mod_cast Nat.cast_sub hN
          push_cast
          linarith
        have hpow_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (-(-((N : ℝ)) - 1 + u) - ((j + 1 : ℕ) : ℝ)) :=
          Real.one_le_rpow (by norm_num) hexp_ge
        have hexp_le : Real.exp (-(2 : ℝ) ^ (-(-((N : ℝ)) - 1 + u) - ((j + 1 : ℕ) : ℝ))) ≤
            Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
        dsimp only [q]
        nlinarith
    _ = q ^ k := by simp

/-- For every shift $u \in \mathbb{R}$ and $r \in (0, 1]$, the integer translates $\nu(i + u, r)$
sum to $1$. -/
theorem hasSum_nu_int_shift {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (u : ℝ) :
    HasSum (fun i : ℤ ↦ nu ((i : ℝ) + u) r) 1 := by
  have hnonneg : ∀ i : ℤ, 0 ≤ nu ((i : ℝ) + u) r := fun _ ↦ nu_nonneg hr0.le hr1
  have hpart : ∀ N : ℕ,
      ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), nu ((i : ℝ) + u) r =
        nuTail ((N : ℝ) + u) r - nuTail (-((N : ℝ)) - 1 + u) r := by
    intro N
    induction N with
    | zero =>
      simp only [Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
        zero_add, zero_sub]
      simpa [sub_eq_add_neg, add_comm] using nu_eq_nuTail_sub (z := u) hr1
    | succ N ih =>
      have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ))
            (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot1 : -((N + 1 : ℕ) : ℤ) ∉
          insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : ((N + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih]
      simp only [Int.cast_neg, Int.cast_natCast]
      have htop := nu_eq_nuTail_sub (z := ((N + 1 : ℕ) : ℝ) + u) hr1
      have hbot := nu_eq_nuTail_sub (z := -((N + 1 : ℕ) : ℝ) + u) hr1
      rw [htop, hbot]
      have ha : ((N + 1 : ℕ) : ℝ) + u - 1 = (N : ℝ) + u := by push_cast; ring
      have hb : -((N + 1 : ℕ) : ℝ) + u = -((N : ℝ)) - 1 + u := by push_cast; ring
      have hc : -((N + 1 : ℕ) : ℝ) + u - 1 = -((N + 1 : ℕ) : ℝ) - 1 + u := by ring
      rw [ha, hc, ← hb]
      ring
  have htend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), nu ((i : ℝ) + u) r)
      atTop (𝓝 1) := by
    simp_rw [hpart]
    simpa using (tendsto_nuTail_atTop hr0.le hr1 u).sub (tendsto_nuTail_atBot hr0 hr1 u)
  have hsummable : Summable (fun i : ℤ ↦ nu ((i : ℝ) + u) r) := by
    apply summable_of_sum_le hnonneg (c := 1)
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine ⟨s.sup Int.natAbs, fun x hx ↦ ?_⟩
      rw [Finset.mem_Icc]
      have hle : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hx
      omega
    calc
      ∑ i ∈ s, nu ((i : ℝ) + u) r
          ≤ ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), nu ((i : ℝ) + u) r :=
        Finset.sum_le_sum_of_subset_of_nonneg hN (fun i _ _ ↦ hnonneg i)
      _ = nuTail ((N : ℝ) + u) r - nuTail (-((N : ℝ)) - 1 + u) r := hpart N
      _ ≤ 1 - 0 := sub_le_sub (nuTail_le_one hr0.le hr1) (nuTail_pos hr1).le
      _ = 1 := sub_zero 1
  have htsum_tend : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), nu ((i : ℝ) + u) r)
      atTop (𝓝 (∑' i : ℤ, nu ((i : ℝ) + u) r)) := by
    apply hsummable.hasSum.comp
    change Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop
    rw [Filter.tendsto_atTop]
    intro s
    obtain ⟨N, hN⟩ : ∃ N : ℕ, s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      refine ⟨s.sup Int.natAbs, fun x hx ↦ ?_⟩
      rw [Finset.mem_Icc]
      have hle : x.natAbs ≤ s.sup Int.natAbs := Finset.le_sup (f := Int.natAbs) hx
      omega
    exact Filter.eventually_atTop.mpr ⟨N, fun M hM ↦ hN.trans (Finset.Icc_subset_Icc
      (by omega) (by omega))⟩
  have heq : ∑' i : ℤ, nu ((i : ℝ) + u) r = 1 := tendsto_nhds_unique htsum_tend htend
  rw [← heq]
  exact hsummable.hasSum

lemma measurable_nuTail {r : ℝ} (hr1 : r ≤ 1) : Measurable (fun z ↦ nuTail z r) := by
  have hm : ∀ n : ℕ, Measurable (fun z ↦ ∏ j ∈ Finset.range n, nuFactor z r j) := by
    intro n
    apply Finset.measurable_prod
    intro j _
    unfold nuFactor
    fun_prop
  exact measurable_of_tendsto_metrizable hm
    (tendsto_pi_nhds.mpr fun z ↦ (multipliable_nuFactor hr1).tendsto_prod_tprod_nat)

lemma measurable_nu {r : ℝ} (hr1 : r ≤ 1) : Measurable (fun z ↦ nu z r) := by
  unfold nu
  have h1 : Measurable (fun z : ℝ ↦ (1 - Real.exp (-(2 : ℝ) ^ (-z))) * r) := by fun_prop
  exact h1.mul (measurable_nuTail hr1)

/-- Periodization identity for Lebesgue integrals on $\mathbb{R}$:
$\int_{\mathbb{R}} f(z)\, dz = \int_{[0, 1)} \sum_{i \in \mathbb{Z}} f(i + u)\, du$. -/
theorem lintegral_eq_lintegral_Ico_tsum_int {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ u in Set.Ico (0 : ℝ) 1, ∑' i : ℤ, f ((i : ℝ) + u) := by
  have huniv : (Set.univ : Set ℝ) = ⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Ico, true_iff]
    exact ⟨⌊x⌋, Int.floor_le x, Int.lt_floor_add_one x⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun i : ℤ ↦ Set.Ico (i : ℝ) ((i : ℝ) + 1)) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have hi : ⌊x⌋ = i := Int.floor_eq_iff.mpr hxi
    have hj : ⌊x⌋ = j := Int.floor_eq_iff.mpr hxj
    exact hij (hi.symm.trans hj)
  calc
    ∫⁻ z, f z = ∫⁻ z in (Set.univ : Set ℝ), f z := by simp
    _ = ∫⁻ z in ⋃ i : ℤ, Set.Ico (i : ℝ) ((i : ℝ) + 1), f z := by rw [huniv]
    _ = ∑' i : ℤ, ∫⁻ z in Set.Ico (i : ℝ) ((i : ℝ) + 1), f z :=
      lintegral_iUnion (fun i ↦ measurableSet_Ico) hdisj f
    _ = ∑' i : ℤ, ∫⁻ u in Set.Ico (0 : ℝ) 1, f ((i : ℝ) + u) := by
      congr 1
      ext i
      have himg : ((i : ℝ) + ·) '' Set.Ico (0 : ℝ) 1 = Set.Ico (i : ℝ) ((i : ℝ) + 1) := by
        ext x
        simp only [Set.mem_image, Set.mem_Ico]
        constructor
        · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
          exact ⟨by linarith, by linarith⟩
        · rintro ⟨hx0, hx1⟩
          exact ⟨x - (i : ℝ), ⟨by linarith, by linarith⟩, by ring⟩
      rw [← himg]
      have hmp : MeasurePreserving ((i : ℝ) + ·) volume volume :=
        measurePreserving_add_left volume _
      rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft (i : ℝ))]
      congr 1
      ext u
      simp
    _ = ∫⁻ u in Set.Ico (0 : ℝ) 1, ∑' i : ℤ, f ((i : ℝ) + u) := by
      have hm_i : ∀ i : ℤ, AEMeasurable (fun u : ℝ ↦ f ((i : ℝ) + u))
          (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
        fun i ↦ (hf.comp (measurable_const.add measurable_id)).aemeasurable
      exact (lintegral_tsum hm_i).symm

/-- For $r \in (0, 1]$, $\int_{-\infty}^\infty \nu(z, r)\, dz = 1$ in `ℝ≥0∞`. -/
theorem lintegral_nu_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫⁻ z, ENNReal.ofReal (nu z r) = 1 := by
  have hm : Measurable (fun z ↦ ENNReal.ofReal (nu z r)) :=
    ENNReal.measurable_ofReal.comp (measurable_nu hr1)
  rw [lintegral_eq_lintegral_Ico_tsum_int hm]
  have htsum : ∀ u : ℝ, ∑' i : ℤ, ENNReal.ofReal (nu ((i : ℝ) + u) r) = 1 := by
    intro u
    have hs := hasSum_nu_int_shift hr0 hr1 u
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ nu_nonneg hr0.le hr1) hs.summable, hs.tsum_eq,
      ENNReal.ofReal_one]
  simp_rw [htsum]
  simp [Real.volume_Ico]

/-- For $r \in (0, 1]$, `nuMeasure r` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_nuMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    IsProbabilityMeasure (nuMeasure r) := by
  constructor
  unfold nuMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_nu_eq_one hr0 hr1

theorem integrable_nu {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun z ↦ nu z r) := by
  refine ⟨(measurable_nu hr1).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h : (∫⁻ z, ‖nu z r‖ₑ) = ∫⁻ z, ENNReal.ofReal (nu z r) := by
    congr 1
    ext z
    rw [Real.eNorm_eq_ofReal (nu_nonneg hr0.le hr1)]
  rw [h, lintegral_nu_eq_one hr0 hr1]
  exact ENNReal.one_lt_top

theorem integral_nu_eq_one {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∫ z, nu z r = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ nu_nonneg hr0.le hr1)
    (measurable_nu hr1).aestronglyMeasurable, lintegral_nu_eq_one hr0 hr1]
  simp

theorem hasPDF_of_map_eq_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr1 : r ≤ 1) (hmap : P.map X = nuMeasure r) :
    HasPDF X P volume :=
  hasPDF_of_map_eq_withDensity hX _
    (ENNReal.measurable_ofReal.comp (measurable_nu hr1)).aemeasurable hmap

theorem integral_comp_of_map_eq_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) {g : ℝ → ℝ} (hg : AEStronglyMeasurable g (nuMeasure r)) :
    ∫ ω, g (X ω) ∂P = ∫ z, g z * nu z r := by
  have hm : Measurable (fun z ↦ ENNReal.ofReal (nu z r)) :=
    ENNReal.measurable_ofReal.comp (measurable_nu hr1)
  rw [← integral_map hX (hmap ▸ hg), hmap]
  unfold nuMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  congr 1
  ext z
  rw [ENNReal.toReal_ofReal (nu_nonneg hr0 hr1), smul_eq_mul, mul_comm]

theorem integrable_comp_iff_of_map_eq_nuMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) {g : ℝ → ℝ} (hg : Measurable g) :
    Integrable (fun ω ↦ g (X ω)) P ↔ Integrable (fun z ↦ g z * nu z r) := by
  have hm : Measurable (fun z ↦ ENNReal.ofReal (nu z r)) :=
    ENNReal.measurable_ofReal.comp (measurable_nu hr1)
  have h1 : Integrable (fun ω ↦ g (X ω)) P ↔ Integrable g (P.map X) :=
    (integrable_map_measure hg.aestronglyMeasurable hX).symm
  rw [h1, hmap]
  unfold nuMeasure
  rw [integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun z ↦ (ENNReal.ofReal (nu z r)).toReal • g z) = fun z ↦ g z * nu z r := by
    ext z
    rw [ENNReal.toReal_ofReal (nu_nonneg hr0 hr1), smul_eq_mul, mul_comm]
  rw [heq]

end DensityNu

/-! ### Definition `def:phi` (Base-2 Moment Generating Function) -/

section BaseTwoMGF

/-- The base-2 moment generating function $\phi : (0, 1) \times [0, 1] \to \mathbb{R}$
(`def:phi`, `main.tex:541-546`):
$$\phi(t, r) = \int_{-\infty}^\infty 2^{tz} \nu(z, r)\, dz.$$ -/
noncomputable def phi (t r : ℝ) : ℝ :=
  ∫ z, (2 : ℝ) ^ (t * z) * nu z r

private lemma integrableOn_two_rpow_neg_Ioi {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ (-c * z)) (Set.Ioi 0) := by
  have hrew : (fun z : ℝ ↦ (2 : ℝ) ^ (-c * z)) = fun z : ℝ ↦ Real.exp (-(c * Real.log 2) * z) := by
    ext z
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hrew]
  exact integrableOn_exp_mul_Ioi (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith) 0

private lemma integral_two_rpow_neg_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (-c * z) = 1 / (c * Real.log 2) := by
  have hrew : (fun z : ℝ ↦ (2 : ℝ) ^ (-c * z)) = fun z : ℝ ↦ Real.exp (-(c * Real.log 2) * z) := by
    ext z
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring_nf
  rw [hrew]
  have ha : -(c * Real.log 2) < 0 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith
  rw [integral_exp_mul_Ioi ha 0]
  simp only [mul_zero, Real.exp_zero, neg_div, inv_neg, neg_neg, one_div]

/-- For $t \in (0, 1)$ and $r \in (0, 1]$, $z \mapsto 2^{tz} \nu(z, r)$ is integrable on
$\mathbb{R}$. -/
theorem integrable_rpow_mul_nu {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Integrable (fun z ↦ (2 : ℝ) ^ (t * z) * nu z r) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  have hm : AEStronglyMeasurable (fun z ↦ (2 : ℝ) ^ (t * z) * nu z r) volume := by
    have h1 : Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (t * z)) := by fun_prop
    exact (h1.mul (measurable_nu hr1)).aestronglyMeasurable
  constructor
  · apply (integrable_nu hr0 hr1).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    have hnn : 0 ≤ (2 : ℝ) ^ (t * z) * nu z r :=
      mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (nu_nonneg hr0.le hr1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hpow : (2 : ℝ) ^ (t * z) ≤ 1 := by
      have : t * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0.le hz
      exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) this
    exact mul_le_of_le_one_left (nu_nonneg hr0.le hr1) hpow
  · apply (integrableOn_two_rpow_neg_Ioi (c := 1 - t) (by linarith)).mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
    have hnn : 0 ≤ (2 : ℝ) ^ (t * z) * nu z r :=
      mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (nu_nonneg hr0.le hr1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      (2 : ℝ) ^ (t * z) * nu z r
          ≤ (2 : ℝ) ^ (t * z) * (1 - Real.exp (-(2 : ℝ) ^ (-z))) :=
        mul_le_mul_of_nonneg_left (nu_le_one_sub_exp hr0.le hr1)
          (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ (2 : ℝ) ^ (t * z) * (2 : ℝ) ^ (-z) :=
        mul_le_mul_of_nonneg_left one_sub_exp_neg_le_self (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (-(1 - t) * z) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring

/-- For $t \in (0, 1)$ and $r \in (0, 1]$, $\phi(t, r) > 0$. -/
theorem phi_pos {t r : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < phi t r := by
  unfold phi
  rw [integral_pos_iff_support_of_nonneg (fun z ↦
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (nu_nonneg hr0.le hr1))
    (integrable_rpow_mul_nu ht0 ht1 hr0 hr1)]
  have hsupp : Function.support (fun z ↦ (2 : ℝ) ^ (t * z) * nu z r) = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (nu_pos hr0 hr1)).ne'
  rw [hsupp]
  simp

theorem phi_eq_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {t r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) :
    ∫ ω, (2 : ℝ) ^ (t * X ω) ∂P = phi t r := by
  have hg : Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (t * z)) := by fun_prop
  exact integral_comp_of_map_eq_nuMeasure hX hr0 hr1 hmap hg.aestronglyMeasurable

end BaseTwoMGF

/-! ### Exact Telescoping Product Identity and Lemma 4 (`lem:sub_exponential`) -/

section SubExponential

private lemma finset_prod_one_add_exp_div_two_pow (x : ℝ) (N : ℕ) :
    (1 - Real.exp (-x / (2 : ℝ) ^ N)) *
      ∏ j ∈ Finset.range N, (1 + Real.exp (-x / (2 : ℝ) ^ (j + 1))) = 1 - Real.exp (-x) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, mul_right_comm]
    have hstep :
        (1 - Real.exp (-x / (2 : ℝ) ^ (N + 1))) * (1 + Real.exp (-x / (2 : ℝ) ^ (N + 1))) =
          1 - Real.exp (-x / (2 : ℝ) ^ N) := by
      have hsq : Real.exp (-x / (2 : ℝ) ^ (N + 1)) * Real.exp (-x / (2 : ℝ) ^ (N + 1)) =
          Real.exp (-x / (2 : ℝ) ^ N) := by
        rw [← Real.exp_add]
        congr 1
        rw [pow_succ]
        ring
      linear_combination -hsq
    rw [hstep, ih]

/-- Exact telescoping infinite product identity: for every $x > 0$,
$$\prod_{j=1}^\infty \frac{1 + e^{-x / 2^j}}{2} = \frac{1 - e^{-x}}{x}.$$ -/
theorem tprod_half_one_add_exp_div_two_pow {x : ℝ} (hx : 0 < x) :
    ∏' j : ℕ, (1 + Real.exp (-x / (2 : ℝ) ^ (j + 1))) / 2 = (1 - Real.exp (-x)) / x := by
  set f : ℕ → ℝ := fun j ↦ (1 + Real.exp (-x / (2 : ℝ) ^ (j + 1))) / 2
  have hmult : Multipliable f := by
    have hsum : Summable (fun j : ℕ ↦ (Real.exp (-x / (2 : ℝ) ^ (j + 1)) - 1) / 2) := by
      have hgeom : Summable (fun j : ℕ ↦ (x / 2) * (1 / 2 : ℝ) ^ (j + 1)) := by
        have h0 : Summable (fun j : ℕ ↦ (1 / 2 : ℝ) ^ j) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        exact (h0.mul_left (1 / 2 : ℝ)).mul_left (x / 2) |>.congr fun j ↦ by
          rw [pow_succ]; ring
      apply Summable.of_norm_bounded hgeom
      intro j
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hpos : 0 < x / (2 : ℝ) ^ (j + 1) := by positivity
      have h1 : 0 < 1 - Real.exp (-x / (2 : ℝ) ^ (j + 1)) := by
        simpa [neg_div] using one_sub_exp_neg_pos hpos
      rw [show Real.exp (-x / (2 : ℝ) ^ (j + 1)) - 1 = -(1 - Real.exp (-x / (2 : ℝ) ^ (j + 1)))
        by ring, abs_neg, abs_of_pos h1]
      have hle : 1 - Real.exp (-x / (2 : ℝ) ^ (j + 1)) ≤ x / (2 : ℝ) ^ (j + 1) := by
        simpa [neg_div] using one_sub_exp_neg_le_self (x := x / (2 : ℝ) ^ (j + 1))
      calc
        (1 - Real.exp (-x / (2 : ℝ) ^ (j + 1))) / 2
            ≤ (x / (2 : ℝ) ^ (j + 1)) / 2 := div_le_div_of_nonneg_right hle (by norm_num)
        _ = (x / 2) * (1 / 2 : ℝ) ^ (j + 1) := by rw [one_div, inv_pow]; ring
    exact (Real.multipliable_one_add_of_summable hsum).congr fun j ↦ by dsimp [f]; ring
  have hpart : ∀ N : ℕ,
      ∏ j ∈ Finset.range N, f j =
        (1 - Real.exp (-x)) / ((2 : ℝ) ^ N * (1 - Real.exp (-x / (2 : ℝ) ^ N))) := by
    intro N
    have hdenom : 0 < 1 - Real.exp (-x / (2 : ℝ) ^ N) := by
      have hpos : 0 < x / (2 : ℝ) ^ N := by positivity
      simpa [neg_div] using one_sub_exp_neg_pos hpos
    have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rw [eq_div_iff (mul_pos h2N hdenom).ne']
    calc
      (∏ j ∈ Finset.range N, f j) * ((2 : ℝ) ^ N * (1 - Real.exp (-x / (2 : ℝ) ^ N)))
          = (1 - Real.exp (-x / (2 : ℝ) ^ N)) *
              ((∏ j ∈ Finset.range N, f j) * (∏ _j ∈ Finset.range N, (2 : ℝ))) := by
        simp only [Finset.prod_const, Finset.card_range]; ring
      _ = (1 - Real.exp (-x / (2 : ℝ) ^ N)) *
              ∏ j ∈ Finset.range N, (1 + Real.exp (-x / (2 : ℝ) ^ (j + 1))) := by
        rw [← Finset.prod_mul_distrib]
        congr 1
        apply Finset.prod_congr rfl
        intro j _
        dsimp [f]
        ring
      _ = 1 - Real.exp (-x) := finset_prod_one_add_exp_div_two_pow x N
  have hderiv : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using h1.exp
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h2
  have hslope : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-t)) / t) (𝓝[≠] 0) (𝓝 1) := by
    have h := hderiv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hseq_ne : Tendsto (fun N : ℕ ↦ x / (2 : ℝ) ^ N) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun N ↦ (div_pos hx (by positivity)).ne'⟩
    have hrew : (fun N : ℕ ↦ x / (2 : ℝ) ^ N) = fun N : ℕ ↦ x * (1 / 2 : ℝ) ^ N := by
      ext N; rw [one_div, inv_pow, div_eq_mul_inv]
    rw [hrew]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul x
  have hden_tend : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N * (1 - Real.exp (-x / (2 : ℝ) ^ N)))
      atTop (𝓝 x) := by
    have hrew : (fun N : ℕ ↦ (2 : ℝ) ^ N * (1 - Real.exp (-x / (2 : ℝ) ^ N))) =
        fun N : ℕ ↦ x * ((1 - Real.exp (-(x / (2 : ℝ) ^ N))) / (x / (2 : ℝ) ^ N)) := by
      ext N
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      rw [neg_div]
      field_simp [hx.ne', h2N]
    rw [hrew]
    simpa using (hslope.comp hseq_ne).const_mul x
  have htend : Tendsto (fun N : ℕ ↦ ∏ j ∈ Finset.range N, f j) atTop
      (𝓝 ((1 - Real.exp (-x)) / x)) := by
    simp_rw [hpart]
    exact tendsto_const_nhds.div hden_tend hx.ne'
  exact ((hmult.hasProd_iff_tendsto_nat).mpr htend).tprod_eq

lemma nuTail_half_eq (z : ℝ) :
    nuTail z (1 / 2) = (1 - Real.exp (-(2 : ℝ) ^ (-z))) / (2 : ℝ) ^ (-z) := by
  have hrew : nuFactor z (1 / 2) =
      fun j : ℕ ↦ (1 + Real.exp (-((2 : ℝ) ^ (-z)) / (2 : ℝ) ^ (j + 1))) / 2 := by
    ext j
    unfold nuFactor
    have hpow : (2 : ℝ) ^ (-z - ((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-z) / (2 : ℝ) ^ (j + 1) := by
      rw [two_rpow_neg_sub_nat, one_div, inv_pow, div_eq_mul_inv]
    rw [hpow, neg_div]
    ring
  unfold nuTail
  rw [hrew]
  exact tprod_half_one_add_exp_div_two_pow (Real.rpow_pos_of_pos (by norm_num) _)

private lemma six_div_five_log_two_lt_two : 6 / (5 * Real.log 2) < 2 := by
  have hlog : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Concrete integral bound for Lemma 4 (`lem:sub_exponential`, `main.tex:723-749`):
for $r \in [1/2, 1]$, $\int_{-\infty}^\infty 2^{|z|/6} \nu(z, r)\, dz < 4$. -/
theorem integral_two_rpow_abs_div_six_mul_nu_lt_four {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1) :
    Integrable (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6) * nu z r) ∧
    ∫ z : ℝ, (2 : ℝ) ^ (|z| / 6) * nu z r < 4 := by
  have hrpos : 0 < r := by linarith
  have hm : AEStronglyMeasurable (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6) * nu z r) volume := by
    have h1 : Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6)) := by fun_prop
    exact (h1.mul (measurable_nu hr1)).aestronglyMeasurable
  have hbound_pos : ∀ z ∈ Set.Ioi (0 : ℝ),
      (2 : ℝ) ^ (|z| / 6) * nu z r ≤ (2 : ℝ) ^ (-(5 / 6 : ℝ) * z) := by
    intro z hz
    rw [abs_of_pos hz]
    calc
      (2 : ℝ) ^ (z / 6) * nu z r
          ≤ (2 : ℝ) ^ (z / 6) * (1 - Real.exp (-(2 : ℝ) ^ (-z))) :=
        mul_le_mul_of_nonneg_left (nu_le_one_sub_exp hrpos.le hr1)
          (Real.rpow_pos_of_pos (by norm_num) _).le
      _ ≤ (2 : ℝ) ^ (z / 6) * (2 : ℝ) ^ (-z) :=
        mul_le_mul_of_nonneg_left one_sub_exp_neg_le_self (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ (-(5 / 6 : ℝ) * z) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
  have hbound_neg : ∀ z ∈ Set.Iic (0 : ℝ),
      (2 : ℝ) ^ (|z| / 6) * nu z r ≤ (2 : ℝ) ^ ((5 / 6 : ℝ) * z) := by
    intro z hz
    rw [abs_of_nonpos hz]
    have htail : nu z r ≤ (2 : ℝ) ^ z := by
      calc
        nu z r ≤ nuTail z r := nu_le_nuTail hr1
        _ ≤ nuTail z (1 / 2) := nuTail_anti_in_r hr0 hr1
        _ = (1 - Real.exp (-(2 : ℝ) ^ (-z))) / (2 : ℝ) ^ (-z) := nuTail_half_eq z
        _ ≤ 1 / (2 : ℝ) ^ (-z) := by
          apply div_le_div_of_nonneg_right _ (Real.rpow_pos_of_pos (by norm_num) _).le
          have := Real.exp_pos (-(2 : ℝ) ^ (-z)); linarith
        _ = (2 : ℝ) ^ z := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_inv]
    calc
      (2 : ℝ) ^ (-z / 6) * nu z r
          ≤ (2 : ℝ) ^ (-z / 6) * (2 : ℝ) ^ z :=
        mul_le_mul_of_nonneg_left htail (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = (2 : ℝ) ^ ((5 / 6 : ℝ) * z) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
  have hint_pos_dom : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ (-(5 / 6 : ℝ) * z)) (Set.Ioi 0) :=
    integrableOn_two_rpow_neg_Ioi (by norm_num)
  have hint_ici_dom : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ (-(5 / 6 : ℝ) * z)) (Set.Ici 0) :=
    hint_pos_dom.congr_set_ae Ioi_ae_eq_Ici.symm
  have hneg_pre : Neg.neg ⁻¹' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by ext z; simp
  have hint_neg_dom : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ ((5 / 6 : ℝ) * z)) (Set.Iic 0) := by
    have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
      Measure.measurePreserving_neg volume
    have hcomp := (hmp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding).mpr
      hint_ici_dom
    rw [hneg_pre] at hcomp
    exact hcomp.congr_fun (fun z _ ↦ by simp only [Function.comp_apply]; ring_nf) measurableSet_Iic
  have hint_pos : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6) * nu z r) (Set.Ioi 0) := by
    apply hint_pos_dom.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (nu_nonneg hrpos.le hr1))]
    exact hbound_pos z hz
  have hint_neg : IntegrableOn (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6) * nu z r) (Set.Iic 0) := by
    apply hint_neg_dom.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_Iic] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
      (nu_nonneg hrpos.le hr1))]
    exact hbound_neg z hz
  have hint : Integrable (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6) * nu z r) := by
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hint_neg, hint_pos⟩
  refine ⟨hint, ?_⟩
  have hsplit :
      ∫ z : ℝ, (2 : ℝ) ^ (|z| / 6) * nu z r =
        (∫ z in Set.Iic (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r) +
        (∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_neg hint_pos]
  have hIpos : ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r < 2 := by
    calc
      ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r
          ≤ ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (-(5 / 6 : ℝ) * z) :=
        setIntegral_mono_on hint_pos hint_pos_dom measurableSet_Ioi hbound_pos
      _ = 1 / ((5 / 6 : ℝ) * Real.log 2) := integral_two_rpow_neg_Ioi (by norm_num)
      _ = 6 / (5 * Real.log 2) := by ring
      _ < 2 := six_div_five_log_two_lt_two
  have hIneg : ∫ z in Set.Iic (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r < 2 := by
    have hneg_eq : ∫ z in Set.Iic (0 : ℝ), (2 : ℝ) ^ ((5 / 6 : ℝ) * z) =
        ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (-(5 / 6 : ℝ) * z) := by
      have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
        Measure.measurePreserving_neg volume
      have h1 := hmp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
        (fun z : ℝ ↦ (2 : ℝ) ^ (-(5 / 6 : ℝ) * z)) (Set.Ici 0)
      rw [hneg_pre] at h1
      have hfun : (fun z : ℝ ↦ (2 : ℝ) ^ (-(5 / 6 : ℝ) * -z)) =
          fun z : ℝ ↦ (2 : ℝ) ^ ((5 / 6 : ℝ) * z) := by ext z; ring_nf
      rw [hfun] at h1
      rw [h1, setIntegral_congr_set Ioi_ae_eq_Ici.symm]
    calc
      ∫ z in Set.Iic (0 : ℝ), (2 : ℝ) ^ (|z| / 6) * nu z r
          ≤ ∫ z in Set.Iic (0 : ℝ), (2 : ℝ) ^ ((5 / 6 : ℝ) * z) :=
        setIntegral_mono_on hint_neg hint_neg_dom measurableSet_Iic hbound_neg
      _ = ∫ z in Set.Ioi (0 : ℝ), (2 : ℝ) ^ (-(5 / 6 : ℝ) * z) := hneg_eq
      _ = 1 / ((5 / 6 : ℝ) * Real.log 2) := integral_two_rpow_neg_Ioi (by norm_num)
      _ = 6 / (5 * Real.log 2) := by ring
      _ < 2 := six_div_five_log_two_lt_two
  linarith

/-- **Lemma 4** (`lem:sub_exponential`, `main.tex:723-749`):
Let $X_r$ be a random variable with density $\nu(z, r)$ and $r \in [1/2, 1]$. Then $X_r$ is
sub-exponential; specifically, $\mathbb{E}[2^{|X_r|/6}] < 4$. -/
theorem lem_sub_exponential {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r ≤ 1)
    (hmap : P.map X = nuMeasure r) :
    Integrable (fun ω ↦ (2 : ℝ) ^ (|X ω| / 6)) P ∧ ∫ ω, (2 : ℝ) ^ (|X ω| / 6) ∂P < 4 := by
  have hg : Measurable (fun z : ℝ ↦ (2 : ℝ) ^ (|z| / 6)) := by fun_prop
  have h := integral_two_rpow_abs_div_six_mul_nu_lt_four hr0 hr1
  refine ⟨(integrable_comp_iff_of_map_eq_nuMeasure hX (by linarith) hr1 hmap hg).mpr h.1, ?_⟩
  rw [integral_comp_of_map_eq_nuMeasure hX (by linarith) hr1 hmap hg.aestronglyMeasurable]
  exact h.2

end SubExponential

end Papers.arxiv_2310_14977
