module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Structure of the probability
   mass function of the Poisson distribution of order $k$", arXiv:2309.13493,
   https://arxiv.org/abs/2309.13493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2309_13493.Defs
public import TauCeti.Probability.Distributions.CompoundPoisson.Basic

import TauCeti.Probability.Distributions.CompoundPoisson.Moments

/-!
# Compound Poisson Characterization, Recurrences, Polynomial Structure, and Moments

This module formalizes the structural identities and moment formulas for the Poisson distribution
of order $k$ (`arXiv:2309.13493`, Sections 1 and 2):

1. **Compound Poisson representation (Adelson 1966, Section 1)**: identification of
   `orderPoissonMeasure` with `TauCeti.Probability.compoundPoissonMeasure` driven by the discrete
   uniform jump law on $\{1, \dots, k\}$ (`orderUniformJumpMeasure`).
2. **Recurrences (Section 2)**: first-order recurrence
   $n h_k(n; \lambda) = \lambda \sum_{j=1}^{\min(k,n)} j h_k(n - j; \lambda)$, first-difference
   recurrence, and three-term recurrence for $h_k(n; \lambda)$.
3. **Polynomial representation and strict monotonicity in $\lambda$ (Section 2, Item 1)**:
   real polynomial `orderPoissonScaledPoly`, degree $n$, zero constant term for $n \ge 1$,
   nonnegative coefficients, continuity, and strict monotonicity on $[0, \infty)$.
4. **Mean and variance (Philippou 1984, Section 2)**: closed-form formulas
   $\mu_k(\lambda) = \kappa \lambda$ and $\sigma_k^2(\lambda) = \frac{1}{6} k(k+1)(2k+1)\lambda$.

## Main declarations

- `Papers.arxiv_2309_13493.orderUniformJumpMeasure`,
  `Papers.arxiv_2309_13493.orderPoissonMeasure_eq_compoundPoissonMeasure`: Adelson compound
  Poisson characterization.
- `Papers.arxiv_2309_13493.orderPoissonScaledPmf_recurrence`,
  `Papers.arxiv_2309_13493.orderPoissonScaledPmf_diff_recurrence`,
  `Papers.arxiv_2309_13493.orderPoissonScaledPmf_three_term_recurrence`: recurrences for
  $h_k(n; \lambda)$.
- `Papers.arxiv_2309_13493.orderPoissonScaledPoly`,
  `Papers.arxiv_2309_13493.strictMonoOn_orderPoissonScaledPmf`: polynomial structure and strict
  monotonicity in $\lambda$ (Section 2, Item 1).
- `Papers.arxiv_2309_13493.orderPoissonMean`, `Papers.arxiv_2309_13493.orderPoissonVar`,
  `Papers.arxiv_2309_13493.integral_natCast_orderPoissonMeasure`,
  `Papers.arxiv_2309_13493.variance_natCast_orderPoissonMeasure`: exact mean and variance.

## Source correspondence

- `CC23_6.tex`, Section 1 (compound Poisson remark):
  `orderUniformJumpMeasure`, `orderPoissonMeasure_eq_compoundPoissonMeasure`.
- `CC23_6.tex`, Section 2 (mean, variance, Item 1):
  `orderPoissonMean`, `orderPoissonVar`, `integral_natCast_orderPoissonMeasure`,
  `variance_natCast_orderPoissonMeasure`, `orderPoissonScaledPoly`,
  `strictMonoOn_orderPoissonScaledPmf`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat MeasureTheory

namespace Papers.arxiv_2309_13493

/-! ### Compound Poisson Representation (Adelson 1966, Section 1) -/

/-- The discrete uniform jump distribution on $\{1, \dots, k\}$ (`Finset.Icc 1 k`). -/
def orderUniformJumpMeasure (k : ℕ) (hk : 1 ≤ k) : Measure ℕ :=
  (PMF.ofFinset
    (fun j : ℕ ↦ if j ∈ Finset.Icc 1 k then (1 / (k : ℝ≥0∞)) else 0)
    (Finset.Icc 1 k)
    (by
      rw [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, Nat.card_Icc]
      have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
      simp [ENNReal.mul_inv_cancel hk_ne hk_top])
    (fun j hj ↦ ite_eq_right hj)).toMeasure

instance instIsProbabilityMeasureOrderUniformJump (k : ℕ) (hk : 1 ≤ k) :
    IsProbabilityMeasure (orderUniformJumpMeasure k hk) := by
  rw [orderUniformJumpMeasure]; infer_instance

/-- Singleton real mass of `orderUniformJumpMeasure k hk`. -/
theorem orderUniformJumpMeasure_real_singleton (k : ℕ) (hk : 1 ≤ k) (j : ℕ) :
    (orderUniformJumpMeasure k hk).real {j} = if j ∈ Finset.Icc 1 k then 1 / (k : ℝ) else 0 := by
  rw [orderUniformJumpMeasure, Measure.real,
    PMF.toMeasure_apply_singleton _ j (measurableSet_singleton j),
    PMF.ofFinset_apply]
  split_ifs with hj
  · simp [ENNReal.toReal_inv]
  · simp

private lemma norm_exp_real_mul_I (x : ℝ) : ‖Complex.exp ((x : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : ((x : ℂ) * Complex.I).re = 0 := by simp [Complex.mul_re]
  simp [hre]

private lemma hasSum_charFun_orderPoisson_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    HasSum (fun n : ℕ ↦
        (orderPoissonPmfReal 1 lam n : ℂ) * Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I))
      (Complex.exp ((lam : ℂ) * (Complex.exp ((t : ℂ) * Complex.I) - 1))) := by
  let r : ℝ≥0 := ⟨lam, hlam.le⟩
  have hr : (r : ℝ) = lam := rfl
  have hcf := ProbabilityTheory.charFun_map_cast_poissonMeasure r t
  rw [← orderPoissonMeasure_one_eq_poissonMeasure lam hlam, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)] at hcf
  have hint : Integrable (fun n : ℕ ↦
      Complex.exp ((inner ℝ (n : ℝ) t : ℂ) * Complex.I))
      (orderPoissonMeasure 1 le_rfl lam hlam) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n ↦
      (norm_exp_real_mul_I (inner ℝ (n : ℝ) t)).le)
  rw [integral_countable hint, hr] at hcf
  simp only [orderPoissonMeasure_real_singleton] at hcf
  have hsum : HasSum (fun n : ℕ ↦
      (orderPoissonPmfReal 1 lam n : ℂ) * Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I))
      (∑' n : ℕ, (orderPoissonPmfReal 1 lam n : ℂ) *
        Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I)) := by
    refine (Summable.of_norm_bounded (hasSum_orderPoissonPmfReal le_rfl hlam.le).summable
      fun n ↦ ?_).hasSum
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (orderPoissonPmfReal_nonneg 1 hlam.le n)]
    have h1 : ‖Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I)‖ = 1 := by
      simpa [Complex.ofReal_mul] using norm_exp_real_mul_I (t * (n : ℝ))
    rw [h1, mul_one]
  convert hsum using 1
  rw [← hcf]
  refine tsum_congr fun n ↦ ?_
  simp only [Complex.real_smul, RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]
  push_cast; ring

private lemma hasSum_charFun_orderPoisson {k : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (t : ℝ) :
    HasSum (fun n : ℕ ↦
        (orderPoissonPmfReal k lam n : ℂ) * Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I))
      (Complex.exp ((lam : ℂ) * ∑ j ∈ Finset.Icc 1 k,
        (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1))) := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
      simpa using hasSum_charFun_orderPoisson_one hlam t
  | succ k hk ih =>
      have h1 := hasSum_charFun_orderPoisson_one hlam (((k + 1 : ℕ) : ℝ) * t)
      simp only [Complex.ofReal_mul, Complex.ofReal_natCast] at h1
      have hs_k : Summable (fun a : ℕ ↦
          ‖(orderPoissonPmfReal k lam a : ℂ) *
            Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun a ↦ ?_)
          (hasSum_orderPoissonPmfReal hk hlam.le).summable
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (orderPoissonPmfReal_nonneg k hlam.le a)]
        have hnorm : ‖Complex.exp ((t : ℂ) * (a : ℂ) * Complex.I)‖ = 1 := by
          simpa [Complex.ofReal_mul] using norm_exp_real_mul_I (t * (a : ℝ))
        rw [hnorm, mul_one]
      have hs_1 : Summable (fun m : ℕ ↦
          ‖(orderPoissonPmfReal 1 lam m : ℂ) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * (m : ℂ) * Complex.I)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (hasSum_orderPoissonPmfReal le_rfl hlam.le).summable
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (orderPoissonPmfReal_nonneg 1 hlam.le m)]
        have hnorm : ‖Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * (m : ℂ) * Complex.I)‖ = 1 := by
          simpa [Complex.ofReal_mul, Complex.ofReal_natCast] using
            norm_exp_real_mul_I (((k + 1 : ℕ) : ℝ) * t * (m : ℝ))
        rw [hnorm, mul_one]
      have hs_prod : Summable (fun p : ℕ × ℕ ↦
          ((orderPoissonPmfReal k lam p.1 : ℂ) *
            Complex.exp ((t : ℂ) * (p.1 : ℂ) * Complex.I)) *
          ((orderPoissonPmfReal 1 lam p.2 : ℂ) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * (p.2 : ℂ) * Complex.I))) :=
        Summable.of_norm (by
          simpa only [norm_mul] using
            hs_k.mul_of_nonneg hs_1 (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _))
      have hprod := HasSum.mul (ih t) h1 hs_prod
      let fiberMap : ℕ × ℕ → ℕ := fun p ↦ p.1 + (k + 1) * p.2
      have hfib := HasSum.tsum_fiberwise hprod fiberMap
      have hexp_eq :
          Complex.exp ((lam : ℂ) * ∑ j ∈ Finset.Icc 1 k,
            (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1)) *
          Complex.exp ((lam : ℂ) *
            (Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * Complex.I) - 1)) =
          Complex.exp ((lam : ℂ) * ∑ j ∈ Finset.Icc 1 (k + 1),
            (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1)) := by
        rw [← Complex.exp_add, Finset.sum_Icc_succ_top (by omega)]
        congr 1
        simp only [Nat.cast_add, Nat.cast_one]
        have hsum_comm : ∑ x ∈ Finset.Icc 1 k, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - 1) =
            ∑ x ∈ Finset.Icc 1 k, (Complex.exp ((t : ℂ) * Complex.I * (x : ℂ)) - 1) :=
          Finset.sum_congr rfl fun x _ ↦ by congr 2; ring
        rw [hsum_comm]
        ring
      rw [hexp_eq] at hfib
      convert hfib using 1
      ext n
      let f : Finset.range (n / (k + 1) + 1) → (fiberMap ⁻¹' {n}) :=
        fun m ↦ ⟨(n - (k + 1) * m.1, m.1), by
          simp only [fiberMap, Set.mem_preimage, Set.mem_singleton_iff]
          have hlt : m.1 ≤ n / (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)
          have hmul : (k + 1) * m.1 ≤ n :=
            le_trans (Nat.mul_le_mul_left _ hlt) (Nat.mul_div_le n (k + 1))
          omega⟩
      have hbij : Function.Bijective f := by
        refine ⟨fun m₁ m₂ h ↦ Subtype.ext (congr_arg (fun x ↦ x.1.2) h), ?_⟩
        rintro ⟨⟨a, m⟩, hp⟩
        simp only [fiberMap, Set.mem_preimage, Set.mem_singleton_iff] at hp
        have hm_range : m ∈ Finset.range (n / (k + 1) + 1) := by
          rw [Finset.mem_range]
          have hmul : (k + 1) * m ≤ n := by omega
          exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
            (by simpa [mul_comm] using hmul))
        exact ⟨⟨m, hm_range⟩, Subtype.ext (Prod.ext (by dsimp [f]; omega) rfl)⟩
      rw [← Equiv.tsum_eq (Equiv.ofBijective f hbij), tsum_fintype,
        Finset.univ_eq_attach]
      simp only [Equiv.ofBijective_apply, f]
      rw [Finset.sum_attach (f := fun m : ℕ ↦
        (orderPoissonPmfReal k lam (n - (k + 1) * m) : ℂ) *
          Complex.exp ((t : ℂ) * ((n - (k + 1) * m : ℕ) : ℂ) * Complex.I) *
          ((orderPoissonPmfReal 1 lam m : ℂ) *
            Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * (m : ℂ) * Complex.I)))]
      rw [orderPoissonPmfReal_def, orderPoissonScaledPmf_succ_order, Complex.ofReal_mul,
        Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m ≤ n / (k + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hmul : (k + 1) * m ≤ n :=
        le_trans (Nat.mul_le_mul_left _ hlt) (Nat.mul_div_le n (k + 1))
      have hn_cast : (n : ℂ) = ((n - (k + 1) * m : ℕ) : ℂ) + ((k + 1 : ℕ) : ℂ) * (m : ℂ) := by
        exact_mod_cast (Nat.sub_add_cancel hmul).symm
      have hexp_split : Complex.exp ((t : ℂ) * (n : ℂ) * Complex.I) =
          Complex.exp ((t : ℂ) * ((n - (k + 1) * m : ℕ) : ℂ) * Complex.I) *
          Complex.exp (((k + 1 : ℕ) : ℂ) * (t : ℂ) * (m : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, hn_cast]; congr 1; ring
      have hexp_real : Real.exp (-(((k + 1 : ℕ) : ℝ) * lam)) =
          Real.exp (-((k : ℝ) * lam)) * Real.exp (-lam) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hexp_real, hexp_split]
      simp only [orderPoissonPmfReal_def, orderPoissonScaledPmf_one_order,
        Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
      ring

/-- **Compound Poisson Characterization (Adelson 1966)**: for every $k \ge 1$ and $\lambda > 0$,
the Poisson distribution of order $k$ with rate $\lambda$ equals the compound Poisson measure
with rate $k \lambda$ and uniform jump distribution on $\{1, \dots, k\}$. -/
theorem orderPoissonMeasure_eq_compoundPoissonMeasure (k : ℕ) (hk : 1 ≤ k) (lam : ℝ)
    (hlam : 0 < lam) :
    orderPoissonMeasure k hk lam hlam =
      TauCeti.Probability.compoundPoissonMeasure ⟨(k : ℝ) * lam, by positivity⟩
        (orderUniformJumpMeasure k hk) := by
  let rate : ℝ≥0 := ⟨(k : ℝ) * lam, by positivity⟩
  apply (MeasurableEmbedding.natCast (α := ℝ)).map_injective
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have hprob_cp : IsProbabilityMeasure
      (TauCeti.Probability.compoundPoissonMeasure rate (orderUniformJumpMeasure k hk)) :=
    TauCeti.Probability.isProbabilityMeasure_compoundPoissonMeasure rate
      (orderUniformJumpMeasure k hk)
  have hfin : IsFiniteMeasure
      ((TauCeti.Probability.compoundPoissonMeasure rate
        (orderUniformJumpMeasure k hk)).map (Nat.cast : ℕ → ℝ)) :=
    Measure.isFiniteMeasure_map
      (μ := TauCeti.Probability.compoundPoissonMeasure rate (orderUniformJumpMeasure k hk))
      (f := (Nat.cast : ℕ → ℝ))
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hint_op : Integrable (fun n : ℕ ↦ Complex.exp ((inner ℝ (n : ℝ) t : ℂ) * Complex.I))
      (orderPoissonMeasure k hk lam hlam) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n ↦
      (norm_exp_real_mul_I (inner ℝ (n : ℝ) t)).le)
  rw [integral_countable hint_op]
  have hlhs : (∑' n : ℕ, (orderPoissonMeasure k hk lam hlam).real {n} •
      Complex.exp ((inner ℝ (n : ℝ) t : ℂ) * Complex.I)) =
      Complex.exp ((lam : ℂ) * ∑ j ∈ Finset.Icc 1 k,
        (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1)) := by
    rw [← (hasSum_charFun_orderPoisson hk hlam t).tsum_eq]
    refine tsum_congr fun n ↦ ?_
    simp only [orderPoissonMeasure_real_singleton, Complex.real_smul, RCLike.inner_apply,
      conj_trivial, Complex.ofReal_mul]; push_cast; ring
  change _ = charFun ((TauCeti.Probability.compoundPoissonMeasure rate
    (orderUniformJumpMeasure k hk)).map (Nat.cast : ℕ → ℝ)) t
  rw [hlhs]
  conv_rhs =>
    rw [← Nat.coe_castAddMonoidHom,
      TauCeti.Probability.map_compoundPoissonMeasure _ _ _ hmeas,
      Nat.coe_castAddMonoidHom, TauCeti.Probability.charFun_compoundPoissonMeasure]
  congr 1
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hint : Integrable (fun n : ℕ ↦ Complex.exp ((inner ℝ (n : ℝ) t : ℂ) * Complex.I))
      (orderUniformJumpMeasure k hk) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun n ↦
      (norm_exp_real_mul_I (inner ℝ (n : ℝ) t)).le)
  rw [integral_countable hint]
  have htsum : (∑' n : ℕ, (orderUniformJumpMeasure k hk).real {n} •
      Complex.exp ((inner ℝ (n : ℝ) t : ℂ) * Complex.I)) =
      ∑ j ∈ Finset.Icc 1 k, (1 / (k : ℂ)) *
        Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 k)]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [orderUniformJumpMeasure_real_singleton k hk j, ite_eq_left hj, Complex.real_smul]
      congr 1
      · push_cast; rfl
      · congr 1
        simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul]; push_cast; ring
    · intro j hj
      rw [orderUniformJumpMeasure_real_singleton k hk j, ite_eq_right hj, zero_smul]
  rw [htsum]
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.Icc 1 k).card : ℂ) = k := by simp
  have h1 : (1 : ℂ) = ∑ _j ∈ Finset.Icc 1 k, (1 / (k : ℂ)) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hk_ne]
  conv_rhs =>
    enter [2, 2]
    rw [h1]
  rw [← Finset.sum_sub_distrib]
  have hrate : (rate : ℝ) = (k : ℝ) * lam := rfl
  simp only [hrate, Complex.ofReal_mul, Complex.ofReal_natCast, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc (lam : ℂ) * (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1)
      = ((k : ℂ) * (1 / (k : ℂ))) * (lam : ℂ) *
          (Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) - 1) := by
        rw [mul_one_div_cancel hk_ne, one_mul]
    _ = (k : ℂ) * (lam : ℂ) * ((1 / (k : ℂ)) * Complex.exp ((t : ℂ) * (j : ℂ) * Complex.I) -
          1 / (k : ℂ)) := by ring

/-! ### Recurrences and Polynomial Monotonicity (Section 2, Item 1) -/

/-- First-order recurrence for the scaled PMF: for $k \ge 1$ and $n \ge 1$,
$$n \, h_k(n; \lambda) = \lambda \sum_{j=1}^{\min(k, n)} j \, h_k(n - j; \lambda).$$ -/
theorem orderPoissonScaledPmf_recurrence {k n : ℕ} (_hk : 1 ≤ k) (_hn : 1 ≤ n) (lam : ℝ) :
    (n : ℝ) * orderPoissonScaledPmf k lam n =
      lam * ∑ j ∈ Finset.Icc 1 (min k n), (j : ℝ) * orderPoissonScaledPmf k lam (n - j) := by
  rw [orderPoissonScaledPmf_def, Finset.mul_sum]
  have hterm : ∀ c ∈ weightTuples k n,
      (n : ℝ) * (lam ^ (∑ i : Fin k, c i) / ∏ i : Fin k, ((c i)! : ℝ)) =
        ∑ i : Fin k, if c i = 0 then 0 else
          lam * ((i.1 : ℝ) + 1) *
            (lam ^ (∑ l : Fin k, Function.update c i (c i - 1) l) /
              ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ)) := by
    intro c hc
    rw [mem_weightTuples_iff] at hc
    have hn_eq : (n : ℝ) = ∑ i : Fin k, ((i.1 : ℝ) + 1) * (c i : ℝ) := by
      exact_mod_cast hc.symm
    rw [hn_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = 0
    · simp [hci]
    · simp only [hci, ↓reduceIte]
      have hci_pos : 1 ≤ c i := Nat.pos_of_ne_zero hci
      have hsum_upd : ∑ l : Fin k, c l =
          (∑ l : Fin k, Function.update c i (c i - 1) l) + 1 := by
        have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ (Function.update c i (c i - 1))
          (Finset.mem_univ i)
        have herase : ∑ l ∈ Finset.univ.erase i, Function.update c i (c i - 1) l =
            ∑ l ∈ Finset.univ.erase i, c l := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          exact Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
        rw [← h1, ← h2, Function.update_self, herase]
        omega
      have hprod_upd : ∏ l : Fin k, ((c l)! : ℝ) =
          (c i : ℝ) * ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ) := by
        have h1 := Finset.mul_prod_erase Finset.univ (fun l ↦ ((c l)! : ℝ)) (Finset.mem_univ i)
        have h2 := Finset.mul_prod_erase Finset.univ
          (fun l ↦ ((Function.update c i (c i - 1) l)! : ℝ)) (Finset.mem_univ i)
        have herase : ∏ l ∈ Finset.univ.erase i, ((Function.update c i (c i - 1) l)! : ℝ) =
            ∏ l ∈ Finset.univ.erase i, ((c l)! : ℝ) := by
          refine Finset.prod_congr rfl fun l hl ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
        rw [← h1, ← h2, Function.update_self, herase]
        have hfac : (c i)! = c i * (c i - 1)! := by
          cases h : c i with
          | zero => exact absurd h hci
          | succ m => simp [Nat.factorial_succ]
        rw [hfac]
        push_cast
        ring
      have hci_ne : (c i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hci
      rw [hsum_upd, pow_succ, hprod_upd]
      field_simp [hci_ne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  have hfin : (∑ i : Fin k, ∑ c ∈ weightTuples k n, if c i = 0 then 0 else
      lam * ((i.1 : ℝ) + 1) *
        (lam ^ (∑ l : Fin k, Function.update c i (c i - 1) l) /
          ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ))) =
      ∑ j ∈ Finset.Icc 1 (min k n),
        lam * (j : ℝ) * orderPoissonScaledPmf k lam (n - j) := by
    have hbij : ∀ i : Fin k,
        (∑ c ∈ weightTuples k n, if c i = 0 then 0 else
          lam * ((i.1 : ℝ) + 1) *
            (lam ^ (∑ l : Fin k, Function.update c i (c i - 1) l) /
              ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ))) =
        if i.1 + 1 ≤ n then
          lam * ((i.1 : ℝ) + 1) * orderPoissonScaledPmf k lam (n - (i.1 + 1))
        else 0 := by
      intro i
      split_ifs with hin
      · have hflip : (∑ c ∈ weightTuples k n, if c i = 0 then 0 else
            lam * ((i.1 : ℝ) + 1) *
              (lam ^ (∑ l : Fin k, Function.update c i (c i - 1) l) /
                ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ))) =
            ∑ c ∈ weightTuples k n, if c i ≠ 0 then
              lam * ((i.1 : ℝ) + 1) *
                (lam ^ (∑ l : Fin k, Function.update c i (c i - 1) l) /
                  ∏ l : Fin k, ((Function.update c i (c i - 1) l)! : ℝ)) else 0 := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          by_cases hci : c i = 0 <;> simp [hci]
        rw [hflip, orderPoissonScaledPmf_def, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_nbij (fun c ↦ Function.update c i (c i - 1)) ?_ ?_ ?_ ?_
        · intro c hc
          rw [Finset.mem_filter, mem_weightTuples_iff] at hc
          rw [mem_weightTuples_iff]
          have h1 := Finset.add_sum_erase Finset.univ
            (fun l : Fin k ↦ (l.1 + 1) * Function.update c i (c i - 1) l) (Finset.mem_univ i)
          have h2 := Finset.add_sum_erase Finset.univ
            (fun l : Fin k ↦ (l.1 + 1) * c l) (Finset.mem_univ i)
          have herase : ∑ l ∈ Finset.univ.erase i,
              (l.1 + 1) * Function.update c i (c i - 1) l =
              ∑ l ∈ Finset.univ.erase i, (l.1 + 1) * c l := by
            refine Finset.sum_congr rfl fun l hl ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
          rw [← h1, Function.update_self, herase]
          rw [← h2] at hc
          have hci_pos : 1 ≤ c i := Nat.pos_of_ne_zero hc.2
          have hmul_sub : (i.1 + 1) * (c i - 1) + (i.1 + 1) = (i.1 + 1) * c i := by
            cases h : c i with
            | zero => omega
            | succ m => simp [Nat.mul_succ, add_comm]
          omega
        · intro c₁ hc₁ c₂ hc₂ heq
          rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
          ext l
          by_cases hl : l = i
          · subst hl
            have hi := congr_fun heq l
            simp only [Function.update_self] at hi
            omega
          · have hl' := congr_fun heq l
            simpa only [Function.update_of_ne hl] using hl'
        · intro c' hc'
          rw [Finset.mem_coe, mem_weightTuples_iff] at hc'
          refine ⟨Function.update c' i (c' i + 1), ?_, ?_⟩
          · rw [Finset.mem_coe, Finset.mem_filter, mem_weightTuples_iff]
            refine ⟨?_, by simp⟩
            have h1 := Finset.add_sum_erase Finset.univ
              (fun l : Fin k ↦ (l.1 + 1) * Function.update c' i (c' i + 1) l) (Finset.mem_univ i)
            have h2 := Finset.add_sum_erase Finset.univ
              (fun l : Fin k ↦ (l.1 + 1) * c' l) (Finset.mem_univ i)
            have herase : ∑ l ∈ Finset.univ.erase i,
                (l.1 + 1) * Function.update c' i (c' i + 1) l =
                ∑ l ∈ Finset.univ.erase i, (l.1 + 1) * c' l := by
              refine Finset.sum_congr rfl fun l hl ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _]
            rw [← h1, Function.update_self, herase]
            rw [← h2] at hc'
            have hmul_add : (i.1 + 1) * (c' i + 1) = (i.1 + 1) * c' i + (i.1 + 1) := by ring
            omega
          · ext l
            by_cases hl : l = i
            · subst hl; simp
            · simp [Function.update_of_ne hl]
        · intro _ _; rfl
      · refine Finset.sum_eq_zero fun c hc ↦ ?_
        rw [mem_weightTuples_iff] at hc
        have hle : (i.1 + 1) * c i ≤ n := by
          rw [← hc]
          exact Finset.single_le_sum (f := fun j : Fin k ↦ (j.1 + 1) * c j)
            (fun j _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        have hci0 : c i = 0 := by nlinarith
        simp [hci0]
    simp_rw [hbij]
    rw [← Finset.sum_filter]
    refine Finset.sum_nbij (fun i : Fin k ↦ i.1 + 1) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i₁ _ i₂ _ heq
      ext
      exact Nat.succ_injective heq
    · intro j hj
      rw [Finset.mem_coe, Finset.mem_Icc] at hj
      have hjk : j ≤ k := (Nat.le_min.mp hj.2).1
      have hjn : j ≤ n := (Nat.le_min.mp hj.2).2
      refine ⟨⟨j - 1, by omega⟩, ?_, Nat.sub_add_cancel hj.1⟩
      rw [Finset.mem_coe, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      dsimp only
      omega
    · intro i _
      push_cast
      ring
  rw [hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_Icc_one_split {α : Type*} [AddCommMonoid α] (m : ℕ) (hm : 1 ≤ m) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc 1 m, f j = f 1 + ∑ j ∈ Finset.Icc 2 m, f j := by
  have h1 : 1 ∈ Finset.Icc 1 m := Finset.left_mem_Icc.mpr hm
  have herase : (Finset.Icc 1 m).erase 1 = Finset.Icc 2 m := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [← Finset.add_sum_erase (Finset.Icc 1 m) f h1, herase]

/-- Difference recurrence for $n h_k(n; \lambda) - (n - 1) h_k(n - 1; \lambda)$ when $1 \le k$
and $2 \le n$. -/
theorem orderPoissonScaledPmf_diff_recurrence {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (lam : ℝ) :
    (n : ℝ) * orderPoissonScaledPmf k lam n -
      ((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) =
        lam * (∑ j ∈ Finset.Icc 1 (min k n), orderPoissonScaledPmf k lam (n - j)) -
          (if k + 1 ≤ n then lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 1 - k) else 0) := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have h1 := orderPoissonScaledPmf_recurrence hk hn1 lam
  have h2 := orderPoissonScaledPmf_recurrence hk hnm1 lam
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn1, Nat.cast_one]
  rw [hcast] at h2
  rw [h1, h2]
  by_cases hkn : k + 1 ≤ n
  · have hmin1 : min k n = k := Nat.min_eq_left (by omega)
    have hmin2 : min k (n - 1) = k := Nat.min_eq_left (by omega)
    simp only [hmin1, hmin2, hkn, ↓reduceIte]
    have hshift : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam (n - 1 - j) =
        ∑ j ∈ Finset.Icc 2 (k + 1), ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j) := by
      refine Finset.sum_nbij (fun x ↦ x + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; exact Nat.succ_injective h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.sub_add_cancel (by omega)⟩
      · intro j _
        have hsub : n - 1 - j = n - (j + 1) := by omega
        rw [hsub]
        push_cast
        ring
    rw [hshift]
    have hsplit1 : ∑ j ∈ Finset.Icc 1 k, (j : ℝ) * orderPoissonScaledPmf k lam (n - j) =
        1 * orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 k, (j : ℝ) * orderPoissonScaledPmf k lam (n - j) := by
      simpa using sum_Icc_one_split k hk (fun j ↦ (j : ℝ) * orderPoissonScaledPmf k lam (n - j))
    have hsplit2 : ∑ j ∈ Finset.Icc 2 (k + 1),
        ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j) =
        (∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j)) +
          (((k + 1 : ℕ) : ℝ) - 1) * orderPoissonScaledPmf k lam (n - (k + 1)) := by
      rw [Finset.sum_Icc_succ_top (by omega)]
    have hsplit3 : ∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - j) =
        orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (n - j) := by
      simpa using sum_Icc_one_split k hk (fun j ↦ orderPoissonScaledPmf k lam (n - j))
    rw [hsplit1, hsplit2, hsplit3]
    have hsubk : n - (k + 1) = n - 1 - k := by omega
    rw [hsubk]
    push_cast
    have hinner : ∑ j ∈ Finset.Icc 2 k,
        ((j : ℝ) * orderPoissonScaledPmf k lam (n - j) -
          ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j)) =
        ∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (n - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc lam * (1 * orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 k, (j : ℝ) * orderPoissonScaledPmf k lam (n - j)) -
          lam * ((∑ j ∈ Finset.Icc 2 k, ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j)) +
            ((k : ℝ) + 1 - 1) * orderPoissonScaledPmf k lam (n - 1 - k))
        = lam * (orderPoissonScaledPmf k lam (n - 1) +
            ∑ j ∈ Finset.Icc 2 k,
              ((j : ℝ) * orderPoissonScaledPmf k lam (n - j) -
                ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j))) -
            lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 1 - k) := by
          rw [Finset.sum_sub_distrib]
          ring
      _ = lam * (orderPoissonScaledPmf k lam (n - 1) +
            ∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (n - j)) -
            lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 1 - k) := by
          rw [hinner]
  · have hmin1 : min k n = n := Nat.min_eq_right (by omega)
    have hmin2 : min k (n - 1) = n - 1 := Nat.min_eq_right (by omega)
    simp only [hmin1, hmin2, hkn, ↓reduceIte, sub_zero]
    have hshift : ∑ j ∈ Finset.Icc 1 (n - 1),
        (j : ℝ) * orderPoissonScaledPmf k lam (n - 1 - j) =
        ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j) := by
      refine Finset.sum_nbij (fun x ↦ x + 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
      · intro _ _ _ _ h; exact Nat.succ_injective h
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_Icc] at hj
        refine ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Nat.sub_add_cancel (by omega)⟩
      · intro j _
        have hsub : n - 1 - j = n - (j + 1) := by omega
        rw [hsub]
        push_cast
        ring
    rw [hshift]
    have hsplit1 : ∑ j ∈ Finset.Icc 1 n, (j : ℝ) * orderPoissonScaledPmf k lam (n - j) =
        1 * orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * orderPoissonScaledPmf k lam (n - j) := by
      simpa using sum_Icc_one_split n hn1 (fun j ↦ (j : ℝ) * orderPoissonScaledPmf k lam (n - j))
    have hsplit3 : ∑ j ∈ Finset.Icc 1 n, orderPoissonScaledPmf k lam (n - j) =
        orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 n, orderPoissonScaledPmf k lam (n - j) := by
      simpa using sum_Icc_one_split n hn1 (fun j ↦ orderPoissonScaledPmf k lam (n - j))
    rw [hsplit1, hsplit3]
    have hinner : ∑ j ∈ Finset.Icc 2 n,
        ((j : ℝ) * orderPoissonScaledPmf k lam (n - j) -
          ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j)) =
        ∑ j ∈ Finset.Icc 2 n, orderPoissonScaledPmf k lam (n - j) := by
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    calc lam * (1 * orderPoissonScaledPmf k lam (n - 1) +
          ∑ j ∈ Finset.Icc 2 n, (j : ℝ) * orderPoissonScaledPmf k lam (n - j)) -
          lam * ∑ j ∈ Finset.Icc 2 n, ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j)
        = lam * (orderPoissonScaledPmf k lam (n - 1) +
            ∑ j ∈ Finset.Icc 2 n,
              ((j : ℝ) * orderPoissonScaledPmf k lam (n - j) -
                ((j : ℝ) - 1) * orderPoissonScaledPmf k lam (n - j))) := by
          rw [Finset.sum_sub_distrib]
          ring
      _ = lam * (orderPoissonScaledPmf k lam (n - 1) +
            ∑ j ∈ Finset.Icc 2 n, orderPoissonScaledPmf k lam (n - j)) := by
          rw [hinner]

/-- Three-term recurrence for the scaled PMF: for $1 \le k$ and $n \ge k + 1$,
$$n h_k(n) - (2(n - 1) + \lambda) h_k(n - 1) + (n - 2) h_k(n - 2) =
-\lambda(k + 1) h_k(n - 1 - k) + \lambda k h_k(n - 2 - k)$$
(with the last term omitted when $n = k + 1$). -/
theorem orderPoissonScaledPmf_three_term_recurrence {k n : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    (lam : ℝ) :
    (n : ℝ) * orderPoissonScaledPmf k lam n -
      (2 * ((n : ℝ) - 1) + lam) * orderPoissonScaledPmf k lam (n - 1) +
      ((n : ℝ) - 2) * orderPoissonScaledPmf k lam (n - 2) =
        -lam * ((k : ℝ) + 1) * orderPoissonScaledPmf k lam (n - 1 - k) +
          (if k + 2 ≤ n then lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 2 - k) else 0) := by
  have hn2 : 2 ≤ n := by omega
  have h1 := orderPoissonScaledPmf_diff_recurrence hk hn2 lam
  have hmin1 : min k n = k := Nat.min_eq_left (by omega)
  simp only [hn, hmin1, ↓reduceIte] at h1
  by_cases hn_eq : n = k + 1
  · subst hn_eq
    have hsub1 : k + 1 - 1 = k := by omega
    have hnot : ¬ k + 2 ≤ k + 1 := by omega
    simp only [hsub1, hnot, ↓reduceIte, add_zero] at h1 ⊢
    by_cases hk1 : k = 1
    · subst hk1
      norm_num [orderPoissonScaledPmf_one_order]
      ring
    · have hk2 : 2 ≤ k := by omega
      have h2 := orderPoissonScaledPmf_diff_recurrence hk hk2 lam
      have hnot2 : ¬ k + 1 ≤ k := by omega
      have hmin2 : min k k = k := min_self k
      simp only [hnot2, hmin2, ↓reduceIte, sub_zero] at h2
      have hsum_diff : (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k + 1 - j)) -
          (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k - j)) =
          orderPoissonScaledPmf k lam k - orderPoissonScaledPmf k lam 0 := by
        have hshift : ∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k - j) =
            ∑ j ∈ Finset.Icc 2 (k + 1), orderPoissonScaledPmf k lam (k + 1 - j) := by
          refine Finset.sum_nbij (fun x ↦ x + 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
          · intro _ _ _ _ h; exact Nat.succ_injective h
          · intro j hj
            rw [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              Nat.sub_add_cancel (by omega)⟩
          · intro j _
            congr 1; omega
        rw [hshift]
        have ha : ∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k + 1 - j) =
            orderPoissonScaledPmf k lam (k + 1 - 1) +
              ∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (k + 1 - j) :=
          sum_Icc_one_split k hk (fun j ↦ orderPoissonScaledPmf k lam (k + 1 - j))
        have hb : ∑ j ∈ Finset.Icc 2 (k + 1), orderPoissonScaledPmf k lam (k + 1 - j) =
            (∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (k + 1 - j)) +
              orderPoissonScaledPmf k lam (k + 1 - (k + 1)) := by
          rw [Finset.sum_Icc_succ_top (by omega)]
        rw [ha, hb, Nat.add_sub_cancel, Nat.sub_self]
        ring
      have hcast_k : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hsub2 : k + 1 - 2 = k - 1 := by omega
      rw [hcast_k] at h1 ⊢
      rw [hsub2, Nat.sub_self, orderPoissonScaledPmf_zero_arg] at *
      have hcomb : ((k : ℝ) + 1) * orderPoissonScaledPmf k lam (k + 1) -
          (k : ℝ) * orderPoissonScaledPmf k lam k -
          ((k : ℝ) * orderPoissonScaledPmf k lam k -
            ((k : ℝ) - 1) * orderPoissonScaledPmf k lam (k - 1)) =
          lam * (orderPoissonScaledPmf k lam k - 1) -
            lam * (k : ℝ) * 1 := by
        calc _ = lam * ((∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k + 1 - j)) -
              (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (k - j))) -
              lam * (k : ℝ) * 1 := by linarith [h1, h2]
          _ = lam * (orderPoissonScaledPmf k lam k - 1) - lam * (k : ℝ) * 1 := by
              rw [hsum_diff]
      linarith
  · have hn_ge : k + 2 ≤ n := by omega
    have hnm1_ge2 : 2 ≤ n - 1 := by omega
    have h2 := orderPoissonScaledPmf_diff_recurrence hk hnm1_ge2 lam
    have hkn' : k + 1 ≤ n - 1 := by omega
    have hmin2 : min k (n - 1) = k := Nat.min_eq_left (by omega)
    simp only [hkn', hmin2, ↓reduceIte] at h2
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hsub11 : n - 1 - 1 = n - 2 := by omega
    rw [hcast1, hsub11] at h2
    have hsum_diff : (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - j)) -
        (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - 1 - j)) =
        orderPoissonScaledPmf k lam (n - 1) - orderPoissonScaledPmf k lam (n - 1 - k) := by
      have hshift : ∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - 1 - j) =
          ∑ j ∈ Finset.Icc 2 (k + 1), orderPoissonScaledPmf k lam (n - j) := by
        refine Finset.sum_nbij (fun x ↦ x + 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; exact Nat.succ_injective h
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
            Nat.sub_add_cancel (by omega)⟩
        · intro j _
          congr 1; omega
      rw [hshift]
      have ha : ∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - j) =
          orderPoissonScaledPmf k lam (n - 1) +
            ∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (n - j) :=
        sum_Icc_one_split k hk (fun j ↦ orderPoissonScaledPmf k lam (n - j))
      have hb : ∑ j ∈ Finset.Icc 2 (k + 1), orderPoissonScaledPmf k lam (n - j) =
          (∑ j ∈ Finset.Icc 2 k, orderPoissonScaledPmf k lam (n - j)) +
            orderPoissonScaledPmf k lam (n - (k + 1)) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have hsubk : n - (k + 1) = n - 1 - k := by omega
      rw [ha, hb, hsubk]
      ring
    simp only [hn_ge, ↓reduceIte]
    have hcomb : (n : ℝ) * orderPoissonScaledPmf k lam n -
        ((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) -
        (((n : ℝ) - 1) * orderPoissonScaledPmf k lam (n - 1) -
          ((n : ℝ) - 1 - 1) * orderPoissonScaledPmf k lam (n - 2)) =
        lam * (orderPoissonScaledPmf k lam (n - 1) - orderPoissonScaledPmf k lam (n - 1 - k)) -
          lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 1 - k) +
          lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 2 - k) := by
      calc _ = lam * ((∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - j)) -
            (∑ j ∈ Finset.Icc 1 k, orderPoissonScaledPmf k lam (n - 1 - j))) -
            lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 1 - k) +
            lam * (k : ℝ) * orderPoissonScaledPmf k lam (n - 2 - k) := by linarith [h1, h2]
        _ = _ := by rw [hsum_diff]
    linarith

/-- Polynomial representation of $h_k(n; \lambda)$ as a polynomial in $\lambda$ (Section 2,
Item 1). -/
def orderPoissonScaledPoly (k n : ℕ) : Polynomial ℝ :=
  ∑ c ∈ weightTuples k n,
    Polynomial.monomial (∑ i : Fin k, c i) (1 / ∏ i : Fin k, ((c i)! : ℝ))

/-- Evaluating `orderPoissonScaledPoly k n` at $\lambda$ gives `orderPoissonScaledPmf k lam n`. -/
@[simp]
theorem eval_orderPoissonScaledPoly (k n : ℕ) (lam : ℝ) :
    (orderPoissonScaledPoly k n).eval lam = orderPoissonScaledPmf k lam n := by
  rw [orderPoissonScaledPoly, orderPoissonScaledPmf_def]
  change (Polynomial.evalRingHom lam) _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp [Polynomial.eval_monomial, div_eq_inv_mul]

/-- Every coefficient of `orderPoissonScaledPoly k n` is nonnegative. -/
theorem coeff_orderPoissonScaledPoly_nonneg (k n d : ℕ) :
    0 ≤ (orderPoissonScaledPoly k n).coeff d := by
  rw [orderPoissonScaledPoly]
  change 0 ≤ (Polynomial.lcoeff ℝ d) _
  rw [map_sum]
  refine Finset.sum_nonneg fun c _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  split_ifs
  · exact div_nonneg zero_le_one (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
  · exact le_rfl

/-- For $n \ge 1$, `orderPoissonScaledPoly k n` has zero constant term (Section 2, Item 1). -/
theorem coeff_orderPoissonScaledPoly_zero_of_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (orderPoissonScaledPoly k n).coeff 0 = 0 := by
  rw [orderPoissonScaledPoly]
  change (Polynomial.lcoeff ℝ 0) _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [mem_weightTuples_iff] at hc
  have hsum_ne : ∑ i : Fin k, c i ≠ 0 := by
    intro h0
    have hci : ∀ i : Fin k, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    have hn0 : n = 0 := by
      rw [← hc]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hci i]
    omega
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hsum_ne]

/-- For $1 \le k$, `orderPoissonScaledPoly k n` has degree $n$ (Section 2, Item 1). -/
theorem natDegree_orderPoissonScaledPoly {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (orderPoissonScaledPoly k n).natDegree = n := by
  apply le_antisymm
  · rw [orderPoissonScaledPoly]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le n, fun c hc ↦ ?_⟩
    rw [mem_weightTuples_iff] at hc
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    rw [← hc]
    exact Finset.sum_le_sum fun i _ ↦ Nat.le_mul_of_pos_left (c i) (Nat.succ_pos i.1)
  · have hcoeff : (orderPoissonScaledPoly k n).coeff n ≠ 0 := by
      rw [orderPoissonScaledPoly]
      change (Polynomial.lcoeff ℝ n) _ ≠ 0
      rw [map_sum]
      have hpos : 0 < ∑ c ∈ weightTuples k n,
          (Polynomial.lcoeff ℝ n)
            (Polynomial.monomial (∑ i : Fin k, c i)
              (1 / ∏ i : Fin k, ((c i)! : ℝ))) := by
        refine Finset.sum_pos' (fun c _ ↦ ?_) ?_
        · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
          split_ifs
          · exact div_nonneg zero_le_one (Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _)
          · exact le_rfl
        · refine ⟨Pi.single ⟨0, hk⟩ n, single_zero_mem_weightTuples hk n, ?_⟩
          have hsum_single : ∑ i : Fin k, (Pi.single ⟨0, hk⟩ n : Fin k → ℕ) i = n := by
            rw [Finset.sum_eq_single ⟨0, hk⟩]
            · simp
            · intro j _ hj; simp [Pi.single_eq_of_ne hj]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hsum_single,
            Finsupp.single_eq_same]
          exact div_pos zero_lt_one
            (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))
      exact hpos.ne'
    exact Polynomial.le_natDegree_of_ne_zero hcoeff

/-- For every $k$ and $n$, $\lambda \mapsto h_k(n; \lambda)$ is continuous on $\mathbb{R}$. -/
theorem continuous_orderPoissonScaledPmf (k n : ℕ) :
    Continuous (fun lam : ℝ ↦ orderPoissonScaledPmf k lam n) := by
  simpa only [eval_orderPoissonScaledPoly] using (orderPoissonScaledPoly k n).continuous

/-- For $1 \le k$ and $n \ge 1$, $\lambda \mapsto h_k(n; \lambda)$ is strictly increasing on
$[0, \infty)$ (Section 2, Item 1). -/
theorem strictMonoOn_orderPoissonScaledPmf {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    StrictMonoOn (fun lam : ℝ ↦ orderPoissonScaledPmf k lam n) (Set.Ici 0) := by
  intro a ha b hb hab
  simp only [orderPoissonScaledPmf_def]
  refine Finset.sum_lt_sum_of_nonempty ⟨Pi.single ⟨0, hk⟩ n, single_zero_mem_weightTuples hk n⟩ ?_
  intro c hc
  rw [mem_weightTuples_iff] at hc
  have hsum_ne : ∑ i : Fin k, c i ≠ 0 := by
    intro h0
    have hci : ∀ i : Fin k, c i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    have hn0 : n = 0 := by
      rw [← hc]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hci i]
    omega
  have hdenom : 0 < ∏ i : Fin k, ((c i)! : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_lt_div_of_pos_right (pow_lt_pow_left₀ hab ha hsum_ne) hdenom

/-! ### Mean and Variance Formulas (Philippou 1984, Section 2) -/

/-- The mean $\mu_k(\lambda) = \kappa(k) \lambda$ of the Poisson distribution of order $k$. -/
def orderPoissonMean (k : ℕ) (lam : ℝ) : ℝ :=
  (kappa k : ℝ) * lam

/-- Unfolding formula for `orderPoissonMean`. -/
theorem orderPoissonMean_def (k : ℕ) (lam : ℝ) :
    orderPoissonMean k lam = (kappa k : ℝ) * lam := rfl

/-- The variance $\sigma_k^2(\lambda) = \frac{1}{6} k(k+1)(2k+1)\lambda$ of the Poisson
distribution of order $k$. -/
def orderPoissonVar (k : ℕ) (lam : ℝ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * lam

/-- Unfolding formula for `orderPoissonVar`. -/
theorem orderPoissonVar_def (k : ℕ) (lam : ℝ) :
    orderPoissonVar k lam = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * lam := rfl

private lemma sum_sq_Icc (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ 2 = (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring

private lemma integrable_natCast_orderUniformJump (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (orderUniformJumpMeasure k hk) := by
  rw [← Measure.sum_smul_dirac (orderUniformJumpMeasure k hk)]
  refine integrable_sum_dirac (fun _ ↦ measure_ne_top _ _)
    (summable_of_ne_finset_zero (s := Finset.Icc 1 k) fun n hn ↦ ?_)
  rw [← measureReal_def, orderUniformJumpMeasure_real_singleton k hk n, ite_eq_right hn, zero_mul]

private lemma integrable_sq_natCast_orderUniformJump (k : ℕ) (hk : 1 ≤ k) :
    Integrable (fun n : ℕ ↦ ((n : ℝ) ^ 2)) (orderUniformJumpMeasure k hk) := by
  rw [← Measure.sum_smul_dirac (orderUniformJumpMeasure k hk)]
  refine integrable_sum_dirac (fun _ ↦ measure_ne_top _ _)
    (summable_of_ne_finset_zero (s := Finset.Icc 1 k) fun n hn ↦ ?_)
  rw [← measureReal_def, orderUniformJumpMeasure_real_singleton k hk n, ite_eq_right hn, zero_mul]

private lemma integral_natCast_orderUniformJump (k : ℕ) (hk : 1 ≤ k) :
    ∫ n : ℕ, (n : ℝ) ∂(orderUniformJumpMeasure k hk) = ((k : ℝ) + 1) / 2 := by
  rw [integral_countable (integrable_natCast_orderUniformJump k hk),
    tsum_eq_sum (s := Finset.Icc 1 k)]
  · have hsum : ∑ n ∈ Finset.Icc 1 k, (orderUniformJumpMeasure k hk).real {n} • (n : ℝ) =
        (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [orderUniformJumpMeasure_real_singleton k hk n, ite_eq_left hn, smul_eq_mul]
    have hnat : ∑ n ∈ Finset.Icc 1 k, (n : ℝ) = (kappa k : ℝ) := by
      simpa using congr_arg (Nat.cast : ℕ → ℝ) (sum_Icc_eq_kappa k)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, hnat, kappa_cast]
    field_simp [hk_ne]
  · intro n hn
    rw [orderUniformJumpMeasure_real_singleton k hk n, ite_eq_right hn, zero_smul]

private lemma integral_sq_natCast_orderUniformJump (k : ℕ) (hk : 1 ≤ k) :
    ∫ n : ℕ, (n : ℝ) ^ 2 ∂(orderUniformJumpMeasure k hk) =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 := by
  rw [integral_countable (integrable_sq_natCast_orderUniformJump k hk),
    tsum_eq_sum (s := Finset.Icc 1 k)]
  · have hsum : ∑ n ∈ Finset.Icc 1 k, (orderUniformJumpMeasure k hk).real {n} • ((n : ℝ) ^ 2) =
        (1 / (k : ℝ)) * ∑ n ∈ Finset.Icc 1 k, (n : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [orderUniformJumpMeasure_real_singleton k hk n, ite_eq_left hn, smul_eq_mul]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsum, sum_sq_Icc]
    field_simp [hk_ne]
  · intro n hn
    rw [orderUniformJumpMeasure_real_singleton k hk n, ite_eq_right hn, zero_smul]

/-- **Mean of the Poisson distribution of order $k$ (Philippou 1984)**:
$\mathbb{E}[Y_{k,\lambda}] = \kappa(k) \lambda$. -/
theorem integral_natCast_orderPoissonMeasure (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    ∫ n : ℕ, (n : ℝ) ∂(orderPoissonMeasure k hk lam hlam) = orderPoissonMean k lam := by
  let rate : ℝ≥0 := ⟨(k : ℝ) * lam, by positivity⟩
  have hmap : ∫ n : ℕ, (n : ℝ) ∂(orderPoissonMeasure k hk lam hlam) =
      ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) x
        ∂((orderPoissonMeasure k hk lam hlam).map (Nat.cast : ℕ → ℝ)) := by
    rw [integral_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, orderPoissonMeasure_eq_compoundPoissonMeasure k hk lam hlam]
  change ∫ x : ℝ, (ContinuousLinearMap.id ℝ ℝ) x
    ∂((TauCeti.Probability.compoundPoissonMeasure rate
      (orderUniformJumpMeasure k hk)).map (Nat.cast : ℕ → ℝ)) = orderPoissonMean k lam
  rw [← Nat.coe_castAddMonoidHom,
    TauCeti.Probability.map_compoundPoissonMeasure _ _ _ (by fun_prop),
    Nat.coe_castAddMonoidHom,
    TauCeti.Probability.integral_continuousLinearMap_compoundPoissonMeasure]
  simp only [ContinuousLinearMap.coe_id', id_eq]
  rw [integral_map (by fun_prop) (by fun_prop), integral_natCast_orderUniformJump k hk,
    orderPoissonMean_def, kappa_cast]
  have hrate : (rate : ℝ) = (k : ℝ) * lam := rfl
  rw [hrate]; ring

/-- **Variance of the Poisson distribution of order $k$ (Philippou 1984)**:
$\mathrm{Var}(Y_{k,\lambda}) = \frac{1}{6} k(k+1)(2k+1)\lambda$. -/
theorem variance_natCast_orderPoissonMeasure (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) (orderPoissonMeasure k hk lam hlam) =
      orderPoissonVar k lam := by
  let rate : ℝ≥0 := ⟨(k : ℝ) * lam, by positivity⟩
  have hvar : ProbabilityTheory.variance (Nat.cast : ℕ → ℝ) (orderPoissonMeasure k hk lam hlam) =
      ProbabilityTheory.variance id
        ((orderPoissonMeasure k hk lam hlam).map (Nat.cast : ℕ → ℝ)) := by
    rw [variance_map aemeasurable_id (by fun_prop)]; rfl
  rw [hvar, orderPoissonMeasure_eq_compoundPoissonMeasure k hk lam hlam]
  change ProbabilityTheory.variance id
    ((TauCeti.Probability.compoundPoissonMeasure rate
      (orderUniformJumpMeasure k hk)).map (Nat.cast : ℕ → ℝ)) = orderPoissonVar k lam
  rw [← Nat.coe_castAddMonoidHom,
    TauCeti.Probability.map_compoundPoissonMeasure _ _ _ (by fun_prop),
    Nat.coe_castAddMonoidHom,
    TauCeti.Probability.variance_id_compoundPoissonMeasure]
  rw [integral_map (by fun_prop) (by fun_prop), integral_sq_natCast_orderUniformJump k hk,
    orderPoissonVar_def]
  have hrate : (rate : ℝ) = (k : ℝ) * lam := rfl
  rw [hrate]; ring

/-- Integrability of `n ↦ (n : ℝ)` under `orderPoissonMeasure k hk lam hlam`. -/
theorem integrable_natCast_orderPoissonMeasure (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    Integrable (fun n : ℕ ↦ (n : ℝ)) (orderPoissonMeasure k hk lam hlam) := by
  let rate : ℝ≥0 := ⟨(k : ℝ) * lam, by positivity⟩
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := Measurable.of_discrete
  have h := TauCeti.Probability.integrable_continuousLinearMap_compoundPoissonMeasure
    (ContinuousLinearMap.id ℝ ℝ)
    ((integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).2
      (integrable_natCast_orderUniformJump k hk)) rate
  rw [← Nat.coe_castAddMonoidHom,
    ← TauCeti.Probability.map_compoundPoissonMeasure _ _ _ hmeas,
    Nat.coe_castAddMonoidHom] at h
  have h' : Integrable (fun x : ℝ ↦ x)
      ((orderPoissonMeasure k hk lam hlam).map (Nat.cast : ℕ → ℝ)) := by
    rw [orderPoissonMeasure_eq_compoundPoissonMeasure k hk lam hlam]; exact h
  exact (integrable_map_measure aestronglyMeasurable_id hmeas.aemeasurable).1 h'

/-- Series form of the mean: $\sum_{n=0}^\infty n f_k(n; \lambda) = \kappa(k) \lambda$. -/
theorem hasSum_mul_orderPoissonPmfReal (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    HasSum (fun n : ℕ ↦ (n : ℝ) * orderPoissonPmfReal k lam n) (orderPoissonMean k lam) := by
  have hint_dirac : Integrable (fun n : ℕ ↦ (n : ℝ))
      (Measure.sum fun n : ℕ ↦ (orderPoissonMeasure k hk lam hlam {n}) • Measure.dirac n) := by
    rw [Measure.sum_smul_dirac]; exact integrable_natCast_orderPoissonMeasure k hk lam hlam
  have hsum := hasSum_integral_measure hint_dirac
  rw [Measure.sum_smul_dirac, integral_natCast_orderPoissonMeasure] at hsum
  convert hsum using 1
  ext n
  rw [integral_smul_measure, integral_dirac, ← measureReal_def,
    orderPoissonMeasure_real_singleton, smul_eq_mul, mul_comm]

end Papers.arxiv_2309_13493
