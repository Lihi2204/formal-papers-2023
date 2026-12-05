module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: László Györfi, Attila Lovas, Miklós
   Rásonyi, "On the strong stability of ergodic iterations", arXiv:2304.04657,
   https://arxiv.org/abs/2304.04657, DOI: https://doi.org/10.1017/jpr.2024.70. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2304_04657.MonotoneIterations

import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Random-Multiplier Monotone Iterations (`Remark 4`)

This module formalizes `Remark 4` (`\label{multitipe}`, Section 2) of Györfi, Lovas, and Rásonyi,
*On the strong stability of ergodic iterations* (`arXiv:2304.04657`) under standard Lean axioms:

1. **Counterexample to unamended `Remark 4` (`not_satisfiesSLLN_unamended_remark4`)**: an explicit
   quadratic-coupling iteration on `NonnegOrthant 1` driven by adjacent pairs `Z_t = (ε_t, ε_{t-1})`
   of i.i.d. $\mathrm{Bernoulli}(1/4)$ variables satisfies the adapted conditional drift bound with
   `ρ(t) = 2 ε_t` and `(E[∏_{j=1}^n ρ(j)])^{1/n} = 1/2 < 1`, yet `E[|X_0^{(-n)}(0)|_1] → ∞` and
   `SatisfiesSLLNMap` fails.
2. **Sharp repaired `Remark 4` (`isStronglyStable_and_slln_of_random_monotone_contraction`)**:
   under pathwise order-difference contraction with a nonnegative stationary multiplier `ρ(t)`
   satisfying `limsup_{n → ∞} (E[∏_{j=1}^n ρ(j)])^{1/n} < 1` and uniformly bounded kick at `0`,
   `(F, Z)` is both strongly stable and satisfies the strong law of large numbers.

## Main declarations

- `Papers.arxiv_2304_04657.remark4CounterexampleMap`,
  `Papers.arxiv_2304_04657.not_satisfiesSLLN_unamended_remark4`.
- `Papers.arxiv_2304_04657.isStronglyStable_and_slln_of_random_monotone_contraction`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 2,
lines 560–583 (`Remark 4`).

## Formalization Notes

See `README.md#formalization-notes` for `not_satisfiesSLLN_unamended_remark4`.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section Remark4RandomMultipliers

/-- Quadratic-coupling counterexample map on `NonnegOrthant 1` driven by adjacent pairs
`Z_t = (ε_t, ε_{t-1})` (`README.md#formalization-notes` for `Remark 4`). -/
noncomputable def remark4CounterexampleMap (x : NonnegOrthant 1) (z : ℝ × ℝ) :
    NonnegOrthant 1 :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 8 * max 0 z.1 * max 0 z.2 * x.1 0 + 1),
    fun _ ↦ by have hx := x.2 0; positivity⟩

/-- Definitional expansion of `remark4CounterexampleMap`. -/
lemma remark4CounterexampleMap_def (x : NonnegOrthant 1) (z : ℝ × ℝ) :
    remark4CounterexampleMap x z =
      ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ 8 * max 0 z.1 * max 0 z.2 * x.1 0 + 1),
        fun _ ↦ by have hx := x.2 0; positivity⟩ := by rfl

@[simp, grind =] lemma remark4CounterexampleMap_apply (x : NonnegOrthant 1) (z : ℝ × ℝ) :
    (remark4CounterexampleMap x z).1 0 = 8 * max 0 z.1 * max 0 z.2 * x.1 0 + 1 := by rfl

private lemma measurable_remark4CounterexampleMap :
    Measurable (Function.uncurry remark4CounterexampleMap) := by
  rw [NonnegOrthant.measurable_iff]
  refine (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp (Measurable.of_eval fun _ ↦ ?_)
  have hx0 : Measurable (fun p : NonnegOrthant 1 × (ℝ × ℝ) ↦ p.1.1 0) :=
    ((PiLp.continuous_apply 2 _ 0).comp (NonnegOrthant.continuous_val 1)).measurable.comp
      measurable_fst
  have hz1 : Measurable (fun p : NonnegOrthant 1 × (ℝ × ℝ) ↦ max 0 p.2.1) :=
    measurable_const.max (measurable_fst.comp measurable_snd)
  have hz2 : Measurable (fun p : NonnegOrthant 1 × (ℝ × ℝ) ↦ max 0 p.2.2) :=
    measurable_const.max (measurable_snd.comp measurable_snd)
  exact (((measurable_const.mul hz1).mul hz2).mul hx0).add measurable_const

private lemma monotone_remark4CounterexampleMap (z : ℝ × ℝ) :
    Monotone fun x ↦ remark4CounterexampleMap x z := by
  intro x y hxy; rw [NonnegOrthant.le_iff]; intro i
  rw [Subsingleton.elim i 0, remark4CounterexampleMap_apply, remark4CounterexampleMap_apply]
  have hm : 0 ≤ 8 * max 0 z.1 * max 0 z.2 :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_left 0 z.1)) (le_max_left 0 z.2)
  linarith [mul_le_mul_of_nonneg_left (NonnegOrthant.le_iff.mp hxy 0) hm]

private lemma indepFun_coord_pastFiltration {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {ε : ℤ → Ω → α}
    (hε_meas : ∀ i : ℤ, Measurable (ε i)) (hindep : iIndepFun ε μ) (Z : ℤ → Ω → α × α)
    (hZ_eq : ∀ i : ℤ, Z i = fun ω ↦ (ε i ω, ε (i - 1) ω)) (t : ℤ) :
    Indep (MeasurableSpace.comap (ε (t + 1)) inferInstance) (pastFiltration Z t) μ := by
  have hdisj : Disjoint ({t + 1} : Set ℤ) {j : ℤ | j ≤ t} :=
    Set.disjoint_singleton_left.mpr (by simp only [Set.mem_ofPred_eq]; omega)
  have hind := indep_iSup_of_disjoint (fun i ↦ (hε_meas i).comap_le) hindep hdisj
  have hS : (⨆ i ∈ ({t + 1} : Set ℤ), MeasurableSpace.comap (ε i) inferInstance) =
      MeasurableSpace.comap (ε (t + 1)) inferInstance := by simp
  have hT : pastFiltration Z t ≤
      ⨆ i ∈ ({j : ℤ | j ≤ t} : Set ℤ), MeasurableSpace.comap (ε i) inferInstance := by
    rw [pastFiltration_def]; refine iSup_le fun j ↦ ?_
    rw [hZ_eq j.1]
    have hm1 : Measurable[⨆ i ∈ ({j : ℤ | j ≤ t} : Set ℤ),
        MeasurableSpace.comap (ε i) inferInstance] (fun ω ↦ ε j.1 ω) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ {j : ℤ | j ≤ t}) ↦
        MeasurableSpace.comap (ε i) inferInstance) j.1 j.2)
    have hm2 : Measurable[⨆ i ∈ ({j : ℤ | j ≤ t} : Set ℤ),
        MeasurableSpace.comap (ε i) inferInstance] (fun ω ↦ ε (j.1 - 1) ω) :=
      Measurable.of_comap_le (le_iSup₂ (f := fun i (_ : i ∈ {j : ℤ | j ≤ t}) ↦
        MeasurableSpace.comap (ε i) inferInstance) (j.1 - 1)
        (le_trans (by norm_num : j.1 - 1 ≤ j.1) j.2))
    exact (hm1.prodMk hm2).comap_le
  rw [hS] at hind; exact indep_of_indep_of_le hind le_rfl hT

/-- Counterexample to unamended `Remark 4` (`\label{multitipe}`, `README.md#formalization-notes`):
even with an
`F_t`-adapted stationary ergodic multiplier `ρ(t)` satisfying
`(E[∏_{j=1}^n ρ(j)])^(1/n) = 1/2 < 1` and conditional drift
`E[|F(x, Z_{t+1})|_1 | F_t] ≤ ρ(t) |x|_1 + 1`, positive correlation across consecutive `Z_t`
causes `E[|X_0^{(-n)}(0)|_1] ≥ (1/4) * 2^(n-1) → ∞` and violates `SatisfiesSLLNMap`. -/
theorem not_satisfiesSLLN_unamended_remark4 :
    let ν : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    let μ : Measure (ℤ → Bool) := Measure.infinitePi fun _ : ℤ ↦ ν
    let ε : ℤ → (ℤ → Bool) → ℝ := fun i ω ↦ if ω i then 1 else 0
    let Z : ℤ → (ℤ → Bool) → ℝ × ℝ := fun i ω ↦ (ε i ω, ε (i - 1) ω)
    let ρ : ℤ → (ℤ → Bool) → ℝ := fun t ω ↦ 2 * ε t ω
    IsProbabilityMeasure μ ∧
      IsTwoSidedErgodicProcess Z μ ∧
      (∀ t : ℤ, Measurable[pastFiltration Z t] (ρ t)) ∧
      IsTwoSidedErgodicProcess ρ μ ∧
      (∀ t ω, 0 ≤ ρ t ω) ∧
      (∀ n : ℕ, 1 ≤ n → Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω) μ ∧
        (∫ ω, ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω ∂μ) ^ ((n : ℝ)⁻¹) = 1 / 2) ∧
      (∀ t : ℤ, ∀ x : NonnegOrthant 1,
        Integrable (fun ω ↦ lpNorm 1 (remark4CounterexampleMap x (Z (t + 1) ω)).1) μ ∧
        μ[fun ω ↦ lpNorm 1 (remark4CounterexampleMap x (Z (t + 1) ω)).1 | pastFiltration Z t]
          ≤ᵐ[μ] fun ω ↦ ρ t ω * lpNorm 1 x.1 + 1) ∧
      (∀ n : ℕ, 1 ≤ n → (1 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) ≤
        ∫ ω, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ) ∧
      ¬ SatisfiesSLLNMap Subtype.val remark4CounterexampleMap Z μ := by
  intro ν μ ε Z ρ
  have hcoord_erg : IsTwoSidedErgodicProcess (fun i (ω : ℤ → Bool) ↦ ω i) μ :=
    ⟨fun i ↦ (measurable_pi_apply i).aemeasurable, by
      rw [twoSidedPathLaw_coord]; exact Measure.ergodic_twoSidedShift_infinitePi_const ν⟩
  have hφ_meas : Measurable (fun b : Bool ↦ if b then (1 : ℝ) else 0) := Measurable.of_discrete
  have hε_meas : ∀ i : ℤ, Measurable (ε i) := fun i ↦ hφ_meas.comp (measurable_pi_apply i)
  have hε_erg : IsTwoSidedErgodicProcess ε μ := hcoord_erg.comp_measurable hφ_meas
  have hε_indep : iIndepFun ε μ :=
    (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id).comp
      (fun (_ : ℤ) (b : Bool) ↦ if b then (1 : ℝ) else 0) (fun _ ↦ hφ_meas)
  have hZ_erg : IsTwoSidedErgodicProcess Z μ := by
    have heq : Z = twoSidedSlidingFactor (fun x : ℤ → ℝ ↦ (x 0, x (-1))) ε := by
      ext i ω <;> simp [Z, ε, twoSidedSlidingFactor_apply, twoSidedProcessShift_apply,
        sub_eq_add_neg, add_comm]
    rw [heq]
    exact hε_erg.twoSidedSlidingFactor ((measurable_pi_apply 0).prodMk (measurable_pi_apply (-1)))
  have hZ_meas : ∀ i : ℤ, Measurable (Z i) := fun i ↦ (hε_meas i).prodMk (hε_meas (i - 1))
  have hε_in_past : ∀ t : ℤ, Measurable[pastFiltration Z t] (ε t) := fun t ↦
    @Measurable.comp _ _ _ (pastFiltration Z t) _ _ Prod.fst (Z t)
      measurable_fst (measurable_pastFiltration_coord Z le_rfl)
  have hρ_past : ∀ t : ℤ, Measurable[pastFiltration Z t] (ρ t) := fun t ↦
    @Measurable.comp _ _ _ (pastFiltration Z t) _ _ (fun r : ℝ ↦ 2 * r) (ε t)
      (measurable_const.mul measurable_id) (hε_in_past t)
  have hρ_erg : IsTwoSidedErgodicProcess ρ μ :=
    hε_erg.comp_measurable (measurable_const.mul measurable_id)
  have hε_nn : ∀ i ω, 0 ≤ ε i ω := fun i ω ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hρ_nn : ∀ t ω, 0 ≤ ρ t ω := fun t ω ↦ mul_nonneg (by norm_num) (hε_nn t ω)
  have hε_le1 : ∀ i ω, ε i ω ≤ 1 := fun i ω ↦ by dsimp [ε]; split_ifs <;> norm_num
  have hε_int : ∀ i : ℤ, Integrable (ε i) μ := fun i ↦
    Integrable.of_bound (hε_meas i).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hε_nn i ω)]; exact hε_le1 i ω)
  have hε_mean : ∀ i : ℤ, ∫ ω, ε i ω ∂μ = (1 / 4 : ℝ) := fun i ↦ by
    have hmap := Measure.infinitePi_map_eval (μ := fun _ : ℤ ↦ ν) i
    have hint_eq : ∫ ω, ε i ω ∂μ =
        ∫ b, (fun b : Bool ↦ if b then (1 : ℝ) else 0) b ∂(μ.map (fun ω : ℤ → Bool ↦ ω i)) := by
      have hm := integral_map (μ := μ) (φ := fun ω : ℤ → Bool ↦ ω i)
        (measurable_pi_apply i).aemeasurable hφ_meas.aestronglyMeasurable
        (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)
      exact hm.symm
    rw [hint_eq, hmap, integral_bernoulliMeasure]; norm_num
  have hρ_mean : ∀ j : ℤ, ∫ ω, ρ j ω ∂μ = (1 / 2 : ℝ) := fun j ↦ by
    change ∫ ω, 2 * ε j ω ∂μ = (1 / 2 : ℝ); rw [integral_const_mul, hε_mean j]; norm_num
  have hρ_indep : iIndepFun ρ μ :=
    hε_indep.comp (fun _ r ↦ 2 * r) (fun _ ↦ measurable_const.mul measurable_id)
  have hprod_cond : ∀ n : ℕ, 1 ≤ n →
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω) μ ∧
      (∫ ω, ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω ∂μ) ^ ((n : ℝ)⁻¹) = 1 / 2 := fun n hn ↦ by
    have hbd : Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω) μ :=
      Integrable.of_bound (Finset.measurable_fun_prod _ fun j _ ↦
        measurable_const.mul (hε_meas j)).aestronglyMeasurable
        ((2 : ℝ) ^ (Finset.Icc (1 : ℤ) n).card) (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ hρ_nn j ω),
            ← Finset.prod_const]
          exact Finset.prod_le_prod₀ (fun j _ ↦ hρ_nn j ω) fun j _ ↦ by
            dsimp [ρ]; linarith [hε_le1 j ω])
    refine ⟨hbd, ?_⟩
    let s : Finset ℤ := Finset.Icc (1 : ℤ) n
    have hInt_val : ∫ ω, ∏ j ∈ s, ρ j ω ∂μ = (1 / 2 : ℝ) ^ n := by
      rw [show (fun ω ↦ ∏ j ∈ s, ρ j ω) = fun ω ↦ ∏ j : s, ρ j.1 ω from
          funext fun ω ↦ (Finset.prod_coe_sort s fun j ↦ ρ j ω).symm,
        (hρ_indep.precomp Subtype.coe_injective).integral_fun_prod_eq_prod_integral
          (fun j ↦ (measurable_const.mul (hε_meas j.1)).aestronglyMeasurable)]
      simp_rw [hρ_mean, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      rw [show s.card = n by simp only [s, Int.card_Icc]; omega]
    rw [hInt_val, ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one]
  have hdrift : ∀ t : ℤ, ∀ x : NonnegOrthant 1,
      Integrable (fun ω ↦ lpNorm 1 (remark4CounterexampleMap x (Z (t + 1) ω)).1) μ ∧
      μ[fun ω ↦ lpNorm 1 (remark4CounterexampleMap x (Z (t + 1) ω)).1 | pastFiltration Z t]
        ≤ᵐ[μ] fun ω ↦ ρ t ω * lpNorm 1 x.1 + 1 := fun t x ↦ by
    have hx_eq : lpNorm 1 x.1 = x.1 0 := by rw [lpNorm_one, Fin.sum_univ_one, abs_of_nonneg (x.2 0)]
    have hval_eq : ∀ ω, lpNorm 1 (remark4CounterexampleMap x (Z (t + 1) ω)).1 =
        (8 * x.1 0) * ε (t + 1) ω * ε t ω + 1 := fun ω ↦ by
      rw [lpNorm_one, Fin.sum_univ_one, remark4CounterexampleMap_apply,
        abs_of_nonneg (by have := x.2 0; positivity)]
      simp only [Z, add_sub_cancel_right, max_eq_right (hε_nn (t + 1) ω),
        max_eq_right (hε_nn t ω)]; ring
    simp_rw [hval_eq]
    have h1_int := (hε_int (t + 1)).const_mul (8 * x.1 0)
    have hprod_int : Integrable (fun ω ↦ ((8 * x.1 0) * ε (t + 1) ω) * ε t ω) μ :=
      Integrable.of_bound (h1_int.aestronglyMeasurable.mul (hε_meas t).aestronglyMeasurable)
        (8 * x.1 0) (Eventually.of_forall fun ω ↦ by
          have h1 := hε_nn (t + 1) ω; have h2 := hε_nn t ω; have hx0 := x.2 0
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc (8 * x.1 0) * ε (t + 1) ω * ε t ω ≤ (8 * x.1 0) * 1 * 1 := by
                gcongr <;> [exact hε_le1 (t + 1) ω; exact hε_le1 t ω]
            _ = 8 * x.1 0 := by ring)
    refine ⟨hprod_int.add (integrable_const 1), ?_⟩
    have hadd := condExp_add hprod_int (integrable_const (1 : ℝ)) (pastFiltration Z t)
    have hconst :=
      condExp_const (m := pastFiltration Z t) (μ := μ) (pastFiltration_le hZ_meas t) (1 : ℝ)
    have hpull : μ[fun ω ↦ ((8 * x.1 0) * ε (t + 1) ω) * ε t ω | pastFiltration Z t] =ᵐ[μ]
        (fun ω ↦ μ[fun ω' ↦ (8 * x.1 0) * ε (t + 1) ω' | pastFiltration Z t] ω * ε t ω) :=
      condExp_mul_of_stronglyMeasurable_right (hε_in_past t).stronglyMeasurable hprod_int h1_int
    have hsm_ind : StronglyMeasurable[MeasurableSpace.comap (ε (t + 1)) inferInstance]
        (fun ω ↦ (8 * x.1 0) * ε (t + 1) ω) :=
      ((measurable_const.mul measurable_id).comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hce_ind : μ[fun ω ↦ (8 * x.1 0) * ε (t + 1) ω | pastFiltration Z t] =ᵐ[μ]
        fun _ ↦ ∫ ω, (8 * x.1 0) * ε (t + 1) ω ∂μ := condExp_indep_eq (hε_meas (t + 1)).comap_le
      (pastFiltration_le hZ_meas t) hsm_ind (indepFun_coord_pastFiltration hε_meas hε_indep Z
        (fun _ ↦ rfl) t)
    have hmean1 : ∫ ω, (8 * x.1 0) * ε (t + 1) ω ∂μ = 2 * x.1 0 := by
      rw [integral_const_mul, hε_mean (t + 1)]; ring
    filter_upwards [hadd, hpull, hce_ind] with ω hω_add hω_pull hω_ind
    have hω_add' : μ[fun ω ↦ (8 * x.1 0) * ε (t + 1) ω * ε t ω + 1 | pastFiltration Z t] ω =
        μ[fun ω ↦ (8 * x.1 0) * ε (t + 1) ω * ε t ω | pastFiltration Z t] ω +
          μ[fun _ ↦ (1 : ℝ) | pastFiltration Z t] ω := hω_add
    rw [hω_add', hconst]; erw [hω_pull]; rw [hω_ind, hmean1, hx_eq]; dsimp [ρ]; linarith
  have hlower : ∀ n : ℕ, 1 ≤ n → (1 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) ≤
      ∫ ω, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ := fun n hn ↦ by
    let s : Finset ℤ := Finset.Icc (-(n - 1 : ℕ) : ℤ) 0
    let A : Set (ℤ → Bool) := (s : Set ℤ).pi fun _ ↦ ({true} : Set Bool)
    have hA_meas : MeasurableSet A :=
      MeasurableSet.pi s.countable_toSet fun _ _ ↦ measurableSet_singleton true
    have hA_prob : μ.real A = (1 / 4 : ℝ) ^ n := by
      have hν : ν {true} = ENNReal.ofReal (1 / 4 : ℝ) := by
        rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton true) rfl (by simp)]
        exact (ENNReal.ofReal_eq_coe_nnreal (by norm_num)).symm
      have hmu : μ A = (ENNReal.ofReal (1 / 4 : ℝ)) ^ n := by
        dsimp [A, μ]
        rw [Measure.infinitePi_pi (μ := fun _ : ℤ ↦ ν) (fun _ _ ↦ measurableSet_singleton true)]
        simp_rw [hν, Finset.prod_const, show s.card = n by simp only [s, Int.card_Icc]; omega]
      rw [measureReal_def, hmu, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num)]
    have hpath_val : ∀ ω ∈ A,
        (8 : ℝ) ^ (n - 1) ≤ lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 := by
      intro ω hω
      have hω_true : ∀ j : ℤ, -(n - 1 : ℕ) ≤ j → j ≤ 0 → ω j = true := fun j hj1 hj2 ↦
        Set.mem_singleton_iff.mp (hω j (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj1, hj2⟩)))
      have hm_lb : ∀ m : ℕ, 1 ≤ m → m ≤ n → (8 : ℝ) ^ (m - 1) ≤
          (negIter remark4CounterexampleMap Z (-(n : ℤ)) (-(n : ℤ) + (m : ℤ)) 0 ω).1 0 := by
        intro m hm1 hmn; induction m with
        | zero => omega
        | succ m ih =>
          have hstep := negIter_succ_of_le remark4CounterexampleMap Z
            (by omega : -(n : ℤ) ≤ -(n : ℤ) + (m : ℤ)) 0 ω
          rw [show -(n : ℤ) + ((m + 1 : ℕ) : ℤ) = (-(n : ℤ) + (m : ℤ)) + 1 by omega,
            hstep, remark4CounterexampleMap_apply]
          cases m with
          | zero =>
            simp only [Nat.zero_add, Nat.sub_self, pow_zero]
            have h0 :=
              (negIter remark4CounterexampleMap Z (-(n : ℤ)) (-(n : ℤ) + (0 : ℕ)) 0 ω).2 0
            have hm : 0 ≤ 8 * max 0 (Z (-(n : ℤ) + (0 : ℕ) + 1) ω).1 *
                max 0 (Z (-(n : ℤ) + (0 : ℕ) + 1) ω).2 *
                (negIter remark4CounterexampleMap Z (-(n : ℤ)) (-(n : ℤ) + (0 : ℕ)) 0 ω).1 0 :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (le_max_left _ _))
                (le_max_left _ _)) h0
            linarith
          | succ m' =>
            have ih' := ih (by omega) (by omega)
            have hω1 : ω (-(n : ℤ) + ((m' + 1 : ℕ) : ℤ) + 1) = true :=
              hω_true _ (by omega) (by omega)
            have hω2 : ω (-(n : ℤ) + ((m' + 1 : ℕ) : ℤ) + 1 - 1) = true :=
              hω_true _ (by omega) (by omega)
            have hZ1 : (Z (-(n : ℤ) + ((m' + 1 : ℕ) : ℤ) + 1) ω).1 = 1 :=
              ite_eq_left_iff.mpr fun h ↦ absurd hω1 h
            have hZ2 : (Z (-(n : ℤ) + ((m' + 1 : ℕ) : ℤ) + 1) ω).2 = 1 :=
              ite_eq_left_iff.mpr fun h ↦ absurd hω2 h
            rw [hZ1, hZ2, max_eq_right zero_le_one]
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at ih' ⊢
            rw [pow_succ']; linarith
      have hfinal := hm_lb n hn le_rfl
      rw [show -(n : ℤ) + (n : ℤ) = 0 by omega] at hfinal
      rwa [lpNorm_one, Fin.sum_univ_one,
        abs_of_nonneg ((negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).2 0)]
    have hneg_int : Integrable
        (fun ω ↦ lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1) μ := by
      have hstep_bd : ∀ k m : ℕ, ∃ C : ℝ, ∀ ω,
          (iterSteps remark4CounterexampleMap Z (-(k : ℤ)) m ω 0).1 0 ≤ C := by
        intro k m; induction m with
        | zero => exact ⟨0, fun _ ↦ by simp⟩
        | succ m ih =>
          obtain ⟨C, hC⟩ := ih; refine ⟨8 * C + 1, fun ω ↦ ?_⟩
          rw [iterSteps_succ, remark4CounterexampleMap_apply]
          have h1 : max 0 (Z (-(k : ℤ) + m + 1) ω).1 ≤ 1 :=
            max_le zero_le_one (by simp only [Z]; exact hε_le1 _ _)
          have h2 : max 0 (Z (-(k : ℤ) + m + 1) ω).2 ≤ 1 :=
            max_le zero_le_one (by simp only [Z]; exact hε_le1 _ _)
          have hnn := (iterSteps remark4CounterexampleMap Z (-(k : ℤ)) m ω 0).2 0
          have hm1 : 8 * max 0 (Z (-(k : ℤ) + m + 1) ω).1 *
              max 0 (Z (-(k : ℤ) + m + 1) ω).2 ≤ 8 := by
            have := le_max_left (0 : ℝ) (Z (-(k : ℤ) + m + 1) ω).1
            have := le_max_left (0 : ℝ) (Z (-(k : ℤ) + m + 1) ω).2
            nlinarith
          linarith [mul_le_mul_of_nonneg_left (hC ω) (by norm_num : (0 : ℝ) ≤ 8),
            mul_le_mul_of_nonneg_right hm1 hnn]
      obtain ⟨C, hC⟩ := hstep_bd n n
      refine Integrable.of_bound (measurable_lpNorm_val le_rfl (measurable_negIter
        measurable_remark4CounterexampleMap hZ_meas (-(n : ℤ)) 0 0)).aestronglyMeasurable C
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _), lpNorm_one, Fin.sum_univ_one,
        abs_of_nonneg ((negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).2 0),
        show negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω =
          iterSteps remark4CounterexampleMap Z (-(n : ℤ)) n ω 0 by simp [negIter_def]]
      exact hC ω
    have hcalc : (1 / 4 : ℝ) * (2 : ℝ) ^ (n - 1) = (1 / 4 : ℝ) ^ n * (8 : ℝ) ^ (n - 1) := by
      have h4p : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (n - 1) := by
        cases n with | zero => omega | succ m => simp [pow_succ']
      rw [h4p, show (8 : ℝ) = 4 * 2 by norm_num, mul_assoc, ← mul_pow]; ring_nf
    rw [hcalc]
    calc (1 / 4 : ℝ) ^ n * (8 : ℝ) ^ (n - 1)
        = ∫ _ω in A, (8 : ℝ) ^ (n - 1) ∂μ := by rw [setIntegral_const, smul_eq_mul, hA_prob]
      _ ≤ ∫ ω in A, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ :=
          setIntegral_mono_on (integrable_const _).integrableOn hneg_int.integrableOn hA_meas
            hpath_val
      _ ≤ ∫ ω, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ :=
          integral_mono_measure Measure.restrict_le_self
            (Eventually.of_forall fun _ ↦ lpNorm_nonneg le_rfl _) hneg_int
  have hnot_slln : ¬ SatisfiesSLLNMap Subtype.val remark4CounterexampleMap Z μ := by
    intro hslln
    obtain ⟨VStar, hVStar_erg, _, hint_VStar, _⟩ :=
      satisfiesSLLNMap_iff (S := NonnegOrthant 1).mp hslln
    have hV_eq0 := forwardIterRand_zero remark4CounterexampleMap Z VStar
    have hint_lp : Integrable (fun ω ↦ lpNorm 1 (VStar ω).1) μ := by
      rw [show (fun ω ↦ lpNorm 1 (VStar ω).1) = fun ω ↦ ‖(VStar ω).1 0‖ from
        funext fun ω ↦ by rw [lpNorm_one, Fin.sum_univ_one, Real.norm_eq_abs]]
      exact Integrable.mono' hint_VStar.norm
        ((((PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).norm.measurable).comp_aemeasurable
          ((NonnegOrthant.measurable_val 1).comp_aemeasurable
            (hV_eq0 ▸ hVStar_erg.aemeasurable 0))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_norm]
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (VStar ω).1 0)
    let M : ℝ := ∫ ω, lpNorm 1 (VStar ω).1 ∂μ
    have hM_bound : ∀ n : ℕ,
        ∫ ω, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ M := fun n ↦ by
      have hid_shift : IdentDistrib
          (fun ω ↦ lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1)
          (fun ω ↦ lpNorm 1 (forwardIter remark4CounterexampleMap Z 0 n ω).1) μ μ := by
        let Ψ : (ℤ → ℝ × ℝ) → ℝ := fun z ↦
          lpNorm 1 (iterSteps remark4CounterexampleMap (fun i x ↦ x i) 0 n z 0).1
        have hΨ_meas := measurable_lpNorm_val le_rfl (measurable_iterSteps
          measurable_remark4CounterexampleMap (fun i ↦ measurable_pi_apply i) 0 n 0)
        have hLHS : (fun ω ↦ lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1) =
            Ψ ∘ twoSidedProcessShift Z (-(n : ℤ)) := funext fun ω ↦ by
          dsimp [Ψ]
          rw [iterSteps_coord_twoSidedProcessShift, iterSteps_shift_int]; simp [negIter_def]
        have hRHS : (fun ω ↦ lpNorm 1 (forwardIter remark4CounterexampleMap Z 0 n ω).1) =
            Ψ ∘ (fun ω i ↦ Z i ω) := funext fun ω ↦ by
          dsimp [Ψ]; rw [forwardIter_def]
          have hsh := iterSteps_coord_twoSidedProcessShift remark4CounterexampleMap Z 0 0 n ω 0
          simp only [twoSidedProcessShift_def] at hsh
          rw [show iterSteps remark4CounterexampleMap Z 0 n ω 0 =
            iterSteps remark4CounterexampleMap (fun i x ↦ x i) 0 n (fun i ↦ Z i ω) 0 from by
              simpa using hsh.symm]
        rw [hLHS, hRHS]; exact identDistrib_twoSidedShift hZ_erg.isTwoSidedStationaryProcess
          hZ_meas hΨ_meas (-(n : ℤ))
      have hid_stat : IdentDistrib
          (fun ω ↦ lpNorm 1 (forwardIterRand remark4CounterexampleMap Z VStar n ω).1)
          (fun ω ↦ lpNorm 1 (VStar ω).1) μ μ := by
        have hid0 := (hVStar_erg.isStationaryProcess.identDistrib_coord n).comp
          ((measurable_lpNorm le_rfl).comp (NonnegOrthant.measurable_val 1))
        exact (show (fun ω ↦ lpNorm 1 (forwardIterRand remark4CounterexampleMap Z VStar 0 ω).1) =
          fun ω ↦ lpNorm 1 (VStar ω).1 from funext fun ω ↦ by rw [hV_eq0]) ▸ hid0
      have h_le_pt : ∀ ω, lpNorm 1 (forwardIter remark4CounterexampleMap Z 0 n ω).1 ≤
          lpNorm 1 (forwardIterRand remark4CounterexampleMap Z VStar n ω).1 := fun ω ↦ by
        refine lpNorm_mono_nonnegOrthant le_rfl ?_
        rw [forwardIterRand_def]
        exact monotone_forwardIter monotone_remark4CounterexampleMap Z n ω
          (NonnegOrthant.zero_le (VStar ω))
      have hint_fwd : Integrable
          (fun ω ↦ lpNorm 1 (forwardIter remark4CounterexampleMap Z 0 n ω).1) μ :=
        Integrable.mono' (hid_stat.integrable_iff.mpr hint_lp)
          (measurable_lpNorm_val le_rfl (measurable_forwardIter
            measurable_remark4CounterexampleMap hZ_meas 0 n)).aestronglyMeasurable
          (Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg le_rfl _)]; exact h_le_pt ω)
      calc ∫ ω, lpNorm 1 (negIter remark4CounterexampleMap Z (-(n : ℤ)) 0 0 ω).1 ∂μ
          = ∫ ω, lpNorm 1 (forwardIter remark4CounterexampleMap Z 0 n ω).1 ∂μ :=
            hid_shift.integral_eq
        _ ≤ ∫ ω, lpNorm 1 (forwardIterRand remark4CounterexampleMap Z VStar n ω).1 ∂μ :=
            integral_mono hint_fwd (hid_stat.integrable_iff.mpr hint_lp) h_le_pt
        _ = M := hid_stat.integral_eq
    have htend : Tendsto (fun n : ℕ ↦ (1 / 4 : ℝ) * (2 : ℝ) ^ n) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨m, hm⟩ := eventually_atTop.mp (htend.eventually_gt_atTop M)
    have hMn : M < (1 / 4 : ℝ) * (2 : ℝ) ^ ((m + 1) - 1) := by simpa using hm m le_rfl
    linarith [hlower (m + 1) (by omega), hM_bound (m + 1)]
  exact ⟨inferInstance, hZ_erg, hρ_past, hρ_erg, hρ_nn, hprod_cond, hdrift, hlower, hnot_slln⟩

/-- Repaired `Remark 4`: if `(F, Z)` satisfies coordinatewise monotonicity,
continuity, pathwise order-difference contraction with a nonnegative stationary multiplier `ρ`:
`|F(x', Z_{t+1}(ω)) - F(x, Z_{t+1}(ω))|_p ≤ ρ(t + 1, ω) |x' - x|_p` for `x ≤ x'`, uniform bound
`|F(0, Z_t(ω))|_p ≤ K`, and `limsup_{n → ∞} (E[∏_{j=1}^n ρ(j)])^{1/n} < 1` (in `ℝ≥0∞`), then
`(F, Z)` is both strongly stable and satisfies the strong law of large numbers. -/
theorem isStronglyStable_and_slln_of_random_monotone_contraction {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {F : NonnegOrthant d → α → NonnegOrthant d} (hF_meas : Measurable (Function.uncurry F))
    (hF_cont : ∀ z, Continuous fun x ↦ F x z) (hF_mono : ∀ z, Monotone fun x ↦ F x z)
    {Z : ℤ → Ω → α} (hZ : IsTwoSidedErgodicProcess Z μ) (hZ_meas : ∀ i : ℤ, Measurable (Z i))
    {ρ : ℤ → Ω → ℝ} (hρ_stat : IsTwoSidedStationaryProcess ρ μ)
    (hρ_meas : ∀ t : ℤ, Measurable (ρ t)) (hρ_nn : ∀ t ω, 0 ≤ ρ t ω)
    {p K : ℝ} (hp : 1 ≤ p) (hK : 0 ≤ K)
    (hF0_bd : ∀ t ω, lpNorm p (F 0 (Z t ω)).1 ≤ K)
    (hContract : ∀ t : ℤ, ∀ x x' : NonnegOrthant d, x ≤ x' → ∀ ω,
      lpNorm p ((F x' (Z (t + 1) ω)).1 - (F x (Z (t + 1) ω)).1) ≤
        ρ (t + 1) ω * lpNorm p (x'.1 - x.1))
    (hProd_int : ∀ n : ℕ, 1 ≤ n → Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω) μ)
    (hLimsup : limsup (fun n : ℕ ↦ ENNReal.ofReal
      ((∫ ω, ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω ∂μ) ^ ((n : ℝ)⁻¹))) atTop < 1) :
    IsStronglyStable F Z μ ∧ SatisfiesSLLNMap Subtype.val F Z μ := by
  let L : ℝ≥0∞ := limsup (fun n : ℕ ↦ ENNReal.ofReal
    ((∫ ω, ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω ∂μ) ^ ((n : ℝ)⁻¹))) atTop
  have hL_real : L.toReal < 1 := by
    simpa [ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hLimsup
  let r : ℝ := (L.toReal + 1) / 2
  have hr₀ : 0 < r := by have := ENNReal.toReal_nonneg (a := L); dsimp [r]; linarith
  have hr₁ : r < 1 := by dsimp [r]; linarith
  have hL_lt_r : L < ENNReal.ofReal r := by
    dsimp [L]; rw [← ENNReal.ofReal_toReal hLimsup.ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₀).mpr (by dsimp [r, L]; linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_lt_of_limsup_lt hL_lt_r).and
    (eventually_ge_atTop 1))
  let a : ℕ → ℝ := fun n ↦ ∫ ω, ∏ j ∈ Finset.Icc (1 : ℤ) n, ρ j ω ∂μ
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦
    integral_nonneg fun ω ↦ Finset.prod_nonneg fun j _ ↦ hρ_nn j ω
  have ha_le : ∀ n : ℕ, a (n + N) ≤ r ^ (n + N) := fun n ↦ by
    have hn1 : 1 ≤ n + N := (hN (n + N) (Nat.le_add_left N n)).2
    have hlt := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp (hN (n + N) (Nat.le_add_left N n)).1
    have hrpow := pow_le_pow_left₀ (Real.rpow_nonneg (ha_nn (n + N)) _) hlt.le (n + N)
    rwa [← Real.rpow_natCast _ (n + N), ← Real.rpow_mul (ha_nn _),
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one] at hrpow
  have ha_sum : Summable a := by
    rw [← summable_nat_add_iff N]
    exact Summable.of_nonneg_of_le (fun n ↦ ha_nn (n + N)) ha_le
      ((summable_nat_add_iff N).2 (summable_geometric_of_lt_one hr₀.le hr₁))
  have hiter_contr : ∀ (k : ℤ) (m : ℕ) (ω : Ω) {v v' : NonnegOrthant d}, v ≤ v' →
      lpNorm p ((iterSteps F Z k m ω v').1 - (iterSteps F Z k m ω v).1) ≤
        (∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω) * lpNorm p (v'.1 - v.1) := by
    intro k m ω v v' hvv'; induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc (k + 1) (k + ((m + 1 : ℕ) : ℤ)) =
          insert (k + ((m + 1 : ℕ) : ℤ)) (Finset.Icc (k + 1) (k + (m : ℤ))) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (k + 1) (k + (m : ℤ)) := by
        simp only [Finset.mem_Icc]; omega
      rw [iterSteps_succ, iterSteps_succ, show k + m + 1 = (k + (m : ℤ)) + 1 by omega]
      calc lpNorm p ((F (iterSteps F Z k m ω v') (Z (k + (m : ℤ) + 1) ω)).1 -
            (F (iterSteps F Z k m ω v) (Z (k + (m : ℤ) + 1) ω)).1)
          ≤ ρ (k + (m : ℤ) + 1) ω *
              lpNorm p ((iterSteps F Z k m ω v').1 - (iterSteps F Z k m ω v).1) :=
            hContract (k + (m : ℤ)) _ _ (monotone_iterSteps hF_mono Z k m ω hvv') ω
        _ ≤ ρ (k + (m : ℤ) + 1) ω *
              ((∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω) * lpNorm p (v'.1 - v.1)) :=
            mul_le_mul_of_nonneg_left ih (hρ_nn _ _)
        _ = (∏ j ∈ Finset.Icc (k + 1) (k + ((m + 1 : ℕ) : ℤ)), ρ j ω) * lpNorm p (v'.1 - v.1) := by
            rw [hIcc, Finset.prod_insert hnot,
              show (k + (m : ℤ)) + 1 = k + ((m + 1 : ℕ) : ℤ) by omega, mul_assoc]
  have hprod_int_all : ∀ (k : ℤ) (m : ℕ),
      Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω) μ ∧
      ∫ ω, ∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω ∂μ = a m := fun k m ↦ by
    let Φ : (ℤ → ℝ) → ℝ := fun x ↦ ∏ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), x j
    have hΦ_meas : Measurable Φ := Finset.measurable_fun_prod _ fun j _ ↦ measurable_pi_apply j
    have hLHS : (fun ω ↦ ∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω) =
        Φ ∘ twoSidedProcessShift ρ k := funext fun ω ↦ by
      dsimp [Φ, twoSidedProcessShift_apply]
      refine Finset.prod_bij (fun j _ ↦ j - k)
        (fun j hj ↦ Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hj; omega))
        (fun a _ b _ hab ↦ by omega)
        (fun b hb ↦ ⟨b + k, Finset.mem_Icc.mpr (by simp only [Finset.mem_Icc] at hb; omega),
          by omega⟩) (fun j _ ↦ congrArg (fun idx ↦ ρ idx ω) (by omega))
    have hid : IdentDistrib (fun ω ↦ ∏ j ∈ Finset.Icc (k + 1) (k + (m : ℤ)), ρ j ω)
        (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), ρ j ω) μ μ := by
      rw [hLHS]; exact identDistrib_twoSidedShift hρ_stat hρ_meas hΦ_meas k
    have hint0 : Integrable (fun ω ↦ ∏ j ∈ Finset.Icc (1 : ℤ) (m : ℤ), ρ j ω) μ := by
      cases m with
      | zero => rw [Finset.Icc_eq_empty_of_lt (by omega)]; simp
      | succ m' => exact hProd_int (m' + 1) (by omega)
    exact ⟨hid.integrable_iff.mpr hint0, hid.integral_eq⟩
  have hgap : ∀ k : ℕ,
      Integrable (fun ω ↦ lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1)) μ ∧
      ∫ ω, lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1) ∂μ ≤
        K * a k := fun k ↦ by
    have hpt : ∀ ω, lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1) ≤
        K * ∏ j ∈ Finset.Icc (-(k : ℤ) + 1) (-(k : ℤ) + (k : ℤ)), ρ j ω := fun ω ↦ by
      rw [negIter_step_left F Z (by omega : -(k : ℤ) ≤ 0) 0 ω,
        show negIter F Z (-(k : ℤ)) 0 (F 0 (Z (-(k : ℤ)) ω)) ω =
          iterSteps F Z (-(k : ℤ)) k ω (F 0 (Z (-(k : ℤ)) ω)) by simp [negIter_def],
        show negIter F Z (-(k : ℤ)) 0 0 ω = iterSteps F Z (-(k : ℤ)) k ω 0 by simp [negIter_def]]
      have hcon := hiter_contr (-(k : ℤ)) k ω (NonnegOrthant.zero_le (F 0 (Z (-(k : ℤ)) ω)))
      rw [NonnegOrthant.val_zero, sub_zero] at hcon
      calc _ ≤ (∏ j ∈ Finset.Icc (-(k : ℤ) + 1) (-(k : ℤ) + (k : ℤ)), ρ j ω) *
              lpNorm p (F 0 (Z (-(k : ℤ)) ω)).1 := hcon
        _ ≤ (∏ j ∈ Finset.Icc (-(k : ℤ) + 1) (-(k : ℤ) + (k : ℤ)), ρ j ω) * K :=
            mul_le_mul_of_nonneg_left (hF0_bd (-(k : ℤ)) ω)
              (Finset.prod_nonneg fun j _ ↦ hρ_nn j ω)
        _ = K * ∏ j ∈ Finset.Icc (-(k : ℤ) + 1) (-(k : ℤ) + (k : ℤ)), ρ j ω := mul_comm _ _
    have hint_rhs := (hprod_int_all (-(k : ℤ)) k).1.const_mul K
    have hint_lhs : Integrable (fun ω ↦ lpNorm p
        ((negIter F Z (-(k : ℤ) - 1) 0 0 ω).1 - (negIter F Z (-(k : ℤ)) 0 0 ω).1)) μ :=
      Integrable.mono' hint_rhs (measurable_lpNorm_sub hp
        (measurable_negIter hF_meas hZ_meas (-(k : ℤ) - 1) 0 0)
        (measurable_negIter hF_meas hZ_meas (-(k : ℤ)) 0 0)).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lpNorm_nonneg hp _)]; exact hpt ω)
    exact ⟨hint_lhs, (integral_mono hint_lhs hint_rhs hpt).trans_eq <| by
      rw [integral_const_mul, (hprod_int_all (-(k : ℤ)) k).2]⟩
  have htel := telescoping_negIter_bound hF_meas hZ_meas hp hgap
  let M : ℝ := K * ∑' n : ℕ, a n
  have hn_bound : ∀ n : ℕ, ∫ ω, lpNorm p (negIter F Z (-(n : ℤ)) 0 0 ω).1 ∂μ ≤ M := fun n ↦
    (htel n).2.trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (ha_sum.sum_le_tsum (Finset.range n) fun k _ ↦ ha_nn k) hK
  have hae_prod : ∀ᵐ ω ∂μ,
      Tendsto (fun n : ℕ ↦ ∏ j ∈ Finset.Icc (1 : ℤ) (n : ℤ), ρ j ω) atTop (𝓝 0) := by
    have hae_sum := ae_summable_of_integral_le_summable
      (fun n ↦ Finset.measurable_fun_prod _ fun j _ ↦ hρ_meas j)
      (fun n ω ↦ Finset.prod_nonneg fun j _ ↦ hρ_nn j ω)
      (fun n ↦ by simpa using (hprod_int_all 0 n).1) ha_nn ha_sum
      (fun n ↦ by simpa using le_of_eq (hprod_int_all 0 n).2)
    filter_upwards [hae_sum] with ω hsumm using hsumm.tendsto_atTop_zero
  refine monotone_sandwich_stability_of_bounds hF_meas hF_cont hF_mono hZ hZ_meas hp
    (mul_nonneg hK (tsum_nonneg ha_nn)) (fun n ↦ (htel n).1) hn_bound
    fun VStar _ _ ↦ ⟨?_, fun m ↦ ?_⟩
  · filter_upwards [hae_prod] with ω hω_prod
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hω_prod.mul_const (lpNorm p (VStar ω).1)).const_mul (Real.sqrt (d : ℝ)))
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rw [NonnegOrthant.dist_eq, dist_eq_norm]
    refine (norm_le_sqrt_dim_mul_lpNorm hp _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [forwardIterRand_def, forwardIterRand_def, forwardIter_def, forwardIter_def, ← lpNorm_neg hp,
      neg_sub]
    simpa [NonnegOrthant.val_zero, sub_zero] using
      hiter_contr 0 n ω (NonnegOrthant.zero_le (VStar ω))
  · filter_upwards [hae_prod] with ω hω_prod
    let cm : NonnegOrthant d := constOrthant d m (Nat.cast_nonneg m)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (hω_prod.mul_const (lpNorm p cm.1)).const_mul (Real.sqrt (d : ℝ)))
      (fun _ ↦ dist_nonneg) fun n ↦ ?_
    rw [NonnegOrthant.dist_eq, dist_eq_norm]
    refine (norm_le_sqrt_dim_mul_lpNorm hp _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    rw [forwardIterRand_def, forwardIterRand_def, forwardIter_def, forwardIter_def]
    have hle : VStar ω ≤ VStar ω + cm := by
      rw [NonnegOrthant.le_iff]; intro j
      simp only [NonnegOrthant.val_add, PiLp.add_apply, cm, constOrthant_apply]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    simpa [NonnegOrthant.val_add, add_sub_cancel_left] using hiter_contr 0 n ω hle

end Remark4RandomMultipliers

end Papers.arxiv_2304_04657
