module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Behmandpoor, Mark Eisen, Panagiotis
   Patrinos, Marc Moonen, "A Deep Learning Based Resource Allocator for Communication Networks
   with Dynamic User Utility Demands", arXiv:2311.04600 (v3), https://arxiv.org/abs/2311.04600,
   DOI: https://doi.org/10.1109/TWC.2025.3592774. Original paper copyright (c) 2025 IEEE / the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_04600.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Wasserstein-1 Lipschitzness and Sufficient Conditions for Time-Sharing (arXiv:2311.04600)

This module establishes the measure-theoretic properties of the product Bernoulli user selection
vector (USV) distribution `usvMeasure` (`D^ξ(κ)`), its 1-Wasserstein Lipschitz continuity in `κ`,
Lipschitz continuity of the activation probability map `kappaMap` on the nonnegative orthant, and
Lemma `lem:sufficientAss` showing Lipschitz continuity of the expected time-sharing operator
`timeSharingOp` with Lipschitz constant adjustable via `c > 0`.
-/

namespace Papers.arxiv_2311_04600

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace BigOperators ENNReal NNReal unitInterval

public section

/-! ### Product Bernoulli USV Measure Properties -/

/-- The USV product Bernoulli distribution `D^ξ(κ)` (`usvMeasure κ`) is a probability measure
whenever all activation probabilities satisfy `κ i ∈ [0, 1]`. -/
theorem usvMeasure_isProbabilityMeasure {N : ℕ} {κ : Fin N → ℝ}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    MeasureTheory.IsProbabilityMeasure (usvMeasure κ) := by
  refine ⟨?_⟩
  rw [usvMeasure_def, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
    Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ξ _ => bernoulliWeight_nonneg hκ ξ),
    sum_bernoulliWeight, ENNReal.ofReal_one]

/-- Every function out of `EuclideanSpace ℝ (Fin N)` is integrable against `usvMeasure κ`
since `usvMeasure κ` is a finite sum of weighted Dirac masses. -/
theorem integrable_usvMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    {κ : Fin N → ℝ} (f : EuclideanSpace ℝ (Fin N) → E) :
    MeasureTheory.Integrable f (usvMeasure κ) := by
  rw [usvMeasure_def]
  refine MeasureTheory.integrable_sum_dirac (fun _ => ENNReal.ofReal_ne_top) ?_
  exact (hasSum_fintype _).summable

/-- Expectation with respect to `usvMeasure κ` equals the finite `bernoulliWeight`-weighted sum
over all binary USVs `ξ : Fin N → Bool`. -/
theorem integral_usvMeasure {N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {κ : Fin N → ℝ} (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1)
    (f : EuclideanSpace ℝ (Fin N) → E) :
    ∫ x, f x ∂(usvMeasure κ) = ∑ ξ : Fin N → Bool, bernoulliWeight κ ξ • f (usvVec ξ) := by
  rw [usvMeasure_def,
    MeasureTheory.integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top)
      (hasSum_fintype _).summable,
    tsum_fintype]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [ENNReal.toReal_ofReal (bernoulliWeight_nonneg hκ ξ)]

/-- Each coordinate `x i` has expectation `κ i` under the USV distribution `usvMeasure κ`
(`eq:kappa`). -/
theorem integral_usvMeasure_coord {N : ℕ} {κ : Fin N → ℝ}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) :
    ∫ x, x i ∂(usvMeasure κ) = κ i := by
  rw [integral_usvMeasure hκ (fun x => x i)]
  simp only [smul_eq_mul, usvVec_apply, bernoulliWeight_def]
  let g : Fin N → Bool → ℝ := fun j b =>
    if j = i then (if b then κ i else 0) else (if b then κ j else 1 - κ j)
  have hprod : ∀ ξ : Fin N → Bool,
      (∏ j : Fin N, if ξ j then κ j else 1 - κ j) * (if ξ i then (1 : ℝ) else 0) =
        ∏ j : Fin N, g j (ξ j) := by
    intro ξ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrhs : ∏ j : Fin N, g j (ξ j) =
        g i (ξ i) * ∏ j ∈ Finset.univ.erase i, g j (ξ j) :=
      (Finset.mul_prod_erase Finset.univ (fun j => g j (ξ j)) (Finset.mem_univ i)).symm
    rw [hrhs]
    have herase : ∏ j ∈ Finset.univ.erase i, g j (ξ j) =
        ∏ j ∈ Finset.univ.erase i, (if ξ j then κ j else 1 - κ j) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      simp [g, hne]
    rw [herase]
    cases ξ i <;> simp [g]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ j : Fin N, ∑ b : Bool, g j b = if j = i then κ i else 1 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [g]
    · simp [g, hj]
  simp_rw [hsum, Finset.prod_ite_eq', Finset.mem_univ]
  simp

/-- The USV product Bernoulli measure `usvMeasure κ` has finite first moment because it is
supported on the finite image of `usvVec`. -/
theorem usvMeasure_hasFiniteMoment_one {N : ℕ} {κ : Fin N → ℝ}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.HasFiniteMoment 1 (usvMeasure κ) := by
  have : MeasureTheory.IsProbabilityMeasure (usvMeasure κ) := usvMeasure_isProbabilityMeasure hκ
  refine TauCeti.hasFiniteMoment_of_ae_mem_finset (s := Finset.univ.image (@usvVec N)) 0 ?_
  have hs : MeasurableSet
      {a : EuclideanSpace ℝ (Fin N) | a ∉ Finset.image (@usvVec N) Finset.univ} :=
    (Finset.finite_toSet _).measurableSet.compl
  rw [ae_iff, usvMeasure_def, Measure.sum_apply _ hs, tsum_eq_zero_iff]
  intro ξ
  rw [smul_apply, Measure.dirac_apply' _ hs, Set.indicator_of_notMem (by simp),
    smul_eq_mul, mul_zero]

/-- `usvMeasure κ` coincides with the pushforward along `usvVec` of the product of Mathlib's
coordinate Bernoulli measures `ProbabilityTheory.bernoulliMeasure true false (κ i)`. -/
theorem usvMeasure_eq_map_pi_bernoulli {N : ℕ} (κ : Fin N → unitInterval) :
    usvMeasure (fun i => (κ i : ℝ)) =
      (MeasureTheory.Measure.pi fun i =>
        ProbabilityTheory.bernoulliMeasure true false (κ i)).map usvVec := by
  have husv : Measurable (@usvVec N) := measurable_of_finite _
  set μpi : Measure (Fin N → Bool) :=
    Measure.pi fun i => ProbabilityTheory.bernoulliMeasure true false (κ i)
  have hκ : ∀ i, (κ i : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun i => (κ i).2
  have htf : (true : Bool) ≠ false := by decide
  have hft : (false : Bool) ≠ true := by decide
  have hsing : ∀ ξ : Fin N → Bool,
      μpi {ξ} = ENNReal.ofReal (bernoulliWeight (fun i => (κ i : ℝ)) ξ) := by
    intro ξ
    rw [Measure.pi_singleton, bernoulliWeight_def,
      ENNReal.ofReal_prod_of_nonneg (fun i _ => ?_)]
    · refine Finset.prod_congr rfl fun i _ => ?_
      cases hξ : ξ i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem _
          (MeasurableSet.singleton false) htf rfl]
        rw [← unitInterval.coe_symm_eq (κ i), ← unitInterval.coe_toNNReal (σ (κ i)),
          ENNReal.ofReal_coe_nnreal]
      · simp only [↓reduceIte]
        rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem _
          (MeasurableSet.singleton true) rfl hft]
        rw [← unitInterval.coe_toNNReal (κ i), ENNReal.ofReal_coe_nnreal]
    · cases ξ i
      · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hκ i).2]
      · simp only [↓reduceIte]; exact (hκ i).1
  ext s hs
  rw [usvMeasure_def, Measure.sum_apply _ hs, Measure.map_apply husv hs]
  have hpi : μpi = Measure.sum fun ξ : Fin N → Bool => μpi {ξ} • Measure.dirac ξ :=
    (Measure.sum_smul_dirac μpi).symm
  conv_rhs => rw [hpi, Measure.sum_apply _ (husv hs)]
  refine tsum_congr fun ξ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hsing ξ,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (husv hs)]
  rfl

/-- For `c > 0`, `λ ∈ ℝ₊^N`, and any extension `extUtil : ℝ^N → ℝ^N` of `expUtil`, the
time-sharing operator `timeSharingOp` equals `uMin - ∫ x, extUtil x ∂(usvMeasure (kappaMap c λ))`.
-/
theorem timeSharingOp_eq_sub_integral {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (extUtil : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (hext : ∀ ξ, extUtil (usvVec ξ) = expUtil ξ)
    {lam : EuclideanSpace ℝ (Fin N)} (hlam : lam ∈ nonnegOrthant N) :
    timeSharingOp c uMin expUtil lam =
      uMin - ∫ x, extUtil x ∂(usvMeasure (kappaMap c lam)) := by
  rw [timeSharingOp_def, integral_usvMeasure (kappaMap_mem_Icc hc hlam)]
  simp_rw [hext]

/-! ### Wasserstein-1 Lipschitzness of `usvMeasure` (`eq:distance:xi`) -/

private theorem norm_ones_euclidean (N : ℕ) :
    ‖(WithLp.toLp 2 (fun _ : Fin N => (1 : ℝ)) : EuclideanSpace ℝ (Fin N))‖ = Real.sqrt N := by
  rw [EuclideanSpace.norm_eq]
  simp

private noncomputable def restWeight {N : ℕ} (α : Fin N → ℝ) (m : Fin N)
    (ξ : Fin N → Bool) : ℝ :=
  ∏ j ∈ Finset.univ.erase m, if ξ j then α j else 1 - α j

private theorem restWeight_nonneg {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1)
    (m : Fin N) (ξ : Fin N → Bool) :
    0 ≤ restWeight α m ξ := by
  refine Finset.prod_nonneg fun j _ => ?_
  cases ξ j
  · simp only [Bool.false_eq_true, ↓reduceIte]; linarith [(hα j).2]
  · simp only [↓reduceIte]; exact (hα j).1

private theorem sum_restWeight {N : ℕ} (α : Fin N → ℝ) (m : Fin N) :
    ∑ ξ : Fin N → Bool, restWeight α m ξ = 2 := by
  let g : Fin N → Bool → ℝ := fun j b =>
    if j = m then (1 : ℝ) else if b then α j else 1 - α j
  have hprod : ∀ ξ : Fin N → Bool, restWeight α m ξ = ∏ j : Fin N, g j (ξ j) := by
    intro ξ
    rw [restWeight, ← Finset.mul_prod_erase Finset.univ (fun j => g j (ξ j)) (Finset.mem_univ m)]
    have hm : g m (ξ m) = 1 := by simp [g]
    rw [hm, one_mul]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [g, Finset.ne_of_mem_erase hj]
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  have hsum : ∀ j : Fin N, ∑ b : Bool, g j b = if j = m then (2 : ℝ) else 1 := by
    intro j
    by_cases hj : j = m
    · subst hj; simp [g]
    · simp [g, hj]
  simp_rw [hsum, Finset.prod_ite_eq', Finset.mem_univ]
  simp

private theorem norm_usvVec_update_true_sub_false {N : ℕ} (ξ : Fin N → Bool) (m : Fin N) :
    ‖usvVec (Function.update ξ m true) - usvVec (Function.update ξ m false)‖ = 1 := by
  have hsq : ‖usvVec (Function.update ξ m true) - usvVec (Function.update ξ m false)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hcoord : ∀ j : Fin N,
        ((usvVec (Function.update ξ m true) - usvVec (Function.update ξ m false)) j) ^ 2 =
          if j = m then (1 : ℝ) else 0 := by
      intro j
      simp only [PiLp.sub_apply, usvVec_apply]
      by_cases hj : j = m
      · subst hj; simp
      · simp [hj]
    simp_rw [hcoord, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  nlinarith [norm_nonneg (usvVec (Function.update ξ m true) - usvVec (Function.update ξ m false))]

private theorem abs_sum_bernoulliWeight_update_sub {N : ℕ} {α : Fin N → ℝ}
    (hα : ∀ i, α i ∈ Set.Icc (0 : ℝ) 1) (m : Fin N) (r : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : LipschitzWith 1 f) :
    |(∑ ξ : Fin N → Bool, bernoulliWeight α ξ * f (usvVec ξ)) -
      (∑ ξ : Fin N → Bool, bernoulliWeight (Function.update α m r) ξ * f (usvVec ξ))| ≤
      |α m - r| := by
  let F : (Fin N → Bool) → ℝ := fun ξ =>
    restWeight α m ξ * (if ξ m then f (usvVec ξ) else -f (usvVec ξ))
  have hdiff :
      (∑ ξ : Fin N → Bool, bernoulliWeight α ξ * f (usvVec ξ)) -
        (∑ ξ : Fin N → Bool, bernoulliWeight (Function.update α m r) ξ * f (usvVec ξ)) =
        (α m - r) * ∑ ξ : Fin N → Bool, F ξ := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    have hw1 : bernoulliWeight α ξ = (if ξ m then α m else 1 - α m) * restWeight α m ξ := by
      rw [bernoulliWeight_def, restWeight,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
    have hw2 : bernoulliWeight (Function.update α m r) ξ =
        (if ξ m then r else 1 - r) * restWeight α m ξ := by
      rw [bernoulliWeight_def, restWeight,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hw1, hw2]
    dsimp only [F]
    cases ξ m <;> simp <;> ring
  let flip : (Fin N → Bool) → (Fin N → Bool) := fun ξ => Function.update ξ m (!ξ m)
  have hflip_invol : Function.Involutive flip := by
    intro ξ
    ext j
    by_cases hj : j = m
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hsum_flip : ∑ ξ : Fin N → Bool, F (flip ξ) = ∑ ξ : Fin N → Bool, F ξ :=
    hflip_invol.bijective.sum_comp F
  let G : (Fin N → Bool) → ℝ := fun ξ =>
    restWeight α m ξ *
      (f (usvVec (Function.update ξ m true)) - f (usvVec (Function.update ξ m false)))
  have hpair : ∀ ξ : Fin N → Bool, F ξ + F (flip ξ) = G ξ := by
    intro ξ
    have hrw : restWeight α m (flip ξ) = restWeight α m ξ := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [flip, Finset.ne_of_mem_erase hj]
    have hflip_T : Function.update ξ m true = if ξ m then ξ else flip ξ := by
      ext j
      by_cases hj : j = m
      · subst hj; cases h : ξ j <;> simp [flip, h]
      · cases h : ξ m <;> simp [flip, hj]
    have hflip_F : Function.update ξ m false = if ξ m then flip ξ else ξ := by
      ext j
      by_cases hj : j = m
      · subst hj; cases h : ξ j <;> simp [flip, h]
      · cases h : ξ m <;> simp [flip, hj]
    simp only [F, G, hrw, hflip_T, hflip_F]
    cases h : ξ m
    · have hfm : flip ξ m = true := by simp [flip, h]
      simp [hfm]; ring
    · have hfm : flip ξ m = false := by simp [flip, h]
      simp [hfm]; ring
  have h2F : ∑ ξ : Fin N → Bool, F ξ = (1 / 2 : ℝ) * ∑ ξ : Fin N → Bool, G ξ := by
    have hsum2 : 2 * ∑ ξ : Fin N → Bool, F ξ = ∑ ξ : Fin N → Bool, G ξ := by
      calc 2 * ∑ ξ : Fin N → Bool, F ξ
          = (∑ ξ : Fin N → Bool, F ξ) + ∑ ξ : Fin N → Bool, F (flip ξ) := by
            rw [hsum_flip, two_mul]
        _ = ∑ ξ : Fin N → Bool, (F ξ + F (flip ξ)) := (Finset.sum_add_distrib).symm
        _ = ∑ ξ : Fin N → Bool, G ξ := Finset.sum_congr rfl fun ξ _ => hpair ξ
    linarith
  have hG_bound : ∀ ξ : Fin N → Bool, |G ξ| ≤ restWeight α m ξ := by
    intro ξ
    have hrw_nn : 0 ≤ restWeight α m ξ := restWeight_nonneg hα m ξ
    rw [show |G ξ| = restWeight α m ξ *
        |f (usvVec (Function.update ξ m true)) - f (usvVec (Function.update ξ m false))| by
      simp [G, abs_mul, abs_of_nonneg hrw_nn]]
    have hlip :
        |f (usvVec (Function.update ξ m true)) - f (usvVec (Function.update ξ m false))| ≤ 1 := by
      rw [← Real.dist_eq]
      calc dist (f (usvVec (Function.update ξ m true))) (f (usvVec (Function.update ξ m false)))
          ≤ (1 : ℝ≥0) * dist (usvVec (Function.update ξ m true))
              (usvVec (Function.update ξ m false)) := hf.dist_le_mul _ _
        _ = ‖usvVec (Function.update ξ m true) - usvVec (Function.update ξ m false)‖ := by
            rw [NNReal.coe_one, one_mul, dist_eq_norm]
        _ = 1 := norm_usvVec_update_true_sub_false ξ m
    exact mul_le_of_le_one_right hrw_nn hlip
  rw [hdiff, h2F, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc |α m - r| * ((1 / 2 : ℝ) * |∑ ξ : Fin N → Bool, G ξ|)
      ≤ |α m - r| * ((1 / 2 : ℝ) * ∑ ξ : Fin N → Bool, |G ξ|) := by
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ |α m - r| * ((1 / 2 : ℝ) * ∑ ξ : Fin N → Bool, restWeight α m ξ) := by
        gcongr with ξ
        exact hG_bound ξ
    _ = |α m - r| := by
        rw [sum_restWeight α m]
        ring

private theorem sum_abs_sub_le_sqrt_mul_norm {N : ℕ} (x y : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, |x i - y i| ≤ Real.sqrt N * ‖x - y‖ := by
  let ones : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ => (1 : ℝ))
  let absDiff : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => |x i - y i|)
  have hinner : ⟪ones, absDiff⟫_ℝ = ∑ i : Fin N, |x i - y i| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [ones, absDiff, dotProduct]
  have hnorm_abs : ‖absDiff‖ = ‖x - y‖ := by
    have hsq : ‖absDiff‖ ^ 2 = ‖x - y‖ ^ 2 := by
      simp [EuclideanSpace.real_norm_sq_eq, absDiff, sq_abs]
    nlinarith [norm_nonneg absDiff, norm_nonneg (x - y)]
  calc ∑ i : Fin N, |x i - y i|
      = ⟪ones, absDiff⟫_ℝ := hinner.symm
    _ ≤ ‖ones‖ * ‖absDiff‖ := real_inner_le_norm ones absDiff
    _ = Real.sqrt N * ‖x - y‖ := by rw [norm_ones_euclidean, hnorm_abs]

/-- The USV distribution `D^ξ(κ)` (`usvMeasure κ`) is `√N`-Lipschitz in `κ ∈ [0, 1]^N` with
respect to the 1-Wasserstein distance (`eq:distance:xi`). -/
theorem wassersteinEDist_usvMeasure_le {N : ℕ} {κ κ' : EuclideanSpace ℝ (Fin N)}
    (hκ : ∀ i, κ i ∈ Set.Icc (0 : ℝ) 1) (hκ' : ∀ i, κ' i ∈ Set.Icc (0 : ℝ) 1) :
    TauCeti.wassersteinEDist 1 (usvMeasure κ) (usvMeasure κ') ≤
      ENNReal.ofReal (Real.sqrt N * ‖κ - κ'‖) := by
  have : MeasureTheory.IsProbabilityMeasure (usvMeasure κ) := usvMeasure_isProbabilityMeasure hκ
  have : MeasureTheory.IsProbabilityMeasure (usvMeasure κ') := usvMeasure_isProbabilityMeasure hκ'
  rw [TauCeti.wassersteinEDist_one_eq_iSup
    (usvMeasure_hasFiniteMoment_one hκ) (usvMeasure_hasFiniteMoment_one hκ')]
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  rw [integral_usvMeasure hκ, integral_usvMeasure hκ']
  simp only [smul_eq_mul]
  let κMix : ℕ → Fin N → ℝ := fun k i => if (i : ℕ) < k then κ' i else κ i
  let E : ℕ → ℝ := fun k => ∑ ξ : Fin N → Bool, bernoulliWeight (κMix k) ξ * f (usvVec ξ)
  have hE0 : E 0 = ∑ ξ : Fin N → Bool, bernoulliWeight κ ξ * f (usvVec ξ) := by
    simp [E, κMix]
  have hEN : E N = ∑ ξ : Fin N → Bool, bernoulliWeight κ' ξ * f (usvVec ξ) := by
    have hmixN : κMix N = fun i => κ' i := by
      ext i; simp [κMix, i.isLt]
    simp [E, hmixN]
  have htel : E 0 - E N = ∑ k ∈ Finset.range N, (E k - E (k + 1)) :=
    (Finset.sum_range_sub' E N).symm
  have hstep : ∀ k (hk : k < N), |E k - E (k + 1)| ≤ |κ ⟨k, hk⟩ - κ' ⟨k, hk⟩| := by
    intro k hk
    let m : Fin N := ⟨k, hk⟩
    have hκMix_Icc : ∀ i, κMix k i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
      by_cases hi : (i : ℕ) < k
      · simp [κMix, hi, hκ' i]
      · simp [κMix, hi, hκ i]
    have hupd : κMix (k + 1) = Function.update (κMix k) m (κ' m) := by
      ext i
      by_cases him : i = m
      · subst him; simp [κMix, m]
      · have hne : (i : ℕ) ≠ k := fun h => him (Fin.ext h)
        have hlt : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
        simp [κMix, him, hlt]
    have hmval : κMix k m = κ m := by simp [κMix, m]
    simpa only [E, hupd, hmval] using abs_sum_bernoulliWeight_update_sub hκMix_Icc m (κ' m) hf
  calc (∑ ξ : Fin N → Bool, bernoulliWeight κ ξ * f (usvVec ξ)) -
        (∑ ξ : Fin N → Bool, bernoulliWeight κ' ξ * f (usvVec ξ))
      = E 0 - E N := by rw [hE0, hEN]
    _ = ∑ k ∈ Finset.range N, (E k - E (k + 1)) := htel
    _ ≤ ∑ k ∈ Finset.range N, |E k - E (k + 1)| :=
        Finset.sum_le_sum fun k _ => le_abs_self _
    _ = ∑ m : Fin N, |E m.1 - E (m.1 + 1)| := by
        rw [← Fin.sum_univ_eq_sum_range (fun k => |E k - E (k + 1)|)]
    _ ≤ ∑ m : Fin N, |κ m - κ' m| :=
        Finset.sum_le_sum fun m _ => hstep m.1 m.2
    _ ≤ Real.sqrt N * ‖κ - κ'‖ := sum_abs_sub_le_sqrt_mul_norm κ κ'

/-! ### Lipschitzness of `kappaMap` and Lemma `sufficientAss` -/

private theorem sup_sub_sup_le_norm {N : ℕ} [NeZero N] {c : ℝ}
    (lam lam' : EuclideanSpace ℝ (Fin N)) :
    |Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam' l) -
      Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l)| ≤ ‖lam - lam'‖ := by
  have haux : ∀ u v : EuclideanSpace ℝ (Fin N),
      Finset.univ.sup' Finset.univ_nonempty (fun l => c + u l) -
        Finset.univ.sup' Finset.univ_nonempty (fun l => c + v l) ≤ ‖u - v‖ := by
    intro u v
    rw [sub_le_iff_le_add]
    refine Finset.sup'_le Finset.univ_nonempty _ fun l hl => ?_
    have hvl : c + v l ≤ Finset.univ.sup' Finset.univ_nonempty (fun j => c + v j) :=
      Finset.le_sup' (fun j => c + v j) hl
    have hsq : (u l - v l) ^ 2 ≤ ‖u - v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      exact Finset.single_le_sum (fun j _ => sq_nonneg ((u - v) j)) (Finset.mem_univ l)
    have habs : |u l - v l| ≤ ‖u - v‖ := by
      have h1 := sq_le_sq.mp hsq
      rwa [abs_of_nonneg (norm_nonneg (u - v))] at h1
    have hcoord : u l - v l ≤ ‖u - v‖ := (le_abs_self _).trans habs
    dsimp only at hvl ⊢
    linarith
  rw [abs_sub_le_iff]
  exact ⟨(haux lam' lam).trans_eq (norm_sub_rev lam' lam), haux lam lam'⟩

/-- The activation probability map `kappaMap c` is `((1 + √N) / c)`-Lipschitz on `ℝ₊^N`. -/
theorem kappaMap_lipschitzOn {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam lam' : EuclideanSpace ℝ (Fin N)}
    (hlam : lam ∈ nonnegOrthant N) (hlam' : lam' ∈ nonnegOrthant N) :
    ‖kappaMap c lam - kappaMap c lam'‖ ≤ ((1 + Real.sqrt N) / c) * ‖lam - lam'‖ := by
  rw [mem_nonnegOrthant_iff] at hlam hlam'
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam l)
  let M' : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun l => c + lam' l)
  have hM_ge : c ≤ M := by
    have h0 : Fin N := ⟨0, NeZero.pos N⟩
    have hle : c + lam h0 ≤ M := Finset.le_sup' (fun l => c + lam l) (Finset.mem_univ h0)
    linarith [hlam h0]
  have hM'_ge : c ≤ M' := by
    have h0 : Fin N := ⟨0, NeZero.pos N⟩
    have hle : c + lam' h0 ≤ M' := Finset.le_sup' (fun l => c + lam' l) (Finset.mem_univ h0)
    linarith [hlam' h0]
  have hM_pos : 0 < M := lt_of_lt_of_le hc hM_ge
  have hM'_pos : 0 < M' := lt_of_lt_of_le hc hM'_ge
  have hcoord : ∀ i : Fin N,
      |(kappaMap c lam - kappaMap c lam') i| ≤
        (1 / c) * |(lam - lam') i| + (1 / c) * |M' - M| := by
    intro i
    rw [PiLp.sub_apply, kappaMap_apply, kappaMap_apply]
    have hid : (c + lam i) / M - (c + lam' i) / M' =
        (lam i - lam' i) / M + ((c + lam' i) / M') * ((M' - M) / M) := by
      field_simp [ne_of_gt hM_pos, ne_of_gt hM'_pos]
      ring
    rw [hid]
    have hκ'_mem := kappaMap_mem_Icc hc (mem_nonnegOrthant_iff.mpr hlam') i
    rw [kappaMap_apply] at hκ'_mem
    have h1 : |lam i - lam' i| / M ≤ (1 / c) * |(lam - lam') i| := by
      rw [one_div_mul_eq_div, PiLp.sub_apply]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hc hM_ge
    have h2 : |(c + lam' i) / M'| * (|M' - M| / M) ≤ (1 / c) * |M' - M| := by
      rw [abs_of_nonneg hκ'_mem.1]
      calc ((c + lam' i) / M') * (|M' - M| / M)
          ≤ 1 * (|M' - M| / M) := mul_le_mul_of_nonneg_right hκ'_mem.2 (by positivity)
        _ = |M' - M| / M := one_mul _
        _ ≤ |M' - M| / c := div_le_div_of_nonneg_left (abs_nonneg _) hc hM_ge
        _ = (1 / c) * |M' - M| := (one_div_mul_eq_div c |M' - M|).symm
    calc |(lam i - lam' i) / M + ((c + lam' i) / M') * ((M' - M) / M)|
        ≤ |(lam i - lam' i) / M| + |((c + lam' i) / M') * ((M' - M) / M)| := abs_add_le _ _
      _ = |lam i - lam' i| / M + |(c + lam' i) / M'| * (|M' - M| / M) := by
          simp only [abs_div, abs_mul, abs_of_pos hM_pos, abs_of_pos hM'_pos]
      _ ≤ (1 / c) * |(lam - lam') i| + (1 / c) * |M' - M| := add_le_add h1 h2
  let v₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i => (1 / c) * |(lam - lam') i|)
  let v₂ : EuclideanSpace ℝ (Fin N) :=
    ((1 / c) * |M' - M|) • WithLp.toLp 2 (fun _ : Fin N => (1 : ℝ))
  have hnorm_le : ‖kappaMap c lam - kappaMap c lam'‖ ≤ ‖v₁ + v₂‖ := by
    have hsq : ‖kappaMap c lam - kappaMap c lam'‖ ^ 2 ≤ ‖v₁ + v₂‖ ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |(kappaMap c lam - kappaMap c lam') i| ≤ (v₁ + v₂) i := by
        simpa [v₁, v₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_one] using hcoord i
      exact sq_le_sq.mpr (by rw [abs_of_nonneg ((abs_nonneg _).trans hi)]; exact hi)
    nlinarith [norm_nonneg (kappaMap c lam - kappaMap c lam'), norm_nonneg (v₁ + v₂)]
  have hv₁ : ‖v₁‖ = (1 / c) * ‖lam - lam'‖ := by
    have hsq : ‖v₁‖ ^ 2 = ((1 / c) * ‖lam - lam'‖) ^ 2 := by
      simp only [EuclideanSpace.real_norm_sq_eq, v₁, mul_pow, sq_abs, ← Finset.mul_sum]
    nlinarith [norm_nonneg v₁, mul_nonneg (one_div_nonneg.mpr hc.le) (norm_nonneg (lam - lam'))]
  have hv₂ : ‖v₂‖ ≤ (Real.sqrt N / c) * ‖lam - lam'‖ := by
    have hMdiff : |M' - M| ≤ ‖lam - lam'‖ := sup_sub_sup_le_norm lam lam'
    calc ‖v₂‖ = |((1 / c) * |M' - M|)| *
          ‖(WithLp.toLp 2 (fun _ : Fin N => (1 : ℝ)) : EuclideanSpace ℝ (Fin N))‖ := norm_smul _ _
      _ = ((1 / c) * |M' - M|) * Real.sqrt N := by
          rw [abs_of_nonneg (by positivity), norm_ones_euclidean]
      _ ≤ ((1 / c) * ‖lam - lam'‖) * Real.sqrt N := by gcongr
      _ = (Real.sqrt N / c) * ‖lam - lam'‖ := by ring
  calc ‖kappaMap c lam - kappaMap c lam'‖
      ≤ ‖v₁ + v₂‖ := hnorm_le
    _ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
    _ ≤ (1 / c) * ‖lam - lam'‖ + (Real.sqrt N / c) * ‖lam - lam'‖ := by rw [hv₁]; gcongr
    _ = ((1 + Real.sqrt N) / c) * ‖lam - lam'‖ := by ring

/-- The composite distribution map `λ ↦ usvMeasure (kappaMap c λ)` is Lipschitz on `ℝ₊^N` with
respect to the 1-Wasserstein distance, with constant `ω = ((1 + √N) / c) * √N`. -/
theorem wassersteinEDist_usvMeasure_kappaMap_le {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    {lam lam' : EuclideanSpace ℝ (Fin N)}
    (hlam : lam ∈ nonnegOrthant N) (hlam' : lam' ∈ nonnegOrthant N) :
    TauCeti.wassersteinEDist 1
        (usvMeasure (kappaMap c lam)) (usvMeasure (kappaMap c lam')) ≤
      ENNReal.ofReal ((((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖) := by
  refine (wassersteinEDist_usvMeasure_le
    (kappaMap_mem_Icc hc hlam) (kappaMap_mem_Icc hc hlam')).trans
      (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt N * ‖kappaMap c lam - kappaMap c lam'‖
      ≤ Real.sqrt N * (((1 + Real.sqrt N) / c) * ‖lam - lam'‖) :=
        mul_le_mul_of_nonneg_left (kappaMap_lipschitzOn hc hlam hlam') (Real.sqrt_nonneg N)
    _ = (((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖ := by ring

/-- Lemma `lem:sufficientAss`: under `β`-Lipschitzness of the expected utility in the USV vector
(Assumption `ass:utility`), the time-sharing operator `timeSharingOp c` is Lipschitz on `ℝ₊^N`
with constant `L_F = β * (((1 + √N) / c) * √N)`. -/
theorem timeSharingOp_lipschitzOn {N : ℕ} [NeZero N] {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (hUtil : ∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ β * ‖usvVec ξ - usvVec ξ'‖)
    {lam lam' : EuclideanSpace ℝ (Fin N)}
    (hlam : lam ∈ nonnegOrthant N) (hlam' : lam' ∈ nonnegOrthant N) :
    ‖timeSharingOp c uMin expUtil lam - timeSharingOp c uMin expUtil lam'‖ ≤
      (β * (((1 + Real.sqrt N) / c) * Real.sqrt N)) * ‖lam - lam'‖ := by
  let d : EuclideanSpace ℝ (Fin N) :=
    timeSharingOp c uMin expUtil lam - timeSharingOp c uMin expUtil lam'
  let v : EuclideanSpace ℝ (Fin N) := (‖d‖⁻¹) • d
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg d)]
    by_cases hd : ‖d‖ = 0
    · simp [hd]
    · rw [inv_mul_cancel₀ hd]
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x =>
    ⨅ ξ : Fin N → Bool, (⟪v, expUtil ξ⟫_ℝ + β * dist x (usvVec ξ))
  have hg_bdd : ∀ x, BddBelow (Set.range fun ξ : Fin N → Bool =>
      ⟪v, expUtil ξ⟫_ℝ + β * dist x (usvVec ξ)) := fun x => (Set.finite_range _).bddBelow
  let Kβ : ℝ≥0 := ⟨β, hβ.le⟩
  have hKβ : (Kβ : ℝ) = β := rfl
  have hg_lip : LipschitzWith Kβ g := by
    refine LipschitzWith.of_le_add_mul Kβ fun x x' => ?_
    rw [hKβ, ← sub_le_iff_le_add]
    refine le_ciInf fun ξ => ?_
    have hle : g x ≤ ⟪v, expUtil ξ⟫_ℝ + β * dist x (usvVec ξ) := ciInf_le (hg_bdd x) ξ
    have htri : dist x (usvVec ξ) ≤ dist x x' + dist x' (usvVec ξ) := dist_triangle x x' _
    have hmul : β * dist x (usvVec ξ) ≤ β * dist x x' + β * dist x' (usvVec ξ) := by
      linarith [mul_le_mul_of_nonneg_left htri hβ.le]
    linarith
  have hg_eq : ∀ ξ : Fin N → Bool, g (usvVec ξ) = ⟪v, expUtil ξ⟫_ℝ := by
    intro ξ'
    refine le_antisymm ?_ (le_ciInf fun ξ => ?_)
    · calc g (usvVec ξ') ≤ ⟪v, expUtil ξ'⟫_ℝ + β * dist (usvVec ξ') (usvVec ξ') :=
            ciInf_le (hg_bdd _) ξ'
        _ = ⟪v, expUtil ξ'⟫_ℝ := by simp
    · have hinner : ⟪v, expUtil ξ'⟫_ℝ - ⟪v, expUtil ξ⟫_ℝ ≤ β * dist (usvVec ξ') (usvVec ξ) :=
        calc ⟪v, expUtil ξ'⟫_ℝ - ⟪v, expUtil ξ⟫_ℝ
            = ⟪v, expUtil ξ' - expUtil ξ⟫_ℝ := (inner_sub_right v _ _).symm
          _ ≤ ‖v‖ * ‖expUtil ξ' - expUtil ξ‖ := real_inner_le_norm _ _
          _ ≤ 1 * (β * ‖usvVec ξ' - usvVec ξ‖) := by
              gcongr
              exact hUtil ξ' ξ
          _ = β * dist (usvVec ξ') (usvVec ξ) := by rw [one_mul, dist_eq_norm]
      linarith
  let g₁ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => β⁻¹ * g x
  have hg₁_lip : LipschitzWith 1 g₁ := by
    refine LipschitzWith.of_le_add fun x x' => ?_
    have hlip := hg_lip.dist_le_mul x x'
    rw [hKβ, Real.dist_eq] at hlip
    have hsub : g x - g x' ≤ β * dist x x' := (le_abs_self _).trans hlip
    have hinv : 0 ≤ β⁻¹ := inv_nonneg.mpr hβ.le
    calc g₁ x = β⁻¹ * g x := rfl
      _ ≤ β⁻¹ * (g x' + β * dist x x') := mul_le_mul_of_nonneg_left (by linarith) hinv
      _ = g₁ x' + dist x x' := by
          rw [mul_add, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt hβ), one_mul]
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := usvMeasure (kappaMap c lam')
  let ν : Measure (EuclideanSpace ℝ (Fin N)) := usvMeasure (kappaMap c lam)
  have hW : ENNReal.ofReal (∫ x, g₁ x ∂μ - ∫ x, g₁ x ∂ν) ≤ TauCeti.wassersteinEDist 1 μ ν :=
    TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hg₁_lip
      (integrable_usvMeasure g₁) (integrable_usvMeasure g₁)
  have hW_bound : TauCeti.wassersteinEDist 1 μ ν ≤
      ENNReal.ofReal ((((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖) := by
    simpa only [norm_sub_rev lam' lam] using wassersteinEDist_usvMeasure_kappaMap_le hc hlam' hlam
  have hreal_bound :
      ∫ x, g₁ x ∂μ - ∫ x, g₁ x ∂ν ≤
        (((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖ := by
    have hrhs_nn : 0 ≤ (((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖ := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hW.trans hW_bound)
  have hint_eq : ∫ x, g₁ x ∂μ - ∫ x, g₁ x ∂ν = β⁻¹ * ⟪v, d⟫_ℝ := by
    rw [integral_usvMeasure (kappaMap_mem_Icc hc hlam'),
      integral_usvMeasure (kappaMap_mem_Icc hc hlam)]
    simp only [g₁, smul_eq_mul, hg_eq]
    have hd_eq : d = (∑ ξ : Fin N → Bool, bernoulliWeight (kappaMap c lam') ξ • expUtil ξ) -
        ∑ ξ : Fin N → Bool, bernoulliWeight (kappaMap c lam) ξ • expUtil ξ := by
      simp only [d, timeSharingOp_def]
      abel
    rw [hd_eq, inner_sub_right, inner_sum, inner_sum]
    simp only [real_inner_smul_right]
    simp_rw [mul_left_comm _ β⁻¹ _, ← Finset.mul_sum]
    rw [← mul_sub]
  have hvd_le : ⟪v, d⟫_ℝ ≤ (β * (((1 + Real.sqrt N) / c) * Real.sqrt N)) * ‖lam - lam'‖ := by
    rw [hint_eq] at hreal_bound
    calc ⟪v, d⟫_ℝ = β * (β⁻¹ * ⟪v, d⟫_ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hβ), one_mul]
      _ ≤ β * ((((1 + Real.sqrt N) / c) * Real.sqrt N) * ‖lam - lam'‖) :=
          mul_le_mul_of_nonneg_left hreal_bound hβ.le
      _ = (β * (((1 + Real.sqrt N) / c) * Real.sqrt N)) * ‖lam - lam'‖ := by ring
  have hnorm_eq : ‖d‖ = ⟪v, d⟫_ℝ := by
    by_cases hd0 : ‖d‖ = 0
    · have : d = 0 := norm_eq_zero.mp hd0
      simp [this]
    · simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hd0]
  exact hnorm_eq ▸ hvd_le

/-- Specialization of `timeSharingOp_lipschitzOn` to `c = 1` (`eq:F`). -/
theorem timeSharingOp_one_lipschitzOn {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (hUtil : ∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ β * ‖usvVec ξ - usvVec ξ'‖)
    {lam lam' : EuclideanSpace ℝ (Fin N)}
    (hlam : lam ∈ nonnegOrthant N) (hlam' : lam' ∈ nonnegOrthant N) :
    ‖timeSharingOp 1 uMin expUtil lam - timeSharingOp 1 uMin expUtil lam'‖ ≤
      (β * ((1 + Real.sqrt N) * Real.sqrt N)) * ‖lam - lam'‖ := by
  simpa only [div_one] using timeSharingOp_lipschitzOn one_pos hβ uMin expUtil hUtil hlam hlam'

/-- For any `ε > 0`, the hyperparameter `c > 0` in `kappaMap c` can be chosen large enough that
the resulting Lipschitz constant `β * (((1 + √N) / c) * √N)` of `timeSharingOp c` on `ℝ₊^N`
is strictly less than `ε`. -/
theorem exists_c_timeSharingOp_lipschitzOn {N : ℕ} [NeZero N] {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (hUtil : ∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ β * ‖usvVec ξ - usvVec ξ'‖) :
    ∃ c > 0,
      β * (((1 + Real.sqrt N) / c) * Real.sqrt N) < ε ∧
      ∀ lam ∈ nonnegOrthant N, ∀ lam' ∈ nonnegOrthant N,
        ‖timeSharingOp c uMin expUtil lam - timeSharingOp c uMin expUtil lam'‖ ≤
          (β * (((1 + Real.sqrt N) / c) * Real.sqrt N)) * ‖lam - lam'‖ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrt : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  let K : ℝ := β * (1 + Real.sqrt N) * Real.sqrt N
  have hK : 0 < K := by positivity
  let c : ℝ := 2 * K / ε
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_, fun lam hlam lam' hlam' =>
    timeSharingOp_lipschitzOn hc hβ uMin expUtil hUtil hlam hlam'⟩
  have hsimp : β * (((1 + Real.sqrt N) / c) * Real.sqrt N) = ε / 2 := by
    simp only [c, K]
    field_simp [ne_of_gt hK, ne_of_gt hε]
  rw [hsimp]
  linarith

/-- Global Lipschitz continuity of `clampedKappaMap c` on all of `ℝ^N`. -/
theorem clampedKappaMap_lipschitz {N : ℕ} [NeZero N] {c : ℝ} (hc : 0 < c)
    (lam lam' : EuclideanSpace ℝ (Fin N)) :
    ‖clampedKappaMap c lam - clampedKappaMap c lam'‖ ≤ ((1 + Real.sqrt N) / c) * ‖lam - lam'‖ := by
  rw [clampedKappaMap_def, clampedKappaMap_def]
  have hlip := kappaMap_lipschitzOn hc (posPart_mem_nonnegOrthant lam)
    (posPart_mem_nonnegOrthant lam')
  have hnonexp := norm_posPart_sub_le lam lam'
  have hfac : 0 ≤ (1 + Real.sqrt N) / c := by positivity
  exact hlip.trans (mul_le_mul_of_nonneg_left hnonexp hfac)

/-- Global Lipschitz continuity on all of `ℝ^N` for the clamped-input time-sharing operator
`λ ↦ timeSharingOp c uMin expUtil (posPart λ)` (`lem:sufficientAss`, extending `ℝ₊^N` to `ℝ^N`).
-/
theorem timeSharingOp_clamped_lipschitz {N : ℕ} [NeZero N] {c β : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (uMin : EuclideanSpace ℝ (Fin N))
    (expUtil : (Fin N → Bool) → EuclideanSpace ℝ (Fin N))
    (hUtil : ∀ ξ ξ', ‖expUtil ξ - expUtil ξ'‖ ≤ β * ‖usvVec ξ - usvVec ξ'‖)
    (lam lam' : EuclideanSpace ℝ (Fin N)) :
    ‖timeSharingOp c uMin expUtil (posPart lam) -
        timeSharingOp c uMin expUtil (posPart lam')‖ ≤
      (β * (((1 + Real.sqrt N) / c) * Real.sqrt N)) * ‖lam - lam'‖ := by
  have hlip := timeSharingOp_lipschitzOn hc hβ uMin expUtil hUtil
    (posPart_mem_nonnegOrthant lam) (posPart_mem_nonnegOrthant lam')
  have hnonexp := norm_posPart_sub_le lam lam'
  have hfac : 0 ≤ β * (((1 + Real.sqrt N) / c) * Real.sqrt N) := by positivity
  exact hlip.trans (mul_le_mul_of_nonneg_left hnonexp hfac)

end

end Papers.arxiv_2311_04600
