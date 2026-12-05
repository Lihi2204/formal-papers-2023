module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09207.AsymptoticNormality

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Non-Vacuity Witness for Theorem 2 (`ape_clt_uniform_of_crossFit`)

Constructs a genuine, non-degenerate uniform family (`κ = Bool`, `Y = slope p * X + ε` with
`slope false = 1`, `slope true = 2`, `(X, ε) ~ N(0, 1) × N(0, 1)`) with `K = 2`-fold cross-fitting
and data-driven out-of-fold empirical nuisance estimators `bHat` (empirical `Y X` average) and
`μHat` (empirical `X` average), verifying every hypothesis of `ape_clt_uniform_of_crossFit`
(Theorem 2) unconditionally under standard Lean axioms.

## Main declarations

- `exists_ape_clt_uniform_witness`: joint non-vacuity and soundness witness for
  `ape_clt_uniform_of_crossFit` on a two-parameter Gaussian linear regression family with genuine
  out-of-fold empirical nuisance estimators.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MatrixOrder MeasureTheory NNReal ProbabilityTheory
  RealInnerProductSpace Topology

section WitnessHelpers

private def witSlope : Bool → ℝ
  | false => 1
  | true => 2

private noncomputable def witBase : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private instance instIsProbabilityMeasureWitBase : IsProbabilityMeasure witBase := by
  unfold witBase; infer_instance

private noncomputable def witP : Bool → Measure (ℕ → ℝ × ℝ) :=
  fun _ ↦ Measure.infinitePi (fun _ : ℕ ↦ witBase)

private instance instIsProbabilityMeasureWitP (p : Bool) : IsProbabilityMeasure (witP p) := by
  unfold witP; infer_instance

private noncomputable def witObsMap (p : Bool) (xe : ℝ × ℝ) :
    ℝ × EuclideanSpace ℝ Unit × Unit :=
  (witSlope p * xe.1 + xe.2, WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ xe.1), ())

private lemma measurable_witObsMap (p : Bool) : Measurable (witObsMap p) := by
  refine ((measurable_const.mul measurable_fst).add measurable_snd).prodMk ?_
  refine ((MeasurableEquiv.toLp 2 (Unit → ℝ)).measurable.comp
    (Measurable.of_eval fun _ ↦ measurable_fst)).prodMk measurable_const

private noncomputable def witObs (p : Bool) (i : ℕ) (ω : ℕ → ℝ × ℝ) :
    ℝ × EuclideanSpace ℝ Unit × Unit :=
  witObsMap p (ω i)

private def witI (n : ℕ) (k : Fin 2) : Finset ℕ :=
  match k with
  | ⟨0, _⟩ => Finset.range (n / 2)
  | ⟨1, _⟩ => Finset.Ico (n / 2) n

private lemma witI_cover (n : ℕ) : Finset.univ.biUnion (witI n) = Finset.range n := by
  ext m
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_range, Fin.exists_fin_two]
  constructor
  · rintro (hm | hm)
    · simp only [witI, Finset.mem_range] at hm; omega
    · simp only [witI, Finset.mem_Ico] at hm; omega
  · intro hm
    by_cases h : m < n / 2
    · left; simpa [witI] using h
    · right; simp only [witI, Finset.mem_Ico]; omega

private lemma witI_disj (n : ℕ) : Pairwise fun k₁ k₂ ↦ Disjoint (witI n k₁) (witI n k₂) := by
  intro k₁ k₂ hne
  fin_cases k₁ <;> fin_cases k₂
  · exact absurd rfl hne
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [witI, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  · rw [Finset.disjoint_left]
    intro m h1 h2
    simp only [witI, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  · exact absurd rfl hne

private lemma wit_sdiff_card_ge {n : ℕ} (hn : 2 ≤ n) (k : Fin 2) :
    n / 2 ≤ (Finset.range n \ witI n k).card := by
  have hsub : witI n k ⊆ Finset.range n := by
    fin_cases k <;> intro m hm <;> simp only [witI, Finset.mem_range, Finset.mem_Ico] at hm ⊢ <;>
      omega
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_range]
  fin_cases k
  · simp only [witI, Finset.card_range]; omega
  · simp only [witI, Nat.card_Ico]; omega

private noncomputable def witP_P : Bool → EuclideanSpace ℝ Unit → Unit → ℝ :=
  fun _ x _ ↦ gaussianPDFReal 0 1 (x ())

private def witF_P : Bool → EuclideanSpace ℝ Unit → Unit → ℝ :=
  fun p x _ ↦ witSlope p * x ()

private noncomputable def witBHat (n : ℕ) (k : Fin 2)
    (d : ↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) : ℝ :=
  ((Finset.range n \ witI n k).card : ℝ)⁻¹ *
    ∑ i : ↥(Finset.range n \ witI n k), (d i).1 * (d i).2.1 ()

private noncomputable def witMuHat (n : ℕ) (k : Fin 2)
    (d : ↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) : ℝ :=
  ((Finset.range n \ witI n k).card : ℝ)⁻¹ *
    ∑ i : ↥(Finset.range n \ witI n k), (d i).2.1 ()

private noncomputable def witFHatModel : Bool → ∀ n (k : Fin 2),
    (↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) →
      EuclideanSpace ℝ Unit → Unit → ℝ :=
  fun _ n k d x _ ↦ witBHat n k d * x ()

private noncomputable def witRhoHatModel : Bool → ∀ n (k : Fin 2),
    (↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) →
      EuclideanSpace ℝ Unit → Unit → EuclideanSpace ℝ Unit :=
  fun _ n k d x _ ↦ WithLp.toLp 2 (fun _ : Unit ↦ -(x () - witMuHat n k d))

private lemma integral_gauss_pow1 : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := by simp

private lemma integral_gauss_pow2 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using TauCeti.Probability.integral_sq_gaussianReal (m := 0) (v := 1)

private lemma integral_gauss_pow4 : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal (m := 0) (v := 1)

private lemma integrable_gauss_pow (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal 0 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) k (by simp)).integrable_norm_pow hk
    refine h.mono' (measurable_id.pow_const k).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs]

private lemma wit_map_obs0 (p : Bool) :
    (witP p).map (witObs p 0) = witBase.map (witObsMap p) := by
  have hev : (witP p).map (fun ω : ℕ → ℝ × ℝ ↦ ω 0) = witBase :=
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ witBase) 0
  rw [show witObs p 0 = witObsMap p ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω 0) from rfl,
    ← Measure.map_map (measurable_witObsMap p) (measurable_pi_apply 0), hev]

private lemma wit_measurePreserving_toLp_unit :
    MeasurePreserving (fun x : ℝ ↦ WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x))
      (volume : Measure ℝ) (volume : Measure (EuclideanSpace ℝ Unit)) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp Unit).symm.comp
    (volume_preserving_funUnique Unit ℝ).symm

private lemma wit_chebyshev_sample_mean {C : ℝ} {g : ℝ × ℝ → ℝ}
    (hg_meas : Measurable g) (hg_lp : MemLp g 2 witBase)
    (hg_mean : ∫ xe, g xe ∂witBase = 0) (hg_sq : ∫ xe, g xe ^ 2 ∂witBase ≤ C)
    (S : Finset ℕ) (hS : 0 < S.card) (p : Bool) :
    ∫ ω, ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g (ω i)) ^ 2 ∂(witP p) ≤ C / (S.card : ℝ) := by
  have hgi_meas (i : ℕ) : Measurable (fun ω : ℕ → ℝ × ℝ ↦ g (ω i)) :=
    hg_meas.comp (measurable_pi_apply i)
  have hgi_mp (i : ℕ) : MeasurePreserving (fun ω : ℕ → ℝ × ℝ ↦ ω i) (witP p) witBase :=
    ⟨measurable_pi_apply i, Measure.infinitePi_map_eval (fun _ : ℕ ↦ witBase) i⟩
  have hgi_lp (i : ℕ) : MemLp (fun ω : ℕ → ℝ × ℝ ↦ g (ω i)) 2 (witP p) :=
    hg_lp.comp_measurePreserving (hgi_mp i)
  have hgi_indep : iIndepFun (fun i (ω : ℕ → ℝ × ℝ) ↦ g (ω i)) (witP p) :=
    iIndepFun_infinitePi (fun _ ↦ hg_meas)
  have hprod_int (i j : ℕ) : Integrable (fun ω : ℕ → ℝ × ℝ ↦ g (ω i) * g (ω j)) (witP p) :=
    (hgi_lp i).integrable_mul (hgi_lp j)
  have hcross (i j : ℕ) (hij : i ≠ j) : ∫ ω, g (ω i) * g (ω j) ∂(witP p) = 0 := by
    have hind := hgi_indep.indepFun hij
    have hmul := hind.integral_mul_eq_mul_integral (hgi_meas i).aestronglyMeasurable
      (hgi_meas j).aestronglyMeasurable
    have hgi_mean : ∫ ω, g (ω i) ∂(witP p) = 0 := by
      rw [← (hgi_mp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        hg_meas.aestronglyMeasurable] at hg_mean
      exact hg_mean
    simpa only [Pi.mul_apply, hgi_mean, zero_mul] using hmul
  have hdiag (i : ℕ) : ∫ ω, g (ω i) ^ 2 ∂(witP p) ≤ C := by
    have heq : ∫ ω, g (ω i) ^ 2 ∂(witP p) = ∫ xe, g xe ^ 2 ∂witBase := by
      rw [← (hgi_mp i).map_eq, integral_map (measurable_pi_apply i).aemeasurable
        (hg_meas.pow_const 2).aestronglyMeasurable]
    rw [heq]; exact hg_sq
  have hsum_sq : ∫ ω, (∑ i ∈ S, g (ω i)) ^ 2 ∂(witP p) =
      ∑ i ∈ S, ∫ ω, g (ω i) ^ 2 ∂(witP p) := by
    have hexp (ω : ℕ → ℝ × ℝ) : (∑ i ∈ S, g (ω i)) ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, g (ω i) * g (ω j) := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    simp_rw [hexp]
    rw [integral_finsetSum S fun i _ ↦ integrable_finsetSum S fun j _ ↦ hprod_int i j]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [integral_finsetSum S fun j _ ↦ hprod_int i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hcross i j hji.symm) (fun h ↦ absurd hi h)]
    simp_rw [sq]
  have hScard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
  have heq_mul : (fun ω : ℕ → ℝ × ℝ ↦ ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g (ω i)) ^ 2) =
      fun ω ↦ ((S.card : ℝ) ^ 2)⁻¹ * (∑ i ∈ S, g (ω i)) ^ 2 := funext fun ω ↦ by
    rw [mul_pow, inv_pow]
  rw [heq_mul, integral_const_mul, hsum_sq]
  calc ((S.card : ℝ) ^ 2)⁻¹ * ∑ i ∈ S, ∫ ω, g (ω i) ^ 2 ∂(witP p)
      ≤ ((S.card : ℝ) ^ 2)⁻¹ * ∑ _ ∈ S, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hdiag i) (by positivity)
    _ = ((S.card : ℝ) ^ 2)⁻¹ * ((S.card : ℝ) * C) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = C / (S.card : ℝ) := by field_simp [hScard_pos.ne']

private lemma wit_integrable_sq_sub_one :
    Integrable (fun xe : ℝ × ℝ ↦ (xe.1 ^ 2 - 1) ^ 2) witBase := by
  have h : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2 + 1) (gaussianReal 0 1) :=
    ((integrable_gauss_pow 4).sub ((integrable_gauss_pow 2).const_mul 2)).add (integrable_const 1)
  exact (h.comp_fst (gaussianReal 0 1)).congr (.of_forall fun xe ↦ by dsimp only; ring)

private lemma wit_integral_sq_sub_one :
    ∫ xe : ℝ × ℝ, (xe.1 ^ 2 - 1) ^ 2 ∂witBase = 2 := by
  have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (f := fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, one_smul] at h
  rw [witBase, h]
  have heq : (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) = fun x ↦ (x ^ 4 - 2 * x ^ 2) + 1 :=
    funext fun x ↦ by ring
  have hsub : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) :=
    (integrable_gauss_pow 4).sub ((integrable_gauss_pow 2).const_mul 2)
  rw [heq, integral_add hsub (integrable_const 1),
    integral_sub (integrable_gauss_pow 4) ((integrable_gauss_pow 2).const_mul 2),
    integral_const_mul, integral_const, probReal_univ, one_smul, integral_gauss_pow4,
    integral_gauss_pow2]
  norm_num

private lemma wit_hb_int (p : Bool) (n : ℕ) (k : Fin 2) :
    Integrable (fun ω ↦ (witBHat n k ((Finset.range n \ witI n k).restrict
      (fun i ↦ witObs p i ω)) - witSlope p) ^ 2) (witP p) := by
  let S : Finset ℕ := Finset.range n \ witI n k
  have hterm (i : ↥S) : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (witObs p i.1 ω).1 * (witObs p i.1 ω).2.1 ())
      2 (witP p) := by
    have h0 : MemLp (fun xe : ℝ × ℝ ↦ (witSlope p * xe.1 + xe.2) * xe.1) 2 witBase := by
      refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
      have h1 : Integrable (fun xe : ℝ × ℝ ↦ xe.1 ^ 4) witBase :=
        (integrable_gauss_pow 4).comp_fst (gaussianReal 0 1)
      have h2 : Integrable (fun xe : ℝ × ℝ ↦ xe.1 ^ 2 * xe.2 ^ 2) witBase :=
        (integrable_gauss_pow 2).mul_prod (integrable_gauss_pow 2)
      refine ((h1.const_mul (2 * witSlope p ^ 2)).add (h2.const_mul 2)).mono' (by fun_prop)
        (.of_forall fun xe ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (witSlope p * xe.1 ^ 2 - xe.1 * xe.2)]
    exact (h0.comp_measurePreserving
      ⟨measurable_pi_apply i.1, Measure.infinitePi_map_eval _ i.1⟩).ae_eq
      (.of_forall fun ω ↦ by simp [witObs, witObsMap])
  have hsum : MemLp (fun ω : ℕ → ℝ × ℝ ↦
      (S.card : ℝ)⁻¹ * ∑ i : ↥S, (witObs p i.1 ω).1 * (witObs p i.1 ω).2.1 () - witSlope p)
      2 (witP p) :=
    ((memLp_finsetSum (Finset.univ : Finset ↥S) fun i _ ↦ hterm i).const_mul _).sub
      (memLp_const (witSlope p))
  exact hsum.integrable_sq

private lemma wit_hmu_int (p : Bool) (n : ℕ) (k : Fin 2) :
    Integrable (fun ω ↦ (witMuHat n k ((Finset.range n \ witI n k).restrict
      (fun i ↦ witObs p i ω))) ^ 2) (witP p) := by
  let S : Finset ℕ := Finset.range n \ witI n k
  have hterm (i : ↥S) : MemLp (fun ω : ℕ → ℝ × ℝ ↦ (witObs p i.1 ω).2.1 ()) 2 (witP p) := by
    have h0 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 witBase :=
      (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr
        ((integrable_gauss_pow 2).comp_fst (gaussianReal 0 1))
    exact (h0.comp_measurePreserving
      ⟨measurable_pi_apply i.1, Measure.infinitePi_map_eval _ i.1⟩).ae_eq
      (.of_forall fun ω ↦ by simp [witObs, witObsMap])
  have hsum : MemLp (fun ω : ℕ → ℝ × ℝ ↦
      (S.card : ℝ)⁻¹ * ∑ i : ↥S, (witObs p i.1 ω).2.1 ()) 2 (witP p) :=
    (memLp_finsetSum (Finset.univ : Finset ↥S) fun i _ ↦ hterm i).const_mul _
  exact hsum.integrable_sq

private lemma wit_hb_mse (p : Bool) {n : ℕ} (hn : 2 ≤ n) (k : Fin 2) :
    ∫ ω, (witBHat n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)) -
      witSlope p) ^ 2 ∂(witP p) ≤ 54 / (n : ℝ) := by
  let S := Finset.range n \ witI n k
  have hScard_ge : n / 2 ≤ S.card := wit_sdiff_card_ge hn k
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by omega) hScard_ge
  let g : ℝ × ℝ → ℝ := fun xe ↦ (witSlope p * xe.1 + xe.2) * xe.1 - witSlope p
  have hg_meas : Measurable g := by dsimp [g]; fun_prop
  have hg_dom : ∀ xe : ℝ × ℝ, g xe ^ 2 ≤
      2 * witSlope p ^ 2 * (xe.1 ^ 2 - 1) ^ 2 + 2 * (xe.1 ^ 2 * xe.2 ^ 2) := fun xe ↦ by
    have hg_eq : g xe = witSlope p * (xe.1 ^ 2 - 1) + xe.1 * xe.2 := by dsimp [g]; ring
    rw [hg_eq]; nlinarith [sq_nonneg (witSlope p * (xe.1 ^ 2 - 1) - xe.1 * xe.2)]
  have h2 : Integrable (fun xe : ℝ × ℝ ↦ xe.1 ^ 2 * xe.2 ^ 2) witBase :=
    (integrable_gauss_pow 2).mul_prod (integrable_gauss_pow 2)
  have hg_lp : MemLp g 2 witBase := by
    refine (memLp_two_iff_integrable_sq hg_meas.aestronglyMeasurable).mpr ?_
    refine ((wit_integrable_sq_sub_one.const_mul (2 * witSlope p ^ 2)).add (h2.const_mul 2)).mono'
      (hg_meas.pow_const 2).aestronglyMeasurable (.of_forall fun xe ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    exact hg_dom xe
  have hg_mean : ∫ xe, g xe ∂witBase = 0 := by
    have heq : g = fun xe ↦ (witSlope p * xe.1 ^ 2 + xe.1 * xe.2) - witSlope p :=
      funext fun xe ↦ by dsimp [g]; ring
    have ha : Integrable (fun xe : ℝ × ℝ ↦ witSlope p * xe.1 ^ 2) witBase :=
      ((integrable_gauss_pow 2).comp_fst (gaussianReal 0 1)).const_mul _
    have hb : Integrable (fun xe : ℝ × ℝ ↦ xe.1 * xe.2) witBase :=
      ((integrable_gauss_pow 1).mul_prod (integrable_gauss_pow 1)).congr
        (.of_forall fun _ ↦ by simp)
    have hab : Integrable (fun xe : ℝ × ℝ ↦ witSlope p * xe.1 ^ 2 + xe.1 * xe.2) witBase :=
      ha.add hb
    rw [heq]; dsimp only
    rw [integral_sub hab (integrable_const _), integral_add ha hb,
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h1 := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul, integral_gauss_pow2] at h1
    have h12 := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y)
    simp only [integral_gauss_pow1, mul_zero] at h12
    rw [witBase, h1, h12]; ring
  have hg_sq : ∫ xe, g xe ^ 2 ∂witBase ≤ 18 := by
    have hmono : ∫ xe, g xe ^ 2 ∂witBase ≤
        ∫ xe, (2 * witSlope p ^ 2 * (xe.1 ^ 2 - 1) ^ 2 + 2 * (xe.1 ^ 2 * xe.2 ^ 2)) ∂witBase :=
      integral_mono hg_lp.integrable_sq
        ((wit_integrable_sq_sub_one.const_mul _).add (h2.const_mul 2)) hg_dom
    have hint2 : ∫ xe : ℝ × ℝ, xe.1 ^ 2 * xe.2 ^ 2 ∂witBase = 1 := by
      have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ y ^ 2)
      rw [witBase, h, integral_gauss_pow2, mul_one]
    have hslope_le : witSlope p ^ 2 ≤ 4 := by cases p <;> norm_num [witSlope]
    rw [integral_add (wit_integrable_sq_sub_one.const_mul _) (h2.const_mul 2),
      integral_const_mul, integral_const_mul, wit_integral_sq_sub_one, hint2] at hmono
    linarith
  have hrew (ω : ℕ → ℝ × ℝ) :
      witBHat n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)) - witSlope p =
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, g (ω i) := by
    change (S.card : ℝ)⁻¹ * ∑ i : ↥S, (witObs p i.1 ω).1 * (witObs p i.1 ω).2.1 () - witSlope p = _
    rw [Finset.sum_coe_sort S (fun i ↦ (witObs p i ω).1 * (witObs p i ω).2.1 ()),
      Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ (Nat.cast_pos.mpr hS_pos).ne', one_mul]
    rfl
  simp_rw [hrew]
  have hcheb := wit_chebyshev_sample_mean hg_meas hg_lp hg_mean hg_sq S hS_pos p
  have hcard_third : (n : ℝ) / 3 ≤ (S.card : ℝ) := by
    have h1 : (n : ℕ) ≤ 3 * S.card := by omega
    have h2' : (n : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc ∫ ω, ((S.card : ℝ)⁻¹ * ∑ i ∈ S, g (ω i)) ^ 2 ∂(witP p)
      ≤ 18 / (S.card : ℝ) := hcheb
    _ ≤ 18 / ((n : ℝ) / 3) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcard_third
    _ = 54 / (n : ℝ) := by ring

private lemma wit_hmu_mse (p : Bool) {n : ℕ} (hn : 2 ≤ n) (k : Fin 2) :
    ∫ ω, (witMuHat n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))) ^ 2
      ∂(witP p) ≤ 3 / (n : ℝ) := by
  let S := Finset.range n \ witI n k
  have hScard_ge : n / 2 ≤ S.card := wit_sdiff_card_ge hn k
  have hS_pos : 0 < S.card := lt_of_lt_of_le (by omega) hScard_ge
  have hg_lp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 witBase :=
    (memLp_two_iff_integrable_sq measurable_fst.aestronglyMeasurable).mpr
      ((integrable_gauss_pow 2).comp_fst (gaussianReal 0 1))
  have hg_mean : ∫ xe : ℝ × ℝ, xe.1 ∂witBase = 0 := by
    have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x) (g := fun _ : ℝ ↦ (1 : ℝ))
    simp only [mul_one, integral_gauss_pow1, zero_mul] at h
    rw [witBase, h]
  have hg_sq : ∫ xe : ℝ × ℝ, xe.1 ^ 2 ∂witBase ≤ 1 := by
    have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul, integral_gauss_pow2] at h
    rw [witBase, h]
  have hrew (ω : ℕ → ℝ × ℝ) :
      witMuHat n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)) =
        (S.card : ℝ)⁻¹ * ∑ i ∈ S, (ω i).1 := by
    change (S.card : ℝ)⁻¹ * ∑ i : ↥S, (witObs p i.1 ω).2.1 () = _
    rw [Finset.sum_coe_sort S (fun i ↦ (witObs p i ω).2.1 ())]
    rfl
  simp_rw [hrew]
  have hcheb := wit_chebyshev_sample_mean measurable_fst hg_lp hg_mean hg_sq S hS_pos p
  have hcard_third : (n : ℝ) / 3 ≤ (S.card : ℝ) := by
    have h1 : (n : ℕ) ≤ 3 * S.card := by omega
    have h2 : (n : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  calc ∫ ω, ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (ω i).1) ^ 2 ∂(witP p)
      ≤ 1 / (S.card : ℝ) := hcheb
    _ ≤ 1 / ((n : ℝ) / 3) := div_le_div_of_nonneg_left zero_le_one (by positivity) hcard_third
    _ = 3 / (n : ℝ) := by ring

private lemma wit_markov_sq {X : (ℕ → ℝ × ℝ) → ℝ} {p : Bool} {C t : ℝ} (ht : 0 < t)
    (hX_int : Integrable (fun ω ↦ X ω ^ 2) (witP p))
    (hX_le : ∫ ω, X ω ^ 2 ∂(witP p) ≤ C) :
    (witP p).real {ω | t < X ω ^ 2} ≤ C / t := by
  have hge := mul_meas_ge_le_integral_of_nonneg (.of_forall fun ω ↦ sq_nonneg (X ω)) hX_int t
  have hmono : (witP p).real {ω | t < X ω ^ 2} ≤ (witP p).real {ω | t ≤ X ω ^ 2} :=
    measureReal_mono fun _ h ↦ le_of_lt (show t < _ from h)
  rw [le_div_iff₀' ht]
  exact (mul_le_mul_of_nonneg_left hmono ht.le).trans (hge.trans hX_le)

private lemma wit_condGrad_fP (p : Bool) (x : EuclideanSpace ℝ Unit) (z : Unit) :
    condGrad (witF_P p) x z () = witSlope p := by
  rw [condGrad_apply, coordDeriv_apply]
  have heq : (fun t : ℝ ↦ witF_P p (coordUpdate x () t) z) = fun t ↦ witSlope p * t :=
    funext fun t ↦ by simp [witF_P]
  rw [heq]; simp

private lemma wit_condGrad_fHat (p : Bool) (n : ℕ) (k : Fin 2)
    (d : ↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit)
    (x : EuclideanSpace ℝ Unit) (z : Unit) :
    condGrad (witFHatModel p n k d) x z () = witBHat n k d := by
  rw [condGrad_apply, coordDeriv_apply]
  have heq : (fun t : ℝ ↦ witFHatModel p n k d (coordUpdate x () t) z) =
      fun t ↦ witBHat n k d * t := funext fun t ↦ by simp [witFHatModel]
  rw [heq]; simp

private lemma wit_condScore_pP (p : Bool) (x : EuclideanSpace ℝ Unit) (z : Unit) :
    condScore (witP_P p) x z () = -(x ()) := by
  rw [condScore_apply, coordDeriv_apply]
  have heq : (fun t : ℝ ↦ witP_P p (coordUpdate x () t) z) = gaussianPDFReal 0 1 :=
    funext fun t ↦ by simp [witP_P]
  rw [heq, show witP_P p x z = gaussianPDFReal 0 1 (x ()) from rfl, ← univariateScore_apply]
  exact univariateScore_gaussianPDFReal_zero_one (x ())

end WitnessHelpers

/-- **Joint Non-Vacuity Witness for Theorem 2 (`ape_clt_uniform_of_crossFit`)**:
on the nontrivial two-parameter Gaussian regression family `κ = Bool` (`Y = slope p * X + ε`,
`slope false = 1`, `slope true = 2`, `(X, ε) ~ N(0, 1) × N(0, 1)`), with `K = 2`-fold
cross-fitting and genuine out-of-fold empirical estimators `bHat` (empirical mean of `Y_i X_i`)
and `μHat` (empirical mean of `X_i`), all hypotheses of `ape_clt_uniform_of_crossFit` are jointly
satisfied and all four conclusions hold unconditionally under standard Lean axioms. -/
theorem exists_ape_clt_uniform_witness :
    ∃ (I : ℕ → Fin 2 → Finset ℕ) (P : Bool → Measure (ℕ → ℝ × ℝ))
      (_ : ∀ p, IsProbabilityMeasure (P p))
      (obs : Bool → ℕ → (ℕ → ℝ × ℝ) → ℝ × EuclideanSpace ℝ Unit × Unit)
      (p_P f_P : Bool → EuclideanSpace ℝ Unit → Unit → ℝ)
      (fHatModel : Bool → ∀ n (k : Fin 2),
        (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ Unit × Unit) →
          EuclideanSpace ℝ Unit → Unit → ℝ)
      (rhoHatModel : Bool → ∀ n (k : Fin 2),
        (↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ Unit × Unit) →
          EuclideanSpace ℝ Unit → Unit → EuclideanSpace ℝ Unit),
      let P_obs : Bool → Measure (ℝ × EuclideanSpace ℝ Unit × Unit) :=
        fun p ↦ (P p).map (obs p 0)
      let θ_P : Bool → EuclideanSpace ℝ Unit := fun p ↦ avgPartialEffect (P_obs p) (f_P p)
      let ψ_P : Bool → ℝ × EuclideanSpace ℝ Unit × Unit → EuclideanSpace ℝ Unit :=
        fun p ↦ apeInfluence (f_P p) (condScore (p_P p)) (θ_P p)
      let Sigma_P : Bool → Matrix Unit Unit ℝ := fun p ↦ apeEfficiencyCov (P_obs p) (ψ_P p)
      let D_canon : Bool → ∀ n (k : Fin 2), (ℕ → ℝ × ℝ) →
          ↥(Finset.range n \ I n k) → ℝ × EuclideanSpace ℝ Unit × Unit :=
        fun p n k ω ↦ (Finset.range n \ I n k).restrict (fun i ↦ obs p i ω)
      let θHat : Bool → ℕ → (ℕ → ℝ × ℝ) → EuclideanSpace ℝ Unit := fun p ↦
        crossFittedApe 2 I (obs p) (fun n k ω ↦ fHatModel p n k (D_canon p n k ω))
          (fun n k ω ↦ rhoHatModel p n k (D_canon p n k ω))
      let SigmaHat : Bool → ℕ → (ℕ → ℝ × ℝ) → Matrix Unit Unit ℝ := fun p ↦
        crossFittedCov 2 I (obs p) (fun n k ω ↦ fHatModel p n k (D_canon p n k ω))
          (fun n k ω ↦ rhoHatModel p n k (D_canon p n k ω))
      (∀ n, Finset.univ.biUnion (I n) = Finset.range n) ∧
      (∀ n, Pairwise fun k₁ k₂ ↦ Disjoint (I n k₁) (I n k₂)) ∧
      θ_P false () = 1 ∧ θ_P true () = 2 ∧
      TendstoUniformStdNormalCdf P
        (fun p n ω ↦ Matrix.toEuclideanCLM (n := Unit) (𝕜 := ℝ) (CFC.sqrt (Sigma_P p))⁻¹
          (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) ∧
      IsLittleOUniform P
        (fun p n ω ↦ Matrix.toEuclideanCLM (n := Unit) (𝕜 := ℝ) (SigmaHat p n ω - Sigma_P p)) ∧
      (∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ p : Bool,
        (P p).real {ω | ¬ (SigmaHat p n ω).PosDef} < δ) ∧
      TendstoUniformStdNormalCdf P
        (fun p n ω ↦ Matrix.toEuclideanCLM (n := Unit) (𝕜 := ℝ) (CFC.sqrt (SigmaHat p n ω))⁻¹
          (Real.sqrt (n : ℝ) • (θHat p n ω - θ_P p))) := by
  refine ⟨witI, witP, inferInstance, witObs, witP_P, witF_P, witFHatModel, witRhoHatModel, ?_⟩
  let P_Z : Bool → Measure Unit := fun _ ↦ Measure.dirac ()
  have hobs_meas (p : Bool) (i : ℕ) : Measurable (witObs p i) :=
    (measurable_witObsMap p).comp (measurable_pi_apply i)
  have hobs_indep (p : Bool) : iIndepFun (witObs p) (witP p) :=
    iIndepFun_infinitePi (fun _ ↦ measurable_witObsMap p)
  have hobs_ident (p : Bool) (i : ℕ) :
      IdentDistrib (witObs p i) (witObs p 0) (witP p) (witP p) := by
    refine ⟨(hobs_meas p i).aemeasurable, (hobs_meas p 0).aemeasurable, ?_⟩
    have hmp (j : ℕ) : (witP p).map (witObs p j) = witBase.map (witObsMap p) := by
      have hev : (witP p).map (fun ω : ℕ → ℝ × ℝ ↦ ω j) = witBase :=
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ witBase) j
      rw [show witObs p j = witObsMap p ∘ (fun ω : ℕ → ℝ × ℝ ↦ ω j) from rfl,
        ← Measure.map_map (measurable_witObsMap p) (measurable_pi_apply j), hev]
    rw [hmp i, hmp 0]
  have hY_int (p : Bool) : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦ yxz.1)
      ((witP p).map (witObs p 0)) := by
    rw [wit_map_obs0 p, integrable_map_measure measurable_fst.aestronglyMeasurable
      (measurable_witObsMap p).aemeasurable]
    have h1 : Integrable (fun xe : ℝ × ℝ ↦ xe.1) witBase :=
      ((integrable_gauss_pow 1).comp_fst (gaussianReal 0 1)).congr (.of_forall fun _ ↦ by simp)
    have h2 : Integrable (fun xe : ℝ × ℝ ↦ xe.2) witBase :=
      ((integrable_gauss_pow 1).comp_snd (gaussianReal 0 1)).congr (.of_forall fun _ ↦ by simp)
    exact (h1.const_mul (witSlope p)).add h2
  have hξ_sq (p : Bool) : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
      (yxz.1 - witF_P p yxz.2.1 yxz.2.2) ^ 2) ((witP p).map (witObs p 0)) := by
    rw [wit_map_obs0 p, integrable_map_measure
      (by dsimp only [witF_P]; fun_prop : AEStronglyMeasurable _ _)
      (measurable_witObsMap p).aemeasurable]
    refine ((integrable_gauss_pow 2).comp_snd (gaussianReal 0 1)).congr (.of_forall fun xe ↦ ?_)
    simp [witObsMap, witF_P]
  have hfP_ce (p : Bool) : ((witP p).map (witObs p 0))[
      fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦ yxz.1 |
      MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[(witP p).map (witObs p 0)]
      fun yxz ↦ witF_P p yxz.2.1 yxz.2.2 := by
    set μ := (witP p).map (witObs p 0)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
    have hm_le : MeasurableSpace.comap
        (Prod.snd : ℝ × EuclideanSpace ℝ Unit × Unit → EuclideanSpace ℝ Unit × Unit)
        inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × EuclideanSpace ℝ Unit × Unit)) :=
      measurable_snd.comap_le
    have hf_sm : StronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
        (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦ witF_P p yxz.2.1 yxz.2.2) := by
      have hmeas : Measurable (fun xz : EuclideanSpace ℝ Unit × Unit ↦ witF_P p xz.1 xz.2) :=
        measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
          measurable_fst)
      exact (hmeas.comp (comap_measurable Prod.snd)).stronglyMeasurable
    have hdiff_int : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
        yxz.1 - witF_P p yxz.2.1 yxz.2.2) μ := by
      rw [show μ = witBase.map (witObsMap p) from wit_map_obs0 p,
        integrable_map_measure (by dsimp only [witF_P]; fun_prop)
          (measurable_witObsMap p).aemeasurable]
      exact ((integrable_gauss_pow 1).comp_snd (gaussianReal 0 1)).congr (.of_forall fun xe ↦ by
        simp [witObsMap, witF_P])
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le (hY_int p)
      (fun s hs _ ↦ ((hY_int p).sub hdiff_int).integrableOn.congr_fun
        (fun yxz _ ↦ by dsimp only [Pi.sub_apply]; ring) (hm_le _ hs))
      (fun s hs _ ↦ ?_) hf_sm.aestronglyMeasurable).symm
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : (witObsMap p) ⁻¹' (Prod.snd ⁻¹' t) =
        ((fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) ⁻¹' t) ×ˢ univ := by
      ext xe; simp [witObsMap]
    have hsub_zero : ∫ yxz in Prod.snd ⁻¹' t, (yxz.1 - witF_P p yxz.2.1 yxz.2.2) ∂μ = 0 := by
      rw [show μ = witBase.map (witObsMap p) from wit_map_obs0 p,
        setIntegral_map (ht.preimage measurable_snd) (by dsimp only [witF_P]; fun_prop)
          (measurable_witObsMap p).aemeasurable, hpre]
      simp_rw [show ∀ xe : ℝ × ℝ,
          (witObsMap p xe).1 - witF_P p (witObsMap p xe).2.1 (witObsMap p xe).2.2 =
          (1 : ℝ) * xe.2 from fun xe ↦ by simp [witObsMap, witF_P]]
      rw [witBase, setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun e : ℝ ↦ e)]
      simp
    have hf_int : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
        witF_P p yxz.2.1 yxz.2.2) μ :=
      ((hY_int p).sub hdiff_int).congr (.of_forall fun yxz ↦ by dsimp only [Pi.sub_apply]; ring)
    have hsplit := integral_sub (μ := μ.restrict (Prod.snd ⁻¹' t))
      (hY_int p).integrableOn hf_int.integrableOn
    linarith [hsplit, hsub_zero]
  have hXZ (p : Bool) : ((witP p).map (witObs p 0)).map Prod.snd =
      (volume.prod (P_Z p)).withDensity (fun xz ↦ ENNReal.ofReal (witP_P p xz.1 xz.2)) := by
    rw [wit_map_obs0 p, Measure.map_map measurable_snd (measurable_witObsMap p)]
    have hcomp : Prod.snd ∘ witObsMap p =
        (fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) measurable_fst]
    have hfst : witBase.map Prod.fst = gaussianReal 0 1 := by
      unfold witBase; simp
    rw [hfst, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    let e : ℝ ≃ᵐ EuclideanSpace ℝ Unit × Unit :=
      ((MeasurableEquiv.funUnique Unit ℝ).symm.trans (MeasurableEquiv.toLp 2 (Unit → ℝ))).trans
        (MeasurableEquiv.prodPUnit (α := EuclideanSpace ℝ Unit)).symm
    have he_eq : (fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) = e := rfl
    have he_mp : MeasurePreserving e volume (volume.prod (P_Z p)) := by
      have h2 : MeasurePreserving (fun x : EuclideanSpace ℝ Unit ↦ (x, ()))
          volume (volume.prod (Measure.dirac ())) := by
        refine ⟨measurable_prodMk_right, ?_⟩
        ext s hs
        rw [Measure.map_apply measurable_prodMk_right hs, Measure.prod_apply hs,
          ← lintegral_indicator_one (hs.preimage measurable_prodMk_right)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : (x, ()) ∈ s <;> simp [Set.indicator, hx]
      exact h2.comp wit_measurePreserving_toLp_unit
    rw [he_eq]
    ext s hs
    rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
      withDensity_apply _ hs]
    have hmp_s := he_mp.symm.setLIntegral_comp_preimage_emb e.symm.measurableEmbedding
      (fun x ↦ ENNReal.ofReal (gaussianPDFReal 0 1 x)) (e ⁻¹' s)
    have hpre_eq : e.symm ⁻¹' (e ⁻¹' s) = s := by ext xz; simp
    rw [hpre_eq] at hmp_s
    simp_rw [gaussianPDF_def]
    rw [← hmp_s]
    exact setLIntegral_congr_fun hs fun xz _ ↦ rfl
  have hp_aem (p : Bool) : AEMeasurable (Function.uncurry (witP_P p)) (volume.prod (P_Z p)) :=
    ((measurable_gaussianPDFReal 0 1).comp
      ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp measurable_fst)).aemeasurable
  have hfP_aem (p : Bool) : AEMeasurable (Function.uncurry (witF_P p)) (volume.prod (P_Z p)) :=
    (measurable_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
      measurable_fst)).aemeasurable
  have hp_cond (p : Bool) (j : Unit) : ∀ᵐ z ∂(P_Z p),
      (∀ x : EuclideanSpace ℝ Unit, Differentiable ℝ (fun t : ℝ ↦ witP_P p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ Unit, 0 < witP_P p x z := .of_forall fun _ ↦ by
    cases j
    refine ⟨fun x ↦ ?_, fun x ↦ gaussianPDFReal_pos 0 1 (x ()) one_ne_zero⟩
    have heq : (fun t : ℝ ↦ witP_P p (coordUpdate x () t) ()) = gaussianPDFReal 0 1 :=
      funext fun t ↦ by simp [witP_P]
    rw [heq]; exact exists_nontrivial_lipschitz_univariateScore_witness.1
  have hfP_diff (p : Bool) (j : Unit) : ∀ᵐ z ∂(P_Z p),
      ∀ x : EuclideanSpace ℝ Unit,
        Differentiable ℝ (fun t : ℝ ↦ witF_P p (coordUpdate x j t) z) :=
    .of_forall fun _ x ↦ by
      cases j
      have heq : (fun t : ℝ ↦ witF_P p (coordUpdate x () t) ()) = fun t ↦ witSlope p * t :=
        funext fun t ↦ by simp [witF_P]
      rw [heq]; exact differentiable_id.const_mul _
  have hgrad_int (p : Bool) (j : Unit) : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
      condGrad (witF_P p) yxz.2.1 yxz.2.2 j) ((witP p).map (witObs p 0)) := by
    cases j
    have _ : IsProbabilityMeasure ((witP p).map (witObs p 0)) :=
      ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
    simpa only [wit_condGrad_fP] using integrable_const (witSlope p)
  have hθ_eq (p : Bool) : avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p) =
      WithLp.toLp 2 (fun _ : Unit ↦ witSlope p) := by
    have _ : IsProbabilityMeasure ((witP p).map (witObs p 0)) :=
      ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
    ext j; cases j
    rw [avgPartialEffect_apply (hgrad_int p)]
    simp_rw [wit_condGrad_fP]
    simp
  have hψ_eval (p : Bool) (xe : ℝ × ℝ) :
      apeInfluence (witF_P p) (condScore (witP_P p))
        (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p)) (witObsMap p xe) =
      WithLp.toLp 2 (fun _ : Unit ↦ xe.2 * xe.1) := by
    ext j; cases j
    rw [apeInfluence_apply_coord, wit_condGrad_fP p, wit_condScore_pP p, hθ_eq p]
    simp only [witObsMap, witF_P, PiLp.toLp_apply]; ring
  have hψ_meas (p : Bool) : Measurable (apeInfluence (witF_P p) (condScore (witP_P p))
      (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p))) := by
    have heq : apeInfluence (witF_P p) (condScore (witP_P p))
        (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p)) =
        fun yxz ↦ WithLp.toLp 2
          (fun _ : Unit ↦ (yxz.1 - witSlope p * yxz.2.1 ()) * yxz.2.1 ()) := by
      ext yxz j; cases j
      rw [apeInfluence_apply_coord, wit_condGrad_fP p, wit_condScore_pP p, hθ_eq p]
      simp only [witF_P]; ring
    rw [heq]
    exact (MeasurableEquiv.toLp 2 (Unit → ℝ)).measurable.comp
      (Measurable.of_eval fun _ ↦ by fun_prop)
  have hSigma_eq (p : Bool) : apeEfficiencyCov ((witP p).map (witObs p 0))
      (apeInfluence (witF_P p) (condScore (witP_P p))
        (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p))) = 1 := by
    ext a b; cases a; cases b
    rw [apeEfficiencyCov_apply, hθ_eq p, wit_map_obs0 p]
    have hψ_rew (yxz : ℝ × EuclideanSpace ℝ Unit × Unit) :
        apeInfluence (witF_P p) (condScore (witP_P p))
          (WithLp.toLp 2 fun _ : Unit ↦ witSlope p) yxz () =
        (yxz.1 - witSlope p * yxz.2.1 ()) * yxz.2.1 () := by
      rw [apeInfluence_apply_coord, wit_condGrad_fP p, wit_condScore_pP p]
      simp only [witF_P]; ring
    simp_rw [hψ_rew]
    rw [integral_map (measurable_witObsMap p).aemeasurable (by fun_prop)]
    simp_rw [show ∀ xe : ℝ × ℝ,
        ((witObsMap p xe).1 - witSlope p * (witObsMap p xe).2.1 ()) * (witObsMap p xe).2.1 () *
        (((witObsMap p xe).1 - witSlope p * (witObsMap p xe).2.1 ()) * (witObsMap p xe).2.1 ()) =
        xe.1 ^ 2 * xe.2 ^ 2 from fun xe ↦ by simp only [witObsMap, PiLp.toLp_apply]; ring]
    have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ y ^ 2)
    rw [witBase, h, integral_gauss_pow2, mul_one]; rfl
  have hSigma_lo (p : Bool) (x : EuclideanSpace ℝ Unit) :
      (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤
        ⟪x, (apeEfficiencyCov ((witP p).map (witObs p 0))
          (apeInfluence (witF_P p) (condScore (witP_P p))
            (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p)))).toEuclideanLin x⟫ := by
    have hone : Matrix.toEuclideanLin (1 : Matrix Unit Unit ℝ) x = x := by
      ext i; cases i; simp [Matrix.toEuclideanLin]
    rw [hSigma_eq p, hone, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg ‖x‖]
  have hψ_norm4 (p : Bool) (xe : ℝ × ℝ) :
      ‖apeInfluence (witF_P p) (condScore (witP_P p))
        (WithLp.toLp 2 fun _ : Unit ↦ witSlope p) (witObsMap p xe)‖ ^ (2 + (2 : ℝ)) =
      xe.1 ^ 4 * xe.2 ^ 4 := by
    rw [← hθ_eq p, hψ_eval p, EuclideanSpace.norm_eq]
    simp only [Fintype.univ_punit, Finset.sum_singleton, Real.norm_eq_abs, sq_abs,
      show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast, mul_pow]
    rw [show (Real.sqrt (xe.2 ^ 2 * xe.1 ^ 2)) ^ 4 = ((Real.sqrt (xe.2 ^ 2 * xe.1 ^ 2)) ^ 2) ^ 2 by
      ring, Real.sq_sqrt (by positivity)]
    ring
  have hmom_int (p : Bool) : Integrable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
      ‖apeInfluence (witF_P p) (condScore (witP_P p))
        (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p)) yxz‖ ^ (2 + (2 : ℝ)))
      ((witP p).map (witObs p 0)) := by
    have hmeas4 : AEStronglyMeasurable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
        ‖apeInfluence (witF_P p) (condScore (witP_P p))
          (WithLp.toLp 2 fun _ : Unit ↦ witSlope p) yxz‖ ^ (2 + (2 : ℝ)))
        (witBase.map (witObsMap p)) := by
      rw [← hθ_eq p]
      exact ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))).measurable.comp
        (hψ_meas p)).aestronglyMeasurable
    rw [hθ_eq p, wit_map_obs0 p,
      integrable_map_measure hmeas4 (measurable_witObsMap p).aemeasurable]
    change Integrable (fun xe : ℝ × ℝ ↦ ‖apeInfluence (witF_P p) (condScore (witP_P p))
        (WithLp.toLp 2 fun _ : Unit ↦ witSlope p) (witObsMap p xe)‖ ^ (2 + (2 : ℝ))) witBase
    simp_rw [hψ_norm4 p]
    exact (integrable_gauss_pow 4).mul_prod (integrable_gauss_pow 4)
  have hmom_le (p : Bool) : ∫ yxz : ℝ × EuclideanSpace ℝ Unit × Unit,
      ‖apeInfluence (witF_P p) (condScore (witP_P p))
        (avgPartialEffect ((witP p).map (witObs p 0)) (witF_P p)) yxz‖ ^ (2 + (2 : ℝ))
      ∂((witP p).map (witObs p 0)) ≤ 10 := by
    have hmeas4 : AEStronglyMeasurable (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
        ‖apeInfluence (witF_P p) (condScore (witP_P p))
          (WithLp.toLp 2 fun _ : Unit ↦ witSlope p) yxz‖ ^ (2 + (2 : ℝ)))
        (witBase.map (witObsMap p)) := by
      rw [← hθ_eq p]
      exact ((continuous_norm.rpow_const (fun _ ↦ Or.inr (by norm_num))).measurable.comp
        (hψ_meas p)).aestronglyMeasurable
    rw [hθ_eq p, wit_map_obs0 p, integral_map (measurable_witObsMap p).aemeasurable hmeas4]
    simp_rw [hψ_norm4 p]
    have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (f := fun x : ℝ ↦ x ^ 4) (g := fun y : ℝ ↦ y ^ 4)
    rw [witBase, h, integral_gauss_pow4]; norm_num
  have hbHat_meas (n : ℕ) (k : Fin 2) : Measurable (witBHat n k) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (measurable_fst.comp (measurable_pi_apply i)).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i))))
  have hμHat_meas (n : ℕ) (k : Fin 2) : Measurable (witMuHat n k) := by
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_)
    exact (EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply i)))
  have hfHat_aem (p : Bool) (n : ℕ) (k : Fin 2) : AEMeasurable
      (fun p' : (↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) ×
          (EuclideanSpace ℝ Unit × Unit) ↦ witFHatModel p n k p'.1 p'.2.1 p'.2.2)
      (((witP p).map (fun ω ↦ (Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))).prod
        (((witP p).map (witObs p 0)).map Prod.snd)) :=
    (((hbHat_meas n k).comp measurable_fst).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
        (measurable_fst.comp measurable_snd))).aemeasurable
  have hgrad_fHat_aem (p : Bool) (n : ℕ) (k : Fin 2) (j : Unit) : AEMeasurable
      (fun p' : (↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) ×
          (EuclideanSpace ℝ Unit × Unit) ↦ condGrad (witFHatModel p n k p'.1) p'.2.1 p'.2.2 j)
      (((witP p).map (fun ω ↦ (Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))).prod
        (((witP p).map (witObs p 0)).map Prod.snd)) := by
    cases j
    simp_rw [wit_condGrad_fHat p n k]
    exact ((hbHat_meas n k).comp measurable_fst).aemeasurable
  have hrhoHat_aem (p : Bool) (n : ℕ) (k : Fin 2) (j : Unit) : AEMeasurable
      (fun p' : (↥(Finset.range n \ witI n k) → ℝ × EuclideanSpace ℝ Unit × Unit) ×
          (EuclideanSpace ℝ Unit × Unit) ↦ witRhoHatModel p n k p'.1 p'.2.1 p'.2.2 j)
      (((witP p).map (fun ω ↦ (Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))).prod
        (((witP p).map (witObs p 0)).map Prod.snd)) := by
    cases j
    exact ((((EuclideanSpace.proj (𝕜 := ℝ) ()).continuous.measurable.comp
      (measurable_fst.comp measurable_snd)).sub ((hμHat_meas n k).comp measurable_fst)).neg
      ).aemeasurable
  have hfHat_diff (p : Bool) (n : ℕ) (k : Fin 2) (j : Unit) :
      ∀ᵐ d ∂((witP p).map (fun ω ↦ (Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))),
        ∀ᵐ z ∂(P_Z p), ∀ x : EuclideanSpace ℝ Unit,
          Differentiable ℝ (fun t : ℝ ↦ witFHatModel p n k d (coordUpdate x j t) z) :=
    .of_forall fun d ↦ .of_forall fun _ x ↦ by
      cases j
      have hfn : (fun t : ℝ ↦ witFHatModel p n k d (coordUpdate x () t) ()) =
          fun t ↦ witBHat n k d * t := funext fun t ↦ by simp [witFHatModel]
      rw [hfn]; exact differentiable_id.const_mul _
  have hAf_eq (p : Bool) (n : ℕ) (k : Fin 2) (d) :
      apeErrorA_f ((witP p).map (witObs p 0)) (witF_P p) (witFHatModel p n k d) =
        ENNReal.ofReal ((witSlope p - witBHat n k d) ^ 2) := by
    rw [apeErrorA_f_def, wit_map_obs0 p,
      lintegral_map (by dsimp only [witF_P, witFHatModel]; fun_prop) (measurable_witObsMap p)]
    have hfn : (fun xe : ℝ × ℝ ↦ ENNReal.ofReal
        ((witF_P p (witObsMap p xe).2.1 (witObsMap p xe).2.2 -
          witFHatModel p n k d (witObsMap p xe).2.1 (witObsMap p xe).2.2) ^ 2)) =
        fun xe ↦ ENNReal.ofReal ((witSlope p - witBHat n k d) ^ 2) * ENNReal.ofReal (xe.1 ^ 2) :=
      funext fun xe ↦ by
        rw [← ENNReal.ofReal_mul (sq_nonneg _)]
        congr 1; simp [witObsMap, witF_P, witFHatModel]; ring
    rw [hfn, lintegral_const_mul _ (measurable_fst.pow_const 2).ennreal_ofReal]
    have hlint1 : ∫⁻ xe : ℝ × ℝ, ENNReal.ofReal (xe.1 ^ 2) ∂witBase = ENNReal.ofReal 1 := by
      rw [witBase, ← ofReal_integral_eq_lintegral_ofReal
        ((integrable_gauss_pow 2).comp_fst (gaussianReal 0 1)) (.of_forall fun _ ↦ sq_nonneg _)]
      have h := MeasureTheory.integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
        (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
      simp only [mul_one, integral_const, probReal_univ, one_smul, integral_gauss_pow2] at h
      rw [h]
    rw [hlint1, ENNReal.ofReal_one, mul_one]
  have hArho_eq (p : Bool) (n : ℕ) (k : Fin 2) (d) :
      apeErrorA_rho ((witP p).map (witObs p 0)) (condScore (witP_P p)) (witRhoHatModel p n k d) =
        ENNReal.ofReal ((witMuHat n k d) ^ 2) := by
    rw [apeErrorA_rho_def, wit_map_obs0 p, Fintype.univ_punit, Finset.sup_singleton]
    have hnorm (yxz : ℝ × EuclideanSpace ℝ Unit × Unit) :
        (condScore (witP_P p) yxz.2.1 yxz.2.2 () - witRhoHatModel p n k d yxz.2.1 yxz.2.2 ()) ^ 2 =
          (witMuHat n k d) ^ 2 := by
      simp only [wit_condScore_pP p, witRhoHatModel]; ring
    simp_rw [hnorm, lintegral_const]
    have hprob : (witBase.map (witObsMap p)) univ = 1 := by
      rw [Measure.map_apply (measurable_witObsMap p) .univ, Set.preimage_univ, measure_univ]
    rw [hprob, mul_one]
  have hEf_eq (p : Bool) (n : ℕ) (k : Fin 2) (d) :
      apeErrorE_f ((witP p).map (witObs p 0)) (witF_P p) (witFHatModel p n k d)
        (condScore (witP_P p)) =
        ENNReal.ofReal (2 * (witSlope p - witBHat n k d) ^ 2) := by
    rw [apeErrorE_f_def, wit_map_obs0 p, Fintype.univ_punit, Finset.sup_singleton]
    have hnorm (yxz : ℝ × EuclideanSpace ℝ Unit × Unit) :
        (condGrad (witF_P p) yxz.2.1 yxz.2.2 () -
            condGrad (witFHatModel p n k d) yxz.2.1 yxz.2.2 () +
          condScore (witP_P p) yxz.2.1 yxz.2.2 () *
            (witF_P p yxz.2.1 yxz.2.2 - witFHatModel p n k d yxz.2.1 yxz.2.2)) ^ 2 =
        (witSlope p - witBHat n k d) ^ 2 * (yxz.2.1 () ^ 2 - 1) ^ 2 := by
      simp only [wit_condGrad_fP p, wit_condGrad_fHat p, wit_condScore_pP p, witF_P, witFHatModel]
      ring
    simp_rw [hnorm]
    rw [lintegral_map (by fun_prop) (measurable_witObsMap p)]
    have hfn : (fun xe : ℝ × ℝ ↦ ENNReal.ofReal
        ((witSlope p - witBHat n k d) ^ 2 * ((witObsMap p xe).2.1 () ^ 2 - 1) ^ 2)) =
        fun xe ↦ ENNReal.ofReal ((witSlope p - witBHat n k d) ^ 2) *
          ENNReal.ofReal ((xe.1 ^ 2 - 1) ^ 2) := funext fun xe ↦ by
      rw [← ENNReal.ofReal_mul (sq_nonneg _)]; rfl
    rw [hfn, lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal wit_integrable_sq_sub_one
        (.of_forall fun _ ↦ sq_nonneg _),
      wit_integral_sq_sub_one, ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  have hvar_ae (p : Bool) :
      condResidualVar ((witP p).map (witObs p 0)) (witF_P p) =ᵐ[(witP p).map (witObs p 0)]
        fun _ ↦ (1 : ℝ) := by
    set μ := (witP p).map (witObs p 0)
    have hμ_prob : IsProbabilityMeasure μ :=
      ⟨by rw [Measure.map_apply (hobs_meas p 0) .univ, Set.preimage_univ, measure_univ]⟩
    have hm_le : MeasurableSpace.comap
        (Prod.snd : ℝ × EuclideanSpace ℝ Unit × Unit → EuclideanSpace ℝ Unit × Unit)
        inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × EuclideanSpace ℝ Unit × Unit)) :=
      measurable_snd.comap_le
    rw [condResidualVar_def]
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le (hξ_sq p)
      (fun s _ _ ↦ (integrable_const (1 : ℝ)).integrableOn)
      (fun s hs _ ↦ ?_) stronglyMeasurable_const.aestronglyMeasurable).symm
    rcases hs with ⟨t, ht, rfl⟩
    have hpre : (witObsMap p) ⁻¹' (Prod.snd ⁻¹' t) =
        ((fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) ⁻¹' t) ×ˢ univ := by
      ext xe; simp [witObsMap]
    have hLHS : ∫ yxz in Prod.snd ⁻¹' t, (yxz.1 - witF_P p yxz.2.1 yxz.2.2) ^ 2 ∂μ =
        ((gaussianReal 0 1).real
          ((fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) ⁻¹' t)) := by
      rw [show μ = witBase.map (witObsMap p) from wit_map_obs0 p,
        setIntegral_map (ht.preimage measurable_snd) (by dsimp only [witF_P]; fun_prop)
          (measurable_witObsMap p).aemeasurable, hpre]
      simp_rw [show ∀ xe : ℝ × ℝ,
          ((witObsMap p xe).1 - witF_P p (witObsMap p xe).2.1 (witObsMap p xe).2.2) ^ 2 =
          (1 : ℝ) * xe.2 ^ 2 from fun xe ↦ by simp [witObsMap, witF_P]]
      rw [witBase, setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun e : ℝ ↦ e ^ 2)]
      simp [integral_gauss_pow2]
    have hRHS : ∫ _yxz in Prod.snd ⁻¹' t, (1 : ℝ) ∂μ =
        ((gaussianReal 0 1).real
          ((fun x : ℝ ↦ (WithLp.toLp (2 : ℝ≥0∞) (fun _ : Unit ↦ x), ())) ⁻¹' t)) := by
      rw [show μ = witBase.map (witObsMap p) from wit_map_obs0 p,
        setIntegral_map (ht.preimage measurable_snd) stronglyMeasurable_const.aestronglyMeasurable
          (measurable_witObsMap p).aemeasurable, hpre]
      have h1 : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) * (1 : ℝ) := funext fun _ ↦ by ring
      rw [h1, witBase, setIntegral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun _ : ℝ ↦ (1 : ℝ))]
      simp
    linarith
  have hErho_eq (p : Bool) (n : ℕ) (k : Fin 2) (d) :
      apeErrorE_rho ((witP p).map (witObs p 0)) (witF_P p) (condScore (witP_P p))
        (witRhoHatModel p n k d) = ENNReal.ofReal ((witMuHat n k d) ^ 2) := by
    rw [apeErrorE_rho_def, Fintype.univ_punit, Finset.sup_singleton]
    have hae : (fun yxz : ℝ × EuclideanSpace ℝ Unit × Unit ↦
        ENNReal.ofReal ((condScore (witP_P p) yxz.2.1 yxz.2.2 () -
          witRhoHatModel p n k d yxz.2.1 yxz.2.2 ()) ^ 2 *
          condResidualVar ((witP p).map (witObs p 0)) (witF_P p) yxz)) =ᵐ[(witP p).map (witObs p 0)]
        fun _ ↦ ENNReal.ofReal ((witMuHat n k d) ^ 2) := by
      filter_upwards [hvar_ae p] with yxz hyxz
      rw [hyxz, wit_condScore_pP p]
      simp only [witRhoHatModel, mul_one]; congr 1; ring
    rw [lintegral_congr_ae hae, lintegral_const]
    have hprob : ((witP p).map (witObs p 0)) univ = 1 := by
      rw [wit_map_obs0 p, Measure.map_apply (measurable_witObsMap p) .univ, Set.preimage_univ,
        measure_univ]
    rw [hprob, mul_one]
  have hAf_o (k : Fin 2) : IsLittleOUniformENNReal witP
      (fun p n ω ↦ apeErrorA_f ((witP p).map (witObs p 0)) (witF_P p)
        (witFHatModel p n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)))) := by
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (54 / (ε * δ))
    refine ⟨max N 2, fun n hn p ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp_rw [hAf_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le,
      show ∀ x : ℝ, (witSlope p - x) ^ 2 = (x - witSlope p) ^ 2 from fun _ ↦ by ring]
    refine (wit_markov_sq hε (wit_hb_int p n k) (wit_hb_mse p hn2 k)).trans_lt ?_
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hgt : 54 / (ε * δ) < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast (le_max_left N 2).trans hn)
    rw [div_lt_iff₀ (by positivity)] at hgt; linarith
  have hAf_O (k : Fin 2) : IsBigOUniformENNReal witP
      (fun p n ω ↦ apeErrorA_f ((witP p).map (witObs p 0)) (witF_P p)
        (witFHatModel p n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)))) :=
    (hAf_o k).isBigOUniformENNReal
  have hE_f (k : Fin 2) : IsLittleOUniformENNReal witP
      (fun p n ω ↦ apeErrorE_f ((witP p).map (witObs p 0)) (witF_P p)
        (witFHatModel p n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)))
        (condScore (witP_P p))) := by
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    have hAf_o' := (isLittleOUniformENNReal_iff witP _).mp (hAf_o k)
    obtain ⟨N, hN⟩ := hAf_o' (ε / 2) (by positivity) δ hδ
    refine ⟨N, fun n hn p ↦ (measureReal_mono ?_).trans_lt (hN n hn p)⟩
    intro ω hω
    simp only [Set.mem_ofPred_eq, hAf_eq, hEf_eq] at hω ⊢
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le] at hω
    rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (half_pos hε).le]
    linarith
  have hE_ρ (k : Fin 2) : IsLittleOUniformENNReal witP
      (fun p n ω ↦ apeErrorE_rho ((witP p).map (witObs p 0)) (witF_P p) (condScore (witP_P p))
        (witRhoHatModel p n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)))) := by
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (3 / (ε * δ))
    refine ⟨max N 2, fun n hn p ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    simp_rw [hErho_eq, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le]
    refine (wit_markov_sq hε (wit_hmu_int p n k) (wit_hmu_mse p hn2 k)).trans_lt ?_
    rw [div_div, div_lt_iff₀ (by positivity)]
    have hgt : 3 / (ε * δ) < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast (le_max_left N 2).trans hn)
    rw [div_lt_iff₀ (by positivity)] at hgt; linarith
  have hA_prod (k : Fin 2) : IsLittleOUniformENNReal witP
      (fun p n ω ↦ (n : ℝ≥0∞) *
        apeErrorA_f ((witP p).map (witObs p 0)) (witF_P p)
          (witFHatModel p n k ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω))) *
        apeErrorA_rho ((witP p).map (witObs p 0)) (condScore (witP_P p))
          (witRhoHatModel p n k
            ((Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)))) := by
    rw [isLittleOUniformENNReal_iff]
    intro ε hε δ hδ
    let M : ℝ := 108 / δ + 1
    have hM : 0 < M := by dsimp [M]; positivity
    obtain ⟨N, hN⟩ := exists_nat_gt (6 * M / (ε * δ))
    refine ⟨max N 2, fun n hn p ↦ ?_⟩
    have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    let D (ω : ℕ → ℝ × ℝ) := (Finset.range n \ witI n k).restrict (fun i ↦ witObs p i ω)
    have hsub : {ω | ENNReal.ofReal ε < (n : ℝ≥0∞) *
          apeErrorA_f ((witP p).map (witObs p 0)) (witF_P p) (witFHatModel p n k (D ω)) *
          apeErrorA_rho ((witP p).map (witObs p 0)) (condScore (witP_P p))
            (witRhoHatModel p n k (D ω))} ⊆
        {ω | M / (n : ℝ) < (witBHat n k (D ω) - witSlope p) ^ 2} ∪
          {ω | ε / M < (witMuHat n k (D ω)) ^ 2} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, hAf_eq, hArho_eq] at hω
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        ← ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le] at hω
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hnot
      have hprod : (n : ℝ) * (witSlope p - witBHat n k (D ω)) ^ 2 *
          (witMuHat n k (D ω)) ^ 2 ≤ ε := by
        rw [show (witSlope p - witBHat n k (D ω)) ^ 2 =
            (witBHat n k (D ω) - witSlope p) ^ 2 by ring]
        calc (n : ℝ) * (witBHat n k (D ω) - witSlope p) ^ 2 * (witMuHat n k (D ω)) ^ 2
            ≤ (n : ℝ) * (M / (n : ℝ)) * (ε / M) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hnot.1 hn_pos.le) hnot.2 (sq_nonneg _)
                (by positivity)
          _ = ε := by field_simp [hn_pos.ne', hM.ne']
      linarith
    have h1 : (witP p).real {ω | M / (n : ℝ) < (witBHat n k (D ω) - witSlope p) ^ 2} < δ / 2 := by
      refine (wit_markov_sq (by positivity) (wit_hb_int p n k) (wit_hb_mse p hn2 k)).trans_lt ?_
      rw [div_div_div_cancel_right₀ hn_pos.ne', div_lt_iff₀ hM]
      dsimp [M]; field_simp [hδ.ne']; nlinarith
    have h2 : (witP p).real {ω | ε / M < (witMuHat n k (D ω)) ^ 2} < δ / 2 := by
      refine (wit_markov_sq (by positivity) (wit_hmu_int p n k) (wit_hmu_mse p hn2 k)).trans_lt ?_
      have hgt : 6 * M / (ε * δ) < (n : ℝ) :=
        hN.trans_le (by exact_mod_cast (le_max_left N 2).trans hn)
      rw [div_lt_iff₀ (by positivity)] at hgt
      rw [div_div, div_lt_iff₀ (by positivity)]
      field_simp [hM.ne']; nlinarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans_lt (by linarith)
  have hclt := ape_clt_uniform_of_crossFit (P_Z := P_Z) witI_cover witI_disj hobs_meas hobs_indep
    hobs_ident hY_int hξ_sq hfP_ce hXZ hp_aem hfP_aem hp_cond hfP_diff hgrad_int
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 2)
    hSigma_lo hmom_int hmom_le witFHatModel witRhoHatModel hfHat_aem hgrad_fHat_aem hrhoHat_aem
    hfHat_diff hAf_O hA_prod hE_f hE_ρ
  refine ⟨witI_cover, witI_disj, ?_, ?_, hclt⟩
  · dsimp only; rw [hθ_eq false]; rfl
  · dsimp only; rw [hθ_eq true]; rfl

end Papers.arxiv_2308_09207
