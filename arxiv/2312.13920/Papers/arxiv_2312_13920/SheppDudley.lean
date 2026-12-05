module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Sobolev.DifferenceQuotient
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Independence.InfinitePi

/-!
# Shepp's Theorem and Dudley's Theorem for Translated Product Measures

This module formalizes the translation of a measure on an additive group and the two criteria in
Section 6.4 of Grivaux, Matheron, and Menet (`arXiv:2312.13920`) for non-orthogonality of infinite
product probability measures on `ℕ → ℝ` under coordinatewise translation:

1. **Shepp's theorem**: if `μ` is any Borel probability measure on `ℝ` and the product measure
   `⊗_{n ≥ 0} μ` is not mutually singular with its translate by `α : ℕ → ℝ`, then
   `∑_{n ≥ 0} (α n)^2 < ∞`.
2. **Dudley's theorem**: if `μ` and `μ'` are Borel probability measures on `ℝ` with finite second
   moments and `⊗_{n ≥ 0} μ` is not mutually singular with the translate of `⊗_{n ≥ 0} μ'` by
   `α : ℕ → ℝ`, then `∑_{n ≥ 0} (α n - c)^2 < ∞` for `c = ∫ x, x ∂μ' - ∫ x, x ∂μ`.

## Main declarations

* `translateMeasure`: the translate `m_a := m.map (fun x ↦ x - a)` satisfying
  `m_a(A) = m(A + a)` on measurable sets.
* `translateMeasure_infinitePi`: coordinatewise factorization of `translateMeasure` on
  `Measure.infinitePi`.
* `not_mutuallySingular_translateMeasure_iff`: invariance of non-singularity under simultaneous
  translation.
* `summable_sub_integral_sq_of_not_mutuallySingular_translate_infinitePi` and
  `exists_summable_sub_sq_of_not_mutuallySingular_translate_infinitePi`: Dudley's second-moment
  criterion.
* `summable_sq_of_not_mutuallySingular_translate_infinitePi`: Shepp's theorem without moment
  assumptions.

## Source correspondence

* Section 6.4 (`arXiv:2312.13920v1`), translation definition `m_α(A) := m(A + α)` —
  `translateMeasure`, `translateMeasure_apply`.
* Section 6.4, `\label{known}` (1) —
  `summable_sq_of_not_mutuallySingular_translate_infinitePi`.
* Section 6.4, `\label{known}` (2) —
  `exists_summable_sub_sq_of_not_mutuallySingular_translate_infinitePi`.

## Formalization notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Distributions ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2312_13920

/-! ### Translation of measures on additive groups -/

section TranslateMeasure

variable {α : Type*} [AddGroup α] [MeasurableSpace α]

/-- The translate `m_a` of a measure `m` on an additive group by `a`, defined as the pushforward
`m.map (fun x ↦ x - a)` so that `m_a(A) = m(A + a)` on measurable sets `A`. -/
noncomputable def translateMeasure (m : Measure α) (a : α) : Measure α :=
  m.map (fun x ↦ x - a)

theorem translateMeasure_def (m : Measure α) (a : α) :
    translateMeasure m a = m.map (fun x ↦ x - a) := by rfl

theorem translateMeasure_apply [MeasurableAdd α] (m : Measure α) (a : α) {A : Set α}
    (hA : MeasurableSet A) :
    translateMeasure m a A = m ((· + a) '' A) := by
  rw [translateMeasure_def, Measure.map_apply (measurable_sub_const' a) hA]
  congr 1; ext x; simp only [mem_preimage, mem_image]
  exact ⟨fun hx ↦ ⟨x - a, hx, sub_add_cancel x a⟩,
    fun ⟨y, hy, hya⟩ ↦ hya ▸ (add_sub_cancel_right y a).symm ▸ hy⟩

/-- Translating a probability measure produces a probability measure. -/
instance instIsProbabilityMeasureTranslateMeasure (m : Measure α)
    [IsProbabilityMeasure m] (a : α) : IsProbabilityMeasure (translateMeasure m a) := by
  rw [translateMeasure_def]; infer_instance

@[simp]
theorem translateMeasure_zero (m : Measure α) : translateMeasure m 0 = m := by
  simp [translateMeasure_def]

private def translateMeasurableEquiv [MeasurableAdd α] (a : α) : α ≃ᵐ α where
  toFun x := x - a
  invFun x := x + a
  left_inv x := sub_add_cancel x a
  right_inv x := add_sub_cancel_right x a
  measurable_toFun := measurable_sub_const' a
  measurable_invFun := measurable_add_const a

@[simp]
theorem mutuallySingular_translateMeasure_iff [MeasurableAdd α] (m₁ m₂ : Measure α) (a : α) :
    translateMeasure m₁ a ⟂ₘ translateMeasure m₂ a ↔ m₁ ⟂ₘ m₂ := by
  let e := translateMeasurableEquiv a
  have he (m : Measure α) : translateMeasure m a = m.map e := rfl
  rw [he m₁, he m₂]
  refine ⟨fun h ↦ ?_, e.measurableEmbedding.mutuallySingular_map⟩
  have h' := e.symm.measurableEmbedding.mutuallySingular_map h
  rwa [Measure.map_map e.symm.measurable e.measurable,
    Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id,
    Measure.map_id] at h'

theorem not_mutuallySingular_translateMeasure_iff [MeasurableAdd α] (m₁ m₂ : Measure α) (a : α) :
    ¬ (m₁ ⟂ₘ m₂) ↔ ¬ (translateMeasure m₁ a ⟂ₘ translateMeasure m₂ a) :=
  (mutuallySingular_translateMeasure_iff m₁ m₂ a).not.symm

end TranslateMeasure

section TranslateMeasureComm

variable {α : Type*} [AddCommGroup α] [MeasurableSpace α] [MeasurableAdd α]

@[simp]
theorem translateMeasure_add (m : Measure α) (a b : α) :
    translateMeasure (translateMeasure m a) b = translateMeasure m (a + b) := by
  rw [translateMeasure_def, translateMeasure_def, translateMeasure_def,
    Measure.map_map (measurable_sub_const' b) (measurable_sub_const' a)]
  congr 1; ext x; exact sub_sub x a b

end TranslateMeasureComm

/-- Translating an infinite product probability measure by a sequence `α` is the infinite product
of the coordinatewise translated marginals. -/
theorem translateMeasure_infinitePi {ι : Type*} {X : ι → Type*} [∀ i, AddGroup (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableAdd (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (α : ∀ i, X i) :
    translateMeasure (Measure.infinitePi μ) α =
      Measure.infinitePi (fun i ↦ translateMeasure (μ i) (α i)) :=
  Measure.infinitePi_map_pi μ fun i ↦ measurable_sub_const' (α i)

/-! ### Dudley's theorem for measures with finite second moment -/

private lemma exists_seq_summable_sq_not_summable_mul {α : ℕ → ℝ}
    (hα : ¬ Summable (fun n ↦ (α n) ^ 2)) :
    ∃ β : ℕ → ℝ, Summable (fun n ↦ (β n) ^ 2) ∧ (∀ n, 0 ≤ β n * α n) ∧
      ¬ Summable (fun n ↦ β n * α n) := by
  let B : ℕ → ℝ := fun n ↦ 1 + ∑ k ∈ Finset.range n, (α k) ^ 2
  have hB_pos : ∀ n, 0 < B n := fun n ↦
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hB_mono : Monotone B := fun _ _ hmn ↦ by dsimp only [B]; gcongr
  have hB_succ : ∀ n, B (n + 1) = B n + (α n) ^ 2 := fun n ↦ by
    simp [B, Finset.sum_range_succ, add_assoc]
  let β : ℕ → ℝ := fun n ↦ α n / B (n + 1)
  have hβα_nn : ∀ n, 0 ≤ β n * α n := fun n ↦ by
    dsimp only [β]; rw [div_mul_eq_mul_div, ← sq]; exact div_nonneg (sq_nonneg _) (hB_pos _).le
  refine ⟨β, ?_, hβα_nn, ?_⟩
  · have hle : ∀ n, (β n) ^ 2 ≤ (B n)⁻¹ - (B (n + 1))⁻¹ := fun n ↦ by
      have h1 := hB_pos n; have h2 := hB_pos (n + 1)
      have hprod : B n * B (n + 1) ≤ (B (n + 1)) ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (hB_mono (Nat.le_succ n)) h2.le
      calc (β n) ^ 2 = (α n) ^ 2 / (B (n + 1)) ^ 2 := div_pow (α n) (B (n + 1)) 2
        _ ≤ (α n) ^ 2 / (B n * B (n + 1)) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos h1 h2) hprod
        _ = (B (n + 1) - B n) / (B n * B (n + 1)) := by rw [hB_succ n, add_sub_cancel_left]
        _ = (B n)⁻¹ - (B (n + 1))⁻¹ := by have := h1.ne'; have := h2.ne'; field_simp
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := 1) fun N ↦ ?_
    calc ∑ n ∈ Finset.range N, (β n) ^ 2
        ≤ ∑ n ∈ Finset.range N, ((B n)⁻¹ - (B (n + 1))⁻¹) := Finset.sum_le_sum fun n _ ↦ hle n
      _ = (B 0)⁻¹ - (B N)⁻¹ := Finset.sum_range_sub' (fun n ↦ (B n)⁻¹) N
      _ ≤ 1 := by
          have hB0 : B 0 = 1 := by simp [B]
          rw [hB0, inv_one]; linarith [inv_nonneg.2 (hB_pos N).le]
  · intro hsum; apply hα
    obtain ⟨M, hM⟩ := (NormedAddCommGroup.cauchySeq_iff.1 (summable_iff_cauchySeq_finset.1 hsum))
      (1 / 2 : ℝ) (by norm_num)
    let K := M.sup id + 1
    have hBound : ∀ N, K ≤ N → B N ≤ 2 * B K := fun N hKN ↦ by
      have hMK : M ≤ Finset.range K := fun x hx ↦
        Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
      have hdiff := hM (Finset.range K) hMK (Finset.range N) (hMK.trans (Finset.range_mono hKN))
      rw [neg_add_eq_sub, ← Finset.sum_Ico_eq_sub _ hKN, Real.norm_eq_abs,
        abs_of_nonneg (Finset.sum_nonneg fun n _ ↦ hβα_nn n)] at hdiff
      have hstep : (B N - B K) / B N ≤ ∑ n ∈ Finset.Ico K N, β n * α n := by
        have htel : B N - B K = ∑ n ∈ Finset.Ico K N, (α n) ^ 2 := by
          dsimp only [B]; rw [add_sub_add_left_eq_sub, Finset.sum_Ico_eq_sub _ hKN]
        rw [htel, Finset.sum_div]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        dsimp only [β]; rw [div_mul_eq_mul_div, ← sq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (hB_pos (n + 1))
          (hB_mono (Finset.mem_Ico.1 hn).2)
      have hBN := hB_pos N
      have hmul := mul_le_mul_of_nonneg_right (hstep.trans hdiff.le)
        (by positivity : (0 : ℝ) ≤ 2 * B N)
      have hsimp : (B N - B K) / B N * (2 * B N) = 2 * (B N - B K) := by
        have := hBN.ne'; field_simp
      linarith
    refine summable_of_sum_range_le (fun _ ↦ sq_nonneg _) (c := 2 * B K) fun N ↦ ?_
    have hsum_le : ∑ k ∈ Finset.range N, (α k) ^ 2 ≤ B N := by dsimp only [B]; linarith
    rcases le_or_gt K N with hKN | hNK
    · exact hsum_le.trans (hBound N hKN)
    · exact hsum_le.trans ((hB_mono hNK.le).trans (by linarith [hB_pos K]))

private lemma integrable_id_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ ↦ x ^ 2) μ) : Integrable (fun x : ℝ ↦ x) μ := by
  refine ((integrable_const (1 : ℝ)).add h2).mono' measurable_id.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]; nlinarith [sq_abs x, abs_nonneg x]

private lemma norm_sum_sq_of_pairwise_orthogonal {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ℕ → E} (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (s : Finset ℕ) : ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, norm_add_sq_real, ih, inner_sum,
      Finset.sum_eq_zero fun i hi ↦ horth a i (fun h ↦ ha (h ▸ hi)), mul_zero, add_zero]

private lemma cauchySeq_sum_range_of_pairwise_orthogonal {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {v : ℕ → E} (horth : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0)
    (hsum : Summable (fun n ↦ ‖v n‖ ^ 2)) :
    CauchySeq (fun N ↦ ∑ n ∈ Finset.range (N + 1), v n) := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨M, hM⟩ := (Metric.cauchySeq_iff.1 hsum.hasSum.tendsto_sum_nat.cauchySeq)
    (ε ^ 2) (sq_pos_of_pos hε)
  refine ⟨M, fun m hm n hn ↦ ?_⟩
  wlog hmn : m ≤ n generalizing m n
  · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
  rw [dist_comm, dist_eq_norm, (Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hmn)).symm]
  have hsq : ‖∑ k ∈ Finset.Ico (m + 1) (n + 1), v k‖ ^ 2 < ε ^ 2 := by
    rw [norm_sum_sq_of_pairwise_orthogonal horth]
    have hd := hM (n + 1) (Nat.le_succ_of_le hn) (m + 1) (Nat.le_succ_of_le hm)
    rwa [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ hmn),
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hd
  nlinarith [norm_nonneg (∑ k ∈ Finset.Ico (m + 1) (n + 1), v k)]

private lemma coord_memLp_two_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (n : ℕ) :
    MemLp (fun ω : ℕ → ℝ ↦ ω n) 2 (Measure.infinitePi (fun _ : ℕ ↦ μ)) :=
  ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).2 hμ).comp_measurePreserving
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μ) n)

private lemma coord_integral_sq_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ] (n : ℕ) :
    ∫ ω, (ω n) ^ 2 ∂Measure.infinitePi (fun _ : ℕ ↦ μ) = ∫ x, x ^ 2 ∂μ := by
  let m := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hmap : ∫ x, x ^ 2 ∂m.map (fun ω ↦ ω n) = ∫ ω, (ω n) ^ 2 ∂m :=
    integral_map (μ := m) (φ := fun ω ↦ ω n) (measurable_pi_apply n).aemeasurable
      (f := fun x : ℝ ↦ x ^ 2) (measurable_id.pow_const 2).aestronglyMeasurable
  rw [← hmap, Measure.infinitePi_map_eval]

private lemma coord_integral_mul_eq_zero_infinitePi {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hmean : ∫ x, x ∂μ = 0) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, ω i * ω j ∂Measure.infinitePi (fun _ : ℕ ↦ μ) = 0 := by
  let m := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hind : IndepFun (fun ω : ℕ → ℝ ↦ ω i) (fun ω : ℕ → ℝ ↦ ω j) m :=
    (iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ x ↦ x) fun _ ↦ measurable_id).indepFun
      hij
  have hi_int := (coord_memLp_two_infinitePi hμ i).integrable one_le_two
  have hj_int := (coord_memLp_two_infinitePi hμ j).integrable one_le_two
  rw [hind.integral_fun_mul_eq_mul_integral hi_int.aestronglyMeasurable hj_int.aestronglyMeasurable]
  have hmap : ∫ x, x ∂m.map (fun ω ↦ ω i) = ∫ ω, ω i ∂m :=
    integral_map (μ := m) (φ := fun ω ↦ ω i) (measurable_pi_apply i).aemeasurable
      (f := fun x : ℝ ↦ x) aestronglyMeasurable_id
  rw [← hmap, Measure.infinitePi_map_eval, hmean, zero_mul]

private lemma summable_sq_of_not_mutuallySingular_zero_mean
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hμ' : Integrable (fun x : ℝ ↦ x ^ 2) μ')
    (hmean : ∫ x, x ∂μ = 0) (hmean' : ∫ x, x ∂μ' = 0) {α : ℕ → ℝ}
    (h : ¬ (Measure.infinitePi (fun _ : ℕ ↦ μ) ⟂ₘ
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ')) α)) :
    Summable (fun n ↦ (α n) ^ 2) := by
  by_contra hα
  obtain ⟨β, hβ_sq, hβα_nonneg, hβα_div⟩ := exists_seq_summable_sq_not_summable_mul hα
  let m := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let m' := Measure.infinitePi (fun _ : ℕ ↦ μ')
  let τ : Measure (ℕ → ℝ) := m + m'
  have hmem : ∀ n, MemLp (fun ω : ℕ → ℝ ↦ β n * ω n) 2 τ := fun n ↦
    ((coord_memLp_two_infinitePi hμ n).add_measure
      (coord_memLp_two_infinitePi hμ' n)).const_mul (β n)
  let g : ℕ → Lp ℝ 2 τ := fun n ↦ (hmem n).toLp (fun ω ↦ β n * ω n)
  have horth : ∀ i j, i ≠ j → ⟪g i, g j⟫_ℝ = 0 := fun i j hij ↦ by
    rw [L2.inner_def]
    have hae : (fun ω ↦ ⟪(g i : (ℕ → ℝ) → ℝ) ω, (g j : (ℕ → ℝ) → ℝ) ω⟫_ℝ) =ᵐ[τ]
        fun ω ↦ (β i * β j) * (ω i * ω j) := by
      filter_upwards [(hmem i).coeFn_toLp, (hmem j).coeFn_toLp] with ω hi hj
      dsimp only [g]; rw [hi, hj]; simp only [RCLike.inner_apply, conj_trivial]; ring
    have hint_m : Integrable (fun ω : ℕ → ℝ ↦ ω i * ω j) m :=
      (coord_memLp_two_infinitePi hμ i).integrable_mul (coord_memLp_two_infinitePi hμ j)
    have hint_m' : Integrable (fun ω : ℕ → ℝ ↦ ω i * ω j) m' :=
      (coord_memLp_two_infinitePi hμ' i).integrable_mul (coord_memLp_two_infinitePi hμ' j)
    rw [integral_congr_ae hae, integral_const_mul, integral_add_measure hint_m hint_m',
      coord_integral_mul_eq_zero_infinitePi hμ hmean hij,
      coord_integral_mul_eq_zero_infinitePi hμ' hmean' hij, add_zero, mul_zero]
  have hnorm_sq : Summable (fun n ↦ ‖g n‖ ^ 2) := by
    let C := (∫ x, x ^ 2 ∂μ) + ∫ x, x ^ 2 ∂μ'
    have hgn : ∀ n, ‖g n‖ ^ 2 = (β n) ^ 2 * C := fun n ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have hae : (fun ω ↦ ⟪(g n : (ℕ → ℝ) → ℝ) ω, (g n : (ℕ → ℝ) → ℝ) ω⟫_ℝ) =ᵐ[τ]
          fun ω ↦ (β n) ^ 2 * (ω n) ^ 2 := by
        filter_upwards [(hmem n).coeFn_toLp] with ω hω
        dsimp only [g]; rw [hω]; simp only [RCLike.inner_apply, conj_trivial]; ring
      rw [integral_congr_ae hae, integral_const_mul,
        integral_add_measure (coord_memLp_two_infinitePi hμ n).integrable_sq
          (coord_memLp_two_infinitePi hμ' n).integrable_sq,
        coord_integral_sq_infinitePi n, coord_integral_sq_infinitePi n]
    simp_rw [hgn]; exact hβ_sq.mul_right C
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_sum_range_of_pairwise_orthogonal horth hnorm_sq)
  obtain ⟨ns, hns_mono, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hG).exists_seq_tendsto_ae
  let f : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ∑ n ∈ Finset.range (ns k + 1), β n * ω n
  have hf_coe : ∀ᵐ ω ∂τ, ∀ k,
      (∑ n ∈ Finset.range (ns k + 1), g n : Lp ℝ 2 τ) ω = f k ω := by
    rw [ae_all_iff]; intro k
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range (ns k + 1)) g,
      ae_all_iff.2 fun n ↦ (hmem n).coeFn_toLp] with ω hsum hpt
    rw [hsum]; exact Finset.sum_congr rfl fun n _ ↦ hpt n
  let E : Set (ℕ → ℝ) := {ω | ∃ l : ℝ, Tendsto (fun k ↦ f k ω) atTop (𝓝 l)}
  have hE_meas : MeasurableSet E := MeasureTheory.measurableSet_exists_tendsto fun k ↦ by
    dsimp only [f]; fun_prop
  have hτ_Ec : τ Eᶜ = 0 := mem_ae_iff.1 <| by
    filter_upwards [hns_ae, hf_coe] with ω hlim hcoe
    change ∃ l : ℝ, Tendsto (fun k ↦ f k ω) atTop (𝓝 l)
    exact ⟨G ω, hlim.congr fun k ↦ hcoe k⟩
  have hadd_Ec : m Eᶜ + m' Eᶜ = 0 := by
    simpa only [τ, FunLike.coe_add, Pi.add_apply] using hτ_Ec
  have hα_not_E : α ∉ E := by
    rintro ⟨l, hl⟩; apply hβα_div
    refine summable_of_sum_range_le hβα_nonneg (c := l) fun N ↦ ?_
    have hmono : Monotone (fun k ↦ f k α) := fun _ _ hij ↦
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ (hns_mono.monotone hij))) fun n _ _ ↦ hβα_nonneg n
    exact (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.le_succ_of_le (hns_mono.id_le N))) fun n _ _ ↦ hβα_nonneg n).trans
      (ge_of_tendsto hl (eventually_atTop.2 ⟨N, fun j hjk ↦ hmono hjk⟩))
  have htrans_E : translateMeasure m' α E = 0 := by
    rw [translateMeasure_def, Measure.map_apply (measurable_sub_const' α) hE_meas]
    refine measure_mono_null (t := Eᶜ) (fun ω hω hωE ↦ hα_not_E ?_) (add_eq_zero.1 hadd_Ec).2
    rcases hωE with ⟨l₁, hl₁⟩; rcases hω with ⟨l₂, hl₂⟩
    refine ⟨l₁ - l₂, (hl₁.sub hl₂).congr fun k ↦ ?_⟩
    dsimp only [f]; rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by simp only [Pi.sub_apply]; ring
  exact h ⟨Eᶜ, hE_meas.compl, (add_eq_zero.1 hadd_Ec).1, by simpa only [compl_compl] using htrans_E⟩

private lemma centered_sq_and_mean (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) :
    Integrable (fun x : ℝ ↦ x ^ 2) (translateMeasure μ (∫ x, x ∂μ)) ∧
      ∫ x, x ∂translateMeasure μ (∫ x, x ∂μ) = 0 := by
  let c := ∫ x, x ∂μ
  have hμ_id : Integrable (fun x : ℝ ↦ x) μ := integrable_id_of_integrable_sq hμ
  refine ⟨?_, ?_⟩
  · rw [translateMeasure_def, integrable_map_measure (by fun_prop) (by fun_prop)]
    change Integrable (fun x : ℝ ↦ (x - c) ^ 2) μ
    have heq : (fun x : ℝ ↦ (x - c) ^ 2) = fun x ↦ x ^ 2 - 2 * c * x + c ^ 2 := by ext x; ring
    rw [heq]; exact (hμ.sub (hμ_id.const_mul (2 * c))).add (integrable_const (c ^ 2))
  · rw [translateMeasure_def,
      integral_map (by fun_prop) (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable,
      integral_sub hμ_id (integrable_const c), integral_const, probReal_univ, one_smul]
    exact sub_self c

/-- Explicit centered form of Dudley's theorem: if `μ` and `μ'` are Borel probability measures on
`ℝ` with finite second moments and `⊗_{n ≥ 0} μ` is not mutually singular with the translate of
`⊗_{n ≥ 0} μ'` by `α : ℕ → ℝ`, then `∑_{n ≥ 0} (α n - (∫ x, x ∂μ' - ∫ x, x ∂μ))^2 < ∞`. -/
theorem summable_sub_integral_sq_of_not_mutuallySingular_translate_infinitePi
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hμ' : Integrable (fun x : ℝ ↦ x ^ 2) μ')
    {α : ℕ → ℝ}
    (h : ¬ (Measure.infinitePi (fun _ : ℕ ↦ μ) ⟂ₘ
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ')) α)) :
    Summable (fun n ↦ (α n - ((∫ x, x ∂μ') - ∫ x, x ∂μ)) ^ 2) := by
  set c := ∫ x, x ∂μ; set c' := ∫ x, x ∂μ'
  obtain ⟨hμ₀_sq, hμ₀_mean⟩ := centered_sq_and_mean μ hμ
  obtain ⟨hμ'₀_sq, hμ'₀_mean⟩ := centered_sq_and_mean μ' hμ'
  have hns : ¬ (Measure.infinitePi (fun _ : ℕ ↦ translateMeasure μ c) ⟂ₘ
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ translateMeasure μ' c'))
        (fun n ↦ α n - (c' - c))) := by
    have hm₀ := (translateMeasure_infinitePi (fun _ : ℕ ↦ μ) (fun _ ↦ c)).symm
    have hm'₀ : translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ translateMeasure μ' c'))
        (fun n ↦ α n - (c' - c)) =
        translateMeasure (translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ')) α)
          (fun _ ↦ c) := by
      rw [← translateMeasure_infinitePi (fun _ : ℕ ↦ μ') (fun _ ↦ c'), translateMeasure_add,
        translateMeasure_add]
      congr 1; ext n; simp only [Pi.add_apply]; ring
    rw [hm₀, hm'₀]; exact (not_mutuallySingular_translateMeasure_iff _ _ (fun _ ↦ c)).1 h
  exact summable_sq_of_not_mutuallySingular_zero_mean hμ₀_sq hμ'₀_sq hμ₀_mean hμ'₀_mean hns

/-- **Dudley's theorem** for translated product probability measures on `ℕ → ℝ`: if `μ` and `μ'`
are Borel probability measures on `ℝ` with finite second moments and `⊗_{n ≥ 0} μ` is not mutually
singular with the translate of `⊗_{n ≥ 0} μ'` by `α : ℕ → ℝ`, then there exists `c : ℝ` such that
`∑_{n ≥ 0} (α n - c)^2 < ∞`. -/
theorem exists_summable_sub_sq_of_not_mutuallySingular_translate_infinitePi
    {μ μ' : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hμ : Integrable (fun x : ℝ ↦ x ^ 2) μ) (hμ' : Integrable (fun x : ℝ ↦ x ^ 2) μ')
    {α : ℕ → ℝ}
    (h : ¬ (Measure.infinitePi (fun _ : ℕ ↦ μ) ⟂ₘ
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ')) α)) :
    ∃ c : ℝ, Summable (fun n ↦ (α n - c) ^ 2) :=
  ⟨(∫ x, x ∂μ') - ∫ x, x ∂μ,
    summable_sub_integral_sq_of_not_mutuallySingular_translate_infinitePi hμ hμ' h⟩

/-! ### Quadratic lower bound on the `L²(ℝ)` autocorrelation -/

private noncomputable def l2Autocorr (h : ℝ → ℝ) (a : ℝ) : ℝ :=
  ∫ x, h x * h (x + a)

private lemma l2Autocorr_eq_inner {h : ℝ → ℝ} (hh : MemLp h 2 volume) (a : ℝ) :
    l2Autocorr h a = ⟪hh.toLp h, volume.translateLp 2 a (hh.toLp h)⟫_ℝ := by
  rw [l2Autocorr, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp, hh.coeFn_translateLp_toLp a] with x hx hxa
  rw [hx, hxa]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_toLp_sq_eq {h : ℝ → ℝ} (hh : MemLp h 2 volume) :
    ‖hh.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_toLp_eq_one {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnorm : ∫ x, (h x) ^ 2 = 1) : ‖hh.toLp h‖ = 1 := by
  have hsq : ‖hh.toLp h‖ ^ 2 = 1 := (norm_toLp_sq_eq hh).trans hnorm
  nlinarith [norm_nonneg (hh.toLp h)]

private lemma norm_translateLp_sub_sq_eq {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnorm : ∫ x, (h x) ^ 2 = 1) (a : ℝ) :
    ‖volume.translateLp 2 a (hh.toLp h) - hh.toLp h‖ ^ 2 = 2 * (1 - l2Autocorr h a) := by
  rw [norm_sub_sq_real, LinearIsometryEquiv.norm_map, norm_toLp_eq_one hh hnorm,
    real_inner_comm, ← l2Autocorr_eq_inner hh a]; ring

private lemma continuous_l2Autocorr {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnorm : ∫ x, (h x) ^ 2 = 1) : Continuous (l2Autocorr h) := by
  have heq : l2Autocorr h =
      fun a ↦ 1 - ‖volume.translateLp 2 a (hh.toLp h) - hh.toLp h‖ ^ 2 / 2 := by
    ext a; linarith [norm_translateLp_sub_sq_eq hh hnorm a]
  rw [heq]
  exact continuous_const.sub
    ((((Measure.continuous_translateLp (by norm_num) (hh.toLp h)).sub
      continuous_const).norm.pow 2).div_const 2)

private lemma l2Autocorr_le_one {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnorm : ∫ x, (h x) ^ 2 = 1) (a : ℝ) : l2Autocorr h a ≤ 1 := by
  have h0 : 0 ≤ 2 * (1 - l2Autocorr h a) := by
    rw [← norm_translateLp_sub_sq_eq hh hnorm a]; exact sq_nonneg _
  linarith

private lemma exists_one_le_forall_half_le_one_sub_l2Autocorr {h : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hnorm : ∫ x, (h x) ^ 2 = 1) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ a : ℝ, R ≤ |a| → 1 / 2 ≤ 1 - l2Autocorr h a := by
  let f := hh.toLp h
  have hf1 : ‖f‖ = 1 := norm_toLp_eq_one hh hnorm
  let hCut : ℕ → ℝ → ℝ := fun M ↦ (Icc (-(M : ℝ)) (M : ℝ)).indicator h
  have hhCut : ∀ M, MemLp (hCut M) 2 volume := fun M ↦
    hh.indicator measurableSet_Icc.nullMeasurableSet
  let fCut : ℕ → Lp ℝ 2 volume := fun M ↦ (hhCut M).toLp (hCut M)
  have hconv : Tendsto (fun M : ℕ ↦ ‖f - fCut M‖ ^ 2) atTop (𝓝 0) := by
    have heq : ∀ M, ‖f - fCut M‖ ^ 2 =
        ∫ x, (Icc (-(M : ℝ)) (M : ℝ))ᶜ.indicator (fun y ↦ (h y) ^ 2) x := fun M ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub f (fCut M), hh.coeFn_toLp, (hhCut M).coeFn_toLp]
        with x hsub hx hxM
      rw [hsub, Pi.sub_apply, hx, hxM]; simp only [hCut, RCLike.inner_apply, conj_trivial]
      by_cases hmem : x ∈ Icc (-(M : ℝ)) (M : ℝ) <;> simp [hmem, sq]
    simp_rw [heq]
    have hdom : Tendsto (fun M : ℕ ↦
        ∫ x, (Icc (-(M : ℝ)) (M : ℝ))ᶜ.indicator (fun y ↦ (h y) ^ 2) x)
        atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ (h x) ^ 2)
        (fun M ↦ (hh.integrable_sq.indicator measurableSet_Icc.compl).aestronglyMeasurable)
        hh.integrable_sq (fun M ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs]
        by_cases hx : x ∈ (Icc (-(M : ℝ)) (M : ℝ))ᶜ
        · rw [indicator_of_mem hx, abs_of_nonneg (sq_nonneg (h x))]
        · rw [indicator_of_notMem hx, abs_zero]; exact sq_nonneg (h x)
      · obtain ⟨N, hN⟩ := exists_nat_gt |x|
        refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun M hNM ↦ ?_⟩)
        simp [abs_le.1 (hN.le.trans (Nat.cast_le.2 hNM))]
    simpa only [integral_zero] using hdom
  obtain ⟨M, hM⟩ := (hconv.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < (1 / 5) ^ 2))).exists
  have hnorm_diff : ‖f - fCut M‖ < 1 / 5 := by nlinarith [norm_nonneg (f - fCut M)]
  have hnorm_fCut : ‖fCut M‖ ≤ 1 := by
    have hsq : ‖fCut M‖ ^ 2 ≤ 1 := by
      rw [norm_toLp_sq_eq (hhCut M), ← hnorm]
      refine integral_mono_ae (hhCut M).integrable_sq hh.integrable_sq
        (Eventually.of_forall fun x ↦ ?_)
      dsimp only [hCut]; by_cases hx : x ∈ Icc (-(M : ℝ)) (M : ℝ) <;> simp [hx, sq_nonneg]
    nlinarith [norm_nonneg (fCut M)]
  refine ⟨max 1 (2 * (M : ℝ) + 1), le_max_left _ _, fun a ha ↦ ?_⟩
  have haM : 2 * (M : ℝ) < |a| := by linarith [le_max_right 1 (2 * (M : ℝ) + 1)]
  have horthM : ⟪fCut M, volume.translateLp 2 a (fCut M)⟫_ℝ = 0 := by
    rw [← l2Autocorr_eq_inner (hhCut M) a, l2Autocorr]
    have hzero : ∀ x, hCut M x * hCut M (x + a) = 0 := fun x ↦ by
      simp only [hCut]
      by_cases hx1 : x ∈ Icc (-(M : ℝ)) (M : ℝ)
      · by_cases hx2 : x + a ∈ Icc (-(M : ℝ)) (M : ℝ)
        · exfalso
          have : |a| ≤ 2 * (M : ℝ) := by
            calc |a| = |(x + a) - x| := by ring_nf
              _ ≤ |x + a| + |x| := abs_sub _ _
              _ ≤ M + M := add_le_add (abs_le.2 hx2) (abs_le.2 hx1)
              _ = 2 * (M : ℝ) := by ring
          linarith
        · simp [hx1, hx2]
      · simp [hx1]
    simp_rw [hzero, integral_zero]
  have hdecomp : l2Autocorr h a =
      ⟪f - fCut M, volume.translateLp 2 a f⟫_ℝ +
        ⟪fCut M, volume.translateLp 2 a (f - fCut M)⟫_ℝ +
        ⟪fCut M, volume.translateLp 2 a (fCut M)⟫_ℝ := by
    rw [l2Autocorr_eq_inner hh a, map_sub]
    have h1 : ⟪f, volume.translateLp 2 a f⟫_ℝ =
        ⟪f - fCut M, volume.translateLp 2 a f⟫_ℝ + ⟪fCut M, volume.translateLp 2 a f⟫_ℝ := by
      rw [← inner_add_left, sub_add_cancel]
    have h2 : ⟪fCut M, volume.translateLp 2 a f⟫_ℝ =
        ⟪fCut M, volume.translateLp 2 a f - volume.translateLp 2 a (fCut M)⟫_ℝ +
          ⟪fCut M, volume.translateLp 2 a (fCut M)⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    linarith
  have hb1 : ⟪f - fCut M, volume.translateLp 2 a f⟫_ℝ ≤ 1 / 5 :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map, hf1, mul_one]; exact hnorm_diff.le
  have hb2 : ⟪fCut M, volume.translateLp 2 a (f - fCut M)⟫_ℝ ≤ 1 / 5 :=
    (le_abs_self _).trans <| (abs_real_inner_le_norm _ _).trans <| by
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul hnorm_fCut hnorm_diff.le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  linarith

private lemma translateLp_ne_self_of_norm_eq_one {h : ℝ → ℝ} (hh : MemLp h 2 volume)
    (hnorm : ∫ x, (h x) ^ 2 = 1) {a₀ : ℝ} (ha₀ : a₀ ≠ 0) :
    volume.translateLp 2 a₀ (hh.toLp h) ≠ hh.toLp h := by
  intro heq
  let f := hh.toLp h
  have hnat : ∀ n : ℕ, volume.translateLp 2 ((n : ℝ) * a₀) f = f := fun n ↦ by
    induction n with
    | zero => simp [Measure.translateLp_zero]
    | succ n ih =>
      have hcast : ((n + 1 : ℕ) : ℝ) * a₀ = (n : ℝ) * a₀ + a₀ := by push_cast; ring
      rw [hcast, Measure.translateLp_add, LinearIsometryEquiv.trans_apply, heq, ih]
  have hint : ∀ k : ℤ, volume.translateLp 2 ((k : ℝ) * a₀) f = f := fun k ↦ by
    rcases k with n | n
    · simpa using hnat n
    · have hcast : ((Int.negSucc n : ℤ) : ℝ) * a₀ = -(((n + 1 : ℕ) : ℝ) * a₀) := by
        push_cast; ring
      rw [hcast, ← Measure.translateLp_symm, LinearIsometryEquiv.symm_apply_eq]
      exact (hnat (n + 1)).symm
  let g : ℝ → ℝ := fun x ↦ (h (a₀ * x)) ^ 2
  have hg_int : Integrable g volume := hh.integrable_sq.comp_mul_left' ha₀
  have hg_total : ∫ x, g x = |a₀⁻¹| := by
    dsimp only [g]
    rw [Measure.integral_comp_mul_left (fun y ↦ (h y) ^ 2) a₀, hnorm, smul_eq_mul, mul_one]
  have hper : ∀ k : ℤ, (fun x ↦ g (x + (k : ℝ))) =ᵐ[volume] g := fun k ↦ by
    have hae_k : (fun y ↦ h (y + (k : ℝ) * a₀)) =ᵐ[volume] h := by
      have h1 := hh.coeFn_translateLp_toLp ((k : ℝ) * a₀)
      rw [hint k] at h1; exact h1.symm.trans hh.coeFn_toLp
    have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ a₀ * x) volume volume :=
      Measure.quasiMeasurePreserving_smul volume ha₀
    filter_upwards [QuasiMeasurePreserving.ae_eq_comp hqmp hae_k] with x hx
    change h (a₀ * x + (k : ℝ) * a₀) = h (a₀ * x) at hx
    change (h (a₀ * (x + (k : ℝ)))) ^ 2 = (h (a₀ * x)) ^ 2
    have hlin : a₀ * (x + (k : ℝ)) = a₀ * x + (k : ℝ) * a₀ := by ring
    rw [hlin, hx]
  let c₀ : ℝ := ∫ x in (0 : ℝ)..(1 : ℝ), g x
  have hterm : ∀ k : ℤ, (∫ x in (0 : ℝ)..(1 : ℝ), g (x + (k : ℝ))) = c₀ := fun k ↦
    intervalIntegral.integral_congr_ae ((hper k).mono fun _ hx _ ↦ hx)
  have hsum := hg_int.hasSum_intervalIntegral_comp_add_int
  rw [hg_total] at hsum; simp_rw [hterm] at hsum
  have hc₀ : c₀ = 0 := (summable_const_iff c₀).1 hsum.summable
  rw [hc₀] at hsum
  exact inv_ne_zero ha₀ (abs_eq_zero.1 (hsum.unique hasSum_zero))

private lemma not_tendsto_one_sub_l2Autocorr_div_sq_zero {h : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hnorm : ∫ x, (h x) ^ 2 = 1) {b : ℕ → ℝ}
    (hb_ne : ∀ j, b j ≠ 0) (hb0 : Tendsto b atTop (𝓝 0)) :
    ¬ Tendsto (fun j ↦ (1 - l2Autocorr h (b j)) / (b j) ^ 2) atTop (𝓝 0) := by
  intro hlim
  let f := hh.toLp h
  let d : ℕ → Lp ℝ 2 volume := fun j ↦ (b j)⁻¹ • (volume.translateLp 2 (b j) f - f)
  have hd_sq : ∀ j, ‖d j‖ ^ 2 = 2 * ((1 - l2Autocorr h (b j)) / (b j) ^ 2) := fun j ↦ by
    dsimp only [d]
    rw [norm_smul, mul_pow, norm_translateLp_sub_sq_eq hh hnorm (b j), Real.norm_eq_abs, sq_abs,
      inv_pow]; ring
  have hd_norm : Tendsto (fun j ↦ ‖d j‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j ↦ √(‖d j‖ ^ 2)) atTop (𝓝 √0) :=
      (Real.continuous_sqrt.tendsto 0).comp (by
        simp_rw [hd_sq]; simpa only [mul_zero] using hlim.const_mul 2)
    simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using h0
  have hloc : LocallyIntegrableOn h (⊤ : TopologicalSpace.Opens ℝ) volume :=
    (hh.locallyIntegrable one_le_two).locallyIntegrableOn _
  have hweak : TauCeti.HasWeakLineDerivOn volume (⊤ : TopologicalSpace.Opens ℝ) h 0 1 := by
    rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
    refine ⟨inferInstance, hloc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
    have hb_within : Tendsto b atTop (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hb0, Eventually.of_forall hb_ne⟩
    have ht1 := (TauCeti.integral_inv_mul_sub_mul_tendsto_neg_integral_lineDeriv_mul hloc φ 1).comp
      hb_within
    simp only [Function.comp_def, smul_eq_mul, mul_one] at ht1
    have hφ_mem : MemLp (φ : ℝ → ℝ) 2 volume :=
      φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport
    let φLp := hφ_mem.toLp (φ : ℝ → ℝ)
    have hpair : ∀ j, (∫ x, (b j)⁻¹ * (h (x + b j) - h x) * (φ : ℝ → ℝ) x) = ⟪d j, φLp⟫_ℝ :=
      fun j ↦ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul (b j)⁻¹ (volume.translateLp 2 (b j) f - f),
          Lp.coeFn_sub (volume.translateLp 2 (b j) f) f, hh.coeFn_translateLp_toLp (b j),
          hh.coeFn_toLp, hφ_mem.coeFn_toLp] with x hsmul hsub htr hx hφx
        dsimp only [d, φLp]; rw [hsmul, Pi.smul_apply, hsub, Pi.sub_apply, htr, hx, hφx]
        simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring
    have ht2 : Tendsto (fun j ↦ ∫ x, (b j)⁻¹ * (h (x + b j) - h x) * (φ : ℝ → ℝ) x)
        atTop (𝓝 0) := by
      simp_rw [hpair]
      refine squeeze_zero_norm (fun j ↦ abs_real_inner_le_norm (d j) φLp) ?_
      simpa only [zero_mul] using hd_norm.mul_const ‖φLp‖
    have hzero' : ∫ x, lineDeriv ℝ (φ : ℝ → ℝ) x 1 * h x = 0 :=
      neg_eq_zero.1 (tendsto_nhds_unique ht1 ht2)
    simpa only [Pi.zero_apply, smul_eq_mul, mul_zero, integral_zero, neg_zero] using hzero'
  obtain ⟨c, hc⟩ := hweak.exists_ae_eq_add_intervalIntegral_top 0
  have hc' : h =ᵐ[volume] fun _ ↦ c := by
    filter_upwards [hc] with t ht
    simpa only [Pi.zero_apply, intervalIntegral.integral_zero, add_zero] using ht
  have hsq_ae : (fun x ↦ (h x) ^ 2) =ᵐ[volume] fun _ ↦ c ^ 2 :=
    hc'.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]
  have hc0 : c ^ 2 = 0 := (integrable_const_iff.1 (hh.integrable_sq.congr hsq_ae)).resolve_right
    fun hfin ↦ lt_irrefl ∞ (Real.volume_univ ▸ hfin.measure_univ_lt_top)
  have h10 : (1 : ℝ) = 0 := by rw [← hnorm, integral_congr_ae hsq_ae, hc0, integral_zero]
  exact one_ne_zero h10

private lemma exists_pos_mul_min_sq_le_one_sub_l2Autocorr {h : ℝ → ℝ}
    (hh : MemLp h 2 volume) (hnorm : ∫ x, (h x) ^ 2 = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, c * min (a ^ 2) 1 ≤ 1 - l2Autocorr h a := by
  obtain ⟨R, hR1, hR⟩ := exists_one_le_forall_half_le_one_sub_l2Autocorr hh hnorm
  have hlocal :
      ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ a : ℝ, 0 < |a| → |a| ≤ R → c₁ * a ^ 2 ≤ 1 - l2Autocorr h a := by
    by_contra! hbad
    choose a ha_pos ha_le ha_lt using fun k : ℕ ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨a₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq fun k ↦ abs_le.1 (ha_le k)
    let b := a ∘ φ
    have hb_ne : ∀ j, b j ≠ 0 := fun j ↦ abs_pos.1 (ha_pos (φ j))
    have hb_div : Tendsto (fun j ↦ (1 - l2Autocorr h (b j)) / (b j) ^ 2) atTop (𝓝 0) :=
      squeeze_zero (g := fun j ↦ 1 / ((φ j : ℝ) + 1))
        (fun j ↦ div_nonneg (by linarith [l2Autocorr_le_one hh hnorm (b j)]) (sq_nonneg _))
        (fun j ↦ ((div_lt_iff₀ (sq_pos_of_ne_zero (hb_ne j))).2 (ha_lt (φ j))).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    by_cases ha₀ : a₀ = 0
    · rw [ha₀] at hφ_lim
      exact not_tendsto_one_sub_l2Autocorr_div_sq_zero hh hnorm hb_ne hφ_lim hb_div
    · have hcont : Tendsto (fun j ↦ (1 - l2Autocorr h (b j)) / (b j) ^ 2) atTop
          (𝓝 ((1 - l2Autocorr h a₀) / a₀ ^ 2)) :=
        ((continuous_const.sub (continuous_l2Autocorr hh hnorm)).tendsto a₀ |>.comp hφ_lim).div
          ((continuous_pow 2).tendsto a₀ |>.comp hφ_lim) (pow_ne_zero 2 ha₀)
      have hsub0 : 1 - l2Autocorr h a₀ = 0 :=
        (div_eq_zero_iff.1 (tendsto_nhds_unique hcont hb_div)).resolve_right (pow_ne_zero 2 ha₀)
      have hnorm0 : ‖volume.translateLp 2 a₀ (hh.toLp h) - hh.toLp h‖ ^ 2 = 0 := by
        rw [norm_translateLp_sub_sq_eq hh hnorm a₀, hsub0, mul_zero]
      exact translateLp_ne_self_of_norm_eq_one hh hnorm ha₀
        (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0)))
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hlocal
  refine ⟨min (1 / 2) c₁, lt_min (by norm_num) hc₁_pos, fun a ↦ ?_⟩
  by_cases ha0 : a = 0
  · subst ha0; have h0 : 0 ≤ 1 - l2Autocorr h 0 := by linarith [l2Autocorr_le_one hh hnorm 0]
    simpa using h0
  · rcases le_or_gt |a| R with haR | haR
    · exact (mul_le_mul (min_le_right _ _) (min_le_left _ _)
        (le_min (sq_nonneg a) zero_le_one) hc₁_pos.le).trans (hc₁ a (abs_pos.2 ha0) haR)
    · have ha1 : 1 ≤ |a| := hR1.trans haR.le
      have hsq1 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
      rw [min_eq_right hsq1, mul_one]; exact (min_le_left _ _).trans (hR a haR.le)

/-! ### Easy direction of Kakutani's criterion for strictly positive densities -/

private lemma translateMeasure_withDensity_volume {p : ℝ → ℝ} (a : ℝ) :
    translateMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) a =
      volume.withDensity (fun x ↦ ENNReal.ofReal (p (x + a))) := by
  ext s hs
  rw [translateMeasure_def, Measure.map_apply (measurable_sub_const' a) hs,
    withDensity_apply _ (measurable_sub_const' a hs), withDensity_apply _ hs,
    ← lintegral_indicator ((measurable_sub_const' a) hs), ← lintegral_indicator hs,
    ← lintegral_add_right_eq_self
      (fun x ↦ ((fun y ↦ y - a) ⁻¹' s).indicator (fun y ↦ ENNReal.ofReal (p y)) x) a]
  congr 1 with x; by_cases hx : x ∈ s <;> simp [hx]

private lemma summable_one_sub_l2Autocorr_of_not_mutuallySingular
    {p : ℝ → ℝ} (hp_meas : Measurable p) (hp_pos : ∀ x, 0 < p x)
    (hp_int : Integrable p volume) (hp_one : ∫ x, p x = 1) {α : ℕ → ℝ} :
    let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (p x))
    have : IsProbabilityMeasure ν :=
      ⟨by rw [withDensity_apply _ .univ, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal hp_int
              (Eventually.of_forall fun x ↦ (hp_pos x).le),
            hp_one, ENNReal.ofReal_one]⟩
    ¬ (Measure.infinitePi (fun _ : ℕ ↦ ν) ⟂ₘ
        Measure.infinitePi (fun n : ℕ ↦ translateMeasure ν (α n))) →
      Summable (fun n ↦ 1 - l2Autocorr (fun x ↦ √(p x)) (α n)) := by
  intro ν hν_prob hns
  let h : ℝ → ℝ := fun x ↦ √(p x)
  have hh_pos : ∀ x, 0 < h x := fun x ↦ Real.sqrt_pos.2 (hp_pos x)
  have hh_sq : ∀ x, (h x) ^ 2 = p x := fun x ↦ Real.sq_sqrt (hp_pos x).le
  have hh_mem : MemLp h 2 volume :=
    (memLp_two_iff_integrable_sq hp_meas.sqrt.aestronglyMeasurable).2
      (hp_int.congr (Eventually.of_forall fun x ↦ (hh_sq x).symm))
  have hh_norm : ∫ x, (h x) ^ 2 = 1 :=
    (integral_congr_ae (Eventually.of_forall hh_sq)).trans hp_one
  by_contra hdiv
  let P := Measure.infinitePi (fun _ : ℕ ↦ ν)
  let Q := Measure.infinitePi (fun n : ℕ ↦ translateMeasure ν (α n))
  have hsub_nonneg : ∀ n, 0 ≤ 1 - l2Autocorr h (α n) := fun n ↦
    sub_nonneg.2 (l2Autocorr_le_one hh_mem hh_norm (α n))
  have hH_nonneg : ∀ n, 0 ≤ l2Autocorr h (α n) := fun n ↦
    integral_nonneg fun x ↦ mul_nonneg (hh_pos x).le (hh_pos (x + α n)).le
  have hprod_zero : Tendsto (fun N ↦ ∏ n ∈ Finset.range N, l2Autocorr h (α n)) atTop (𝓝 0) := by
    have hsum_top := (not_summable_iff_tendsto_nat_atTop_of_nonneg hsub_nonneg).1 hdiv
    refine squeeze_zero (fun N ↦ Finset.prod_nonneg fun n _ ↦ hH_nonneg n) (fun N ↦ ?_)
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsum_top))
    calc ∏ n ∈ Finset.range N, l2Autocorr h (α n)
        ≤ ∏ n ∈ Finset.range N, Real.exp (-(1 - l2Autocorr h (α n))) :=
          Finset.prod_le_prod₀ (fun n _ ↦ hH_nonneg n) fun n _ ↦ by
            linarith [Real.add_one_le_exp (-(1 - l2Autocorr h (α n)))]
      _ = Real.exp (-∑ n ∈ Finset.range N, (1 - l2Autocorr h (α n))) := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hmarkov : ∀ N : ℕ, ∃ E : Set (ℕ → ℝ), MeasurableSet E ∧
      P E ≤ ENNReal.ofReal (∏ n ∈ Finset.range N, l2Autocorr h (α n)) ∧
      Q Eᶜ ≤ ENNReal.ofReal (∏ n ∈ Finset.range N, l2Autocorr h (α n)) := fun N ↦ by
    let I := Finset.range N
    let u : I → ℝ → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (h (x + α i) / h x)
    have hu_meas : ∀ i, Measurable (u i) := fun i ↦ by dsimp only [u]; fun_prop
    have hν_tr : ∀ i : I, translateMeasure ν (α i) = ν.withDensity (fun x ↦ (u i x) ^ 2) :=
      fun i ↦ by
        dsimp only [ν]
        rw [translateMeasure_withDensity_volume (α i),
          ← withDensity_mul volume hp_meas.ennreal_ofReal ((hu_meas i).pow_const 2)]
        congr 1 with x; simp only [Pi.mul_apply, u]
        rw [← ENNReal.ofReal_pow (div_nonneg (hh_pos _).le (hh_pos _).le),
          ← ENNReal.ofReal_mul (hp_pos x).le]
        congr 1; have := (hp_pos x).ne'
        rw [div_pow, Real.sq_sqrt (hp_pos (x + α i)).le, Real.sq_sqrt (hp_pos x).le]; field_simp
    have : ∀ i : I, IsProbabilityMeasure (ν.withDensity (fun x ↦ (u i x) ^ 2)) := fun i ↦ by
      rw [← hν_tr i]; infer_instance
    let P_N := Measure.pi (fun _ : I ↦ ν)
    let R_N : (I → ℝ) → ℝ≥0∞ := fun x ↦ ∏ i : I, u i (x i)
    have hR_meas : Measurable R_N := Finset.univ.measurable_prod fun i _ ↦
      (hu_meas i).comp (measurable_pi_apply i)
    have hQ_eq : Measure.pi (fun i : I ↦ translateMeasure ν (α i)) =
        P_N.withDensity (fun x ↦ (R_N x) ^ 2) := by
      rw [funext hν_tr, TauCeti.pi_withDensity (fun _ : I ↦ ν) (fun i ↦ (hu_meas i).pow_const 2)]
      exact congrArg P_N.withDensity
        (funext fun x ↦ Finset.prod_pow Finset.univ 2 fun i ↦ u i (x i))
    have hlin_R : ∫⁻ x, R_N x ∂P_N = ENNReal.ofReal (∏ n ∈ I, l2Autocorr h (α n)) := by
      have hind : iIndepFun (fun (i : I) (x : I → ℝ) ↦ x i) P_N := by
        rw [show P_N = Measure.infinitePi (fun _ : I ↦ ν) from
          (Measure.infinitePi_eq_pi (fun _ : I ↦ ν)).symm]
        exact iIndepFun_infinitePi (P := fun _ : I ↦ ν) (X := fun _ y ↦ y) fun _ ↦ measurable_id
      change ∫⁻ x, (∏ i ∈ Finset.univ, u i (x i)) ∂P_N = _
      rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ
        (fun (i : I) (x : I → ℝ) ↦ u i (x i)) (iIndepFun.comp hind u hu_meas)
        (fun i ↦ (hu_meas i).comp (measurable_pi_apply i))]
      have hfactor : ∀ i : I, ∫⁻ x, u i (x i) ∂P_N = ENNReal.ofReal (l2Autocorr h (α i)) :=
        fun i ↦ by
          have heval : P_N.map (Function.eval i) = ν :=
            (measurePreserving_eval (fun _ : I ↦ ν) i).map_eq
          have hmap_lin : ∫⁻ x, u i (x i) ∂P_N = ∫⁻ y, u i y ∂ν :=
            (lintegral_map (hu_meas i) (measurable_pi_apply i)).symm.trans (by rw [heval])
          rw [hmap_lin, lintegral_withDensity_eq_lintegral_mul _ hp_meas.ennreal_ofReal (hu_meas i)]
          have hmul_eq : ((fun x ↦ ENNReal.ofReal (p x)) * u i) =
              fun y ↦ ENNReal.ofReal (h y * h (y + α i)) := by
            ext y; simp only [Pi.mul_apply, u]
            rw [← ENNReal.ofReal_mul (hp_pos y).le]; congr 1
            have := (hh_pos y).ne'; rw [← hh_sq y]; field_simp
          have hint_mul : Integrable (fun y ↦ h y * h (y + α i)) volume :=
            hh_mem.integrable_mul (hh_mem.comp_measurePreserving
              (measurePreserving_add_right volume (α i)))
          rw [hmul_eq]; dsimp only
          rw [← ofReal_integral_eq_lintegral_ofReal hint_mul
            (Eventually.of_forall fun y ↦ mul_nonneg (hh_pos y).le (hh_pos _).le)]; rfl
      simp_rw [hfactor]
      rw [← ENNReal.ofReal_prod_of_nonneg (s := Finset.univ)
        (f := fun i : I ↦ l2Autocorr h (α i)) (fun i _ ↦ hH_nonneg i),
        Finset.univ_eq_attach, Finset.prod_attach I (fun n ↦ l2Autocorr h (α n))]
    let A_N : Set (I → ℝ) := {x | 1 ≤ R_N x}
    have hA_meas : MeasurableSet A_N := measurableSet_le measurable_const hR_meas
    refine ⟨I.restrict ⁻¹' A_N, I.measurable_restrict hA_meas, ?_, ?_⟩
    · rw [← Measure.map_apply I.measurable_restrict hA_meas, Measure.infinitePi_map_restrict,
        ← hlin_R, ← lintegral_indicator_one hA_meas]
      exact lintegral_mono fun x ↦ by
        by_cases hx : x ∈ A_N
        · simp only [hx, indicator_of_mem, Pi.one_apply]; exact hx
        · simp [hx]
    · change Q (I.restrict ⁻¹' A_Nᶜ) ≤ _
      rw [← Measure.map_apply I.measurable_restrict hA_meas.compl,
        Measure.infinitePi_map_restrict, hQ_eq, withDensity_apply _ hA_meas.compl,
        ← lintegral_indicator hA_meas.compl, ← hlin_R]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ A_Nᶜ
      · rw [indicator_of_mem hx, sq]
        exact mul_le_of_le_one_right zero_le (not_le.1 hx).le
      · simp [hx]
  have hdisj : Disjoint P Q := by
    intro ξ hξP hξQ
    suffices h0 : ξ univ = 0 by rw [Measure.measure_univ_eq_zero.1 h0]; exact bot_le
    refine le_antisymm ?_ zero_le
    have hbound : ∀ N : ℕ,
        ξ univ ≤ 2 * ENNReal.ofReal (∏ n ∈ Finset.range N, l2Autocorr h (α n)) := fun N ↦ by
      obtain ⟨E, _, hPE, hQE⟩ := hmarkov N
      calc ξ univ = ξ (E ∪ Eᶜ) := by rw [union_compl_self]
        _ ≤ P E + Q Eᶜ := (measure_union_le E Eᶜ).trans (add_le_add (hξP E) (hξQ Eᶜ))
        _ ≤ 2 * ENNReal.ofReal (∏ n ∈ Finset.range N, l2Autocorr h (α n)) := by
            rw [two_mul]; exact add_le_add hPE hQE
    have htend : Tendsto (fun N ↦
        2 * ENNReal.ofReal (∏ n ∈ Finset.range N, l2Autocorr h (α n))) atTop (𝓝 0) := by
      have h1 := ENNReal.tendsto_ofReal hprod_zero
      rw [ENNReal.ofReal_zero] at h1
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul h1 (Or.inr (by norm_num))
    exact ge_of_tendsto' htend hbound
  exact hns (Measure.mutuallySingular_of_disjoint hdisj)

/-! ### Gaussian smoothing and Shepp's theorem -/

private lemma mutuallySingular_of_mutuallySingular_map {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ₁ μ₂ : Measure X} {f : X → Y}
    (hf : Measurable f) (h : μ₁.map f ⟂ₘ μ₂.map f) : μ₁ ⟂ₘ μ₂ := by
  rcases h with ⟨s, hs, h1, h2⟩
  refine ⟨f ⁻¹' s, hf hs, ?_, ?_⟩
  · rwa [Measure.map_apply hf hs] at h1
  · change μ₂ (f ⁻¹' sᶜ) = 0; rwa [Measure.map_apply hf hs.compl] at h2

private lemma not_mutuallySingular_prod_right {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ₁ μ₂ : Measure X} [SFinite μ₁] [SFinite μ₂]
    (G : Measure Y) [IsProbabilityMeasure G] (h : ¬ (μ₁ ⟂ₘ μ₂)) :
    ¬ (μ₁.prod G ⟂ₘ μ₂.prod G) := by
  rintro ⟨T, hT, h1, h2⟩
  rw [Measure.prod_apply_symm hT, lintegral_eq_zero_iff (measurable_measure_prodMk_right hT)] at h1
  rw [Measure.prod_apply_symm hT.compl,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hT.compl)] at h2
  obtain ⟨y₀, hy1, hy2⟩ := (h1.and h2).exists
  exact h ⟨(fun x ↦ (x, y₀)) ⁻¹' T, measurable_prodMk_right hT, hy1, hy2⟩

private lemma infinitePi_prod_infinitePi_map_add (μ₁ μ₂ : ℕ → Measure ℝ)
    [∀ n, IsProbabilityMeasure (μ₁ n)] [∀ n, IsProbabilityMeasure (μ₂ n)] :
    ((Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂)).map (fun p n ↦ p.1 n + p.2 n) =
      Measure.infinitePi (fun n ↦ ((μ₁ n).prod (μ₂ n)).map (fun q ↦ q.1 + q.2)) := by
  let Q : ℕ → Bool → Measure ℝ := fun n b ↦ match b with | false => μ₁ n | true => μ₂ n
  have hQ_prob : ∀ n b, IsProbabilityMeasure (Q n b) := fun n b ↦ by
    cases b <;> dsimp only [Q] <;> infer_instance
  let Qp : ℕ × Bool → Measure ℝ := fun p ↦ Q p.1 p.2
  have : ∀ p, IsProbabilityMeasure (Qp p) := fun p ↦ hQ_prob p.1 p.2
  let e : ℕ → ℕ × Bool := fun n ↦ (n, false)
  let g : ℕ → ℕ × Bool := fun n ↦ (n, true)
  have he_inj : Function.Injective e := fun _ _ h ↦ (Prod.mk.inj h).1
  have hg_inj : Function.Injective g := fun _ _ h ↦ (Prod.mk.inj h).1
  have hdisj : Disjoint (range e) (range g) := by
    rw [Set.disjoint_left]; rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    exact Bool.false_ne_true (Prod.mk.inj hm).2.symm
  have hpair := TauCeti.Probability.infinitePi_map_pair_comp Qp hg_inj hdisj
  rw [Measure.map_infinitePi_infinitePi_of_inj he_inj] at hpair
  have hpair' :
      (Measure.infinitePi (fun p : ℕ × Bool ↦ Q p.1 p.2)).map
        (fun x ↦ (fun n ↦ x (n, false), fun n ↦ x (n, true))) =
      (Measure.infinitePi μ₁).prod (Measure.infinitePi μ₂) := hpair
  rw [← hpair', Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun (p : (ℕ → ℝ) × (ℕ → ℝ)) (n : ℕ) ↦ p.1 n + p.2 n) ∘
      fun (x : ℕ × Bool → ℝ) ↦ (fun n ↦ x (n, false), fun n ↦ x (n, true))) =
      (fun (F : ℕ → Bool → ℝ) (n : ℕ) ↦ F n false + F n true) ∘
        ⇑(MeasurableEquiv.curry ℕ Bool ℝ) := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_curry Q,
    Measure.infinitePi_map_pi (fun i ↦ Measure.infinitePi (fun j ↦ Q i j))
      (f := fun _ (f : Bool → ℝ) ↦ f false + f true) (fun _ ↦ by fun_prop)]
  refine congrArg Measure.infinitePi (funext fun n ↦ ?_)
  have hbool : (fun f : Bool → ℝ ↦ f false + f true) =
      (fun q : ℝ × ℝ ↦ q.1 + q.2) ∘ (fun f : Bool → ℝ ↦ (f false, f true)) := rfl
  rw [hbool, ← Measure.map_map (by fun_prop) (by fun_prop),
    Measure.infinitePi_map_eval_prod Bool.false_ne_true]

private lemma gaussianPDFReal_std_le (z : ℝ) :
    gaussianPDFReal 0 1 z ≤ (√(2 * Real.pi * (1 : ℝ≥0)))⁻¹ := by
  rw [gaussianPDFReal_def]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _))
      (by positivity)))

private lemma integrable_gaussianPDFReal_sub (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    Integrable (fun y ↦ gaussianPDFReal 0 1 (x - y)) μ :=
  (integrable_const ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹)).mono'
    (((measurable_gaussianPDFReal 0 1).comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      exact gaussianPDFReal_std_le (x - y))

private lemma gaussianConv_eq_withDensity (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (μ.prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ ↦ q.1 + q.2) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (∫ y, gaussianPDFReal 0 1 (x - y) ∂μ)) := by
  ext s hs
  rw [Measure.map_apply measurable_add hs, withDensity_apply _ hs,
    Measure.prod_apply (measurable_add hs)]
  have hslice : ∀ y : ℝ, (gaussianReal 0 1) (Prod.mk y ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' s)) =
      ∫⁻ x in s, ENNReal.ofReal (gaussianPDFReal 0 1 (x - y)) := fun y ↦ by
    have hpre : Prod.mk y ⁻¹' ((fun q : ℝ × ℝ ↦ q.1 + q.2) ⁻¹' s) = (y + ·) ⁻¹' s := rfl
    rw [hpre, ← Measure.map_apply (measurable_const_add y) hs,
      gaussianReal_map_const_add y, zero_add, gaussianReal_apply y one_ne_zero s]
    exact lintegral_congr fun x ↦ by rw [gaussianPDF_def, gaussianPDFReal_sub x y, zero_add]
  simp_rw [hslice]
  rw [lintegral_lintegral_swap]
  · exact lintegral_congr fun x ↦
      (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal_sub μ x)
        (Eventually.of_forall fun y ↦ gaussianPDFReal_nonneg 0 1 (x - y))).symm
  · exact ((measurable_gaussianPDFReal 0 1).comp
      (measurable_snd.sub measurable_fst)).ennreal_ofReal.aemeasurable

/-- **Shepp's theorem** for translated product probability measures on `ℕ → ℝ`: if `μ` is any
Borel probability measure on `ℝ` and `⊗_{n ≥ 0} μ` is not mutually singular with its translate by
`α : ℕ → ℝ`, then `∑_{n ≥ 0} (α n)^2 < ∞`. -/
theorem summable_sq_of_not_mutuallySingular_translate_infinitePi
    {μ : Measure ℝ} [IsProbabilityMeasure μ] {α : ℕ → ℝ}
    (h : ¬ (Measure.infinitePi (fun _ : ℕ ↦ μ) ⟂ₘ
      translateMeasure (Measure.infinitePi (fun _ : ℕ ↦ μ)) α)) :
    Summable (fun n ↦ (α n) ^ 2) := by
  let γ := gaussianReal 0 1
  let ν : Measure ℝ := (μ.prod γ).map (fun q : ℝ × ℝ ↦ q.1 + q.2)
  let p : ℝ → ℝ := fun x ↦ ∫ y, gaussianPDFReal 0 1 (x - y) ∂μ
  have hp_pos : ∀ x : ℝ, 0 < p x := fun x ↦ by
    rw [integral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall fun y ↦ gaussianPDFReal_nonneg 0 1 (x - y))
      (integrable_gaussianPDFReal_sub μ x)]
    have hsupp : Function.support (fun y ↦ gaussianPDFReal 0 1 (x - y)) = univ :=
      eq_univ_of_forall fun y ↦ (gaussianPDFReal_pos 0 1 (x - y) one_ne_zero).ne'
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hp_cont : Continuous p := by
    refine continuous_of_dominated
      (fun x ↦ ((measurable_gaussianPDFReal 0 1).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable)
      (fun x ↦ Eventually.of_forall fun y ↦ ?_)
      (integrable_const ((√(2 * Real.pi * (1 : ℝ≥0)))⁻¹))
      (Eventually.of_forall fun y ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      exact gaussianPDFReal_std_le (x - y)
    · unfold gaussianPDFReal; fun_prop
  have hp_meas : Measurable p := hp_cont.measurable
  have hν_eq : ν = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)) :=
    gaussianConv_eq_withDensity μ
  have hp_lint : ∫⁻ x, ENNReal.ofReal (p x) = 1 := by
    have h1 : ν univ = 1 := measure_univ
    rwa [hν_eq, withDensity_apply _ .univ, Measure.restrict_univ] at h1
  have hp_int : Integrable p volume :=
    ⟨hp_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦ (hp_pos x).le)).2
        (hp_lint.trans_lt ENNReal.one_lt_top)⟩
  have hp_one : ∫ x, p x = 1 := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hp_int
      (Eventually.of_forall fun x ↦ (hp_pos x).le)
    rw [hp_lint, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ (hp_pos x).le) zero_le_one).1 h1
  let m := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let G := Measure.infinitePi (fun _ : ℕ ↦ γ)
  have hns_prod : ¬ (m.prod G ⟂ₘ (translateMeasure m α).prod G) :=
    not_mutuallySingular_prod_right G h
  have hns_conv : ¬ ((m.prod G).map (fun q n ↦ q.1 n + q.2 n) ⟂ₘ
      ((translateMeasure m α).prod G).map (fun q n ↦ q.1 n + q.2 n)) := fun hsing ↦
    hns_prod (mutuallySingular_of_mutuallySingular_map (by fun_prop) hsing)
  have hconv1 : (m.prod G).map (fun q n ↦ q.1 n + q.2 n) =
      Measure.infinitePi (fun _ : ℕ ↦ ν) :=
    infinitePi_prod_infinitePi_map_add (fun _ ↦ μ) (fun _ ↦ γ)
  have hconv2 : ((translateMeasure m α).prod G).map (fun q n ↦ q.1 n + q.2 n) =
      Measure.infinitePi (fun n : ℕ ↦ translateMeasure ν (α n)) := by
    rw [translateMeasure_infinitePi (fun _ : ℕ ↦ μ) α,
      infinitePi_prod_infinitePi_map_add (fun n ↦ translateMeasure μ (α n)) (fun _ ↦ γ)]
    refine congrArg Measure.infinitePi (funext fun n ↦ ?_)
    have hprod_map : (translateMeasure μ (α n)).prod γ =
        (μ.prod γ).map (Prod.map (fun x ↦ x - α n) id) := by
      have hid : γ = γ.map id := Measure.map_id.symm
      calc (translateMeasure μ (α n)).prod γ
          = (μ.map (fun x ↦ x - α n)).prod (γ.map id) := by rw [translateMeasure_def, ← hid]
        _ = (μ.prod γ).map (Prod.map (fun x ↦ x - α n) id) :=
            Measure.map_prod_map μ γ (measurable_sub_const' (α n)) measurable_id
    rw [hprod_map, Measure.map_map measurable_add
      (by fun_prop : Measurable (Prod.map (fun x : ℝ ↦ x - α n) id))]
    dsimp only [ν]
    rw [translateMeasure_def, Measure.map_map (measurable_sub_const' (α n)) measurable_add]
    congr 1; ext q; dsimp only [Function.comp_apply, Prod.map, id_eq]; ring
  rw [hconv1, hconv2, hν_eq] at hns_conv
  have hsum_H :=
    summable_one_sub_l2Autocorr_of_not_mutuallySingular hp_meas hp_pos hp_int hp_one hns_conv
  have hsq : ∀ x, (√(p x)) ^ 2 = p x := fun x ↦ Real.sq_sqrt (hp_pos x).le
  have hh_mem : MemLp (fun x ↦ √(p x)) 2 volume :=
    (memLp_two_iff_integrable_sq hp_meas.sqrt.aestronglyMeasurable).2
      (hp_int.congr (Eventually.of_forall fun x ↦ (hsq x).symm))
  have hh_norm : ∫ x, (√(p x)) ^ 2 = 1 :=
    (integral_congr_ae (Eventually.of_forall hsq)).trans hp_one
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_mul_min_sq_le_one_sub_l2Autocorr hh_mem hh_norm
  have hsum_min : Summable (fun n ↦ min ((α n) ^ 2) 1) := by
    refine Summable.of_nonneg_of_le (fun n ↦ le_min (sq_nonneg _) zero_le_one)
      (fun n ↦ ?_) (hsum_H.mul_left c⁻¹)
    have hmul := mul_le_mul_of_nonneg_left (hc_le (α n)) (inv_nonneg.2 hc_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul] at hmul
  have hev : ∀ᶠ n in atTop, min ((α n) ^ 2) 1 = (α n) ^ 2 := by
    filter_upwards [hsum_min.tendsto_atTop_zero.eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
    refine min_eq_left ?_
    by_contra! hgt; have : min ((α n) ^ 2) 1 = 1 := min_eq_right hgt.le; linarith
  exact hsum_min.congr_atTop hev

end Papers.arxiv_2312_13920
