module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritik Jain, Han-Bom Moon, Peter Wu,
   "Distribution of the number of zeros of polynomials over a finite field", arXiv:2308.14580,
   https://arxiv.org/abs/2308.14580, DOI: https://doi.org/10.2140/involve.2025.18.707. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14580.Samples
public import TauCeti.Probability.GeneratingFunction

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.GroupTheory.Index
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.UniformSampling

/-!
# Finite uniform probability and PGF / moment bridges (`arXiv:2308.14580`)

Finite discrete uniform-measure, additive-homomorphism fiber, product-measure, and probability
generating function moment bridges for *Distribution of the number of zeros of polynomials over a
finite field* (`arXiv:2308.14580`):
1. Uniform probability formulas (`uniformOn_univ_real`, `uniformOn_univ_eq_card_div`), transport
   under equivalences (`identDistrib_of_equiv_uniformOn_univ`), uniform averages
   (`expectation_natCast_uniformOn_univ`), and double counting
   (`expectation_card_fiber_uniformOn_univ`).
2. Additive-homomorphism fiber probabilities (`uniformOn_univ_preimage_singleton_addMonoidHom`,
   `uniformOn_univ_ker_addMonoidHom`, `uniformOn_univ_preimage_singleton_of_surjective`,
   `uniformOn_map_surjective_addMonoidHom`) and finite product uniform measures
   (`uniformOn_univ_pi_eq_measurePi`).
3. Finite-range and infinite-series PGF identities (`pgf_eq_sum_range`, `pgf_eq_tsum_of_le`,
   `pgf_uniformOn_univ_eq_sum`, `pgf_uniformOn_univ_eq_tsum`) and PGF derivative formulas for
   expectation and variance.

## Main declarations

- `Papers.arxiv_2308_14580.uniformOn_univ_real`,
  `Papers.arxiv_2308_14580.uniformOn_univ_eq_card_div`,
  `Papers.arxiv_2308_14580.identDistrib_of_equiv_uniformOn_univ`,
  `Papers.arxiv_2308_14580.expectation_natCast_uniformOn_univ`
- `Papers.arxiv_2308_14580.uniformOn_univ_preimage_singleton_addMonoidHom`,
  `Papers.arxiv_2308_14580.uniformOn_univ_ker_addMonoidHom`,
  `Papers.arxiv_2308_14580.uniformOn_univ_preimage_singleton_of_surjective`,
  `Papers.arxiv_2308_14580.uniformOn_map_surjective_addMonoidHom`,
  `Papers.arxiv_2308_14580.uniformOn_univ_pi_eq_measurePi`,
  `Papers.arxiv_2308_14580.expectation_card_fiber_uniformOn_univ`
- `Papers.arxiv_2308_14580.pgf_eq_sum_range`,
  `Papers.arxiv_2308_14580.pgf_eq_tsum_of_le`,
  `Papers.arxiv_2308_14580.pgf_uniformOn_univ_eq_sum`,
  `Papers.arxiv_2308_14580.pgf_uniformOn_univ_eq_tsum`
- `Papers.arxiv_2308_14580.expectation_natCast_eq_deriv_pgf_one`,
  `Papers.arxiv_2308_14580.expectation_natCast_eq_deriv_pgf_one_of_finite`,
  `Papers.arxiv_2308_14580.expectation_natCast_eq_sum_range`,
  `Papers.arxiv_2308_14580.variance_natCast_eq_sub`,
  `Papers.arxiv_2308_14580.variance_natCast_eq_sub_of_finite`,
  `Papers.arxiv_2308_14580.variance_natCast_eq_deriv_pgf`,
  `Papers.arxiv_2308_14580.variance_natCast_eq_deriv_pgf_of_finite`

## Source correspondence

`Probability_distribution.tex`:
- Section 2: uniform probability and fiber expectation swaps used for
  incidence-variety zero counts.
- Section 3 (`\label{eqn:probgenfunctionn=1}`, lines 274–276, 343–352):
  generating function series representations and first/second derivative identities for `E` and `V`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_14580

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Uniform probabilities, fiber laws, and product measures -/

/-- Under the uniform measure on `Set.univ` of a finite discrete space, the real probability of any
event `A` is `Nat.card {ω // ω ∈ A} / Nat.card Ω`. -/
theorem uniformOn_univ_real {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (A : Set Ω) :
    (uniformOn (Set.univ : Set Ω)).real A = (Nat.card {ω : Ω // ω ∈ A} : ℝ) / Nat.card Ω := by
  rw [measureReal_def, TauCeti.Probability.uniformOn_toReal]
  congr 2
  · exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ by simp)
  · exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Set.mem_univ _)

/-- Under the uniform measure on `Set.univ` of a finite discrete space, the real probability that
a natural-valued map `X` takes value `k` is `Nat.card {ω // X ω = k} / Nat.card Ω`. -/
theorem uniformOn_univ_eq_card_div {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {X : Ω → ℕ} (k : ℕ) :
    (uniformOn (Set.univ : Set Ω)).real (X ⁻¹' {k}) =
      (Nat.card {ω : Ω // X ω = k} : ℝ) / Nat.card Ω :=
  uniformOn_univ_real (X ⁻¹' {k})

/-- Random variables intertwined by an equivalence of sample spaces are identically distributed
under the respective uniform measures on `Set.univ`. -/
theorem identDistrib_of_equiv_uniformOn_univ {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] (e : α ≃ β) (f : α → γ) (g : β → γ) (h : ∀ a, g (e a) = f a) :
    IdentDistrib f g (uniformOn (Set.univ : Set α)) (uniformOn (Set.univ : Set β)) := by
  by_cases hα : Finite α
  · have hβ : Finite β := Finite.of_equiv α e
    have hf : Measurable f := measurable_of_finite f
    have hg : Measurable g := measurable_of_finite g
    have he : Measurable e := measurable_of_finite e
    refine ⟨hf.aemeasurable, hg.aemeasurable, ?_⟩
    have hfg : f = g ∘ e := funext fun a ↦ (h a).symm
    rw [hfg, ← Measure.map_map hg he, Equiv.map_uniformOn_univ e]
  · have hα' : Infinite α := not_finite_iff_infinite.mp hα
    have hβ' : Infinite β := Infinite.of_injective e e.injective
    have hmα : uniformOn (Set.univ : Set α) = 0 :=
      (uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ)
    have hmβ : uniformOn (Set.univ : Set β) = 0 :=
      (uniformOn_eq_zero' .univ).2 (Or.inl Set.infinite_univ)
    rw [hmα, hmβ]
    exact ⟨aemeasurable_zero_measure, aemeasurable_zero_measure, by simp⟩

/-- The expectation of a natural-valued random variable under `uniformOn Set.univ` on a finite
space is the average of its values. -/
theorem expectation_natCast_uniformOn_univ {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (X : Ω → ℕ) :
    (uniformOn (Set.univ : Set Ω))[fun ω ↦ (X ω : ℝ)] =
      (∑ ω : Ω, (X ω : ℝ)) / Fintype.card Ω := by
  rw [TauCeti.Probability.integral_uniformOn_univ, smul_eq_mul, div_eq_inv_mul]

/-- Under `uniformOn Set.univ` on a finite additive commutative group, every fiber over an
element in the range of an additive homomorphism has probability `(Nat.card φ.range : ℝ)⁻¹`. -/
theorem uniformOn_univ_preimage_singleton_addMonoidHom {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] (φ : G →+ H)
    {y : H} (hy : y ∈ φ.range) :
    (uniformOn (Set.univ : Set G)).real (φ ⁻¹' {y}) = (Nat.card φ.range : ℝ)⁻¹ := by
  classical
  obtain ⟨x₀, hx₀⟩ := hy
  have hfib : Nat.card {x : G // x ∈ φ ⁻¹' {y}} = Nat.card φ.ker := by
    let e : {x : G // x ∈ φ ⁻¹' {y}} ≃ φ.ker :=
      { toFun := fun x ↦ ⟨x.1 - x₀, by
          simp only [AddMonoidHom.mem_ker, map_sub]
          have hx : φ x.1 = y := x.2
          rw [hx, hx₀, sub_self]⟩
        invFun := fun k ↦ ⟨k.1 + x₀, by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, map_add]
          rw [AddMonoidHom.mem_ker.mp k.2, zero_add, hx₀]⟩
        left_inv := fun x ↦ Subtype.ext (sub_add_cancel x.1 x₀)
        right_inv := fun k ↦ Subtype.ext (add_sub_cancel_right k.1 x₀) }
    exact Nat.card_congr e
  have hkerPos : (Nat.card φ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hmul : (Nat.card φ.ker : ℝ) * Nat.card φ.range = Nat.card G := by
    exact_mod_cast AddSubgroup.card_ker_mul_card_range φ
  rw [uniformOn_univ_real, hfib, ← hmul, div_mul_eq_div_div, div_self hkerPos, one_div]

/-- Under `uniformOn Set.univ` on a finite additive commutative group, the kernel of an additive
homomorphism has probability `(Nat.card φ.range : ℝ)⁻¹`. -/
theorem uniformOn_univ_ker_addMonoidHom {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G] (φ : G →+ H) :
    (uniformOn (Set.univ : Set G)).real {x | φ x = 0} = (Nat.card φ.range : ℝ)⁻¹ :=
  uniformOn_univ_preimage_singleton_addMonoidHom φ (zero_mem φ.range)

/-- Under `uniformOn Set.univ` on a finite additive commutative group, every fiber of a
surjective additive homomorphism has probability `(Nat.card H : ℝ)⁻¹`. -/
theorem uniformOn_univ_preimage_singleton_of_surjective {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {φ : G →+ H} (hφ : Function.Surjective φ) (y : H) :
    (uniformOn (Set.univ : Set G)).real (φ ⁻¹' {y}) = (Nat.card H : ℝ)⁻¹ := by
  rw [uniformOn_univ_preimage_singleton_addMonoidHom φ (hφ y)]
  congr 2
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun z ↦ hφ z)

/-- A surjective additive homomorphism between finite additive commutative groups pushes forward
`uniformOn Set.univ` to `uniformOn Set.univ`. -/
theorem uniformOn_map_surjective_addMonoidHom {G H : Type*} [AddCommGroup G]
    [AddCommGroup H] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Finite H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (φ : G →+ H) (hφ : Function.Surjective φ) :
    (uniformOn (Set.univ : Set G)).map φ = uniformOn (Set.univ : Set H) := by
  have _ : Nonempty H := ⟨φ 0⟩
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := G)
  let _ := instIsProbabilityMeasure_uniformOn_univ (Ω := H)
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [Measure.map_apply (measurable_of_finite φ) (measurableSet_singleton y)]
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  rw [← measureReal_def, ← measureReal_def,
    uniformOn_univ_preimage_singleton_of_surjective hφ y, uniformOn_univ_real]
  let _ : Unique {x : H // x ∈ ({y} : Set H)} := ⟨⟨⟨y, rfl⟩⟩, fun z ↦ Subtype.ext z.2⟩
  rw [Nat.card_unique (α := {x : H // x ∈ ({y} : Set H)}), Nat.cast_one, one_div]

/-- The uniform measure on `Set.univ` of a finite product of finite discrete spaces equals the
product measure `Measure.pi` of the coordinate uniform measures. -/
theorem uniformOn_univ_pi_eq_measurePi {ι : Type*} [Fintype ι] (V : ι → Type*)
    [∀ i, Finite (V i)] [∀ i, MeasurableSpace (V i)] [∀ i, MeasurableSingletonClass (V i)] :
    uniformOn (Set.univ : Set (Π i, V i)) =
      Measure.pi (fun i ↦ uniformOn (Set.univ : Set (V i))) := by
  classical
  let _ : ∀ i, Fintype (V i) := fun i ↦ Fintype.ofFinite (V i)
  let _ : Fintype (Π i, V i) := inferInstance
  refine Measure.ext_of_singleton fun f ↦ ?_
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_pi, Nat.cast_prod,
    Measure.pi_singleton]
  simp_rw [uniformOn_univ, Measure.count_singleton]
  rw [ENNReal.prod_div_distrib_of_ne_top (fun i _ ↦ ENNReal.natCast_ne_top _),
    Finset.prod_const_one]

/-- On a finite sample space and finite index type, the uniform expectation of the fiber
cardinality of a relation equals the sum of the slice probabilities. -/
theorem expectation_card_fiber_uniformOn_univ {α β : Type*} [Finite α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α] (P : α → β → Prop) :
    (uniformOn (Set.univ : Set α))[fun a ↦ (Nat.card {b : β // P a b} : ℝ)] =
      ∑ b : β, (uniformOn (Set.univ : Set α)).real {a | P a b} := by
  cases nonempty_fintype α
  classical
  have hsum : ∑ a : α, (Nat.card {b : β // P a b} : ℝ) =
      ∑ b : β, (Nat.card {a : α // P a b} : ℝ) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_comm]
  rw [expectation_natCast_uniformOn_univ (fun a ↦ Nat.card {b : β // P a b}), hsum, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [uniformOn_univ_real, Nat.card_eq_fintype_card (α := α)]
  rfl

/-! ### 2. PGF expansions and moment derivative bridges -/

private theorem integrable_exp_one_map_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    Integrable (fun k : ℕ ↦ Real.exp (1 * (k : ℝ))) (μ.map X) := by
  have _ : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have hae : ∀ᵐ k ∂(μ.map X), k ≤ N :=
    (ae_map_iff hX .of_discrete).2 (Filter.Eventually.of_forall hXN)
  refine (integrable_const (Real.exp N)).mono' (Measurable.aestronglyMeasurable .of_discrete) ?_
  filter_upwards [hae] with k hk
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact Real.exp_le_exp.mpr (Nat.cast_le.mpr hk)

/-- The probability-generating function of a bounded natural-valued random variable under a finite
measure is a finite polynomial in `t`. -/
theorem pgf_eq_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) (t : ℝ) :
    TauCeti.Probability.pgf X μ t =
      ∑ k ∈ Finset.range (N + 1), μ.real (X ⁻¹' {k}) * t ^ k := by
  have _ : IsFiniteMeasure (μ.map X) := Measure.isFiniteMeasure_map μ X
  have hae : ∀ᵐ k ∂(μ.map X), k ≤ N :=
    (ae_map_iff hX .of_discrete).2 (Filter.Eventually.of_forall hXN)
  let M : ℝ := (Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩ fun k ↦ |t| ^ k
  have hInt : Integrable (fun k : ℕ ↦ t ^ k) (μ.map X) := by
    refine (integrable_const M).mono' (Measurable.aestronglyMeasurable .of_discrete) ?_
    filter_upwards [hae] with k hk
    rw [Real.norm_eq_abs, abs_pow]
    exact Finset.le_sup' (fun j ↦ |t| ^ j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hsum := TauCeti.Probability.hasSum_pgf_of_integrable (μ.map X) hInt
  rw [TauCeti.Probability.pgf_map hX] at hsum
  rw [← hsum.tsum_eq, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k),
      ← measureReal_def]
  · intro k hk
    have hgt : N < k := by simpa [Finset.mem_range] using hk
    have hnull : (μ.map X) {k} = 0 := by
      refine measure_mono_null (fun j hj ↦ ?_) (ae_iff.mp hae)
      simp only [Set.mem_singleton_iff] at hj
      subst hj
      exact Nat.not_le.mpr hgt
    simp [measureReal_def, hnull]

/-- Infinite-series representation of the probability-generating function of a bounded
natural-valued random variable under a finite measure. -/
theorem pgf_eq_tsum_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) (t : ℝ) :
    TauCeti.Probability.pgf X μ t = ∑' k : ℕ, μ.real (X ⁻¹' {k}) * t ^ k := by
  rw [pgf_eq_sum_range hX hXN t, tsum_eq_sum]
  intro k hk
  have hgt : N < k := by simpa [Finset.mem_range] using hk
  have hempty : X ⁻¹' {k} = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    intro hω
    exact (hgt.trans_le (hω ▸ hXN ω)).false
  simp [hempty]

/-- The probability-generating function of a bounded natural-valued random variable under the
uniform measure on `Set.univ` of a finite space is a finite polynomial in `t`. -/
theorem pgf_uniformOn_univ_eq_sum {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {X : Ω → ℕ} {N : ℕ} (hXN : ∀ ω, X ω ≤ N) (t : ℝ) :
    TauCeti.Probability.pgf X (uniformOn (Set.univ : Set Ω)) t =
      ∑ k ∈ Finset.range (N + 1), (uniformOn (Set.univ : Set Ω)).real (X ⁻¹' {k}) * t ^ k :=
  pgf_eq_sum_range (measurable_of_finite X).aemeasurable hXN t

/-- Infinite-series representation of the probability-generating function of a bounded
natural-valued random variable under `uniformOn Set.univ` of a finite space. -/
theorem pgf_uniformOn_univ_eq_tsum {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {X : Ω → ℕ} {N : ℕ} (hXN : ∀ ω, X ω ≤ N) (t : ℝ) :
    TauCeti.Probability.pgf X (uniformOn (Set.univ : Set Ω)) t =
      ∑' k : ℕ, (uniformOn (Set.univ : Set Ω)).real (X ⁻¹' {k}) * t ^ k :=
  pgf_eq_tsum_of_le (measurable_of_finite X).aemeasurable hXN t

/-- The expectation of a bounded natural-valued random variable under a finite measure equals the
derivative of its probability-generating function at `1`. -/
theorem expectation_natCast_eq_deriv_pgf_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    μ[fun ω ↦ (X ω : ℝ)] = deriv (TauCeti.Probability.pgf X μ) 1 := by
  have hExp := integrable_exp_one_map_of_le hX hXN
  have hderiv := TauCeti.Probability.iteratedDeriv_pgf_one (ν := μ.map X) zero_lt_one hExp 1
  rw [iteratedDeriv_one] at hderiv
  have hfun : TauCeti.Probability.pgf id (μ.map X) = TauCeti.Probability.pgf X μ :=
    funext (TauCeti.Probability.pgf_map hX)
  rw [hfun] at hderiv
  rw [hderiv, integral_map hX (Measurable.aestronglyMeasurable .of_discrete)]
  simp

/-- The expectation of a natural-valued random variable on a finite space under a finite measure
equals the derivative of its probability-generating function at `1`. -/
theorem expectation_natCast_eq_deriv_pgf_one_of_finite {Ω : Type*} [Finite Ω]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → ℕ}
    (hX : AEMeasurable X μ) :
    μ[fun ω ↦ (X ω : ℝ)] = deriv (TauCeti.Probability.pgf X μ) 1 := by
  classical
  cases nonempty_fintype Ω
  exact expectation_natCast_eq_deriv_pgf_one hX (fun ω ↦ Finset.le_sup (Finset.mem_univ ω))

/-- The expectation of a bounded natural-valued random variable under a finite measure is the
weighted sum of its level-set probabilities. -/
theorem expectation_natCast_eq_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    μ[fun ω ↦ (X ω : ℝ)] =
      ∑ k ∈ Finset.range (N + 1), (k : ℝ) * μ.real (X ⁻¹' {k}) := by
  rw [expectation_natCast_eq_deriv_pgf_one hX hXN]
  have hpgf : TauCeti.Probability.pgf X μ =
      fun t ↦ ∑ k ∈ Finset.range (N + 1), μ.real (X ⁻¹' {k}) * t ^ k :=
    funext (pgf_eq_sum_range hX hXN)
  have hhas : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (N + 1), μ.real (X ⁻¹' {k}) * t ^ k)
      (∑ k ∈ Finset.range (N + 1), μ.real (X ⁻¹' {k}) * ((k : ℝ) * (1 : ℝ) ^ (k - 1))) 1 :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_pow k 1).const_mul (μ.real (X ⁻¹' {k}))
  rw [hpgf, hhas.deriv]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

private theorem memLp_two_natCast_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    MemLp (fun ω ↦ (X ω : ℝ)) 2 μ := by
  refine memLp_of_bounded (a := 0) (b := (N : ℝ)) ?_
    (Measurable.aestronglyMeasurable .of_discrete |>.comp_aemeasurable hX) 2
  exact Filter.Eventually.of_forall fun ω ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (hXN ω)⟩

/-- Variance of a bounded natural-valued random variable under a probability measure expressed via
the second and first moments. -/
theorem variance_natCast_eq_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    Var[fun ω ↦ (X ω : ℝ); μ] =
      μ[fun ω ↦ (X ω : ℝ) ^ 2] - μ[fun ω ↦ (X ω : ℝ)] ^ 2 :=
  variance_eq_sub (memLp_two_natCast_of_le hX hXN)

/-- Variance of a natural-valued random variable on a finite space under a probability measure
expressed via the second and first moments. -/
theorem variance_natCast_eq_sub_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) :
    Var[fun ω ↦ (X ω : ℝ); μ] =
      μ[fun ω ↦ (X ω : ℝ) ^ 2] - μ[fun ω ↦ (X ω : ℝ)] ^ 2 := by
  classical
  cases nonempty_fintype Ω
  exact variance_natCast_eq_sub hX (fun ω ↦ Finset.le_sup (Finset.mem_univ ω))

/-- Variance of a bounded natural-valued random variable under a probability measure expressed via
the first and second derivatives of its probability-generating function at `1`. -/
theorem variance_natCast_eq_deriv_pgf {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) {N : ℕ} (hXN : ∀ ω, X ω ≤ N) :
    Var[fun ω ↦ (X ω : ℝ); μ] =
      deriv (deriv (TauCeti.Probability.pgf X μ)) 1 +
        deriv (TauCeti.Probability.pgf X μ) 1 -
        deriv (TauCeti.Probability.pgf X μ) 1 ^ 2 := by
  have hExp := integrable_exp_one_map_of_le hX hXN
  have hderiv2 := TauCeti.Probability.iteratedDeriv_pgf_one (ν := μ.map X) zero_lt_one hExp 2
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hderiv2
  have hfun : TauCeti.Probability.pgf id (μ.map X) = TauCeti.Probability.pgf X μ :=
    funext (TauCeti.Probability.pgf_map hX)
  rw [hfun] at hderiv2
  have hInt1 : Integrable (fun ω ↦ (X ω : ℝ)) μ :=
    (memLp_two_natCast_of_le hX hXN).integrable one_le_two
  have hInt2 : Integrable (fun ω ↦ (X ω : ℝ) ^ 2) μ :=
    (memLp_two_natCast_of_le hX hXN).integrable_sq
  have hmap2 : deriv (deriv (TauCeti.Probability.pgf X μ)) 1 =
      μ[fun ω ↦ (X ω : ℝ) ^ 2] - μ[fun ω ↦ (X ω : ℝ)] := by
    rw [hderiv2, integral_map hX (Measurable.aestronglyMeasurable .of_discrete)]
    simp only [Nat.cast_descFactorial_two]
    have hmul : (fun ω ↦ (X ω : ℝ) * ((X ω : ℝ) - 1)) =
        fun ω ↦ (X ω : ℝ) ^ 2 - (X ω : ℝ) := by
      ext ω
      ring
    rw [hmul, integral_sub hInt2 hInt1]
  rw [variance_natCast_eq_sub hX hXN, hmap2,
    ← expectation_natCast_eq_deriv_pgf_one hX hXN]
  ring

/-- Variance of a natural-valued random variable on a finite space under a probability measure
expressed via the first and second derivatives of its probability-generating function at `1`. -/
theorem variance_natCast_eq_deriv_pgf_of_finite {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℕ} (hX : AEMeasurable X μ) :
    Var[fun ω ↦ (X ω : ℝ); μ] =
      deriv (deriv (TauCeti.Probability.pgf X μ)) 1 +
        deriv (TauCeti.Probability.pgf X μ) 1 -
        deriv (TauCeti.Probability.pgf X μ) 1 ^ 2 := by
  classical
  cases nonempty_fintype Ω
  exact variance_natCast_eq_deriv_pgf hX (fun ω ↦ Finset.le_sup (Finset.mem_univ ω))

end Papers.arxiv_2308_14580
