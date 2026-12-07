module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Hypercube Markov Semigroup, Fisher Information Decay, and Modified Log-Sobolev Inequality

This module formalizes the continuous-time simple random walk semigroup on the discrete hypercube
`Fin N → Bool`, discrete (modified) Fisher information and its additivity across dimensions,
entropy dissipation (de Bruijn identity), exponential decay of Fisher information along the
semigroup flow, and the Bobkov–Tetali modified log-Sobolev inequality from Section 3 of
Courtade–Fathi (`arXiv:2312.01368`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_01368.flipCoord`, `Papers.arxiv_2312_01368.hypercubeUniformMeasure`,
  `Papers.arxiv_2312_01368.hypercubeDensity`,
  `Papers.arxiv_2312_01368.toReal_klDiv_hypercubeUniformMeasure`: hypercube coordinate flip,
  uniform Bernoulli product measure, relative density, and discrete relative entropy formula.
* `Papers.arxiv_2312_01368.hypercubeFisherInfo`,
  `Papers.arxiv_2312_01368.hypercubeFisherInfo_nonneg`,
  `Papers.arxiv_2312_01368.hypercubeProdMeasure`,
  `Papers.arxiv_2312_01368.hypercubeFisherInfo_add`: discrete modified Fisher information,
  nonnegativity, and dimension additivity on product measures.
* `Papers.arxiv_2312_01368.hypercubeStepProb`, `Papers.arxiv_2312_01368.hypercubeTransProb`,
  `Papers.arxiv_2312_01368.hypercubeFlow`,
  `Papers.arxiv_2312_01368.hasDerivAt_klDiv_hypercubeFlow`,
  `Papers.arxiv_2312_01368.klDiv_eq_klDiv_hypercubeFlow_add_integral`: hypercube heat semigroup
  and entropy dissipation identity.
* `Papers.arxiv_2312_01368.hypercubeFisherInfo_flow_le`,
  `Papers.arxiv_2312_01368.klDiv_le_klDiv_hypercubeFlow_add_fisherInfo`,
  `Papers.arxiv_2312_01368.tendsto_klDiv_hypercubeFlow_atTop`,
  `Papers.arxiv_2312_01368.hypercube_modified_log_sobolev`: exponential decay of discrete
  Fisher information and the Bobkov–Tetali modified log-Sobolev inequality.
-/

public section

namespace Papers.arxiv_2312_01368

open MeasureTheory Filter Topology
open scoped ENNReal

/-! ### Hypercube State Space, Coordinate Flip, and Uniform Measure -/

/-- Flip the `i`-th coordinate of a point `x : Fin N → Bool` on the `N`-dimensional hypercube. -/
def flipCoord {N : ℕ} (x : Fin N → Bool) (i : Fin N) : Fin N → Bool :=
  Function.update x i (!x i)

/-- Definitional unfolding of `flipCoord`. -/
theorem flipCoord_def {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    flipCoord x i = Function.update x i (!x i) := by rfl

/-- Evaluating `flipCoord x i` at the flipped coordinate `i` negates `x i`. -/
@[simp]
theorem flipCoord_apply_same {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    flipCoord x i i = !x i := by
  simp [flipCoord]

/-- Evaluating `flipCoord x i` at `j ≠ i` leaves `x j` unchanged. -/
@[simp]
theorem flipCoord_apply_of_ne {N : ℕ} (x : Fin N → Bool) {i j : Fin N} (h : j ≠ i) :
    flipCoord x i j = x j := by
  simp [flipCoord, h]

/-- Flipping the same coordinate twice recovers the original configuration. -/
@[simp]
theorem flipCoord_flipCoord {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    flipCoord (flipCoord x i) i = x := by
  ext j; by_cases h : j = i <;> simp [h]

/-- `flipCoord · i` is an involution on `Fin N → Bool`. -/
theorem flipCoord_involutive {N : ℕ} (i : Fin N) :
    Function.Involutive (fun x : Fin N → Bool ↦ flipCoord x i) :=
  fun x ↦ flipCoord_flipCoord x i

/-- `x` and `flipCoord x i` are adjacent in `SimpleGraph.hypercubeGraph N`. -/
theorem hypercubeGraph_adj_flipCoord {N : ℕ} (x : Fin N → Bool) (i : Fin N) :
    (SimpleGraph.hypercubeGraph N).Adj x (flipCoord x i) :=
  SimpleGraph.hypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, flipCoord_def x i⟩

/-- Adjacency in `SimpleGraph.hypercubeGraph N` is equivalent to differing by a single
coordinate flip `flipCoord`. -/
theorem hypercubeGraph_adj_iff_exists_flipCoord {N : ℕ} {x y : Fin N → Bool} :
    (SimpleGraph.hypercubeGraph N).Adj x y ↔ ∃ i : Fin N, y = flipCoord x i :=
  SimpleGraph.hypercubeGraph_adj_iff_exists_update_not

/-- Uniform Bernoulli product probability measure on `Fin N → Bool`, assigning mass `2 ^ (-N)`
to each vertex. -/
noncomputable def hypercubeUniformMeasure (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.count.withDensity fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ)))

/-- Definitional unfolding of `hypercubeUniformMeasure`. -/
theorem hypercubeUniformMeasure_def (N : ℕ) :
    hypercubeUniformMeasure N =
      Measure.count.withDensity fun _ ↦ ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ))) := by rfl

/-- Singleton `ℝ≥0∞`-measure under `hypercubeUniformMeasure N`. -/
@[simp]
theorem hypercubeUniformMeasure_apply_singleton (N : ℕ) (x : Fin N → Bool) :
    hypercubeUniformMeasure N {x} = ENNReal.ofReal ((2 : ℝ) ^ (-(N : ℤ))) := by
  rw [hypercubeUniformMeasure_def, withDensity_apply _ (measurableSet_singleton x),
    lintegral_singleton]
  simp

/-- Singleton real mass under `hypercubeUniformMeasure N`. -/
@[simp]
theorem hypercubeUniformMeasure_real_singleton (N : ℕ) (x : Fin N → Bool) :
    (hypercubeUniformMeasure N).real {x} = (2 : ℝ) ^ (-(N : ℤ)) := by
  simp [Measure.real]

/-- `hypercubeUniformMeasure N` is a probability measure on `Fin N → Bool`. -/
instance isProbabilityMeasure_hypercubeUniformMeasure (N : ℕ) :
    IsProbabilityMeasure (hypercubeUniformMeasure N) where
  measure_univ := by
    have huniv : (⋃ x ∈ (Finset.univ : Finset (Fin N → Bool)), ({x} : Set (Fin N → Bool))) =
        Set.univ := by ext x; simp
    rw [← huniv, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun x _ ↦ measurableSet_singleton x)]
    simp only [hypercubeUniformMeasure_apply_singleton, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2 : (2 : ℝ≥0∞) ^ N = ENNReal.ofReal ((2 : ℝ) ^ N) := by
      rw [ENNReal.ofReal_pow (by positivity)]; norm_num
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← zpow_natCast,
      ← zpow_add₀ (by positivity : (2 : ℝ) ≠ 0)]
    simp

/-- Density `ρ(x) = 2 ^ N * ν.real {x}` of a measure `ν` with respect to
`hypercubeUniformMeasure N`. -/
noncomputable def hypercubeDensity (N : ℕ) (ν : Measure (Fin N → Bool))
    (x : Fin N → Bool) : ℝ :=
  (2 : ℝ) ^ N * ν.real {x}

/-- Definitional unfolding of `hypercubeDensity`. -/
theorem hypercubeDensity_def (N : ℕ) (ν : Measure (Fin N → Bool)) (x : Fin N → Bool) :
    hypercubeDensity N ν x = (2 : ℝ) ^ N * ν.real {x} := by rfl

/-- `hypercubeDensity` is nonnegative. -/
theorem hypercubeDensity_nonneg (N : ℕ) (ν : Measure (Fin N → Bool)) (x : Fin N → Bool) :
    0 ≤ hypercubeDensity N ν x := by
  rw [hypercubeDensity_def]; positivity

/-- Positivity of `hypercubeDensity N ν x` is equivalent to positivity of `ν.real {x}`. -/
theorem hypercubeDensity_pos_iff (N : ℕ) (ν : Measure (Fin N → Bool)) (x : Fin N → Bool) :
    0 < hypercubeDensity N ν x ↔ 0 < ν.real {x} := by
  rw [hypercubeDensity_def]; exact mul_pos_iff_of_pos_left (by positivity)

/-- The density of `hypercubeUniformMeasure N` with respect to itself is identically `1`. -/
@[simp]
theorem hypercubeDensity_uniform (N : ℕ) (x : Fin N → Bool) :
    hypercubeDensity N (hypercubeUniformMeasure N) x = 1 := by
  rw [hypercubeDensity_def, hypercubeUniformMeasure_real_singleton, ← zpow_natCast,
    ← zpow_add₀ (by positivity)]
  simp

private lemma sum_real_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (ν : Measure α) [IsProbabilityMeasure ν] :
    ∑ x : α, ν.real {x} = 1 := by
  have h : ∑ x : α, ν.real {x} = ν.real Set.univ := by
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top ν {x}), sum_measure_singleton,
      Finset.coe_univ]
  rw [h, probReal_univ]

private lemma sum_mul_const_real {ι : Type*} {s : Finset ι} (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) * c = ∑ i ∈ s, f i * c :=
  Finset.sum_mul s f c

private lemma const_mul_sum_real {ι : Type*} {s : Finset ι} (c : ℝ) (f : ι → ℝ) :
    c * (∑ i ∈ s, f i) = ∑ i ∈ s, c * f i :=
  Finset.mul_sum s f c

/-- The sum of `hypercubeDensity N ν x` over `Fin N → Bool` equals `2 ^ N` for any probability
measure `ν`. -/
theorem sum_hypercubeDensity (N : ℕ) (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] :
    ∑ x : Fin N → Bool, hypercubeDensity N ν x = (2 : ℝ) ^ N := by
  simp_rw [hypercubeDensity_def, ← const_mul_sum_real, sum_real_singleton_eq_one, mul_one]

/-- Real-valued Kullback–Leibler divergence `H(ν | μ)` of a probability measure `ν` with respect
to `hypercubeUniformMeasure N`. -/
theorem toReal_klDiv_hypercubeUniformMeasure (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] :
    (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal =
      ∑ x : Fin N → Bool, ν.real {x} * Real.log (hypercubeDensity N ν x) := by
  have hac : ν ≪ hypercubeUniformMeasure N := by
    intro s hs
    have hempty : s = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hle : hypercubeUniformMeasure N {x} ≤ hypercubeUniformMeasure N s :=
        measure_mono (Set.singleton_subset_iff.mpr hx)
      rw [hs, nonpos_iff_eq_zero, hypercubeUniformMeasure_apply_singleton,
        ENNReal.ofReal_eq_zero] at hle
      exact not_le_of_gt (zpow_pos (by positivity) _) hle
    simp [hempty]
  rw [InformationTheory.toReal_klDiv_of_measure_eq hac (by simp),
    MeasureTheory.integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [smul_eq_mul, MeasureTheory.Measure.llr_eq_log_real_div_real_singleton ν
    (hypercubeUniformMeasure N) x (by simp) (measure_ne_top _ _)]
  congr 2
  rw [hypercubeUniformMeasure_real_singleton, hypercubeDensity_def, div_eq_mul_inv,
    ← zpow_natCast, ← zpow_neg, neg_neg, mul_comm]

/-! ### Discrete Modified Fisher Information and Dimension Additivity -/

private noncomputable def symmLogGrad (a b : ℝ) : ℝ :=
  (a - b) * (Real.log a - Real.log b)

private lemma symmLogGrad_symm (a b : ℝ) : symmLogGrad b a = symmLogGrad a b := by
  simp only [symmLogGrad]; ring

private lemma symmLogGrad_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ symmLogGrad a b := by
  rcases le_total a b with hab | hba
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
      (sub_nonpos.mpr (Real.log_le_log ha hab))
  · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb hba))

/-- Discrete (modified) Fisher information
`I(ν | μ) = (1 / 2) ∑_{x, i} (ρ(x^i) - ρ(x)) (log ρ(x^i) - log ρ(x)) μ(x)` on `Fin N → Bool`. -/
noncomputable def hypercubeFisherInfo (N : ℕ) (ν : Measure (Fin N → Bool)) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin N → Bool, ∑ i : Fin N,
    (hypercubeDensity N ν (flipCoord x i) - hypercubeDensity N ν x) *
      (Real.log (hypercubeDensity N ν (flipCoord x i)) -
        Real.log (hypercubeDensity N ν x)) *
      (hypercubeUniformMeasure N).real {x}

/-- Definitional unfolding of `hypercubeFisherInfo`. -/
theorem hypercubeFisherInfo_def (N : ℕ) (ν : Measure (Fin N → Bool)) :
    hypercubeFisherInfo N ν =
      (1 / 2 : ℝ) * ∑ x : Fin N → Bool, ∑ i : Fin N,
        (hypercubeDensity N ν (flipCoord x i) - hypercubeDensity N ν x) *
          (Real.log (hypercubeDensity N ν (flipCoord x i)) -
            Real.log (hypercubeDensity N ν x)) *
          (hypercubeUniformMeasure N).real {x} := by rfl

private lemma hypercubeFisherInfo_eq_symmLogGrad (N : ℕ) (ν : Measure (Fin N → Bool)) :
    hypercubeFisherInfo N ν =
      (1 / 2 : ℝ) * ∑ x : Fin N → Bool, ∑ i : Fin N,
        symmLogGrad (hypercubeDensity N ν (flipCoord x i)) (hypercubeDensity N ν x) *
          (hypercubeUniformMeasure N).real {x} := by rfl

/-- The discrete Fisher information of `hypercubeUniformMeasure N` vanishes. -/
@[simp]
theorem hypercubeFisherInfo_uniform (N : ℕ) :
    hypercubeFisherInfo N (hypercubeUniformMeasure N) = 0 := by
  simp [hypercubeFisherInfo_def]

/-- Nonnegativity of `hypercubeFisherInfo N ν` for strictly positive measures `ν`. -/
theorem hypercubeFisherInfo_nonneg (N : ℕ) (ν : Measure (Fin N → Bool))
    (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}) :
    0 ≤ hypercubeFisherInfo N ν := by
  rw [hypercubeFisherInfo_eq_symmLogGrad]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun i _ ↦ ?_)
  exact mul_nonneg (symmLogGrad_nonneg ((hypercubeDensity_pos_iff N ν _).mpr (hpos _))
    ((hypercubeDensity_pos_iff N ν _).mpr (hpos _))) (by positivity)

/-- Product measure on `Fin (M + N) → Bool` obtained by concatenating coordinates from
`Fin M → Bool` and `Fin N → Bool` via `Fin.append`. -/
noncomputable def hypercubeProdMeasure (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) : Measure (Fin (M + N) → Bool) :=
  (ν₁.prod ν₂).map fun p : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append p.1 p.2

/-- Definitional unfolding of `hypercubeProdMeasure`. -/
theorem hypercubeProdMeasure_def (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) :
    hypercubeProdMeasure M N ν₁ ν₂ =
      (ν₁.prod ν₂).map fun p : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append p.1 p.2 := by rfl

private def appendCoordEquiv (M N : ℕ) :
    (Fin M → Bool) × (Fin N → Bool) ≃ (Fin (M + N) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun z := (fun i ↦ z (Fin.castAdd N i), fun j ↦ z (Fin.natAdd M j))
  left_inv p := by ext i <;> simp
  right_inv z := by ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Singleton real mass of `hypercubeProdMeasure M N ν₁ ν₂`. -/
@[simp]
theorem hypercubeProdMeasure_real_singleton (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) (z : Fin (M + N) → Bool) :
    (hypercubeProdMeasure M N ν₁ ν₂).real {z} =
      ν₁.real {fun i ↦ z (Fin.castAdd N i)} * ν₂.real {fun j ↦ z (Fin.natAdd M j)} := by
  let x₁ : Fin M → Bool := fun i ↦ z (Fin.castAdd N i)
  let x₂ : Fin N → Bool := fun j ↦ z (Fin.natAdd M j)
  have hpre : ((fun p : (Fin M → Bool) × (Fin N → Bool) ↦ Fin.append p.1 p.2) ⁻¹' {z}) =
      ({x₁} : Set (Fin M → Bool)) ×ˢ ({x₂} : Set (Fin N → Bool)) := by
    ext p; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
    constructor
    · intro hp; subst hp; exact ⟨by ext i; simp [x₁], by ext j; simp [x₂]⟩
    · rintro ⟨hp1, hp2⟩; rw [hp1, hp2]; exact (appendCoordEquiv M N).right_inv z
  rw [hypercubeProdMeasure_def, Measure.real,
    Measure.map_apply (measurable_of_finite _) (measurableSet_singleton z), hpre,
    Measure.prod_prod, ENNReal.toReal_mul]
  rfl

/-- `hypercubeProdMeasure M N ν₁ ν₂` is a probability measure whenever `ν₁` and `ν₂` are. -/
instance isProbabilityMeasure_hypercubeProdMeasure (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    IsProbabilityMeasure (hypercubeProdMeasure M N ν₁ ν₂) where
  measure_univ := by
    rw [hypercubeProdMeasure_def, Measure.map_apply (measurable_of_finite _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Density factorization for `hypercubeProdMeasure M N ν₁ ν₂`. -/
theorem hypercubeDensity_hypercubeProdMeasure (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) (z : Fin (M + N) → Bool) :
    hypercubeDensity (M + N) (hypercubeProdMeasure M N ν₁ ν₂) z =
      hypercubeDensity M ν₁ (fun i ↦ z (Fin.castAdd N i)) *
        hypercubeDensity N ν₂ (fun j ↦ z (Fin.natAdd M j)) := by
  rw [hypercubeDensity_def, hypercubeProdMeasure_real_singleton, hypercubeDensity_def,
    hypercubeDensity_def, pow_add]
  ring

private lemma flipCoord_append_castAdd {M N : ℕ} (x₁ : Fin M → Bool) (x₂ : Fin N → Bool)
    (i : Fin M) :
    flipCoord (Fin.append x₁ x₂) (Fin.castAdd N i) = Fin.append (flipCoord x₁ i) x₂ := by
  ext k; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · by_cases h : i' = i
    · subst h; simp
    · have hk : Fin.castAdd N i' ≠ Fin.castAdd N i := by
        intro h'
        have hval := congrArg Fin.val h'
        simp only [Fin.val_castAdd] at hval
        exact h (Fin.ext hval)
      simp [h, hk]
  · have hk : Fin.natAdd M j' ≠ Fin.castAdd N i := by
      intro h'
      have hval := congrArg Fin.val h'
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hval
      omega
    simp [hk]

private lemma flipCoord_append_natAdd {M N : ℕ} (x₁ : Fin M → Bool) (x₂ : Fin N → Bool)
    (j : Fin N) :
    flipCoord (Fin.append x₁ x₂) (Fin.natAdd M j) = Fin.append x₁ (flipCoord x₂ j) := by
  ext k; refine Fin.addCases (fun i' ↦ ?_) (fun j' ↦ ?_) k
  · have hk : Fin.castAdd N i' ≠ Fin.natAdd M j := by
      intro h'
      have hval := congrArg Fin.val h'
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
    simp [hk]
  · by_cases h : j' = j
    · subst h; simp
    · have hk : Fin.natAdd M j' ≠ Fin.natAdd M j := by
        intro h'
        have hval := congrArg Fin.val h'
        simp only [Fin.val_natAdd] at hval
        exact h (Fin.ext (by omega))
      simp [h, hk]

private lemma symmLogGrad_mul_right {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    symmLogGrad (a * c) (b * c) = symmLogGrad a b * c := by
  simp only [symmLogGrad]; rw [Real.log_mul ha.ne' hc.ne', Real.log_mul hb.ne' hc.ne']; ring

private lemma symmLogGrad_mul_left {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    symmLogGrad (a * b) (a * c) = a * symmLogGrad b c := by
  simp only [symmLogGrad]; rw [Real.log_mul ha.ne' hb.ne', Real.log_mul ha.ne' hc.ne']; ring

/-- Dimension additivity of discrete Fisher information:
`I(ν₁ ⊗ ν₂ | μ_{M + N}) = I(ν₁ | μ_M) + I(ν₂ | μ_N)`. -/
theorem hypercubeFisherInfo_add (M N : ℕ) (ν₁ : Measure (Fin M → Bool))
    (ν₂ : Measure (Fin N → Bool)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (hpos₁ : ∀ x₁ : Fin M → Bool, 0 < ν₁.real {x₁})
    (hpos₂ : ∀ x₂ : Fin N → Bool, 0 < ν₂.real {x₂}) :
    hypercubeFisherInfo (M + N) (hypercubeProdMeasure M N ν₁ ν₂) =
      hypercubeFisherInfo M ν₁ + hypercubeFisherInfo N ν₂ := by
  rw [hypercubeFisherInfo_eq_symmLogGrad, hypercubeFisherInfo_eq_symmLogGrad,
    hypercubeFisherInfo_eq_symmLogGrad, ← mul_add]
  congr 1
  rw [← Equiv.sum_comp (appendCoordEquiv M N)]
  simp only [Fintype.sum_prod_type, appendCoordEquiv, Equiv.coe_fn_mk, Fin.sum_univ_add,
    Finset.sum_add_distrib]
  have hpowN : (2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by positivity)]; simp
  have hpowM : (2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ M = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by positivity)]; simp
  congr 1
  · refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.sum_comm]
    have hterm : ∀ (x₂ : Fin N → Bool) (i : Fin M),
        symmLogGrad
          (hypercubeDensity (M + N) (hypercubeProdMeasure M N ν₁ ν₂)
            (flipCoord (Fin.append x₁ x₂) (Fin.castAdd N i)))
          (hypercubeDensity (M + N) (hypercubeProdMeasure M N ν₁ ν₂) (Fin.append x₁ x₂)) *
        (hypercubeUniformMeasure (M + N)).real {Fin.append x₁ x₂} =
        (symmLogGrad (hypercubeDensity M ν₁ (flipCoord x₁ i)) (hypercubeDensity M ν₁ x₁) *
          (hypercubeUniformMeasure M).real {x₁}) * ν₂.real {x₂} := by
      intro x₂ i
      rw [flipCoord_append_castAdd, hypercubeDensity_hypercubeProdMeasure,
        hypercubeDensity_hypercubeProdMeasure]
      have hl : ∀ f : Fin M → Bool, (fun i' ↦ Fin.append f x₂ (Fin.castAdd N i')) = f :=
        fun f ↦ by ext i'; simp
      have hr : ∀ f : Fin M → Bool, (fun j' ↦ Fin.append f x₂ (Fin.natAdd M j')) = x₂ :=
        fun f ↦ by ext j'; simp
      rw [hl, hl, hr, hr, symmLogGrad_mul_right
        ((hypercubeDensity_pos_iff M ν₁ _).mpr (hpos₁ _))
        ((hypercubeDensity_pos_iff M ν₁ _).mpr (hpos₁ _))
        ((hypercubeDensity_pos_iff N ν₂ _).mpr (hpos₂ _)),
        hypercubeUniformMeasure_real_singleton, hypercubeUniformMeasure_real_singleton,
        hypercubeDensity_def N ν₂ x₂, Nat.cast_add, neg_add, zpow_add₀ (by positivity)]
      have hrearr : ∀ a b c : ℝ,
          a * ((2 : ℝ) ^ N * b) * (c * (2 : ℝ) ^ (-(N : ℤ))) =
            a * c * b * ((2 : ℝ) ^ (-(N : ℤ)) * (2 : ℝ) ^ N) := fun a b c ↦ by ring
      rw [hrearr, hpowN, mul_one]
    simp_rw [hterm, ← const_mul_sum_real, sum_real_singleton_eq_one, mul_one]
  · have hterm : ∀ (x₁ : Fin M → Bool) (x₂ : Fin N → Bool) (j : Fin N),
        symmLogGrad
          (hypercubeDensity (M + N) (hypercubeProdMeasure M N ν₁ ν₂)
            (flipCoord (Fin.append x₁ x₂) (Fin.natAdd M j)))
          (hypercubeDensity (M + N) (hypercubeProdMeasure M N ν₁ ν₂) (Fin.append x₁ x₂)) *
        (hypercubeUniformMeasure (M + N)).real {Fin.append x₁ x₂} =
        ν₁.real {x₁} * (symmLogGrad (hypercubeDensity N ν₂ (flipCoord x₂ j))
          (hypercubeDensity N ν₂ x₂) * (hypercubeUniformMeasure N).real {x₂}) := by
      intro x₁ x₂ j
      rw [flipCoord_append_natAdd, hypercubeDensity_hypercubeProdMeasure,
        hypercubeDensity_hypercubeProdMeasure]
      have hl : ∀ g : Fin N → Bool, (fun i' ↦ Fin.append x₁ g (Fin.castAdd N i')) = x₁ :=
        fun g ↦ by ext i'; simp
      have hr : ∀ g : Fin N → Bool, (fun j' ↦ Fin.append x₁ g (Fin.natAdd M j')) = g :=
        fun g ↦ by ext j'; simp
      rw [hl, hl, hr, hr, symmLogGrad_mul_left
        ((hypercubeDensity_pos_iff M ν₁ _).mpr (hpos₁ _))
        ((hypercubeDensity_pos_iff N ν₂ _).mpr (hpos₂ _))
        ((hypercubeDensity_pos_iff N ν₂ _).mpr (hpos₂ _)),
        hypercubeUniformMeasure_real_singleton, hypercubeUniformMeasure_real_singleton,
        hypercubeDensity_def M ν₁ x₁, Nat.cast_add, neg_add, zpow_add₀ (by positivity)]
      have hrearr : ∀ a b c : ℝ,
          ((2 : ℝ) ^ M * a) * b * ((2 : ℝ) ^ (-(M : ℤ)) * c) =
            a * (b * c) * ((2 : ℝ) ^ (-(M : ℤ)) * (2 : ℝ) ^ M) := fun a b c ↦ by ring
      rw [hrearr, hpowM, mul_one]
    simp_rw [hterm, ← const_mul_sum_real, ← sum_mul_const_real, sum_real_singleton_eq_one, one_mul]

/-! ### Hypercube Continuous-Time Simple Random Walk Semigroup and Flow -/

/-- Single-coordinate transition weight at time `t` for the continuous-time simple random walk
on `{false, true}` flipping at rate `1 / 2`: `(1 + e^{-2t})/2` if `b₁ = b₂` and
`(1 - e^{-2t})/2` otherwise. -/
noncomputable def hypercubeStepProb (t : ℝ) (b₁ b₂ : Bool) : ℝ :=
  if b₁ = b₂ then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2

/-- Definitional unfolding of `hypercubeStepProb`. -/
theorem hypercubeStepProb_def (t : ℝ) (b₁ b₂ : Bool) :
    hypercubeStepProb t b₁ b₂ =
      if b₁ = b₂ then (1 + Real.exp (-2 * t)) / 2 else (1 - Real.exp (-2 * t)) / 2 := by rfl

/-- Diagonal single-coordinate transition probability. -/
@[simp]
theorem hypercubeStepProb_same (t : ℝ) (b : Bool) :
    hypercubeStepProb t b b = (1 + Real.exp (-2 * t)) / 2 := by
  simp [hypercubeStepProb_def]

/-- Off-diagonal single-coordinate transition probability. -/
@[simp]
theorem hypercubeStepProb_not (t : ℝ) (b : Bool) :
    hypercubeStepProb t b (!b) = (1 - Real.exp (-2 * t)) / 2 := by
  cases b <;> simp [hypercubeStepProb_def]

/-- Symmetry of `hypercubeStepProb`. -/
theorem hypercubeStepProb_symm (t : ℝ) (b₁ b₂ : Bool) :
    hypercubeStepProb t b₁ b₂ = hypercubeStepProb t b₂ b₁ := by
  cases b₁ <;> cases b₂ <;> simp [hypercubeStepProb_def]

/-- Strict positivity of `hypercubeStepProb t b₁ b₂` for `0 < t`. -/
theorem hypercubeStepProb_pos {t : ℝ} (ht : 0 < t) (b₁ b₂ : Bool) :
    0 < hypercubeStepProb t b₁ b₂ := by
  have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hexp_lt : Real.exp (-2 * t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [hypercubeStepProb_def]; split_ifs <;> linarith

/-- At `t = 0`, `hypercubeStepProb 0` is the Kronecker delta. -/
@[simp]
theorem hypercubeStepProb_zero (b₁ b₂ : Bool) :
    hypercubeStepProb 0 b₁ b₂ = if b₁ = b₂ then 1 else 0 := by
  rw [hypercubeStepProb_def]; split_ifs <;> norm_num

/-- Nonnegativity of `hypercubeStepProb t b₁ b₂` for `0 ≤ t`. -/
theorem hypercubeStepProb_nonneg {t : ℝ} (ht : 0 ≤ t) (b₁ b₂ : Bool) :
    0 ≤ hypercubeStepProb t b₁ b₂ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hypercubeStepProb_zero]; split_ifs <;> norm_num
  · exact (hypercubeStepProb_pos ht_pos b₁ b₂).le

/-- Row sum of `hypercubeStepProb` equals `1`. -/
theorem sum_hypercubeStepProb_right (t : ℝ) (b₁ : Bool) :
    ∑ b₂ : Bool, hypercubeStepProb t b₁ b₂ = 1 := by
  rw [Fintype.sum_bool]; cases b₁ <;> simp [hypercubeStepProb_def] <;> ring

/-- Column sum of `hypercubeStepProb` equals `1`. -/
theorem sum_hypercubeStepProb_left (t : ℝ) (b₂ : Bool) :
    ∑ b₁ : Bool, hypercubeStepProb t b₁ b₂ = 1 := by
  simp_rw [hypercubeStepProb_symm t _ b₂]; exact sum_hypercubeStepProb_right t b₂

/-- Chapman–Kolmogorov semigroup identity for `hypercubeStepProb`. -/
theorem sum_hypercubeStepProb_mul (t s : ℝ) (b₁ b₃ : Bool) :
    ∑ b₂ : Bool, hypercubeStepProb t b₁ b₂ * hypercubeStepProb s b₂ b₃ =
      hypercubeStepProb (t + s) b₁ b₃ := by
  rw [Fintype.sum_bool]
  cases b₁ <;> cases b₃ <;> simp only [hypercubeStepProb_def, Bool.true_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  · rw [show (-2 : ℝ) * (t + s) = (-2 * t) + (-2 * s) by ring, Real.exp_add]; ring
  · rw [show (-2 : ℝ) * (t + s) = (-2 * t) + (-2 * s) by ring, Real.exp_add]; ring
  · rw [show (-2 : ℝ) * (t + s) = (-2 * t) + (-2 * s) by ring, Real.exp_add]; ring
  · rw [show (-2 : ℝ) * (t + s) = (-2 * t) + (-2 * s) by ring, Real.exp_add]; ring

private lemma hasDerivAt_exp_neg_two_mul (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
    (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2 : ℝ))
  convert hd using 1
  ring

private lemma hasDerivAt_hypercubeStepProb (t : ℝ) (b₁ b₂ : Bool) :
    HasDerivAt (fun s ↦ hypercubeStepProb s b₁ b₂)
      (if b₁ = b₂ then -Real.exp (-2 * t) else Real.exp (-2 * t)) t := by
  have hd := hasDerivAt_exp_neg_two_mul t
  by_cases h : b₁ = b₂
  · subst h; simp only [hypercubeStepProb_same, ↓reduceIte]
    convert (hd.const_add (1 : ℝ)).div_const (2 : ℝ) using 1; ring
  · have hne : b₂ = !b₁ := by cases b₁ <;> cases b₂ <;> simp_all
    subst hne; simp only [hypercubeStepProb_not, h, ↓reduceIte]
    convert ((hasDerivAt_const t (1 : ℝ)).sub hd).div_const (2 : ℝ) using 1; ring

/-- Product transition kernel `p_t(x, y) = ∏_{i} hypercubeStepProb t (x i) (y i)` on
`Fin N → Bool`. -/
noncomputable def hypercubeTransProb (N : ℕ) (t : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, hypercubeStepProb t (x i) (y i)

/-- Definitional unfolding of `hypercubeTransProb`. -/
theorem hypercubeTransProb_def (N : ℕ) (t : ℝ) (x y : Fin N → Bool) :
    hypercubeTransProb N t x y = ∏ i : Fin N, hypercubeStepProb t (x i) (y i) := by rfl

/-- Symmetry of `hypercubeTransProb`. -/
theorem hypercubeTransProb_symm (N : ℕ) (t : ℝ) (x y : Fin N → Bool) :
    hypercubeTransProb N t x y = hypercubeTransProb N t y x := by
  simp_rw [hypercubeTransProb_def, hypercubeStepProb_symm]

/-- Nonnegativity of `hypercubeTransProb` for `0 ≤ t`. -/
theorem hypercubeTransProb_nonneg (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (x y : Fin N → Bool) :
    0 ≤ hypercubeTransProb N t x y :=
  Finset.prod_nonneg fun i _ ↦ hypercubeStepProb_nonneg ht (x i) (y i)

/-- Strict positivity of `hypercubeTransProb` for `0 < t`. -/
theorem hypercubeTransProb_pos (N : ℕ) {t : ℝ} (ht : 0 < t) (x y : Fin N → Bool) :
    0 < hypercubeTransProb N t x y :=
  Finset.prod_pos fun i _ ↦ hypercubeStepProb_pos ht (x i) (y i)

/-- At `t = 0`, `hypercubeTransProb N 0` is the Kronecker delta on `Fin N → Bool`. -/
@[simp]
theorem hypercubeTransProb_zero (N : ℕ) (x y : Fin N → Bool) :
    hypercubeTransProb N 0 x y = if x = y then 1 else 0 := by
  simp_rw [hypercubeTransProb_def, hypercubeStepProb_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right_iff.mpr (fun h' ↦ absurd h' hi))

/-- Row sum of `hypercubeTransProb` equals `1`. -/
@[simp]
theorem sum_hypercubeTransProb_right (N : ℕ) (t : ℝ) (x : Fin N → Bool) :
    ∑ y : Fin N → Bool, hypercubeTransProb N t x y = 1 := by
  simp_rw [hypercubeTransProb_def]
  rw [← Fintype.prod_sum]
  simp_rw [sum_hypercubeStepProb_right, Finset.prod_const_one]

/-- Column sum of `hypercubeTransProb` equals `1`. -/
@[simp]
theorem sum_hypercubeTransProb_left (N : ℕ) (t : ℝ) (y : Fin N → Bool) :
    ∑ x : Fin N → Bool, hypercubeTransProb N t x y = 1 := by
  simp_rw [hypercubeTransProb_symm N t _ y]; exact sum_hypercubeTransProb_right N t y

/-- Chapman–Kolmogorov semigroup identity for `hypercubeTransProb`. -/
theorem sum_hypercubeTransProb_mul (N : ℕ) (t s : ℝ) (x y : Fin N → Bool) :
    ∑ z : Fin N → Bool, hypercubeTransProb N t x z * hypercubeTransProb N s z y =
      hypercubeTransProb N (t + s) x y := by
  simp_rw [hypercubeTransProb_def, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i b ↦ hypercubeStepProb t (x i) b * hypercubeStepProb s b (y i))]
  simp_rw [sum_hypercubeStepProb_mul]

private lemma hasDerivAt_hypercubeTransProb_zero (N : ℕ) (x y : Fin N → Bool) :
    HasDerivAt (fun s ↦ hypercubeTransProb N s x y)
      (∑ i : Fin N,
        (if x i = y i then (-1 : ℝ) else 1) * (if ∀ j ≠ i, x j = y j then 1 else 0)) 0 := by
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun s ↦ hypercubeStepProb s (x i) (y i))
        (if x i = y i then (-1 : ℝ) else 1) 0 := fun i _ ↦ by
    simpa using hasDerivAt_hypercubeStepProb 0 (x i) (y i)
  convert HasDerivAt.fun_finsetProd hd using 1
  · ext s; rfl
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 1
    have hprod : ∏ j ∈ Finset.univ.erase i, hypercubeStepProb 0 (x j) (y j) =
        if ∀ j ≠ i, x j = y j then 1 else 0 := by
      simp_rw [hypercubeStepProb_zero]
      by_cases h : ∀ j ≠ i, x j = y j
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd h h')]
        exact Finset.prod_eq_one fun j hj ↦
          ite_eq_left_iff.mpr (fun h' ↦ absurd (h j (Finset.ne_of_mem_erase hj)) h')
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
        push Not at h; obtain ⟨j, hji, hjne⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
          (ite_eq_right_iff.mpr (fun h' ↦ absurd h' hjne))
    exact hprod.symm

/-- Distribution `ν_t` after running the continuous-time simple random walk on `Fin N → Bool`
for time `t` starting from `ν`. -/
noncomputable def hypercubeFlow (N : ℕ) (t : ℝ) (ν : Measure (Fin N → Bool)) :
    Measure (Fin N → Bool) :=
  Measure.count.withDensity fun y ↦
    ENNReal.ofReal (∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y)

/-- Definitional unfolding of `hypercubeFlow`. -/
theorem hypercubeFlow_def (N : ℕ) (t : ℝ) (ν : Measure (Fin N → Bool)) :
    hypercubeFlow N t ν = Measure.count.withDensity fun y ↦
      ENNReal.ofReal (∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y) := by rfl

private lemma hypercubeFlow_real_singleton_of_nonneg (N : ℕ) (t : ℝ)
    (ν : Measure (Fin N → Bool)) (y : Fin N → Bool)
    (hnonneg : 0 ≤ ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y) :
    (hypercubeFlow N t ν).real {y} =
      ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y := by
  rw [hypercubeFlow_def, Measure.real, withDensity_apply _ (measurableSet_singleton y),
    lintegral_singleton]
  simp [ENNReal.toReal_ofReal hnonneg]

/-- Singleton real mass of `hypercubeFlow N t ν` for `0 ≤ t`. -/
@[simp]
theorem hypercubeFlow_real_singleton (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Measure (Fin N → Bool)) (y : Fin N → Bool) :
    (hypercubeFlow N t ν).real {y} =
      ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y :=
  hypercubeFlow_real_singleton_of_nonneg N t ν y
    (Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg
      (hypercubeTransProb_nonneg N ht x y))

private lemma isProbabilityMeasure_hypercubeFlow_of_nonneg (N : ℕ) (t : ℝ)
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν]
    (hnonneg : ∀ y : Fin N → Bool,
      0 ≤ ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y) :
    IsProbabilityMeasure (hypercubeFlow N t ν) where
  measure_univ := by
    have huniv : (⋃ y ∈ (Finset.univ : Finset (Fin N → Bool)), ({y} : Set (Fin N → Bool))) =
        Set.univ := by ext y; simp
    rw [← huniv, measure_biUnion_finset (fun x _ y _ hxy ↦ Set.disjoint_singleton.mpr hxy)
      (fun y _ ↦ measurableSet_singleton y)]
    have hterm : ∀ y : Fin N → Bool, hypercubeFlow N t ν {y} =
        ENNReal.ofReal (∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y) := by
      intro y
      rw [hypercubeFlow_def, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
      simp
    simp_rw [hterm]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hnonneg y), Finset.sum_comm]
    simp_rw [← const_mul_sum_real, sum_hypercubeTransProb_right, mul_one, sum_real_singleton_eq_one,
      ENNReal.ofReal_one]

/-- For `0 ≤ t` and a probability measure `ν`, `hypercubeFlow N t ν` is a probability
measure. -/
theorem isProbabilityMeasure_hypercubeFlow (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (hypercubeFlow N t ν) :=
  isProbabilityMeasure_hypercubeFlow_of_nonneg N t ν fun y ↦
    Finset.sum_nonneg fun x _ ↦ mul_nonneg measureReal_nonneg
      (hypercubeTransProb_nonneg N ht x y)

/-- At `t = 0`, `hypercubeFlow N 0 ν = ν` for any finite measure `ν`. -/
@[simp]
theorem hypercubeFlow_zero (N : ℕ) (ν : Measure (Fin N → Bool)) [IsFiniteMeasure ν] :
    hypercubeFlow N 0 ν = ν := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [hypercubeFlow_def, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton]
  simp only [Measure.count_singleton, mul_one, hypercubeTransProb_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact ENNReal.ofReal_toReal (measure_ne_top ν {y})

/-- Semigroup property `hypercubeFlow N (t + s) ν = hypercubeFlow N s (hypercubeFlow N t ν)`
for `0 ≤ t`. -/
theorem hypercubeFlow_add (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (s : ℝ)
    (ν : Measure (Fin N → Bool)) :
    hypercubeFlow N (t + s) ν = hypercubeFlow N s (hypercubeFlow N t ν) := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [hypercubeFlow_def, hypercubeFlow_def, withDensity_apply _ (measurableSet_singleton y),
    withDensity_apply _ (measurableSet_singleton y), lintegral_singleton, lintegral_singleton]
  simp only [Measure.count_singleton, mul_one, hypercubeFlow_real_singleton N ht ν]
  congr 1
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp_rw [← const_mul_sum_real, sum_hypercubeTransProb_mul]

/-- The uniform measure `hypercubeUniformMeasure N` is invariant under `hypercubeFlow N t`. -/
@[simp]
theorem hypercubeFlow_uniform (N : ℕ) (t : ℝ) :
    hypercubeFlow N t (hypercubeUniformMeasure N) = hypercubeUniformMeasure N := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [hypercubeFlow_def, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton,
    hypercubeUniformMeasure_apply_singleton]
  simp only [Measure.count_singleton, mul_one, hypercubeUniformMeasure_real_singleton,
    ← const_mul_sum_real, sum_hypercubeTransProb_left]

/-- For every `t > 0` and any probability measure `ν`, `(hypercubeFlow N t ν).real {y} > 0`
at every vertex `y`. -/
theorem hypercubeFlow_real_singleton_pos (N : ℕ) {t : ℝ} (ht : 0 < t)
    (ν : Measure (Fin N → Bool)) [IsProbabilityMeasure ν] (y : Fin N → Bool) :
    0 < (hypercubeFlow N t ν).real {y} := by
  rw [hypercubeFlow_real_singleton N ht.le ν y]
  have hsum := sum_real_singleton_eq_one ν
  have hex : ∃ x ∈ (Finset.univ : Finset (Fin N → Bool)), 0 < ν.real {x} := by
    by_contra! hall
    have hle : ∑ x : Fin N → Bool, ν.real {x} ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨x₀, _, hx₀⟩ := hex
  exact Finset.sum_pos' (fun x _ ↦ mul_nonneg measureReal_nonneg
      (hypercubeTransProb_nonneg N ht.le x y))
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (hypercubeTransProb_pos N ht x₀ y)⟩

/-! ### Entropy Dissipation Along the Hypercube Flow -/

private noncomputable def flowMassFn (N : ℕ) (ν : Measure (Fin N → Bool))
    (y : Fin N → Bool) (s : ℝ) : ℝ :=
  ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N s x y

private lemma flowMassFn_shift (N : ℕ) (ν : Measure (Fin N → Bool)) (t h : ℝ)
    (y : Fin N → Bool) :
    flowMassFn N ν y (t + h) =
      ∑ z : Fin N → Bool, flowMassFn N ν z t * hypercubeTransProb N h z y := by
  simp_rw [flowMassFn, ← sum_hypercubeTransProb_mul N t h, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]

private lemma hasDerivAt_flowMassFn (N : ℕ) (ν : Measure (Fin N → Bool)) (t : ℝ)
    (y : Fin N → Bool) :
    HasDerivAt (flowMassFn N ν y)
      (∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t)) t := by
  have hd₀ :
      HasDerivAt (fun h ↦ ∑ z : Fin N → Bool, flowMassFn N ν z t * hypercubeTransProb N h z y)
        (∑ z : Fin N → Bool, flowMassFn N ν z t *
          ∑ i : Fin N, (if z i = y i then (-1 : ℝ) else 1) * (if ∀ j ≠ i, z j = y j then 1 else 0))
        0 := by
    convert HasDerivAt.sum (u := Finset.univ)
      (fun z _ ↦ (hasDerivAt_hypercubeTransProb_zero N z y).const_mul (flowMassFn N ν z t))
      using 1
    ext h; simp [Finset.sum_apply]
  have hd_shift : HasDerivAt (fun s ↦ flowMassFn N ν y s)
      (∑ z : Fin N → Bool, flowMassFn N ν z t *
        ∑ i : Fin N, (if z i = y i then (-1 : ℝ) else 1) * (if ∀ j ≠ i, z j = y j then 1 else 0))
      t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t
    have hd₀' :
        HasDerivAt (fun h ↦ ∑ z : Fin N → Bool, flowMassFn N ν z t * hypercubeTransProb N h z y)
          (∑ z : Fin N → Bool, flowMassFn N ν z t *
            ∑ i : Fin N,
              (if z i = y i then (-1 : ℝ) else 1) * (if ∀ j ≠ i, z j = y j then 1 else 0))
          ((fun s : ℝ ↦ s - t) t) := by
      simpa [sub_self] using hd₀
    have hcomp := HasDerivAt.comp (h := fun s : ℝ ↦ s - t) t hd₀' hsub
    have hfun : ((fun h ↦ ∑ z : Fin N → Bool, flowMassFn N ν z t * hypercubeTransProb N h z y) ∘
        fun s : ℝ ↦ s - t) = fun s ↦ flowMassFn N ν y s := by
      ext s
      simp only [Function.comp_apply, ← flowMassFn_shift]
      congr 1; ring
    rw [hfun, mul_one] at hcomp
    exact hcomp
  convert hd_shift using 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsplit : ∀ z : Fin N → Bool,
      flowMassFn N ν z t * ((if z i = y i then (-1 : ℝ) else 1) *
        (if ∀ j ≠ i, z j = y j then 1 else 0)) =
      (if z = flipCoord y i then flowMassFn N ν (flipCoord y i) t else 0) -
        (if z = y then flowMassFn N ν y t else 0) := by
    intro z
    by_cases hzy : z = y
    · rw [hzy]
      have hne : y ≠ flipCoord y i := fun h ↦ by have := congrFun h i; simp at this
      simp [hne]
    · by_cases hzf : z = flipCoord y i
      · have hne : flipCoord y i ≠ y := fun h ↦ by have := congrFun h i; simp at this
        have hsame : flipCoord y i i ≠ y i := by simp
        have hall : ∀ (j : Fin N), ¬j = i → flipCoord y i j = y j :=
          fun j hj ↦ flipCoord_apply_of_ne y hj
        rw [hzf]
        simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hsame),
          ite_eq_left_iff.mpr (fun h ↦ absurd hall h)]
        ring
      · have hnot : ¬ (∀ j ≠ i, z j = y j) := by
          intro hall
          by_cases hzi : z i = y i
          · apply hzy; ext j; by_cases hj : j = i
            · rw [hj]; exact hzi
            · exact hall j hj
          · apply hzf; ext j; by_cases hj : j = i
            · rw [hj]; cases h1 : z i <;> cases h2 : y i <;> simp_all
            · simp [hj, hall j hj]
        simp [hzy, hzf, hnot]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Entropy dissipation identity (de Bruijn identity) along the hypercube flow:
`d/dt H(ν_t | μ) = -I(ν_t | μ)`. -/
theorem hasDerivAt_klDiv_hypercubeFlow (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] {t : ℝ} (ht₀ : 0 ≤ t)
    (ht : 0 < t ∨ ∀ x : Fin N → Bool, 0 < ν.real {x}) :
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (hypercubeFlow N s ν) (hypercubeUniformMeasure N)).toReal)
      (-hypercubeFisherInfo N (hypercubeFlow N t ν)) t := by
  have ht_pos : ∀ y : Fin N → Bool, 0 < flowMassFn N ν y t := by
    intro y
    rcases ht with ht_gt | hpos
    · simpa [flowMassFn, hypercubeFlow_real_singleton N ht₀ ν y] using
        hypercubeFlow_real_singleton_pos N ht_gt ν y
    · rcases eq_or_lt_of_le ht₀ with rfl | ht_gt
      · have heq : flowMassFn N ν y 0 = ν.real {y} := by simp [flowMassFn, hypercubeTransProb_zero]
        rw [heq]; exact hpos y
      · simpa [flowMassFn, hypercubeFlow_real_singleton N ht₀ ν y] using
          hypercubeFlow_real_singleton_pos N ht_gt ν y
  have hev : ∀ᶠ s in 𝓝 t, ∀ y : Fin N → Bool, 0 < flowMassFn N ν y s :=
    Filter.eventually_all.mpr fun y ↦
      (hasDerivAt_flowMassFn N ν t y).continuousAt.eventually (Ioi_mem_nhds (ht_pos y))
  have hcongr : (fun s ↦ (InformationTheory.klDiv (hypercubeFlow N s ν)
      (hypercubeUniformMeasure N)).toReal) =ᶠ[𝓝 t]
      fun s ↦
        ∑ y : Fin N → Bool, flowMassFn N ν y s * Real.log ((2 : ℝ) ^ N * flowMassFn N ν y s) := by
    refine hev.mono fun s hs ↦ ?_
    dsimp only
    have hnonneg : ∀ y : Fin N → Bool, 0 ≤ flowMassFn N ν y s := fun y ↦ (hs y).le
    have : IsProbabilityMeasure (hypercubeFlow N s ν) :=
      isProbabilityMeasure_hypercubeFlow_of_nonneg N s ν hnonneg
    rw [toReal_klDiv_hypercubeUniformMeasure]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hypercubeFlow_real_singleton_of_nonneg N s ν y (hnonneg y), hypercubeDensity_def,
      hypercubeFlow_real_singleton_of_nonneg N s ν y (hnonneg y)]
    rfl
  rw [Filter.EventuallyEq.hasDerivAt_iff hcongr]
  have hd_term : ∀ y ∈ (Finset.univ : Finset (Fin N → Bool)),
      HasDerivAt (fun s ↦ flowMassFn N ν y s * Real.log ((2 : ℝ) ^ N * flowMassFn N ν y s))
        ((∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t)) *
          (Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) + 1)) t := by
    intro y _
    have hfy := hasDerivAt_flowMassFn N ν t y
    have harg_pos : 0 < (2 : ℝ) ^ N * flowMassFn N ν y t := mul_pos (by positivity) (ht_pos y)
    have hlog : HasDerivAt (fun s ↦ Real.log ((2 : ℝ) ^ N * flowMassFn N ν y s))
        (((2 : ℝ) ^ N * flowMassFn N ν y t)⁻¹ *
          ((2 : ℝ) ^ N *
            (∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t)))) t :=
      HasDerivAt.comp (h₂ := Real.log) (h := fun s ↦ (2 : ℝ) ^ N * flowMassFn N ν y s)
        t (Real.hasDerivAt_log harg_pos.ne') (hfy.const_mul ((2 : ℝ) ^ N))
    convert hfy.mul hlog using 1
    have h2 : (2 : ℝ) ^ N ≠ 0 := by positivity
    have hfy0 : flowMassFn N ν y t ≠ 0 := (ht_pos y).ne'
    field_simp [h2, hfy0]
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ y : Fin N → Bool, flowMassFn N ν y s * Real.log ((2 : ℝ) ^ N * flowMassFn N ν y s))
      (∑ y : Fin N → Bool,
        (∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t)) *
          (Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) + 1)) t := by
    convert HasDerivAt.sum hd_term using 1
    ext s; simp [Finset.sum_apply]
  convert hsum_deriv using 1
  have hsum_zero : ∑ y : Fin N → Bool,
      ∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hbij : ∑ y : Fin N → Bool, flowMassFn N ν (flipCoord y i) t =
        ∑ y : Fin N → Bool, flowMassFn N ν y t :=
      Equiv.sum_comp (Equiv.ofBijective _ (flipCoord_involutive i).bijective)
        (fun y ↦ flowMassFn N ν y t)
    rw [Finset.sum_sub_distrib, hbij, sub_self]
  have hsplit : ∑ y : Fin N → Bool,
      (∑ i : Fin N, (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t)) *
        (Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) + 1) =
      ∑ i : Fin N, ∑ y : Fin N → Bool,
        (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t) *
          Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) := by
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
    rw [hsum_zero, add_zero, Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  rw [hsplit, hypercubeFisherInfo_eq_symmLogGrad]
  have hpow : (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by positivity)]; simp
  have hfm : ∀ z : Fin N → Bool, (hypercubeFlow N t ν).real {z} = flowMassFn N ν z t :=
    fun z ↦ hypercubeFlow_real_singleton N ht₀ ν z
  have hsymm_i : ∀ i : Fin N,
      ∑ y : Fin N → Bool,
        (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t) *
          Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) =
      -(1 / 2 : ℝ) * ∑ y : Fin N → Bool,
        symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (flipCoord y i))
          (hypercubeDensity N (hypercubeFlow N t ν) y) *
          (hypercubeUniformMeasure N).real {y} := by
    intro i
    let e := Equiv.ofBijective _ (flipCoord_involutive i).bijective
    have hreidx : ∑ y : Fin N → Bool,
        (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t) *
          Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) =
        ∑ y : Fin N → Bool,
        (flowMassFn N ν y t - flowMassFn N ν (flipCoord y i) t) *
          Real.log ((2 : ℝ) ^ N * flowMassFn N ν (flipCoord y i) t) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp [e]
    have htwice : 2 * ∑ y : Fin N → Bool,
        (flowMassFn N ν (flipCoord y i) t - flowMassFn N ν y t) *
          Real.log ((2 : ℝ) ^ N * flowMassFn N ν y t) =
        -∑ y : Fin N → Bool,
          symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (flipCoord y i))
            (hypercubeDensity N (hypercubeFlow N t ν) y) *
            (hypercubeUniformMeasure N).real {y} := by
      rw [two_mul]
      conv_lhs => arg 2; rw [hreidx]
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hypercubeDensity_def, hypercubeDensity_def, hfm y, hfm (flipCoord y i),
        hypercubeUniformMeasure_real_singleton]
      simp only [symmLogGrad]
      have h12 : ∀ a b c d : ℝ,
          (b - a) * c + (a - b) * d =
            -(((2 : ℝ) ^ N * b - (2 : ℝ) ^ N * a) * (d - c) *
              (2 : ℝ) ^ (-(N : ℤ))) := by
        intro a b c d
        calc
          (b - a) * c + (a - b) * d
            = -((b - a) * (d - c) * ((2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)))) := by
              rw [hpow]; ring
          _ = -(((2 : ℝ) ^ N * b - (2 : ℝ) ^ N * a) * (d - c) *
              (2 : ℝ) ^ (-(N : ℤ))) := by ring
      exact h12 _ _ _ _
    linarith
  simp_rw [hsymm_i, ← const_mul_sum_real]
  rw [Finset.sum_comm]
  ring

private lemma continuousOn_sum' {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i u)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousOn_hypercubeFisherInfo_flow (N : ℕ) (ν : Measure (Fin N → Bool))
    (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}) (t : ℝ) :
    ContinuousOn (fun s ↦ hypercubeFisherInfo N (hypercubeFlow N s ν)) (Set.Icc 0 t) := by
  have hcont_mass : ∀ y : Fin N → Bool, Continuous (flowMassFn N ν y) :=
    fun y ↦ continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_flowMassFn N ν s y).continuousAt
  have hpos_mass : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ y : Fin N → Bool, 0 < flowMassFn N ν y s := by
    intro s hs y
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have heq : flowMassFn N ν y 0 = ν.real {y} := by simp [flowMassFn, hypercubeTransProb_zero]
      rw [heq]; exact hpos y
    · exact Finset.sum_pos' (fun x _ ↦ mul_nonneg measureReal_nonneg
          (hypercubeTransProb_nonneg N hs.1 x y))
        ⟨y, Finset.mem_univ y, mul_pos (hpos y) (hypercubeTransProb_pos N hs_pos y y)⟩
  have hcont_dens : ∀ y : Fin N → Bool,
      ContinuousOn (fun s ↦ hypercubeDensity N (hypercubeFlow N s ν) y) (Set.Icc 0 t) := by
    intro y s hs
    have heq : (fun u ↦ hypercubeDensity N (hypercubeFlow N u ν) y) =ᶠ[𝓝[Set.Icc 0 t] s]
        fun u ↦ (2 : ℝ) ^ N * flowMassFn N ν y u := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [hypercubeDensity_def, hypercubeFlow_real_singleton N hu.1 ν y]; rfl
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ heq ?_
    · exact (continuous_const.mul (hcont_mass y)).continuousWithinAt
    · rw [hypercubeDensity_def, hypercubeFlow_real_singleton N hs.1 ν y]; rfl
  have hpos_dens : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ y : Fin N → Bool,
      0 < hypercubeDensity N (hypercubeFlow N s ν) y := by
    intro s hs y
    rw [hypercubeDensity_def, hypercubeFlow_real_singleton N hs.1 ν y]
    exact mul_pos (by positivity) (hpos_mass s hs y)
  simp_rw [hypercubeFisherInfo_def]
  refine continuousOn_const.mul (continuousOn_sum' _ fun y _ ↦
    continuousOn_sum' _ fun i _ ↦ ?_)
  refine (((hcont_dens (flipCoord y i)).sub (hcont_dens y)).mul ?_).mul continuousOn_const
  refine ContinuousOn.sub ?_ ?_
  · intro s hs
    exact ContinuousWithinAt.comp (g := Real.log)
      (f := fun u ↦ hypercubeDensity N (hypercubeFlow N u ν) (flipCoord y i))
      (Real.continuousAt_log (hpos_dens s hs _).ne').continuousWithinAt
      (hcont_dens (flipCoord y i) s hs) (Set.mapsTo_univ _ _)
  · intro s hs
    exact ContinuousWithinAt.comp (g := Real.log)
      (f := fun u ↦ hypercubeDensity N (hypercubeFlow N u ν) y)
      (Real.continuousAt_log (hpos_dens s hs _).ne').continuousWithinAt
      (hcont_dens y s hs) (Set.mapsTo_univ _ _)

/-- Integrated entropy dissipation (de Bruijn identity) on `[0, t]`:
`H(ν | μ) = H(ν_t | μ) + ∫_0^t I(ν_s | μ) ds`. -/
theorem klDiv_eq_klDiv_hypercubeFlow_add_integral (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x})
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal =
      (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal +
        ∫ s in (0 : ℝ)..t, hypercubeFisherInfo N (hypercubeFlow N s ν) := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt
        (fun u ↦ (InformationTheory.klDiv (hypercubeFlow N u ν) (hypercubeUniformMeasure N)).toReal)
        (-hypercubeFisherInfo N (hypercubeFlow N s ν)) s := by
    intro s hs
    rw [Set.uIcc_of_le ht] at hs
    exact hasDerivAt_klDiv_hypercubeFlow N ν hs.1 (Or.inr hpos)
  have hint : IntervalIntegrable
      (fun s ↦ -hypercubeFisherInfo N (hypercubeFlow N s ν)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (continuousOn_hypercubeFisherInfo_flow N ν hpos t).neg.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg, hypercubeFlow_zero] at hftc
  linarith

/-! ### Exponential Decay of Fisher Information and Modified Log-Sobolev Inequality -/

private lemma log_ge_one_sub_inv {r : ℝ} (hr : 0 < r) : 1 - 1 / r ≤ Real.log r := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h
  rw [one_div]
  linarith

private lemma joint_convex_symmLogGrad {u v u₀ v₀ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    symmLogGrad u₀ v₀ +
        (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (u - u₀) +
        (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (v - v₀) ≤
      symmLogGrad u v := by
  have hr₁ : 0 < (u * v₀) / (u₀ * v) := by positivity
  have hr₂ : 0 < (v * u₀) / (v₀ * u) := by positivity
  have h1 := mul_le_mul_of_nonneg_left (log_ge_one_sub_inv hr₁) hu.le
  have h2 := mul_le_mul_of_nonneg_left (log_ge_one_sub_inv hr₂) hv.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hv₀.ne',
    Real.log_mul hu₀.ne' hv.ne'] at h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hv.ne' hu₀.ne',
    Real.log_mul hv₀.ne' hu.ne'] at h2
  have hsimp₁ : u * (1 - 1 / ((u * v₀) / (u₀ * v))) = u - v * (u₀ / v₀) := by
    field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']
  have hsimp₂ : v * (1 - 1 / ((v * u₀) / (v₀ * u))) = v - u * (v₀ / u₀) := by
    field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']
  rw [hsimp₁] at h1
  rw [hsimp₂] at h2
  have hlog_part : (u - v) * (Real.log u - Real.log v) -
      ((u₀ - v₀) * (Real.log u₀ - Real.log v₀) +
        (Real.log u₀ - Real.log v₀) * (u - u₀) +
        (Real.log v₀ - Real.log u₀) * (v - v₀)) =
      u * (Real.log u + Real.log v₀ - (Real.log u₀ + Real.log v)) +
      v * (Real.log v + Real.log u₀ - (Real.log v₀ + Real.log u)) := by ring
  have hrat_part : (1 - v₀ / u₀) * (u - u₀) + (1 - u₀ / v₀) * (v - v₀) =
      (u - v * (u₀ / v₀)) + (v - u * (v₀ / u₀)) := by
    field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']
    ring
  simp only [symmLogGrad]
  linarith [h1, h2, hlog_part, hrat_part]

private lemma jensen_symmLogGrad {ι : Type*} [Fintype ι] (p u v : ι → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    symmLogGrad (∑ z, p z * u z) (∑ z, p z * v z) ≤
      ∑ z, p z * symmLogGrad (u z) (v z) := by
  have hex : ∃ z₀ ∈ (Finset.univ : Finset ι), 0 < p z₀ := by
    by_contra! hall
    have hle : ∑ z, p z ≤ 0 := Finset.sum_nonpos hall
    linarith
  obtain ⟨z₀, _, hz₀⟩ := hex
  set u₀ := ∑ z, p z * u z
  set v₀ := ∑ z, p z * v z
  have hu₀ : 0 < u₀ := Finset.sum_pos' (fun z _ ↦ mul_nonneg (hp z) (hu z).le)
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (hu z₀)⟩
  have hv₀ : 0 < v₀ := Finset.sum_pos' (fun z _ ↦ mul_nonneg (hp z) (hv z).le)
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (hv z₀)⟩
  have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (joint_convex_symmLogGrad (hu z) (hv z) hu₀ hv₀) (hp z)
  have hlin_u : ∑ z, p z * (u z - u₀) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← sum_mul_const_real, hsum, one_mul, u₀, sub_self]
  have hlin_v : ∑ z, p z * (v z - v₀) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← sum_mul_const_real, hsum, one_mul, v₀, sub_self]
  have hlhs : ∑ z, p z * (symmLogGrad u₀ v₀ +
      (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (u z - u₀) +
      (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (v z - v₀)) = symmLogGrad u₀ v₀ := by
    simp only [mul_add, Finset.sum_add_distrib, ← sum_mul_const_real, hsum, one_mul,
      mul_left_comm (p _), ← const_mul_sum_real, hlin_u, hlin_v, mul_zero, add_zero]
  linarith

private lemma one_dim_fisher_contraction {q u v : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hu : 0 < u) (hv : 0 < v) :
    symmLogGrad (((1 + q) * u + (1 - q) * v) / 2) (((1 - q) * u + (1 + q) * v) / 2) ≤
      q * symmLogGrad u v := by
  simp only [symmLogGrad]
  have hdiff : ((1 + q) * u + (1 - q) * v) / 2 - ((1 - q) * u + (1 + q) * v) / 2 =
      q * (u - v) := by ring
  rw [hdiff]
  have huq : 0 < ((1 + q) * u + (1 - q) * v) / 2 := by nlinarith
  have hvq : 0 < ((1 - q) * u + (1 + q) * v) / 2 := by nlinarith
  rcases le_total v u with hvu | huv
  · rw [← Real.log_div huq.ne' hvq.ne', ← Real.log_div hu.ne' hv.ne', ← mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq₀ (sub_nonneg.mpr hvu))
    refine Real.log_le_log (div_pos huq hvq) ?_
    rw [div_le_div_iff₀ hvq hv]
    have hprod : 0 ≤ (1 - q) * ((u - v) * (u + v)) :=
      mul_nonneg (sub_nonneg.mpr hq₁) (mul_nonneg (sub_nonneg.mpr hvu) (by positivity))
    linarith
  · have hlogA : ((1 + q) * u + (1 - q) * v) / 2 = ((1 - q) * v + (1 + q) * u) / 2 := by ring
    have hlogB : ((1 - q) * u + (1 + q) * v) / 2 = ((1 + q) * v + (1 - q) * u) / 2 := by ring
    rw [hlogA, hlogB]
    have hswap :
        (q * (u - v)) * (Real.log (((1 - q) * v + (1 + q) * u) / 2) -
          Real.log (((1 + q) * v + (1 - q) * u) / 2)) =
        (q * (v - u)) * (Real.log (((1 + q) * v + (1 - q) * u) / 2) -
          Real.log (((1 - q) * v + (1 + q) * u) / 2)) := by ring
    rw [hswap, ← Real.log_div (by positivity) (by positivity)]
    have hrhs : q * ((u - v) * (Real.log u - Real.log v)) =
        (q * (v - u)) * Real.log (v / u) := by
      rw [Real.log_div hv.ne' hu.ne']; ring
    rw [hrhs]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hq₀ (sub_nonneg.mpr huv))
    refine Real.log_le_log (div_pos (by positivity) (by positivity)) ?_
    rw [div_le_div_iff₀ (by positivity) hu]
    have hprod : 0 ≤ (1 - q) * ((v - u) * (v + u)) :=
      mul_nonneg (sub_nonneg.mpr hq₁) (mul_nonneg (sub_nonneg.mpr huv) (by positivity))
    linarith

private def insertCoord {N : ℕ} (i : Fin N) (b : Bool) (z : {j : Fin N // j ≠ i} → Bool) :
    Fin N → Bool :=
  fun j ↦ if h : j = i then b else z ⟨j, h⟩

private def splitCoordEquiv {N : ℕ} (i : Fin N) :
    Bool × ({j : Fin N // j ≠ i} → Bool) ≃ (Fin N → Bool) where
  toFun p := insertCoord i p.1 p.2
  invFun x := (x i, fun j ↦ x j.1)
  left_inv p := Prod.ext (by simp [insertCoord]) (funext fun j ↦ by simp [insertCoord, j.2])
  right_inv x := funext fun j ↦ by
    by_cases h : j = i
    · simp [insertCoord, h]
    · simp [insertCoord, h]

private lemma flipCoord_insertCoord {N : ℕ} (i : Fin N) (b : Bool)
    (z : {j : Fin N // j ≠ i} → Bool) :
    flipCoord (insertCoord i b z) i = insertCoord i (!b) z := funext fun j ↦ by
  by_cases h : j = i
  · simp [insertCoord, h]
  · simp [insertCoord, h]

private noncomputable def restTransProb {N : ℕ} (i : Fin N) (t : ℝ)
    (z w : {j : Fin N // j ≠ i} → Bool) : ℝ :=
  ∏ j : {j : Fin N // j ≠ i}, hypercubeStepProb t (z j) (w j)

private lemma restTransProb_symm {N : ℕ} (i : Fin N) (t : ℝ)
    (z w : {j : Fin N // j ≠ i} → Bool) :
    restTransProb i t z w = restTransProb i t w z := by
  simp_rw [restTransProb, hypercubeStepProb_symm]

private lemma restTransProb_nonneg {N : ℕ} (i : Fin N) {t : ℝ} (ht : 0 ≤ t)
    (z w : {j : Fin N // j ≠ i} → Bool) :
    0 ≤ restTransProb i t z w :=
  Finset.prod_nonneg fun j _ ↦ hypercubeStepProb_nonneg ht (z j) (w j)

private lemma sum_restTransProb_right {N : ℕ} (i : Fin N) (t : ℝ)
    (z : {j : Fin N // j ≠ i} → Bool) :
    ∑ w : {j : Fin N // j ≠ i} → Bool, restTransProb i t z w = 1 := by
  simp_rw [restTransProb]
  rw [← Fintype.prod_sum]
  simp_rw [sum_hypercubeStepProb_right, Finset.prod_const_one]

private lemma sum_restTransProb_left {N : ℕ} (i : Fin N) (t : ℝ)
    (w : {j : Fin N // j ≠ i} → Bool) :
    ∑ z : {j : Fin N // j ≠ i} → Bool, restTransProb i t z w = 1 := by
  simp_rw [restTransProb_symm i t _ w]
  exact sum_restTransProb_right i t w

private lemma hypercubeTransProb_insertCoord {N : ℕ} (i : Fin N) (t : ℝ) (b₁ b₂ : Bool)
    (z w : {j : Fin N // j ≠ i} → Bool) :
    hypercubeTransProb N t (insertCoord i b₁ z) (insertCoord i b₂ w) =
      hypercubeStepProb t b₁ b₂ * restTransProb i t z w := by
  rw [hypercubeTransProb_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp [insertCoord]
  · refine Finset.prod_bij (fun (j : Fin N) (hj : j ∈ Finset.univ.erase i) ↦
        (⟨j, Finset.ne_of_mem_erase hj⟩ : {j : Fin N // j ≠ i})) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ _ j₂ _ h; exact Subtype.mk.inj h
    · intro j _; exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩
    · intro j hj; simp [insertCoord, Finset.ne_of_mem_erase hj]

/-- Exponential decay of discrete Fisher information along the hypercube heat flow:
`I(ν_t | μ) ≤ e^{-2t} I(ν | μ)` for all `t ≥ 0`. -/
theorem hypercubeFisherInfo_flow_le (N : ℕ) (ν : Measure (Fin N → Bool))
    (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}) {t : ℝ} (ht : 0 ≤ t) :
    hypercubeFisherInfo N (hypercubeFlow N t ν) ≤
      Real.exp (-2 * t) * hypercubeFisherInfo N ν := by
  conv_lhs => rw [hypercubeFisherInfo_eq_symmLogGrad, Finset.sum_comm]
  conv_rhs => rw [hypercubeFisherInfo_eq_symmLogGrad, Finset.sum_comm]
  rw [mul_left_comm, const_mul_sum_real (Real.exp (-2 * t))]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [← Equiv.sum_comp (splitCoordEquiv i), ← Equiv.sum_comp (splitCoordEquiv i)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, splitCoordEquiv, Equiv.coe_fn_mk,
    flipCoord_insertCoord, Bool.not_true, Bool.not_false, hypercubeUniformMeasure_real_singleton]
  set q := Real.exp (-2 * t)
  have hq₀ : 0 ≤ q := Real.exp_nonneg _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  let u : ({j : Fin N // j ≠ i} → Bool) → ℝ :=
    fun z ↦ hypercubeDensity N ν (insertCoord i true z)
  let v : ({j : Fin N // j ≠ i} → Bool) → ℝ :=
    fun z ↦ hypercubeDensity N ν (insertCoord i false z)
  have hu : ∀ z, 0 < u z := fun z ↦ (hypercubeDensity_pos_iff N ν _).mpr (hpos _)
  have hv : ∀ z, 0 < v z := fun z ↦ (hypercubeDensity_pos_iff N ν _).mpr (hpos _)
  have hdens_t : ∀ (b₂ : Bool) (w : {j : Fin N // j ≠ i} → Bool),
      hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i b₂ w) =
        ∑ z, restTransProb i t z w *
          (if b₂ then ((1 + q) * u z + (1 - q) * v z) / 2
           else ((1 - q) * u z + (1 + q) * v z) / 2) := by
    intro b₂ w
    rw [hypercubeDensity_def, hypercubeFlow_real_singleton N ht ν,
      ← Equiv.sum_comp (splitCoordEquiv i), Fintype.sum_prod_type, Finset.sum_comm,
      const_mul_sum_real]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Fintype.sum_bool]
    simp only [splitCoordEquiv, Equiv.coe_fn_mk, hypercubeTransProb_insertCoord,
      hypercubeStepProb_def, u, v, hypercubeDensity_def, q]
    cases b₂ <;> simp <;> ring
  have hlhs_simp :
      (∑ w, symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false w))
          (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i true w)) *
          (2 : ℝ) ^ (-(N : ℤ))) +
      (∑ w, symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i true w))
          (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false w)) *
          (2 : ℝ) ^ (-(N : ℤ))) =
      2 * (2 : ℝ) ^ (-(N : ℤ)) * ∑ w,
        symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i true w))
          (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false w)) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [symmLogGrad_symm (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false _)),
      ← add_mul, ← two_mul, mul_comm (2 : ℝ), ← sum_mul_const_real]
    ring
  have hrhs_simp :
      q * ((∑ z, symmLogGrad (v z) (u z) * (2 : ℝ) ^ (-(N : ℤ))) +
        (∑ z, symmLogGrad (u z) (v z) * (2 : ℝ) ^ (-(N : ℤ)))) =
      2 * (2 : ℝ) ^ (-(N : ℤ)) * ∑ z, q * symmLogGrad (u z) (v z) := by
    rw [← Finset.sum_add_distrib]
    simp_rw [symmLogGrad_symm (v _), ← add_mul, ← two_mul, mul_comm (2 : ℝ),
      ← sum_mul_const_real, ← const_mul_sum_real]
    ring
  rw [hlhs_simp, hrhs_simp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hjensen_w : ∀ w,
      symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i true w))
        (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false w)) ≤
      ∑ z, restTransProb i t z w * (q * symmLogGrad (u z) (v z)) := by
    intro w
    rw [hdens_t true w, hdens_t false w]
    simp only [↓reduceIte, Bool.false_eq_true]
    refine (jensen_symmLogGrad (fun z ↦ restTransProb i t z w)
      (fun z ↦ ((1 + q) * u z + (1 - q) * v z) / 2)
      (fun z ↦ ((1 - q) * u z + (1 + q) * v z) / 2)
      (fun z ↦ restTransProb_nonneg i ht z w)
      (sum_restTransProb_left i t w)
      (fun z ↦ by nlinarith [hu z, hv z])
      (fun z ↦ by nlinarith [hu z, hv z])).trans (Finset.sum_le_sum fun z _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (one_dim_fisher_contraction hq₀ hq₁ (hu z) (hv z))
      (restTransProb_nonneg i ht z w)
  calc
    ∑ w, symmLogGrad (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i true w))
        (hypercubeDensity N (hypercubeFlow N t ν) (insertCoord i false w))
      ≤ ∑ w, ∑ z, restTransProb i t z w * (q * symmLogGrad (u z) (v z)) :=
        Finset.sum_le_sum fun w _ ↦ hjensen_w w
    _ = ∑ z, (∑ w, restTransProb i t z w) * (q * symmLogGrad (u z) (v z)) := by
        rw [Finset.sum_comm]; simp_rw [sum_mul_const_real]
    _ = ∑ z, q * symmLogGrad (u z) (v z) := by simp_rw [sum_restTransProb_right, one_mul]

/-- Integrated relative entropy bound along the hypercube flow:
`H(ν | μ) ≤ H(ν_t | μ) + ((1 - e^{-2t}) / 2) I(ν | μ)` for `t ≥ 0`. -/
theorem klDiv_le_klDiv_hypercubeFlow_add_fisherInfo (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x})
    {t : ℝ} (ht : 0 ≤ t) :
    (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal ≤
      (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal +
        ((1 - Real.exp (-2 * t)) / 2) * hypercubeFisherInfo N ν := by
  rw [klDiv_eq_klDiv_hypercubeFlow_add_integral N ν hpos ht]
  refine add_le_add_right ?_ _
  have hint₁ : IntervalIntegrable (fun s ↦ hypercubeFisherInfo N (hypercubeFlow N s ν))
      volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
    exact (continuousOn_hypercubeFisherInfo_flow N ν hpos t).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint₂ : IntervalIntegrable (fun s ↦ Real.exp (-2 * s) * hypercubeFisherInfo N ν)
      volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 t
  have hmono : ∫ s in (0 : ℝ)..t, hypercubeFisherInfo N (hypercubeFlow N s ν) ≤
      ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) * hypercubeFisherInfo N ν :=
    intervalIntegral.integral_mono_on ht hint₁ hint₂ fun s hs ↦
      hypercubeFisherInfo_flow_le N ν hpos hs.1
  have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) = (1 - Real.exp (-2 * t)) / 2 := by
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
        HasDerivAt (fun u ↦ -Real.exp (-2 * u) / 2) (Real.exp (-2 * s)) s := by
      intro s _
      convert (hasDerivAt_exp_neg_two_mul s).neg.div_const (2 : ℝ) using 1
      ring
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    rw [heval]
    have hexp0 : Real.exp (-2 * (0 : ℝ)) = 1 := by simp
    rw [hexp0]; ring
  rw [intervalIntegral.integral_mul_const, hexp_int] at hmono
  exact hmono

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) atTop (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (nhds (a i))) :
    Tendsto (fun t ↦ ∏ i ∈ s, f i t) atTop (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Convergence to equilibrium: as `t → ∞`, `H(ν_t | μ) → 0`. -/
theorem tendsto_klDiv_hypercubeFlow_atTop (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] :
    Tendsto
      (fun t ↦ (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal)
      atTop (nhds 0) := by
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hstep : ∀ b₁ b₂ : Bool,
      Tendsto (fun t : ℝ ↦ hypercubeStepProb t b₁ b₂) atTop (nhds (1 / 2 : ℝ)) := by
    intro b₁ b₂
    simp_rw [hypercubeStepProb_def]
    split_ifs
    · simpa using (hexp_zero.const_add (1 : ℝ)).div_const (2 : ℝ)
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero).div_const (2 : ℝ)
  have htrans : ∀ x y : Fin N → Bool,
      Tendsto (fun t : ℝ ↦ hypercubeTransProb N t x y) atTop (nhds ((2 : ℝ) ^ (-(N : ℤ)))) := by
    intro x y
    have hprod := tendsto_finset_prod' Finset.univ fun i (_ : i ∈ Finset.univ) ↦ hstep (x i) (y i)
    have hpow : (∏ _ : Fin N, (1 / 2 : ℝ)) = (2 : ℝ) ^ (-(N : ℤ)) := by
      simp [zpow_neg, zpow_natCast]
    simpa [hypercubeTransProb_def, hpow] using hprod
  have hmass : ∀ y : Fin N → Bool,
      Tendsto (fun t : ℝ ↦ (hypercubeFlow N t ν).real {y}) atTop
        (nhds ((2 : ℝ) ^ (-(N : ℤ)))) := by
    intro y
    have hev : (fun t : ℝ ↦ (hypercubeFlow N t ν).real {y}) =ᶠ[atTop]
        fun t ↦ ∑ x : Fin N → Bool, ν.real {x} * hypercubeTransProb N t x y := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hypercubeFlow_real_singleton N ht ν y
    rw [Filter.tendsto_congr' hev]
    have hsum_tendsto := tendsto_finset_sum' Finset.univ fun x (_ : x ∈ Finset.univ) ↦
      (htrans x y).const_mul (ν.real {x})
    rw [← sum_mul_const_real, sum_real_singleton_eq_one, one_mul] at hsum_tendsto
    exact hsum_tendsto
  have hterm : ∀ y : Fin N → Bool,
      Tendsto (fun t : ℝ ↦ (hypercubeFlow N t ν).real {y} *
          Real.log (hypercubeDensity N (hypercubeFlow N t ν) y))
        atTop (nhds 0) := by
    intro y
    have hdens : Tendsto (fun t : ℝ ↦ hypercubeDensity N (hypercubeFlow N t ν) y)
        atTop (nhds 1) := by
      have h1 := (hmass y).const_mul ((2 : ℝ) ^ N)
      have hpow : (2 : ℝ) ^ N * (2 : ℝ) ^ (-(N : ℤ)) = 1 := by
        rw [← zpow_natCast, ← zpow_add₀ (by positivity)]; simp
      simpa [hypercubeDensity_def, hpow] using h1
    have hlog : Tendsto (fun t : ℝ ↦ Real.log (hypercubeDensity N (hypercubeFlow N t ν) y))
        atTop (nhds 0) := by
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdens
    simpa using (hmass y).mul hlog
  have hev_kl :
      (fun t ↦ (InformationTheory.klDiv (hypercubeFlow N t ν) (hypercubeUniformMeasure N)).toReal)
      =ᶠ[atTop] fun t ↦ ∑ y : Fin N → Bool, (hypercubeFlow N t ν).real {y} *
        Real.log (hypercubeDensity N (hypercubeFlow N t ν) y) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have : IsProbabilityMeasure (hypercubeFlow N t ν) :=
      isProbabilityMeasure_hypercubeFlow N ht ν
    exact toReal_klDiv_hypercubeUniformMeasure N (hypercubeFlow N t ν)
  rw [Filter.tendsto_congr' hev_kl]
  simpa using tendsto_finset_sum' Finset.univ fun y (_ : y ∈ Finset.univ) ↦ hterm y

/-- Bobkov–Tetali modified log-Sobolev inequality on the discrete hypercube:
`H(ν | μ) ≤ (1 / 2) I(ν | μ)` for any strictly positive probability measure `ν`. -/
theorem hypercube_modified_log_sobolev (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}) :
    (InformationTheory.klDiv ν (hypercubeUniformMeasure N)).toReal ≤
      (1 / 2 : ℝ) * hypercubeFisherInfo N ν := by
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hrhs : Tendsto
      (fun t : ℝ ↦ (InformationTheory.klDiv (hypercubeFlow N t ν)
          (hypercubeUniformMeasure N)).toReal +
        ((1 - Real.exp (-2 * t)) / 2) * hypercubeFisherInfo N ν)
      atTop (nhds ((1 / 2 : ℝ) * hypercubeFisherInfo N ν)) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero).div_const (2 : ℝ)).mul_const
      (hypercubeFisherInfo N ν)
    simpa using (tendsto_klDiv_hypercubeFlow_atTop N ν).add h1
  refine le_of_tendsto_of_tendsto tendsto_const_nhds hrhs ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact klDiv_le_klDiv_hypercubeFlow_add_fisherInfo N ν hpos ht

/-- Extended-nonnegative discrete (modified) Fisher information `I(ν | μ)` on `Fin N → Bool`,
equal to `ENNReal.ofReal (hypercubeFisherInfo N ν)` when `ν` has full support and `⊤` otherwise.
-/
@[expose] noncomputable def hypercubeFisherInfoENNReal (N : ℕ)
    (ν : Measure (Fin N → Bool)) : ℝ≥0∞ := by
  classical
  exact if ∀ x : Fin N → Bool, 0 < ν.real {x} then
    ENNReal.ofReal (hypercubeFisherInfo N ν) else ⊤

/-- Definitional unfolding of `hypercubeFisherInfoENNReal`. -/
theorem hypercubeFisherInfoENNReal_def (N : ℕ) (ν : Measure (Fin N → Bool)) :
    hypercubeFisherInfoENNReal N ν = by
      classical
      exact if ∀ x : Fin N → Bool, 0 < ν.real {x} then
        ENNReal.ofReal (hypercubeFisherInfo N ν) else ⊤ := rfl

/-- On strictly positive measures, `hypercubeFisherInfoENNReal` equals
`ENNReal.ofReal (hypercubeFisherInfo N ν)`. -/
theorem hypercubeFisherInfoENNReal_of_pos (N : ℕ) (ν : Measure (Fin N → Bool))
    (hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}) :
    hypercubeFisherInfoENNReal N ν = ENNReal.ofReal (hypercubeFisherInfo N ν) := by
  classical
  rw [hypercubeFisherInfoENNReal_def]
  simp [hpos]

/-- `hypercubeFisherInfoENNReal N ν = ⊤` if and only if `ν` does not have full support. -/
theorem hypercubeFisherInfoENNReal_eq_top_iff (N : ℕ) (ν : Measure (Fin N → Bool)) :
    hypercubeFisherInfoENNReal N ν = ⊤ ↔ ∃ x : Fin N → Bool, ¬ 0 < ν.real {x} := by
  classical
  rw [hypercubeFisherInfoENNReal_def]
  by_cases h : ∀ x : Fin N → Bool, 0 < ν.real {x}
  · simp [h]
  · simp only [h, ↓reduceIte, true_iff]; exact not_forall.mp h

/-- The uniform measure on the hypercube has zero extended-nonnegative Fisher information. -/
@[simp]
theorem hypercubeFisherInfoENNReal_uniform (N : ℕ) :
    hypercubeFisherInfoENNReal N (hypercubeUniformMeasure N) = 0 := by
  have hpos : ∀ x : Fin N → Bool, 0 < (hypercubeUniformMeasure N).real {x} := fun x ↦ by
    rw [hypercubeUniformMeasure_real_singleton]; positivity
  rw [hypercubeFisherInfoENNReal_of_pos N _ hpos, hypercubeFisherInfo_uniform, ENNReal.ofReal_zero]

/-- Extended-nonnegative Fisher information decay along the hypercube flow for `0 ≤ t`. -/
theorem hypercubeFisherInfoENNReal_flow_le (N : ℕ) (ν : Measure (Fin N → Bool))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    hypercubeFisherInfoENNReal N (hypercubeFlow N t ν) ≤
      ENNReal.ofReal (Real.exp (-2 * t)) * hypercubeFisherInfoENNReal N ν := by
  by_cases hpos : ∀ x : Fin N → Bool, 0 < ν.real {x}
  · have hpos_t : ∀ x : Fin N → Bool, 0 < (hypercubeFlow N t ν).real {x} := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa [hypercubeFlow_zero] using hpos
      · exact hypercubeFlow_real_singleton_pos N ht_pos ν
    rw [hypercubeFisherInfoENNReal_of_pos N _ hpos_t, hypercubeFisherInfoENNReal_of_pos N _ hpos,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hypercubeFisherInfo_flow_le N ν hpos ht)
  · rw [(hypercubeFisherInfoENNReal_eq_top_iff N ν).mpr (not_forall.mp hpos),
      ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.2 (Real.exp_pos _))]
    exact le_top

end Papers.arxiv_2312_01368
