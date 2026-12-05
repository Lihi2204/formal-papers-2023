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

public import Mathlib.Probability.ConditionalExpectation
public import Papers.arxiv_2304_04657.MonotoneIterations

/-!
# Multi-Type Galton--Watson Recursion, Discrete Lattice Orthant, and Conditional Laws

This module develops the carriers, discrete lattice recursion, and conditional-law infrastructure
for Section 6 (*Generalized multi-type Galton--Watson process*, `main.tex`, lines 895–930,
986–998) of Györfi, Lovas, and Rásonyi, *On the strong stability of
ergodic iterations* (`arXiv:2304.04657`), under standard Lean axioms:

- Driving sequence state space `GwiDrive d`, natural-vector GWI recursion `gwiStep`, and
  coordinatewise monotonicity and joint measurability (`monotone_gwiStep`,
  `measurable_uncurry_gwiStep`).
- Discrete lattice subtype `NatOrthant d` of `NonnegOrthant d`, canonical equivalence
  `natVecEquivNatOrthant`, and lifted transition map `gwiLatStep` with trajectory conjugations
  (`iterSteps_gwiLatStep_natVecToNatOrthant`, `forwardIter_gwiLatStep_natVecToNatOrthant`,
  `forwardIterRand_gwiLatStep_natVecToNatOrthant`).
- Equal conditional law predicate `HasSameCondLaw` (`main.tex`, lines 926–927) together with
  marginal distributional equality (`HasSameCondLaw.identDistrib`) and equal conditional
  expectations on countable discrete spaces (`HasSameCondLaw.condExp_comp_ae_eq`).

## Main declarations

- `Papers.arxiv_2304_04657.GwiDrive`, `Papers.arxiv_2304_04657.gwiStep`,
  `Papers.arxiv_2304_04657.monotone_gwiStep`,
  `Papers.arxiv_2304_04657.measurable_uncurry_gwiStep`.
- `Papers.arxiv_2304_04657.NatOrthant`, `Papers.arxiv_2304_04657.natVecToNatOrthant`,
  `Papers.arxiv_2304_04657.natVecEquivNatOrthant`,
  `Papers.arxiv_2304_04657.constNatOrthant`, `Papers.arxiv_2304_04657.gwiLatStep`.
- `Papers.arxiv_2304_04657.HasSameCondLaw`,
  `Papers.arxiv_2304_04657.HasSameCondLaw.identDistrib`,
  `Papers.arxiv_2304_04657.HasSameCondLaw.condExp_comp_ae_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2304.04657`), Section 6,
lines 895–930 and 986–998.

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_04657

section CarriersAndGwiRecursion

/-- Driving space `(C_n, B_n)` for a $d$-type Galton--Watson process with immigration, where
`z.1 j i` is the offspring vector of the `j`-th individual of type `i` and `z.2` is the
immigration vector. -/
abbrev GwiDrive (d : ℕ) : Type := (ℕ → Fin d → (Fin d → ℕ)) × (Fin d → ℕ)

/-- One-step recursion `F(x, z)` on `Fin d → ℕ` for the $d$-type Galton--Watson process with
immigration (`main.tex`, lines 905, 988). -/
def gwiStep {d : ℕ} (x : Fin d → ℕ) (z : GwiDrive d) : Fin d → ℕ :=
  fun k ↦ (∑ i : Fin d, ∑ j ∈ Finset.range (x i), z.1 j i k) + z.2 k

/-- Definitional expansion of `gwiStep`. -/
lemma gwiStep_def {d : ℕ} (x : Fin d → ℕ) (z : GwiDrive d) :
    gwiStep x z = fun k ↦ (∑ i : Fin d, ∑ j ∈ Finset.range (x i), z.1 j i k) + z.2 k := by
  rfl

@[simp, grind =] lemma gwiStep_apply {d : ℕ} (x : Fin d → ℕ) (z : GwiDrive d) (k : Fin d) :
    gwiStep x z k = (∑ i : Fin d, ∑ j ∈ Finset.range (x i), z.1 j i k) + z.2 k := by rfl

@[simp, grind =] lemma gwiStep_zero {d : ℕ} (z : GwiDrive d) : gwiStep 0 z = z.2 := by
  ext k; simp [gwiStep_apply]

/-- Coordinatewise monotonicity of `x ↦ gwiStep x z`. -/
theorem monotone_gwiStep {d : ℕ} (z : GwiDrive d) : Monotone fun x ↦ gwiStep x z := by
  intro x y hxy k
  simp only [gwiStep_apply]
  exact Nat.add_le_add_right (Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono (hxy i))) (z.2 k)

/-- Joint measurability of `Function.uncurry f` when the first domain `α` is countable with
measurable singletons and each fiber `f a` is measurable. -/
theorem measurable_uncurry_of_countable_discrete {α β γ : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSpace γ]
    {f : α → β → γ} (hf : ∀ a, Measurable (f a)) : Measurable (Function.uncurry f) := by
  intro s hs
  have heq : Function.uncurry f ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ (f a ⁻¹' s) := by
    ext ⟨a, b⟩; simp [Function.uncurry]
  rw [heq]
  exact MeasurableSet.iUnion fun a ↦ (MeasurableSet.singleton a).prod (hf a hs)

/-- Measurability of `z ↦ gwiStep x z` for a fixed population vector `x : Fin d → ℕ`. -/
theorem measurable_gwiStep_fixed {d : ℕ} (x : Fin d → ℕ) :
    Measurable fun z : GwiDrive d ↦ gwiStep x z := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  have h1 : Measurable fun z : GwiDrive d ↦
      ∑ i : Fin d, ∑ j ∈ Finset.range (x i), z.1 j i k :=
    Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      (measurable_pi_apply k).comp
        ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp measurable_fst))
  exact h1.add ((measurable_pi_apply k).comp measurable_snd)

/-- Joint measurability of `Function.uncurry gwiStep` on `(Fin d → ℕ) × GwiDrive d`. -/
@[fun_prop] theorem measurable_uncurry_gwiStep {d : ℕ} :
    Measurable (Function.uncurry (gwiStep (d := d))) :=
  measurable_uncurry_of_countable_discrete measurable_gwiStep_fixed

/-- Subtype of `NonnegOrthant d` consisting of vectors with natural-number coordinates. -/
@[expose] def NatOrthant (d : ℕ) : Type :=
  {x : NonnegOrthant d // ∀ i : Fin d, ∃ k : ℕ, x.1 i = (k : ℝ)}

namespace NatOrthant

/-- Zero vector in `NatOrthant d`. -/
instance instZero (d : ℕ) : Zero (NatOrthant d) := ⟨⟨0, fun _ ↦ ⟨0, by simp⟩⟩⟩

/-- Canonical inhabited instance for `NatOrthant d`. -/
instance instInhabited (d : ℕ) : Inhabited (NatOrthant d) := ⟨0⟩

/-- Coordinatewise addition on `NatOrthant d`. -/
instance instAdd (d : ℕ) : Add (NatOrthant d) :=
  ⟨fun x y ↦ ⟨x.1 + y.1, fun i ↦ by
    obtain ⟨a, ha⟩ := x.2 i
    obtain ⟨b, hb⟩ := y.2 i
    exact ⟨a + b, by simp [ha, hb, Nat.cast_add]⟩⟩⟩

/-- Coordinatewise partial order inherited from `NonnegOrthant d`. -/
instance instPartialOrder (d : ℕ) : PartialOrder (NatOrthant d) :=
  inferInstanceAs <| PartialOrder {x : NonnegOrthant d // ∀ i : Fin d, ∃ k : ℕ, x.1 i = (k : ℝ)}

/-- Euclidean metric space structure inherited from `NonnegOrthant d`. -/
noncomputable instance instMetricSpace (d : ℕ) : MetricSpace (NatOrthant d) :=
  inferInstanceAs <| MetricSpace {x : NonnegOrthant d // ∀ i : Fin d, ∃ k : ℕ, x.1 i = (k : ℝ)}

/-- Subspace measurable structure inherited from `NonnegOrthant d`. -/
instance instMeasurableSpace (d : ℕ) : MeasurableSpace (NatOrthant d) :=
  inferInstanceAs <| MeasurableSpace {x : NonnegOrthant d // ∀ i : Fin d, ∃ k : ℕ, x.1 i = (k : ℝ)}

/-- The subtype inclusion `Subtype.val : NatOrthant d → NonnegOrthant d` is an isometry. -/
theorem isometry_val (d : ℕ) : Isometry (Subtype.val : NatOrthant d → NonnegOrthant d) :=
  fun _ _ ↦ rfl

/-- The embedding `fun x : NatOrthant d ↦ x.1.1` into `EuclideanSpace ℝ (Fin d)` is an
isometry. -/
theorem isometry_euclidean (d : ℕ) : Isometry (fun x : NatOrthant d ↦ x.1.1) :=
  fun _ _ ↦ rfl

/-- The embedding `fun x : NatOrthant d ↦ x.1.1` is $1$-Lipschitz. -/
theorem lipschitzWith_euclidean (d : ℕ) : LipschitzWith 1 (fun x : NatOrthant d ↦ x.1.1) :=
  (isometry_euclidean d).lipschitzWith

private lemma isInducing_val (d : ℕ) :
    Topology.IsInducing (fun x : NatOrthant d ↦ x.1) :=
  (isometry_val d).isEmbedding.isInducing

/-- Borel measurability compatibility for `NatOrthant d`. -/
instance instBorelSpace (d : ℕ) : BorelSpace (NatOrthant d) where
  measurable_eq := by
    have h2 : borel (NatOrthant d) =
        MeasurableSpace.comap (fun x : NatOrthant d ↦ x.1)
          (borel (NonnegOrthant d)) := by
      rw [← borel_comap, ← (isInducing_val d).eq_induced]
    rw [h2, ← BorelSpace.measurable_eq]; rfl

/-- Every vector in `NatOrthant d` has integer coordinates in `EuclideanSpace ℝ (Fin d)`. -/
theorem isIntValuedVec_val {d : ℕ} (x : NatOrthant d) : IsIntValuedVec x.1.1 := by
  rw [isIntValuedVec_iff]
  intro i
  obtain ⟨k, hk⟩ := x.2 i
  exact ⟨(k : ℤ), by simpa using hk⟩

/-- Two elements of `NatOrthant d` at distance `< 1` are equal. -/
theorem eq_of_dist_lt_one {d : ℕ} {x y : NatOrthant d} (h : dist x y < 1) : x = y := by
  apply Subtype.ext ∘ NonnegOrthant.ext
  have hnorm : ‖x.1.1 - y.1.1‖ < 1 := by
    change dist x.1.1 y.1.1 < 1 at h
    rwa [dist_eq_norm] at h
  exact (isIntValuedVec_val x).eq_of_norm_sub_lt_one (isIntValuedVec_val y) hnorm

/-- `NatOrthant d` has the discrete topology. -/
instance instDiscreteTopology (d : ℕ) : DiscreteTopology (NatOrthant d) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_
  have hball : Metric.ball x 1 = ({x} : Set (NatOrthant d)) := by
    ext y; simp only [Metric.mem_ball, Set.mem_singleton_iff]
    exact ⟨fun h ↦ eq_of_dist_lt_one h, fun h ↦ by simp [h]⟩
  rw [← hball]
  exact Metric.isOpen_ball

/-- `NatOrthant d` is complete as a uniformly discrete metric space. -/
instance instCompleteSpace (d : ℕ) : CompleteSpace (NatOrthant d) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  refine ⟨u N, tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_⟩
  exact eq_of_dist_lt_one (hN n hn N le_rfl)

variable {d : ℕ}

/-- Extensionality for `NatOrthant d`. -/
@[ext] theorem ext {x y : NatOrthant d} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Extensionality into `EuclideanSpace ℝ (Fin d)` for `NatOrthant d`. -/
theorem ext_euclidean {x y : NatOrthant d} (h : x.1.1 = y.1.1) : x = y :=
  Subtype.ext (NonnegOrthant.ext h)

@[simp] lemma val_mk (x : NonnegOrthant d) (hx : ∀ i : Fin d, ∃ k : ℕ, x.1 i = (k : ℝ)) :
    (⟨x, hx⟩ : NatOrthant d).1 = x := rfl

@[simp] lemma val_zero : (0 : NatOrthant d).1 = 0 := rfl

@[simp] lemma val_add (x y : NatOrthant d) : (x + y).1 = x.1 + y.1 := rfl

/-- Coordinatewise characterization of `≤` on `NatOrthant d`. -/
@[simp, grind =] theorem le_iff {x y : NatOrthant d} : x ≤ y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Zero is the least element of `NatOrthant d`. -/
theorem zero_le (x : NatOrthant d) : 0 ≤ x := le_iff.mpr (NonnegOrthant.zero_le x.1)

/-- Distance in `NatOrthant d` equals distance in `NonnegOrthant d`. -/
@[simp, grind =] theorem dist_eq (x y : NatOrthant d) : dist x y = dist x.1 y.1 := rfl

/-- Measurability of `Subtype.val : NatOrthant d → NonnegOrthant d`. -/
@[fun_prop] theorem measurable_val (d : ℕ) :
    Measurable (Subtype.val : NatOrthant d → NonnegOrthant d) :=
  measurable_subtype_coe

/-- Measurability of `fun x : NatOrthant d ↦ x.1.1`. -/
@[fun_prop] theorem measurable_euclidean (d : ℕ) :
    Measurable (fun x : NatOrthant d ↦ x.1.1) :=
  (NonnegOrthant.measurable_val d).comp (measurable_val d)

/-- Continuity of `Subtype.val : NatOrthant d → NonnegOrthant d`. -/
@[fun_prop] theorem continuous_val (d : ℕ) :
    Continuous (Subtype.val : NatOrthant d → NonnegOrthant d) :=
  continuous_subtype_val

/-- A map into `NatOrthant d` is measurable iff its `NonnegOrthant d` coercion is measurable. -/
theorem measurable_iff {Ω : Type*} [MeasurableSpace Ω] (f : Ω → NatOrthant d) :
    Measurable f ↔ Measurable (fun ω ↦ (f ω).1) :=
  ⟨fun hf ↦ (measurable_val d).comp hf, fun hf ↦ hf.subtype_mk⟩

end NatOrthant

/-- Canonical embedding of `Fin d → ℕ` into `NatOrthant d`. -/
noncomputable def natVecToNatOrthant (d : ℕ) (x : Fin d → ℕ) : NatOrthant d :=
  ⟨natVecToNonneg d x, fun i ↦ ⟨x i, by simp⟩⟩

/-- Definitional expansion of `natVecToNatOrthant`. -/
lemma natVecToNatOrthant_def (d : ℕ) (x : Fin d → ℕ) :
    natVecToNatOrthant d x = ⟨natVecToNonneg d x, fun i ↦ ⟨x i, by simp⟩⟩ := by rfl

@[simp, grind =] lemma val_natVecToNatOrthant (d : ℕ) (x : Fin d → ℕ) :
    (natVecToNatOrthant d x).1 = natVecToNonneg d x := by rfl

@[grind =] lemma natVecToNatOrthant_apply (d : ℕ) (x : Fin d → ℕ) (i : Fin d) :
    (natVecToNatOrthant d x).1.1 i = (x i : ℝ) := by simp

@[simp, grind =] lemma natVecToNatOrthant_zero (d : ℕ) :
    natVecToNatOrthant d 0 = 0 := by
  ext i; simp

/-- Additivity of `natVecToNatOrthant`. -/
theorem natVecToNatOrthant_add (d : ℕ) (x y : Fin d → ℕ) :
    natVecToNatOrthant d (x + y) = natVecToNatOrthant d x + natVecToNatOrthant d y := by
  apply NatOrthant.ext_euclidean
  simpa using natVecToEuclidean_add d x y

/-- Order equivalence characterization for `natVecToNatOrthant`. -/
theorem natVecToNatOrthant_le_iff {d : ℕ} {x y : Fin d → ℕ} :
    natVecToNatOrthant d x ≤ natVecToNatOrthant d y ↔ x ≤ y := by
  simp [NatOrthant.le_iff, NonnegOrthant.le_iff, Pi.le_def]

/-- Injectivity of `natVecToNatOrthant`. -/
theorem natVecToNatOrthant_injective (d : ℕ) : Function.Injective (natVecToNatOrthant d) :=
  fun _ _ hxy ↦ natVecToNonneg_injective d (congrArg Subtype.val hxy)

/-- Canonical equivalence between `Fin d → ℕ` and `NatOrthant d`. -/
noncomputable def natVecEquivNatOrthant (d : ℕ) : (Fin d → ℕ) ≃ NatOrthant d where
  toFun := natVecToNatOrthant d
  invFun x i := Nat.floor (x.1.1 i)
  left_inv x := by ext i; simp [Nat.floor_natCast]
  right_inv x := by
    apply NatOrthant.ext_euclidean; ext i
    obtain ⟨k, hk⟩ := x.2 i
    simp [hk, Nat.floor_natCast]

/-- Definitional expansion of `natVecEquivNatOrthant`. -/
lemma natVecEquivNatOrthant_def (d : ℕ) :
    (natVecEquivNatOrthant d : (Fin d → ℕ) → NatOrthant d) = natVecToNatOrthant d := by rfl

@[simp, grind =] lemma natVecEquivNatOrthant_apply (d : ℕ) (x : Fin d → ℕ) :
    natVecEquivNatOrthant d x = natVecToNatOrthant d x := by rfl

@[simp, grind =] lemma natVecEquivNatOrthant_symm_natVecToNatOrthant (d : ℕ) (x : Fin d → ℕ) :
    (natVecEquivNatOrthant d).symm (natVecToNatOrthant d x) = x :=
  (natVecEquivNatOrthant d).left_inv x

@[simp] lemma natVecEquivNatOrthant_symm_apply_cast (d : ℕ) (x : NatOrthant d) (i : Fin d) :
    ((natVecEquivNatOrthant d).symm x i : ℝ) = x.1.1 i := by
  have hx : natVecToNatOrthant d ((natVecEquivNatOrthant d).symm x) = x :=
    (natVecEquivNatOrthant d).right_inv x
  simpa using congrArg (fun v : NatOrthant d ↦ v.1.1 i) hx

@[simp] lemma natVecEquivNatOrthant_symm_zero (d : ℕ) :
    (natVecEquivNatOrthant d).symm 0 = 0 := by
  rw [← natVecToNatOrthant_zero d, natVecEquivNatOrthant_symm_natVecToNatOrthant]

/-- Order equivalence characterization for `(natVecEquivNatOrthant d).symm`. -/
@[simp] theorem natVecEquivNatOrthant_symm_le_iff {d : ℕ} {x y : NatOrthant d} :
    (natVecEquivNatOrthant d).symm x ≤ (natVecEquivNatOrthant d).symm y ↔ x ≤ y := by
  rw [← natVecToNatOrthant_le_iff (d := d), ← natVecEquivNatOrthant_apply,
    ← natVecEquivNatOrthant_apply, (natVecEquivNatOrthant d).apply_symm_apply,
    (natVecEquivNatOrthant d).apply_symm_apply]

/-- Countability of `NatOrthant d`. -/
instance NatOrthant.instCountable (d : ℕ) : Countable (NatOrthant d) :=
  (natVecEquivNatOrthant d).symm.injective.countable

/-- Constant natural vector `(k, ..., k)` in `NatOrthant d`. -/
noncomputable def constNatOrthant (d k : ℕ) : NatOrthant d :=
  natVecToNatOrthant d fun _ ↦ k

/-- Definitional expansion of `constNatOrthant`. -/
lemma constNatOrthant_def (d k : ℕ) :
    constNatOrthant d k = natVecToNatOrthant d (fun _ ↦ k) := by rfl

@[simp] lemma constNatOrthant_apply (d k : ℕ) (i : Fin d) :
    (constNatOrthant d k).1.1 i = (k : ℝ) := by simp [constNatOrthant_def]

/-- GWI transition map lifted to `NatOrthant d`. -/
noncomputable def gwiLatStep {d : ℕ} (x : NatOrthant d) (z : GwiDrive d) : NatOrthant d :=
  natVecToNatOrthant d (gwiStep ((natVecEquivNatOrthant d).symm x) z)

/-- Definitional expansion of `gwiLatStep`. -/
lemma gwiLatStep_def {d : ℕ} (x : NatOrthant d) (z : GwiDrive d) :
    gwiLatStep x z = natVecToNatOrthant d (gwiStep ((natVecEquivNatOrthant d).symm x) z) := by
  rfl

@[simp, grind =] lemma gwiLatStep_natVecToNatOrthant {d : ℕ} (x : Fin d → ℕ) (z : GwiDrive d) :
    gwiLatStep (natVecToNatOrthant d x) z = natVecToNatOrthant d (gwiStep x z) := by
  simp [gwiLatStep_def]

@[simp, grind =] lemma gwiLatStep_zero {d : ℕ} (z : GwiDrive d) :
    gwiLatStep 0 z = natVecToNatOrthant d z.2 := by
  simp [gwiLatStep_def]

/-- Coordinatewise monotonicity of `x ↦ gwiLatStep x z` on `NatOrthant d`. -/
theorem monotone_gwiLatStep {d : ℕ} (z : GwiDrive d) : Monotone fun x ↦ gwiLatStep x z := by
  intro x y hxy
  dsimp only
  rw [gwiLatStep_def, gwiLatStep_def, natVecToNatOrthant_le_iff]
  exact monotone_gwiStep z (natVecEquivNatOrthant_symm_le_iff.mpr hxy)

/-- Continuity of `x ↦ gwiLatStep x z` from the discrete topology on `NatOrthant d`. -/
theorem continuous_gwiLatStep {d : ℕ} (z : GwiDrive d) : Continuous fun x ↦ gwiLatStep x z :=
  continuous_of_discreteTopology

/-- Measurability of `z ↦ gwiLatStep x z` for fixed `x : NatOrthant d`. -/
theorem measurable_gwiLatStep_fixed {d : ℕ} (x : NatOrthant d) :
    Measurable fun z : GwiDrive d ↦ gwiLatStep x z := by
  rw [show (fun z : GwiDrive d ↦ gwiLatStep x z) =
      natVecToNatOrthant d ∘ fun z ↦ gwiStep ((natVecEquivNatOrthant d).symm x) z from
    funext fun z ↦ gwiLatStep_def x z]
  exact (Measurable.of_discrete (f := natVecToNatOrthant d)).comp (measurable_gwiStep_fixed _)

/-- Joint measurability of `Function.uncurry gwiLatStep` on `NatOrthant d × GwiDrive d`. -/
@[fun_prop] theorem measurable_uncurry_gwiLatStep {d : ℕ} :
    Measurable (Function.uncurry (gwiLatStep (d := d))) :=
  measurable_uncurry_of_countable_discrete measurable_gwiLatStep_fixed

/-- Conjugation of `iterSteps` between `gwiLatStep` and `gwiStep`. -/
theorem iterSteps_gwiLatStep_natVecToNatOrthant {Ω : Type*} {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (k : ℤ) (m : ℕ) (ω : Ω) (v : Fin d → ℕ) :
    iterSteps gwiLatStep Z k m ω (natVecToNatOrthant d v) =
      natVecToNatOrthant d (iterSteps gwiStep Z k m ω v) := by
  induction m with
  | zero => simp
  | succ m ih => simp [iterSteps_succ, ih]

/-- Conjugation of `forwardIter` between `gwiLatStep` and `gwiStep`. -/
theorem forwardIter_gwiLatStep_natVecToNatOrthant {Ω : Type*} {d : ℕ} (Z : ℤ → Ω → GwiDrive d)
    (v : Fin d → ℕ) (n : ℕ) (ω : Ω) :
    forwardIter gwiLatStep Z (natVecToNatOrthant d v) n ω =
      natVecToNatOrthant d (forwardIter gwiStep Z v n ω) := by
  simp [forwardIter_def, iterSteps_gwiLatStep_natVecToNatOrthant]

/-- Conjugation of `forwardIterRand` between `gwiLatStep` and `gwiStep`. -/
theorem forwardIterRand_gwiLatStep_natVecToNatOrthant {Ω : Type*} {d : ℕ}
    (Z : ℤ → Ω → GwiDrive d) (V : Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    forwardIterRand gwiLatStep Z (fun ω' ↦ natVecToNatOrthant d (V ω')) n ω =
      natVecToNatOrthant d (forwardIterRand gwiStep Z V n ω) := by
  simp [forwardIterRand_def, forwardIter_gwiLatStep_natVecToNatOrthant]

/-- Equal conditional law predicate for `X, Y : Ω → α` given `m : MeasurableSpace Ω`
(`main.tex`, lines 926–927). -/
def HasSameCondLaw {Ω α : Type*} (X Y : Ω → α) (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] (μ : @Measure Ω mΩ) : Prop :=
  ∀ s : Set α, MeasurableSet s →
    μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ X | m] =ᵐ[μ]
      μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y | m]

/-- Definitional expansion of `HasSameCondLaw`. -/
lemma hasSameCondLaw_def {Ω α : Type*} (X Y : Ω → α) (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] (μ : @Measure Ω mΩ) :
    HasSameCondLaw X Y m μ = (∀ s : Set α, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ X | m] =ᵐ[μ]
        μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y | m]) := by rfl

@[simp, grind =] lemma hasSameCondLaw_iff {Ω α : Type*} {X Y : Ω → α}
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace α]
    {μ : @Measure Ω mΩ} :
    HasSameCondLaw X Y m μ ↔ ∀ s : Set α, MeasurableSet s →
      μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ X | m] =ᵐ[μ]
        μ[s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y | m] := by rfl

/-- Symmetry of `HasSameCondLaw`. -/
theorem HasSameCondLaw.symm {Ω α : Type*} {X Y : Ω → α} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {μ : @Measure Ω mΩ}
    (h : HasSameCondLaw X Y m μ) : HasSameCondLaw Y X m μ :=
  fun s hs ↦ (h s hs).symm

/-- Equal conditional law implies identical marginal distributions on finite measure spaces. -/
theorem HasSameCondLaw.identDistrib {Ω α : Type*} {X Y : Ω → α} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) (hX : Measurable X) (hY : Measurable Y) (hSame : HasSameCondLaw X Y m μ) :
    IdentDistrib X Y μ μ := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply hX hs, Measure.map_apply hY hs]
  have hint_eq : ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ∘ X) ω ∂μ =
      ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y) ω ∂μ := by
    rw [← integral_condExp hm, integral_congr_ae (hSame s hs), integral_condExp hm]
  have hreal_eq : μ.real (X ⁻¹' s) = μ.real (Y ⁻¹' s) := by
    have hX' : ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ∘ X) ω ∂μ = μ.real (X ⁻¹' s) := by
      have hind : (s.indicator (fun _ ↦ (1 : ℝ)) ∘ X) =
          (X ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : X ω ∈ s <;> simp [hω]
      rw [hind, integral_indicator (hX hs), setIntegral_const, smul_eq_mul, mul_one]
    have hY' : ∫ ω, (s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y) ω ∂μ = μ.real (Y ⁻¹' s) := by
      have hind : (s.indicator (fun _ ↦ (1 : ℝ)) ∘ Y) =
          (Y ⁻¹' s).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : Y ω ∈ s <;> simp [hω]
      rw [hind, integral_indicator (hY hs), setIntegral_const, smul_eq_mul, mul_one]
    linarith
  have hof := congrArg ENNReal.ofReal hreal_eq
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hof

/-- On countable discrete spaces, equal conditional law implies equal conditional expectations
for any nonnegative integrable composition `f ∘ X`. -/
theorem HasSameCondLaw.condExp_comp_ae_eq {Ω α : Type*} {X Y : Ω → α} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace α] [Countable α] [DiscreteMeasurableSpace α]
    {μ : @Measure Ω mΩ} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    (hX : Measurable X) (hY : Measurable Y) (hSame : HasSameCondLaw X Y m μ) {f : α → ℝ}
    (hf_nn : ∀ a, 0 ≤ f a) (hf_int : Integrable (f ∘ X) μ) :
    Integrable (f ∘ Y) μ ∧ μ[f ∘ X | m] =ᵐ[μ] μ[f ∘ Y | m] := by
  have hf_meas : Measurable f := Measurable.of_discrete
  have hid := hSame.identDistrib hm hX hY
  have hfY_int : Integrable (f ∘ Y) μ := (hid.comp hf_meas).integrable_iff.mp hf_int
  refine ⟨hfY_int, ?_⟩
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hfY_int (g := μ[f ∘ X | m])
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun A hA _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable
  rw [setIntegral_condExp hm hf_int hA]
  have h_atom : ∀ a : α, μ (A ∩ X ⁻¹' {a}) = μ (A ∩ Y ⁻¹' {a}) := fun a ↦ by
    have hs : MeasurableSet ({a} : Set α) := MeasurableSet.singleton a
    have h1X : Integrable (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ X) μ :=
      Integrable.of_bound ((measurable_const.indicator hs).comp hX).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : X ω ∈ ({a} : Set α) <;> simp [hω])
    have h1Y : Integrable (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ Y) μ :=
      Integrable.of_bound ((measurable_const.indicator hs).comp hY).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by
          by_cases hω : Y ω ∈ ({a} : Set α) <;> simp [hω])
    have hset_eq : ∫ ω in A, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ X) ω ∂μ =
        ∫ ω in A, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ Y) ω ∂μ := by
      rw [← setIntegral_condExp hm h1X hA,
        setIntegral_congr_ae (hm _ hA) ((hSame {a} hs).mono fun ω hω _ ↦ hω),
        setIntegral_condExp hm h1Y hA]
    have hLX : ∫ ω in A, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ X) ω ∂μ =
        μ.real (A ∩ X ⁻¹' {a}) := by
      have hind : (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ X) =
          (X ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : X ω ∈ ({a} : Set α) <;> simp [hω]
      rw [hind, setIntegral_indicator (hX hs), setIntegral_const, smul_eq_mul, mul_one]
    have hLY : ∫ ω in A, (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ Y) ω ∂μ =
        μ.real (A ∩ Y ⁻¹' {a}) := by
      have hind : (({a} : Set α).indicator (fun _ ↦ (1 : ℝ)) ∘ Y) =
          (Y ⁻¹' {a}).indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; by_cases hω : Y ω ∈ ({a} : Set α) <;> simp [hω]
      rw [hind, setIntegral_indicator (hY hs), setIntegral_const, smul_eq_mul, mul_one]
    have hreal : μ.real (A ∩ X ⁻¹' {a}) = μ.real (A ∩ Y ⁻¹' {a}) := by linarith
    have hof := congrArg ENNReal.ofReal hreal
    simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)] using hof
  have hlint_eq : ∫⁻ ω in A, ENNReal.ofReal ((f ∘ X) ω) ∂μ =
      ∫⁻ ω in A, ENNReal.ofReal ((f ∘ Y) ω) ∂μ := by
    let PX : α → Set Ω := fun a ↦ A ∩ X ⁻¹' {a}
    let PY : α → Set Ω := fun a ↦ A ∩ Y ⁻¹' {a}
    have hPX_m : ∀ a, MeasurableSet (PX a) := fun a ↦
      (hm _ hA).inter (hX (MeasurableSet.singleton a))
    have hPY_m : ∀ a, MeasurableSet (PY a) := fun a ↦
      (hm _ hA).inter (hY (MeasurableSet.singleton a))
    have hPX_disj : Pairwise (Disjoint on PX) := fun _ _ hab ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.2.symm.trans h2.2)
    have hPY_disj : Pairwise (Disjoint on PY) := fun _ _ hab ↦
      Set.disjoint_left.mpr fun ω h1 h2 ↦ hab (h1.2.symm.trans h2.2)
    have hPX_union : (⋃ a : α, PX a) = A := by ext ω; simp [PX]
    have hPY_union : (⋃ a : α, PY a) = A := by ext ω; simp [PY]
    have h1 := lintegral_iUnion (μ := μ) hPX_m hPX_disj (fun ω ↦ ENNReal.ofReal ((f ∘ X) ω))
    have h2 := lintegral_iUnion (μ := μ) hPY_m hPY_disj (fun ω ↦ ENNReal.ofReal ((f ∘ Y) ω))
    rw [hPX_union] at h1
    rw [hPY_union] at h2
    rw [h1, h2]
    refine tsum_congr fun a ↦ ?_
    have hX_const : ∫⁻ ω in PX a, ENNReal.ofReal ((f ∘ X) ω) ∂μ =
        ENNReal.ofReal (f a) * μ (PX a) := by
      have hcon := setLIntegral_congr_fun (μ := μ) (hPX_m a)
        (f := fun ω ↦ ENNReal.ofReal ((f ∘ X) ω)) (g := fun _ ↦ ENNReal.ofReal (f a))
        fun ω hω ↦ by dsimp only; rw [Function.comp_apply, show X ω = a from hω.2]
      rw [hcon, setLIntegral_const]
    have hY_const : ∫⁻ ω in PY a, ENNReal.ofReal ((f ∘ Y) ω) ∂μ =
        ENNReal.ofReal (f a) * μ (PY a) := by
      have hcon := setLIntegral_congr_fun (μ := μ) (hPY_m a)
        (f := fun ω ↦ ENNReal.ofReal ((f ∘ Y) ω)) (g := fun _ ↦ ENNReal.ofReal (f a))
        fun ω hω ↦ by dsimp only; rw [Function.comp_apply, show Y ω = a from hω.2]
      rw [hcon, setLIntegral_const]
    rw [hX_const, hY_const, h_atom a]
  have hI1 : 0 ≤ ∫ ω in A, (f ∘ X) ω ∂μ := integral_nonneg fun ω ↦ hf_nn (X ω)
  have hI2 : 0 ≤ ∫ ω in A, (f ∘ Y) ω ∂μ := integral_nonneg fun ω ↦ hf_nn (Y ω)
  rw [← ENNReal.ofReal_eq_ofReal_iff hI1 hI2,
    ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (Eventually.of_forall fun ω ↦ hf_nn _),
    ofReal_integral_eq_lintegral_ofReal hfY_int.integrableOn (Eventually.of_forall fun ω ↦ hf_nn _)]
  exact hlint_eq

end CarriersAndGwiRecursion

end Papers.arxiv_2304_04657
