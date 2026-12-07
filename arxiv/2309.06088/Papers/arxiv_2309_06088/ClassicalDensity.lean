module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Szilárd Gy. Révész, "Kahane's upper density and syndetic sets in LCA groups",
arXiv:2309.06088 (v2), https://arxiv.org/abs/2309.06088v2. Original paper copyright (c) 2023
the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.Group.Pointwise.Set.SyndeticThickSet
public import PaperLib.Combinatorics.Ramsey.Syndetic
public import PaperLib.Dynamics.LinearDynamics.UpperDensity.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Finsupp.Fintype
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Filter.ENNReal
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Classical Kahane Upper Density and Classical Difference-Set Propositions

This module formalizes the classical asymptotic uniform upper densities (Kahane's upper density)
on $\mathbb{R}$, $\mathbb{R}^d$, $\mathbb{Z}$, and $\mathbb{Z}^d$, together with the three
classical difference-set propositions discussed in Sections 1, 2, and 7 of Révész
(arXiv:2309.06088v2): the Erdős–Sárközy bounded-gaps proposition on $\mathbb{N}$, Hegyvári's
proposition on $\sigma$-finite Abelian groups, and Fürstenberg's syndeticity proposition on
$\mathbb{Z}$, along with concrete non-vacuity witnesses on infinite domains.

## Main declarations

- `kahaneUpperDensity`, `kahaneUpperDensitySet`,
  `kahaneUpperDensityCount`: classical Kahane asymptotic uniform upper density on
  `EuclideanSpace ℝ (Fin d)` for measures, measurable sets, and counting measures of subsets.
- `kahaneUpperDensityReal`: one-dimensional Kahane counting upper density on `ℝ`,
  with interval/ball correspondence `setOf_abs_sub_le_eq_inter_closedBall`.
- `intLatticeEmb`, `kahaneUpperDensityInt`: canonical embedding of
  `Fin d → ℤ` into `EuclideanSpace ℝ (Fin d)` and classical Kahane upper density on $\mathbb{Z}^d$.
- `kahaneUpperDensityIntOne`: one-dimensional Kahane upper density on $\mathbb{Z}$
  with floor-interval identification `setOf_abs_int_sub_le_eq_Icc`.
- `posDiffSet`, `erdos_sarkozy_infinite`, `erdos_sarkozy_isSyndetic`,
  `erdos_sarkozy_bounded_gaps`: the Erdős–Sárközy proposition for subsets of $\mathbb{N}$ of
  positive upper natural density.
- `IsSigmaFiniteExhaustion`, `subgroupUpperDensity`,
  `hegyvari_sigmaFinite`, `hegyvari_sigmaFinite_natFloor`:
  $\sigma$-finite Abelian groups, upper density relative to a finite-subgroup exhaustion, and
  Hegyvári's difference-set covering theorem.
- `furstenberg_int_finset`, `furstenberg_int`: Fürstenberg's
  syndeticity theorem for subsets of $\mathbb{Z}$ with positive Kahane upper density.
- Non-vacuity witnesses: `upperNaturalDensity_even_pos`,
  `kahaneUpperDensityIntOne_even_pos`,
  `exists_infinite_sigmaFiniteExhaustion_with_pos_density`.

## Source correspondence

Corresponds to `main.tex` (arXiv:2309.06088v2):
- `Definition 1` (`def:K2`), `Eq. (1)` (`RUNdensity`): `kahaneUpperDensityReal`,
  `setOf_abs_sub_le_eq_inter_closedBall`.
- `Eq. (2)` (`RUNdensity2`), `Eq. (4)` (`def:Rnu-density`):
  `kahaneUpperDensity`, `kahaneUpperDensitySet`,
  `kahaneUpperDensityCount`, `intLatticeEmb`,
  `kahaneUpperDensityInt`.
- `Proposition 1` / `Proposition 6` (`prop:Furst`, Sections 1 & 7): `kahaneUpperDensityIntOne`,
  `furstenberg_int_finset`, `furstenberg_int`.
- `Proposition 4` (`prop:ErdSar`, Section 7): `posDiffSet`, `erdos_sarkozy_infinite`,
  `erdos_sarkozy_isSyndetic`, `erdos_sarkozy_bounded_gaps`.
- `Eq. (14)` (`GHdensity`), `Proposition 5` (`thm:hegyvari`, Section 7):
  `IsSigmaFiniteExhaustion`, `subgroupUpperDensity`,
  `hegyvari_sigmaFinite`, `hegyvari_sigmaFinite_natFloor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_06088

open Filter Set MeasureTheory
open scoped ENNReal Pointwise

/-! ### 1. Classical Kahane Upper Density on `ℝᵈ`, `ℝ`, `ℤᵈ`, and `ℤ` -/

section EuclideanDensity

/-- Classical Kahane asymptotic uniform upper density of a measure `ν` on `ℝᵈ` with respect to a
base set `K ⊆ ℝᵈ`, defined as
$\limsup_{r \to \infty} \bigl(\sup_{x \in \mathbb{R}^d} \nu(x + rK)\bigr) / |rK|$. -/
@[expose] noncomputable def kahaneUpperDensity {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    (⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K))) / volume (r • K)) atTop

/-- Unfolding equation for `kahaneUpperDensity`. -/
lemma kahaneUpperDensity_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    kahaneUpperDensity K ν =
      limsup (fun r : ℝ ↦
        (⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K))) / volume (r • K)) atTop :=
  rfl

/-- Classical Kahane upper density of a subset `A ⊆ ℝᵈ` with respect to Lebesgue measure restricted
to `A`. -/
@[expose] noncomputable def kahaneUpperDensitySet {d : ℕ}
    (K A : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  kahaneUpperDensity K (volume.restrict A)

/-- Unfolding equation for `kahaneUpperDensitySet`. -/
lemma kahaneUpperDensitySet_def {d : ℕ} (K A : Set (EuclideanSpace ℝ (Fin d))) :
    kahaneUpperDensitySet K A = kahaneUpperDensity K (volume.restrict A) :=
  rfl

/-- Classical Kahane counting upper density of a subset `S ⊆ ℝᵈ` with respect to counting measure
restricted to `S`. -/
@[expose] noncomputable def kahaneUpperDensityCount {d : ℕ}
    (K S : Set (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  kahaneUpperDensity K (Measure.count.restrict S)

/-- Unfolding equation for `kahaneUpperDensityCount`. -/
lemma kahaneUpperDensityCount_def {d : ℕ} (K S : Set (EuclideanSpace ℝ (Fin d))) :
    kahaneUpperDensityCount K S = kahaneUpperDensity K (Measure.count.restrict S) :=
  rfl

/-- Classical Kahane upper density is monotone in the measure `ν`. -/
theorem kahaneUpperDensity_mono {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d))} (h : ν₁ ≤ ν₂) :
    kahaneUpperDensity K ν₁ ≤ kahaneUpperDensity K ν₂ := by
  rw [kahaneUpperDensity_def, kahaneUpperDensity_def]
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
  gcongr

/-- Classical Kahane upper density of the zero measure vanishes. -/
@[simp, grind =]
theorem kahaneUpperDensity_zero {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    kahaneUpperDensity K 0 = 0 := by
  rw [kahaneUpperDensity_def]
  simp

/-- Classical Kahane upper density of a subset is monotone under set inclusion. -/
theorem kahaneUpperDensitySet_mono {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {A B : Set (EuclideanSpace ℝ (Fin d))} (h : A ⊆ B) :
    kahaneUpperDensitySet K A ≤ kahaneUpperDensitySet K B :=
  kahaneUpperDensity_mono K (Measure.restrict_mono h le_rfl)

/-- Classical Kahane counting upper density of a subset is monotone under set inclusion. -/
theorem kahaneUpperDensityCount_mono {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {S T : Set (EuclideanSpace ℝ (Fin d))} (h : S ⊆ T) :
    kahaneUpperDensityCount K S ≤ kahaneUpperDensityCount K T :=
  kahaneUpperDensity_mono K (Measure.restrict_mono h le_rfl)

/-- Classical Kahane upper density is translation-invariant under pushforward by a translation
`x ↦ a + x`. -/
theorem kahaneUpperDensity_map_add_left {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) :
    kahaneUpperDensity K (ν.map (a + ·)) = kahaneUpperDensity K ν := by
  rw [kahaneUpperDensity_def, kahaneUpperDensity_def]
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d) :=
    MeasurableEquiv.addLeft a
  have hsup : ∀ r : ℝ,
      (⨆ x : EuclideanSpace ℝ (Fin d), (ν.map (a + ·)) (x +ᵥ (r • K))) =
        ⨆ x : EuclideanSpace ℝ (Fin d), ν (x +ᵥ (r • K)) := by
    intro r
    have hpre : ∀ x : EuclideanSpace ℝ (Fin d),
        (fun y ↦ a + y) ⁻¹' (x +ᵥ (r • K)) = (x - a) +ᵥ (r • K) := by
      intro x
      ext y
      simp only [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
      have heq : -(x - a) + y = -x + (a + y) := by abel
      rw [heq]
    have hmap : ∀ x : EuclideanSpace ℝ (Fin d),
        (ν.map (a + ·)) (x +ᵥ (r • K)) = ν ((x - a) +ᵥ (r • K)) := by
      intro x
      change (ν.map e) (x +ᵥ (r • K)) = ν ((x - a) +ᵥ (r • K))
      rw [e.map_apply]
      exact congrArg ν (hpre x)
    simp_rw [hmap]
    exact (Equiv.subRight a).iSup_comp (g := fun x ↦ ν (x +ᵥ (r • K)))
  simp_rw [hsup]

end EuclideanDensity

section RealDensity

/-- One-dimensional Kahane counting upper density of a subset `S ⊆ ℝ`, defined as
$\limsup_{r \to \infty} \bigl(\sup_{x \in \mathbb{R}} \#(S \cap [x - r, x + r])\bigr) / (2r)$. -/
@[expose] noncomputable def kahaneUpperDensityReal (S : Set ℝ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    (⨆ x : ℝ, Measure.count (S ∩ Metric.closedBall x r)) / ENNReal.ofReal (2 * r)) atTop

/-- Unfolding equation for `kahaneUpperDensityReal`. -/
lemma kahaneUpperDensityReal_def (S : Set ℝ) :
    kahaneUpperDensityReal S =
      limsup (fun r : ℝ ↦
        (⨆ x : ℝ, Measure.count (S ∩ Metric.closedBall x r)) / ENNReal.ofReal (2 * r)) atTop :=
  rfl

/-- Identification of `{s ∈ S | |s - x| ≤ r}` with `S ∩ Metric.closedBall x r` on `ℝ`. -/
theorem setOf_abs_sub_le_eq_inter_closedBall (S : Set ℝ) (x r : ℝ) :
    {s ∈ S | |s - x| ≤ r} = S ∩ Metric.closedBall x r := by
  ext s
  simp [Metric.mem_closedBall, Real.dist_eq]

/-- Monotonicity of one-dimensional Kahane counting upper density on `ℝ`. -/
theorem kahaneUpperDensityReal_mono {S T : Set ℝ} (h : S ⊆ T) :
    kahaneUpperDensityReal S ≤ kahaneUpperDensityReal T := by
  rw [kahaneUpperDensityReal_def, kahaneUpperDensityReal_def]
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
  gcongr

/-- The empty subset of `ℝ` has zero one-dimensional Kahane counting upper density. -/
@[simp, grind =]
theorem kahaneUpperDensityReal_empty : kahaneUpperDensityReal ∅ = 0 := by
  rw [kahaneUpperDensityReal_def]
  simp

end RealDensity

section IntLatticeDensity

/-- Canonical additive lattice embedding of `ℤᵈ` (`Fin d → ℤ`) into `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def intLatticeEmb (d : ℕ) : (Fin d → ℤ) →+ EuclideanSpace ℝ (Fin d) where
  toFun z := WithLp.toLp 2 (fun i ↦ (z i : ℝ))
  map_zero' := by
    ext i
    simp
  map_add' x y := by
    ext i
    simp

/-- Unfolding equation for `intLatticeEmb`. -/
lemma intLatticeEmb_def (d : ℕ) (z : Fin d → ℤ) :
    intLatticeEmb d z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) :=
  rfl

/-- Coordinate evaluation of `intLatticeEmb`. -/
@[simp, grind =]
lemma intLatticeEmb_apply (d : ℕ) (z : Fin d → ℤ) (i : Fin d) :
    intLatticeEmb d z i = (z i : ℝ) :=
  rfl

/-- `intLatticeEmb d` is injective. -/
theorem intLatticeEmb_injective (d : ℕ) : Function.Injective (intLatticeEmb d) := by
  intro x y hxy
  funext i
  have hi : (x i : ℝ) = (y i : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hxy
  exact Int.cast_injective hi

/-- Translation equivariance of preimages under `intLatticeEmb`:
pulling back `intLatticeEmb d x +ᵥ s` equals translating `intLatticeEmb d ⁻¹' s` by `x`. -/
theorem preimage_intLatticeEmb_vadd (d : ℕ) (x : Fin d → ℤ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    intLatticeEmb d ⁻¹' (intLatticeEmb d x +ᵥ s) = x +ᵥ (intLatticeEmb d ⁻¹' s) := by
  ext y
  simp only [mem_preimage, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  have heq : -(intLatticeEmb d x) + intLatticeEmb d y = intLatticeEmb d (-x + y) := by
    rw [map_add, map_neg]
  rw [heq]

/-- Classical Kahane asymptotic uniform upper density of a measure `ν` on `ℤᵈ` with respect to a
base set `K ⊆ ℝᵈ`, pulled back along the canonical lattice embedding `intLatticeEmb d`. -/
@[expose] noncomputable def kahaneUpperDensityInt {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (Fin d → ℤ)) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    (⨆ x : Fin d → ℤ, ν (x +ᵥ (intLatticeEmb d ⁻¹' (r • K)))) /
      Measure.count (intLatticeEmb d ⁻¹' (r • K))) atTop

/-- Unfolding equation for `kahaneUpperDensityInt`. -/
lemma kahaneUpperDensityInt_def {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : Measure (Fin d → ℤ)) :
    kahaneUpperDensityInt K ν =
      limsup (fun r : ℝ ↦
        (⨆ x : Fin d → ℤ, ν (x +ᵥ (intLatticeEmb d ⁻¹' (r • K)))) /
          Measure.count (intLatticeEmb d ⁻¹' (r • K))) atTop :=
  rfl

/-- Classical Kahane upper density on `ℤᵈ` is monotone in the measure `ν`. -/
theorem kahaneUpperDensityInt_mono {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {ν₁ ν₂ : Measure (Fin d → ℤ)} (h : ν₁ ≤ ν₂) :
    kahaneUpperDensityInt K ν₁ ≤ kahaneUpperDensityInt K ν₂ := by
  rw [kahaneUpperDensityInt_def, kahaneUpperDensityInt_def]
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
  gcongr

/-- Classical Kahane upper density on `ℤᵈ` of the zero measure vanishes. -/
@[simp, grind =]
theorem kahaneUpperDensityInt_zero {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d))) :
    kahaneUpperDensityInt K 0 = 0 := by
  rw [kahaneUpperDensityInt_def]
  simp

end IntLatticeDensity

section IntOneDensity

/-- One-dimensional Kahane asymptotic uniform upper density of a subset `S ⊆ ℤ`, defined as
$\limsup_{r \to \infty} \bigl(\sup_{x \in \mathbb{Z}} \#(S \cap [x - \lfloor r \rfloor,
x + \lfloor r \rfloor])\bigr) / (2r)$. -/
@[expose] noncomputable def kahaneUpperDensityIntOne (S : Set ℤ) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦
    (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r)) atTop

/-- Unfolding equation for `kahaneUpperDensityIntOne`. -/
lemma kahaneUpperDensityIntOne_def (S : Set ℤ) :
    kahaneUpperDensityIntOne S =
      limsup (fun r : ℝ ↦
        (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) /
          ENNReal.ofReal (2 * r)) atTop :=
  rfl

/-- For any `r : ℝ`, the integers within Euclidean distance `r` of `x : ℤ` form the discrete closed
interval `Set.Icc (x - ⌊r⌋) (x + ⌊r⌋)`. -/
theorem setOf_abs_int_sub_le_eq_Icc (x : ℤ) (r : ℝ) :
    {z : ℤ | |(z : ℝ) - (x : ℝ)| ≤ r} = Icc (x - ⌊r⌋) (x + ⌊r⌋) := by
  ext z
  simp only [mem_ofPred_eq, mem_Icc, abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((x - z : ℤ) : ℝ) ≤ r := by push_cast; linarith
    have h2' : ((z - x : ℤ) : ℝ) ≤ r := by push_cast; linarith
    have hf1 : x - z ≤ ⌊r⌋ := Int.le_floor.mpr h1'
    have hf2 : z - x ≤ ⌊r⌋ := Int.le_floor.mpr h2'
    omega
  · rintro ⟨h1, h2⟩
    have hf : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
    have h1' : (x - ⌊r⌋ : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
    have h2' : (z : ℝ) ≤ (x + ⌊r⌋ : ℝ) := by exact_mod_cast h2
    constructor <;> linarith

/-- Monotonicity of one-dimensional Kahane upper density on `ℤ`. -/
theorem kahaneUpperDensityIntOne_mono {S T : Set ℤ} (h : S ⊆ T) :
    kahaneUpperDensityIntOne S ≤ kahaneUpperDensityIntOne T := by
  rw [kahaneUpperDensityIntOne_def, kahaneUpperDensityIntOne_def]
  refine limsup_le_limsup (Eventually.of_forall fun r ↦ ?_)
  gcongr

/-- The empty subset of `ℤ` has zero Kahane upper density. -/
@[simp, grind =]
theorem kahaneUpperDensityIntOne_empty : kahaneUpperDensityIntOne ∅ = 0 := by
  rw [kahaneUpperDensityIntOne_def]
  simp

/-- Every subset `S ⊆ ℤ` has one-dimensional Kahane upper density at most `1`. -/
theorem kahaneUpperDensityIntOne_le_one (S : Set ℤ) : kahaneUpperDensityIntOne S ≤ 1 := by
  rw [kahaneUpperDensityIntOne_def]
  have hev : ∀ᶠ r : ℝ in atTop,
      (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r) ≤
        ENNReal.ofReal ((2 * r + 1) / (2 * r)) := by
    refine (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_
    have hr0 : 0 < 2 * r := by linarith
    have hfl_nonneg : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by linarith)
    have hsup : (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) ≤
        ENNReal.ofReal (2 * r + 1) := by
      refine iSup_le fun x ↦ ?_
      have hcard : (S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard ≤
          (Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard :=
        Set.encard_le_encard inter_subset_right
      have hIcc : (Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard = ((2 * ⌊r⌋ + 1).toNat : ℕ∞) := by
        rw [← Finset.coe_Icc, Set.encard_coe_eq_coe_finsetCard, Int.card_Icc]
        congr 2
        omega
      calc ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)
          ≤ ((Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞) := ENat.toENNReal_mono hcard
        _ = ((2 * ⌊r⌋ + 1).toNat : ℝ≥0∞) := by rw [hIcc, ENat.toENNReal_coe]
        _ = ENNReal.ofReal ((2 * ⌊r⌋ + 1).toNat : ℝ) := by rw [ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (2 * r + 1) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (((2 * ⌊r⌋ + 1).toNat : ℤ) : ℝ) = (2 * ⌊r⌋ + 1 : ℤ) := by
            congr 1
            omega
          have h2 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
          push_cast at h1
          linarith
    rw [ENNReal.ofReal_div_of_pos hr0]
    exact ENNReal.div_le_div_right hsup _
  calc limsup (fun r : ℝ ↦
        (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r)) atTop
      ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal ((2 * r + 1) / (2 * r))) atTop :=
        limsup_le_limsup hev
    _ = 1 := by
      have hlim : Tendsto (fun r : ℝ ↦ (2 * r + 1) / (2 * r)) atTop (nhds 1) := by
        have h1 : Tendsto (fun r : ℝ ↦ 1 + 1 / (2 * r)) atTop (nhds (1 + 0)) := by
          refine tendsto_const_nhds.add ?_
          have h2 : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
            Tendsto.const_mul_atTop (by norm_num) tendsto_id
          exact tendsto_const_nhds.div_atTop h2
        rw [add_zero] at h1
        refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
        have hr2 : 2 * r ≠ 0 := by linarith
        field_simp [hr2]
      have hlim' : Tendsto (fun r : ℝ ↦ ENNReal.ofReal ((2 * r + 1) / (2 * r))) atTop (nhds 1) := by
        have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hlim
        simpa [Function.comp_def, ENNReal.ofReal_one] using hcomp
      exact hlim'.limsup_eq

end IntOneDensity


/-! ### 2. Abstract Packing Bound and Maximal Packing Construction -/


section PackingLemma

variable {G : Type*} [AddCommGroup G]

/-- A finite subset `B ⊆ G` is a packing relative to `A ⊆ G` if distinct elements of `B` have
disjoint translates `A + {b}`, equivalently `(B - B) ∩ (A - A) ⊆ {0}` (i.e., `b₁ - b₂ ∉ A - A` for
distinct `b₁, b₂ ∈ B`). If every such packing has cardinality at most `K`, then there exists a
finite set `B : Finset G` of size `≤ K` such that `(A - A) + (B : Set G) = Set.univ`. -/
private lemma exists_finset_sub_add_eq_univ_of_packing_bound {A : Set G} {K : ℕ}
    (hA : A.Nonempty)
    (hbound : ∀ B : Finset G, (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ A - A) → B.card ≤ K) :
    ∃ B : Finset G, (A - A) + (B : Set G) = Set.univ ∧ B.card ≤ K := by
  classical
  let P : Finset G → Prop := fun B ↦ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ A - A
  have hP_empty : P ∅ := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  have hcard_le : ∀ B : Finset G, P B → B.card ≤ K := hbound
  -- Choose a packing `B` of maximum cardinality among all packings (cardinality bounded by `K`).
  let S : Set ℕ := {n | ∃ B : Finset G, P B ∧ B.card = n}
  have hSne : S.Nonempty := ⟨0, ∅, hP_empty, Finset.card_empty⟩
  have hSbdd : BddAbove S := ⟨K, fun n ⟨B, hB, hcard⟩ ↦ hcard ▸ hcard_le B hB⟩
  have hmax_mem : sSup S ∈ S := Nat.sSup_mem hSne hSbdd
  obtain ⟨B, hPB, hBcard⟩ := hmax_mem
  refine ⟨B, ?_, hcard_le B hPB⟩
  refine eq_univ_of_forall fun y ↦ ?_
  by_contra hy
  have hy_not_mem : y ∉ B := by
    intro hyB
    apply hy
    obtain ⟨a₀, ha₀⟩ := hA
    refine ⟨0, ⟨a₀, ha₀, a₀, ha₀, sub_self a₀⟩, y, hyB, zero_add y⟩
  have hPB' : P (insert y B) := by
    intro b₁ hb₁ b₂ hb₂ hne hdiff
    rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B <;>
    rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
    · exact hne rfl
    · apply hy
      exact ⟨b₁ - b₂, hdiff, b₂, hb₂B, sub_add_cancel b₁ b₂⟩
    · apply hy
      obtain ⟨a₁, ha₁, a₂, ha₂, hsub⟩ := hdiff
      dsimp only at hsub
      refine ⟨b₂ - b₁, ⟨a₂, ha₂, a₁, ha₁, ?_⟩, b₁, hb₁B, sub_add_cancel b₂ b₁⟩
      change a₂ - a₁ = b₂ - b₁
      rw [← neg_sub a₁ a₂, hsub, neg_sub]
    · exact hPB b₁ hb₁B b₂ hb₂B hne hdiff
  have hcard_ins : (insert y B).card = B.card + 1 := Finset.card_insert_of_notMem hy_not_mem
  have hle_max : (insert y B).card ≤ sSup S := le_csSup hSbdd ⟨insert y B, hPB', rfl⟩
  omega

end PackingLemma


/-! ### 3. Erdős–Sárközy Proposition on `ℕ` -/


/-- The set of positive differences of a subset `A ⊆ ℕ`:
`d ∈ posDiffSet A` iff `0 < d` and there exist `a, b ∈ A` with `b + d = a`. -/
@[expose] def posDiffSet (A : Set ℕ) : Set ℕ :=
  {d : ℕ | 0 < d ∧ ∃ a ∈ A, ∃ b ∈ A, b + d = a}

/-- Unfolding equation for `posDiffSet`. -/
lemma posDiffSet_def (A : Set ℕ) :
    posDiffSet A = {d : ℕ | 0 < d ∧ ∃ a ∈ A, ∃ b ∈ A, b + d = a} :=
  rfl

/-- Membership characterization for `posDiffSet`. -/
@[simp, grind =]
lemma mem_posDiffSet_iff {A : Set ℕ} {d : ℕ} :
    d ∈ posDiffSet A ↔ 0 < d ∧ ∃ a ∈ A, ∃ b ∈ A, b + d = a :=
  Iff.rfl

private lemma erdos_sarkozy_packing_bound {A : Set ℕ} (hA : 0 < Dynamics.upperNaturalDensity A) :
    ∃ K : ℕ, 0 < K ∧
      ∀ B : Finset ℕ, (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → b₂ - b₁ ∉ posDiffSet A) → B.card ≤ K := by
  classical
  let d : ℝ := Dynamics.upperNaturalDensity A
  have hd : 0 < d := hA
  refine ⟨Nat.floor (1 / d), ?_, fun B hB ↦ ?_⟩
  · have hd1 : d ≤ 1 := Dynamics.upperNaturalDensity_le_one A
    have h1 : (1 : ℝ) ≤ 1 / d := (one_le_div hd).mpr hd1
    exact Nat.floor_pos.mpr h1
  · by_cases hBempty : B = ∅
    · simp [hBempty]
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBempty
    let M : ℕ := B.max' hBne
    -- The shifted sets `(A ∩ [1, N]) + b` for `b ∈ B` are pairwise disjoint inside `[1, N + M]`.
    have hcard_bound : ∀ N : ℕ, B.card * Dynamics.prefixCardIcc A N ≤ N + M := by
      intro N
      let S : Finset ℕ := (Finset.Icc 1 N).filter (· ∈ A)
      have hScard : S.card = Dynamics.prefixCardIcc A N :=
        (Dynamics.prefixCardIcc_eq_card_filter A N).symm
      rw [← hScard]
      have hdisj : Set.PairwiseDisjoint (B : Set ℕ) (fun b ↦ S.image (· + b)) := by
        intro b₁ hb₁ b₂ hb₂ hne
        change Disjoint (S.image (· + b₁)) (S.image (· + b₂))
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, hEq⟩
        have ha₁A : a₁ ∈ A := (Finset.mem_filter.mp ha₁).2
        have ha₂A : a₂ ∈ A := (Finset.mem_filter.mp ha₂).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · apply hB b₁ hb₁ b₂ hb₂ hlt
          exact ⟨by omega, a₁, ha₁A, a₂, ha₂A, by omega⟩
        · apply hB b₂ hb₂ b₁ hb₁ hgt
          exact ⟨by omega, a₂, ha₂A, a₁, ha₁A, by omega⟩
      have hsub : B.biUnion (fun b ↦ S.image (· + b)) ⊆ Finset.Icc 1 (N + M) := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hx'⟩
        rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
        have haIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
        have hbM : b ≤ M := Finset.le_max' B b hb
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hbi : (B.biUnion (fun b ↦ S.image (· + b))).card = B.card * S.card := by
        rw [Finset.card_biUnion hdisj]
        calc ∑ b ∈ B, (S.image (· + b)).card
            = ∑ _b ∈ B, S.card := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              exact Finset.card_image_of_injective S (fun _ _ h ↦ by omega)
          _ = B.card * S.card := by rw [Finset.sum_const, smul_eq_mul]
      calc B.card * S.card
          = (B.biUnion (fun b ↦ S.image (· + b))).card := hbi.symm
        _ ≤ (Finset.Icc 1 (N + M)).card := Finset.card_le_card hsub
        _ = N + M := by simp
    -- Pass to the limit along a sequence achieving `upperNaturalDensity A`.
    obtain ⟨seq, hmono, hpos, hlim⟩ :=
      Dynamics.exists_strictMono_pos_tendsto_upperNaturalDensity_Icc A
    have hmul : Tendsto (fun k ↦ (B.card : ℝ) *
        ((Dynamics.prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))) atTop (nhds ((B.card : ℝ) * d)) :=
      hlim.const_mul (B.card : ℝ)
    have hrhs : Tendsto (fun k ↦ 1 + (M : ℝ) / (seq k : ℝ)) atTop (nhds 1) := by
      have h0 : Tendsto (fun k ↦ (M : ℝ) / (seq k : ℝ)) atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).comp hmono.tendsto_atTop
      simpa using tendsto_const_nhds.add h0
    have hle_seq : ∀ k : ℕ,
        (B.card : ℝ) * ((Dynamics.prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ)) ≤
          1 + (M : ℝ) / (seq k : ℝ) := by
      intro k
      have hkpos : (0 : ℝ) < seq k := Nat.cast_pos.mpr (hpos k)
      have h1 : (B.card : ℝ) * (Dynamics.prefixCardIcc A (seq k) : ℝ) ≤ (seq k : ℝ) + M := by
        exact_mod_cast hcard_bound (seq k)
      calc (B.card : ℝ) * ((Dynamics.prefixCardIcc A (seq k) : ℝ) / (seq k : ℝ))
          = ((B.card : ℝ) * (Dynamics.prefixCardIcc A (seq k) : ℝ)) / (seq k : ℝ) := by ring
        _ ≤ ((seq k : ℝ) + M) / (seq k : ℝ) :=
            div_le_div_of_nonneg_right h1 hkpos.le
        _ = 1 + (M : ℝ) / (seq k : ℝ) := by
            rw [add_div, div_self hkpos.ne']
    have hBd_le : (B.card : ℝ) * d ≤ 1 :=
      le_of_tendsto_of_tendsto hmul hrhs (Eventually.of_forall hle_seq)
    have hB_le_div : (B.card : ℝ) ≤ 1 / d := (le_div_iff₀ hd).mpr hBd_le
    exact Nat.le_floor hB_le_div

/-- **Erdős–Sárközy Proposition** (syndeticity form): if a subset `A ⊆ ℕ` has positive upper natural
density, then its positive difference set `posDiffSet A` is syndetic in `ℕ`. -/
theorem erdos_sarkozy_isSyndetic {A : Set ℕ} (hA : 0 < Dynamics.upperNaturalDensity A) :
    (posDiffSet A).IsSyndetic := by
  classical
  obtain ⟨K, _, hbound⟩ := erdos_sarkozy_packing_bound hA
  let P : Finset ℕ → Prop := fun B ↦ ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ < b₂ → b₂ - b₁ ∉ posDiffSet A
  let S : Set ℕ := {n | ∃ B : Finset ℕ, P B ∧ B.card = n}
  have hSne : S.Nonempty :=
    ⟨0, ∅, fun _ h ↦ False.elim (Finset.notMem_empty _ h), Finset.card_empty⟩
  have hSbdd : BddAbove S := ⟨K, fun n ⟨B, hB, hn⟩ ↦ hn ▸ hbound B hB⟩
  obtain ⟨B, hPB, hBcard⟩ := Nat.sSup_mem hSne hSbdd
  have hBne : B.Nonempty := by
    by_contra hBe
    rw [Finset.not_nonempty_iff_eq_empty] at hBe
    have hP0 : P {0} := fun b₁ h₁ b₂ h₂ hlt ↦ by
      simp only [Finset.mem_singleton] at h₁ h₂; omega
    have hle1 : 1 ≤ sSup S := le_csSup hSbdd ⟨{0}, hP0, Finset.card_singleton 0⟩
    rw [hBe, Finset.card_empty] at hBcard
    omega
  let M : ℕ := B.max' hBne
  rw [Set.isSyndetic_iff_exists_forall_mem_Ico]
  refine ⟨M + 2, by omega, fun a ↦ ?_⟩
  -- For any `a : ℕ`, `y := a + M + 1` is strictly above `B`, so `insert y B` is not a packing.
  let y : ℕ := a + M + 1
  have hy_gt : ∀ b ∈ B, b < y := fun b hb ↦ by
    have hleM : b ≤ M := Finset.le_max' B b hb
    dsimp only [y]
    omega
  have hy_not_mem : y ∉ B := fun hyB ↦ lt_irrefl y (hy_gt y hyB)
  have hnotP : ¬ P (insert y B) := by
    intro hP'
    have hle := le_csSup hSbdd ⟨insert y B, hP', rfl⟩
    rw [Finset.card_insert_of_notMem hy_not_mem] at hle
    omega
  dsimp only [P] at hnotP
  push Not at hnotP
  obtain ⟨b₁, hb₁, b₂, hb₂, hlt, hmem⟩ := hnotP
  rcases Finset.mem_insert.mp hb₁ with rfl | hb₁B <;>
  rcases Finset.mem_insert.mp hb₂ with rfl | hb₂B
  · omega
  · exfalso; have := hy_gt b₂ hb₂B; omega
  · have hb₁M : b₁ ≤ M := Finset.le_max' B b₁ hb₁B
    dsimp only [y] at hmem ⊢
    refine ⟨a + M + 1 - b₁, hmem, ?_, ?_⟩ <;> omega
  · exact False.elim (hPB b₁ hb₁B b₂ hb₂B hlt hmem)

/-- If a subset `A ⊆ ℕ` has positive upper natural density, then its positive difference set
`posDiffSet A` is infinite. -/
theorem erdos_sarkozy_infinite {A : Set ℕ} (hA : 0 < Dynamics.upperNaturalDensity A) :
    (posDiffSet A).Infinite :=
  let ⟨_, hd⟩ := erdos_sarkozy_isSyndetic hA
  hd.1

/-- **Erdős–Sárközy Proposition** (bounded consecutive gaps): if a subset `A ⊆ ℕ` has positive
upper natural density, then writing the positive elements of `A - A` in strictly increasing order
as `d_n = Nat.nth (· ∈ posDiffSet A) n`, the consecutive gaps `d_{n+1} - d_n` are uniformly
bounded. -/
theorem erdos_sarkozy_bounded_gaps {A : Set ℕ} (hA : 0 < Dynamics.upperNaturalDensity A) :
    ∃ M : ℕ, ∀ n : ℕ,
      Nat.nth (· ∈ posDiffSet A) (n + 1) - Nat.nth (· ∈ posDiffSet A) n ≤ M := by
  obtain ⟨d, hsyn⟩ := erdos_sarkozy_isSyndetic hA
  have hinf : (Set.ofPred (· ∈ posDiffSet A)).Infinite := hsyn.1
  refine ⟨d, fun n ↦ ?_⟩
  have hn_mem : Nat.nth (· ∈ posDiffSet A) n ∈ posDiffSet A :=
    Nat.nth_mem_of_infinite hinf n
  obtain ⟨y, hy_mem, hlt, hle⟩ := hsyn.2 (Nat.nth (· ∈ posDiffSet A) n) hn_mem
  have hnext_le : Nat.nth (· ∈ posDiffSet A) (n + 1) ≤ y := by
    by_contra hgt
    push Not at hgt
    have hy_le : y ≤ Nat.nth (· ∈ posDiffSet A) n :=
      Nat.le_nth_of_lt_nth_succ hgt hy_mem
    omega
  omega


/-! ### 4. σ-Finite Abelian Groups and Hegyvári's Proposition -/


section Hegyvari

/-- An exhaustion of an Abelian group `G` by an increasing sequence of finite subgroups `H : ℕ →
AddSubgroup G` whose union is `Set.univ`, making `G` a $\sigma$-finite Abelian group with respect
to `H`. -/
@[expose] def IsSigmaFiniteExhaustion {G : Type*} [AddCommGroup G] (H : ℕ → AddSubgroup G) : Prop :=
  Monotone H ∧ (∀ n : ℕ, Finite (H n)) ∧ (⋃ n : ℕ, (H n : Set G)) = Set.univ

/-- Unfolding equation for `IsSigmaFiniteExhaustion`. -/
lemma isSigmaFiniteExhaustion_def {G : Type*} [AddCommGroup G] (H : ℕ → AddSubgroup G) :
    IsSigmaFiniteExhaustion H =
      (Monotone H ∧ (∀ n : ℕ, Finite (H n)) ∧ (⋃ n : ℕ, (H n : Set G)) = Set.univ) :=
  rfl

/-- Characterization of `IsSigmaFiniteExhaustion`. -/
@[simp, grind =]
lemma isSigmaFiniteExhaustion_iff {G : Type*} [AddCommGroup G] {H : ℕ → AddSubgroup G} :
    IsSigmaFiniteExhaustion H ↔
      Monotone H ∧ (∀ n : ℕ, Finite (H n)) ∧ (⋃ n : ℕ, (H n : Set G)) = Set.univ :=
  Iff.rfl

/-- Asymptotic upper density of a subset `A ⊆ G` relative to a sequence of subgroups `H : ℕ →
AddSubgroup G`, defined as $\limsup_{n \to \infty} \#(A \cap H_n) / \# H_n$ in `ℝ≥0∞`. -/
@[expose] noncomputable def subgroupUpperDensity {G : Type*} [AddCommGroup G]
    (H : ℕ → AddSubgroup G) (A : Set G) : ℝ≥0∞ :=
  limsup (fun n : ℕ ↦ ((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞)) atTop

/-- Unfolding equation for `subgroupUpperDensity`. -/
lemma subgroupUpperDensity_def {G : Type*} [AddCommGroup G]
    (H : ℕ → AddSubgroup G) (A : Set G) :
    subgroupUpperDensity H A =
      limsup (fun n : ℕ ↦
        ((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞)) atTop :=
  rfl

/-- Monotonicity of `subgroupUpperDensity` in the subset `A`. -/
theorem subgroupUpperDensity_mono {G : Type*} [AddCommGroup G]
    (H : ℕ → AddSubgroup G) {A B : Set G} (h : A ⊆ B) :
    subgroupUpperDensity H A ≤ subgroupUpperDensity H B := by
  rw [subgroupUpperDensity_def, subgroupUpperDensity_def]
  refine limsup_le_limsup (Eventually.of_forall fun n ↦ ?_)
  gcongr

/-- The empty set has zero subgroup upper density. -/
@[simp, grind =]
theorem subgroupUpperDensity_empty {G : Type*} [AddCommGroup G] (H : ℕ → AddSubgroup G) :
    subgroupUpperDensity H ∅ = 0 := by
  rw [subgroupUpperDensity_def]
  simp

/-- For any exhaustion by finite subgroups, `subgroupUpperDensity H A ≤ 1`. -/
theorem subgroupUpperDensity_le_one {G : Type*} [AddCommGroup G]
    {H : ℕ → AddSubgroup G} (hH : IsSigmaFiniteExhaustion H) (A : Set G) :
    subgroupUpperDensity H A ≤ 1 := by
  rw [subgroupUpperDensity_def]
  refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun n ↦ ?_)
  have hHn_inst : Finite (H n) := hH.2.1 n
  have hfin : (H n : Set G).Finite := Set.toFinite (H n : Set G)
  have hne_top : ((H n : Set G).encard : ℝ≥0∞) ≠ ⊤ := by
    rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
    exact ENNReal.natCast_ne_top _
  have hne_zero : ((H n : Set G).encard : ℝ≥0∞) ≠ 0 := by
    have h0 : (0 : G) ∈ (H n : Set G) := (H n).zero_mem
    have hpos : (0 : ℕ∞) < (H n : Set G).encard := Set.encard_pos.mpr ⟨0, h0⟩
    have hpos' : (0 : ℝ≥0∞) < ((H n : Set G).encard : ℝ≥0∞) := by
      simpa [ENat.toENNReal_zero] using ENat.toENNReal_strictMono hpos
    exact hpos'.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hne_zero) (Or.inl hne_top), one_mul]
  exact ENat.toENNReal_mono (Set.encard_le_encard inter_subset_right)

/-- For the constant subgroup sequence `H n = ⊤`, `subgroupUpperDensity H A` equals
`#(A) / #(G)`. -/
theorem subgroupUpperDensity_of_finite {G : Type*} [AddCommGroup G] (A : Set G) :
    subgroupUpperDensity (Function.const ℕ (⊤ : AddSubgroup G)) A =
      (A.encard : ℝ≥0∞) / ((Set.univ : Set G).encard : ℝ≥0∞) := by
  rw [subgroupUpperDensity_def]
  simp [Function.const_apply, AddSubgroup.coe_top, limsup_const]

/-- **Hegyvári's Proposition** (Section 6): if `G` is a $\sigma$-finite
Abelian group with respect to an exhaustion `H` by finite subgroups and `A ⊆ G` has positive upper
density with respect to `H`, then there exists a finite subset `B ⊆ G` such that
`(A - A) + B = G` and `# B ≤ (subgroupUpperDensity H A)⁻¹`. -/
theorem hegyvari_sigmaFinite {G : Type*} [AddCommGroup G] {H : ℕ → AddSubgroup G}
    (hH : IsSigmaFiniteExhaustion H) {A : Set G} (hA : 0 < subgroupUpperDensity H A) :
    ∃ B : Finset G, (A - A) + (B : Set G) = Set.univ ∧
      (B.card : ℝ≥0∞) ≤ (subgroupUpperDensity H A)⁻¹ := by
  classical
  have hA_ne : A.Nonempty := by
    by_contra hAe
    rw [Set.not_nonempty_iff_eq_empty] at hAe
    subst hAe
    simp [subgroupUpperDensity_empty] at hA
  let ρ : ℝ≥0∞ := subgroupUpperDensity H A
  have hρ_pos : 0 < ρ := hA
  have hρ_le : ρ ≤ 1 := subgroupUpperDensity_le_one hH A
  have hρ_ne_top : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hρ_le
  have hρ_toReal_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ_pos.ne' hρ_ne_top
  -- First prove the packing cardinality bound: any packing `B` has `B.card * ρ ≤ 1`.
  have hpack_bound : ∀ B : Finset G,
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ A - A) → (B.card : ℝ≥0∞) ≤ ρ⁻¹ := by
    intro B hB
    -- Since `⋃ n, H n = univ` and `H` is monotone, there exists `N` with `B ⊆ H N`.
    have hexN : ∀ F : Finset G, ∃ N : ℕ, ∀ b ∈ F, b ∈ H N := by
      intro F
      induction F using Finset.induction_on with
      | empty => exact ⟨0, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
      | insert b s _ ih =>
        obtain ⟨N₁, hN₁⟩ := ih
        have hbU : b ∈ ⋃ n : ℕ, (H n : Set G) := hH.2.2.symm ▸ Set.mem_univ b
        obtain ⟨N₂, hN₂⟩ := Set.mem_iUnion.mp hbU
        refine ⟨max N₁ N₂, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxs
        · exact hH.1 (le_max_right N₁ N₂) hN₂
        · exact hH.1 (le_max_left N₁ N₂) (hN₁ x hxs)
    obtain ⟨N, hBN⟩ := hexN B
    -- For every `n ≥ N`, the translates `(A ∩ H n) + b` (`b ∈ B`) are disjoint inside `H n`.
    have hmul_le : ∀ n ≥ N,
        (B.card : ℝ≥0∞) * (((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞)) ≤
          1 := by
      intro n hn
      have hHn_inst : Finite (H n) := hH.2.1 n
      have hHn_fin : (H n : Set G).Finite := Set.toFinite (H n : Set G)
      have hAHn_fin : (A ∩ (H n : Set G)).Finite := hHn_fin.subset Set.inter_subset_right
      let Hfin : Finset G := hHn_fin.toFinset
      let Afin : Finset G := hAHn_fin.toFinset
      have hdisj : Set.PairwiseDisjoint (B : Set G) (fun b ↦ Afin.image (· + b)) := by
        intro b₁ hb₁ b₂ hb₂ hne
        change Disjoint (Afin.image (· + b₁)) (Afin.image (· + b₂))
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.mp hx₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_image.mp hx₂ with ⟨a₂, ha₂, hEq⟩
        have ha₁A : a₁ ∈ A := (hAHn_fin.mem_toFinset.mp ha₁).1
        have ha₂A : a₂ ∈ A := (hAHn_fin.mem_toFinset.mp ha₂).1
        apply hB b₁ hb₁ b₂ hb₂ hne
        refine ⟨a₂, ha₂A, a₁, ha₁A, ?_⟩
        change a₂ - a₁ = b₁ - b₂
        have hadd : a₁ + b₁ = a₂ + b₂ := hEq.symm
        exact sub_eq_of_eq_add (by rw [← sub_eq_iff_eq_add.mpr hadd.symm]; abel)
      have hsub : B.biUnion (fun b ↦ Afin.image (· + b)) ⊆ Hfin := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨b, hb, hx'⟩
        rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
        have haH : a ∈ H n := (hAHn_fin.mem_toFinset.mp ha).2
        have hbH : b ∈ H n := hH.1 hn (hBN b hb)
        exact hHn_fin.mem_toFinset.mpr ((H n).add_mem haH hbH)
      have hbi : (B.biUnion (fun b ↦ Afin.image (· + b))).card = B.card * Afin.card := by
        rw [Finset.card_biUnion hdisj]
        calc ∑ b ∈ B, (Afin.image (· + b)).card
            = ∑ _b ∈ B, Afin.card :=
              Finset.sum_congr rfl fun b _ ↦
                Finset.card_image_of_injective Afin (add_left_injective b)
          _ = B.card * Afin.card := by rw [Finset.sum_const, smul_eq_mul]
      have hcard_nat : B.card * Afin.card ≤ Hfin.card := by
        rw [← hbi]
        exact Finset.card_le_card hsub
      have hHcard_pos : 0 < Hfin.card := Finset.card_pos.mpr
        ⟨0, hHn_fin.mem_toFinset.mpr (H n).zero_mem⟩
      have hAeq : ((A ∩ (H n : Set G)).encard : ℝ≥0∞) = (Afin.card : ℝ≥0∞) := by
        rw [hAHn_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      have hHeq : ((H n : Set G).encard : ℝ≥0∞) = (Hfin.card : ℝ≥0∞) := by
        rw [hHn_fin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      rw [hAeq, hHeq, ← mul_div_assoc]
      have hHne0 : (Hfin.card : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hHcard_pos.ne'
      have hHnetop : (Hfin.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [ENNReal.div_le_iff_le_mul (Or.inl hHne0) (Or.inl hHnetop), one_mul]
      exact_mod_cast hcard_nat
    -- Take `limsup` to conclude `B.card * ρ ≤ 1`, hence `B.card ≤ ρ⁻¹`.
    have hB_mul_le : (B.card : ℝ≥0∞) * ρ ≤ 1 := by
      have hBtop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [show ρ = limsup (fun n : ℕ ↦
        ((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞)) atTop from rfl]
      rw [← ENNReal.limsup_const_mul_of_ne_top hBtop]
      exact limsup_le_of_le (by isBoundedDefault) ((eventually_ge_atTop N).mono hmul_le)
    exact ENNReal.le_inv_iff_mul_le.mpr hB_mul_le
  -- Convert the `ℝ≥0∞` bound to a finite `ℕ` bound `K = ⌊1 / ρ.toReal⌋₊`.
  let K : ℕ := Nat.floor (1 / ρ.toReal)
  have hK_bound : ∀ B : Finset G,
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ A - A) → B.card ≤ K := by
    intro B hB
    have h1 : (B.card : ℝ≥0∞) ≤ ρ⁻¹ := hpack_bound B hB
    have hinv_ne_top : ρ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hρ_pos.ne'
    have h2 : (B.card : ℝ) ≤ (ρ⁻¹).toReal := by
      simpa using ENNReal.toReal_mono hinv_ne_top h1
    rw [ENNReal.toReal_inv, ← one_div] at h2
    exact Nat.le_floor h2
  obtain ⟨B, hcov, hBcard⟩ := exists_finset_sub_add_eq_univ_of_packing_bound hA_ne hK_bound
  refine ⟨B, hcov, ?_⟩
  have hB_real : (B.card : ℝ) ≤ 1 / ρ.toReal :=
    (Nat.cast_le.mpr hBcard).trans (Nat.floor_le (by positivity))
  have hB_enn : (B.card : ℝ≥0∞) ≤ ENNReal.ofReal (1 / ρ.toReal) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hB_real
  have hinv_eq : ENNReal.ofReal (1 / ρ.toReal) = ρ⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hρ_toReal_pos, ENNReal.ofReal_toReal hρ_ne_top]
  exact hinv_eq ▸ hB_enn

/-- Floor-cardinality corollary of Hegyvári's proposition:
`# B ≤ ⌊1 / (subgroupUpperDensity H A).toReal⌋₊`. -/
theorem hegyvari_sigmaFinite_natFloor {G : Type*} [AddCommGroup G] {H : ℕ → AddSubgroup G}
    (hH : IsSigmaFiniteExhaustion H) {A : Set G} (hA : 0 < subgroupUpperDensity H A) :
    ∃ B : Finset G, (A - A) + (B : Set G) = Set.univ ∧
      B.card ≤ Nat.floor (1 / (subgroupUpperDensity H A).toReal) := by
  obtain ⟨B, hcov, hcard⟩ := hegyvari_sigmaFinite hH hA
  have hρ_le : subgroupUpperDensity H A ≤ 1 := subgroupUpperDensity_le_one hH A
  have hρ_ne_top : subgroupUpperDensity H A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hρ_le
  have hinv_ne_top : (subgroupUpperDensity H A)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hA.ne'
  have hle_real : (B.card : ℝ) ≤ 1 / (subgroupUpperDensity H A).toReal := by
    have h1 := ENNReal.toReal_mono hinv_ne_top hcard
    simpa [ENNReal.toReal_inv, one_div] using h1
  exact ⟨B, hcov, Nat.le_floor hle_real⟩

end Hegyvari

/-! ### 5. Fürstenberg's Proposition on `ℤ` -/

section Furstenberg

/-- **Fürstenberg's Proposition** (with explicit cardinality bound): if
`S ⊆ ℤ` has positive one-dimensional Kahane upper density, then there exists a finite set
`B : Finset ℤ` such that `(S - S) + B = ℤ` and `# B ≤ (kahaneUpperDensityIntOne S)⁻¹`. -/
theorem furstenberg_int_finset {S : Set ℤ} (hS : 0 < kahaneUpperDensityIntOne S) :
    ∃ B : Finset ℤ, (S - S) + (B : Set ℤ) = Set.univ ∧
      (B.card : ℝ≥0∞) ≤ (kahaneUpperDensityIntOne S)⁻¹ := by
  classical
  have hS_ne : S.Nonempty := by
    by_contra hSe
    rw [Set.not_nonempty_iff_eq_empty] at hSe
    subst hSe
    simp [kahaneUpperDensityIntOne_empty] at hS
  let ρ : ℝ≥0∞ := kahaneUpperDensityIntOne S
  have hρ_pos : 0 < ρ := hS
  have hρ_le : ρ ≤ 1 := kahaneUpperDensityIntOne_le_one S
  have hρ_ne_top : ρ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hρ_le
  have hρ_toReal_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ_pos.ne' hρ_ne_top
  -- Any packing `B : Finset ℤ` relative to `S` satisfies `B.card ≤ ρ⁻¹`.
  have hpack_bound : ∀ B : Finset ℤ,
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ S - S) → (B.card : ℝ≥0∞) ≤ ρ⁻¹ := by
    intro B hB
    by_cases hBe : B = ∅
    · simp [hBe]
    have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
    let M : ℕ := B.sup (fun b ↦ b.natAbs)
    have hb_abs : ∀ b ∈ B, |b| ≤ (M : ℤ) := fun b hb ↦ by
      have h1 : b.natAbs ≤ M := Finset.le_sup (f := fun z : ℤ ↦ z.natAbs) hb
      have h2 : ((b.natAbs : ℤ)) ≤ (M : ℤ) := Int.ofNat_le.mpr h1
      rw [abs_le]
      omega
    -- For every `r ≥ 1` and `x : ℤ`, translates `(S ∩ [x - ⌊r⌋, x + ⌊r⌋]) + b` are disjoint
    -- inside `[x - ⌊r⌋ - M, x + ⌊r⌋ + M]`.
    have hpoint : ∀ r : ℝ, 1 ≤ r → ∀ x : ℤ,
        (B.card : ℝ≥0∞) * (((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) ≤
          ENNReal.ofReal (2 * r + 2 * (M : ℝ) + 1) := by
      intro r hr x
      have hfl_nonneg : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by linarith)
      let I : Finset ℤ := Finset.Icc (x - ⌊r⌋) (x + ⌊r⌋)
      let Sfin : Finset ℤ := I.filter (· ∈ S)
      have hSeq : S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋) = (Sfin : Set ℤ) := by
        ext z
        simp [Sfin, I, and_comm]
      have hdisj : Set.PairwiseDisjoint (B : Set ℤ) (fun b ↦ Sfin.image (· + b)) := by
        intro b₁ hb₁ b₂ hb₂ hne
        change Disjoint (Sfin.image (· + b₁)) (Sfin.image (· + b₂))
        rw [Finset.disjoint_left]
        intro z hz₁ hz₂
        rcases Finset.mem_image.mp hz₁ with ⟨s₁, hs₁, rfl⟩
        rcases Finset.mem_image.mp hz₂ with ⟨s₂, hs₂, hEq⟩
        have hs₁S : s₁ ∈ S := (Finset.mem_filter.mp hs₁).2
        have hs₂S : s₂ ∈ S := (Finset.mem_filter.mp hs₂).2
        apply hB b₁ hb₁ b₂ hb₂ hne
        refine ⟨s₂, hs₂S, s₁, hs₁S, ?_⟩
        change s₂ - s₁ = b₁ - b₂
        omega
      have hsub : B.biUnion (fun b ↦ Sfin.image (· + b)) ⊆
          Finset.Icc (x - ⌊r⌋ - (M : ℤ)) (x + ⌊r⌋ + (M : ℤ)) := by
        intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨b, hb, hz'⟩
        rcases Finset.mem_image.mp hz' with ⟨s, hs, rfl⟩
        have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
        have hbM : -(M : ℤ) ≤ b ∧ b ≤ (M : ℤ) := abs_le.mp (hb_abs b hb)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hbi : (B.biUnion (fun b ↦ Sfin.image (· + b))).card = B.card * Sfin.card := by
        rw [Finset.card_biUnion hdisj]
        calc ∑ b ∈ B, (Sfin.image (· + b)).card
            = ∑ _b ∈ B, Sfin.card :=
              Finset.sum_congr rfl fun b _ ↦
                Finset.card_image_of_injective Sfin (add_left_injective b)
          _ = B.card * Sfin.card := by rw [Finset.sum_const, smul_eq_mul]
      have hcard_le : B.card * Sfin.card ≤ (2 * ⌊r⌋ + 2 * (M : ℤ) + 1).toNat := by
        calc B.card * Sfin.card
            = (B.biUnion (fun b ↦ Sfin.image (· + b))).card := hbi.symm
          _ ≤ (Finset.Icc (x - ⌊r⌋ - (M : ℤ)) (x + ⌊r⌋ + (M : ℤ))).card := Finset.card_le_card hsub
          _ = (2 * ⌊r⌋ + 2 * (M : ℤ) + 1).toNat := by
              rw [Int.card_Icc]
              congr 1
              omega
      rw [hSeq, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ← Nat.cast_mul,
        ← ENNReal.ofReal_natCast]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((B.card * Sfin.card : ℕ) : ℝ) ≤ ((2 * ⌊r⌋ + 2 * (M : ℤ) + 1).toNat : ℝ) :=
        Nat.cast_le.mpr hcard_le
      have h2 : (((2 * ⌊r⌋ + 2 * (M : ℤ) + 1).toNat : ℤ) : ℝ) =
          (2 * ⌊r⌋ + 2 * (M : ℤ) + 1 : ℤ) := by
        congr 1
        omega
      have h3 : (⌊r⌋ : ℝ) ≤ r := Int.floor_le r
      push_cast at h2
      linarith
    have hev : ∀ᶠ r : ℝ in atTop,
        (B.card : ℝ≥0∞) *
          ((⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r)) ≤
          ENNReal.ofReal ((2 * r + 2 * (M : ℝ) + 1) / (2 * r)) := by
      refine (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ ?_
      have hr2 : 0 < 2 * r := by linarith
      rw [← mul_div_assoc, ENNReal.mul_iSup, ENNReal.ofReal_div_of_pos hr2]
      exact ENNReal.div_le_div_right (iSup_le (hpoint r hr)) _
    have hB_mul_le : (B.card : ℝ≥0∞) * ρ ≤ 1 := by
      have hBtop : (B.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      rw [show ρ = limsup (fun r : ℝ ↦
        (⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r))
        atTop from rfl]
      rw [← ENNReal.limsup_const_mul_of_ne_top hBtop]
      calc limsup (fun r : ℝ ↦ (B.card : ℝ≥0∞) *
              ((⨆ x : ℤ, ((S ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) / ENNReal.ofReal (2 * r)))
              atTop
          ≤ limsup (fun r : ℝ ↦ ENNReal.ofReal ((2 * r + 2 * (M : ℝ) + 1) / (2 * r))) atTop :=
            limsup_le_limsup hev
        _ = 1 := by
          have hlim :
              Tendsto (fun r : ℝ ↦ (2 * r + 2 * (M : ℝ) + 1) / (2 * r)) atTop (nhds 1) := by
            have h1 :
                Tendsto (fun r : ℝ ↦ 1 + (2 * (M : ℝ) + 1) / (2 * r)) atTop (nhds (1 + 0)) := by
              refine tendsto_const_nhds.add ?_
              have h2 : Tendsto (fun r : ℝ ↦ 2 * r) atTop atTop :=
                Tendsto.const_mul_atTop (by norm_num) tendsto_id
              exact tendsto_const_nhds.div_atTop h2
            rw [add_zero] at h1
            refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
            have hr2 : 2 * r ≠ 0 := by linarith
            field_simp [hr2]
            ring
          have hlim' : Tendsto (fun r : ℝ ↦
              ENNReal.ofReal ((2 * r + 2 * (M : ℝ) + 1) / (2 * r))) atTop (nhds 1) := by
            have hcomp := (ENNReal.continuous_ofReal.continuousAt.tendsto).comp hlim
            simpa [Function.comp_def, ENNReal.ofReal_one] using hcomp
          exact hlim'.limsup_eq
    exact ENNReal.le_inv_iff_mul_le.mpr hB_mul_le
  let K : ℕ := Nat.floor (1 / ρ.toReal)
  have hK_bound : ∀ B : Finset ℤ,
      (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ - b₂ ∉ S - S) → B.card ≤ K := by
    intro B hB
    have h1 : (B.card : ℝ≥0∞) ≤ ρ⁻¹ := hpack_bound B hB
    have hinv_ne_top : ρ⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hρ_pos.ne'
    have h2 : (B.card : ℝ) ≤ (ρ⁻¹).toReal := by
      simpa using ENNReal.toReal_mono hinv_ne_top h1
    rw [ENNReal.toReal_inv, ← one_div] at h2
    exact Nat.le_floor h2
  obtain ⟨B, hcov, hBcard⟩ := exists_finset_sub_add_eq_univ_of_packing_bound hS_ne hK_bound
  refine ⟨B, hcov, ?_⟩
  have hB_real : (B.card : ℝ) ≤ 1 / ρ.toReal :=
    (Nat.cast_le.mpr hBcard).trans (Nat.floor_le (by positivity))
  have hB_enn : (B.card : ℝ≥0∞) ≤ ENNReal.ofReal (1 / ρ.toReal) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hB_real
  have hinv_eq : ENNReal.ofReal (1 / ρ.toReal) = ρ⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos hρ_toReal_pos, ENNReal.ofReal_toReal hρ_ne_top]
  exact hinv_eq ▸ hB_enn

/-- **Fürstenberg's Proposition**: if `S ⊆ ℤ` has positive one-dimensional
Kahane upper density, then its difference set `S - S` is additively syndetic in `ℤ`. -/
theorem furstenberg_int {S : Set ℤ} (hS : 0 < kahaneUpperDensityIntOne S) :
    Set.IsAddSyndeticSet (S - S) := by
  classical
  obtain ⟨B, hcov, _⟩ := furstenberg_int_finset hS
  rw [Set.isAddSyndeticSet_iff]
  refine ⟨B.image Neg.neg, fun z ↦ ?_⟩
  have hz : z ∈ (S - S) + (B : Set ℤ) := hcov.symm ▸ Set.mem_univ z
  obtain ⟨d, hd, b, hb, hdb⟩ := Set.mem_add.mp hz
  refine ⟨-b, Finset.mem_image_of_mem _ hb, ?_⟩
  have heq : -b + z = d := by omega
  rwa [heq]

end Furstenberg


/-! ### 6. Concrete Non-Vacuity Witnesses -/


/-- Non-vacuity witness for `erdos_sarkozy_isSyndetic` and `erdos_sarkozy_bounded_gaps`:
the set of even natural numbers has positive upper natural density (at least `1 / 2`). -/
theorem upperNaturalDensity_even_pos : 0 < Dynamics.upperNaturalDensity {n : ℕ | Even n} := by
  have hhalf : (1 / 2 : ℝ) ≤ Dynamics.upperNaturalDensity {n : ℕ | Even n} := by
    have hseq : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
    have hlim : Tendsto (fun k : ℕ ↦
        (Dynamics.prefixCardIcc {n : ℕ | Even n} (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ))
        atTop (nhds (1 / 2)) := by
      have hcard : ∀ k : ℕ, Dynamics.prefixCardIcc {n : ℕ | Even n} (2 * k) = k := by
        intro k
        rw [Dynamics.prefixCardIcc_eq_card_filter]
        have heq : (Finset.Icc 1 (2 * k)).filter (· ∈ {n : ℕ | Even n}) =
            (Finset.Icc 1 k).image (fun j ↦ 2 * j) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Finset.mem_image]
          constructor
          · rintro ⟨⟨hm1, hm2⟩, ⟨j, hj⟩⟩
            exact ⟨j, ⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            exact ⟨⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
        rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), Nat.card_Icc]
        omega
      have hev : ∀ᶠ k : ℕ in atTop,
          (Dynamics.prefixCardIcc {n : ℕ | Even n} (2 * k) : ℝ) / ((2 * k : ℕ) : ℝ) = 1 / 2 := by
        refine (eventually_ge_atTop 1).mono fun k hk ↦ ?_
        rw [hcard k]
        have hkpos : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hkpos]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    exact Dynamics.le_upperNaturalDensity_of_le_liminf_subseq_Icc hseq
      (le_of_eq hlim.liminf_eq.symm)
  linarith



/-- Non-vacuity witness for `furstenberg_int`: the set of even integers has positive
one-dimensional Kahane upper density (at least `1 / 2`). -/
theorem kahaneUpperDensityIntOne_even_pos :
    0 < kahaneUpperDensityIntOne {z : ℤ | Even z} := by
  have hge : (1 / 2 : ℝ≥0∞) ≤ kahaneUpperDensityIntOne {z : ℤ | Even z} := by
    rw [kahaneUpperDensityIntOne_def]
    have hfreq : ∃ᶠ r : ℝ in atTop,
        (1 / 2 : ℝ≥0∞) ≤
          (⨆ x : ℤ, (({z : ℤ | Even z} ∩ Icc (x - ⌊r⌋) (x + ⌊r⌋)).encard : ℝ≥0∞)) /
            ENNReal.ofReal (2 * r) := by
      rw [Filter.frequently_atTop]
      intro a
      obtain ⟨k, hk⟩ := exists_nat_gt (max a 1)
      refine ⟨(k : ℝ), le_of_lt ((le_max_left a 1).trans_lt hk), ?_⟩
      have hk1 : (1 : ℝ) < k := (le_max_right a 1).trans_lt hk
      have hk_pos : 0 < k := by
        have : (0 : ℝ) < k := by linarith
        exact_mod_cast this
      have hfl : ⌊(k : ℝ)⌋ = (k : ℤ) := Int.floor_natCast k
      have hcard : (k : ℝ≥0∞) ≤ (({z : ℤ | Even z} ∩ Icc (0 - ⌊(k : ℝ)⌋) (0 + ⌊(k : ℝ)⌋)).encard :
          ℝ≥0∞) := by
        rw [hfl, zero_sub, zero_add]
        let f : Fin k → ℤ := fun i ↦ 2 * (i.1 : ℤ) - (k : ℤ) + (k % 2 : ℤ)
        have hsub : ((Finset.univ : Finset (Fin k)).image f : Set ℤ) ⊆
            {z : ℤ | Even z} ∩ Icc (-(k : ℤ)) (k : ℤ) := by
          intro z hz
          rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
          have hi : (i.1 : ℤ) < k := by exact_mod_cast i.2
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [f]
            refine ⟨(i.1 : ℤ) - (k / 2 : ℤ), ?_⟩
            omega
          · dsimp only [f]; omega
          · dsimp only [f]; omega
        have hfinj : Function.Injective f := by
          intro i j hij
          dsimp only [f] at hij
          ext
          omega
        calc (k : ℝ≥0∞)
            = (((Finset.univ : Finset (Fin k)).image f).card : ℝ≥0∞) := by
              rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
          _ = ((((Finset.univ : Finset (Fin k)).image f : Set ℤ).encard : ℕ∞) : ℝ≥0∞) := by
              rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
          _ ≤ (({z : ℤ | Even z} ∩ Icc (-(k : ℤ)) (k : ℤ)).encard : ℝ≥0∞) :=
              ENat.toENNReal_mono (Set.encard_le_encard hsub)
      have hsup : (k : ℝ≥0∞) ≤
          ⨆ x : ℤ, (({z : ℤ | Even z} ∩ Icc (x - ⌊(k : ℝ)⌋) (x + ⌊(k : ℝ)⌋)).encard : ℝ≥0∞) :=
        hcard.trans (le_iSup (fun x : ℤ ↦
          (({z : ℤ | Even z} ∩ Icc (x - ⌊(k : ℝ)⌋) (x + ⌊(k : ℝ)⌋)).encard : ℝ≥0∞)) 0)
      calc (1 / 2 : ℝ≥0∞)
          = (k : ℝ≥0∞) / ENNReal.ofReal (2 * (k : ℝ)) := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_natCast]
            have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
            have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
            symm
            rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
              mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hk0 hktop, one_mul,
              one_div]
        _ ≤ (⨆ x : ℤ, (({z : ℤ | Even z} ∩ Icc (x - ⌊(k : ℝ)⌋) (x + ⌊(k : ℝ)⌋)).encard :
              ℝ≥0∞)) / ENNReal.ofReal (2 * (k : ℝ)) :=
            ENNReal.div_le_div_right hsup _
    exact le_limsup_of_frequently_le hfreq
  exact lt_of_lt_of_le (by norm_num) hge

/-- Non-vacuity witness for `IsSigmaFiniteExhaustion` and
`hegyvari_sigmaFinite` on an infinite $\sigma$-finite Abelian group: the infinite
elementary abelian $2$-group `ℕ →₀ ZMod 2` exhausted by functions supported in `{0, ..., n - 1}`,
together with the proper subgroup `{f | f 0 = 0}` having density `1 / 2 > 0`. -/
theorem exists_infinite_sigmaFiniteExhaustion_with_pos_density :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Infinite G) (H : ℕ → AddSubgroup G) (A : Set G),
      IsSigmaFiniteExhaustion H ∧ 0 < subgroupUpperDensity H A ∧ A ≠ Set.univ := by
  let G := ℕ →₀ ZMod 2
  let H : ℕ → AddSubgroup G := fun n ↦
    { carrier := {f : G | ∀ k ≥ n, f k = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {f g} hf hg k hk ↦ by
        change f k + g k = 0
        rw [hf k hk, hg k hk, add_zero]
      neg_mem' := fun {f} hf k hk ↦ by
        change -f k = 0
        rw [hf k hk, neg_zero] }
  let A : Set G := {f : G | f 0 = 0}
  have hH_mono : Monotone H := fun m n hmn f hf k hk ↦ hf k (hmn.trans hk)
  have hH_fin : ∀ n : ℕ, Finite (H n) := fun n ↦ by
    let φ : H n → (Fin n → ZMod 2) := fun f i ↦ f.1 i.1
    have hφ : Function.Injective φ := by
      intro f g hfg
      apply Subtype.ext
      ext k
      by_cases hk : k < n
      · exact congrFun hfg ⟨k, hk⟩
      · rw [f.2 k (not_lt.mp hk), g.2 k (not_lt.mp hk)]
    exact Finite.of_injective φ hφ
  have hH_univ : (⋃ n : ℕ, (H n : Set G)) = Set.univ := by
    refine eq_univ_of_forall fun f ↦ Set.mem_iUnion.mpr ?_
    refine ⟨f.support.sup id + 1, fun k hk ↦ ?_⟩
    by_contra hne
    have hmem : k ∈ f.support := Finsupp.mem_support_iff.mpr hne
    have hle : k ≤ f.support.sup id := Finset.le_sup (f := id) hmem
    omega
  have hH : IsSigmaFiniteExhaustion H := ⟨hH_mono, hH_fin, hH_univ⟩
  have hInf : Infinite G := by
    refine Infinite.of_injective (fun n : ℕ ↦ Finsupp.single n (1 : ZMod 2)) fun m n hmn ↦ ?_
    by_contra hne
    have h0 : (Finsupp.single m (1 : ZMod 2)) m = (Finsupp.single n (1 : ZMod 2)) m :=
      congrArg (fun f : G ↦ f m) hmn
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h0
    exact one_ne_zero h0
  have hA_ne : A ≠ Set.univ := by
    intro huniv
    have hmem : (Finsupp.single 0 (1 : ZMod 2)) 0 = 0 := by
      have h : Finsupp.single 0 (1 : ZMod 2) ∈ A := huniv.symm ▸ Set.mem_univ _
      exact h
    rw [Finsupp.single_eq_same] at hmem
    exact one_ne_zero hmem
  have hA_pos : 0 < subgroupUpperDensity H A := by
    have hge : (1 / 2 : ℝ≥0∞) ≤ subgroupUpperDensity H A := by
      rw [subgroupUpperDensity_def]
      have hfreq : ∃ᶠ n : ℕ in atTop,
          (1 / 2 : ℝ≥0∞) ≤
            ((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞) := by
        refine (eventually_ge_atTop 1).frequently.mono fun n hn ↦ ?_
        -- For `n ≥ 1`, `H n` is partitioned into `{f ∈ H n | f 0 = 0}` and its translate by
        -- `Finsupp.single 0 1`, so `#(H n) = 2 * #(A ∩ H n)`.
        let e : G := Finsupp.single 0 (1 : ZMod 2)
        have heH : e ∈ H n := fun k hk ↦ Finsupp.single_eq_of_ne (by omega)
        have hpart : (H n : Set G) = (A ∩ (H n : Set G)) ∪ (e +ᵥ (A ∩ (H n : Set G))) := by
          ext f
          constructor
          · intro hf
            by_cases hf0 : f 0 = 0
            · exact Or.inl ⟨hf0, hf⟩
            · refine Or.inr ⟨f - e, ⟨?_, (H n).sub_mem hf heH⟩, by simp⟩
              have hval : f 0 = 1 := by
                rcases eq_or_ne (f 0) 1 with h1 | h1
                · exact h1
                · exfalso
                  have hlt : (f 0).val < 2 := ZMod.val_lt (f 0)
                  have hv0 : (f 0).val ≠ 0 := fun hv ↦ hf0 (by
                    rw [← ZMod.natCast_zmod_val (f 0), hv, Nat.cast_zero])
                  have hv1 : (f 0).val ≠ 1 := fun hv ↦ h1 (by
                    rw [← ZMod.natCast_zmod_val (f 0), hv, Nat.cast_one])
                  omega
              change (f - e) 0 = 0
              rw [Finsupp.sub_apply, hval, Finsupp.single_eq_same, sub_self]
          · rintro (⟨_, hf⟩ | ⟨g, ⟨_, hg⟩, rfl⟩)
            · exact hf
            · exact (H n).add_mem heH hg
        have hdisj : Disjoint (A ∩ (H n : Set G)) (e +ᵥ (A ∩ (H n : Set G))) := by
          rw [Set.disjoint_left]
          rintro f ⟨hf0, _⟩ ⟨g, ⟨hg0, _⟩, rfl⟩
          have hf0' : (e + g) 0 = 0 := hf0
          have hg0' : g 0 = 0 := hg0
          have h1 : (e + g) 0 = 1 := by
            rw [Finsupp.add_apply, Finsupp.single_eq_same, hg0', add_zero]
          rw [hf0'] at h1
          exact zero_ne_one h1
        have hcard_H : (H n : Set G).encard = 2 * (A ∩ (H n : Set G)).encard := by
          have hvadd : (e +ᵥ (A ∩ (H n : Set G))).encard = (A ∩ (H n : Set G)).encard := by
            change ((e + ·) '' (A ∩ (H n : Set G))).encard = (A ∩ (H n : Set G)).encard
            exact (add_right_injective e).encard_image _
          calc (H n : Set G).encard
              = ((A ∩ (H n : Set G)) ∪ (e +ᵥ (A ∩ (H n : Set G)))).encard := congrArg _ hpart
            _ = (A ∩ (H n : Set G)).encard + (e +ᵥ (A ∩ (H n : Set G))).encard :=
                Set.encard_union_eq hdisj
            _ = 2 * (A ∩ (H n : Set G)).encard := by rw [hvadd, two_mul]
        have hA_ne0 : ((A ∩ (H n : Set G)).encard : ℝ≥0∞) ≠ 0 := by
          have h0 : (0 : G) ∈ A ∩ (H n : Set G) := ⟨rfl, (H n).zero_mem⟩
          have hpos : (0 : ℝ≥0∞) < ((A ∩ (H n : Set G)).encard : ℝ≥0∞) := by
            simpa [ENat.toENNReal_zero] using
              ENat.toENNReal_strictMono (Set.encard_pos.mpr ⟨0, h0⟩)
          exact hpos.ne'
        have hHn_inst : Finite (H n) := hH_fin n
        have hA_ne_top : ((A ∩ (H n : Set G)).encard : ℝ≥0∞) ≠ ⊤ := by
          have hfin : (A ∩ (H n : Set G)).Finite :=
            (Set.toFinite (H n : Set G)).subset Set.inter_subset_right
          rw [hfin.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
          exact ENNReal.natCast_ne_top _
        have hdiv :
            ((A ∩ (H n : Set G)).encard : ℝ≥0∞) / ((H n : Set G).encard : ℝ≥0∞) = 1 / 2 := by
          rw [hcard_H, ENat.toENNReal_mul, ENat.toENNReal_ofNat, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
            mul_comm (2 : ℝ≥0∞)⁻¹, ← mul_assoc, ENNReal.mul_inv_cancel hA_ne0 hA_ne_top, one_mul,
            one_div]
        exact le_of_eq hdiv.symm
      exact le_limsup_of_frequently_le hfreq
    exact lt_of_lt_of_le (by norm_num) hge
  exact ⟨G, inferInstance, hInf, H, A, hH, hA_pos, hA_ne⟩

end Papers.arxiv_2309_06088
