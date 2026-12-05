module

/- Source paper attribution (adapted work):
   Adapted from: Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, and Brian E. Raines,
   "Specification and $\omega$-chaos in non-compact systems", arXiv:2305.16168 (v1),
   https://arxiv.org/abs/2305.16168v1. Copyright (c) 2023 Cordell Hammon, Jonathan Meddaugh,
   Jasmin Mohn, and Brian E. Raines; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Topological.OmegaChaos.Basic
public import PaperLib.Dynamics.Topological.OmegaChaos.InfiniteSpecification
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Preliminaries: Set Distance, Dynamical Systems, Specification, and Expansivity

This module formalizes the general preliminary definitions and lemmas from Section 2 of
Cordell Hammon, Jonathan Meddaugh, Jasmin Mohn, and Brian E. Raines,
*Specification and $\omega$-chaos in non-compact systems* (`arXiv:2305.16168v1`):

1. **Set-to-set infimum distance** (`Papers.arxiv_2305_16168.setDist`):
   $$d(A, B) = \inf \{d(a, b) : a \in A,\; b \in B\},$$
   together with empty-set normalization, nonnegativity, symmetry, singleton reduction to
   `Metric.infDist` and `dist`, greatest-lower-bound and strict upper-bound characterizations on
   nonempty sets, anti-monotonicity under subset inclusion, unconditional closure invariance
   (`Papers.arxiv_2305_16168.setDist_closure_left`,
   `Papers.arxiv_2305_16168.setDist_closure_right`, `Papers.arxiv_2305_16168.setDist_closure`,
   `Papers.arxiv_2305_16168.setDist_forwardOrbitClosure`), and disjointness from strictly positive
   set distance
   (`Papers.arxiv_2305_16168.disjoint_of_setDist_pos`,
   `Papers.arxiv_2305_16168.disjoint_closure_of_setDist_pos`).
2. **Standing dynamical systems, prime period, forward orbits, and $\omega$-chaos**:
   `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem` (metric space $X$ with continuous
   surjective self-map
   $f : X \to X$, instantiated on self-homeomorphisms, real doubling $x \mapsto 2x$, and the
   one-sided full shift over nonempty discrete alphabets), prime period
   `Papers.arxiv_2305_16168.HasPrimePeriod`
   and its positivity-guarded equivalence with `Function.minimalPeriod`, set-builder formulas for
   `Dynamics.forwardOrbit` and `Dynamics.discreteOmegaLimit`
   (`Papers.arxiv_2305_16168.discreteOmegaLimit_eq_iInter_closure_ge`), and the metric-ball
   criterion for dense
   $\omega$-chaos (`Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_iff_forall_ball`).
3. **Equivalence of finite and infinite specification on compact spaces**:
   downward implication from infinite specification to finite specification on arbitrary
   pseudometric spaces
   (`Papers.arxiv_2305_16168.hasOrbitSpecification_of_hasInfiniteOrbitSpecification`) and
   two-way equivalence on compact spaces
   (`Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_compact`,
   `hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_continuous`,
   `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_compact`,
   `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_continuous`).
4. **Block-pattern shadowing with $(*)^M$ gaps**:
   both infinite (`Papers.arxiv_2305_16168.specPatternEntry`,
   `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern_of_witness`,
   `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern`) and finite
   (`Papers.arxiv_2305_16168.finSpecBlockStart`,
   `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern_of_witness`,
   `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern`) specification pattern lemmas for
   surjective
   dynamical systems.
5. **Local distance expansion and exponential orbit closeness**:
   exponential initial-point distance bound `dist p q < η * lam ^ (-(j : ℤ))`
   (`Papers.arxiv_2305_16168.dist_lt_mul_zpow_neg_of_isLocallyExpandingWith`) and sequential
   convergence
   `q n → p` when orbits stay `< η`-close for `j n → ∞` iterates
   (`Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith`,
   `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith'`).

Symbolic shift spaces ($\Sigma^\omega$ and $2^\omega$) from Section 2 are formalized in
`Papers/arxiv_2305_16168/ShiftSpace.lean`.

## Main declarations

- `Papers.arxiv_2305_16168.setDist`, `Papers.arxiv_2305_16168.setDist_nonneg`,
  `Papers.arxiv_2305_16168.setDist_comm`,
  `Papers.arxiv_2305_16168.setDist_singleton_left`,
  `Papers.arxiv_2305_16168.setDist_singleton_right`,
  `Papers.arxiv_2305_16168.setDist_singleton`, `Papers.arxiv_2305_16168.setDist_le_dist`,
  `Papers.arxiv_2305_16168.le_setDist_iff`,
  `Papers.arxiv_2305_16168.setDist_lt_iff`, `Papers.arxiv_2305_16168.setDist_mono`,
  `Papers.arxiv_2305_16168.setDist_closure_left`,
  `Papers.arxiv_2305_16168.setDist_closure_right`, `Papers.arxiv_2305_16168.setDist_closure`,
  `Papers.arxiv_2305_16168.setDist_forwardOrbitClosure`,
  `Papers.arxiv_2305_16168.disjoint_of_setDist_pos`,
  `Papers.arxiv_2305_16168.disjoint_closure_of_setDist_pos`: set-to-set infimum distance API.
- `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem`,
  `Papers.arxiv_2305_16168.HasPrimePeriod`,
  `Papers.arxiv_2305_16168.hasPrimePeriod_iff_minimalPeriod_eq`,
  `Papers.arxiv_2305_16168.mem_periodicPts_iff_exists_hasPrimePeriod`,
  `Papers.arxiv_2305_16168.forwardOrbit_eq_setOf_iterate`,
  `Papers.arxiv_2305_16168.discreteOmegaLimit_eq_iInter_closure_ge`,
  `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_iff_forall_ball`: dynamical system class,
  concrete instances,
  prime period, orbit / $\omega$-limit identities, and metric-ball dense $\omega$-chaos criterion.
- `Papers.arxiv_2305_16168.hasOrbitSpecification_of_hasInfiniteOrbitSpecification`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_continuous`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_compact`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_continuous`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_compact`: finite vs.
  infinite
  specification equivalences.
- `Papers.arxiv_2305_16168.specPatternEntry`,
  `Papers.arxiv_2305_16168.forall_specPatternEntry_dist_lt_iff`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern_of_witness`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern`,
  `Papers.arxiv_2305_16168.finSpecBlockStart`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern_of_witness`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern`: infinite and finite specification
  pattern lemmas.
- `Papers.arxiv_2305_16168.dist_lt_mul_zpow_neg_of_isLocallyExpandingWith`,
  `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith`,
  `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith'`: exponential closeness and
  convergence under local
  distance expansion.

## Source correspondence

Corresponds to `FINALDRAFT_Lindelof_Spaces_With_Infinite_Spec.tex`,
Section 2 (`\label{defs}`, lines 97–170, 200–241):

- Section 2 standing conventions (`\label{defs}`, lines 98–102):
  - Set distance $d(A, B)$: `Papers.arxiv_2305_16168.setDist`,
    `Papers.arxiv_2305_16168.setDist_nonneg`, `Papers.arxiv_2305_16168.setDist_comm`,
    `Papers.arxiv_2305_16168.setDist_le_dist`, `Papers.arxiv_2305_16168.le_setDist_iff`,
    `Papers.arxiv_2305_16168.setDist_lt_iff`,
    `Papers.arxiv_2305_16168.setDist_mono`, `Papers.arxiv_2305_16168.setDist_closure`,
    `Papers.arxiv_2305_16168.disjoint_of_setDist_pos`.
  - Lindelöf space: Mathlib's `LindelofSpace` (`isLindelof_iff_countable_subcover`).
  - Surjective metric dynamical system $(X, f)$:
    `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem`.
  - Forward orbit $\mathrm{Orb}_f(x)$, prime period, and $\omega$-limit set $\omega_f(x)$:
    `Dynamics.forwardOrbit`, `Papers.arxiv_2305_16168.forwardOrbit_eq_setOf_iterate`,
    `Papers.arxiv_2305_16168.HasPrimePeriod`,
    `Papers.arxiv_2305_16168.hasPrimePeriod_iff_minimalPeriod_eq`, `Dynamics.discreteOmegaLimit`,
    `Papers.arxiv_2305_16168.discreteOmegaLimit_eq_iInter_closure_ge`.
- Definition 1 (lines 129–140) & Definition 10 (lines 238–240): `Dynamics.IsOmegaScrambled`,
  `Dynamics.ExhibitsOmegaChaos`, `Dynamics.ExhibitsDenseOmegaChaos`,
  `Papers.arxiv_2305_16168.exhibitsDenseOmegaChaos_iff_forall_ball`.
- Definition 2 (lines 144–148), Definition 3 (lines 152–155), & Lemma 4 (lines 159–168):
  `Dynamics.HasOrbitSpecification`, `Dynamics.HasInfiniteOrbitSpecification`,
  `Papers.arxiv_2305_16168.hasOrbitSpecification_of_hasInfiniteOrbitSpecification`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_continuous`,
  `Papers.arxiv_2305_16168.hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_compact`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_continuous`,
  `Papers.arxiv_2305_16168.hasInfiniteSpecification_iff_hasSpecification_of_compact`.
- Lemma 7 (`\label{spec pattern}`, lines 201–210): `Dynamics.specBlockStart`,
  `Papers.arxiv_2305_16168.specPatternEntry`,
  `Papers.arxiv_2305_16168.forall_specPatternEntry_dist_lt_iff`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern_of_witness`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_specPattern`,
  `Papers.arxiv_2305_16168.finSpecBlockStart`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern_of_witness`,
  `Papers.arxiv_2305_16168.exists_orbit_shadow_finSpecPattern`.
- Definition 8 (lines 214–218) & Lemma 9 (`\label{Expansivity_Implies_Closeness}`, lines 222–232):
  `Dynamics.IsLocallyExpandingWith`, `Dynamics.IsLocallyExpanding`,
  `Papers.arxiv_2305_16168.dist_lt_mul_zpow_neg_of_isLocallyExpandingWith`,
  `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith`,
  `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith'`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16168

open PaperLib.Dynamics Dynamics Filter Function Set
open scoped Topology

/-! ### Set-to-set infimum distance -/

section SetDist

variable {X : Type*} [PseudoMetricSpace X]

/-- Infimum distance $d(A, B) = \inf \{d(a, b) : a \in A,\; b \in B\}$ between two subsets
`A, B ⊆ X` of a pseudometric space `X`. When `A = ∅` or `B = ∅`, `Set.image2 dist A B = ∅` and
`sInf ∅ = 0` on `ℝ`; order characterizations below take explicit `Nonempty` hypotheses where
needed. -/
noncomputable def setDist (A B : Set X) : ℝ :=
  sInf (Set.image2 dist A B)

/-- Definitional unfolding of `Papers.arxiv_2305_16168.setDist`. -/
lemma setDist_def (A B : Set X) :
    setDist A B = sInf (Set.image2 dist A B) := by
  rfl

private lemma bddBelow_image2_dist (A B : Set X) : BddBelow (Set.image2 dist A B) :=
  ⟨0, by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg⟩

/-- When the left subset is empty, `setDist ∅ B = 0`. -/
@[simp]
theorem setDist_empty_left (B : Set X) : setDist (∅ : Set X) B = 0 := by
  rw [setDist_def, Set.image2_empty_left, Real.sInf_empty]

/-- When the right subset is empty, `setDist A ∅ = 0`. -/
@[simp]
theorem setDist_empty_right (A : Set X) : setDist A (∅ : Set X) = 0 := by
  rw [setDist_def, Set.image2_empty_right, Real.sInf_empty]

/-- The set-to-set distance `setDist A B` is nonnegative for all `A, B ⊆ X` (including empty
subsets, since `sInf ∅ = 0` on `ℝ`). -/
theorem setDist_nonneg (A B : Set X) : 0 ≤ setDist A B := by
  rw [setDist_def]
  exact Real.sInf_nonneg (by rintro _ ⟨a, _, b, _, rfl⟩; exact dist_nonneg)

/-- Strictly positive set distance `0 < setDist A B` is equivalent to `setDist A B ≠ 0`. -/
theorem setDist_pos_iff_ne_zero (A B : Set X) : 0 < setDist A B ↔ setDist A B ≠ 0 :=
  ⟨ne_of_gt, fun h ↦ lt_of_le_of_ne (setDist_nonneg A B) h.symm⟩

/-- Symmetry of set-to-set infimum distance: `setDist A B = setDist B A`. -/
theorem setDist_comm (A B : Set X) : setDist A B = setDist B A := by
  rw [setDist_def, setDist_def]
  congr 1
  ext r
  simp only [Set.mem_image2]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, a, ha, dist_comm b a⟩
  · rintro ⟨b, hb, a, ha, rfl⟩
    exact ⟨a, ha, b, hb, dist_comm a b⟩

/-- From a singleton `{a}` on the left, `setDist {a} B` coincides with `Metric.infDist a B`. -/
@[simp]
theorem setDist_singleton_left (a : X) (B : Set X) : setDist {a} B = Metric.infDist a B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [setDist_empty_right, Metric.infDist_empty]
  · rw [setDist_def, Set.image2_singleton_left]
    exact (isGLB_csInf (hB.image (dist a))
      ⟨0, by rintro _ ⟨b, _, rfl⟩; exact dist_nonneg⟩).unique (Metric.isGLB_infDist hB)

/-- To a singleton `{b}` on the right, `setDist A {b}` coincides with `Metric.infDist b A`. -/
@[simp]
theorem setDist_singleton_right (A : Set X) (b : X) : setDist A {b} = Metric.infDist b A := by
  rw [setDist_comm, setDist_singleton_left]

/-- Between two singletons, `setDist {a} {b} = dist a b`. -/
theorem setDist_singleton (a b : X) : setDist ({a} : Set X) {b} = dist a b := by
  rw [setDist_singleton_left, Metric.infDist_singleton]

/-- For any `a ∈ A` and `b ∈ B`, `setDist A B ≤ dist a b`. -/
theorem setDist_le_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) :
    setDist A B ≤ dist a b :=
  csInf_le (bddBelow_image2_dist A B) (Set.mem_image2_of_mem ha hb)

/-- Triangle-inequality upper bound through an intermediate point `z : X`: for `a ∈ A` and
`b ∈ B`, `setDist A B ≤ dist a z + dist z b`. -/
theorem setDist_le_dist_add_dist {A B : Set X} {a b : X} (ha : a ∈ A) (hb : b ∈ B) (z : X) :
    setDist A B ≤ dist a z + dist z b :=
  (setDist_le_dist ha hb).trans (dist_triangle a z b)

/-- For any `a ∈ A`, `setDist A B ≤ Metric.infDist a B`. -/
theorem setDist_le_infDist_right {A B : Set X} {a : X} (ha : a ∈ A) :
    setDist A B ≤ Metric.infDist a B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · rw [setDist_empty_right, Metric.infDist_empty]
  · exact (Metric.le_infDist hB).mpr fun _ hb ↦ setDist_le_dist ha hb

/-- Greatest-lower-bound characterization of `setDist A B` for nonempty sets `A` and `B`. -/
theorem le_setDist_iff {A B : Set X} {c : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    c ≤ setDist A B ↔ ∀ a ∈ A, ∀ b ∈ B, c ≤ dist a b := by
  rw [setDist_def, le_csInf_iff (bddBelow_image2_dist A B) (hA.image2 hB), Set.forall_mem_image2]

/-- Strict upper-bound characterization of `setDist A B` for nonempty sets `A` and `B`. -/
theorem setDist_lt_iff {A B : Set X} {c : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) :
    setDist A B < c ↔ ∃ a ∈ A, ∃ b ∈ B, dist a b < c := by
  rw [← not_le, le_setDist_iff hA hB]
  push Not
  rfl

/-- Anti-monotonicity of `setDist` under subset inclusion for nonempty smaller sets `A₁` and
`B₁`. -/
theorem setDist_mono {A₁ A₂ B₁ B₂ : Set X} (hA₁ : A₁.Nonempty) (hB₁ : B₁.Nonempty)
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setDist A₂ B₂ ≤ setDist A₁ B₁ :=
  csInf_le_csInf (bddBelow_image2_dist A₂ B₂) (hA₁.image2 hB₁) (Set.image2_subset hA hB)

/-- Taking the closure of the left subset does not change `setDist` (unconditionally, including
empty sets). -/
@[simp]
theorem setDist_closure_left (A B : Set X) : setDist (closure A) B = setDist A B := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · rw [closure_empty]
  · rcases B.eq_empty_or_nonempty with rfl | hB
    · rw [setDist_empty_right, setDist_empty_right]
    · refine le_antisymm (setDist_mono hA hB subset_closure Subset.rfl) ?_
      rw [le_setDist_iff hA.closure hB]
      intro x hx b hb
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨a, haA, hxa⟩ := Metric.mem_closure_iff.mp hx ε hε
      calc setDist A B
          ≤ dist a b := setDist_le_dist haA hb
        _ ≤ dist a x + dist x b := dist_triangle a x b
        _ = dist x b + dist x a := by rw [dist_comm a x, add_comm]
        _ < dist x b + ε := by linarith

/-- Taking the closure of the right subset does not change `setDist` (unconditionally, including
empty sets). -/
@[simp]
theorem setDist_closure_right (A B : Set X) : setDist A (closure B) = setDist A B := by
  rw [setDist_comm, setDist_closure_left, setDist_comm]

/-- Set-to-set infimum distance is invariant under taking closures of both arguments:
`setDist (closure A) (closure B) = setDist A B` for all `A, B ⊆ X`. -/
theorem setDist_closure (A B : Set X) : setDist (closure A) (closure B) = setDist A B := by
  rw [setDist_closure_left, setDist_closure_right]

/-- Replacing a left forward orbit closure `forwardOrbitClosure f x` by `forwardOrbit f x`
preserves `setDist`. -/
@[simp]
theorem setDist_forwardOrbitClosure_left (f : X → X) (x : X) (B : Set X) :
    setDist (forwardOrbitClosure f x) B = setDist (forwardOrbit f x) B := by
  rw [forwardOrbitClosure_def, setDist_closure_left]

/-- Replacing a right forward orbit closure `forwardOrbitClosure f y` by `forwardOrbit f y`
preserves `setDist`. -/
@[simp]
theorem setDist_forwardOrbitClosure_right (A : Set X) (f : X → X) (y : X) :
    setDist A (forwardOrbitClosure f y) = setDist A (forwardOrbit f y) := by
  rw [forwardOrbitClosure_def, setDist_closure_right]

/-- The infimum distance between two forward orbit closures coincides with the infimum distance
between the forward orbits themselves. -/
theorem setDist_forwardOrbitClosure (f : X → X) (x y : X) :
    setDist (forwardOrbitClosure f x) (forwardOrbitClosure f y) =
      setDist (forwardOrbit f x) (forwardOrbit f y) := by
  rw [setDist_forwardOrbitClosure_left, setDist_forwardOrbitClosure_right]

/-- Strictly positive set distance `0 < setDist A B` implies `Disjoint A B`. -/
theorem disjoint_of_setDist_pos {A B : Set X} (h : 0 < setDist A B) : Disjoint A B := by
  refine Set.disjoint_left.mpr fun x hxA hxB ↦ ?_
  have hle : setDist A B ≤ dist x x := setDist_le_dist hxA hxB
  rw [dist_self] at hle
  linarith

/-- Strictly positive set distance `0 < setDist A B` implies disjointness of the closures
`closure A` and `closure B`. -/
theorem disjoint_closure_of_setDist_pos {A B : Set X} (h : 0 < setDist A B) :
    Disjoint (closure A) (closure B) :=
  disjoint_of_setDist_pos (by rwa [setDist_closure])

end SetDist

/-! ### Standing dynamical systems, prime period, forward orbits, and ω-chaos -/

section DynamicalSystemPrelims

/-- A surjective metric dynamical system: a metric space `X` equipped with a continuous
surjective self-map `f : X → X`. -/
class IsSurjectiveDynamicalSystem (X : Type*) [MetricSpace X] (f : X → X) : Prop where
  /-- Continuity of the self-map `f : X → X`. -/
  continuous_map : Continuous f
  /-- Surjectivity of the self-map `f : X → X`. -/
  surjective_map : Function.Surjective f

/-- Logical characterization of `Papers.arxiv_2305_16168.IsSurjectiveDynamicalSystem`. -/
@[simp, grind =]
lemma isSurjectiveDynamicalSystem_iff {X : Type*} [MetricSpace X] {f : X → X} :
    IsSurjectiveDynamicalSystem X f ↔ Continuous f ∧ Function.Surjective f :=
  ⟨fun h ↦ ⟨h.continuous_map, h.surjective_map⟩, fun ⟨hc, hs⟩ ↦ ⟨hc, hs⟩⟩

/-- Continuity extracted from `[IsSurjectiveDynamicalSystem X f]`. -/
theorem IsSurjectiveDynamicalSystem.continuous {X : Type*} [MetricSpace X] (f : X → X)
    [h : IsSurjectiveDynamicalSystem X f] : Continuous f :=
  h.continuous_map

/-- Surjectivity extracted from `[IsSurjectiveDynamicalSystem X f]`. -/
theorem IsSurjectiveDynamicalSystem.surjective {X : Type*} [MetricSpace X] (f : X → X)
    [h : IsSurjectiveDynamicalSystem X f] : Function.Surjective f :=
  h.surjective_map

/-- Continuity of the `n`-th iterate `f^[n]` in a surjective dynamical system. -/
theorem IsSurjectiveDynamicalSystem.continuous_iterate {X : Type*} [MetricSpace X] (f : X → X)
    [IsSurjectiveDynamicalSystem X f] (n : ℕ) : Continuous (f^[n]) :=
  (IsSurjectiveDynamicalSystem.continuous f).iterate n

/-- Surjectivity of the `n`-th iterate `f^[n]` in a surjective dynamical system. -/
theorem IsSurjectiveDynamicalSystem.surjective_iterate {X : Type*} [MetricSpace X] (f : X → X)
    [IsSurjectiveDynamicalSystem X f] (n : ℕ) : Function.Surjective (f^[n]) :=
  (IsSurjectiveDynamicalSystem.surjective f).iterate n

/-- Every self-homeomorphism `e : X ≃ₜ X` of a metric space `X` defines a surjective dynamical
system. -/
instance instIsSurjectiveDynamicalSystemHomeomorph {X : Type*} [MetricSpace X] (e : X ≃ₜ X) :
    IsSurjectiveDynamicalSystem X ⇑e :=
  ⟨e.continuous, e.surjective⟩

/-- Concrete non-compact locally expanding instance: multiplication by `2` on `ℝ` is a surjective
dynamical system. -/
instance instIsSurjectiveDynamicalSystemTwoMulReal :
    IsSurjectiveDynamicalSystem ℝ (fun x : ℝ ↦ 2 * x) :=
  ⟨continuous_const.mul continuous_id, fun y ↦ ⟨y / 2, by ring⟩⟩

/-- Over any nonempty alphabet `A`, the one-sided full shift `Dynamics.oneSidedShift` on `ℕ → A`
is surjective. -/
theorem surjective_oneSidedShift (A : Type*) [Nonempty A] :
    Function.Surjective (oneSidedShift (A := A)) := by
  intro y
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine ⟨fun n ↦ match n with | 0 => a₀ | k + 1 => y k, funext fun k ↦ ?_⟩
  rw [oneSidedShift_apply]

/-- Over any nonempty discrete alphabet `A`, `Dynamics.oneSidedShift` equipped with
`Dynamics.oneSidedShiftMetricSpace A` forms a surjective dynamical system. -/
theorem isSurjectiveDynamicalSystem_oneSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] [Nonempty A] :
    let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
    IsSurjectiveDynamicalSystem (ℕ → A) (oneSidedShift (A := A)) :=
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  ⟨continuous_oneSidedShift, surjective_oneSidedShift A⟩

/-- A point `x : X` is periodic under `f : X → X` with prime period `p : ℕ` if `0 < p`,
`f^[p] x = x`, and `p ≤ q` for every positive period `q > 0` of `x`. -/
def HasPrimePeriod {X : Type*} (f : X → X) (x : X) (p : ℕ) : Prop :=
  0 < p ∧ Function.IsPeriodicPt f p x ∧
    ∀ q : ℕ, 0 < q → Function.IsPeriodicPt f q x → p ≤ q

/-- Definitional unfolding of `Papers.arxiv_2305_16168.HasPrimePeriod`. -/
lemma hasPrimePeriod_def {X : Type*} (f : X → X) (x : X) (p : ℕ) :
    HasPrimePeriod f x p =
      (0 < p ∧ Function.IsPeriodicPt f p x ∧
        ∀ q : ℕ, 0 < q → Function.IsPeriodicPt f q x → p ≤ q) := by
  rfl

/-- Characterization of `Papers.arxiv_2305_16168.HasPrimePeriod`. -/
@[simp, grind =]
lemma hasPrimePeriod_iff {X : Type*} {f : X → X} {x : X} {p : ℕ} :
    HasPrimePeriod f x p ↔
      0 < p ∧ Function.IsPeriodicPt f p x ∧
        ∀ q : ℕ, 0 < q → Function.IsPeriodicPt f q x → p ≤ q := by
  exact Iff.rfl

/-- A prime period is strictly positive. -/
lemma HasPrimePeriod.pos {X : Type*} {f : X → X} {x : X} {p : ℕ}
    (h : HasPrimePeriod f x p) : 0 < p := by
  exact h.1

/-- If `x` has prime period `p` under `f`, then `Function.IsPeriodicPt f p x`. -/
lemma HasPrimePeriod.isPeriodicPt {X : Type*} {f : X → X} {x : X} {p : ℕ}
    (h : HasPrimePeriod f x p) : Function.IsPeriodicPt f p x := by
  exact h.2.1

/-- Minimality of a prime period among all positive periods of `x`. -/
lemma HasPrimePeriod.le_of_isPeriodicPt {X : Type*} {f : X → X} {x : X} {p q : ℕ}
    (h : HasPrimePeriod f x p) (hq : 0 < q) (hper : Function.IsPeriodicPt f q x) : p ≤ q := by
  exact h.2.2 q hq hper

/-- Uniqueness of the prime period of a periodic point. -/
theorem HasPrimePeriod.unique {X : Type*} {f : X → X} {x : X} {p₁ p₂ : ℕ}
    (h₁ : HasPrimePeriod f x p₁) (h₂ : HasPrimePeriod f x p₂) : p₁ = p₂ :=
  le_antisymm (h₁.le_of_isPeriodicPt h₂.pos h₂.isPeriodicPt)
    (h₂.le_of_isPeriodicPt h₁.pos h₁.isPeriodicPt)

/-- Positivity-guarded equivalence between `Papers.arxiv_2305_16168.HasPrimePeriod f x p` and
`Function.minimalPeriod f x = p` (guarding the `0` sentinel value of `Function.minimalPeriod` on
non-periodic points). -/
theorem hasPrimePeriod_iff_minimalPeriod_eq {X : Type*} {f : X → X} {x : X} {p : ℕ}
    (hp : 0 < p) :
    HasPrimePeriod f x p ↔ Function.minimalPeriod f x = p := by
  rw [hasPrimePeriod_iff]
  constructor
  · rintro ⟨_, hper, hmin⟩
    have hdvd : Function.minimalPeriod f x ∣ p :=
      Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper
    have hpos : 0 < Function.minimalPeriod f x := hper.minimalPeriod_pos hp
    exact le_antisymm (Nat.le_of_dvd hp hdvd)
      (hmin (Function.minimalPeriod f x) hpos (Function.isPeriodicPt_minimalPeriod f x))
  · rintro rfl
    refine ⟨hp, Function.isPeriodicPt_minimalPeriod f x, fun q hq hper ↦ ?_⟩
    exact Nat.le_of_dvd hq (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp hper)

/-- A point belongs to `Function.periodicPts f` if and only if it admits a prime period `p`. -/
theorem mem_periodicPts_iff_exists_hasPrimePeriod {X : Type*} {f : X → X} {x : X} :
    x ∈ Function.periodicPts f ↔ ∃ p : ℕ, HasPrimePeriod f x p := by
  constructor
  · intro hx
    have hpos : 0 < Function.minimalPeriod f x :=
      Function.minimalPeriod_pos_iff_mem_periodicPts.mpr hx
    exact ⟨Function.minimalPeriod f x, (hasPrimePeriod_iff_minimalPeriod_eq hpos).mpr rfl⟩
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.pos, hp.isPeriodicPt⟩

/-- Explicit set-builder formula
$\mathrm{Orb}_f(x) = \{y \in X \mid \exists n \in \mathbb{N},\; f^{[n]}(x) = y\}$ for the forward
orbit of `x` under `f`. -/
theorem forwardOrbit_eq_setOf_iterate {X : Type*} (f : X → X) (x : X) :
    forwardOrbit f x = {y : X | ∃ n : ℕ, f^[n] x = y} := by
  ext y
  exact mem_forwardOrbit_iff

/-- Explicit tail-closure intersection formula
$$\omega_f(x) = \bigcap_{n \in \mathbb{N}}
  \overline{\{y \in X \mid \exists i \ge n,\; f^{[i]}(x) = y\}}$$
for the discrete $\omega$-limit set of `x` under `f`. -/
theorem discreteOmegaLimit_eq_iInter_closure_ge {X : Type*} [TopologicalSpace X]
    (f : X → X) (x : X) :
    discreteOmegaLimit f x = ⋂ n : ℕ, closure {y : X | ∃ i ≥ n, f^[i] x = y} :=
  discreteOmegaLimit_eq_iInter_closure f x

/-- Metric-ball criterion for dense $\omega$-chaos (`Dynamics.ExhibitsDenseOmegaChaos`): on a
pseudometric space `X`, `f : X → X` exhibits dense $\omega$-chaos if and only if every open ball
`Metric.ball ξ D` of positive radius `D > 0` contains an uncountable $\omega$-scrambled subset. -/
theorem exhibitsDenseOmegaChaos_iff_forall_ball {X : Type*} [PseudoMetricSpace X] {f : X → X} :
    ExhibitsDenseOmegaChaos f ↔
      ∀ (ξ : X) (D : ℝ), 0 < D →
        ∃ A ⊆ Metric.ball ξ D, ¬ A.Countable ∧ IsOmegaScrambled f A := by
  rw [exhibitsDenseOmegaChaos_iff]
  refine ⟨fun h ξ D hD ↦ h (Metric.ball ξ D) Metric.isOpen_ball ⟨ξ, Metric.mem_ball_self hD⟩,
    fun h U hU ⟨ξ, hξU⟩ ↦ ?_⟩
  obtain ⟨D, hD, hball⟩ := Metric.isOpen_iff.mp hU ξ hξU
  obtain ⟨A, hA_sub, hA_unc, hA_scr⟩ := h ξ D hD
  exact ⟨A, hA_sub.trans hball, hA_unc, hA_scr⟩

end DynamicalSystemPrelims

/-! ### Finite vs. infinite specification on general and compact spaces -/

section SpecificationEquivalences

/-- Infinite orbit specification implies finite orbit specification on any pseudometric space. -/
theorem hasOrbitSpecification_of_hasInfiniteOrbitSpecification {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (h : HasInfiniteOrbitSpecification f) : HasOrbitSpecification f :=
  h.hasOrbitSpecification

/-- On a compact pseudometric space, a continuous self-map `f : X → X` satisfies infinite orbit
specification (`Dynamics.HasInfiniteOrbitSpecification`) if and only if it satisfies finite orbit
specification (`Dynamics.HasOrbitSpecification`). -/
theorem hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_continuous {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) :
    HasInfiniteOrbitSpecification f ↔ HasOrbitSpecification f :=
  ⟨fun h ↦ h.hasOrbitSpecification, hasInfiniteOrbitSpecification_of_hasOrbitSpecification hf⟩

/-- For any surjective dynamical system `(X, f)` on a compact metric space, infinite orbit
specification (`Dynamics.HasInfiniteOrbitSpecification`) is equivalent to finite orbit
specification (`Dynamics.HasOrbitSpecification`). -/
theorem hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_compact {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : X → X} [IsSurjectiveDynamicalSystem X f] :
    HasInfiniteOrbitSpecification f ↔ HasOrbitSpecification f :=
  hasInfiniteOrbitSpecification_iff_hasOrbitSpecification_of_continuous
    (IsSurjectiveDynamicalSystem.continuous f)

/-- On a compact pseudometric space, a continuous self-map `f : X → X` satisfies segment-shifted
infinite specification (`Dynamics.HasInfiniteSpecification`) if and only if it satisfies finite
metric specification (`Dynamics.HasSpecification`). -/
theorem hasInfiniteSpecification_iff_hasSpecification_of_continuous {X : Type*}
    [PseudoMetricSpace X] [CompactSpace X] {f : X → X} (hf : Continuous f) :
    HasInfiniteSpecification f ↔ HasSpecification f :=
  ⟨fun h ↦ h.hasSpecification, hasInfiniteSpecification_of_hasSpecification hf⟩

/-- For any surjective dynamical system `(X, f)` on a compact metric space, segment-shifted
infinite specification (`Dynamics.HasInfiniteSpecification`) is equivalent to finite metric
specification (`Dynamics.HasSpecification`). -/
theorem hasInfiniteSpecification_iff_hasSpecification_of_compact {X : Type*}
    [MetricSpace X] [CompactSpace X] {f : X → X} [IsSurjectiveDynamicalSystem X f] :
    HasInfiniteSpecification f ↔ HasSpecification f :=
  hasInfiniteSpecification_iff_hasSpecification_of_continuous
    (IsSurjectiveDynamicalSystem.continuous f)

end SpecificationEquivalences

/-! ### Specification pattern shadowing with `(*)^M` gaps -/

section SpecPattern

private lemma specBlockStart_unique_block {c : ℕ → ℕ} {M i n₁ n₂ : ℕ}
    (h₁a : specBlockStart c M n₁ ≤ i) (h₁b : i ≤ specBlockStart c M n₁ + c n₁)
    (h₂a : specBlockStart c M n₂ ≤ i) (h₂b : i ≤ specBlockStart c M n₂ + c n₂) :
    n₁ = n₂ := by
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · have hle : specBlockStart c M (n₁ + 1) ≤ specBlockStart c M n₂ :=
      (specBlockStart_strictMono c M).monotone hlt
    rw [specBlockStart_succ] at hle
    omega
  · rfl
  · have hle : specBlockStart c M (n₂ + 1) ≤ specBlockStart c M n₁ :=
      (specBlockStart_strictMono c M).monotone hgt
    rw [specBlockStart_succ] at hle
    omega

/-- Explicit `i`-th entry of the infinite specification pattern
$$z_0, f(z_0), \dots, f^{c_0}(z_0), (*)^M, z_1, f(z_1), \dots, f^{c_1}(z_1), (*)^M, \dots$$
where `some y` represents a controlled entry `y` and `none` represents an uncontrolled `*` entry
inside one of the `M`-entry gap blocks `(*)^M`. -/
noncomputable def specPatternEntry {X : Type*} (f : X → X) (z : ℕ → X) (c : ℕ → ℕ) (M i : ℕ) :
    Option X := by
  classical
  exact if h : ∃ n : ℕ, specBlockStart c M n ≤ i ∧ i ≤ specBlockStart c M n + c n then
    some (f^[i - specBlockStart c M (Nat.find h)] (z (Nat.find h)))
  else
    none

/-- Definitional unfolding of `Papers.arxiv_2305_16168.specPatternEntry`. -/
lemma specPatternEntry_def {X : Type*} (f : X → X) (z : ℕ → X) (c : ℕ → ℕ) (M i : ℕ) :
    specPatternEntry f z c M i = by
      classical
      exact if h : ∃ n : ℕ, specBlockStart c M n ≤ i ∧ i ≤ specBlockStart c M n + c n then
        some (f^[i - specBlockStart c M (Nat.find h)] (z (Nat.find h)))
      else
        none := by
  rfl

/-- On the `n`-th controlled block `specBlockStart c M n + j` (`j ≤ c n`),
`specPatternEntry f z c M` evaluates to `some (f^[j] (z n))`. -/
@[simp]
theorem specPatternEntry_block {X : Type*} (f : X → X) (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ)
    {n j : ℕ} (hj : j ≤ c n) :
    specPatternEntry f z c M (specBlockStart c M n + j) = some (f^[j] (z n)) := by
  classical
  have hex : ∃ m : ℕ, specBlockStart c M m ≤ specBlockStart c M n + j ∧
      specBlockStart c M n + j ≤ specBlockStart c M m + c m :=
    ⟨n, Nat.le_add_right _ _, Nat.add_le_add_left hj _⟩
  rw [specPatternEntry_def, dite_eq_left hex]
  have hspec := Nat.find_spec hex
  have heq : Nat.find hex = n :=
    specBlockStart_unique_block hspec.1 hspec.2 (Nat.le_add_right _ _) (Nat.add_le_add_left hj _)
  rw [heq, Nat.add_sub_cancel_left]

/-- Inside each `M`-step gap strictly between `specBlockStart c M n + c n` and
`specBlockStart c M (n + 1)`, `specPatternEntry f z c M i` evaluates to `none` (`*`). -/
theorem specPatternEntry_gap {X : Type*} (f : X → X) (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ)
    {n i : ℕ} (hgt : specBlockStart c M n + c n < i) (hlt : i < specBlockStart c M (n + 1)) :
    specPatternEntry f z c M i = none := by
  classical
  have hnot : ¬ ∃ m : ℕ, specBlockStart c M m ≤ i ∧ i ≤ specBlockStart c M m + c m := by
    rintro ⟨m, hm1, hm2⟩
    rcases le_or_gt m n with hmn | hnm
    · have hle : specBlockStart c M m + c m ≤ specBlockStart c M n + c n := by
        rcases eq_or_lt_of_le hmn with rfl | hlt'
        · exact le_rfl
        · have hstep : specBlockStart c M (m + 1) ≤ specBlockStart c M n :=
            (specBlockStart_strictMono c M).monotone hlt'
          rw [specBlockStart_succ] at hstep
          omega
      omega
    · have hle : specBlockStart c M (n + 1) ≤ specBlockStart c M m :=
        (specBlockStart_strictMono c M).monotone hnm
      omega
  rw [specPatternEntry_def, dite_eq_right hnot]

/-- Equivalence between entrywise `δ`-closeness to every non-`*` entry of `specPatternEntry` and
block-indexed `δ`-shadowing at `specBlockStart c M n + j` for `j ≤ c n`. -/
theorem forall_specPatternEntry_dist_lt_iff {X : Type*} [PseudoMetricSpace X] (f : X → X)
    (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ) (p : X) (δ : ℝ) :
    (∀ (i : ℕ) (y : X), specPatternEntry f z c M i = some y → dist (f^[i] p) y < δ) ↔
      (∀ n j : ℕ, j ≤ c n → dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ) := by
  constructor
  · intro h n j hj
    exact h (specBlockStart c M n + j) (f^[j] (z n)) (specPatternEntry_block f z c M hj)
  · intro h i y hy
    rcases nat_classify_specBlock c M i with ⟨n, h1, h2⟩ | ⟨n, h1, h2, _⟩
    · have hj : i - specBlockStart c M n ≤ c n := by omega
      have hi_eq : specBlockStart c M n + (i - specBlockStart c M n) = i := Nat.add_sub_of_le h1
      rw [← hi_eq] at hy ⊢
      rw [specPatternEntry_block f z c M hj] at hy
      injection hy with hy_eq
      rw [← hy_eq]
      exact h n (i - specBlockStart c M n) hj
    · rw [specPatternEntry_gap f z c M h1 h2] at hy
      cases hy

/-- Infinite specification pattern shadowing from a fixed gap witness `N`: for a surjective
dynamical system `(X, f)`, if `N` witnesses infinite orbit specification at scale `δ` and `M ≥ N`,
then for any sequences `z : ℕ → X` and `c : ℕ → ℕ` there exists `p : X` whose orbit is within
distance `< δ` of every non-`*` entry of `z_0, ..., f^{c_0}(z_0), (*)^M, z_1, ...` (with block
offsets `a (n + 1) = b n + 1 + M` via `Dynamics.specBlockStart` placing `M` consecutive
uncontrolled `*` entries between consecutive blocks while satisfying `b n + N ≤ a (n + 1)`). -/
theorem exists_orbit_shadow_specPattern_of_witness {X : Type*} [MetricSpace X]
    {f : X → X} [IsSurjectiveDynamicalSystem X f] {δ : ℝ} {N : ℕ}
    (hN : ∀ (x : ℕ → X) (a b : ℕ → ℕ), (∀ i : ℕ, a i ≤ b i) →
      (∀ i : ℕ, b i < a (i + 1) ∧ b i + N ≤ a (i + 1)) →
      ∃ p : X, ∀ (i j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ)
    (z : ℕ → X) (c : ℕ → ℕ) {M : ℕ} (hMN : N ≤ M) :
    ∃ p : X,
      (∀ n j : ℕ, j ≤ c n → dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ) ∧
      (∀ (i : ℕ) (y : X), specPatternEntry f z c M i = some y → dist (f^[i] p) y < δ) := by
  obtain ⟨p, hp⟩ :=
    shadow_pattern_of_infiniteOrbitSpec (IsSurjectiveDynamicalSystem.surjective f) hN z c M hMN
  exact ⟨p, hp, (forall_specPatternEntry_dist_lt_iff f z c M p δ).mpr hp⟩

/-- Infinite specification pattern shadowing extracted directly from
`Dynamics.HasInfiniteOrbitSpecification f` for a surjective dynamical system `(X, f)`. -/
theorem exists_orbit_shadow_specPattern {X : Type*} [MetricSpace X]
    {f : X → X} [IsSurjectiveDynamicalSystem X f]
    (hisp : HasInfiniteOrbitSpecification f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (z : ℕ → X) (c : ℕ → ℕ) (M : ℕ), N ≤ M →
      ∃ p : X,
        (∀ n j : ℕ, j ≤ c n → dist (f^[specBlockStart c M n + j] p) (f^[j] (z n)) < δ) ∧
        (∀ (i : ℕ) (y : X), specPatternEntry f z c M i = some y → dist (f^[i] p) y < δ) := by
  obtain ⟨N, hN_pos, hN⟩ := hasInfiniteOrbitSpecification_iff.mp hisp δ hδ
  exact ⟨N, hN_pos, fun z c _ hMN ↦ exists_orbit_shadow_specPattern_of_witness hN z c hMN⟩

/-- Start index of the `i`-th controlled block in a finite specification pattern with block upper
bounds `c : Fin k → ℕ` separated by `M`-step gaps `(*)^M`. -/
def finSpecBlockStart {k : ℕ} (c : Fin k → ℕ) (M : ℕ) (i : Fin k) : ℕ :=
  specBlockStart (fun m ↦ if hm : m < k then c ⟨m, hm⟩ else 0) M i.1

/-- Definitional unfolding of `Papers.arxiv_2305_16168.finSpecBlockStart`. -/
lemma finSpecBlockStart_def {k : ℕ} (c : Fin k → ℕ) (M : ℕ) (i : Fin k) :
    finSpecBlockStart c M i =
      specBlockStart (fun m ↦ if hm : m < k then c ⟨m, hm⟩ else 0) M i.1 := by
  rfl

/-- The initial block of `Papers.arxiv_2305_16168.finSpecBlockStart` starts at `0`. -/
@[simp, grind =]
lemma finSpecBlockStart_zero {k : ℕ} (hk : 0 < k) (c : Fin k → ℕ) (M : ℕ) :
    finSpecBlockStart c M ⟨0, hk⟩ = 0 := by
  rw [finSpecBlockStart_def, specBlockStart_zero]

/-- Recursive step formula for `Papers.arxiv_2305_16168.finSpecBlockStart`. -/
@[simp, grind =]
lemma finSpecBlockStart_succ {k : ℕ} (c : Fin k → ℕ) (M : ℕ) {i : ℕ} (hi : i + 1 < k) :
    finSpecBlockStart c M ⟨i + 1, hi⟩ =
      finSpecBlockStart c M ⟨i, Nat.lt_of_succ_lt hi⟩ +
        c ⟨i, Nat.lt_of_succ_lt hi⟩ + 1 + M := by
  have hi' : i < k := Nat.lt_of_succ_lt hi
  rw [finSpecBlockStart_def, finSpecBlockStart_def]
  dsimp only
  rw [specBlockStart_succ, dite_eq_left hi']

/-- Strict monotonicity of `Papers.arxiv_2305_16168.finSpecBlockStart`. -/
theorem finSpecBlockStart_strictMono {k : ℕ} (c : Fin k → ℕ) (M : ℕ) :
    StrictMono (finSpecBlockStart c M) := by
  intro _ _ hij
  exact (specBlockStart_strictMono _ M) hij

/-- Finite specification pattern shadowing from a fixed gap witness `N`: for a surjective
dynamical system `(X, f)`, if `N` witnesses finite orbit specification at scale `δ` and `M ≥ N`,
then any nonempty finite list of target points `z : Fin k → X` and durations `c : Fin k → ℕ` can
be `δ`-shadowed with `M`-step gaps `(*)^M`. -/
theorem exists_orbit_shadow_finSpecPattern_of_witness {X : Type*} [MetricSpace X]
    {f : X → X} [IsSurjectiveDynamicalSystem X f] {δ : ℝ} {N : ℕ}
    (hN : ∀ (k : ℕ), 0 < k → ∀ (x : Fin k → X) (a b : Fin k → ℕ),
      (∀ i : Fin k, a i ≤ b i) →
      (∀ (i : ℕ) (hi : i + 1 < k),
        b ⟨i, Nat.lt_of_succ_lt hi⟩ < a ⟨i + 1, hi⟩ ∧
          b ⟨i, Nat.lt_of_succ_lt hi⟩ + N ≤ a ⟨i + 1, hi⟩) →
      ∃ p : X, ∀ (i : Fin k) (j : ℕ), a i ≤ j → j ≤ b i → dist (f^[j] p) (f^[j] (x i)) < δ)
    {k : ℕ} (hk : 0 < k) (z : Fin k → X) (c : Fin k → ℕ) {M : ℕ} (hMN : N ≤ M) :
    ∃ p : X, ∀ (i : Fin k) (j : ℕ), j ≤ c i →
      dist (f^[finSpecBlockStart c M i + j] p) (f^[j] (z i)) < δ := by
  let a : Fin k → ℕ := finSpecBlockStart c M
  let b : Fin k → ℕ := fun i ↦ finSpecBlockStart c M i + c i
  choose x hx using fun i : Fin k ↦
    IsSurjectiveDynamicalSystem.surjective_iterate f (a i) (z i)
  obtain ⟨p, hp⟩ := hN k hk x a b (fun _ ↦ Nat.le_add_right _ _) fun i hi ↦ by
    dsimp only [a, b]
    rw [finSpecBlockStart_succ c M hi]
    exact ⟨by omega, by omega⟩
  refine ⟨p, fun i j hj ↦ ?_⟩
  have hstep := hp i (a i + j) (Nat.le_add_right _ _) (Nat.add_le_add_left hj _)
  have hiter : f^[a i + j] (x i) = f^[j] (z i) := by
    rw [add_comm, Function.iterate_add_apply, hx i]
  rwa [hiter] at hstep

/-- Finite specification pattern shadowing extracted directly from
`Dynamics.HasOrbitSpecification f` for a surjective dynamical system `(X, f)`. -/
theorem exists_orbit_shadow_finSpecPattern {X : Type*} [MetricSpace X]
    {f : X → X} [IsSurjectiveDynamicalSystem X f]
    (hsp : HasOrbitSpecification f) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∀ {k : ℕ}, 0 < k → ∀ (z : Fin k → X) (c : Fin k → ℕ) (M : ℕ), N ≤ M →
      ∃ p : X, ∀ (i : Fin k) (j : ℕ), j ≤ c i →
        dist (f^[finSpecBlockStart c M i + j] p) (f^[j] (z i)) < δ := by
  obtain ⟨N, hN_pos, hN⟩ := hasOrbitSpecification_iff.mp hsp δ hδ
  exact ⟨N, hN_pos, fun hk z c M hMN ↦
    exists_orbit_shadow_finSpecPattern_of_witness hN hk z c hMN⟩

end SpecPattern

/-! ### Local distance expansion and exponential orbit closeness -/

section ExpansivityImpliesCloseness

variable {X : Type*} [MetricSpace X] {f : X → X}

/-- Exponential initial-point distance bound under local distance expansion: if `f : X → X`
satisfies `Dynamics.IsLocallyExpandingWith f η lam` (`η > 0`, `lam > 1`) and
`dist (f^[i] p) (f^[i] q) < η` for all `i ≤ j`, then `dist p q < η * lam ^ (-(j : ℤ))` (including
the boundary case `p = q`, where `dist p q = 0 < η * lam ^ (-(j : ℤ))` without strict iterate
growth). -/
theorem dist_lt_mul_zpow_neg_of_isLocallyExpandingWith {η lam : ℝ}
    (hexp : IsLocallyExpandingWith f η lam) {p q : X} {j : ℕ}
    (hdist : ∀ i ≤ j, dist (f^[i] p) (f^[i] q) < η) :
    dist p q < η * lam ^ (-(j : ℤ)) :=
  hexp.dist_lt_of_forall_iterate_dist_lt hdist

/-- Sequential convergence from orbit closeness under local distance expansion: if `f : X → X`
satisfies `Dynamics.IsLocallyExpandingWith f η lam` and `dist (f^[i] p) (f^[i] (q n)) < η` for all
`i ≤ j n` with `j n → ∞`, then `q n → p`. -/
theorem tendsto_of_isLocallyExpandingWith {η lam : ℝ}
    (hexp : IsLocallyExpandingWith f η lam) {p : X} {q : ℕ → X} {j : ℕ → ℕ}
    (hdist : ∀ n : ℕ, ∀ i ≤ j n, dist (f^[i] p) (f^[i] (q n)) < η)
    (hj : Tendsto j atTop atTop) :
    Tendsto q atTop (𝓝 p) :=
  hexp.tendsto_of_forall_iterate_dist_lt hdist hj

/-- Symmetric-distance variant of `Papers.arxiv_2305_16168.tendsto_of_isLocallyExpandingWith` when
the sequence
term `f^[i] (q n)` appears on the left of `dist`. -/
theorem tendsto_of_isLocallyExpandingWith' {η lam : ℝ}
    (hexp : IsLocallyExpandingWith f η lam) {p : X} {q : ℕ → X} {j : ℕ → ℕ}
    (hdist : ∀ n : ℕ, ∀ i ≤ j n, dist (f^[i] (q n)) (f^[i] p) < η)
    (hj : Tendsto j atTop atTop) :
    Tendsto q atTop (𝓝 p) :=
  hexp.tendsto_of_forall_iterate_dist_lt
    (fun n i hi ↦ by rw [dist_comm]; exact hdist n i hi) hj

end ExpansivityImpliesCloseness

end Papers.arxiv_2305_16168
