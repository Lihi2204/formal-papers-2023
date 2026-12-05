module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dafa Li, "Simplifying the axiomatization
   for the ordered affine geometry via a theorem prover", arXiv:2301.11206,
   https://arxiv.org/abs/2301.11206v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Affine.OrderedAffine.PlaneModel
public import Papers.arxiv_2301_11206.Defs

/-!
# Geometric Realization of Directed-Line Axioms in Ordered Affine Spaces

This module realizes Jan von Plato's (1998) directed-line axioms and geometric constructions from
`arXiv:2301.11206v1` together with Dafa Li's simplified axiom system `IsSimplifiedDirectedAxioms`
on Mathlib's `Module.Ray` and the canonical `OrderedAffineGeometry.DirectedAffineLine` carrier
from `PaperLib.Geometry.OrderedAffine.PlaneModel`, proved under standard Lean axioms.

## Main declarations

- **Module-ray direction model** (`Module.Ray R M`): `axiomI5_ray`, `axiomI6_ray`, `axiomSym_ray`,
  `axiomI7_ray`, `axiomI8_ray`, `isSimplifiedDirectedAxioms_ray`, `isVonPlatoDirected_ray`, and
  `con_ray_iff_linearIndependent`.
- **Canonical directed affine lines** (`OrderedAffineGeometry.DirectedAffineLine k V P`):
  `axiomSym_directedAffineLine`, `isSimplifiedDirectedAxioms_directedAffineLine`, and recalls of the
  axiomatic and dimensional characterizations (`isVonPlatoDirected_directedAffineLine_recall`,
  `con_directedAffineLine_iff_existsUnique_mem_recall`, `not_con_of_finrank_le_one_recall`,
  `exists_con_and_disjoint_of_three_le_finrank_recall`).
- **Von Plato's geometric constructions**: `parLine`, `joinLine`, and `interPt`, with incidence,
  direction, reversal, parallelism, and uniqueness APIs.
- **Concrete Euclidean plane witnesses**: `isSimplifiedDirectedAxioms_euclideanPlane`,
  `interPt_xAxisLine_yAxisLine`, and `euclideanPlane_simplified_and_convergence`.

## Source correspondence (`main.tex`, `arXiv:2301.11206v1`)

- Section 1, lines 65–68 (`Undir`, `rev`, `par`, `ln`, `pt`): `DirectedAffineLine.Undir`,
  `DirectedAffineLine.rev`, `parLine`, `joinLine`, `interPt`.
- Section 2, eqs. (1)–(5) (`I.5`–`I.8`, `Con`): `axiomI5_ray`–`axiomI8_ray`,
  `isVonPlatoDirected_ray`, `isVonPlatoDirected_directedAffineLine_recall`,
  `con_directedAffineLine_iff_existsUnique_mem_recall`.
- Section 3, eq. (10) and Theorem 3 (`SYM`): `axiomSym_ray`, `isSimplifiedDirectedAxioms_ray`,
  `axiomSym_directedAffineLine`, `isSimplifiedDirectedAxioms_directedAffineLine`,
  `isSimplifiedDirectedAxioms_euclideanPlane`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11206

open PaperLib.OrderedAffineGeometry
open scoped Affine

/-! ### 1. Module-ray direction model (`Module.Ray R M`) -/

section ModuleRayPartialOrder

variable {R M : Type*} [CommRing R] [PartialOrder R] [IsStrictOrderedRing R]
variable [AddCommGroup M] [Module R M]

/-- Ray inequality `(· ≠ ·)` on `Module.Ray R M` satisfies `AxiomI5` (irreflexivity). -/
theorem axiomI5_ray : AxiomI5 (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) :=
  axiomI5_iff.mpr fun _ h ↦ h rfl

/-- Ray inequality `(· ≠ ·)` on `Module.Ray R M` satisfies `AxiomI6` (cotransitivity). -/
theorem axiomI6_ray : AxiomI6 (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) := by
  refine axiomI6_iff.mpr fun r₁ r₂ h₁₂ r₃ ↦ ?_
  rcases eq_or_ne r₁ r₃ with rfl | h₁₃
  · exact Or.inr h₁₂.symm
  · exact Or.inl h₁₃

/-- Ray inequality `(· ≠ ·)` and negation `Neg.neg` on `Module.Ray R M` satisfy `AxiomSym`. -/
theorem axiomSym_ray : AxiomSym (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg := by
  refine axiomSym_iff.mpr fun r₁ r₂ h h' ↦ h ?_
  rw [h', neg_neg]

/-- Ray inequality `(· ≠ ·)` and negation `Neg.neg` on `Module.Ray R M` satisfy `AxiomI7`. -/
theorem axiomI7_ray : AxiomI7 (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg :=
  axiomI7_of_axiomI5_axiomI6_axiomSym axiomI5_ray axiomI6_ray axiomSym_ray

end ModuleRayPartialOrder

section ModuleRayLinearOrder

variable {R M : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
variable [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M]

/-- Over a linearly ordered commutative ring `R` and torsion-free `R`-module `M`, ray inequality
`(· ≠ ·)` and negation `Neg.neg` on `Module.Ray R M` satisfy `AxiomI8`. -/
theorem axiomI8_ray : AxiomI8 (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg := by
  refine axiomI8_iff.mpr fun r₁ r₂ ↦ ?_
  rcases eq_or_ne r₁ r₂ with rfl | h₁₂
  · exact Or.inr r₁.ne_neg_self
  · exact Or.inl h₁₂

/-- Over a linearly ordered commutative ring `R` and torsion-free `R`-module `M`, `Module.Ray R M`
equipped with `(· ≠ ·)` and `Neg.neg` satisfies Dafa Li's simplified directed-line axioms
`IsSimplifiedDirectedAxioms`. -/
theorem isSimplifiedDirectedAxioms_ray :
    IsSimplifiedDirectedAxioms (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg :=
  isSimplifiedDirectedAxioms_iff.mpr ⟨axiomI5_ray, axiomI6_ray, axiomI8_ray, axiomSym_ray⟩

/-- Over a linearly ordered commutative ring `R` and torsion-free `R`-module `M`, `Module.Ray R M`
equipped with `(· ≠ ·)` and `Neg.neg` satisfies von Plato's directed-line axioms
`IsVonPlatoDirected`. -/
theorem isVonPlatoDirected_ray :
    IsVonPlatoDirected (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg :=
  isVonPlatoDirected_iff.mpr ⟨axiomI5_ray, axiomI6_ray, axiomI7_ray, axiomI8_ray⟩

/-- Two rays generated by nonzero vectors `u, v : M` over a linearly ordered commutative ring `R`
in a torsion-free module `M` are convergent with respect to `(· ≠ ·)` and `Neg.neg` if and only if
`u` and `v` are `R`-linearly independent. -/
theorem con_ray_iff_linearIndependent {u v : M} (hu : u ≠ 0) (hv : v ≠ 0) :
    Con (fun r₁ r₂ : Module.Ray R M ↦ r₁ ≠ r₂) Neg.neg
      (rayOfNeZero R u hu) (rayOfNeZero R v hv) ↔ LinearIndependent R ![u, v] := by
  rw [con_iff, neg_rayOfNeZero, Ne, ray_eq_iff, Ne, ray_eq_iff, ← not_or,
    sameRay_or_sameRay_neg_iff_not_linearIndependent, not_not]

end ModuleRayLinearOrder

/-! ### 2. Simplified directed-line axioms and dimensional recalls on `DirectedAffineLine` -/

section DirectedAffineAxioms

variable {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
variable [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Canonical `OrderedAffineGeometry.DirectedAffineLine k V P` satisfies `AxiomSym`. -/
theorem axiomSym_directedAffineLine :
    AxiomSym (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev := by
  refine axiomSym_iff.mpr fun l₁ l₂ h ↦ ?_
  rw [DirectedAffineLine.undir_iff, DirectedAffineLine.rev_ray] at h ⊢
  exact axiomSym_iff.mp axiomSym_ray l₁.ray l₂.ray h

/-- Canonical `OrderedAffineGeometry.DirectedAffineLine k V P` satisfies Dafa Li's simplified
directed-line axiom set `IsSimplifiedDirectedAxioms`. -/
theorem isSimplifiedDirectedAxioms_directedAffineLine :
    IsSimplifiedDirectedAxioms
      (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev :=
  isSimplifiedDirectedAxioms_iff.mpr
    ⟨axiomI5_directedAffineLine k V P, axiomI6_directedAffineLine k V P,
      axiomI8_directedAffineLine k V P, axiomSym_directedAffineLine⟩

/-- Recall of `OrderedAffineGeometry.isVonPlatoDirected_directedAffineLine`. -/
theorem isVonPlatoDirected_directedAffineLine_recall :
    IsVonPlatoDirected
      (DirectedAffineLine.Undir (k := k) (V := V) (P := P)) DirectedAffineLine.rev :=
  PaperLib.OrderedAffineGeometry.isVonPlatoDirected_directedAffineLine k V P

/-- Recall of `OrderedAffineGeometry.con_directedAffineLine_iff_existsUnique_mem`. -/
theorem con_directedAffineLine_iff_existsUnique_mem_recall
    (hdim : Module.finrank k V = 2) (l₁ l₂ : DirectedAffineLine k V P) :
    Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ↔
      ∃! p : P, p ∈ l₁.subspace ∧ p ∈ l₂.subspace :=
  PaperLib.OrderedAffineGeometry.con_directedAffineLine_iff_existsUnique_mem hdim l₁ l₂

/-- Recall of `OrderedAffineGeometry.not_con_of_finrank_le_one`. -/
theorem not_con_of_finrank_le_one_recall [Module.Finite k V]
    (hdim : Module.finrank k V ≤ 1) (l₁ l₂ : DirectedAffineLine k V P) :
    ¬ Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ :=
  PaperLib.OrderedAffineGeometry.not_con_of_finrank_le_one hdim l₁ l₂

/-- Recall of `OrderedAffineGeometry.exists_con_and_disjoint_of_three_le_finrank`. -/
theorem exists_con_and_disjoint_of_three_le_finrank_recall
    (hdim : 3 ≤ Module.finrank k V) :
    ∃ l₁ l₂ : DirectedAffineLine k V P,
      Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂ ∧
        Disjoint (l₁.subspace : Set P) l₂.subspace :=
  PaperLib.OrderedAffineGeometry.exists_con_and_disjoint_of_three_le_finrank hdim

end DirectedAffineAxioms

/-! ### 3. Von Plato's geometric constructions (`parLine`, `joinLine`, `interPt`) -/

section GeometricConstructions

variable {k V P : Type*} [Field k] [LinearOrder k] [IsStrictOrderedRing k]
variable [AddCommGroup V] [Module k V] [AddTorsor V P]

/-- Von Plato's parallel construction `par(l, a)`: the directed affine line through `a : P`
carrying the same orientation ray as `l`. -/
def parLine (l : DirectedAffineLine k V P) (a : P) : DirectedAffineLine k V P where
  subspace := AffineSubspace.mk' a (raySpan k l.ray)
  ray := l.ray
  direction_eq := AffineSubspace.direction_mk' a _

@[simp]
theorem parLine_subspace (l : DirectedAffineLine k V P) (a : P) :
    (parLine l a).subspace = AffineSubspace.mk' a (raySpan k l.ray) :=
  (rfl)

@[simp, grind =]
theorem parLine_ray (l : DirectedAffineLine k V P) (a : P) :
    (parLine l a).ray = l.ray :=
  (rfl)

/-- Any point `a` lies on the parallel line `parLine l a` through `a`. -/
theorem mem_parLine_self (l : DirectedAffineLine k V P) (a : P) :
    a ∈ (parLine l a).subspace :=
  AffineSubspace.self_mem_mk' a _

/-- `parLine l a` is equally directed (`Dir`) with `l`. -/
theorem dir_parLine (l : DirectedAffineLine k V P) (a : P) :
    Dir DirectedAffineLine.Undir l (parLine l a) :=
  dir_directedAffineLine_iff.mpr rfl

/-- Taking the parallel to `l` through any point `a ∈ l.subspace` recovers `l`. -/
theorem parLine_eq_self_of_mem {l : DirectedAffineLine k V P} {a : P}
    (ha : a ∈ l.subspace) : parLine l a = l := by
  refine DirectedAffineLine.ext ?_ rfl
  rw [parLine_subspace, ← l.direction_eq]
  exact AffineSubspace.mk'_eq ha

@[simp]
theorem rev_parLine (l : DirectedAffineLine k V P) (a : P) :
    (parLine l a).rev = parLine l.rev a := by
  refine DirectedAffineLine.ext ?_ ?_
  · rw [DirectedAffineLine.rev_subspace, parLine_subspace, parLine_subspace,
      DirectedAffineLine.rev_ray, raySpan_neg]
  · rw [DirectedAffineLine.rev_ray, parLine_ray, parLine_ray, DirectedAffineLine.rev_ray]

/-- The underlying affine subspace of `parLine l a` is parallel (`∥`) to `l.subspace`. -/
theorem subspace_parLine_parallel (l : DirectedAffineLine k V P) (a : P) :
    (parLine l a).subspace ∥ l.subspace := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot, parLine_subspace,
    AffineSubspace.direction_mk', l.direction_eq]
  exact ⟨rfl, iff_of_false
    ((AffineSubspace.nonempty_iff_ne_bot _).mp (AffineSubspace.mk'_nonempty a _))
    ((AffineSubspace.nonempty_iff_ne_bot _).mp l.nonempty_subspace)⟩

/-- Characterization of `parLine l a` as the unique directed affine line passing through `a` and
equally directed with `l`. -/
theorem eq_parLine_iff {l m : DirectedAffineLine k V P} {a : P} :
    m = parLine l a ↔ a ∈ m.subspace ∧ Dir DirectedAffineLine.Undir l m := by
  refine ⟨?_, fun ⟨ha, hdir⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨mem_parLine_self l a, dir_parLine l a⟩
  · have hray : l.ray = m.ray := dir_directedAffineLine_iff.mp hdir
    refine DirectedAffineLine.ext ?_ hray.symm
    rw [parLine_subspace, hray, ← m.direction_eq]
    exact (AffineSubspace.mk'_eq ha).symm

/-- Existence and uniqueness of the equally directed parallel line through `a : P`. -/
theorem existsUnique_mem_and_dir (l : DirectedAffineLine k V P) (a : P) :
    ∃! m : DirectedAffineLine k V P, a ∈ m.subspace ∧ Dir DirectedAffineLine.Undir l m :=
  ⟨parLine l a, ⟨mem_parLine_self l a, dir_parLine l a⟩, fun _ hm ↦ eq_parLine_iff.mpr hm⟩

/-- Von Plato's joining-line construction `ln(a, b)` for distinct points `a ≠ b` in `P`, oriented
from `a` toward `b`. -/
def joinLine {a b : P} (hab : a ≠ b) : DirectedAffineLine k V P where
  subspace := line[k, a, b]
  ray := rayOfNeZero k (b -ᵥ a) (vsub_ne_zero.2 hab.symm)
  direction_eq := by
    rw [direction_affineSpan, vectorSpan_pair_rev, raySpan_rayOfNeZero]

@[simp]
theorem joinLine_subspace {a b : P} (hab : a ≠ b) :
    (joinLine (k := k) hab).subspace = line[k, a, b] :=
  (rfl)

@[simp, grind =]
theorem joinLine_ray {a b : P} (hab : a ≠ b) :
    (joinLine (k := k) hab).ray = rayOfNeZero k (b -ᵥ a) (vsub_ne_zero.2 hab.symm) :=
  (rfl)

/-- The initial point `a` lies on the joining line `joinLine hab`. -/
theorem left_mem_joinLine {a b : P} (hab : a ≠ b) :
    a ∈ (joinLine (k := k) hab).subspace :=
  left_mem_affineSpan_pair k a b

/-- The terminal point `b` lies on the joining line `joinLine hab`. -/
theorem right_mem_joinLine {a b : P} (hab : a ≠ b) :
    b ∈ (joinLine (k := k) hab).subspace :=
  right_mem_affineSpan_pair k a b

/-- Reversing `joinLine hab` yields `joinLine hab.symm`. -/
@[simp]
theorem rev_joinLine {a b : P} (hab : a ≠ b) :
    (joinLine (k := k) hab).rev = joinLine (k := k) hab.symm := by
  ext
  · rw [DirectedAffineLine.rev_subspace, joinLine_subspace, joinLine_subspace,
      AffineSubspace.affineSpan_pair_comm]
  · rw [DirectedAffineLine.rev_ray, joinLine_ray, joinLine_ray, neg_rayOfNeZero]
    simp only [neg_vsub_eq_vsub_rev]

/-- Von Plato's intersection-point construction `pt(l₁, l₂)` for convergent directed affine lines
`l₁` and `l₂` in any two-dimensional affine space over a linearly ordered field `k`. -/
noncomputable def interPt (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) : P :=
  ((con_directedAffineLine_iff_existsUnique_mem hdim l₁ l₂).mp h).choose

@[simp]
theorem interPt_mem_left (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) :
    interPt hdim h ∈ l₁.subspace :=
  ((con_directedAffineLine_iff_existsUnique_mem hdim l₁ l₂).mp h).choose_spec.1.1

@[simp]
theorem interPt_mem_right (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) :
    interPt hdim h ∈ l₂.subspace :=
  ((con_directedAffineLine_iff_existsUnique_mem hdim l₁ l₂).mp h).choose_spec.1.2

/-- Uniqueness of `interPt`: any point lying on both convergent lines `l₁` and `l₂` equals
`interPt hdim h`. -/
theorem eq_interPt_of_mem (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂)
    {x : P} (hx₁ : x ∈ l₁.subspace) (hx₂ : x ∈ l₂.subspace) :
    x = interPt hdim h :=
  ((con_directedAffineLine_iff_existsUnique_mem hdim l₁ l₂).mp h).choose_spec.2 x ⟨hx₁, hx₂⟩

theorem interPt_eq_iff (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) {x : P} :
    interPt hdim h = x ↔ x ∈ l₁.subspace ∧ x ∈ l₂.subspace :=
  ⟨fun hx ↦ hx ▸ ⟨interPt_mem_left hdim h, interPt_mem_right hdim h⟩,
    fun ⟨hx₁, hx₂⟩ ↦ (eq_interPt_of_mem hdim h hx₁ hx₂).symm⟩

/-- Symmetry of the intersection point `interPt` under swapping `l₁` and `l₂`. -/
theorem interPt_symm (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) :
    interPt hdim (con_symm_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
      (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h) = interPt hdim h := by
  let h' := con_symm_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
    (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h
  exact eq_interPt_of_mem hdim h (interPt_mem_right hdim h') (interPt_mem_left hdim h')

/-- Reversing the first line preserves the intersection point `interPt`. -/
theorem interPt_rev_left (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) :
    interPt hdim (con_rev_left_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
      (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h) = interPt hdim h := by
  let h' := con_rev_left_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
    (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h
  exact eq_interPt_of_mem hdim h (DirectedAffineLine.rev_subspace l₁ ▸ interPt_mem_left hdim h')
    (interPt_mem_right hdim h')

/-- Reversing the second line preserves the intersection point `interPt`. -/
theorem interPt_rev_right (hdim : Module.finrank k V = 2)
    {l₁ l₂ : DirectedAffineLine k V P}
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev l₁ l₂) :
    interPt hdim (con_rev_right_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
      (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h) = interPt hdim h := by
  let h' := con_rev_right_of_axiomI5_axiomI6_axiomSym (axiomI5_directedAffineLine k V P)
    (axiomI6_directedAffineLine k V P) axiomSym_directedAffineLine h
  exact eq_interPt_of_mem hdim h (interPt_mem_left hdim h')
    (DirectedAffineLine.rev_subspace l₂ ▸ interPt_mem_right hdim h')

/-- Compatibility between `joinLine` and `interPt`: two convergent joining lines sharing initial
point `a` intersect at `a`. -/
@[simp]
theorem interPt_joinLine_left (hdim : Module.finrank k V = 2)
    {a b c : P} (hab : a ≠ b) (hac : a ≠ c)
    (h : Con DirectedAffineLine.Undir DirectedAffineLine.rev
      (joinLine (k := k) hab) (joinLine (k := k) hac)) :
    interPt hdim h = a :=
  (eq_interPt_of_mem hdim h (left_mem_joinLine hab) (left_mem_joinLine hac)).symm

end GeometricConstructions

/-! ### 4. Concrete Euclidean plane witness -/

section EuclideanPlaneWitness

/-- Directed affine lines in the Euclidean plane `ℝ²` satisfy Dafa Li's simplified directed-line
axioms `IsSimplifiedDirectedAxioms`. -/
theorem isSimplifiedDirectedAxioms_euclideanPlane :
    IsSimplifiedDirectedAxioms
      (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
        (P := EuclideanSpace ℝ (Fin 2)))
      DirectedAffineLine.rev :=
  isSimplifiedDirectedAxioms_iff_isVonPlatoDirected.mpr isVonPlatoDirected_euclideanPlane

/-- The canonical coordinate axes `xAxisLine` and `yAxisLine` intersect at `0`. -/
@[simp]
theorem interPt_xAxisLine_yAxisLine :
    interPt (finrank_euclideanSpace_fin (𝕜 := ℝ)) con_xAxisLine_yAxisLine = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) ∩ yAxisLine.subspace := by
    rw [inter_xAxisLine_yAxisLine_eq_singleton_zero]
    exact Set.mem_singleton 0
  exact (eq_interPt_of_mem (finrank_euclideanSpace_fin (𝕜 := ℝ))
    con_xAxisLine_yAxisLine h0.1 h0.2).symm

/-- Combined Euclidean plane witness bundling the simplified and von Plato axiom systems,
convergence and intersection of `xAxisLine` and `yAxisLine` at `0`, equal direction and
disjointness with `shiftedXAxisLine`, and opposite direction with `revXAxisLine`. -/
theorem euclideanPlane_simplified_and_convergence :
    IsSimplifiedDirectedAxioms
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      IsVonPlatoDirected
        (DirectedAffineLine.Undir (k := ℝ) (V := EuclideanSpace ℝ (Fin 2))
          (P := EuclideanSpace ℝ (Fin 2)))
        DirectedAffineLine.rev ∧
      Con DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine yAxisLine ∧
      interPt (finrank_euclideanSpace_fin (𝕜 := ℝ)) con_xAxisLine_yAxisLine = 0 ∧
      Dir DirectedAffineLine.Undir xAxisLine shiftedXAxisLine ∧
      Opp DirectedAffineLine.Undir DirectedAffineLine.rev xAxisLine revXAxisLine ∧
      Disjoint (xAxisLine.subspace : Set (EuclideanSpace ℝ (Fin 2))) shiftedXAxisLine.subspace :=
  ⟨isSimplifiedDirectedAxioms_euclideanPlane,
    isVonPlatoDirected_euclideanPlane,
    con_xAxisLine_yAxisLine,
    interPt_xAxisLine_yAxisLine,
    dir_xAxisLine_shiftedXAxisLine,
    opp_xAxisLine_revXAxisLine,
    disjoint_xAxisLine_shiftedXAxisLine⟩

end EuclideanPlaneWitness

end Papers.arxiv_2301_11206
