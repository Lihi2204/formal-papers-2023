module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. M. Skriganov, "Discrepancies and their means", arXiv:2309.01547 (v1),
https://arxiv.org/abs/2309.01547v1. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Periodic Point Distributions on $\mathbb{R}^d$ and Residues on $\mathbb{T}^d$

This module formalizes $\mathbb{Z}^d$-periodic point sets $\mathcal{D} \subseteq \mathbb{R}^d$
with finitely many residues modulo $\mathbb{Z}^d$, together with their canonical identification
with finite subsets of the $d$-dimensional unit torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$
(`UnitAddTorus (Fin d)`), fundamental-domain representatives in $[0, 1)^d$, concrete lattice and
finite-point-set constructions, and translations $\mathcal{D} + Z$ on $\mathbb{R}^d$ and
$\mathbb{T}^d$.

## Main declarations

* `Papers.arxiv_2309_01547.intVecCast`: coordinatewise cast $\mathbb{Z}^d \to \mathbb{R}^d$.
* `Papers.arxiv_2309_01547.toUnitTorus`, `Papers.arxiv_2309_01547.fromUnitTorus`: additive
  quotient projection $\mathbb{R}^d \to \mathbb{T}^d$ and canonical lift
  $\mathbb{T}^d \to [0, 1)^d \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2309_01547.PeriodicPointSet`: structure of $\mathbb{Z}^d$-periodic subsets
  $\mathcal{D} \subseteq \mathbb{R}^d$ with finitely many residues
  $\mathcal{D} / \mathbb{Z}^d \subseteq \mathbb{T}^d$.
* `Papers.arxiv_2309_01547.PeriodicPointSet.residues`,
  `Papers.arxiv_2309_01547.PeriodicPointSet.ofFinsetTorus`,
  `Papers.arxiv_2309_01547.periodicPointSetEquivFinsetTorus`: finite residue set
  $\mathcal{D} / \mathbb{Z}^d$ and equivalence
  `PeriodicPointSet d ≃ Finset (UnitAddTorus (Fin d))`.
* `Papers.arxiv_2309_01547.PeriodicPointSet.unitCubeReps`: canonical representatives of
  $\mathcal{D} / \mathbb{Z}^d$ in $[0, 1)^d$.
* `Papers.arxiv_2309_01547.PeriodicPointSet.empty`,
  `Papers.arxiv_2309_01547.PeriodicPointSet.intLattice`,
  `Papers.arxiv_2309_01547.PeriodicPointSet.ofFinset`: empty distribution, integer lattice
  $\mathbb{Z}^d$, and periodic extension $S + \mathbb{Z}^d$ of a finite subset
  $S \subseteq \mathbb{R}^d$.
* `Papers.arxiv_2309_01547.PeriodicPointSet.torusShift`,
  `Papers.arxiv_2309_01547.PeriodicPointSet.shift`: translations $\mathcal{D} + w$
  ($w \in \mathbb{T}^d$) and $\mathcal{D} + Z$ ($Z \in \mathbb{R}^d$), together with range
  identities equating suprema over $\mathbb{T}^d$, $[0, 1]^d$, and $\mathbb{R}^d$.

## Source correspondence

* `arXiv:2309.01547v1` (`main.tex`, lines 286–294): $\mathbb{Z}^d$-periodic point distributions
  $\mathcal{D} \subseteq \mathbb{R}^d$ satisfying $\mathcal{D} + M = \mathcal{D}$ ($M \in
  \mathbb{Z}^d$) with a finite set of residues $\mathcal{D} / \mathbb{Z}^d \subseteq \mathbb{T}^d$,
  together with translated distributions $\mathcal{D} + Z$ used in lines 308–323.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2309_01547

/-! ### 1. Torus Projection and Fundamental-Domain $[0, 1)^d$ Lift -/

/-- Coordinatewise coercion $\mathbb{Z}^d \to \mathbb{R}^d$ sending
$m \mapsto (j \mapsto (m_j : \mathbb{R}))$. -/
def intVecCast {d : ℕ} (m : Fin d → ℤ) : Fin d → ℝ :=
  fun j ↦ (m j : ℝ)

/-- Definitional unfolding of `intVecCast`. -/
theorem intVecCast_def {d : ℕ} (m : Fin d → ℤ) :
    intVecCast m = fun j ↦ (m j : ℝ) := rfl

/-- Coordinate evaluation of `intVecCast`. -/
@[simp, grind =]
theorem intVecCast_apply {d : ℕ} (m : Fin d → ℤ) (j : Fin d) :
    intVecCast m j = (m j : ℝ) := rfl

/-- `intVecCast` maps the zero integer vector to $0 \in \mathbb{R}^d$. -/
@[simp]
theorem intVecCast_zero {d : ℕ} : intVecCast (0 : Fin d → ℤ) = 0 := by
  ext j; simp

/-- `intVecCast` preserves vector addition. -/
@[simp]
theorem intVecCast_add {d : ℕ} (m n : Fin d → ℤ) :
    intVecCast (m + n) = intVecCast m + intVecCast n := by
  ext j; simp

/-- `intVecCast` preserves vector negation. -/
@[simp]
theorem intVecCast_neg {d : ℕ} (m : Fin d → ℤ) :
    intVecCast (-m) = -intVecCast m := by
  ext j; simp

/-- `intVecCast` preserves vector subtraction. -/
@[simp]
theorem intVecCast_sub {d : ℕ} (m n : Fin d → ℤ) :
    intVecCast (m - n) = intVecCast m - intVecCast n := by
  ext j; simp

/-- Coordinatewise coercion `intVecCast` from $\mathbb{Z}^d$ to $\mathbb{R}^d$ is injective. -/
theorem intVecCast_injective {d : ℕ} : Function.Injective (@intVecCast d) := by
  intro m n h
  ext j
  exact Int.cast_injective (congrFun h j)

/-- Additive quotient projection $\mathbb{R}^d \to \mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$
sending $X \mapsto (j \mapsto (X_j : \mathrm{UnitAddCircle}))$. -/
def toUnitTorus {d : ℕ} : (Fin d → ℝ) →+ UnitAddTorus (Fin d) where
  toFun X j := (X j : UnitAddCircle)
  map_zero' := by ext j; simp
  map_add' X Y := by ext j; simp

/-- Definitional unfolding of `toUnitTorus`. -/
theorem toUnitTorus_def {d : ℕ} (X : Fin d → ℝ) :
    toUnitTorus X = fun j ↦ (X j : UnitAddCircle) := rfl

/-- Coordinatewise evaluation of `toUnitTorus`. -/
@[simp, grind =]
theorem toUnitTorus_apply {d : ℕ} (X : Fin d → ℝ) (j : Fin d) :
    toUnitTorus X j = (X j : UnitAddCircle) := rfl

/-- Canonical fundamental-domain lift $\mathbb{T}^d \to [0, 1)^d \subseteq \mathbb{R}^d$ defined
coordinatewise via `AddCircle.equivIco 1 0`. -/
noncomputable def fromUnitTorus {d : ℕ} (z : UnitAddTorus (Fin d)) : Fin d → ℝ :=
  fun j ↦ ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ)

/-- Definitional unfolding of `fromUnitTorus`. -/
theorem fromUnitTorus_def {d : ℕ} (z : UnitAddTorus (Fin d)) :
    fromUnitTorus z = fun j ↦ ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ) := rfl

/-- Coordinatewise evaluation of `fromUnitTorus` via `AddCircle.equivIco 1 0`. -/
@[grind =]
theorem fromUnitTorus_apply {d : ℕ} (z : UnitAddTorus (Fin d)) (j : Fin d) :
    fromUnitTorus z j = ((AddCircle.equivIco (1 : ℝ) 0 (z j)).1 : ℝ) := rfl

/-- Every coordinate of `fromUnitTorus z` is nonnegative. -/
theorem fromUnitTorus_nonneg {d : ℕ} (z : UnitAddTorus (Fin d)) (j : Fin d) :
    0 ≤ fromUnitTorus z j :=
  (AddCircle.equivIco (1 : ℝ) 0 (z j)).2.1

/-- Every coordinate of `fromUnitTorus z` is strictly less than $1$. -/
theorem fromUnitTorus_lt_one {d : ℕ} (z : UnitAddTorus (Fin d)) (j : Fin d) :
    fromUnitTorus z j < 1 := by
  simpa only [fromUnitTorus_apply, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 (z j)).2.2

/-- Every lifted point `fromUnitTorus z` lies in the unit cube $[0, 1]^d$. -/
theorem fromUnitTorus_mem_Icc {d : ℕ} (z : UnitAddTorus (Fin d)) :
    fromUnitTorus z ∈ Set.Icc (0 : Fin d → ℝ) 1 :=
  ⟨fun j ↦ fromUnitTorus_nonneg z j, fun j ↦ (fromUnitTorus_lt_one z j).le⟩

/-- Since `fromUnitTorus z` has coordinates in $[0, 1)$, taking fractional parts is the
identity. -/
@[simp, grind =]
theorem fract_fromUnitTorus {d : ℕ} (z : UnitAddTorus (Fin d)) (j : Fin d) :
    Int.fract (fromUnitTorus z j) = fromUnitTorus z j :=
  Int.fract_eq_self.mpr ⟨fromUnitTorus_nonneg z j, fromUnitTorus_lt_one z j⟩

/-- `toUnitTorus` is a left inverse to `fromUnitTorus` on $\mathbb{T}^d$. -/
@[simp, grind =]
theorem toUnitTorus_fromUnitTorus {d : ℕ} (z : UnitAddTorus (Fin d)) :
    toUnitTorus (fromUnitTorus z) = z := by
  ext j
  exact AddCircle.coe_equivIco

/-- The fundamental-domain lift `fromUnitTorus` is injective. -/
theorem fromUnitTorus_injective {d : ℕ} : Function.Injective (@fromUnitTorus d) :=
  Function.LeftInverse.injective toUnitTorus_fromUnitTorus

/-- `fromUnitTorus` maps $0 \in \mathbb{T}^d$ to $0 \in \mathbb{R}^d$. -/
@[simp]
theorem fromUnitTorus_zero {d : ℕ} : fromUnitTorus (0 : UnitAddTorus (Fin d)) = 0 := by
  ext j
  have h0 : (0 : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := ⟨le_rfl, by norm_num⟩
  simpa only [fromUnitTorus_apply, Pi.zero_apply, AddCircle.coe_zero] using
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) h0

private lemma coe_intCast_unitAddCircle (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨m, by simp⟩

/-- Every integer lattice vector projects to $0 \in \mathbb{T}^d$. -/
@[simp]
theorem toUnitTorus_intVecCast {d : ℕ} (m : Fin d → ℤ) :
    toUnitTorus (intVecCast m) = 0 := by
  ext j
  exact coe_intCast_unitAddCircle (m j)

/-- `toUnitTorus` is invariant under adding integer lattice vectors. -/
@[simp]
theorem toUnitTorus_add_intVecCast {d : ℕ} (X : Fin d → ℝ) (m : Fin d → ℤ) :
    toUnitTorus (X + intVecCast m) = toUnitTorus X := by
  rw [map_add, toUnitTorus_intVecCast, add_zero]

/-- `toUnitTorus` is invariant under subtracting integer lattice vectors. -/
@[simp]
theorem toUnitTorus_sub_intVecCast {d : ℕ} (X : Fin d → ℝ) (m : Fin d → ℤ) :
    toUnitTorus (X - intVecCast m) = toUnitTorus X := by
  rw [map_sub, toUnitTorus_intVecCast, sub_zero]

/-- Projecting $X \in \mathbb{R}^d$ to $\mathbb{T}^d$ and lifting back to $[0, 1)^d$ computes
coordinatewise fractional parts. -/
@[simp, grind =]
theorem fromUnitTorus_toUnitTorus {d : ℕ} (X : Fin d → ℝ) :
    fromUnitTorus (toUnitTorus X) = fun j ↦ Int.fract (X j) := by
  have hX : X = (fun j ↦ Int.fract (X j)) + intVecCast (fun j ↦ ⌊X j⌋) := by
    ext j
    exact (Int.fract_add_floor (X j)).symm
  conv_lhs => rw [hX, toUnitTorus_add_intVecCast]
  ext j
  have hmem : Int.fract (X j) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨Int.fract_nonneg (X j), by simpa only [zero_add] using Int.fract_lt_one (X j)⟩
  simpa only [fromUnitTorus_apply, toUnitTorus_apply] using
    AddCircle.equivIco_coe_of_mem (p := (1 : ℝ)) (a := 0) hmem

/-- Two vectors in $\mathbb{R}^d$ project to the same residue in $\mathbb{T}^d$ if and only if they
have equal coordinatewise fractional parts. -/
theorem toUnitTorus_eq_iff_fract_eq {d : ℕ} {X Y : Fin d → ℝ} :
    toUnitTorus X = toUnitTorus Y ↔ ∀ j, Int.fract (X j) = Int.fract (Y j) := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have h' := congrFun (congrArg fromUnitTorus h) j
    simpa only [fromUnitTorus_toUnitTorus] using h'
  · have hX : X = (fun j ↦ Int.fract (X j)) + intVecCast (fun j ↦ ⌊X j⌋) :=
      funext fun j ↦ (Int.fract_add_floor (X j)).symm
    have hY : Y = (fun j ↦ Int.fract (Y j)) + intVecCast (fun j ↦ ⌊Y j⌋) :=
      funext fun j ↦ (Int.fract_add_floor (Y j)).symm
    rw [hX, hY, toUnitTorus_add_intVecCast, toUnitTorus_add_intVecCast, funext h]

/-- Two vectors in $\mathbb{R}^d$ project to the same residue in $\mathbb{T}^d$ if and only if
their difference lies in the integer lattice $\mathbb{Z}^d$. -/
theorem toUnitTorus_eq_iff_exists_int {d : ℕ} {X Y : Fin d → ℝ} :
    toUnitTorus X = toUnitTorus Y ↔ ∃ m : Fin d → ℤ, X = Y + intVecCast m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ by rw [hm, toUnitTorus_add_intVecCast]⟩
  rw [toUnitTorus_eq_iff_fract_eq] at h
  refine ⟨fun j ↦ ⌊X j⌋ - ⌊Y j⌋, funext fun j ↦ ?_⟩
  have hXj := Int.fract_add_floor (X j)
  have hYj := Int.fract_add_floor (Y j)
  have hj := h j
  simp only [Pi.add_apply, intVecCast_apply, Int.cast_sub]
  linarith

/-! ### 2. Periodic Point Sets and Equivalence with Finite Subsets of $\mathbb{T}^d$ -/

/-- A $\mathbb{Z}^d$-periodic point distribution $\mathcal{D} \subseteq \mathbb{R}^d$ satisfying
$\mathcal{D} + M = \mathcal{D}$ for all $M \in \mathbb{Z}^d$ and having finitely many residues
modulo $\mathbb{Z}^d$ in $\mathbb{T}^d$. -/
structure PeriodicPointSet (d : ℕ) where
  /-- Underlying $\mathbb{Z}^d$-periodic subset $\mathcal{D} \subseteq \mathbb{R}^d$. -/
  carrier : Set (Fin d → ℝ)
  /-- Invariance under integer-lattice translations $X \mapsto X + M$ ($M \in \mathbb{Z}^d$). -/
  add_intVecCast_mem' :
    ∀ ⦃X : Fin d → ℝ⦄, X ∈ carrier → ∀ m : Fin d → ℤ, X + intVecCast m ∈ carrier
  /-- Finiteness of the set of residues $\mathcal{D} / \mathbb{Z}^d$ in
  $\mathbb{T}^d = \mathrm{UnitAddTorus}\,(\mathrm{Fin}\,d)$. -/
  finite_residues' : (toUnitTorus '' carrier).Finite

/-- Membership and coercion of `PeriodicPointSet d` to `Set (Fin d → ℝ)`. -/
instance instSetLikePeriodicPointSet (d : ℕ) : SetLike (PeriodicPointSet d) (Fin d → ℝ) where
  coe := PeriodicPointSet.carrier
  coe_injective D₁ D₂ h := by cases D₁; cases D₂; congr

namespace PeriodicPointSet

/-- Membership in `D.carrier` coincides with `SetLike` membership in `D`. -/
@[simp]
theorem mem_carrier {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ} :
    X ∈ D.carrier ↔ X ∈ D := Iff.rfl

/-- Membership in a constructed `PeriodicPointSet` reduces to membership in its carrier set. -/
@[simp]
theorem mem_mk {d : ℕ} {c : Set (Fin d → ℝ)} {X : Fin d → ℝ} (h₁ h₂) :
    X ∈ (⟨c, h₁, h₂⟩ : PeriodicPointSet d) ↔ X ∈ c := Iff.rfl

/-- Coercion to `Set (Fin d → ℝ)` of a constructed `PeriodicPointSet`. -/
@[simp, norm_cast]
theorem coe_mk {d : ℕ} (c : Set (Fin d → ℝ)) (h₁ h₂) :
    ((⟨c, h₁, h₂⟩ : PeriodicPointSet d) : Set (Fin d → ℝ)) = c := rfl

/-- Two periodic point sets coincide if and only if they contain the same points of
$\mathbb{R}^d$. -/
@[ext]
theorem ext {d : ℕ} {D₁ D₂ : PeriodicPointSet d} (h : ∀ X, X ∈ D₁ ↔ X ∈ D₂) : D₁ = D₂ :=
  SetLike.ext h

/-- A periodic point set is invariant under adding integer vectors $m \in \mathbb{Z}^d$. -/
theorem add_intVecCast_mem {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ}
    (hX : X ∈ D) (m : Fin d → ℤ) : X + intVecCast m ∈ D :=
  D.add_intVecCast_mem' hX m

/-- A periodic point set is invariant under subtracting integer vectors $m \in \mathbb{Z}^d$. -/
theorem sub_intVecCast_mem {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ}
    (hX : X ∈ D) (m : Fin d → ℤ) : X - intVecCast m ∈ D := by
  simpa only [sub_eq_add_neg, ← intVecCast_neg] using D.add_intVecCast_mem hX (-m)

/-- Membership in `D` is invariant under adding integer vectors $m \in \mathbb{Z}^d$. -/
@[simp]
theorem add_intVecCast_mem_iff {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ}
    {m : Fin d → ℤ} : X + intVecCast m ∈ D ↔ X ∈ D :=
  ⟨fun h ↦ by simpa only [add_sub_cancel_right] using D.sub_intVecCast_mem h m,
    fun h ↦ D.add_intVecCast_mem h m⟩

/-- Membership in `D` is invariant under subtracting integer vectors $m \in \mathbb{Z}^d$. -/
@[simp]
theorem sub_intVecCast_mem_iff {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ}
    {m : Fin d → ℤ} : X - intVecCast m ∈ D ↔ X ∈ D :=
  ⟨fun h ↦ by simpa only [sub_add_cancel] using D.add_intVecCast_mem h m,
    fun h ↦ D.sub_intVecCast_mem h m⟩

/-- Points in $\mathbb{R}^d$ with the same torus projection have identical membership in any
periodic point set. -/
theorem mem_iff_of_toUnitTorus_eq {d : ℕ} {D : PeriodicPointSet d} {X Y : Fin d → ℝ}
    (h : toUnitTorus X = toUnitTorus Y) : X ∈ D ↔ Y ∈ D := by
  obtain ⟨m, rfl⟩ := toUnitTorus_eq_iff_exists_int.mp h
  exact add_intVecCast_mem_iff

/-- Membership in $\mathcal{D}$ is equivalent to sharing a torus residue with some point of
$\mathcal{D}$. -/
theorem mem_iff_toUnitTorus_eq {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ} :
    X ∈ D ↔ ∃ Y ∈ D, toUnitTorus X = toUnitTorus Y :=
  ⟨fun hX ↦ ⟨X, hX, rfl⟩, fun ⟨_, hY, hXY⟩ ↦ (D.mem_iff_of_toUnitTorus_eq hXY).mpr hY⟩

/-- Membership of $X \in \mathbb{R}^d$ in $\mathcal{D}$ depends only on its coordinatewise
fractional part $\{X\} \in [0, 1)^d$. -/
theorem mem_iff_fract_mem {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ} :
    X ∈ D ↔ (fun j ↦ Int.fract (X j)) ∈ D :=
  D.mem_iff_of_toUnitTorus_eq
    (toUnitTorus_eq_iff_fract_eq.mpr fun j ↦ (Int.fract_fract (X j)).symm)

/-- Set-level periodicity identity $\mathcal{D} + M = \mathcal{D}$ for every
$M \in \mathbb{Z}^d$. -/
theorem set_add_intVecCast_eq {d : ℕ} (D : PeriodicPointSet d) (m : Fin d → ℤ) :
    (· + intVecCast m) '' (D : Set (Fin d → ℝ)) = D := by
  ext X
  simp only [Set.mem_image, SetLike.mem_coe]
  exact ⟨fun ⟨Y, hY, hYX⟩ ↦ hYX ▸ D.add_intVecCast_mem hY m,
    fun hX ↦ ⟨X - intVecCast m, D.sub_intVecCast_mem hX m,
      sub_add_cancel X (intVecCast m)⟩⟩

/-- The finite set of torus residues $\mathcal{D} / \mathbb{Z}^d \subseteq \mathbb{T}^d$. -/
noncomputable def residues {d : ℕ} (D : PeriodicPointSet d) : Finset (UnitAddTorus (Fin d)) :=
  D.finite_residues'.toFinset

/-- Definitional unfolding of `PeriodicPointSet.residues`. -/
theorem residues_def {d : ℕ} (D : PeriodicPointSet d) :
    D.residues = D.finite_residues'.toFinset := rfl

/-- A torus element $z \in \mathbb{T}^d$ belongs to `D.residues` if and only if its canonical lift
`fromUnitTorus z` lies in `D`. -/
@[simp low, grind =]
theorem mem_residues_iff {d : ℕ} {D : PeriodicPointSet d} {z : UnitAddTorus (Fin d)} :
    z ∈ D.residues ↔ fromUnitTorus z ∈ D := by
  rw [residues_def, Set.Finite.mem_toFinset, Set.mem_image]
  refine ⟨fun ⟨X, hX, hXz⟩ ↦ ?_, fun hz ↦ ⟨fromUnitTorus z, hz, toUnitTorus_fromUnitTorus z⟩⟩
  exact (D.mem_iff_of_toUnitTorus_eq ((toUnitTorus_fromUnitTorus z).trans hXz.symm)).mpr hX

/-- The torus projection `toUnitTorus X` belongs to `D.residues` if and only if
$X \in \mathcal{D}$. -/
@[simp, grind =]
theorem toUnitTorus_mem_residues_iff {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ} :
    toUnitTorus X ∈ D.residues ↔ X ∈ D := by
  rw [mem_residues_iff, fromUnitTorus_toUnitTorus, ← D.mem_iff_fract_mem]

/-- Periodic point set $\mathcal{D} \subseteq \mathbb{R}^d$ lifting a finite set of torus residues
$S \subseteq \mathbb{T}^d$, with carrier $\{X \in \mathbb{R}^d \mid \pi(X) \in S\}$. -/
def ofFinsetTorus {d : ℕ} (S : Finset (UnitAddTorus (Fin d))) : PeriodicPointSet d where
  carrier := {X | toUnitTorus X ∈ S}
  add_intVecCast_mem' _ hX m := by
    simpa only [Set.mem_ofPred_eq, toUnitTorus_add_intVecCast] using hX
  finite_residues' := S.finite_toSet.subset (by rintro _ ⟨X, hX, rfl⟩; exact hX)

/-- Underlying carrier set of `ofFinsetTorus S`. -/
theorem ofFinsetTorus_def {d : ℕ} (S : Finset (UnitAddTorus (Fin d))) :
    ((ofFinsetTorus S : PeriodicPointSet d) : Set (Fin d → ℝ)) = {X | toUnitTorus X ∈ S} := rfl

/-- Membership in `ofFinsetTorus S` reduces to membership of `toUnitTorus X` in $S$. -/
@[simp, grind =]
theorem mem_ofFinsetTorus_iff {d : ℕ} {S : Finset (UnitAddTorus (Fin d))} {X : Fin d → ℝ} :
    X ∈ ofFinsetTorus S ↔ toUnitTorus X ∈ S := Iff.rfl

/-- The residue set of `ofFinsetTorus S` recovers $S$. -/
@[simp]
theorem residues_ofFinsetTorus {d : ℕ} (S : Finset (UnitAddTorus (Fin d))) :
    (ofFinsetTorus S).residues = S := by
  ext z
  rw [mem_residues_iff, mem_ofFinsetTorus_iff, toUnitTorus_fromUnitTorus]

/-- Lifting `D.residues` back to $\mathbb{R}^d$ recovers `D`. -/
@[simp]
theorem ofFinsetTorus_residues {d : ℕ} (D : PeriodicPointSet d) :
    ofFinsetTorus D.residues = D := by
  ext X
  rw [mem_ofFinsetTorus_iff, toUnitTorus_mem_residues_iff]

/-- Finite set of fundamental-domain representatives $\mathcal{D} \cap [0, 1)^d$ obtained by
lifting `D.residues` along `fromUnitTorus`. -/
noncomputable def unitCubeReps {d : ℕ} (D : PeriodicPointSet d) : Finset (Fin d → ℝ) :=
  D.residues.map ⟨fromUnitTorus, fromUnitTorus_injective⟩

/-- Definitional unfolding of `PeriodicPointSet.unitCubeReps`. -/
theorem unitCubeReps_def {d : ℕ} (D : PeriodicPointSet d) :
    D.unitCubeReps = D.residues.map ⟨fromUnitTorus, fromUnitTorus_injective⟩ := rfl

/-- `D.unitCubeReps` has the same cardinality as `D.residues`. -/
@[simp]
theorem card_unitCubeReps {d : ℕ} (D : PeriodicPointSet d) :
    D.unitCubeReps.card = D.residues.card :=
  Finset.card_map _

/-- A vector $X \in \mathbb{R}^d$ belongs to `D.unitCubeReps` if and only if $X \in \mathcal{D}$
and $X \in [0, 1)^d$. -/
@[simp, grind =]
theorem mem_unitCubeReps_iff {d : ℕ} {D : PeriodicPointSet d} {X : Fin d → ℝ} :
    X ∈ D.unitCubeReps ↔ X ∈ D ∧ ∀ j, 0 ≤ X j ∧ X j < 1 := by
  rw [unitCubeReps_def, Finset.mem_map]
  refine ⟨fun ⟨z, hz, hzX⟩ ↦ ?_, fun ⟨hX, h01⟩ ↦ ?_⟩
  · subst hzX
    exact ⟨mem_residues_iff.mp hz, fun j ↦ ⟨fromUnitTorus_nonneg z j, fromUnitTorus_lt_one z j⟩⟩
  · refine ⟨toUnitTorus X, toUnitTorus_mem_residues_iff.mpr hX, ?_⟩
    simp only [Function.Embedding.coeFn_mk, fromUnitTorus_toUnitTorus]
    ext j
    exact Int.fract_eq_self.mpr (h01 j)

/-- Summation over the torus residues $\mathcal{D} / \mathbb{Z}^d$ equals summation over the
fundamental-domain representatives $\mathcal{D} \cap [0, 1)^d$. -/
theorem sum_residues_eq_sum_unitCubeReps {d : ℕ} (D : PeriodicPointSet d)
    (g : UnitAddTorus (Fin d) → ℝ) :
    ∑ z ∈ D.residues, g z = ∑ X ∈ D.unitCubeReps, g (toUnitTorus X) := by
  rw [unitCubeReps_def, Finset.sum_map]
  exact Finset.sum_congr rfl fun z _ ↦ by
    simp only [Function.Embedding.coeFn_mk, toUnitTorus_fromUnitTorus]

end PeriodicPointSet

/-- Canonical bijection between $\mathbb{Z}^d$-periodic point sets $\mathcal{D} \subseteq
\mathbb{R}^d$ with finitely many residues and finite subsets of the torus $\mathbb{T}^d$. -/
noncomputable def periodicPointSetEquivFinsetTorus (d : ℕ) :
    PeriodicPointSet d ≃ Finset (UnitAddTorus (Fin d)) where
  toFun := PeriodicPointSet.residues
  invFun := PeriodicPointSet.ofFinsetTorus
  left_inv := PeriodicPointSet.ofFinsetTorus_residues
  right_inv := PeriodicPointSet.residues_ofFinsetTorus

/-- Forward evaluation of `periodicPointSetEquivFinsetTorus` is `PeriodicPointSet.residues`. -/
@[simp, grind =]
theorem periodicPointSetEquivFinsetTorus_apply {d : ℕ} (D : PeriodicPointSet d) :
    periodicPointSetEquivFinsetTorus d D = D.residues := rfl

/-- Inverse evaluation of `periodicPointSetEquivFinsetTorus` is `PeriodicPointSet.ofFinsetTorus`. -/
@[simp, grind =]
theorem periodicPointSetEquivFinsetTorus_symm_apply {d : ℕ}
    (S : Finset (UnitAddTorus (Fin d))) :
    (periodicPointSetEquivFinsetTorus d).symm S = PeriodicPointSet.ofFinsetTorus S := rfl

/-! ### 3. Concrete Instantiations and Translations $\mathcal{D} + Z$ -/

namespace PeriodicPointSet

/-- The empty periodic point set $\emptyset \subseteq \mathbb{R}^d$. -/
def empty (d : ℕ) : PeriodicPointSet d where
  carrier := ∅
  add_intVecCast_mem' := by simp
  finite_residues' := by simp

/-- Empty-collection notation $\emptyset$ for `PeriodicPointSet d`. -/
instance instEmptyCollection (d : ℕ) : EmptyCollection (PeriodicPointSet d) := ⟨empty d⟩

/-- `PeriodicPointSet d` is inhabited by the empty point set. -/
instance instInhabited (d : ℕ) : Inhabited (PeriodicPointSet d) := ⟨∅⟩

/-- `PeriodicPointSet.empty d` coincides with `(∅ : PeriodicPointSet d)`. -/
theorem empty_def (d : ℕ) : empty d = (∅ : PeriodicPointSet d) := rfl

/-- Coercing `(∅ : PeriodicPointSet d)` to `Set (Fin d → ℝ)` gives `∅`. -/
@[simp, norm_cast]
theorem coe_empty (d : ℕ) : ((∅ : PeriodicPointSet d) : Set (Fin d → ℝ)) = ∅ := rfl

/-- No point belongs to `(∅ : PeriodicPointSet d)`. -/
@[simp]
theorem notMem_empty {d : ℕ} (X : Fin d → ℝ) : X ∉ (∅ : PeriodicPointSet d) := id

/-- The residue set of `(∅ : PeriodicPointSet d)` is empty. -/
@[simp]
theorem residues_empty_collection (d : ℕ) : (∅ : PeriodicPointSet d).residues = ∅ := by
  ext z; simp [mem_residues_iff]

/-- The residue set of `PeriodicPointSet.empty d` is empty. -/
@[simp]
theorem residues_empty (d : ℕ) : (empty d).residues = ∅ :=
  residues_empty_collection d

/-- The fundamental-domain representative set of `(∅ : PeriodicPointSet d)` is empty. -/
@[simp]
theorem unitCubeReps_empty_collection (d : ℕ) : (∅ : PeriodicPointSet d).unitCubeReps = ∅ := by
  rw [unitCubeReps_def, residues_empty_collection, Finset.map_empty]

/-- The fundamental-domain representative set of `PeriodicPointSet.empty d` is empty. -/
@[simp]
theorem unitCubeReps_empty (d : ℕ) : (empty d).unitCubeReps = ∅ :=
  unitCubeReps_empty_collection d

/-- The integer lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$ viewed as a periodic point set with
unique residue $0 \in \mathbb{T}^d$. -/
def intLattice (d : ℕ) : PeriodicPointSet d where
  carrier := Set.range intVecCast
  add_intVecCast_mem' := by
    rintro _ ⟨n, rfl⟩ m
    exact ⟨n + m, intVecCast_add n m⟩
  finite_residues' := by
    refine (Set.finite_singleton (0 : UnitAddTorus (Fin d))).subset ?_
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    simp

/-- Underlying subset of `PeriodicPointSet.intLattice d` in $\mathbb{R}^d$. -/
theorem intLattice_def (d : ℕ) :
    ((intLattice d : PeriodicPointSet d) : Set (Fin d → ℝ)) = Set.range intVecCast := rfl

/-- Membership of $X \in \mathbb{R}^d$ in `intLattice d` means $X \in \mathbb{Z}^d$. -/
@[simp, grind =]
theorem mem_intLattice_iff {d : ℕ} {X : Fin d → ℝ} :
    X ∈ intLattice d ↔ ∃ m : Fin d → ℤ, intVecCast m = X := Iff.rfl

/-- The residue finset of `intLattice d` in $\mathbb{T}^d$ is the singleton $\{0\}$. -/
@[simp]
theorem residues_intLattice (d : ℕ) : (intLattice d).residues = {0} := by
  ext z
  rw [mem_residues_iff, mem_intLattice_iff, Finset.mem_singleton]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hz ↦ ⟨0, by rw [hz, fromUnitTorus_zero, intVecCast_zero]⟩⟩
  simpa only [toUnitTorus_fromUnitTorus, toUnitTorus_intVecCast] using
    congrArg toUnitTorus hm.symm

/-- The integer lattice $\mathbb{Z}^d$ has residue cardinality $1$ on $\mathbb{T}^d$. -/
theorem card_residues_intLattice (d : ℕ) : (intLattice d).residues.card = 1 := by
  simp

/-- The fundamental-domain representative finset of `intLattice d` in $[0, 1)^d$ is $\{0\}$. -/
@[simp]
theorem unitCubeReps_intLattice (d : ℕ) : (intLattice d).unitCubeReps = {0} := by
  rw [unitCubeReps_def, residues_intLattice, Finset.map_singleton, Function.Embedding.coeFn_mk,
    fromUnitTorus_zero]

/-- Periodic extension $S + \mathbb{Z}^d$ of a finite point set $S \subseteq \mathbb{R}^d$. -/
noncomputable def ofFinset {d : ℕ} (S : Finset (Fin d → ℝ)) : PeriodicPointSet d :=
  ofFinsetTorus (by classical exact S.image toUnitTorus)

/-- Unfolding of `ofFinset S` as `ofFinsetTorus (S.image toUnitTorus)`. -/
theorem ofFinset_def {d : ℕ} (S : Finset (Fin d → ℝ))
    [DecidableEq (UnitAddTorus (Fin d))] :
    ofFinset S = ofFinsetTorus (S.image toUnitTorus) := by
  unfold ofFinset
  congr!

/-- Membership in `ofFinset S` means belonging to $S + \mathbb{Z}^d$. -/
@[simp, grind =]
theorem mem_ofFinset_iff {d : ℕ} {S : Finset (Fin d → ℝ)} {X : Fin d → ℝ} :
    X ∈ ofFinset S ↔ ∃ s ∈ S, ∃ m : Fin d → ℤ, X = s + intVecCast m := by
  classical
  rw [ofFinset_def, mem_ofFinsetTorus_iff, Finset.mem_image]
  refine ⟨fun ⟨s, hs, hsX⟩ ↦ ?_, fun ⟨s, hs, m, hX⟩ ↦ ⟨s, hs, ?_⟩⟩
  · obtain ⟨m, hm⟩ := toUnitTorus_eq_iff_exists_int.mp hsX.symm
    exact ⟨s, hs, m, hm⟩
  · rw [hX, toUnitTorus_add_intVecCast]

/-- The residue finset of `ofFinset S` is the image of $S$ under `toUnitTorus`. -/
@[simp]
theorem residues_ofFinset {d : ℕ} (S : Finset (Fin d → ℝ))
    [DecidableEq (UnitAddTorus (Fin d))] :
    (ofFinset S).residues = S.image toUnitTorus := by
  rw [ofFinset_def, residues_ofFinsetTorus]

/-- When `toUnitTorus` is injective on $S$, the residue count of `ofFinset S` equals $|S|$. -/
theorem card_residues_ofFinset_eq_of_injOn {d : ℕ} {S : Finset (Fin d → ℝ)}
    (hS : Set.InjOn toUnitTorus (S : Set (Fin d → ℝ))) :
    (ofFinset S).residues.card = S.card := by
  classical
  rw [residues_ofFinset, Finset.card_image_of_injOn hS]

/-- Translation $\mathcal{D} + w$ of a periodic point set by a torus element $w \in \mathbb{T}^d$,
with carrier $\{X \in \mathbb{R}^d \mid \pi(X) - w \in \mathcal{D} / \mathbb{Z}^d\}$. -/
noncomputable def torusShift {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) : PeriodicPointSet d where
  carrier := {X | toUnitTorus X - w ∈ D.residues}
  add_intVecCast_mem' _ hX m := by
    simpa only [Set.mem_ofPred_eq, toUnitTorus_add_intVecCast] using hX
  finite_residues' := by
    refine ((D.residues.map (Equiv.addRight w).toEmbedding) :
      Set (UnitAddTorus (Fin d))).toFinite.subset ?_
    rintro _ ⟨X, hX, rfl⟩
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
    exact ⟨toUnitTorus X - w, hX, sub_add_cancel (toUnitTorus X) w⟩

/-- Underlying subset of `D.torusShift w` in $\mathbb{R}^d$. -/
theorem torusShift_def {d : ℕ} (D : PeriodicPointSet d) (w : UnitAddTorus (Fin d)) :
    ((D.torusShift w : PeriodicPointSet d) : Set (Fin d → ℝ)) =
      {X | toUnitTorus X - w ∈ D.residues} := rfl

/-- Membership of $X \in \mathbb{R}^d$ in `D.torusShift w`. -/
@[simp, grind =]
theorem mem_torusShift_iff {d : ℕ} {D : PeriodicPointSet d} {w : UnitAddTorus (Fin d)}
    {X : Fin d → ℝ} :
    X ∈ D.torusShift w ↔ toUnitTorus X - w ∈ D.residues := Iff.rfl

/-- Membership of $z \in \mathbb{T}^d$ in the residue finset `(D.torusShift w).residues`. -/
@[simp, grind =]
theorem mem_residues_torusShift_iff {d : ℕ} {D : PeriodicPointSet d}
    {z w : UnitAddTorus (Fin d)} :
    z ∈ (D.torusShift w).residues ↔ z - w ∈ D.residues := by
  rw [mem_residues_iff, mem_torusShift_iff, toUnitTorus_fromUnitTorus]

/-- The residue finset of `D.torusShift w` is the translation of `D.residues` by $w$ in
$\mathbb{T}^d$. -/
theorem residues_torusShift_eq_map {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) :
    (D.torusShift w).residues = D.residues.map (Equiv.addRight w).toEmbedding := by
  ext z
  simp only [mem_residues_torusShift_iff, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.coe_addRight]
  exact ⟨fun h ↦ ⟨z - w, h, sub_add_cancel z w⟩,
    fun ⟨u, hu, huz⟩ ↦ huz ▸ (add_sub_cancel_right u w).symm ▸ hu⟩

/-- Translating `D` by $0 \in \mathbb{T}^d$ leaves `D` unchanged. -/
@[simp]
theorem torusShift_zero {d : ℕ} (D : PeriodicPointSet d) :
    D.torusShift 0 = D := by
  ext X
  rw [mem_torusShift_iff, sub_zero, toUnitTorus_mem_residues_iff]

/-- Compatibility of `torusShift` with addition in $\mathbb{T}^d$. -/
theorem torusShift_add {d : ℕ} (D : PeriodicPointSet d) (w₁ w₂ : UnitAddTorus (Fin d)) :
    D.torusShift (w₁ + w₂) = (D.torusShift w₁).torusShift w₂ := by
  ext X
  rw [mem_torusShift_iff, mem_torusShift_iff, mem_residues_torusShift_iff, sub_sub, add_comm]

/-- Torus translation preserves the residue count $|\mathcal{D} / \mathbb{Z}^d|$. -/
@[simp]
theorem card_residues_torusShift {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) :
    (D.torusShift w).residues.card = D.residues.card := by
  rw [residues_torusShift_eq_map, Finset.card_map]

/-- Reindexing a sum over the residues of $\mathcal{D} + w$ to a sum over the residues of
$\mathcal{D}$. -/
theorem sum_residues_torusShift {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) (g : UnitAddTorus (Fin d) → ℝ) :
    ∑ z ∈ (D.torusShift w).residues, g z = ∑ z ∈ D.residues, g (z + w) := by
  rw [residues_torusShift_eq_map, Finset.sum_map]
  rfl

/-- Translation $\mathcal{D} + Z$ of a periodic point set $\mathcal{D} \subseteq \mathbb{R}^d$ by a
vector $Z \in \mathbb{R}^d$. -/
noncomputable def shift {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ) : PeriodicPointSet d :=
  D.torusShift (toUnitTorus Z)

/-- Definitional unfolding of `PeriodicPointSet.shift` via `torusShift`. -/
theorem shift_def {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    D.shift Z = D.torusShift (toUnitTorus Z) := rfl

/-- Membership of $X \in \mathbb{R}^d$ in `D.shift Z` means $X - Z \in \mathcal{D}$. -/
@[simp, grind =]
theorem mem_shift_iff {d : ℕ} {D : PeriodicPointSet d} {Z X : Fin d → ℝ} :
    X ∈ D.shift Z ↔ X - Z ∈ D := by
  rw [shift_def, mem_torusShift_iff, ← map_sub, toUnitTorus_mem_residues_iff]

/-- Membership of $z \in \mathbb{T}^d$ in `(D.shift Z).residues`. -/
@[simp, grind =]
theorem mem_residues_shift_iff {d : ℕ} {D : PeriodicPointSet d} {Z : Fin d → ℝ}
    {z : UnitAddTorus (Fin d)} :
    z ∈ (D.shift Z).residues ↔ z - toUnitTorus Z ∈ D.residues :=
  mem_residues_torusShift_iff

/-- The underlying subset of `D.shift Z` in $\mathbb{R}^d$ is the Minkowskian translate
$\{X + Z \mid X \in \mathcal{D}\}$. -/
theorem coe_shift_eq_image {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    ((D.shift Z : PeriodicPointSet d) : Set (Fin d → ℝ)) =
      (· + Z) '' (D : Set (Fin d → ℝ)) := by
  ext X
  simp only [SetLike.mem_coe, mem_shift_iff, Set.mem_image]
  exact ⟨fun h ↦ ⟨X - Z, h, sub_add_cancel X Z⟩,
    fun ⟨Y, hY, hYX⟩ ↦ by rwa [← hYX, add_sub_cancel_right]⟩

/-- Translating `D` by $0 \in \mathbb{R}^d$ leaves `D` unchanged. -/
@[simp]
theorem shift_zero {d : ℕ} (D : PeriodicPointSet d) :
    D.shift 0 = D := by
  rw [shift_def, map_zero, torusShift_zero]

/-- Compatibility of `shift` with vector addition in $\mathbb{R}^d$. -/
theorem shift_add {d : ℕ} (D : PeriodicPointSet d) (Z₁ Z₂ : Fin d → ℝ) :
    D.shift (Z₁ + Z₂) = (D.shift Z₁).shift Z₂ := by
  rw [shift_def, map_add, torusShift_add, ← shift_def, ← shift_def]

/-- Translating `D` by an integer vector $m \in \mathbb{Z}^d$ leaves `D` unchanged. -/
@[simp]
theorem shift_intVecCast {d : ℕ} (D : PeriodicPointSet d) (m : Fin d → ℤ) :
    D.shift (intVecCast m) = D := by
  rw [shift_def, toUnitTorus_intVecCast, torusShift_zero]

/-- Translating `D` in $\mathbb{R}^d$ by `fromUnitTorus w` agrees with `D.torusShift w`. -/
@[simp]
theorem torusShift_fromUnitTorus {d : ℕ} (D : PeriodicPointSet d)
    (w : UnitAddTorus (Fin d)) :
    D.shift (fromUnitTorus w) = D.torusShift w := by
  rw [shift_def, toUnitTorus_fromUnitTorus]

/-- Vector translation preserves the residue count $|\mathcal{D} / \mathbb{Z}^d|$. -/
@[simp]
theorem card_residues_shift {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ) :
    (D.shift Z).residues.card = D.residues.card := by
  rw [shift_def, card_residues_torusShift]

/-- Reindexing a sum over the residues of $\mathcal{D} + Z$ to a sum over the residues of
$\mathcal{D}$. -/
theorem sum_residues_shift {d : ℕ} (D : PeriodicPointSet d) (Z : Fin d → ℝ)
    (g : UnitAddTorus (Fin d) → ℝ) :
    ∑ z ∈ (D.shift Z).residues, g z = ∑ z ∈ D.residues, g (z + toUnitTorus Z) :=
  sum_residues_torusShift D (toUnitTorus Z) g

/-- The range of $w \mapsto F(\mathcal{D} + w)$ over $w \in \mathbb{T}^d$ coincides with the image
of $Z \mapsto F(\mathcal{D} + Z)$ over the unit cube $\mathbb{K}^d = [0, 1]^d$. -/
theorem range_torusShift_eq_image_Icc {d : ℕ} (D : PeriodicPointSet d)
    (F : PeriodicPointSet d → ℝ) :
    Set.range (fun w : UnitAddTorus (Fin d) ↦ F (D.torusShift w)) =
      (fun Z : Fin d → ℝ ↦ F (D.shift Z)) '' Set.Icc (0 : Fin d → ℝ) 1 := by
  ext y
  simp only [Set.mem_range, Set.mem_image]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fromUnitTorus w, fromUnitTorus_mem_Icc w, ?_⟩,
    fun ⟨Z, _, hZ⟩ ↦ ⟨toUnitTorus Z, hZ⟩⟩
  rwa [torusShift_fromUnitTorus]

/-- The range of $w \mapsto F(\mathcal{D} + w)$ over $w \in \mathbb{T}^d$ coincides with the range
of $Z \mapsto F(\mathcal{D} + Z)$ over $Z \in \mathbb{R}^d$. -/
theorem range_torusShift_eq_range_shift {d : ℕ} (D : PeriodicPointSet d)
    (F : PeriodicPointSet d → ℝ) :
    Set.range (fun w : UnitAddTorus (Fin d) ↦ F (D.torusShift w)) =
      Set.range (fun Z : Fin d → ℝ ↦ F (D.shift Z)) := by
  ext y
  simp only [Set.mem_range]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨fromUnitTorus w, ?_⟩, fun ⟨Z, hZ⟩ ↦ ⟨toUnitTorus Z, hZ⟩⟩
  rwa [torusShift_fromUnitTorus]

end PeriodicPointSet

end Papers.arxiv_2309_01547
