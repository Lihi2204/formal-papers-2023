module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ignacio García-García, Daniel
   Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio, "Some properties of affine
   $\mathcal C$-semigroups", arXiv:2305.05044, https://arxiv.org/abs/2305.05044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Basic
public import PaperLib.Algebra.AffineMonoid.Gordan
public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.WellFoundedSet

/-!
# Preliminaries on Integer Cones, Affine $\mathcal{C}$-Semigroups, and Monomial Orders

This module formalizes Section 1 of García-García, Marín-Aragón, Sánchez-Loureiro, and
Vigneron-Tenorio (*Some properties of affine $\mathcal{C}$-semigroups*, `arXiv:2305.05044`):
integer cones in $\mathbb{N}^p$, affine $\mathcal{C}$-semigroups, gaps, genus, fundamental gaps,
pseudo-Frobenius elements, type, special gaps, relative partial orders $\le_L$, monomial orders
(including nonsingular integer matrix orderings), the Frobenius vector $F(S)$, and Lemma 1
($g(S) \le t(S) n(S)$).

## Main declarations

- `IsIntegerCone`, `IsCSemigroup`, `IsCSemigroup.fg`, `IsCSemigroup.isAffineAddMonoid`,
  `IsCSemigroup.cone_eq_hull`: finitely generated rational-cone lattice submonoids and
  $\mathcal{C}$-semigroups in `Fin p → ℕ`.
- `minGens`: the canonical minimal generating set $\Lambda_S$ of a finitely generated submonoid
  `S ≤ (Fin p → ℕ)`, together with `removeMinGen` and `insertSpecialGap`.
- `gapSet`, `gaps`, `genus`, `fundamentalGapSet`, `fundamentalGaps`, `pseudoFrobeniusSet`,
  `pseudoFrobenius`, `type`, `specialGapSet`, `specialGaps`: gap invariants of a
  $\mathcal{C}$-semigroup.
- `relLe`, `maximalsRelLe`: the cone/semigroup partial order $\mathbf{x} \le_L \mathbf{y}$ and
  its maximal elements.
- `ordSyn`, `matrixMonomialOrder`, `HasFiniteInitialSegments`, `IsFrobeniusVector`,
  `frobeniusVector`, `belowFrobeniusSet`: monomial orders on `Fin p → ℕ`, Frobenius vectors,
  and initial segments $\mathcal{N}(S)$.
- `genus_le_type_mul_encard`, `genus_le_type_mul`: Lemma 1 ($g(S) \le t(S) n(S)$).
-/

namespace Papers.arxiv_2305_05044

@[expose] public section

/-! ### Integer cones and affine $\mathcal{C}$-semigroups -/

/-- Canonical embedding of `Fin p → ℕ` into `Fin p → ℚ`. -/
def natToRatVec (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional unfolding of `natToRatVec`. -/
lemma natToRatVec_apply (p : ℕ) (x : Fin p → ℕ) (i : Fin p) :
    natToRatVec p x i = (x i : ℚ) :=
  rfl

/-- `natToRatVec p` is injective. -/
lemma natToRatVec_injective (p : ℕ) : Function.Injective (natToRatVec p) := by
  intro x y hxy
  ext i
  exact Nat.cast_injective (congr_fun hxy i)

/-- Coordinatewise subtraction on `Fin p → ℕ` (used only when `y ≤ x`). -/
def natVecSub {p : ℕ} (x y : Fin p → ℕ) : Fin p → ℕ :=
  fun i ↦ x i - y i

/-- Definitional unfolding of `natVecSub`. -/
lemma natVecSub_apply {p : ℕ} (x y : Fin p → ℕ) (i : Fin p) :
    natVecSub x y i = x i - y i :=
  rfl

/-- Adding `y` to `natVecSub x y` recovers `x` whenever `y + z = x`. -/
lemma add_natVecSub_of_add_eq {p : ℕ} {x y z : Fin p → ℕ} (h : y + z = x) :
    y + natVecSub x y = x := by
  ext i
  have hi : y i + z i = x i := congr_fun h i
  simp only [Pi.add_apply, natVecSub_apply]
  omega

/-- If `y + z = x`, then `natVecSub x y = z`. -/
lemma natVecSub_eq_of_add_eq {p : ℕ} {x y z : Fin p → ℕ} (h : y + z = x) :
    natVecSub x y = z := by
  apply add_left_cancel (a := y)
  rw [add_natVecSub_of_add_eq h, h]

/-- An integer cone `C ⊆ ℕ^p` is the lattice-point submonoid of a finitely generated pointed
rational cone in `ℚ^p`. -/
def IsIntegerCone {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∃ K : PointedCone ℚ (Fin p → ℚ), K.FG ∧ C = K.latticePoints (natToRatVec p)

/-- Definitional unfolding of `IsIntegerCone`. -/
lemma isIntegerCone_iff {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    IsIntegerCone C ↔
      ∃ K : PointedCone ℚ (Fin p → ℚ), K.FG ∧ C = K.latticePoints (natToRatVec p) :=
  Iff.rfl

/-- Every integer cone is finitely generated as an additive submonoid. -/
theorem IsIntegerCone.fg {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C) :
    C.FG := by
  obtain ⟨K, hK, rfl⟩ := hC
  exact Submodule.FG.fg_latticePoints hK (natToRatVec p)

/-- Every integer cone is an affine additive monoid. -/
theorem IsIntegerCone.isAffineAddMonoid {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) : IsAffineAddMonoid C := by
  obtain ⟨K, hK, rfl⟩ := hC
  exact Submodule.FG.isAffineAddMonoid_latticePoints hK (natToRatVec p)

/-- Positive natural multiples belong to an integer cone iff the base vector does. -/
theorem IsIntegerCone.nsmul_mem_iff {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) {n : ℕ} (hn : 0 < n) (x : Fin p → ℕ) :
    n • x ∈ C ↔ x ∈ C := by
  obtain ⟨K, -, rfl⟩ := hC
  exact K.nsmul_mem_latticePoints_iff (natToRatVec p) hn x

/-- The lattice points of the rational cone generated by any finite set form an integer cone. -/
theorem isIntegerCone_hull_finset {p : ℕ} (B : Finset (Fin p → ℚ)) :
    IsIntegerCone ((PointedCone.hull ℚ (B : Set (Fin p → ℚ))).latticePoints (natToRatVec p)) :=
  ⟨PointedCone.hull ℚ (B : Set (Fin p → ℚ)), Submodule.fg_span B.finite_toSet, rfl⟩

/-- The full orthant `ℕ^p` is an integer cone. -/
theorem isIntegerCone_top (p : ℕ) : IsIntegerCone (⊤ : AddSubmonoid (Fin p → ℕ)) := by
  refine ⟨⊤, Module.Finite.fg_top, ?_⟩
  ext x
  simp

/-- Every integer cone equals the lattice points of the `ℚ`-cone spanned by its own elements. -/
theorem IsIntegerCone.eq_hull_self {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) :
    C = (PointedCone.hull ℚ (natToRatVec p '' (C : Set (Fin p → ℕ)))).latticePoints
      (natToRatVec p) := by
  obtain ⟨K, -, rfl⟩ := hC
  ext x
  simp only [PointedCone.mem_latticePoints]
  refine ⟨fun hx ↦ PointedCone.subset_hull ⟨x, PointedCone.mem_latticePoints.mpr hx, rfl⟩,
    fun hx ↦ ?_⟩
  have hle : PointedCone.hull ℚ
      (natToRatVec p '' ((K.latticePoints (natToRatVec p) : Set (Fin p → ℕ)))) ≤ K := by
    rw [PointedCone.hull, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact PointedCone.mem_latticePoints.mp hy
  exact hle hx

/-- A `C`-semigroup is a submonoid `S ≤ C` of an integer cone `C` whose complement `C \ S` is
finite. -/
structure IsCSemigroup {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Prop where
  /-- The ambient submonoid `C` is a finitely generated integer cone. -/
  cone : IsIntegerCone C
  /-- `S` is contained in `C`. -/
  le : S ≤ C
  /-- The gap set `C \ S` is finite. -/
  finite_gaps : ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite

/-- Unfolding equivalence for `IsCSemigroup`. -/
lemma isCSemigroup_iff {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    IsCSemigroup C S ↔
      IsIntegerCone C ∧ S ≤ C ∧ ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))).Finite :=
  ⟨fun h ↦ ⟨h.cone, h.le, h.finite_gaps⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every `C`-semigroup is finitely generated as an additive submonoid. -/
theorem IsCSemigroup.fg {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} (h : IsCSemigroup C S) :
    S.FG := by
  classical
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp h.cone.fg
  have hex : ∀ g ∈ G, ∃ N : ℕ, 0 < N ∧ N • g ∈ S := by
    intro g hg
    by_cases hg0 : g = 0
    · exact ⟨1, Nat.one_pos, by simp [hg0]⟩
    · have hmemC : ∀ k : ℕ, (k + 1) • g ∈ C := fun k ↦
        C.nsmul_mem (hG ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hg)) (k + 1)
      have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) • g) := by
        intro k₁ k₂ hk
        obtain ⟨i, hi⟩ : ∃ i : Fin p, g i ≠ 0 := by
          by_contra! hall
          exact hg0 (funext hall)
        have hci : (k₁ + 1) * g i = (k₂ + 1) * g i := by
          simpa using congr_fun hk i
        have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) hci
        omega
      have hfin : {k : ℕ | (k + 1) • g ∉ S}.Finite := by
        have hsub : {k : ℕ | (k + 1) • g ∉ S} ⊆
            (fun k : ℕ ↦ (k + 1) • g) ⁻¹' ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))) :=
          fun k hk ↦ ⟨hmemC k, hk⟩
        exact (h.finite_gaps.preimage hinj.injOn).subset hsub
      obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset hfin.toFinset
      refine ⟨N + 1, Nat.succ_pos N, ?_⟩
      simpa using hN
  choose! N hNpos hNS using hex
  let B₀ : Finset (Fin p → ℕ) := G.image fun g ↦ N g • g
  let M : ℕ := G.sup N
  let maxCoord : ℕ := G.card * M * (G.sup fun g ↦ ∑ i, g i)
  let box : Finset (Fin p → ℕ) := Fintype.piFinset fun _ : Fin p ↦ Finset.range (maxCoord + 1)
  let B₁ : Finset (Fin p → ℕ) := box.filter fun x ↦ x ∈ S
  let Gfin : Finset (Fin p → ℕ) := h.finite_gaps.toFinset
  let B₂ : Finset (Fin p → ℕ) :=
    ((Gfin ×ˢ G).image fun q ↦ q.1 + N q.2 • q.2).filter fun x ↦ x ∈ S
  let B : Finset (Fin p → ℕ) := B₀ ∪ B₁ ∪ B₂
  have hB_sub : (B : Set (Fin p → ℕ)) ⊆ S := by
    intro x hx
    simp only [B, B₀, B₁, B₂, Finset.coe_union, Finset.coe_image, Finset.coe_filter,
      Set.mem_union, Set.mem_image, Finset.mem_coe, Set.mem_ofPred_eq] at hx
    rcases hx with (⟨g, hg, rfl⟩ | ⟨_, hxS⟩) | ⟨_, hxS⟩
    · exact hNS g hg
    · exact hxS
    · exact hxS
  refine AddSubmonoid.isAddFG_iff.mpr ⟨B, le_antisymm (AddSubmonoid.closure_le.mpr hB_sub) ?_⟩
  suffices hstrong : ∀ d : ℕ, ∀ x : Fin p → ℕ, (∑ i, x i) ≤ d → x ∈ S →
      x ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) by
    intro x hxS
    exact hstrong (∑ i, x i) x le_rfl hxS
  intro d
  induction d with
  | zero =>
    intro x hxd _
    have hx0 : x = 0 := by
      ext i
      have hle : x i ≤ ∑ j, x j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Pi.zero_apply]
      omega
    subst hx0
    exact zero_mem _
  | succ d ih =>
    intro x hxd hxS
    have hxC : x ∈ C := h.le hxS
    rw [← hG] at hxC
    obtain ⟨c_raw, _, hcsum_raw⟩ := AddSubmonoid.mem_closure_finset.mp hxC
    let c : (Fin p → ℕ) → ℕ := fun g ↦ if g = 0 then 0 else c_raw g
    have hcsum : ∑ g ∈ G, c g • g = x := by
      rw [← hcsum_raw]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      dsimp only [c]
      by_cases hg0 : g = 0
      · subst hg0; simp
      · simp [hg0]
    by_cases hsmall : ∀ g ∈ G, c g < N g
    · have hx_box : x ∈ box := by
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_range, Nat.lt_succ_iff, ← hcsum, Finset.sum_apply]
        have hstep : ∑ g ∈ G, (c g • g) i ≤
            ∑ g ∈ G, M * (G.sup fun g' ↦ ∑ j, g' j) := by
          refine Finset.sum_le_sum fun g hg ↦ ?_
          have hcg : c g ≤ M := le_trans (hsmall g hg).le (Finset.le_sup hg)
          have hgi : g i ≤ ∑ j, g j :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hgsup : ∑ j, g j ≤ G.sup fun g' ↦ ∑ j, g' j := Finset.le_sup hg
          simp only [Pi.smul_apply, smul_eq_mul]
          exact Nat.mul_le_mul hcg (le_trans hgi hgsup)
        simpa [maxCoord, M, Finset.sum_const, smul_eq_mul, mul_assoc] using hstep
      exact AddSubmonoid.subset_closure
        (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx_box, hxS⟩))))
    · push Not at hsmall
      obtain ⟨g₀, hg₀G, hcg₀⟩ := hsmall
      have hg₀0 : g₀ ≠ 0 := by
        intro h0
        subst h0
        have hpos := hNpos 0 hg₀G
        simp only [c, ite_true] at hcg₀
        omega
      let c' : (Fin p → ℕ) → ℕ := fun g ↦ if g = g₀ then c g - N g₀ else c g
      let y : Fin p → ℕ := ∑ g ∈ G, c' g • g
      have hyC : y ∈ C := by
        rw [← hG]
        refine AddSubmonoid.sum_mem _ fun g hg ↦ ?_
        exact (AddSubmonoid.closure (G : Set (Fin p → ℕ))).nsmul_mem
          (AddSubmonoid.subset_closure (Finset.mem_coe.mpr hg)) (c' g)
      have hxy : y + N g₀ • g₀ = x := by
        dsimp only [y]
        rw [← hcsum, ← Finset.add_sum_erase G (fun g ↦ c' g • g) hg₀G,
          ← Finset.add_sum_erase G (fun g ↦ c g • g) hg₀G]
        have herase : ∑ g ∈ G.erase g₀, c' g • g = ∑ g ∈ G.erase g₀, c g • g := by
          refine Finset.sum_congr rfl fun g hg ↦ ?_
          have hne : g ≠ g₀ := (Finset.mem_erase.mp hg).1
          simp [c', hne]
        rw [herase, add_right_comm]
        congr 1
        simp only [c', ite_true]
        rw [← add_nsmul, Nat.sub_add_cancel hcg₀]
      by_cases hyS : y ∈ S
      · have hdeg_pos : 1 ≤ ∑ i, (N g₀ • g₀) i := by
          obtain ⟨i, hi⟩ : ∃ i : Fin p, g₀ i ≠ 0 := by
            by_contra! hall
            exact hg₀0 (funext hall)
          have hle : N g₀ * g₀ i ≤ ∑ j, (N g₀ • g₀) j := by
            simpa using Finset.single_le_sum (f := fun j ↦ (N g₀ • g₀) j)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
          have hmul : 1 ≤ N g₀ * g₀ i := Nat.mul_pos (hNpos g₀ hg₀G) (Nat.pos_of_ne_zero hi)
          omega
        have hyd : ∑ i, y i ≤ d := by
          have hsum : (∑ i, y i) + (∑ i, (N g₀ • g₀) i) = ∑ i, x i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact congr_fun hxy i
          omega
        have hy_cl : y ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) := ih y hyd hyS
        have hg_cl : N g₀ • g₀ ∈ AddSubmonoid.closure (B : Set (Fin p → ℕ)) :=
          AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg₀G))))
        rw [← hxy]
        exact add_mem hy_cl hg_cl
      · have hy_gap : y ∈ Gfin := h.finite_gaps.mem_toFinset.mpr ⟨hyC, hyS⟩
        refine AddSubmonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right _ ?_))
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_image.mpr ⟨(y, g₀), Finset.mk_mem_product hy_gap hg₀G, hxy⟩, hxS⟩

/-- Every `C`-semigroup is an affine additive monoid. -/
theorem IsCSemigroup.isAffineAddMonoid {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) : IsAffineAddMonoid S := by
  let _ : AddCancelCommMonoid S :=
    { (inferInstance : AddCommMonoid S) with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
  let _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr h.fg
  let _ : HasUniqueDiv S := Function.Injective.hasUniqueDiv S.subtype Subtype.val_injective
  exact (isAffineAddMonoid_iff S).mpr ⟨inferInstance, inferInstance, inferInstance⟩

/-- Any `C`-semigroup generates `C` as a rational cone (i.e. `C` is the integer cone generated
by `S`). -/
theorem IsCSemigroup.cone_eq_hull {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) :
    C = (PointedCone.hull ℚ (natToRatVec p '' (S : Set (Fin p → ℕ)))).latticePoints
      (natToRatVec p) := by
  refine le_antisymm ?_ ?_
  · intro x hxC
    rw [PointedCone.mem_latticePoints]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hmemC : ∀ k : ℕ, (k + 1) • x ∈ C := fun k ↦ C.nsmul_mem hxC (k + 1)
      have hinj : Function.Injective (fun k : ℕ ↦ (k + 1) • x) := by
        intro k₁ k₂ hk
        obtain ⟨i, hi⟩ : ∃ i : Fin p, x i ≠ 0 := by
          by_contra! hall
          exact hx0 (funext hall)
        have hci : (k₁ + 1) * x i = (k₂ + 1) * x i := by
          simpa using congr_fun hk i
        have := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hi) hci
        omega
      have hfin : {k : ℕ | (k + 1) • x ∉ S}.Finite := by
        have hsub : {k : ℕ | (k + 1) • x ∉ S} ⊆
            (fun k : ℕ ↦ (k + 1) • x) ⁻¹' ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))) :=
          fun k hk ↦ ⟨hmemC k, hk⟩
        exact (h.finite_gaps.preimage hinj.injOn).subset hsub
      obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset hfin.toFinset
      have hNS : (N + 1) • x ∈ S := by simpa using hN
      have hpos : (0 : ℚ) < (N + 1 : ℕ) := by positivity
      have hcone := PointedCone.subset_hull (R := ℚ)
        (s := natToRatVec p '' (S : Set (Fin p → ℕ))) ⟨(N + 1) • x, hNS, rfl⟩
      have hsmul : ((N + 1 : ℕ) : ℚ)⁻¹ • natToRatVec p ((N + 1) • x) ∈
          PointedCone.hull ℚ (natToRatVec p '' (S : Set (Fin p → ℕ))) :=
        Submodule.smul_mem (PointedCone.hull ℚ (natToRatVec p '' (S : Set (Fin p → ℕ))))
          ⟨((N + 1 : ℕ) : ℚ)⁻¹, inv_nonneg.mpr hpos.le⟩ hcone
      have heq : ((N + 1 : ℕ) : ℚ)⁻¹ • natToRatVec p ((N + 1) • x) = natToRatVec p x := by
        rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hpos.ne']
      rwa [heq] at hsmul
  · have hsub : PointedCone.hull ℚ (natToRatVec p '' (S : Set (Fin p → ℕ))) ≤
        PointedCone.hull ℚ (natToRatVec p '' (C : Set (Fin p → ℕ))) :=
      Submodule.span_mono (Set.image_mono h.le)
    rw [h.cone.eq_hull_self]
    exact PointedCone.latticePoints_mono hsub (natToRatVec p)

/-- Any submonoid sandwiched between a `C`-semigroup and `C` is again a `C`-semigroup. -/
theorem IsCSemigroup.of_between {p : ℕ} {C S T : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) (hST : S ≤ T) (hTC : T ≤ C) : IsCSemigroup C T where
  cone := hS.cone
  le := hTC
  finite_gaps := hS.finite_gaps.subset fun _ ⟨hxC, hxT⟩ ↦ ⟨hxC, fun hxS ↦ hxT (hST hxS)⟩

/-! ### Minimal generating sets of finitely generated submonoids -/

/-- The unique finite minimal generating set $\Lambda_S \subseteq \mathbb{N}^p$ of a finitely
generated submonoid `S ≤ (Fin p → ℕ)`. -/
noncomputable def minGens {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    Finset (Fin p → ℕ) := by
  let _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hS
  exact (AffineAddMonoid.hilbertBasis S).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `minGens`. -/
lemma minGens_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG) :
    minGens S hS =
      (let _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hS
       (AffineAddMonoid.hilbertBasis S).map ⟨Subtype.val, Subtype.val_injective⟩) :=
  rfl

/-- An element of `ℕ^p` belongs to `minGens S hS` iff it is an irreducible nonzero element
of `S`. -/
lemma mem_minGens_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {x : Fin p → ℕ} :
    x ∈ minGens S hS ↔
      x ∈ S ∧ x ≠ 0 ∧ ∀ a ∈ S, ∀ b ∈ S, a + b = x → a = 0 ∨ b = 0 := by
  rw [minGens_def]
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨y, hyS⟩, hyB, rfl⟩
    rw [AffineAddMonoid.mem_hilbertBasis_iff, addIrreducible_iff] at hyB
    refine ⟨hyS, fun hy0 ↦ ?_, fun a ha b hb hab ↦ ?_⟩
    · have h0 : (⟨y, hyS⟩ : S) = 0 := Subtype.ext hy0
      exact hyB.1 (h0 ▸ isAddUnit_zero)
    · rcases hyB.2 (Subtype.ext hab.symm : (⟨y, hyS⟩ : S) = ⟨a, ha⟩ + ⟨b, hb⟩) with h1 | h2
      · obtain ⟨⟨c, _⟩, hc, -⟩ := isAddUnit_iff_exists.mp h1
        exact Or.inl (add_eq_zero.mp (congrArg Subtype.val hc)).1
      · obtain ⟨⟨c, _⟩, hc, -⟩ := isAddUnit_iff_exists.mp h2
        exact Or.inr (add_eq_zero.mp (congrArg Subtype.val hc)).1
  · rintro ⟨hxS, hx0, hirr⟩
    refine ⟨⟨x, hxS⟩, ?_, rfl⟩
    rw [AffineAddMonoid.mem_hilbertBasis_iff, addIrreducible_iff]
    refine ⟨fun h ↦ ?_, fun {a b} hab ↦ ?_⟩
    · obtain ⟨⟨c, _⟩, hc, -⟩ := isAddUnit_iff_exists.mp h
      exact hx0 (add_eq_zero.mp (congrArg Subtype.val hc)).1
    · rcases hirr a.1 a.2 b.1 b.2 (congrArg Subtype.val hab.symm) with ha0 | hb0
      · exact Or.inl ((Subtype.ext ha0 : a = 0) ▸ isAddUnit_zero)
      · exact Or.inr ((Subtype.ext hb0 : b = 0) ▸ isAddUnit_zero)

/-- Every element of `minGens S hS` lies in `S`. -/
lemma minGens_subset {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (minGens S hS : Set (Fin p → ℕ)) ⊆ S :=
  fun _ hx ↦ ((mem_minGens_iff hS).mp (Finset.mem_coe.mp hx)).1

/-- `0` is never a minimal generator. -/
lemma zero_notMem_minGens {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    (0 : Fin p → ℕ) ∉ minGens S hS :=
  fun h0 ↦ ((mem_minGens_iff hS).mp h0).2.1 rfl

/-- `minGens S hS` generates `S`. -/
@[simp]
lemma closure_minGens {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) :
    AddSubmonoid.closure (minGens S hS : Set (Fin p → ℕ)) = S := by
  let _ : AddMonoid.FG S := (AddMonoid.fg_iff_addSubmonoid_fg S).mpr hS
  refine le_antisymm (AddSubmonoid.closure_le.mpr (minGens_subset hS)) fun x hxS ↦ ?_
  have htop : (⟨x, hxS⟩ : S) ∈ (⊤ : AddSubmonoid S) := trivial
  rw [← AffineAddMonoid.closure_hilbertBasis S] at htop
  refine AddSubmonoid.closure_induction (motive := fun y _ ↦ y.1 ∈ AddSubmonoid.closure _)
    ?_ (zero_mem _) (fun _ _ _ _ ha hb ↦ add_mem ha hb) htop
  rintro y hy
  exact AddSubmonoid.subset_closure (Finset.mem_coe.mpr
    (Finset.mem_map.mpr ⟨y, hy, rfl⟩))

/-- `minGens S hS` is contained in every generating set of `S`. -/
lemma minGens_subset_of_closure_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG)
    {T : Set (Fin p → ℕ)} (hT : AddSubmonoid.closure T = S) :
    (minGens S hS : Set (Fin p → ℕ)) ⊆ T := by
  intro x hx
  obtain ⟨hxS, hx0, hirr⟩ := (mem_minGens_iff hS).mp (Finset.mem_coe.mp hx)
  have hex : ∀ y ∈ AddSubmonoid.closure T, y ≠ 0 →
      ∃ t ∈ T, t ≠ 0 ∧ ∃ r ∈ AddSubmonoid.closure T, t + r = y := by
    intro y hy
    refine AddSubmonoid.closure_induction (motive := fun z _ ↦ z ≠ 0 →
        ∃ t ∈ T, t ≠ 0 ∧ ∃ r ∈ AddSubmonoid.closure T, t + r = z)
      (fun t ht ht0 ↦ ⟨t, ht, ht0, 0, zero_mem _, add_zero t⟩)
      (fun h0 ↦ (h0 rfl).elim)
      (fun a b ha hb iha ihb hab0 ↦ ?_) hy
    by_cases ha0 : a = 0
    · subst ha0
      rw [zero_add] at hab0 ⊢
      exact ihb hab0
    · obtain ⟨t, htT, ht0, r, hr, htr⟩ := iha ha0
      refine ⟨t, htT, ht0, r + b, add_mem hr hb, ?_⟩
      rw [← add_assoc, htr]
  obtain ⟨t, htT, ht0, r, hr, hsum⟩ := hex x (hT.symm ▸ hxS) hx0
  rw [hT] at hr
  have htS : t ∈ S := hT ▸ AddSubmonoid.subset_closure htT
  rcases hirr t htS r hr hsum with hteq | hr0
  · exact (ht0 hteq).elim
  · rw [hr0, add_zero] at hsum
    rwa [← hsum]

/-- Characterization of `minGens S hS` as the unique inclusion-minimal finite generating set of
`S`. -/
theorem finset_closure_eq_and_minimal_iff_eq_minGens {p : ℕ}
    {S : AddSubmonoid (Fin p → ℕ)} (hS : S.FG) {T : Finset (Fin p → ℕ)} :
    (AddSubmonoid.closure (T : Set (Fin p → ℕ)) = S ∧
        ∀ U ⊆ T, AddSubmonoid.closure (U : Set (Fin p → ℕ)) = S → U = T) ↔
      T = minGens S hS := by
  refine ⟨fun ⟨hT, hmin⟩ ↦ ?_, ?_⟩
  · have hsub : minGens S hS ⊆ T := Finset.coe_subset.mp (minGens_subset_of_closure_eq hS hT)
    exact (hmin (minGens S hS) hsub (closure_minGens hS)).symm
  · rintro rfl
    refine ⟨closure_minGens hS, fun U hU hUgen ↦ Finset.Subset.antisymm hU ?_⟩
    exact Finset.coe_subset.mp (minGens_subset_of_closure_eq hS hUgen)

/-- Removing a minimal generator `x ∈ minGens S hS` produces the submonoid `S \ {x}`. -/
def removeMinGen {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (x : Fin p → ℕ) (hx : x ∈ minGens S hS) : AddSubmonoid (Fin p → ℕ) where
  carrier := (S : Set (Fin p → ℕ)) \ {x}
  zero_mem' := ⟨zero_mem S, fun h0 ↦ zero_notMem_minGens hS (Set.mem_singleton_iff.mp h0 ▸ hx)⟩
  add_mem' {a b} ha hb := by
    refine ⟨add_mem ha.1 hb.1, fun hab ↦ ?_⟩
    have hab_eq : a + b = x := Set.mem_singleton_iff.mp hab
    rcases ((mem_minGens_iff hS).mp hx).2.2 a ha.1 b hb.1 hab_eq with ha0 | hb0
    · rw [ha0, zero_add] at hab_eq
      exact hb.2 (Set.mem_singleton_iff.mpr hab_eq)
    · rw [hb0, add_zero] at hab_eq
      exact ha.2 (Set.mem_singleton_iff.mpr hab_eq)

/-- Carrier of `removeMinGen`. -/
@[simp]
lemma coe_removeMinGen {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (hS : S.FG)
    (x : Fin p → ℕ) (hx : x ∈ minGens S hS) :
    (removeMinGen S hS x hx : Set (Fin p → ℕ)) = (S : Set (Fin p → ℕ)) \ {x} :=
  rfl

/-- Membership in `removeMinGen`. -/
lemma mem_removeMinGen_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {hS : S.FG}
    {x y : Fin p → ℕ} {hx : x ∈ minGens S hS} :
    y ∈ removeMinGen S hS x hx ↔ y ∈ S ∧ y ≠ x :=
  Iff.rfl

/-- Removing a minimal generator from a `C`-semigroup yields a `C`-semigroup. -/
theorem isCSemigroup_removeMinGen {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (x : Fin p → ℕ) (hx : x ∈ minGens S h.fg) :
    IsCSemigroup C (removeMinGen S h.fg x hx) where
  cone := h.cone
  le _ hy := h.le hy.1
  finite_gaps := by
    have heq :
        (C : Set (Fin p → ℕ)) \ (removeMinGen S h.fg x hx : Set (Fin p → ℕ)) =
          insert x ((C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))) := by
      ext y
      simp only [coe_removeMinGen, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff,
        Set.mem_insert_iff]
      by_cases hyx : y = x
      · subst hyx
        simp [h.le ((mem_minGens_iff h.fg).mp hx).1]
      · simp [hyx]
    rw [heq]
    exact h.finite_gaps.insert x

/-! ### Gaps, genus, fundamental gaps, pseudo-Frobenius elements, and special gaps -/

/-- The gap set $\mathcal{H}(S) = \mathcal{C} \setminus S$. -/
def gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  (C : Set (Fin p → ℕ)) \ (S : Set (Fin p → ℕ))

/-- Membership in `gapSet C S`. -/
lemma mem_gapSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ gapSet C S ↔ x ∈ C ∧ x ∉ S :=
  Iff.rfl

/-- `0` is never a gap of a submonoid. -/
lemma zero_notMem_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    (0 : Fin p → ℕ) ∉ gapSet C S :=
  fun h ↦ h.2 (zero_mem S)

/-- Every gap of `S` is nonzero. -/
lemma ne_zero_of_mem_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ}
    (hx : x ∈ gapSet C S) : x ≠ 0 :=
  fun h0 ↦ zero_notMem_gapSet C S (h0 ▸ hx)

/-- The finite set of gaps $\mathcal{H}(S)$ of a `C`-semigroup. -/
noncomputable def gaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    Finset (Fin p → ℕ) :=
  h.finite_gaps.toFinset

/-- Membership in `gaps C S h`. -/
@[simp]
lemma mem_gaps_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {h : IsCSemigroup C S}
    {x : Fin p → ℕ} :
    x ∈ gaps C S h ↔ x ∈ gapSet C S :=
  h.finite_gaps.mem_toFinset

/-- Coercion of `gaps C S h` to a set equals `gapSet C S`. -/
@[simp]
lemma coe_gaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    (gaps C S h : Set (Fin p → ℕ)) = gapSet C S :=
  h.finite_gaps.coe_toFinset

/-- The genus $g(S) = \#\mathcal{H}(S)$ of a `C`-semigroup. -/
noncomputable def genus {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) : ℕ :=
  (gaps C S h).card

/-- Definitional unfolding of `genus`. -/
lemma genus_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    genus C S h = (gaps C S h).card :=
  rfl

/-- `genus C S h` equals `(gapSet C S).ncard`. -/
lemma genus_eq_ncard {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    genus C S h = (gapSet C S).ncard := by
  rw [genus_def, ← coe_gaps C S h, Set.ncard_coe_finset]

/-- `(genus C S h : ℕ∞)` equals `(gapSet C S).encard`. -/
lemma genus_coe_enat_eq_encard {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    (genus C S h : ℕ∞) = (gapSet C S).encard := by
  rw [genus_def, ← coe_gaps C S h, Set.encard_coe_eq_coe_finsetCard]

/-- The fundamental gaps $\mathrm{FG}(S) = \{\mathbf{x} \in \mathcal{H}(S) \mid
2\mathbf{x}, 3\mathbf{x} \in S\}$. -/
def fundamentalGapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ gapSet C S | 2 • x ∈ S ∧ 3 • x ∈ S}

/-- Membership in `fundamentalGapSet C S`. -/
lemma mem_fundamentalGapSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ fundamentalGapSet C S ↔ x ∈ gapSet C S ∧ 2 • x ∈ S ∧ 3 • x ∈ S :=
  Iff.rfl

/-- The finite set of fundamental gaps $\mathrm{FG}(S)$. -/
noncomputable def fundamentalGaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) : Finset (Fin p → ℕ) :=
  (h.finite_gaps.subset (t := fundamentalGapSet C S) fun _ hx ↦ hx.1).toFinset

/-- Membership in `fundamentalGaps C S h`. -/
@[simp]
lemma mem_fundamentalGaps_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {x : Fin p → ℕ} :
    x ∈ fundamentalGaps C S h ↔ x ∈ fundamentalGapSet C S :=
  (h.finite_gaps.subset (t := fundamentalGapSet C S) fun _ hx ↦ hx.1).mem_toFinset

/-- The pseudo-Frobenius set $\mathrm{PF}(S) = \{\mathbf{x} \in \mathcal{H}(S) \mid
\mathbf{x} + (S \setminus \{0\}) \subseteq S\}$. -/
def pseudoFrobeniusSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ gapSet C S | ∀ s ∈ S, s ≠ 0 → x + s ∈ S}

/-- Membership in `pseudoFrobeniusSet C S`. -/
lemma mem_pseudoFrobeniusSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ pseudoFrobeniusSet C S ↔ x ∈ gapSet C S ∧ ∀ s ∈ S, s ≠ 0 → x + s ∈ S :=
  Iff.rfl

/-- The finite set of pseudo-Frobenius elements $\mathrm{PF}(S)$. -/
noncomputable def pseudoFrobenius {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) : Finset (Fin p → ℕ) :=
  (h.finite_gaps.subset (t := pseudoFrobeniusSet C S) fun _ hx ↦ hx.1).toFinset

/-- Membership in `pseudoFrobenius C S h`. -/
@[simp]
lemma mem_pseudoFrobenius_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {x : Fin p → ℕ} :
    x ∈ pseudoFrobenius C S h ↔ x ∈ pseudoFrobeniusSet C S :=
  (h.finite_gaps.subset (t := pseudoFrobeniusSet C S) fun _ hx ↦ hx.1).mem_toFinset

/-- Coercion of `pseudoFrobenius C S h` to a set equals `pseudoFrobeniusSet C S`. -/
@[simp]
lemma coe_pseudoFrobenius {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    (pseudoFrobenius C S h : Set (Fin p → ℕ)) = pseudoFrobeniusSet C S :=
  (h.finite_gaps.subset (t := pseudoFrobeniusSet C S) fun _ hx ↦ hx.1).coe_toFinset

/-- The type $t(S) = \#\mathrm{PF}(S)$ of a `C`-semigroup. -/
noncomputable def type {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) : ℕ :=
  (pseudoFrobenius C S h).card

/-- Definitional unfolding of `type`. -/
lemma type_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    type C S h = (pseudoFrobenius C S h).card :=
  rfl

/-- `(type C S h : ℕ∞)` equals `(pseudoFrobeniusSet C S).encard`. -/
lemma type_coe_enat_eq_encard {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) (h : IsCSemigroup C S) :
    (type C S h : ℕ∞) = (pseudoFrobeniusSet C S).encard := by
  rw [type_def, ← coe_pseudoFrobenius C S h, Set.encard_coe_eq_coe_finsetCard]

/-- The special gaps $\mathrm{SG}(S) = \{\mathbf{x} \in \mathrm{PF}(S) \mid 2\mathbf{x} \in S\}$. -/
def specialGapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ pseudoFrobeniusSet C S | 2 • x ∈ S}

/-- Membership in `specialGapSet C S`. -/
lemma mem_specialGapSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ specialGapSet C S ↔ x ∈ pseudoFrobeniusSet C S ∧ 2 • x ∈ S :=
  Iff.rfl

/-- The finite set of special gaps $\mathrm{SG}(S)$. -/
noncomputable def specialGaps {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (h : IsCSemigroup C S) : Finset (Fin p → ℕ) :=
  (h.finite_gaps.subset (t := specialGapSet C S) fun _ hx ↦ hx.1.1).toFinset

/-- Membership in `specialGaps C S h`. -/
@[simp]
lemma mem_specialGaps_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    {h : IsCSemigroup C S} {x : Fin p → ℕ} :
    x ∈ specialGaps C S h ↔ x ∈ specialGapSet C S :=
  (h.finite_gaps.subset (t := specialGapSet C S) fun _ hx ↦ hx.1.1).mem_toFinset

/-- Adding a special gap `x ∈ specialGapSet C S` to `S` forms the submonoid `S ∪ {x}`. -/
def insertSpecialGap {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (x : Fin p → ℕ) (hx : x ∈ specialGapSet C S) : AddSubmonoid (Fin p → ℕ) where
  carrier := insert x (S : Set (Fin p → ℕ))
  zero_mem' := Set.mem_insert_of_mem x (zero_mem S)
  add_mem' {a b} ha hb := by
    rcases Set.mem_insert_iff.mp ha with ha_eq | haS <;>
      rcases Set.mem_insert_iff.mp hb with hb_eq | hbS
    · rw [ha_eq, hb_eq]
      refine Set.mem_insert_of_mem x ?_
      rw [← two_nsmul]
      exact hx.2
    · rw [ha_eq]
      by_cases hb0 : b = 0
      · subst hb0; simp
      · exact Set.mem_insert_of_mem x (hx.1.2 b hbS hb0)
    · rw [hb_eq]
      by_cases ha0 : a = 0
      · subst ha0; simp
      · rw [add_comm]
        exact Set.mem_insert_of_mem x (hx.1.2 a haS ha0)
    · exact Set.mem_insert_of_mem x (add_mem haS hbS)

/-- Carrier of `insertSpecialGap`. -/
@[simp]
lemma coe_insertSpecialGap {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (x : Fin p → ℕ) (hx : x ∈ specialGapSet C S) :
    (insertSpecialGap C S x hx : Set (Fin p → ℕ)) = insert x (S : Set (Fin p → ℕ)) :=
  rfl

/-- Adding a special gap to a `C`-semigroup yields a `C`-semigroup. -/
theorem isCSemigroup_insertSpecialGap {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (h : IsCSemigroup C S) (x : Fin p → ℕ) (hx : x ∈ specialGapSet C S) :
    IsCSemigroup C (insertSpecialGap C S x hx) :=
  h.of_between (fun _ hy ↦ Set.mem_insert_of_mem x hy)
    (Set.insert_subset_iff.mpr ⟨hx.1.1.1, h.le⟩)

end

end Papers.arxiv_2305_05044
