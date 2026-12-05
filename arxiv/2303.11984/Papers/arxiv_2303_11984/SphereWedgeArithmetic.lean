module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kengo Okura, "On the Homotopy Type of the
   Polyhedral Join over the Independence Complex of a Forest", arXiv:2303.11984,
   https://arxiv.org/abs/2303.11984. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11984.SvdPolyhedralJoin

/-!
# Sphere-Wedge Arithmetic, Joins, and Suspensions

Finite CW complex structures on spheres `S^d`, uniform sphere wedges `nSphereWedge n k = ⋁_n S^k`,
closure of `IsWedgeOfSpheres` under suspensions, joins, `splittingTerm`, and finite wedge sums,
and exact dimension/cardinality arithmetic for iterated joins and suspensions of `nSphereWedge n k`
used in Theorems 1.2 and 1.4 and Example 5.5 of Kengo Okura, *On the Homotopy Type of the Polyhedral
Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.sphereBase`, `Papers.arxiv_2303_11984.sphereFinCW`,
  `Papers.arxiv_2303_11984.sphereFinFinite`, `Papers.arxiv_2303_11984.sphereBase_hep`:
  north-pole basepoint, finite Hausdorff CW structure, and homotopy extension property for `S^d`.
- `Papers.arxiv_2303_11984.nSphereWedge`: the `n`-fold wedge sum `⋁_n S^k`.
- `Papers.arxiv_2303_11984.IsWedgeOfSpheres`: predicate asserting homotopy equivalence to a
  finite wedge sum of spheres (including `PUnit` as the empty wedge).
- `Papers.arxiv_2303_11984.isWedgeOfSpheres_splittingTerm`,
  `Papers.arxiv_2303_11984.isWedgeOfSpheres_wedgeSum`: closure under `splittingTerm` and finite
  wedge sums of path-connected finite CW complexes.
- `Papers.arxiv_2303_11984.joinPow_nSphereWedge_homotopyEquiv`,
  `Papers.arxiv_2303_11984.iterSuspension_joinPow_nSphereWedge_homotopyEquiv`: exact homotopy
  identifications `(⋁_n S^k)^{*p} ≃ₕ ⋁_{n^p} S^{p(k+1)-1}` and
  `Σ^r (⋁_n S^k)^{*p} ≃ₕ ⋁_{n^p} S^{p(k+1)+r-1}` (`2 ≤ p + r`).

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 5, `L1026`,
  `L1042-1049`).

## Formalization notes

None.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u v w

/-! ### 1. Sphere Basepoints, Finite CW Structures, and Uniform Sphere Wedges -/

section SphereAndWedgeBasics

/-- Canonical north-pole basepoint of the Euclidean `d`-sphere `S^d`. -/
@[expose] def sphereBase (d : ℕ) : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
  TauCeti.sphereNorthPole d

/-- Definitional formula for `sphereBase`. -/
theorem sphereBase_def (d : ℕ) :
    sphereBase d = TauCeti.sphereNorthPole d := rfl

private lemma sphere_finite_zero : Finite (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  Finite.of_equiv Bool Metric.sphereZeroHomeomorphBool.symm

private lemma sphere_discrete_zero :
    DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :=
  Metric.sphereZeroHomeomorphBool.symm.discreteTopology

/-- Inductive finite Hausdorff CW complex structure on
`sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1` having `sphereBase d` in its `0`-skeleton. -/
@[instance_reducible]
def sphereFinCW :
    ∀ d : ℕ, CWComplex (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
  | 0 =>
    let _ := sphere_finite_zero; let _ := sphere_discrete_zero
    CWComplex.ofDiscreteTopology
  | d + 1 =>
    let _ := sphereFinCW d
    have _ : RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    let _ := unreducedSuspensionCW (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    have _ : RelCWComplex.Finite
        (univ : Set (TauCeti.UnreducedSuspension
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    homeomorphFiniteCWComplex.{0, 0} (TauCeti.sphereSuspensionHomeomorph (d + 1))

/-- Finiteness of `sphereFinCW`. -/
lemma sphereFinFinite (d : ℕ) :
    let _ := sphereFinCW d
    RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
  let _ := sphereFinCW d
  Topology.RelCWComplex.finite_of_isCompact isCompact_univ

/-- `sphereBase d` lies in the `0`-skeleton of `sphereFinCW d`. -/
lemma sphereBase_mem_skeletonLT_one :
    ∀ d : ℕ, let _ := sphereFinCW d
      sphereBase d ∈ skeletonLT (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) 1
  | 0 => by
    let _ := sphere_finite_zero; let _ := sphere_discrete_zero
    let _ := sphereFinCW 0
    obtain ⟨m, i, hm⟩ := mem_iUnion₂.1 <| (Topology.CWComplex.iUnion_openCell_eq_complex
      (C := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)))).symm ▸
        mem_univ (sphereBase 0)
    cases m with
    | zero => exact Topology.CWComplex.mem_skeletonLT_iff.2 ⟨0, zero_lt_one, i, hm⟩
    | succ k => exact ((TauCeti.isEmpty_cell_univ_succ k).false i).elim
  | d + 1 => by
    let _ := sphereFinCW d
    have _ : RelCWComplex.Finite (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    let _ := unreducedSuspensionCW (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    have _ : RelCWComplex.Finite
        (univ : Set (TauCeti.UnreducedSuspension
          (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) :=
      Topology.RelCWComplex.finite_of_isCompact isCompact_univ
    have h := homeomorphFiniteCWComplex_mem_skeletonLT_one.{0, 0}
      (TauCeti.sphereSuspensionHomeomorph (d + 1)) (unreducedSuspension_north_mem_skeletonLT_one _)
    rw [TauCeti.sphereSuspensionHomeomorph_north] at h
    exact h

/-- `{sphereBase d}` has the homotopy extension property in `S^d` for every `d : ℕ`. -/
lemma sphereBase_hep (d : ℕ) :
    TauCeti.HasHomotopyExtensionProperty
      ({sphereBase d} : Set (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := by
  have heq : TauCeti.sphereSuspensionHomeomorph d TauCeti.UnreducedSuspension.north =
      sphereBase d :=
    TauCeti.sphereSuspensionHomeomorph_north d
  exact heq ▸ (TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north
    _).of_homeomorph_singleton isClosed_singleton (TauCeti.sphereSuspensionHomeomorph d)

/-- `S^d` is path-connected whenever `1 ≤ d`. -/
lemma sphere_pathConnectedSpace {d : ℕ} (hd : 1 ≤ d) :
    PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  have _ : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (d' + 1))) 1) := ⟨sphereBase d'⟩
  exact pathConnectedSpace_of_homeomorph_pj (TauCeti.sphereSuspensionHomeomorph (d' + 1))

/-- The `n`-fold pointed wedge sum `⋁_n S^k` of Euclidean `k`-spheres (`n = 0` is `≃ₜ PUnit`,
`k = 0` is `≃ₜ Fin (n + 1)`). -/
abbrev nSphereWedge (n k : ℕ) : Type :=
  TauCeti.WedgeSum (fun _ : Fin n ↦ sphereBase k)

/-- Definitional formula for `nSphereWedge`. -/
theorem nSphereWedge_def (n k : ℕ) :
    nSphereWedge n k = TauCeti.WedgeSum (fun _ : Fin n ↦ sphereBase k) := rfl

/-- `⋁_0 S^k` is homeomorphic to `PUnit`. -/
def nSphereWedge_zero_homeomorph (k : ℕ) : nSphereWedge 0 k ≃ₜ PUnit.{1} :=
  TauCeti.WedgeSum.isEmptyHomeomorphPUnit _

/-- `⋁_1 S^k` is homeomorphic to `S^k`. -/
def nSphereWedge_one_homeomorph (k : ℕ) :
    nSphereWedge 1 k ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  TauCeti.WedgeSum.uniqueHomeomorph _

/-- `⋁_n S^0` is homeomorphic to the discrete `(n + 1)`-point space `Fin (n + 1)`. -/
def nSphereWedge_sphereZero_homeomorph (n : ℕ) : nSphereWedge n 0 ≃ₜ Fin (n + 1) := by
  let eB := Metric.sphereZeroHomeomorphBool
  let swap : Bool ≃ₜ Bool :=
    if eB (sphereBase 0) then Homeomorph.refl Bool
    else ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩,
      continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  have htrue : (eB.trans swap) (sphereBase 0) = true := by
    dsimp only [swap]; split_ifs with h <;> simp [h]
  exact (TauCeti.WedgeSum.congrHomeomorph (fun _ : Fin n ↦ eB.trans swap)
    (fun _ ↦ htrue)).trans (TauCeti.WedgeSum.constBoolHomeomorphFin n)

/-- `nSphereWedge n k` is path-connected whenever `1 ≤ k` (or `n = 0`). -/
lemma nSphereWedge_pathConnectedSpace {n k : ℕ} (hk : 1 ≤ k) :
    PathConnectedSpace (nSphereWedge n k) := by
  cases n with
  | zero => exact pathConnectedSpace_of_homeomorph_pj (nSphereWedge_zero_homeomorph k).symm
  | succ _ =>
    have _ := sphere_pathConnectedSpace hk
    exact TauCeti.WedgeSum.instPathConnectedSpace

/-- Finite CW complex structure on `nSphereWedge n k`. -/
@[instance_reducible]
def nSphereWedge_cwComplex (n k : ℕ) : CWComplex (univ : Set (nSphereWedge n k)) :=
  let _ := sphereFinCW k
  have _ := sphereFinFinite k
  TauCeti.WedgeSum.cwComplexUniv _ fun _ ↦ sphereBase_mem_skeletonLT_one k

/-- Finiteness of `nSphereWedge_cwComplex`. -/
lemma nSphereWedge_finite (n k : ℕ) :
    let _ := nSphereWedge_cwComplex n k
    RelCWComplex.Finite (univ : Set (nSphereWedge n k)) :=
  let _ := sphereFinCW k
  have _ := sphereFinFinite k
  TauCeti.WedgeSum.finite_cwComplexUniv _ fun _ ↦ sphereBase_mem_skeletonLT_one k

lemma nSphereWedge_base_mem_skeletonLT_one (n k : ℕ) :
    let _ := nSphereWedge_cwComplex n k
    TauCeti.WedgeSum.base (fun _ : Fin n ↦ sphereBase k) ∈
      skeletonLT (univ : Set (nSphereWedge n k)) 1 :=
  let _ := sphereFinCW k
  have _ := sphereFinFinite k
  TauCeti.WedgeSum.base_mem_skeletonLT_one _ fun _ ↦ sphereBase_mem_skeletonLT_one k

lemma nSphereWedge_base_hep (n k : ℕ) :
    TauCeti.HasHomotopyExtensionProperty
      ({TauCeti.WedgeSum.base (fun _ : Fin n ↦ sphereBase k)} : Set (nSphereWedge n k)) :=
  TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
    (fun _ ↦ sphereBase_hep k)

end SphereAndWedgeBasics

/-! ### 2. Homotopy Arithmetic of Sphere Wedges and Closure of `IsWedgeOfSpheres` -/

section WedgeOfSpheresClosure

/-- `Y` is homotopy equivalent to a finite wedge sum of spheres `⋁_{a : α} S^{d a}`
(where `α = Empty` represents the contractible one-point wedge `PUnit`). -/
@[expose] def IsWedgeOfSpheres (Y : Type u) [TopologicalSpace Y] : Prop :=
  ∃ (α : Type) (_ : Fintype α) (d : α → ℕ),
    Nonempty (Y ≃ₕ TauCeti.WedgeSum (fun a : α ↦ sphereBase (d a)))

/-- Definitional formula for `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_def (Y : Type u) [TopologicalSpace Y] :
    IsWedgeOfSpheres Y ↔
      ∃ (α : Type) (_ : Fintype α) (d : α → ℕ),
        Nonempty (Y ≃ₕ TauCeti.WedgeSum (fun a : α ↦ sphereBase (d a))) := Iff.rfl

private def punitHomeomorph : PUnit.{u + 1} ≃ₜ PUnit.{v + 1} :=
  ⟨Equiv.punitEquivPUnit, continuous_const, continuous_const⟩

private lemma contractibleSpace_punit_univ : ContractibleSpace PUnit.{u + 1} := by
  let _ : Subsingleton PUnit.{u + 1} := inferInstance
  let _ : Nonempty PUnit.{u + 1} := inferInstance
  exact ⟨⟨{
    toFun := ContinuousMap.const _ PUnit.unit
    invFun := ContinuousMap.const _ PUnit.unit
    left_inv := ContinuousMap.Homotopic.refl _
    right_inv := ContinuousMap.Homotopic.refl _ }⟩⟩

private lemma homotopyEquiv_punit_of_contractible {A : Type u} [TopologicalSpace A]
    [ContractibleSpace A] : Nonempty (A ≃ₕ PUnit.{v + 1}) := by
  obtain ⟨a₀, ha₀⟩ := TauCeti.HasHomotopyExtensionProperty.nullhomotopic_of_contractible
    (ContinuousMap.id A)
  exact ⟨{
    toFun := ContinuousMap.const A PUnit.unit
    invFun := ContinuousMap.const PUnit a₀
    left_inv := ha₀.symm
    right_inv := ContinuousMap.Homotopic.refl _ }⟩

private lemma contractibleSpace_of_homotopyEquiv_punit {A : Type u} [TopologicalSpace A]
    (e : A ≃ₕ PUnit.{v + 1}) : ContractibleSpace A :=
  let _ := contractibleSpace_punit_univ.{v}
  e.contractibleSpace

/-- `IsWedgeOfSpheres` is invariant under homotopy equivalence (across universes). -/
theorem isWedgeOfSpheres_of_homotopyEquiv {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (e : Y₁ ≃ₕ Y₂) (h : IsWedgeOfSpheres Y₁) :
    IsWedgeOfSpheres Y₂ := by
  obtain ⟨α, hF, d, ⟨eW⟩⟩ := h
  exact ⟨α, hF, d, ⟨e.symm.trans eW⟩⟩

/-- A point `PUnit` satisfies `IsWedgeOfSpheres` (as the empty wedge sum). -/
theorem isWedgeOfSpheres_punit : IsWedgeOfSpheres PUnit.{u + 1} :=
  ⟨Empty, inferInstance, Empty.elim,
    ⟨punitHomeomorph.{u, 0}.toHomotopyEquiv.trans
      (TauCeti.WedgeSum.isEmptyHomeomorphPUnit
        (fun a : Empty ↦ sphereBase (Empty.elim a))).symm.toHomotopyEquiv⟩⟩

/-- Every sphere `S^d` satisfies `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_sphere (d : ℕ) :
    IsWedgeOfSpheres (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  ⟨PUnit, inferInstance, fun _ ↦ d,
    ⟨(TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit ↦ sphereBase d)).symm.toHomotopyEquiv⟩⟩

/-- Every uniform wedge `nSphereWedge n k` satisfies `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_nSphereWedge (n k : ℕ) : IsWedgeOfSpheres (nSphereWedge n k) :=
  ⟨Fin n, inferInstance, fun _ ↦ k, ⟨.refl _⟩⟩

private def sphereFinCast {m n : ℕ} (h : m = n) :
    sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  h ▸ Homeomorph.refl _

private def sphereCast {m n : ℕ} (h : m = n) :
    sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  h ▸ Homeomorph.refl _

private lemma sphereCast_apply_sphereBase {m n : ℕ} (h : m = n) :
    sphereCast h (sphereBase m) = sphereBase n := by
  subst h; rfl

private lemma sphereCast_symm_apply {m n : ℕ} (h : m = n)
    (x : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :
    sphereCast h.symm (sphereCast h x) = x := by
  subst h; rfl

private def sphereJoinSphereHomeomorph (m n : ℕ) :
    TopJoin (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin ((m + n + 1) + 1))) 1 :=
  (Metric.sphereJoinHomeomorph (m + 1) (n + 1)).trans
    (TauCeti.sphereHomeomorphOfFinrankEq (by simp; omega))

private def wedgeSigmaHomeomorph {ι : Type} {α : ι → Type} {F : (Σ i, α i) → Type u}
    [∀ p, TopologicalSpace (F p)] (pt : ∀ p, F p) :
    TauCeti.WedgeSum (fun i : ι ↦ TauCeti.WedgeSum.base fun a : α i ↦ pt ⟨i, a⟩) ≃ₜ
      TauCeti.WedgeSum pt :=
  let q := fun i : ι ↦ TauCeti.WedgeSum.base fun a : α i ↦ pt ⟨i, a⟩
  let toF : C(TauCeti.WedgeSum q, TauCeti.WedgeSum pt) := TauCeti.WedgeSum.lift
    (fun i ↦ TauCeti.WedgeSum.lift (fun a ↦ TauCeti.WedgeSum.incl pt ⟨i, a⟩)
      (TauCeti.WedgeSum.base pt) fun _ ↦ TauCeti.WedgeSum.incl_apply_self _)
    (TauCeti.WedgeSum.base pt) fun _ ↦ TauCeti.WedgeSum.lift_base _ _ _
  let invF : C(TauCeti.WedgeSum pt, TauCeti.WedgeSum q) := TauCeti.WedgeSum.lift
    (fun p ↦ (TauCeti.WedgeSum.incl q p.1).comp
      (TauCeti.WedgeSum.incl (fun a' : α p.1 ↦ pt ⟨p.1, a'⟩) p.2))
    (TauCeti.WedgeSum.base q) fun ⟨i, a⟩ ↦ by
      change TauCeti.WedgeSum.incl q i
        (TauCeti.WedgeSum.incl (fun a' : α i ↦ pt ⟨i, a'⟩) a (pt ⟨i, a⟩)) = TauCeti.WedgeSum.base q
      rw [TauCeti.WedgeSum.incl_apply_self (x := fun a' : α i ↦ pt ⟨i, a'⟩) a]
      exact TauCeti.WedgeSum.incl_apply_self i
  { toFun := toF, invFun := invF, continuous_toFun := toF.2, continuous_invFun := invF.2
    left_inv w := by
      dsimp only [toF, invF, q]
      induction w using TauCeti.WedgeSum.ind with
      | base => simp
      | incl i u =>
        induction u using TauCeti.WedgeSum.ind with
        | base =>
          simp only [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_base]
          exact (TauCeti.WedgeSum.incl_apply_self _).symm
        | incl a x =>
          rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl]
          rfl
    right_inv w := by
      dsimp only [toF, invF, q]
      induction w using TauCeti.WedgeSum.ind with
      | base => simp
      | incl p x =>
        rw [TauCeti.WedgeSum.lift_incl]
        change TauCeti.WedgeSum.lift _ _ _ (TauCeti.WedgeSum.incl q p.1
          (TauCeti.WedgeSum.incl (fun a' ↦ pt ⟨p.1, a'⟩) p.2 x)) = _
        rw [TauCeti.WedgeSum.lift_incl, TauCeti.WedgeSum.lift_incl] }

/-- Distributivity of `TopJoin` over two nonempty finite sphere wedges:
`(⋁_{a : α} S^{d a}) * (⋁_{b : β} S^{e b}) ≃ₕ ⋁_{p : α × β} S^{d p.1 + e p.2 + 1}`. -/
theorem wedge_sphere_join_homotopyEquiv {α β : Type} [Finite α] [Nonempty α]
    [Finite β] [Nonempty β] (d : α → ℕ) (e : β → ℕ) :
    Nonempty (TopJoin (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a))
        (TauCeti.WedgeSum fun b : β ↦ sphereBase (e b)) ≃ₕ
      TauCeti.WedgeSum fun p : α × β ↦ sphereBase (d p.1 + e p.2 + 1)) := by
  let ptA := fun a : α ↦ sphereBase (d a)
  let ptB := fun b : β ↦ sphereBase (e b)
  let Y := TauCeti.WedgeSum ptB
  let _ (a : α) := sphereFinCW (d a); let _ (b : β) := sphereFinCW (e b)
  have _ (a : α) := sphereFinFinite (d a); have _ (b : β) := sphereFinFinite (e b)
  let _ : CWComplex (univ : Set Y) :=
    TauCeti.WedgeSum.cwComplexUniv ptB fun b ↦ sphereBase_mem_skeletonLT_one (e b)
  have _ : RelCWComplex.Finite (univ : Set Y) :=
    TauCeti.WedgeSum.finite_cwComplexUniv ptB fun b ↦ sphereBase_mem_skeletonLT_one (e b)
  obtain ⟨eOuter⟩ := wedgeSum_join_homotopyEquiv ptA
    (fun a ↦ sphereBase_mem_skeletonLT_one (d a)) Y
  have hInner (a : α) : Nonempty (TopJoin (sphere (0 : EuclideanSpace ℝ (Fin (d a + 1))) 1) Y ≃ₕ
      TauCeti.WedgeSum fun b : β ↦ sphereBase (d a + e b + 1)) := by
    obtain ⟨eComm⟩ := wedgeSum_join_homotopyEquiv ptB (fun b ↦ sphereBase_mem_skeletonLT_one (e b))
      (sphere (0 : EuclideanSpace ℝ (Fin (d a + 1))) 1)
    have _ (b : β) : PathConnectedSpace
        (sphere (0 : EuclideanSpace ℝ (Fin ((d a + e b + 1) + 1))) 1) :=
      sphere_pathConnectedSpace (by omega)
    obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
      (fun _ ↦ isClosed_singleton)
      (fun b ↦ hep_inl_pj (sphereBase_mem_skeletonLT_one (e b)))
      (fun _ ↦ isClosed_singleton) (fun b ↦ sphereBase_hep (d a + e b + 1))
      (fun b ↦ (TopJoin.commHomeomorph.trans
        (sphereJoinSphereHomeomorph (d a) (e b))).toHomotopyEquiv)
    exact ⟨(TopJoin.commHomeomorph.toHomotopyEquiv.trans eComm).trans eC⟩
  let eIn : ∀ a : α, TopJoin (sphere (0 : EuclideanSpace ℝ (Fin (d a + 1))) 1) Y ≃ₕ
      TauCeti.WedgeSum fun b : β ↦ sphereBase (d a + e b + 1) :=
    fun a ↦ (hInner a).some
  have _ (a : α) : PathConnectedSpace
      (TauCeti.WedgeSum fun b : β ↦ sphereBase (d a + e b + 1)) := by
    have _ (b : β) := sphere_pathConnectedSpace (d := d a + e b + 1) (by omega)
    exact TauCeti.WedgeSum.instPathConnectedSpace
  obtain ⟨eComb⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton) (fun a ↦ hep_inl_pj (sphereBase_mem_skeletonLT_one (d a)))
    (fun _ ↦ isClosed_singleton)
    (fun a ↦ TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
      fun b ↦ sphereBase_hep (d a + e b + 1))
    eIn
  let ptProd : ∀ p : α × β, sphere (0 : EuclideanSpace ℝ (Fin ((d p.1 + e p.2 + 1) + 1))) 1 :=
    fun p ↦ sphereBase (d p.1 + e p.2 + 1)
  exact ⟨(eOuter.trans eComb).trans
    ((wedgeSigmaHomeomorph fun p : Σ a : α, β ↦ sphereBase (d p.1 + e p.2 + 1)).trans
      (TauCeti.WedgeSum.equivHomeomorph ptProd (Equiv.sigmaEquivProd α β))).toHomotopyEquiv⟩

/-- Suspension of a nonempty finite sphere wedge:
`Σ (⋁_{a : α} S^{d a}) ≃ₕ ⋁_{a : α} S^{d a + 1}`. -/
theorem wedge_sphere_suspension_homotopyEquiv {α : Type} [Finite α] [Nonempty α] (d : α → ℕ) :
    Nonempty (TauCeti.UnreducedSuspension (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a)) ≃ₕ
      TauCeti.WedgeSum fun a : α ↦ sphereBase (d a + 1)) := by
  let _ (a : α) := sphereFinCW (d a); have _ (a : α) := sphereFinFinite (d a)
  obtain ⟨eS⟩ := wedgeSum_suspension_homotopyEquiv
    (fun a : α ↦ sphereBase (d a)) fun a ↦ sphereBase_mem_skeletonLT_one (d a)
  have _ (a : α) : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (d a + 2))) 1) :=
    sphere_pathConnectedSpace (by omega)
  obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton)
    (fun _ ↦ TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (fun _ ↦ isClosed_singleton) (fun a ↦ sphereBase_hep (d a + 1))
    (fun a ↦ (TauCeti.sphereSuspensionHomeomorph (d a + 1)).toHomotopyEquiv)
  exact ⟨eS.trans eC⟩

private lemma topJoin_contractible_left {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [ContractibleSpace A] : Nonempty (TopJoin A B ≃ₕ PUnit.{1}) := by
  obtain ⟨eA⟩ := homotopyEquiv_punit_of_contractible.{u, u} (A := A)
  have _ : ContractibleSpace (TopJoin PUnit.{u + 1} B) := TopJoin.contractibleSpace_punit_left B
  obtain ⟨eP⟩ := homotopyEquiv_punit_of_contractible.{u, 0} (A := TopJoin PUnit.{u + 1} B)
  exact ⟨(TopJoin.homotopyEquivCongr eA (.refl B)).trans eP⟩

/-- Unreduced suspension preserves `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_unreducedSuspension {Y : Type u} [TopologicalSpace Y]
    (h : IsWedgeOfSpheres Y) : IsWedgeOfSpheres (TauCeti.UnreducedSuspension Y) := by
  obtain ⟨α, hF, d, ⟨eW⟩⟩ := h
  by_cases hne : Nonempty α
  · obtain ⟨eS⟩ := wedge_sphere_suspension_homotopyEquiv d
    exact ⟨α, hF, fun a ↦ d a + 1, ⟨eW.unreducedSuspensionCongr.trans eS⟩⟩
  · have _ : IsEmpty α := not_nonempty_iff.1 hne
    have _ : ContractibleSpace (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a)) :=
      contractibleSpace_of_homotopyEquiv_punit
        (TauCeti.WedgeSum.isEmptyHomeomorphPUnit _).toHomotopyEquiv
    have _ : ContractibleSpace Y := eW.contractibleSpace
    have _ : ContractibleSpace (TauCeti.UnreducedSuspension Y) :=
      TauCeti.UnreducedSuspension.contractibleSpace_of_contractible
    obtain ⟨eP⟩ := homotopyEquiv_punit_of_contractible.{u, 0} (A := TauCeti.UnreducedSuspension Y)
    exact isWedgeOfSpheres_of_homotopyEquiv eP.symm isWedgeOfSpheres_punit

/-- Topological join preserves `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_topJoin {Y₁ : Type u} {Y₂ : Type v}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (h₁ : IsWedgeOfSpheres Y₁) (h₂ : IsWedgeOfSpheres Y₂) :
    IsWedgeOfSpheres (TopJoin (ULift.{v} Y₁) (ULift.{u} Y₂)) := by
  obtain ⟨α, hFα, d, ⟨e₁⟩⟩ := h₁
  obtain ⟨β, hFβ, e, ⟨e₂⟩⟩ := h₂
  by_cases hα : Nonempty α
  · by_cases hβ : Nonempty β
    · obtain ⟨eJ⟩ := wedge_sphere_join_homotopyEquiv d e
      let f₁ := Homeomorph.ulift.{v}.toHomotopyEquiv.trans e₁
      let f₂ := Homeomorph.ulift.{u}.toHomotopyEquiv.trans e₂
      have eJ' : TopJoin (ULift.{v} Y₁) (ULift.{u} Y₂) ≃ₕ
          TopJoin (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a))
            (TauCeti.WedgeSum fun b : β ↦ sphereBase (e b)) :=
        TopJoin.homotopyEquivCongr f₁ f₂
      exact ⟨α × β, inferInstance, fun p ↦ d p.1 + e p.2 + 1, ⟨eJ'.trans eJ⟩⟩
    · have _ : IsEmpty β := not_nonempty_iff.1 hβ
      have _ : ContractibleSpace (TauCeti.WedgeSum fun b : β ↦ sphereBase (e b)) :=
        contractibleSpace_of_homotopyEquiv_punit
          (TauCeti.WedgeSum.isEmptyHomeomorphPUnit _).toHomotopyEquiv
      have _ : ContractibleSpace (ULift.{u} Y₂) :=
        (Homeomorph.ulift.toHomotopyEquiv.trans e₂).contractibleSpace
      obtain ⟨eP⟩ := topJoin_contractible_left
        (A := ULift.{u} Y₂) (B := ULift.{v} Y₁)
      exact isWedgeOfSpheres_of_homotopyEquiv
        (TopJoin.commHomeomorph.toHomotopyEquiv.trans eP).symm isWedgeOfSpheres_punit
  · have _ : IsEmpty α := not_nonempty_iff.1 hα
    have _ : ContractibleSpace (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a)) :=
      contractibleSpace_of_homotopyEquiv_punit
        (TauCeti.WedgeSum.isEmptyHomeomorphPUnit _).toHomotopyEquiv
    have _ : ContractibleSpace (ULift.{v} Y₁) :=
      (Homeomorph.ulift.toHomotopyEquiv.trans e₁).contractibleSpace
    obtain ⟨eP⟩ := topJoin_contractible_left (A := ULift.{v} Y₁) (B := ULift.{u} Y₂)
    exact isWedgeOfSpheres_of_homotopyEquiv eP.symm isWedgeOfSpheres_punit

/-- Iterated join power `joinPow Y p` (`1 ≤ p`) preserves `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_joinPow {Y : Type u} [TopologicalSpace Y]
    (h : IsWedgeOfSpheres Y) : ∀ {p : ℕ}, 1 ≤ p → IsWedgeOfSpheres (TopJoin.joinPow Y p)
  | 0, hp => by omega
  | 1, _ => h
  | p + 2, _ => by
    have ih := isWedgeOfSpheres_joinPow h (by omega : 1 ≤ p + 1)
    have hJoin := isWedgeOfSpheres_topJoin ih h
    have eU : TopJoin (ULift.{u} (TopJoin.joinPow Y (p + 1))) (ULift.{u} Y) ≃ₜ
        TopJoin.joinPow Y (p + 2) :=
      (TopJoin.congrHomeomorph Homeomorph.ulift Homeomorph.ulift).trans
        (TopJoin.joinPowSuccHomeomorph Y (p + 1)).symm
    exact isWedgeOfSpheres_of_homotopyEquiv eU.toHomotopyEquiv hJoin

private def indexedTopJoinFinHomeomorphJoinPow (X : Type u) [TopologicalSpace X]
    [CompactSpace X] [T2Space X] :
    ∀ n : ℕ, IndexedTopJoin (fun _ : Fin n ↦ X) ≃ₜ TopJoin.joinPow X n
  | 0 =>
    let _ : IsEmpty (IndexedTopJoin fun _ : Fin 0 ↦ X) :=
      IndexedTopJoin.isEmpty_of_forall fun i ↦ Fin.elim0 i
    let _ : IsEmpty (TopJoin.joinPow X 0) := inferInstanceAs (IsEmpty PEmpty)
    let _ : DiscreteTopology (IndexedTopJoin fun _ : Fin 0 ↦ X) := Finite.instDiscreteTopology
    let _ : DiscreteTopology (TopJoin.joinPow X 0) := Finite.instDiscreteTopology
    ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  | 1 => IndexedTopJoin.uniqueHomeomorph
  | n + 2 =>
    (IndexedTopJoin.topJoinFinSuccHomeomorph (X := fun _ : Fin (n + 2) ↦ X)).symm.trans
      ((TopJoin.congrHomeomorph (indexedTopJoinFinHomeomorphJoinPow X (n + 1))
        (Homeomorph.refl X)).trans (TopJoin.joinPowSuccHomeomorph X (n + 1)).symm)

/-- Flattening `splittingTerm (fun _ : ι ↦ X) r k` to
`TopJoin.iterSuspension r (joinPow X (∑ i, k i))`. -/
def splittingTerm_homeomorph_iterSuspension_joinPow {ι : Type w} [Fintype ι] (X : Type u)
    [TopologicalSpace X] [CompactSpace X] [T2Space X] (r : ℕ) (k : ι → ℕ) :
    splittingTerm (fun _ : ι ↦ X) r k ≃ₜ
      TopJoin.iterSuspension r (ULift.{w} (TopJoin.joinPow X (∑ i, k i))) := by
  let eFib : ∀ i : ι, TopJoin.joinPow X (k i) ≃ₜ IndexedTopJoin fun _ : Fin (k i) ↦ X :=
    fun i ↦ (indexedTopJoinFinHomeomorphJoinPow X (k i)).symm
  let eIdx : Fin (∑ i : ι, k i) ≃ Σ i : ι, Fin (k i) :=
    (finCongr (by simp [Fintype.card_sigma])).trans
      (Fintype.equivFin (Σ i : ι, Fin (k i))).symm
  let eJoin : IndexedTopJoin (fun i : ι ↦ TopJoin.joinPow X (k i)) ≃ₜ
      ULift.{w} (TopJoin.joinPow X (∑ i, k i)) :=
    ((IndexedTopJoin.congrHomeomorph eFib).trans
      (IndexedTopJoin.sigmaHomeomorph (X := fun _ : Σ i : ι, Fin (k i) ↦ X))).trans
      (((IndexedTopJoin.equivHomeomorph (Y := fun _ ↦ X) eIdx).symm.trans
        (indexedTopJoinFinHomeomorphJoinPow X (∑ i, k i))).trans Homeomorph.ulift.symm)
  exact TopJoin.iterSuspensionHomeomorphCongr eJoin r

/-- `splittingTerm (fun _ : ι ↦ Y) r k` preserves `IsWedgeOfSpheres` whenever `1 ≤ r + ∑ i, k i`. -/
theorem isWedgeOfSpheres_splittingTerm {ι : Type w} [Fintype ι] {Y : Type u} [TopologicalSpace Y]
    (h : IsWedgeOfSpheres Y) (r : ℕ) (k : ι → ℕ) (h1 : 1 ≤ r + ∑ i : ι, k i) :
    IsWedgeOfSpheres (splittingTerm (fun _ : ι ↦ Y) r k) := by
  obtain ⟨α, hF, d, ⟨eW⟩⟩ := h
  let W := TauCeti.WedgeSum fun a : α ↦ sphereBase (d a)
  let _ (a : α) := sphereFinCW (d a); have _ (a : α) := sphereFinFinite (d a)
  let _ : CWComplex (univ : Set W) :=
    TauCeti.WedgeSum.cwComplexUniv _ fun a ↦ sphereBase_mem_skeletonLT_one (d a)
  have _ : RelCWComplex.Finite (univ : Set W) :=
    TauCeti.WedgeSum.finite_cwComplexUniv _ fun a ↦ sphereBase_mem_skeletonLT_one (d a)
  have _ : CompactSpace W := isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C :=
    (univ : Set W)))
  have _ : CompactSpace (ULift.{u} W) := Homeomorph.ulift.symm.compactSpace
  have _ : T2Space (ULift.{u} W) := Homeomorph.ulift.symm.t2Space
  have hWU : IsWedgeOfSpheres (ULift.{u} W) :=
    ⟨α, hF, d, ⟨Homeomorph.ulift.toHomotopyEquiv⟩⟩
  have hIter : ∀ {p : ℕ} (s : ℕ), 1 ≤ s + p →
      IsWedgeOfSpheres
        (TopJoin.iterSuspension s (ULift.{w} (TopJoin.joinPow (ULift.{u} W) p))) := by
    intro p s hs
    cases p with
    | zero =>
      have hs1 : 1 ≤ s := by omega
      obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hs1
      have _ : IsEmpty (ULift.{w} (TopJoin.joinPow (ULift.{u} W) 0)) :=
        inferInstanceAs (IsEmpty (ULift.{w} PEmpty.{u + 1}))
      have _ : CompactSpace (ULift.{w} (TopJoin.joinPow (ULift.{u} W) 0)) :=
        inferInstanceAs (CompactSpace (ULift.{w} PEmpty.{u + 1}))
      let eSph : TopJoin.iterSuspension s (ULift.{w} (TopJoin.joinPow (ULift.{u} W) 0)) ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin (s' + 1))) 1 :=
        ((TopJoin.iterSuspensionHomeomorphJoinSphereULift s).trans
          TopJoin.homeomorphEmptyLeft).trans
          (Homeomorph.ulift.trans (sphereFinCast (by omega : s = s' + 1)))
      exact isWedgeOfSpheres_of_homotopyEquiv eSph.symm.toHomotopyEquiv (isWedgeOfSpheres_sphere s')
    | succ p' =>
      have hPow : IsWedgeOfSpheres (ULift.{w} (TopJoin.joinPow (ULift.{u} W) (p' + 1))) :=
        isWedgeOfSpheres_of_homotopyEquiv Homeomorph.ulift.symm.toHomotopyEquiv
          (isWedgeOfSpheres_joinPow hWU (by omega : 1 ≤ p' + 1))
      clear hs
      induction s with
      | zero => exact hPow
      | succ s' ihs => exact isWedgeOfSpheres_unreducedSuspension ihs
  have eSplit : splittingTerm (fun _ : ι ↦ Y) r k ≃ₕ
      splittingTerm (fun _ : ι ↦ ULift.{u} W) r k :=
    TopJoin.iterSuspensionHomotopyCongr
      (IndexedTopJoin.homotopyEquivCongr fun i ↦
        TopJoin.joinPowHomotopyCongr (eW.trans Homeomorph.ulift.symm.toHomotopyEquiv) (k i)) r
  let eIdx : ULift.{w} (Fin (Fintype.card ι)) ≃ ι := Equiv.ulift.trans (Fintype.equivFin ι).symm
  have hsum : ∑ j : ULift.{w} (Fin (Fintype.card ι)), k (eIdx j) = ∑ i : ι, k i :=
    Fintype.sum_equiv eIdx _ _ fun _ ↦ rfl
  let eFin : splittingTerm (fun _ : ι ↦ ULift.{u} W) r k ≃ₜ
      splittingTerm (fun _ : ULift.{w} (Fin (Fintype.card ι)) ↦ ULift.{u} W) r
        (fun j ↦ k (eIdx j)) :=
    TopJoin.iterSuspensionHomeomorphCongr
      (IndexedTopJoin.equivHomeomorph
        (Y := fun i ↦ TopJoin.joinPow (ULift.{u} W) (k i)) eIdx).symm r
  let eSumCast :
      TopJoin.joinPow (ULift.{u} W) (∑ j : ULift.{w} (Fin (Fintype.card ι)), k (eIdx j)) ≃ₜ
        TopJoin.joinPow (ULift.{u} W) (∑ i : ι, k i) :=
    Eq.rec (motive := fun n _ ↦
      TopJoin.joinPow (ULift.{u} W)
          (∑ j : ULift.{w} (Fin (Fintype.card ι)), k (eIdx j)) ≃ₜ
        TopJoin.joinPow (ULift.{u} W) n) (Homeomorph.refl _) hsum
  let eFlat : splittingTerm (fun _ : ι ↦ ULift.{u} W) r k ≃ₜ
      TopJoin.iterSuspension r (ULift.{w} (TopJoin.joinPow (ULift.{u} W) (∑ i, k i))) :=
    (eFin.trans (splittingTerm_homeomorph_iterSuspension_joinPow (ULift.{u} W) r
      (fun j ↦ k (eIdx j)))).trans
      (TopJoin.iterSuspensionHomeomorphCongr
        ((Homeomorph.ulift.trans eSumCast).trans Homeomorph.ulift.symm) r)
  exact isWedgeOfSpheres_of_homotopyEquiv
    (eSplit.trans eFlat.toHomotopyEquiv).symm (hIter r h1)

/-- Any finite wedge sum of path-connected `IsWedgeOfSpheres` summands with `0`-cell basepoints
satisfies `IsWedgeOfSpheres`. -/
private lemma sphereZeroBase_neg_ne : -sphereBase 0 ≠ sphereBase 0 := by
  intro h
  have h1 := congrArg (fun p : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦
    (p : EuclideanSpace ℝ (Fin 1)) 0) h
  change (-((sphereBase 0 : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1))) 0 = _ at h1
  rw [PiLp.neg_apply, sphereBase, TauCeti.coe_sphereNorthPole, PiLp.single_apply] at h1
  norm_num at h1

private lemma pathConnectedSpace_of_homotopyEquiv {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [PathConnectedSpace A] (e : A ≃ₕ B) :
    PathConnectedSpace B := by
  have _ : Nonempty B := ⟨e.toFun (Classical.arbitrary A)⟩
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  obtain ⟨H⟩ := e.right_inv
  have hx : Joined (e.toFun (e.invFun x)) x := ⟨H.evalAt x⟩
  have hy : Joined (e.toFun (e.invFun y)) y := ⟨H.evalAt y⟩
  have hxy : Joined (e.toFun (e.invFun x)) (e.toFun (e.invFun y)) :=
    (PathConnectedSpace.joined _ _).map e.toFun.continuous
  exact hx.symm.trans (hxy.trans hy)

private lemma pos_dim_of_pathConnected_wedgeSum {α : Type} {d : α → ℕ}
    [PathConnectedSpace (TauCeti.WedgeSum fun a : α ↦ sphereBase (d a))] (a : α) :
    1 ≤ d a := by
  by_contra h0
  have hd0 : d a = 0 := by omega
  let pt := fun b : α ↦ sphereBase (d b)
  let neg0 : sphere (0 : EuclideanSpace ℝ (Fin (d a + 1))) 1 := sphereCast hd0.symm (-sphereBase 0)
  have hne : neg0 ≠ pt a := by
    intro h
    have h0' := congrArg (sphereCast hd0) h
    have heqL : sphereCast hd0 neg0 = -sphereBase 0 :=
      sphereCast_symm_apply hd0.symm (-sphereBase 0)
    have heqR : sphereCast hd0 (pt a) = sphereBase 0 := sphereCast_apply_sphereBase hd0
    rw [heqL, heqR] at h0'
    exact sphereZeroBase_neg_ne h0'
  let w₀ : TauCeti.WedgeSum pt := TauCeti.WedgeSum.incl pt a neg0
  have hdisc : DiscreteTopology (sphere (0 : EuclideanSpace ℝ (Fin (d a + 1))) 1) :=
    hd0 ▸ sphere_discrete_zero
  have hpre_self : TauCeti.WedgeSum.incl pt a ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) = {neg0} := by
    ext y; exact TauCeti.WedgeSum.incl_inj
  have hpre_ne (b : α) (hba : b ≠ a) :
      TauCeti.WedgeSum.incl pt b ⁻¹' ({w₀} : Set (TauCeti.WedgeSum pt)) = ∅ := by
    ext y; simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
    intro hy
    rcases TauCeti.WedgeSum.incl_eq_incl_iff.1 hy with ⟨_, hxa⟩ | hsig
    · exact hne hxa
    · exact hba (congrArg Sigma.fst hsig)
  have hclopen : IsClopen ({w₀} : Set (TauCeti.WedgeSum pt)) :=
    ⟨TauCeti.WedgeSum.isClosed_iff.2 fun b ↦ by
      by_cases hba : b = a
      · subst hba; rw [hpre_self]; exact @isClosed_discrete _ _ hdisc _
      · rw [hpre_ne b hba]; exact isClosed_empty,
    TauCeti.WedgeSum.isOpen_iff.2 fun b ↦ by
      by_cases hba : b = a
      · subst hba; rw [hpre_self]; exact @isOpen_discrete _ _ hdisc _
      · rw [hpre_ne b hba]; exact isOpen_empty⟩
  rcases isClopen_iff.1 hclopen with h | h
  · exact (Set.ext_iff.1 h w₀).1 rfl
  · have hwb : w₀ = TauCeti.WedgeSum.base pt :=
      (Set.ext_iff.1 h (TauCeti.WedgeSum.base pt)).2 (mem_univ _) |>.symm
    exact hne (TauCeti.WedgeSum.incl_eq_base_iff.1 hwb)

/-- Any finite wedge sum of path-connected `IsWedgeOfSpheres` summands with `0`-cell basepoints
satisfies `IsWedgeOfSpheres`. -/
theorem isWedgeOfSpheres_wedgeSum {ι : Type} [Finite ι]
    {F : ι → Type u} [∀ i, TopologicalSpace (F i)] [∀ i, T2Space (F i)]
    [∀ i, PathConnectedSpace (F i)] (pt : ∀ i, F i)
    (hhep : ∀ i, TauCeti.HasHomotopyExtensionProperty ({pt i} : Set (F i)))
    (hW : ∀ i, IsWedgeOfSpheres (F i)) :
    IsWedgeOfSpheres (TauCeti.WedgeSum pt) := by
  classical
  let _ := Fintype.ofFinite ι
  choose α hFα d heW using hW
  let s : Set ι := {i : ι | Nonempty (α i)}
  have hContr : ∀ i, i ∉ s → ContractibleSpace (F i) := fun i hi ↦ by
    have hE : IsEmpty (α i) := not_nonempty_iff.1 hi
    obtain ⟨e⟩ := heW i
    have _ : ContractibleSpace (TauCeti.WedgeSum fun a : α i ↦ sphereBase (d i a)) :=
      contractibleSpace_of_homotopyEquiv_punit
        (TauCeti.WedgeSum.isEmptyHomeomorphPUnit _).toHomotopyEquiv
    exact e.contractibleSpace
  by_cases hs : Nonempty s
  · obtain ⟨eSub⟩ := TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible pt s
      fun i hi ↦ ⟨hContr i hi, hhep i⟩
    let fam : s → Type := fun i ↦ TauCeti.WedgeSum fun a : α i.1 ↦ sphereBase (d i.1 a)
    have hpcFam : ∀ i : s, PathConnectedSpace (fam i) := fun i ↦ by
      have _ : PathConnectedSpace (fam i) := pathConnectedSpace_of_homotopyEquiv (heW i.1).some
      have hpos : ∀ a : α i.1, 1 ≤ d i.1 a := fun a ↦ pos_dim_of_pathConnected_wedgeSum a
      have _ : ∀ a : α i.1, PathConnectedSpace
          (sphere (0 : EuclideanSpace ℝ (Fin (d i.1 a + 1))) 1) :=
        fun a ↦ sphere_pathConnectedSpace (hpos a)
      have _ : Nonempty (α i.1) := i.2
      exact TauCeti.WedgeSum.instPathConnectedSpace
    have hhepFam : ∀ i : s, TauCeti.HasHomotopyExtensionProperty
        ({TauCeti.WedgeSum.base fun a : α i.1 ↦ sphereBase (d i.1 a)} : Set (fam i)) :=
      fun i ↦ TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton)
        fun a ↦ sphereBase_hep (d i.1 a)
    obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
      (fun _ ↦ isClosed_singleton) (fun i ↦ hhep i.1)
      (fun _ ↦ isClosed_singleton) hhepFam fun i ↦ (heW i.1).some
    let _ : Fintype s := Subtype.fintype (fun i ↦ Nonempty (α i))
    exact ⟨Σ i : s, α i.1, inferInstance, fun p ↦ d p.1.1 p.2,
      ⟨(eSub.trans eC).trans (wedgeSigmaHomeomorph
        (fun p : Σ i : s, α i.1 ↦ sphereBase (d p.1.1 p.2))).toHomotopyEquiv⟩⟩
  · by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      have hi₀ : i₀ ∉ s := fun h ↦ hs ⟨⟨i₀, h⟩⟩
      obtain ⟨eSub⟩ := TauCeti.WedgeSum.homotopyEquivSubfamily_of_contractible pt ({i₀} : Set ι)
        fun i hi ↦ ⟨hContr i (fun hmem ↦ hs ⟨⟨i, hmem⟩⟩), hhep i⟩
      have _ : ContractibleSpace (F i₀) := hContr i₀ hi₀
      have _ : ContractibleSpace (TauCeti.WedgeSum fun i : ({i₀} : Set ι) ↦ pt i.1) :=
        (TauCeti.WedgeSum.uniqueHomeomorph (fun i : ({i₀} : Set ι) ↦ pt i.1)).contractibleSpace
      have _ : ContractibleSpace (TauCeti.WedgeSum pt) := eSub.contractibleSpace
      obtain ⟨eP⟩ := homotopyEquiv_punit_of_contractible.{u, 0} (A := TauCeti.WedgeSum pt)
      exact isWedgeOfSpheres_of_homotopyEquiv eP.symm isWedgeOfSpheres_punit
    · have _ : IsEmpty ι := not_nonempty_iff.1 hι
      exact isWedgeOfSpheres_of_homotopyEquiv
        (TauCeti.WedgeSum.isEmptyHomeomorphPUnit pt).symm.toHomotopyEquiv isWedgeOfSpheres_punit

private def nSphereWedgeCast {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ = n₂) (hk : k₁ = k₂) :
    nSphereWedge n₁ k₁ ≃ₜ nSphereWedge n₂ k₂ :=
  hn ▸ hk ▸ Homeomorph.refl _

/-- Exact homotopy type of iterated join powers of a uniform sphere wedge:
`(⋁_n S^k)^{*p} ≃ₕ ⋁_{n^p} S^{p(k+1)-1}` for all `1 ≤ p` (including `n = 0` and `k = 0`). -/
theorem joinPow_nSphereWedge_homotopyEquiv {n k : ℕ} :
    ∀ {p : ℕ}, 1 ≤ p →
      Nonempty (TopJoin.joinPow (nSphereWedge n k) p ≃ₕ nSphereWedge (n ^ p) (p * (k + 1) - 1))
  | 0, hp => by omega
  | 1, _ => ⟨(nSphereWedgeCast (pow_one n).symm (by simp)).toHomotopyEquiv⟩
  | p + 2, _ => by
    obtain ⟨eIH⟩ := joinPow_nSphereWedge_homotopyEquiv (n := n) (k := k) (p := p + 1) (by omega)
    have eStep : TopJoin.joinPow (nSphereWedge n k) (p + 2) ≃ₕ
        TopJoin (nSphereWedge (n ^ (p + 1)) ((p + 1) * (k + 1) - 1)) (nSphereWedge n k) :=
      (TopJoin.joinPowSuccHomeomorph (nSphereWedge n k) (p + 1)).toHomotopyEquiv.trans
        (TopJoin.homotopyEquivCongr eIH (.refl _))
    cases n with
    | zero =>
      have h0a : (0 : ℕ) ^ (p + 1) = 0 := zero_pow (by omega)
      have h0b : (0 : ℕ) ^ (p + 2) = 0 := zero_pow (by omega)
      have _ : ContractibleSpace (nSphereWedge (0 ^ (p + 1)) ((p + 1) * (k + 1) - 1)) :=
        contractibleSpace_of_homotopyEquiv_punit
          ((nSphereWedgeCast h0a rfl).trans (nSphereWedge_zero_homeomorph _)).toHomotopyEquiv
      obtain ⟨eP⟩ := topJoin_contractible_left
        (A := nSphereWedge (0 ^ (p + 1)) ((p + 1) * (k + 1) - 1)) (B := nSphereWedge 0 k)
      exact ⟨(eStep.trans eP).trans
        ((nSphereWedgeCast h0b rfl).trans (nSphereWedge_zero_homeomorph _)).symm.toHomotopyEquiv⟩
    | succ n' =>
      have hnpos : 1 ≤ (n' + 1) ^ (p + 1) := Nat.one_le_pow _ _ (by omega)
      have _ : Nonempty (Fin ((n' + 1) ^ (p + 1))) := Fin.pos_iff_nonempty.1 hnpos
      have _ : Nonempty (Fin (n' + 1)) := ⟨0⟩
      obtain ⟨eJ⟩ := wedge_sphere_join_homotopyEquiv
        (fun _ : Fin ((n' + 1) ^ (p + 1)) ↦ (p + 1) * (k + 1) - 1)
        (fun _ : Fin (n' + 1) ↦ k)
      have hdim : ((p + 1) * (k + 1) - 1) + k + 1 = (p + 2) * (k + 1) - 1 := by
        have hm1 : 1 ≤ (p + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
        have hm2 : (p + 2) * (k + 1) = (p + 1) * (k + 1) + (k + 1) := by ring
        omega
      let eIdx : Fin ((n' + 1) ^ (p + 1)) × Fin (n' + 1) ≃ Fin ((n' + 1) ^ (p + 2)) :=
        finProdFinEquiv.trans (finCongr (by rw [← pow_succ]))
      let eCast : TauCeti.WedgeSum (fun _ : Fin ((n' + 1) ^ (p + 1)) × Fin (n' + 1) ↦
            sphereBase (((p + 1) * (k + 1) - 1) + k + 1)) ≃ₜ
          TauCeti.WedgeSum (fun _ : Fin ((n' + 1) ^ (p + 1)) × Fin (n' + 1) ↦
            sphereBase ((p + 2) * (k + 1) - 1)) :=
        TauCeti.WedgeSum.congrHomeomorph (fun _ ↦ sphereCast hdim) fun _ ↦ by
          dsimp only [sphereCast]; revert hdim
          generalize ((p + 1) * (k + 1) - 1) + k + 1 = d₁; intro hd; subst hd; rfl
      let eW : TauCeti.WedgeSum (fun _ : Fin ((n' + 1) ^ (p + 1)) × Fin (n' + 1) ↦
          sphereBase (((p + 1) * (k + 1) - 1) + k + 1)) ≃ₜ
          nSphereWedge ((n' + 1) ^ (p + 2)) ((p + 2) * (k + 1) - 1) :=
        eCast.trans (TauCeti.WedgeSum.equivHomeomorph
          (fun _ : Fin ((n' + 1) ^ (p + 2)) ↦ sphereBase ((p + 2) * (k + 1) - 1)) eIdx)
      exact ⟨(eStep.trans eJ).trans eW.toHomotopyEquiv⟩

private lemma iterSuspension_contractible {A : Type u} [TopologicalSpace A]
    [ContractibleSpace A] : ∀ r : ℕ, ContractibleSpace (TopJoin.iterSuspension r A)
  | 0 => inferInstanceAs (ContractibleSpace A)
  | r + 1 =>
    have _ := iterSuspension_contractible (A := A) r
    TauCeti.UnreducedSuspension.contractibleSpace_of_contractible

/-- Exact homotopy type of iterated unreduced suspensions of a uniform sphere wedge:
`Σ^r (⋁_n S^k) ≃ₕ ⋁_n S^{k + r}` for all `n, k, r : ℕ`. -/
theorem iterSuspension_nSphereWedge_homotopyEquiv (n k : ℕ) :
    ∀ r : ℕ, Nonempty (TopJoin.iterSuspension r (nSphereWedge n k) ≃ₕ nSphereWedge n (k + r))
  | 0 => ⟨(nSphereWedgeCast rfl (Nat.add_zero k).symm).toHomotopyEquiv⟩
  | r + 1 => by
    obtain ⟨eIH⟩ := iterSuspension_nSphereWedge_homotopyEquiv n k r
    cases n with
    | zero =>
      have _ : ContractibleSpace (nSphereWedge 0 k) :=
        contractibleSpace_of_homotopyEquiv_punit (nSphereWedge_zero_homeomorph k).toHomotopyEquiv
      have _ : ContractibleSpace (TopJoin.iterSuspension (r + 1) (nSphereWedge 0 k)) :=
        iterSuspension_contractible (r + 1)
      obtain ⟨eP⟩ := homotopyEquiv_punit_of_contractible.{0, 0}
        (A := TopJoin.iterSuspension (r + 1) (nSphereWedge 0 k))
      exact ⟨eP.trans (nSphereWedge_zero_homeomorph (k + (r + 1))).symm.toHomotopyEquiv⟩
    | succ n' =>
      have _ : Nonempty (Fin (n' + 1)) := ⟨0⟩
      obtain ⟨eS⟩ := wedge_sphere_suspension_homotopyEquiv (fun _ : Fin (n' + 1) ↦ k + r)
      exact ⟨(eIH.unreducedSuspensionCongr.trans eS).trans
        (nSphereWedgeCast rfl (by omega)).toHomotopyEquiv⟩

/-- Exact homotopy type of `Σ^r ((⋁_n S^k)^{*p})` whenever `2 ≤ p + r`:
`Σ^r ((⋁_n S^k)^{*p}) ≃ₕ ⋁_{n^p} S^{p(k+1) + r - 1}`. -/
theorem iterSuspension_joinPow_nSphereWedge_homotopyEquiv {n k p r : ℕ} (h : 2 ≤ p + r) :
    Nonempty (TopJoin.iterSuspension r (TopJoin.joinPow (nSphereWedge n k) p) ≃ₕ
      nSphereWedge (n ^ p) (p * (k + 1) + r - 1)) := by
  cases p with
  | zero =>
    have hr : 1 ≤ r := by omega
    have _ : IsEmpty (TopJoin.joinPow (nSphereWedge n k) 0) := inferInstanceAs (IsEmpty PEmpty)
    have _ : CompactSpace (TopJoin.joinPow (nSphereWedge n k) 0) :=
      inferInstanceAs (CompactSpace PEmpty)
    have hdim : r = (0 * (k + 1) + r - 1) + 1 := by omega
    let eS : TopJoin.iterSuspension r (TopJoin.joinPow (nSphereWedge n k) 0) ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin ((0 * (k + 1) + r - 1) + 1))) 1 :=
      ((TopJoin.iterSuspensionHomeomorphJoinSphere r).trans TopJoin.homeomorphEmptyLeft).trans
        (sphereFinCast hdim)
    let eW : sphere (0 : EuclideanSpace ℝ (Fin ((0 * (k + 1) + r - 1) + 1))) 1 ≃ₜ
        nSphereWedge (n ^ 0) (0 * (k + 1) + r - 1) :=
      (nSphereWedge_one_homeomorph (0 * (k + 1) + r - 1)).symm.trans
        (nSphereWedgeCast (by simp) rfl)
    exact ⟨(eS.trans eW).toHomotopyEquiv⟩
  | succ p' =>
    obtain ⟨ePow⟩ := joinPow_nSphereWedge_homotopyEquiv (n := n) (k := k) (p := p' + 1) (by omega)
    obtain ⟨eSusp⟩ := iterSuspension_nSphereWedge_homotopyEquiv
      (n ^ (p' + 1)) ((p' + 1) * (k + 1) - 1) r
    have hdim : ((p' + 1) * (k + 1) - 1) + r = (p' + 1) * (k + 1) + r - 1 := by
      have hm : 1 ≤ (p' + 1) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      omega
    exact ⟨((TopJoin.iterSuspensionHomotopyCongr ePow r).trans eSusp).trans
      (nSphereWedgeCast rfl hdim).toHomotopyEquiv⟩

end WedgeOfSpheresClosure

end Papers.arxiv_2303_11984

end
