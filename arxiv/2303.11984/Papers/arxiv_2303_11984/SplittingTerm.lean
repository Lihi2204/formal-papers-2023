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

public import Papers.arxiv_2303_11984.CWPolyhedralHelpers

/-!
# Splitting Summands and `n`-ary Join/Suspension Wedge Distributivity

Elementary wedge summands `splittingTerm X r k = Σ^r (*_i X_i^{*k_i})` and `n`-ary Proposition 2.4
for wedge sums of finite Hausdorff CW complexes from Kengo Okura, *On the Homotopy Type of the
Polyhedral Join over the Independence Complex of a Forest* (`arXiv:2303.11984v1`).

## Main declarations

- `Papers.arxiv_2303_11984.splittingTerm`: elementary summand `Σ^r (*_i X_i^{*k_i})`.
- `Papers.arxiv_2303_11984.splittingTerm_join_homeomorph`,
  `Papers.arxiv_2303_11984.splittingTerm_simplex_homeomorph`,
  `Papers.arxiv_2303_11984.splittingTerm_sphere_homeomorph`,
  `Papers.arxiv_2303_11984.polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph`:
  homeomorphism identifications for elementary summands and single-vertex simplices.
- `Papers.arxiv_2303_11984.wedgeSum_join_homotopyEquiv`,
  `Papers.arxiv_2303_11984.wedgeSum_suspension_homotopyEquiv`: `n`-ary Proposition 2.4.
- `Papers.arxiv_2303_11984.circleCWComplex_pj`,
  `Papers.arxiv_2303_11984.circleFinite_pj`: finite CW structure on `Circle`.

## Source correspondence

- `main.tex` (`arXiv:2303.11984v1`, Section 2 & Theorem 1.1).

## Formalization notes

None.
-/

public section

noncomputable section

open Metric Set Topology Topology.RelCWComplex PreAbstractSimplicialComplex
open scoped ContinuousMap BigOperators

namespace Papers.arxiv_2303_11984

universe u v w

private lemma compactSpace_of_cw' {A : Type*} [TopologicalSpace A]
    [hCW : CWComplex (univ : Set A)] [hFin : RelCWComplex.Finite (univ : Set A)] :
    CompactSpace A :=
  isCompact_univ_iff.1 (CWComplex.isCompact_of_finite (C := (univ : Set A)))

private lemma exists_pos_of_sum_pos {ι : Type*} [Fintype ι] {k : ι → ℕ}
    (h : 1 ≤ ∑ i : ι, k i) : ∃ i : ι, 1 ≤ k i := by
  by_contra h0; push Not at h0
  have := Fintype.sum_eq_zero k fun i ↦ Nat.lt_one_iff.1 (h0 i); omega

/-- Finite CW complex structure on `Circle` transported from `TauCeti.WedgeSum`. -/
@[instance_reducible]
def circleCWComplex_pj : CWComplex (univ : Set Circle) :=
  homeomorphFiniteCWComplex.{0, 0}
    (TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit.{1} ↦ (1 : Circle)))

/-- Finiteness of `circleCWComplex_pj`. -/
theorem circleFinite_pj :
    let _ := circleCWComplex_pj; RelCWComplex.Finite (univ : Set Circle) :=
  homeomorphFiniteCWComplex_finite.{0, 0}
    (TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit.{1} ↦ (1 : Circle)))

/-- Elementary wedge summand `Σ^r (*_i X_i^{*k_i})` appearing in Theorem 1.1. -/
@[expose] def splittingTerm {ι : Type w} (X : ι → Type u) (r : ℕ) (k : ι → ℕ) :
    Type (max u w) :=
  TopJoin.iterSuspension r (IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) (k i))

/-- Definitional formula for `splittingTerm`. -/
theorem splittingTerm_def {ι : Type w} (X : ι → Type u) (r : ℕ) (k : ι → ℕ) :
    splittingTerm X r k =
      TopJoin.iterSuspension r (IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) (k i)) := rfl

/-- Topological space instance on `splittingTerm X r k`. -/
scoped instance instTopologicalSpaceSplittingTerm {ι : Type w} (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] (r : ℕ) (k : ι → ℕ) :
    TopologicalSpace (splittingTerm X r k) :=
  inferInstanceAs (TopologicalSpace (TopJoin.iterSuspension r
    (IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) (k i))))

scoped instance instT2SpaceSplittingTerm {ι : Type w} (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] (r : ℕ) (k : ι → ℕ) :
    T2Space (splittingTerm X r k) := iterSuspension_t2Space _ r

scoped instance instCompactSpaceSplittingTerm {ι : Type w} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] (r : ℕ) (k : ι → ℕ) :
    CompactSpace (splittingTerm X r k) := iterSuspension_compactSpace _ r

/-- Finite CW complex structure on `splittingTerm X r k`. -/
@[instance_reducible]
def instCWComplexUnivSplittingTerm {ι : Type w} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    (r : ℕ) (k : ι → ℕ) : CWComplex (univ : Set (splittingTerm X r k)) :=
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  let _ (i : ι) := joinPowCW (X i) (k i); have _ (i : ι) := joinPowFin (X i) (k i)
  let J := IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) (k i)
  let _ : CWComplex (univ : Set J) := IndexedTopJoin.cwComplexUniv
  have _ : RelCWComplex.Finite (univ : Set J) := IndexedTopJoin.finite_cwComplexUniv
  iterSuspensionCW J r

attribute [scoped instance] instCWComplexUnivSplittingTerm

scoped instance instFiniteSplittingTerm {ι : Type w} [Finite ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    (r : ℕ) (k : ι → ℕ) : RelCWComplex.Finite (univ : Set (splittingTerm X r k)) :=
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  Topology.RelCWComplex.finite_of_isCompact isCompact_univ

theorem splittingTerm_nonempty {ι : Type w} [Fintype ι] {X : ι → Type u}
    [∀ i, Nonempty (X i)] {r : ℕ} {k : ι → ℕ} (h : 1 ≤ r + ∑ i : ι, k i) :
    Nonempty (splittingTerm X r k) := by
  cases r with
  | zero =>
    obtain ⟨i, hi⟩ := exists_pos_of_sum_pos (by simpa using h)
    have _ := joinPow_nonempty (X := X i) (k i) hi
    exact IndexedTopJoin.nonempty_iff.2 ⟨i, inferInstance⟩
  | succ _ => exact ⟨TauCeti.UnreducedSuspension.north⟩

theorem splittingTerm_pathConnectedSpace {ι : Type w} [Fintype ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)] [∀ i, T2Space (X i)]
    [∀ i, Nonempty (X i)] {r : ℕ} {k : ι → ℕ} (h : 2 ≤ r + ∑ i : ι, k i) :
    PathConnectedSpace (splittingTerm X r k) := by
  rcases r with _ | _ | r
  · rw [zero_add] at h
    by_cases htwo : ∃ i j : ι, i ≠ j ∧ 1 ≤ k i ∧ 1 ≤ k j
    · obtain ⟨i, j, hij, hi, hj⟩ := htwo
      have _ := joinPow_nonempty (X := X i) (k i) hi
      have _ := joinPow_nonempty (X := X j) (k j) hj
      exact indexedTopJoin_pathConnectedSpace_of_two_nonempty hij
    · push Not at htwo
      obtain ⟨i, hi⟩ := exists_pos_of_sum_pos (by omega : 1 ≤ ∑ i : ι, k i)
      have hzero : ∀ j : ι, j ≠ i → k j = 0 := fun j hji ↦ by have := htwo i j hji.symm hi; omega
      have hik : 2 ≤ k i := by
        have := Finset.sum_eq_single i (fun j _ hji ↦ hzero j hji)
          (fun hi' ↦ absurd (Finset.mem_univ i) hi'); omega
      have _ := joinPow_nonempty (X := X i) (k i) hi
      refine indexedTopJoin_pathConnectedSpace_of_forall_pathConnected i fun j hj ↦ ?_
      have hji : j = i := by_contra fun hne ↦ by
        rw [hzero j hne] at hj; exact hj.elim fun x ↦ (x : PEmpty).elim
      subst hji; obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' hik
      have _ := joinPow_nonempty (X := X j) (k' + 1) (by omega)
      change PathConnectedSpace (TopJoin.joinPow (X j) (k j))
      rw [hk']; exact TopJoin.instPathConnectedSpace
  · obtain ⟨i, hi⟩ := exists_pos_of_sum_pos (by omega : 1 ≤ ∑ i : ι, k i)
    have _ := joinPow_nonempty (X := X i) (k i) hi
    have _ : Nonempty (TopJoin.iterSuspension 0
        (IndexedTopJoin fun j : ι ↦ TopJoin.joinPow (X j) (k j))) :=
      IndexedTopJoin.nonempty_iff.2 ⟨i, inferInstance⟩
    exact TauCeti.UnreducedSuspension.instPathConnectedSpace
  · exact iterSuspension_pathConnectedSpace_of_two_le (r + 2) (by omega)

lemma splittingTerm_exists_zeroCell {ι : Type w} [Fintype ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] {r : ℕ} {k : ι → ℕ} (h : 1 ≤ r + ∑ i : ι, k i) :
    ∃ pt : splittingTerm X r k, pt ∈ skeletonLT (univ : Set (splittingTerm X r k)) 1 :=
  let ⟨x₀⟩ := splittingTerm_nonempty (X := X) h
  Topology.RelCWComplex.exists_mem_skeletonLT_one
    (C := (univ : Set (splittingTerm X r k))) ⟨x₀, mem_univ x₀⟩

lemma splittingTerm_north_mem_skeletonLT_one {ι : Type w} [Finite ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    (r : ℕ) (k : ι → ℕ) :
    (TauCeti.UnreducedSuspension.north : splittingTerm X (r + 1) k) ∈
      skeletonLT (univ : Set (splittingTerm X (r + 1) k)) 1 := by
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  let _ (i : ι) := joinPowCW (X i) (k i); have _ (i : ι) := joinPowFin (X i) (k i)
  let J := IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) (k i)
  let _ : CWComplex (univ : Set J) := IndexedTopJoin.cwComplexUniv
  have _ : RelCWComplex.Finite (univ : Set J) := IndexedTopJoin.finite_cwComplexUniv
  exact iterSuspension_north_mem_skeletonLT_one J r

private def joinPowCast {X : Type u} [TopologicalSpace X] {m n : ℕ} (h : m = n) :
    TopJoin.joinPow X m ≃ₜ TopJoin.joinPow X n := h ▸ Homeomorph.refl _

/-- Factor-absorption homeomorphism for `splittingTerm`: joining `ULift (X v)` increments the
`v`-th join exponent `k v` by `1`. -/
def splittingTerm_join_homeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (r : ℕ) (k : ι → ℕ) (v : ι) :
    TopJoin (splittingTerm X r k) (ULift.{w} (X v)) ≃ₜ
      splittingTerm X r (Function.update k v (k v + 1)) := by
  let _ := Fintype.ofFinite ι
  let J := IndexedTopJoin (fun i : ι ↦ TopJoin.joinPow (X i) (k i))
  let JNe := IndexedTopJoin fun i : {i : ι // i ≠ v} ↦ TopJoin.joinPow (X i.1) (k i.1)
  have _ : CompactSpace (ULift.{w} (X v)) := Homeomorph.ulift.symm.compactSpace
  have _ : CompactSpace JNe := IndexedTopJoin.compactSpace
  let eR := TopJoin.uliftHomeomorph.trans (Homeomorph.ulift.trans
    ((TopJoin.joinPowSuccHomeomorph (X v) (k v)).symm.trans Homeomorph.ulift.symm))
  let e₅ := IndexedTopJoin.congrHomeomorph fun i : {i : ι // i ≠ v} ↦
    joinPowCast (X := X i.1) (Function.update_of_ne i.2 (k v + 1) k).symm
  let e₆ := Homeomorph.ulift.trans ((joinPowCast (X := X v)
    (Function.update_self v (k v + 1) k).symm).trans Homeomorph.ulift.symm)
  refine (TopJoin.iterSuspensionJoinLeftHomeomorph (X := J) (Y := ULift.{w} (X v)) r).symm.trans
    (TopJoin.iterSuspensionHomeomorphCongr ?_ r)
  exact ((TopJoin.congrHomeomorph (IndexedTopJoin.topJoinSubtypeNeHomeomorph v).symm
    (Homeomorph.refl _)).trans ((TopJoin.assocHomeomorph (X := JNe)).trans
    (TopJoin.congrHomeomorph (Homeomorph.refl JNe) eR))).trans
    ((TopJoin.congrHomeomorph e₅ e₆).trans (IndexedTopJoin.topJoinSubtypeNeHomeomorph
      (X := fun i : ι ↦ TopJoin.joinPow (X i) (Function.update k v (k v + 1) i)) v))

/-- Homeomorphism identifying the polyhedral join over `simplex V` with `splittingTerm` at
`r = 0` and indicator exponent `k i = if i ∈ V then 1 else 0`. -/
def splittingTerm_simplex_homeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (V : Finset ι) (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (simplex V) X) ≃ₜ
      splittingTerm X 0 (fun i ↦ if i ∈ V then 1 else 0) := by
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  let A : ∀ i : ι, Set (X i) := fun i ↦ if i ∈ V then univ else ∅
  have _ (i : ι) : CompactSpace ↥(A i) := isCompact_iff_compactSpace.1 (by
    by_cases hi : i ∈ V <;> simp only [A, hi, ↓reduceIte]; exacts [isCompact_univ, isCompact_empty])
  have hA : IndexedTopJoin.polyhedralFace (fun _ ↦ (∅ : Set (X _))) (V : Set ι) =
      IndexedTopJoin.subjoin A := by
    rw [IndexedTopJoin.polyhedralFace_def]; congr 1; funext i; by_cases hi : i ∈ V <;> simp [A, hi]
  let eFib : ∀ i : ι, ↥(A i) ≃ₜ TopJoin.joinPow (X i) (if i ∈ V then 1 else 0) := fun i ↦
    if hi : i ∈ V then
      ((Homeomorph.setCongr (by simp [A, hi])).trans (Homeomorph.Set.univ (X i))).trans
        (joinPowCast (X := X i) (m := 1) (n := if i ∈ V then 1 else 0) (by simp [hi]))
    else
      let _ : IsEmpty ↥(A i) := ⟨fun x ↦ by simpa [A, hi] using x.2⟩
      let _ : IsEmpty (TopJoin.joinPow (X i) (if i ∈ V then 1 else 0)) := by
        simp only [hi, ↓reduceIte]; exact inferInstanceAs (IsEmpty PEmpty)
      let _ : DiscreteTopology ↥(A i) := Finite.instDiscreteTopology
      let _ : DiscreteTopology (TopJoin.joinPow (X i) (if i ∈ V then 1 else 0)) :=
        Finite.instDiscreteTopology
      ⟨Equiv.equivOfIsEmpty _ _, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
  exact (Homeomorph.setCongr ((IndexedTopJoin.coe_polyhedralJoinEmptySubcomplex
    (simplex V)).trans ((IndexedTopJoin.polyhedralJoinEmpty_simplex V).trans hA))).trans
    ((IndexedTopJoin.subjoinHomeomorph A).symm.trans (IndexedTopJoin.congrHomeomorph eFib))

/-- Identification `splittingTerm X r 0 ≃ₜ ULift S^{r - 1}` for `r : ℕ`. -/
def splittingTerm_sphere_homeomorph {ι : Type w} (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] (r : ℕ) :
    splittingTerm X r 0 ≃ₜ ULift.{max u w} (sphere (0 : EuclideanSpace ℝ (Fin r)) 1) :=
  let _ : ∀ i, IsEmpty (TopJoin.joinPow (X i) 0) := fun _ ↦ inferInstanceAs (IsEmpty PEmpty)
  let _ : IsEmpty (IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) 0) :=
    IndexedTopJoin.isEmpty_of_forall fun _ ↦ inferInstance
  let _ : CompactSpace (IndexedTopJoin fun i : ι ↦ TopJoin.joinPow (X i) 0) := Finite.compactSpace
  (TopJoin.iterSuspensionHomeomorphJoinSphereULift r).trans TopJoin.homeomorphEmptyLeft

private def splittingTermCast {ι : Type w} (X : ι → Type u) [∀ i, TopologicalSpace (X i)]
    {r₁ r₂ : ℕ} {k₁ k₂ : ι → ℕ} (hr : r₁ = r₂) (hk : k₁ = k₂) :
    splittingTerm X r₁ k₁ ≃ₜ splittingTerm X r₂ k₂ := hr ▸ hk ▸ Homeomorph.refl _

/-- Homeomorphism identifying `ULift (X v)` with `splittingTerm X 0 (Function.update 0 v 1)`. -/
def splittingTerm_single_one_homeomorph {ι : Type w} [Finite ι] [DecidableEq ι]
    (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, CompactSpace (X i)]
    [∀ i, T2Space (X i)] (v : ι) :
    ULift.{w} (X v) ≃ₜ splittingTerm X 0 (Function.update (0 : ι → ℕ) v 1) :=
  let _ : IsEmpty (splittingTerm X 0 0) :=
    IndexedTopJoin.isEmpty_of_forall fun _ ↦ inferInstanceAs (IsEmpty PEmpty)
  TopJoin.homeomorphEmptyLeft.symm.trans (splittingTerm_join_homeomorph X 0 0 v)

/-- Homeomorphism identifying `Z*(simplex {v}; X)` with `ULift (X v)`. -/
def polyhedralJoinEmptySubcomplex_simplex_singleton_homeomorph {ι : Type w} [Finite ι]
    [DecidableEq ι] (v : ι) (X : ι → Type u) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))] :
    ↥(IndexedTopJoin.polyhedralJoinEmptySubcomplex (simplex {v}) X) ≃ₜ ULift.{w} (X v) := by
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  have hEq : (fun i : ι ↦ if i ∈ ({v} : Finset ι) then 1 else 0) =
      Function.update (0 : ι → ℕ) v 1 := by funext i; by_cases hi : i = v <;> simp [hi]
  exact (splittingTerm_simplex_homeomorph {v} X).trans
    ((splittingTermCast X rfl hEq).trans (splittingTerm_single_one_homeomorph X v).symm)

private abbrev finOptEquiv (n : ℕ) : Option (Fin (n + 1)) ≃ Fin (n + 2) where
  toFun := fun | none => Fin.last (n + 1) | some i => i.castSucc
  invFun := Fin.lastCases none some
  left_inv := fun | none => by simp | some i => by simp
  right_inv k := by induction k using Fin.lastCases <;> simp

private def finWedgeSplitHomeomorph {n : ℕ} {G : Fin (n + 2) → Type v}
    [∀ i, TopologicalSpace (G i)] (q : ∀ i, G i) :
    TopWedge (TauCeti.WedgeSum.base (fun i : Fin (n + 1) ↦ q i.castSucc))
      (q (Fin.last (n + 1))) ≃ₜ TauCeti.WedgeSum q :=
  (TauCeti.WedgeSum.optionHomeomorph (fun o ↦ q (finOptEquiv n o))).trans
    (TauCeti.WedgeSum.equivHomeomorph q (finOptEquiv n))

private theorem binaryWedge_replaceLeft_homotopyEquiv {A_L B_L R : Type v}
    [TopologicalSpace A_L] [TopologicalSpace B_L] [TopologicalSpace R]
    [T2Space A_L] [T2Space B_L] [T2Space R] [PathConnectedSpace B_L] [PathConnectedSpace R]
    {a_L : A_L} {b_L : B_L} {r : R} (eL : A_L ≃ₕ B_L)
    (ha : TauCeti.HasHomotopyExtensionProperty ({a_L} : Set A_L))
    (hb : TauCeti.HasHomotopyExtensionProperty ({b_L} : Set B_L))
    (hr : TauCeti.HasHomotopyExtensionProperty ({r} : Set R)) :
    Nonempty (TopWedge a_L r ≃ₕ TopWedge b_L r) :=
  let _ : ∀ b : Bool, PathConnectedSpace (TauCeti.WedgeSum.pairFamily B_L R b) :=
    fun | false => inferInstance | true => inferInstance
  TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (x := TauCeti.WedgeSum.pairPt a_L r) (y := TauCeti.WedgeSum.pairPt b_L r)
    (fun | false => isClosed_singleton | true => isClosed_singleton)
    (fun | false => ha | true => hr)
    (fun | false => isClosed_singleton | true => isClosed_singleton)
    (fun | false => hb | true => hr)
    (fun | false => eL | true => .refl R)

private theorem finWedgeJoinHomotopyEquiv :
    ∀ (n : ℕ) {F : Fin (n + 1) → Type v} [∀ i, TopologicalSpace (F i)] [∀ i, T2Space (F i)]
      [∀ i, CWComplex (univ : Set (F i))] [∀ i, RelCWComplex.Finite (univ : Set (F i))]
      [∀ i, Nonempty (F i)] (pt : ∀ i, F i),
      (∀ i, pt i ∈ skeletonLT (univ : Set (F i)) 1) →
      ∀ (Z : Type v) [TopologicalSpace Z] [T2Space Z] [CWComplex (univ : Set Z)]
        [RelCWComplex.Finite (univ : Set Z)] [Nonempty Z],
      Nonempty (TopJoin (TauCeti.WedgeSum pt) Z ≃ₕ
        TauCeti.WedgeSum (fun i : Fin (n + 1) ↦ (TopJoin.inl (pt i) : TopJoin (F i) Z)))
  | 0, F, _, _, _, _, _, pt, _, Z, _, _, _, _, _ => by
    let _ : Unique (Fin 1) := Fin.instUnique
    exact ⟨((TopJoin.congrHomeomorph (TauCeti.WedgeSum.uniqueHomeomorph pt)
      (Homeomorph.refl Z)).trans (TauCeti.WedgeSum.uniqueHomeomorph
        (fun i : Fin 1 ↦ (TopJoin.inl (pt i) : TopJoin (F i) Z))).symm).toHomotopyEquiv⟩
  | n + 1, F, _, _, _, _, _, pt, hpt, Z, _, _, _, _, _ => by
    let pt₀ : ∀ i : Fin (n + 1), F i.castSucc := fun i ↦ pt i.castSucc
    let hpt₀ : ∀ i : Fin (n + 1), pt₀ i ∈ skeletonLT (univ : Set (F i.castSucc)) 1 :=
      fun i ↦ hpt i.castSucc
    let _ := TauCeti.WedgeSum.cwComplexUniv pt₀ hpt₀
    have _ := TauCeti.WedgeSum.finite_cwComplexUniv pt₀ hpt₀
    have hbase0 := TauCeti.WedgeSum.base_mem_skeletonLT_one pt₀ hpt₀
    let q : ∀ i : Fin (n + 2), TopJoin (F i) Z := fun i ↦ TopJoin.inl (pt i)
    obtain ⟨eBin⟩ := prop_2_4_wedge_join (Z := Z) hbase0 (hpt (Fin.last (n + 1)))
    obtain ⟨eIH⟩ := finWedgeJoinHomotopyEquiv n pt₀ hpt₀ Z
    obtain ⟨eCongr⟩ := binaryWedge_replaceLeft_homotopyEquiv
      (a_L := (TopJoin.inl (TauCeti.WedgeSum.base pt₀) : TopJoin (TauCeti.WedgeSum pt₀) Z))
      (b_L := TauCeti.WedgeSum.base (fun i : Fin (n + 1) ↦ q i.castSucc))
      (r := q (Fin.last (n + 1))) eIH (hep_inl_pj hbase0)
      (TauCeti.WedgeSum.hasHomotopyExtensionProperty_base _ (fun _ ↦ isClosed_singleton) fun i ↦
        hep_inl_pj (hpt₀ i)) (hep_inl_pj (hpt (Fin.last (n + 1))))
    exact ⟨(((TopJoin.congrHomeomorph (finWedgeSplitHomeomorph pt).symm
      (Homeomorph.refl Z)).toHomotopyEquiv.trans eBin).trans eCongr).trans
      (finWedgeSplitHomeomorph q).toHomotopyEquiv⟩

/-- `n`-ary Proposition 2.4 (join form): `(⋁_{a : α} F a) * Z ≃ₕ ⋁_{a : α} (F a * Z)` for any
nonempty finite family of nonempty finite Hausdorff CW complexes with `0`-cell basepoints. -/
theorem wedgeSum_join_homotopyEquiv {α : Type} [Finite α] [Nonempty α]
    {F : α → Type v} [∀ a, TopologicalSpace (F a)] [∀ a, T2Space (F a)]
    [hCWF : ∀ a, CWComplex (univ : Set (F a))] [hFinF : ∀ a, RelCWComplex.Finite (univ : Set (F a))]
    [∀ a, Nonempty (F a)] (pt : ∀ a, F a) (hpt : ∀ a, pt a ∈ skeletonLT (univ : Set (F a)) 1)
    (Z : Type v) [TopologicalSpace Z] [T2Space Z] [hCWZ : CWComplex (univ : Set Z)]
    [hFinZ : RelCWComplex.Finite (univ : Set Z)] [Nonempty Z] :
    Nonempty (TopJoin (TauCeti.WedgeSum pt) Z ≃ₕ
      TauCeti.WedgeSum (fun a : α ↦ (TopJoin.inl (pt a) : TopJoin (F a) Z))) := by
  let _ := Fintype.ofFinite α
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := α))
  let eIdx := (finCongr hn.symm).trans (Fintype.equivFin α).symm
  let q : ∀ a : α, TopJoin (F a) Z := fun a ↦ TopJoin.inl (pt a)
  obtain ⟨eFin⟩ := finWedgeJoinHomotopyEquiv n (fun i ↦ pt (eIdx i)) (fun i ↦ hpt (eIdx i)) Z
  exact ⟨((TopJoin.congrHomeomorph (TauCeti.WedgeSum.equivHomeomorph pt eIdx).symm
    (Homeomorph.refl Z)).toHomotopyEquiv.trans eFin).trans
    (TauCeti.WedgeSum.equivHomeomorph q eIdx).toHomotopyEquiv⟩

/-- `n`-ary Proposition 2.4 (suspension form): `Σ(⋁_{a : α} F a) ≃ₕ ⋁_{a : α} Σ(F a)` for any
nonempty finite family of nonempty finite Hausdorff CW complexes with `0`-cell basepoints. -/
theorem wedgeSum_suspension_homotopyEquiv {α : Type} [Finite α] [Nonempty α]
    {F : α → Type v} [∀ a, TopologicalSpace (F a)] [∀ a, T2Space (F a)]
    [hCW : ∀ a, CWComplex (univ : Set (F a))] [hFin : ∀ a, RelCWComplex.Finite (univ : Set (F a))]
    [∀ a, Nonempty (F a)] (pt : ∀ a, F a) (hpt : ∀ a, pt a ∈ skeletonLT (univ : Set (F a)) 1) :
    Nonempty (TauCeti.UnreducedSuspension (TauCeti.WedgeSum pt) ≃ₕ
      TauCeti.WedgeSum (fun a : α ↦
        (TauCeti.UnreducedSuspension.north : TauCeti.UnreducedSuspension (F a)))) := by
  let _ : DiscreteTopology (ULift.{v} Bool) := Homeomorph.ulift.symm.discreteTopology
  have _ : Finite (ULift.{v} Bool) := Finite.of_equiv Bool Equiv.ulift.symm
  let _ : CWComplex (univ : Set (ULift.{v} Bool)) := CWComplex.ofDiscreteTopology
  have _ : RelCWComplex.Finite (univ : Set (ULift.{v} Bool)) :=
    TauCeti.finite_univ_of_discreteTopology
  obtain ⟨eJ⟩ := wedgeSum_join_homotopyEquiv pt hpt (ULift.{v} Bool)
  have _ (a : α) := TauCeti.UnreducedSuspension.instPathConnectedSpace (X := F a)
  obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton) (fun a ↦ hep_inl_pj (hpt a)) (fun _ ↦ isClosed_singleton)
    (fun _ ↦ TauCeti.UnreducedSuspension.hasHomotopyExtensionProperty_north _)
    (fun _ ↦ TopJoin.homeomorphUnreducedSuspension.toHomotopyEquiv)
  exact ⟨(TopJoin.homeomorphUnreducedSuspension.symm.toHomotopyEquiv.trans eJ).trans eC⟩

private lemma sum_update_add_pj {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℕ) (v : ι) :
    ∑ i : ι, Function.update f v (f v + 1) i = (∑ i : ι, f i) + 1 := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ v),
    ← Finset.add_sum_erase Finset.univ f (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase]
  ring

theorem splittingTerm_wedge_suspension {ι : Type w} [Fintype ι] {X : ι → Type u}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] {A : Type (max u w)} [TopologicalSpace A]
    {α : Type} [Finite α] [Nonempty α] {r : α → ℕ} {k : α → ι → ℕ}
    (pt : ∀ a : α, splittingTerm X (r a) (k a))
    (hpt : ∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k a))) 1)
    (hone : ∀ a, 1 ≤ r a + ∑ i : ι, k a i) (e : A ≃ₕ TauCeti.WedgeSum pt) :
    (∀ a, (TauCeti.UnreducedSuspension.north : splittingTerm X (r a + 1) (k a)) ∈
      skeletonLT (univ : Set (splittingTerm X (r a + 1) (k a))) 1) ∧
      (∀ a, 2 ≤ (r a + 1) + ∑ i : ι, k a i) ∧
      Nonempty (TauCeti.UnreducedSuspension A ≃ₕ TauCeti.WedgeSum (fun a : α ↦
        (TauCeti.UnreducedSuspension.north : splittingTerm X (r a + 1) (k a)))) := by
  have _ (a : α) : Nonempty (splittingTerm X (r a) (k a)) := splittingTerm_nonempty (hone a)
  obtain ⟨eW⟩ := wedgeSum_suspension_homotopyEquiv pt hpt
  exact ⟨fun a ↦ splittingTerm_north_mem_skeletonLT_one (r a) (k a),
    fun a ↦ by have := hone a; omega, ⟨e.unreducedSuspensionCongr.trans eW⟩⟩

theorem splittingTerm_wedge_join {ι : Type w} [Fintype ι] [DecidableEq ι]
    {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] {A : Type (max u w)} [TopologicalSpace A]
    {α : Type} [Finite α] [Nonempty α] {r : α → ℕ} {k : α → ι → ℕ}
    (pt : ∀ a : α, splittingTerm X (r a) (k a))
    (hpt : ∀ a, pt a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k a))) 1)
    (hone : ∀ a, 1 ≤ r a + ∑ i : ι, k a i) (v : ι) (e : A ≃ₕ TauCeti.WedgeSum pt) :
    let k' : α → ι → ℕ := fun a ↦ Function.update (k a) v (k a v + 1)
    ∃ pt' : ∀ a : α, splittingTerm X (r a) (k' a),
      (∀ a, pt' a ∈ skeletonLT (univ : Set (splittingTerm X (r a) (k' a))) 1) ∧
      (∀ a, 2 ≤ r a + ∑ i : ι, k' a i) ∧
      Nonempty (TopJoin A (ULift.{w} (X v)) ≃ₕ TauCeti.WedgeSum pt') := by
  intro k'
  have _ (i : ι) := compactSpace_of_cw' (A := X i)
  let _ : CWComplex (univ : Set (ULift.{w} (X v))) :=
    homeomorphFiniteCWComplex.{u, w} (Homeomorph.ulift.{w}.symm : X v ≃ₜ ULift.{w} (X v))
  have _ : RelCWComplex.Finite (univ : Set (ULift.{w} (X v))) :=
    homeomorphFiniteCWComplex_finite.{u, w} (Homeomorph.ulift.{w}.symm : X v ≃ₜ ULift.{w} (X v))
  have _ (a : α) : Nonempty (splittingTerm X (r a) (k a)) := splittingTerm_nonempty (hone a)
  have htwo (a : α) : 2 ≤ r a + ∑ i : ι, k' a i := by
    have := sum_update_add_pj (k a) v; have := hone a; dsimp only [k']; omega
  choose pt' hpt' using fun a : α ↦ splittingTerm_exists_zeroCell (X := X) (r := r a) (k := k' a)
    (by have := htwo a; omega)
  have _ (a : α) : PathConnectedSpace (splittingTerm X (r a) (k' a)) :=
    splittingTerm_pathConnectedSpace (htwo a)
  obtain ⟨eW⟩ := wedgeSum_join_homotopyEquiv pt hpt (ULift.{w} (X v))
  obtain ⟨eC⟩ := TauCeti.WedgeSum.homotopyEquivCongr_of_pathConnected
    (fun _ ↦ isClosed_singleton) (fun a ↦ hep_inl_pj (hpt a))
    (fun _ ↦ isClosed_singleton) (fun a ↦ hasHomotopyExtensionProperty_of_mem_skeletonLT_one
      (hpt' a)) (fun a ↦ (splittingTerm_join_homeomorph X (r a) (k a) v).toHomotopyEquiv)
  exact ⟨pt', hpt', htwo, ⟨((TopJoin.homotopyEquivCongr e (.refl _)).trans eW).trans eC⟩⟩

lemma splittingTerm_wedge_unit {ι : Type w} [Fintype ι] (X : ι → Type u)
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    [hCW : ∀ i, CWComplex (univ : Set (X i))] [hFin : ∀ i, RelCWComplex.Finite (univ : Set (X i))]
    [∀ i, Nonempty (X i)] (r : ℕ) (k : ι → ℕ) (h1 : 1 ≤ r + ∑ i : ι, k i)
    {A : Type (max u w)} [TopologicalSpace A] (e : A ≃ₜ splittingTerm X r k) :
    ∃ pt : PUnit → splittingTerm X r k,
      (∀ u, pt u ∈ skeletonLT (univ : Set (splittingTerm X r k)) 1) ∧
      Nonempty (A ≃ₕ TauCeti.WedgeSum pt) :=
  let ⟨pt₀, hpt₀⟩ := splittingTerm_exists_zeroCell (X := X) h1
  ⟨fun _ ↦ pt₀, fun _ ↦ hpt₀,
    ⟨(e.trans (TauCeti.WedgeSum.uniqueHomeomorph (fun _ : PUnit ↦ pt₀)).symm).toHomotopyEquiv⟩⟩

end Papers.arxiv_2303_11984

end
