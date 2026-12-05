module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Tournament
public import Papers.arxiv_2306_06017.RowOperations

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Acyclic Digraphs and Reduction to Strongly Connected Components

This module formalizes Section 3 of T. Elise Dettling and Darren B. Parker,
*The Lights Out Game on Directed Graphs* (`arXiv:2306.06017v1`), verified under standard Lean
axioms inside `namespace Papers.arxiv_2306_06017`, solving the neighborhood $k$-lights out game
completely on finite acyclic digraphs and reducing universal $k$-winnability on arbitrary finite
digraphs to universal $k$-winnability on their strongly connected components:

1. **Universal winnability and unimodularity of acyclic digraphs**:
   `isAlwaysWinnable_of_isAcyclic` runs the sequential greedy toggling algorithm along a
   topological vertex ordering to prove that every finite acyclic digraph is $k$-Always Winnable
   for every modulus `k : ℕ`, while `det_neighborhoodMatrix_eq_one_of_isAcyclic` and
   `isUnit_neighborhoodMatrix_of_isAcyclic` establish that `neighborhoodMatrix D R` has
   determinant `1` (hence is invertible) over every commutative ring `R`.
2. **Acyclic ordering of strongly connected components**:
   `exists_scc_acyclic_ordering` enumerates the strongly connected components of any finite
   digraph `D` via `C : Fin t ≃ D.SCC` so that the component carriers partition `Set.univ` into
   nonempty pairwise-disjoint subsets and every inter-component arc points strictly forward
   (`i < j`).
3. **Reduction of `IsAlwaysWinnable` to strongly connected components**:
   `IsAlwaysWinnable.eq_zero_of_applyToggles_zero` shows that `0` is the unique toggle vector
   fixing the zero labeling on a $k$-Always Winnable digraph, and
   `isAlwaysWinnable_iff_forall_scc` proves that `IsAlwaysWinnable D k` holds if and only if
   `IsAlwaysWinnable (D.induce (C.finset : Set V)) k` holds for every `C : D.SCC`, valid for all
   `k : ℕ` (including `k = 0` and `k = 1`).
4. **Non-degenerate multi-component witness**:
   `sccWitnessDigraphFinFour` constructs the $4$-vertex tournament with two strongly connected
   components—the $3$-cycle `{0, 1, 2}` (isomorphic to `Digraph.cycTournamentFinThree` via
   `sccWitnessInduceZeroIso`) and the singleton sink `{3}`—and proves via the strong component
   reduction that it is $3$-Always Winnable (`isAlwaysWinnable_three_sccWitnessDigraphFinFour`)
   but not $2$-Always Winnable (`not_isAlwaysWinnable_two_sccWitnessDigraphFinFour`).

## Main declarations

- `Papers.arxiv_2306_06017.isAlwaysWinnable_of_isAcyclic`
- `Papers.arxiv_2306_06017.det_neighborhoodMatrix_eq_one_of_isAcyclic`
- `Papers.arxiv_2306_06017.isUnit_neighborhoodMatrix_of_isAcyclic`
- `Papers.arxiv_2306_06017.exists_scc_acyclic_ordering`
- `Papers.arxiv_2306_06017.IsAlwaysWinnable.eq_zero_of_applyToggles_zero`
- `Papers.arxiv_2306_06017.isAlwaysWinnable_iff_forall_scc`
- `Papers.arxiv_2306_06017.det_neighborhoodMatrix_cycTournamentFinThree`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_three_cycTournamentFinThree`,
  `Papers.arxiv_2306_06017.not_isAlwaysWinnable_two_cycTournamentFinThree`
- `Papers.arxiv_2306_06017.sccWitnessDigraphFinFour`,
  `Papers.arxiv_2306_06017.sccWitnessInduceZeroIso`,
  `Papers.arxiv_2306_06017.isAlwaysWinnable_three_sccWitnessDigraphFinFour`,
  `Papers.arxiv_2306_06017.not_isAlwaysWinnable_two_sccWitnessDigraphFinFour`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 3, Theorem 3.1 (`lines 127–133`): `isAlwaysWinnable_of_isAcyclic`,
    `det_neighborhoodMatrix_eq_one_of_isAcyclic`, `isUnit_neighborhoodMatrix_of_isAcyclic`.
  - Section 3, Proposition 3.2 (`\label{components}`, `lines 137–144`):
    `exists_scc_acyclic_ordering`.
  - Section 3, Theorem 3.3 (`\label{strongreduce}`, `lines 148–176`):
    `IsAlwaysWinnable.eq_zero_of_applyToggles_zero`, `isAlwaysWinnable_iff_forall_scc`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Acyclic Digraphs Are Always Winnable -/

section AcyclicWinnability
variable {V : Type*}

/-- Every finite acyclic digraph is `k`-Always Winnable for every modulus `k : ℕ`. -/
theorem isAlwaysWinnable_of_isAcyclic [Fintype V] {D : Digraph V} (hD : D.IsAcyclic) (k : ℕ) :
    IsAlwaysWinnable D k := by
  rw [isAlwaysWinnable_iff]
  intro lam
  obtain ⟨e, he⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  let σ : Fin (Fintype.card V) ≃ V := e.symm
  rw [isWinnable_iff]
  refine ⟨greedyToggles D σ lam, ?_⟩
  ext w
  obtain ⟨i, rfl⟩ := σ.surjective w
  refine applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj lam fun j hij hadj ↦ ?_
  have hlt : e (σ j) < e (σ i) := he hadj
  simp only [σ, Equiv.apply_symm_apply] at hlt
  exact lt_asymm hij hlt

/-- Over any commutative ring `R`, the neighborhood matrix of a finite acyclic digraph has
determinant `1`. -/
theorem det_neighborhoodMatrix_eq_one_of_isAcyclic [Fintype V] [DecidableEq V] {R : Type*}
    [CommRing R] {D : Digraph V} (hD : D.IsAcyclic) :
    (neighborhoodMatrix D R).det = 1 := by
  obtain ⟨e, he⟩ := isAcyclic_iff_exists_equiv_fin.mp hD
  let σ : Fin (Fintype.card V) ≃ V := e.symm
  rw [← Matrix.det_submatrix_equiv_self σ (neighborhoodMatrix D R)]
  have htri : ((neighborhoodMatrix D R).submatrix σ σ).IsUpperTriangular := by
    intro i j hji
    have hne : σ i ≠ σ j := σ.injective.ne hji.ne'
    have hnadj : ¬ D.Adj (σ i) (σ j) := by
      intro hadj
      have hlt : e (σ i) < e (σ j) := he hadj
      simp only [σ, Equiv.apply_symm_apply] at hlt
      exact lt_asymm hji hlt
    exact neighborhoodMatrix_apply_of_not_adj R hne hnadj
  rw [Matrix.det_of_isUpperTriangular htri]
  exact Finset.prod_eq_one fun i _ ↦ neighborhoodMatrix_apply_self D R (σ i)

/-- Over any commutative ring `R`, the neighborhood matrix of a finite acyclic digraph is a unit
in `Matrix V V R`. -/
theorem isUnit_neighborhoodMatrix_of_isAcyclic [Fintype V] [DecidableEq V] {R : Type*}
    [CommRing R] {D : Digraph V} (hD : D.IsAcyclic) :
    IsUnit (neighborhoodMatrix D R) := by
  rw [isUnit_matrix_iff_isUnit_det, det_neighborhoodMatrix_eq_one_of_isAcyclic hD]
  exact isUnit_one

end AcyclicWinnability

/-! ### 2. Acyclic Ordering of Strongly Connected Components -/

section SCCAcyclicOrdering
variable {V : Type*} [Finite V]

/-- The strongly connected components of any finite digraph `D` admit a bijection
`C : Fin t ≃ D.SCC` whose carriers form a partition of `Set.univ` into nonempty pairwise-disjoint
sets and satisfy the sources-first acyclic ordering condition: whenever `v ∈ (C i).carrier`,
`w ∈ (C j).carrier`, `D.Adj v w`, and `i ≠ j`, one has `i < j`. -/
theorem exists_scc_acyclic_ordering (D : Digraph V) :
    ∃ (t : ℕ) (C : Fin t ≃ D.SCC),
      (∀ i : Fin t, (C i).carrier.Nonempty) ∧
      Pairwise (fun i j : Fin t ↦ Disjoint (C i).carrier (C j).carrier) ∧
      (⋃ i : Fin t, (C i).carrier) = Set.univ ∧
      ∀ ⦃i j : Fin t⦄ ⦃v w : V⦄,
        v ∈ (C i).carrier → w ∈ (C j).carrier → D.Adj v w → i ≠ j → i < j := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  obtain ⟨e, -, hlt, -⟩ := exists_scc_equiv_fin_anti_fintype (D := D)
  let C : Fin (Fintype.card D.SCC) ≃ D.SCC := (e.trans Fin.revPerm).symm
  have heC : ∀ i : Fin (Fintype.card D.SCC), e (C i) = i.rev := fun i ↦ by
    change e (e.symm (Fin.revPerm.symm i)) = i.rev
    simp
  refine ⟨Fintype.card D.SCC, C, fun i ↦ (C i).carrier_nonempty,
    fun i j hij ↦ SCC.disjoint_carrier_of_ne (C.injective.ne hij), ?_, ?_⟩
  · ext v
    simp only [Set.mem_iUnion, SCC.mem_carrier, Set.mem_univ, iff_true]
    exact ⟨C.symm (D.toSCC v), (C.apply_symm_apply (D.toSCC v)).symm⟩
  · intro i j v w hv hw hadj hij
    have hv' : D.toSCC v = C i := SCC.mem_carrier.mp hv
    have hw' : D.toSCC w = C j := SCC.mem_carrier.mp hw
    have hle : C i ≤ C j := hv' ▸ hw' ▸ toSCC_le_of_adj hadj
    have hClt : C i < C j := lt_of_le_of_ne hle (C.injective.ne hij)
    have hrev : j.rev < i.rev := by simpa only [heC] using hlt hClt
    exact Fin.rev_lt_rev.mp hrev

end SCCAcyclicOrdering

/-! ### 3. Reduction of Universal Winnability to Strongly Connected Components -/

section ExtendOnFinset
variable {V : Type*}

/-- Extend a function on `↥(S : Set V)` by `0` outside `S : Finset V`. -/
private noncomputable def extendOnFinset {k : ℕ} (S : Finset V) (y : ↥(S : Set V) → ZMod k)
    (v : V) : ZMod k := by
  classical exact if hv : v ∈ (S : Set V) then y ⟨v, hv⟩ else 0

private lemma extendOnFinset_mem {k : ℕ} (S : Finset V) (y : ↥(S : Set V) → ZMod k) {v : V}
    (hv : v ∈ (S : Set V)) :
    extendOnFinset S y v = y ⟨v, hv⟩ := by
  simp only [extendOnFinset, dite_eq_left_of_eq_true (eq_true hv)]

private lemma extendOnFinset_notMem {k : ℕ} (S : Finset V) (y : ↥(S : Set V) → ZMod k) {v : V}
    (hv : v ∉ (S : Set V)) :
    extendOnFinset S y v = 0 := by
  simp only [extendOnFinset, dite_eq_right_of_eq_false (eq_false hv)]

end ExtendOnFinset

section StrongComponentReduction
variable {V : Type*} [Fintype V]

/-- On a `k`-Always Winnable finite digraph `D`, the zero vector is the unique toggle vector `x`
satisfying `applyToggles D x 0 = 0`. -/
theorem IsAlwaysWinnable.eq_zero_of_applyToggles_zero {D : Digraph V} {k : ℕ}
    (hD : IsAlwaysWinnable D k) {x : V → ZMod k} (hx : applyToggles D x 0 = 0) :
    x = 0 := by
  classical
  let N : Matrix V V (ZMod k) := neighborhoodMatrix D (ZMod k)
  have hUnit : IsUnit N := (isAlwaysWinnable_iff_isUnit_neighborhoodMatrix D k).mp hD
  have hUnitT : IsUnit Nᵀ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hUnit
  obtain ⟨u, hu⟩ := hUnitT
  have hmul : Nᵀ *ᵥ x = 0 := by
    simpa [N, applyToggles_eq_add_transpose_mulVec D x 0] using hx
  calc
    x = (1 : Matrix V V (ZMod k)) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = (↑u⁻¹ * (u : Matrix V V (ZMod k))) *ᵥ x := by rw [Units.inv_mul]
    _ = (↑u⁻¹ : Matrix V V (ZMod k)) *ᵥ (Nᵀ *ᵥ x) := by rw [hu, Matrix.mulVec_mulVec]
    _ = 0 := by rw [hmul, Matrix.mulVec_zero]

/-- At any vertex `w ∈ (S : Set V)`, applying `extendOnFinset S y` on `D` agrees with applying `y`
on `D.induce (S : Set V)` to the restricted labeling. -/
private lemma applyToggles_extendOnFinset_mem (D : Digraph V) {k : ℕ} (S : Finset V)
    (y : ↥(S : Set V) → ZMod k) (lam : V → ZMod k) {w : V} (hw : w ∈ (S : Set V)) :
    applyToggles D (extendOnFinset S y) lam w =
      applyToggles (D.induce (S : Set V)) y (fun u ↦ lam u.1) ⟨w, hw⟩ := by
  classical
  rw [applyToggles_apply D, applyToggles_apply (D.induce (S : Set V))]
  congr 1
  have hsub :
      (∑ u : ↥(S : Set V),
          if u = ⟨w, hw⟩ ∨ (D.induce (S : Set V)).Adj u ⟨w, hw⟩ then y u else 0) =
        ∑ u ∈ S, if u = w ∨ D.Adj u w then extendOnFinset S y u else 0 := by
    refine Finset.sum_coe_sort S
      (fun u ↦ if u = w ∨ D.Adj u w then extendOnFinset S y u else 0) |>.symm ▸
        Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Subtype.ext_iff, induce_adj, extendOnFinset_mem S y u.2]
  rw [hsub]
  refine (Finset.sum_subset (Finset.subset_univ S) fun u _ huS ↦ ?_).symm
  have hu : u ∉ (S : Set V) := Finset.mem_coe.not.mpr huS
  simp [extendOnFinset_notMem S y hu]

/-- At any vertex `w` neither belonging to `S` nor dominated by any vertex in `S`, applying
`extendOnFinset S y` leaves the label of `w` unchanged. -/
private lemma applyToggles_extendOnFinset_of_forall_not_adj (D : Digraph V) {k : ℕ} (S : Finset V)
    (y : ↥(S : Set V) → ZMod k) (lam : V → ZMod k) {w : V}
    (hw : ∀ u ∈ (S : Set V), u ≠ w ∧ ¬ D.Adj u w) :
    applyToggles D (extendOnFinset S y) lam w = lam w := by
  classical
  rw [applyToggles_apply D]
  suffices hsum : (∑ v : V, if v = w ∨ D.Adj v w then extendOnFinset S y v else 0) = 0 by
    rw [hsum, add_zero]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  by_cases hv : v ∈ (S : Set V)
  · obtain ⟨hne, hnadj⟩ := hw v hv
    simp [hne, hnadj]
  · simp [extendOnFinset_notMem S y hv]

/-- At `w ∈ (S : Set V)`, if every external in-neighbor `u ∉ (S : Set V)` of `w` has `x u = 0`,
then `applyToggles D x lam w` agrees with `applyToggles (D.induce (S : Set V))` of the restricted
toggle vector and labeling. -/
private lemma applyToggles_induce_of_forall_notMem_adj {D : Digraph V} {k : ℕ} {S : Finset V}
    {x lam : V → ZMod k} {w : V} (hw : w ∈ (S : Set V))
    (hout : ∀ u : V, u ∉ (S : Set V) → D.Adj u w → x u = 0) :
    applyToggles D x lam w =
      applyToggles (D.induce (S : Set V)) (fun u ↦ x u.1) (fun u ↦ lam u.1) ⟨w, hw⟩ := by
  classical
  rw [← applyToggles_extendOnFinset_mem D S (fun u ↦ x u.1) lam hw, applyToggles_apply D,
    applyToggles_apply D]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  by_cases hu : u ∈ (S : Set V)
  · rw [extendOnFinset_mem S (fun z ↦ x z.1) hu]
  · have hne : u ≠ w := fun heq ↦ hu (heq ▸ hw)
    rw [extendOnFinset_notMem S (fun z ↦ x z.1) hu]
    split_ifs with hcond
    · exact hout u hu (hcond.resolve_left hne)
    · rfl

/-- A finite digraph `D` is `k`-Always Winnable if and only if the induced subdigraph
`D.induce (C.finset : Set V)` on every strongly connected component `C : D.SCC` is `k`-Always
Winnable (valid for every modulus `k : ℕ`, including `k = 0` and `k = 1`). -/
theorem isAlwaysWinnable_iff_forall_scc (D : Digraph V) (k : ℕ) :
    IsAlwaysWinnable D k ↔
      ∀ C : D.SCC, IsAlwaysWinnable (D.induce (C.finset : Set V)) k := by
  obtain ⟨t, C, -, hdisj, hcov, hord⟩ := exists_scc_acyclic_ordering D
  refine ⟨fun hD X ↦ ?_, fun hSCC ↦ ?_⟩
  · suffices suff : ∀ (n : ℕ) (hn : n < t),
        IsAlwaysWinnable (D.induce ((C ⟨n, hn⟩).finset : Set V)) k by
      rw [← C.apply_symm_apply X]
      exact suff (C.symm X).1 (C.symm X).2
    intro n
    refine Nat.strong_induction_on n fun n ih hn ↦ ?_
    let i : Fin t := ⟨n, hn⟩
    rw [isAlwaysWinnable_iff]
    intro lam_i
    let lam : V → ZMod k := extendOnFinset (C i).finset lam_i
    obtain ⟨x, hx⟩ := isWinnable_iff.mp (isAlwaysWinnable_iff.mp hD lam)
    have hrestrict (m : Fin t)
        (hzero : ∀ q : Fin t, q < m → ∀ u ∈ (C q).carrier, x u = 0) :
        applyToggles (D.induce ((C m).finset : Set V))
          (fun u ↦ x u.1) (fun u ↦ lam u.1) = 0 := by
      ext ⟨w, hw⟩
      rw [Pi.zero_apply, ← applyToggles_induce_of_forall_notMem_adj hw fun u hu hadj ↦ ?_,
        hx, Pi.zero_apply]
      have hw_car : w ∈ (C m).carrier := (C m).coe_finset ▸ hw
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ u)
      have hqm : q ≠ m := fun heq ↦ hu ((C m).coe_finset.symm ▸ heq ▸ hq)
      exact hzero q (hord hq hw_car hadj hqm) u hq
    have hvanish : ∀ (r : ℕ) (hr : r < n),
        ∀ u ∈ (C ⟨r, hr.trans hn⟩).carrier, x u = 0 := by
      intro r
      refine Nat.strong_induction_on r fun r ihr hr u hu ↦ ?_
      let m : Fin t := ⟨r, hr.trans hn⟩
      have hmi : m ≠ i := Fin.ne_of_lt hr
      have hlam_m : (fun z : ↥((C m).finset : Set V) ↦ lam z.1) = 0 := by
        ext ⟨z, hz⟩
        have hz_car : z ∈ (C m).carrier := (C m).coe_finset ▸ hz
        have hz_not_i : z ∉ ((C i).finset : Set V) := by
          rw [(C i).coe_finset]
          exact Set.disjoint_left.mp (hdisj hmi) hz_car
        exact extendOnFinset_notMem (C i).finset lam_i hz_not_i
      have hzero_m :
          applyToggles (D.induce ((C m).finset : Set V)) (fun z ↦ x z.1) 0 = 0 :=
        hlam_m ▸ hrestrict m fun q hqm z hz ↦ ihr q.1 hqm (Nat.lt_trans hqm hr) z hz
      have hxm_zero : (fun z : ↥((C m).finset : Set V) ↦ x z.1) = 0 :=
        (ih r hr (hr.trans hn)).eq_zero_of_applyToggles_zero hzero_m
      have hu_fin : u ∈ ((C m).finset : Set V) := (C m).coe_finset.symm ▸ hu
      exact congrFun hxm_zero ⟨u, hu_fin⟩
    have hlam_i : (fun z : ↥((C i).finset : Set V) ↦ lam z.1) = lam_i := by
      ext z
      exact extendOnFinset_mem (C i).finset lam_i z.2
    rw [isWinnable_iff]
    refine ⟨fun z ↦ x z.1, ?_⟩
    rw [← hlam_i]
    exact hrestrict i fun q hqi u hu ↦ hvanish q.1 hqi u hu
  · rw [isAlwaysWinnable_iff]
    intro lam
    have hprefix : ∀ (m : ℕ), m ≤ t →
        ∃ x : V → ZMod k, ∀ i : Fin t, i.1 < m → ∀ w ∈ (C i).carrier,
          applyToggles D x lam w = 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨0, fun i hi ↦ (Nat.not_lt_zero i.1 hi).elim⟩
      | succ m ihm =>
        intro hm
        obtain ⟨x, hx⟩ := ihm (Nat.le_of_succ_le hm)
        let m_fin : Fin t := ⟨m, hm⟩
        let lam' : V → ZMod k := applyToggles D x lam
        obtain ⟨ym, hym⟩ := isWinnable_iff.mp
          (isAlwaysWinnable_iff.mp (hSCC (C m_fin)) (fun u ↦ lam' u.1))
        let y : V → ZMod k := extendOnFinset (C m_fin).finset ym
        refine ⟨x + y, fun i hi w hw ↦ ?_⟩
        rw [applyToggles_add D x y lam]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have him : m_fin ≠ i := (Fin.ne_of_lt (show i < m_fin from hlt)).symm
          have hno : ∀ u ∈ ((C m_fin).finset : Set V), u ≠ w ∧ ¬ D.Adj u w := by
            intro u hu
            have hu_car : u ∈ (C m_fin).carrier := (C m_fin).coe_finset ▸ hu
            refine ⟨fun heq_uw ↦ Set.disjoint_left.mp (hdisj him) hu_car (heq_uw ▸ hw),
              fun hadj ↦ lt_asymm (show i < m_fin from hlt) (hord hu_car hw hadj him)⟩
          rw [applyToggles_extendOnFinset_of_forall_not_adj D (C m_fin).finset ym lam' hno]
          exact hx i hlt w hw
        · have hi_eq : i = m_fin := Fin.ext heq
          subst hi_eq
          have hw_fin : w ∈ ((C m_fin).finset : Set V) := (C m_fin).coe_finset.symm ▸ hw
          rw [applyToggles_extendOnFinset_mem D (C m_fin).finset ym lam' hw_fin]
          exact congrFun hym ⟨w, hw_fin⟩
    obtain ⟨x, hx⟩ := hprefix t le_rfl
    rw [isWinnable_iff]
    refine ⟨x, ?_⟩
    ext w
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov.symm ▸ Set.mem_univ w)
    exact hx i i.2 w hi

end StrongComponentReduction

/-! ### 4. Non-Degenerate Multi-Component Tournament Witness on `Fin 4` -/

section MultiComponentWitness

/-- Over any commutative ring `R`, the neighborhood matrix of the cyclic `3`-tournament
`cycTournamentFinThree` (`0 → 1 → 2 → 0`) has determinant `2`. -/
theorem det_neighborhoodMatrix_cycTournamentFinThree {R : Type*} [CommRing R] :
    (neighborhoodMatrix cycTournamentFinThree R).det = 2 := by
  classical
  rw [Matrix.det_fin_three]
  simp only [neighborhoodMatrix_apply, cycTournamentFinThree_adj, Fin.isValue]
  norm_num

/-- `cycTournamentFinThree` is `3`-Always Winnable. -/
theorem isAlwaysWinnable_three_cycTournamentFinThree :
    IsAlwaysWinnable cycTournamentFinThree 3 := by
  rw [isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix,
    det_neighborhoodMatrix_cycTournamentFinThree]
  exact (isUnit_natCast_zmod_iff_gcd_eq_one 3 2).mpr rfl

/-- `cycTournamentFinThree` is not `2`-Always Winnable. -/
theorem not_isAlwaysWinnable_two_cycTournamentFinThree :
    ¬ IsAlwaysWinnable cycTournamentFinThree 2 := by
  rw [isAlwaysWinnable_iff_isUnit_det_neighborhoodMatrix,
    det_neighborhoodMatrix_cycTournamentFinThree]
  change ¬ IsUnit ((2 : ℕ) : ZMod 2)
  rw [isUnit_natCast_zmod_iff_gcd_eq_one]
  decide

/-- The `4`-vertex tournament on `Fin 4` obtained by placing the directed `3`-cycle
`0 → 1 → 2 → 0` on `{0, 1, 2}` and directing all arcs from `{0, 1, 2}` into the sink vertex
`3`. -/
def sccWitnessDigraphFinFour : Digraph (Fin 4) where
  Adj u v :=
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      ((u = 0 ∨ u = 1 ∨ u = 2) ∧ v = 3)

/-- Definitional unfolding of `sccWitnessDigraphFinFour`. -/
lemma sccWitnessDigraphFinFour_def :
    sccWitnessDigraphFinFour =
      ⟨fun u v ↦
        (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
          ((u = 0 ∨ u = 1 ∨ u = 2) ∧ v = 3)⟩ := by rfl

@[simp, grind =] theorem sccWitnessDigraphFinFour_adj (u v : Fin 4) :
    sccWitnessDigraphFinFour.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        ((u = 0 ∨ u = 1 ∨ u = 2) ∧ v = 3) := by rfl

/-- Decidable adjacency instance for `sccWitnessDigraphFinFour`. -/
instance instDecidableRelSccWitnessDigraphFinFourAdj :
    DecidableRel sccWitnessDigraphFinFour.Adj :=
  fun u v ↦ decidable_of_iff _ (sccWitnessDigraphFinFour_adj u v).symm

/-- `sccWitnessDigraphFinFour` is a tournament on `Fin 4`. -/
theorem isTournament_sccWitnessDigraphFinFour : sccWitnessDigraphFinFour.IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨by decide, fun u v hne ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> simp_all

/-- `sccWitnessDigraphFinFour` is not acyclic because `0 → 1 → 2 → 0` is a directed `3`-cycle. -/
theorem not_isAcyclic_sccWitnessDigraphFinFour : ¬ sccWitnessDigraphFinFour.IsAcyclic := by
  rw [isAcyclic_iff]
  intro h
  have h01 : sccWitnessDigraphFinFour.Adj 0 1 := by decide
  have h12 : sccWitnessDigraphFinFour.Adj 1 2 := by decide
  have h20 : sccWitnessDigraphFinFour.Adj 2 0 := by decide
  exact h 0 (((TransGen.single h01).tail h12).tail h20)

/-- Vertex `3` is a sink of `sccWitnessDigraphFinFour`. -/
theorem isSink_three_sccWitnessDigraphFinFour : sccWitnessDigraphFinFour.IsSink 3 := by
  rw [isSink_iff]
  decide

/-- `sccWitnessDigraphFinFour` is not strongly connected because `3` is a sink and cannot reach
`0`. -/
theorem not_isStronglyConnected_sccWitnessDigraphFinFour :
    ¬ sccWitnessDigraphFinFour.IsStronglyConnected := by
  intro h
  have h30 : (0 : Fin 4) = 3 :=
    isSink_three_sccWitnessDigraphFinFour.eq_of_reflTransGen (h.reflTransGen 3 0)
  exact absurd h30 (by decide)

/-- The strongly connected component of `0` in `sccWitnessDigraphFinFour` has finite vertex set
`{0, 1, 2}`. -/
theorem finset_toSCC_zero_sccWitnessDigraphFinFour :
    (sccWitnessDigraphFinFour.toSCC 0).finset = {0, 1, 2} := by
  have h01 : ReflTransGen sccWitnessDigraphFinFour.Adj 0 1 := .single (by decide)
  have h12 : ReflTransGen sccWitnessDigraphFinFour.Adj 1 2 := .single (by decide)
  have h20 : ReflTransGen sccWitnessDigraphFinFour.Adj 2 0 := .single (by decide)
  ext v
  rw [SCC.mem_finset, toSCC_eq_iff]
  fin_cases v
  · simp [ReflTransGen.refl]
  · simp [h12.trans h20, h01]
  · simp [h20, h01.trans h12]
  · refine ⟨fun ⟨h30, _⟩ ↦ ?_, fun hmem ↦ absurd hmem (by decide)⟩
    exact absurd (isSink_three_sccWitnessDigraphFinFour.eq_of_reflTransGen h30) (by decide)

/-- The strongly connected component of `3` in `sccWitnessDigraphFinFour` has finite vertex set
`{3}`. -/
theorem finset_toSCC_three_sccWitnessDigraphFinFour :
    (sccWitnessDigraphFinFour.toSCC 3).finset = {3} := by
  ext v
  rw [SCC.mem_finset, toSCC_eq_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h3v⟩ ↦ isSink_three_sccWitnessDigraphFinFour.eq_of_reflTransGen h3v, ?_⟩
  rintro rfl
  exact ⟨.refl, .refl⟩

/-- `sccWitnessDigraphFinFour` has at least two distinct strongly connected components (`toSCC 0`
and `toSCC 3`). -/
theorem toSCC_zero_ne_toSCC_three_sccWitnessDigraphFinFour :
    sccWitnessDigraphFinFour.toSCC 0 ≠ sccWitnessDigraphFinFour.toSCC 3 := by
  intro heq
  have hmem : (3 : Fin 4) ∈ (sccWitnessDigraphFinFour.toSCC 0).finset := by
    rw [heq, finset_toSCC_three_sccWitnessDigraphFinFour]
    exact Finset.mem_singleton_self 3
  rw [finset_toSCC_zero_sccWitnessDigraphFinFour] at hmem
  revert hmem
  decide

/-- Every strongly connected component of `sccWitnessDigraphFinFour` is either `toSCC 0` or
`toSCC 3`. -/
theorem eq_toSCC_zero_or_three_sccWitnessDigraphFinFour (C : sccWitnessDigraphFinFour.SCC) :
    C = sccWitnessDigraphFinFour.toSCC 0 ∨ C = sccWitnessDigraphFinFour.toSCC 3 := by
  obtain ⟨v, rfl⟩ := sccWitnessDigraphFinFour.toSCC_surjective C
  fin_cases v
  · exact .inl rfl
  · left
    rw [← SCC.mem_finset, finset_toSCC_zero_sccWitnessDigraphFinFour]
    decide
  · left
    rw [← SCC.mem_finset, finset_toSCC_zero_sccWitnessDigraphFinFour]
    decide
  · exact .inr rfl

/-- Explicit digraph isomorphism between the non-singleton strong component induced on
`(sccWitnessDigraphFinFour.toSCC 0).finset` and `cycTournamentFinThree`. -/
noncomputable def sccWitnessInduceZeroIso :
    (sccWitnessDigraphFinFour.induce
      ((sccWitnessDigraphFinFour.toSCC 0).finset : Set (Fin 4))).Iso cycTournamentFinThree where
  toFun x := ⟨x.1.1, by
    rcases x with ⟨v, hv⟩
    have hv0 : v ∈ ({0, 1, 2} : Finset (Fin 4)) :=
      finset_toSCC_zero_sccWitnessDigraphFinFour ▸ Finset.mem_coe.mp hv
    fin_cases v <;> simp_all⟩
  invFun i := ⟨⟨i.1, i.2.trans (by decide)⟩, by
    rw [Finset.mem_coe, finset_toSCC_zero_sccWitnessDigraphFinFour]
    fin_cases i <;> decide⟩
  left_inv x := by ext; rfl
  right_inv i := by ext; rfl
  map_rel_iff' {x y} := by
    rw [induce_adj]
    rcases x with ⟨x, hx'⟩
    rcases y with ⟨y, hy'⟩
    have hx : x ∈ ({0, 1, 2} : Finset (Fin 4)) :=
      finset_toSCC_zero_sccWitnessDigraphFinFour ▸ Finset.mem_coe.mp hx'
    have hy : y ∈ ({0, 1, 2} : Finset (Fin 4)) :=
      finset_toSCC_zero_sccWitnessDigraphFinFour ▸ Finset.mem_coe.mp hy'
    fin_cases x <;> fin_cases y <;> simp_all

/-- The forward map of `sccWitnessInduceZeroIso` preserves the underlying `ℕ` index. -/
theorem val_sccWitnessInduceZeroIso_apply
    (x : ↥((sccWitnessDigraphFinFour.toSCC 0).finset : Set (Fin 4))) :
    (sccWitnessInduceZeroIso x : ℕ) = (x.1 : ℕ) := by rfl

/-- The inverse map of `sccWitnessInduceZeroIso` embeds `i : Fin 3` as `⟨i.1, _⟩ : Fin 4`. -/
theorem coe_sccWitnessInduceZeroIso_symm_apply (i : Fin 3) :
    ((sccWitnessInduceZeroIso.symm i :
      ↥((sccWitnessDigraphFinFour.toSCC 0).finset : Set (Fin 4))) : Fin 4) =
      ⟨i.1, i.2.trans (by decide)⟩ := by rfl

/-- The induced subdigraph on the singleton sink component
`(sccWitnessDigraphFinFour.toSCC 3).finset` is acyclic. -/
theorem isAcyclic_induce_toSCC_three_sccWitnessDigraphFinFour :
    (sccWitnessDigraphFinFour.induce
      ((sccWitnessDigraphFinFour.toSCC 3).finset : Set (Fin 4))).IsAcyclic := by
  rw [isAcyclic_iff]
  intro v hv
  obtain ⟨u, hadj, -⟩ := TransGen.head'_iff.mp hv
  rcases v with ⟨v, hv_mem⟩
  have hmem : v ∈ (sccWitnessDigraphFinFour.toSCC 3).finset := Finset.mem_coe.mp hv_mem
  rw [finset_toSCC_three_sccWitnessDigraphFinFour, Finset.mem_singleton] at hmem
  have hadj' : sccWitnessDigraphFinFour.Adj v u.1 := induce_adj.mp hadj
  rw [hmem] at hadj'
  exact isSink_three_sccWitnessDigraphFinFour u.1 hadj'

/-- `sccWitnessDigraphFinFour` is `3`-Always Winnable, verified via the strong component
reduction: its `3`-cycle component `{0, 1, 2}` is isomorphic to `cycTournamentFinThree` (which is
`3`-AW) and its singleton sink component `{3}` is acyclic (hence `3`-AW). -/
theorem isAlwaysWinnable_three_sccWitnessDigraphFinFour :
    IsAlwaysWinnable sccWitnessDigraphFinFour 3 := by
  rw [isAlwaysWinnable_iff_forall_scc]
  intro C
  rcases eq_toSCC_zero_or_three_sccWitnessDigraphFinFour C with rfl | rfl
  · exact (isAlwaysWinnable_iff_of_iso sccWitnessInduceZeroIso).mpr
      isAlwaysWinnable_three_cycTournamentFinThree
  · exact isAlwaysWinnable_of_isAcyclic
      isAcyclic_induce_toSCC_three_sccWitnessDigraphFinFour 3

/-- `sccWitnessDigraphFinFour` is not `2`-Always Winnable, verified via the strong component
reduction: its `3`-cycle component `{0, 1, 2}` is isomorphic to `cycTournamentFinThree`, which is
not `2`-AW. -/
theorem not_isAlwaysWinnable_two_sccWitnessDigraphFinFour :
    ¬ IsAlwaysWinnable sccWitnessDigraphFinFour 2 := by
  rw [isAlwaysWinnable_iff_forall_scc]
  intro h
  exact not_isAlwaysWinnable_two_cycTournamentFinThree
    ((isAlwaysWinnable_iff_of_iso sccWitnessInduceZeroIso).mp
      (h (sccWitnessDigraphFinFour.toSCC 0)))

end MultiComponentWitness

end Papers.arxiv_2306_06017
