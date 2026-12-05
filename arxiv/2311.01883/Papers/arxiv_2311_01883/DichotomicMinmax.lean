module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.Preliminaries
public import PaperLib.Optimization.Multiobjective.BiobjectiveSearch

import Papers.arxiv_2311_01883.MultiObjOptPessExistence

/-!
# Dichotomic Search for Biobjective Mixed-Integer Linear Minmax Optimization

This module formalizes Section 3 of Chlumsky-Harttmann, Schmidt,
and Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`),
covering:

1. **Biobjective mixed-integer linear optimization**:
   finiteness of the extreme supported nondominated set on mixed-integer polytopes, correctness and
   iteration counts of `algo:DichotomicSearch` (`lem_dichotomic_correct`), and existence of
   terminating runs (`exists_dichotomicRun_milp`).
2. **Bottleneck reformulation and minmax dichotomic search**: `broBottleneckSet` (`BRO_BN(U)`),
`broBottleneckObj`,
   equivalence of feasible sets, Pareto fronts, extreme supported nondominated points, and extreme
   supported representative sets (`lem_bro_brobn_*`), and direct dichotomic
   search on `BRO(U)` for finite uncertainty sets (`lem_dichotomicSearch_bro_finiteU`) and
   polytopal uncertainty sets via extreme-point
   invariance (`lem_dichotomicSearch_bro_polytopeU`).

## Main declarations

- **Mixed-integer linear dichotomic search**:
  `Papers.arxiv_2311_01883.finite_extremeSupportedNondominatedSet_of_isLinearMap`,
  `Papers.arxiv_2311_01883.lem_dichotomic_correct`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_milp`.
- **Bottleneck equivalence**:
  `Papers.arxiv_2311_01883.broBottleneckSet`, `Papers.arxiv_2311_01883.broBottleneckObj`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_feasible`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_efficient`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_paretoFront`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_esn`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_esnRep`.
- **Minmax dichotomic search**:
  `Papers.arxiv_2311_01883.finite_extremeSupportedNondominatedSet_bro`,
  `Papers.arxiv_2311_01883.lem_dichotomicSearch_bro_finiteU`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_bro_finiteU`,
  `Papers.arxiv_2311_01883.isDichotomicRun_bro_iff_extremePoints`,
  `Papers.arxiv_2311_01883.lem_dichotomicSearch_bro_polytopeU`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_bro_polytopeU`.

## Source correspondence

Anchored to `arXiv:2311.01883`
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`,
Section `\label{sec:DichotomicSearch}`:

- `\eqref{eq:bioobjective-linear-mip}`, and
  `\label{lem:Dichotomic}`:
  `Papers.arxiv_2311_01883.lem_dichotomic_correct`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_milp`.
- `\label{lem:BRO-BROBN}`: `Papers.arxiv_2311_01883.lem_bro_brobn_feasible`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_efficient`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_paretoFront`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_esn`,
  `Papers.arxiv_2311_01883.lem_bro_brobn_esnRep`.
- `\label{lem:DichotomicSearch-BRO-finiteU}`:
  `Papers.arxiv_2311_01883.lem_dichotomicSearch_bro_finiteU`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_bro_finiteU`.
- `\label{lem:DichotomicSearch-BRO-polytopeU}`:
  `Papers.arxiv_2311_01883.isDichotomicRun_bro_iff_extremePoints`,
  `Papers.arxiv_2311_01883.lem_dichotomicSearch_bro_polytopeU`,
  `Papers.arxiv_2311_01883.exists_dichotomicRun_bro_polytopeU`.

## Formalization Notes

In `arXiv:2311.01883v1`, Lemma `\label{lem:Dichotomic}` (`L854–865`) assumes only `(ideal)`
(`HasIdealPoint`) without compactness/boundedness or rationality of the polyhedron `P`, and states
`2|Y^*| - 3` iterations for `|Y^*| > 2` (omitting `|Y^*| = 2`, where `2 · 2 - 3 = 1` iteration
occurs, and not filtering collinear non-extreme supported edge points from `Y^*`). On an unbounded
irrational polyhedron intersected with `ℤⁿ` satisfying `(ideal)` and finiteness of `Y_ESN`, both
`(dom)` and attainment of weighted-sum minima on line 17 (`L823`) can fail
(`erratum_lemDichotomic_unbounded_irrational_milp` in
`Papers/arxiv_2311_01883/ErrataCounterexamples.lean`). We state `lem_dichotomic_correct` with
compact `P` (`Convex.IsCompactPolyhedron P`), prove the exact iteration identities for both
`(Yseq T).card = 1` and `2 ≤ (Yseq T).card`, and recover `Y_ESN` via `dichotomicCornerFilter`.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set

/-! ### Dichotomic search for biobjective mixed-integer linear optimization (`lem:Dichotomic`) -/

section MILPDichotomic

private lemma continuous_of_forall_isLinearMap {n : ℕ} {g : (Fin n → ℝ) → Fin 2 → ℝ}
    (hlin : ∀ i, IsLinearMap ℝ (fun x ↦ g x i)) : Continuous g := by
  rw [continuous_pi_iff]
  intro i
  exact (hlin i).mk'.continuous_of_finiteDimensional

/-- For any nonempty mixed-integer feasible set `broFeasibleSet P k` (`k ≤ n`) of a compact convex
polyhedron `P` and linear objective `g : (Fin n → ℝ) → Fin 2 → ℝ`, the extreme supported
nondominated set `extremeSupportedNondominatedSet (g '' broFeasibleSet P k)` is finite. -/
theorem finite_extremeSupportedNondominatedSet_of_isLinearMap {n : ℕ} {P : Set (Fin n → ℝ)}
    {k : ℕ} {g : (Fin n → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hlin : ∀ i, IsLinearMap ℝ (fun x ↦ g x i)) :
    (extremeSupportedNondominatedSet (g '' broFeasibleSet P k)).Finite := by
  let U₁ : Set (Fin 1 → ℝ) := {fun _ ↦ (0 : ℝ)}
  let f₁ : (Fin n → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ i ↦ g x i
  have hbro : IsBRO P k U₁ f₁ := by
    rw [isBRO_iff]
    refine ⟨hP, hk, hX_ne, Or.inl ⟨Set.finite_singleton _, Set.singleton_nonempty _, ?_⟩⟩
    exact ⟨fun _ _ i ↦ hlin i, fun _ _ _ ↦ continuousOn_const⟩
  have hrob : robustObj f₁ U₁ = g := by
    funext x i
    have hIm : (fun ξ ↦ f₁ x ξ i) '' U₁ = {g x i} := by
      ext r; simp [U₁, f₁]
    rw [robustObj_apply, hIm, csSup_singleton]
  have hfin := finite_extremeSupportedNondominatedSet_of_isBRO hbro Subset.rfl
    (Set.finite_singleton _) (Set.singleton_nonempty _)
  rwa [hrob] at hfin

/-- Correctness and complexity of `algo:DichotomicSearch` for a
biobjective mixed-integer linear problem `\eqref{eq:bioobjective-linear-mip}` on
`broFeasibleSet P k` (`Convex.IsCompactPolyhedron P`, `k ≤ n`) with linear objectives `g`. -/
theorem lem_dichotomic_correct {n : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {g : (Fin n → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hlin : ∀ i, IsLinearMap ℝ (fun x ↦ g x i))
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hRun : IsDichotomicRun (broFeasibleSet P k) g Lseq Yseq Xseq T) :
    let X := broFeasibleSet P k
    let Y := g '' X
    ((Xseq T : Set (Fin n → ℝ)) ⊆ X ∧
      g '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    (extremeSupportedNondominatedSet Y ⊆ (Yseq T : Set (Fin 2 → ℝ)) ∧
      (Yseq T : Set (Fin 2 → ℝ)) ⊆ supportedNondominatedSet Y) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet X g
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | g x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) ∧
    ((Yseq T).card ≤ 2 * (extremeSupportedNondominatedSet Y).ncard - 1 ∧
      (2 ≤ (Yseq T).card → T ≤ 4 * (extremeSupportedNondominatedSet Y).ncard - 5)) := by
  have hY_comp : IsCompact (g '' broFeasibleSet P k) :=
    (isCompact_broFeasibleSet hP.isCompact).image (continuous_of_forall_isLinearMap hlin)
  have hESN_fin := finite_extremeSupportedNondominatedSet_of_isLinearMap hP hk hX_ne hlin
  exact dichotomicSearch_correctness hY_comp hESN_fin hRun

/-- Existence and finite termination of `algo:DichotomicSearch` for any nonempty biobjective
mixed-integer linear problem on `broFeasibleSet P k` (`Convex.IsCompactPolyhedron P`, `k ≤ n`). -/
theorem exists_dichotomicRun_milp {n : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {g : (Fin n → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hlin : ∀ i, IsLinearMap ℝ (fun x ↦ g x i)) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)),
      IsDichotomicRun (broFeasibleSet P k) g Lseq Yseq Xseq T := by
  have hY_ne : (g '' broFeasibleSet P k).Nonempty := hX_ne.image g
  have hY_comp : IsCompact (g '' broFeasibleSet P k) :=
    (isCompact_broFeasibleSet hP.isCompact).image (continuous_of_forall_isLinearMap hlin)
  have hESN_fin := finite_extremeSupportedNondominatedSet_of_isLinearMap hP hk hX_ne hlin
  exact exists_dichotomicRun hY_ne hY_comp hESN_fin

end MILPDichotomic

/-! ### Bottleneck reformulation `BRO_BN(U)` (`lem:BRO-BROBN`) -/

section BottleneckReformulation

/-- The feasible set `{(x, y) ∈ broFeasibleSet P k × ℝ² | ∀ ξ ∈ U, ∀ i, f x ξ i ≤ y i}` of the
bottleneck reformulation `BRO_BN(U)`. -/
@[expose] def broBottleneckSet {n m : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) :
    Set ((Fin n → ℝ) × (Fin 2 → ℝ)) :=
  {p | p.1 ∈ broFeasibleSet P k ∧ ∀ ξ ∈ U, ∀ i, f p.1 ξ i ≤ p.2 i}

/-- Definitional equality for `Papers.arxiv_2311_01883.broBottleneckSet`. -/
theorem broBottleneckSet_def {n m : ℕ} (P : Set (Fin n → ℝ)) (k : ℕ) (U : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ) :
    broBottleneckSet P k U f =
      {p | p.1 ∈ broFeasibleSet P k ∧ ∀ ξ ∈ U, ∀ i, f p.1 ξ i ≤ p.2 i} := rfl

/-- Membership characterization for `Papers.arxiv_2311_01883.broBottleneckSet`. -/
@[simp, grind =]
theorem mem_broBottleneckSet_iff {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {p : (Fin n → ℝ) × (Fin 2 → ℝ)} :
    p ∈ broBottleneckSet P k U f ↔
      p.1 ∈ broFeasibleSet P k ∧ ∀ ξ ∈ U, ∀ i, f p.1 ξ i ≤ p.2 i := Iff.rfl

/-- Objective map `(x, y) ↦ y` of the bottleneck reformulation `BRO_BN(U)`. -/
@[expose] def broBottleneckObj {n : ℕ} : (Fin n → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ := Prod.snd

/-- Definitional equality for `Papers.arxiv_2311_01883.broBottleneckObj`. -/
theorem broBottleneckObj_def {n : ℕ} :
    (broBottleneckObj : (Fin n → ℝ) × (Fin 2 → ℝ) → Fin 2 → ℝ) = Prod.snd := rfl

/-- Evaluation lemma for `Papers.arxiv_2311_01883.broBottleneckObj`. -/
@[simp, grind =]
theorem broBottleneckObj_apply {n : ℕ} (p : (Fin n → ℝ) × (Fin 2 → ℝ)) :
    broBottleneckObj p = p.2 := rfl

/-- Part (i) of Lemma `lem:BRO-BROBN`: under `U.Nonempty` and upper boundedness of `f x · i` on
`U` for all `x ∈ broFeasibleSet P k`, `broBottleneckSet P k U f` equals
`{(x, y) | x ∈ broFeasibleSet P k ∧ robustObj f U x ≤ y}` and is nonempty whenever
`broFeasibleSet P k` is nonempty. -/
theorem lem_bro_brobn_feasible {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty)
    (hbdd : ∀ x ∈ broFeasibleSet P k, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U)) :
    broBottleneckSet P k U f =
      {p : (Fin n → ℝ) × (Fin 2 → ℝ) | p.1 ∈ broFeasibleSet P k ∧ robustObj f U p.1 ≤ p.2} ∧
    ((broFeasibleSet P k).Nonempty → (broBottleneckSet P k U f).Nonempty) := by
  have heq : broBottleneckSet P k U f =
      {p : (Fin n → ℝ) × (Fin 2 → ℝ) | p.1 ∈ broFeasibleSet P k ∧ robustObj f U p.1 ≤ p.2} := by
    ext p
    simp only [mem_broBottleneckSet_iff, Set.mem_ofPred_eq, Pi.le_def, and_congr_right_iff]
    intro hx
    constructor
    · intro h i
      rw [robustObj_apply]
      exact csSup_le (hU_ne.image _) (by rintro _ ⟨ξ, hξ, rfl⟩; exact h ξ hξ i)
    · intro h ξ hξ i
      exact (le_robustObj_of_mem (hbdd p.1 hx i) hξ).trans (h i)
  refine ⟨heq, fun ⟨x, hx⟩ ↦ ⟨(x, robustObj f U x), ?_⟩⟩
  rw [heq]
  exact ⟨hx, le_rfl⟩

/-- Part (ii) (efficiency equivalence) of Lemma `lem:BRO-BROBN`: `(x, y)` is Pareto efficient for
`BRO_BN(U)` if and only if `x` is Pareto efficient for `BRO(U)` and `y = robustObj f U x`. -/
theorem lem_bro_brobn_efficient {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty)
    (hbdd : ∀ x ∈ broFeasibleSet P k, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (p : (Fin n → ℝ) × (Fin 2 → ℝ)) :
    IsEfficient (broBottleneckSet P k U f) broBottleneckObj p ↔
      IsEfficient (broFeasibleSet P k) (robustObj f U) p.1 ∧ p.2 = robustObj f U p.1 := by
  have hfeas := (lem_bro_brobn_feasible hU_ne hbdd).1
  rw [isEfficient_iff, isEfficient_iff, hfeas]
  constructor
  · rintro ⟨⟨hx, hle⟩, hno⟩
    have hy_eq : p.2 = robustObj f U p.1 := by
      by_contra hne
      have hlt : broBottleneckObj (p.1, robustObj f U p.1) < broBottleneckObj p :=
        lt_of_le_of_ne hle (Ne.symm hne)
      exact hno (p.1, robustObj f U p.1) ⟨hx, le_rfl⟩ hlt
    refine ⟨⟨hx, fun x' hx' hlt ↦ ?_⟩, hy_eq⟩
    have hlt' : broBottleneckObj (x', robustObj f U x') < broBottleneckObj p := by
      simpa [hy_eq] using hlt
    exact hno (x', robustObj f U x') ⟨hx', le_rfl⟩ hlt'
  · rintro ⟨⟨hx, hno⟩, hy_eq⟩
    refine ⟨⟨hx, hy_eq ▸ le_rfl⟩, fun q ⟨hqX, hq_le⟩ hlt ↦ ?_⟩
    have hlt' : robustObj f U q.1 < robustObj f U p.1 := by
      have h1 : robustObj f U q.1 ≤ broBottleneckObj q := hq_le
      have h2 : broBottleneckObj p = robustObj f U p.1 := hy_eq
      exact lt_of_le_of_lt h1 (h2 ▸ hlt)
    exact hno q.1 hqX hlt'

/-- Part (ii) (nondominated image coincidence) of Lemma `lem:BRO-BROBN`: the Pareto fronts of
`BRO(U)` and `BRO_BN(U)` coincide. -/
theorem lem_bro_brobn_paretoFront {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty)
    (hbdd : ∀ x ∈ broFeasibleSet P k, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U)) :
    paretoFront (broBottleneckSet P k U f) broBottleneckObj =
      paretoFront (broFeasibleSet P k) (robustObj f U) := by
  ext y
  simp only [mem_paretoFront_iff, lem_bro_brobn_efficient hU_ne hbdd]
  constructor
  · rintro ⟨p, ⟨heff, hy_eq⟩, rfl⟩
    exact ⟨p.1, heff, hy_eq.symm⟩
  · rintro ⟨x, heff, rfl⟩
    exact ⟨(x, robustObj f U x), ⟨heff, rfl⟩, rfl⟩

/-- Part (iii) of Lemma `lem:BRO-BROBN`: the sets of extreme supported nondominated points of
`BRO(U)` and `BRO_BN(U)` coincide. -/
theorem lem_bro_brobn_esn {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty)
    (hbdd : ∀ x ∈ broFeasibleSet P k, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U)) :
    extremeSupportedNondominatedSet (broBottleneckObj '' broBottleneckSet P k U f) =
      extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k) := by
  have hpf : paretoFrontSet (broBottleneckObj '' broBottleneckSet P k U f) =
      paretoFrontSet (robustObj f U '' broFeasibleSet P k) := by
    rw [← paretoFront_eq_paretoFrontSet, ← paretoFront_eq_paretoFrontSet]
    exact lem_bro_brobn_paretoFront hU_ne hbdd
  ext y
  simp only [mem_extremeSupportedNondominatedSet_iff, isExtremeSupportedNondominated_iff, hpf]

/-- Part (iv) of Lemma `lem:BRO-BROBN`: `X_rep ⊆ broFeasibleSet P k` is an extreme supported
representative set for `BRO(U)` if and only if `{(x, y) | x ∈ X_rep ∧ y = robustObj f U x}` is an
extreme supported representative set for `BRO_BN(U)`. -/
theorem lem_bro_brobn_esnRep {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU_ne : U.Nonempty)
    (hbdd : ∀ x ∈ broFeasibleSet P k, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (X_rep : Set (Fin n → ℝ)) :
    IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U) X_rep ↔
      IsExtremeSupportedRepresentativeSet (broBottleneckSet P k U f) broBottleneckObj
        {p : (Fin n → ℝ) × (Fin 2 → ℝ) | p.1 ∈ X_rep ∧ p.2 = robustObj f U p.1} := by
  have hfeas := (lem_bro_brobn_feasible hU_ne hbdd).1
  have hesn := lem_bro_brobn_esn hU_ne hbdd
  have himg : broBottleneckObj ''
      {p : (Fin n → ℝ) × (Fin 2 → ℝ) | p.1 ∈ X_rep ∧ p.2 = robustObj f U p.1} =
      robustObj f U '' X_rep := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists]
    constructor
    · rintro ⟨x, y', ⟨hxR, rfl⟩, rfl⟩
      exact ⟨x, hxR, rfl⟩
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨x, robustObj f U x, ⟨hxR, rfl⟩, rfl⟩
  rw [isExtremeSupportedRepresentativeSet_iff, isExtremeSupportedRepresentativeSet_iff, hesn,
    hfeas, himg]
  refine and_congr_left' ⟨fun hsub p hp ↦ ⟨hsub hp.1, hp.2.ge⟩, fun hsub x hxR ↦ ?_⟩
  exact (hsub (a := (x, robustObj f U x)) ⟨hxR, rfl⟩).1

end BottleneckReformulation

/-! ### Direct dichotomic search on `BRO(U)` (`lem:DichotomicSearch-BRO-finiteU` & `polytopeU`) -/

section MinmaxDichotomic

/-- For any `(BRO)` instance `IsBRO P k U f` (whether `U` is finite or a polytope), the set of
extreme supported nondominated points of `BRO(U)` is finite. -/
theorem finite_extremeSupportedNondominatedSet_bro {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k U f) :
    (extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k)).Finite := by
  rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, hU_ne, -⟩ | ⟨hU_poly, hf_poly⟩
  · exact finite_extremeSupportedNondominatedSet_of_isBRO hbro Subset.rfl hU_fin hU_ne
  · have hExt_fin : (U.extremePoints ℝ).Finite :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU_poly).2.extremePoints_finite
    obtain ⟨ξ₀, hξ₀_ext, _⟩ :=
      exists_mem_extremePoints_isMaxOn_of_quasiconvexOn hU_poly
        ((quasiconvexOn_iff_le_max (f := fun _ ↦ (0 : ℝ))).mpr
          ⟨hU_poly.convex, fun _ _ _ _ _ _ _ _ _ ↦ le_max_left _ _⟩)
    have hExt_ne : (U.extremePoints ℝ).Nonempty := ⟨ξ₀, hξ₀_ext⟩
    have heq_img : robustObj f U '' broFeasibleSet P k =
        robustObj f (U.extremePoints ℝ) '' broFeasibleSet P k :=
      (hf_poly.robustObj_eqOn_extremePoints hU_poly).image_eq
    rw [heq_img]
    exact finite_extremeSupportedNondominatedSet_of_isBRO hbro extremePoints_subset hExt_fin hExt_ne

private lemma isCompact_image_robustObj_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k U f) :
    IsCompact (robustObj f U '' broFeasibleSet P k) := by
  have hjoint : ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
      (broFeasibleSet P k ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hbro.isBROFiniteObj.1 hbro.isBROFiniteObj.2
  exact hbro.isCompact_feasible.image_of_continuousOn
    (continuousOn_robustObj_of_isCompact hbro.nonempty_U hbro.isCompact_U hjoint)

/-- Lemma `lem:DichotomicSearch-BRO-finiteU`: for a `(BRO)` instance with nonempty finite `U`,
applying `algo:DichotomicSearch` directly to `(broFeasibleSet P k, robustObj f U)` returns all
extreme supported nondominated points (after `dichotomicCornerFilter`) and an extreme supported
representative set in `0` iterations if `(Yseq T).card = 1` and `2 * (Yseq T).card - 3` iterations
if `2 ≤ (Yseq T).card`. -/
theorem lem_dichotomicSearch_bro_finiteU {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k) U f)
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hRun : IsDichotomicRun (broFeasibleSet P k) (robustObj f U) Lseq Yseq Xseq T) :
    let X := broFeasibleSet P k
    let Y := robustObj f U '' X
    ((Xseq T : Set (Fin n → ℝ)) ⊆ X ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    (extremeSupportedNondominatedSet Y ⊆ (Yseq T : Set (Fin 2 → ℝ)) ∧
      (Yseq T : Set (Fin 2 → ℝ)) ⊆ supportedNondominatedSet Y) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet X (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) ∧
    ((Yseq T).card ≤ 2 * (extremeSupportedNondominatedSet Y).ncard - 1 ∧
      (2 ≤ (Yseq T).card → T ≤ 4 * (extremeSupportedNondominatedSet Y).ncard - 5)) := by
  have hbro : IsBRO P k U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inl ⟨hU_fin, hU_ne, hf⟩⟩
  exact dichotomicSearch_correctness (isCompact_image_robustObj_of_isBRO hbro)
    (finite_extremeSupportedNondominatedSet_bro hbro) hRun

/-- Existence and finite termination of `algo:DichotomicSearch` applied directly to `BRO(U)` when
`U` is nonempty and finite. -/
theorem exists_dichotomicRun_bro_finiteU {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU_fin : U.Finite) (hU_ne : U.Nonempty)
    (hf : IsBROFiniteObj (broFeasibleSet P k) U f) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)),
      IsDichotomicRun (broFeasibleSet P k) (robustObj f U) Lseq Yseq Xseq T := by
  have hbro : IsBRO P k U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inl ⟨hU_fin, hU_ne, hf⟩⟩
  exact exists_dichotomicRun (hX_ne.image _) (isCompact_image_robustObj_of_isBRO hbro)
    (finite_extremeSupportedNondominatedSet_bro hbro)

/-- Exact step-for-step equivalence between running `algo:DichotomicSearch` on `BRO(U)` and on
`BRO(U.extremePoints ℝ)` when `U` is a compact convex polyhedron and `f x · i` is quasiconvex on
`U` for all `x ∈ broFeasibleSet P k`. -/
theorem isDichotomicRun_bro_iff_extremePoints {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hU : Convex.IsCompactPolyhedron U) (hf : IsBROPolytopeObj (broFeasibleSet P k) U f)
    (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
    (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)) (T : ℕ) :
    IsDichotomicRun (broFeasibleSet P k) (robustObj f U) Lseq Yseq Xseq T ↔
      IsDichotomicRun (broFeasibleSet P k) (robustObj f (U.extremePoints ℝ))
        Lseq Yseq Xseq T := by
  have heqOn := hf.robustObj_eqOn_extremePoints hU
  have himg := heqOn.image_eq
  have hlexL : ∀ y, IsLexMinLeft (robustObj f U '' broFeasibleSet P k) y ↔
      IsLexMinLeft (robustObj f (U.extremePoints ℝ) '' broFeasibleSet P k) y := fun y ↦ by
    rw [himg]
  have hlexR : ∀ y, IsLexMinRight (robustObj f U '' broFeasibleSet P k) y ↔
      IsLexMinRight (robustObj f (U.extremePoints ℝ) '' broFeasibleSet P k) y := fun y ↦ by
    rw [himg]
  have hinit : (∃ xL xR, IsDichotomicInit (broFeasibleSet P k) (robustObj f U)
        xL xR (Lseq 0) (Yseq 0) (Xseq 0)) ↔
      (∃ xL xR, IsDichotomicInit (broFeasibleSet P k) (robustObj f (U.extremePoints ℝ))
        xL xR (Lseq 0) (Yseq 0) (Xseq 0)) := by
    refine exists₂_congr fun xL xR ↦ ?_
    simp only [isDichotomicInit_iff]
    refine and_congr_right fun hxL ↦ and_congr_right fun hxR ↦ ?_
    rw [heqOn hxL, heqOn hxR, hlexL, hlexR]
  have hstep : ∀ t, IsDichotomicStep (broFeasibleSet P k) (robustObj f U)
        (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1)) ↔
      IsDichotomicStep (broFeasibleSet P k) (robustObj f (U.extremePoints ℝ))
        (Lseq t) (Yseq t) (Xseq t) (Lseq (t + 1)) (Yseq (t + 1)) (Xseq (t + 1)) := by
    intro t
    simp only [isDichotomicStep_iff]
    refine exists₄_congr fun yl yr L_rest xStar ↦ and_congr_right fun _ ↦
      and_congr_right fun hxStar ↦ ?_
    have hmin_iff : IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * robustObj f U x i)
          (broFeasibleSet P k) xStar ↔
        IsMinOn (fun x ↦ ∑ i, chordNormal yl yr i * robustObj f (U.extremePoints ℝ) x i)
          (broFeasibleSet P k) xStar := by
      refine forall₂_congr fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq]
      rw [heqOn hxStar, heqOn hx]
    rw [hmin_iff, heqOn hxStar]
  simp only [isDichotomicRun_iff, hinit]
  exact and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun t _ ↦ hstep t

/-- Lemma `lem:DichotomicSearch-BRO-polytopeU`: for a `(BRO)` instance with a compact convex
polyhedron `U` and continuous quasiconvex objectives `f x · i` on `convexHull ℝ U`, applying
`algo:DichotomicSearch` directly to `(broFeasibleSet P k, robustObj f U)` (without enumerating
`U.extremePoints ℝ`) returns all extreme supported nondominated points (after
`dichotomicCornerFilter`) and an extreme supported representative set in `0` iterations if
`(Yseq T).card = 1` and `2 * (Yseq T).card - 3` iterations if `2 ≤ (Yseq T).card`. -/
theorem lem_dichotomicSearch_bro_polytopeU {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU : Convex.IsCompactPolyhedron U) (hf : IsBROPolytopeObj (broFeasibleSet P k) U f)
    {Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ))}
    {Yseq : ℕ → Finset (Fin 2 → ℝ)} {Xseq : ℕ → Finset (Fin n → ℝ)} {T : ℕ}
    (hRun : IsDichotomicRun (broFeasibleSet P k) (robustObj f U) Lseq Yseq Xseq T) :
    let X := broFeasibleSet P k
    let Y := robustObj f U '' X
    ((Xseq T : Set (Fin n → ℝ)) ⊆ X ∧
      robustObj f U '' (Xseq T : Set (Fin n → ℝ)) = (Yseq T : Set (Fin 2 → ℝ))) ∧
    (extremeSupportedNondominatedSet Y ⊆ (Yseq T : Set (Fin 2 → ℝ)) ∧
      (Yseq T : Set (Fin 2 → ℝ)) ⊆ supportedNondominatedSet Y) ∧
    ((dichotomicCornerFilter (Yseq T) : Set (Fin 2 → ℝ)) = extremeSupportedNondominatedSet Y) ∧
    IsExtremeSupportedRepresentativeSet X (robustObj f U)
      {x ∈ (Xseq T : Set (Fin n → ℝ)) | robustObj f U x ∈ dichotomicCornerFilter (Yseq T)} ∧
    (((Yseq T).card = 1 ∧ T = 0) ∨ (2 ≤ (Yseq T).card ∧ T = 2 * (Yseq T).card - 3)) ∧
    ((Yseq T).card ≤ 2 * (extremeSupportedNondominatedSet Y).ncard - 1 ∧
      (2 ≤ (Yseq T).card → T ≤ 4 * (extremeSupportedNondominatedSet Y).ncard - 5)) := by
  have hbro : IsBRO P k U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  exact dichotomicSearch_correctness (isCompact_image_robustObj_of_isBRO hbro)
    (finite_extremeSupportedNondominatedSet_bro hbro) hRun

/-- Existence and finite termination of `algo:DichotomicSearch` applied directly to `BRO(U)` when
`U` is a compact convex polyhedron. -/
theorem exists_dichotomicRun_bro_polytopeU {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU : Convex.IsCompactPolyhedron U) (hf : IsBROPolytopeObj (broFeasibleSet P k) U f) :
    ∃ (T : ℕ) (Lseq : ℕ → List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Yseq : ℕ → Finset (Fin 2 → ℝ)) (Xseq : ℕ → Finset (Fin n → ℝ)),
      IsDichotomicRun (broFeasibleSet P k) (robustObj f U) Lseq Yseq Xseq T := by
  have hbro : IsBRO P k U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  exact exists_dichotomicRun (hX_ne.image _) (isCompact_image_robustObj_of_isBRO hbro)
    (finite_extremeSupportedNondominatedSet_bro hbro)

end MinmaxDichotomic

end Papers.arxiv_2311_01883
