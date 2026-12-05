module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.MultiObjOptPessAlgo

import Papers.arxiv_2311_01883.SingleObjOptPess
import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Existence and Finite Termination of Multiobjective Optimization–Pessimization

This module proves existence and finite termination of runs of `algo:OptPess-multiobjective`
(Section 4.2, `\label{sec:OptPess-multiobjective}` of Chlumsky-Harttmann, Schmidt, and Schöbel,
`arXiv:2311.01883v1`), finiteness of the extreme supported nondominated set of every finite
subproblem `BRO(U')`, and a concrete 3-iteration mixed-integer bilinear `(BRO)` witness.

## Main declarations

- **Existence and `(BRO)` finiteness**:
  `Papers.arxiv_2311_01883.exists_finite_isExtremeSupportedRepresentativeSet_of_finite`,
  `Papers.arxiv_2311_01883.exists_multiOptPessRun_of_finite`,
  `Papers.arxiv_2311_01883.exists_multiOptPessExtremeRun_of_quasiconvexOn`,
  `Papers.arxiv_2311_01883.exists_multiOptPessRun_of_isCompact`,
  `Papers.arxiv_2311_01883.finite_extremeSupportedNondominatedSet_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_multiOptPessRun_of_isBRO`,
  `Papers.arxiv_2311_01883.exists_multiOptPessExtremeRun_of_isBRO_polytope`.
- **Concrete witness**: `Papers.arxiv_2311_01883.exists_nontrivial_multiObjOptPessAlgo_witness`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section
`\label{sec:OptPess-multiobjective}`, Lemma `\label{lem:OptPess-multiobjective}`.

## Formalization Notes

None (see `Papers/arxiv_2311_01883/MultiObjOptPessAlgo.lean` for the sharp iteration-bound and
compactness-hypotheses notes on Lemma `\label{lem:OptPess-multiobjective}`).
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set

/-! ### Existence of terminating runs and finite `(BRO)` nondominated sets -/

section Existence

/-- Whenever `extremeSupportedNondominatedSet (J '' S)` is finite, there exists a finite extreme
supported representative set `R ⊆ S`. -/
theorem exists_finite_isExtremeSupportedRepresentativeSet_of_finite {U_dec ι : Type*}
    {S : Set U_dec} {J : U_dec → ι → ℝ}
    (hESN_fin : (extremeSupportedNondominatedSet (J '' S)).Finite) :
    ∃ R : Set U_dec, R.Finite ∧ IsExtremeSupportedRepresentativeSet S J R := by
  classical
  let E : Set (ι → ℝ) := extremeSupportedNondominatedSet (J '' S)
  let _ : Finite E := hESN_fin.to_subtype
  let φ : E → U_dec := fun y ↦ (extremeSupportedNondominatedSet_subset _ y.2).choose
  refine ⟨Set.range φ, Set.finite_range φ, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact (extremeSupportedNondominatedSet_subset _ y.2).choose_spec.1
  · ext z
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      rw [(extremeSupportedNondominatedSet_subset _ y.2).choose_spec.2]
      exact y.2
    · intro hz
      exact ⟨φ ⟨z, hz⟩, ⟨⟨z, hz⟩, rfl⟩,
        (extremeSupportedNondominatedSet_subset _ hz).choose_spec.2⟩

private lemma exists_multiOptPessRun_in_finite_pessSet {U_dec Ξ ι : Type*} [Finite ι]
    {X : Set U_dec} {U S : Set Ξ} {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ}
    (hS_sub : S ⊆ U) (hS_fin : S.Finite)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ R : Set U_dec, R.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U') R)
    (hpess : ∀ x ∈ X, ∀ i, ∃ ξ ∈ S, IsMaxOn (fun η ↦ f x η i) U ξ) :
    ∃ (U_seq : ℕ → Set Ξ) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
      (ξ_seq : ℕ → U_dec → ι → Ξ) (K : ℕ),
      IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S := by
  classical
  let Sub := {W : Set Ξ // W ⊆ U ∧ W.Finite ∧ W.Nonempty}
  let ξ₀ : Ξ := hU₀_ne.some
  let nextTuple : Sub → Sub × Set U_dec × Set (ι → ℝ) × (U_dec → ι → Ξ) := fun W ↦
    let hR := hopt_sub W.1 W.2.1 W.2.2.1 W.2.2.2
    let R := hR.choose
    let hR_spec := hR.choose_spec
    let ξ : U_dec → ι → Ξ := fun x i ↦
      if hx : x ∈ X then (hpess x hx i).choose else ξ₀
    have hadd_eq :
        {η | ∃ x ∈ R, ∃ i, η = ξ x i} =
          (fun p : U_dec × ι ↦ ξ p.1 p.2) '' (R ×ˢ (Set.univ : Set ι)) := by
      ext η
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        Prod.exists]
      exact ⟨fun ⟨x, hx, i, h⟩ ↦ ⟨x, i, hx, h.symm⟩, fun ⟨x, i, hx, h⟩ ↦ ⟨x, hx, i, h.symm⟩⟩
    have hadd_sub : {η | ∃ x ∈ R, ∃ i, η = ξ x i} ⊆ U := by
      rintro _ ⟨x, hxR, i, rfl⟩
      have hxX : x ∈ X := hR_spec.2.subset hxR
      simpa only [ξ, hxX, ↓reduceDIte] using hS_sub (hpess x hxX i).choose_spec.1
    have hadd_fin : {η | ∃ x ∈ R, ∃ i, η = ξ x i}.Finite := by
      rw [hadd_eq]
      exact (hR_spec.1.prod Set.finite_univ).image _
    (⟨W.1 ∪ {η | ∃ x ∈ R, ∃ i, η = ξ x i},
      Set.union_subset W.2.1 hadd_sub, W.2.2.1.union hadd_fin,
      W.2.2.2.mono Set.subset_union_left⟩,
      R, robustObj f W.1 '' R, ξ)
  let W_seq : ℕ → Sub := Nat.rec ⟨U₀, hU₀_sub, hU₀_fin, hU₀_ne⟩ fun _ W ↦ (nextTuple W).1
  let U_seq : ℕ → Set Ξ := fun k ↦ (W_seq k).1
  let R_seq : ℕ → Set U_dec := fun k ↦ (nextTuple (W_seq k)).2.1
  let Y_seq : ℕ → Set (ι → ℝ) := fun k ↦ (nextTuple (W_seq k)).2.2.1
  let ξ_seq : ℕ → U_dec → ι → Ξ := fun k ↦ (nextTuple (W_seq k)).2.2.2
  have hstep_all : ∀ k : ℕ,
      IsMultiOptPessStep X U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k) ∧
      ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S := fun k ↦ by
    have hR := (hopt_sub (W_seq k).1 (W_seq k).2.1 (W_seq k).2.2.1 (W_seq k).2.2.2).choose_spec
    refine ⟨?_, ?_⟩
    · rw [isMultiOptPessStep_iff]
      refine ⟨hR.1, hR.2, rfl, fun x hxR i ↦ ?_, rfl⟩
      have hxX : x ∈ X := hR.2.subset hxR
      have hξ := (hpess x hxX i).choose_spec
      simpa only [ξ_seq, nextTuple, hxX, ↓reduceDIte] using And.intro (hS_sub hξ.1) hξ.2
    · intro x hxR i
      have hxX : x ∈ X := hR.2.subset hxR
      simpa only [ξ_seq, nextTuple, hxX, ↓reduceDIte] using (hpess x hxX i).choose_spec.1
  have hex_term : ∃ k : ℕ, ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x := by
    by_contra hno
    have hnot : ∀ k : ℕ, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x :=
      not_exists.mp hno
    have hcard : ∀ k : ℕ, (U₀ ∩ S).ncard + k ≤ (U_seq k ∩ S).ncard := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hex_diff : ∃ x ∈ R_seq k, ∃ i, ξ_seq k x i ∈ U_seq (k + 1) \ U_seq k := by
          have hnk := hnot k
          push Not at hnk
          obtain ⟨x, hxR, hnw⟩ := hnk
          rw [hasWorstCaseIncluded_iff_forall_robustObj] at hnw
          push Not at hnw
          obtain ⟨i, hne⟩ := hnw
          have hstep_k := isMultiOptPessStep_iff.mp (hstep_all k).1
          obtain ⟨hξ_U, hmax⟩ := hstep_k.2.2.2.1 x hxR i
          have hbddU : BddAbove ((fun ξ ↦ f x ξ i) '' U) :=
            ⟨f x (ξ_seq k x i) i, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
          have hU_eq : robustObj f U x i = f x (ξ_seq k x i) i := by
            have hgreat : IsGreatest ((fun ξ ↦ f x ξ i) '' U) (f x (ξ_seq k x i) i) :=
              ⟨⟨ξ_seq k x i, hξ_U, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
            rw [robustObj_apply]; exact hgreat.csSup_eq
          have hle : robustObj f (U_seq k) x i ≤ robustObj f U x i :=
            robustObj_le_of_subset (W_seq k).2.1 (W_seq k).2.2.2 hbddU
          have hlt : robustObj f (U_seq k) x i < f x (ξ_seq k x i) i :=
            lt_of_le_of_ne (hle.trans_eq hU_eq) (hne.trans_eq hU_eq)
          have hnotMem : ξ_seq k x i ∉ U_seq k := by
            intro hmem
            have hle' : f x (ξ_seq k x i) i ≤ robustObj f (U_seq k) x i :=
              le_robustObj_of_mem (hbddU.mono (Set.image_mono (W_seq k).2.1)) hmem
            linarith
          have hmem_next : ξ_seq k x i ∈ U_seq (k + 1) := by
            rw [hstep_k.2.2.2.2]
            exact Or.inr ⟨x, hxR, i, rfl⟩
          exact ⟨x, hxR, i, hmem_next, hnotMem⟩
        obtain ⟨x, hxR, i, hmem_next, hnotMem⟩ := hex_diff
        have hsub_inter : U_seq k ∩ S ⊆ U_seq (k + 1) ∩ S := by
          refine Set.inter_subset_inter_left S ?_
          rw [(isMultiOptPessStep_iff.mp (hstep_all k).1).2.2.2.2]
          exact Set.subset_union_left
        have hmem_S : ξ_seq k x i ∈ U_seq (k + 1) ∩ S := ⟨hmem_next, (hstep_all k).2 x hxR i⟩
        have hnot_S : ξ_seq k x i ∉ U_seq k ∩ S := fun h ↦ hnotMem h.1
        have hne : U_seq k ∩ S ≠ U_seq (k + 1) ∩ S := fun heq ↦ hnot_S (heq ▸ hmem_S)
        have hlt := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub_inter, hne⟩)
          (hS_fin.subset Set.inter_subset_right)
        omega
    have hle_S : (U_seq (S.ncard + 1) ∩ S).ncard ≤ S.ncard :=
      Set.ncard_le_ncard Set.inter_subset_right hS_fin
    have heq_S := hcard (S.ncard + 1)
    omega
  let K : ℕ := Nat.find hex_term
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K,
    isMultiOptPessRun_iff.mpr ⟨rfl, hU₀_fin, hU₀_ne, hU₀_sub, fun k _ ↦ (hstep_all k).1,
      fun k hk ↦ Nat.find_min hex_term hk, Nat.find_spec hex_term⟩,
    fun k _ ↦ (hstep_all k).2⟩

/-- Existence of a terminating run of `algo:OptPess-multiobjective` for any finite `U` when
every finite nonempty subproblem `P(U')` admits a finite extreme supported representative set. -/
theorem exists_multiOptPessRun_of_finite {U_dec Ξ ι : Type*} [Finite ι]
    {X : Set U_dec} {U : Set Ξ} {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ}
    (hU_fin : U.Finite) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ R : Set U_dec, R.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U') R) :
    ∃ (U_seq : ℕ → Set Ξ) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
      (ξ_seq : ℕ → U_dec → ι → Ξ) (K : ℕ),
      IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧ K + 1 ≤ U.ncard := by
  have hU_ne : U.Nonempty := hU₀_ne.mono hU₀_sub
  have hpess : ∀ x ∈ X, ∀ i, ∃ ξ ∈ U, IsMaxOn (fun η ↦ f x η i) U ξ := fun x _ i ↦ by
    obtain ⟨ξ, hξ, heq⟩ := exists_eq_robustObj_of_finite (f := f) hU_fin hU_ne x i
    refine ⟨ξ, hξ, fun η hη ↦ ?_⟩
    change f x η i ≤ f x ξ i
    rw [heq]
    exact le_robustObj_of_mem (hU_fin.image _).bddAbove hη
  obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, -⟩ :=
    exists_multiOptPessRun_in_finite_pessSet Subset.rfl hU_fin hU₀_fin hU₀_ne hU₀_sub hopt_sub
      hpess
  have hrun' := isMultiOptPessRun_iff.mp hrun
  have hpos : 1 ≤ U₀.ncard := (Set.ncard_pos hrun'.2.1).mpr hrun'.2.2.1
  have hcardK := hrun.add_le_ncard K le_rfl
  have hle_U : (U_seq K).ncard ≤ U.ncard :=
    Set.ncard_le_ncard (hrun.subset_U K (Nat.le_succ K)) hU_fin
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, by omega⟩

/-- Existence of a terminating extreme-point run of `algo:OptPess-multiobjective` when `U` is
finite nonempty or a compact convex polyhedron, `f x · i` is quasiconvex on `convexHull ℝ U` for
all `x ∈ X` and `i`, and every finite nonempty subproblem `P(U')` admits a finite extreme supported
representative set. -/
theorem exists_multiOptPessExtremeRun_of_quasiconvexOn {U_dec E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    (hU : (U.Finite ∧ U.Nonempty) ∨ Convex.IsCompactPolyhedron U)
    (hqc : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i))
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U)
    (hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ R : Set U_dec, R.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U') R) :
    ∃ (U_seq : ℕ → Set E) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
      (ξ_seq : ℕ → U_dec → ι → E) (K : ℕ),
      IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
        ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite := by
    rcases hU with ⟨hU_fin, -⟩ | hU_poly
    · exact hU_fin.subset extremePoints_subset
    · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        hU_poly).2.extremePoints_finite
  obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hξ_ext⟩ :=
    exists_multiOptPessRun_in_finite_pessSet extremePoints_subset hExt_fin
      hU₀_fin hU₀_ne hU₀_sub hopt_sub fun x hx i ↦
        exists_mem_extremePoints_isMaxOn_single_of_quasiconvexOn hU (hqc x hx i)
  have hextrun : IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K :=
    isMultiOptPessExtremeRun_iff.mpr ⟨hrun, hξ_ext⟩
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hextrun,
    lem_optPessMultiobjective_extreme_bound hExt_fin hextrun,
    fun hne ↦ lem_optPessMultiobjective_extreme_bound_of_inter_nonempty hExt_fin hne hextrun⟩

/-- Compact-feasible-set existence and correctness theorem for `algo:OptPess-multiobjective`: when
`X` is compact, `f` is jointly continuous on `X ×ˢ U`, `U` is finite nonempty or a compact convex
polyhedron with `f x · i` quasiconvex on `U`, and every finite nonempty subproblem `P(U')` has
finitely many extreme supported nondominated points, a terminating run exists and outputs an extreme
supported representative set and image for `P(U)`. -/
theorem exists_multiOptPessRun_of_isCompact {U_dec E ι : Type*}
    [TopologicalSpace U_dec] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite ι]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    (hX_comp : IsCompact X)
    (hcont : ContinuousOn (fun p : U_dec × E ↦ f p.1 p.2) (X ×ˢ U))
    (hU : (U.Finite ∧ U.Nonempty) ∨
      (Convex.IsCompactPolyhedron U ∧ ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)))
    (hESN_fin : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      (extremeSupportedNondominatedSet (robustObj f U' '' X)).Finite)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set E) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
      (ξ_seq : ℕ → U_dec → ι → E) (K : ℕ),
      IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
        (∀ x ∈ X,
          IsExtremeSupportedEfficient X (robustObj f U) x →
            IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
        IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
        Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) := by
  have hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ R : Set U_dec, R.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U') R :=
    fun U' hsub hfin hne ↦
      exists_finite_isExtremeSupportedRepresentativeSet_of_finite (hESN_fin U' hsub hfin hne)
  rcases hU with ⟨hU_fin, -⟩ | ⟨hU_poly, hqc⟩
  · obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, -⟩ :=
      exists_multiOptPessRun_of_finite hU_fin hU₀_fin hU₀_ne hU₀_sub hopt_sub
    have hcorr := lem_optPessMultiobjective_of_isCompact hX_comp hU_fin.isCompact hcont hrun
    exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2⟩
  · have hqc' : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
      simpa only [hU_poly.convex.convexHull_eq] using hqc
    obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hextrun, -, -⟩ :=
      exists_multiOptPessExtremeRun_of_quasiconvexOn (Or.inr hU_poly) hqc'
        hU₀_fin hU₀_ne hU₀_sub hopt_sub
    have hrun := (isMultiOptPessExtremeRun_iff.mp hextrun).1
    have hcorr := lem_optPessMultiobjective_of_isCompact hX_comp hU_poly.isCompact hcont hrun
    exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hrun, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2⟩

private lemma isCompactPolyhedron_bro_slice {n m : ℕ} {Q : Set (Fin n → ℝ)}
    {U' : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hQ : Convex.IsCompactPolyhedron Q) (hU'_fin : U'.Finite)
    (hlin : ∀ ξ ∈ U', ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i))
    (σ : Fin 2 → U')
    (hne : (Q ∩ {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}).Nonempty) :
    Convex.IsCompactPolyhedron
      (Q ∩ {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}) := by
  let S : Set (Fin n → ℝ) :=
    {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}
  let g : Fin 2 × U' → ((Fin n → ℝ) →ᴬ[ℝ] ℝ) := fun p ↦
    ((hlin p.2.1 p.2.2 p.1).mk' -
      (hlin (σ p.1).1 (σ p.1).2 p.1).mk').toContinuousLinearMap.toContinuousAffineMap
  have hSeq : S = {x : Fin n → ℝ | ∀ p : Fin 2 × U', g p x ≤ 0} := by
    ext x
    simp only [S, g, Set.mem_ofPred_eq, Prod.forall, ContinuousLinearMap.coe_toContinuousAffineMap,
      LinearMap.coe_toContinuousLinearMap', LinearMap.sub_apply, IsLinearMap.mk'_apply]
  have hS_poly : TauCeti.IsConvexPolyhedron S := by
    let _ : Finite U' := hU'_fin.to_subtype
    rw [hSeq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  exact ⟨hne, hQ.isCompact.inter_right hS_poly.isClosed, hQ.isConvexPolyhedron.inter hS_poly⟩

private lemma finite_extremePoints_bro_slice {n m : ℕ} {Q : Set (Fin n → ℝ)}
    {U' : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hQ : Convex.IsCompactPolyhedron Q) (hU'_fin : U'.Finite)
    (hlin : ∀ ξ ∈ U', ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i))
    (σ : Fin 2 → U') :
    ((Q ∩ {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}).extremePoints
      ℝ).Finite := by
  classical
  let slice := Q ∩ {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}
  by_cases hne : slice.Nonempty
  · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_bro_slice hQ hU'_fin hlin σ hne)).2.extremePoints_finite
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact Set.finite_empty.subset (hne ▸ extremePoints_subset)

/-- For any `(BRO)` instance `IsBRO P k U f` and any finite nonempty subset `U' ⊆ U`, the extreme
supported nondominated set of `BRO(U')` is finite. -/
theorem finite_extremeSupportedNondominatedSet_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)}
    {k : ℕ} {U U' : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    (hbro : IsBRO P k U f) (hsub : U' ⊆ U) (hU'_fin : U'.Finite) (hU'_ne : U'.Nonempty) :
    (extremeSupportedNondominatedSet (robustObj f U' '' broFeasibleSet P k)).Finite := by
  classical
  let X := broFeasibleSet P k
  obtain ⟨Ps, _, hPs, hX_eq⟩ :=
    broFeasibleSet_eq_iUnion_isPolytope hbro.1 hbro.2.1 hbro.feasible_nonempty
  have hlin : ∀ ξ ∈ U', ∀ i, IsLinearMap ℝ (fun x ↦ f x ξ i) := fun ξ hξ i ↦
    hbro.isBROFiniteObj.1 ξ (hsub hξ) i
  let slice (Q : Set (Fin n → ℝ)) (σ : Fin 2 → U') : Set (Fin n → ℝ) :=
    Q ∩ {x : Fin n → ℝ | ∀ (i : Fin 2) (ξ : U'), f x ξ.1 i - f x (σ i).1 i ≤ 0}
  let F : Set (Fin 2 → ℝ) :=
    ⋃ Q ∈ Ps, ⋃ σ : Fin 2 → U', robustObj f U' '' (slice Q σ).extremePoints ℝ
  have hF_fin : F.Finite := by
    let _ : Finite U' := hU'_fin.to_subtype
    refine Ps.finite_toSet.biUnion fun Q hQ ↦ Set.finite_iUnion fun σ ↦ ?_
    exact (finite_extremePoints_bro_slice
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr (hPs Q hQ))
      hU'_fin hlin σ).image _
  have hF_sub : F ⊆ robustObj f U' '' X := by
    intro y hy
    obtain ⟨Q, hQ, hyQ⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨σ, x, hx_ext, rfl⟩ := Set.mem_iUnion.mp hyQ
    refine ⟨x, ?_, rfl⟩
    have hxQ : x ∈ Q := (extremePoints_subset hx_ext).1
    dsimp only [X]
    rw [hX_eq]
    exact Set.mem_biUnion hQ hxQ
  have hImg_sub : robustObj f U' '' X ⊆ convexHull ℝ F := by
    rintro _ ⟨x, hxX, rfl⟩
    have hxU : x ∈ ⋃ Q ∈ Ps, Q := hX_eq ▸ hxX
    obtain ⟨Q, hQ, hxQ⟩ := Set.mem_iUnion₂.mp hxU
    have hQ_cp : Convex.IsCompactPolyhedron Q :=
      Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr (hPs Q hQ)
    have hex_att : ∀ i : Fin 2, ∃ ξ : U', f x ξ.1 i = robustObj f U' x i := fun i ↦ by
      obtain ⟨ξ, hξ, heq⟩ := exists_eq_robustObj_of_finite (f := f) hU'_fin hU'_ne x i
      exact ⟨⟨ξ, hξ⟩, heq⟩
    choose σ hσ using hex_att
    have hx_slice : x ∈ slice Q σ := by
      refine ⟨hxQ, fun i ξ ↦ ?_⟩
      rw [sub_nonpos, hσ i]
      exact le_robustObj_of_mem (hU'_fin.image _).bddAbove ξ.2
    have hsl_poly : Convex.IsPolytope (slice Q σ) :=
      (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        (isCompactPolyhedron_bro_slice hQ_cp hU'_fin hlin σ ⟨x, hx_slice⟩)).2
    let L : (Fin n → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun z i ↦ f z (σ i).1 i
        map_add' := fun z w ↦ funext fun i ↦ (hlin (σ i).1 (σ i).2 i).map_add z w
        map_smul' := fun c z ↦ funext fun i ↦ (hlin (σ i).1 (σ i).2 i).map_smul c z }
    have hL_eq : ∀ z ∈ slice Q σ, robustObj f U' z = L z := fun z hz ↦ by
      ext i
      have hgreat : IsGreatest ((fun η ↦ f z η i) '' U') (L z i) :=
        ⟨⟨(σ i).1, (σ i).2, rfl⟩, by
          rintro _ ⟨η, hη, rfl⟩
          exact sub_nonpos.mp (hz.2 i ⟨η, hη⟩)⟩
      rw [robustObj_apply]
      exact hgreat.csSup_eq
    have hx_ch : x ∈ convexHull ℝ ((slice Q σ).extremePoints ℝ) := by
      rwa [← hsl_poly.convexHull_extremePoints]
    have hsub_ch : convexHull ℝ ((slice Q σ).extremePoints ℝ) ⊆ L ⁻¹' convexHull ℝ F := by
      refine convexHull_min (fun v hv_ext ↦ ?_) ((convex_convexHull ℝ F).linear_preimage L)
      refine subset_convexHull ℝ F ?_
      rw [← hL_eq v (extremePoints_subset hv_ext)]
      exact Set.mem_biUnion hQ (Set.mem_iUnion.mpr ⟨σ, v, hv_ext, rfl⟩)
    rw [hL_eq x hx_slice]
    exact hsub_ch hx_ch
  have hfinObj' : IsBROFiniteObj X U' f :=
    ⟨hlin, fun x hx i ↦ hbro.isBROFiniteObj.2 x hx i |>.mono hsub⟩
  have hdom' := (cor_propertiesForBRO_finite hbro.1 hbro.feasible_nonempty hU'_fin hU'_ne
    hfinObj').1
  have hESN_sub : extremeSupportedNondominatedSet (robustObj f U' '' X) ⊆ F := by
    intro y hy
    by_contra hyF
    have hF_sub' : F ⊆ robustObj f U' '' X \ {y} := fun z hz ↦
      ⟨hF_sub hz, fun heq ↦ hyF (heq ▸ hz)⟩
    have hy_ch : y ∈ convexHull ℝ (robustObj f U' '' X \ {y}) :=
      convexHull_mono hF_sub' (hImg_sub (extremeSupportedNondominatedSet_subset _ hy))
    have hdom_u := hasDominationProperty_iff_upperSetlessLe_paretoFrontSet.mp hdom'
    exact ((isExtremeSupportedNondominated_iff_not_exists_le_convexHull hdom_u).mp hy).2
      ⟨y, hy_ch, le_rfl⟩
  exact hF_fin.subset hESN_sub

/-- Existence and correctness of a terminating run of `algo:OptPess-multiobjective` for any
`(BRO)` problem `IsBRO P k U f`. -/
theorem exists_multiOptPessRun_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)}
    (hbro : IsBRO P k U f) (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsMultiOptPessRun (broFeasibleSet P k) U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        (∀ x ∈ R_seq K, IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x) ∧
        (∀ x ∈ broFeasibleSet P k,
          IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x →
            IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f (U_seq K)) x) ∧
        IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U) (R_seq K) ∧
        Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k) := by
  have hjoint :
      ContinuousOn (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ f p.1 p.2)
        (broFeasibleSet P k ×ˢ U) :=
    continuousOn_prod_of_isLinearMap_continuousOn hbro.isBROFiniteObj.1 hbro.isBROFiniteObj.2
  have hU_case : (U.Finite ∧ U.Nonempty) ∨
      (Convex.IsCompactPolyhedron U ∧
        ∀ x ∈ broFeasibleSet P k, ∀ i, QuasiconvexOn ℝ U (fun ξ ↦ f x ξ i)) := by
    rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, hU_ne, -⟩ | ⟨hU_poly, hf_poly⟩
    · exact Or.inl ⟨hU_fin, hU_ne⟩
    · exact Or.inr ⟨hU_poly, fun x hx i ↦ hf_poly.quasiconvexOn_of_convex hU_poly.convex hx i⟩
  exact exists_multiOptPessRun_of_isCompact hbro.isCompact_feasible hjoint hU_case
    (fun U' hsub hfin hne ↦ finite_extremeSupportedNondominatedSet_of_isBRO hbro hsub hfin hne)
    hU₀_fin hU₀_ne hU₀_sub

/-- Existence, correctness, and extreme-point iteration bounds for `algo:OptPess-multiobjective` on
a polytopal `(BRO)` problem. -/
theorem exists_multiOptPessExtremeRun_of_isBRO_polytope {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)}
    (hP : Convex.IsCompactPolyhedron P) (hk : k ≤ n) (hX_ne : (broFeasibleSet P k).Nonempty)
    (hU : Convex.IsCompactPolyhedron U) (hf : IsBROPolytopeObj (broFeasibleSet P k) U f)
    (hU₀_fin : U₀.Finite) (hU₀_ne : U₀.Nonempty) (hU₀_sub : U₀ ⊆ U) :
    ∃ (U_seq : ℕ → Set (Fin m → ℝ)) (R_seq : ℕ → Set (Fin n → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ) (K : ℕ),
      IsMultiOptPessExtremeRun (broFeasibleSet P k) U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        (∀ x ∈ R_seq K, IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x) ∧
        (∀ x ∈ broFeasibleSet P k,
          IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x →
            IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f (U_seq K)) x) ∧
        IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U) (R_seq K) ∧
        Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k) ∧
        K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
        ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hbro : IsBRO P k U f := isBRO_iff.mpr ⟨hP, hk, hX_ne, Or.inr ⟨hU, hf⟩⟩
  have hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ R : Set (Fin n → ℝ), R.Finite ∧
        IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U') R :=
    fun U' hsub hfin hne ↦ exists_finite_isExtremeSupportedRepresentativeSet_of_finite
      (finite_extremeSupportedNondominatedSet_of_isBRO hbro hsub hfin hne)
  obtain ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hextrun, hbd1, hbd2⟩ :=
    exists_multiOptPessExtremeRun_of_quasiconvexOn (Or.inr hU)
      (fun x hx i ↦ (hf.2 x hx i).1) hU₀_fin hU₀_ne hU₀_sub hopt_sub
  have hrun := (isMultiOptPessExtremeRun_iff.mp hextrun).1
  have hcorr := lem_optPessMultiobjective_of_isBRO hbro hrun
  exact ⟨U_seq, R_seq, Y_seq, ξ_seq, K, hextrun, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2,
    hbd1, hbd2⟩

end Existence

/-! ### Non-degenerate multi-step mixed-integer bilinear `(BRO)` witness -/

section Witness

private lemma isCompactPolyhedron_Icc_witness {n : ℕ} {a b : Fin n → ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc a b) := by
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hcomp : IsCompact (Set.Icc a b) := by
    rw [← Set.pi_univ_Icc]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  let l : Fin (n + n) → StrongDual ℝ (Fin n → ℝ) := fun r ↦
    Sum.elim (fun i ↦ ContinuousLinearMap.proj i) (fun i ↦ -ContinuousLinearMap.proj i)
      (finSumFinEquiv.symm r)
  let c : Fin (n + n) → ℝ := fun r ↦ Sum.elim b (-a) (finSumFinEquiv.symm r)
  have heq : Set.Icc a b = ⋂ r : Fin (n + n), (l r).supportingHalfspace (c r) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_iInter, ContinuousLinearMap.mem_supportingHalfspace_iff,
      Pi.le_def]
    constructor
    · intro ⟨ha, hb⟩ r
      cases hr : finSumFinEquiv.symm r with
      | inl i => simp [l, c, hr, hb i]
      | inr i => simp [l, c, hr, ha i]
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi := h (finSumFinEquiv (Sum.inr i))
        dsimp only [l, c] at hi
        rw [Equiv.symm_apply_apply] at hi
        simpa using hi
      · have hi := h (finSumFinEquiv (Sum.inl i))
        dsimp only [l, c] at hi
        rw [Equiv.symm_apply_apply] at hi
        simpa using hi
  exact Convex.isCompactPolyhedron_iff_exists_halfspace.mpr ⟨hne, hcomp, n + n, l, c, heq⟩

private noncomputable def witnessP : Set (Fin 2 → ℝ) := Set.Icc ![1, 0] ![2, 1]
private noncomputable def witnessU : Set (Fin 1 → ℝ) := Set.Icc ![-1] ![1]
private def witnessXiZero : Fin 1 → ℝ := ![0]
private def witnessXiNeg : Fin 1 → ℝ := ![-1]
private def witnessXiPos : Fin 1 → ℝ := ![1]
private noncomputable def witnessU₀ : Set (Fin 1 → ℝ) := {witnessXiZero}

private noncomputable def witnessF : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ξ ↦
  ![x 0 - ξ 0 * x 1, -x 0 - x 1 + ξ 0 * (x 0 - 2 * x 1)]

private noncomputable def witnessUSeq : ℕ → Set (Fin 1 → ℝ) := fun k ↦
  if k = 0 then {witnessXiZero}
  else if k = 1 then {witnessXiZero, witnessXiNeg}
  else {witnessXiZero, witnessXiNeg, witnessXiPos}

private noncomputable def witnessRSeq : ℕ → Set (Fin 2 → ℝ) := fun k ↦
  if k = 0 then {![1, 1], ![2, 1]}
  else if k = 1 then {![1, 0], ![2, 1]}
  else {![1, 0], ![1, 1 / 2], ![2, 1]}

private noncomputable def witnessYSeq : ℕ → Set (Fin 2 → ℝ) := fun k ↦
  if k = 0 then {![1, -2], ![2, -3]}
  else if k = 1 then {![1, -1], ![3, -3]}
  else {![1, 0], ![3 / 2, -3 / 2], ![3, -3]}

private noncomputable def witnessXiSeq : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ := fun k x i ↦
  if k = 0 then witnessXiNeg
  else if k = 1 then (if x = ![1, 0] ∧ i = 1 then witnessXiPos else witnessXiNeg)
  else (if i = 1 then witnessXiPos else witnessXiNeg)

private lemma witness_X_char (x : Fin 2 → ℝ) :
    x ∈ broFeasibleSet witnessP 1 ↔ (x 0 = 1 ∨ x 0 = 2) ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  simp only [witnessP, mem_broFeasibleSet_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · rintro ⟨⟨⟨hx0_l, hx1_l⟩, ⟨hx0_u, hx1_u⟩⟩, hint0, -⟩
    obtain ⟨z, hz⟩ := hint0 Nat.zero_lt_one
    rw [← hz] at hx0_l hx0_u
    norm_cast at hx0_l hx0_u
    have hz_cases : z = 1 ∨ z = 2 := by omega
    exact ⟨hz_cases.imp (fun h ↦ by rw [← hz, h]; norm_num)
      (fun h ↦ by rw [← hz, h]; norm_num), hx1_l, hx1_u⟩
  · rintro ⟨h0, hx1_l, hx1_u⟩
    refine ⟨⟨⟨by rcases h0 with h | h <;> linarith, hx1_l⟩,
      ⟨by rcases h0 with h | h <;> linarith, hx1_u⟩⟩, fun _ ↦ ?_, fun h ↦ absurd h (by omega)⟩
    rcases h0 with h | h
    · exact ⟨1, by norm_num [h]⟩
    · exact ⟨2, by norm_num [h]⟩

private lemma witness_mem_U {r : ℝ} (hr1 : -1 ≤ r) (hr2 : r ≤ 1) :
    (![r] : Fin 1 → ℝ) ∈ witnessU := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> (fin_cases i; assumption)

private lemma witness_extremePoints_U :
    witnessU.extremePoints ℝ = {witnessXiNeg, witnessXiPos} := by
  have hneg : witnessXiNeg ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hpos : witnessXiPos ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  ext ξ
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hξ
    have hξ0 : -1 ≤ ξ 0 ∧ ξ 0 ≤ 1 := ⟨hξ.1.1 0, hξ.1.2 0⟩
    by_cases h1 : ξ 0 = -1
    · left; ext i; fin_cases i; exact h1
    · by_cases h2 : ξ 0 = 1
      · right; ext i; fin_cases i; exact h2
      · exfalso
        let t : ℝ := (ξ 0 + 1) / 2
        have hlt1 : ξ 0 < 1 := lt_of_le_of_ne hξ0.2 h2
        have hgt1 : -1 < ξ 0 := lt_of_le_of_ne hξ0.1 (Ne.symm h1)
        have ht0 : 0 < 1 - t := by change 0 < 1 - (ξ 0 + 1) / 2; linarith
        have ht1 : 0 < t := by change 0 < (ξ 0 + 1) / 2; linarith
        have hcomb : (1 - t) • witnessXiNeg + t • witnessXiPos = ξ := by
          ext i; fin_cases i; dsimp [t, witnessXiNeg, witnessXiPos]; simp; ring
        have heq := hξ.2 hneg hpos ⟨1 - t, t, ht0, ht1, sub_add_cancel _ _, hcomb⟩
        exact h1 (congrFun heq 0).symm
  · rintro (rfl | rfl)
    · refine ⟨hneg, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
      have h0 := congrFun hxy 0
      have hx0 := hx.1 0; have hy0 := hy.1 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessXiNeg,
        Matrix.cons_val_zero] at h0 hx0 hy0
      have hxa : x 0 = -1 := by nlinarith
      ext i; fin_cases i; exact hxa
    · refine ⟨hpos, fun x hx y hy ⟨a, b, ha, hb, hab, hxy⟩ ↦ ?_⟩
      have h0 := congrFun hxy 0
      have hx0 := hx.2 0; have hy0 := hy.2 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, witnessXiPos,
        Matrix.cons_val_zero] at h0 hx0 hy0
      have hxa : x 0 = 1 := by nlinarith
      ext i; fin_cases i; exact hxa

private lemma witness_isBRO : IsBRO witnessP 1 witnessU witnessF := by
  let X := broFeasibleSet witnessP 1
  have hP : Convex.IsCompactPolyhedron witnessP :=
    isCompactPolyhedron_Icc_witness (by intro i; fin_cases i <;> norm_num)
  have hU : Convex.IsCompactPolyhedron witnessU :=
    isCompactPolyhedron_Icc_witness (by intro i; fin_cases i; norm_num)
  have hlin_f : ∀ ξ ∈ witnessU, ∀ i, IsLinearMap ℝ (fun x ↦ witnessF x ξ i) := fun ξ _ i ↦ by
    fin_cases i <;> exact
      { map_add := fun x y ↦ by simp [witnessF]; ring
        map_smul := fun c x ↦ by simp [witnessF]; ring }
  have hqc_f : ∀ x ∈ X, ∀ i, QuasiconvexOn ℝ (convexHull ℝ witnessU) (fun ξ ↦ witnessF x ξ i) := by
    intro x _ i
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ witnessU, fun ξ₁ _ ξ₂ _ a b ha hb hab ↦ ?_⟩
    have haff : witnessF x (a • ξ₁ + b • ξ₂) i =
        a * witnessF x ξ₁ i + b * witnessF x ξ₂ i := by
      have hb' : b = 1 - a := by linarith
      subst hb'
      fin_cases i <;> (simp [witnessF]; ring)
    rw [haff]
    calc
      a * witnessF x ξ₁ i + b * witnessF x ξ₂ i
          ≤ a * max (witnessF x ξ₁ i) (witnessF x ξ₂ i) +
            b * max (witnessF x ξ₁ i) (witnessF x ξ₂ i) :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) hb)
      _ = (a + b) * max (witnessF x ξ₁ i) (witnessF x ξ₂ i) := (add_mul a b _).symm
      _ = max (witnessF x ξ₁ i) (witnessF x ξ₂ i) := by rw [hab, one_mul]
  have hcont_f : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ witnessF x ξ i) (convexHull ℝ witnessU) :=
    fun x _ i ↦ by
      have hcont : Continuous (fun ξ : Fin 1 → ℝ ↦ witnessF x ξ i) := by
        fin_cases i <;> (dsimp [witnessF]; fun_prop)
      exact hcont.continuousOn
  rw [isBRO_iff]
  exact ⟨hP, by omega, ⟨![1, 1], (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩⟩,
    Or.inr ⟨hU, isBROPolytopeObj_iff.mpr ⟨hlin_f, fun x hx i ↦ ⟨hqc_f x hx i, hcont_f x hx i⟩⟩⟩⟩

private lemma witness_rob0 :
    Set.EqOn (robustObj witnessF (witnessUSeq 0))
      (fun x ↦ ![x 0, -x 0 - x 1]) (broFeasibleSet witnessP 1) := fun x _ ↦ by
  ext i; fin_cases i <;> simp [witnessUSeq, robustObj_apply, witnessF, witnessXiZero]

private lemma witness_rob1 :
    Set.EqOn (robustObj witnessF (witnessUSeq 1))
      (fun x ↦ ![x 0 + x 1, max (-x 0 - x 1) (-2 * x 0 + x 1)])
      (broFeasibleSet witnessP 1) := fun x hx ↦ by
  have hx1 : 0 ≤ x 1 := ((witness_X_char x).mp hx).2.1
  ext i
  rw [robustObj_apply]
  have hIm : (fun ξ ↦ witnessF x ξ i) '' witnessUSeq 1 =
      {witnessF x witnessXiZero i, witnessF x witnessXiNeg i} := by
    ext r; simp [witnessUSeq]
  rw [hIm, csSup_pair]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : witnessF x witnessXiZero 0 = x 0 := by simp [witnessF, witnessXiZero]
    have h1 : witnessF x witnessXiNeg 0 = x 0 + x 1 := by simp [witnessF, witnessXiNeg]
    rw [h0, h1, max_eq_right (by linarith)]; rfl
  · have h0 : witnessF x witnessXiZero 1 = -x 0 - x 1 := by simp [witnessF, witnessXiZero]
    have h1 : witnessF x witnessXiNeg 1 = -2 * x 0 + x 1 := by simp [witnessF, witnessXiNeg]; ring
    rw [h0, h1]; rfl

private lemma witness_rob2 :
    Set.EqOn (robustObj witnessF (witnessUSeq 2))
      (fun x ↦ ![x 0 + x 1, max (-x 0 - x 1) (max (-2 * x 0 + x 1) (-3 * x 1))])
      (broFeasibleSet witnessP 1) := fun x hx ↦ by
  obtain ⟨_, hx1_0, _⟩ := (witness_X_char x).mp hx
  ext i
  rw [robustObj_apply]
  have hIm : (fun ξ ↦ witnessF x ξ i) '' witnessUSeq 2 =
      {witnessF x witnessXiZero i, witnessF x witnessXiNeg i, witnessF x witnessXiPos i} := by
    ext r; simp [witnessUSeq]
  have hbdd2 : BddAbove {witnessF x witnessXiNeg i, witnessF x witnessXiPos i} :=
    (Set.finite_singleton _ |>.insert _).bddAbove
  have hne2 : ({witnessF x witnessXiNeg i, witnessF x witnessXiPos i} : Set ℝ).Nonempty :=
    Set.insert_nonempty _ _
  rw [hIm, csSup_insert hbdd2 hne2, csSup_pair]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · have h0 : witnessF x witnessXiZero 0 = x 0 := by simp [witnessF, witnessXiZero]
    have h1 : witnessF x witnessXiNeg 0 = x 0 + x 1 := by simp [witnessF, witnessXiNeg]
    have h2 : witnessF x witnessXiPos 0 = x 0 - x 1 := by simp [witnessF, witnessXiPos]
    rw [h0, h1, h2, max_eq_left (by linarith : x 0 - x 1 ≤ x 0 + x 1),
      max_eq_right (by linarith : x 0 ≤ x 0 + x 1)]; rfl
  · have h0 : witnessF x witnessXiZero 1 = -x 0 - x 1 := by simp [witnessF, witnessXiZero]
    have h1 : witnessF x witnessXiNeg 1 = -2 * x 0 + x 1 := by simp [witnessF, witnessXiNeg]; ring
    have h2 : witnessF x witnessXiPos 1 = -3 * x 1 := by simp [witnessF, witnessXiPos]; ring
    rw [h0, h1, h2]; rfl

private lemma witness_two_rep (k : ℕ) (xL xR yL yR w : Fin 2 → ℝ)
    (hxL : xL ∈ broFeasibleSet witnessP 1) (hxR : xR ∈ broFeasibleSet witnessP 1)
    (hyL : robustObj witnessF (witnessUSeq k) xL = yL)
    (hyR : robustObj witnessF (witnessUSeq k) xR = yR)
    (hlt0 : yL 0 < yR 0) (_hlt1 : yR 1 < yL 1)
    (hmin0 : ∀ x ∈ broFeasibleSet witnessP 1, yL 0 ≤ robustObj witnessF (witnessUSeq k) x 0)
    (hmin1 : ∀ x ∈ broFeasibleSet witnessP 1, yR 1 ≤ robustObj witnessF (witnessUSeq k) x 1)
    (hminL : ∀ x ∈ broFeasibleSet witnessP 1,
      robustObj witnessF (witnessUSeq k) x ≤ yL → robustObj witnessF (witnessUSeq k) x = yL)
    (hminR : ∀ x ∈ broFeasibleSet witnessP 1,
      robustObj witnessF (witnessUSeq k) x ≤ yR → robustObj witnessF (witnessUSeq k) x = yR)
    (hw_pos : ∀ i : Fin 2, 0 < w i)
    (hmin_w : ∀ x ∈ broFeasibleSet witnessP 1,
      ∑ i, w i * yL i ≤ ∑ i, w i * robustObj witnessF (witnessUSeq k) x i)
    (hw_eq : ∑ i, w i * yL i = ∑ i, w i * yR i) :
    IsExtremeSupportedRepresentativeSet (broFeasibleSet witnessP 1)
      (robustObj witnessF (witnessUSeq k)) {xL, xR} := by
  let X := broFeasibleSet witnessP 1
  have hyL_pf : yL ∈ paretoFrontSet (robustObj witnessF (witnessUSeq k) '' X) := by
    refine ⟨⟨xL, hxL, hyL⟩, fun z ⟨x, hx, hzx⟩ hlt ↦ hlt.not_ge fun i ↦ ?_⟩
    subst hzx; by_contra hgt; push Not at hgt
    linarith [congrFun (hminL x hx hlt.le) i]
  have hyR_pf : yR ∈ paretoFrontSet (robustObj witnessF (witnessUSeq k) '' X) := by
    refine ⟨⟨xR, hxR, hyR⟩, fun z ⟨x, hx, hzx⟩ hlt ↦ hlt.not_ge fun i ↦ ?_⟩
    subst hzx; by_contra hgt; push Not at hgt
    linarith [congrFun (hminR x hx hlt.le) i]
  have hyL_esn :
      yL ∈ extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq k) '' X) := by
    refine ⟨hyL_pf, fun u hu hle ↦ ?_⟩
    rw [mem_convexHull_iff_exists_fintype] at hu
    obtain ⟨κ, _, c, z, hc₀, hc₁, hz, rfl⟩ := hu
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ, 0 < c k₀ := by
      by_contra hnot; push Not at hnot
      have hcz : ∀ m : κ, c m = 0 := fun m ↦ le_antisymm (hnot m) (hc₀ m); simp [hcz] at hc₁
    have hz0_ge : ∀ m : κ, yL 0 ≤ z m 0 := fun m ↦ by
      obtain ⟨x, hx, hzx⟩ := (hz m).1.1; rw [← hzx]; exact hmin0 x hx
    have hsum0 : (∑ m : κ, c m • z m) 0 = ∑ m : κ, c m * z m 0 := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hle0 : ∑ m : κ, c m * z m 0 ≤ ∑ m : κ, c m * yL 0 := by
      rw [← Finset.sum_mul, hc₁, one_mul, ← hsum0]; exact hle 0
    have hdiff0 : ∑ m ∈ Finset.univ, c m * (z m 0 - yL 0) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hc₀ m) (sub_nonneg.mpr (hz0_ge m)))
      have hsub : ∑ m ∈ Finset.univ, c m * (z m 0 - yL 0) =
          (∑ m : κ, c m * z m 0) - ∑ m : κ, c m * yL 0 := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hterm0 : c k₀ * (z k₀ 0 - yL 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (hc₀ m) (sub_nonneg.mpr (hz0_ge m))).mp hdiff0 k₀ (Finset.mem_univ k₀)
    have hzk0 : z k₀ 0 = yL 0 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hterm0).resolve_left (ne_of_gt hk₀))
    have hzk1 : z k₀ 1 = yL 1 := by
      rcases lt_trichotomy (z k₀ 1) (yL 1) with hlt | heq | hgt
      · exact False.elim (hyL_pf.2 (z k₀) (hz k₀).1.1
          (lt_of_le_of_ne (fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
              · exact hzk0.le
              · exact hlt.le)
            fun h ↦ ne_of_lt hlt (congrFun h 1)))
      · exact heq
      · exact False.elim ((hz k₀).1.2 yL hyL_pf.1
          (lt_of_le_of_ne (fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
              · exact hzk0.ge
              · exact hgt.le)
            fun h ↦ ne_of_gt hgt (congrFun h 1).symm))
    exact (hz k₀).2 (by ext i; fin_cases i <;> assumption)
  have hyR_esn :
      yR ∈ extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq k) '' X) := by
    refine ⟨hyR_pf, fun u hu hle ↦ ?_⟩
    rw [mem_convexHull_iff_exists_fintype] at hu
    obtain ⟨κ, _, c, z, hc₀, hc₁, hz, rfl⟩ := hu
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : κ, 0 < c k₀ := by
      by_contra hnot; push Not at hnot
      have hcz : ∀ m : κ, c m = 0 := fun m ↦ le_antisymm (hnot m) (hc₀ m); simp [hcz] at hc₁
    have hz1_ge : ∀ m : κ, yR 1 ≤ z m 1 := fun m ↦ by
      obtain ⟨x, hx, hzx⟩ := (hz m).1.1; rw [← hzx]; exact hmin1 x hx
    have hsum1 : (∑ m : κ, c m • z m) 1 = ∑ m : κ, c m * z m 1 := by
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hle1 : ∑ m : κ, c m * z m 1 ≤ ∑ m : κ, c m * yR 1 := by
      rw [← Finset.sum_mul, hc₁, one_mul, ← hsum1]; exact hle 1
    have hdiff1 : ∑ m ∈ Finset.univ, c m * (z m 1 - yR 1) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun m _ ↦
        mul_nonneg (hc₀ m) (sub_nonneg.mpr (hz1_ge m)))
      have hsub : ∑ m ∈ Finset.univ, c m * (z m 1 - yR 1) =
          (∑ m : κ, c m * z m 1) - ∑ m : κ, c m * yR 1 := by
        simp [mul_sub, Finset.sum_sub_distrib]
      linarith
    have hterm1 : c k₀ * (z k₀ 1 - yR 1) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (hc₀ m) (sub_nonneg.mpr (hz1_ge m))).mp hdiff1 k₀ (Finset.mem_univ k₀)
    have hzk1 : z k₀ 1 = yR 1 :=
      sub_eq_zero.mp ((mul_eq_zero.mp hterm1).resolve_left (ne_of_gt hk₀))
    have hzk0 : z k₀ 0 = yR 0 := by
      rcases lt_trichotomy (z k₀ 0) (yR 0) with hlt | heq | hgt
      · exact False.elim (hyR_pf.2 (z k₀) (hz k₀).1.1
          (lt_of_le_of_ne (fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
              · exact hlt.le
              · exact hzk1.le)
            fun h ↦ ne_of_lt hlt (congrFun h 0)))
      · exact heq
      · exact False.elim ((hz k₀).1.2 yR hyR_pf.1
          (lt_of_le_of_ne (fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
              · exact hgt.le
              · exact hzk1.ge)
            fun h ↦ ne_of_gt hgt (congrFun h 0).symm))
    exact (hz k₀).2 (by ext i; fin_cases i <;> assumption)
  refine ⟨by rintro x (rfl | rfl) <;> assumption, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl | rfl, rfl⟩
    · rwa [hyL]
    · rwa [hyR]
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := extremeSupportedNondominatedSet_subset _ hy
    have hy_ch := hy.2
    let S : Set (Fin 2 → ℝ) :=
      paretoFrontSet (robustObj witnessF (witnessUSeq k) '' X) \
        {robustObj witnessF (witnessUSeq k) x}
    by_cases heqL : robustObj witnessF (witnessUSeq k) x = yL
    · exact ⟨xL, Or.inl rfl, hyL.trans heqL.symm⟩
    · by_cases heqR : robustObj witnessF (witnessUSeq k) x = yR
      · exact ⟨xR, Or.inr rfl, hyR.trans heqR.symm⟩
      · exfalso
        have h0_gt : yL 0 < robustObj witnessF (witnessUSeq k) x 0 :=
          lt_of_le_of_ne (hmin0 x hx) fun h ↦ by
            rcases lt_trichotomy (robustObj witnessF (witnessUSeq k) x 1) (yL 1) with h1 | h1 | h1
            · exact hyL_pf.2 _ ⟨x, hx, rfl⟩
                (lt_of_le_of_ne (fun i ↦ by
                  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                  · exact h.ge
                  · exact h1.le) heqL)
            · exact heqL (by
                ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                · exact h.symm
                · exact h1)
            · exact hy.1.2 yL hyL_pf.1
                (lt_of_le_of_ne (fun i ↦ by
                  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                  · exact h.le
                  · exact h1.le) (Ne.symm heqL))
        have h1_gt : yR 1 < robustObj witnessF (witnessUSeq k) x 1 :=
          lt_of_le_of_ne (hmin1 x hx) fun h ↦ by
            rcases lt_trichotomy (robustObj witnessF (witnessUSeq k) x 0) (yR 0) with h0 | h0 | h0
            · exact hyR_pf.2 _ ⟨x, hx, rfl⟩
                (lt_of_le_of_ne (fun i ↦ by
                  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                  · exact h0.le
                  · exact h.ge) heqR)
            · exact heqR (by
                ext i; fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                · exact h0
                · exact h.symm)
            · exact hy.1.2 yR hyR_pf.1
                (lt_of_le_of_ne (fun i ↦ by
                  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
                  · exact h0.le
                  · exact h.le) (Ne.symm heqR))
        by_cases h0_geR : yR 0 ≤ robustObj witnessF (witnessUSeq k) x 0
        · exact hy.1.2 yR hyR_pf.1
            (lt_of_le_of_ne (fun i ↦ by fin_cases i <;> [exact h0_geR; exact h1_gt.le])
              (Ne.symm heqR))
        · push Not at h0_geR
          let α : ℝ := (robustObj witnessF (witnessUSeq k) x 0 - yL 0) / (yR 0 - yL 0)
          have hα0 : 0 < α := div_pos (sub_pos.mpr h0_gt) (sub_pos.mpr hlt0)
          have hα1 : α < 1 := (div_lt_one (sub_pos.mpr hlt0)).mpr (by linarith)
          have hu_ch : (1 - α) • yL + α • yR ∈ convexHull ℝ S :=
            (convex_convexHull ℝ S) (subset_convexHull ℝ S ⟨hyL_pf, Ne.symm heqL⟩)
              (subset_convexHull ℝ S ⟨hyR_pf, Ne.symm heqR⟩) (by linarith) hα0.le
              (sub_add_cancel _ _)
          have hu0 : ((1 - α) • yL + α • yR) 0 = robustObj witnessF (witnessUSeq k) x 0 := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, α]
            field_simp [ne_of_gt (sub_pos.mpr hlt0)]; ring
          have hw_sum : ∑ i, w i * ((1 - α) • yL + α • yR) i ≤
              ∑ i, w i * robustObj witnessF (witnessUSeq k) x i := by
            have hlin_w : ∑ i, w i * ((1 - α) • yL + α • yR) i =
                (1 - α) * ∑ i, w i * yL i + α * ∑ i, w i * yR i := by
              simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [hlin_w, ← hw_eq]
            have h1 : (1 - α) * ∑ i, w i * yL i + α * ∑ i, w i * yL i =
                ∑ i, w i * yL i := by ring
            rw [h1]; exact hmin_w x hx
          have hu1 : ((1 - α) • yL + α • yR) 1 ≤ robustObj witnessF (witnessUSeq k) x 1 := by
            rw [Fin.sum_univ_two, Fin.sum_univ_two, hu0] at hw_sum
            nlinarith [hw_pos 1]
          exact hy_ch _ hu_ch fun i ↦ by fin_cases i <;> [exact hu0.le; exact hu1]

private lemma witness_step0 :
    IsMultiOptPessStep (broFeasibleSet witnessP 1) witnessU witnessF
      (witnessUSeq 0) (witnessUSeq 1) (witnessRSeq 0) (witnessYSeq 0) (witnessXiSeq 0) := by
  have hxL : (![1, 1] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hxR : (![2, 1] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inr rfl, by norm_num, by norm_num⟩
  have hrep0 := witness_two_rep 0 ![1, 1] ![2, 1] ![1, -2] ![2, -3] ![1, 1] hxL hxR
    (by rw [witness_rob0 hxL]; ext i; fin_cases i <;> norm_num)
    (by rw [witness_rob0 hxR]; ext i; fin_cases i <;> norm_num)
    (by norm_num) (by norm_num)
    (fun x hx ↦ by
      rw [witness_rob0 hx]; obtain ⟨hx0, _, _⟩ := (witness_X_char x).mp hx
      simp only [Matrix.cons_val_zero]; rcases hx0 with h0 | h0 <;> linarith)
    (fun x hx ↦ by
      rw [witness_rob0 hx]; obtain ⟨hx0, _, hx1_1⟩ := (witness_X_char x).mp hx
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hx0 with h0 | h0 <;> linarith)
    (fun x hx hle ↦ by
      rw [witness_rob0 hx] at hle ⊢
      obtain ⟨_, _, hx1_1⟩ := (witness_X_char x).mp hx
      have h0 := hle 0; have h1 := hle 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith)
    (fun x hx hle ↦ by
      rw [witness_rob0 hx] at hle ⊢
      obtain ⟨_, _, hx1_1⟩ := (witness_X_char x).mp hx
      have h0 := hle 0; have h1 := hle 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
      ext i; fin_cases i <;> simp <;> linarith)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun x hx ↦ by
      rw [witness_rob0 hx]
      obtain ⟨_, _, hx1_1⟩ := (witness_X_char x).mp hx
      simp [Fin.sum_univ_two]; linarith)
    (by simp [Fin.sum_univ_two]; norm_num)
  have hneg_U : witnessXiNeg ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  rw [isMultiOptPessStep_iff]
  refine ⟨by simp [witnessRSeq], by simpa [witnessRSeq] using hrep0, ?_, fun x hx i ↦ ?_, ?_⟩
  · ext y
    simp only [witnessYSeq, ↓reduceIte, witnessRSeq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨![1, 1], Or.inl rfl, by rw [witness_rob0 hxL]; ext i; fin_cases i <;> norm_num⟩
      · exact ⟨![2, 1], Or.inr rfl, by rw [witness_rob0 hxR]; ext i; fin_cases i <;> norm_num⟩
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; rw [witness_rob0 hxL]; ext i; fin_cases i <;> norm_num
      · right; rw [witness_rob0 hxR]; ext i; fin_cases i <;> norm_num
  · simp only [witnessRSeq, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [witnessXiSeq, ↓reduceIte]
    refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
    have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
    rcases hx with rfl | rfl <;> fin_cases i <;> simp [witnessF, witnessXiNeg] <;> linarith
  · ext ξ
    simp only [witnessUSeq, one_ne_zero, ↓reduceIte, witnessRSeq, witnessXiSeq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr ⟨![1, 1], Or.inl rfl, 0, rfl⟩
    · rintro (rfl | ⟨_, _, _, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr rfl

private lemma witness_step1 :
    IsMultiOptPessStep (broFeasibleSet witnessP 1) witnessU witnessF
      (witnessUSeq 1) (witnessUSeq 2) (witnessRSeq 1) (witnessYSeq 1) (witnessXiSeq 1) := by
  have hxL : (![1, 0] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hxR : (![2, 1] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inr rfl, by norm_num, by norm_num⟩
  have hrep1 := witness_two_rep 1 ![1, 0] ![2, 1] ![1, -1] ![3, -3] ![1, 1] hxL hxR
    (by rw [witness_rob1 hxL]; ext i; fin_cases i <;> simp)
    (by rw [witness_rob1 hxR]; ext i; fin_cases i <;> simp <;> norm_num)
    (by norm_num) (by norm_num)
    (fun x hx ↦ by
      rw [witness_rob1 hx]; obtain ⟨hx0, hx1_0, _⟩ := (witness_X_char x).mp hx
      simp only [Matrix.cons_val_zero]; rcases hx0 with h0 | h0 <;> linarith)
    (fun x hx ↦ by
      rw [witness_rob1 hx]; obtain ⟨hx0, hx1_0, hx1_1⟩ := (witness_X_char x).mp hx
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hx0 with h0 | h0
      · exact le_trans (by linarith) (le_max_left _ _)
      · have hsum : (-x 0 - x 1) + (-2 * x 0 + x 1) ≥ -6 := by linarith
        rcases le_total (-x 0 - x 1) (-2 * x 0 + x 1) with hle | hle
        · rw [max_eq_right hle]; linarith
        · rw [max_eq_left hle]; linarith)
    (fun x hx hle ↦ by
      rw [witness_rob1 hx] at hle ⊢
      obtain ⟨hx0, hx1_0, _⟩ := (witness_X_char x).mp hx
      have h0 := hle 0
      simp only [Matrix.cons_val_zero] at h0
      rcases hx0 with h0_eq | h0_eq
      · have hx1_eq : x 1 = 0 := by linarith
        ext i; fin_cases i <;> simp [h0_eq, hx1_eq]
      · linarith)
    (fun x hx hle ↦ by
      rw [witness_rob1 hx] at hle ⊢
      obtain ⟨hx0, _, hx1_1⟩ := (witness_X_char x).mp hx
      have h1 := hle 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1
      have hm1 : -x 0 - x 1 ≤ -3 := le_trans (le_max_left _ _) h1
      rcases hx0 with h0_eq | h0_eq
      · linarith
      · have hx1_eq : x 1 = 1 := by linarith
        ext i; fin_cases i <;> simp [h0_eq, hx1_eq] <;> norm_num)
    (fun i ↦ by fin_cases i <;> norm_num)
    (fun x hx ↦ by
      rw [witness_rob1 hx]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have hm := le_max_left (-x 0 - x 1) (-2 * x 0 + x 1)
      linarith)
    (by simp [Fin.sum_univ_two])
  have hneg_U : witnessXiNeg ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hpos_U : witnessXiPos ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  rw [isMultiOptPessStep_iff]
  refine ⟨by simp [witnessRSeq], by simpa [witnessRSeq] using hrep1, ?_, fun x hx i ↦ ?_, ?_⟩
  · ext y
    simp only [witnessYSeq, one_ne_zero, ↓reduceIte, witnessRSeq, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨![1, 0], Or.inl rfl, by
          rw [witness_rob1 hxL]; ext i; fin_cases i <;> simp⟩
      · exact ⟨![2, 1], Or.inr rfl, by
          rw [witness_rob1 hxR]; ext i; fin_cases i <;> simp <;> norm_num⟩
    · rintro ⟨x, rfl | rfl, rfl⟩
      · left; rw [witness_rob1 hxL]; ext i; fin_cases i <;> simp
      · right; rw [witness_rob1 hxR]; ext i; fin_cases i <;> simp <;> norm_num
  · simp only [witnessRSeq, one_ne_zero, ↓reduceIte, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · fin_cases i
      · simp only [witnessXiSeq, one_ne_zero, ↓reduceIte]
        exact ⟨hneg_U, fun ξ _ ↦ by simp [witnessF]⟩
      · simp only [witnessXiSeq, one_ne_zero, ↓reduceIte]
        refine ⟨hpos_U, fun ξ hξ ↦ ?_⟩
        have hξ0 : ξ 0 ≤ 1 := by simpa using hξ.2 0
        simp [witnessF, witnessXiPos]; linarith
    · have hne : (![2, 1] : Fin 2 → ℝ) ≠ ![1, 0] := fun h ↦ by
        have := congrFun h 0; norm_num at this
      simp only [witnessXiSeq, one_ne_zero, ↓reduceIte, hne, false_and]
      refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
      have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
      fin_cases i <;> simp [witnessF, witnessXiNeg]; linarith
  · ext ξ
    simp only [witnessUSeq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, one_ne_zero,
      witnessRSeq, witnessXiSeq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨![1, 0], Or.inl rfl, 1, by simp⟩
    · rintro ((rfl | rfl) | ⟨x, hx, i, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · by_cases hc : x = ![1, 0] ∧ i = 1 <;> simp [hc]

private lemma witness_esn2 :
    IsExtremeSupportedRepresentativeSet (broFeasibleSet witnessP 1)
      (robustObj witnessF (witnessUSeq 2)) {![1, 0], ![1, 1 / 2], ![2, 1]} ∧
    ({![1, 0], ![3 / 2, -3 / 2], ![3, -3]} : Set (Fin 2 → ℝ)) =
      extremeSupportedNondominatedSet
        (robustObj witnessF (witnessUSeq 2) '' broFeasibleSet witnessP 1) := by
  let X := broFeasibleSet witnessP 1
  let p0 : Fin 2 → ℝ := ![1, 0]
  let p1 : Fin 2 → ℝ := ![3 / 2, -3 / 2]
  let p2 : Fin 2 → ℝ := ![3, -3]
  have hx0 : (![1, 0] : Fin 2 → ℝ) ∈ X :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hx1 : (![1, 1 / 2] : Fin 2 → ℝ) ∈ X :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hx2 : (![2, 1] : Fin 2 → ℝ) ∈ X :=
    (witness_X_char _).mpr ⟨Or.inr rfl, by norm_num, by norm_num⟩
  have hy0_eq : robustObj witnessF (witnessUSeq 2) ![1, 0] = p0 := by
    rw [witness_rob2 hx0]; ext i; fin_cases i <;> simp [p0]
  have hy1_eq : robustObj witnessF (witnessUSeq 2) ![1, 1 / 2] = p1 := by
    rw [witness_rob2 hx1]; ext i; fin_cases i <;> simp [p1] <;> norm_num
  have hy2_eq : robustObj witnessF (witnessUSeq 2) ![2, 1] = p2 := by
    rw [witness_rob2 hx2]; ext i; fin_cases i <;> simp [p2] <;> norm_num
  have hbounds : ∀ x ∈ X,
      1 ≤ robustObj witnessF (witnessUSeq 2) x 0 ∧
      3 ≤ 3 * robustObj witnessF (witnessUSeq 2) x 0 + robustObj witnessF (witnessUSeq 2) x 1 ∧
      0 ≤ robustObj witnessF (witnessUSeq 2) x 0 + robustObj witnessF (witnessUSeq 2) x 1 ∧
      -3 ≤ robustObj witnessF (witnessUSeq 2) x 1 := fun x hx ↦ by
    rw [witness_rob2 hx]
    obtain ⟨hx0_c, hx1_l, hx1_u⟩ := (witness_X_char x).mp hx
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hm_zero : -x 0 - x 1 ≤ max (-x 0 - x 1) (max (-2 * x 0 + x 1) (-3 * x 1)) :=
      le_max_left _ _
    have hm_pos : -3 * x 1 ≤ max (-x 0 - x 1) (max (-2 * x 0 + x 1) (-3 * x 1)) :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    rcases hx0_c with h0 | h0 <;> exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hp0_esn : p0 ∈ extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq 2) '' X) :=
    isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![4, 1]) ⟨![1, 0], hx0, hy0_eq⟩
      (fun i ↦ by fin_cases i <;> norm_num) fun z ⟨x, hx, hzx⟩ hne ↦ by
        subst hzx
        obtain ⟨hb0, hb31, _, _⟩ := hbounds x hx
        by_cases heq0 : robustObj witnessF (witnessUSeq 2) x 0 = 1
        · have hne1 : robustObj witnessF (witnessUSeq 2) x 1 ≠ 0 := fun h1 ↦ hne (by
            ext i; fin_cases i
            · simpa [p0] using heq0
            · simpa [p0] using h1)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p0]
          have hge1 : 0 ≤ robustObj witnessF (witnessUSeq 2) x 1 := by linarith
          have hgt1 : 0 < robustObj witnessF (witnessUSeq 2) x 1 :=
            lt_of_le_of_ne hge1 (Ne.symm hne1)
          linarith
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p0]
          have hgt0 : 1 < robustObj witnessF (witnessUSeq 2) x 0 :=
            lt_of_le_of_ne hb0 (Ne.symm heq0)
          linarith
  have hp1_esn : p1 ∈ extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq 2) '' X) :=
    isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![2, 1])
      ⟨![1, 1 / 2], hx1, hy1_eq⟩
      (fun i ↦ by fin_cases i <;> norm_num) fun z ⟨x, hx, hzx⟩ hne ↦ by
        subst hzx
        obtain ⟨_, hb31, hb11, _⟩ := hbounds x hx
        by_cases heq0 : robustObj witnessF (witnessUSeq 2) x 0 = 3 / 2
        · have hne1 : robustObj witnessF (witnessUSeq 2) x 1 ≠ -3 / 2 := fun h1 ↦ hne (by
            ext i; fin_cases i
            · simpa [p1] using heq0
            · simpa [p1] using h1)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p1]
          have hge1 : -3 / 2 ≤ robustObj witnessF (witnessUSeq 2) x 1 := by linarith
          have hgt1 : -3 / 2 < robustObj witnessF (witnessUSeq 2) x 1 :=
            lt_of_le_of_ne hge1 (Ne.symm hne1)
          linarith
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p1]
          rcases lt_or_gt_of_ne heq0 with hlt0 | hgt0 <;> linarith
  have hp2_esn : p2 ∈ extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq 2) '' X) :=
    isExtremeSupportedNondominated_of_strictMinOn_weighted (w := ![1, 2]) ⟨![2, 1], hx2, hy2_eq⟩
      (fun i ↦ by fin_cases i <;> norm_num) fun z ⟨x, hx, hzx⟩ hne ↦ by
        subst hzx
        obtain ⟨_, _, hb11, hb1⟩ := hbounds x hx
        by_cases heq1 : robustObj witnessF (witnessUSeq 2) x 1 = -3
        · have hne0 : robustObj witnessF (witnessUSeq 2) x 0 ≠ 3 := fun h0 ↦ hne (by
            ext i; fin_cases i
            · simpa [p2] using h0
            · simpa [p2] using heq1)
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p2]
          have hge0 : 3 ≤ robustObj witnessF (witnessUSeq 2) x 0 := by linarith
          have hgt0 : 3 < robustObj witnessF (witnessUSeq 2) x 0 :=
            lt_of_le_of_ne hge0 (Ne.symm hne0)
          linarith
        · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one, p2]
          have hgt1 : -3 < robustObj witnessF (witnessUSeq 2) x 1 :=
            lt_of_le_of_ne hb1 (Ne.symm heq1)
          linarith
  have hESN_eq : extremeSupportedNondominatedSet (robustObj witnessF (witnessUSeq 2) '' X) =
      {p0, p1, p2} := by
    refine Set.Subset.antisymm ?_ ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := extremeSupportedNondominatedSet_subset _ hy
      let z := robustObj witnessF (witnessUSeq 2) x
      by_cases hmem : z ∈ ({p0, p1, p2} : Set (Fin 2 → ℝ))
      · exact hmem
      · exfalso
        obtain ⟨hb0, hb31, hb11, hb1⟩ := hbounds x hx
        let S := paretoFrontSet (robustObj witnessF (witnessUSeq 2) '' X) \ {z}
        have hp0S : p0 ∈ S := ⟨hp0_esn.1, fun h ↦ hmem (Or.inl h.symm)⟩
        have hp1S : p1 ∈ S := ⟨hp1_esn.1, fun h ↦ hmem (Or.inr (Or.inl h.symm))⟩
        have hp2S : p2 ∈ S := ⟨hp2_esn.1, fun h ↦ hmem (Or.inr (Or.inr h.symm))⟩
        by_cases hle15 : z 0 ≤ 3 / 2
        · let α : ℝ := 2 * (z 0 - 1)
          have hα0 : 0 ≤ α := by dsimp [α]; linarith
          have hα1 : α ≤ 1 := by dsimp [α]; linarith
          have hu_ch : (1 - α) • p0 + α • p1 ∈ convexHull ℝ S :=
            (convex_convexHull ℝ S) (subset_convexHull ℝ S hp0S) (subset_convexHull ℝ S hp1S)
              (by linarith) hα0 (sub_add_cancel _ _)
          exact hy.2 _ hu_ch fun i ↦ by
            fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, z] <;>
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
                Matrix.cons_val_one, Matrix.cons_val_fin_one, α, p0, p1] <;> linarith
        · by_cases hle3 : z 0 ≤ 3
          · let α : ℝ := (z 0 - 3 / 2) / (3 / 2)
            have hα0 : 0 ≤ α := by dsimp [α]; linarith
            have hα1 : α ≤ 1 := by dsimp [α]; linarith
            have hu_ch : (1 - α) • p1 + α • p2 ∈ convexHull ℝ S :=
              (convex_convexHull ℝ S) (subset_convexHull ℝ S hp1S) (subset_convexHull ℝ S hp2S)
                (by linarith) hα0 (sub_add_cancel _ _)
            exact hy.2 _ hu_ch fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, z] <;>
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
                  Matrix.cons_val_one, Matrix.cons_val_fin_one, α, p1, p2] <;> linarith
          · exact hy.2 p2 (subset_convexHull ℝ S hp2S) fun i ↦ by
              fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, z] <;>
                simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
                  p2] <;> linarith
    · rintro y (rfl | rfl | rfl) <;> assumption
  refine ⟨⟨by rintro x (rfl | rfl | rfl) <;> assumption, ?_⟩, hESN_eq.symm⟩
  rw [hESN_eq]
  ext y
  simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, rfl | rfl | rfl, rfl⟩
    · exact Or.inl hy0_eq
    · exact Or.inr (Or.inl hy1_eq)
    · exact Or.inr (Or.inr hy2_eq)
  · rintro (rfl | rfl | rfl)
    · exact ⟨![1, 0], Or.inl rfl, hy0_eq⟩
    · exact ⟨![1, 1 / 2], Or.inr (Or.inl rfl), hy1_eq⟩
    · exact ⟨![2, 1], Or.inr (Or.inr rfl), hy2_eq⟩

private lemma witness_step2 :
    IsMultiOptPessStep (broFeasibleSet witnessP 1) witnessU witnessF
      (witnessUSeq 2) (witnessUSeq 3) (witnessRSeq 2) (witnessYSeq 2) (witnessXiSeq 2) := by
  have hx0 : (![1, 0] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hx1 : (![1, 1 / 2] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
  have hx2 : (![2, 1] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
    (witness_X_char _).mpr ⟨Or.inr rfl, by norm_num, by norm_num⟩
  have hneg_U : witnessXiNeg ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hpos_U : witnessXiPos ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  rw [isMultiOptPessStep_iff]
  refine ⟨by simp [witnessRSeq], by simpa [witnessRSeq] using witness_esn2.1, ?_,
    fun x hx i ↦ ?_, ?_⟩
  · ext y
    simp only [witnessYSeq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one, witnessRSeq,
      Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨![1, 0], Or.inl rfl, by
          rw [witness_rob2 hx0]; ext i; fin_cases i <;> simp⟩
      · exact ⟨![1, 1 / 2], Or.inr (Or.inl rfl), by
          rw [witness_rob2 hx1]; ext i; fin_cases i <;> simp <;> norm_num⟩
      · exact ⟨![2, 1], Or.inr (Or.inr rfl), by
          rw [witness_rob2 hx2]; ext i; fin_cases i <;> simp <;> norm_num⟩
    · rintro ⟨x, rfl | rfl | rfl, rfl⟩
      · left; rw [witness_rob2 hx0]; ext i; fin_cases i <;> simp
      · right; left; rw [witness_rob2 hx1]; ext i; fin_cases i <;> simp <;> norm_num
      · right; right; rw [witness_rob2 hx2]; ext i; fin_cases i <;> simp <;> norm_num
  · simp only [witnessRSeq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · simp only [witnessXiSeq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      refine ⟨hneg_U, fun ξ hξ ↦ ?_⟩
      have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
      rcases hx with rfl | rfl | rfl <;> simp [witnessF, witnessXiNeg] <;> linarith
    · simp only [witnessXiSeq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte]
      refine ⟨hpos_U, fun ξ hξ ↦ ?_⟩
      have hξ1 : ξ 0 ≤ 1 := by simpa using hξ.2 0
      rcases hx with rfl | rfl | rfl <;> simp [witnessF, witnessXiPos]; linarith
  · ext ξ
    simp only [witnessUSeq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      witnessRSeq, witnessXiSeq, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, _, i, rfl⟩)
      · exact h
      · fin_cases i <;> simp

/-- Concrete non-degenerate multi-step mixed-integer bilinear `(BRO)` witness for
`algo:OptPess-multiobjective`: with `X = {1, 2} × [0, 1]`, `U = [-1, 1]`, and initial interior
scenario `U₀ = {0}` disjoint from `U.extremePoints ℝ = {-1, 1}`, the algorithm executes `K + 1 = 3`
iterations (`U_seq 0 = {0} ⊊ U_seq 1 = {0, -1} ⊊ U_seq 2 = {0, -1, 1}`), demonstrating strict
multi-step scenario growth and sharpness of the `(U.extremePoints ℝ).ncard + 1` iteration bound.
-/
theorem exists_nontrivial_multiObjOptPessAlgo_witness :
    ∃ (P : Set (Fin 2 → ℝ)) (U U₀ : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (U_seq : ℕ → Set (Fin 1 → ℝ)) (R_seq : ℕ → Set (Fin 2 → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ),
      let X := broFeasibleSet P 1
      IsBRO P 1 U f ∧
      (U₀ ∩ U.extremePoints ℝ = ∅) ∧
      IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq 2 ∧
      U_seq 0 ⊂ U_seq 1 ∧ U_seq 1 ⊂ U_seq 2 ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq 2) ∧
      Y_seq 2 = extremeSupportedNondominatedSet (robustObj f U '' X) ∧
      2 + 1 = (U.extremePoints ℝ).ncard + 1 := by
  have hneg_U : witnessXiNeg ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hpos_U : witnessXiPos ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hzero_U : witnessXiZero ∈ witnessU := witness_mem_U (by norm_num) (by norm_num)
  have hU₀_disj : witnessU₀ ∩ witnessU.extremePoints ℝ = ∅ := by
    rw [witness_extremePoints_U]
    ext ξ
    simp only [witnessU₀, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_insert_iff,
      Set.mem_empty_iff_false, iff_false, not_and]
    rintro rfl (h | h)
    · have := congrFun h 0; norm_num [witnessXiZero, witnessXiNeg] at this
    · have := congrFun h 0; norm_num [witnessXiZero, witnessXiPos] at this
  have hnot0 : ¬ ∀ x ∈ witnessRSeq 0, HasWorstCaseIncluded witnessF (witnessUSeq 0) witnessU x := by
    intro hall
    have hw := hall ![1, 1] (by simp [witnessRSeq])
    have hxL : (![1, 1] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
      (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hle : witnessF ![1, 1] witnessXiNeg 1 ≤ robustObj witnessF witnessU ![1, 1] 1 :=
      le_robustObj_of_mem ((witness_isBRO.isCompact_U).bddAbove_image
        (witness_isBRO.isBROFiniteObj.2 _ hxL 1)) hneg_U
    rw [← hw, witness_rob0 hxL] at hle
    simp [witnessF, witnessXiNeg] at hle
  have hnot1 : ¬ ∀ x ∈ witnessRSeq 1, HasWorstCaseIncluded witnessF (witnessUSeq 1) witnessU x := by
    intro hall
    have hw := hall ![1, 0] (by simp [witnessRSeq])
    have hxL : (![1, 0] : Fin 2 → ℝ) ∈ broFeasibleSet witnessP 1 :=
      (witness_X_char _).mpr ⟨Or.inl rfl, by norm_num, by norm_num⟩
    have hle : witnessF ![1, 0] witnessXiPos 1 ≤ robustObj witnessF witnessU ![1, 0] 1 :=
      le_robustObj_of_mem ((witness_isBRO.isCompact_U).bddAbove_image
        (witness_isBRO.isBROFiniteObj.2 _ hxL 1)) hpos_U
    rw [← hw, witness_rob1 hxL] at hle
    simp [witnessF, witnessXiPos] at hle
    linarith
  have hterm2 : ∀ x ∈ witnessRSeq 2, HasWorstCaseIncluded witnessF (witnessUSeq 2) witnessU x := by
    intro x hx
    simp only [witnessRSeq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hxX : x ∈ broFeasibleSet witnessP 1 := by
      rcases hx with rfl | rfl | rfl <;>
        exact (witness_X_char _).mpr ⟨by simp, by norm_num, by norm_num⟩
    have hsub : witnessUSeq 2 ⊆ witnessU := by
      rintro ξ (rfl | rfl | rfl) <;> assumption
    refine le_antisymm ?_ ?_
    · intro i
      exact robustObj_le_of_subset hsub ⟨witnessXiZero, by simp [witnessUSeq]⟩
        ((witness_isBRO.isCompact_U).bddAbove_image (witness_isBRO.isBROFiniteObj.2 x hxX i))
    · rw [witness_rob2 hxX]
      intro i
      rw [robustObj_apply]
      refine csSup_le ((witness_isBRO.nonempty_U).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hξ0 : -1 ≤ ξ 0 := by simpa using hξ.1 0
      have hξ1 : ξ 0 ≤ 1 := by simpa using hξ.2 0
      rcases hx with rfl | rfl | rfl <;>
        fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one] <;>
        simp only [witnessF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
        first | linarith | exact le_trans (by linarith) (le_max_left _ _) |
          exact le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hrun : IsMultiOptPessRun (broFeasibleSet witnessP 1) witnessU witnessF
      witnessU₀ witnessUSeq witnessRSeq witnessYSeq witnessXiSeq 2 := by
    rw [isMultiOptPessRun_iff]
    refine ⟨by simp [witnessUSeq, witnessU₀], Set.finite_singleton _, Set.singleton_nonempty _,
      Set.singleton_subset_iff.mpr hzero_U,
      fun k hk ↦ by
        interval_cases k
        · exact witness_step0
        · exact witness_step1
        · exact witness_step2,
      fun k hk ↦ by
        interval_cases k
        · exact hnot0
        · exact hnot1,
      hterm2⟩
  have hneg_ext : witnessXiNeg ∈ witnessU.extremePoints ℝ :=
    witness_extremePoints_U ▸ Or.inl rfl
  have hpos_ext : witnessXiPos ∈ witnessU.extremePoints ℝ :=
    witness_extremePoints_U ▸ Or.inr rfl
  have hextrun : IsMultiOptPessExtremeRun (broFeasibleSet witnessP 1) witnessU witnessF
      witnessU₀ witnessUSeq witnessRSeq witnessYSeq witnessXiSeq 2 := by
    rw [isMultiOptPessExtremeRun_iff]
    refine ⟨hrun, fun k hk x hx i ↦ ?_⟩
    interval_cases k
    · simp [witnessXiSeq, hneg_ext]
    · simp only [witnessXiSeq, one_ne_zero, ↓reduceIte]
      by_cases hc : x = ![1, 0] ∧ i = 1 <;> simp [hc, hneg_ext, hpos_ext]
    · simp only [witnessXiSeq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      fin_cases i <;> [exact hneg_ext; exact hpos_ext]
  have hss01 : witnessUSeq 0 ⊂ witnessUSeq 1 := by
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨fun ξ hξ ↦ by simp only [witnessUSeq, ↓reduceIte, one_ne_zero,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hξ ⊢; exact Or.inl hξ, fun heq ↦ ?_⟩
    have hmem : witnessXiNeg ∈ witnessUSeq 0 := heq ▸ by simp [witnessUSeq]
    have h0 := congrFun (by simpa [witnessUSeq] using hmem : witnessXiNeg = witnessXiZero) 0
    norm_num [witnessXiZero, witnessXiNeg] at h0
  have hss12 : witnessUSeq 1 ⊂ witnessUSeq 2 := by
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨fun ξ hξ ↦ by
        simp only [witnessUSeq, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff] at hξ ⊢
        rcases hξ with rfl | rfl <;> simp, fun heq ↦ ?_⟩
    have hmem : witnessXiPos ∈ witnessUSeq 1 := heq ▸ by simp [witnessUSeq]
    rcases (by simpa [witnessUSeq] using hmem :
      witnessXiPos = witnessXiZero ∨ witnessXiPos = witnessXiNeg) with h | h
    · have := congrFun h 0; norm_num [witnessXiPos, witnessXiZero] at this
    · have := congrFun h 0; norm_num [witnessXiPos, witnessXiNeg] at this
  have hcorr := lem_optPessMultiobjective_of_isBRO witness_isBRO hrun
  have hcard_ext : (witnessU.extremePoints ℝ).ncard = 2 := by
    rw [witness_extremePoints_U, Set.ncard_pair (fun h ↦ by
      have := congrFun h 0; norm_num [witnessXiNeg, witnessXiPos] at this)]
  exact ⟨witnessP, witnessU, witnessU₀, witnessF, witnessUSeq, witnessRSeq, witnessYSeq,
    witnessXiSeq, witness_isBRO, hU₀_disj, hextrun, hss01, hss12,
    hcorr.2.2.1, hcorr.2.2.2, by omega⟩

end Witness

end Papers.arxiv_2311_01883
