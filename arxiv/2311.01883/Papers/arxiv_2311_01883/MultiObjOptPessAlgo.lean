module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.MultiObjOptPessTheory
public import PaperLib.Analysis.PolyhedralBanach.Polytope
public import Mathlib.Data.Set.Card

/-!
# Multiobjective Optimization–Pessimization Algorithm

This module formalizes the Section 4.2 algorithm (`fig:Opt-Pess-Scheme-Multiobjective`,
`algo:OptPess-multiobjective`, `lem:OptPess-multiobjective`) of Chlumsky-Harttmann, Schmidt, and
Schöbel, *Approaches for Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`),
covering step and run predicates, strict scenario growth and iteration bounds, and correctness and
termination bounds.

## Main declarations

- **Algorithm predicates**: `Papers.arxiv_2311_01883.IsMultiOptPessStep`,
  `Papers.arxiv_2311_01883.IsMultiOptPessRun`,
  `Papers.arxiv_2311_01883.IsMultiOptPessExtremeRun`.
- **Trace API**: `IsMultiOptPessRun.subset_U`, `IsMultiOptPessRun.finite`,
  `IsMultiOptPessRun.nonempty`, `IsMultiOptPessRun.mono`,
  `IsMultiOptPessRun.exists_mem_sdiff_of_lt`, `IsMultiOptPessRun.ncard_lt_of_lt`,
  `IsMultiOptPessRun.add_le_ncard`, `IsMultiOptPessRun.ncard_inter_lt_of_lt`,
  `IsMultiOptPessRun.add_le_ncard_inter`, `IsMultiOptPessRun.bounds_kth_iteration`.
- **Correctness and iteration bounds (`lem:OptPess-multiobjective`)**:
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_correct`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_finite`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_extreme_bound`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_extreme_bound_of_inter_nonempty`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_polytope`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_finite_extreme`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_of_isCompact`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_of_isBRO`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_extreme_of_isBRO`.

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex`, Section
`\label{sec:OptPess-multiobjective}`:

- `\label{fig:Opt-Pess-Scheme-Multiobjective}` and `\label{algo:OptPess-multiobjective}`:
  `Papers.arxiv_2311_01883.IsMultiOptPessStep`,
  `Papers.arxiv_2311_01883.IsMultiOptPessRun`,
  `Papers.arxiv_2311_01883.IsMultiOptPessExtremeRun`.
- `\label{lem:OptPess-multiobjective}` (`\eqref{eq:helper3}`):
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_correct`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_finite`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_polytope`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_finite_extreme`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_of_isCompact`,
  `Papers.arxiv_2311_01883.lem_optPessMultiobjective_of_isBRO`.

## Formalization Notes

1. In `arXiv:2311.01883v1`, Lemma `\label{lem:OptPess-multiobjective}`(ii) states an upper bound
   of at most `|\ext(\cU)|` iterations without requiring `\cU^{(0)} \cap \ext(\cU) \neq \emptyset`.
   When `\cU^{(0)} \cap \ext(\cU) = \emptyset`, a run can take `|\ext(\cU)| + 1` iterations. We
   establish both the sharp general bound `K + 1 ≤ (U.extremePoints ℝ).ncard + 1` and the
   `(U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard` bound.
2. Lemma `\label{lem:OptPess-multiobjective}` invokes Theorem
   `\label{thm:Konvergenzaussage_verstaerkt-esn}` under only domination and ideal-point
   hypotheses, omitting compactness of `f^{U_K}(X)` and finiteness of `R_K`. Both hypotheses are
   explicit in `lem_optPessMultiobjective_correct`, and both hold automatically for compact `X`
   with finite extreme supported nondominated sets and for every `(BRO)` instance.
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set

/-! ### Algorithm predicates (`algo:OptPess-multiobjective`) -/

section Algorithm

/-- One iteration of Algorithm `algo:OptPess-multiobjective`
(`fig:Opt-Pess-Scheme-Multiobjective`): from scenario subset `U_k`, compute a finite extreme
supported representative set `R_k ⊆ X` and objective image `Y_k` for `P(U_k)`, choose a worst-case
scenario `ξ_k x i ∈ U` for every `x ∈ R_k` and objective `i`, and form
`U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i}`. -/
def IsMultiOptPessStep {U_dec Ξ ι : Type*} (X : Set U_dec) (U : Set Ξ)
    (f : U_dec → Ξ → ι → ℝ) (U_k U_next : Set Ξ) (R_k : Set U_dec)
    (Y_k : Set (ι → ℝ)) (ξ_k : U_dec → ι → Ξ) : Prop :=
  R_k.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U_k) R_k ∧
    Y_k = robustObj f U_k '' R_k ∧
    (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
    U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i}

/-- Definitional equality for `Papers.arxiv_2311_01883.IsMultiOptPessStep`. -/
theorem isMultiOptPessStep_def {U_dec Ξ ι : Type*} (X : Set U_dec) (U : Set Ξ)
    (f : U_dec → Ξ → ι → ℝ) (U_k U_next : Set Ξ) (R_k : Set U_dec)
    (Y_k : Set (ι → ℝ)) (ξ_k : U_dec → ι → Ξ) :
    IsMultiOptPessStep X U f U_k U_next R_k Y_k ξ_k =
      (R_k.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U_k) R_k ∧
        Y_k = robustObj f U_k '' R_k ∧
        (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
        U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i}) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsMultiOptPessStep`. -/
@[simp, grind =]
theorem isMultiOptPessStep_iff {U_dec Ξ ι : Type*} {X : Set U_dec} {U : Set Ξ}
    {f : U_dec → Ξ → ι → ℝ} {U_k U_next : Set Ξ} {R_k : Set U_dec}
    {Y_k : Set (ι → ℝ)} {ξ_k : U_dec → ι → Ξ} :
    IsMultiOptPessStep X U f U_k U_next R_k Y_k ξ_k ↔
      R_k.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U_k) R_k ∧
        Y_k = robustObj f U_k '' R_k ∧
        (∀ x ∈ R_k, ∀ i, ξ_k x i ∈ U ∧ IsMaxOn (fun ξ ↦ f x ξ i) U (ξ_k x i)) ∧
        U_next = U_k ∪ {ξ | ∃ x ∈ R_k, ∃ i, ξ = ξ_k x i} := by exact Iff.rfl

/-- At each step of `algo:OptPess-multiobjective`, `Y_k` equals the extreme supported nondominated
set of `robustObj f U_k '' X`. -/
theorem IsMultiOptPessStep.Y_eq_esn {U_dec Ξ ι : Type*} {X : Set U_dec} {U : Set Ξ}
    {f : U_dec → Ξ → ι → ℝ} {U_k U_next : Set Ξ} {R_k : Set U_dec}
    {Y_k : Set (ι → ℝ)} {ξ_k : U_dec → ι → Ξ}
    (hstep : IsMultiOptPessStep X U f U_k U_next R_k Y_k ξ_k) :
    Y_k = extremeSupportedNondominatedSet (robustObj f U_k '' X) := by
  rw [isMultiOptPessStep_iff] at hstep
  exact hstep.2.2.1.trans hstep.2.1.image_eq

/-- A terminating `0`-indexed run `(U_seq, R_seq, Y_seq, ξ_seq)` of length `K + 1` (iterations
`0, ..., K`) of `algo:OptPess-multiobjective` starting from a nonempty finite `U₀ ⊆ U`: every step
`k ≤ K` satisfies `IsMultiOptPessStep`, every `k < K` fails worst-case inclusion on some element of
`R_seq k`, and termination occurs at `K` with `HasWorstCaseIncluded f (U_seq K) U x` for all
`x ∈ R_seq K`. -/
def IsMultiOptPessRun {U_dec Ξ ι : Type*} (X : Set U_dec) (U : Set Ξ)
    (f : U_dec → Ξ → ι → ℝ) (U₀ : Set Ξ) (U_seq : ℕ → Set Ξ)
    (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
    (ξ_seq : ℕ → U_dec → ι → Ξ) (K : ℕ) : Prop :=
  U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
    (∀ k ≤ K, IsMultiOptPessStep X U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
    (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
    (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x)

/-- Definitional equality for `Papers.arxiv_2311_01883.IsMultiOptPessRun`. -/
theorem isMultiOptPessRun_def {U_dec Ξ ι : Type*} (X : Set U_dec) (U : Set Ξ)
    (f : U_dec → Ξ → ι → ℝ) (U₀ : Set Ξ) (U_seq : ℕ → Set Ξ)
    (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
    (ξ_seq : ℕ → U_dec → ι → Ξ) (K : ℕ) :
    IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K =
      (U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K,
          IsMultiOptPessStep X U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
        (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
        (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x)) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsMultiOptPessRun`. -/
@[simp, grind =]
theorem isMultiOptPessRun_iff {U_dec Ξ ι : Type*} {X : Set U_dec} {U : Set Ξ}
    {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ} {U_seq : ℕ → Set Ξ}
    {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → Ξ} {K : ℕ} :
    IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ↔
      U_seq 0 = U₀ ∧ U₀.Finite ∧ U₀.Nonempty ∧ U₀ ⊆ U ∧
        (∀ k ≤ K,
          IsMultiOptPessStep X U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k)) ∧
        (∀ k < K, ¬ ∀ x ∈ R_seq k, HasWorstCaseIncluded f (U_seq k) U x) ∧
        (∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x) := by exact Iff.rfl

/-- A terminating run of `algo:OptPess-multiobjective` in which every pessimization call returns an
extreme point `ξ_seq k x i ∈ U.extremePoints ℝ`. -/
def IsMultiOptPessExtremeRun {U_dec E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set U_dec) (U : Set E) (f : U_dec → E → ι → ℝ) (U₀ : Set E)
    (U_seq : ℕ → Set E) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
    (ξ_seq : ℕ → U_dec → ι → E) (K : ℕ) : Prop :=
  IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
    ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ

/-- Definitional equality for `Papers.arxiv_2311_01883.IsMultiOptPessExtremeRun`. -/
theorem isMultiOptPessExtremeRun_def {U_dec E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Set U_dec) (U : Set E) (f : U_dec → E → ι → ℝ) (U₀ : Set E)
    (U_seq : ℕ → Set E) (R_seq : ℕ → Set U_dec) (Y_seq : ℕ → Set (ι → ℝ))
    (ξ_seq : ℕ → U_dec → ι → E) (K : ℕ) :
    IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K =
      (IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ) := by rfl

/-- Logical characterization of `Papers.arxiv_2311_01883.IsMultiOptPessExtremeRun`. -/
@[simp, grind =]
theorem isMultiOptPessExtremeRun_iff {U_dec E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → E} {K : ℕ} :
    IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ↔
      IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K ∧
        ∀ k ≤ K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ U.extremePoints ℝ := by exact Iff.rfl

private lemma exists_mem_sdiff_of_step {U_dec Ξ ι : Type*} {X : Set U_dec} {U : Set Ξ}
    {f : U_dec → Ξ → ι → ℝ} {U_k U_next : Set Ξ} {R_k : Set U_dec}
    {Y_k : Set (ι → ℝ)} {ξ_k : U_dec → ι → Ξ}
    (hsub : U_k ⊆ U) (hU_ne : U_k.Nonempty)
    (hstep : IsMultiOptPessStep X U f U_k U_next R_k Y_k ξ_k)
    (hnot : ¬ ∀ x ∈ R_k, HasWorstCaseIncluded f U_k U x) :
    ∃ x ∈ R_k, ∃ i, ξ_k x i ∈ U_next \ U_k := by
  push Not at hnot
  obtain ⟨x, hxR, hnw⟩ := hnot
  rw [hasWorstCaseIncluded_iff_forall_robustObj] at hnw
  push Not at hnw
  obtain ⟨i, hne⟩ := hnw
  rw [isMultiOptPessStep_iff] at hstep
  obtain ⟨hξ_U, hmax⟩ := hstep.2.2.2.1 x hxR i
  have hbddU : BddAbove ((fun ξ ↦ f x ξ i) '' U) :=
    ⟨f x (ξ_k x i) i, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
  have hU_eq : robustObj f U x i = f x (ξ_k x i) i := by
    have hgreat : IsGreatest ((fun ξ ↦ f x ξ i) '' U) (f x (ξ_k x i) i) :=
      ⟨⟨ξ_k x i, hξ_U, rfl⟩, by rintro _ ⟨η, hη, rfl⟩; exact hmax hη⟩
    rw [robustObj_apply]; exact hgreat.csSup_eq
  have hle : robustObj f U_k x i ≤ robustObj f U x i :=
    robustObj_le_of_subset hsub hU_ne hbddU
  have hlt : robustObj f U_k x i < f x (ξ_k x i) i :=
    lt_of_le_of_ne (hle.trans_eq hU_eq) (hne.trans_eq hU_eq)
  have hnotMem : ξ_k x i ∉ U_k := by
    intro hmem
    have hbdd_k : BddAbove ((fun η ↦ f x η i) '' U_k) :=
      hbddU.mono (Set.image_mono hsub)
    have hle' : f x (ξ_k x i) i ≤ robustObj f U_k x i := le_robustObj_of_mem hbdd_k hmem
    linarith
  have hmem_next : ξ_k x i ∈ U_next := by
    rw [hstep.2.2.2.2]
    exact Or.inr ⟨x, hxR, i, rfl⟩
  exact ⟨x, hxR, i, hmem_next, hnotMem⟩

namespace IsMultiOptPessRun

variable {U_dec Ξ ι : Type*} {X : Set U_dec} {U : Set Ξ} {f : U_dec → Ξ → ι → ℝ}
  {U₀ : Set Ξ} {U_seq : ℕ → Set Ξ} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
  {ξ_seq : ℕ → U_dec → ι → Ξ} {K : ℕ}

private lemma rec_step_prop (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {P : Set Ξ → Prop} (h₀ : P U₀)
    (hstep_P : ∀ k ≤ K, P (U_seq k) →
      IsMultiOptPessStep X U f (U_seq k) (U_seq (k + 1)) (R_seq k) (Y_seq k) (ξ_seq k) →
      P (U_seq (k + 1))) :
    ∀ k ≤ K + 1, P (U_seq k) := by
  have hrun' := isMultiOptPessRun_iff.mp hrun
  intro k hk
  induction k with
  | zero => rw [hrun'.1]; exact h₀
  | succ k ih =>
    have hk_le : k ≤ K := Nat.le_of_lt_succ hk
    exact hstep_P k hk_le (ih (Nat.le_succ_of_le hk_le)) (hrun'.2.2.2.2.1 k hk_le)

/-- Along any run `IsMultiOptPessRun`, every `U_seq k` (`k ≤ K + 1`) is contained in `U`. -/
theorem subset_U (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    ∀ k ≤ K + 1, U_seq k ⊆ U :=
  hrun.rec_step_prop (P := fun S ↦ S ⊆ U) (isMultiOptPessRun_iff.mp hrun).2.2.2.1
    fun _ _ ih hstep ↦ by
    rw [isMultiOptPessStep_iff] at hstep
    calc
      U_seq _ = U_seq _ ∪ {ξ | ∃ x ∈ R_seq _, ∃ i, ξ = ξ_seq _ x i} := hstep.2.2.2.2
      _ ⊆ U := Set.union_subset ih (by
        rintro _ ⟨x, hxR, i, rfl⟩
        exact (hstep.2.2.2.1 x hxR i).1)

/-- Along any run `IsMultiOptPessRun` with `[Finite ι]`, every `U_seq k` (`k ≤ K + 1`) is
finite. -/
theorem finite [Finite ι] (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    ∀ k ≤ K + 1, (U_seq k).Finite :=
  hrun.rec_step_prop (isMultiOptPessRun_iff.mp hrun).2.1 fun k _ ih hstep ↦ by
    rw [isMultiOptPessStep_iff] at hstep
    have hadd_eq :
        {ξ | ∃ x ∈ R_seq k, ∃ i, ξ = ξ_seq k x i} =
          (fun p : U_dec × ι ↦ ξ_seq k p.1 p.2) '' (R_seq k ×ˢ (Set.univ : Set ι)) := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, and_true,
        Prod.exists]
      exact ⟨fun ⟨x, hx, i, h⟩ ↦ ⟨x, i, hx, h.symm⟩, fun ⟨x, i, hx, h⟩ ↦ ⟨x, hx, i, h.symm⟩⟩
    have hadd_fin : {ξ | ∃ x ∈ R_seq k, ∃ i, ξ = ξ_seq k x i}.Finite := by
      rw [hadd_eq]
      exact (hstep.1.prod Set.finite_univ).image _
    rw [hstep.2.2.2.2]
    exact ih.union hadd_fin

/-- Along any run `IsMultiOptPessRun`, every `U_seq k` (`k ≤ K + 1`) is nonempty. -/
theorem nonempty (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    ∀ k ≤ K + 1, (U_seq k).Nonempty :=
  hrun.rec_step_prop (isMultiOptPessRun_iff.mp hrun).2.2.1 fun _ _ ih hstep ↦ by
    rw [isMultiOptPessStep_iff] at hstep
    rw [hstep.2.2.2.2]
    exact ih.mono Set.subset_union_left

/-- Monotonicity `U_seq k₁ ⊆ U_seq k₂` for `k₁ ≤ k₂ ≤ K + 1`. -/
theorem mono (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → k₂ ≤ K + 1 → U_seq k₁ ⊆ U_seq k₂ := by
  rw [isMultiOptPessRun_iff] at hrun
  intro k₁ k₂ h12 h2
  induction k₂ with
  | zero =>
    have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero h12
    subst hk₁; exact Subset.rfl
  | succ k₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact Subset.rfl
    · have hk₂_le : k₂ ≤ K := Nat.le_of_lt_succ h2
      have hstep := hrun.2.2.2.2.1 k₂ hk₂_le
      rw [isMultiOptPessStep_iff] at hstep
      refine (ih (Nat.le_of_lt_succ hlt) (Nat.le_succ_of_le hk₂_le)).trans ?_
      rw [hstep.2.2.2.2]; exact Set.subset_union_left

/-- Before termination (`k < K`), at least one worst-case scenario `ξ_seq k x i` (`x ∈ R_seq k`)
is strictly new: `ξ_seq k x i ∈ U_seq (k + 1) \ U_seq k`. -/
theorem exists_mem_sdiff_of_lt (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {k : ℕ} (hk : k < K) :
    ∃ x ∈ R_seq k, ∃ i, ξ_seq k x i ∈ U_seq (k + 1) \ U_seq k := by
  have hrun' := isMultiOptPessRun_iff.mp hrun
  exact exists_mem_sdiff_of_step (hrun.subset_U k (Nat.le_succ_of_le hk.le))
    (hrun.nonempty k (Nat.le_succ_of_le hk.le))
    (hrun'.2.2.2.2.1 k hk.le) (hrun'.2.2.2.2.2.1 k hk)

/-- Strict cardinality growth `(U_seq k).ncard < (U_seq (k + 1)).ncard` for `k < K`. -/
theorem ncard_lt_of_lt [Finite ι] (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {k : ℕ} (hk : k < K) :
    (U_seq k).ncard < (U_seq (k + 1)).ncard := by
  obtain ⟨x, -, i, hmem_next, hnotMem⟩ := hrun.exists_mem_sdiff_of_lt hk
  have hsub : U_seq k ⊆ U_seq (k + 1) :=
    hrun.mono (Nat.le_succ k) (Nat.succ_le_succ hk.le)
  have hne : U_seq k ≠ U_seq (k + 1) := fun heq ↦ hnotMem (heq ▸ hmem_next)
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    (hrun.finite (k + 1) (Nat.succ_le_succ hk.le))

/-- Lower bound `U₀.ncard + k ≤ (U_seq k).ncard` for all `k ≤ K`. -/
theorem add_le_ncard [Finite ι] (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    ∀ k ≤ K, U₀.ncard + k ≤ (U_seq k).ncard := by
  intro k hk
  induction k with
  | zero => rw [(isMultiOptPessRun_iff.mp hrun).1, Nat.add_zero]
  | succ k ih =>
    have hk_lt : k < K := hk
    have hlt := hrun.ncard_lt_of_lt hk_lt
    have hk_le := ih hk_lt.le
    omega

/-- Strict cardinality growth of `U_seq k ∩ S` when every added scenario up to step `K` lies in
a finite set `S`. -/
theorem ncard_inter_lt_of_lt (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {S : Set Ξ} (hS_fin : S.Finite)
    (hξ_S : ∀ k < K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S)
    {k : ℕ} (hk : k < K) :
    (U_seq k ∩ S).ncard < (U_seq (k + 1) ∩ S).ncard := by
  obtain ⟨x, hxR, i, hmem_next, hnotMem⟩ := hrun.exists_mem_sdiff_of_lt hk
  have hsub : U_seq k ∩ S ⊆ U_seq (k + 1) ∩ S :=
    Set.inter_subset_inter_left S (hrun.mono (Nat.le_succ k) (Nat.succ_le_succ hk.le))
  have hmem_S : ξ_seq k x i ∈ U_seq (k + 1) ∩ S := ⟨hmem_next, hξ_S k hk x hxR i⟩
  have hnot_S : ξ_seq k x i ∉ U_seq k ∩ S := fun h ↦ hnotMem h.1
  have hne : U_seq k ∩ S ≠ U_seq (k + 1) ∩ S := fun heq ↦ hnot_S (heq ▸ hmem_S)
  exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    (hS_fin.subset Set.inter_subset_right)

/-- Lower bound `(U₀ ∩ S).ncard + k ≤ (U_seq k ∩ S).ncard` for `k ≤ K` when every added
scenario lies in a finite set `S`. -/
theorem add_le_ncard_inter (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    {S : Set Ξ} (hS_fin : S.Finite)
    (hξ_S : ∀ k < K, ∀ x ∈ R_seq k, ∀ i, ξ_seq k x i ∈ S) :
    ∀ k ≤ K, (U₀ ∩ S).ncard + k ≤ (U_seq k ∩ S).ncard := by
  intro k hk
  induction k with
  | zero => rw [(isMultiOptPessRun_iff.mp hrun).1, Nat.add_zero]
  | succ k ih =>
    have hk_lt : k < K := hk
    have hlt := hrun.ncard_inter_lt_of_lt hS_fin hξ_S hk_lt
    have hk_le := ih hk_lt.le
    omega

/-- Two-sided upper setless bounds at any iteration `k ≤ K` of `algo:OptPess-multiobjective`. -/
theorem bounds_kth_iteration (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    {k : ℕ} (hk : k ≤ K)
    (hdom_k : HasDominationProperty X (robustObj f (U_seq k)))
    (hdom : HasDominationProperty X (robustObj f U)) :
    UpperSetlessLe (robustObj f (U_seq k) '' paretoSet X (robustObj f (U_seq k)))
        (paretoFront X (robustObj f U)) ∧
      UpperSetlessLe (paretoFront X (robustObj f U))
        (robustObj f U '' paretoSet X (robustObj f (U_seq k))) :=
  lem_upperSetlessBounds (hrun.subset_U k (Nat.le_succ_of_le hk))
    (hrun.nonempty k (Nat.le_succ_of_le hk)) hbdd hdom_k hdom

end IsMultiOptPessRun

end Algorithm

/-! ### Correctness and iteration bounds (`lem:OptPess-multiobjective`) -/

section LemmaOptPess

/-- Correctness of `algo:OptPess-multiobjective` at termination (`\eqref{eq:helper3}`): under
`[Finite ι]`, upper boundedness of `f x · i` on `U`, domination properties for `P(U)` and
`P(U_seq K)`, and compactness of `robustObj f (U_seq K) '' X`, the returned `R_seq K` is an
extreme supported representative set for `P(U)` and `Y_seq K` equals
`extremeSupportedNondominatedSet (robustObj f U '' X)`. -/
theorem lem_optPessMultiobjective_correct {U_dec Ξ ι : Type*} [Finite ι]
    {X : Set U_dec} {U : Set Ξ} {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ}
    {U_seq : ℕ → Set Ξ} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → Ξ} {K : ℕ}
    (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hdom : HasDominationProperty X (robustObj f U))
    (hdomK : HasDominationProperty X (robustObj f (U_seq K)))
    (hYK_comp : IsCompact (robustObj f (U_seq K) '' X)) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) := by
  have hrun' := isMultiOptPessRun_iff.mp hrun
  have hstepK := isMultiOptPessStep_iff.mp (hrun'.2.2.2.2.1 K le_rfl)
  have hwc : ∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x := hrun'.2.2.2.2.2.2
  obtain ⟨hi, hii, hiii⟩ := thm_konvergenzaussage_verstaerkt_esn
    (hrun.subset_U K (Nat.le_succ K)) (hrun.nonempty K (Nat.le_succ K))
    hbdd hdom hdomK hYK_comp hstepK.1 hstepK.2.1 hwc
  have hY_eq : Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) := by
    rw [hstepK.2.2.1, ← hiii.image_eq]
    ext y
    constructor
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨x, hxR, (hwc x hxR).eq.symm⟩
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨x, hxR, (hwc x hxR).eq⟩
  exact ⟨hi, hii, hiii, hY_eq⟩

/-- Part (i) of Lemma `lem:OptPess-multiobjective`: when `U` is finite (and under the domination
and compactness hypotheses of `lem_optPessMultiobjective_correct`), any terminating run returns an
extreme supported representative set and image in at most `U.ncard` iterations (`K + 1 ≤ U.ncard`).
-/
theorem lem_optPessMultiobjective_finite {U_dec Ξ ι : Type*} [Finite ι]
    {X : Set U_dec} {U : Set Ξ} {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ}
    {U_seq : ℕ → Set Ξ} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → Ξ} {K : ℕ}
    (hU_fin : U.Finite)
    (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    (hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U))
    (hdom : HasDominationProperty X (robustObj f U))
    (hdomK : HasDominationProperty X (robustObj f (U_seq K)))
    (hYK_comp : IsCompact (robustObj f (U_seq K) '' X)) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) ∧
      K + 1 ≤ U.ncard := by
  have hcorr := lem_optPessMultiobjective_correct hrun hbdd hdom hdomK hYK_comp
  have hrun' := isMultiOptPessRun_iff.mp hrun
  have hpos : 1 ≤ U₀.ncard := (Set.ncard_pos hrun'.2.1).mpr hrun'.2.2.1
  have hcardK := hrun.add_le_ncard K le_rfl
  have hle_U : (U_seq K).ncard ≤ U.ncard :=
    Set.ncard_le_ncard (hrun.subset_U K (Nat.le_succ K)) hU_fin
  exact ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2, by omega⟩

/-- Sharp general iteration bound for Part (ii) of Lemma `lem:OptPess-multiobjective`: when
`(U.extremePoints ℝ).Finite`, any extreme-point run terminates in at most
`(U.extremePoints ℝ).ncard + 1` iterations (`K + 1 ≤ (U.extremePoints ℝ).ncard + 1`). -/
theorem lem_optPessMultiobjective_extreme_bound {U_dec E ι : Type*}
    [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → E} {K : ℕ}
    (hExt_fin : (U.extremePoints ℝ).Finite)
    (hrun : IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    K + 1 ≤ (U.extremePoints ℝ).ncard + 1 := by
  have hrun' := isMultiOptPessExtremeRun_iff.mp hrun
  have hcardK := hrun'.1.add_le_ncard_inter hExt_fin
    (fun k hk x hxR i ↦ hrun'.2 k hk.le x hxR i) K le_rfl
  have hle : (U_seq K ∩ U.extremePoints ℝ).ncard ≤ (U.extremePoints ℝ).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hExt_fin
  omega

/-- Refined iteration bound for Part (ii) of Lemma `lem:OptPess-multiobjective`: when `U₀` meets
`U.extremePoints ℝ`, any extreme-point run terminates in at most `(U.extremePoints ℝ).ncard`
iterations (`K + 1 ≤ (U.extremePoints ℝ).ncard`). -/
theorem lem_optPessMultiobjective_extreme_bound_of_inter_nonempty {U_dec E ι : Type*}
    [AddCommGroup E] [Module ℝ E]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → E} {K : ℕ}
    (hExt_fin : (U.extremePoints ℝ).Finite)
    (hU₀_ext : (U₀ ∩ U.extremePoints ℝ).Nonempty)
    (hrun : IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    K + 1 ≤ (U.extremePoints ℝ).ncard := by
  have hrun' := isMultiOptPessExtremeRun_iff.mp hrun
  have hpos : 1 ≤ (U₀ ∩ U.extremePoints ℝ).ncard :=
    (Set.ncard_pos (hExt_fin.subset Set.inter_subset_right)).mpr hU₀_ext
  have hcardK := hrun'.1.add_le_ncard_inter hExt_fin
    (fun k hk x hxR i ↦ hrun'.2 k hk.le x hxR i) K le_rfl
  have hle : (U_seq K ∩ U.extremePoints ℝ).ncard ≤ (U.extremePoints ℝ).ncard :=
    Set.ncard_le_ncard Set.inter_subset_right hExt_fin
  omega

/-- Part (ii) of Lemma `lem:OptPess-multiobjective` in the polytopal case: for a compact convex
polyhedron `U` with `f x · i` continuous on `U`, any extreme-point run returns an extreme
supported representative set and image in at most `(U.extremePoints ℝ).ncard + 1` iterations, and
in at most `(U.extremePoints ℝ).ncard` iterations when `(U₀ ∩ U.extremePoints ℝ).Nonempty`. -/
theorem lem_optPessMultiobjective_polytope {U_dec E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite ι]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → E} {K : ℕ}
    (hU : Convex.IsCompactPolyhedron U)
    (hcont : ∀ x ∈ X, ∀ i, ContinuousOn (fun ξ ↦ f x ξ i) U)
    (hrun : IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    (hdom : HasDominationProperty X (robustObj f U))
    (hdomK : HasDominationProperty X (robustObj f (U_seq K)))
    (hYK_comp : IsCompact (robustObj f (U_seq K) '' X)) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hU).2.extremePoints_finite
  have hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x hx i ↦
    hU.isCompact.bddAbove_image (hcont x hx i)
  have hcorr := lem_optPessMultiobjective_correct
    (isMultiOptPessExtremeRun_iff.mp hrun).1 hbdd hdom hdomK hYK_comp
  exact ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2,
    lem_optPessMultiobjective_extreme_bound hExt_fin hrun,
    fun hne ↦ lem_optPessMultiobjective_extreme_bound_of_inter_nonempty hExt_fin hne hrun⟩

/-- Part (ii) of Lemma `lem:OptPess-multiobjective` in the finite case with extreme-point
pessimization. -/
theorem lem_optPessMultiobjective_finite_extreme {U_dec E ι : Type*}
    [AddCommGroup E] [Module ℝ E] [Finite ι]
    {X : Set U_dec} {U : Set E} {f : U_dec → E → ι → ℝ} {U₀ : Set E}
    {U_seq : ℕ → Set E} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → E} {K : ℕ}
    (hU_fin : U.Finite)
    (hrun : IsMultiOptPessExtremeRun X U f U₀ U_seq R_seq Y_seq ξ_seq K)
    (hdom : HasDominationProperty X (robustObj f U))
    (hdomK : HasDominationProperty X (robustObj f (U_seq K)))
    (hYK_comp : IsCompact (robustObj f (U_seq K) '' X)) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite := hU_fin.subset extremePoints_subset
  have hbdd : ∀ x ∈ X, ∀ i, BddAbove ((fun ξ ↦ f x ξ i) '' U) := fun x _ i ↦
    (hU_fin.image _).bddAbove
  have hcorr := lem_optPessMultiobjective_correct
    (isMultiOptPessExtremeRun_iff.mp hrun).1 hbdd hdom hdomK hYK_comp
  exact ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2,
    lem_optPessMultiobjective_extreme_bound hExt_fin hrun,
    fun hne ↦ lem_optPessMultiobjective_extreme_bound_of_inter_nonempty hExt_fin hne hrun⟩

/-- Compact-continuous corollary of `lem_optPessMultiobjective_correct`: when `X` and `U` are
compact and `f` is jointly continuous on `X ×ˢ U`, upper boundedness, domination properties, and
compactness of `robustObj f (U_seq K) '' X` hold automatically. -/
theorem lem_optPessMultiobjective_of_isCompact {U_dec Ξ ι : Type*}
    [TopologicalSpace U_dec] [TopologicalSpace Ξ] [Finite ι]
    {X : Set U_dec} {U : Set Ξ} {f : U_dec → Ξ → ι → ℝ} {U₀ : Set Ξ}
    {U_seq : ℕ → Set Ξ} {R_seq : ℕ → Set U_dec} {Y_seq : ℕ → Set (ι → ℝ)}
    {ξ_seq : ℕ → U_dec → ι → Ξ} {K : ℕ}
    (hX_comp : IsCompact X) (hU_comp : IsCompact U)
    (hcont : ContinuousOn (fun p : U_dec × Ξ ↦ f p.1 p.2) (X ×ˢ U))
    (hrun : IsMultiOptPessRun X U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient X (robustObj f U) x) ∧
      (∀ x ∈ X,
        IsExtremeSupportedEfficient X (robustObj f U) x →
          IsExtremeSupportedEfficient X (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet X (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) := by
  have hrun' := isMultiOptPessRun_iff.mp hrun
  have hstepK := isMultiOptPessStep_iff.mp (hrun'.2.2.2.2.1 K le_rfl)
  have hsubK := hrun.subset_U K (Nat.le_succ K)
  have hneK := hrun.nonempty K (Nat.le_succ K)
  have hcompK : IsCompact (U_seq K) := (hrun.finite K (Nat.le_succ K)).isCompact
  have hhwc : ∀ x ∈ R_seq K, HasWorstCaseIncluded f (U_seq K) U x := hrun'.2.2.2.2.2.2
  obtain ⟨hi, hii, hiii⟩ := thm_konvergenzaussage_verstaerkt_esn_of_isCompact
    hsubK hneK hX_comp hcompK hU_comp hcont hstepK.1 hstepK.2.1 hhwc
  have hY_eq : Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' X) := by
    rw [hstepK.2.2.1, ← hiii.image_eq]
    ext y
    constructor
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨x, hxR, (hhwc x hxR).eq.symm⟩
    · rintro ⟨x, hxR, rfl⟩
      exact ⟨x, hxR, (hhwc x hxR).eq⟩
  exact ⟨hi, hii, hiii, hY_eq⟩

/-- `(BRO)` correctness corollary of `lem_optPessMultiobjective_correct`: for any `IsBRO P k U f`,
every terminating run of `algo:OptPess-multiobjective` returns an extreme supported representative
set and image for `BRO(U)` automatically. -/
theorem lem_optPessMultiobjective_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k U f)
    (hrun : IsMultiOptPessRun (broFeasibleSet P k) U f U₀ U_seq R_seq Y_seq ξ_seq K) :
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
  exact lem_optPessMultiobjective_of_isCompact hbro.isCompact_feasible hbro.isCompact_U hjoint hrun

/-- `(BRO)` extreme-point correctness and iteration-bound corollary of
`lem_optPessMultiobjective_correct`. -/
theorem lem_optPessMultiobjective_extreme_of_isBRO {n m : ℕ} {P : Set (Fin n → ℝ)} {k : ℕ}
    {U : Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → Fin 2 → ℝ}
    {U₀ : Set (Fin m → ℝ)} {U_seq : ℕ → Set (Fin m → ℝ)}
    {R_seq : ℕ → Set (Fin n → ℝ)} {Y_seq : ℕ → Set (Fin 2 → ℝ)}
    {ξ_seq : ℕ → (Fin n → ℝ) → Fin 2 → Fin m → ℝ} {K : ℕ}
    (hbro : IsBRO P k U f)
    (hrun : IsMultiOptPessExtremeRun (broFeasibleSet P k) U f U₀ U_seq R_seq Y_seq ξ_seq K) :
    (∀ x ∈ R_seq K, IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x) ∧
      (∀ x ∈ broFeasibleSet P k,
        IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f U) x →
          IsExtremeSupportedEfficient (broFeasibleSet P k) (robustObj f (U_seq K)) x) ∧
      IsExtremeSupportedRepresentativeSet (broFeasibleSet P k) (robustObj f U) (R_seq K) ∧
      Y_seq K = extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P k) ∧
      K + 1 ≤ (U.extremePoints ℝ).ncard + 1 ∧
      ((U₀ ∩ U.extremePoints ℝ).Nonempty → K + 1 ≤ (U.extremePoints ℝ).ncard) := by
  have hExt_fin : (U.extremePoints ℝ).Finite := by
    rcases (isBRO_iff.mp hbro).2.2.2 with ⟨hU_fin, -⟩ | ⟨hU_poly, -⟩
    · exact hU_fin.subset extremePoints_subset
    · exact (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
        hU_poly).2.extremePoints_finite
  have hcorr := lem_optPessMultiobjective_of_isBRO hbro (isMultiOptPessExtremeRun_iff.mp hrun).1
  exact ⟨hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2,
    lem_optPessMultiobjective_extreme_bound hExt_fin hrun,
    fun hne ↦ lem_optPessMultiobjective_extreme_bound_of_inter_nonempty hExt_fin hne hrun⟩

end LemmaOptPess

end Papers.arxiv_2311_01883
