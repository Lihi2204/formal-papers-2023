module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jezdimir Milosevic, Mathieu Dahan, Saurabh
   Amin, Henrik Sandberg, "Strategic Monitoring of Networked Systems with Heterogeneous Security
   Levels", arXiv:2304.04131, https://arxiv.org/abs/2304.04131v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04131.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Relaxed and Restricted Monitoring Formulations, Set Covers, and Set Packings

This module formalizes the relaxed and location-restricted optimization formulations together with
set covers, set packings, and harmonic vulnerability sums under standard Lean axioms for
Milosevic–Dahan–Amin–Sandberg (`arXiv:2304.04131v1`):

- **Relaxed and restricted formulations**: `unmonitoredMin`, `relaxedObj`, `relaxedValue`
  ($(\overline{\mathcal{M}})$, `\eqref{eq:Q}`), `restrictedObj`, `restrictedValue`
  ($(\mathcal{R}_C)$, `\eqref{eq:R}`), and attainment `exists_isMaxOn_restrictedObj`.
- **Set covers, set packings, and full-coverage regime**: `IsSetCover`, `minSetCoverCard` ($n^*$),
  `IsSetPacking`, `maxSetPackingCard` ($m^*$), weak packing-cover duality
  `maxSetPackingCard_le_minSetCoverCard`, `harmonicWeightSum` ($S_T$), and full-coverage
  optimality `monitoringValue_eq_one_of_minSetCoverCard_le` when $r \ge n^*$.

## Main declarations

- `Papers.arxiv_2304_04131.unmonitoredMin`, `relaxedObj`, `relaxedValue`, `restrictedObj`,
  `restrictedValue`, `exists_isMaxOn_restrictedObj`.
- `Papers.arxiv_2304_04131.IsSetCover`, `minSetCoverCard`, `IsSetPacking`, `maxSetPackingCard`,
  `maxSetPackingCard_le_minSetCoverCard`, `harmonicWeightSum`,
  `monitoringValue_eq_one_of_minSetCoverCard_le`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 3.1 (lines 400–417): `harmonicWeightSum`, `IsSetCover`,
  `minSetCoverCard`, `monitoringValue_eq_one_of_minSetCoverCard_le`, `IsSetPacking`,
  `maxSetPackingCard`.
- `TCNS_Manuscript.tex` Section 3.2 (`\eqref{eq:Q}`, `\eqref{eq:R}`, lines 439–462):
  `unmonitoredMin`, `relaxedObj`, `relaxedValue`, `restrictedObj`, `restrictedValue`,
  `exists_isMaxOn_restrictedObj`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_04131

section UnmonitoredAndRelaxed

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰]

/-- Lowest security level $\min_{u \notin U_C} \varphi_u$ among components not monitored by $C$,
returning $1$ when $U_C = \mathcal{U}$. -/
noncomputable def unmonitoredMin (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (C : Finset 𝒳) : ℝ :=
  if h : (Finset.univ \ monitoredSet U C).Nonempty then
    (Finset.univ \ monitoredSet U C).inf' h φ
  else 1

lemma unmonitoredMin_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (C : Finset 𝒳) :
    unmonitoredMin U φ C =
      if h : (Finset.univ \ monitoredSet U C).Nonempty then
        (Finset.univ \ monitoredSet U C).inf' h φ
      else 1 := by
  rfl

lemma unmonitoredMin_of_nonempty {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳}
    (h : (Finset.univ \ monitoredSet U C).Nonempty) :
    unmonitoredMin U φ C = (Finset.univ \ monitoredSet U C).inf' h φ := by
  simp [unmonitoredMin, h]

lemma unmonitoredMin_le_of_not_mem {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳} {u : 𝒰}
    (hu : u ∉ monitoredSet U C) :
    unmonitoredMin U φ C ≤ φ u := by
  have hmem : u ∈ Finset.univ \ monitoredSet U C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩
  rw [unmonitoredMin_of_nonempty ⟨u, hmem⟩]
  exact Finset.inf'_le φ hmem

lemma unmonitoredMin_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    (C : Finset 𝒳) :
    unmonitoredMin U φ C ≤ 1 := by
  by_cases h : (Finset.univ \ monitoredSet U C).Nonempty
  · obtain ⟨u, hu⟩ := h
    exact (unmonitoredMin_le_of_not_mem (Finset.mem_sdiff.mp hu).2).trans (hφ1 u)
  · simp [unmonitoredMin, h]

lemma unmonitoredMin_mono {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    {C D : Finset 𝒳} (hCD : C ⊆ D) :
    unmonitoredMin U φ C ≤ unmonitoredMin U φ D := by
  by_cases hD : (Finset.univ \ monitoredSet U D).Nonempty
  · rw [unmonitoredMin_of_nonempty hD, Finset.le_inf'_iff]
    intro u huD
    have huC : u ∉ monitoredSet U C :=
      fun hm ↦ (Finset.mem_sdiff.mp huD).2 (monitoredSet_mono hCD hm)
    exact unmonitoredMin_le_of_not_mem huC
  · have heq : unmonitoredMin U φ D = 1 := by simp [unmonitoredMin, hD]
    rw [heq]
    exact unmonitoredMin_le_one hφ1 C

lemma le_unmonitoredMin_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳} {c : ℝ}
    (hc : c ≤ 1) :
    c ≤ unmonitoredMin U φ C ↔ ∀ u : 𝒰, u ∉ monitoredSet U C → c ≤ φ u := by
  by_cases h : (Finset.univ \ monitoredSet U C).Nonempty
  · rw [unmonitoredMin_of_nonempty h, Finset.le_inf'_iff]
    simp
  · simp only [unmonitoredMin, h, ↓reduceDIte]
    refine ⟨fun _ u hu ↦ absurd ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩ h, fun _ ↦ hc⟩

variable [Fintype 𝒳] [DecidableEq 𝒳]

/-- Objective of the relaxed monitoring problem $(\overline{\mathcal{M}})$. -/
noncomputable def relaxedObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) : ℝ :=
  min (if h : (nodeBasis σ).Nonempty then
      (nodeBasis σ).inf' h (expectedLocPostSecurity U φ σ)
    else 1)
    (unmonitoredMin U φ (nodeBasis σ))

lemma relaxedObj_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    relaxedObj U φ r = fun σ ↦
      min (if h : (nodeBasis σ).Nonempty then
          (nodeBasis σ).inf' h (expectedLocPostSecurity U φ σ)
        else 1)
        (unmonitoredMin U φ (nodeBasis σ)) := by
  rfl

lemma relaxedObj_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    relaxedObj U φ r σ ≤ 1 :=
  (min_le_right _ _).trans (unmonitoredMin_le_one hφ1 (nodeBasis σ))

lemma bddAbove_relaxedObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    BddAbove (relaxedObj U φ r '' Set.univ) := by
  let M : ℝ := max 1 (∑ u : 𝒰, |φ u|)
  refine ⟨M, ?_⟩
  rintro _ ⟨σ, -, rfl⟩
  by_cases h : (Finset.univ \ monitoredSet U (nodeBasis σ)).Nonempty
  · obtain ⟨u, hu⟩ := h
    have h1 : unmonitoredMin U φ (nodeBasis σ) ≤ φ u :=
      unmonitoredMin_le_of_not_mem (Finset.mem_sdiff.mp hu).2
    have h2 : φ u ≤ ∑ v : 𝒰, |φ v| :=
      (le_abs_self (φ u)).trans
        (Finset.single_le_sum (fun v _ ↦ abs_nonneg (φ v)) (Finset.mem_univ u))
    exact (min_le_right _ _).trans (h1.trans (h2.trans (le_max_right _ _)))
  · have hunm : unmonitoredMin U φ (nodeBasis σ) = 1 := by simp [unmonitoredMin, h]
    exact (min_le_right _ _).trans (hunm ▸ le_max_left _ _)

/-- Optimal value $z^*_{(\overline{\mathcal{M}})}$ of the relaxed problem
$(\overline{\mathcal{M}})$. -/
noncomputable def relaxedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ :=
  sSup (relaxedObj U φ r '' Set.univ)

lemma relaxedValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    relaxedValue U φ r = sSup (relaxedObj U φ r '' Set.univ) := by
  rfl

lemma relaxedObj_le_relaxedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    relaxedObj U φ r σ ≤ relaxedValue U φ r :=
  le_csSup (bddAbove_relaxedObj U φ r) ⟨σ, Set.mem_univ σ, rfl⟩

lemma relaxedValue_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    relaxedValue U φ r ≤ 1 := by
  refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
  rintro _ ⟨σ, -, rfl⟩
  exact relaxedObj_le_one hφ1 r σ

end UnmonitoredAndRelaxed

section RestrictedProblem

variable {𝒰 𝒳 : Type*} [Fintype 𝒳] [DecidableEq 𝒳]

/-- Objective of the location-restricted monitoring problem $(\mathcal{R}_C)$. -/
noncomputable def restrictedObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) : ℝ :=
  if h : C.Nonempty then C.inf' h (expectedLocPostSecurity U φ σ) else 1

lemma restrictedObj_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    restrictedObj U φ r C = fun σ ↦
      if h : C.Nonempty then C.inf' h (expectedLocPostSecurity U φ σ) else 1 := by
  rfl

@[simp]
lemma restrictedObj_of_nonempty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) {C : Finset 𝒳}
    (h : C.Nonempty) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r C σ = C.inf' h (expectedLocPostSecurity U φ σ) := by
  simp [restrictedObj, h]

@[simp]
lemma restrictedObj_empty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r ∅ σ = 1 := by
  simp [restrictedObj]

lemma relaxedObj_eq_min_restrictedObj [Fintype 𝒰] [DecidableEq 𝒰]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    relaxedObj U φ r σ =
      min (restrictedObj U φ r (nodeBasis σ) σ) (unmonitoredMin U φ (nodeBasis σ)) := by
  rfl

lemma restrictedObj_le_expectedLocPostSecurity {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {C : Finset 𝒳} {x : 𝒳} (hx : x ∈ C) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r C σ ≤ expectedLocPostSecurity U φ σ x := by
  rw [restrictedObj_of_nonempty _ _ _ ⟨x, hx⟩]
  exact Finset.inf'_le _ hx

lemma le_restrictedObj_iff {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {C : Finset 𝒳}
    (hC : C.Nonempty) {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} {c : ℝ} :
    c ≤ restrictedObj U φ r C σ ↔ ∀ x ∈ C, c ≤ expectedLocPostSecurity U φ σ x := by
  rw [restrictedObj_of_nonempty _ _ _ hC, Finset.le_inf'_iff]

lemma restrictedObj_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ)
    (C : Finset 𝒳) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r C σ ≤ 1 := by
  by_cases h : C.Nonempty
  · obtain ⟨x, hx⟩ := h
    exact (restrictedObj_le_expectedLocPostSecurity hx σ).trans
      (expectedLocPostSecurity_le_one hφ1 σ x)
  · simp [restrictedObj, h]

lemma restrictedObj_map_restrictAction (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r C (σ.map (restrictAction C)) = restrictedObj U φ r C σ := by
  by_cases h : C.Nonempty
  · rw [restrictedObj_of_nonempty _ _ _ h, restrictedObj_of_nonempty _ _ _ h]
    refine Finset.inf'_congr h rfl fun x hx ↦ ?_
    rw [expectedLocPostSecurity_eq, expectedLocPostSecurity_eq, marginalProb_map_restrictAction]
    simp [hx]
  · simp [restrictedObj, h]

lemma continuous_restrictedObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    Continuous (restrictedObj U φ r C) := by
  by_cases h : C.Nonempty
  · have heq : restrictedObj U φ r C = fun σ ↦ C.inf' h (expectedLocPostSecurity U φ σ) := by
      ext σ; simp [restrictedObj, h]
    rw [heq]
    exact continuous_finset_inf' (fun x σ ↦ expectedLocPostSecurity U φ σ x)
      (fun x ↦ continuous_expectedLocPostSecurity U φ r x) C h
  · have heq : restrictedObj U φ r C = fun _ ↦ (1 : ℝ) := by
      ext σ; simp [restrictedObj, h]
    rw [heq]
    exact continuous_const

/-- Optimal value $z^*_{(\mathcal{R}_C)}$ of the restricted problem $(\mathcal{R}_C)$. -/
noncomputable def restrictedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) : ℝ :=
  sSup (restrictedObj U φ r C '' Set.univ)

lemma restrictedValue_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    restrictedValue U φ r C = sSup (restrictedObj U φ r C '' Set.univ) := by
  rfl

/-- Compactness ensures attainment of `restrictedValue U φ r C`. -/
theorem exists_isMaxOn_restrictedObj (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      IsMaxOn (restrictedObj U φ r C) Set.univ σ ∧
        restrictedObj U φ r C σ = restrictedValue U φ r C := by
  obtain ⟨σ, _, hmax⟩ :=
    isCompact_univ.exists_isMaxOn
      (Set.univ_nonempty : (Set.univ : Set (Convexity.StdSimplex ℝ (Action 𝒳 r))).Nonempty)
      (continuous_restrictedObj U φ r C).continuousOn
  have heq : restrictedObj U φ r C σ = restrictedValue U φ r C := by
    refine le_antisymm ?_ ?_
    · refine le_csSup ?_ ⟨σ, Set.mem_univ σ, rfl⟩
      exact ⟨restrictedObj U φ r C σ, by rintro _ ⟨σ', -, rfl⟩; exact hmax (Set.mem_univ σ')⟩
    · refine csSup_le (Set.Nonempty.image _ Set.univ_nonempty) ?_
      rintro _ ⟨σ', -, rfl⟩
      exact hmax (Set.mem_univ σ')
  exact ⟨σ, hmax, heq⟩

lemma restrictedObj_le_restrictedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    restrictedObj U φ r C σ ≤ restrictedValue U φ r C := by
  obtain ⟨σ', hmax, heq⟩ := exists_isMaxOn_restrictedObj U φ r C
  rw [← heq]
  exact hmax (Set.mem_univ σ)

@[simp]
lemma restrictedValue_empty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    restrictedValue U φ r ∅ = 1 := by
  obtain ⟨σ, _, heq⟩ := exists_isMaxOn_restrictedObj U φ r ∅
  rw [← heq, restrictedObj_empty]

lemma restrictedValue_le_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ)
    (C : Finset 𝒳) :
    restrictedValue U φ r C ≤ 1 := by
  obtain ⟨σ, _, heq⟩ := exists_isMaxOn_restrictedObj U φ r C
  rw [← heq]
  exact restrictedObj_le_one hφ1 r C σ

lemma restrictedValue_eq_one_of_card_le (U : 𝒳 → Finset 𝒰) {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {C : Finset 𝒳} (hCr : C.card ≤ r) :
    restrictedValue U φ r C = 1 := by
  refine le_antisymm (restrictedValue_le_one hφ1 r C) ?_
  let Cact : Action 𝒳 r := ⟨C, hCr⟩
  refine le_trans ?_
    (restrictedObj_le_restrictedValue U φ r C (Convexity.StdSimplex.single Cact))
  by_cases hC : C.Nonempty
  · rw [le_restrictedObj_iff hC]
    intro x hx
    rw [expectedLocPostSecurity_eq, marginalProb_single]
    simp [Cact, hx]
  · simp [restrictedObj, hC]

end RestrictedProblem

section SetCoversAndPackings

variable {𝒰 𝒳 : Type*}

/-- A subset of locations $C \subseteq \mathcal{X}$ is a *set cover* if $U_C = \mathcal{U}$. -/
def IsSetCover [Fintype 𝒰] [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) (C : Finset 𝒳) : Prop :=
  monitoredSet U C = Finset.univ

lemma isSetCover_def [Fintype 𝒰] [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) (C : Finset 𝒳) :
    IsSetCover U C = (monitoredSet U C = Finset.univ) := by
  rfl

lemma isSetCover_iff [Fintype 𝒰] [DecidableEq 𝒰] {U : 𝒳 → Finset 𝒰} {C : Finset 𝒳} :
    IsSetCover U C ↔ ∀ u : 𝒰, ∃ x ∈ C, u ∈ U x := by
  rw [isSetCover_def, Finset.eq_univ_iff_forall]
  simp only [mem_monitoredSet_iff]

lemma unmonitoredMin_of_isSetCover [Fintype 𝒰] [DecidableEq 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳} (hC : IsSetCover U C) :
    unmonitoredMin U φ C = 1 := by
  rw [isSetCover_def] at hC
  simp [unmonitoredMin, hC]

lemma isSetCover_univ [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] {U : 𝒳 → Finset 𝒰}
    (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    IsSetCover U Finset.univ :=
  isSetCover_iff.mpr fun u ↦ by rcases hUcov u with ⟨x, hx⟩; exact ⟨x, Finset.mem_univ x, hx⟩

/-- Minimum set cover cardinality $n^*$. Returns $0$ if no set cover exists. -/
noncomputable def minSetCoverCard [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    (U : 𝒳 → Finset 𝒰) : ℕ := by
  classical
  let S := Finset.univ.filter fun C : Finset 𝒳 ↦ IsSetCover U C
  exact if h : S.Nonempty then S.inf' h Finset.card else 0

lemma exists_isSetCover_card_eq_minSetCoverCard [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    ∃ C : Finset 𝒳, IsSetCover U C ∧ C.card = minSetCoverCard U := by
  classical
  let S := Finset.univ.filter fun C : Finset 𝒳 ↦ IsSetCover U C
  have hSne : S.Nonempty := ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isSetCover_univ hUcov⟩⟩
  obtain ⟨C, hCS, hCmin⟩ := Finset.exists_mem_eq_inf' hSne Finset.card
  refine ⟨C, (Finset.mem_filter.mp hCS).2, ?_⟩
  simp [minSetCoverCard, S, hSne, hCmin]

lemma minSetCoverCard_le_of_isSetCover [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} {C : Finset 𝒳} (hC : IsSetCover U C) :
    minSetCoverCard U ≤ C.card := by
  classical
  let S := Finset.univ.filter fun D : Finset 𝒳 ↦ IsSetCover U D
  have hCS : C ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩
  have hSne : S.Nonempty := ⟨C, hCS⟩
  have heq : minSetCoverCard U = S.inf' hSne Finset.card := by
    simp [minSetCoverCard, S, hSne]
  rw [heq]
  exact Finset.inf'_le Finset.card hCS

lemma minSetCoverCard_le_card_univ [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    minSetCoverCard U ≤ Fintype.card 𝒳 := by
  simpa using minSetCoverCard_le_of_isSetCover (isSetCover_univ hUcov)

lemma minSetCoverCard_pos [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [Nonempty 𝒰]
    {U : 𝒳 → Finset 𝒰} (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    0 < minSetCoverCard U := by
  obtain ⟨C, hC, hcard⟩ := exists_isSetCover_card_eq_minSetCoverCard hUcov
  rw [← hcard, Finset.card_pos]
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hC
  obtain ⟨u⟩ := ‹Nonempty 𝒰›
  have := (isSetCover_iff.mp hC) u
  simp at this

/-- A subset of components $T \subseteq \mathcal{U}$ is a *set packing* if $|T \cap U_x| \le 1$
for every sensor location $x \in \mathcal{X}$. -/
def IsSetPacking [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) (T : Finset 𝒰) : Prop :=
  ∀ x : 𝒳, (T ∩ U x).card ≤ 1

lemma isSetPacking_def [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) (T : Finset 𝒰) :
    IsSetPacking U T = (∀ x : 𝒳, (T ∩ U x).card ≤ 1) := by
  rfl

lemma isSetPacking_empty [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) : IsSetPacking U ∅ := by
  intro x; simp

lemma isSetPacking_singleton [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) (u : 𝒰) :
    IsSetPacking U {u} := by
  intro x
  exact (Finset.card_le_card Finset.inter_subset_left).trans (by simp)

lemma IsSetPacking.subset [DecidableEq 𝒰] {U : 𝒳 → Finset 𝒰} {T₁ T₂ : Finset 𝒰}
    (h12 : T₁ ⊆ T₂) (hT₂ : IsSetPacking U T₂) : IsSetPacking U T₁ := by
  intro x
  exact (Finset.card_le_card (Finset.inter_subset_inter_right h12)).trans (hT₂ x)

lemma IsSetPacking.card_inter_le_card [DecidableEq 𝒰] {U : 𝒳 → Finset 𝒰} {T : Finset 𝒰}
    (hT : IsSetPacking U T) (X : Finset 𝒳) :
    (T ∩ monitoredSet U X).card ≤ X.card := by
  calc
    (T ∩ monitoredSet U X).card = (X.biUnion fun x ↦ T ∩ U x).card := by
      congr 1; ext u; simp [mem_monitoredSet_iff, and_left_comm]
    _ ≤ ∑ x ∈ X, (T ∩ U x).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ X, 1 := Finset.sum_le_sum fun x _ ↦ hT x
    _ = X.card := by simp

/-- Maximum set packing cardinality $m^*$. -/
noncomputable def maxSetPackingCard [Fintype 𝒰] [DecidableEq 𝒰] (U : 𝒳 → Finset 𝒰) : ℕ := by
  classical
  exact (Finset.univ.filter fun T : Finset 𝒰 ↦ IsSetPacking U T).sup Finset.card

lemma exists_isSetPacking_card_eq_maxSetPackingCard [Fintype 𝒰] [DecidableEq 𝒰]
    (U : 𝒳 → Finset 𝒰) :
    ∃ T : Finset 𝒰, IsSetPacking U T ∧ T.card = maxSetPackingCard U := by
  classical
  let P := Finset.univ.filter fun T : Finset 𝒰 ↦ IsSetPacking U T
  have hPne : P.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, isSetPacking_empty U⟩⟩
  obtain ⟨T, hTP, hTmax⟩ := Finset.exists_mem_eq_sup' hPne Finset.card
  refine ⟨T, (Finset.mem_filter.mp hTP).2, ?_⟩
  rw [maxSetPackingCard, ← Finset.sup'_eq_sup hPne]
  exact hTmax.symm

lemma card_le_maxSetPackingCard [Fintype 𝒰] [DecidableEq 𝒰]
    {U : 𝒳 → Finset 𝒰} {T : Finset 𝒰} (hT : IsSetPacking U T) :
    T.card ≤ maxSetPackingCard U := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩)

lemma maxSetPackingCard_pos [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]
    (U : 𝒳 → Finset 𝒰) :
    0 < maxSetPackingCard U := by
  obtain ⟨u⟩ := ‹Nonempty 𝒰›
  have h1 : ({u} : Finset 𝒰).card ≤ maxSetPackingCard U :=
    card_le_maxSetPackingCard (isSetPacking_singleton U u)
  simp only [Finset.card_singleton] at h1
  omega

/-- Weak packing-cover inequality $m^* \le n^*$: every set packing has cardinality at most every
set cover. -/
theorem maxSetPackingCard_le_minSetCoverCard [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    maxSetPackingCard U ≤ minSetCoverCard U := by
  obtain ⟨T, hT, hTcard⟩ := exists_isSetPacking_card_eq_maxSetPackingCard U
  obtain ⟨C, hC, hCcard⟩ := exists_isSetCover_card_eq_minSetCoverCard hUcov
  rw [← hTcard, ← hCcard]
  have hTC : T ∩ monitoredSet U C = T := by
    have hcov : monitoredSet U C = Finset.univ := isSetCover_def U C ▸ hC
    rw [hcov, Finset.inter_univ]
  simpa [hTC] using hT.card_inter_le_card C

/-- Harmonic vulnerability sum $S_T = \sum_{u \in T} (1 - \varphi_u)^{-1}$. -/
noncomputable def harmonicWeightSum (φ : 𝒰 → ℝ) (T : Finset 𝒰) : ℝ :=
  ∑ u ∈ T, (1 - φ u)⁻¹

lemma harmonicWeightSum_def (φ : 𝒰 → ℝ) (T : Finset 𝒰) :
    harmonicWeightSum φ T = ∑ u ∈ T, (1 - φ u)⁻¹ := by
  rfl

@[simp]
lemma harmonicWeightSum_empty (φ : 𝒰 → ℝ) : harmonicWeightSum φ ∅ = 0 := by
  simp [harmonicWeightSum]

lemma harmonicWeightSum_pos {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) {T : Finset 𝒰} (hT : T.Nonempty) :
    0 < harmonicWeightSum φ T := by
  rw [harmonicWeightSum_def]
  exact Finset.sum_pos (fun u _ ↦ inv_pos.mpr (sub_pos.mpr (hφlt u))) hT

/-- If the sensor budget $r$ is at least the minimum set cover size $n^*$, placing sensors on a
minimum set cover secures every component and achieves optimal monitoring value $1$. -/
theorem monitoringValue_eq_one_of_minSetCoverCard_le [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (hr : minSetCoverCard U ≤ r) :
    monitoringValue U φ r = 1 := by
  refine le_antisymm (monitoringValue_le_one hφ1 r) ?_
  obtain ⟨C, hCcover, hCcard⟩ := exists_isSetCover_card_eq_minSetCoverCard hUcov
  have hC_le : C.card ≤ r := hCcard.symm ▸ hr
  let Cact : Action 𝒳 r := ⟨C, hC_le⟩
  refine le_trans ?_ (monitoringObj_le_monitoringValue U φ r (Convexity.StdSimplex.single Cact))
  by_cases hUne : (Finset.univ : Finset 𝒰).Nonempty
  · obtain ⟨u₀, _⟩ := hUne
    have _ : Nonempty 𝒰 := ⟨u₀⟩
    rw [le_monitoringObj_iff]
    intro u
    rw [expectedPostSecurity_single, postSecurity_apply]
    have huC : u ∈ monitoredSet U Cact.1 := by
      have h : monitoredSet U C = Finset.univ := isSetCover_def U C ▸ hCcover
      rw [show Cact.1 = C from rfl, h]
      exact Finset.mem_univ u
    simp [huC]
  · rw [monitoringObj_def]
    simp [hUne]

end SetCoversAndPackings

end Papers.arxiv_2304_04131
