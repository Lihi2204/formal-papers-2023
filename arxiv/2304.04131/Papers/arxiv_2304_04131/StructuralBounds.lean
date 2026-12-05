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

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2304_04131.RelaxedFormulation

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structural Analysis and Bounds for Strategic Network Monitoring

This module formalizes the subset decomposition of the relaxed network monitoring problem,
the closed-form solution of the location-restricted problem via critical location counts and
harmonic sums, and the primal-dual lower and set-packing upper bounds on the optimal
monitoring value under standard Lean axioms for Milosevic–Dahan–Amin–Sandberg
(`arXiv:2304.04131v1`).

## Main declarations

- `Papers.arxiv_2304_04131.relaxedValue_eq_sup_min_restrictedValue`,
  `exists_isMaxOn_relaxedObj`.
- `Papers.arxiv_2304_04131.monotone_locCriticality_unique`, `exists_monotone_equiv_finset`,
  `sortedLocCriticality`, `criticalCount`, `criticalHarmonicSum`, `criticalMarginal`,
  `IsCriticalMarginal`, `exists_isCriticalMarginal`, `restrictedValue_eq_of_lt_card`,
  `isMaxOn_restrictedObj_of_criticalMarginal`.
- `Papers.arxiv_2304_04131.packingUpperBound`, `monitoringValue_le_of_isSetPacking`,
  `monitoringValue_le_packingUpperBound`, `relaxedValue_le_monitoringValue`,
  `relaxedValue_eq_sup_criticalBound`, `monitoringValue_bounds`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 3.2 (`\label{lem:Angle}`, `\eqref{eq:Q}`, `\eqref{eq:R}`,
  lines 449–462, 1512–1526): `relaxedObj_le_min_restrictedValue`,
  `min_restrictedValue_le_relaxedObj_map_restrictAction`,
  `relaxedValue_eq_sup_min_restrictedValue`, `exists_isMaxOn_relaxedObj`.
- `TCNS_Manuscript.tex` Section 3.2 (`\label{prop:bounds}`, `\eqref{sigma_marg}`,
  lines 488–533, 1532–1621): `criticalCount`, `criticalHarmonicSum`, `criticalMarginal`,
  `IsCriticalMarginal`, `exists_isCriticalMarginal`, `restrictedValue_eq_of_lt_card`,
  `isMaxOn_restrictedObj_of_criticalMarginal`, `relaxedValue_le_monitoringValue`,
  `relaxedValue_eq_sup_criticalBound`, `monitoringValue_le_of_isSetPacking`,
  `packingUpperBound`, `monitoringValue_le_packingUpperBound`, `monitoringValue_bounds`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_04131

section SubsetDecomposition

variable {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳]

/-- Every mixed strategy achieves relaxed objective at most the minimum of the restricted
optimal value on its node basis and the lowest unmonitored security level outside it. -/
theorem relaxedObj_le_min_restrictedValue (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    relaxedObj U φ r σ ≤
      min (restrictedValue U φ r (nodeBasis σ)) (unmonitoredMin U φ (nodeBasis σ)) :=
  (relaxedObj_eq_min_restrictedObj U φ r σ).trans_le
    (min_le_min_right _ (restrictedObj_le_restrictedValue U φ r (nodeBasis σ) σ))

/-- Restricting an optimal mixed strategy of the location-restricted problem on $C$ to
placements within $C$ achieves relaxed objective at least the minimum of the restricted optimal
value on $C$ and $\min_{u \notin U_C} \varphi_u$. -/
theorem min_restrictedValue_le_relaxedObj_map_restrictAction
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} (C : Finset 𝒳)
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)}
    (hopt : restrictedObj U φ r C σ = restrictedValue U φ r C) :
    min (restrictedValue U φ r C) (unmonitoredMin U φ C) ≤
      relaxedObj U φ r (σ.map (restrictAction C)) := by
  set σ' := σ.map (restrictAction C)
  have hsub : nodeBasis σ' ⊆ C := nodeBasis_map_restrictAction_subset C σ
  have hopt' := (restrictedObj_map_restrictAction U φ r C σ).trans hopt
  rw [relaxedObj_eq_min_restrictedObj]
  refine le_min ((min_le_left _ _).trans ?_) ?_
  · by_cases hB : (nodeBasis σ').Nonempty
    · exact (le_restrictedObj_iff hB).mpr fun x hx ↦
        hopt' ▸ restrictedObj_le_expectedLocPostSecurity (hsub hx) σ'
    · have h1 : restrictedObj U φ r (nodeBasis σ') σ' = 1 := by
        rw [restrictedObj_def]; simp [hB]
      exact h1 ▸ restrictedValue_le_one hφ1 r C
  · rw [le_unmonitoredMin_iff ((min_le_right _ _).trans (unmonitoredMin_le_one hφ1 C))]
    intro u' hu'
    by_cases hu'C : u' ∈ monitoredSet U C
    · rcases mem_monitoredSet_iff.mp hu'C with ⟨x', hx'C, hu'x'⟩
      have hx'not : x' ∉ nodeBasis σ' :=
        fun hx'B ↦ hu' (mem_monitoredSet_iff.mpr ⟨x', hx'B, hu'x'⟩)
      have h1 : restrictedValue U φ r C ≤ expectedLocPostSecurity U φ σ' x' :=
        hopt' ▸ restrictedObj_le_expectedLocPostSecurity hx'C σ'
      have h2 := expectedLocPostSecurity_eq_locCriticality_of_not_mem_nodeBasis U φ hx'not
      exact (min_le_left _ _).trans ((h1.trans_eq h2).trans (locCriticality_le hu'x'))
    · exact (min_le_right _ _).trans (unmonitoredMin_le_of_not_mem hu'C)

/-- Subset decomposition of the relaxed monitoring value into the maximum over subsets
$C \subseteq \mathcal{X}$ of the minimum of the restricted optimal value on $C$ and
$\min_{u \notin U_C} \varphi_u$. -/
theorem relaxedValue_eq_sup_min_restrictedValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    relaxedValue U φ r =
      (Finset.univ : Finset (Finset 𝒳)).sup' Finset.univ_nonempty
        (fun C ↦ min (restrictedValue U φ r C) (unmonitoredMin U φ C)) := by
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty _ fun C _ ↦ ?_)
  · rw [relaxedValue_def]
    refine csSup_le ((Set.univ_nonempty (α := Convexity.StdSimplex ℝ (Action 𝒳 r))).image _)
      fun _ ⟨σ, _, hσ⟩ ↦ hσ ▸ ?_
    exact (relaxedObj_le_min_restrictedValue U φ r σ).trans
      (Finset.le_sup' (fun C ↦ min (restrictedValue U φ r C) (unmonitoredMin U φ C))
        (Finset.mem_univ (nodeBasis σ)))
  · obtain ⟨σ, _, hopt⟩ := exists_isMaxOn_restrictedObj U φ r C
    exact (min_restrictedValue_le_relaxedObj_map_restrictAction hφ1 C hopt).trans
      (relaxedObj_le_relaxedValue U φ r _)

/-- Attainment of the optimal relaxed monitoring value by a mixed strategy on `Action 𝒳 r`. -/
theorem exists_isMaxOn_relaxedObj {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) (r : ℕ) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      IsMaxOn (relaxedObj U φ r) Set.univ σ ∧ relaxedObj U φ r σ = relaxedValue U φ r := by
  obtain ⟨C, _, hCmax⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Finset 𝒳))
    (fun C ↦ min (restrictedValue U φ r C) (unmonitoredMin U φ C))
  obtain ⟨σ, _, hopt⟩ := exists_isMaxOn_restrictedObj U φ r C
  let σ' := σ.map (restrictAction C)
  have heq : relaxedObj U φ r σ' = relaxedValue U φ r :=
    le_antisymm (relaxedObj_le_relaxedValue U φ r σ')
      ((relaxedValue_eq_sup_min_restrictedValue hφ1 r).trans hCmax ▸
        min_restrictedValue_le_relaxedObj_map_restrictAction hφ1 C hopt)
  exact ⟨σ', fun τ _ ↦ heq.symm ▸ relaxedObj_le_relaxedValue U φ r τ, heq⟩

end SubsetDecomposition

section CriticalLocationsAndRestrictedOptimum

variable {𝒰 𝒳 : Type*}

/-- Any two enumerations of $C$ in nondecreasing order of `locCriticality U φ` induce identical
criticality tuples. -/
theorem monotone_locCriticality_unique {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳} {n : ℕ}
    {e₁ e₂ : Fin n ≃ ↥C} (h₁ : Monotone (fun i ↦ locCriticality U φ (e₁ i).1))
    (h₂ : Monotone (fun i ↦ locCriticality U φ (e₂ i).1)) :
    (fun i ↦ locCriticality U φ (e₁ i).1) = (fun i ↦ locCriticality U φ (e₂ i).1) := by
  let f : Fin n → ℝ := fun i ↦ locCriticality U φ (e₁ i).1
  have hcomp : f ∘ (e₂.trans e₁.symm) = fun i ↦ locCriticality U φ (e₂ i).1 := by
    ext i; simp [f]
  have huniq := Tuple.unique_monotone (f := f) (σ := Equiv.refl (Fin n)) (τ := e₂.trans e₁.symm)
    (by simpa [f] using h₁) (by rwa [hcomp])
  exact (show f = f ∘ Equiv.refl (Fin n) from rfl).trans (huniq.trans hcomp)

/-- Every finite subset $C \subseteq \mathcal{X}$ admits an enumeration in nondecreasing order
of `locCriticality U φ`. -/
theorem exists_monotone_equiv_finset (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (C : Finset 𝒳) :
    ∃ e : Fin C.card ≃ ↥C, Monotone (fun i ↦ locCriticality U φ (e i).1) := by
  let e₀ : Fin C.card ≃ ↥C := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let f₀ : Fin C.card → ℝ := fun i ↦ locCriticality U φ (e₀ i).1
  exact ⟨(Tuple.sort f₀).trans e₀, Tuple.monotone_sort f₀⟩

/-- Canonical nondecreasing sequence $\overline{\varphi}_C$ of location criticalities on $C$. -/
noncomputable def sortedLocCriticality (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (C : Finset 𝒳) :
    Fin C.card → ℝ :=
  fun i ↦ locCriticality U φ ((exists_monotone_equiv_finset U φ C).choose i).1

lemma monotone_sortedLocCriticality (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (C : Finset 𝒳) :
    Monotone (sortedLocCriticality U φ C) :=
  (exists_monotone_equiv_finset U φ C).choose_spec

lemma sortedLocCriticality_eq_of_monotone {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳} {n : ℕ}
    (hn : n = C.card) {x : Fin n ≃ ↥C} (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1))
    (i : Fin C.card) :
    sortedLocCriticality U φ C i = locCriticality U φ (x (i.cast hn.symm)).1 :=
  congrFun (monotone_locCriticality_unique (exists_monotone_equiv_finset U φ C).choose_spec
    (e₂ := (Fin.castOrderIso hn.symm).toEquiv.trans x)
    (hmono.comp (Fin.castOrderIso hn.symm).monotone)) i

lemma sortedLocCriticality_lt_one {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {C : Finset 𝒳}
    (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) (i : Fin C.card) :
    sortedLocCriticality U φ C i < 1 :=
  locCriticality_lt_one (hUne _ ((exists_monotone_equiv_finset U φ C).choose i).2) hφlt

/-- Number $k^*_C$ of most critical locations in $C \subseteq \mathcal{X}$ to monitor with
positive probability under sensor budget $r$, returning $0$ on the empty set. -/
noncomputable def criticalCount (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) : ℕ := by
  classical
  let a := sortedLocCriticality U φ C
  exact ((Finset.Icc 1 C.card).attach.filter fun ⟨k, hk⟩ ↦
    a ⟨k - 1, (Nat.sub_lt (Finset.mem_Icc.mp hk).1 Nat.zero_lt_one).trans_le
        (Finset.mem_Icc.mp hk).2⟩ ≤
      1 - ((k : ℝ) - (r : ℝ)) / ∑ l : Fin k,
        (1 - a ⟨l.1, lt_of_lt_of_le l.2 (Finset.mem_Icc.mp hk).2⟩)⁻¹).sup Subtype.val

@[simp] lemma criticalCount_empty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    criticalCount U φ r ∅ = 0 := by classical simp [criticalCount]

lemma criticalCount_le_card (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    criticalCount U φ r C ≤ C.card := by
  classical unfold criticalCount; exact Finset.sup_le fun k _ ↦ (Finset.mem_Icc.mp k.2).2

/-- Harmonic sum $S^{k^*}_C = \sum_{l=1}^{k^*_C} (1 - \overline{\varphi}_{x_l})^{-1}$ over the
$k^*_C$ most critical locations in $C \subseteq \mathcal{X}$. -/
noncomputable def criticalHarmonicSum (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (C : Finset 𝒳) : ℝ :=
  ∑ l : Fin (criticalCount U φ r C),
    (1 - sortedLocCriticality U φ C
      ⟨l.1, lt_of_lt_of_le l.2 (criticalCount_le_card U φ r C)⟩)⁻¹

lemma criticalHarmonicSum_def (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) (C : Finset 𝒳) :
    criticalHarmonicSum U φ r C =
      ∑ l : Fin (criticalCount U φ r C),
        (1 - sortedLocCriticality U φ C
          ⟨l.1, lt_of_lt_of_le l.2 (criticalCount_le_card U φ r C)⟩)⁻¹ := by rfl

@[simp] lemma criticalHarmonicSum_empty (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) :
    criticalHarmonicSum U φ r ∅ = 0 := by simp [criticalHarmonicSum]

/-- Along any nondecreasing enumeration $x : \mathrm{Fin}\,n \simeq C$ with $n = |C|$,
`criticalCount U φ r C` equals the largest $k \in \llbracket 1, n \rrbracket$ satisfying the
critical threshold inequality on $x$. -/
theorem criticalCount_eq_of_monotone {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ) {C : Finset 𝒳}
    {n : ℕ} (hn : n = C.card) {x : Fin n ≃ ↥C}
    (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1)) :
    criticalCount U φ r C =
      ((Finset.Icc 1 n).attach.filter fun ⟨k, hk⟩ ↦
        locCriticality U φ
            (x ⟨k - 1, (Nat.sub_lt (Finset.mem_Icc.mp hk).1 Nat.zero_lt_one).trans_le
              (Finset.mem_Icc.mp hk).2⟩).1 ≤
          1 - ((k : ℝ) - (r : ℝ)) / ∑ l : Fin k,
            (1 - locCriticality U φ
              (x ⟨l.1, lt_of_lt_of_le l.2 (Finset.mem_Icc.mp hk).2⟩).1)⁻¹).sup
        Subtype.val := by
  classical
  subst hn; unfold criticalCount; dsimp only
  refine congrArg (fun s : Finset {k // k ∈ Finset.Icc 1 C.card} ↦ s.sup Subtype.val) ?_
  ext ⟨k, hk⟩; simp [sortedLocCriticality_eq_of_monotone rfl hmono]

/-- Along any nondecreasing enumeration $x : \mathrm{Fin}\,n \simeq C$ with $n = |C|$,
`criticalHarmonicSum U φ r C` equals $\sum_{l < k^*_C} (1 - \overline{\varphi}_{x_l})^{-1}$. -/
theorem criticalHarmonicSum_eq_of_monotone {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ) {C : Finset 𝒳}
    {n : ℕ} (hn : n = C.card) {x : Fin n ≃ ↥C}
    (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1)) :
    criticalHarmonicSum U φ r C =
      ∑ l : Fin (criticalCount U φ r C),
        (1 - locCriticality U φ
          (x ⟨l.1, lt_of_lt_of_le l.2 (hn.symm ▸ criticalCount_le_card U φ r C)⟩).1)⁻¹ := by
  subst hn; rw [criticalHarmonicSum_def]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [sortedLocCriticality_eq_of_monotone rfl hmono]; rfl

private lemma le_criticalCount_of_ineq {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {C : Finset 𝒳}
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ C.card)
    (hineq : sortedLocCriticality U φ C ⟨k - 1, (Nat.sub_lt hk1 Nat.zero_lt_one).trans_le hkn⟩ ≤
      1 - ((k : ℝ) - (r : ℝ)) /
        ∑ l : Fin k, (1 - sortedLocCriticality U φ C ⟨l.1, lt_of_lt_of_le l.2 hkn⟩)⁻¹) :
    k ≤ criticalCount U φ r C := by
  classical unfold criticalCount
  exact Finset.le_sup (f := Subtype.val)
    (Finset.mem_filter.mpr ⟨Finset.mem_attach _ ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkn⟩⟩, hineq⟩)

lemma one_le_criticalCount {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ) {C : Finset 𝒳}
    (hC : C.Nonempty) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) :
    1 ≤ criticalCount U φ r C := by
  have hcard : 1 ≤ C.card := Finset.card_pos.mpr hC
  refine le_criticalCount_of_ineq le_rfl hcard ?_
  have hpos := sub_pos.mpr (sortedLocCriticality_lt_one hUne hφlt ⟨0, hcard⟩)
  have hidx : (⟨1 - 1, (Nat.sub_lt Nat.zero_lt_one Nat.zero_lt_one).trans_le hcard⟩ :
      Fin C.card) = ⟨0, hcard⟩ := by ext; simp
  rw [hidx, Nat.cast_one, Fin.sum_univ_one, div_inv_eq_mul]; simp only [Fin.val_zero]
  nlinarith [Nat.cast_nonneg (α := ℝ) r]

lemma criticalHarmonicSum_pos {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ) {C : Finset 𝒳}
    (hC : C.Nonempty) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) :
    0 < criticalHarmonicSum U φ r C := by
  have : Nonempty (Fin (criticalCount U φ r C)) := ⟨⟨0, one_le_criticalCount r hC hUne hφlt⟩⟩
  exact Finset.sum_pos
    (fun _ _ ↦ inv_pos.mpr (sub_pos.mpr (sortedLocCriticality_lt_one hUne hφlt _)))
    Finset.univ_nonempty

lemma sortedLocCriticality_criticalCount_sub_one_le {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ)
    {C : Finset 𝒳} (hC : C.Nonempty) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) :
    sortedLocCriticality U φ C
        ⟨criticalCount U φ r C - 1,
          (Nat.sub_lt (one_le_criticalCount r hC hUne hφlt) Nat.zero_lt_one).trans_le
            (criticalCount_le_card U φ r C)⟩ ≤
      1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C := by
  classical
  have h1le := one_le_criticalCount r hC hUne hφlt
  let S := (Finset.Icc 1 C.card).attach.filter fun ⟨k, hk⟩ ↦
    sortedLocCriticality U φ C ⟨k - 1, (Nat.sub_lt (Finset.mem_Icc.mp hk).1
        Nat.zero_lt_one).trans_le (Finset.mem_Icc.mp hk).2⟩ ≤
      1 - ((k : ℝ) - (r : ℝ)) / ∑ l : Fin k,
        (1 - sortedLocCriticality U φ C ⟨l.1, lt_of_lt_of_le l.2 (Finset.mem_Icc.mp hk).2⟩)⁻¹
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he ↦ by
    have : criticalCount U φ r C = 0 := by simp [criticalCount, S, he]
    omega
  obtain ⟨⟨k, hk⟩, hkS, hkeq⟩ := Finset.exists_mem_eq_sup' hSne Subtype.val
  have hk_eq := hkeq.symm.trans (Finset.sup'_eq_sup hSne Subtype.val)
  subst hk_eq; exact (Finset.mem_filter.mp hkS).2

lemma one_sub_div_criticalHarmonicSum_lt_of_lt_card {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ)
    {C : Finset 𝒳} (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1)
    (hk : criticalCount U φ r C < C.card) :
    1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C <
      sortedLocCriticality U φ C ⟨criticalCount U φ r C, hk⟩ := by
  set k := criticalCount U φ r C; let a := sortedLocCriticality U φ C
  have hnot : ¬ (a ⟨k, hk⟩ ≤ 1 - (((k + 1 : ℕ) : ℝ) - (r : ℝ)) /
      ∑ l : Fin (k + 1), (1 - a ⟨l.1, lt_of_lt_of_le l.2 hk⟩)⁻¹) := fun h ↦ by
    have := le_criticalCount_of_ineq (k := k + 1) (Nat.succ_pos k) hk (by simpa using h); omega
  push Not at hnot
  have hSpos := criticalHarmonicSum_pos r (Finset.card_pos.mp (Nat.zero_lt_of_lt hk)) hUne hφlt
  have hδpos : 0 < 1 - a ⟨k, hk⟩ := sub_pos.mpr (sortedLocCriticality_lt_one hUne hφlt ⟨k, hk⟩)
  have hsum_eq : (∑ l : Fin (k + 1), (1 - a ⟨l.1, lt_of_lt_of_le l.2 hk⟩)⁻¹) =
      criticalHarmonicSum U φ r C + (1 - a ⟨k, hk⟩)⁻¹ := by
    simp [criticalHarmonicSum, a, k, Fin.sum_univ_castSucc]
  rw [hsum_eq, Nat.cast_add, Nat.cast_one] at hnot
  have hsub : 1 - a ⟨k, hk⟩ <
      ((k : ℝ) + 1 - (r : ℝ)) / (criticalHarmonicSum U φ r C + (1 - a ⟨k, hk⟩)⁻¹) := by linarith
  rw [lt_div_iff₀ (add_pos hSpos (inv_pos.mpr hδpos)), mul_add,
    mul_inv_cancel₀ hδpos.ne'] at hsub
  linarith [(lt_div_iff₀ hSpos).mpr
    (by linarith : (1 - a ⟨k, hk⟩) * criticalHarmonicSum U φ r C < (k : ℝ) - (r : ℝ))]

/-- Strict criticality gap across $k^*_C$: for any nondecreasing enumeration
$x : \mathrm{Fin}\,n \simeq C$ ($n = |C|$), if $k^*_C < n$, then
$\overline{\varphi}_{x_{k^*_C - 1}} < \overline{\varphi}_{x_{k^*_C}}$. -/
theorem locCriticality_lt_of_criticalCount_lt {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (r : ℕ)
    {C : Finset 𝒳} (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) {n : ℕ}
    (hn : n = C.card) {x : Fin n ≃ ↥C} (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1))
    (hk : criticalCount U φ r C < n) :
    locCriticality U φ
        (x ⟨criticalCount U φ r C - 1,
          (Nat.sub_lt
            (one_le_criticalCount r (Finset.card_pos.mp (hn ▸ Nat.zero_lt_of_lt hk)) hUne hφlt)
            Nat.zero_lt_one).trans_le hk.le⟩).1 <
      locCriticality U φ (x ⟨criticalCount U φ r C, hk⟩).1 := by
  subst hn
  have hle := sortedLocCriticality_criticalCount_sub_one_le r
    (Finset.card_pos.mp (Nat.zero_lt_of_lt hk)) hUne hφlt
  have hlt := one_sub_div_criticalHarmonicSum_lt_of_lt_card r hUne hφlt hk
  rw [sortedLocCriticality_eq_of_monotone rfl hmono] at hle hlt
  exact lt_of_le_of_lt hle hlt

/-- When $|C| > r$ and monitoring sets on $C$ are nonempty with $\varphi_u < 1$,
$r + 1 \le k^*_C$. -/
theorem add_one_le_criticalCount_of_lt_card {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {C : Finset 𝒳} (hr : r < C.card) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) :
    r + 1 ≤ criticalCount U φ r C := by
  refine le_criticalCount_of_ineq (Nat.succ_pos r) hr ?_
  let a := sortedLocCriticality U φ C
  have hδpos : 0 < 1 - a ⟨r, hr⟩ := sub_pos.mpr (sortedLocCriticality_lt_one hUne hφlt ⟨r, hr⟩)
  have hsingle : (1 - a ⟨r, hr⟩)⁻¹ ≤
      ∑ l : Fin (r + 1), (1 - a ⟨l.1, lt_of_lt_of_le l.2 hr⟩)⁻¹ := by
    have hterm : (1 - a ⟨r, hr⟩)⁻¹ =
        (1 - a ⟨(Fin.last r).1, lt_of_lt_of_le (Fin.last r).2 hr⟩)⁻¹ := by simp
    exact hterm ▸ Finset.single_le_sum
      (f := fun l : Fin (r + 1) ↦ (1 - a ⟨l.1, lt_of_lt_of_le l.2 hr⟩)⁻¹)
      (fun _ _ ↦ inv_nonneg.mpr (sub_pos.mpr (sortedLocCriticality_lt_one hUne hφlt _)).le)
      (Finset.mem_univ (Fin.last r))
  have hdiv : (((r + 1 : ℕ) : ℝ) - (r : ℝ)) /
      (∑ l : Fin (r + 1), (1 - a ⟨l.1, lt_of_lt_of_le l.2 hr⟩)⁻¹) ≤ 1 - a ⟨r, hr⟩ := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
      div_le_iff₀ (lt_of_lt_of_le (inv_pos.mpr hδpos) hsingle)]
    simpa [mul_inv_cancel₀ hδpos.ne'] using mul_le_mul_of_nonneg_left hsingle hδpos.le
  have hidx : (⟨(r + 1) - 1, (Nat.sub_lt (Nat.succ_pos r) Nat.zero_lt_one).trans_le hr⟩ :
      Fin C.card) = ⟨r, hr⟩ := by ext; simp
  rw [hidx]; linarith

/-- Target marginal inclusion probability vector for subset $C \subseteq \mathcal{X}$ ordered by
$x : \mathrm{Fin}\,|C| \simeq C$. -/
noncomputable def criticalMarginal [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (C : Finset 𝒳) (x : Fin C.card ≃ ↥C) (y : 𝒳) : ℝ :=
  if hy : y ∈ C then
    if (x.symm ⟨y, hy⟩).1 < criticalCount U φ r C then
      1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
        ((1 - locCriticality U φ y) * criticalHarmonicSum U φ r C)
    else 0
  else 0

@[simp] lemma criticalMarginal_apply_coe [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (C : Finset 𝒳) (x : Fin C.card ≃ ↥C) (i : Fin C.card) :
    criticalMarginal U φ r C x (x i).1 =
      if i.1 < criticalCount U φ r C then
        1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
          ((1 - locCriticality U φ (x i).1) * criticalHarmonicSum U φ r C)
      else 0 := by simp [criticalMarginal, (x i).2]

@[simp] lemma criticalMarginal_of_notMem [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    {C : Finset 𝒳} (x : Fin C.card ≃ ↥C) {y : 𝒳} (hy : y ∉ C) :
    criticalMarginal U φ r C x y = 0 := by simp [criticalMarginal, hy]

/-- Predicate asserting that mixed strategy $\sigma$ realizes the critical marginal profile on
$C \subseteq \mathcal{X}$. -/
def IsCriticalMarginal [DecidableEq 𝒳] (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ)
    (C : Finset 𝒳) (x : Fin C.card ≃ ↥C) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) : Prop :=
  ∀ y : 𝒳, marginalProb σ y = criticalMarginal U φ r C x y

lemma isCriticalMarginal_iff [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {C : Finset 𝒳} {x : Fin C.card ≃ ↥C} {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} :
    IsCriticalMarginal U φ r C x σ ↔
      (∀ i : Fin C.card, marginalProb σ (x i).1 =
        if i.1 < criticalCount U φ r C then
          1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
            ((1 - locCriticality U φ (x i).1) * criticalHarmonicSum U φ r C)
        else 0) ∧
      ∀ y : 𝒳, y ∉ C → marginalProb σ y = 0 := by
  refine ⟨fun h ↦ ⟨fun i ↦ by rw [h, criticalMarginal_apply_coe],
    fun y hy ↦ by rw [h, criticalMarginal_of_notMem U φ r x hy]⟩, fun ⟨hC, hout⟩ y ↦ ?_⟩
  by_cases hy : y ∈ C
  · have heq : (x (x.symm ⟨y, hy⟩)).1 = y := by simp
    rw [← heq, hC (x.symm ⟨y, hy⟩), criticalMarginal_apply_coe]
  · rw [hout y hy, criticalMarginal_of_notMem U φ r x hy]

variable [Fintype 𝒳] [DecidableEq 𝒳]

/-- Realizability of the critical marginal profile on `Action 𝒳 r` when $|C| > r$, with marginal
sum $r$, node basis in $C$, and support cardinality at most $k^*_C + 1$. -/
theorem exists_isCriticalMarginal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {C : Finset 𝒳}
    (hr : r < C.card) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1)
    {x : Fin C.card ≃ ↥C} (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1)) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      IsCriticalMarginal U φ r C x σ ∧ ∑ y : 𝒳, marginalProb σ y = (r : ℝ) ∧
        nodeBasis σ ⊆ C ∧ σ.weights.support.card ≤ criticalCount U φ r C + 1 := by
  classical
  have hC : C.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hr)
  have hSpos := criticalHarmonicSum_pos r hC hUne hφlt
  have hkle := criticalCount_le_card U φ r C
  let fIdx : Fin (criticalCount U φ r C) → 𝒳 := fun l ↦ (x ⟨l.1, lt_of_lt_of_le l.2 hkle⟩).1
  have hinj : Function.Injective fIdx := fun a b h ↦ by
    have h2 := x.injective (Subtype.ext h); ext; simpa using congrArg Fin.val h2
  let active : Finset 𝒳 := Finset.univ.image fIdx
  let ρ := criticalMarginal U φ r C x
  have hzero : ∀ y : 𝒳, y ∉ active → ρ y = 0 := fun y hy ↦ by
    by_cases hyC : y ∈ C
    · set i := x.symm ⟨y, hyC⟩; have hy_eq : y = (x i).1 := by simp [i]
      have hge : ¬ i.1 < criticalCount U φ r C := fun hi ↦
        hy (Finset.mem_image.mpr ⟨⟨i.1, hi⟩, Finset.mem_univ _, by simp [fIdx, hy_eq]⟩)
      dsimp [ρ]; rw [hy_eq, criticalMarginal_apply_coe]; simp [hge]
    · exact criticalMarginal_of_notMem U φ r x hyC
  have hbnd : ∀ y : 𝒳, 0 ≤ ρ y ∧ ρ y ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ active
    · rcases Finset.mem_image.mp hy with ⟨l, _, rfl⟩
      dsimp [ρ, fIdx]; rw [criticalMarginal_apply_coe]; simp only [l.2, ↓reduceIte]
      have hrk : (r : ℝ) + 1 ≤ (criticalCount U φ r C : ℝ) := by
        exact_mod_cast add_one_le_criticalCount_of_lt_card hr hUne hφlt
      let lIdx : Fin C.card := ⟨l.1, lt_of_lt_of_le l.2 hkle⟩
      let kIdx : Fin C.card := ⟨criticalCount U φ r C - 1,
        (Nat.sub_lt (one_le_criticalCount r hC hUne hφlt) Nat.zero_lt_one).trans_le hkle⟩
      have hcrit_le := hmono (a := lIdx) (b := kIdx)
        (Fin.le_iff_val_le_val.mpr (by dsimp [lIdx, kIdx]; omega))
      have hδpos := sub_pos.mpr (locCriticality_lt_one (hUne _ (x lIdx).2) hφlt)
      have hdef := sortedLocCriticality_criticalCount_sub_one_le r hC hUne hφlt
      rw [sortedLocCriticality_eq_of_monotone rfl hmono kIdx, Fin.cast_refl, id_eq] at hdef
      have hdiv_le : ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
          ((1 - locCriticality U φ (x lIdx).1) * criticalHarmonicSum U φ r C) ≤ 1 :=
        (div_le_one (mul_pos hδpos hSpos)).mpr ((div_le_iff₀ hSpos).mp (by linarith))
      have hdiv_pos := div_pos (by linarith : 0 < (criticalCount U φ r C : ℝ) - (r : ℝ))
        (mul_pos hδpos hSpos)
      exact ⟨sub_nonneg.mpr hdiv_le, sub_le_self 1 hdiv_pos.le⟩
    · simp [hzero y hy]
  have hsum : ∑ y : 𝒳, ρ y = (r : ℝ) := by
    rw [← Finset.sum_subset (Finset.subset_univ active) (fun y _ hy ↦ hzero y hy),
      Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    have hterm : ∀ l : Fin (criticalCount U φ r C), ρ (fIdx l) =
        1 - (((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C) *
          (1 - locCriticality U φ (x ⟨l.1, lt_of_lt_of_le l.2 hkle⟩).1)⁻¹ := fun l ↦ by
      dsimp [ρ, fIdx]; rw [criticalMarginal_apply_coe]; simp only [l.2, ↓reduceIte]
      rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      mul_one, ← Finset.mul_sum, ← criticalHarmonicSum_eq_of_monotone r rfl hmono,
      div_mul_cancel₀ _ hSpos.ne']; ring
  obtain ⟨σ, hmarg, hsupp⟩ := Optimization.exists_stdSimplex_finsetMarginal_card_le r ρ
    (fun y ↦ (hbnd y).1) (fun y ↦ (hbnd y).2) hsum
  have hbasis : nodeBasis σ ⊆ C := fun y hy ↦ by
    rw [mem_nodeBasis_iff_marginalProb_pos, marginalProb_def, hmarg y] at hy
    by_contra hyC; simp [ρ, hyC] at hy
  have hcard_le : (Finset.univ.filter fun y ↦ ρ y ≠ 0).card ≤ criticalCount U φ r C :=
    (Finset.card_le_card fun y hy ↦ by
      by_contra hnot; exact (Finset.mem_filter.mp hy).2 (hzero y hnot)).trans
      (Finset.card_image_le.trans (by simp))
  exact ⟨σ, hmarg, by simp_rw [marginalProb_def, hmarg]; exact hsum, hbasis,
    hsupp.trans (Nat.add_le_add_right hcard_le 1)⟩

lemma restrictedObj_eq_of_marginal_on_C {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {C : Finset 𝒳} (hr : r < C.card) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1)
    {x : Fin C.card ≃ ↥C} (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1))
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)}
    (hmarg : ∀ i : Fin C.card, marginalProb σ (x i).1 = criticalMarginal U φ r C x (x i).1) :
    restrictedObj U φ r C σ =
      1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C := by
  have hC : C.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hr)
  have hk1 := one_le_criticalCount r hC hUne hφlt
  have hSpos := criticalHarmonicSum_pos r hC hUne hφlt
  set v := 1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C
  have hact : ∀ i : Fin C.card, i.1 < criticalCount U φ r C →
      expectedLocPostSecurity U φ σ (x i).1 = v := fun i hi ↦ by
    rw [expectedLocPostSecurity_eq, hmarg i, criticalMarginal_apply_coe]
    simp only [hi, ↓reduceIte]
    have hδpos := sub_pos.mpr (locCriticality_lt_one (hUne (x i).1 (x i).2) hφlt)
    dsimp [v]; field_simp [hδpos.ne', hSpos.ne']; ring
  refine le_antisymm
    ((restrictedObj_le_expectedLocPostSecurity (U := U) (φ := φ)
      (x ⟨0, Nat.zero_lt_of_lt hr⟩).2 σ).trans_eq (hact ⟨0, Nat.zero_lt_of_lt hr⟩ hk1))
    ((le_restrictedObj_iff hC).mpr fun y hy ↦ ?_)
  set i := x.symm ⟨y, hy⟩; have hy_eq : y = (x i).1 := by simp [i]
  rw [hy_eq]
  by_cases hi : i.1 < criticalCount U φ r C
  · exact (hact i hi).ge
  · have hge : criticalCount U φ r C ≤ i.1 := Nat.le_of_not_lt hi
    have hlt := one_sub_div_criticalHarmonicSum_lt_of_lt_card r hUne hφlt
      (lt_of_le_of_lt hge i.2)
    rw [sortedLocCriticality_eq_of_monotone rfl hmono] at hlt
    rw [expectedLocPostSecurity_eq, hmarg i, criticalMarginal_apply_coe]
    simp only [hi, ↓reduceIte, mul_zero, add_zero]
    exact (lt_of_lt_of_le hlt (hmono (Fin.le_iff_val_le_val.mpr hge))).le

/-- Closed-form optimal value of the location-restricted problem on $C$ when $|C| > r$:
`restrictedValue U φ r C` equals $1 - \frac{k^*_C - r}{S^{k^*}_C}$. -/
theorem restrictedValue_eq_of_lt_card {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {C : Finset 𝒳}
    (hr : r < C.card) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1) :
    restrictedValue U φ r C =
      1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C := by
  obtain ⟨x, hmono⟩ := exists_monotone_equiv_finset U φ C
  obtain ⟨σ', hcrit, _, _, _⟩ := exists_isCriticalMarginal hr hUne hφlt hmono
  refine le_antisymm ?_ ?_
  · obtain ⟨σ, _, hopt⟩ := exists_isMaxOn_restrictedObj U φ r C
    rw [← hopt]
    have hC : C.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hr)
    have hSpos := criticalHarmonicSum_pos r hC hUne hφlt
    have hkle := criticalCount_le_card U φ r C
    set z := restrictedObj U φ r C σ
    let fIdx : Fin (criticalCount U φ r C) → 𝒳 := fun l ↦ (x ⟨l.1, lt_of_lt_of_le l.2 hkle⟩).1
    have hinj : Function.Injective fIdx := fun a b h ↦ by
      have h2 := x.injective (Subtype.ext h); ext; simpa using congrArg Fin.val h2
    have hbound : ∀ l : Fin (criticalCount U φ r C),
        1 - (1 - z) * (1 - locCriticality U φ (fIdx l))⁻¹ ≤ marginalProb σ (fIdx l) :=
      fun l ↦ by
        have hmem : fIdx l ∈ C := (x ⟨l.1, lt_of_lt_of_le l.2 hkle⟩).2
        have hle := restrictedObj_le_expectedLocPostSecurity (U := U) (φ := φ) hmem σ
        rw [expectedLocPostSecurity_eq] at hle
        have hδpos := sub_pos.mpr (locCriticality_lt_one (hUne (fIdx l) hmem) hφlt)
        have hmul :
            (1 - locCriticality U φ (fIdx l)) * (1 - marginalProb σ (fIdx l)) ≤ 1 - z := by
          linarith [show (1 - locCriticality U φ (fIdx l)) * (1 - marginalProb σ (fIdx l)) =
            1 - (locCriticality U φ (fIdx l) +
              (1 - locCriticality U φ (fIdx l)) * marginalProb σ (fIdx l)) by ring]
        exact sub_le_comm.mp ((div_eq_mul_inv (1 - z) _).symm ▸
          (le_div_iff₀ hδpos).mpr (by simpa [mul_comm] using hmul))
    have hsum_le : ∑ l : Fin (criticalCount U φ r C),
        (1 - (1 - z) * (1 - locCriticality U φ (fIdx l))⁻¹) ≤ (r : ℝ) :=
      (Finset.sum_le_sum fun l _ ↦ hbound l).trans <|
        (Finset.sum_image (f := marginalProb σ) fun _ _ _ _ h ↦ hinj h).symm.le.trans <|
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun y _ _ ↦ marginalProb_nonneg σ y).trans (sum_marginalProb_le σ)
    simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum] at hsum_le
    dsimp [fIdx] at hsum_le; rw [← criticalHarmonicSum_eq_of_monotone r rfl hmono] at hsum_le
    linarith [(div_le_iff₀ hSpos).mpr (by
      linarith : (criticalCount U φ r C : ℝ) - (r : ℝ) ≤ (1 - z) * criticalHarmonicSum U φ r C)]
  · rw [← restrictedObj_eq_of_marginal_on_C hr hUne hφlt hmono (fun i ↦ hcrit (x i).1)]
    exact restrictedObj_le_restrictedValue U φ r C σ'

/-- Every mixed strategy $\sigma$ realizing the critical marginal profile on $C$ is an optimal
solution of the location-restricted problem on $C$. -/
theorem isMaxOn_restrictedObj_of_criticalMarginal {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ}
    {C : Finset 𝒳} (hr : r < C.card) (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : ∀ u, φ u < 1)
    {x : Fin C.card ≃ ↥C} (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1))
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} (hcrit : IsCriticalMarginal U φ r C x σ) :
    IsMaxOn (restrictedObj U φ r C) Set.univ σ ∧
      restrictedObj U φ r C σ = restrictedValue U φ r C := by
  have heq : restrictedObj U φ r C σ = restrictedValue U φ r C := by
    rw [restrictedObj_eq_of_marginal_on_C hr hUne hφlt hmono (fun i ↦ hcrit (x i).1),
      restrictedValue_eq_of_lt_card hr hUne hφlt]
  exact ⟨fun τ _ ↦ heq.symm ▸ restrictedObj_le_restrictedValue U φ r C τ, heq⟩

end CriticalLocationsAndRestrictedOptimum

section MonitoringValueBounds

variable {𝒰 𝒳 : Type*}

lemma nonempty_filter_nonempty_finset [Fintype 𝒳] [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰}
    (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x) :
    ((Finset.univ : Finset (Finset 𝒳)).filter Finset.Nonempty).Nonempty := by
  obtain ⟨u⟩ := ‹Nonempty 𝒰›; obtain ⟨x, _⟩ := hUcov u
  exact ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty x⟩⟩

/-- Set-packing upper bound $\min\{1, \min_{T \in \mathcal{T}} (1 - \frac{|T| - r}{S_T})\}$ over
all nonempty set packings $T \subseteq \mathcal{U}$. -/
noncomputable def packingUpperBound [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : ℝ := by
  classical
  let P := (Finset.univ : Finset (Finset 𝒰)).filter fun T ↦ T.Nonempty ∧ IsSetPacking U T
  have hP : P.Nonempty := by
    obtain ⟨u⟩ := ‹Nonempty 𝒰›
    exact ⟨{u}, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Finset.singleton_nonempty u, isSetPacking_singleton U u⟩⟩
  exact min 1 (P.inf' hP fun T ↦ 1 - ((T.card : ℝ) - (r : ℝ)) / harmonicWeightSum φ T)

lemma packingUpperBound_le_one [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]
    (U : 𝒳 → Finset 𝒰) (φ : 𝒰 → ℝ) (r : ℕ) : packingUpperBound U φ r ≤ 1 := by
  classical
  unfold packingUpperBound; exact min_le_left _ _

lemma packingUpperBound_le_of_isSetPacking [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]
    {U : 𝒳 → Finset 𝒰} (φ : 𝒰 → ℝ) (r : ℕ) {T : Finset 𝒰} (hTne : T.Nonempty)
    (hTpack : IsSetPacking U T) :
    packingUpperBound U φ r ≤ 1 - ((T.card : ℝ) - (r : ℝ)) / harmonicWeightSum φ T := by
  classical
  unfold packingUpperBound
  exact (min_le_right _ _).trans
    (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, hTpack⟩))

lemma le_packingUpperBound_iff [Fintype 𝒰] [DecidableEq 𝒰] [Nonempty 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {r : ℕ} {c : ℝ} :
    c ≤ packingUpperBound U φ r ↔
      c ≤ 1 ∧ ∀ T : Finset 𝒰, T.Nonempty → IsSetPacking U T →
        c ≤ 1 - ((T.card : ℝ) - (r : ℝ)) / harmonicWeightSum φ T := by
  classical
  unfold packingUpperBound; rw [le_min_iff, Finset.le_inf'_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦
      ⟨h1, fun T hne hp ↦ h2 T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hne, hp⟩)⟩,
    fun ⟨h1, h2⟩ ↦
      ⟨h1, fun T hT ↦ h2 T (Finset.mem_filter.mp hT).2.1 (Finset.mem_filter.mp hT).2.2⟩⟩

/-- Set-packing upper bound on the optimal monitoring value: for every nonempty set packing
$T \subseteq \mathcal{U}$, `monitoringValue U φ r` is at most $1 - \frac{|T| - r}{S_T}$. -/
theorem monitoringValue_le_of_isSetPacking [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [Nonempty 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) (r : ℕ) {T : Finset 𝒰}
    (hTne : T.Nonempty) (hTpack : IsSetPacking U T) :
    monitoringValue U φ r ≤ 1 - ((T.card : ℝ) - (r : ℝ)) / harmonicWeightSum φ T := by
  have hSpos : 0 < harmonicWeightSum φ T := harmonicWeightSum_pos hφlt hTne
  let w : 𝒰 → ℝ := fun u ↦ if u ∈ T then ((1 - φ u) * harmonicWeightSum φ T)⁻¹ else 0
  have hw0 : ∀ u : 𝒰, 0 ≤ w u := fun u ↦ by
    dsimp [w]; split_ifs
    · exact inv_nonneg.mpr (mul_nonneg (sub_pos.mpr (hφlt u)).le hSpos.le)
    · exact le_rfl
  have hwT : ∀ u ∈ T, w u = (1 - φ u)⁻¹ * (harmonicWeightSum φ T)⁻¹ := fun u hu ↦ by
    simp only [w, hu, ↓reduceIte, mul_inv]
  have hwsum : ∑ u : 𝒰, w u = 1 := by
    rw [← Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ by simp [w, hu]),
      Finset.sum_congr rfl hwT, ← Finset.sum_mul, ← harmonicWeightSum_def,
      mul_inv_cancel₀ hSpos.ne']
  let q : Convexity.StdSimplex ℝ 𝒰 :=
    { weights := Finsupp.equivFunOnFinite.symm w
      nonneg := fun u ↦ by simpa using hw0 u
      total := by simpa [Finsupp.sum_fintype] using hwsum }
  refine (monitoringValue_le_expectation U φ r q).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun X _ ↦ ?_)
  have hq : ∀ u : 𝒰, q.weights u = w u := fun u ↦ by simp [q]
  simp_rw [hq]; rw [← Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ by simp [w, hu])]
  have hterm : ∀ u ∈ T, w u * postSecurity U φ X.1 u =
      w u - (if u ∉ monitoredSet U X.1 then (1 : ℝ) else 0) * (harmonicWeightSum φ T)⁻¹ :=
    fun u hu ↦ by
      rw [hwT u hu, postSecurity_apply]
      have hδne : 1 - φ u ≠ 0 := (sub_pos.mpr (hφlt u)).ne'
      split_ifs <;> [ring; (field_simp [hδne, hSpos.ne']; ring)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ by simp [w, hu]), hwsum,
    ← Finset.sum_mul, ← Finset.sum_filter]
  have hfilt : (T.filter fun u ↦ u ∉ monitoredSet U X.1) = T \ monitoredSet U X.1 := by
    ext u; simp [Finset.mem_sdiff]
  rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, ← div_eq_mul_inv]
  have hcard_inter : ((T ∩ monitoredSet U X.1).card : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast (hTpack.card_inter_le_card X.1).trans X.2
  have hcard_eq : (T.card : ℝ) =
      ((T \ monitoredSet U X.1).card : ℝ) + ((T ∩ monitoredSet U X.1).card : ℝ) := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter T (monitoredSet U X.1)).symm
  linarith [div_le_div_of_nonneg_right
    (by linarith : (T.card : ℝ) - (r : ℝ) ≤ ((T \ monitoredSet U X.1).card : ℝ)) hSpos.le]

/-- Primal-dual set-packing upper bound on the optimal monitoring value over all nonempty set
packings $T \subseteq \mathcal{U}$. -/
theorem monitoringValue_le_packingUpperBound [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφlt : ∀ u, φ u < 1) (r : ℕ) :
    monitoringValue U φ r ≤ packingUpperBound U φ r :=
  le_packingUpperBound_iff.mpr ⟨monitoringValue_le_one (fun u ↦ (hφlt u).le) r,
    fun _ hTne hTpack ↦ monitoringValue_le_of_isSetPacking hφlt r hTne hTpack⟩

variable [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳]

/-- Pointwise relaxation inequality: when $\varphi_u \le 1$ everywhere, the relaxed objective of
any mixed strategy $\sigma$ is at most its true network monitoring objective. -/
theorem relaxedObj_le_monitoringObj {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    (r : ℕ) (σ : Convexity.StdSimplex ℝ (Action 𝒳 r)) :
    relaxedObj U φ r σ ≤ monitoringObj U φ r σ := by
  by_cases hU : (Finset.univ : Finset 𝒰).Nonempty
  · obtain ⟨u₀, _⟩ := hU; have : Nonempty 𝒰 := ⟨u₀⟩
    refine le_monitoringObj_iff.mpr fun u' ↦ ?_
    rw [relaxedObj_eq_min_restrictedObj]
    by_cases hu' : u' ∈ monitoredSet U (nodeBasis σ)
    · rcases mem_monitoredSet_iff.mp hu' with ⟨x', hx', hu'x'⟩
      exact (min_le_left _ _).trans ((restrictedObj_le_expectedLocPostSecurity hx' σ).trans
        (expectedLocPostSecurity_le_expectedPostSecurity hφ1 σ hu'x'))
    · rw [expectedPostSecurity_eq_of_not_mem_monitoredSet_nodeBasis hu']
      exact (min_le_right _ _).trans (unmonitoredMin_le_of_not_mem hu')
  · rw [monitoringObj_def]; simp only [hU, ↓reduceDIte]; exact relaxedObj_le_one hφ1 r σ

/-- The optimal relaxed monitoring value lower-bounds the optimal network monitoring value. -/
theorem relaxedValue_le_monitoringValue {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1)
    (r : ℕ) : relaxedValue U φ r ≤ monitoringValue U φ r := by
  rw [relaxedValue_def]
  exact csSup_le ((Set.univ_nonempty (α := Convexity.StdSimplex ℝ (Action 𝒳 r))).image _)
    fun _ ⟨σ, _, hσ⟩ ↦ hσ ▸
      (relaxedObj_le_monitoringObj hφ1 r σ).trans (monitoringObj_le_monitoringValue U φ r σ)

/-- Closed-form subset maximization for the relaxed monitoring value when $r < n^*$:
$\max_{\emptyset \neq C \subseteq \mathcal{X}}
\min\{1 - \frac{k^*_C - r}{S^{k^*}_C}, \min_{u \notin U_C} \varphi_u\}$. -/
theorem relaxedValue_eq_sup_criticalBound [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < minSetCoverCard U) :
    relaxedValue U φ r =
      ((Finset.univ : Finset (Finset 𝒳)).filter Finset.Nonempty).sup'
        (nonempty_filter_nonempty_finset hUcov)
        (fun C ↦ min (1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
            criticalHarmonicSum U φ r C) (unmonitoredMin U φ C)) := by
  have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ (hφlt u).le
  rw [relaxedValue_eq_sup_min_restrictedValue hφ1 r]
  let g : Finset 𝒳 → ℝ := fun C ↦
    min (1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C)
      (unmonitoredMin U φ C)
  have hCeq : ∀ C : Finset 𝒳, C.Nonempty →
      min (restrictedValue U φ r C) (unmonitoredMin U φ C) = g C := fun C hC ↦ by
    by_cases hCr : C.card ≤ r
    · have hnotcov : ¬ IsSetCover U C := fun hcov ↦ by
        have := minSetCoverCard_le_of_isSetCover hcov; omega
      have hsdiff : (Finset.univ \ monitoredSet U C).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff]
        rwa [isSetCover_def] at hnotcov
      obtain ⟨u, hu⟩ := hsdiff
      have hunm := (unmonitoredMin_le_of_not_mem (Finset.mem_sdiff.mp hu).2).trans (hφ1 u)
      have hkle : (criticalCount U φ r C : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast (criticalCount_le_card U φ r C).trans hCr
      have hdiv := div_nonpos_of_nonpos_of_nonneg
        (by linarith : (criticalCount U φ r C : ℝ) - r ≤ 0)
        (criticalHarmonicSum_pos r hC (fun x _ ↦ hUne x) hφlt).le
      dsimp [g]; rw [restrictedValue_eq_one_of_card_le U hφ1 hCr, min_eq_right hunm,
        min_eq_right (by linarith)]
    · push Not at hCr; dsimp [g]; rw [restrictedValue_eq_of_lt_card hCr (fun x _ ↦ hUne x) hφlt]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun C _ ↦ ?_)
    (Finset.sup'_le (nonempty_filter_nonempty_finset hUcov) _ fun C hC ↦ ?_)
  · by_cases hC : C.Nonempty
    · exact (hCeq C hC) ▸ Finset.le_sup' g (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hC
      obtain ⟨u₀⟩ := ‹Nonempty 𝒰›; obtain ⟨x₀, _⟩ := hUcov u₀
      have hx₀ne : ({x₀} : Finset 𝒳).Nonempty := Finset.singleton_nonempty x₀
      have hmem₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ {x₀}, hx₀ne⟩
      refine le_trans ?_ ((hCeq {x₀} hx₀ne) ▸ Finset.le_sup' g hmem₀)
      rw [restrictedValue_empty, min_eq_right (unmonitoredMin_le_one hφ1 ∅)]
      refine le_min ?_ (unmonitoredMin_mono hφ1 (Finset.empty_subset {x₀}))
      obtain ⟨σ₀, _, hopt₀⟩ := exists_isMaxOn_restrictedObj U φ r {x₀}
      rw [← hopt₀, le_restrictedObj_iff hx₀ne]
      intro x _; rw [expectedLocPostSecurity_eq]
      have h1 : unmonitoredMin U φ ∅ ≤ locCriticality U φ x := by
        rw [locCriticality_of_nonempty (hUne x), Finset.le_inf'_iff]
        exact fun _ _ ↦ unmonitoredMin_le_of_not_mem (by simp)
      linarith [mul_nonneg (sub_pos.mpr (locCriticality_lt_one (hUne x) hφlt)).le
        (marginalProb_nonneg σ₀ x)]
  · change g C ≤ _; rw [← hCeq C (Finset.mem_filter.mp hC).2]
    exact Finset.le_sup' (fun D ↦ min (restrictedValue U φ r D) (unmonitoredMin U φ D))
      (Finset.mem_univ C)

/-- Combined structural bounds on the optimal network monitoring value when $r < n^*$: exact
critical-subset formula for the relaxed value, lower bound on the monitoring value, and
set-packing upper bound. -/
theorem monitoringValue_bounds [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) {r : ℕ} (hr : r < minSetCoverCard U) :
    relaxedValue U φ r =
        ((Finset.univ : Finset (Finset 𝒳)).filter Finset.Nonempty).sup'
          (nonempty_filter_nonempty_finset hUcov)
          (fun C ↦ min (1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) /
              criticalHarmonicSum U φ r C) (unmonitoredMin U φ C)) ∧
      relaxedValue U φ r ≤ monitoringValue U φ r ∧
      monitoringValue U φ r ≤ packingUpperBound U φ r :=
  ⟨relaxedValue_eq_sup_criticalBound hUne hUcov hφlt hr,
    relaxedValue_le_monitoringValue (fun u ↦ (hφlt u).le) r,
    monitoringValue_le_packingUpperBound hφlt r⟩

end MonitoringValueBounds

end Papers.arxiv_2304_04131
