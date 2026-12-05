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

public import Papers.arxiv_2304_04131.StructuralBounds

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exact Analytical Solutions and Bounds for Special Network Monitoring Instances

This module formalizes exact optimality results for non-overlapping monitoring sets and closed-form
covering/packing bounds together with uniform minimum-set-cover strategy guarantees for homogeneous
component security levels under standard Lean axioms for Milosevic–Dahan–Amin–Sandberg
(`arXiv:2304.04131v1`).

## Main declarations

- `Papers.arxiv_2304_04131.isSetCover_iff_eq_univ_of_pairwise_disjoint`,
  `minSetCoverCard_eq_card_of_pairwise_disjoint`,
  `maxSetPackingCard_eq_card_of_pairwise_disjoint`,
  `monitoringValue_eq_of_pairwise_disjoint_of_lt_card`,
  `relaxedValue_eq_monitoringValue_of_pairwise_disjoint`,
  `isMaxOn_monitoringObj_of_criticalMarginal_univ`,
  `exists_optimal_monitoringStrategy_of_pairwise_disjoint`.
- `Papers.arxiv_2304_04131.criticalCount_eq_card_of_const`,
  `criticalHarmonicSum_eq_of_const`, `criticalMarginal_eq_of_const`,
  `relaxedValue_eq_of_const`, `monitoringValue_le_of_const`,
  `homogeneous_monitoringValue_bounds`, `isMaxOn_relaxedObj_of_uniform_minSetCover`,
  `exists_uniform_minSetCover_strategy`.

## Source correspondence

- `TCNS_Manuscript.tex` Section 3.4.1 (`\label{theorem:analytical_solution_special_case}`,
  lines 690–705, 1642–1649).
- `TCNS_Manuscript.tex` Section 3.4.2 (`\label{prop:identical}`, lines 754–765, 1653–1666).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2304_04131

private lemma min_restrictedValue_le_relaxedObj_of_nodeBasis_subset
    {𝒰 𝒳 : Type*} [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} (hφ1 : ∀ u, φ u ≤ 1) {r : ℕ} {C : Finset 𝒳}
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)} (hsub : nodeBasis σ ⊆ C)
    (hopt : restrictedObj U φ r C σ = restrictedValue U φ r C) :
    min (restrictedValue U φ r C) (unmonitoredMin U φ C) ≤ relaxedObj U φ r σ := by
  rw [relaxedObj_eq_min_restrictedObj]
  refine le_min ((min_le_left _ _).trans ?_) ?_
  · by_cases hB : (nodeBasis σ).Nonempty
    · exact (le_restrictedObj_iff hB).mpr fun x hx ↦
        hopt ▸ restrictedObj_le_expectedLocPostSecurity (hsub hx) σ
    · have h1 : restrictedObj U φ r (nodeBasis σ) σ = 1 := by rw [restrictedObj_def]; simp [hB]
      exact h1 ▸ restrictedValue_le_one hφ1 r C
  · rw [le_unmonitoredMin_iff ((min_le_right _ _).trans (unmonitoredMin_le_one hφ1 C))]
    intro u' hu'
    by_cases hu'C : u' ∈ monitoredSet U C
    · rcases mem_monitoredSet_iff.mp hu'C with ⟨x', hx'C, hu'x'⟩
      have hx'not : x' ∉ nodeBasis σ :=
        fun hx'B ↦ hu' (mem_monitoredSet_iff.mpr ⟨x', hx'B, hu'x'⟩)
      have h1 : restrictedValue U φ r C ≤ expectedLocPostSecurity U φ σ x' :=
        hopt ▸ restrictedObj_le_expectedLocPostSecurity hx'C σ
      have h2 := expectedLocPostSecurity_eq_locCriticality_of_not_mem_nodeBasis U φ hx'not
      exact (min_le_left _ _).trans ((h1.trans_eq h2).trans (locCriticality_le hu'x'))
    · exact (min_le_right _ _).trans (unmonitoredMin_le_of_not_mem hu'C)

section NonOverlappingMonitoringSets

variable {𝒰 𝒳 : Type*}

private lemma eq_of_mem_pairwise_disjoint {U : 𝒳 → Finset 𝒰}
    (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x'))
    {x x' : 𝒳} {u : 𝒰} (hx : u ∈ U x) (hx' : u ∈ U x') : x = x' := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hne) hx hx'

variable [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]

/-- When monitoring sets are nonempty, cover $\mathcal{U}$, and are pairwise disjoint,
`Finset.univ` is the unique set cover of the networked system. -/
theorem isSetCover_iff_eq_univ_of_pairwise_disjoint {U : 𝒳 → Finset 𝒰}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x')) (C : Finset 𝒳) :
    IsSetCover U C ↔ C = Finset.univ := by
  refine ⟨fun hC ↦ Finset.eq_univ_iff_forall.mpr fun x ↦ ?_, fun hC ↦ hC ▸ isSetCover_univ hUcov⟩
  obtain ⟨u, hu⟩ := hUne x
  obtain ⟨x', hx'C, hux'⟩ := isSetCover_iff.mp hC u
  exact eq_of_mem_pairwise_disjoint hdisj hu hux' ▸ hx'C

/-- Under nonempty, covering, pairwise disjoint monitoring sets, the minimum set cover cardinality
$n^*$ equals the total number of sensor locations $|\mathcal{X}|$. -/
theorem minSetCoverCard_eq_card_of_pairwise_disjoint {U : 𝒳 → Finset 𝒰}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x')) :
    minSetCoverCard U = Fintype.card 𝒳 := by
  obtain ⟨C, hC, hcard⟩ := exists_isSetCover_card_eq_minSetCoverCard hUcov
  rw [← hcard, (isSetCover_iff_eq_univ_of_pairwise_disjoint hUne hUcov hdisj C).mp hC,
    Finset.card_univ]

/-- Under nonempty, covering, pairwise disjoint monitoring sets, the maximum set packing
cardinality $m^*$ equals $|\mathcal{X}|$. -/
theorem maxSetPackingCard_eq_card_of_pairwise_disjoint {U : 𝒳 → Finset 𝒰}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x')) :
    maxSetPackingCard U = Fintype.card 𝒳 := by
  classical
  refine le_antisymm ((maxSetPackingCard_le_minSetCoverCard hUcov).trans_eq
    (minSetCoverCard_eq_card_of_pairwise_disjoint hUne hUcov hdisj)) ?_
  let pick : 𝒳 → 𝒰 := fun x ↦ (hUne x).choose
  have hmem : ∀ x : 𝒳, pick x ∈ U x := fun x ↦ (hUne x).choose_spec
  have hinj : Function.Injective pick := fun x x' h ↦
    eq_of_mem_pairwise_disjoint hdisj (hmem x) (h ▸ hmem x')
  let T : Finset 𝒰 := Finset.univ.image pick
  have hTpack : IsSetPacking U T := by
    rw [isSetPacking_def]; intro x
    refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₁).1 with ⟨x₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hu₂).1 with ⟨x₂, -, rfl⟩
    have hx₁ := eq_of_mem_pairwise_disjoint hdisj (hmem x₁) (Finset.mem_inter.mp hu₁).2
    have hx₂ := eq_of_mem_pairwise_disjoint hdisj (hmem x₂) (Finset.mem_inter.mp hu₂).2
    rw [hx₁, hx₂]
  have hcard : T.card = Fintype.card 𝒳 := by rw [Finset.card_image_of_injective _ hinj]; simp
  exact hcard ▸ card_le_maxSetPackingCard hTpack

variable [DecidableEq 𝒳] [Nonempty 𝒰]

/-- Closed-form optimal network monitoring value for pairwise disjoint monitoring sets when
$r < |\mathcal{X}|$: both the relaxed value and the true monitoring value equal
$1 - \frac{k^*_{\mathcal{X}} - r}{S^{k^*}_{\mathcal{X}}}$. -/
theorem monitoringValue_eq_of_pairwise_disjoint_of_lt_card {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x'))
    {r : ℕ} (hr : r < Fintype.card 𝒳) :
    let C : Finset 𝒳 := Finset.univ
    relaxedValue U φ r =
        1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C ∧
      monitoringValue U φ r =
        1 - ((criticalCount U φ r C : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C := by
  classical
  set C : Finset 𝒳 := Finset.univ
  have hrC : r < C.card := by simpa [C] using hr
  have hCne : C.Nonempty := Finset.card_pos.mp (Nat.zero_lt_of_lt hrC)
  have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ (hφlt u).le
  obtain ⟨x, hmono⟩ := exists_monotone_equiv_finset U φ C
  set k := criticalCount U φ r C
  have hk1 : 1 ≤ k := one_le_criticalCount r hCne (fun y _ ↦ hUne y) hφlt
  have hkle : k ≤ C.card := criticalCount_le_card U φ r C
  let locAt : Fin k → 𝒳 := fun l ↦ (x ⟨l.1, lt_of_lt_of_le l.2 hkle⟩).1
  have hloc_inj : Function.Injective locAt := fun l₁ l₂ h ↦ by
    have hsub := x.injective (Subtype.ext h)
    ext; simpa using congrArg Fin.val hsub
  have hex_u : ∀ l : Fin k, ∃ u ∈ U (locAt l), φ u = locCriticality U φ (locAt l) :=
    fun l ↦ exists_mem_locCriticality_eq (hUne (locAt l))
  let compAt : Fin k → 𝒰 := fun l ↦ (hex_u l).choose
  have hcomp_mem : ∀ l : Fin k, compAt l ∈ U (locAt l) := fun l ↦ (hex_u l).choose_spec.1
  have hcomp_φ : ∀ l : Fin k, φ (compAt l) = locCriticality U φ (locAt l) :=
    fun l ↦ (hex_u l).choose_spec.2
  have hcomp_inj : Function.Injective compAt := fun l₁ l₂ h ↦
    hloc_inj (eq_of_mem_pairwise_disjoint hdisj (hcomp_mem l₁) (h ▸ hcomp_mem l₂))
  let T' : Finset 𝒰 := Finset.univ.image compAt
  have hT'card : T'.card = k := by rw [Finset.card_image_of_injective _ hcomp_inj, Finset.card_fin]
  have hT'ne : T'.Nonempty := Finset.card_pos.mp (hT'card ▸ hk1)
  have hT'pack : IsSetPacking U T' := by
    rw [isSetPacking_def]; intro y
    refine Finset.card_le_one.mpr fun v₁ hv₁ v₂ hv₂ ↦ ?_
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv₁).1 with ⟨l₁, -, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_inter.mp hv₂).1 with ⟨l₂, -, rfl⟩
    have hy₁ := eq_of_mem_pairwise_disjoint hdisj (hcomp_mem l₁) (Finset.mem_inter.mp hv₁).2
    have hy₂ := eq_of_mem_pairwise_disjoint hdisj (hcomp_mem l₂) (Finset.mem_inter.mp hv₂).2
    rw [hloc_inj (hy₁.trans hy₂.symm)]
  have hT'sum : harmonicWeightSum φ T' = criticalHarmonicSum U φ r C := by
    rw [harmonicWeightSum_def, Finset.sum_image fun _ _ _ _ h ↦ hcomp_inj h,
      criticalHarmonicSum_eq_of_monotone r rfl hmono]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hcomp_φ l]
  set val := 1 - ((k : ℝ) - (r : ℝ)) / criticalHarmonicSum U φ r C
  have hval_le_rel : val ≤ relaxedValue U φ r := by
    rw [relaxedValue_eq_sup_min_restrictedValue hφ1 r]
    have hrest : restrictedValue U φ r C = val :=
      restrictedValue_eq_of_lt_card hrC (fun y _ ↦ hUne y) hφlt
    have hunm : unmonitoredMin U φ C = 1 := unmonitoredMin_of_isSetCover (isSetCover_univ hUcov)
    have hmin : min (restrictedValue U φ r C) (unmonitoredMin U φ C) = val := by
      rw [hunm, min_eq_left (restrictedValue_le_one hφ1 r C), hrest]
    exact hmin ▸ Finset.le_sup' (fun D ↦ min (restrictedValue U φ r D) (unmonitoredMin U φ D))
      (Finset.mem_univ C)
  have hmon_le_val : monitoringValue U φ r ≤ val := by
    have hub := monitoringValue_le_of_isSetPacking hφlt r hT'ne hT'pack
    rwa [hT'card, hT'sum] at hub
  have hrel_le_mon : relaxedValue U φ r ≤ monitoringValue U φ r :=
    relaxedValue_le_monitoringValue hφ1 r
  exact ⟨le_antisymm (hrel_le_mon.trans hmon_le_val) hval_le_rel,
    le_antisymm hmon_le_val (hval_le_rel.trans hrel_le_mon)⟩

/-- When monitoring sets are nonempty, cover $\mathcal{U}$, and are pairwise disjoint with
$\varphi_u < 1$, the relaxed problem has zero optimality gap:
`relaxedValue U φ r = monitoringValue U φ r` for every sensor budget $r \in \mathbb{N}$. -/
theorem relaxedValue_eq_monitoringValue_of_pairwise_disjoint {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x')) (r : ℕ) :
    relaxedValue U φ r = monitoringValue U φ r := by
  by_cases hr : r < Fintype.card 𝒳
  · obtain ⟨hrel, hmon⟩ :=
      monitoringValue_eq_of_pairwise_disjoint_of_lt_card hUne hUcov hφlt hdisj hr
    exact hrel.trans hmon.symm
  · have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ (hφlt u).le
    have hCr : (Finset.univ : Finset 𝒳).card ≤ r := by simpa using Nat.le_of_not_lt hr
    have h1_le_rel : 1 ≤ relaxedValue U φ r := by
      rw [relaxedValue_eq_sup_min_restrictedValue hφ1 r]
      have hmin : min (restrictedValue U φ r Finset.univ) (unmonitoredMin U φ Finset.univ) = 1 := by
        rw [restrictedValue_eq_one_of_card_le U hφ1 hCr,
          unmonitoredMin_of_isSetCover (isSetCover_univ hUcov), min_self]
      exact hmin ▸ Finset.le_sup' (fun D ↦ min (restrictedValue U φ r D) (unmonitoredMin U φ D))
        (Finset.mem_univ Finset.univ)
    exact le_antisymm (relaxedValue_le_one hφ1 r) h1_le_rel |>.trans
      (le_antisymm (monitoringValue_le_one hφ1 r)
        (h1_le_rel.trans (relaxedValue_le_monitoringValue hφ1 r))).symm

/-- Under pairwise disjoint monitoring sets and $r < |\mathcal{X}|$, every mixed strategy $\sigma$
realizing the critical marginal profile on `Finset.univ` is globally optimal for the network
monitoring problem $(\mathcal{M})$. -/
theorem isMaxOn_monitoringObj_of_criticalMarginal_univ {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x'))
    {r : ℕ} (hr : r < Fintype.card 𝒳)
    {x : Fin (Finset.univ : Finset 𝒳).card ≃ ↥(Finset.univ : Finset 𝒳)}
    (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1))
    {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)}
    (hcrit : IsCriticalMarginal U φ r Finset.univ x σ) :
    IsMaxOn (monitoringObj U φ r) Set.univ σ ∧
      monitoringObj U φ r σ = monitoringValue U φ r := by
  have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ (hφlt u).le
  have hrC : r < (Finset.univ : Finset 𝒳).card := by simpa using hr
  obtain ⟨_, hrest_opt⟩ :=
    isMaxOn_restrictedObj_of_criticalMarginal hrC (fun y _ ↦ hUne y) hφlt hmono hcrit
  have hmin_le := min_restrictedValue_le_relaxedObj_of_nodeBasis_subset hφ1
    (Finset.subset_univ (nodeBasis σ)) hrest_opt
  rw [unmonitoredMin_of_isSetCover (isSetCover_univ hUcov),
    min_eq_left (restrictedValue_le_one hφ1 r Finset.univ),
    restrictedValue_eq_of_lt_card hrC (fun y _ ↦ hUne y) hφlt] at hmin_le
  obtain ⟨_, hmon_val⟩ :=
    monitoringValue_eq_of_pairwise_disjoint_of_lt_card hUne hUcov hφlt hdisj hr
  have heq : monitoringObj U φ r σ = monitoringValue U φ r :=
    le_antisymm (monitoringObj_le_monitoringValue U φ r σ)
      (hmon_val ▸ hmin_le.trans (relaxedObj_le_monitoringObj hφ1 r σ))
  exact ⟨fun τ _ ↦ heq.symm ▸ monitoringObj_le_monitoringValue U φ r τ, heq⟩

/-- Under pairwise disjoint monitoring sets and $r < |\mathcal{X}|$, there exists an optimal mixed
monitoring strategy of $(\mathcal{M})$ realizing the critical marginal profile on `Finset.univ`
with support cardinality at most $k^*_{\mathcal{X}} + 1$. -/
theorem exists_optimal_monitoringStrategy_of_pairwise_disjoint {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : ∀ u, φ u < 1) (hdisj : Pairwise fun x x' : 𝒳 ↦ Disjoint (U x) (U x'))
    {r : ℕ} (hr : r < Fintype.card 𝒳)
    {x : Fin (Finset.univ : Finset 𝒳).card ≃ ↥(Finset.univ : Finset 𝒳)}
    (hmono : Monotone (fun i ↦ locCriticality U φ (x i).1)) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      IsCriticalMarginal U φ r Finset.univ x σ ∧
        IsMaxOn (monitoringObj U φ r) Set.univ σ ∧
        monitoringObj U φ r σ = monitoringValue U φ r ∧
        σ.weights.support.card ≤ criticalCount U φ r Finset.univ + 1 := by
  have hrC : r < (Finset.univ : Finset 𝒳).card := by simpa using hr
  obtain ⟨σ, hcrit, -, -, hsupp⟩ := exists_isCriticalMarginal hrC (fun y _ ↦ hUne y) hφlt hmono
  obtain ⟨hmax, hval⟩ :=
    isMaxOn_monitoringObj_of_criticalMarginal_univ hUne hUcov hφlt hdisj hr hmono hcrit
  exact ⟨σ, hcrit, hmax, hval, hsupp⟩

end NonOverlappingMonitoringSets

section HomogeneousSecurityLevels

variable {𝒰 𝒳 : Type*}

private lemma locCriticality_eq_of_const {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    (hφ : ∀ u : 𝒰, φ u = φ₀) {x : 𝒳} (hx : (U x).Nonempty) :
    locCriticality U φ x = φ₀ := by
  have hfn : φ = fun _ ↦ φ₀ := funext hφ
  rw [locCriticality_of_nonempty hx, hfn, Finset.inf'_const]

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$, every location in a subset
$C \subseteq \mathcal{X}$ with nonempty monitoring sets is critical: $k^*_C = |C|$. -/
theorem criticalCount_eq_card_of_const {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    {C : Finset 𝒳} (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : φ₀ < 1)
    (hφ : ∀ u : 𝒰, φ u = φ₀) (r : ℕ) :
    criticalCount U φ r C = C.card := by
  refine le_antisymm (criticalCount_le_card U φ r C) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨e, hmono⟩ := exists_monotone_equiv_finset U φ C
  have hstrict := locCriticality_lt_of_criticalCount_lt r hUne (fun u ↦ hφ u ▸ hφlt) rfl hmono hlt
  rw [locCriticality_eq_of_const hφ (hUne _ (e _).2),
    locCriticality_eq_of_const hφ (hUne _ (e _).2)] at hstrict
  exact lt_irrefl φ₀ hstrict

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$, the critical harmonic sum on
$C \subseteq \mathcal{X}$ equals $|C| (1 - \varphi_0)^{-1}$. -/
theorem criticalHarmonicSum_eq_of_const {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    {C : Finset 𝒳} (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : φ₀ < 1)
    (hφ : ∀ u : 𝒰, φ u = φ₀) (r : ℕ) :
    criticalHarmonicSum U φ r C = (C.card : ℝ) * (1 - φ₀)⁻¹ := by
  obtain ⟨e, hmono⟩ := exists_monotone_equiv_finset U φ C
  rw [criticalHarmonicSum_eq_of_monotone r rfl hmono]
  have hterm : ∀ l : Fin (criticalCount U φ r C),
      (1 - locCriticality U φ (e ⟨l.1, lt_of_lt_of_le l.2 (criticalCount_le_card U φ r C)⟩).1)⁻¹ =
        (1 - φ₀)⁻¹ := fun l ↦ by
    rw [locCriticality_eq_of_const hφ (hUne _ (e _).2)]
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, criticalCount_eq_card_of_const hUne hφlt hφ r,
    nsmul_eq_mul]

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$, the critical marginal profile on
$C \subseteq \mathcal{X}$ assigns uniform inclusion probability $r / |C|$ to every $x \in C$ and
$0$ outside $C$. -/
theorem criticalMarginal_eq_of_const [DecidableEq 𝒳] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    {C : Finset 𝒳} (hUne : ∀ x ∈ C, (U x).Nonempty) (hφlt : φ₀ < 1)
    (hφ : ∀ u : 𝒰, φ u = φ₀) (r : ℕ) (e : Fin C.card ≃ ↥C) (y : 𝒳) :
    criticalMarginal U φ r C e y = if y ∈ C then (r : ℝ) / (C.card : ℝ) else 0 := by
  by_cases hy : y ∈ C
  · simp only [hy, ↓reduceIte]
    set i := e.symm ⟨y, hy⟩
    have hy_eq : (e i).1 = y := by simp [i]
    rw [← hy_eq, criticalMarginal_apply_coe]
    have hk : criticalCount U φ r C = C.card := criticalCount_eq_card_of_const hUne hφlt hφ r
    simp only [hk, i.2, ↓reduceIte, criticalHarmonicSum_eq_of_const hUne hφlt hφ r,
      locCriticality_eq_of_const hφ (hUne _ (e i).2)]
    have hCpos : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨y, hy⟩).ne'
    have hδne : 1 - φ₀ ≠ 0 := (sub_pos.mpr hφlt).ne'
    field_simp [hCpos, hδne]; ring
  · simp [hy]

private lemma restrictedValue_eq_min_of_const [Fintype 𝒳] [DecidableEq 𝒳]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ} (hUne : ∀ x : 𝒳, (U x).Nonempty)
    (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀) (r : ℕ) {C : Finset 𝒳} (hC : C.Nonempty) :
    restrictedValue U φ r C = min 1 (φ₀ + (1 - φ₀) * ((r : ℝ) / (C.card : ℝ))) := by
  have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hC)
  have hδpos : 0 < 1 - φ₀ := sub_pos.mpr hφlt
  by_cases hr : r < C.card
  · rw [restrictedValue_eq_of_lt_card hr (fun x _ ↦ hUne x) (fun u ↦ hφ u ▸ hφlt),
      criticalCount_eq_card_of_const (fun x _ ↦ hUne x) hφlt hφ r,
      criticalHarmonicSum_eq_of_const (fun x _ ↦ hUne x) hφlt hφ r]
    have hval : 1 - ((C.card : ℝ) - (r : ℝ)) / ((C.card : ℝ) * (1 - φ₀)⁻¹) =
        φ₀ + (1 - φ₀) * ((r : ℝ) / (C.card : ℝ)) := by
      field_simp [hCpos.ne', hδpos.ne']; ring
    have hle1 : φ₀ + (1 - φ₀) * ((r : ℝ) / (C.card : ℝ)) ≤ 1 := by
      have hdiv : (r : ℝ) / (C.card : ℝ) ≤ 1 :=
        (div_le_one hCpos).mpr (by exact_mod_cast hr.le)
      nlinarith
    rw [hval, min_eq_right hle1]
  · have hCr : C.card ≤ r := Nat.le_of_not_lt hr
    rw [restrictedValue_eq_one_of_card_le U (fun u ↦ hφ u ▸ hφlt.le) hCr]
    have hge1 : 1 ≤ φ₀ + (1 - φ₀) * ((r : ℝ) / (C.card : ℝ)) := by
      have hdiv : 1 ≤ (r : ℝ) / (C.card : ℝ) :=
        (one_le_div hCpos).mpr (by exact_mod_cast hCr)
      nlinarith
    rw [min_eq_left hge1]

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$ and sensor budget $r \le n^*$,
the optimal relaxed value equals $\varphi_0 + (1 - \varphi_0) \frac{r}{n^*}$. -/
theorem relaxedValue_eq_of_const [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳]
    [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀) {r : ℕ} (hr : r ≤ minSetCoverCard U) :
    relaxedValue U φ r = φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ)) := by
  have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ hφ u ▸ hφlt.le
  have hδpos : 0 < 1 - φ₀ := sub_pos.mpr hφlt
  have hn_pos : (0 : ℝ) < (minSetCoverCard U : ℝ) := Nat.cast_pos.mpr (minSetCoverCard_pos hUcov)
  set target := φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ))
  have htarget_le_one : target ≤ 1 := by
    have hdiv : (r : ℝ) / (minSetCoverCard U : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast hr)
    dsimp [target]; nlinarith
  have hφ₀_le_target : φ₀ ≤ target :=
    le_add_of_nonneg_right (mul_nonneg hδpos.le (div_nonneg (Nat.cast_nonneg r) hn_pos.le))
  rw [relaxedValue_eq_sup_min_restrictedValue hφ1 r]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun C _ ↦ ?_) ?_
  · by_cases hcov : IsSetCover U C
    · have hCne : C.Nonempty := by
        obtain ⟨u₀⟩ := ‹Nonempty 𝒰›
        obtain ⟨x₀, hx₀, -⟩ := isSetCover_iff.mp hcov u₀
        exact ⟨x₀, hx₀⟩
      have hn_le : (minSetCoverCard U : ℝ) ≤ (C.card : ℝ) := by
        exact_mod_cast minSetCoverCard_le_of_isSetCover hcov
      have hdiv_le : (r : ℝ) / (C.card : ℝ) ≤ (r : ℝ) / (minSetCoverCard U : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg r) hn_pos hn_le
      rw [unmonitoredMin_of_isSetCover hcov, min_eq_left (restrictedValue_le_one hφ1 r C),
        restrictedValue_eq_min_of_const hUne hφlt hφ r hCne]
      exact (min_le_right _ _).trans (by dsimp [target]; nlinarith)
    · have hsdiff : (Finset.univ \ monitoredSet U C).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.sdiff_eq_empty_iff_subset,
          Finset.univ_subset_iff]
        rwa [isSetCover_def] at hcov
      obtain ⟨u₀, hu₀⟩ := hsdiff
      exact (min_le_right _ _).trans
        ((unmonitoredMin_le_of_not_mem (Finset.mem_sdiff.mp hu₀).2).trans
          (hφ u₀ ▸ hφ₀_le_target))
  · obtain ⟨C₀, hC₀cov, hC₀card⟩ := exists_isSetCover_card_eq_minSetCoverCard hUcov
    have hC₀ne : C₀.Nonempty := Finset.card_pos.mp (hC₀card.symm ▸ minSetCoverCard_pos hUcov)
    have hval : min (restrictedValue U φ r C₀) (unmonitoredMin U φ C₀) = target := by
      rw [unmonitoredMin_of_isSetCover hC₀cov, min_eq_left (restrictedValue_le_one hφ1 r C₀),
        restrictedValue_eq_min_of_const hUne hφlt hφ r hC₀ne, hC₀card,
        min_eq_right htarget_le_one]
    exact hval ▸ Finset.le_sup' (fun D ↦ min (restrictedValue U φ r D) (unmonitoredMin U φ D))
      (Finset.mem_univ C₀)

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$, the optimal network monitoring
value is at most $\min\{1, \varphi_0 + (1 - \varphi_0) \frac{r}{m^*}\}$ for every $r \in
\mathbb{N}$. -/
theorem monitoringValue_le_of_const [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [Nonempty 𝒰]
    {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ} (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀)
    (r : ℕ) :
    monitoringValue U φ r ≤
      min 1 (φ₀ + (1 - φ₀) * ((r : ℝ) / (maxSetPackingCard U : ℝ))) := by
  refine le_min (monitoringValue_le_one (fun u ↦ hφ u ▸ hφlt.le) r) ?_
  obtain ⟨T, hTpack, hTcard⟩ := exists_isSetPacking_card_eq_maxSetPackingCard U
  have hm_pos : 0 < maxSetPackingCard U := maxSetPackingCard_pos U
  have hTne : T.Nonempty := Finset.card_pos.mp (hTcard.symm ▸ hm_pos)
  have hub := monitoringValue_le_of_isSetPacking (fun u ↦ hφ u ▸ hφlt) r hTne hTpack
  have hsum : harmonicWeightSum φ T = (maxSetPackingCard U : ℝ) * (1 - φ₀)⁻¹ := by
    rw [harmonicWeightSum_def, Finset.sum_congr rfl fun u _ ↦ by rw [hφ u],
      Finset.sum_const, hTcard, nsmul_eq_mul]
  rw [hTcard, hsum] at hub
  have hmR : (maxSetPackingCard U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hδne : 1 - φ₀ ≠ 0 := (sub_pos.mpr hφlt).ne'
  have heq : 1 - ((maxSetPackingCard U : ℝ) - (r : ℝ)) /
      ((maxSetPackingCard U : ℝ) * (1 - φ₀)⁻¹) =
        φ₀ + (1 - φ₀) * ((r : ℝ) / (maxSetPackingCard U : ℝ)) := by
    field_simp [hmR, hδne]; ring
  exact hub.trans_eq heq

/-- Closed-form lower and upper bounds on the optimal network monitoring value under homogeneous
security levels $\varphi_u = \varphi_0 < 1$ and $r \le n^*$:
$z^*_{(\overline{\mathcal{M}})} = \varphi_0 + (1 - \varphi_0) \frac{r}{n^*} \le z^*_{(\mathcal{M})}
\le \min\{1, \varphi_0 + (1 - \varphi_0) \frac{r}{m^*}\}$. -/
theorem homogeneous_monitoringValue_bounds [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳] [DecidableEq 𝒳]
    [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x)
    (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀) {r : ℕ} (hr : r ≤ minSetCoverCard U) :
    relaxedValue U φ r = φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ)) ∧
      φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ)) ≤ monitoringValue U φ r ∧
      monitoringValue U φ r ≤
        min 1 (φ₀ + (1 - φ₀) * ((r : ℝ) / (maxSetPackingCard U : ℝ))) := by
  have hrel := relaxedValue_eq_of_const hUne hUcov hφlt hφ hr
  exact ⟨hrel, hrel ▸ relaxedValue_le_monitoringValue (fun u ↦ hφ u ▸ hφlt.le) r,
    monitoringValue_le_of_const hφlt hφ r⟩

/-- Under homogeneous security levels $\varphi_u = \varphi_0 < 1$, any mixed strategy monitoring
each location in a minimum set cover $C$ with probability $r / n^*$ and $0$ outside $C$ (for
$r \le n^*$) is globally optimal for the relaxed problem and guarantees expected post-security at
least $\varphi_0 + (1 - \varphi_0) \frac{r}{n^*}$ across all components. -/
theorem isMaxOn_relaxedObj_of_uniform_minSetCover [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    [DecidableEq 𝒳] [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀)
    {C : Finset 𝒳} (hcov : IsSetCover U C) (hcard : C.card = minSetCoverCard U)
    {r : ℕ} (hr : r ≤ minSetCoverCard U) {σ : Convexity.StdSimplex ℝ (Action 𝒳 r)}
    (hmarg : ∀ x : 𝒳,
      marginalProb σ x = if x ∈ C then (r : ℝ) / (minSetCoverCard U : ℝ) else 0) :
    IsMaxOn (relaxedObj U φ r) Set.univ σ ∧
      relaxedObj U φ r σ = relaxedValue U φ r ∧
      φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ)) ≤ monitoringObj U φ r σ := by
  have hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x := fun u ↦ by
    obtain ⟨x, _, hux⟩ := isSetCover_iff.mp hcov u
    exact ⟨x, hux⟩
  have hφ1 : ∀ u, φ u ≤ 1 := fun u ↦ hφ u ▸ hφlt.le
  have hn_pos : 0 < minSetCoverCard U := minSetCoverCard_pos hUcov
  have hCne : C.Nonempty := Finset.card_pos.mp (hcard.symm ▸ hn_pos)
  have hsub : nodeBasis σ ⊆ C := fun x hx ↦ by
    rw [mem_nodeBasis_iff_marginalProb_pos, hmarg x] at hx
    by_contra hxC; simp [hxC] at hx
  set target := φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ))
  have htarget_le_one : target ≤ 1 := by
    have hdiv : (r : ℝ) / (minSetCoverCard U : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by exact_mod_cast hr)
    have : 0 < 1 - φ₀ := sub_pos.mpr hφlt
    dsimp [target]; nlinarith
  have hrest_σ : restrictedObj U φ r C σ = target := by
    rw [restrictedObj_of_nonempty _ _ _ hCne]
    have hpt : ∀ x ∈ C, expectedLocPostSecurity U φ σ x = target := fun x hx ↦ by
      rw [expectedLocPostSecurity_eq, locCriticality_eq_of_const hφ (hUne x), hmarg x]
      simp [hx, target]
    rw [Finset.inf'_congr hCne rfl hpt, Finset.inf'_const]
  have hrest_val : restrictedValue U φ r C = target := by
    rw [restrictedValue_eq_min_of_const hUne hφlt hφ r hCne, hcard, min_eq_right htarget_le_one]
  have hmin_le := min_restrictedValue_le_relaxedObj_of_nodeBasis_subset hφ1 hsub
    (hrest_σ.trans hrest_val.symm)
  rw [unmonitoredMin_of_isSetCover hcov, min_eq_left (restrictedValue_le_one hφ1 r C),
    hrest_val] at hmin_le
  have hrel_val := relaxedValue_eq_of_const hUne hUcov hφlt hφ hr
  have heq : relaxedObj U φ r σ = relaxedValue U φ r :=
    le_antisymm (relaxedObj_le_relaxedValue U φ r σ) (hrel_val ▸ hmin_le)
  exact ⟨fun τ _ ↦ heq.symm ▸ relaxedObj_le_relaxedValue U φ r τ, heq,
    hmin_le.trans (relaxedObj_le_monitoringObj hφ1 r σ)⟩

/-- For any minimum set cover $C^*$ and sensor budget $r \le n^*$ under homogeneous security levels
$\varphi_u = \varphi_0 < 1$, there exists a mixed strategy supported in $C^*$ of support size at
most $n^* + 1$ that monitors each location in $C^*$ with uniform marginal probability $r / n^*$,
maximizes `relaxedObj U φ r`, and achieves monitoring objective at least
$\varphi_0 + (1 - \varphi_0) \frac{r}{n^*}$. -/
theorem exists_uniform_minSetCover_strategy [Fintype 𝒰] [DecidableEq 𝒰] [Fintype 𝒳]
    [DecidableEq 𝒳] [Nonempty 𝒰] {U : 𝒳 → Finset 𝒰} {φ : 𝒰 → ℝ} {φ₀ : ℝ}
    (hUne : ∀ x : 𝒳, (U x).Nonempty) (hφlt : φ₀ < 1) (hφ : ∀ u : 𝒰, φ u = φ₀)
    {C : Finset 𝒳} (hcov : IsSetCover U C) (hcard : C.card = minSetCoverCard U)
    {r : ℕ} (hr : r ≤ minSetCoverCard U) :
    ∃ σ : Convexity.StdSimplex ℝ (Action 𝒳 r),
      (∀ x : 𝒳, marginalProb σ x = if x ∈ C then (r : ℝ) / (minSetCoverCard U : ℝ) else 0) ∧
        nodeBasis σ ⊆ C ∧
        σ.weights.support.card ≤ minSetCoverCard U + 1 ∧
        IsMaxOn (relaxedObj U φ r) Set.univ σ ∧
        relaxedObj U φ r σ = relaxedValue U φ r ∧
        φ₀ + (1 - φ₀) * ((r : ℝ) / (minSetCoverCard U : ℝ)) ≤ monitoringObj U φ r σ := by
  classical
  have hUcov : ∀ u : 𝒰, ∃ x : 𝒳, u ∈ U x := fun u ↦
    let ⟨x, _, hux⟩ := isSetCover_iff.mp hcov u; ⟨x, hux⟩
  have hn_pos : (0 : ℝ) < (minSetCoverCard U : ℝ) := Nat.cast_pos.mpr (minSetCoverCard_pos hUcov)
  let ρ : 𝒳 → ℝ := fun x ↦ if x ∈ C then (r : ℝ) / (minSetCoverCard U : ℝ) else 0
  have hρ0 : ∀ x : 𝒳, 0 ≤ ρ x := fun x ↦ by
    dsimp [ρ]; split_ifs; exacts [div_nonneg (Nat.cast_nonneg r) hn_pos.le, le_rfl]
  have hρ1 : ∀ x : 𝒳, ρ x ≤ 1 := fun x ↦ by
    dsimp [ρ]; split_ifs; exacts [(div_le_one hn_pos).mpr (by exact_mod_cast hr), zero_le_one]
  have hρsum : ∑ x : 𝒳, ρ x = (r : ℝ) := by
    dsimp [ρ]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, hcard, nsmul_eq_mul, mul_div_cancel₀ _ hn_pos.ne']
  obtain ⟨σ, hmarg, hsupp⟩ :=
    Optimization.exists_stdSimplex_finsetMarginal_card_le r ρ hρ0 hρ1 hρsum
  have hmarg' : ∀ x : 𝒳,
      marginalProb σ x = if x ∈ C then (r : ℝ) / (minSetCoverCard U : ℝ) else 0 :=
    fun x ↦ (marginalProb_def σ x).trans (hmarg x)
  have hbasis : nodeBasis σ ⊆ C := fun x hx ↦ by
    rw [mem_nodeBasis_iff_marginalProb_pos, hmarg' x] at hx; by_contra hxC; simp [hxC] at hx
  have hfilt_le : (Finset.univ.filter fun x : 𝒳 ↦ ρ x ≠ 0).card ≤ minSetCoverCard U :=
    hcard ▸ Finset.card_le_card fun x hx ↦ by
      by_contra hxC; exact (Finset.mem_filter.mp hx).2 (by simp [ρ, hxC])
  obtain ⟨hmax, heq, hmon_lb⟩ :=
    isMaxOn_relaxedObj_of_uniform_minSetCover hUne hφlt hφ hcov hcard hr hmarg'
  exact ⟨σ, hmarg', hbasis, hsupp.trans (Nat.add_le_add_right hfilt_le 1), hmax, heq, hmon_lb⟩

end HomogeneousSecurityLevels

end Papers.arxiv_2304_04131
