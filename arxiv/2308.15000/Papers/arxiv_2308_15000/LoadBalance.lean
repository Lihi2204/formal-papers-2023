module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joanne L. Hall, Wayne Kelly, Yu-Chu Tian,
   "Optimal Data Distribution for Big-Data All-to-All Comparison using Finite Projective and
   Affine Planes", arXiv:2308.15000, https://arxiv.org/abs/2308.15000v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15000.BlockDesigns
public import Papers.arxiv_2308_15000.Planes

import PaperLib.Combinatorics.Optimization.IncidenceMatrix
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Item-Level All-to-All Comparison Load Balancing and Single-Failure Fault Tolerance

This module formalizes item-level All-to-All Comparison (ATAC) task scheduling, load balancing,
effective load balancing, projective and affine plane optimal load-balanced data distributions, and
single-machine fault tolerance under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_15000.ComparisonTask`, `Papers.arxiv_2308_15000.card_comparisonTask`,
  `Papers.arxiv_2308_15000.natCard_comparisonTask`, `Papers.arxiv_2308_15000.HoldsItem`,
  `Papers.arxiv_2308_15000.IsLocalSchedule`,
  `Papers.arxiv_2308_15000.IsLocalSchedule.sched_eq_of_unique_machine`,
  `Papers.arxiv_2308_15000.exists_isLocalSchedule_iff`:
  unordered distinct item pairs `{p : Sym2 U // ¬ p.IsDiag}` of cardinality `(|U|).choose 2`,
  item-level machine placement `D i (grp u) ≠ 0`, data-local comparison schedules, forced
  single-machine assignment, and pairwise item-locality characterization.
- `Papers.arxiv_2308_15000.machineLoad`, `Papers.arxiv_2308_15000.sum_machineLoad_eq`,
  `Papers.arxiv_2308_15000.IsLoadBalanced`,
  `Papers.arxiv_2308_15000.IsEffectivelyLoadBalanced`,
  `Papers.arxiv_2308_15000.exists_isLoadBalanced_imp_card_dvd`,
  `Papers.arxiv_2308_15000.isEffectivelyLoadBalanced_and_dvd_iff_isLoadBalanced`:
  comparison task count per machine, work conservation `∑ i, load(i) = (|U|).choose 2`, exact and
  effective load balancing, divisibility necessity `|M| ∣ (|U|).choose 2`, and promotion under
  divisibility.
- `Papers.arxiv_2308_15000.IsUniformGroupPartition`,
  `Papers.arxiv_2308_15000.bibd_exists_isEffectivelyLoadBalanced`,
  `Papers.arxiv_2308_15000.bibd_prod_exists_isEffectivelyLoadBalanced`:
  uniform `q`-item group partitions and constructive existence (via Heller–Tompkins total
  unimodularity and Hoffman–Kruskal integrality) of a data-local effectively load-balanced schedule
  for every `2-(v, k, 1)` design, promoting to `IsLoadBalanced` whenever `|M| ∣ (v * q).choose 2`.
- `Papers.arxiv_2308_15000.lineBlocks`,
  `Papers.arxiv_2308_15000.isBIBD_lineBlocks_projectivePlane`,
  `Papers.arxiv_2308_15000.isBIBD_lineBlocks_affinePlane`,
  `Papers.arxiv_2308_15000.projectivePlane_optimal_and_isLoadBalanced`,
  `Papers.arxiv_2308_15000.affinePlane_optimal_and_isEffectivelyLoadBalanced`,
  `Papers.arxiv_2308_15000.affinePlane_exists_isLoadBalanced_iff`,
  `Papers.arxiv_2308_15000.ag2_two_q2_not_isLoadBalanced`:
  Steiner `2`-design bridges for finite projective and affine planes, unconditional exact load
  balancing and minimal storage limit on finite projective planes for every `q`, effective load
  balancing and exact criterion `(n ^ 2 + n) ∣ (n ^ 2 * q).choose 2` on finite affine planes, and
  the `AG(2, 2)` (`q = 2`, `28` comparisons on `6` machines) witness.
- `Papers.arxiv_2308_15000.IsSingleFailureTolerant`,
  `Papers.arxiv_2308_15000.bibd_isSingleFailureTolerant`,
  `Papers.arxiv_2308_15000.projectivePlane_isSingleFailureTolerant`,
  `Papers.arxiv_2308_15000.affinePlane_isSingleFailureTolerant`,
  `Papers.arxiv_2308_15000.fig1Matrix_isSingleFailureTolerant`,
  `Papers.arxiv_2308_15000.bibd_one_not_pairLocal_after_failure`,
  `Papers.arxiv_2308_15000.fig1_atac_loadBalanced_and_faultTolerant`:
  single-machine fault tolerance for incomplete BIBDs, projective planes, affine planes, and
  `fig1Matrix`, post-failure loss of pairwise co-locality, and joint intended-domain benchmarks.

## Source correspondence

- `09-LoadBalance.tex`:
  - Comparison tasks, forced single-machine assignment, load balancing, divisibility necessity, and
    effective load balancing (lines 9–18): `ComparisonTask`, `card_comparisonTask`,
    `natCard_comparisonTask`, `HoldsItem`, `IsLocalSchedule`,
    `IsLocalSchedule.sched_eq_of_unique_machine`, `exists_isLocalSchedule_iff`, `machineLoad`,
    `sum_machineLoad_eq`, `IsLoadBalanced`, `IsEffectivelyLoadBalanced`,
    `IsLoadBalanced.isEffectivelyLoadBalanced`, `exists_isLoadBalanced_imp_card_dvd`,
    `isEffectivelyLoadBalanced_and_dvd_iff_isLoadBalanced`.
  - Theorem 14 (`\label{thm:dist}`, lines 24–38): `IsUniformGroupPartition`,
    `bibd_exists_isEffectivelyLoadBalanced`, `bibd_prod_exists_isEffectivelyLoadBalanced`.
  - Corollary 15 (lines 40–44): `isBIBD_lineBlocks_projectivePlane`,
    `isBIBD_lineBlocks_affinePlane`, `projectivePlane_card_dvd_choose_two`,
    `projectivePlane_optimal_and_isLoadBalanced`,
    `affinePlane_optimal_and_isEffectivelyLoadBalanced`,
    `affinePlane_exists_isLoadBalanced_iff`, `affinePlane_card_dvd_choose_two_one`,
    `ag2_two_q2_not_isLoadBalanced`.
  - Fault tolerance and post-failure pairwise locality remark (lines 64–71):
    `IsSingleFailureTolerant`, `IsSingleFailureTolerant.exists_holdsItem_ne`,
    `isSingleFailureTolerant_incidenceMatrix_iff`, `bibd_isSingleFailureTolerant`,
    `projectivePlane_isSingleFailureTolerant`, `affinePlane_isSingleFailureTolerant`,
    `fig1Matrix_isSingleFailureTolerant`, `bibd_one_not_pairLocal_after_failure`,
    `fig1_atac_loadBalanced_and_faultTolerant`, `fanoPlane_joint_benchmark`,
    `ag2_three_joint_benchmark`.
- `07-BIBD.tex`:
  - Plane design parameters (line 19): `isBIBD_lineBlocks_projectivePlane`,
    `not_isBIBD_lineBlocks_projectivePlane_order`, `isBIBD_lineBlocks_affinePlane`.

## Formalization Notes

- **Exact vs. effective load balancing on affine planes in Corollary 15 (`arXiv:2308.15000v1`,
  `09-LoadBalance.tex`, lines 17 and 42–44)**: Line 17 observes that exact load balancing requires
  `m ∣ (|U|).choose 2` and defines *effective load balancing* (`pairwise load difference ≤ 1`).
  Theorem 14 proves effective load balancing for `2-(v, k, 1)` designs, while
  Corollary 15 writes *"can be load balanced"* for both projective and affine planes. On a
  projective plane of order `n`, `m = n ^ 2 + n + 1` is odd and divides
  `((n ^ 2 + n + 1) * q).choose 2` for every `q`, so exact `IsLoadBalanced` holds unconditionally
  (`projectivePlane_optimal_and_isLoadBalanced`). On an affine plane of order `n`, `m = n ^ 2 + n`
  is even: effective load balancing holds for every `q`
  (`affinePlane_optimal_and_isEffectivelyLoadBalanced`), and exact `IsLoadBalanced` holds iff
  `(n ^ 2 + n) ∣ (n ^ 2 * q).choose 2`, failing on `AG(2, 2)` at `q = 2` (`6 ∤ 28`,
  `ag2_two_q2_not_isLoadBalanced`).
- **Inline prose block-size typo for projective planes (`arXiv:2308.15000v1`, `07-BIBD.tex`,
  line 19)**: Line 19 writes *"Projective planes are `2-(n^2+n+1, n, 1)` designs"*, whereas each
  line of a projective plane of order `n` contains `n + 1` points, making it a
  `2-(n ^ 2 + n + 1, n + 1, 1)` design (`isBIBD_lineBlocks_projectivePlane`,
  `not_isBIBD_lineBlocks_projectivePlane_order`).
-/

@[expose] public section

open scoped Matrix LinearAlgebra.Projectivization
namespace Papers.arxiv_2308_15000

/-! ### Unordered distinct item pairs, item placement, and data-local schedules -/

/-- Carrier of all-to-all comparison tasks on an item type `U`, represented canonically as
unordered pairs of distinct items `{p : Sym2 U // ¬ p.IsDiag}`. -/
abbrev ComparisonTask (U : Type*) : Type _ := {p : Sym2 U // ¬ p.IsDiag}
/-- Construct a `ComparisonTask U` from two distinct items `u₁ ≠ u₂`. -/
def ComparisonTask.mkOfNe {U : Type*} {u₁ u₂ : U} (hne : u₁ ≠ u₂) : ComparisonTask U :=
  ⟨s(u₁, u₂), Sym2.mk_isDiag_iff.not.mpr hne⟩
/-- Definitional unfolding of `ComparisonTask.mkOfNe`. -/
lemma ComparisonTask.mkOfNe_def {U : Type*} {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    ComparisonTask.mkOfNe hne = ⟨s(u₁, u₂), Sym2.mk_isDiag_iff.not.mpr hne⟩ := rfl
/-- Underlying unordered pair of `ComparisonTask.mkOfNe hne`. -/
@[simp, grind =] lemma ComparisonTask.coe_mkOfNe {U : Type*} {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    (ComparisonTask.mkOfNe hne : Sym2 U) = s(u₁, u₂) := rfl
/-- Commutativity of `ComparisonTask.mkOfNe` in its two item arguments. -/
lemma ComparisonTask.mkOfNe_comm {U : Type*} {u₁ u₂ : U} (hne : u₁ ≠ u₂) :
    ComparisonTask.mkOfNe hne = ComparisonTask.mkOfNe hne.symm := Subtype.ext Sym2.eq_swap
/-- Every comparison task arises as `ComparisonTask.mkOfNe hne` for two distinct items `u₁ ≠ u₂`. -/
lemma ComparisonTask.exists_rep {U : Type*} (t : ComparisonTask U) :
    ∃ (u₁ u₂ : U) (hne : u₁ ≠ u₂), t = ComparisonTask.mkOfNe hne := by
  rcases t with ⟨p, hp⟩
  induction p with | h u₁ u₂ => exact ⟨u₁, u₂, Sym2.mk_isDiag_iff.not.mp hp, rfl⟩

private lemma sym2_toFinset_injective {U : Type*} [DecidableEq U] :
    Function.Injective (Sym2.toFinset : Sym2 U → Finset U) := fun _ _ heq ↦
  Sym2.ext fun u ↦ by rw [← Sym2.mem_toFinset, heq, Sym2.mem_toFinset]

/-- On a finite decidable item type `U`, the number of comparison tasks equals
`(Fintype.card U).choose 2`. -/
theorem card_comparisonTask (U : Type*) [Fintype U] [DecidableEq U] :
    Fintype.card (ComparisonTask U) = (Fintype.card U).choose 2 := by
  let toPow : ComparisonTask U → {S : Finset U // S ∈ (Finset.univ : Finset U).powersetCard 2} :=
    fun t ↦ ⟨t.1.toFinset, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Sym2.card_toFinset]; split_ifs with h; exacts [(t.2 h).elim, rfl]⟩⟩
  have hbij : Function.Bijective toPow := by
    refine ⟨fun _ _ h ↦ Subtype.ext (sym2_toFinset_injective (congrArg Subtype.val h)), ?_⟩
    rintro ⟨S, hS⟩
    obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2
    exact ⟨ComparisonTask.mkOfNe hne, Subtype.ext (by ext u; simp [toPow, ComparisonTask.mkOfNe])⟩
  calc Fintype.card (ComparisonTask U)
      = Fintype.card {S : Finset U // S ∈ (Finset.univ : Finset U).powersetCard 2} :=
        Fintype.card_of_bijective hbij
    _ = ((Finset.univ : Finset U).powersetCard 2).card := Fintype.card_coe _
    _ = (Fintype.card U).choose 2 := by simp [Finset.card_powersetCard]

/-- Decidability-free `Nat.card` formula `Nat.card (ComparisonTask U) = (Fintype.card U).choose 2`
for any finite item type `U`. -/
theorem natCard_comparisonTask (U : Type*) [Fintype U] :
    Nat.card (ComparisonTask U) = (Fintype.card U).choose 2 := by
  classical exact Nat.card_eq_fintype_card.trans (card_comparisonTask U)

/-- Under data-distribution matrix `D : Matrix M X ℝ` and item-to-group map `grp : U → X`, machine
`i : M` holds data item `u : U` when entry `D i (grp u)` is nonzero. -/
def HoldsItem {U M X : Type*} (D : Matrix M X ℝ) (grp : U → X) (i : M) (u : U) : Prop :=
  D i (grp u) ≠ 0
/-- Definitional unfolding of `HoldsItem`. -/
lemma holdsItem_def {U M X : Type*} (D : Matrix M X ℝ) (grp : U → X) (i : M) (u : U) :
    HoldsItem D grp i u = (D i (grp u) ≠ 0) := rfl
/-- Characterization of `HoldsItem`. -/
@[grind =] lemma holdsItem_iff {U M X : Type*} {D : Matrix M X ℝ} {grp : U → X} {i : M}
    {u : U} : HoldsItem D grp i u ↔ D i (grp u) ≠ 0 := Iff.rfl
/-- For a `0`-`1` matrix `D`, `HoldsItem D grp i u` holds iff `D i (grp u) = 1`. -/
lemma IsZeroOneMatrix.holdsItem_iff_eq_one {U M X : Type*} {D : Matrix M X ℝ}
    (hD : IsZeroOneMatrix D) (grp : U → X) (i : M) (u : U) :
    HoldsItem D grp i u ↔ D i (grp u) = 1 :=
  (hD.eq_one_iff_ne_zero i (grp u)).symm
/-- Under `BlockIncidence.incidenceMatrix ℝ blocks`, machine `i` holds item `u` iff `grp u` lies in
`blocks i`. -/
@[simp, grind =] theorem holdsItem_incidenceMatrix_iff {U M X : Type*} (blocks : M → Finset X)
    (grp : U → X) (i : M) (u : U) :
    HoldsItem (BlockIncidence.incidenceMatrix ℝ blocks) grp i u ↔ grp u ∈ blocks i := by
  rw [holdsItem_iff]; by_cases h : grp u ∈ blocks i <;> simp [h]
/-- Under `lineIncidenceMatrix P L`, machine (line) `l` holds item `u` iff `grp u ∈ l`. -/
@[simp, grind =] theorem holdsItem_lineIncidenceMatrix_iff {U P L : Type*} [Membership P L]
    (grp : U → P) (l : L) (u : U) :
    HoldsItem (lineIncidenceMatrix P L) grp l u ↔ grp u ∈ l := by
  rw [holdsItem_iff]; by_cases h : grp u ∈ l <;> simp [h]
/-- On the `3`-machine `24`-item distribution `fig1Matrix`, `HoldsItem` coincides with membership in
`fig1MachineItems`. -/
theorem holdsItem_fig1Matrix_iff (i : Fin 3) (u : Fin 24) :
    HoldsItem fig1Matrix fig1ItemGroup i u ↔ u ∈ fig1MachineItems i := by
  rw [← incidenceMatrix_fig1Blocks, holdsItem_incidenceMatrix_iff]; revert i u; decide

/-- A comparison schedule `sched : ComparisonTask U → M` is data-local with respect to `(D, grp)` if
every comparison task `t` is assigned to a machine holding all items belonging to `t`. -/
def IsLocalSchedule {U M X : Type*} (D : Matrix M X ℝ) (grp : U → X)
    (sched : ComparisonTask U → M) : Prop :=
  ∀ (t : ComparisonTask U), ∀ u ∈ t.1, HoldsItem D grp (sched t) u
/-- Definitional unfolding of `IsLocalSchedule`. -/
lemma isLocalSchedule_def {U M X : Type*} (D : Matrix M X ℝ) (grp : U → X)
    (sched : ComparisonTask U → M) :
    IsLocalSchedule D grp sched =
      ∀ (t : ComparisonTask U), ∀ u ∈ t.1, HoldsItem D grp (sched t) u := rfl
/-- Characterization of `IsLocalSchedule`. -/
@[simp, grind =] lemma isLocalSchedule_iff {U M X : Type*} {D : Matrix M X ℝ} {grp : U → X}
    {sched : ComparisonTask U → M} :
    IsLocalSchedule D grp sched ↔
      ∀ (t : ComparisonTask U), ∀ u ∈ t.1, HoldsItem D grp (sched t) u := Iff.rfl

/-- Pairwise item characterization of `IsLocalSchedule` on distinct items `u₁ ≠ u₂`. -/
theorem isLocalSchedule_iff_forall_ne {U M X : Type*} {D : Matrix M X ℝ} {grp : U → X}
    {sched : ComparisonTask U → M} :
    IsLocalSchedule D grp sched ↔
      ∀ (u₁ u₂ : U) (hne : u₁ ≠ u₂),
        HoldsItem D grp (sched (ComparisonTask.mkOfNe hne)) u₁ ∧
          HoldsItem D grp (sched (ComparisonTask.mkOfNe hne)) u₂ := by
  rw [isLocalSchedule_iff]
  refine ⟨fun h u₁ u₂ hne ↦ ⟨h (ComparisonTask.mkOfNe hne) u₁ (Sym2.mem_mk_left u₁ u₂),
    h (ComparisonTask.mkOfNe hne) u₂ (Sym2.mem_mk_right u₁ u₂)⟩, fun h t u hu ↦ ?_⟩
  obtain ⟨u₁, u₂, hne, ht⟩ := ComparisonTask.exists_rep t
  subst ht
  rcases Sym2.mem_iff.mp hu with hu_eq | hu_eq <;> subst hu_eq
  exacts [(h u u₂ hne).1, (h u₁ u hne).2]

/-- Forced single-machine locality: if `i` is the only machine holding both distinct items `u₁` and
`u₂`, then every data-local schedule must assign `ComparisonTask.mkOfNe hne` to `i`. -/
theorem IsLocalSchedule.sched_eq_of_unique_machine {U M X : Type*} {D : Matrix M X ℝ}
    {grp : U → X} {sched : ComparisonTask U → M} (hloc : IsLocalSchedule D grp sched)
    {u₁ u₂ : U} (hne : u₁ ≠ u₂) {i : M}
    (huniq : ∀ i' : M, HoldsItem D grp i' u₁ ∧ HoldsItem D grp i' u₂ → i' = i) :
    sched (ComparisonTask.mkOfNe hne) = i :=
  huniq _ ((isLocalSchedule_iff_forall_ne.mp hloc) u₁ u₂ hne)

/-- `ExistsUnique` form of forced single-machine assignment for data-local schedules. -/
theorem IsLocalSchedule.sched_eq_of_existsUnique {U M X : Type*} {D : Matrix M X ℝ}
    {grp : U → X} {sched : ComparisonTask U → M} (hloc : IsLocalSchedule D grp sched)
    {u₁ u₂ : U} (hne : u₁ ≠ u₂)
    (huniq : ∃! i : M, HoldsItem D grp i u₁ ∧ HoldsItem D grp i u₂) :
    sched (ComparisonTask.mkOfNe hne) = huniq.choose :=
  hloc.sched_eq_of_unique_machine hne fun _ hi' ↦ huniq.unique hi' huniq.choose_spec.1

/-- Existence of a data-local comparison schedule is equivalent to pairwise item co-locality across
distinct items. -/
theorem exists_isLocalSchedule_iff {U M X : Type*} (D : Matrix M X ℝ) (grp : U → X) :
    (∃ sched : ComparisonTask U → M, IsLocalSchedule D grp sched) ↔
      ∀ u₁ u₂ : U, u₁ ≠ u₂ → ∃ i : M, HoldsItem D grp i u₁ ∧ HoldsItem D grp i u₂ := by
  refine ⟨fun ⟨sched, hloc⟩ u₁ u₂ hne ↦
    ⟨sched (ComparisonTask.mkOfNe hne), (isLocalSchedule_iff_forall_ne.mp hloc) u₁ u₂ hne⟩,
    fun hpair ↦ ?_⟩
  have htask : ∀ t : ComparisonTask U, ∃ i : M, ∀ u ∈ t.1, HoldsItem D grp i u := fun t ↦ by
    obtain ⟨u₁, u₂, hne, ht⟩ := ComparisonTask.exists_rep t
    subst ht
    obtain ⟨i, h1, h2⟩ := hpair u₁ u₂ hne
    refine ⟨i, fun u hu ↦ ?_⟩
    rcases Sym2.mem_iff.mp hu with hu_eq | hu_eq <;> subst hu_eq <;> assumption
  choose sched hsched using htask
  exact ⟨sched, hsched⟩

/-- Every matrix satisfying `HasPairLocality` admits a data-local comparison schedule for any item
partition `grp : U → X`. -/
theorem HasPairLocality.exists_isLocalSchedule {U M X : Type*} {D : Matrix M X ℝ}
    (hD : HasPairLocality D) (grp : U → X) :
    ∃ sched : ComparisonTask U → M, IsLocalSchedule D grp sched :=
  (exists_isLocalSchedule_iff D grp).mpr fun u₁ u₂ _ ↦ hD (grp u₁) (grp u₂)

/-- Every ATAC matrix admits a data-local comparison schedule for any item partition
`grp : U → X`. -/
theorem IsATACMatrix.exists_isLocalSchedule {U M X : Type*} [Fintype M] {D : Matrix M X ℝ}
    (hD : IsATACMatrix D) (grp : U → X) :
    ∃ sched : ComparisonTask U → M, IsLocalSchedule D grp sched :=
  hD.hasPairLocality.exists_isLocalSchedule grp

/-! ### Machine task load, work conservation, exact vs. effective load balancing -/

/-- Number of comparison tasks assigned to machine `i : M` under `sched : ComparisonTask U → M`. -/
noncomputable def machineLoad {U M : Type*} (sched : ComparisonTask U → M) (i : M) : ℕ :=
  Nat.card {t : ComparisonTask U // sched t = i}
/-- Definitional unfolding of `machineLoad`. -/
lemma machineLoad_def {U M : Type*} (sched : ComparisonTask U → M) (i : M) :
    machineLoad sched i = Nat.card {t : ComparisonTask U // sched t = i} := rfl
/-- On a finite decidable item set and decidable machine type, `machineLoad` equals the cardinality
of the `Finset.filter` fiber of `sched` over `i`. -/
@[simp, grind =] lemma machineLoad_eq_card_filter {U M : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq M] (sched : ComparisonTask U → M) (i : M) :
    machineLoad sched i = (Finset.univ.filter (fun t : ComparisonTask U ↦ sched t = i)).card := by
  rw [machineLoad_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Total work conservation: the sum of `machineLoad sched i` across all machines `i : M` equals the
total number of comparison tasks `(Fintype.card U).choose 2`. -/
theorem sum_machineLoad_eq {U M : Type*} [Fintype U] [Fintype M]
    (sched : ComparisonTask U → M) :
    ∑ i : M, machineLoad sched i = (Fintype.card U).choose 2 := by
  classical
  simp_rw [machineLoad_eq_card_filter]
  have hsum :
      ∑ i : M, (Finset.univ.filter (fun t : ComparisonTask U ↦ sched t = i)).card =
        (Finset.univ : Finset (ComparisonTask U)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise
      (f := sched) (s := Finset.univ) (t := Finset.univ)
      (fun t _ ↦ Finset.mem_univ (sched t))).symm
  rw [hsum, Finset.card_univ, card_comparisonTask]

/-- A comparison schedule `sched` is *load balanced* if every machine performs the exact same number
of comparison computations. -/
def IsLoadBalanced {U M : Type*} (sched : ComparisonTask U → M) : Prop :=
  ∀ i₁ i₂ : M, machineLoad sched i₁ = machineLoad sched i₂
/-- Definitional unfolding of `IsLoadBalanced`. -/
lemma isLoadBalanced_def {U M : Type*} (sched : ComparisonTask U → M) :
    IsLoadBalanced sched = ∀ i₁ i₂ : M, machineLoad sched i₁ = machineLoad sched i₂ := rfl
/-- Characterization of `IsLoadBalanced`. -/
@[simp, grind =] lemma isLoadBalanced_iff {U M : Type*} {sched : ComparisonTask U → M} :
    IsLoadBalanced sched ↔ ∀ i₁ i₂ : M, machineLoad sched i₁ = machineLoad sched i₂ := Iff.rfl

/-- A comparison schedule `sched` is *effectively load balanced* if no machine performs more than
`1` comparison computation above any other machine in the cluster. -/
def IsEffectivelyLoadBalanced {U M : Type*} (sched : ComparisonTask U → M) : Prop :=
  ∀ i₁ i₂ : M, machineLoad sched i₁ ≤ machineLoad sched i₂ + 1
/-- Definitional unfolding of `IsEffectivelyLoadBalanced`. -/
lemma isEffectivelyLoadBalanced_def {U M : Type*} (sched : ComparisonTask U → M) :
    IsEffectivelyLoadBalanced sched =
      ∀ i₁ i₂ : M, machineLoad sched i₁ ≤ machineLoad sched i₂ + 1 := rfl
/-- Characterization of `IsEffectivelyLoadBalanced`. -/
@[simp, grind =] lemma isEffectivelyLoadBalanced_iff {U M : Type*}
    {sched : ComparisonTask U → M} :
    IsEffectivelyLoadBalanced sched ↔
      ∀ i₁ i₂ : M, machineLoad sched i₁ ≤ machineLoad sched i₂ + 1 := Iff.rfl
/-- Every load-balanced schedule is effectively load balanced. -/
theorem IsLoadBalanced.isEffectivelyLoadBalanced {U M : Type*} {sched : ComparisonTask U → M}
    (h : IsLoadBalanced sched) : IsEffectivelyLoadBalanced sched :=
  fun i₁ i₂ ↦ by rw [h i₁ i₂]; omega

/-- Under a load-balanced schedule on a finite cluster `M`, every machine `i` satisfies
`Fintype.card M * machineLoad sched i = (Fintype.card U).choose 2`. -/
theorem IsLoadBalanced.card_mul_machineLoad_eq {U M : Type*} [Fintype U] [Fintype M]
    {sched : ComparisonTask U → M} (h : IsLoadBalanced sched) (i : M) :
    Fintype.card M * machineLoad sched i = (Fintype.card U).choose 2 := by
  have hsum := sum_machineLoad_eq sched
  simp_rw [fun i' ↦ h i' i] at hsum
  simpa using hsum

/-- On a nonempty finite cluster `M`, any load-balanced schedule forces `Fintype.card M` to divide
`(Fintype.card U).choose 2` and sets every machine load to `(Fintype.card U).choose 2 / |M|`. -/
theorem IsLoadBalanced.card_dvd_and_machineLoad_eq {U M : Type*} [Fintype U] [Fintype M]
    [Nonempty M] {sched : ComparisonTask U → M} (h : IsLoadBalanced sched) :
    Fintype.card M ∣ (Fintype.card U).choose 2 ∧
      ∀ i : M, machineLoad sched i = (Fintype.card U).choose 2 / Fintype.card M := by
  obtain ⟨i₀⟩ := ‹Nonempty M›
  refine ⟨⟨machineLoad sched i₀, (h.card_mul_machineLoad_eq i₀).symm⟩, fun i ↦ ?_⟩
  rw [← h.card_mul_machineLoad_eq i, Nat.mul_div_cancel_left _ Fintype.card_pos]

/-- Divisibility necessity for exact load balancing: if a nonempty cluster `M` admits a
load-balanced schedule on `U`, then `Fintype.card M ∣ (Fintype.card U).choose 2`. -/
theorem exists_isLoadBalanced_imp_card_dvd {U M : Type*} [Fintype U] [Fintype M] [Nonempty M]
    (h : ∃ sched : ComparisonTask U → M, IsLoadBalanced sched) :
    Fintype.card M ∣ (Fintype.card U).choose 2 := by
  obtain ⟨_, hbal⟩ := h; exact hbal.card_dvd_and_machineLoad_eq.1

/-- Arithmetic remainder squeeze: if `f : M → ℕ` on a nonempty finite type `M` satisfies
`∀ i₁ i₂, f i₁ ≤ f i₂ + 1` and `Fintype.card M ∣ ∑ i, f i`, then `f` is constant. -/
private lemma eq_of_le_add_one_of_card_dvd_sum {M : Type*} [Fintype M] [Nonempty M]
    {f : M → ℕ} (hle : ∀ i₁ i₂ : M, f i₁ ≤ f i₂ + 1)
    (hdvd : Fintype.card M ∣ ∑ i : M, f i) :
    ∀ i₁ i₂ : M, f i₁ = f i₂ := by
  classical
  let s : Finset ℕ := Finset.univ.image f
  have hs : s.Nonempty := Finset.univ_nonempty.image f
  let a : ℕ := s.min' hs
  obtain ⟨i_min, -, hi_min⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have ha_le : ∀ i : M, a ≤ f i := fun i ↦
    Finset.min'_le s (f i) (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hf_le : ∀ i : M, f i ≤ a + 1 := fun i ↦ by have h := hle i i_min; rwa [hi_min] at h
  let rem : M → ℕ := fun i ↦ f i - a
  have hf_decomp : ∀ i : M, f i = a + rem i := fun i ↦ by have := ha_le i; dsimp [rem]; omega
  have hsum_eq : ∑ i : M, f i = Fintype.card M * a + ∑ i : M, rem i := by
    simp_rw [hf_decomp, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [hsum_eq] at hdvd
  have hdvd_rem : Fintype.card M ∣ ∑ i : M, rem i :=
    (Nat.dvd_add_right (Nat.dvd_mul_right (Fintype.card M) a)).mp hdvd
  have hrem_lt : ∑ i : M, rem i < Fintype.card M := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i_min)]
    have hzero : rem i_min = 0 := by dsimp [rem]; omega
    have herase_le : ∑ i ∈ Finset.univ.erase i_min, rem i ≤ (Finset.univ.erase i_min).card :=
      (Finset.sum_le_sum (g := fun _ ↦ 1) fun i _ ↦ by
        have := ha_le i; have := hf_le i; dsimp [rem]; omega).trans_eq (by simp)
    have hcard_erase : (Finset.univ.erase i_min).card + 1 = Fintype.card M := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i_min), Finset.card_univ]
      have := Fintype.card_pos (α := M); omega
    omega
  have hrem_zero : ∀ i : M, rem i = 0 := fun i ↦
    (Finset.sum_eq_zero_iff.mp (Nat.eq_zero_of_dvd_of_lt hdvd_rem hrem_lt)) i (Finset.mem_univ i)
  intro i₁ i₂
  rw [hf_decomp i₁, hf_decomp i₂, hrem_zero i₁, hrem_zero i₂]

/-- On a nonempty finite cluster `M`, a schedule `sched` is load balanced if and only if it is
effectively load balanced and `Fintype.card M` divides `(Fintype.card U).choose 2`. -/
theorem isEffectivelyLoadBalanced_and_dvd_iff_isLoadBalanced {U M : Type*}
    [Fintype U] [Fintype M] [Nonempty M] {sched : ComparisonTask U → M} :
    IsEffectivelyLoadBalanced sched ∧ Fintype.card M ∣ (Fintype.card U).choose 2 ↔
      IsLoadBalanced sched := by
  refine ⟨fun ⟨heff, hdvd⟩ ↦ ?_,
    fun hbal ↦ ⟨hbal.isEffectivelyLoadBalanced, hbal.card_dvd_and_machineLoad_eq.1⟩⟩
  rw [← sum_machineLoad_eq sched] at hdvd
  exact eq_of_le_add_one_of_card_dvd_sum heff hdvd

/-! ### Equitable remainder balancing on `1-(v, k, r)` designs via total unimodularity -/

/-- Equitable `0`-`1` sub-incidence selection via Heller–Tompkins total unimodularity and
Hoffman–Kruskal integrality: for any finite block family `blocks : M → Finset X` in which every
block has size `k` and every point `x : X` has replication `r > 0`, and any `rem ≤ r`, there exists
a sub-family `extra : M → Finset X` (`extra i ⊆ blocks i`) covering every point `x : X` exactly
`rem` times while keeping every machine count `(extra i).card` in `[k * rem / r, k * rem / r + 1]`.
-/
private theorem exists_equitable_subfamily {M X : Type*} [Fintype M] [Finite X]
    {blocks : M → Finset X} {k r rem : ℕ} (hr : 0 < r)
    (hk : ∀ i : M, (blocks i).card = k)
    (hpencil : ∀ x : X, (BlockIncidence.pointPencil blocks x).card = r)
    (hrem : rem ≤ r) :
    ∃ extra : M → Finset X,
      (∀ i : M, extra i ⊆ blocks i) ∧
      (∀ x : X,
        (by classical exact
          ((BlockIncidence.pointPencil blocks x).filter (fun i ↦ x ∈ extra i)).card) = rem) ∧
      (∀ i : M, k * rem / r ≤ (extra i).card ∧ (extra i).card ≤ k * rem / r + 1) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X
  let E := {p : M × X // p.2 ∈ blocks p.1}
  let A : Matrix (M ⊕ X) E ℤ := Matrix.of fun row e ↦
    match row with
    | Sum.inl i => if e.1.1 = i then 1 else 0
    | Sum.inr x => if e.1.2 = x then 1 else 0
  have hA_nonneg : ∀ row e, 0 ≤ A row e := by
    rintro (i | x) e <;> dsimp [A] <;> split_ifs <;> omega
  have hA_ne : ∀ row e, A row e ≠ 0 → row = Sum.inl e.1.1 ∨ row = Sum.inr e.1.2 := by
    rintro (i | x) e hne
    · dsimp [A] at hne; split_ifs at hne with h; exacts [Or.inl (congrArg Sum.inl h.symm),
        (hne rfl).elim]
    · dsimp [A] at hne; split_ifs at hne with h; exacts [Or.inr (congrArg Sum.inr h.symm),
        (hne rfl).elim]
  have hA_tu : A.IsTotallyUnimodular := by
    refine Matrix.isTotallyUnimodular_of_row_bipartition (S := Set.range Sum.inl)
      (fun row e ↦ ?_) (fun e r₁ r₂ r₃ h1 h2 h3 ↦ ?_)
      (fun e r₁ r₂ hne h1 _ ↦ ?_) (fun e r₁ r₂ _ _ _ ↦ ?_)
    · rcases row with i | x <;> dsimp [A] <;> split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨0, rfl⟩]
    · rcases hA_ne r₁ e h1 with rfl | rfl <;>
        rcases hA_ne r₂ e h2 with rfl | rfl <;>
        rcases hA_ne r₃ e h3 with rfl | rfl <;> tauto
    · have h2 : A r₂ e ≠ 0 := by omega
      rcases hA_ne r₁ e h1 with rfl | rfl <;> rcases hA_ne r₂ e h2 with rfl | rfl
      exacts [(hne rfl).elim, by simp, by simp, (hne rfl).elim]
    · have := hA_nonneg r₁ e; have := hA_nonneg r₂ e; omega
  have hsum_inl : ∀ (i : M) (f : E → ℝ),
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ f) (Sum.inl i) =
        ∑ x ∈ (blocks i).attach, f ⟨(i, x.1), x.2⟩ := by
    intro i f
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun e he ↦ ⟨e.1.2, (Finset.mem_filter.mp he).2 ▸ e.2⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
        (congrArg Subtype.val h)))
      (fun x _ ↦ ⟨⟨(i, x.1), x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ congrArg f (Subtype.ext (Prod.ext (Finset.mem_filter.mp he).2 rfl)))
  have hsum_inr : ∀ (x : X) (f : E → ℝ),
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ f) (Sum.inr x) =
        ∑ i ∈ (BlockIncidence.pointPencil blocks x).attach,
          f ⟨(i.1, x), (BlockIncidence.mem_pointPencil blocks).mp i.2⟩ := by
    intro x f
    simp only [A, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
      apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, ite_mul, one_mul, zero_mul,
      ← Finset.sum_filter]
    refine Finset.sum_bij (fun e he ↦ ⟨e.1.1, (BlockIncidence.mem_pointPencil blocks).mpr
        ((Finset.mem_filter.mp he).2 ▸ e.2)⟩)
      (fun _ _ ↦ Finset.mem_attach _ _)
      (fun e₁ he₁ e₂ he₂ h ↦ Subtype.ext (Prod.ext (congrArg Subtype.val h)
        ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)))
      (fun i _ ↦ ⟨⟨(i.1, x), (BlockIncidence.mem_pointPencil blocks).mp i.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun e he ↦ congrArg f (Subtype.ext (Prod.ext rfl (Finset.mem_filter.mp he).2)))
  let lo : ℕ := k * rem / r
  let b₁ : M ⊕ X → ℤ := Sum.elim (fun _ ↦ (lo : ℤ)) (fun _ ↦ (rem : ℤ))
  let b₂ : M ⊕ X → ℤ := Sum.elim (fun _ ↦ ((lo + 1 : ℕ) : ℤ)) (fun _ ↦ (rem : ℤ))
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  let x_frac : E → ℝ := fun _ ↦ (rem : ℝ) / (r : ℝ)
  have hmul_inl : ∀ i : M,
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x_frac) (Sum.inl i) = (k * rem : ℝ) / (r : ℝ) := fun i ↦ by
    rw [hsum_inl i x_frac, Finset.sum_const, Finset.card_attach, hk i, nsmul_eq_mul, mul_div_assoc]
  have hmul_inr : ∀ x : X,
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ x_frac) (Sum.inr x) = (rem : ℝ) := fun x ↦ by
    rw [hsum_inr x x_frac, Finset.sum_const, Finset.card_attach, hpencil x, nsmul_eq_mul,
      mul_div_cancel₀ _ hr_real.ne']
  have hP_ne : {y : E → ℝ | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ y ∧ y ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
      (fun row ↦ (b₁ row : ℝ)) ≤ A.map (Int.cast : ℤ → ℝ) *ᵥ y ∧
      A.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ (fun row ↦ (b₂ row : ℝ))}.Nonempty := by
    refine ⟨x_frac, fun _ ↦ ?_, fun _ ↦ ?_, ?_, ?_⟩
    · change ((0 : ℤ) : ℝ) ≤ (rem : ℝ) / (r : ℝ)
      rw [Int.cast_zero]; exact div_nonneg (Nat.cast_nonneg rem) hr_real.le
    · change (rem : ℝ) / (r : ℝ) ≤ ((1 : ℤ) : ℝ)
      rw [Int.cast_one]; exact (div_le_one hr_real).mpr (Nat.cast_le.mpr hrem)
    · rintro (i | x)
      · rw [hmul_inl i, le_div_iff₀ hr_real]
        simpa [b₁] using (show ((lo * r : ℕ) : ℝ) ≤ ((k * rem : ℕ) : ℝ) from
          Nat.cast_le.mpr (Nat.div_mul_le_self (k * rem) r))
      · rw [hmul_inr x]; simp [b₁]
    · rintro (i | x)
      · rw [hmul_inl i, div_le_iff₀ hr_real]
        have hlt : k * rem ≤ (lo + 1) * r := by
          have hdiv := Nat.div_add_mod (k * rem) r
          have hmod := Nat.mod_lt (k * rem) hr
          dsimp [lo]; nlinarith
        simpa [b₂] using (Nat.cast_le (α := ℝ)).mpr hlt
      · rw [hmul_inr x]; simp [b₂]
  have h_ih := hA_tu.integerHull_box_inter_eq (fun _ ↦ 0) (fun _ ↦ 1) b₁ b₂
  rw [← h_ih, integerHull_nonempty_iff] at hP_ne
  obtain ⟨y, ⟨hy0, hy1, hy_lo, hy_hi⟩, ⟨z, rfl⟩⟩ := hP_ne
  have hz01 : ∀ e : E, 0 ≤ z e ∧ z e ≤ 1 := fun e ↦
    ⟨Int.cast_le (R := ℝ).mp (hy0 e), Int.cast_le (R := ℝ).mp (hy1 e)⟩
  let extra : M → Finset X := fun i ↦
    (blocks i).filter (fun x ↦ ∃ hx : x ∈ blocks i, z ⟨(i, x), hx⟩ = 1)
  have hextra_sub : ∀ i : M, extra i ⊆ blocks i := fun i ↦ Finset.filter_subset _ _
  have hz_ind : ∀ (i : M) (x : X) (hx : x ∈ blocks i),
      z ⟨(i, x), hx⟩ = if x ∈ extra i then 1 else 0 := by
    intro i x hx
    have hmem : x ∈ extra i ↔ z ⟨(i, x), hx⟩ = 1 := by simp [extra, hx]
    have hb := hz01 ⟨(i, x), hx⟩
    by_cases h : x ∈ extra i
    · simp [h, hmem.mp h]
    · have hne1 : z ⟨(i, x), hx⟩ ≠ 1 := mt hmem.mpr h
      simp [h]; omega
  have hcard_extra : ∀ i : M,
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom E z) (Sum.inl i) =
        ((extra i).card : ℝ) := fun i ↦ by
    rw [hsum_inl i]
    have h1 : ∑ x ∈ (blocks i).attach,
          (Pi.intCastAddMonoidHom E z ⟨(i, x.1), x.2⟩) =
        ∑ x ∈ blocks i, (if x ∈ extra i then (1 : ℝ) else 0) := by
      rw [← Finset.sum_attach (blocks i) (fun x ↦ if x ∈ extra i then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Pi.intCastAddMonoidHom_apply, hz_ind i x.1 x.2]
      split_ifs <;> simp
    rw [h1, Finset.sum_boole, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr (hextra_sub i)]
  have hcard_pen : ∀ x : X,
      ((A.map (Int.cast : ℤ → ℝ)) *ᵥ Pi.intCastAddMonoidHom E z) (Sum.inr x) =
        (((BlockIncidence.pointPencil blocks x).filter (fun i ↦ x ∈ extra i)).card : ℝ) :=
    fun x ↦ by
      rw [hsum_inr x]
      have h1 : ∑ i ∈ (BlockIncidence.pointPencil blocks x).attach,
            (Pi.intCastAddMonoidHom E z
              ⟨(i.1, x), (BlockIncidence.mem_pointPencil blocks).mp i.2⟩) =
          ∑ i ∈ BlockIncidence.pointPencil blocks x, (if x ∈ extra i then (1 : ℝ) else 0) := by
        rw [← Finset.sum_attach (BlockIncidence.pointPencil blocks x)
          (fun i ↦ if x ∈ extra i then (1 : ℝ) else 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Pi.intCastAddMonoidHom_apply,
          hz_ind i.1 x ((BlockIncidence.mem_pointPencil blocks).mp i.2)]
        split_ifs <;> simp
      rw [h1, Finset.sum_boole]
  refine ⟨extra, hextra_sub, fun x ↦ ?_, fun i ↦ ?_⟩
  · have hlo_x := hy_lo (Sum.inr x); have hhi_x := hy_hi (Sum.inr x)
    rw [hcard_pen x] at hlo_x hhi_x; dsimp [b₁, b₂] at hlo_x hhi_x
    have hle1 : rem ≤ ((BlockIncidence.pointPencil blocks x).filter (fun i ↦ x ∈ extra i)).card :=
      by exact_mod_cast hlo_x
    have hle2 : ((BlockIncidence.pointPencil blocks x).filter (fun i ↦ x ∈ extra i)).card ≤ rem :=
      by exact_mod_cast hhi_x
    omega
  · have hlo_i := hy_lo (Sum.inl i); have hhi_i := hy_hi (Sum.inl i)
    rw [hcard_extra i] at hlo_i hhi_i; dsimp [b₁, b₂] at hlo_i hhi_i
    exact ⟨by exact_mod_cast hlo_i, by exact_mod_cast hhi_i⟩

/-- Finite set-partitioning helper: if `∑ b ∈ S, w b = T.card`, then `T` admits a map `f : ↥T → ↥S`
whose fiber over each `b ∈ S` has cardinality `w b`. -/
private lemma exists_fiber_partition {α β : Type*} [DecidableEq β] (S : Finset β) (w : β → ℕ) :
    ∀ (T : Finset α), ∑ b ∈ S, w b = T.card →
      ∃ f : ↥T → ↥S, ∀ b ∈ S, (Finset.univ.filter (fun a : ↥T ↦ (f a).1 = b)).card = w b := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro T hT
    have hT0 : T = ∅ := Finset.card_eq_zero.mp hT.symm
    subst hT0
    exact ⟨fun a ↦ False.elim (Finset.notMem_empty a.1 a.2), fun _ hb ↦
      False.elim (Finset.notMem_empty _ hb)⟩
  | @insert b₀ S hb₀ ih =>
    intro T hsum
    rw [Finset.sum_insert hb₀] at hsum
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq (by omega : w b₀ ≤ T.card)
    let T' : Finset α := T \ T₀
    have hT'_card : ∑ b ∈ S, w b = T'.card := by rw [Finset.card_sdiff_of_subset hT₀_sub]; omega
    obtain ⟨f', hf'⟩ := ih T' hT'_card
    let f : ↥T → ↥(insert b₀ S) := fun a ↦
      if ha : a.1 ∈ T₀ then ⟨b₀, Finset.mem_insert_self b₀ S⟩
      else ⟨(f' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).1,
        Finset.mem_insert_of_mem (f' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩).2⟩
    refine ⟨f, fun b hb ↦ ?_⟩
    rcases Finset.mem_insert.mp hb with hb_eq | hbS
    · subst hb_eq
      have hfib : (Finset.univ.filter (fun a : ↥T ↦ (f a).1 = b)).card = T₀.card := by
        refine Finset.card_bij (fun a _ ↦ a.1)
          (fun a ha ↦ by
            have hfa : (f a).1 = b := (Finset.mem_filter.mp ha).2
            by_contra hnot
            have hmemS : (f a).1 ∈ S := by
              dsimp [f]
              split_ifs with h0
              · exact (hnot h0).elim
              · exact (f' ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h0⟩⟩).2
            exact hb₀ (hfa ▸ hmemS))
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun x hx ↦ ⟨⟨x, hT₀_sub hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp [f]; split_ifs; rfl⟩, rfl⟩)
      exact hfib.trans hT₀_card
    · have hne : b ≠ b₀ := fun e ↦ hb₀ (e ▸ hbS)
      have hfib : (Finset.univ.filter (fun a : ↥T ↦ (f a).1 = b)).card =
          (Finset.univ.filter (fun x : ↥T' ↦ (f' x).1 = b)).card := by
        refine Finset.card_bij
          (fun a ha ↦ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, fun hmem0 ↦ hne <| by
            have hfa : (f a).1 = b := (Finset.mem_filter.mp ha).2
            dsimp [f] at hfa; split_ifs at hfa; exact hfa.symm⟩⟩)
          (fun a ha ↦ by
            have hfa : (f a).1 = b := (Finset.mem_filter.mp ha).2
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            dsimp [f] at hfa
            split_ifs at hfa with h0
            · exact (hne hfa.symm).elim
            · exact hfa)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥T' → α) h))
          (fun x hx ↦ by
            have hxT : x.1 ∈ T := (Finset.mem_sdiff.mp x.2).1
            have hx0 : x.1 ∉ T₀ := (Finset.mem_sdiff.mp x.2).2
            refine ⟨⟨x.1, hxT⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext rfl⟩
            dsimp [f]; split_ifs; exact (Finset.mem_filter.mp hx).2)
      exact hfib.trans (hf' b hbS)

/-! ### Uniform item-group partitions and load balancing on `2-(v, k, 1)` designs -/

/-- A map `grp : U → X` partitions a type of data items `U` into data groups `X` of uniform size `q`
if every fiber `{u : U // grp u = x}` has cardinality `q`. -/
def IsUniformGroupPartition {U X : Type*} (grp : U → X) (q : ℕ) : Prop :=
  ∀ x : X, Nat.card {u : U // grp u = x} = q

/-- Definitional unfolding of `IsUniformGroupPartition`. -/
lemma isUniformGroupPartition_def {U X : Type*} (grp : U → X) (q : ℕ) :
    IsUniformGroupPartition grp q = ∀ x : X, Nat.card {u : U // grp u = x} = q := rfl

/-- `Finset.filter` characterization of `IsUniformGroupPartition` on a finite item set `U` and
decidable group type `X`. -/
@[simp, grind =]
lemma isUniformGroupPartition_iff_card_filter {U X : Type*} [Fintype U] [DecidableEq X]
    {grp : U → X} {q : ℕ} :
    IsUniformGroupPartition grp q ↔
      ∀ x : X, (Finset.univ.filter (fun u : U ↦ grp u = x)).card = q := by
  rw [isUniformGroupPartition_def]
  exact forall_congr' fun _ ↦ by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Under `IsUniformGroupPartition grp q` on finite `U` and `X`, `Fintype.card U = |X| * q`. -/
theorem IsUniformGroupPartition.card_items_eq {U X : Type*} [Fintype U] [Fintype X]
    {grp : U → X} {q : ℕ} (hgrp : IsUniformGroupPartition grp q) :
    Fintype.card U = Fintype.card X * q := by
  classical
  have hfib := isUniformGroupPartition_iff_card_filter.mp hgrp
  calc Fintype.card U
      = (Finset.univ : Finset U).card := Finset.card_univ.symm
    _ = ∑ x : X, (Finset.univ.filter (fun u : U ↦ grp u = x)).card :=
        Finset.card_eq_sum_card_fiberwise (f := grp) (fun x _ ↦ Finset.mem_univ (grp x))
    _ = ∑ _x : X, q := Finset.sum_congr rfl fun x _ ↦ hfib x
    _ = Fintype.card X * q := by simp

/-- When `X` is nonempty and `0 < q`, each group's fraction of total items under
`IsUniformGroupPartition grp q` equals `uniformWeights X x = 1 / |X|`. -/
theorem IsUniformGroupPartition.group_fraction_eq_uniformWeights {U X : Type*}
    [Fintype U] [Fintype X] [Nonempty X] {grp : U → X} {q : ℕ}
    (hgrp : IsUniformGroupPartition grp q) (hq : 0 < q) (x : X) :
    (Nat.card {u : U // grp u = x} : ℝ) / (Fintype.card U : ℝ) = uniformWeights X x := by
  rw [hgrp x, hgrp.card_items_eq, uniformWeights_apply]
  have hX_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast; field_simp [hX_ne, hq_ne]

/-- Canonical uniform `q`-item group partition `Prod.fst : X × Fin q → X` on the product carrier
`X × Fin q`. -/
theorem isUniformGroupPartition_fst (X : Type*) (q : ℕ) :
    IsUniformGroupPartition (Prod.fst : X × Fin q → X) q := fun x ↦ by
  let e : {u : X × Fin q // u.1 = x} ≃ Fin q :=
    { toFun := fun u ↦ u.1.2
      invFun := fun j ↦ ⟨(x, j), rfl⟩
      left_inv := fun u ↦ by rcases u with ⟨⟨_, _⟩, h⟩; dsimp at h; subst h; rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr e).trans (Nat.card_fin q)

/-- The `24`-item partition `fig1ItemGroup : Fin 24 → Fin 3` is a uniform group partition of group
size `8`. -/
theorem isUniformGroupPartition_fig1ItemGroup :
    IsUniformGroupPartition fig1ItemGroup 8 :=
  isUniformGroupPartition_iff_card_filter.mpr fig1ItemDistribution_properties.1

/-- Counting helper for inter-group and intra-group comparison tasks under a uniform group
partition. -/
private lemma card_tasks_with_group_image {U X : Type*} [Fintype U] [DecidableEq U]
    [DecidableEq X] {grp : U → X} {q : ℕ} (hgrp : IsUniformGroupPartition grp q) :
    (∀ x : X,
      (Finset.univ.filter (fun t : ComparisonTask U ↦
        t.1.toFinset.image grp = {x})).card = q.choose 2) ∧
    (∀ P : Finset X, P.card = 2 →
      (Finset.univ.filter (fun t : ComparisonTask U ↦
        t.1.toFinset.image grp = P)).card = q ^ 2) := by
  have hfib := isUniformGroupPartition_iff_card_filter.mp hgrp
  refine ⟨fun x ↦ ?_, fun P hP ↦ ?_⟩
  · let fib : Finset U := Finset.univ.filter (fun u : U ↦ grp u = x)
    have hbij :
        (Finset.univ.filter (fun t : ComparisonTask U ↦ t.1.toFinset.image grp = {x})).card =
          (fib.powersetCard 2).card := by
      refine Finset.card_bij (fun t _ ↦ t.1.toFinset)
        (fun t ht ↦ by
          have himg : t.1.toFinset.image grp = {x} := (Finset.mem_filter.mp ht).2
          refine Finset.mem_powersetCard.mpr ⟨fun u hu ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ u, Finset.mem_singleton.mp (himg ▸ Finset.mem_image_of_mem grp hu)⟩,
            ?_⟩
          rw [Sym2.card_toFinset]; split_ifs with hd; exacts [(t.2 hd).elim, rfl])
        (fun _ _ _ _ h ↦ Subtype.ext (sym2_toFinset_injective h))
        (fun S hS ↦ by
          obtain ⟨hS_sub, hS_card⟩ := Finset.mem_powersetCard.mp hS
          obtain ⟨u₁, u₂, hne, rfl⟩ := Finset.card_eq_two.mp hS_card
          have hx₁ : grp u₁ = x := (Finset.mem_filter.mp (hS_sub (by simp))).2
          have hx₂ : grp u₂ = x := (Finset.mem_filter.mp (hS_sub (by simp))).2
          have hto : (s(u₁, u₂) : Sym2 U).toFinset = {u₁, u₂} := by ext u; simp
          refine ⟨ComparisonTask.mkOfNe hne, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hto⟩
          change (s(u₁, u₂) : Sym2 U).toFinset.image grp = {x}
          rw [hto]; ext y; simp [hx₁, hx₂])
    rw [hbij, Finset.card_powersetCard, hfib x]
  · obtain ⟨x₁, x₂, hne_x, rfl⟩ := Finset.card_eq_two.mp hP
    let fib₁ : Finset U := Finset.univ.filter (fun u : U ↦ grp u = x₁)
    let fib₂ : Finset U := Finset.univ.filter (fun u : U ↦ grp u = x₂)
    have hprod_bij :
        (fib₁ ×ˢ fib₂).card =
          (Finset.univ.filter (fun t : ComparisonTask U ↦
            t.1.toFinset.image grp = {x₁, x₂})).card := by
      refine Finset.card_bij
        (fun p hp ↦ ComparisonTask.mkOfNe (u₁ := p.1) (u₂ := p.2) (fun heq ↦ hne_x <| by
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          exact h1.symm.trans (heq ▸ h2)))
        (fun p hp ↦ by
          have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
          have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
          have hto : (s(p.1, p.2) : Sym2 U).toFinset = {p.1, p.2} := by ext u; simp
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change (s(p.1, p.2) : Sym2 U).toFinset.image grp = {x₁, x₂}
          rw [hto]; ext y; simp [h1, h2])
        (fun p₁ hp₁ p₂ hp₂ heq ↦ by
          have h1₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
          have h2₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).2).2
          rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨ha, hb⟩ | ⟨ha, _⟩
          · exact Prod.ext ha hb
          · exact False.elim (hne_x (h1₁.symm.trans (ha ▸ h2₂))))
        (fun t ht ↦ by
          have himg : t.1.toFinset.image grp = {x₁, x₂} := (Finset.mem_filter.mp ht).2
          obtain ⟨u₁, hu₁_t, hu₁_x⟩ := Finset.mem_image.mp (by rw [himg]; simp : x₁ ∈ _)
          obtain ⟨u₂, hu₂_t, hu₂_x⟩ := Finset.mem_image.mp (by rw [himg]; simp : x₂ ∈ _)
          have hu_ne : u₁ ≠ u₂ := fun e ↦ hne_x (hu₁_x.symm.trans (e ▸ hu₂_x))
          refine ⟨(u₁, u₂), Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁_x⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂_x⟩⟩, Subtype.ext ?_⟩
          apply sym2_toFinset_injective
          have hcard_t : t.1.toFinset.card = 2 := by
            rw [Sym2.card_toFinset]; split_ifs with hd; exacts [(t.2 hd).elim, rfl]
          have hsub : {u₁, u₂} ⊆ t.1.toFinset := fun u hu ↦ by
            rcases Finset.mem_insert.mp hu with rfl | hu'
            exacts [hu₁_t, (Finset.mem_singleton.mp hu') ▸ hu₂_t]
          have heq_set : {u₁, u₂} = t.1.toFinset :=
            Finset.eq_of_subset_of_card_le hsub (by rw [hcard_t, Finset.card_pair hu_ne])
          ext u; rw [← heq_set]; simp [ComparisonTask.mkOfNe])
    rw [← hprod_bij, Finset.card_product, hfib x₁, hfib x₂, sq]

/-- **Effective and exact load balancing for `2-(v, k, 1)` designs**: for any `2-(v, k, 1)` design
`blocks : M → Finset X` (`2 ≤ v`, replication `r = (v - 1) / (k - 1)`) and any finite item set `U`
partitioned into `X` of uniform group size `q` (`IsUniformGroupPartition grp q`),
`(BlockIncidence.incidenceMatrix ℝ blocks, uniformWeights X)` is an ATAC distribution admitting a
data-local schedule `sched : ComparisonTask U → M` that is effectively load balanced, promotes to
`IsLoadBalanced` whenever `Fintype.card M ∣ (Fintype.card U).choose 2`, and assigns every machine
`k.choose 2 * q ^ 2 + k * (q.choose 2 / r)` comparisons whenever `r ∣ q.choose 2`. -/
theorem bibd_exists_isEffectivelyLoadBalanced {U M X : Type*} [Fintype U] [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k q : ℕ} (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v)
    {grp : U → X} (hgrp : IsUniformGroupPartition grp q) :
    let r := (v - 1) / (k - 1)
    IsATACDistribution (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) ∧
      ∃ sched : ComparisonTask U → M,
        IsLocalSchedule (BlockIncidence.incidenceMatrix ℝ blocks) grp sched ∧
        IsEffectivelyLoadBalanced sched ∧
        (Fintype.card M ∣ (Fintype.card U).choose 2 → IsLoadBalanced sched) ∧
        (r ∣ q.choose 2 →
          IsLoadBalanced sched ∧
            ∀ i : M, machineLoad sched i = k.choose 2 * q ^ 2 + k * (q.choose 2 / r)) := by
  classical
  intro r
  have ⟨_, hM_ne, hk2, _⟩ := bibd_bounds_of_two_le hB hv
  have ⟨hpencil, _, hrk⟩ := bibd_one_replication_mul_pred_eq hB hv
  have hrk' : r * (k - 1) = v - 1 := hrk
  have hr_pos : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr0 | hpos
    · rw [hr0, zero_mul] at hrk'; omega
    · exact hpos
  let quot : ℕ := q.choose 2 / r
  let rem : ℕ := q.choose 2 % r
  have hrem_lt : rem < r := Nat.mod_lt _ hr_pos
  obtain ⟨extra, hextra_sub, hextra_pen, hextra_bounds⟩ :=
    exists_equitable_subfamily hr_pos hB.card_blocks hpencil hrem_lt.le
  obtain ⟨hintra_card, hinter_card⟩ := card_tasks_with_group_image hgrp
  let G : ComparisonTask U → Finset X := fun t ↦ t.1.toFinset.image grp
  have hG_card : ∀ t : ComparisonTask U, (G t).card = 1 ∨ (G t).card = 2 := fun t ↦ by
    obtain ⟨u₁, u₂, hne, ht⟩ := ComparisonTask.exists_rep t
    subst ht
    have hto : (s(u₁, u₂) : Sym2 U).toFinset = {u₁, u₂} := by ext u; simp
    change ((s(u₁, u₂) : Sym2 U).toFinset.image grp).card = 1 ∨
      ((s(u₁, u₂) : Sym2 U).toFinset.image grp).card = 2
    rw [hto, Finset.image_insert, Finset.image_singleton]
    by_cases hgx : grp u₁ = grp u₂
    exacts [Or.inl (by simp [hgx]), Or.inr (Finset.card_pair hgx)]
  let intraTasks : X → Finset (ComparisonTask U) :=
    fun x ↦ Finset.univ.filter (fun t ↦ G t = {x})
  let w : X → M → ℕ := fun x i ↦ quot + if x ∈ extra i then 1 else 0
  have hw_sum : ∀ x : X,
      ∑ i ∈ BlockIncidence.pointPencil blocks x, w x i = (intraTasks x).card := fun x ↦ by
    simp only [w, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole]
    rw [hpencil x, hextra_pen x, hintra_card x]
    dsimp [r, quot, rem]
    exact Nat.div_add_mod (q.choose 2) ((v - 1) / (k - 1))
  choose intraAssign hintraAssign using fun x : X ↦
    exists_fiber_partition (BlockIncidence.pointPencil blocks x) (w x) (intraTasks x) (hw_sum x)
  have hinter_exists : ∀ t : ComparisonTask U, (G t).card = 2 →
      ∃! i : M, G t ⊆ blocks i := fun t hG2 ↦ by
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (hB.card_filter_subset_eq hG2)
    have hi₀_in : i₀ ∈ (Finset.univ : Finset M).filter (fun b ↦ G t ⊆ blocks b) := by
      rw [hi₀]; exact Finset.mem_singleton_self i₀
    refine ⟨i₀, (Finset.mem_filter.mp hi₀_in).2, fun i' hi' ↦ ?_⟩
    have hmem' : i' ∈ (Finset.univ : Finset M).filter (fun b ↦ G t ⊆ blocks b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩
    rw [hi₀] at hmem'; exact Finset.mem_singleton.mp hmem'
  let sched : ComparisonTask U → M := fun t ↦
    if h1 : ∃ x : X, G t = {x} then
      let x := h1.choose
      (intraAssign x ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, h1.choose_spec⟩⟩).1
    else
      (hinter_exists t ((hG_card t).resolve_left fun hc1 ↦ h1 <| by
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1; exact ⟨x, hx⟩)).choose
  have hsched_intra_iff : ∀ {t : ComparisonTask U} {x : X} (hx : G t = {x}) (i : M),
      sched t = i ↔
        (intraAssign x ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hx⟩⟩).1 = i := by
    intro t x hx i; dsimp [sched]; split_ifs with hex
    · have hchoose : hex.choose = x := Finset.singleton_injective (hex.choose_spec.symm.trans hx)
      subst hchoose; rfl
    · exact (hex ⟨x, hx⟩).elim
  have hsched_inter_iff : ∀ {t : ComparisonTask U} (hnot : ¬ ∃ x : X, G t = {x}) (i : M),
      sched t = i ↔ G t ⊆ blocks i := by
    intro t hnot i
    have hG2 : (G t).card = 2 := (hG_card t).resolve_left fun hc1 ↦ hnot <| by
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1; exact ⟨x, hx⟩
    have huniq := hinter_exists t hG2
    have hval : sched t = huniq.choose := by dsimp [sched]; split_ifs; rfl
    rw [hval]
    exact ⟨fun heq ↦ heq ▸ huniq.choose_spec.1,
      fun hsub ↦ (huniq.unique hsub huniq.choose_spec.1).symm⟩
  have hloc : IsLocalSchedule (BlockIncidence.incidenceMatrix ℝ blocks) grp sched := by
    rw [isLocalSchedule_iff]
    intro t u hu
    rw [holdsItem_incidenceMatrix_iff]
    have huG : grp u ∈ G t := Finset.mem_image_of_mem grp (Sym2.mem_toFinset.mpr hu)
    by_cases h1 : ∃ x : X, G t = {x}
    · obtain ⟨x, hx⟩ := h1
      have hsi' := (hsched_intra_iff hx (sched t)).mp rfl
      have hmem_pen : sched t ∈ BlockIncidence.pointPencil blocks x := by
        rw [← hsi']; exact (intraAssign x _).2
      have hux : grp u = x := Finset.mem_singleton.mp (by rwa [hx] at huG)
      rw [hux]
      exact (BlockIncidence.mem_pointPencil blocks).mp hmem_pen
    · exact ((hsched_inter_iff h1 (sched t)).mp rfl) huG
  have hload : ∀ i : M,
      machineLoad sched i = k.choose 2 * q ^ 2 + k * quot + (extra i).card := fun i ↦ by
    rw [machineLoad_eq_card_filter]
    let S_all := Finset.univ.filter (fun t : ComparisonTask U ↦ sched t = i)
    let S_intra := S_all.filter (fun t ↦ ∃ x : X, G t = {x})
    let S_inter := S_all.filter (fun t ↦ ¬ ∃ x : X, G t = {x})
    have hsplit : S_all.card = S_inter.card + S_intra.card := by
      rw [add_comm]
      exact (Finset.card_filter_add_card_filter_not
        (s := S_all) (p := fun t ↦ ∃ x : X, G t = {x})).symm
    have hinter_eq : S_inter =
        ((blocks i).powersetCard 2).biUnion
          (fun P ↦ Finset.univ.filter (fun t : ComparisonTask U ↦ G t = P)) := by
      ext t
      simp only [S_inter, S_all, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_powersetCard]
      refine ⟨fun ⟨hsi, hnot⟩ ↦ ?_, fun ⟨P, ⟨hP_sub, hP_card⟩, hGP⟩ ↦ ?_⟩
      · have hG2 : (G t).card = 2 := (hG_card t).resolve_left fun hc1 ↦ hnot <| by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1; exact ⟨x, hx⟩
        exact ⟨G t, ⟨(hsched_inter_iff hnot i).mp hsi, hG2⟩, rfl⟩
      · have hnot : ¬ ∃ x : X, G t = {x} := fun ⟨x, hx⟩ ↦ by
          have : P.card = 1 := hGP ▸ hx ▸ Finset.card_singleton x; omega
        exact ⟨(hsched_inter_iff hnot i).mpr (hGP ▸ hP_sub), hnot⟩
    have hinter_count : S_inter.card = k.choose 2 * q ^ 2 := by
      rw [hinter_eq, Finset.card_biUnion]
      · calc ∑ P ∈ (blocks i).powersetCard 2,
              (Finset.univ.filter (fun t : ComparisonTask U ↦ G t = P)).card
            = ∑ _P ∈ (blocks i).powersetCard 2, q ^ 2 :=
              Finset.sum_congr rfl fun P hP ↦ hinter_card P (Finset.mem_powersetCard.mp hP).2
          _ = k.choose 2 * q ^ 2 := by simp [Finset.card_powersetCard, hB.card_blocks i]
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦
          hne ((Finset.mem_filter.mp ht₁).2.symm.trans (Finset.mem_filter.mp ht₂).2)
    have hintra_eq : S_intra =
        (blocks i).biUnion (fun x ↦ (intraTasks x).filter (fun t ↦ sched t = i)) := by
      ext t
      simp only [S_intra, S_all, intraTasks, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion]
      refine ⟨fun ⟨hsi, ⟨x, hx⟩⟩ ↦ ?_, fun ⟨x, _, hx, hsi⟩ ↦ ⟨hsi, ⟨x, hx⟩⟩⟩
      have hsi' := (hsched_intra_iff hx (sched t)).mp rfl
      have hmem_pen : sched t ∈ BlockIncidence.pointPencil blocks x := by
        rw [← hsi']; exact (intraAssign x _).2
      rw [hsi, BlockIncidence.mem_pointPencil] at hmem_pen
      exact ⟨x, hmem_pen, hx, hsi⟩
    have hintra_count : S_intra.card = k * quot + (extra i).card := by
      rw [hintra_eq, Finset.card_biUnion]
      · have hterm : ∀ x ∈ blocks i,
            ((intraTasks x).filter (fun t ↦ sched t = i)).card = w x i := fun x hx_mem ↦ by
          rw [← hintraAssign x i ((BlockIncidence.mem_pointPencil blocks).mpr hx_mem)]
          refine Finset.card_bij (fun t ht ↦ ⟨t, (Finset.mem_filter.mp ht).1⟩)
            (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (hsched_intra_iff (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2 i).mp
                (Finset.mem_filter.mp ht).2⟩)
            (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun a ha ↦ ⟨a.1, Finset.mem_filter.mpr ⟨a.2,
              (hsched_intra_iff (Finset.mem_filter.mp a.2).2 i).mpr
                (Finset.mem_filter.mp ha).2⟩, Subtype.ext rfl⟩)
        calc ∑ x ∈ blocks i, ((intraTasks x).filter (fun t ↦ sched t = i)).card
            = ∑ x ∈ blocks i, w x i := Finset.sum_congr rfl hterm
          _ = ∑ x ∈ blocks i, quot + ∑ x ∈ blocks i, (if x ∈ extra i then 1 else 0) :=
              Finset.sum_add_distrib
          _ = k * quot + (extra i).card := by
              rw [Finset.sum_const, hB.card_blocks i, smul_eq_mul, Finset.sum_boole,
                Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hextra_sub i)]
              simp
      · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ ht₁ ht₂ ↦
          hne <| Finset.singleton_injective <|
            (Finset.mem_filter.mp (Finset.mem_filter.mp ht₁).1).2.symm.trans
              (Finset.mem_filter.mp (Finset.mem_filter.mp ht₂).1).2
    rw [hsplit, hinter_count, hintra_count, add_assoc]
  have heff : IsEffectivelyLoadBalanced sched := fun i₁ i₂ ↦ by
    rw [hload i₁, hload i₂]
    have hb₁ := (hextra_bounds i₁).2; have hb₂ := (hextra_bounds i₂).1; omega
  refine ⟨isATACDistribution_bibd hB hv, sched, hloc, heff,
    fun hdvd ↦ isEffectivelyLoadBalanced_and_dvd_iff_isLoadBalanced.mp ⟨heff, hdvd⟩,
    fun hr_dvd ↦ ?_⟩
  have hrem0 : rem = 0 := Nat.mod_eq_zero_of_dvd hr_dvd
  have hextra0 : ∀ i : M, (extra i).card = 0 := fun i ↦ by
    by_cases hne0 : (extra i).Nonempty
    · obtain ⟨x, hx⟩ := hne0
      have hi_pen : i ∈ (BlockIncidence.pointPencil blocks x).filter (fun i' ↦ x ∈ extra i') :=
        Finset.mem_filter.mpr ⟨(BlockIncidence.mem_pointPencil blocks).mpr (hextra_sub i hx), hx⟩
      have hpos := Finset.card_pos.mpr ⟨i, hi_pen⟩
      rw [hextra_pen x, hrem0] at hpos; omega
    · exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne0)
  have hconst : ∀ i : M, machineLoad sched i = k.choose 2 * q ^ 2 + k * quot := fun i ↦ by
    rw [hload i, hextra0 i, add_zero]
  exact ⟨fun i₁ i₂ ↦ (hconst i₁).trans (hconst i₂).symm, hconst⟩

/-- Product-carrier specialization of `bibd_exists_isEffectivelyLoadBalanced` on `X × Fin q` with
`Prod.fst : X × Fin q → X`. -/
theorem bibd_prod_exists_isEffectivelyLoadBalanced {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k : ℕ} (hB : BlockIncidence.IsBIBD blocks v k 1) (hv : 2 ≤ v)
    (q : ℕ) :
    IsATACDistribution (BlockIncidence.incidenceMatrix ℝ blocks) (uniformWeights X) ∧
      ∃ sched : ComparisonTask (X × Fin q) → M,
        IsLocalSchedule (BlockIncidence.incidenceMatrix ℝ blocks) Prod.fst sched ∧
        IsEffectivelyLoadBalanced sched ∧
        (Fintype.card M ∣ (v * q).choose 2 → IsLoadBalanced sched) := by
  obtain ⟨hDs, sched, hloc, heff, hdvd, -⟩ :=
    bibd_exists_isEffectivelyLoadBalanced hB hv (isUniformGroupPartition_fst X q)
  have hcardU : Fintype.card (X × Fin q) = v * q := by
    rw [Fintype.card_prod, hB.card_points, Fintype.card_fin]
  exact ⟨hDs, sched, hloc, heff, fun h ↦ hdvd (hcardU ▸ h)⟩

/-! ### Projective and affine plane load balancing, optimal storage, and `AG(2, 2)` witness -/

/-- Point-set block family `L → Finset P` associated to a finite configuration `(P, L)`. -/
noncomputable def lineBlocks (P L : Type*) [Membership P L] [Fintype P] : L → Finset P :=
  fun l ↦ @Finset.filter P (· ∈ l) (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional unfolding of `lineBlocks`. -/
lemma lineBlocks_def (P L : Type*) [Membership P L] [Fintype P] :
    lineBlocks P L =
      fun l ↦ @Finset.filter P (· ∈ l) (fun _ ↦ Classical.propDecidable _) Finset.univ := rfl

/-- Membership characterization for `lineBlocks P L`. -/
@[simp, grind =]
lemma mem_lineBlocks_iff {P L : Type*} [Membership P L] [Fintype P] {l : L} {p : P} :
    p ∈ lineBlocks P L l ↔ p ∈ l := by simp [lineBlocks_def]

/-- `BlockIncidence.incidenceMatrix ℝ (lineBlocks P L)` agrees with `lineIncidenceMatrix P L`. -/
theorem incidenceMatrix_lineBlocks_eq (P L : Type*) [Membership P L] [Fintype P] :
    BlockIncidence.incidenceMatrix ℝ (lineBlocks P L) = lineIncidenceMatrix P L := by
  ext l p; by_cases h : p ∈ l <;> simp [h]

/-- Any finite `Configuration.IsBlockDesign P L k m` (`0 < m`, `|P| = v`) induces an indexed
`(v, k, m)`-BIBD on `lineBlocks P L`. -/
theorem isBIBD_lineBlocks_of_isBlockDesign (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    {v k m : ℕ} [Configuration.IsBlockDesign P L k m] (hv : Fintype.card P = v) (hm : 0 < m) :
    BlockIncidence.IsBIBD (lineBlocks P L) v k m := by
  classical
  rw [BlockIncidence.isBIBD_iff]
  refine ⟨hv, hm, fun l ↦ ?_, fun T hT ↦ ?_⟩
  · have hcard : (lineBlocks P L l).card = Configuration.pointCount P l := by
      rw [Configuration.pointCount, Nat.card_eq_fintype_card, ← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun p ↦ ⟨p.1, mem_lineBlocks_iff.mp p.2⟩
          invFun := fun p ↦ ⟨p.1, mem_lineBlocks_iff.mpr p.2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact hcard.trans (Configuration.IsLineRegular.pointCount_eq l)
  · obtain ⟨p₁, p₂, hne, rfl⟩ := Finset.card_eq_two.mp hT
    have hfilt :
        (Finset.univ : Finset L).filter (fun l ↦ ({p₁, p₂} : Finset P) ⊆ lineBlocks P L l) =
          (Finset.univ : Finset L).filter (fun l ↦ p₁ ∈ l ∧ p₂ ∈ l) := by
      ext l; simp [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    rw [hfilt, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      ← Configuration.pairLineCount_def]
    exact Configuration.IsPairwiseBalanced.pairLineCount_eq hne

/-- Every finite projective plane `(P, L)` of order `n` forms a `2-(n ^ 2 + n + 1, n + 1, 1)`
design via `lineBlocks P L`. -/
theorem isBIBD_lineBlocks_projectivePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.ProjectivePlane P L] :
    let n := Configuration.ProjectivePlane.order P L
    BlockIncidence.IsBIBD (lineBlocks P L) (n ^ 2 + n + 1) (n + 1) 1 :=
  isBIBD_lineBlocks_of_isBlockDesign P L (Configuration.ProjectivePlane.card_points P L)
    Nat.one_pos

/-- No finite projective plane `(P, L)` of order `n` is a `2-(n ^ 2 + n + 1, n, 1)` design, since
each line contains `n + 1` points rather than `n`. -/
theorem not_isBIBD_lineBlocks_projectivePlane_order (P L : Type*) [Membership P L]
    [Fintype P] [Fintype L] [Configuration.ProjectivePlane P L] :
    let n := Configuration.ProjectivePlane.order P L
    ¬ BlockIncidence.IsBIBD (lineBlocks P L) (n ^ 2 + n + 1) n 1 := by
  intro n hbad
  obtain ⟨l₀⟩ := (isBIBD_lineBlocks_projectivePlane P L).nonempty
    (by have := Configuration.ProjectivePlane.one_lt_order P L; nlinarith)
  have h1 := (isBIBD_lineBlocks_projectivePlane P L).card_blocks l₀
  have h2 := hbad.card_blocks l₀
  omega

/-- Every finite affine plane `(P, L)` of order `n` forms a `2-(n ^ 2, n, 1)` design via
`lineBlocks P L`. -/
theorem isBIBD_lineBlocks_affinePlane (P L : Type*) [Membership P L] [Fintype P] [Fintype L]
    [Configuration.AffinePlane P L] :
    let n := Configuration.AffinePlane.order P L
    BlockIncidence.IsBIBD (lineBlocks P L) (n ^ 2) n 1 :=
  isBIBD_lineBlocks_of_isBlockDesign P L (Configuration.AffinePlane.fintypeCard_points_eq P L)
    Nat.one_pos

/-- Because `m = n ^ 2 + n + 1` is always odd (`m = n(n + 1) + 1`), `n ^ 2 + n + 1` divides
`((n ^ 2 + n + 1) * q).choose 2` unconditionally for every `n : ℕ` and every `q : ℕ`. -/
theorem projectivePlane_card_dvd_choose_two (n q : ℕ) :
    (n ^ 2 + n + 1) ∣ ((n ^ 2 + n + 1) * q).choose 2 := by
  let m : ℕ := n ^ 2 + n + 1
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self n
  have hm_odd : m = 2 * c + 1 := by dsimp [m]; nlinarith
  have hcop : Nat.Coprime m 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)).symm
  have heven_prod : 2 ∣ (m * q) * (m * q - 1) := by
    rcases m * q with _ | k
    · simp
    · obtain ⟨d, hd⟩ := Nat.even_mul_succ_self k
      rw [Nat.add_sub_cancel, Nat.mul_comm (k + 1) k, hd]; exact ⟨d, by omega⟩
  have hmul_choose : 2 * (m * q).choose 2 = (m * q) * (m * q - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' heven_prod
  have hdvd_two_mul : m ∣ 2 * (m * q).choose 2 := by
    rw [hmul_choose]; exact ⟨q * (m * q - 1), by ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd_two_mul

/-- **Unconditional exact load balancing and minimal data replication for finite projective
planes**: for every finite projective plane `(P, L)` of order `n` (`m = n ^ 2 + n + 1` machines and
data groups) and every uniform group partition `grp : U → P` of group size `q`,
`(lineIncidenceMatrix P L, uniformWeights P)` achieves `minStorageLimit m` *and* admits a
data-local schedule `sched : ComparisonTask U → L` that is **exactly load balanced**
(`IsLoadBalanced sched`, hence also `IsEffectivelyLoadBalanced sched`). -/
theorem projectivePlane_optimal_and_isLoadBalanced {U : Type*} [Finite U]
    (P L : Type*) [Membership P L] [Fintype P] [Fintype L] [Configuration.ProjectivePlane P L]
    {grp : U → P} {q : ℕ} (hgrp : IsUniformGroupPartition grp q) :
    let n := Configuration.ProjectivePlane.order P L
    let m := n ^ 2 + n + 1
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = ((n : ℝ) + 1) / ((n : ℝ) ^ 2 + (n : ℝ) + 1) ∧
      ∃ sched : ComparisonTask U → L,
        IsLocalSchedule (lineIncidenceMatrix P L) grp sched ∧
        IsLoadBalanced sched ∧
        IsEffectivelyLoadBalanced sched := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  intro n m
  obtain ⟨hDs, hcardL, hcardP, -, -, -, hopt, hmin⟩ := projectivePlane_optimal_atac P L
  have hv : 2 ≤ m := by have := Configuration.ProjectivePlane.one_lt_order P L; dsimp [m]; nlinarith
  obtain ⟨-, sched, hloc, heff, hdvd_imp, -⟩ :=
    bibd_exists_isEffectivelyLoadBalanced (isBIBD_lineBlocks_projectivePlane P L) hv hgrp
  rw [incidenceMatrix_lineBlocks_eq] at hloc
  have hcardU : Fintype.card U = m * q := by rw [hgrp.card_items_eq, hcardP]
  have hdvd : Fintype.card L ∣ (Fintype.card U).choose 2 := by
    rw [hcardL, hcardU]; exact projectivePlane_card_dvd_choose_two n q
  exact ⟨hDs, hopt, hmin, sched, hloc, hdvd_imp hdvd, heff⟩

/-- At `q = 1` item per group, `(n ^ 2 + n)` divides `(n ^ 2).choose 2` for every `n : ℕ`. -/
theorem affinePlane_card_dvd_choose_two_one (n : ℕ) :
    (n ^ 2 + n) ∣ (n ^ 2).choose 2 := by
  rcases n with _ | k
  · simp
  · obtain ⟨c, hc⟩ := Nat.even_mul_succ_self k
    have hmul : (k + 1) ^ 2 * ((k + 1) ^ 2 - 1) = 2 * (((k + 1) ^ 2 + (k + 1)) * c) := by
      have h1 : 1 ≤ (k + 1) ^ 2 := by nlinarith
      zify [h1]
      linear_combination ((k : ℤ) + 1) * ((k : ℤ) + 2) * (by exact_mod_cast hc :
        (k : ℤ) * ((k : ℤ) + 1) = (c : ℤ) + (c : ℤ))
    rw [Nat.choose_two_right, hmul, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
    exact dvd_mul_right _ c

/-- **Effective load balancing, exact-divisibility criterion, and minimal data replication for
finite affine planes**: for every finite affine plane `(P, L)` of order `n` (`m = n ^ 2 + n`
machines, `n ^ 2` data groups) and every uniform group partition `grp : U → P` of size `q`,
`(lineIncidenceMatrix P L, uniformWeights P)` achieves `minStorageLimit m = 1 / n` and admits a
data-local effectively load-balanced schedule, which promotes to `IsLoadBalanced` whenever
`(n ^ 2 + n) ∣ (n ^ 2 * q).choose 2` (in particular for `q = 1` and when `(n + 1) ∣ q.choose 2`). -/
theorem affinePlane_optimal_and_isEffectivelyLoadBalanced {U : Type*} [Finite U]
    (P L : Type*) [Membership P L] [Fintype P] [Fintype L] [Configuration.AffinePlane P L]
    {grp : U → P} {q : ℕ} (hgrp : IsUniformGroupPartition grp q) :
    let n := Configuration.AffinePlane.order P L
    let m := n ^ 2 + n
    IsATACDistribution (lineIncidenceMatrix P L) (uniformWeights P) ∧
      storageLimit (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit m ∧
      minStorageLimit m = 1 / (n : ℝ) ∧
      ∃ sched : ComparisonTask U → L,
        IsLocalSchedule (lineIncidenceMatrix P L) grp sched ∧
        IsEffectivelyLoadBalanced sched ∧
        (m ∣ (n ^ 2 * q).choose 2 → IsLoadBalanced sched) ∧
        ((n + 1) ∣ q.choose 2 →
          IsLoadBalanced sched ∧
            ∀ l : L, machineLoad sched l = n.choose 2 * q ^ 2 + n * (q.choose 2 / (n + 1))) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  intro n m
  have hn2 : 2 ≤ n := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  have hv : 2 ≤ n ^ 2 := by nlinarith
  obtain ⟨hDs, hcardL, hcardP, -, -, -, hopt, hmin⟩ := affinePlane_optimal_atac P L
  obtain ⟨-, sched, hloc, heff, hdvd_imp, hr_imp⟩ :=
    bibd_exists_isEffectivelyLoadBalanced (isBIBD_lineBlocks_affinePlane P L) hv hgrp
  rw [incidenceMatrix_lineBlocks_eq] at hloc
  have hcardU : Fintype.card U = n ^ 2 * q := by rw [hgrp.card_items_eq, hcardP]
  have hr_eq : (n ^ 2 - 1) / (n - 1) = n + 1 := by
    have hfac : n ^ 2 - 1 = (n + 1) * (n - 1) := by
      zify [show 1 ≤ n by omega, show 1 ≤ n ^ 2 by nlinarith]; ring
    rw [hfac, Nat.mul_div_cancel _ (by omega : 0 < n - 1)]
  rw [hr_eq] at hr_imp
  exact ⟨hDs, hopt, hmin, sched, hloc, heff,
    fun hm_dvd ↦ hdvd_imp (by rwa [hcardL, hcardU]), hr_imp⟩

/-- Exact load-balancing characterization on any finite affine plane `(P, L)` of order `n`: under a
uniform `q`-item group partition `grp : U → P`, a data-local load-balanced schedule exists if and
only if `(n ^ 2 + n) ∣ (n ^ 2 * q).choose 2`. -/
theorem affinePlane_exists_isLoadBalanced_iff {U : Type*} [Finite U]
    (P L : Type*) [Membership P L] [Finite P] [Finite L] [Configuration.AffinePlane P L]
    {grp : U → P} {q : ℕ} (hgrp : IsUniformGroupPartition grp q) :
    let n := Configuration.AffinePlane.order P L
    (∃ sched : ComparisonTask U → L,
      IsLocalSchedule (lineIncidenceMatrix P L) grp sched ∧ IsLoadBalanced sched) ↔
      (n ^ 2 + n) ∣ (n ^ 2 * q).choose 2 := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype P := Fintype.ofFinite P
  let _ : Fintype L := Fintype.ofFinite L
  intro n
  have : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  have hcardL : Fintype.card L = n ^ 2 + n :=
    (Configuration.AffinePlane.fintypeCard_lines_eq P L).trans (by ring)
  have hcardU : Fintype.card U = n ^ 2 * q := by
    rw [hgrp.card_items_eq, Configuration.AffinePlane.fintypeCard_points_eq P L]
  constructor
  · rintro ⟨sched, -, hbal⟩
    have hdvd := exists_isLoadBalanced_imp_card_dvd ⟨sched, hbal⟩
    rwa [hcardL, hcardU] at hdvd
  · intro hdvd
    obtain ⟨-, -, -, sched, hloc, -, hdvd_imp, -⟩ :=
      affinePlane_optimal_and_isEffectivelyLoadBalanced P L hgrp
    exact ⟨sched, hloc, hdvd_imp hdvd⟩

/-- Concrete divisibility witness on `AG(2, 2)` (`P = ZMod 2 × ZMod 2`, `4` data groups,
`L = Configuration.AffinePlaneLine (ZMod 2)`, `6` machines) with `q = 2` items per group (`8` items,
`28` comparison tasks): a data-local *effectively* load-balanced schedule exists, whereas *no*
exact `IsLoadBalanced` schedule exists because `6 ∤ 28`. -/
theorem ag2_two_q2_not_isLoadBalanced :
    let P := ZMod 2 × ZMod 2
    let L := Configuration.AffinePlaneLine (ZMod 2)
    let U := P × Fin 2
    Configuration.AffinePlane P L ∧
      Nat.card L = 6 ∧
      Fintype.card U = 8 ∧
      Nat.card (ComparisonTask U) = 28 ∧
      IsUniformGroupPartition (Prod.fst : U → P) 2 ∧
      (∃ sched : ComparisonTask U → L,
        IsLocalSchedule (lineIncidenceMatrix P L) Prod.fst sched ∧
          IsEffectivelyLoadBalanced sched) ∧
      ¬ ∃ sched : ComparisonTask U → L, IsLoadBalanced sched := by
  classical
  intro P L U
  have : Finite L := Configuration.AffinePlane.finite_lines_of_finite_points (P := P)
  let _ : Fintype L := Fintype.ofFinite L
  have : Nonempty L := (Configuration.AffinePlane.nontrivial_lines P L).to_nonempty
  have hcardL_nat : Nat.card L = 6 := Configuration.card_lines_coord_zmodTwo
  have hcardL : Fintype.card L = 6 := Nat.card_eq_fintype_card.symm.trans hcardL_nat
  have hcardU : Fintype.card U = 8 := by decide
  have hcardTasks : Nat.card (ComparisonTask U) = 28 := by
    rw [natCard_comparisonTask, hcardU]; decide
  have hgrp : IsUniformGroupPartition (Prod.fst : U → P) 2 := isUniformGroupPartition_fst P 2
  obtain ⟨-, -, -, sched, hloc, heff, -, -⟩ :=
    affinePlane_optimal_and_isEffectivelyLoadBalanced P L hgrp
  refine ⟨inferInstance, hcardL_nat, hcardU, hcardTasks, hgrp, ⟨sched, hloc, heff⟩, fun hex ↦ ?_⟩
  have hdvd := exists_isLoadBalanced_imp_card_dvd hex
  rw [hcardL, hcardU] at hdvd
  exact (by decide : ¬ 6 ∣ Nat.choose 8 2) hdvd

/-! ### Single-machine fault tolerance and joint intended-domain benchmarks -/

/-- A data-distribution matrix `D : Matrix M X ℝ` is *single-failure fault tolerant* if after any
single machine `i_fail : M` fails, every data group `x : X` remains stored on at least one
surviving machine `i ≠ i_fail`. -/
def IsSingleFailureTolerant {M X : Type*} (D : Matrix M X ℝ) : Prop :=
  ∀ (i_fail : M) (x : X), ∃ i : M, i ≠ i_fail ∧ D i x ≠ 0
/-- Definitional unfolding of `IsSingleFailureTolerant`. -/
lemma isSingleFailureTolerant_def {M X : Type*} (D : Matrix M X ℝ) :
    IsSingleFailureTolerant D = ∀ (i_fail : M) (x : X), ∃ i : M, i ≠ i_fail ∧ D i x ≠ 0 := rfl
/-- Characterization of `IsSingleFailureTolerant`. -/
@[simp, grind =] lemma isSingleFailureTolerant_iff {M X : Type*} {D : Matrix M X ℝ} :
    IsSingleFailureTolerant D ↔ ∀ (i_fail : M) (x : X), ∃ i : M, i ≠ i_fail ∧ D i x ≠ 0 := Iff.rfl
/-- Under a single-failure fault-tolerant distribution `D`, for any item partition `grp : U → X` and
any failed machine `i_fail : M`, every data item `u : U` remains stored on some surviving machine
`i ≠ i_fail`. -/
theorem IsSingleFailureTolerant.exists_holdsItem_ne {U M X : Type*} {D : Matrix M X ℝ}
    (hft : IsSingleFailureTolerant D) (grp : U → X) (i_fail : M) (u : U) :
    ∃ i : M, i ≠ i_fail ∧ HoldsItem D grp i u := hft i_fail (grp u)

/-- On a nonempty finite cluster `M`, `BlockIncidence.incidenceMatrix ℝ blocks` is single-failure
fault tolerant if and only if every data group `x : X` is replicated on at least `2` machines. -/
theorem isSingleFailureTolerant_incidenceMatrix_iff {M X : Type*} [Fintype M] [Nonempty M]
    (blocks : M → Finset X) :
    IsSingleFailureTolerant (BlockIncidence.incidenceMatrix ℝ blocks) ↔
      ∀ x : X, 2 ≤ (BlockIncidence.pointPencil blocks x).card := by
  classical
  constructor
  · intro hft x
    obtain ⟨i₀⟩ := ‹Nonempty M›
    obtain ⟨i₁, _, hmem₁⟩ := hft i₀ x
    have hx₁ : x ∈ blocks i₁ := (holdsItem_incidenceMatrix_iff blocks id i₁ x).mp hmem₁
    obtain ⟨i₂, hne₂₁, hmem₂⟩ := hft i₁ x
    have hx₂ : x ∈ blocks i₂ := (holdsItem_incidenceMatrix_iff blocks id i₂ x).mp hmem₂
    have hsub : ({i₁, i₂} : Finset M) ⊆ BlockIncidence.pointPencil blocks x := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact (BlockIncidence.mem_pointPencil blocks).mpr hx₁
      · rw [Finset.mem_singleton.mp hi']
        exact (BlockIncidence.mem_pointPencil blocks).mpr hx₂
    exact (Finset.card_pair hne₂₁.symm) ▸ Finset.card_le_card hsub
  · intro hrep i_fail x
    have hcard_pos : 0 < ((BlockIncidence.pointPencil blocks x).erase i_fail).card := by
      have h2 := hrep x
      by_cases hm : i_fail ∈ BlockIncidence.pointPencil blocks x
      · rw [Finset.card_erase_of_mem hm]; omega
      · rw [Finset.erase_eq_of_notMem hm]; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard_pos
    obtain ⟨hne, hpen⟩ := Finset.mem_erase.mp hi
    exact ⟨i, hne, (holdsItem_incidenceMatrix_iff blocks id i x).mpr
      ((BlockIncidence.mem_pointPencil blocks).mp hpen)⟩

/-- Every incomplete `(v, k, l)`-BIBD (`2 ≤ v` and `k < v`) is single-failure fault tolerant, since
every symbol has replication `r ≥ 2`. -/
theorem bibd_isSingleFailureTolerant {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k l : ℕ} (hB : BlockIncidence.IsBIBD blocks v k l)
    (hv : 2 ≤ v) (hkv : k < v) :
    IsSingleFailureTolerant (BlockIncidence.incidenceMatrix ℝ blocks) := by
  have : Nonempty M := hB.nonempty hv
  have hk2 : 2 ≤ k := (hB.le_of_isTDesign hv).1
  rw [isSingleFailureTolerant_incidenceMatrix_iff]
  intro x
  have hmul := bibd_replication_mul_pred_eq hB x
  have hl1 : 1 ≤ l := hB.pos
  have hgt : 1 * (k - 1) < (BlockIncidence.pointPencil blocks x).card * (k - 1) := by
    rw [hmul]
    calc 1 * (k - 1) = k - 1 := one_mul _
      _ < v - 1 := by omega
      _ = 1 * (v - 1) := (one_mul _).symm
      _ ≤ l * (v - 1) := Nat.mul_le_mul_right (v - 1) hl1
  have h1lt : 1 < (BlockIncidence.pointPencil blocks x).card :=
    (Nat.mul_lt_mul_right (by omega : 0 < k - 1)).mp hgt
  omega

/-- Sharpness of `k < v` for single-failure fault tolerance: the complete `1`-machine `2-(3, 3, 1)`
design `completeThreeBlocks` is not single-failure fault tolerant. -/
theorem not_isSingleFailureTolerant_completeThreeBlocks :
    ¬ IsSingleFailureTolerant (BlockIncidence.incidenceMatrix ℝ completeThreeBlocks) := fun hft ↦ by
  obtain ⟨i, hne, -⟩ := hft 0 0; exact hne (Subsingleton.elim i 0)

/-- Every finite projective plane `(P, L)` yields a single-failure fault-tolerant ATAC matrix
`lineIncidenceMatrix P L`. -/
theorem projectivePlane_isSingleFailureTolerant (P L : Type*) [Membership P L]
    [Finite P] [Finite L] [Configuration.ProjectivePlane P L] :
    IsSingleFailureTolerant (lineIncidenceMatrix P L) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype L := Fintype.ofFinite L
  rw [← incidenceMatrix_lineBlocks_eq]
  have hn := Configuration.ProjectivePlane.one_lt_order P L
  exact bibd_isSingleFailureTolerant (isBIBD_lineBlocks_projectivePlane P L)
    (by nlinarith) (by nlinarith)

/-- Every finite affine plane `(P, L)` yields a single-failure fault-tolerant ATAC matrix
`lineIncidenceMatrix P L`. -/
theorem affinePlane_isSingleFailureTolerant (P L : Type*) [Membership P L]
    [Finite P] [Finite L] [Configuration.AffinePlane P L] :
    IsSingleFailureTolerant (lineIncidenceMatrix P L) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P; let _ : Fintype L := Fintype.ofFinite L
  rw [← incidenceMatrix_lineBlocks_eq]
  have hn := Configuration.AffinePlane.two_le_order (P := P) (L := L)
  exact bibd_isSingleFailureTolerant (isBIBD_lineBlocks_affinePlane P L)
    (by nlinarith) (by nlinarith)

/-- `fig1Blocks` is a `2-(3, 2, 1)` design on `Fin 3`. -/
theorem isBIBD_fig1Blocks : BlockIncidence.IsBIBD fig1Blocks 3 2 1 := by
  rw [BlockIncidence.isBIBD_iff]; refine ⟨Fintype.card_fin 3, Nat.one_pos, ?_, ?_⟩ <;> decide
/-- The `3`-machine ATAC incidence matrix `fig1Matrix` is single-failure fault tolerant. -/
theorem fig1Matrix_isSingleFailureTolerant : IsSingleFailureTolerant fig1Matrix := by
  rw [← incidenceMatrix_fig1Blocks]
  exact bibd_isSingleFailureTolerant isBIBD_fig1Blocks (by omega) (by omega)

/-- Post-failure loss of pairwise co-locality in an incomplete `2-(v, k, 1)` design: for any two
distinct data groups `x₁ ≠ x₂`, there is a unique machine `i₀` holding both `x₁` and `x₂`; if `i₀`
fails, *no* surviving machine `i ≠ i₀` holds `x₁` and `x₂` together, although both `x₁` and `x₂`
remain individually recoverable from (distinct) surviving machines. -/
theorem bibd_one_not_pairLocal_after_failure {M X : Type*} [Fintype M] [Fintype X]
    {blocks : M → Finset X} {v k : ℕ} (hB : BlockIncidence.IsBIBD blocks v k 1)
    (hv : 2 ≤ v) (hkv : k < v) {x₁ x₂ : X} (hne : x₁ ≠ x₂) :
    (∃! i₀ : M, x₁ ∈ blocks i₀ ∧ x₂ ∈ blocks i₀) ∧
      ∀ i₀ : M, x₁ ∈ blocks i₀ ∧ x₂ ∈ blocks i₀ →
        (∀ i : M, i ≠ i₀ →
          ¬ (BlockIncidence.incidenceMatrix ℝ blocks i x₁ ≠ 0 ∧
              BlockIncidence.incidenceMatrix ℝ blocks i x₂ ≠ 0)) ∧
        (∃ i₁ : M, i₁ ≠ i₀ ∧ BlockIncidence.incidenceMatrix ℝ blocks i₁ x₁ ≠ 0) ∧
        (∃ i₂ : M, i₂ ≠ i₀ ∧ BlockIncidence.incidenceMatrix ℝ blocks i₂ x₂ ≠ 0) := by
  classical
  obtain ⟨b₀, hb₀⟩ := Finset.card_eq_one.mp (hB.card_filter_pair_eq hne)
  have hb₀_in : b₀ ∈ (Finset.univ : Finset M).filter (fun b ↦ x₁ ∈ blocks b ∧ x₂ ∈ blocks b) := by
    rw [hb₀]; exact Finset.mem_singleton_self b₀
  have hb₀_mem : x₁ ∈ blocks b₀ ∧ x₂ ∈ blocks b₀ := (Finset.mem_filter.mp hb₀_in).2
  have huniq : ∀ b : M, x₁ ∈ blocks b ∧ x₂ ∈ blocks b → b = b₀ := fun b hb ↦ by
    have hmem : b ∈ (Finset.univ : Finset M).filter (fun b' ↦ x₁ ∈ blocks b' ∧ x₂ ∈ blocks b') :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    rw [hb₀] at hmem; exact Finset.mem_singleton.mp hmem
  have hft := bibd_isSingleFailureTolerant hB hv hkv
  refine ⟨⟨b₀, hb₀_mem, huniq⟩, fun i₀ hi₀ ↦ ⟨fun i hi_ne ⟨h1, h2⟩ ↦ ?_, hft i₀ x₁, hft i₀ x₂⟩⟩
  have hx1 : x₁ ∈ blocks i := (holdsItem_incidenceMatrix_iff blocks id i x₁).mp h1
  have hx2 : x₂ ∈ blocks i := (holdsItem_incidenceMatrix_iff blocks id i x₂).mp h2
  exact hi_ne ((huniq i ⟨hx1, hx2⟩).trans (huniq i₀ hi₀).symm)

/-- Joint intended-domain benchmark on the `3`-machine, `24`-item distribution `(fig1Matrix,
fig1Weights)`: it achieves `minStorageLimit 3 = 2 / 3`, is single-failure fault tolerant, and
admits a data-local load-balanced schedule assigning `92` item comparisons to each of the `3`
machines (`24.choose 2 = 276 = 3 * 92`). -/
theorem fig1_atac_loadBalanced_and_faultTolerant :
    IsATACDistribution fig1Matrix fig1Weights ∧
      storageLimit fig1Matrix fig1Weights = minStorageLimit 3 ∧
      minStorageLimit 3 = 2 / 3 ∧
      IsSingleFailureTolerant fig1Matrix ∧
      ∃ sched : ComparisonTask (Fin 24) → Fin 3,
        IsLocalSchedule fig1Matrix fig1ItemGroup sched ∧
        IsLoadBalanced sched ∧
        ∀ i : Fin 3, machineLoad sched i = 92 := by
  obtain ⟨-, sched, hloc, -, -, hr_imp⟩ :=
    bibd_exists_isEffectivelyLoadBalanced isBIBD_fig1Blocks (by omega)
      isUniformGroupPartition_fig1ItemGroup
  rw [incidenceMatrix_fig1Blocks] at hloc
  obtain ⟨hbal, hload⟩ := hr_imp (by decide : (3 - 1) / (2 - 1) ∣ (8 : ℕ).choose 2)
  exact ⟨isATACDistribution_fig1, storageLimit_fig1.trans minStorageLimit_three.symm,
    minStorageLimit_three, fig1Matrix_isSingleFailureTolerant, sched, hloc, hbal,
    fun i ↦ (hload i).trans (by decide)⟩

/-- Joint intended-domain benchmark on the Fano plane `PG(2, 2)` (`7` machines, `7` data groups)
for any uniform group size `q`: minimal storage limit `3 / 7`, single-failure fault tolerance, and
exact data-local `IsLoadBalanced` scheduling. -/
theorem fanoPlane_joint_benchmark (q : ℕ) :
    let PG := ℙ (ZMod 2) (Fin 3 → ZMod 2)
    ∃ (inst : Fintype PG),
      @Fintype.card PG inst = 7 ∧
      @IsATACDistribution PG PG inst inst
        (lineIncidenceMatrix PG PG) (@uniformWeights PG inst) ∧
      @storageLimit PG PG inst inst
        (lineIncidenceMatrix PG PG) (@uniformWeights PG inst) = minStorageLimit 7 ∧
      minStorageLimit 7 = 3 / 7 ∧
      IsSingleFailureTolerant (lineIncidenceMatrix PG PG) ∧
      ∃ sched : ComparisonTask (PG × Fin q) → PG,
        IsLocalSchedule (lineIncidenceMatrix PG PG) Prod.fst sched ∧
        IsLoadBalanced sched := by
  classical
  intro PG
  let inst : Fintype PG := Fintype.ofFinite PG
  have hord : Configuration.ProjectivePlane.order PG PG = 2 :=
    (order_projectivePlane_ofField (ZMod 2)).trans (ZMod.card 2)
  obtain ⟨hDs, hopt, hmin, sched, hloc, hbal, -⟩ :=
    projectivePlane_optimal_and_isLoadBalanced PG PG (isUniformGroupPartition_fst PG q)
  have hcard : Fintype.card PG = 7 := by
    rw [Configuration.ProjectivePlane.card_points PG PG, hord]; norm_num
  rw [hord] at hopt hmin
  norm_num at hopt hmin
  exact ⟨inst, hcard, hDs, hopt, hmin, projectivePlane_isSingleFailureTolerant PG PG,
    sched, hloc, hbal⟩

/-- Joint intended-domain benchmark on the affine plane `AG(2, 3)` (`12` machines, `9` data groups)
with `q = 8` items per group (`72` items, `2556` comparisons): minimal storage limit `1 / 3`,
single-failure fault tolerance, and exact data-local `IsLoadBalanced` scheduling with `213`
comparisons per machine. -/
theorem ag2_three_joint_benchmark :
    let P := ZMod 3 × ZMod 3
    let L := Configuration.AffinePlaneLine (ZMod 3)
    ∃ (instL : Fintype L),
      @Fintype.card L instL = 12 ∧
      @IsATACDistribution L P instL inferInstance
        (lineIncidenceMatrix P L) (uniformWeights P) ∧
      @storageLimit L P instL inferInstance
        (lineIncidenceMatrix P L) (uniformWeights P) = minStorageLimit 12 ∧
      minStorageLimit 12 = 1 / 3 ∧
      IsSingleFailureTolerant (lineIncidenceMatrix P L) ∧
      ∃ sched : ComparisonTask (P × Fin 8) → L,
        IsLocalSchedule (lineIncidenceMatrix P L) Prod.fst sched ∧
        IsLoadBalanced sched ∧
        ∀ l : L, machineLoad sched l = 213 := by
  classical
  intro P L
  have : Finite L := Configuration.AffinePlane.finite_lines_of_finite_points (P := P)
  let instL : Fintype L := Fintype.ofFinite L
  have hord : Configuration.AffinePlane.order P L = 3 :=
    (Configuration.affineOrder_coord_eq_card (ZMod 3)).trans (Nat.card_zmod 3)
  obtain ⟨hDs, hopt, hmin, sched, hloc, -, -, hr_imp⟩ :=
    affinePlane_optimal_and_isEffectivelyLoadBalanced P L (isUniformGroupPartition_fst P 8)
  have hcardL : Fintype.card L = 12 := by
    rw [Configuration.AffinePlane.fintypeCard_lines_eq P L, hord]
  rw [hord] at hopt hmin hr_imp
  norm_num at hopt hmin
  obtain ⟨hbal, hload⟩ := hr_imp (by decide : 3 + 1 ∣ (8 : ℕ).choose 2)
  exact ⟨instL, hcardL, hDs, hopt, hmin, affinePlane_isSingleFailureTolerant P L,
    sched, hloc, hbal, fun l ↦ (hload l).trans (by decide)⟩

end Papers.arxiv_2308_15000

end
