module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ann-Kathrin Elm, Hendrik Heine,
   "Limit-closed Profiles", arXiv:2309.06954, https://arxiv.org/abs/2309.06954. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SeparationSystem.ProfileUncrossing
public import Papers.arxiv_2309_06954.PointedSubuniverse
import Papers.arxiv_2309_06954.TangleTree
import Mathlib.Data.Set.Finite.Basic

/-!
# Counterexample to Section 5 Induced-Closedness and Infinite Benchmark

Under standard Lean axioms, this module provides concrete infinite models on `Set ℕ` for Section 5
(`limitclosedprofiles.tex`) of Ann-Kathrin Elm and Hendrik Heine,
*Limit-closed Profiles*, `arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.natShiftOrd`, `natShiftSubmodularUniverse`, `natPointProfile`,
  `natCounterPs`, `section5_induced_closed_counterexample`: concrete `SubmodularUniverse` on
  `Set ℕ` and family of pairwise distinguishable regular, robust, closed `3`-profiles refuting the
  three Section 5 proof assertions at `k = 1` (`limitclosedprofiles.tex`, L378--379, L416):
  order-bounded chain-closedness of `U_P`, closedness of induced profiles in `\mathcal{Q}_P`, and
  existence of a least (or minimal) element in the fiber equivalence class `X`.
* `Papers.arxiv_2309_06954.natTrivOrd`, `natTrivSubmodularUniverse`, `natTrivPointProfile`,
  `natTrivPs`, `thm_main_infinite_nonvacuous`: order-bounded chain-closed `SubmodularUniverse` on
  `Set ℕ` with an infinite family of pairwise distinguishable, regular, robust, closed, and
  hereditarily closed `2`-profiles witnessing every conclusion of
  `thm_main_with_rem_hereditary` and `thm_main_of_isOrderBoundedChainClosed`.

## Source correspondence

* `limitclosedprofiles.tex`, L378--379, L416 (Section 5 proof step refutation):
  `Papers.arxiv_2309_06954.section5_induced_closed_counterexample`.
* `limitclosedprofiles.tex`, `\label{main}` and Remark (L353--359, infinite non-vacuity witness):
  `Papers.arxiv_2309_06954.thm_main_infinite_nonvacuous`.

## Formalization Notes

* Section 5 (`limitclosedprofiles.tex`, L378--379, L416) asserts that for closed profiles in any
  submodular universe `U`, `U_P` is closed under bounded-order chain suprema, every induced
  profile in `\mathcal{Q}_P` is closed, and `X` has a least element.
  `section5_induced_closed_counterexample` refutes all three assertions simultaneously on
  `natShiftSubmodularUniverse` (`Set ℕ`).
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder
open Combinatorics.SeparationLattice (Subuniv)
open Combinatorics.SubmodularUniverse
open Combinatorics.ProfileOf hiding Distinguishes distinguishes_def distinguishes_iff
  distinguishes_comm distinguishes_rev_iff
open scoped Combinatorics.SeparationOrder

/-! ### Counterexample to Section 5 Induced-Closedness and Infinite Benchmark -/

section NatBooleanHelpers

/-- Local Boolean-algebra `SeparationLattice` instance on `Set ℕ`. -/
private local instance instNatBoolSepUniv : SeparationLattice (Set ℕ) :=
  SeparationLattice.ofBooleanAlgebra (Set ℕ)

private lemma isLUB_sUnion_nat (C : Set (Set ℕ)) : IsLUB C (⋃₀ C) :=
  ⟨fun _ hA ↦ Set.subset_sUnion_of_mem hA, fun _ hB ↦ Set.sUnion_subset hB⟩

private lemma not_finite_of_inj_into {S : Set ℕ} (f : ℕ → ℕ) (hinj : Function.Injective f)
    (hf : ∀ k : ℕ, f k ∈ S) : ¬ S.Finite := fun hS ↦
  Set.infinite_range_of_injective hinj (hS.subset (by rintro _ ⟨k, rfl⟩; exact hf k))

private lemma natPrincipal_props (m : ℕ) :
    SeparationLattice.IsProfile (Set.univ : Set (Set ℕ)) {A : Set ℕ | m ∉ A} ∧
      SeparationLattice.IsRegularProfile (Set.univ : Set (Set ℕ)) {A : Set ℕ | m ∉ A} ∧
      SeparationLattice.IsClosedProfile (Set.univ : Set (Set ℕ)) {A : Set ℕ | m ∉ A} := by
  have hp : SeparationLattice.IsProfile (Set.univ : Set (Set ℕ)) {A : Set ℕ | m ∉ A} :=
    SeparationLattice.isProfile_iff.mpr
      ⟨⟨Set.subset_univ _, fun A _ ↦
        ⟨(Classical.em (m ∈ A)).symm.imp id fun hm hmc ↦ hmc hm, fun ⟨h₁, h₂⟩ ↦ h₂ h₁⟩⟩,
        fun _ B hle _ hmA hmB ↦ hmB ((hle : _ ⊆ B) (Classical.not_not.mp hmA)),
      fun A B hmA hmB hmem ↦ (hmem : m ∉ (A ∪ B)ᶜ) fun hAB ↦ hAB.elim hmA hmB⟩
  exact ⟨hp, SeparationLattice.isRegularProfile_iff.mpr
      ⟨hp, fun A hmA hcs ↦ hmA ((isCoSmall_iff.mp hcs : Aᶜ ⊆ A) hmA)⟩,
    SeparationLattice.isClosedProfile_iff.mpr
      ⟨hp, fun C hC _ _ ↦ ⟨⋃₀ C, fun ⟨_, hAC, hmA⟩ ↦ hC hAC hmA, isLUB_sUnion_nat C⟩⟩⟩

private lemma natPrincipal_distinguishes {m n : ℕ} (hmn : m ≠ n) :
    SeparationLattice.Distinguishes ({m} : Set ℕ) {A : Set ℕ | m ∉ A} {A : Set ℕ | n ∉ A} :=
  SeparationLattice.distinguishes_iff.mpr ⟨fun h ↦ by
      rw [isDegenerate_iff] at h
      exact (show m ∈ ({m} : Set ℕ)ᶜ from by
        change m ∈ SeparationOrder.rev ({m} : Set ℕ)
        rw [h]
        exact Set.mem_singleton m)
        (Set.mem_singleton m),
    .inr ⟨fun h ↦ h (Set.mem_singleton m), fun h ↦ hmn (Set.mem_singleton_iff.mp h).symm⟩⟩

end NatBooleanHelpers

section Section5Counterexample

private def natPosB : Set ℕ := {n : ℕ | 1 ≤ n}

/-- Auxiliary three-valued cardinality gauge `0 / 1 / 2` on subsets of `ℕ`. -/
private noncomputable def halfFinOrd (X : Set ℕ) : ℕ :=
  @ite ℕ (X = ∅) (Classical.propDecidable _) 0 (@ite ℕ X.Finite (Classical.propDecidable _) 1 2)

private lemma halfFinOrd_eq_zero_iff {X : Set ℕ} : halfFinOrd X = 0 ↔ X = ∅ := by
  simp only [halfFinOrd]
  split_ifs with h <;> simp [h]

private lemma halfFinOrd_eq_two {X : Set ℕ} (hinf : ¬ X.Finite) : halfFinOrd X = 2 := by
  have hne : X ≠ ∅ := fun h ↦ hinf (h ▸ Set.finite_empty)
  simp [halfFinOrd, hne, hinf]

private lemma halfFinOrd_le_one_iff {X : Set ℕ} : halfFinOrd X ≤ 1 ↔ X.Finite := by
  simp only [halfFinOrd]
  split_ifs with h₁ h₂
  exacts [h₁ ▸ by simp, by simp [h₂], by simp [h₂]]

private lemma halfFinOrd_submod (X Y : Set ℕ) :
    halfFinOrd (X ∪ Y) + halfFinOrd (X ∩ Y) ≤ halfFinOrd X + halfFinOrd Y := by
  have hle2 : ∀ Z : Set ℕ, halfFinOrd Z ≤ 2 := fun Z ↦ by dsimp [halfFinOrd]; split_ifs <;> omega
  by_cases hX0 : X = ∅; · subst hX0; simp [halfFinOrd_eq_zero_iff.mpr rfl]
  by_cases hY0 : Y = ∅; · subst hY0; simp [halfFinOrd_eq_zero_iff.mpr rfl]
  have := Nat.one_le_iff_ne_zero.mpr (mt halfFinOrd_eq_zero_iff.mp hX0)
  have := Nat.one_le_iff_ne_zero.mpr (mt halfFinOrd_eq_zero_iff.mp hY0)
  have := hle2 (X ∪ Y)
  have := hle2 (X ∩ Y)
  by_cases hXf : X.Finite <;> by_cases hYf : Y.Finite
  · have := halfFinOrd_le_one_iff.mpr (hXf.subset (Set.inter_subset_left : X ∩ Y ⊆ X))
    have := halfFinOrd_le_one_iff.mpr (hXf.union hYf)
    omega
  · have := halfFinOrd_le_one_iff.mpr (hXf.subset (Set.inter_subset_left : X ∩ Y ⊆ X))
    rw [halfFinOrd_eq_two hYf]
    omega
  · have := halfFinOrd_le_one_iff.mpr (hYf.subset (Set.inter_subset_right : X ∩ Y ⊆ Y))
    rw [halfFinOrd_eq_two hXf]
    omega
  · rw [halfFinOrd_eq_two hXf, halfFinOrd_eq_two hYf]
    omega

private lemma natPosB_compl_inf {A : Set ℕ} (hfin : (A ∩ natPosB).Finite) :
    ¬ (Aᶜ ∩ natPosB).Finite := fun h₂ ↦
  not_finite_of_inj_into (· + 1) (fun _ _ e ↦ by simp at e; omega)
    (fun k ↦ by change 1 ≤ k + 1; omega) ((hfin.union h₂).subset fun x hx ↦
      (Classical.em (x ∈ A)).elim (fun hA ↦ .inl ⟨hA, hx⟩) (fun hA ↦ .inr ⟨hA, hx⟩))

/-- Submodular order function on `Set ℕ` taking values in `{0, 1, 2}` according to whether
`A ∩ {n | 1 ≤ n}` and `Aᶜ ∩ {n | 1 ≤ n}` are empty, finite nonempty, or infinite. -/
noncomputable def natShiftOrd (A : Set ℕ) : ℕ :=
  halfFinOrd (A ∩ natPosB) + halfFinOrd (Aᶜ ∩ natPosB) - 2

/-- Concrete `SubmodularUniverse` on `Set ℕ` with order function `natShiftOrd`
(`limitclosedprofiles.tex`, Section 5 counterexample). -/
@[instance_reducible]
noncomputable def natShiftSubmodularUniverse : SubmodularUniverse (Set ℕ) where
  __ := SeparationLattice.ofBooleanAlgebra (Set ℕ)
  ord := natShiftOrd
  ord_rev' A := by
    change natShiftOrd Aᶜ = natShiftOrd A
    simp only [natShiftOrd, compl_compl, add_comm]
  ord_submodular := (TauCeti.isSubmodular_def _).mpr fun X Y ↦ by
    have hge : ∀ Z : Set ℕ, 2 ≤ halfFinOrd (Z ∩ natPosB) + halfFinOrd (Zᶜ ∩ natPosB) := fun Z ↦
      (Classical.em (Z ∩ natPosB).Finite).elim
        (fun h ↦ by have := halfFinOrd_eq_two (natPosB_compl_inf h); omega)
        (fun h ↦ by have := halfFinOrd_eq_two h; omega)
    have h₁ : halfFinOrd ((X ∪ Y) ∩ natPosB) + halfFinOrd ((X ∩ Y) ∩ natPosB) ≤
        halfFinOrd (X ∩ natPosB) + halfFinOrd (Y ∩ natPosB) := by
      rw [Set.union_inter_distrib_right, Set.inter_inter_distrib_right]
      exact halfFinOrd_submod _ _
    have h₂ : halfFinOrd ((X ∪ Y)ᶜ ∩ natPosB) + halfFinOrd ((X ∩ Y)ᶜ ∩ natPosB) ≤
        halfFinOrd (Xᶜ ∩ natPosB) + halfFinOrd (Yᶜ ∩ natPosB) := by
      rw [Set.compl_union, Set.compl_inter, Set.inter_inter_distrib_right,
        Set.union_inter_distrib_right, add_comm (halfFinOrd ((Xᶜ ∩ natPosB) ∩ (Yᶜ ∩ natPosB)))]
      exact halfFinOrd_submod _ _
    have := hge (X ∪ Y)
    have := hge (X ∩ Y)
    have := hge X
    have := hge Y
    dsimp only [natShiftOrd] at *
    omega

/-- Scoped local `SubmodularUniverse (Set ℕ)` instance for the Section 5 counterexample. -/
noncomputable local instance instNatShiftSubmodularUniverse : SubmodularUniverse (Set ℕ) :=
  natShiftSubmodularUniverse

private lemma ordSubsys_three_shift : ordSubsys (Set ℕ) 3 = Set.univ :=
  Set.eq_univ_of_forall fun A ↦ mem_ordSubsys_iff.mpr <| by
    have hle2 : ∀ Z : Set ℕ, halfFinOrd Z ≤ 2 := fun Z ↦ by
      dsimp [halfFinOrd]
      split_ifs <;> omega
    have := hle2 (A ∩ natPosB)
    have := hle2 (Aᶜ ∩ natPosB)
    change natShiftOrd A < 3
    dsimp [natShiftOrd]
    omega

/-- Principal `3`-profile `{A : Set ℕ | m ∉ A}` of `natShiftSubmodularUniverse`. -/
noncomputable def natPointProfile (m : ℕ) : ProfileOf (Set ℕ) where
  order := 3
  seps := {A : Set ℕ | m ∉ A}
  isOrderProfile := isOrderProfile_iff.mpr (ordSubsys_three_shift ▸ (natPrincipal_props m).1)

/-- Counterexample family of closed, regular, robust `3`-profiles on `Set ℕ`. -/
noncomputable def natCounterPs : Set (ProfileOf (Set ℕ)) :=
  {natPointProfile 0, natPointProfile 1} ∪ Set.range fun n : ℕ ↦ natPointProfile (2 * (n + 1))

/-- **Counterexample to Induced Closedness in Section 5** (`limitclosedprofiles.tex`, L378--379
and L416): on `natShiftSubmodularUniverse`, `natCounterPs` consists of pairwise distinguishable
regular, robust, closed `3`-profiles, `T₁ = {{0}, {n | 1 ≤ n}}` is a regular tree set of `< 1`-
separations efficiently distinguishing `inducedProfiles natCounterPs 1`, and for
`P = (natPointProfile 1).induce 1 _` we have `N_P = {{0}}` and `U_P = Set.univ`, yet:
(1) `(natPointProfile 1).induce 2 _` lies in `fiberProfiles natCounterPs 1 P` and is **not**
closed; (2) `pointedSubuniverse N_P` is **not** order-bounded chain-closed; and
(3) the equivalence class `X` of `r = {1}ᶜ` distinguishes profiles in
`fiberProfiles natCounterPs 1 P` and has **no minimal element** (hence **no least element**). -/
theorem section5_induced_closed_counterexample :
    (∀ R ∈ natCounterPs, R.order = 3 ∧ R.IsRegular ∧ R.IsRobust ∧ R.IsClosed) ∧
    (∀ R₁ ∈ natCounterPs, ∀ R₂ ∈ natCounterPs, R₁ ≠ R₂ → Distinguishable R₁ R₂) ∧
    let P := (natPointProfile 1).induce 1 (by change 1 ≤ 3; omega)
    let T₁ : Set (Set ℕ) := {({0} : Set ℕ), {n : ℕ | 1 ≤ n}}
    P ∈ inducedProfiles natCounterPs 1 ∧ P.order = 1 ∧
    IsRegularTreeSet T₁ ∧ T₁ ⊆ ordSubsys (Set ℕ) 1 ∧
    EfficientlyDistinguishesSet T₁ (inducedProfiles natCounterPs 1) ∧
    maxProfileTree P T₁ = {({0} : Set ℕ)} ∧
    (pointedSubuniverse (maxProfileTree P T₁) : Set (Set ℕ)) = Set.univ ∧
    ((natPointProfile 1).induce 2 (by change 2 ≤ 3; omega) ∈ fiberProfiles natCounterPs 1 P ∧
      ¬ ((natPointProfile 1).induce 2 (by change 2 ≤ 3; omega)).IsClosed) ∧
    (let U_P := @pointedSubuniverse (Set ℕ)
        instNatShiftSubmodularUniverse.toSeparationLattice (maxProfileTree P T₁);
      ¬ @IsOrderBoundedChainClosed ↥U_P
        (@Subuniv.instSubmodularUniverse (Set ℕ) instNatShiftSubmodularUniverse U_P)) ∧
    let r : Set ℕ := ({1} : Set ℕ)ᶜ
    let X : Set (Set ℕ) :=
      {x : Set ℕ | ord x ≤ 1 ∧ ∀ Q ∈ fiberProfiles natCounterPs 1 P, x ∈ Q ↔ r ∈ Q}
    r ∈ X ∧ (∃ Q₁ ∈ fiberProfiles natCounterPs 1 P, ∃ Q₂ ∈ fiberProfiles natCounterPs 1 P,
      ProfileOf.Distinguishes r Q₁ Q₂) ∧ (¬ ∃ s, Minimal (· ∈ X) s) ∧ (¬ ∃ s, IsLeast X s) := by
  have hmem_Ps : ∀ {R : ProfileOf (Set ℕ)}, R ∈ natCounterPs ↔
      ∃ m : ℕ, (m = 0 ∨ m = 1 ∨ ∃ n : ℕ, m = 2 * (n + 1)) ∧ R = natPointProfile m := fun {R} ↦ by
    simp only [natCounterPs, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_range]
    exact ⟨fun h ↦ h.elim (·.elim (⟨0, .inl rfl, ·⟩) (⟨1, .inr (.inl rfl), ·⟩))
        fun ⟨n, hn⟩ ↦ ⟨2 * (n + 1), .inr (.inr ⟨n, rfl⟩), hn.symm⟩,
      fun ⟨_, hm, hr⟩ ↦ hm.elim (· ▸ .inl (.inl hr))
        (·.elim (· ▸ .inl (.inr hr)) fun ⟨n, hn⟩ ↦ .inr ⟨n, hn ▸ hr.symm⟩)⟩
  have hnatB : natPosB = ({0} : Set ℕ)ᶜ := Set.ext fun n ↦ by
    simp only [natPosB, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  have hord1 : ∀ {X : Set ℕ}, (X ∩ natPosB).Nonempty → (X ∩ natPosB).Finite → ord X = 1 :=
    fun hne hfin ↦ by
      change halfFinOrd (_ ∩ natPosB) + halfFinOrd (_ᶜ ∩ natPosB) - 2 = 1
      rw [halfFinOrd_eq_two (natPosB_compl_inf hfin)]
      simp [halfFinOrd, hne.ne_empty, hfin]
  let P := (natPointProfile 1).induce 1 (by change 1 ≤ 3; omega)
  let P₀ := (natPointProfile 0).induce 1 (by change 1 ≤ 3; omega)
  let T₁ : Set (Set ℕ) := {({0} : Set ℕ), natPosB}
  have hind1_eq : ∀ {m : ℕ}, 1 ≤ m →
      (natPointProfile m).induce 1 (by change 1 ≤ 3; omega) = P := fun {m} hm ↦
    ProfileOf.ext rfl fun A ↦ by
      have hdisj : ∀ {a b : ℕ} {S : Set ℕ}, 1 ≤ a → 1 ≤ b → ord S < 1 → a ∉ S → b ∉ S :=
        fun {a b S} ha hb hlt haS hbS ↦ by
          have : halfFinOrd (S ∩ natPosB) + halfFinOrd (Sᶜ ∩ natPosB) ≤ 2 := by
            change natShiftOrd S < 1 at hlt
            dsimp [natShiftOrd] at hlt
            omega
          by_cases h₁ : (S ∩ natPosB).Finite
          · have := halfFinOrd_eq_two (natPosB_compl_inf h₁)
            exact Set.eq_empty_iff_forall_notMem.mp
              (halfFinOrd_eq_zero_iff.mp (by omega) : S ∩ natPosB = ∅) b ⟨hbS, hb⟩
          · have := halfFinOrd_eq_two h₁
            exact Set.eq_empty_iff_forall_notMem.mp
              (halfFinOrd_eq_zero_iff.mp (by omega) : Sᶜ ∩ natPosB = ∅) a ⟨haS, ha⟩
      simp only [P, mem_induce_iff]
      exact ⟨fun ⟨hmA, hlt⟩ ↦ ⟨hdisj hm (by omega) hlt hmA, hlt⟩,
        fun ⟨h1A, hlt⟩ ↦ ⟨hdisj (by omega) hm hlt h1A, hlt⟩⟩
  have hind1_set : ∀ {R : ProfileOf (Set ℕ)},
      R ∈ inducedProfiles natCounterPs 1 → R = P₀ ∨ R = P := fun hR ↦ by
    obtain ⟨M, hM, hRM⟩ := mem_inducedProfiles_iff.mp hR
    obtain ⟨m, hm, rfl⟩ := hmem_Ps.mp hM
    rcases hm with rfl | rfl | ⟨_, rfl⟩
    exacts [.inl hRM, .inr hRM, .inr (hRM.trans (hind1_eq (by omega)))]
  have h0_ord : ord ({0} : Set ℕ) = 0 := by
    have : halfFinOrd (({0} : Set ℕ)ᶜ ∩ natPosB) ≤ 2 := by dsimp [halfFinOrd]; split_ifs <;> omega
    have he : ({0} : Set ℕ) ∩ natPosB = ∅ := by rw [hnatB, Set.inter_compl_self]
    change halfFinOrd (({0} : Set ℕ) ∩ natPosB) + halfFinOrd (({0} : Set ℕ)ᶜ ∩ natPosB) - 2 = 0
    rw [he, halfFinOrd_eq_zero_iff.mpr rfl]
    omega
  have h0P : ({0} : Set ℕ) ∈ P :=
    mem_induce_iff.mpr ⟨show (1 : ℕ) ∉ ({0} : Set ℕ) from by simp, by omega⟩
  have hT₁_reg : IsRegularTreeSet T₁ := by
    rw [show T₁ = {({0} : Set ℕ), rev ({0} : Set ℕ)} from by simp [T₁, hnatB]]
    refine isRegularTreeSet_iff.mpr ⟨?_, isNested_iff.mpr ?_, ?_⟩
    · rintro x (rfl | rfl)
      exacts [.inr rfl, by rw [rev_rev]; exact .inl rfl]
    · rintro x y (rfl | rfl) (rfl | rfl) <;> exact isNestedPair_iff.mpr (by first
        | exact .inl le_rfl | exact .inr (.inl le_rfl) | exact .inr (.inr (.inl le_rfl)))
    · rintro x (rfl | rfl) <;> refine ⟨fun hs ↦ ?_, fun hcs ↦ ?_⟩
      · exact ((isSmall_iff.mp hs : ({0} : Set ℕ) ⊆ _) (Set.mem_singleton 0)) rfl
      · exact (by simp : (1 : ℕ) ∉ ({0} : Set ℕ))
          ((isCoSmall_iff.mp hcs : ({0} : Set ℕ)ᶜ ⊆ _) (by simp))
      · exact (by simp : (1 : ℕ) ∉ ({0} : Set ℕ)ᶜᶜ)
          ((isSmall_iff.mp hs : ({0} : Set ℕ)ᶜ ⊆ _) (by simp))
      · exact ((isCoSmall_iff.mp hcs : ({0} : Set ℕ)ᶜᶜ ⊆ _) (by simp)) (Set.mem_singleton 0)
  have hNP : maxProfileTree P T₁ = {({0} : Set ℕ)} := by
    have hinter : (P : Set (Set ℕ)) ∩ T₁ = {({0} : Set ℕ)} := Set.ext fun x ↦ by
      simp only [T₁, hnatB, Set.mem_inter_iff, mem_toSet_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨hxP, hxT⟩ ↦ hxT.elim id fun hxc ↦
        False.elim (P.rev_notMem h0P (by change ({0} : Set ℕ)ᶜ ∈ P; rw [← hxc]; exact hxP)),
        fun h ↦ ⟨h ▸ h0P, .inl h⟩⟩
    ext x
    simp only [mem_maxProfileTree_iff, hinter, Maximal, Set.mem_singleton_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun y hy _ ↦ by rw [h, hy]⟩⟩
  have hUP : (pointedSubuniverse (maxProfileTree P T₁) : Set (Set ℕ)) = Set.univ := by
    rw [hNP]
    exact Set.eq_univ_of_forall fun u ↦ SetLike.mem_coe.mpr
      (mem_pointedSubuniverse_iff.mpr fun n hn ↦ Set.mem_singleton_iff.mp hn ▸
        (Classical.em ((0 : ℕ) ∈ u)).imp Set.singleton_subset_iff.mpr Set.singleton_subset_iff.mpr)
  let Q₁ := (natPointProfile 1).induce 2 (by change 2 ≤ 3; omega)
  have hQ₁_fib : Q₁ ∈ fiberProfiles natCounterPs 1 P := mem_fiberProfiles_iff.mpr
    ⟨induce_mem_inducedProfiles_of_le (Or.inl (Or.inr rfl)) (by change 2 ≤ 3; omega),
      order_induce _ _ _, ⟨by change 1 ≤ 2; omega, induce_induce _ _ _⟩⟩
  let E : ℕ → Set ℕ := fun N ↦ {k : ℕ | ∃ i ≤ N, k = 2 * (i + 1)}
  have hE_ord : ∀ N : ℕ, ord (E N) = 1 := fun N ↦ hord1
    ⟨2, ⟨0, Nat.zero_le N, rfl⟩, show 2 ∈ natPosB by dsimp [natPosB]; omega⟩
    ((Set.finite_le_nat (2 * (N + 1))).subset fun _ ⟨⟨_, _, hk⟩, _⟩ ↦ by dsimp; omega)
  have hE_chain : IsChain (· ≤ ·) (Set.range E) := fun _ ⟨i, e₁⟩ _ ⟨j, e₂⟩ _ ↦ by
    subst e₁ e₂
    exact (Nat.le_total i j).imp
      (fun h _ ⟨m, hm, e⟩ ↦ ⟨m, hm.trans h, e⟩) (fun h _ ⟨m, hm, e⟩ ↦ ⟨m, hm.trans h, e⟩)
  have hE_union_ord : ord (⋃₀ Set.range E) = 2 := by
    let U_E := ⋃₀ Set.range E
    have h₁ : ¬ (U_E ∩ natPosB).Finite := not_finite_of_inj_into (fun i ↦ 2 * (i + 1))
      (fun _ _ e ↦ by dsimp only at e; omega)
      fun i ↦ ⟨⟨E i, ⟨i, rfl⟩, ⟨i, le_rfl, rfl⟩⟩, by dsimp [natPosB]; omega⟩
    have h₂ : ¬ (U_Eᶜ ∩ natPosB).Finite := not_finite_of_inj_into (fun i ↦ 2 * i + 3)
      (fun _ _ e ↦ by dsimp only at e; omega)
      fun i ↦ ⟨by rintro ⟨_, ⟨N, rfl⟩, ⟨j, _, hj⟩⟩; omega, by dsimp [natPosB]; omega⟩
    change halfFinOrd (U_E ∩ natPosB) + halfFinOrd (U_Eᶜ ∩ natPosB) - 2 = 2
    rw [halfFinOrd_eq_two h₁, halfFinOrd_eq_two h₂]
  let r : Set ℕ := ({1} : Set ℕ)ᶜ
  have hr_ord : ord r = 1 := by
    rw [show r = rev ({1} : Set ℕ) from rfl, ord_rev]
    exact hord1 ⟨1, rfl, by change 1 ≤ 1; omega⟩ ((Set.finite_singleton 1).subset fun _ h ↦ h.1)
  let Qev : ℕ → ProfileOf (Set ℕ) :=
    fun n ↦ (natPointProfile (2 * (n + 1))).induce 2 (by change 2 ≤ 3; omega)
  have hQev_fib : ∀ n : ℕ, Qev n ∈ fiberProfiles natCounterPs 1 P := fun n ↦
    mem_fiberProfiles_iff.mpr
      ⟨induce_mem_inducedProfiles_of_le (Or.inr ⟨n, rfl⟩) (by change 2 ≤ 3; omega),
        order_induce _ _ _,
        ⟨by change 1 ≤ 2; omega, (induce_induce _ _ _).trans (hind1_eq (by omega))⟩⟩
  have hfib_cases : ∀ {Q : ProfileOf (Set ℕ)}, Q ∈ fiberProfiles natCounterPs 1 P →
      Q = Q₁ ∨ ∃ n : ℕ, Q = Qev n := by
    intro Q hQ
    obtain ⟨hQind, _, hle, hQP⟩ := mem_fiberProfiles_iff.mp hQ
    obtain ⟨M, hM, hQM⟩ := mem_inducedProfiles_iff.mp hQind
    obtain ⟨m, hm, rfl⟩ := hmem_Ps.mp hM
    rcases hm with rfl | rfl | ⟨n, rfl⟩
    · have h0Q := (mem_induce_iff.mp (hQP.symm ▸ h0P : ({0} : Set ℕ) ∈ Q.induce 1 hle)).1
      rw [hQM] at h0Q
      exact False.elim ((mem_induce_iff.mp h0Q).1 (Set.mem_singleton 0))
    exacts [.inl hQM, .inr ⟨n, hQM⟩]
  have hrQ₁ : r ∈ Q₁ :=
    mem_induce_iff.mpr ⟨fun h ↦ h (Set.mem_singleton 1), by rw [hr_ord]; omega⟩
  have hirQev : ∀ n : ℕ, rev r ∈ Qev n := fun n ↦ mem_induce_iff.mpr
    ⟨by change 2 * (n + 1) ∉ (({1} : Set ℕ)ᶜ)ᶜ; simp, by rw [ord_rev, hr_ord]; omega⟩
  let X : Set (Set ℕ) :=
    {x : Set ℕ | ord x ≤ 1 ∧ ∀ Q ∈ fiberProfiles natCounterPs 1 P, x ∈ Q ↔ r ∈ Q}
  have hno_min : ¬ ∃ s, Minimal (· ∈ X) s := by
    rintro ⟨x, hxX, hxmin⟩
    have hx1 : (1 : ℕ) ∉ x := (mem_induce_iff.mp ((hxX.2 Q₁ hQ₁_fib).mpr hrQ₁)).1
    have hx_ev : ∀ n : ℕ, 2 * (n + 1) ∈ x := fun n ↦ by_contra fun hnot ↦ (Qev n).rev_notMem
      ((hxX.2 (Qev n) (hQev_fib n)).mp (mem_induce_iff.mpr ⟨hnot, Nat.lt_succ_of_le hxX.1⟩))
      (hirQev n)
    have hinf : ¬ (x ∩ natPosB).Finite := not_finite_of_inj_into (fun n ↦ 2 * (n + 1))
      (fun _ _ e ↦ by dsimp only at e; omega) fun n ↦ ⟨hx_ev n, by dsimp [natPosB]; omega⟩
    have hxcB_fin : (xᶜ ∩ natPosB).Finite := halfFinOrd_le_one_iff.mp (by
      have hox := hxX.1
      change halfFinOrd (x ∩ natPosB) + halfFinOrd (xᶜ ∩ natPosB) - 2 ≤ 1 at hox
      rw [halfFinOrd_eq_two hinf] at hox
      omega)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, 2 * k + 3 ∈ x := by
      by_contra! hall
      exact not_finite_of_inj_into (fun k ↦ 2 * k + 3) (fun _ _ e ↦ by dsimp only at e; omega)
        (fun k ↦ Set.mem_inter (hall k) (by dsimp [natPosB]; omega)) hxcB_fin
    let p := 2 * k + 3
    let x' : Set ℕ := x \ {p}
    have hx'_ord : ord x' ≤ 1 := by
      have : halfFinOrd (x' ∩ natPosB) ≤ 2 := by dsimp [halfFinOrd]; split_ifs <;> omega
      have : halfFinOrd (x'ᶜ ∩ natPosB) ≤ 1 := halfFinOrd_le_one_iff.mpr
        ((hxcB_fin.union (Set.finite_singleton p)).subset fun z ⟨hz, hzB⟩ ↦
          if hzp : z = p then .inr hzp else .inl ⟨fun hzx ↦ hz ⟨hzx, hzp⟩, hzB⟩)
      change halfFinOrd (x' ∩ natPosB) + halfFinOrd (x'ᶜ ∩ natPosB) - 2 ≤ 1
      omega
    have hx'X : x' ∈ X := ⟨hx'_ord, fun Q hQ ↦ by
      rcases hfib_cases hQ with rfl | ⟨n, rfl⟩
      exacts [⟨fun _ ↦ hrQ₁, fun _ ↦ mem_induce_iff.mpr ⟨fun h ↦ hx1 h.1, by omega⟩⟩,
        ⟨fun hx'Q ↦ False.elim ((mem_induce_iff.mp hx'Q).1 ⟨hx_ev n, by simp [p]; omega⟩),
          fun hrQn ↦ False.elim ((Qev n).rev_notMem hrQn (hirQev n))⟩]⟩
    exact (hxmin hx'X Set.sdiff_subset hk).2 (Set.mem_singleton p)
  have h0_dist : EfficientlyDistinguishes ({0} : Set ℕ) P P₀ :=
    efficientlyDistinguishes_iff.mpr ⟨ProfileOf.distinguishes_iff.mpr
      (SeparationLattice.distinguishes_iff.mpr ⟨P.not_isDegenerate_of_mem h0P,
        .inl ⟨h0P, mem_induce_iff.mpr ⟨show (0 : ℕ) ∉ ({0} : Set ℕ)ᶜ from by simp,
          by rw [ord_rev]; omega⟩⟩⟩), fun _ _ ↦ by omega⟩
  refine ⟨fun R hR ↦ by
      obtain ⟨m, _, rfl⟩ := hmem_Ps.mp hR
      exact ⟨rfl,
        ProfileOf.isRegular_iff.mpr (ordSubsys_three_shift ▸ (natPrincipal_props m).2.1),
        isRobust_iff.mpr fun _ hmr s _ _ ⟨hc₁, hc₂⟩ ↦
          (Classical.em (m ∈ s)).elim (fun hms ↦ hc₁ ⟨hmr, hms⟩) fun hms ↦ hc₂ ⟨hmr, hms⟩,
        ProfileOf.isClosed_iff.mpr (ordSubsys_three_shift ▸ (natPrincipal_props m).2.2)⟩,
    fun R₁ hR₁ R₂ hR₂ hne ↦ by
      obtain ⟨m₁, _, rfl⟩ := hmem_Ps.mp hR₁
      obtain ⟨m₂, _, rfl⟩ := hmem_Ps.mp hR₂
      exact distinguishable_iff.mpr ⟨{m₁}, ProfileOf.distinguishes_iff.mpr
        (natPrincipal_distinguishes fun e ↦ hne (e ▸ rfl))⟩,
    induce_mem_inducedProfiles_of_le (Or.inl (Or.inr rfl)) (by change 1 ≤ 3; omega),
    order_induce _ _ _, hT₁_reg, fun x hx ↦ hx.elim (fun e ↦ e ▸ mem_ordSubsys_iff.mpr
      (by rw [h0_ord]; omega)) fun h ↦ by
        rw [show x = rev ({0} : Set ℕ) from (Set.mem_singleton_iff.mp h).trans hnatB]
        exact mem_ordSubsys_iff.mpr (by rw [ord_rev, h0_ord]; omega),
    efficientlyDistinguishesSet_iff.mpr fun A₁ A₂ hA₁ hA₂ hdist ↦ by
      rcases hind1_set hA₁ with rfl | rfl <;> rcases hind1_set hA₂ with rfl | rfl
      exacts [False.elim (hdist.ne rfl), ⟨{0}, .inl rfl, h0_dist.symm⟩,
        ⟨{0}, .inl rfl, h0_dist⟩, False.elim (hdist.ne rfl)],
    hNP, hUP, ⟨hQ₁_fib, fun hcl ↦ by
      obtain ⟨s, hsQ₁, hsLUB⟩ := hcl.exists_isLUB (C := Set.range E) (by
        rintro _ ⟨N, rfl⟩
        exact mem_induce_iff.mpr ⟨fun ⟨i, _, hi⟩ ↦ by omega, by rw [hE_ord N]; omega⟩)
        ⟨E 0, ⟨0, rfl⟩⟩ hE_chain
      have hlt := Q₁.ord_lt hsQ₁
      rw [hsLUB.unique (isLUB_sUnion_nat _), hE_union_ord, order_induce] at hlt
      omega⟩,
    fun hcl_sub ↦ by
      let U_P := @pointedSubuniverse (Set ℕ)
        instNatShiftSubmodularUniverse.toSeparationLattice (maxProfileTree P T₁)
      have hmemA : ∀ x : Set ℕ, x ∈ U_P := fun x ↦ by
        rw [← SetLike.mem_coe, hUP]
        trivial
      let C_A : Set U_P := {x : U_P | (x : Set ℕ) ∈ Set.range E}
      have hmem := (@isOrderBoundedChainClosed_iff U_P
          (@Subuniv.instSubmodularUniverse (Set ℕ) instNatShiftSubmodularUniverse U_P)).mp hcl_sub
        2 (C := C_A) (fun x ⟨N, hxN⟩ ↦
          mem_ordSubsys_iff.mpr (by rw [Subuniv.coe_ord, ← hxN, hE_ord N]; omega))
        ⟨⟨E 0, hmemA _⟩, ⟨0, rfl⟩⟩ (fun x hx y hy hne ↦
          (hE_chain hx hy fun h ↦ hne (Subtype.ext h)).imp U_P.coe_le_coe.mp U_P.coe_le_coe.mp)
        (s := ⟨⋃₀ Set.range E, hmemA _⟩)
        ⟨fun x hx ↦ U_P.coe_le_coe.mp (Set.subset_sUnion_of_mem hx), fun b hb ↦ U_P.coe_le_coe.mp
          (Set.sUnion_subset fun z hz ↦ U_P.coe_le_coe.mpr (hb (show (⟨z, hmemA z⟩ : U_P) ∈ C_A
            from hz)))⟩
      rw [mem_ordSubsys_iff, Subuniv.coe_ord] at hmem
      change ord (⋃₀ Set.range E) < 2 at hmem
      rw [hE_union_ord] at hmem
      omega,
    ⟨by rw [hr_ord], fun _ _ ↦ Iff.rfl⟩,
    ⟨Q₁, hQ₁_fib, Qev 0, hQev_fib 0, ProfileOf.distinguishes_iff.mpr
      (SeparationLattice.distinguishes_iff.mpr ⟨Q₁.not_isDegenerate_of_mem hrQ₁,
        .inl ⟨hrQ₁, hirQev 0⟩⟩)⟩,
    hno_min, fun ⟨s, hs⟩ ↦ hno_min ⟨s, hs.1, fun y hy _ ↦ hs.2 hy⟩⟩

end Section5Counterexample

section InfiniteMainBenchmark

/-- Two-valued submodular order function on `Set ℕ` (`0` on `∅` and `Set.univ`, `1` otherwise). -/
noncomputable def natTrivOrd (A : Set ℕ) : ℕ :=
  @ite ℕ (A = ∅ ∨ A = Set.univ) (Classical.propDecidable _) 0 1

private lemma natTrivOrd_eq_zero {A : Set ℕ} : natTrivOrd A = 0 ↔ A = ∅ ∨ A = Set.univ := by
  simp only [natTrivOrd]
  split_ifs with h <;> simp [h]

/-- Order-bounded chain-closed `SubmodularUniverse` on `Set ℕ` with order function
`natTrivOrd`. -/
@[instance_reducible]
noncomputable def natTrivSubmodularUniverse : SubmodularUniverse (Set ℕ) where
  __ := SeparationLattice.ofBooleanAlgebra (Set ℕ)
  ord := natTrivOrd
  ord_rev' A := by
    change natTrivOrd Aᶜ = natTrivOrd A
    have hiff : Aᶜ = ∅ ∨ Aᶜ = Set.univ ↔ A = ∅ ∨ A = Set.univ := by
      simp [Set.compl_empty_iff, Set.compl_univ_iff, or_comm]
    dsimp only [natTrivOrd]
    split_ifs with h₁ h₂ h₃ <;> simp_all
  ord_submodular := (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
    change natTrivOrd (A ∪ B) + natTrivOrd (A ∩ B) ≤ natTrivOrd A + natTrivOrd B
    have h0 : natTrivOrd (∅ : Set ℕ) = 0 := natTrivOrd_eq_zero.mpr (.inl rfl)
    have hU : natTrivOrd (Set.univ : Set ℕ) = 0 := natTrivOrd_eq_zero.mpr (.inr rfl)
    have hle : ∀ X : Set ℕ, natTrivOrd X ≤ 1 := fun X ↦ by dsimp [natTrivOrd]; split_ifs <;> omega
    by_cases hA : A = ∅ ∨ A = Set.univ; · rcases hA with rfl | rfl <;> simp [h0, hU]
    · by_cases hB : B = ∅ ∨ B = Set.univ; · rcases hB with rfl | rfl <;> simp [h0, hU]
      · have := hle (A ∪ B)
        have := hle (A ∩ B)
        have : natTrivOrd A = 1 := by simp [natTrivOrd, hA]
        have : natTrivOrd B = 1 := by simp [natTrivOrd, hB]
        omega

/-- Scoped local `SubmodularUniverse (Set ℕ)` instance for the infinite main-theorem benchmark. -/
noncomputable local instance instNatTrivSubmodularUniverse : SubmodularUniverse (Set ℕ) :=
  natTrivSubmodularUniverse

private lemma ordSubsys_two_triv : ordSubsys (Set ℕ) 2 = Set.univ :=
  Set.eq_univ_of_forall fun A ↦ mem_ordSubsys_iff.mpr <| by
    change natTrivOrd A < 2
    dsimp [natTrivOrd]
    split_ifs <;> omega

/-- Principal `2`-profile `{A : Set ℕ | m ∉ A}` of `natTrivSubmodularUniverse`. -/
noncomputable def natTrivPointProfile (m : ℕ) : ProfileOf (Set ℕ) where
  order := 2
  seps := {A : Set ℕ | m ∉ A}
  isOrderProfile := isOrderProfile_iff.mpr (ordSubsys_two_triv ▸ (natPrincipal_props m).1)

/-- Countably infinite family `{natTrivPointProfile m | m : ℕ}` on `natTrivSubmodularUniverse`. -/
noncomputable def natTrivPs : Set (ProfileOf (Set ℕ)) := Set.range natTrivPointProfile

/-- **Infinite Non-Vacuity Witness for the Main Theorem**: `natTrivSubmodularUniverse` satisfies
`IsOrderBoundedChainClosed`, and `natTrivPs` is an infinite family of pairwise distinguishable,
regular, robust, closed, and hereditarily closed `2`-profiles on `Set ℕ`, yielding a tree set `T`
witnessing every conclusion of `thm_main_with_rem_hereditary` and
`thm_main_of_isOrderBoundedChainClosed`. -/
theorem thm_main_infinite_nonvacuous : natTrivPs.Infinite ∧ IsOrderBoundedChainClosed (Set ℕ) ∧
    (∀ P ∈ natTrivPs, P.IsRegular ∧ P.IsRobust ∧ P.IsClosed ∧ P.IsHereditarilyClosed) ∧
    (∀ P ∈ natTrivPs, ∀ Q ∈ natTrivPs, P ≠ Q → Distinguishable P Q) ∧
    ∃ T : Set (Set ℕ), IsRegularTreeSet T ∧ IsTreeSet T ∧
      EfficientlyDistinguishesSet T natTrivPs ∧
      (∀ t ∈ T, ∃ P ∈ natTrivPs, ∃ Q ∈ natTrivPs, EfficientlyDistinguishes t P Q) ∧
      (∀ P ∈ natTrivPs, ∀ s ∈ (P : Set (Set ℕ)) ∩ T,
        ∃ m, Maximal (· ∈ (P : Set (Set ℕ)) ∩ T) m ∧ s ≤ m) := by
  have hU : IsOrderBoundedChainClosed (Set ℕ) := isOrderBoundedChainClosed_iff.mpr
    fun k C hC hCne _ s hsLUB ↦ by
      rw [mem_ordSubsys_iff]
      change natTrivOrd s < k
      match k with
      | 0 => exact False.elim (Nat.not_lt_zero _ (mem_ordSubsys_iff.mp (hC hCne.some_mem)))
      | 1 =>
        rw [hsLUB.unique (isLUB_sUnion_nat C)]
        suffices natTrivOrd (⋃₀ C) = 0 by omega
        rw [natTrivOrd_eq_zero]
        by_cases hu : (Set.univ : Set ℕ) ∈ C
        · exact .inr (Set.eq_univ_of_forall fun _ ↦ ⟨Set.univ, hu, trivial⟩)
        · refine .inl (Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨A, hAC, hxA⟩ ↦ ?_)
          rcases natTrivOrd_eq_zero.mp (Nat.lt_one_iff.mp (mem_ordSubsys_iff.mp (hC hAC))) with
            rfl | rfl
          exacts [hxA, hu hAC]
      | _ + 2 => dsimp [natTrivOrd]; split_ifs <;> omega
  have hprops :
      ∀ P ∈ natTrivPs, P.IsRegular ∧ P.IsRobust ∧ P.IsClosed ∧ P.IsHereditarilyClosed := by
    rintro _ ⟨m, rfl⟩
    have hcl : (natTrivPointProfile m).IsClosed :=
      ProfileOf.isClosed_iff.mpr (ordSubsys_two_triv ▸ (natPrincipal_props m).2.2)
    exact ⟨ProfileOf.isRegular_iff.mpr (ordSubsys_two_triv ▸ (natPrincipal_props m).2.1),
      isRobust_iff.mpr fun _ hmr s _ _ ⟨hc₁, hc₂⟩ ↦
        (Classical.em (m ∈ s)).elim (fun hms ↦ hc₁ ⟨hmr, hms⟩) fun hms ↦ hc₂ ⟨hmr, hms⟩,
      hcl, hcl.isHereditarilyClosed_of_isOrderBoundedChainClosed hU⟩
  refine ⟨Set.infinite_range_of_injective fun m n hmn_eq ↦ by_contra fun hne ↦
      (ProfileOf.distinguishes_iff.mpr (natPrincipal_distinguishes hne)).ne hmn_eq,
    hU, hprops, fun _ ⟨m, hm⟩ _ ⟨n, hn⟩ hne ↦ hm ▸ hn ▸ distinguishable_iff.mpr ⟨{m},
      ProfileOf.distinguishes_iff.mpr
        (natPrincipal_distinguishes fun e ↦ hne (hm ▸ hn ▸ e ▸ rfl))⟩,
    thm_main_of_isOrderBoundedChainClosed hU (fun P hP ↦ (hprops P hP).1)
      (fun P hP ↦ (hprops P hP).2.1) (fun P hP ↦ (hprops P hP).2.2.1)⟩

end InfiniteMainBenchmark

end Papers.arxiv_2309_06954
