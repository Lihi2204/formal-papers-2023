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
public import Papers.arxiv_2309_06954.AbstractTangleTree
import Mathlib.Order.Zorn

/-!
# Orderliness of Exact-Order Subsystems and Restriction to the Pointed Subuniverse `U_P`

Under standard Lean axioms, this module formalizes the subsystem and restriction lemmas of
Section 5 of Ann-Kathrin Elm and Hendrik Heine, *Limit-closed Profiles*,
`arXiv:2309.06954` (`v1`).

## Main declarations

* `Papers.arxiv_2309_06954.exactOrderSeps`, `isRevClosed_exactOrderSeps`,
  `lem_orderly_ord_eq`, `lem_orderly`, `lem_orderly_ordSubsys`: orderliness of `k`-separations
  and `ordSubsys U (k + 1)` with respect to `(k + 1)`-profiles inducing a common `k`-profile.
* `Papers.arxiv_2309_06954.inducedProfiles`, `maxProfileTree`, `fiberProfiles`,
  `not_distinguishes_of_mem_fiberProfiles`, `isUniverseOrderly_fiberProfiles`: induced profile
  families `\mathcal{P}_k`, maximal-element sets `N_P`, and fibers `\mathcal{Q}_P`.
* `Papers.arxiv_2309_06954.pointedSubuniverse`, `restrictSubuniv`,
  `isRegular_restrictSubuniv`, `isClosed_restrictPointed`,
  `lem_may_restrict_to_pointedSubuniverse_equiv`, `lem_may_restrict_to_pointedSubuniverse`:
  pointed subuniverse `U_P`, profile restriction, and restriction of fiber distinguishing to
  `k`-separations of `U_P`.

## Source correspondence

Corresponds to the first half of Section 5 of `limitclosedprofiles.tex`
(`arXiv:2309.06954v1`):
* `\mathcal{P}_k`, `N_P`, `\mathcal{Q}_P`, `U_P` (`limitclosedprofiles.tex`, L362, L377--379):
  `Papers.arxiv_2309_06954.inducedProfiles`, `Papers.arxiv_2309_06954.maxProfileTree`,
  `Papers.arxiv_2309_06954.fiberProfiles`, `Papers.arxiv_2309_06954.pointedSubuniverse`,
  `Papers.arxiv_2309_06954.pointedSubuniverse_isLUB_mem`,
  `Papers.arxiv_2309_06954.pointedSubuniverse_isGLB_mem`,
  `Papers.arxiv_2309_06954.isClosed_restrictPointed`.
* `\label{orderly}` (`limitclosedprofiles.tex`, L382--402):
  `Papers.arxiv_2309_06954.exactOrderSeps`,
  `Papers.arxiv_2309_06954.lem_orderly_ord_eq`,
  `Papers.arxiv_2309_06954.lem_orderly`,
  `Papers.arxiv_2309_06954.lem_orderly_ordSubsys`.
* `\label{mayrestricttoU_P}` (`limitclosedprofiles.tex`, L406--445):
  `Papers.arxiv_2309_06954.lem_may_restrict_to_pointedSubuniverse_equiv`,
  `Papers.arxiv_2309_06954.lem_may_restrict_to_pointedSubuniverse`.

## Formalization Notes

* Section 5 (`limitclosedprofiles.tex`, L382) refers to the subsystem of `≤ k`-separations of
  `U_P` as `S_k`, whereas Section 2 (L131) defines `S_k` as `< k`-separations; both
  `exactOrderSeps U k` (`ord s = k`) and `ordSubsys U (k + 1)` (`ord s ≤ k`) are proved orderly in
  `lem_orderly` and `lem_orderly_ordSubsys`.
* Section 5 (`limitclosedprofiles.tex`, L378--379, L416) claims that `U_P` is closed under
  bounded-order chain suprema, every profile in `\mathcal{Q}_P` is closed, and `X` has a least
  element; `Counterexamples.lean` refutes all three claims at `k = 1`, while
  `lem_may_restrict_to_pointedSubuniverse` states the repaired lemma assuming `Q.IsClosed` for
  `Q ∈ \mathcal{Q}_P` (supplied via `ProfileOf.IsHereditarilyClosed` or
  `IsOrderBoundedChainClosed U`).
-/

public section

namespace Papers.arxiv_2309_06954

open Combinatorics Combinatorics.SeparationOrder
open Combinatorics.SeparationLattice (Subuniv)
open Combinatorics.SubmodularUniverse
open Combinatorics.ProfileOf hiding Distinguishes distinguishes_def distinguishes_iff
  distinguishes_comm distinguishes_rev_iff
open scoped Combinatorics.SeparationOrder

/-! ### Part 1: Orderliness of `k`-Separations -/
section OrderlySubsystems

/-- Set of separations of `U` of order exactly `k` (`limitclosedprofiles.tex`, L121, L386). -/
def exactOrderSeps (U : Type*) [SubmodularUniverse U] (k : ℕ) : Set U := {s : U | ord s = k}

lemma exactOrderSeps_def (U : Type*) [SubmodularUniverse U] (k : ℕ) :
    exactOrderSeps U k = {s : U | ord s = k} := by rfl

@[simp, grind =]
lemma mem_exactOrderSeps_iff {U : Type*} [SubmodularUniverse U] {k : ℕ} {s : U} :
    s ∈ exactOrderSeps U k ↔ ord s = k := by rfl

/-- The set `exactOrderSeps U k` is closed under orientation reversal. -/
theorem isRevClosed_exactOrderSeps (U : Type*) [SubmodularUniverse U] (k : ℕ) :
    IsRevClosed (exactOrderSeps U k) :=
  fun _ hs ↦ by simpa only [mem_exactOrderSeps_iff, ord_rev] using hs

variable {U : Type*} [SubmodularUniverse U]

private lemma sup_ord_eq_of_agree {k : ℕ} {P Q : ProfileOf U} (hP : P.order = k + 1)
    (hQ : Q.order = k + 1) (hagree : ∀ ⦃x : U⦄, ord x < k → (x ∈ P ↔ x ∈ Q)) {s t : U}
    (hs : ord s = k) (ht : ord t = k) (hsP : s ∈ P) (htP : t ∈ P) (hisQ : rev s ∈ Q)
    (hitQ : rev t ∈ Q) (hsup : ord (s ⊔ t) ≤ k) : ord (s ⊔ t) = k := by
  by_contra hne
  have hsupQ : s ⊔ t ∈ Q :=
    (hagree (Nat.lt_of_le_of_ne hsup hne)).mp (P.sup_mem hsP htP (by omega))
  have heq : ∀ {u : U}, ord u = k → u ≤ s ⊔ t → rev u ∈ Q → u = rev (s ⊔ t) :=
    fun hu hle hiu ↦ by_contra fun hu_ne ↦
      Q.rev_notMem (Q.mem_of_le_of_ne_rev (by omega) hsupQ hle hu_ne) hiu
  have hst : s = t := (heq hs le_sup_left hisQ).trans (heq ht le_sup_right hitQ).symm
  subst hst
  exact hne (by simpa only [sup_idem] using hs)

private lemma agree_of_same_induce {Ps : Set (ProfileOf U)} {k : ℕ}
    (hord : ∀ P ∈ Ps, P.order = k + 1) (hsame : ∃ P₀ : ProfileOf U, ∀ (P : ProfileOf U)
      (hP : P ∈ Ps), P.induce k (by rw [hord P hP]; omega) = P₀)
    {P Q : ProfileOf U} (hP : P ∈ Ps) (hQ : Q ∈ Ps) {x : U} (hx : ord x < k) : x ∈ P ↔ x ∈ Q := by
  obtain ⟨P₀, hP₀⟩ := hsame
  have hmem : x ∈ P.induce k (by rw [hord P hP]; omega) ↔
      x ∈ Q.induce k (by rw [hord Q hQ]; omega) := by rw [(hP₀ P hP).trans (hP₀ Q hQ).symm]
  simpa only [mem_induce_iff, hx, and_true] using hmem

/-- Exact-order form of Lemma `\label{orderly}` (`limitclosedprofiles.tex`, L385--402): if `Ps`
consists of `(k + 1)`-profiles inducing a common `k`-profile, and `s, t` have order `k` with
`s, t ∈ P` and `rev s, rev t ∈ Q` (`P, Q ∈ Ps`), then `ord (s ⊔ t) = k` and `ord (s ⊓ t) = k`. -/
theorem lem_orderly_ord_eq {Ps : Set (ProfileOf U)} {k : ℕ} (hord : ∀ P ∈ Ps, P.order = k + 1)
    (hsame : ∃ P₀ : ProfileOf U, ∀ (P : ProfileOf U) (hP : P ∈ Ps),
      P.induce k (by rw [hord P hP]; omega) = P₀) {s t : U} (hs : ord s = k) (ht : ord t = k)
    (h₁ : ∃ P ∈ Ps, s ∈ P ∧ t ∈ P) (h₂ : ∃ Q ∈ Ps, rev s ∈ Q ∧ rev t ∈ Q) :
    ord (s ⊔ t) = k ∧ ord (s ⊓ t) = k := by
  obtain ⟨P, hP, hsP, htP⟩ := h₁
  obtain ⟨Q, hQ, hisQ, hitQ⟩ := h₂
  have hPQ : ∀ ⦃x : U⦄, ord x < k → (x ∈ P ↔ x ∈ Q) :=
    fun _ hx ↦ agree_of_same_induce hord hsame hP hQ hx
  have hsub := ord_sup_add_ord_inf_le s t
  have hinf_aux : ord (s ⊓ t) ≤ k → ord (s ⊓ t) = k := fun hle ↦ by
    have hsup' : ord (rev s ⊔ rev t) ≤ k := by rwa [← SeparationLattice.rev_inf, ord_rev]
    have heq := sup_ord_eq_of_agree (hord Q hQ) (hord P hP) (fun _ hx ↦ (hPQ hx).symm)
      (by rw [ord_rev, hs]) (by rw [ord_rev, ht]) hisQ hitQ
      (by rwa [rev_rev]) (by rwa [rev_rev]) hsup'
    rwa [← SeparationLattice.rev_inf, ord_rev] at heq
  rcases Nat.le_or_le (ord (s ⊔ t)) k with hsup_le | hsup_ge
  · have hsup_eq := sup_ord_eq_of_agree (hord P hP) (hord Q hQ) hPQ hs ht hsP htP hisQ hitQ hsup_le
    exact ⟨hsup_eq, hinf_aux (by omega)⟩
  · have hinf_eq := hinf_aux (by omega)
    exact ⟨sup_ord_eq_of_agree (hord P hP) (hord Q hQ) hPQ hs ht hsP htP hisQ hitQ (by omega),
      hinf_eq⟩

/-- Lemma `\label{orderly}` (`limitclosedprofiles.tex`, L385--402) on exact `k`-separations:
`exactOrderSeps U k` is orderly with respect to `Ps`. -/
theorem lem_orderly {Ps : Set (ProfileOf U)} {k : ℕ} (hord : ∀ P ∈ Ps, P.order = k + 1)
    (hsame : ∃ P₀ : ProfileOf U, ∀ (P : ProfileOf U) (hP : P ∈ Ps),
      P.induce k (by rw [hord P hP]; omega) = P₀) :
    IsUniverseOrderly (exactOrderSeps U k) (ProfileOf.toSet '' Ps) :=
  isUniverseOrderly_iff.mpr fun _ _ hs ht ⟨_, ⟨P, hP, rfl⟩, hsP, htP⟩
    ⟨_, ⟨Q, hQ, rfl⟩, hisQ, hitQ⟩ ↦
    lem_orderly_ord_eq hord hsame hs ht ⟨P, hP, hsP, htP⟩ ⟨Q, hQ, hisQ, hitQ⟩

/-- Orderliness of `ordSubsys U (k + 1)` w.r.t. `(k + 1)`-profiles inducing a common `k`-profile
(`limitclosedprofiles.tex`, L382--388). -/
theorem lem_orderly_ordSubsys {Ps : Set (ProfileOf U)} {k : ℕ} (hord : ∀ P ∈ Ps, P.order = k + 1)
    (hsame : ∃ P₀ : ProfileOf U, ∀ (P : ProfileOf U) (hP : P ∈ Ps),
      P.induce k (by rw [hord P hP]; omega) = P₀) :
    IsUniverseOrderly (ordSubsys U (k + 1)) (ProfileOf.toSet '' Ps) :=
  isUniverseOrderly_iff.mpr fun s t hs ht ⟨_, ⟨P, hP, rfl⟩, hsP, htP⟩
    ⟨_, ⟨Q, hQ, rfl⟩, hisQ, hitQ⟩ ↦ by
    have heq_k : ∀ {u : U}, u ∈ ordSubsys U (k + 1) → u ∈ P → rev u ∈ Q → ord u = k :=
      fun hu huP hiuQ ↦ by_contra fun _ ↦ Q.rev_notMem ((agree_of_same_induce hord hsame hP hQ
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (mem_ordSubsys_iff.mp hu)) ‹_›)).mp huP) hiuQ
    obtain ⟨hsup, hinf⟩ := lem_orderly_ord_eq hord hsame (heq_k hs hsP hisQ) (heq_k ht htP hitQ)
      ⟨P, hP, hsP, htP⟩ ⟨Q, hQ, hisQ, hitQ⟩
    exact ⟨mem_ordSubsys_iff.mpr (by omega), mem_ordSubsys_iff.mpr (by omega)⟩

end OrderlySubsystems

/-! ### Part 2: Pointed Subuniverse `U_P` and Lemma `\label{mayrestricttoU_P}` -/
section PointedSubuniverse

variable {U : Type*} [SubmodularUniverse U]

/-- Family `\mathcal{P}_k` of profiles of order at most `k` induced by elements of `Ps`
(`limitclosedprofiles.tex`, L362). -/
def inducedProfiles (Ps : Set (ProfileOf U)) (k : ℕ) : Set (ProfileOf U) :=
  {Q : ProfileOf U | ∃ P ∈ Ps, Q = P.induce (min P.order k) (Nat.min_le_left _ _)}

lemma inducedProfiles_def (Ps : Set (ProfileOf U)) (k : ℕ) : inducedProfiles Ps k =
    {Q : ProfileOf U | ∃ P ∈ Ps, Q = P.induce (min P.order k) (Nat.min_le_left _ _)} := by rfl

@[simp, grind =] lemma mem_inducedProfiles_iff {Ps : Set (ProfileOf U)} {k : ℕ}
    {Q : ProfileOf U} : Q ∈ inducedProfiles Ps k ↔
      ∃ P ∈ Ps, Q = P.induce (min P.order k) (Nat.min_le_left _ _) := by rfl

private lemma induce_congr {P : ProfileOf U} {l₁ l₂ : ℕ} (h₁ : l₁ ≤ P.order) (h₂ : l₂ ≤ P.order)
    (heq : l₁ = l₂) : P.induce l₁ h₁ = P.induce l₂ h₂ := by subst heq; rfl

/-- Every profile in `inducedProfiles Ps k` has order at most `k`. -/
theorem order_le_of_mem_inducedProfiles {Ps : Set (ProfileOf U)} {k : ℕ} {Q : ProfileOf U}
    (hQ : Q ∈ inducedProfiles Ps k) : Q.order ≤ k :=
  let ⟨P, _, h⟩ := mem_inducedProfiles_iff.mp hQ
  h ▸ (order_induce P _ _).symm ▸ Nat.min_le_right _ _

/-- Any profile `P ∈ Ps` of order `P.order ≤ k` belongs directly to `inducedProfiles Ps k`. -/
theorem mem_inducedProfiles_of_order_le {Ps : Set (ProfileOf U)} {k : ℕ} {P : ProfileOf U}
    (hP : P ∈ Ps) (hk : P.order ≤ k) : P ∈ inducedProfiles Ps k :=
  mem_inducedProfiles_iff.mpr
    ⟨P, hP, by rw [induce_congr (Nat.min_le_left _ _) le_rfl (Nat.min_eq_left hk), induce_self]⟩

/-- For `P ∈ Ps` and `k ≤ P.order`, `P.induce k hk` belongs to `inducedProfiles Ps k`. -/
theorem induce_mem_inducedProfiles_of_le {Ps : Set (ProfileOf U)} {P : ProfileOf U}
    (hP : P ∈ Ps) {k : ℕ} (hk : k ≤ P.order) : P.induce k hk ∈ inducedProfiles Ps k :=
  mem_inducedProfiles_iff.mpr
    ⟨P, hP, (induce_congr (Nat.min_le_left _ _) hk (Nat.min_eq_right hk)).symm⟩

/-- Every profile in `inducedProfiles Ps 0` equals `emptyProfile U` (`limitclosedprofiles.tex`,
L375). -/
theorem inducedProfiles_zero_subset (Ps : Set (ProfileOf U)) :
    inducedProfiles Ps 0 ⊆ {emptyProfile U} := fun _ hQ ↦
  Set.mem_singleton_iff.mpr (eq_of_order_zero
    (Nat.eq_zero_of_le_zero (order_le_of_mem_inducedProfiles hQ)) order_emptyProfile)

/-- Inducing from `inducedProfiles Ps k` to `min Q.order l` for `l ≤ k` lands in
`inducedProfiles Ps l`. -/
theorem inducedProfiles_trans {Ps : Set (ProfileOf U)} {k l : ℕ} (hlk : l ≤ k)
    {Q : ProfileOf U} (hQ : Q ∈ inducedProfiles Ps k) :
    Q.induce (min Q.order l) (Nat.min_le_left _ _) ∈ inducedProfiles Ps l := by
  obtain ⟨P, hP, rfl⟩ := mem_inducedProfiles_iff.mp hQ
  refine mem_inducedProfiles_iff.mpr ⟨P, hP, ext (by simp only [order_induce]; omega) fun s ↦ ?_⟩
  simp only [mem_induce_iff, order_induce]
  exact ⟨fun ⟨⟨hsP, _⟩, _⟩ ↦ ⟨hsP, by omega⟩, fun ⟨hsP, _⟩ ↦ ⟨⟨hsP, by omega⟩, by omega⟩⟩

/-- If `Q ∈ inducedProfiles Ps k` has `l ≤ Q.order` with `l ≤ k`, then `Q.induce l hlQ` lies in
`inducedProfiles Ps l`. -/
theorem induce_mem_inducedProfiles {Ps : Set (ProfileOf U)} {k l : ℕ} {Q : ProfileOf U}
    (hQ : Q ∈ inducedProfiles Ps k) (hlk : l ≤ k) (hlQ : l ≤ Q.order) :
    Q.induce l hlQ ∈ inducedProfiles Ps l := by
  rw [← induce_congr (Nat.min_le_left Q.order l) hlQ (Nat.min_eq_right hlQ)]
  exact inducedProfiles_trans hlk hQ

/-- Regularity is inherited by `inducedProfiles Ps k`. -/
theorem isRegular_of_mem_inducedProfiles {Ps : Set (ProfileOf U)} (hreg : ∀ P ∈ Ps, P.IsRegular)
    {k : ℕ} {Q : ProfileOf U} (hQ : Q ∈ inducedProfiles Ps k) : Q.IsRegular :=
  let ⟨P, hP, hQP⟩ := mem_inducedProfiles_iff.mp hQ
  hQP ▸ (hreg P hP).induce _ _

/-- Hereditary closedness is inherited by `inducedProfiles Ps k`. -/
theorem isHereditarilyClosed_of_mem_inducedProfiles {Ps : Set (ProfileOf U)}
    (hcl : ∀ P ∈ Ps, P.IsHereditarilyClosed) {k : ℕ} {Q : ProfileOf U}
    (hQ : Q ∈ inducedProfiles Ps k) : Q.IsHereditarilyClosed :=
  let ⟨P, hP, hQP⟩ := mem_inducedProfiles_iff.mp hQ
  hQP ▸ (hcl P hP).induce _ _

/-- Every profile in `inducedProfiles Ps k` is closed when all profiles in `Ps` are hereditarily
closed. -/
theorem isClosed_of_mem_inducedProfiles {Ps : Set (ProfileOf U)}
    (hcl : ∀ P ∈ Ps, P.IsHereditarilyClosed) {k : ℕ} {Q : ProfileOf U}
    (hQ : Q ∈ inducedProfiles Ps k) : Q.IsClosed :=
  (isHereditarilyClosed_of_mem_inducedProfiles hcl hQ).isClosed

/-- Robustness is inherited by `inducedProfiles Ps k`. -/
theorem isRobust_of_mem_inducedProfiles {Ps : Set (ProfileOf U)} (hrob : ∀ P ∈ Ps, P.IsRobust)
    {k : ℕ} {Q : ProfileOf U} (hQ : Q ∈ inducedProfiles Ps k) : Q.IsRobust :=
  let ⟨P, hP, hQP⟩ := mem_inducedProfiles_iff.mp hQ
  hQP ▸ (hrob P hP).induce _ _

/-- Set `N_P` of maximal elements of `P ∩ T` (`limitclosedprofiles.tex`, L377). -/
def maxProfileTree (P : ProfileOf U) (T : Set U) : Set U :=
  {n : U | Maximal (· ∈ (P : Set U) ∩ T) n}

lemma maxProfileTree_def (P : ProfileOf U) (T : Set U) :
    maxProfileTree P T = {n : U | Maximal (· ∈ (P : Set U) ∩ T) n} := by rfl

@[simp, grind =] lemma mem_maxProfileTree_iff {P : ProfileOf U} {T : Set U} {n : U} :
    n ∈ maxProfileTree P T ↔ Maximal (· ∈ (P : Set U) ∩ T) n := by rfl

/-- Fiber `\mathcal{Q}_P` of `(k + 1)`-profiles in `inducedProfiles Ps (k + 1)` whose induced
`k`-profile is `P` (`limitclosedprofiles.tex`, L377). -/
def fiberProfiles (Ps : Set (ProfileOf U)) (k : ℕ) (P : ProfileOf U) : Set (ProfileOf U) :=
  {Q ∈ inducedProfiles Ps (k + 1) | Q.order = k + 1 ∧ ∃ h : k ≤ Q.order, Q.induce k h = P}

lemma fiberProfiles_def (Ps : Set (ProfileOf U)) (k : ℕ) (P : ProfileOf U) :
    fiberProfiles Ps k P = {Q ∈ inducedProfiles Ps (k + 1) |
      Q.order = k + 1 ∧ ∃ h : k ≤ Q.order, Q.induce k h = P} := by rfl

@[simp, grind =] lemma mem_fiberProfiles_iff {Ps : Set (ProfileOf U)} {k : ℕ}
    {P Q : ProfileOf U} : Q ∈ fiberProfiles Ps k P ↔ Q ∈ inducedProfiles Ps (k + 1) ∧
      Q.order = k + 1 ∧ ∃ h : k ≤ Q.order, Q.induce k h = P := by rfl

/-- Profiles in the same fiber `fiberProfiles Ps k P` cannot be distinguished by any separation of
order `< k`. -/
theorem not_distinguishes_of_mem_fiberProfiles {Ps : Set (ProfileOf U)} {k : ℕ}
    {P Q₁ Q₂ : ProfileOf U} (h₁ : Q₁ ∈ fiberProfiles Ps k P) (h₂ : Q₂ ∈ fiberProfiles Ps k P)
    {s : U} (hs : ord s < k) : ¬ ProfileOf.Distinguishes s Q₁ Q₂ := fun hdist ↦ by
  obtain ⟨_, _, hle₁, hi₁⟩ := mem_fiberProfiles_iff.mp h₁
  obtain ⟨_, _, hle₂, hi₂⟩ := mem_fiberProfiles_iff.mp h₂
  have hmem : ∀ {x : U}, ord x < k → (x ∈ Q₁ ↔ x ∈ Q₂) := fun {x} hx ↦ by
    have heq : x ∈ Q₁.induce k hle₁ ↔ x ∈ Q₂.induce k hle₂ := by rw [hi₁, hi₂]
    simpa only [mem_induce_iff, hx, and_true] using heq
  rcases (SeparationLattice.distinguishes_iff.mp (ProfileOf.distinguishes_iff.mp hdist)).2 with
    ⟨hs₁, his₂⟩ | ⟨his₁, hs₂⟩
  exacts [Q₂.rev_notMem ((hmem hs).mp hs₁) his₂, Q₁.rev_notMem ((hmem hs).mpr hs₂) his₁]

/-- The subsystem `ordSubsys U (k + 1)` is orderly with respect to `fiberProfiles Ps k P`. -/
theorem isUniverseOrderly_fiberProfiles (Ps : Set (ProfileOf U)) (k : ℕ) (P : ProfileOf U) :
    IsUniverseOrderly (ordSubsys U (k + 1)) (ProfileOf.toSet '' fiberProfiles Ps k P) :=
  lem_orderly_ordSubsys (fun _ hQ ↦ (mem_fiberProfiles_iff.mp hQ).2.1)
    ⟨P, fun _ hQ ↦ by obtain ⟨_, _, _, rfl⟩ := mem_fiberProfiles_iff.mp hQ; rfl⟩

/-- Pointed subuniverse `U_P` (`{u | ∀ n ∈ N, n ≤ u ∨ n ≤ rev u}`, `limitclosedprofiles.tex`,
L377--378). -/
def pointedSubuniverse {V : Type*} [SeparationLattice V] (N : Set V) : Subuniv V where
  carrier := {u : V | ∀ n ∈ N, n ≤ u ∨ n ≤ rev u}
  rev_mem' u hu n hn := (hu n hn).elim (fun h ↦ .inr (by rwa [rev_rev])) .inl
  sup_mem' s t hs ht n hn := (hs n hn).elim (fun h ↦ .inl (h.trans le_sup_left)) fun hns ↦
    (ht n hn).elim (fun h ↦ .inl (h.trans le_sup_right)) fun hnt ↦
      .inr (by rw [SeparationLattice.rev_sup]; exact le_inf hns hnt)

lemma pointedSubuniverse_def {V : Type*} [SeparationLattice V] (N : Set V) :
    (pointedSubuniverse N : Set V) = {u : V | ∀ n ∈ N, n ≤ u ∨ n ≤ rev u} := by rfl

@[simp, grind =] lemma mem_pointedSubuniverse_iff {V : Type*} [SeparationLattice V] {N : Set V}
    {u : V} : u ∈ pointedSubuniverse N ↔ ∀ n ∈ N, n ≤ u ∨ n ≤ rev u := by rfl

/-- Any existing supremum in `V` of a subset `C ⊆ pointedSubuniverse N` belongs to
`pointedSubuniverse N` (`limitclosedprofiles.tex`, L378). -/
theorem pointedSubuniverse_isLUB_mem {V : Type*} [SeparationLattice V] {N C : Set V}
    (hC : C ⊆ (pointedSubuniverse N : Set V)) {u : V} (hu : IsLUB C u) :
    u ∈ pointedSubuniverse N := by
  rw [mem_pointedSubuniverse_iff]
  intro n hn
  by_cases hex : ∃ c ∈ C, n ≤ c
  · exact let ⟨c, hc, hnc⟩ := hex; .inl (hnc.trans (hu.1 hc))
  · push Not at hex
    exact .inr (le_rev_comm.mpr (hu.2 fun c hc ↦
      le_rev_comm.mp ((mem_pointedSubuniverse_iff.mp (hC hc) n hn).resolve_left (hex c hc))))

/-- Any existing infimum in `V` of a subset `C ⊆ pointedSubuniverse N` belongs to
`pointedSubuniverse N` (`limitclosedprofiles.tex`, L378). -/
theorem pointedSubuniverse_isGLB_mem {V : Type*} [SeparationLattice V] {N C : Set V}
    (hC : C ⊆ (pointedSubuniverse N : Set V)) {u : V} (hu : IsGLB C u) :
    u ∈ pointedSubuniverse N := by
  have hu' := pointedSubuniverse_isLUB_mem (N := N)
    (by rintro _ ⟨c, hc, rfl⟩; exact (pointedSubuniverse N).rev_mem (hC hc))
    (isLUB_rev_image_iff_isGLB.mpr (by rwa [rev_rev]))
  simpa only [rev_rev] using (pointedSubuniverse N).rev_mem hu'

/-- Restriction of a profile `Q : ProfileOf U` to a subuniverse `A : Subuniv U`. -/
def restrictSubuniv (A : Subuniv U) (Q : ProfileOf U) : ProfileOf A where
  order := Q.order
  seps := {x : A | (x : U) ∈ Q}
  isOrderProfile := isOrderProfile_iff.mpr (SeparationLattice.isProfile_iff.mpr
    ⟨⟨fun _ hx ↦ A.mem_ordSubsys_subuniv_iff.mpr (mem_ordSubsys_iff.mpr (Q.ord_lt hx)),
      fun x hx ↦
      have hxo := mem_ordSubsys_iff.mp (A.mem_ordSubsys_subuniv_iff.mp hx)
      ⟨(Q.mem_or_rev_mem hxo).imp id fun h ↦ by rwa [Set.mem_ofPred_eq, A.coe_rev],
        fun ⟨h₁, h₂⟩ ↦ Q.rev_notMem h₁ (by rwa [Set.mem_ofPred_eq, A.coe_rev] at h₂)⟩⟩,
      fun r s hle hne hr hs ↦
        Q.isConsistentOrientation (A.coe_le_coe.mpr hle)
          (fun hun ↦ hne (by
            rcases unoriented_eq_iff.mp hun with heq | heq
            · exact unoriented_eq_iff.mpr (.inl (Subtype.ext heq))
            · exact unoriented_eq_iff.mpr
                (.inr (Subtype.ext (by simpa [A.coe_rev] using heq)))))
          (by rwa [Set.mem_ofPred_eq, A.coe_rev] at hr) hs,
      fun _ _ hx hy hmem ↦ Q.isProfile.rev_sup_notMem hx hy
        (by rwa [Set.mem_ofPred_eq, A.coe_rev, A.coe_sup] at hmem)⟩)

lemma restrictSubuniv_def (A : Subuniv U) (Q : ProfileOf U) :
    (restrictSubuniv A Q : Set A) = {x : A | (x : U) ∈ Q} := by rfl

@[simp] lemma order_restrictSubuniv (A : Subuniv U) (Q : ProfileOf U) :
    (restrictSubuniv A Q).order = Q.order := by rfl

@[simp, grind =] lemma mem_restrictSubuniv_iff {A : Subuniv U} {Q : ProfileOf U} {x : A} :
    x ∈ restrictSubuniv A Q ↔ (x : U) ∈ Q := by rfl

/-- Restriction to `A : Subuniv U` commutes with `ProfileOf.induce`. -/
theorem restrictSubuniv_induce (A : Subuniv U) (Q : ProfileOf U) (l : ℕ) (hl : l ≤ Q.order) :
    restrictSubuniv A (Q.induce l hl) =
      (restrictSubuniv A Q).induce l (by rwa [order_restrictSubuniv]) := by
  ext x <;> simp [Subuniv.coe_ord]

/-- Restriction to any subuniverse `A : Subuniv U` preserves profile regularity. -/
theorem isRegular_restrictSubuniv (A : Subuniv U) {Q : ProfileOf U} (hQ : Q.IsRegular) :
    (restrictSubuniv A Q).IsRegular := ProfileOf.isRegular_iff.mpr
  (SeparationLattice.isRegularProfile_iff.mpr ⟨(restrictSubuniv A Q).isProfile, fun _ hx hcs ↦
    hQ.not_isCoSmall hx (isCoSmall_iff.mpr (by
      simpa only [A.coe_rev] using A.coe_le_coe.mpr (isCoSmall_iff.mp hcs)))⟩)

/-- Pulling a closed profile `Q : ProfileOf U` back to `pointedSubuniverse N` yields a closed
profile of `pointedSubuniverse N` (`limitclosedprofiles.tex`, L379). -/
theorem isClosed_restrictPointed (N : Set U) {Q : ProfileOf U} (hQ : Q.IsClosed) :
    (restrictSubuniv (pointedSubuniverse N) Q).IsClosed := by
  let A := pointedSubuniverse N
  refine ProfileOf.isClosed_iff.mpr (SeparationLattice.isClosedProfile_iff.mpr
    ⟨(restrictSubuniv A Q).isProfile, fun C hCQ hCne hCchain ↦ ?_⟩)
  let CU : Set U := Subtype.val '' C
  obtain ⟨u, huQ, huLUB⟩ := hQ.exists_isLUB (C := CU) (by rintro _ ⟨x, hx, rfl⟩; exact hCQ hx)
    (hCne.image Subtype.val) fun a ha b hb hne ↦ by
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      exact (hCchain hx hy fun h ↦ hne (congrArg Subtype.val h)).imp
        A.coe_le_coe.mpr A.coe_le_coe.mpr
  exact ⟨⟨u, pointedSubuniverse_isLUB_mem (by rintro _ ⟨x, _, rfl⟩; exact x.2) huLUB⟩, huQ,
    fun x hx ↦ A.coe_le_coe.mp (huLUB.1 ⟨x, hx, rfl⟩), fun b hb ↦ A.coe_le_coe.mp
      (huLUB.2 (by rintro _ ⟨x, hx, rfl⟩; exact A.coe_le_coe.mpr (hb hx)))⟩

private lemma ord_le_corner_of_robust {R₁ R₂ : ProfileOf U}
    (hR₁ : R₁.IsRobust) (hR₂ : R₂.IsRobust) {n t : U}
    (heff : EfficientlyDistinguishes n R₁ R₂) (hlt : ord (t ⊔ rev n) < ord n) :
    ord n ≤ ord (n ⊓ t) := by
  have step : ∀ {Ppos Pneg : ProfileOf U}, Pneg.IsRobust → EfficientlyDistinguishes n Ppos Pneg →
      n ∈ Ppos → rev n ∈ Pneg → ord n ≤ ord (n ⊓ t) :=
    fun {Ppos Pneg} hrob_neg hn_eff hn hinv ↦ by
      by_contra! hlt₁
      have hlt₂ : ord (n ⊓ rev t) < ord n := by
        rwa [← ord_rev (t ⊔ rev n), SeparationLattice.rev_sup, rev_rev, inf_comm] at hlt
      have hpos : ∀ x : U, ord (n ⊓ x) < ord n → n ⊓ x ∈ Ppos := fun x hx ↦
        Ppos.mem_of_le_of_ne_rev (hx.trans (Ppos.ord_lt hn)) hn inf_le_left fun heq ↦
          hx.ne (by simpa only [ord_rev] using congrArg ord heq)
      have hnot := isRobust_iff.mp hrob_neg hinv t
      rw [rev_rev, ord_rev] at hnot
      have hcontra : ∀ c : U, ord c < ord n → c ∈ Ppos → c ∉ Pneg → False := fun c hc hcp hcn ↦
        Nat.not_le_of_lt hc (hn_eff.ord_le (ProfileOf.distinguishes_iff.mpr
          (SeparationLattice.distinguishes_iff.mpr ⟨Ppos.not_isDegenerate_of_mem hcp, .inl ⟨hcp,
            (Pneg.rev_mem_iff (hc.trans (by simpa only [ord_rev] using Pneg.ord_lt hinv))).mpr
              hcn⟩⟩)))
      by_cases hc₁ : n ⊓ t ∈ Pneg
      · exact hcontra (n ⊓ rev t) hlt₂ (hpos _ hlt₂) fun hc₂ ↦ hnot hlt₁ hlt₂ ⟨hc₁, hc₂⟩
      · exact hcontra (n ⊓ t) hlt₁ (hpos _ hlt₁) hc₁
  rcases (SeparationLattice.distinguishes_iff.mp
    (ProfileOf.distinguishes_iff.mp heff.distinguishes)).2 with ⟨hn₁, hin₂⟩ | ⟨hin₁, hn₂⟩
  exacts [step hR₂ heff hn₁ hin₂, step hR₁ heff.symm hn₂ hin₁]

/-- Fiber-equivalence form of Lemma `\label{mayrestricttoU_P}` (`limitclosedprofiles.tex`,
L410--445): for every `≤ k`-separation `r` whose image under `f_{\mathcal{Q}_P}` is neither `∅`
nor `Set.univ`, there exists a separation `t ∈ U_P` of order `k` having the exact same orientation
in every profile of `fiberProfiles Ps k P` as `r`. -/
theorem lem_may_restrict_to_pointedSubuniverse_equiv {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    {k : ℕ} {T_k : Set U} (hTk_nest : IsNested T_k) (hTk_ord : ∀ ⦃t : U⦄, t ∈ T_k → ord t < k)
    (hTk_eff : ∀ ⦃t : U⦄, t ∈ T_k →
      ∃ R₁ ∈ inducedProfiles Ps k, ∃ R₂ ∈ inducedProfiles Ps k, EfficientlyDistinguishes t R₁ R₂)
    {P : ProfileOf U} (hPk : P ∈ inducedProfiles Ps k)
    (hcl : ∀ Q ∈ fiberProfiles Ps k P, Q.IsClosed) {r : U} (hr_ord : ord r ≤ k)
    {Qpos Qneg : ProfileOf U}
    (hQpos : Qpos ∈ fiberProfiles Ps k P) (hQneg : Qneg ∈ fiberProfiles Ps k P)
    (hr_pos : r ∈ Qpos) (hr_neg : rev r ∈ Qneg) :
    ∃ t ∈ pointedSubuniverse (maxProfileTree P T_k),
      ord t = k ∧ ∀ Q ∈ fiberProfiles Ps k P, (t ∈ Q ↔ r ∈ Q) := by
  let F := fiberProfiles Ps k P
  let Fs : Set (Set U) := ProfileOf.toSet '' F
  let N_P := maxProfileTree P T_k
  have hQpos' := mem_fiberProfiles_iff.mp hQpos
  have hQneg' := mem_fiberProfiles_iff.mp hQneg
  have hF_reg : ∀ Q ∈ F, Q.IsRegular := fun Q hQ ↦
    isRegular_of_mem_inducedProfiles hreg (mem_fiberProfiles_iff.mp hQ).1
  let X : Set U := {x : U | ord x ≤ k ∧ ∀ Q ∈ F, x ∈ Q ↔ r ∈ Q}
  have hrX : r ∈ X := ⟨hr_ord, fun _ _ ↦ Iff.rfl⟩
  have hX_neg : ∀ {x : U}, x ∈ X → rev x ∈ Qneg := fun {x} hx ↦
    (Qneg.rev_mem_iff (by rw [hQneg'.2.1]; have := hx.1; omega)).mpr
      fun hx_neg ↦ Qneg.rev_notMem ((hx.2 Qneg hQneg).mp hx_neg) hr_neg
  have hX_ord : ∀ ⦃x : U⦄, x ∈ X → ord x = k := fun x hx ↦ by_contra fun hne ↦
    not_distinguishes_of_mem_fiberProfiles hQpos hQneg (Nat.lt_of_le_of_ne hx.1 hne)
      (ProfileOf.distinguishes_iff.mpr (SeparationLattice.distinguishes_iff.mpr
        ⟨Qpos.not_isDegenerate_of_mem ((hx.2 Qpos hQpos).mpr hr_pos),
          .inl ⟨(hx.2 Qpos hQpos).mpr hr_pos, hX_neg hx⟩⟩))
  rcases N_P.eq_empty_or_nonempty with hNP_empty | _
  · exact ⟨r, by simp [N_P, hNP_empty], hX_ord hrX, hrX.2⟩
  · have hsup_reg : ∀ {Q : ProfileOf U}, Q ∈ F → ∀ {a b : U},
        ord a ≤ k → ord b ≤ k → ord (a ⊔ b) ≤ k → (a ⊔ b ∈ Q ↔ a ∈ Q ∧ b ∈ Q) :=
      fun {Q} hQ {a b} _ _ _ ↦ (ProfileOf.isRegular_iff.mp (hF_reg Q hQ)).sup_mem_iff
        (isRevClosed_ordSubsys _)
        (mem_ordSubsys_iff.mpr (by rw [(mem_fiberProfiles_iff.mp hQ).2.1]; omega))
        (mem_ordSubsys_iff.mpr (by rw [(mem_fiberProfiles_iff.mp hQ).2.1]; omega))
        (mem_ordSubsys_iff.mpr (by rw [(mem_fiberProfiles_iff.mp hQ).2.1]; omega))
    have hX_sup_inf : ∀ ⦃x y : U⦄, x ∈ X → y ∈ X → x ⊔ y ∈ X ∧ x ⊓ y ∈ X := fun x y hx hy ↦ by
      obtain ⟨_, _⟩ := lem_orderly_ord_eq (Ps := F) (fun Q hQ ↦ (mem_fiberProfiles_iff.mp hQ).2.1)
        ⟨P, fun _ hQ ↦ by obtain ⟨_, _, _, rfl⟩ := mem_fiberProfiles_iff.mp hQ; rfl⟩
        (hX_ord hx) (hX_ord hy)
        ⟨Qpos, hQpos, (hx.2 Qpos hQpos).mpr hr_pos, (hy.2 Qpos hQpos).mpr hr_pos⟩
        ⟨Qneg, hQneg, hX_neg hx, hX_neg hy⟩
      refine ⟨⟨by omega, fun Q hQ ↦ ?_⟩, ⟨by omega, fun Q hQ ↦ ?_⟩⟩
      · rw [hsup_reg hQ hx.1 hy.1 (by omega), hx.2 Q hQ, hy.2 Q hQ, and_self]
      · have hQ' := mem_fiberProfiles_iff.mp hQ
        have hisup : ord (rev x ⊔ rev y) ≤ k := by
          rw [← SeparationLattice.rev_inf, ord_rev]
          omega
        have hiff : x ⊓ y ∈ Q ↔ rev (x ⊓ y) ∉ Q :=
          ⟨Q.rev_notMem, fun h ↦ (Q.rev_mem_iff (by rw [hQ'.2.1]; omega)).not_left.mp h⟩
        rw [hiff, SeparationLattice.rev_inf, hsup_reg hQ (by rw [ord_rev]; exact hx.1)
          (by rw [ord_rev]; exact hy.1) hisup,
          Q.rev_mem_iff (by rw [hQ'.2.1]; have := hx.1; omega),
          Q.rev_mem_iff (by rw [hQ'.2.1]; have := hy.1; omega),
          hx.2 Q hQ, hy.2 Q hQ, and_self, not_not]
    let S := Subsep.ofIsRevClosed (isRevClosed_ordSubsys (U := U) (k + 1))
    have hS_coe : (S : Set U) = ordSubsys U (k + 1) := Subsep.coe_ofIsRevClosed _
    let irS : S :=
      ⟨rev r, (Subsep.mem_ofIsRevClosed _).mpr (mem_ordSubsys_iff.mpr (by rw [ord_rev]; omega))⟩
    obtain ⟨m, hm_eq, hm_max⟩ := lem_biggest_equivalent_universe S (Ps := Fs)
      (fun _ hQ' ↦ by
        obtain ⟨Q, hQ, rfl⟩ := hQ'
        simpa [hS_coe, ← (mem_fiberProfiles_iff.mp hQ).2.1] using hF_reg Q hQ)
      (hS_coe ▸ isUniverseOrderly_fiberProfiles Ps k P)
      (fun _ hQ' ↦ by
        obtain ⟨Q, hQ, rfl⟩ := hQ'
        simpa [hS_coe, ← (mem_fiberProfiles_iff.mp hQ).2.1] using
          ProfileOf.isClosed_iff.mp (hcl Q hQ))
      ⟨irS, rfl⟩ (Set.Nonempty.ne_empty ⟨(⟨(Qpos : Set U), ⟨Qpos, hQpos, rfl⟩⟩ : ↥Fs),
        by simp [mem_profileMapSubsep_iff, irS, rev_rev, hr_pos]⟩)
      fun hu ↦ Qneg.rev_notMem (by
        have hm : (⟨(Qneg : Set U), ⟨Qneg, hQneg, rfl⟩⟩ : ↥Fs) ∈ profileMapSubsep S Fs irS :=
          hu ▸ Set.mem_univ _
        simpa only [mem_profileMapSubsep_iff, irS, rev_rev, mem_toSet_iff]
          using hm) hr_neg
    let s : U := rev (m : U)
    have hsX : s ∈ X := ⟨by
      have := mem_ordSubsys_iff.mp ((Subsep.mem_ofIsRevClosed _).mp m.2)
      rw [ord_rev]
      omega,
      fun Q hQ ↦ by
        simpa only [mem_profileMapSubsep_iff, s, irS, rev_rev, mem_toSet_iff]
          using Set.ext_iff.mp (hm_eq : profileMapSubsep S Fs m = profileMapSubsep S Fs irS)
            ⟨(Q : Set U), ⟨Q, hQ, rfl⟩⟩⟩
    have hs_least : ∀ ⦃x : U⦄, x ∈ X → s ≤ x := fun x hx ↦ by
      let ixS : S := ⟨rev x, (Subsep.mem_ofIsRevClosed _).mpr
        (mem_ordSubsys_iff.mpr (by rw [ord_rev]; have := hx.1; omega))⟩
      have hix_eq : profileMapSubsep S Fs ixS = profileMapSubsep S Fs irS := by
        ext ⟨_, ⟨Q, hQ, rfl⟩⟩
        simpa only [mem_profileMapSubsep_iff, ixS, irS, rev_rev, mem_toSet_iff]
          using hx.2 Q hQ
      exact rev_le_comm.mp (hm_max hix_eq : rev x ≤ (m : U))
    let N' : Set U := {n ∈ N_P | n ≤ rev s}
    let X' : Set U := {x ∈ X | ∀ n ∈ N', n ≤ rev x}
    have hX'_chain : ∀ c ⊆ X', IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ X', ∀ z ∈ c, z ≤ ub :=
      fun c hcX' hc y hy ↦ by
      obtain ⟨u, hupos, huLUB⟩ := (hcl Qpos hQpos).exists_isLUB
        (fun z hz ↦ ((hcX' hz).1.2 Qpos hQpos).mpr hr_pos) ⟨y, hy⟩ hc
      refine ⟨u, ⟨⟨by
        have hord_u := Qpos.ord_lt hupos
        rw [hQpos'.2.1] at hord_u
        omega,
        fun Q hQ ↦ ⟨fun huQ ↦ by_contra fun hnrQ ↦ hnrQ (((hcX' hy).1.2 Q hQ).mp
          ((hF_reg Q hQ).mem_of_le (by
            rw [(mem_fiberProfiles_iff.mp hQ).2.1]
            have := (hcX' hy).1.1
            omega) huQ (huLUB.1 hy))), fun hrQ ↦ by
          obtain ⟨uQ, huQQ, huQLUB⟩ :=
            (hcl Q hQ).exists_isLUB (fun z hz ↦ ((hcX' hz).1.2 Q hQ).mpr hrQ) ⟨y, hy⟩ hc
          exact (huLUB.unique huQLUB).symm ▸ huQQ⟩⟩, fun n hn ↦ le_rev_comm.mpr
          (huLUB.2 fun z hz ↦ le_rev_comm.mp ((hcX' hz).2 n hn))⟩, fun _ hz ↦ huLUB.1 hz⟩
    obtain ⟨t, _, ht_max⟩ := zorn_le_nonempty₀ X' hX'_chain s ⟨hsX, fun _ hn ↦ hn.2⟩
    refine ⟨t, mem_pointedSubuniverse_iff.mpr fun n hn ↦ ?_, hX_ord ht_max.prop.1, ht_max.prop.1.2⟩
    have hn' := mem_maxProfileTree_iff.mp hn
    by_cases hq : ∃ q ∈ X, q ≤ rev n
    · obtain ⟨q, hqX, hqn⟩ := hq
      exact .inr (ht_max.prop.2 n ⟨hn, le_rev_comm.mpr
        ((hs_least (hX_sup_inf hsX hqX).2).trans (inf_le_right.trans hqn))⟩)
    · have hn_ord : ord n < k := hTk_ord hn'.1.2
      have hnF : ∀ Q ∈ F, n ∈ Q := fun Q hQ ↦ by
        obtain ⟨_, _, _, rfl⟩ := mem_fiberProfiles_iff.mp hQ
        exact (mem_induce_iff.mp hn'.1.1).1
      have htn_ord_gt : k < ord (t ⊓ rev n) := by
        by_contra! hle
        refine hq ⟨t ⊓ rev n, ⟨hle, fun Q hQ ↦ ?_⟩, inf_le_right⟩
        have hQ' := mem_fiberProfiles_iff.mp hQ
        have hisup : ord (rev t ⊔ n) ≤ k := by
          rw [← rev_rev n, ← SeparationLattice.rev_inf, ord_rev]
          exact hle
        have hiff : t ⊓ rev n ∈ Q ↔ rev (t ⊓ rev n) ∉ Q :=
          ⟨Q.rev_notMem, fun h ↦ (Q.rev_mem_iff (by rw [hQ'.2.1]; omega)).not_left.mp h⟩
        have ht_le_k : ord t ≤ k := ht_max.prop.1.1
        rw [hiff, SeparationLattice.rev_inf, rev_rev, hsup_reg hQ
          (by rw [ord_rev]; exact ht_le_k) (by omega) hisup, and_iff_left (hnF Q hQ),
          Q.rev_mem_iff (by rw [hQ'.2.1]; omega), not_not, ht_max.prop.1.2 Q hQ]
      have hsub₁ := ord_sup_add_ord_inf_le t (rev n)
      rw [hX_ord ht_max.prop.1, ord_rev] at hsub₁
      obtain ⟨R₁, hR₁, R₂, hR₂, hn_eff⟩ := hTk_eff hn'.1.2
      have hnt_ge : ord n ≤ ord (n ⊓ t) :=
        ord_le_corner_of_robust (isRobust_of_mem_inducedProfiles hrob hR₁)
          (isRobust_of_mem_inducedProfiles hrob hR₂) hn_eff (by omega)
      have hsub₂ := ord_sup_add_ord_inf_le t n
      rw [hX_ord ht_max.prop.1, inf_comm] at hsub₂
      have hsup_le : ord (t ⊔ n) ≤ k := by omega
      have ht_le_k : ord t ≤ k := ht_max.prop.1.1
      refine .inl (le_sup_right.trans (ht_max.le_of_ge ⟨⟨hsup_le, fun Q hQ ↦ by
        rw [hsup_reg hQ ht_le_k (by omega) hsup_le, and_iff_left (hnF Q hQ),
          ht_max.prop.1.2 Q hQ]⟩, fun n' hn'₂ ↦ by
          have hn'₂_max := mem_maxProfileTree_iff.mp hn'₂.1
          rw [SeparationLattice.rev_sup]
          refine le_inf (ht_max.prop.2 n' hn'₂) ?_
          have hne_nn' : n' ≠ n := by
            rintro rfl
            exact hq ⟨s, hsX, le_rev_comm.mp hn'₂.2⟩
          rcases isNestedPair_iff.mp (isNested_iff.mp hTk_nest hn'₂_max.1.2 hn'.1.2) with
            h₁ | h₂ | h₃ | h₄
          exacts [False.elim (hne_nn' (le_antisymm h₁ (hn'₂_max.2 hn'.1 h₁))), h₂,
            False.elim (P.rev_notMem hn'₂_max.1.1
              ((isRegular_of_mem_inducedProfiles hreg hPk).mem_of_le
                (by rw [ord_rev]; exact P.ord_lt hn'₂_max.1.1) hn'.1.1 h₃)),
            False.elim (hne_nn' (by
              rw [rev_le_rev_iff] at h₄
              exact le_antisymm (hn'.2 hn'₂_max.1 h₄) h₄))]⟩ le_sup_left))

/-- Lemma `\label{mayrestricttoU_P}` (`limitclosedprofiles.tex`, L406--445): every two distinct
profiles `Q₁ ≠ Q₂` in `fiberProfiles Ps k P` are distinguished by a separation
`t ∈ pointedSubuniverse (maxProfileTree P T_k)` of order `k`. -/
theorem lem_may_restrict_to_pointedSubuniverse {Ps : Set (ProfileOf U)}
    (hreg : ∀ R ∈ Ps, R.IsRegular) (hrob : ∀ R ∈ Ps, R.IsRobust)
    {k : ℕ} {T_k : Set U} (hTk_nest : IsNested T_k) (hTk_ord : ∀ ⦃t : U⦄, t ∈ T_k → ord t < k)
    (hTk_eff : ∀ ⦃t : U⦄, t ∈ T_k →
      ∃ R₁ ∈ inducedProfiles Ps k, ∃ R₂ ∈ inducedProfiles Ps k, EfficientlyDistinguishes t R₁ R₂)
    {P : ProfileOf U} (hPk : P ∈ inducedProfiles Ps k)
    (hcl : ∀ Q ∈ fiberProfiles Ps k P, Q.IsClosed)
    {Q₁ Q₂ : ProfileOf U} (hQ₁ : Q₁ ∈ fiberProfiles Ps k P)
    (hQ₂ : Q₂ ∈ fiberProfiles Ps k P) (hne : Q₁ ≠ Q₂) :
    ∃ t ∈ pointedSubuniverse (maxProfileTree P T_k),
      ord t = k ∧ ProfileOf.Distinguishes t Q₁ Q₂ := by
  have hQ₁' := mem_fiberProfiles_iff.mp hQ₁
  have hQ₂' := mem_fiberProfiles_iff.mp hQ₂
  obtain ⟨r, hr_lt, hr_dist⟩ :=
    exists_distinguishes_of_order_eq_of_ne (hQ₁'.2.1.trans hQ₂'.2.1.symm) hne
  rw [hQ₁'.2.1] at hr_lt
  have step : ∀ {R₁ R₂ : ProfileOf U}, R₁ ∈ fiberProfiles Ps k P → R₂ ∈ fiberProfiles Ps k P →
      r ∈ R₁ → rev r ∈ R₂ → ∃ t ∈ pointedSubuniverse (maxProfileTree P T_k),
        ord t = k ∧ ProfileOf.Distinguishes t R₁ R₂ := fun {R₁ R₂} hR₁ hR₂ hr₁ hir₂ ↦ by
    have hR₂' := mem_fiberProfiles_iff.mp hR₂
    obtain ⟨t, htU, ht_ord, ht_iff⟩ := lem_may_restrict_to_pointedSubuniverse_equiv hreg hrob
      hTk_nest hTk_ord hTk_eff hPk hcl (by omega) hR₁ hR₂ hr₁ hir₂
    have ht₁ : t ∈ R₁ := (ht_iff R₁ hR₁).mpr hr₁
    exact ⟨t, htU, ht_ord, ProfileOf.distinguishes_iff.mpr
      (SeparationLattice.distinguishes_iff.mpr ⟨R₁.not_isDegenerate_of_mem ht₁, .inl ⟨ht₁,
        (R₂.rev_mem_iff (by rw [hR₂'.2.1]; omega)).mpr fun ht₂ ↦
          R₂.rev_notMem ((ht_iff R₂ hR₂).mp ht₂) hir₂⟩⟩)⟩
  rcases (SeparationLattice.distinguishes_iff.mp (ProfileOf.distinguishes_iff.mp hr_dist)).2 with
    ⟨hr₁, hir₂⟩ | ⟨hir₁, hr₂⟩
  · exact step hQ₁ hQ₂ hr₁ hir₂
  · obtain ⟨t, htU, ht_ord, htd⟩ := step hQ₂ hQ₁ hr₂ hir₁
    exact ⟨t, htU, ht_ord, htd.symm⟩

end PointedSubuniverse

end Papers.arxiv_2309_06954
