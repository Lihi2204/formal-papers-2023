module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martha N. Kamkuemah, J. W. Sanders, "NFT
   formalised", arXiv:2310.14600 (v1), https://arxiv.org/abs/2310.14600v1. Original paper
   copyright (c) 2023 Martha N. Kamkuemah, J. W. Sanders, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Temporal.Syntax
public import Mathlib.Data.Set.Card

/-!
# Ownership and Temporal Laws of Non-Fungible Tokens

This module formalizes Section 2 and Subsection 2.1 of
Martha N. Kamkuemah and J. W. Sanders, *"NFT formalised"* (`arXiv:2310.14600v1`):

- Discrete time $\mathbb{T} \cong \mathbb{N}$ and linear temporal logic operators $\Box$ (`always`,
  `Globally`) and $\bigcirc$ (`next`), linked directly to `LTL.Formula` from
  `PaperLib.Logic.Temporal.Syntax`.
- The ownership predicate `Owns : Agent → Asset → ℕ → Prop` (Definition 1),
  the temporal set of existing assets $Asset_{\exists}$, active ownership pairs `ownedPairs`, and
  per-agent asset sets `agentAssets`, together with a witness confirming that ownership need not be
  surjective on agents or defined on non-existing assets.
- The six temporal laws of ownership (`\label{eq.atleastone}` to `\label{eq.inccc}`):
  1. `HasAtLeastOneOwner`: every existing asset has at least one owner.
  2. `HasAtMostOneOwner`: every existing asset has at most one owner.
  3. `NonExistingHasNoOwner`: non-existing assets have no owner.
  4. `ExistingAssetsIncreasing`: $Asset_{\exists}$ increases with time.
  5. `OwnedPairsCardIncreasing`: `#Owns` increases with time as a consequence
     of Laws (1)–(4), while an individual agent's asset count can strictly decrease
     (`exists_validOwnership_agentAssets_card_strict_decrease`).
  6. `OwnerHistoryPrefixIncreasing`: the chronological list of past owners of
     any asset grows by prefix extension, constructed canonically from `Owns` via
     `canonicalOwnerHistory` and yielding monotonicity of nonnegative originator commissions.
- Group ownership by nonempty sets of agents `GroupAgent` (`\mathcal{P}^+(Agent)`), covering
  Laws (1)–(6) and the empty-set representation of non-existing assets.

## Main declarations

- `Papers.arxiv_2310_14600.always`, `Papers.arxiv_2310_14600.next`,
  `Papers.arxiv_2310_14600.Globally`: LTL operators $\Box$ and $\bigcirc$ over $\mathbb{T} =
  \mathbb{N}$, bridged to `LTL.Formula.always` and `LTL.Formula.next`.
- `Papers.arxiv_2310_14600.ownedPairs`, `Papers.arxiv_2310_14600.agentAssets`: active
  ownership pairs and per-agent asset sets (Definition 1).
- `Papers.arxiv_2310_14600.HasAtLeastOneOwner`, `Papers.arxiv_2310_14600.HasAtMostOneOwner`,
  `Papers.arxiv_2310_14600.NonExistingHasNoOwner`, `Papers.arxiv_2310_14600.IsValidOwnership`:
  fundamental laws (1)–(3) and unique-ownership / bijection corollaries.
- `Papers.arxiv_2310_14600.ExistingAssetsIncreasing`,
  `Papers.arxiv_2310_14600.OwnedPairsCardIncreasing`,
  `Papers.arxiv_2310_14600.IsValidOwnership.ownedPairsCardIncreasing_of_existingAssetsIncreasing`,
  `Papers.arxiv_2310_14600.exists_validOwnership_agentAssets_card_strict_decrease`:
  laws (4)–(5) and individual-agent decrease witness.
- `Papers.arxiv_2310_14600.OwnerHistoryPrefixIncreasing`,
  `Papers.arxiv_2310_14600.IsOwnerHistoryFor`, `Papers.arxiv_2310_14600.canonicalOwnerHistory`,
  `Papers.arxiv_2310_14600.sum_royalties_le_of_isPrefix`: law (6) and commission monotonicity.
- `Papers.arxiv_2310_14600.GroupAgent`, `Papers.arxiv_2310_14600.groupExistingAssets`,
  `Papers.arxiv_2310_14600.groupOwns`, `Papers.arxiv_2310_14600.isValidOwnership_groupOwns`:
  group-ownership laws (1)–(6).

## Source correspondence

- `NFT3.tex` (`\label{sec.owns}`, lines 215–298):
  `always`, `next`, `Globally`, `exists_validOwnership_nontrivial_partial`, `GroupAgent`,
  `groupExistingAssets`, `groupOwns`, `isValidOwnership_groupOwns`.
- `NFT3.tex` (Definition 1 `\label{def.owns}`, lines 236–245):
  `ownedPairs`, `agentAssets`.
- `NFT3.tex` (Subsection 2.1 `\label{sec.laws}`, Equations (1)–(6)
  `\label{eq.atleastone}` to `\label{eq.inccc}`, lines 300–370):
  `HasAtLeastOneOwner`, `HasAtMostOneOwner`, `NonExistingHasNoOwner`, `IsValidOwnership`,
  `ExistingAssetsIncreasing`, `OwnedPairsCardIncreasing`, `OwnerHistoryPrefixIncreasing`,
  `IsOwnerHistoryFor`, `canonicalOwnerHistory`, `sum_royalties_le_of_isPrefix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_14600

universe u v

variable {Agent : Type u} {Asset : Type v}

/-! ### Discrete Time $\mathbb{T} = \mathbb{N}$ and Linear Temporal Logic Operators -/

/-- The linear temporal logic operator $\Box P$ (`always P t`, "now and in future") evaluated at
discrete time $t \in \mathbb{N}$. -/
def always (P : ℕ → Prop) (t : ℕ) : Prop :=
  ∀ u ≥ t, P u

/-- Definitional expansion of `always`. -/
theorem always_def (P : ℕ → Prop) (t : ℕ) :
    always P t = (∀ u ≥ t, P u) := by
  unfold always
  rfl

/-- Unfolding characterization of `always`. -/
@[simp]
theorem always_iff {P : ℕ → Prop} {t : ℕ} :
    always P t ↔ ∀ u ≥ t, P u := Iff.rfl

/-- The linear temporal logic operator $\bigcirc P$ (`next P t`, "next time") evaluated at discrete
time $t \in \mathbb{N}$. -/
def next (P : ℕ → Prop) (t : ℕ) : Prop :=
  P (t + 1)

/-- Definitional expansion of `next`. -/
theorem next_def (P : ℕ → Prop) (t : ℕ) :
    next P t = P (t + 1) := by
  unfold next
  rfl

/-- Unfolding characterization of `next`. -/
@[simp]
theorem next_iff {P : ℕ → Prop} {t : ℕ} :
    next P t ↔ P (t + 1) := Iff.rfl

/-- Global temporal validity $\vdash \Box P$: predicate $P$ holds at every discrete time
$t \in \mathbb{N}$. -/
def Globally (P : ℕ → Prop) : Prop :=
  ∀ t : ℕ, P t

/-- Definitional expansion of `Globally`. -/
theorem globally_def (P : ℕ → Prop) :
    Globally P = (∀ t : ℕ, P t) := by
  unfold Globally
  rfl

/-- Unfolding characterization of `Globally`. -/
@[simp]
theorem globally_iff {P : ℕ → Prop} :
    Globally P ↔ ∀ t : ℕ, P t := Iff.rfl

/-- Bridge connecting `always P t` to `LTL.Formula.always` in `PaperLib.Logic.Temporal.Syntax`
along the identity time trace `id : ℕ → ℕ`. -/
theorem always_iff_ltl_satisfies (P : ℕ → Prop) (t : ℕ) :
    always P t ↔
      LTL.Formula.Satisfies (fun n (_ : Unit) ↦ P n) (LTL.suffix id t)
        (LTL.Formula.always (.atom ())) := by
  rw [LTL.Formula.satisfies_always]
  constructor
  · intro h i
    simpa [LTL.suffix_apply, Nat.add_comm] using h (t + i) (Nat.le_add_right t i)
  · intro h u hu
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hu
    simpa [LTL.suffix_apply, Nat.add_comm] using h i

/-- Bridge connecting `next P t` to `LTL.Formula.next` in `PaperLib.Logic.Temporal.Syntax`. -/
theorem next_iff_ltl_satisfies (P : ℕ → Prop) (t : ℕ) :
    next P t ↔
      LTL.Formula.Satisfies (fun n (_ : Unit) ↦ P n) (LTL.suffix id t)
        (LTL.Formula.next (.atom ())) := by
  rw [LTL.Formula.satisfies_next]
  simp [next, LTL.suffix_apply]

/-- Bridge connecting `Globally P` to `LTL.Formula.always` at trace origin `0`. -/
theorem globally_iff_ltl_satisfies (P : ℕ → Prop) :
    Globally P ↔
      LTL.Formula.Satisfies (fun n (_ : Unit) ↦ P n) id (LTL.Formula.always (.atom ())) := by
  rw [LTL.Formula.satisfies_always]
  simp [Globally]

/-- Reflexivity law of $\Box$: $\Box P$ at time $t$ implies $P$ at time $t$. -/
theorem always_imp_self {P : ℕ → Prop} {t : ℕ} (h : always P t) : P t :=
  h t le_rfl

/-- Progression law of $\Box$: $\Box P$ at time $t$ implies $\bigcirc (\Box P)$ at time $t$. -/
theorem always_imp_next {P : ℕ → Prop} {t : ℕ} (h : always P t) :
    next (always P) t :=
  fun u hu ↦ h u (Nat.le_of_succ_le hu)

/-- Idempotence law of $\Box$: $\Box (\Box P)$ is equivalent to $\Box P$ at any time $t$. -/
theorem always_always_iff {P : ℕ → Prop} {t : ℕ} :
    always (always P) t ↔ always P t :=
  ⟨fun h u hu ↦ h u hu u le_rfl, fun h _ hu v hv ↦ h v (le_trans hu hv)⟩

/-- Global validity `Globally P` is equivalent to `always P 0`. -/
theorem globally_iff_always_zero {P : ℕ → Prop} :
    Globally P ↔ always P 0 :=
  ⟨fun h u _ ↦ h u, fun h t ↦ h t (Nat.zero_le t)⟩

/-- Global validity `Globally P` is equivalent to `always P t` holding at every time $t$. -/
theorem globally_iff_forall_always {P : ℕ → Prop} :
    Globally P ↔ ∀ t : ℕ, always P t :=
  ⟨fun h _ u _ ↦ h u, fun h t ↦ h t t le_rfl⟩

/-- Induction principle for LTL invariants: if $P(0)$ holds and $\Box (P \to \bigcirc P)$ holds
globally, then $\Box P$ holds globally. -/
theorem globally_of_zero_of_imp_next {P : ℕ → Prop} (h0 : P 0)
    (hstep : Globally (fun t ↦ P t → next P t)) : Globally P := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => exact hstep t ih

/-! ### Definition 1: Ownership Relation and Active Pairs -/

/-- The set of agent-asset pairs $(a, \alpha) \in Agent \times Asset$ standing in the ownership
relation `Owns a α t` at time $t$ (Definition 1). -/
def ownedPairs (Owns : Agent → Asset → ℕ → Prop) (t : ℕ) : Set (Agent × Asset) :=
  {p : Agent × Asset | Owns p.1 p.2 t}

/-- Definitional expansion of `ownedPairs`. -/
theorem ownedPairs_def (Owns : Agent → Asset → ℕ → Prop) (t : ℕ) :
    ownedPairs Owns t = {p : Agent × Asset | Owns p.1 p.2 t} := by
  unfold ownedPairs
  rfl

/-- Membership characterization for `ownedPairs`. -/
@[simp]
theorem mem_ownedPairs_iff {Owns : Agent → Asset → ℕ → Prop} {t : ℕ} {p : Agent × Asset} :
    p ∈ ownedPairs Owns t ↔ Owns p.1 p.2 t := Iff.rfl

/-- The set of assets $\{\alpha \in Asset \mid Owns(a, \alpha, t)\}$ owned by an individual agent
$a$ at time $t$. -/
def agentAssets (Owns : Agent → Asset → ℕ → Prop) (a : Agent) (t : ℕ) : Set Asset :=
  {α : Asset | Owns a α t}

/-- Definitional expansion of `agentAssets`. -/
theorem agentAssets_def (Owns : Agent → Asset → ℕ → Prop) (a : Agent) (t : ℕ) :
    agentAssets Owns a t = {α : Asset | Owns a α t} := by
  unfold agentAssets
  rfl

/-- Membership characterization for `agentAssets`. -/
@[simp]
theorem mem_agentAssets_iff {Owns : Agent → Asset → ℕ → Prop} {a : Agent} {t : ℕ} {α : Asset} :
    α ∈ agentAssets Owns a t ↔ Owns a α t := Iff.rfl

/-! ### Subsection 2.1: Laws (1)–(6) of Ownership -/

/-- Law (1) of Ownership: each existing asset has at least one owner at
any time, $\Box (\forall \alpha \in Asset_{\exists},\, \exists a \in Agent,\, Owns(a, \alpha))$. -/
def HasAtLeastOneOwner (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) : Prop :=
  ∀ t : ℕ, ∀ α ∈ existingAssets t, ∃ a : Agent, Owns a α t

/-- Definitional expansion of `HasAtLeastOneOwner`. -/
theorem hasAtLeastOneOwner_def (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) :
    HasAtLeastOneOwner existingAssets Owns =
      (∀ t : ℕ, ∀ α ∈ existingAssets t, ∃ a : Agent, Owns a α t) := by
  unfold HasAtLeastOneOwner
  rfl

/-- Unfolding characterization of `HasAtLeastOneOwner`. -/
@[simp]
theorem hasAtLeastOneOwner_iff {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} :
    HasAtLeastOneOwner existingAssets Owns ↔
      ∀ t : ℕ, ∀ α ∈ existingAssets t, ∃ a : Agent, Owns a α t := Iff.rfl

/-- LTL $\Box$-formulation of Law (1). -/
theorem hasAtLeastOneOwner_iff_always {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} :
    HasAtLeastOneOwner existingAssets Owns ↔
      always (fun t ↦ ∀ α ∈ existingAssets t, ∃ a : Agent, Owns a α t) 0 := by
  rw [hasAtLeastOneOwner_iff, ← globally_iff, globally_iff_always_zero]

/-- Law (2) of Ownership: at any time, each existing asset has at most one
owner, $\Box (\forall \alpha \in Asset_{\exists},\, \forall a, a' \in Agent,\,
(Owns(a, \alpha) \land Owns(a', \alpha)) \implies a = a')$. -/
def HasAtMostOneOwner (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) : Prop :=
  ∀ t : ℕ, ∀ α ∈ existingAssets t, ∀ a a' : Agent, Owns a α t → Owns a' α t → a = a'

/-- Definitional expansion of `HasAtMostOneOwner`. -/
theorem hasAtMostOneOwner_def (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) :
    HasAtMostOneOwner existingAssets Owns =
      (∀ t : ℕ, ∀ α ∈ existingAssets t, ∀ a a' : Agent,
        Owns a α t → Owns a' α t → a = a') := by
  unfold HasAtMostOneOwner
  rfl

/-- Unfolding characterization of `HasAtMostOneOwner`. -/
@[simp]
theorem hasAtMostOneOwner_iff {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} :
    HasAtMostOneOwner existingAssets Owns ↔
      ∀ t : ℕ, ∀ α ∈ existingAssets t, ∀ a a' : Agent, Owns a α t → Owns a' α t → a = a' :=
  Iff.rfl

/-- Law (3) of Ownership: a non-existing asset does not have an owner at any
time, $\Box (\forall \alpha \in Asset \setminus Asset_{\exists},\,
\neg \exists a \in Agent,\, Owns(a, \alpha))$. -/
def NonExistingHasNoOwner (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) : Prop :=
  ∀ t : ℕ, ∀ α : Asset, α ∉ existingAssets t → ¬ ∃ a : Agent, Owns a α t

/-- Definitional expansion of `NonExistingHasNoOwner`. -/
theorem nonExistingHasNoOwner_def (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) :
    NonExistingHasNoOwner existingAssets Owns =
      (∀ t : ℕ, ∀ α : Asset, α ∉ existingAssets t → ¬ ∃ a : Agent, Owns a α t) := by
  unfold NonExistingHasNoOwner
  rfl

/-- Unfolding characterization of `NonExistingHasNoOwner`. -/
@[simp]
theorem nonExistingHasNoOwner_iff {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} :
    NonExistingHasNoOwner existingAssets Owns ↔
      ∀ t : ℕ, ∀ α : Asset, α ∉ existingAssets t → ¬ ∃ a : Agent, Owns a α t := Iff.rfl

/-- The fundamental ownership invariant combining Laws (1), (2), and (3). -/
def IsValidOwnership (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) : Prop :=
  HasAtLeastOneOwner existingAssets Owns ∧
    HasAtMostOneOwner existingAssets Owns ∧
    NonExistingHasNoOwner existingAssets Owns

/-- Definitional expansion of `IsValidOwnership`. -/
theorem isValidOwnership_def (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) :
    IsValidOwnership existingAssets Owns =
      (HasAtLeastOneOwner existingAssets Owns ∧
        HasAtMostOneOwner existingAssets Owns ∧
        NonExistingHasNoOwner existingAssets Owns) := by
  unfold IsValidOwnership
  rfl

/-- Unfolding characterization of `IsValidOwnership`. -/
@[simp]
theorem isValidOwnership_iff {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} :
    IsValidOwnership existingAssets Owns ↔
      HasAtLeastOneOwner existingAssets Owns ∧
        HasAtMostOneOwner existingAssets Owns ∧
        NonExistingHasNoOwner existingAssets Owns := Iff.rfl

/-- Projection of Law (1) (`HasAtLeastOneOwner`) from `IsValidOwnership`. -/
theorem IsValidOwnership.hasAtLeastOneOwner {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) :
    HasAtLeastOneOwner existingAssets Owns := h.1

/-- Projection of Law (2) (`HasAtMostOneOwner`) from `IsValidOwnership`. -/
theorem IsValidOwnership.hasAtMostOneOwner {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) :
    HasAtMostOneOwner existingAssets Owns := h.2.1

/-- Projection of Law (3) (`NonExistingHasNoOwner`) from `IsValidOwnership`. -/
theorem IsValidOwnership.nonExistingHasNoOwner {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) :
    NonExistingHasNoOwner existingAssets Owns := h.2.2

/-- Under Law (3), any owned asset at time $t$ belongs to $Asset_{\exists}(t)$. -/
theorem IsValidOwnership.owns_imp_mem_existingAssets {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns)
    {a : Agent} {α : Asset} {t : ℕ} (hOwns : Owns a α t) :
    α ∈ existingAssets t := by
  by_contra hnot
  exact h.nonExistingHasNoOwner t α hnot ⟨a, hOwns⟩

/-- Under Laws (1) and (3), an asset belongs to $Asset_{\exists}(t)$ if and only if it has an owner
at time $t$. -/
theorem IsValidOwnership.mem_existingAssets_iff {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns)
    {α : Asset} {t : ℕ} :
    α ∈ existingAssets t ↔ ∃ a : Agent, Owns a α t :=
  ⟨fun hα ↦ h.hasAtLeastOneOwner t α hα, fun ⟨_, ha⟩ ↦ h.owns_imp_mem_existingAssets ha⟩

/-- Under Laws (1) and (2), every existing asset $\alpha \in Asset_{\exists}(t)$ has a unique owner
at time $t$ (Subsection 2.1, item 2: "at most one (hence exactly one) owner"). -/
theorem IsValidOwnership.existsUnique_owner {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns)
    {t : ℕ} {α : Asset} (hα : α ∈ existingAssets t) :
    ∃! a : Agent, Owns a α t := by
  obtain ⟨a, ha⟩ := h.hasAtLeastOneOwner t α hα
  exact ⟨a, ha, fun a' ha' ↦ (h.hasAtMostOneOwner t α hα a a' ha ha').symm⟩

/-- Under Laws (2) and (3), ownership of any asset $\alpha$ at time $t$ is unique across all agents
without requiring a separate $\alpha \in Asset_{\exists}(t)$ hypothesis. -/
theorem IsValidOwnership.owner_unique {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns)
    {t : ℕ} {α : Asset} {a a' : Agent} (ha : Owns a α t) (ha' : Owns a' α t) :
    a = a' :=
  h.hasAtMostOneOwner t α (h.owns_imp_mem_existingAssets ha) a a' ha ha'

/-- Under Laws (1)–(3), projecting an active ownership pair `(a, α) ∈ ownedPairs Owns t` to its
asset component `α ∈ existingAssets t` defines a bijection between existing assets and active
ownership pairs at time $t$. -/
noncomputable def IsValidOwnership.equivOwnedPairs {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) (t : ℕ) :
    existingAssets t ≃ ownedPairs Owns t where
  toFun α := ⟨(Classical.choose (h.hasAtLeastOneOwner t α.1 α.2), α.1),
    Classical.choose_spec (h.hasAtLeastOneOwner t α.1 α.2)⟩
  invFun p := ⟨p.1.2, h.owns_imp_mem_existingAssets p.2⟩
  left_inv _ := rfl
  right_inv p := by
    ext
    · dsimp
      exact h.owner_unique
        (Classical.choose_spec (h.hasAtLeastOneOwner t p.1.2 (h.owns_imp_mem_existingAssets p.2)))
        p.2
    · rfl

/-- Under Laws (1)–(3), the extended cardinality `#Owns` (`(ownedPairs Owns t).encard`) equals the
extended cardinality of `existingAssets t` at every time $t$. -/
theorem IsValidOwnership.encard_ownedPairs_eq {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) (t : ℕ) :
    (ownedPairs Owns t).encard = (existingAssets t).encard :=
  Set.encard_congr (h.equivOwnedPairs t).symm

/-- Under Laws (1)–(3), the natural cardinality `(ownedPairs Owns t).ncard` equals
`(existingAssets t).ncard` at every time $t$. -/
theorem IsValidOwnership.ncard_ownedPairs_eq {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (h : IsValidOwnership existingAssets Owns) (t : ℕ) :
    (ownedPairs Owns t).ncard = (existingAssets t).ncard := by
  simp [Set.ncard_def, h.encard_ownedPairs_eq t]

/-- Verification of Section 2 (lines 247–250): at a given time $t$, a valid ownership relation need
not assign an asset to every agent, and not every asset need exist or be owned. -/
theorem exists_validOwnership_nontrivial_partial :
    ∃ (existingAssets : ℕ → Set Bool) (Owns : Bool → Bool → ℕ → Prop),
      IsValidOwnership existingAssets Owns ∧
      (∃ α, Owns false α 0) ∧
      (∀ α, ¬ Owns true α 0) ∧
      (∀ a, ¬ Owns a true 0) := by
  let existingAssets : ℕ → Set Bool := fun _ ↦ {false}
  let Owns : Bool → Bool → ℕ → Prop := fun a α _ ↦ a = false ∧ α = false
  refine ⟨existingAssets, Owns, ⟨?_, ?_, ?_⟩, ⟨false, rfl, rfl⟩, ?_, ?_⟩
  · intro _ α hα
    exact ⟨false, rfl, hα⟩
  · intro _ _ _ a a' ha ha'
    exact ha.1.trans ha'.1.symm
  · intro _ α hα ⟨_, ha⟩
    exact hα ha.2
  · intro α ⟨h, _⟩
    exact Bool.false_ne_true h.symm
  · intro _ ⟨_, h⟩
    exact Bool.false_ne_true h.symm

/-- Law (4) of Ownership: $Asset_{\exists}$ increases with time,
$\Box (Asset_{\exists} \subseteq \bigcirc Asset_{\exists})$. -/
def ExistingAssetsIncreasing (existingAssets : ℕ → Set Asset) : Prop :=
  ∀ t : ℕ, existingAssets t ⊆ existingAssets (t + 1)

/-- Definitional expansion of `ExistingAssetsIncreasing`. -/
theorem existingAssetsIncreasing_def (existingAssets : ℕ → Set Asset) :
    ExistingAssetsIncreasing existingAssets =
      (∀ t : ℕ, existingAssets t ⊆ existingAssets (t + 1)) := by
  unfold ExistingAssetsIncreasing
  rfl

/-- Unfolding characterization of `ExistingAssetsIncreasing`. -/
@[simp]
theorem existingAssetsIncreasing_iff {existingAssets : ℕ → Set Asset} :
    ExistingAssetsIncreasing existingAssets ↔
      ∀ t : ℕ, existingAssets t ⊆ existingAssets (t + 1) := Iff.rfl

/-- Law (4) (`ExistingAssetsIncreasing`) is equivalent to monotonicity of
`existingAssets : ℕ → Set Asset`. -/
theorem existingAssetsIncreasing_iff_monotone {existingAssets : ℕ → Set Asset} :
    ExistingAssetsIncreasing existingAssets ↔ Monotone existingAssets :=
  ⟨monotone_nat_of_le_succ, fun h t ↦ h (Nat.le_succ t)⟩

/-- Law (5) of Ownership: the size of $Owns$ increases with time,
$\Box (\# Owns \le \bigcirc \# Owns)$. -/
def OwnedPairsCardIncreasing (Owns : Agent → Asset → ℕ → Prop) : Prop :=
  ∀ t : ℕ, (ownedPairs Owns t).encard ≤ (ownedPairs Owns (t + 1)).encard

/-- Definitional expansion of `OwnedPairsCardIncreasing`. -/
theorem ownedPairsCardIncreasing_def (Owns : Agent → Asset → ℕ → Prop) :
    OwnedPairsCardIncreasing Owns =
      (∀ t : ℕ, (ownedPairs Owns t).encard ≤ (ownedPairs Owns (t + 1)).encard) := by
  unfold OwnedPairsCardIncreasing
  rfl

/-- Unfolding characterization of `OwnedPairsCardIncreasing`. -/
@[simp]
theorem ownedPairsCardIncreasing_iff {Owns : Agent → Asset → ℕ → Prop} :
    OwnedPairsCardIncreasing Owns ↔
      ∀ t : ℕ, (ownedPairs Owns t).encard ≤ (ownedPairs Owns (t + 1)).encard := Iff.rfl

/-- Subsection 2.1, Law (5) derivation: as a consequence of Laws (1)–(4), the
cardinality `#Owns` increases with time. -/
theorem IsValidOwnership.ownedPairsCardIncreasing_of_existingAssetsIncreasing
    {existingAssets : ℕ → Set Asset} {Owns : Agent → Asset → ℕ → Prop}
    (hValid : IsValidOwnership existingAssets Owns)
    (hInc : ExistingAssetsIncreasing existingAssets) :
    OwnedPairsCardIncreasing Owns := by
  intro t
  rw [hValid.encard_ownedPairs_eq t, hValid.encard_ownedPairs_eq (t + 1)]
  exact Set.encard_le_encard (hInc t)

/-- Finite-cardinality version of Law (5): under Laws (1)–(4), whenever
`existingAssets (t + 1)` is finite, `(ownedPairs Owns t).ncard ≤ (ownedPairs Owns (t + 1)).ncard`.
-/
theorem IsValidOwnership.ncard_ownedPairs_le_next
    {existingAssets : ℕ → Set Asset} {Owns : Agent → Asset → ℕ → Prop}
    (hValid : IsValidOwnership existingAssets Owns)
    (hInc : ExistingAssetsIncreasing existingAssets) {t : ℕ}
    (hFin : (existingAssets (t + 1)).Finite) :
    (ownedPairs Owns t).ncard ≤ (ownedPairs Owns (t + 1)).ncard := by
  rw [hValid.ncard_ownedPairs_eq t, hValid.ncard_ownedPairs_eq (t + 1)]
  exact Set.ncard_le_ncard (hInc t) hFin

/-- Verification of the parenthetical observation in Law (5) (Subsection 2.1, lines 351–353):
there exists a valid ownership system satisfying Laws (1)–(5) in which total ownership size `#Owns`
increases from time $0$ to time $1$, while the number of assets owned by a specific agent strictly
decreases. -/
theorem exists_validOwnership_agentAssets_card_strict_decrease :
    ∃ (existingAssets : ℕ → Set Bool) (Owns : Bool → Bool → ℕ → Prop),
      IsValidOwnership existingAssets Owns ∧
      ExistingAssetsIncreasing existingAssets ∧
      OwnedPairsCardIncreasing Owns ∧
      (ownedPairs Owns 0).ncard < (ownedPairs Owns 1).ncard ∧
      (agentAssets Owns false 1).ncard < (agentAssets Owns false 0).ncard := by
  let existingAssets : ℕ → Set Bool := fun t ↦ if t = 0 then {false} else Set.univ
  let Owns : Bool → Bool → ℕ → Prop :=
    fun a α t ↦ if t = 0 then a = false ∧ α = false else a = true
  have hValid : IsValidOwnership existingAssets Owns := by
    refine ⟨fun t α hα ↦ ?_, fun t α _ a a' ha ha' ↦ ?_, fun t α hα ⟨a, ha⟩ ↦ hα ?_⟩
    · by_cases ht : t = 0
      · subst ht
        change α = false at hα
        exact ⟨false, by simp [Owns, hα]⟩
      · exact ⟨true, by simp [Owns, ht]⟩
    · by_cases ht : t = 0
      · subst ht
        simp only [Owns, ↓reduceIte] at ha ha'
        exact ha.1.trans ha'.1.symm
      · simp only [Owns, ht, ↓reduceIte] at ha ha'
        exact ha.trans ha'.symm
    · by_cases ht : t = 0
      · subst ht
        simp only [Owns, ↓reduceIte] at ha
        change α = false
        exact ha.2
      · simp only [existingAssets, ht, ↓reduceIte]
        exact Set.mem_univ α
  have hInc : ExistingAssetsIncreasing existingAssets := by
    intro t α _
    simp [existingAssets]
  refine ⟨existingAssets, Owns, hValid, hInc,
    hValid.ownedPairsCardIncreasing_of_existingAssetsIncreasing hInc, ?_, ?_⟩
  · rw [hValid.ncard_ownedPairs_eq 0, hValid.ncard_ownedPairs_eq 1]
    have h0 : existingAssets 0 = {false} := rfl
    have h1 : existingAssets 1 = ({false, true} : Set Bool) := by
      ext b
      cases b <;> simp [existingAssets]
    rw [h0, h1, Set.ncard_singleton, Set.ncard_pair Bool.false_ne_true]
    omega
  · have hA0 : agentAssets Owns false 0 = {false} := by
      ext b
      cases b <;> simp [agentAssets, Owns]
    have hA1 : agentAssets Owns false 1 = ∅ := by
      ext b
      simp [agentAssets, Owns]
    rw [hA0, hA1, Set.ncard_singleton, Set.ncard_empty]
    omega

/-- Law (6) of Ownership: for any asset $\alpha$, the chronological list of its
past owners grows by prefix extension over time,
$\Box (\mathrm{ownerHistory}(\alpha) \text{ prefixes } \bigcirc \mathrm{ownerHistory}(\alpha))$. -/
def OwnerHistoryPrefixIncreasing (ownerHistory : Asset → ℕ → List Agent) : Prop :=
  ∀ t : ℕ, ∀ α : Asset, ownerHistory α t <+: ownerHistory α (t + 1)

/-- Definitional expansion of `OwnerHistoryPrefixIncreasing`. -/
theorem ownerHistoryPrefixIncreasing_def (ownerHistory : Asset → ℕ → List Agent) :
    OwnerHistoryPrefixIncreasing ownerHistory =
      (∀ t : ℕ, ∀ α : Asset, ownerHistory α t <+: ownerHistory α (t + 1)) := by
  unfold OwnerHistoryPrefixIncreasing
  rfl

/-- Unfolding characterization of `OwnerHistoryPrefixIncreasing`. -/
@[simp]
theorem ownerHistoryPrefixIncreasing_iff {ownerHistory : Asset → ℕ → List Agent} :
    OwnerHistoryPrefixIncreasing ownerHistory ↔
      ∀ t : ℕ, ∀ α : Asset, ownerHistory α t <+: ownerHistory α (t + 1) := Iff.rfl

/-- Multi-step prefix monotonicity from Law (6): if $u \le t$, then the owner history at time $u$
is a prefix of the owner history at time $t$. -/
theorem OwnerHistoryPrefixIncreasing.isPrefix_of_le
    {ownerHistory : Asset → ℕ → List Agent} (h : OwnerHistoryPrefixIncreasing ownerHistory)
    {u t : ℕ} (hut : u ≤ t) (α : Asset) :
    ownerHistory α u <+: ownerHistory α t := by
  induction hut with
  | refl => exact List.prefix_rfl
  | @step m _ ih => exact ih.trans (h m α)

/-- Under Law (6), the number of past ownership events `(ownerHistory α t).length` for any asset
$\alpha$ is monotone in $t$. -/
theorem OwnerHistoryPrefixIncreasing.length_le_of_le
    {ownerHistory : Asset → ℕ → List Agent} (h : OwnerHistoryPrefixIncreasing ownerHistory)
    {u t : ℕ} (hut : u ≤ t) (α : Asset) :
    (ownerHistory α u).length ≤ (ownerHistory α t).length :=
  (h.isPrefix_of_le hut α).length_le

/-- Consistency predicate linking an owner-history function `ownerHistory : Asset → ℕ → List Agent`
to `(existingAssets, Owns)`: non-existing assets have empty history `[]`, while every existing
asset records its current owner `Owns a α t` as the most recent entry `.getLast? = some a`. -/
def IsOwnerHistoryFor (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) (ownerHistory : Asset → ℕ → List Agent) : Prop :=
  ∀ (t : ℕ) (α : Asset),
    (ownerHistory α t = [] ↔ α ∉ existingAssets t) ∧
    (∀ a : Agent, (ownerHistory α t).getLast? = some a ↔ Owns a α t)

/-- Definitional expansion of `IsOwnerHistoryFor`. -/
theorem isOwnerHistoryFor_def (existingAssets : ℕ → Set Asset)
    (Owns : Agent → Asset → ℕ → Prop) (ownerHistory : Asset → ℕ → List Agent) :
    IsOwnerHistoryFor existingAssets Owns ownerHistory =
      (∀ (t : ℕ) (α : Asset),
        (ownerHistory α t = [] ↔ α ∉ existingAssets t) ∧
        (∀ a : Agent, (ownerHistory α t).getLast? = some a ↔ Owns a α t)) := by
  unfold IsOwnerHistoryFor
  rfl

private noncomputable def canonicalOwnerOf {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns)
    (t : ℕ) (α : Asset) (hα : α ∈ existingAssets t) : Agent :=
  Classical.choose (hValid.hasAtLeastOneOwner t α hα)

private theorem canonicalOwnerOf_spec {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns)
    {t : ℕ} {α : Asset} (hα : α ∈ existingAssets t) :
    Owns (canonicalOwnerOf hValid t α hα) α t :=
  Classical.choose_spec (hValid.hasAtLeastOneOwner t α hα)

/-- Canonical chronological owner history `[a : Agent | Owns(a, α)]` induced by an ownership
system `(existingAssets, Owns)` satisfying Laws (1)–(3): initializes `[owner]` when $\alpha$ first
exists and appends `cur` whenever the unique owner changes at time $t + 1$. -/
noncomputable def canonicalOwnerHistory {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns)
    (α : Asset) : ℕ → List Agent
  | 0 => by
    classical
    exact if h : α ∈ existingAssets 0 then [canonicalOwnerOf hValid 0 α h] else []
  | t + 1 => by
    classical
    exact if h : α ∈ existingAssets (t + 1) then
      let prev := canonicalOwnerHistory hValid α t
      let cur := canonicalOwnerOf hValid (t + 1) α h
      if prev.getLast? = some cur then prev else prev ++ [cur]
    else
      []

private theorem canonicalOwnerHistory_getLast? {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns)
    (α : Asset) (t : ℕ) :
    (∀ h : α ∈ existingAssets t,
      (canonicalOwnerHistory hValid α t).getLast? = some (canonicalOwnerOf hValid t α h)) ∧
    (α ∉ existingAssets t → canonicalOwnerHistory hValid α t = []) := by
  classical
  cases t with
  | zero =>
    constructor
    · intro h
      simp [canonicalOwnerHistory, h]
    · intro h
      simp [canonicalOwnerHistory, h]
  | succ t =>
    constructor
    · intro h
      simp only [canonicalOwnerHistory, h, ↓reduceDIte]
      split_ifs with hPrev
      · exact hPrev
      · simp
    · intro h
      simp [canonicalOwnerHistory, h]

/-- `canonicalOwnerHistory` faithfully represents `(existingAssets, Owns)` (`IsOwnerHistoryFor`)
whenever `IsValidOwnership` holds. -/
theorem isOwnerHistoryFor_canonicalOwnerHistory {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns) :
    IsOwnerHistoryFor existingAssets Owns (canonicalOwnerHistory hValid) := by
  intro t α
  obtain ⟨hIn, hOut⟩ := canonicalOwnerHistory_getLast? hValid α t
  constructor
  · constructor
    · intro hNil hMem
      have hLast := hIn hMem
      simp [hNil] at hLast
    · exact hOut
  · intro a
    constructor
    · intro hLast
      by_cases hMem : α ∈ existingAssets t
      · have hEq : canonicalOwnerOf hValid t α hMem = a :=
          Option.some.inj ((hIn hMem).symm.trans hLast)
        rw [← hEq]
        exact canonicalOwnerOf_spec hValid hMem
      · simp [hOut hMem] at hLast
    · intro hOwns
      have hMem := hValid.owns_imp_mem_existingAssets hOwns
      have hEq : canonicalOwnerOf hValid t α hMem = a :=
        hValid.owner_unique (canonicalOwnerOf_spec hValid hMem) hOwns
      rw [hIn hMem, hEq]

/-- Derivation of Law (6) from Laws (1)–(4): the canonical chronological
owner history `canonicalOwnerHistory` grows by prefix extension over time. -/
theorem ownerHistoryPrefixIncreasing_canonicalOwnerHistory {existingAssets : ℕ → Set Asset}
    {Owns : Agent → Asset → ℕ → Prop} (hValid : IsValidOwnership existingAssets Owns)
    (hInc : ExistingAssetsIncreasing existingAssets) :
    OwnerHistoryPrefixIncreasing (canonicalOwnerHistory hValid) := by
  classical
  intro t α
  by_cases hMem : α ∈ existingAssets t
  · have hNext : α ∈ existingAssets (t + 1) := hInc t hMem
    simp only [canonicalOwnerHistory, hNext, ↓reduceDIte]
    split_ifs
    · exact List.prefix_rfl
    · exact List.prefix_append _ _
  · rw [(isOwnerHistoryFor_canonicalOwnerHistory hValid t α).1.mpr hMem]
    exact List.nil_prefix

/-- Verification of the parenthetical commission remark in Law (6) (Subsection 2.1, lines 361–362):
when a nonnegative commission schedule `commission` is paid on each transfer event in the tail of an
asset's owner history, prefix growth `l₁ <+: l₂` guarantees monotone growth of the originator's
cumulative earned commission. -/
theorem sum_royalties_le_of_isPrefix {α : Type*} (commission : α → ℕ)
    {l₁ l₂ : List α} (hPre : l₁ <+: l₂) :
    ((l₁.drop 1).map commission).sum ≤ ((l₂.drop 1).map commission).sum := by
  obtain ⟨sfx, rfl⟩ := hPre
  cases l₁ with
  | nil => simp
  | cons hd tl => simp

/-! ### Group Ownership Extension (Section 2, lines 283–297) -/

/-- The carrier $\mathcal{P}^+(Agent)$ of nonempty sets of agents, modeling group ownership as
parallel composition of the members of a nonempty set $S \subseteq Agent$ (Section 2,
lines 283–289). -/
abbrev GroupAgent (Agent : Type u) : Type u :=
  {S : Set Agent // S.Nonempty}

/-- Given a total group-ownership assignment `ownersAt : Asset → ℕ → Set Agent` where $\emptyset$
represents the owner set of a non-existing asset (Section 2, lines 295–297), the induced set of
existing assets at time $t$ consists of those assets whose owner set is nonempty. -/
def groupExistingAssets (ownersAt : Asset → ℕ → Set Agent) (t : ℕ) : Set Asset :=
  {α : Asset | (ownersAt α t).Nonempty}

/-- Definitional expansion of `groupExistingAssets`. -/
theorem groupExistingAssets_def (ownersAt : Asset → ℕ → Set Agent) (t : ℕ) :
    groupExistingAssets ownersAt t = {α : Asset | (ownersAt α t).Nonempty} := by
  unfold groupExistingAssets
  rfl

/-- Membership characterization for `groupExistingAssets`. -/
@[simp]
theorem mem_groupExistingAssets_iff {ownersAt : Asset → ℕ → Set Agent} {t : ℕ} {α : Asset} :
    α ∈ groupExistingAssets ownersAt t ↔ (ownersAt α t).Nonempty := Iff.rfl

/-- Group ownership predicate on `GroupAgent Agent` induced by a total owner-set map
`ownersAt : Asset → ℕ → Set Agent`. -/
def groupOwns (ownersAt : Asset → ℕ → Set Agent) (S : GroupAgent Agent) (α : Asset)
    (t : ℕ) : Prop :=
  ownersAt α t = S.1

/-- Definitional expansion of `groupOwns`. -/
theorem groupOwns_def (ownersAt : Asset → ℕ → Set Agent) (S : GroupAgent Agent) (α : Asset)
    (t : ℕ) :
    groupOwns ownersAt S α t = (ownersAt α t = S.1) := by
  unfold groupOwns
  rfl

/-- Unfolding characterization of `groupOwns`. -/
@[simp]
theorem groupOwns_iff {ownersAt : Asset → ℕ → Set Agent} {S : GroupAgent Agent} {α : Asset}
    {t : ℕ} :
    groupOwns ownersAt S α t ↔ ownersAt α t = S.1 := Iff.rfl

/-- Section 2 (lines 289–297): replacing individual agents by nonempty sets of agents
(`GroupAgent Agent`) and assigning $\emptyset$ to non-existing assets automatically satisfies the
fundamental ownership laws (1)–(3) (`IsValidOwnership`), obviating the need for a separate
$Asset_{\exists}$ specification. -/
theorem isValidOwnership_groupOwns (ownersAt : Asset → ℕ → Set Agent) :
    IsValidOwnership (groupExistingAssets ownersAt) (groupOwns ownersAt) := by
  refine ⟨fun t α hα ↦ ⟨⟨ownersAt α t, hα⟩, rfl⟩,
    fun t α _ S S' hS hS' ↦ Subtype.ext (hS.symm.trans hS'),
    fun t α hα ⟨S, hS⟩ ↦ hα ?_⟩
  rw [mem_groupExistingAssets_iff, hS]
  exact S.2

/-- In the group-ownership representation, an asset $\alpha$ is non-existing at time $t$ if and
only if its assigned owner set `ownersAt α t` is empty (Section 2, lines 295–297). -/
theorem not_mem_groupExistingAssets_iff_eq_empty {ownersAt : Asset → ℕ → Set Agent}
    {t : ℕ} {α : Asset} :
    α ∉ groupExistingAssets ownersAt t ↔ ownersAt α t = ∅ :=
  Set.not_nonempty_iff_eq_empty

/-- Group-ownership condition for Law (4): once an asset has a nonempty group
of owners `(ownersAt α t).Nonempty`, it continues to have a nonempty group of owners at $t + 1$. -/
def GroupOwnersIncreasing (ownersAt : Asset → ℕ → Set Agent) : Prop :=
  ∀ t : ℕ, ∀ α : Asset, (ownersAt α t).Nonempty → (ownersAt α (t + 1)).Nonempty

/-- Law (4) extends to group ownership under `GroupOwnersIncreasing`. -/
theorem existingAssetsIncreasing_groupOwns {ownersAt : Asset → ℕ → Set Agent}
    (hInc : GroupOwnersIncreasing ownersAt) :
    ExistingAssetsIncreasing (groupExistingAssets ownersAt) :=
  fun t α hα ↦ hInc t α hα

/-- Law (5) extends to group ownership under `GroupOwnersIncreasing`. -/
theorem ownedPairsCardIncreasing_groupOwns {ownersAt : Asset → ℕ → Set Agent}
    (hInc : GroupOwnersIncreasing ownersAt) :
    OwnedPairsCardIncreasing (groupOwns ownersAt) :=
  (isValidOwnership_groupOwns ownersAt).ownedPairsCardIncreasing_of_existingAssetsIncreasing
    (existingAssetsIncreasing_groupOwns hInc)

/-- Law (6) extends to group ownership via the canonical group owner history.
-/
theorem ownerHistoryPrefixIncreasing_groupOwns {ownersAt : Asset → ℕ → Set Agent}
    (hInc : GroupOwnersIncreasing ownersAt) :
    OwnerHistoryPrefixIncreasing
      (canonicalOwnerHistory (isValidOwnership_groupOwns ownersAt)) :=
  ownerHistoryPrefixIncreasing_canonicalOwnerHistory
    (isValidOwnership_groupOwns ownersAt) (existingAssetsIncreasing_groupOwns hInc)

end Papers.arxiv_2310_14600
