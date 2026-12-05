module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boaz Tsaban, "Selection principles and
   proofs from the Book", arXiv:2301.13158, https://arxiv.org/abs/2301.13158v1, DOI:
   https://doi.org/10.4153/S0008439523000905. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.SelectionPrinciples.Covers
public import PaperLib.Topology.SelectionPrinciples.Basic
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Topology.Compactness.Lindelof

import Mathlib.Data.Nat.Pairing

/-!
# Slalom Localization, $\mathrm{add}(\mathcal{N})$, and Carlson's General Additivity Theorem

First half of Section 5 (`\label{sec:add}`, *The additivity of Rothberger's property*) of Boaz
Tsaban, *"Selection principles and proofs from the Book"* (`arXiv:2301.13158`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsSlalomLocalized`, `IsSlalomLocalized.of_countable`, `not_isSlalomLocalized_univ`, `addNull`,
  `addNull_eq_sInf_card_le_nat`, `aleph_one_le_addNull`, `isSlalomLocalized_of_card_lt_addNull`:
  slalom localization in $\mathbb{N}^{\mathbb{N}}$ (with 1-indexed bound $|S(n)| \le n + 1$),
  Bartoszyński's characterization of $\mathrm{add}(\mathcal{N})$, and $\aleph_1 \le
  \mathrm{add}(\mathcal{N})$.
- `subspaceAdditivity`, `propertyAdditivity`, `lindelofPropertyAdditivity`: additivity cardinals
  for general and Lindelöf topological properties.
- `openCovers`, `HasCardLeNatSelection`, `HasSingleSelection.hasCardLeNatSelection`,
  `hasCardLeNatSelection_openCovers_iff_hasSingleSelection`,
  `hasCardLeNatSelection_properOpenCovers_iff_hasSingleSelection`: unrestricted open covers
  $\mathcal{O}_{\mathrm{all}}(X)$, $\mathsf{S}_n(\mathcal{A}, \mathcal{B})$, and Lemma 5.2.
- `HasSingleSelection.exists_seq_frequently_mem`: Lemma 5.3 (`Folklore`).
- `hasSingleSelection_openCovers_of_iUnion_lt_addNull`,
  `hasSingleSelection_properOpenCovers_of_iUnion_lt_addNull`,
  `hasSingleSelection_coverType_of_iUnion_lt_addNull`: Theorem 5.4 in
  both fixed-family and cover-type formulations.
-/

public section

namespace Papers.arxiv_2301_13158

universe u

open Filter Set
open scoped Cardinal Topology

/-! ### Slalom localization, $\mathrm{add}(\mathcal{N})$, and additivity cardinals -/

section SlalomAndAdditivity

/-- A family $F \subseteq \mathbb{N}^{\mathbb{N}}$ is **slalom-localized** if there exists a
slalom $S : \mathbb{N} \to [\mathbb{N}]^{<\infty}$ with $|S(n)| \le n + 1$ for all $n$ (matching
1-indexed $|S(n)| \le n$ for $n \ge 1$) such that every $f \in F$ satisfies $f(n) \in S(n)$ for
all but finitely many $n$. -/
def IsSlalomLocalized (F : Set (ℕ → ℕ)) : Prop :=
  ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n + 1) ∧ ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n

/-- Definitional equality unfolding `IsSlalomLocalized`. -/
theorem isSlalomLocalized_def (F : Set (ℕ → ℕ)) :
    IsSlalomLocalized F =
      (∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n + 1) ∧ ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n) := by
  rfl

/-- Defining equivalence for `IsSlalomLocalized`. -/
@[simp, grind =]
theorem isSlalomLocalized_iff {F : Set (ℕ → ℕ)} :
    IsSlalomLocalized F ↔
      ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n + 1) ∧ ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n := by
  rfl

/-- Downward monotonicity of slalom localization. -/
theorem IsSlalomLocalized.mono {F G : Set (ℕ → ℕ)} (hG : IsSlalomLocalized G) (hFG : F ⊆ G) :
    IsSlalomLocalized F := by
  obtain ⟨S, hcard, hevt⟩ := hG
  exact ⟨S, hcard, fun f hf ↦ hevt f (hFG hf)⟩

/-- The empty family in $\mathbb{N}^{\mathbb{N}}$ is slalom-localized. -/
theorem isSlalomLocalized_empty : IsSlalomLocalized (∅ : Set (ℕ → ℕ)) :=
  ⟨fun _ ↦ ∅, fun _ ↦ Nat.zero_le _, fun _ h ↦ False.elim h⟩

/-- Every countable family in $\mathbb{N}^{\mathbb{N}}$ is slalom-localized. -/
theorem IsSlalomLocalized.of_countable {F : Set (ℕ → ℕ)} (hF : F.Countable) :
    IsSlalomLocalized F := by
  classical
  by_cases hne : F.Nonempty
  · obtain ⟨g, hg⟩ := hF.exists_eq_range hne
    refine ⟨fun n ↦ (Finset.range (n + 1)).image (fun k ↦ g k n), fun n ↦ ?_, fun f hf ↦ ?_⟩
    · exact (Finset.card_image_le).trans (by rw [Finset.card_range])
    · obtain ⟨k, rfl⟩ := hg ▸ hf
      exact eventually_atTop.mpr ⟨k, fun n hn ↦
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact hne ▸ isSlalomLocalized_empty

/-- Shift equivalence relating `IsSlalomLocalized` ($|S(n)| \le n + 1$) and the bound
$|S(n)| \le n$ on $0$-indexed $\mathbb{N}$. -/
theorem isSlalomLocalized_shift_iff {F : Set (ℕ → ℕ)} :
    IsSlalomLocalized ((fun f n ↦ f (n + 1)) '' F) ↔
      ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n) ∧ ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n := by
  constructor
  · rintro ⟨S', hcard', hevt'⟩
    let S : ℕ → Finset ℕ := fun n ↦ match n with
      | 0 => ∅
      | k + 1 => S' k
    refine ⟨S, fun n ↦ ?_, fun f hf ↦ ?_⟩
    · cases n with
      | zero => simp [S]
      | succ k => exact hcard' k
    · obtain ⟨K, hK⟩ := eventually_atTop.mp (hevt' (fun n ↦ f (n + 1)) ⟨f, hf, rfl⟩)
      refine eventually_atTop.mpr ⟨K + 1, fun n hn ↦ ?_⟩
      cases n with
      | zero => omega
      | succ k => exact hK k (Nat.succ_le_succ_iff.mp hn)
  · rintro ⟨S, hcard, hevt⟩
    refine ⟨fun n ↦ S (n + 1), fun n ↦ hcard (n + 1), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hevt f hf)
    exact eventually_atTop.mpr ⟨K, fun n hn ↦ hK (n + 1) (Nat.le_succ_of_le hn)⟩

/-- The full Baire space $\mathbb{N}^{\mathbb{N}}$ is not slalom-localized. -/
theorem not_isSlalomLocalized_univ : ¬ IsSlalomLocalized (univ : Set (ℕ → ℕ)) := by
  rintro ⟨S, hcard, hevt⟩
  have hdiag : ∀ n : ℕ, ∃ m : ℕ, m ∉ S n := fun n ↦ by
    have hlt : (S n).card < (Finset.range (n + 2)).card := by
      rw [Finset.card_range]; exact Nat.lt_succ_of_le (hcard n)
    obtain ⟨m, _, hmS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨m, hmS⟩
  choose f hf using hdiag
  obtain ⟨n, hn⟩ := (hevt f (mem_univ f)).exists
  exact hf n hn

/-- Bartoszyński's characterization of $\mathrm{add}(\mathcal{N})$: the minimal cardinality of
a family $F \subseteq \mathbb{N}^{\mathbb{N}}$ that is not slalom-localized. -/
noncomputable def addNull : Cardinal.{0} :=
  sInf { #F | (F : Set (ℕ → ℕ)) (_ : ¬ IsSlalomLocalized F) }

/-- Definitional equality unfolding `addNull`. -/
theorem addNull_def :
    addNull = sInf { #F | (F : Set (ℕ → ℕ)) (_ : ¬ IsSlalomLocalized F) } := by
  rfl

/-- `addNull` coincides with the infimum using the $0$-indexed bound $|S(n)| \le n$. -/
theorem addNull_eq_sInf_card_le_nat :
    addNull = sInf { #F | (F : Set (ℕ → ℕ))
      (_ : ¬ ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n) ∧
        ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n) } := by
  let S₀ : Set Cardinal.{0} :=
    { #F | (F : Set (ℕ → ℕ))
      (_ : ¬ ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n) ∧
        ∀ f ∈ F, ∀ᶠ n in atTop, f n ∈ S n) }
  have hnot₀_univ : ¬ ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n) ∧
      ∀ f ∈ (univ : Set (ℕ → ℕ)), ∀ᶠ n in atTop, f n ∈ S n := fun ⟨S, hcard, hevt⟩ ↦
    not_isSlalomLocalized_univ ⟨S, fun n ↦ Nat.le_succ_of_le (hcard n), hevt⟩
  have hS₀_ne : S₀.Nonempty := ⟨#(univ : Set (ℕ → ℕ)), univ, hnot₀_univ, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₀_ne ?_
    rintro _ ⟨F, hF, rfl⟩
    have hnot' : ¬ IsSlalomLocalized ((fun f n ↦ f (n + 1)) '' F) := by
      rwa [isSlalomLocalized_shift_iff]
    have hle : addNull ≤ #((fun f n ↦ f (n + 1)) '' F) := by
      rw [addNull_def]
      exact csInf_le' ⟨_, hnot', rfl⟩
    exact hle.trans Cardinal.mk_image_le
  · rw [addNull_def]
    refine le_csInf ⟨#(univ : Set (ℕ → ℕ)), univ, not_isSlalomLocalized_univ, rfl⟩ ?_
    rintro _ ⟨F, hF, rfl⟩
    exact csInf_le' ⟨F, fun ⟨S, hcard, hevt⟩ ↦
      hF ⟨S, fun n ↦ Nat.le_succ_of_le (hcard n), hevt⟩, rfl⟩

/-- $\aleph_1 \le \mathrm{add}(\mathcal{N})$: every countable family in $\mathbb{N}^{\mathbb{N}}$
is slalom-localized. -/
theorem aleph_one_le_addNull : Cardinal.aleph 1 ≤ addNull := by
  rw [addNull_def]
  refine le_csInf ⟨#(univ : Set (ℕ → ℕ)), univ, not_isSlalomLocalized_univ, rfl⟩ ?_
  rintro _ ⟨F, hFnot, rfl⟩
  rw [Cardinal.aleph_one_le_iff]
  by_contra hle
  rw [not_lt, Cardinal.mk_le_aleph0_iff] at hle
  exact hFnot (IsSlalomLocalized.of_countable (Set.countable_coe_iff.mp hle))

/-- $\mathrm{add}(\mathcal{N}) \le |\mathbb{N}^{\mathbb{N}}|$. -/
theorem addNull_le_mk_nat_arrow_nat : addNull ≤ #(ℕ → ℕ) := by
  rw [addNull_def, ← Cardinal.mk_univ]
  exact csInf_le' ⟨univ, not_isSlalomLocalized_univ, rfl⟩

/-- Every indexed family in $\mathbb{N}^{\mathbb{N}}$ of cardinality strictly less than
$\mathrm{add}(\mathcal{N})$ is slalom-localized. -/
theorem isSlalomLocalized_of_card_lt_addNull {ι : Type u} (f : ι → (ℕ → ℕ))
    (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull) :
    ∃ S : ℕ → Finset ℕ, (∀ n, (S n).card ≤ n + 1) ∧ ∀ i : ι, ∀ᶠ n in atTop, f i n ∈ S n := by
  have hrange_lt : #(range f) < addNull :=
    Cardinal.lift_lt.{0, u}.mp ((Cardinal.mk_range_le_lift).trans_lt hι)
  have hloc : IsSlalomLocalized (range f) := by
    by_contra hnot
    exact not_le_of_gt hrange_lt (csInf_le' ⟨range f, hnot, rfl⟩)
  obtain ⟨S, hcard, hevt⟩ := hloc
  exact ⟨S, hcard, fun i ↦ hevt (f i) ⟨i, rfl⟩⟩

/-- The **subspace additivity** of a topological property $P$ on a space $X$: the minimal
cardinality of a family $\mathcal{F} \subseteq \mathcal{P}(X)$ covering $X$ whose members all
satisfy $P$, when $X$ itself fails $P$. -/
noncomputable def subspaceAdditivity (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop)
    (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  sInf { #ℱ | (ℱ : Set (Set X)) (_ : ⋃₀ ℱ = univ) (_ : ∀ A ∈ ℱ, P (Y := ↥A)) (_ : ¬ P (Y := X)) }

/-- Definitional equality unfolding `subspaceAdditivity`. -/
theorem subspaceAdditivity_def (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop)
    (X : Type u) [TopologicalSpace X] :
    subspaceAdditivity @P X =
      sInf { #ℱ | (ℱ : Set (Set X)) (_ : ⋃₀ ℱ = univ) (_ : ∀ A ∈ ℱ, P (Y := ↥A))
        (_ : ¬ P (Y := X)) } := by
  rfl

/-- The **property additivity** of a topological property $P$: the minimal cardinality $\kappa$ of a
family of subspaces satisfying $P$ whose union is a space failing $P$. -/
noncomputable def propertyAdditivity (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop) :
    Cardinal.{u + 1} :=
  sInf { κ : Cardinal.{u + 1} |
    ∃ (X : Type u) (_ : TopologicalSpace X) (ι : Type u) (_ : Cardinal.lift.{u + 1} #ι ≤ κ)
      (A : ι → Set X), (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) }

/-- Definitional equality unfolding `propertyAdditivity`. -/
theorem propertyAdditivity_def (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop) :
    propertyAdditivity @P =
      sInf { κ : Cardinal.{u + 1} |
        ∃ (X : Type u) (_ : TopologicalSpace X) (ι : Type u) (_ : Cardinal.lift.{u + 1} #ι ≤ κ)
          (A : ι → Set X), (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) } := by
  rfl

/-- The **Lindelöf property additivity** of a topological property $P$: the minimal cardinality
$\kappa$ of a family of subspaces satisfying $P$ whose union is a nonempty Lindelöf space failing
$P$. -/
noncomputable def lindelofPropertyAdditivity (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop) :
    Cardinal.{u + 1} :=
  sInf { κ : Cardinal.{u + 1} |
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LindelofSpace X) (_ : Nonempty X) (ι : Type u)
      (_ : Cardinal.lift.{u + 1} #ι ≤ κ) (A : ι → Set X),
      (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) }

/-- Definitional equality unfolding `lindelofPropertyAdditivity`. -/
theorem lindelofPropertyAdditivity_def (P : ∀ {Y : Type u} [TopologicalSpace Y], Prop) :
    lindelofPropertyAdditivity @P =
      sInf { κ : Cardinal.{u + 1} |
        ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LindelofSpace X) (_ : Nonempty X) (ι : Type u)
          (_ : Cardinal.lift.{u + 1} #ι ≤ κ) (A : ι → Set X),
          (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) } := by
  rfl

/-- Lower bound on `subspaceAdditivity` from `< κ`-union preservation. -/
theorem le_subspaceAdditivity_of_iUnion {P : ∀ {Y : Type u} [TopologicalSpace Y], Prop}
    {X : Type u} [TopologicalSpace X] {κ : Cardinal.{0}}
    (hnotP : ¬ P (Y := X)) (hsingle : ∀ x : X, P (Y := ↥({x} : Set X)))
    (hunion : ∀ (ι : Type u) (A : ι → Set X),
      Cardinal.lift.{0} #ι < Cardinal.lift.{u} κ → (⋃ i, A i) = univ →
        (∀ i, P (Y := ↥(A i))) → P (Y := X)) :
    Cardinal.lift.{u} κ ≤ Cardinal.lift.{0} (subspaceAdditivity @P X) := by
  let S : Set Cardinal.{u} :=
    { #ℱ | (ℱ : Set (Set X)) (_ : ⋃₀ ℱ = univ) (_ : ∀ A ∈ ℱ, P (Y := ↥A)) (_ : ¬ P (Y := X)) }
  have hSne : S.Nonempty := by
    refine ⟨#(range fun x : X ↦ ({x} : Set X)), range fun x : X ↦ ({x} : Set X), ?_, ?_, hnotP, rfl⟩
    · ext x; simp
    · rintro _ ⟨x, rfl⟩; exact hsingle x
  rw [Cardinal.lift_id', subspaceAdditivity_def]
  refine le_csInf hSne ?_
  rintro _ ⟨ℱ, hℱcov, hℱP, _, rfl⟩
  by_contra hlt
  rw [not_le] at hlt
  have hℱ_lt : Cardinal.lift.{0} #ℱ < Cardinal.lift.{u} κ := by simpa using hlt
  exact hnotP (hunion ℱ Subtype.val hℱ_lt (by simpa [sUnion_eq_iUnion] using hℱcov)
    fun A ↦ hℱP A.1 A.2)

/-- Lower bound on `propertyAdditivity` from `< κ`-union preservation and a witness space failing
$P$. -/
theorem le_propertyAdditivity_of_iUnion {P : ∀ {Y : Type u} [TopologicalSpace Y], Prop}
    {κ : Cardinal.{0}}
    (hwit : ∃ (X₀ : Type u) (_ : TopologicalSpace X₀),
      ¬ P (Y := X₀) ∧ ∀ x : X₀, P (Y := ↥({x} : Set X₀)))
    (hunion : ∀ {X : Type u} [TopologicalSpace X] (ι : Type u) (A : ι → Set X),
      Cardinal.lift.{0} #ι < Cardinal.lift.{u} κ → (⋃ i, A i) = univ →
        (∀ i, P (Y := ↥(A i))) → P (Y := X)) :
    Cardinal.lift.{u + 1} κ ≤ propertyAdditivity @P := by
  obtain ⟨X₀, instX₀, hnotP₀, hsingle₀⟩ := hwit
  let S : Set Cardinal.{u + 1} := { μ : Cardinal.{u + 1} |
    ∃ (X : Type u) (_ : TopologicalSpace X) (ι : Type u) (_ : Cardinal.lift.{u + 1} #ι ≤ μ)
      (A : ι → Set X), (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) }
  have hSne : S.Nonempty := by
    refine ⟨Cardinal.lift.{u + 1} #X₀, X₀, instX₀, X₀, le_rfl, fun x ↦ ({x} : Set X₀), ?_,
      hsingle₀, hnotP₀⟩
    ext x; simp
  rw [propertyAdditivity_def]
  refine le_csInf hSne ?_
  rintro μ ⟨X, instX, ι, hιμ, A, hAcov, hAP, hnotP⟩
  by_contra hlt
  rw [not_le] at hlt
  have hι_lt_u1 : Cardinal.lift.{u + 1} #ι < Cardinal.lift.{u + 1} κ := hιμ.trans_lt hlt
  have hι_lt : Cardinal.lift.{0} #ι < Cardinal.lift.{u} κ :=
    Cardinal.lift_lt.mp (by
      simpa only [Cardinal.lift_lift] using
        (hι_lt_u1 : Cardinal.lift.{u + 1, u} #ι < Cardinal.lift.{u + 1, 0} κ))
  exact hnotP (hunion ι A hι_lt hAcov hAP)

/-- Lower bound on `lindelofPropertyAdditivity` from `< κ`-union preservation on nonempty Lindelöf
spaces and a nonempty Lindelöf witness failing $P$. -/
theorem le_lindelofPropertyAdditivity_of_iUnion {P : ∀ {Y : Type u} [TopologicalSpace Y], Prop}
    {κ : Cardinal.{0}}
    (hwit : ∃ (X₀ : Type u) (_ : TopologicalSpace X₀) (_ : LindelofSpace X₀) (_ : Nonempty X₀),
      ¬ P (Y := X₀) ∧ ∀ x : X₀, P (Y := ↥({x} : Set X₀)))
    (hunion : ∀ {X : Type u} [TopologicalSpace X] [LindelofSpace X] [Nonempty X] (ι : Type u)
      (A : ι → Set X), Cardinal.lift.{0} #ι < Cardinal.lift.{u} κ → (⋃ i, A i) = univ →
        (∀ i, P (Y := ↥(A i))) → P (Y := X)) :
    Cardinal.lift.{u + 1} κ ≤ lindelofPropertyAdditivity @P := by
  obtain ⟨X₀, instX₀, instL₀, instNE₀, hnotP₀, hsingle₀⟩ := hwit
  let S : Set Cardinal.{u + 1} := { μ : Cardinal.{u + 1} |
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : LindelofSpace X) (_ : Nonempty X) (ι : Type u)
      (_ : Cardinal.lift.{u + 1} #ι ≤ μ) (A : ι → Set X),
      (⋃ i, A i) = univ ∧ (∀ i, P (Y := ↥(A i))) ∧ ¬ P (Y := X) }
  have hSne : S.Nonempty := by
    refine ⟨Cardinal.lift.{u + 1} #X₀, X₀, instX₀, instL₀, instNE₀, X₀, le_rfl,
      fun x ↦ ({x} : Set X₀), ?_, hsingle₀, hnotP₀⟩
    ext x; simp
  rw [lindelofPropertyAdditivity_def]
  refine le_csInf hSne ?_
  rintro μ ⟨X, instX, instL, instNE, ι, hιμ, A, hAcov, hAP, hnotP⟩
  by_contra hlt
  rw [not_le] at hlt
  have hι_lt_u1 : Cardinal.lift.{u + 1} #ι < Cardinal.lift.{u + 1} κ := hιμ.trans_lt hlt
  have hι_lt : Cardinal.lift.{0} #ι < Cardinal.lift.{u} κ :=
    Cardinal.lift_lt.mp (by
      simpa only [Cardinal.lift_lift] using
        (hι_lt_u1 : Cardinal.lift.{u + 1, u} #ι < Cardinal.lift.{u + 1, 0} κ))
  exact hnotP (hunion ι A hι_lt hAcov hAP)

end SlalomAndAdditivity

/-! ### Selection principle $\mathsf{S}_n(\mathcal{A}, \mathcal{B})$ and Lemma 5.2 -/

section BoundedCardSelection

/-- The family $\mathcal{O}_{\mathrm{all}}(X)$ of all open covers of $X$ (possibly containing
$X$). -/
abbrev openCovers (X : Type*) [TopologicalSpace X] : Set (Set (Set X)) :=
  Topology.unrestrictedCoversIn {U : Set X | IsOpen U}

/-- Definitional equality unfolding `openCovers`. -/
theorem openCovers_def (X : Type*) [TopologicalSpace X] :
    openCovers X = Topology.unrestrictedCoversIn {U : Set X | IsOpen U} := by
  rfl

/-- Membership characterization for `openCovers`. -/
theorem mem_openCovers_iff {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)} :
    𝒰 ∈ openCovers X ↔ (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = univ := by
  simp [openCovers, Topology.mem_unrestrictedCoversIn_iff, Set.subset_def]

/-- Every proper open cover is an open cover. -/
theorem properOpenCovers_subset_openCovers (X : Type*) [TopologicalSpace X] :
    Topology.properOpenCovers X ⊆ openCovers X := fun _ h ↦
  mem_openCovers_iff.mpr ⟨(Topology.mem_properOpenCovers_iff.mp h).1,
    (Topology.isProperCover_iff.mp (Topology.mem_properOpenCovers_iff.mp h).2).1⟩

/-- Selection principle $\mathsf{S}_n(\mathcal{A}, \mathcal{B})$: for every sequence
$(\mathcal{U}_n)_{n \in \mathbb{N}}$ in $\mathcal{A}$, there exist finite subsets
$\mathcal{F}_n \subseteq \mathcal{U}_n$ with $|\mathcal{F}_n| \le n + 1$ for all $n$ (matching
1-indexed $|\mathcal{F}_n| \le n$ for $n \ge 1$) such that
$\bigcup_{n \in \mathbb{N}} \mathcal{F}_n \in \mathcal{B}$. -/
def HasCardLeNatSelection {X : Type*} (𝒜 ℬ : Set (Set (Set X))) : Prop :=
  ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
    ∃ F : ℕ → Finset (Set X),
      (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧ (⋃ n, (F n : Set (Set X))) ∈ ℬ

/-- Definitional equality unfolding `HasCardLeNatSelection`. -/
theorem hasCardLeNatSelection_def {X : Type*} (𝒜 ℬ : Set (Set (Set X))) :
    HasCardLeNatSelection 𝒜 ℬ =
      (∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧
          (⋃ n, (F n : Set (Set X))) ∈ ℬ) := by
  rfl

/-- Defining equivalence for `HasCardLeNatSelection`. -/
@[simp, grind =]
theorem hasCardLeNatSelection_iff {X : Type*} {𝒜 ℬ : Set (Set (Set X))} :
    HasCardLeNatSelection 𝒜 ℬ ↔
      ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
        ∃ F : ℕ → Finset (Set X),
          (∀ n, (F n : Set (Set X)) ⊆ U n ∧ (F n).card ≤ n + 1) ∧
          (⋃ n, (F n : Set (Set X))) ∈ ℬ := by
  rfl

/-- Monotonicity of `HasCardLeNatSelection`. -/
theorem HasCardLeNatSelection.mono {X : Type*} {𝒜 𝒜' ℬ ℬ' : Set (Set (Set X))}
    (h : HasCardLeNatSelection 𝒜 ℬ) (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasCardLeNatSelection 𝒜' ℬ' := by
  rw [hasCardLeNatSelection_iff] at h ⊢
  intro U hU
  obtain ⟨F, hF, hun⟩ := h U fun n ↦ h𝒜 (hU n)
  exact ⟨F, hF, hℬ hun⟩

/-- $\mathsf{S}_1(\mathcal{A}, \mathcal{B})$ implies $\mathsf{S}_n(\mathcal{A}, \mathcal{B})$. -/
theorem HasSingleSelection.hasCardLeNatSelection {X : Type*} {𝒜 ℬ : Set (Set (Set X))}
    (h : Topology.HasSingleSelection 𝒜 ℬ) : HasCardLeNatSelection 𝒜 ℬ := fun U hU ↦ by
  obtain ⟨u, hu_mem, hu_cov⟩ := (Topology.hasSingleSelection_iff.mp h) U hU
  refine ⟨fun n ↦ {u n}, fun n ↦ ?_, ?_⟩
  · simp [hu_mem n]
  · simpa [Set.iUnion_singleton_eq_range] using hu_cov

private def blockStart (k : ℕ) : ℕ := k * (k + 1) / 2 + 1

private lemma blockStart_succ (k : ℕ) : blockStart (k + 1) = blockStart k + (k + 1) := by
  dsimp only [blockStart]
  rw [show (k + 1) * (k + 2) = k * (k + 1) + (k + 1) * 2 by ring,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
  omega

private lemma blockStart_strictMono : StrictMono blockStart :=
  strictMono_nat_of_lt_succ fun k ↦ by rw [blockStart_succ]; omega

private def sizeBlock (k : ℕ) : Finset ℕ := Finset.Ico (blockStart k) (blockStart (k + 1))

private lemma card_sizeBlock (k : ℕ) : (sizeBlock k).card = k + 1 := by
  simp [sizeBlock, blockStart_succ]

private lemma disjoint_sizeBlock {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    Disjoint (sizeBlock k₁) (sizeBlock k₂) := by
  refine Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦ ?_
  simp only [sizeBlock, Finset.mem_Ico] at hi₁ hi₂
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have hle : blockStart (k₁ + 1) ≤ blockStart k₂ :=
      blockStart_strictMono.monotone (Nat.succ_le_of_lt hlt)
    omega
  · have hle : blockStart (k₂ + 1) ≤ blockStart k₁ :=
      blockStart_strictMono.monotone (Nat.succ_le_of_lt hgt)
    omega

private lemma exists_common_refinement_finset {X : Type*} {𝒜 : Set (Set (Set X))}
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱)
    {U : ℕ → Set (Set X)} (hU : ∀ n, U n ∈ 𝒜) (I : Finset ℕ) (hIne : I.Nonempty) :
    ∃ 𝒲 ∈ 𝒜, ∀ n ∈ I, Topology.IsRefinement 𝒲 (U n) := by
  classical
  refine Finset.Nonempty.cons_induction
    (fun a ↦ ⟨U a, hU a, fun n hn ↦ (Finset.mem_singleton.mp hn) ▸ Topology.IsRefinement.refl _⟩)
    (fun a J ha _ ih ↦ ?_) hIne
  obtain ⟨𝒲₀, h𝒲₀, h𝒲₀_ref⟩ := ih
  obtain ⟨𝒲, h𝒲, h₁, h₂⟩ := h𝒜_ref (U a) (hU a) 𝒲₀ h𝒲₀
  refine ⟨𝒲, h𝒲, fun n hn ↦ ?_⟩
  rcases Finset.mem_cons.mp hn with rfl | hnJ
  · exact h₁
  · exact h₂.trans (h𝒲₀_ref n hnJ)

private lemma hasSingleSelection_of_hasCardLeNatSelection {X : Type*}
    {𝒜 ℬ : Set (Set (Set X))}
    (h𝒜_ne : ∀ 𝒰 ∈ 𝒜, 𝒰.Nonempty)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱)
    {U : ℕ → Set (Set X)} (hU : ∀ n, U n ∈ 𝒜)
    (hsn : HasCardLeNatSelection 𝒜 ℬ)
    (hℬ_up : ∀ {𝒰 𝒱 : Set (Set X)}, 𝒰 ∈ ℬ → (∀ V ∈ 𝒱, ∃ n, V ∈ U n) →
      (∀ W ∈ 𝒰, ∃ V ∈ 𝒱, W ⊆ V) → 𝒱 ∈ ℬ) :
    ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ range u ∈ ℬ := by
  classical
  choose 𝒲 h𝒲_mem h𝒲_ref using fun k : ℕ ↦
    exists_common_refinement_finset h𝒜_ref hU (sizeBlock k) (by
      rw [← Finset.card_pos, card_sizeBlock]; exact Nat.succ_pos k)
  obtain ⟨F, hF, hFB⟩ := hsn 𝒲 h𝒲_mem
  have hsurj : ∀ k : ℕ, ∃ g : sizeBlock k → Set X,
      (∀ x : sizeBlock k, g x ∈ U x.1) ∧
      ∀ W ∈ F k, ∃ x : sizeBlock k, W ⊆ g x := by
    intro k
    by_cases hFk : (F k).Nonempty
    · have hpos : 0 < (F k).card := Finset.card_pos.mpr hFk
      have hle : (F k).card ≤ (sizeBlock k).card := by
        rw [card_sizeBlock]; exact (hF k).2
      let eI := (sizeBlock k).equivFin
      let eF := (F k).equivFin
      let pickF : sizeBlock k → F k := fun x ↦
        if h : (eI x).val < (F k).card then eF.symm ⟨(eI x).val, h⟩ else eF.symm ⟨0, hpos⟩
      have hlift : ∀ x : sizeBlock k, ∃ V ∈ U x.1, ((pickF x : Set X) ⊆ V) := fun x ↦
        (Topology.isRefinement_iff.mp (h𝒲_ref k x.1 x.2)) (pickF x).1 ((hF k).1 (pickF x).2)
      choose g hgU hgSub using hlift
      refine ⟨g, hgU, fun W hW ↦ ?_⟩
      let j := eF ⟨W, hW⟩
      have hjlt : j.val < (sizeBlock k).card := lt_of_lt_of_le j.isLt hle
      let x : sizeBlock k := eI.symm ⟨j.val, hjlt⟩
      have hpick_eq : (pickF x : Set X) = W := by
        dsimp only [pickF]
        have hxval : (eI x).val = j.val := by simp [x]
        rw [dite_eq_left (hxval ▸ j.isLt)]
        have hfin : (⟨(eI x).val, hxval ▸ j.isLt⟩ : Fin (F k).card) = j := Fin.ext hxval
        rw [hfin]
        exact congrArg Subtype.val (eF.symm_apply_apply ⟨W, hW⟩)
      exact ⟨x, hpick_eq ▸ hgSub x⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hFk
      choose g hgU using fun x : sizeBlock k ↦ h𝒜_ne (U x.1) (hU x.1)
      exact ⟨g, hgU, fun W hW ↦ by simp [hFk] at hW⟩
  choose g hgU hgSurj using hsurj
  let u : ℕ → Set X := fun n ↦
    if h : ∃ k : ℕ, n ∈ sizeBlock k then g h.choose ⟨n, h.choose_spec⟩
    else (h𝒜_ne (U n) (hU n)).some
  have hu_mem : ∀ n, u n ∈ U n := fun n ↦ by
    dsimp only [u]; split_ifs with h
    · exact hgU h.choose ⟨n, h.choose_spec⟩
    · exact (h𝒜_ne (U n) (hU n)).some_mem
  have hu_eq : ∀ k (x : sizeBlock k), u x.1 = g k x := fun k x ↦ by
    dsimp only [u]; split_ifs with h
    · have hk : h.choose = k := by_contra fun hne ↦
        Finset.disjoint_left.mp (disjoint_sizeBlock hne) h.choose_spec x.2
      have hcongr : ∀ (k' : ℕ) (hx' : x.1 ∈ sizeBlock k'), k' = k → g k' ⟨x.1, hx'⟩ = g k x := by
        rintro k' hx' rfl; rfl
      exact hcongr h.choose h.choose_spec hk
    · exact absurd ⟨k, x.2⟩ h
  refine ⟨u, hu_mem, hℬ_up hFB (by rintro _ ⟨n, rfl⟩; exact ⟨n, hu_mem n⟩) fun W hW ↦ ?_⟩
  obtain ⟨k, hWk⟩ := mem_iUnion.mp hW
  obtain ⟨x, hxW⟩ := hgSurj k W hWk
  exact ⟨u x.1, ⟨x.1, rfl⟩, (hu_eq k x).symm ▸ hxW⟩

/-- **Lemma 5.2** (`\label{lem:sn}`, unrestricted open covers): if $\mathcal{A}$ is a family of
open covers such that every pair in $\mathcal{A}$ has a common refinement in $\mathcal{A}$, then
$\mathsf{S}_n(\mathcal{A}, \mathcal{O}_{\mathrm{all}}(X)) \iff
\mathsf{S}_1(\mathcal{A}, \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasCardLeNatSelection_openCovers_iff_hasSingleSelection {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (Set (Set X))}
    (h𝒜_open : ∀ 𝒰 ∈ 𝒜, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱) :
    HasCardLeNatSelection 𝒜 (openCovers X) ↔ Topology.HasSingleSelection 𝒜 (openCovers X) := by
  have hup : ∀ {U : ℕ → Set (Set X)}, (∀ n, U n ∈ 𝒜) →
      ∀ {𝒰 𝒱 : Set (Set X)}, 𝒰 ∈ openCovers X → (∀ V ∈ 𝒱, ∃ n, V ∈ U n) →
        (∀ W ∈ 𝒰, ∃ V ∈ 𝒱, W ⊆ V) → 𝒱 ∈ openCovers X := by
    intro U hU 𝒰 𝒱 h𝒰 h𝒱U h𝒰𝒱
    refine mem_openCovers_iff.mpr ⟨fun V hV ↦ ?_, eq_univ_iff_forall.mpr fun x ↦ ?_⟩
    · obtain ⟨n, hVn⟩ := h𝒱U V hV
      exact (h𝒜_open (U n) (hU n)).1 V hVn
    · obtain ⟨W, hW𝒰, hxW⟩ := mem_sUnion.mp ((mem_openCovers_iff.mp h𝒰).2.symm ▸ mem_univ x)
      obtain ⟨V, hV𝒱, hWV⟩ := h𝒰𝒱 W hW𝒰
      exact mem_sUnion.mpr ⟨V, hV𝒱, hWV hxW⟩
  refine ⟨fun hsn ↦ Topology.hasSingleSelection_iff.mpr fun U hU ↦
      hasSingleSelection_of_hasCardLeNatSelection
        (fun 𝒰 h𝒰 ↦ (h𝒜_open 𝒰 h𝒰).2) h𝒜_ref hU hsn (hup hU),
    HasSingleSelection.hasCardLeNatSelection⟩

/-- **Lemma 5.2** (`\label{lem:sn}`, proper open covers): if $\mathcal{A}$ is a family of proper
open covers such that every pair in $\mathcal{A}$ has a common refinement in $\mathcal{A}$, then
$\mathsf{S}_n(\mathcal{A}, \mathcal{O}(X)) \iff
\mathsf{S}_1(\mathcal{A}, \mathcal{O}(X))$. -/
theorem hasCardLeNatSelection_properOpenCovers_iff_hasSingleSelection {X : Type*}
    [TopologicalSpace X] {𝒜 : Set (Set (Set X))}
    (h𝒜_prop : ∀ 𝒰 ∈ 𝒜, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty ∧ univ ∉ 𝒰)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱) :
    HasCardLeNatSelection 𝒜 (Topology.properOpenCovers X) ↔
      Topology.HasSingleSelection 𝒜 (Topology.properOpenCovers X) := by
  have hup : ∀ {U : ℕ → Set (Set X)}, (∀ n, U n ∈ 𝒜) →
      ∀ {𝒰 𝒱 : Set (Set X)}, 𝒰 ∈ Topology.properOpenCovers X → (∀ V ∈ 𝒱, ∃ n, V ∈ U n) →
        (∀ W ∈ 𝒰, ∃ V ∈ 𝒱, W ⊆ V) → 𝒱 ∈ Topology.properOpenCovers X := by
    intro U hU 𝒰 𝒱 h𝒰 h𝒱U h𝒰𝒱
    refine Topology.mem_properOpenCovers_iff.mpr ⟨fun V hV ↦ ?_,
      Topology.isProperCover_iff.mpr ⟨eq_univ_iff_forall.mpr fun x ↦ ?_, fun huniv ↦ ?_⟩⟩
    · obtain ⟨n, hVn⟩ := h𝒱U V hV
      exact (h𝒜_prop (U n) (hU n)).1 V hVn
    · obtain ⟨W, hW𝒰, hxW⟩ :=
        (Topology.mem_properOpenCovers_iff.mp h𝒰).2.exists_mem x
      obtain ⟨V, hV𝒱, hWV⟩ := h𝒰𝒱 W hW𝒰
      exact mem_sUnion.mpr ⟨V, hV𝒱, hWV hxW⟩
    · obtain ⟨n, hVn⟩ := h𝒱U univ huniv
      exact (h𝒜_prop (U n) (hU n)).2.2 hVn
  refine ⟨fun hsn ↦ Topology.hasSingleSelection_iff.mpr fun U hU ↦
      hasSingleSelection_of_hasCardLeNatSelection
        (fun 𝒰 h𝒰 ↦ (h𝒜_prop 𝒰 h𝒰).2.1) h𝒜_ref hU hsn (hup hU),
    HasSingleSelection.hasCardLeNatSelection⟩

end BoundedCardSelection

/-! ### Lemma 5.3 (`Folklore`) -/

section FolkloreFrequently

/-- **Lemma 5.3** (`Folklore`): if $\mathsf{S}_1(\mathcal{A}, \mathcal{O}_{\mathrm{all}}(X))$
holds, then from any sequence $(\mathcal{U}_n)_{n \in \mathbb{N}}$ in $\mathcal{A}$ one can pick
$U_n \in \mathcal{U}_n$ such that every $x \in X$ belongs to $U_n$ for infinitely many $n$. -/
theorem HasSingleSelection.exists_seq_frequently_mem {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (Set (Set X))} (h : Topology.HasSingleSelection 𝒜 (openCovers X))
    (U : ℕ → Set (Set X)) (hU : ∀ n, U n ∈ 𝒜) :
    ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ ∀ x : X, ∃ᶠ n in atTop, x ∈ u n := by
  choose v hv_mem hv_cov using fun k : ℕ ↦
    (Topology.hasSingleSelection_iff.mp h) (fun m ↦ U (Nat.pair k m)) fun m ↦ hU (Nat.pair k m)
  refine ⟨fun n ↦ v (Nat.unpair n).1 (Nat.unpair n).2, fun n ↦ ?_, fun x ↦ ?_⟩
  · simpa [Nat.pair_unpair] using hv_mem (Nat.unpair n).1 (Nat.unpair n).2
  · rw [frequently_atTop]
    intro N
    obtain ⟨W, ⟨m, rfl⟩, hxW⟩ :=
      mem_sUnion.mp ((mem_openCovers_iff.mp (hv_cov N)).2.symm ▸ mem_univ x)
    refine ⟨Nat.pair N m, Nat.left_le_pair N m, ?_⟩
    simpa [Nat.unpair_pair] using hxW

/-- Proper-cover variant of Lemma 5.3 (`Folklore`). -/
theorem HasSingleSelection.exists_seq_frequently_mem_of_proper {X : Type*} [TopologicalSpace X]
    {𝒜 : Set (Set (Set X))} (h : Topology.HasSingleSelection 𝒜 (Topology.properOpenCovers X))
    (U : ℕ → Set (Set X)) (hU : ∀ n, U n ∈ 𝒜) :
    ∃ u : ℕ → Set X, (∀ n, u n ∈ U n) ∧ ∀ x : X, ∃ᶠ n in atTop, x ∈ u n :=
  HasSingleSelection.exists_seq_frequently_mem
    (h.mono Subset.rfl (properOpenCovers_subset_openCovers X)) U hU

end FolkloreFrequently

/-! ### Theorem 5.4 -/

section CarlsonGeneral

/-- **Theorem 5.4** (`\label{thm:carlsongen}`, unrestricted open covers): if $\mathcal{A}$ is a
family of countable open covers closed under pairwise common refinements and
$X = \bigcup_{i \in \iota} A_i$ with $|\iota| < \mathrm{add}(\mathcal{N})$ where each
$A_i$ admits frequent single-set selections from sequences in $\mathcal{A}$, then
$\mathsf{S}_1(\mathcal{A}, \mathcal{O}_{\mathrm{all}}(X))$ holds. -/
theorem hasSingleSelection_openCovers_of_iUnion_lt_addNull {X : Type u} [TopologicalSpace X]
    {𝒜 : Set (Set (Set X))}
    (h𝒜_open : ∀ 𝒰 ∈ 𝒜, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty)
    (h𝒜_cnt : ∀ 𝒰 ∈ 𝒜, 𝒰.Countable)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱)
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hsub : ∀ i : ι, ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
      ∃ f : ℕ → Set X, (∀ n, f n ∈ U n) ∧ ∀ x ∈ A i, ∃ᶠ n in atTop, x ∈ f n) :
    Topology.HasSingleSelection 𝒜 (openCovers X) := by
  rw [← hasCardLeNatSelection_openCovers_iff_hasSingleSelection h𝒜_open h𝒜_ref]
  intro U hU
  choose e he_rng using fun n : ℕ ↦
    (h𝒜_cnt (U n) (hU n)).exists_eq_range (h𝒜_open (U n) (hU n)).2
  choose g hg_mem hg_freq using fun i : ι ↦ hsub i U hU
  choose φ hφ using fun (i : ι) (n : ℕ) ↦ show ∃ m : ℕ, e n m = g i n by
    have hm : g i n ∈ range (e n) := he_rng n ▸ hg_mem i n
    exact hm
  obtain ⟨S, hS_card, hS_evt⟩ := isSlalomLocalized_of_card_lt_addNull φ hι
  classical
  let F : ℕ → Finset (Set X) := fun n ↦ (S n).image (e n)
  refine ⟨F, fun n ↦ ⟨?_, (Finset.card_image_le).trans (hS_card n)⟩,
    mem_openCovers_iff.mpr ⟨?_, ?_⟩⟩
  · intro W hW
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hW)
    rw [he_rng n]
    exact ⟨m, rfl⟩
  · intro W hW
    obtain ⟨n, hWn⟩ := mem_iUnion.mp hW
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hWn)
    exact (h𝒜_open (U n) (hU n)).1 (e n m) (he_rng n ▸ ⟨m, rfl⟩)
  · refine eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hAcov.symm ▸ mem_univ x)
    have hfreq : ∃ᶠ n in atTop, x ∈ e n (φ i n) :=
      (hg_freq i x hxi).mono fun n hn ↦ (hφ i n).symm ▸ hn
    obtain ⟨n, hxn, hφn⟩ := (hfreq.and_eventually (hS_evt i)).exists
    refine mem_sUnion.mpr ⟨e n (φ i n), mem_iUnion.mpr ⟨n, Finset.mem_coe.mpr ?_⟩, hxn⟩
    exact Finset.mem_image.mpr ⟨φ i n, hφn, rfl⟩

/-- **Theorem 5.4** (`\label{thm:carlsongen}`, proper open covers): if $\mathcal{A}$ is a family
of countable proper open covers closed under pairwise common refinements and
$X = \bigcup_{i \in \iota} A_i$ with $|\iota| < \mathrm{add}(\mathcal{N})$ where each
$A_i$ admits frequent single-set selections from sequences in $\mathcal{A}$, then
$\mathsf{S}_1(\mathcal{A}, \mathcal{O}(X))$ holds. -/
theorem hasSingleSelection_properOpenCovers_of_iUnion_lt_addNull {X : Type u} [TopologicalSpace X]
    {𝒜 : Set (Set (Set X))}
    (h𝒜_prop : ∀ 𝒰 ∈ 𝒜, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty ∧ univ ∉ 𝒰)
    (h𝒜_cnt : ∀ 𝒰 ∈ 𝒜, 𝒰.Countable)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜, ∀ 𝒱 ∈ 𝒜, ∃ 𝒲 ∈ 𝒜,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱)
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hsub : ∀ i : ι, ∀ U : ℕ → Set (Set X), (∀ n, U n ∈ 𝒜) →
      ∃ f : ℕ → Set X, (∀ n, f n ∈ U n) ∧ ∀ x ∈ A i, ∃ᶠ n in atTop, x ∈ f n) :
    Topology.HasSingleSelection 𝒜 (Topology.properOpenCovers X) := by
  have hall := hasSingleSelection_openCovers_of_iUnion_lt_addNull
    (fun 𝒰 h𝒰 ↦ ⟨(h𝒜_prop 𝒰 h𝒰).1, (h𝒜_prop 𝒰 h𝒰).2.1⟩) h𝒜_cnt h𝒜_ref hι A hAcov hsub
  rw [Topology.hasSingleSelection_iff] at hall ⊢
  intro U hU
  obtain ⟨u, hu_mem, hu_cov⟩ := hall U hU
  refine ⟨u, hu_mem, Topology.mem_properOpenCovers_iff.mpr
    ⟨(mem_openCovers_iff.mp hu_cov).1, Topology.isProperCover_iff.mpr
      ⟨(mem_openCovers_iff.mp hu_cov).2, ?_⟩⟩⟩
  rintro ⟨n, hn⟩
  exact (h𝒜_prop (U n) (hU n)).2.2 (hn ▸ hu_mem n)

/-- **Theorem 5.4** (`\label{thm:carlsongen}`, cover-type formulation): for any cover type
$\mathcal{A}$ such that $\mathcal{A}(X)$ consists of countable nonempty open covers closed under
pairwise common refinements and subspace traces (modulo supersets of the subspace), if
$X = \bigcup_{i \in \iota} A_i$ with $|\iota| < \mathrm{add}(\mathcal{N})$ and every subspace
$A_i$ satisfies $\mathsf{S}_1(\mathcal{A}(A_i), \mathcal{O}_{\mathrm{all}}(A_i))$, then $X$
satisfies $\mathsf{S}_1(\mathcal{A}(X), \mathcal{O}_{\mathrm{all}}(X))$. -/
theorem hasSingleSelection_coverType_of_iUnion_lt_addNull {X : Type u} [TopologicalSpace X]
    (𝒜 : ∀ (Y : Type u) [TopologicalSpace Y], Set (Set (Set Y)))
    (h𝒜_open : ∀ 𝒰 ∈ 𝒜 X, (∀ U ∈ 𝒰, IsOpen U) ∧ 𝒰.Nonempty)
    (h𝒜_cnt : ∀ 𝒰 ∈ 𝒜 X, 𝒰.Countable)
    (h𝒜_ref : ∀ 𝒰 ∈ 𝒜 X, ∀ 𝒱 ∈ 𝒜 X, ∃ 𝒲 ∈ 𝒜 X,
      Topology.IsRefinement 𝒲 𝒰 ∧ Topology.IsRefinement 𝒲 𝒱)
    (h𝒜_trace : ∀ (A : Set X) (𝒰 : Set (Set X)), 𝒰 ∈ 𝒜 X →
      {W : Set A | ∃ O ∈ 𝒰, (Subtype.val : A → X) ⁻¹' O = W} ∈ 𝒜 A ∨ ∃ O ∈ 𝒰, A ⊆ O)
    {ι : Type u} (hι : Cardinal.lift.{0} #ι < Cardinal.lift.{u} addNull)
    (A : ι → Set X) (hAcov : (⋃ i, A i) = univ)
    (hA : ∀ i : ι, Topology.HasSingleSelection (𝒜 (A i)) (openCovers (A i))) :
    Topology.HasSingleSelection (𝒜 X) (openCovers X) := by
  classical
  refine hasSingleSelection_openCovers_of_iUnion_lt_addNull h𝒜_open h𝒜_cnt h𝒜_ref hι A hAcov
    fun i U hU ↦ ?_
  by_cases hinf : {n : ℕ | ∃ O ∈ U n, A i ⊆ O}.Infinite
  · let f : ℕ → Set X := fun n ↦
      if h : ∃ O ∈ U n, A i ⊆ O then h.choose else (h𝒜_open (U n) (hU n)).2.some
    refine ⟨f, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]; split_ifs with h
      · exact h.choose_spec.1
      · exact (h𝒜_open (U n) (hU n)).2.some_mem
    · rw [frequently_atTop]
      intro N
      obtain ⟨n, hn_mem, hn_ge⟩ := (hinf.sdiff (Set.finite_Iio N)).nonempty
      have hn_ex : ∃ O ∈ U n, A i ⊆ O := hn_mem
      refine ⟨n, Nat.le_of_not_lt hn_ge, ?_⟩
      dsimp only [f]; rw [dite_eq_left hn_ex]
      exact hn_ex.choose_spec.2 hx
  · rw [Set.not_infinite] at hinf
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, ¬ ∃ O ∈ U n, A i ⊆ O := by
      by_cases hne : {n : ℕ | ∃ O ∈ U n, A i ⊆ O}.Nonempty
      · obtain ⟨M, hM⟩ := hinf.bddAbove
        exact ⟨M + 1, fun n hn hex ↦ Nat.not_succ_le_self M ((hM hex).trans' hn)⟩
      · rw [not_nonempty_iff_eq_empty] at hne
        refine ⟨0, fun n _ hex ↦ ?_⟩
        have hmem : n ∈ {k : ℕ | ∃ O ∈ U k, A i ⊆ O} := hex
        rw [hne] at hmem
        exact hmem
    let V : ℕ → Set (Set (A i)) := fun k ↦
      {W : Set (A i) | ∃ O ∈ U (k + N), (Subtype.val : A i → X) ⁻¹' O = W}
    have hV : ∀ k, V k ∈ 𝒜 (A i) := fun k ↦
      (h𝒜_trace (A i) (U (k + N)) (hU (k + N))).resolve_right
        (hN (k + N) (Nat.le_add_left N k))
    obtain ⟨w, hw_mem, hw_freq⟩ := HasSingleSelection.exists_seq_frequently_mem (hA i) V hV
    choose g hg_mem hg_eq using hw_mem
    let f : ℕ → Set X := fun n ↦
      if h : N ≤ n then g (n - N) else (h𝒜_open (U n) (hU n)).2.some
    refine ⟨f, fun n ↦ ?_, fun x hx ↦ ?_⟩
    · dsimp only [f]; split_ifs with h
      · convert hg_mem (n - N) using 2
        exact (Nat.sub_add_cancel h).symm
      · exact (h𝒜_open (U n) (hU n)).2.some_mem
    · have hfreq_y := frequently_atTop.mp (hw_freq ⟨x, hx⟩)
      rw [frequently_atTop]
      intro M
      obtain ⟨k, hkM, hxk⟩ := hfreq_y M
      refine ⟨k + N, le_trans hkM (Nat.le_add_right k N), ?_⟩
      dsimp only [f]
      rw [dite_eq_left (Nat.le_add_left N k), Nat.add_sub_cancel]
      rw [← hg_eq k] at hxk
      exact hxk

end CarlsonGeneral

end Papers.arxiv_2301_13158
