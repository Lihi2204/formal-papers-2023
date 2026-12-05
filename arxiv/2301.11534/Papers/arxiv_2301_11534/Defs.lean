module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Casas-de la Rosa, "Variations of star selection principles on Hyperspaces",
arXiv:2301.11534 (v1), https://arxiv.org/abs/2301.11534v1. Original paper copyright (c) 2023
Javier Casas-de la Rosa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical definitions, statements, and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.NonemptyCloseds
public import PaperLib.Topology.SelectionPrinciples.Star

/-!
# Shared Definitions for Vietoris and Fell Star Selection Principles

Definitions from Sections 2–3 of Javier Casas-de la Rosa, "Variations of star selection
principles on Hyperspaces" (`arXiv:2301.11534v1`), in `namespace Papers.arxiv_2301_11534`.
-/

public section

namespace Papers.arxiv_2301_11534

open Set Topology TopologicalSpace TopologicalSpace.NonemptyCloseds

/-- Nonempty finite tuple $(V_1, \dots, V_n)$ ($n \ge 1$) of open subsets of $X$. -/
@[ext]
structure OpenTuple (X : Type*) [TopologicalSpace X] where
  /-- One less than the tuple length, ensuring length `len + 1 ≥ 1`. -/
  len : ℕ
  /-- The indexed family of subsets of $X$. -/
  sets : Fin (len + 1) → Set X
  /-- Openness of every component subset. -/
  isOpen' : ∀ i, IsOpen (sets i)

/-- Non-degenerate Fell tuple $(K; V_1, \dots, V_n)$ ($n \ge 1$) with $K$ compact, $V_i$ open,
and $V_i \cap K^c \neq \emptyset$ for all $i$. -/
@[ext]
structure FellTuple (X : Type*) [TopologicalSpace X] where
  /-- The compact miss set $K \subseteq X$. -/
  compact : Set X
  /-- Compactness of `compact`. -/
  isCompact' : IsCompact compact
  /-- One less than the tuple length, ensuring length `len + 1 ≥ 1`. -/
  len : ℕ
  /-- The open hit subsets $V_1, \dots, V_n$. -/
  sets : Fin (len + 1) → Set X
  /-- Openness of every hit subset. -/
  isOpen' : ∀ i, IsOpen (sets i)
  /-- Non-degeneracy: each $V_i$ meets $K^c$. -/
  hit_compl_nonempty' : ∀ i, (sets i ∩ compactᶜ).Nonempty

variable {X : Type*} [TopologicalSpace X]

theorem OpenTuple.isOpen (v : OpenTuple X) (i : Fin (v.len + 1)) : IsOpen (v.sets i) :=
  v.isOpen' i

theorem FellTuple.isCompact (t : FellTuple X) : IsCompact t.compact := t.isCompact'

theorem FellTuple.isOpen (t : FellTuple X) (i : Fin (t.len + 1)) : IsOpen (t.sets i) :=
  t.isOpen' i

theorem FellTuple.hit_compl_nonempty (t : FellTuple X) (i : Fin (t.len + 1)) :
    (t.sets i ∩ t.compactᶜ).Nonempty := t.hit_compl_nonempty' i

/-- The complement family $\Delta^c = \{A^c : A \in \Delta\} \subseteq \mathcal{P}(X)$. -/
def complFamily (Δ : Set (NonemptyCloseds X)) : Set (Set X) :=
  (fun A : NonemptyCloseds X ↦ (A : Set X)ᶜ) '' Δ

theorem complFamily_def (Δ : Set (NonemptyCloseds X)) :
    complFamily Δ = (fun A : NonemptyCloseds X ↦ (A : Set X)ᶜ) '' Δ := by rfl

@[simp, grind =]
theorem mem_complFamily_iff {Δ : Set (NonemptyCloseds X)} {U : Set X} :
    U ∈ complFamily Δ ↔ ∃ A ∈ Δ, (A : Set X)ᶜ = U := by rfl

/-- Complement preimage $\mathcal{U}^c$ in `VietorisSubspace Δ`. -/
def vietorisComplSub (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) :
    Set (VietorisSubspace Δ) := {A | (A : Set X)ᶜ ∈ 𝒰}

theorem vietorisComplSub_def (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) :
    vietorisComplSub Δ 𝒰 = {A : VietorisSubspace Δ | (A : Set X)ᶜ ∈ 𝒰} := by rfl

@[simp, grind =]
theorem mem_vietorisComplSub_iff {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)}
    {A : VietorisSubspace Δ} : A ∈ vietorisComplSub Δ 𝒰 ↔ (A : Set X)ᶜ ∈ 𝒰 := by rfl

/-- Complement image $\mathcal{D}^c \subseteq \Delta^c$ from `VietorisSubspace Δ`. -/
def vietorisSubToCompl {Δ : Set (NonemptyCloseds X)} (𝒟 : Set (VietorisSubspace Δ)) :
    Set (Set X) := (fun A : VietorisSubspace Δ ↦ (A : Set X)ᶜ) '' 𝒟

theorem vietorisSubToCompl_def {Δ : Set (NonemptyCloseds X)} (𝒟 : Set (VietorisSubspace Δ)) :
    vietorisSubToCompl 𝒟 = (fun A : VietorisSubspace Δ ↦ (A : Set X)ᶜ) '' 𝒟 := by rfl

@[simp, grind =]
theorem mem_vietorisSubToCompl_iff {Δ : Set (NonemptyCloseds X)} {𝒟 : Set (VietorisSubspace Δ)}
    {U : Set X} : U ∈ vietorisSubToCompl 𝒟 ↔ ∃ A ∈ 𝒟, (A : Set X)ᶜ = U := by rfl

/-- Complement preimage $\mathcal{U}^c$ in `FellSubspace Δ`. -/
def fellComplSub (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) : Set (FellSubspace Δ) :=
  {A | (A : Set X)ᶜ ∈ 𝒰}

theorem fellComplSub_def (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) :
    fellComplSub Δ 𝒰 = {A : FellSubspace Δ | (A : Set X)ᶜ ∈ 𝒰} := by rfl

@[simp, grind =]
theorem mem_fellComplSub_iff {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)}
    {A : FellSubspace Δ} : A ∈ fellComplSub Δ 𝒰 ↔ (A : Set X)ᶜ ∈ 𝒰 := by rfl

/-- Complement image $\mathcal{D}^c \subseteq \Delta^c$ from `FellSubspace Δ`. -/
def fellSubToCompl {Δ : Set (NonemptyCloseds X)} (𝒟 : Set (FellSubspace Δ)) : Set (Set X) :=
  (fun A : FellSubspace Δ ↦ (A : Set X)ᶜ) '' 𝒟

theorem fellSubToCompl_def {Δ : Set (NonemptyCloseds X)} (𝒟 : Set (FellSubspace Δ)) :
    fellSubToCompl 𝒟 = (fun A : FellSubspace Δ ↦ (A : Set X)ᶜ) '' 𝒟 := by rfl

@[simp, grind =]
theorem mem_fellSubToCompl_iff {Δ : Set (NonemptyCloseds X)} {𝒟 : Set (FellSubspace Δ)}
    {U : Set X} : U ∈ fellSubToCompl 𝒟 ↔ ∃ A ∈ 𝒟, (A : Set X)ᶜ = U := by rfl

/-- $\pi_V(\Delta)$-network of $X$. -/
def IsPiVNetwork (Δ : Set (NonemptyCloseds X)) (ζ : Set (OpenTuple X)) : Prop :=
  ∀ U ∈ complFamily Δ, ∃ v ∈ ζ, ∃ F : Set X,
    F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U

theorem isPiVNetwork_def (Δ : Set (NonemptyCloseds X)) (ζ : Set (OpenTuple X)) :
    IsPiVNetwork Δ ζ = (∀ U ∈ complFamily Δ, ∃ v ∈ ζ, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) := by
  rfl

@[simp, grind =]
theorem isPiVNetwork_iff {Δ : Set (NonemptyCloseds X)} {ζ : Set (OpenTuple X)} :
    IsPiVNetwork Δ ζ ↔ ∀ U ∈ complFamily Δ, ∃ v ∈ ζ, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U := by
  rfl

/-- $\pi_V$-network of $X$ ($\Delta = \mathrm{CL}(X)$). -/
def IsPiVNetworkAll (ζ : Set (OpenTuple X)) : Prop :=
  ∀ U : Set X, IsOpen U → U ≠ Set.univ → ∃ v ∈ ζ, ∃ F : Set X,
    F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U

theorem isPiVNetworkAll_def (ζ : Set (OpenTuple X)) :
    IsPiVNetworkAll ζ = (∀ U : Set X, IsOpen U → U ≠ Set.univ → ∃ v ∈ ζ, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) := by
  rfl

/-- $c_V(\Delta)$-cover of $X$. -/
def IsCVDeltaCover (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) : Prop :=
  𝒰 ⊆ complFamily Δ ∧
    ∀ v : OpenTuple X, (∀ i, (v.sets i).Nonempty) → ∃ U ∈ 𝒰, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U

theorem isCVDeltaCover_def (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) :
    IsCVDeltaCover Δ 𝒰 = (𝒰 ⊆ complFamily Δ ∧
      ∀ v : OpenTuple X, (∀ i, (v.sets i).Nonempty) → ∃ U ∈ 𝒰, ∃ F : Set X,
        F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U) := by
  rfl

@[simp, grind =]
theorem isCVDeltaCover_iff {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)} :
    IsCVDeltaCover Δ 𝒰 ↔ 𝒰 ⊆ complFamily Δ ∧
      ∀ v : OpenTuple X, (∀ i, (v.sets i).Nonempty) → ∃ U ∈ 𝒰, ∃ F : Set X,
        F.Finite ∧ (∀ i, (F ∩ v.sets i).Nonempty) ∧ (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ Disjoint F U := by
  rfl

/-- $\pi_F(\Delta)$-network of $X$. -/
def IsPiFNetwork (Δ : Set (NonemptyCloseds X)) (ξ : Set (FellTuple X)) : Prop :=
  ∀ U ∈ complFamily Δ, ∃ t ∈ ξ, ∃ F : Set X,
    F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U

theorem isPiFNetwork_def (Δ : Set (NonemptyCloseds X)) (ξ : Set (FellTuple X)) :
    IsPiFNetwork Δ ξ = (∀ U ∈ complFamily Δ, ∃ t ∈ ξ, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U) := by rfl

@[simp, grind =]
theorem isPiFNetwork_iff {Δ : Set (NonemptyCloseds X)} {ξ : Set (FellTuple X)} :
    IsPiFNetwork Δ ξ ↔ ∀ U ∈ complFamily Δ, ∃ t ∈ ξ, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U := by rfl

/-- $k_F(\Delta)$-cover of $X$. -/
def IsKFDeltaCover (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) : Prop :=
  𝒰 ⊆ complFamily Δ ∧
    ∀ t : FellTuple X, ∃ U ∈ 𝒰, ∃ F : Set X,
      F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U

theorem isKFDeltaCover_def (Δ : Set (NonemptyCloseds X)) (𝒰 : Set (Set X)) :
    IsKFDeltaCover Δ 𝒰 = (𝒰 ⊆ complFamily Δ ∧
      ∀ t : FellTuple X, ∃ U ∈ 𝒰, ∃ F : Set X,
        F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U) := by rfl

@[simp, grind =]
theorem isKFDeltaCover_iff {Δ : Set (NonemptyCloseds X)} {𝒰 : Set (Set X)} :
    IsKFDeltaCover Δ 𝒰 ↔ 𝒰 ⊆ complFamily Δ ∧
      ∀ t : FellTuple X, ∃ U ∈ 𝒰, ∃ F : Set X,
        F.Finite ∧ (∀ i, (F ∩ t.sets i).Nonempty) ∧ t.compact ⊆ U ∧ Disjoint F U := by rfl

/-- Selected open-tuple subfamily in $\mathbf{SV}_M$ and $\mathbf{AV}_M$. -/
def vietorisMengerSelected (J : ℕ → Set (OpenTuple X)) (𝒱 : ℕ → Set (Set X)) :
    Set (OpenTuple X) :=
  ⋃ n, {v ∈ J n | ∃ U ∈ 𝒱 n, (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ ∀ i, ¬ v.sets i ⊆ U}

theorem vietorisMengerSelected_def (J : ℕ → Set (OpenTuple X)) (𝒱 : ℕ → Set (Set X)) :
    vietorisMengerSelected J 𝒱 =
      ⋃ n, {v ∈ J n | ∃ U ∈ 𝒱 n, (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ ∀ i, ¬ v.sets i ⊆ U} := by rfl

@[simp, grind =]
theorem mem_vietorisMengerSelected_iff {J : ℕ → Set (OpenTuple X)} {𝒱 : ℕ → Set (Set X)}
    {v : OpenTuple X} :
    v ∈ vietorisMengerSelected J 𝒱 ↔
      ∃ n, v ∈ J n ∧ ∃ U ∈ 𝒱 n, (⋂ i, (v.sets i)ᶜ) ⊆ U ∧ ∀ i, ¬ v.sets i ⊆ U := by
  simp only [vietorisMengerSelected_def, mem_iUnion, mem_ofPred_eq]

/-- Selected open-tuple subfamily in $\mathbf{SV}_R$ and $\mathbf{AV}_R$. -/
def vietorisRothbergerSelected (J : ℕ → Set (OpenTuple X)) (C : ℕ → Set X) :
    Set (OpenTuple X) :=
  ⋃ n, {v ∈ J n | (⋂ i, (v.sets i)ᶜ) ⊆ C n ∧ ∀ i, ¬ v.sets i ⊆ C n}

theorem vietorisRothbergerSelected_def (J : ℕ → Set (OpenTuple X)) (C : ℕ → Set X) :
    vietorisRothbergerSelected J C =
      ⋃ n, {v ∈ J n | (⋂ i, (v.sets i)ᶜ) ⊆ C n ∧ ∀ i, ¬ v.sets i ⊆ C n} := by rfl

@[simp, grind =]
theorem mem_vietorisRothbergerSelected_iff {J : ℕ → Set (OpenTuple X)} {C : ℕ → Set X}
    {v : OpenTuple X} :
    v ∈ vietorisRothbergerSelected J C ↔
      ∃ n, v ∈ J n ∧ (⋂ i, (v.sets i)ᶜ) ⊆ C n ∧ ∀ i, ¬ v.sets i ⊆ C n := by
  simp only [vietorisRothbergerSelected_def, mem_iUnion, mem_ofPred_eq]

/-- Selected Fell-tuple subfamily in $\mathbf{SF}_M$ and $\mathbf{AF}_M$. -/
def fellMengerSelected (J : ℕ → Set (FellTuple X)) (𝒲 : ℕ → Set (Set X)) : Set (FellTuple X) :=
  ⋃ n, {t ∈ J n | ∃ W ∈ 𝒲 n, t.compact ⊆ W ∧ ∀ i, ¬ t.sets i ⊆ W}

theorem fellMengerSelected_def (J : ℕ → Set (FellTuple X)) (𝒲 : ℕ → Set (Set X)) :
    fellMengerSelected J 𝒲 =
      ⋃ n, {t ∈ J n | ∃ W ∈ 𝒲 n, t.compact ⊆ W ∧ ∀ i, ¬ t.sets i ⊆ W} := by rfl

@[simp, grind =]
theorem mem_fellMengerSelected_iff {J : ℕ → Set (FellTuple X)} {𝒲 : ℕ → Set (Set X)}
    {t : FellTuple X} :
    t ∈ fellMengerSelected J 𝒲 ↔
      ∃ n, t ∈ J n ∧ ∃ W ∈ 𝒲 n, t.compact ⊆ W ∧ ∀ i, ¬ t.sets i ⊆ W := by
  simp only [fellMengerSelected_def, mem_iUnion, mem_ofPred_eq]

/-- Selected Fell-tuple subfamily in $\mathbf{SF}_R$ and $\mathbf{AF}_R$. -/
def fellRothbergerSelected (J : ℕ → Set (FellTuple X)) (K : ℕ → Set X) : Set (FellTuple X) :=
  ⋃ n, {t ∈ J n | t.compact ⊆ K n ∧ ∀ i, ¬ t.sets i ⊆ K n}

theorem fellRothbergerSelected_def (J : ℕ → Set (FellTuple X)) (K : ℕ → Set X) :
    fellRothbergerSelected J K =
      ⋃ n, {t ∈ J n | t.compact ⊆ K n ∧ ∀ i, ¬ t.sets i ⊆ K n} := by rfl

@[simp, grind =]
theorem mem_fellRothbergerSelected_iff {J : ℕ → Set (FellTuple X)} {K : ℕ → Set X}
    {t : FellTuple X} :
    t ∈ fellRothbergerSelected J K ↔
      ∃ n, t ∈ J n ∧ t.compact ⊆ K n ∧ ∀ i, ¬ t.sets i ⊆ K n := by
  simp only [fellRothbergerSelected_def, mem_iUnion, mem_ofPred_eq]

/-- Vietoris combinatorial principle $\mathbf{SV}_M(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
def SatisfiesSVM (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
    ∀ (𝒞 : ℕ → Set (Set X)), (∀ n, IsCVDeltaCover Δ (𝒞 n)) →
      ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒞 n ∧ (𝒱 n).Finite) ∧
        IsPiVNetwork Δ (vietorisMengerSelected J 𝒱)

theorem satisfiesSVM_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesSVM Δ = (∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
      ∀ (𝒞 : ℕ → Set (Set X)), (∀ n, IsCVDeltaCover Δ (𝒞 n)) →
        ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒞 n ∧ (𝒱 n).Finite) ∧
          IsPiVNetwork Δ (vietorisMengerSelected J 𝒱)) := by rfl

/-- Vietoris combinatorial principle $\mathbf{SV}_R(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
def SatisfiesSVR (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
    ∀ (𝒞 : ℕ → Set (Set X)), (∀ n, IsCVDeltaCover Δ (𝒞 n)) →
      ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒞 n) ∧
        IsPiVNetwork Δ (vietorisRothbergerSelected J C)

theorem satisfiesSVR_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesSVR Δ = (∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
      ∀ (𝒞 : ℕ → Set (Set X)), (∀ n, IsCVDeltaCover Δ (𝒞 n)) →
        ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒞 n) ∧
          IsPiVNetwork Δ (vietorisRothbergerSelected J C)) := by rfl

/-- Vietoris combinatorial principle $\mathbf{AV}_M(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
def SatisfiesAVM (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
    ∀ (𝒞 : Set (Set X)), IsCVDeltaCover Δ 𝒞 →
      ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒞 ∧ (𝒱 n).Finite) ∧
        IsPiVNetwork Δ (vietorisMengerSelected J 𝒱)

theorem satisfiesAVM_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesAVM Δ = (∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
      ∀ (𝒞 : Set (Set X)), IsCVDeltaCover Δ 𝒞 →
        ∃ 𝒱 : ℕ → Set (Set X), (∀ n, 𝒱 n ⊆ 𝒞 ∧ (𝒱 n).Finite) ∧
          IsPiVNetwork Δ (vietorisMengerSelected J 𝒱)) := by rfl

/-- Vietoris combinatorial principle $\mathbf{AV}_R(\Pi_V(\Delta), \Pi_V(\Delta))$. -/
def SatisfiesAVR (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
    ∀ (𝒞 : Set (Set X)), IsCVDeltaCover Δ 𝒞 →
      ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒞) ∧
        IsPiVNetwork Δ (vietorisRothbergerSelected J C)

theorem satisfiesAVR_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesAVR Δ = (∀ (J : ℕ → Set (OpenTuple X)), (∀ n, IsPiVNetwork Δ (J n)) →
      ∀ (𝒞 : Set (Set X)), IsCVDeltaCover Δ 𝒞 →
        ∃ C : ℕ → Set X, (∀ n, C n ∈ 𝒞) ∧
          IsPiVNetwork Δ (vietorisRothbergerSelected J C)) := by rfl

/-- Fell combinatorial principle $\mathbf{SF}_M(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
def SatisfiesSFM (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
    ∀ (𝒦 : ℕ → Set (Set X)), (∀ n, IsKFDeltaCover Δ (𝒦 n)) →
      ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ⊆ 𝒦 n ∧ (𝒲 n).Finite) ∧
        IsPiFNetwork Δ (fellMengerSelected J 𝒲)

theorem satisfiesSFM_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesSFM Δ = (∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
      ∀ (𝒦 : ℕ → Set (Set X)), (∀ n, IsKFDeltaCover Δ (𝒦 n)) →
        ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ⊆ 𝒦 n ∧ (𝒲 n).Finite) ∧
          IsPiFNetwork Δ (fellMengerSelected J 𝒲)) := by rfl

/-- Fell combinatorial principle $\mathbf{SF}_R(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
def SatisfiesSFR (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
    ∀ (𝒦 : ℕ → Set (Set X)), (∀ n, IsKFDeltaCover Δ (𝒦 n)) →
      ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦 n) ∧
        IsPiFNetwork Δ (fellRothbergerSelected J K)

theorem satisfiesSFR_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesSFR Δ = (∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
      ∀ (𝒦 : ℕ → Set (Set X)), (∀ n, IsKFDeltaCover Δ (𝒦 n)) →
        ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦 n) ∧
          IsPiFNetwork Δ (fellRothbergerSelected J K)) := by rfl

/-- Fell combinatorial principle $\mathbf{AF}_M(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
def SatisfiesAFM (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
    ∀ (𝒦 : Set (Set X)), IsKFDeltaCover Δ 𝒦 →
      ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ⊆ 𝒦 ∧ (𝒲 n).Finite) ∧
        IsPiFNetwork Δ (fellMengerSelected J 𝒲)

theorem satisfiesAFM_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesAFM Δ = (∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
      ∀ (𝒦 : Set (Set X)), IsKFDeltaCover Δ 𝒦 →
        ∃ 𝒲 : ℕ → Set (Set X), (∀ n, 𝒲 n ⊆ 𝒦 ∧ (𝒲 n).Finite) ∧
          IsPiFNetwork Δ (fellMengerSelected J 𝒲)) := by rfl

/-- Fell combinatorial principle $\mathbf{AF}_R(\Pi_F(\Delta), \Pi_F(\Delta))$. -/
def SatisfiesAFR (Δ : Set (NonemptyCloseds X)) : Prop :=
  ∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
    ∀ (𝒦 : Set (Set X)), IsKFDeltaCover Δ 𝒦 →
      ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦) ∧
        IsPiFNetwork Δ (fellRothbergerSelected J K)

theorem satisfiesAFR_def (Δ : Set (NonemptyCloseds X)) :
    SatisfiesAFR Δ = (∀ (J : ℕ → Set (FellTuple X)), (∀ n, IsPiFNetwork Δ (J n)) →
      ∀ (𝒦 : Set (Set X)), IsKFDeltaCover Δ 𝒦 →
        ∃ K : ℕ → Set X, (∀ n, K n ∈ 𝒦) ∧
          IsPiFNetwork Δ (fellRothbergerSelected J K)) := by rfl

end Papers.arxiv_2301_11534
