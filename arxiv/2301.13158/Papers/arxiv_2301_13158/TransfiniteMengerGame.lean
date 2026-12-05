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

public import Papers.arxiv_2301_13158.MengerGame
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
import Mathlib.Topology.Order
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Winning Strategies in the Transfinite Menger Game

Formalization of the transfinite Menger game $\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{A},
\mathcal{B})$ and its characterizations in Section 4 (`\label{sec:Bob}`, *When Bob has a winning
strategy in the Menger game*) of Boaz Tsaban, *"Selection principles and proofs from the Book"*
(`arXiv:2301.13158`, `23-01-30BookPfsII.tex` lines 839–870 and 932), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `FinSelectionStrategyOrd`, `IsLegalFinSelectionStrategyOrd`, `HasBobWinningStrategyOrd`,
  `HasBobWinningStrategyOrd.mono`, `HasBobWinningStrategyOrd.mono_ord`,
  `hasBobWinningStrategyOrd_omega0_iff_nat`: transfinite finite-selection games of ordinal length
  $\alpha$, ordinal monotonicity, and equivalence with `HasBobWinningStrategyNat` at length
  $\omega$.
- `exists_ordBasisTree_iUnion_iInter`, `card_ordNode_eq_sum_pow`: ordinal-length Scheepers
  basis-cover tree, its `op`-generalized covering decomposition, and its exact node cardinality.
- `exists_relativelyCompact_union_of_bobWinningStrategyOrd_unconditional`,
  `exists_compact_union_of_bobWinningStrategyOrd_unconditional`,
  `exists_relativelyCompact_union_of_bobWinningStrategyOrd`,
  `exists_bobWinningStrategyOrd_topologicalWeight_of_relativelyCompact_union`,
  `exists_bobWinningStrategyOrd_topologicalWeight_of_compact_union`,
  `hasBobWinningStrategyOrd_topologicalWeight_iff_exists_compact_union`: Theorem 4.4, splitting
  the unconditional backward implication, the unconditional ZFC tree-cardinality forward bounds,
  and the sharp forward equivalence under cardinal-power closure and regularity.
- `exists_relativelyAlmostCompact_union_of_bobWinningStrategyOrd_closureOpenCovers_unconditional`,
  `exists_relativelyAlmostCompact_union_of_bobWinningStrategyOrd_closureOpenCovers`,
  `exists_bobWinningStrategyOrd_closureOpenCovers_of_relativelyAlmostCompact_union`,
  `hasBobWinningStrategyOrd_closureOpenCovers_iff_exists_relativelyAlmostCompact_union`,
  `exists_relativelyAlmostCompact_union_of_bobWinningStrategyNat_closureOpenCovers`: transfinite
  and $\omega$-length almost Menger analogues without separation hypotheses.
- `topologicalWeight_eq_card_of_discreteTopology`,
  `not_hasBobWinningStrategyNat_of_discreteTopology_not_countable`,
  `converse_corMgame2_false_discrete_alephOne`, `hasBobWinningStrategyNat_properOpenCovers_nat`,
  `not_hasBobWinningStrategyNat_properOpenCovers_baire`,
  `hasBobWinningStrategyOrd_topologicalWeight_iff_exists_compact_union_nat`,
  `not_cardinal_power_le_of_aleph_omega0`,
  `topologicalWeight_lt_card_ordNode_discrete_aleph_omega0`,
  `not_cardinal_power_le_aleph_one_of_aleph_one_lt_continuum`: counterexample to the converse of
  Corollary 4.5 on $\omega_1$, joint-hypothesis and ordinary Menger witnesses on $\mathbb{N}$ and
  $\mathbb{N}^{\mathbb{N}}$, and ZFC basis-tree cardinality disproofs for
  `23-01-30BookPfsII.tex:855-856`.
-/

public section

namespace Papers.arxiv_2301_13158

universe u

open Set Topology TopologicalSpace
open scoped Cardinal Ordinal

/-! ### The transfinite Menger game $\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{A}, \mathcal{B})$ -/

section TransfiniteMengerGames

/-- A strategy for Bob in the transfinite finite-selection game
$\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{A}, \mathcal{B})$ of ordinal length $\alpha$: at
inning $\beta < \alpha$, given Alice's moves $(U_\gamma)_{\gamma \le \beta}$, Bob selects a
finite family $\mathcal{F}_\beta$. -/
abbrev FinSelectionStrategyOrd (X : Type*) (α : Ordinal.{u}) : Type _ :=
  ∀ (β : Ordinal.{u}), β < α → (∀ γ ≤ β, Set (Set X)) → Finset (Set X)

/-- A transfinite strategy `σ` is **legal** for $\mathcal{A}$ if whenever Alice's moves
$(U_\gamma)_{\gamma \le \beta}$ all belong to $\mathcal{A}$, Bob's response satisfies
$\sigma_\beta((U_\gamma)_{\gamma \le \beta}) \subseteq U_\beta$. -/
def IsLegalFinSelectionStrategyOrd {X : Type*} {α : Ordinal.{u}} (𝒜 : Set (Set (Set X)))
    (σ : FinSelectionStrategyOrd X α) : Prop :=
  ∀ (β : Ordinal.{u}) (hβ : β < α) (u : ∀ γ ≤ β, Set (Set X)),
    (∀ γ (hγ : γ ≤ β), u γ hγ ∈ 𝒜) → (σ β hβ u : Set (Set X)) ⊆ u β le_rfl

theorem isLegalFinSelectionStrategyOrd_def {X : Type*} {α : Ordinal.{u}}
    (𝒜 : Set (Set (Set X))) (σ : FinSelectionStrategyOrd X α) :
    IsLegalFinSelectionStrategyOrd 𝒜 σ =
      (∀ (β : Ordinal.{u}) (hβ : β < α) (u : ∀ γ ≤ β, Set (Set X)),
        (∀ γ (hγ : γ ≤ β), u γ hγ ∈ 𝒜) → (σ β hβ u : Set (Set X)) ⊆ u β le_rfl) := by rfl

@[simp, grind =]
theorem isLegalFinSelectionStrategyOrd_iff {X : Type*} {α : Ordinal.{u}}
    {𝒜 : Set (Set (Set X))} {σ : FinSelectionStrategyOrd X α} :
    IsLegalFinSelectionStrategyOrd 𝒜 σ ↔
      ∀ (β : Ordinal.{u}) (hβ : β < α) (u : ∀ γ ≤ β, Set (Set X)),
        (∀ γ (hγ : γ ≤ β), u γ hγ ∈ 𝒜) → (σ β hβ u : Set (Set X)) ⊆ u β le_rfl := by rfl

/-- Bob has a winning strategy in the transfinite finite-selection game
$\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{A}, \mathcal{B})$ of ordinal length $\alpha$. -/
def HasBobWinningStrategyOrd {X : Type*} (𝒜 ℬ : Set (Set (Set X)))
    (α : Ordinal.{u}) : Prop :=
  ∃ σ : FinSelectionStrategyOrd X α, IsLegalFinSelectionStrategyOrd 𝒜 σ ∧
    ∀ U : ∀ β < α, Set (Set X), (∀ β (hβ : β < α), U β hβ ∈ 𝒜) →
      (⋃ (β : Ordinal.{u}) (hβ : β < α),
        (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))) ∈ ℬ

theorem hasBobWinningStrategyOrd_def {X : Type*} (𝒜 ℬ : Set (Set (Set X)))
    (α : Ordinal.{u}) :
    HasBobWinningStrategyOrd 𝒜 ℬ α =
      (∃ σ : FinSelectionStrategyOrd X α, IsLegalFinSelectionStrategyOrd 𝒜 σ ∧
        ∀ U : ∀ β < α, Set (Set X), (∀ β (hβ : β < α), U β hβ ∈ 𝒜) →
          (⋃ (β : Ordinal.{u}) (hβ : β < α),
            (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))) ∈ ℬ) := by rfl

@[simp, grind =]
theorem hasBobWinningStrategyOrd_iff {X : Type*} {𝒜 ℬ : Set (Set (Set X))}
    {α : Ordinal.{u}} :
    HasBobWinningStrategyOrd 𝒜 ℬ α ↔
      ∃ σ : FinSelectionStrategyOrd X α, IsLegalFinSelectionStrategyOrd 𝒜 σ ∧
        ∀ U : ∀ β < α, Set (Set X), (∀ β (hβ : β < α), U β hβ ∈ 𝒜) →
          (⋃ (β : Ordinal.{u}) (hβ : β < α),
            (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))) ∈ ℬ := by rfl

/-- Monotonicity of `HasBobWinningStrategyOrd` under shrinking $\mathcal{A}$ and enlarging
$\mathcal{B}$. -/
theorem HasBobWinningStrategyOrd.mono {X : Type*} {α : Ordinal.{u}}
    {𝒜 𝒜' ℬ ℬ' : Set (Set (Set X))} (h : HasBobWinningStrategyOrd 𝒜 ℬ α)
    (h𝒜 : 𝒜' ⊆ 𝒜) (hℬ : ℬ ⊆ ℬ') :
    HasBobWinningStrategyOrd 𝒜' ℬ' α := by
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyOrd_iff.mp h
  refine hasBobWinningStrategyOrd_iff.mpr ⟨σ, fun β hβ u hu ↦ ?_, fun U hU ↦ ?_⟩
  · exact (isLegalFinSelectionStrategyOrd_iff.mp hleg) β hβ u fun γ hγ ↦ h𝒜 (hu γ hγ)
  · exact hℬ (hwin U fun β hβ ↦ h𝒜 (hU β hβ))

/-- If $\alpha_1 \le \alpha_2$ and Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{\alpha_1}(\mathcal{A}, \mathcal{B})$, then Bob has a winning
strategy in $\mathsf{G}_{\mathrm{fin}}^{\alpha_2}(\mathcal{A}, \mathcal{B})$ by following his
winning strategy for the first $\alpha_1$ innings and playing $\emptyset$ thereafter. -/
theorem HasBobWinningStrategyOrd.mono_ord {X : Type*} {𝒜 ℬ : Set (Set (Set X))}
    {α₁ α₂ : Ordinal.{u}} (hα : α₁ ≤ α₂) (h : HasBobWinningStrategyOrd 𝒜 ℬ α₁) :
    HasBobWinningStrategyOrd 𝒜 ℬ α₂ := by
  classical
  obtain ⟨σ₁, hleg₁, hwin₁⟩ := hasBobWinningStrategyOrd_iff.mp h
  let σ₂ : FinSelectionStrategyOrd X α₂ := fun β _ u ↦
    if hβ₁ : β < α₁ then σ₁ β hβ₁ (fun γ hγ ↦ u γ hγ) else ∅
  refine hasBobWinningStrategyOrd_iff.mpr ⟨σ₂, fun β _ u hu ↦ ?_, fun U hU ↦ ?_⟩
  · dsimp only [σ₂]; split_ifs with hβ₁
    · exact (isLegalFinSelectionStrategyOrd_iff.mp hleg₁) β hβ₁ (fun γ hγ ↦ u γ hγ)
        (fun γ hγ ↦ hu γ hγ)
    · simp
  · have heq : (⋃ (β : Ordinal.{u}) (hβ : β < α₂),
          (σ₂ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))) =
        (⋃ (β : Ordinal.{u}) (hβ : β < α₁),
          (σ₁ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ (lt_of_lt_of_le hβ hα))) :
            Set (Set X))) := by
      ext W; simp only [mem_iUnion, σ₂]
      refine ⟨?_, fun ⟨β, hβ₁, hW⟩ ↦
        ⟨β, lt_of_lt_of_le hβ₁ hα, by simp only [hβ₁, ↓reduceDIte]; exact hW⟩⟩
      rintro ⟨β, _, hW⟩; split_ifs at hW with hβ₁
      · exact ⟨β, hβ₁, hW⟩
      · simp at hW
    rw [heq]
    exact hwin₁ (fun β hβ ↦ U β (lt_of_lt_of_le hβ hα)) (fun β hβ ↦ hU β (lt_of_lt_of_le hβ hα))

private noncomputable def toNatOrd (β : Ordinal.{u}) : ℕ := by
  classical exact if h : β < Ordinal.omega0 then (Ordinal.lt_omega0.mp h).choose else 0

private lemma natCast_toNatOrd {β : Ordinal.{u}} (hβ : β < Ordinal.omega0) :
    ((toNatOrd β : ℕ) : Ordinal.{u}) = β := by
  classical dsimp only [toNatOrd]; simp only [hβ, ↓reduceDIte]
  exact (Ordinal.lt_omega0.mp hβ).choose_spec.symm

private lemma toNatOrd_natCast (n : ℕ) : toNatOrd (n : Ordinal.{u}) = n :=
  Nat.cast_injective (natCast_toNatOrd (Ordinal.natCast_lt_omega0 n))

private lemma ord_history_eq {X : Type*} {β₁ β₂ : Ordinal.{u}} (hβ : β₁ = β₂)
    (u : ∀ γ ≤ β₂, Set (Set X)) : u β₁ (le_of_eq hβ) = u β₂ le_rfl := by
  subst hβ; rfl

private lemma stratNat_eq_of_len_eq {X : Type*} (σ : FinSelectionStrategyNat X)
    {m n : ℕ} (hmn : m = n) (u : Fin (m + 1) → Set (Set X)) (v : Fin (n + 1) → Set (Set X))
    (huv : ∀ (k : ℕ) (hm : k < m + 1) (hn : k < n + 1), u ⟨k, hm⟩ = v ⟨k, hn⟩) :
    σ m u = σ n v := by
  subst hmn; congr 1; funext ⟨k, hk⟩; exact huv k hk hk

/-- The transfinite game $\mathsf{G}_{\mathrm{fin}}^\omega(\mathcal{A}, \mathcal{B})$ of length
$\omega$ is equivalent to the ordinary sequential game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{A}, \mathcal{B})$. -/
theorem hasBobWinningStrategyOrd_omega0_iff_nat {X : Type*} {𝒜 ℬ : Set (Set (Set X))} :
    HasBobWinningStrategyOrd 𝒜 ℬ Ordinal.omega0.{u} ↔ HasBobWinningStrategyNat 𝒜 ℬ := by
  constructor
  · intro h
    obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyOrd_iff.mp h
    let mkIdx : ∀ (n : ℕ) (γ : Ordinal.{u}), γ ≤ (n : Ordinal.{u}) → Fin (n + 1) :=
      fun n γ hγ ↦ ⟨toNatOrd γ, Nat.lt_succ_of_le (Nat.cast_le.mp (by
        have hγlt := lt_of_le_of_lt hγ (Ordinal.natCast_lt_omega0 n)
        rwa [natCast_toNatOrd hγlt]))⟩
    let σ' : FinSelectionStrategyNat X := fun n u ↦
      σ (n : Ordinal.{u}) (Ordinal.natCast_lt_omega0 n) fun γ hγ ↦ u (mkIdx n γ hγ)
    refine hasBobWinningStrategyNat_iff.mpr
      ⟨σ', isLegalFinSelectionStrategyNat_iff.mpr fun n u hu ↦ ?_, fun U hU ↦ ?_⟩
    · have hsub := (isLegalFinSelectionStrategyOrd_iff.mp hleg) (n : Ordinal.{u})
        (Ordinal.natCast_lt_omega0 n) (fun γ hγ ↦ u (mkIdx n γ hγ)) (fun γ _ ↦ hu _)
      simpa [σ', mkIdx, toNatOrd_natCast, Fin.last] using hsub
    · have heq : (⋃ n : ℕ, (σ' n (fun i ↦ U i.1) : Set (Set X))) =
          (⋃ (β : Ordinal.{u}) (hβ : β < Ordinal.omega0),
            (σ β hβ (fun γ _ ↦ U (toNatOrd γ)) : Set (Set X))) := by
        ext W; simp only [mem_iUnion, σ', mkIdx]
        refine ⟨fun ⟨n, hW⟩ ↦ ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n,
          by simpa only [toNatOrd_natCast] using hW⟩, fun ⟨β, hβ, hW⟩ ↦ ⟨toNatOrd β, ?_⟩⟩
        have hβeq : ((toNatOrd β : ℕ) : Ordinal.{u}) = β := natCast_toNatOrd hβ
        generalize_proofs hlt
        have hstep : (σ ((toNatOrd β : ℕ) : Ordinal.{u}) hlt (fun γ _ ↦ U (toNatOrd γ)) :
            Set (Set X)) = (σ β hβ (fun γ _ ↦ U (toNatOrd γ)) : Set (Set X)) := by
          revert hlt; rw [hβeq]; intro _; rfl
        rw [hstep]; exact hW
      rw [heq]; exact hwin (fun β _ ↦ U (toNatOrd β)) (fun β _ ↦ hU _)
  · intro h
    obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
    let mkOrdLe : ∀ (β : Ordinal.{u}) (hβ : β < Ordinal.omega0) (i : Fin (toNatOrd β + 1)),
        (i.1 : Ordinal.{u}) ≤ β := fun β hβ i ↦
      le_trans (Nat.cast_le.mpr (Nat.le_of_lt_succ i.2)) (le_of_eq (natCast_toNatOrd hβ))
    let σ' : FinSelectionStrategyOrd X Ordinal.omega0.{u} := fun β hβ u ↦
      σ (toNatOrd β) fun i ↦ u (i.1 : Ordinal.{u}) (mkOrdLe β hβ i)
    refine hasBobWinningStrategyOrd_iff.mpr ⟨σ', fun β hβ u hu ↦ ?_, fun U hU ↦ ?_⟩
    · have hsub := (isLegalFinSelectionStrategyNat_iff.mp hleg) (toNatOrd β)
        (fun i ↦ u (i.1 : Ordinal.{u}) (mkOrdLe β hβ i)) (fun i ↦ hu _ _)
      exact ord_history_eq (natCast_toNatOrd hβ) u ▸ hsub
    · have heq : (⋃ (β : Ordinal.{u}) (hβ : β < Ordinal.omega0),
            (σ' β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))) =
          (⋃ n : ℕ, (σ n (fun i ↦ U (i.1 : Ordinal.{u})
            (Ordinal.natCast_lt_omega0 i.1)) : Set (Set X))) := by
        ext W; simp only [mem_iUnion, σ']
        refine ⟨fun ⟨β, _, hW⟩ ↦ ⟨toNatOrd β, hW⟩, fun ⟨n, hW⟩ ↦
          ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n, ?_⟩⟩
        have hstep := stratNat_eq_of_len_eq σ (toNatOrd_natCast n)
          (fun i : Fin (toNatOrd (n : Ordinal.{u}) + 1) ↦
            U (i.1 : Ordinal.{u}) (lt_of_le_of_lt (mkOrdLe _ (Ordinal.natCast_lt_omega0 n) i)
              (Ordinal.natCast_lt_omega0 n)))
          (fun i : Fin (n + 1) ↦ U (i.1 : Ordinal.{u}) (Ordinal.natCast_lt_omega0 i.1))
          (fun _ _ _ ↦ rfl)
        rw [hstep]; exact hW
      rw [heq]
      exact hwin (fun n ↦ U (n : Ordinal.{u}) (Ordinal.natCast_lt_omega0 n))
        (fun n ↦ hU (n : Ordinal.{u}) (Ordinal.natCast_lt_omega0 n))

end TransfiniteMengerGames

/-! ### Ordinal basis tree and generalized `op`-covering decomposition -/

section OrdBasisTrees

private lemma exists_basisRefinement {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ 𝒱 : basisOpenCovers ℬ, ∀ B ∈ 𝒱.1, ∃ U ∈ 𝒰, B ⊆ U := by
  let 𝒱 : Set (Set X) := {B ∈ ℬ | ∃ U ∈ 𝒰, B ⊆ U}
  have h𝒱cov : ⋃₀ 𝒱 = Set.univ := eq_univ_iff_forall.mpr fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hcov ▸ mem_univ x)
    obtain ⟨B, hBℬ, hxB, hBU⟩ := hℬ.exists_subset_of_mem_open hxU (hopen U hU)
    exact mem_sUnion.mpr ⟨B, ⟨hBℬ, U, hU, hBU⟩, hxB⟩
  exact ⟨⟨𝒱, mem_basisOpenCovers_iff.mpr ⟨fun _ hB ↦ hB.1, h𝒱cov⟩⟩, fun _ hB ↦ hB.2⟩

private lemma exists_properBasisRefinement {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    {𝒰 : Set (Set X)} (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcov : ⋃₀ 𝒰 = Set.univ)
    (huniv : Set.univ ∉ 𝒰) :
    ∃ 𝒱 ∈ basisOpenCovers ℬ ∩ properOpenCovers X, ∀ B ∈ 𝒱, ∃ U ∈ 𝒰, B ⊆ U := by
  obtain ⟨𝒱, href⟩ := exists_basisRefinement hℬ hopen hcov
  have h𝒱 := mem_basisOpenCovers_iff.mp 𝒱.2
  refine ⟨𝒱.1, ⟨𝒱.2, mem_properOpenCovers_iff.mpr ⟨fun B hB ↦ hℬ.isOpen (h𝒱.1 hB),
    isProperCover_iff.mpr ⟨h𝒱.2, fun huniv𝒱 ↦ ?_⟩⟩⟩, href⟩
  obtain ⟨U, hU, hsub⟩ := href Set.univ huniv𝒱
  exact huniv (eq_univ_of_univ_subset hsub ▸ hU)

private lemma iInter_properBasis_cover_aux {X : Type*} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ)
    (op : Set X → Set X) (hop_mono : ∀ B U, B ⊆ U → op B ⊆ op U)
    (hop_univ : ∀ x : X, x ∈ op Set.univ)
    (σ : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} → Finset (Set X))
    (hσ : ∀ 𝒱, (σ 𝒱 : Set (Set X)) ⊆ 𝒱.1.1) :
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧
        (⋂ 𝒱 : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X},
          ⋃ B ∈ (σ 𝒱 : Set (Set X)), op B) ⊆ ⋃ U ∈ ℱ, op U := by
  classical
  intro 𝒰 hopen hcov
  by_cases huniv : Set.univ ∈ 𝒰
  · exact ⟨{Set.univ}, singleton_subset_iff.mpr huniv, finite_singleton _,
      fun x _ ↦ mem_iUnion₂.mpr ⟨Set.univ, mem_singleton _, hop_univ x⟩⟩
  · obtain ⟨𝒱, h𝒱, href⟩ := exists_properBasisRefinement hℬ hopen hcov huniv
    let 𝒱' : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} := ⟨⟨𝒱, h𝒱.1⟩, h𝒱.2⟩
    choose f hfU hfsub using fun B : σ 𝒱' ↦ href B.1 (hσ 𝒱' B.2)
    let ℱ : Finset (Set X) := (σ 𝒱').attach.image f
    refine ⟨(ℱ : Set (Set X)), fun U hU ↦ ?_, Finset.finite_toSet ℱ, fun x hx ↦ ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hU; obtain ⟨B, _, rfl⟩ := hU; exact hfU B
    · obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (mem_iInter.mp hx 𝒱')
      exact mem_iUnion₂.mpr ⟨f ⟨B, hB⟩,
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_attach _ _)),
        hop_mono B (f ⟨B, hB⟩) (hfsub ⟨B, hB⟩) hxB⟩

/-- Coerce a finite family of subsets of $X$ down to a `Finset ↥ℬ` by filtering membership in
`ℬ`. -/
private noncomputable def liftBasisFinset {X : Type*} (ℬ : Set (Set X))
    (F : Finset (Set X)) : Finset ↥ℬ := by
  classical exact F.subtype (· ∈ ℬ)

private lemma liftBasisFinset_def {X : Type*} (ℬ : Set (Set X)) (F : Finset (Set X)) :
    liftBasisFinset ℬ F = by classical exact F.subtype (· ∈ ℬ) := by rfl

private lemma coe_liftBasisFinset {X : Type*} {ℬ : Set (Set X)} {F : Finset (Set X)}
    (hF : (F : Set (Set X)) ⊆ ℬ) :
    ((liftBasisFinset ℬ F).image Subtype.val : Set (Set X)) = (F : Set (Set X)) := by
  classical
  ext U
  simp only [liftBasisFinset_def, Finset.coe_image, mem_image, Finset.mem_subtype,
    Subtype.exists, exists_and_right, exists_eq_right, Finset.mem_coe]
  exact ⟨fun ⟨_, hU⟩ ↦ hU, fun hU ↦ ⟨hF hU, hU⟩⟩

/-- Given a tree assignment `cover` of basis covers, assemble Alice's history up to step `t`
along branch `br : Set.Iic t → Finset ↥ℬ`, placing `𝒲` at inning `t`. -/
private noncomputable def ordBranchPlay {X : Type u} {ℬ : Set (Set X)} {α : Ordinal.{u}}
    (cover : (Σ (t : α.ToType), (Set.Iic t → Finset ↥ℬ)) → basisOpenCovers ℬ)
    (t : α.ToType) (br : Set.Iic t → Finset ↥ℬ) (𝒲 : basisOpenCovers ℬ) :
    ∀ γ ≤ (Ordinal.ToType.mk.symm t : Set.Iio α).1, Set (Set X) :=
  let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
  fun γ _ ↦ if hlt : γ < (eΘ t).1 then
    let s : α.ToType := eΘ.symm ⟨γ, Set.mem_Iio.mpr (lt_trans hlt (Set.mem_Iio.mp (eΘ t).2))⟩
    have hst : s < t := eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact hlt)
    (cover ⟨s, fun δ ↦ br ⟨δ.1, le_trans δ.2 (le_of_lt hst)⟩⟩).1
  else 𝒲.1

private lemma ordBranchPlay_def {X : Type u} {ℬ : Set (Set X)} {α : Ordinal.{u}}
    (cover : (Σ (t : α.ToType), (Set.Iic t → Finset ↥ℬ)) → basisOpenCovers ℬ)
    (t : α.ToType) (br : Set.Iic t → Finset ↥ℬ) (𝒲 : basisOpenCovers ℬ) :
    ordBranchPlay cover t br 𝒲 =
      (let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
      fun γ _ ↦ if hlt : γ < (eΘ t).1 then
        let s : α.ToType := eΘ.symm ⟨γ, Set.mem_Iio.mpr (lt_trans hlt (Set.mem_Iio.mp (eΘ t).2))⟩
        have hst : s < t := eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact hlt)
        (cover ⟨s, fun δ ↦ br ⟨δ.1, le_trans δ.2 (le_of_lt hst)⟩⟩).1
      else 𝒲.1) := by rfl

/-- An ordinal-indexed Scheepers basis-cover tree for a strategy `σ` of ordinal length `α` on a
topological basis `ℬ`: each node `(t, br)` stores a proper basis cover `cover ⟨t, br⟩` such that
for any proper basis cover `𝒱`, `cover` witnesses Bob's response fiber at `(t, pref)`. -/
private structure OrdBasisTree {X : Type u} [TopologicalSpace X]
    (ℬ : Set (Set X)) (α : Ordinal.{u})
    (σ : FinSelectionStrategyOrd X α) (𝒰₀ : basisOpenCovers ℬ) where
  /-- The basis cover assigned to each branch prefix up to ordinal index `t`. -/
  cover : (Σ (t : α.ToType), (Set.Iic t → Finset ↥ℬ)) → basisOpenCovers ℬ
  /-- Every cover assigned in the tree is a proper open cover of $X$. -/
  cover_mem_proper : ∀ b, (cover b).1 ∈ properOpenCovers X
  /-- Fiber-representative specification of `cover` against every proper basis cover `𝒱`. -/
  cover_spec : ∀ (t : α.ToType) (pref : Set.Iio t → Finset ↥ℬ) (𝒱 : basisOpenCovers ℬ),
    𝒱.1 ∈ properOpenCovers X →
      let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
      let extBr : Finset ↥ℬ → Set.Iic t → Finset ↥ℬ := fun a δ ↦
        if hlt : δ.1 < t then pref ⟨δ.1, hlt⟩ else a
      let a := liftBasisFinset ℬ
        (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (ordBranchPlay cover t (extBr default) 𝒱))
      (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (ordBranchPlay cover t (extBr a) 𝒱) :
        Set (Set X)) =
      (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
        (ordBranchPlay cover t (extBr a) (cover ⟨t, extBr a⟩)) : Set (Set X))

/-- Transfinite recursive construction of an `OrdBasisTree` from any legal strategy `σ` for
`properOpenCovers X` and an initial proper basis cover `𝒰₀`. -/
private noncomputable def buildOrdBasisTree {X : Type u} [TopologicalSpace X]
    {ℬ : Set (Set X)} {α : Ordinal.{u}} (σ : FinSelectionStrategyOrd X α)
    (hleg : IsLegalFinSelectionStrategyOrd (properOpenCovers X) σ)
    (𝒰₀ : basisOpenCovers ℬ) (h𝒰₀ : 𝒰₀.1 ∈ properOpenCovers X) :
    OrdBasisTree ℬ α σ 𝒰₀ := by
  classical
  let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
  let Pℬ : Set (basisOpenCovers ℬ) := {𝒱 | 𝒱.1 ∈ properOpenCovers X}
  let mkPlay : ∀ (t : α.ToType),
      (∀ s < t, (Set.Iic s → Finset ↥ℬ) → basisOpenCovers ℬ) →
      (Set.Iic t → Finset ↥ℬ) → basisOpenCovers ℬ → ∀ γ ≤ (eΘ t).1, Set (Set X) :=
    fun t prev br 𝒲 γ _ ↦ if hlt : γ < (eΘ t).1 then
      let s : α.ToType := eΘ.symm ⟨γ, Set.mem_Iio.mpr (lt_trans hlt (Set.mem_Iio.mp (eΘ t).2))⟩
      have hst : s < t := eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact hlt)
      (prev s hst fun δ ↦ br ⟨δ.1, le_trans δ.2 (le_of_lt hst)⟩).1
    else 𝒲.1
  let step : ∀ (t : α.ToType),
      (∀ s < t, (Set.Iic s → Finset ↥ℬ) → basisOpenCovers ℬ) →
      (Set.Iic t → Finset ↥ℬ) → basisOpenCovers ℬ := fun t prev br ↦
    let top : Set.Iic t := ⟨t, Set.mem_Iic.mpr le_rfl⟩
    let fiber : Set (basisOpenCovers ℬ) :=
      {𝒱 ∈ Pℬ | liftBasisFinset ℬ
        (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t prev br 𝒱)) = br top}
    if hfib : fiber.Nonempty then hfib.choose else 𝒰₀
  let recCover := WellFounded.fix wellFounded_lt step
  have hrec_eq : ∀ t br, recCover t br = step t (fun s _ ↦ recCover s) br :=
    fun t br ↦ congrFun (WellFounded.fix_eq wellFounded_lt step t) br
  have hcover_mem : ∀ b : Σ (t : α.ToType), (Set.Iic t → Finset ↥ℬ), recCover b.1 b.2 ∈ Pℬ := by
    rintro ⟨t, br⟩; rw [hrec_eq]; dsimp only [step]
    split_ifs with hfib; exacts [hfib.choose_spec.1, h𝒰₀]
  have hmkPlay_eq : ∀ t br 𝒲,
      mkPlay t (fun s _ ↦ recCover s) br 𝒲 = ordBranchPlay (fun b ↦ recCover b.1 b.2) t br 𝒲 :=
    fun _ _ _ ↦ rfl
  refine ⟨fun b ↦ recCover b.1 b.2, hcover_mem, fun t pref 𝒱 h𝒱 ↦ ?_⟩
  dsimp only; rw [← hmkPlay_eq]
  let extBr : Finset ↥ℬ → Set.Iic t → Finset ↥ℬ := fun a δ ↦
    if hlt : δ.1 < t then pref ⟨δ.1, hlt⟩ else a
  have hplay_indep : ∀ (a₁ a₂ : Finset ↥ℬ) (𝒲 : basisOpenCovers ℬ),
      mkPlay t (fun s _ ↦ recCover s) (extBr a₁) 𝒲 =
      mkPlay t (fun s _ ↦ recCover s) (extBr a₂) 𝒲 := fun a₁ a₂ 𝒲 ↦ by
    funext γ _; dsimp only [mkPlay]; split_ifs with hlt
    · congr 2; funext δ
      have hδlt : δ.1 < t := lt_of_le_of_lt δ.2
        (eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact hlt))
      simp [extBr, hδlt]
    · rfl
  let a := liftBasisFinset ℬ
    (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t (fun s _ ↦ recCover s) (extBr default) 𝒱))
  have ha_eq : a = liftBasisFinset ℬ
      (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t (fun s _ ↦ recCover s) (extBr a) 𝒱)) := by
    change liftBasisFinset ℬ
        (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t (fun s _ ↦ recCover s) (extBr default) 𝒱)) =
      liftBasisFinset ℬ
        (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t (fun s _ ↦ recCover s) (extBr a) 𝒱))
    rw [hplay_indep default a 𝒱]
  let top : Set.Iic t := ⟨t, Set.mem_Iic.mpr le_rfl⟩
  have hfib_ne : {𝒲 ∈ Pℬ | liftBasisFinset ℬ
      (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) (mkPlay t (fun s _ ↦ recCover s) (extBr a) 𝒲)) =
      extBr a top}.Nonempty :=
    ⟨𝒱, h𝒱, by simp only [top, extBr, lt_irrefl, ↓reduceDIte]; exact ha_eq.symm⟩
  have hcov_eq : recCover t (extBr a) = hfib_ne.choose := by
    rw [hrec_eq]; dsimp only [step]
    split_ifs with hfib
    · rfl
    · exact (hfib hfib_ne).elim
  have hlift_eq : liftBasisFinset ℬ
      (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
        (mkPlay t (fun s _ ↦ recCover s) (extBr a) (recCover t (extBr a)))) = a := by
    rw [hcov_eq]; have hspec := hfib_ne.choose_spec.2; simpa [top, extBr] using hspec
  let u₁ := mkPlay t (fun s _ ↦ recCover s) (extBr a) 𝒱
  have hsub₁ : (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) u₁ : Set (Set X)) ⊆ ℬ := by
    refine ((isLegalFinSelectionStrategyOrd_iff.mp hleg) (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
      u₁ fun γ _ ↦ ?_).trans
      (by simp only [u₁, mkPlay, lt_irrefl, ↓reduceDIte]; exact (mem_basisOpenCovers_iff.mp 𝒱.2).1)
    dsimp only [u₁, mkPlay]; split_ifs with hlt; exacts [hcover_mem ⟨_, _⟩, h𝒱]
  let u₂ := mkPlay t (fun s _ ↦ recCover s) (extBr a) (recCover t (extBr a))
  have hsub₂ : (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) u₂ : Set (Set X)) ⊆ ℬ := by
    refine ((isLegalFinSelectionStrategyOrd_iff.mp hleg) (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
      u₂ fun γ _ ↦ ?_).trans
      (by
        simp only [u₂, mkPlay, lt_irrefl, ↓reduceDIte]
        exact (mem_basisOpenCovers_iff.mp (recCover t (extBr a)).2).1)
    dsimp only [u₂, mkPlay]; split_ifs with hlt; exacts [hcover_mem ⟨_, _⟩, hcover_mem ⟨t, extBr a⟩]
  rw [← hmkPlay_eq, ← hmkPlay_eq]
  change ((σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) u₁ : Set (Set X)) =
    (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2) u₂ : Set (Set X)))
  rw [← coe_liftBasisFinset hsub₁, ← coe_liftBasisFinset hsub₂, hlift_eq, ha_eq]

private lemma ordBasisTree_sUnion_eq_univ {X : Type u} [TopologicalSpace X]
    {ℬ : Set (Set X)} {α : Ordinal.{u}} {σ : FinSelectionStrategyOrd X α}
    {𝒰₀ : basisOpenCovers ℬ} (T : OrdBasisTree ℬ α σ 𝒰₀)
    (body : Finset (Set X) → Set X)
    (hwin_cov : ∀ U : ∀ β < α, Set (Set X), (∀ β (hβ : β < α), U β hβ ∈ properOpenCovers X) →
      (⋃ (β : Ordinal.{u}) (hβ : β < α),
        body (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)))) = Set.univ) :
    let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
    (⋃ node : Σ (t : α.ToType), (Set.Iio t → Finset ↥ℬ),
      ⋂ a : Finset ↥ℬ,
        let extBr : Set.Iic node.1 → Finset ↥ℬ := fun δ ↦
          if hlt : δ.1 < node.1 then node.2 ⟨δ.1, hlt⟩ else a
        body (σ (eΘ node.1).1 (Set.mem_Iio.mp (eΘ node.1).2)
          (ordBranchPlay T.cover node.1 extBr (T.cover ⟨node.1, extBr⟩)))) =
      Set.univ := by
  classical
  dsimp only
  let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
  refine eq_univ_iff_forall.mpr fun x ↦ ?_
  by_contra hx; simp only [mem_iUnion, mem_iInter, not_exists, not_forall] at hx
  let stepF : ∀ (t : α.ToType), (∀ s < t, Finset ↥ℬ) → Finset ↥ℬ :=
    fun t prev ↦ (hx ⟨t, fun s ↦ prev s.1 s.2⟩).choose
  let f : α.ToType → Finset ↥ℬ := WellFounded.fix wellFounded_lt stepF
  let U : ∀ β < α, Set (Set X) :=
    fun β hβ ↦ (T.cover ⟨eΘ.symm ⟨β, Set.mem_Iio.mpr hβ⟩, fun δ ↦ f δ.1⟩).1
  obtain ⟨β, hW₁⟩ := mem_iUnion.mp
    ((hwin_cov U fun _ _ ↦ T.cover_mem_proper _) ▸ mem_univ x)
  obtain ⟨hβ, hxW⟩ := mem_iUnion.mp hW₁
  let t : α.ToType := eΘ.symm ⟨β, Set.mem_Iio.mpr hβ⟩
  have ht_val : (eΘ t).1 = β := congrArg Subtype.val (eΘ.apply_symm_apply ⟨β, Set.mem_Iio.mpr hβ⟩)
  have hbad0 := (hx ⟨t, fun s ↦ f s.1⟩).choose_spec
  have hft : (hx ⟨t, fun s ↦ f s.1⟩).choose = f t :=
    (WellFounded.fix_eq wellFounded_lt stepF t).symm
  rw [hft] at hbad0
  have hplay_eq : ordBranchPlay T.cover t (fun δ ↦ if hlt' : δ.1 < t then f δ.1 else f t)
      (T.cover ⟨t, fun δ ↦ if hlt' : δ.1 < t then f δ.1 else f t⟩) =
      (fun γ (hγ : γ ≤ (eΘ t).1) ↦ U γ (lt_of_le_of_lt hγ (Set.mem_Iio.mp (eΘ t).2))) := by
    funext γ hγ; dsimp only [ordBranchPlay, U]; split_ifs with hlt
    · refine congrArg (fun b ↦ (T.cover ⟨_, b⟩).1) (funext fun δ ↦ ?_)
      have hδle : δ.1 ≤ t := le_of_lt (eΘ.lt_iff_lt.mp (Subtype.mk_lt_mk.mpr (lt_of_le_of_lt
        (show (eΘ δ.1).1 ≤ γ by
          have h1 := Subtype.mk_le_mk.mp (eΘ.le_iff_le.mpr δ.2)
          change (eΘ δ.1).1 ≤ (eΘ (eΘ.symm ⟨γ, _⟩)).1 at h1
          rw [eΘ.apply_symm_apply] at h1; exact h1) hlt)))
      split_ifs with hlt'
      · rfl
      · rw [le_antisymm hδle (not_lt.mp hlt')]
    · have hγeq : γ = (eΘ t).1 := le_antisymm hγ (not_lt.mp hlt); subst hγeq
      rw [eΘ.symm_apply_apply t]
      refine congrArg (fun b ↦ (T.cover ⟨_, b⟩).1) (funext fun δ ↦ ?_)
      split_ifs with hlt'
      · rfl
      · rw [le_antisymm δ.2 (not_lt.mp hlt')]
  have hbad : x ∉ body (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
      (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ (Set.mem_Iio.mp (eΘ t).2)))) := by
    rw [← hplay_eq]; exact hbad0
  have hstep_eq : body (σ (eΘ t).1 (Set.mem_Iio.mp (eΘ t).2)
      (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ (Set.mem_Iio.mp (eΘ t).2)))) =
      body (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ))) := by
    clear_value t; subst ht_val; rfl
  rw [hstep_eq] at hbad; exact hbad hxW

/-- General ordinal basis-tree decomposition for an arbitrary monotone extensive operator
`op : Set X → Set X`: if Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^\alpha(\mathcal{O}(X), \mathcal{T})$ and every $\mathcal{F} \in
\mathcal{T}$ has $\bigcup_{W \in \mathcal{F}} \mathrm{op}(W) = X$, then $X$ is covered by sets
$K_s$ indexed by `OrdBasisTree` nodes `s` such that every open cover of $X$ has a finite
subfamily $\mathcal{F}$ with $K_s \subseteq \bigcup_{U \in \mathcal{F}} \mathrm{op}(U)$. -/
theorem exists_ordBasisTree_iUnion_iInter {X : Type u} [TopologicalSpace X]
    {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) (α : Ordinal.{u})
    (op : Set X → Set X) (hop_mono : ∀ B U, B ⊆ U → op B ⊆ op U)
    (hop_sub : ∀ U : Set X, U ⊆ op U) (hop_univ : ∀ x : X, x ∈ op Set.univ)
    {target : Set (Set (Set X))}
    (h : HasBobWinningStrategyOrd (properOpenCovers X) target α)
    (htarget : ∀ ℱ ∈ target, (⋃ W ∈ ℱ, op W) = Set.univ) :
    ∃ K : (Σ (t : α.ToType), (Set.Iio t → Finset ↥ℬ)) → Set X,
      (∀ s 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K s ⊆ ⋃ U ∈ ℱ, op U) ∧
      ⋃ s, K s = Set.univ := by
  classical
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyOrd_iff.mp h
  by_cases hdisj : Disjoint (basisOpenCovers ℬ) (properOpenCovers X)
  · have hcomp := isCompact_univ_of_disjoint_properOpenCovers hℬ hdisj
    refine ⟨fun _ ↦ Set.univ, fun _ 𝒰 hopen hcov ↦ ?_, ?_⟩
    · obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ :=
        (isRelativelyCompact_iff.mp (isRelativelyCompact_of_isCompact hcomp)) 𝒰 hopen hcov
      exact ⟨ℱ, hsub, hfin, fun x _ ↦ by
        obtain ⟨U, hUℱ, hxU⟩ := mem_sUnion.mp (hcovℱ (mem_univ x))
        exact mem_iUnion₂.mpr ⟨U, hUℱ, hop_sub U hxU⟩⟩
    · by_cases hα : 0 < α
      · let t₀ : α.ToType := Ordinal.ToType.mk ⟨0, Set.mem_Iio.mpr hα⟩
        have hne : Nonempty (Σ (t : α.ToType), (Set.Iio t → Finset ↥ℬ)) := ⟨⟨t₀, fun _ ↦ default⟩⟩
        exact iUnion_const _
      · have hα0 : α = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hα)
        subst hα0
        have hmem := hwin (fun β hβ ↦ absurd hβ (not_lt_of_ge zero_le))
          (fun β hβ ↦ absurd hβ (not_lt_of_ge zero_le))
        have hun_empty : (⋃ (β : Ordinal.{u}) (hβ : β < (0 : Ordinal.{u})),
            (σ β hβ (fun γ hγ ↦
              absurd (lt_of_le_of_lt hγ hβ) (not_lt_of_ge zero_le)) :
              Set (Set X))) = ∅ := by
          ext W; simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
          intro β hβ; exact absurd hβ (not_lt_of_ge zero_le)
        rw [hun_empty] at hmem
        have huniv_empty : (Set.univ : Set X) = ∅ := by
          rw [← htarget ∅ hmem]; simp
        exact eq_univ_of_forall fun x ↦ by
          have hx : x ∈ (∅ : Set X) := by rw [← huniv_empty]; exact mem_univ x
          exact hx.elim
  · obtain ⟨𝒰₀, h𝒰₀basis, h𝒰₀prop⟩ := Set.not_disjoint_iff.mp hdisj
    let T := buildOrdBasisTree σ hleg ⟨𝒰₀, h𝒰₀basis⟩ h𝒰₀prop
    let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
    let body : Finset (Set X) → Set X := fun F ↦ ⋃ U ∈ (F : Set (Set X)), op U
    refine ⟨fun node ↦ ⋂ a : Finset ↥ℬ,
        let extBr : Set.Iic node.1 → Finset ↥ℬ := fun δ ↦
          if hlt : δ.1 < node.1 then node.2 ⟨δ.1, hlt⟩ else a
        body (σ (eΘ node.1).1 (Set.mem_Iio.mp (eΘ node.1).2)
          (ordBranchPlay T.cover node.1 extBr (T.cover ⟨node.1, extBr⟩))),
      fun node 𝒰 hopen hcov ↦ ?_, ?_⟩
    · let extBr : Finset ↥ℬ → Set.Iic node.1 → Finset ↥ℬ := fun a δ ↦
        if hlt : δ.1 < node.1 then node.2 ⟨δ.1, hlt⟩ else a
      let u_node : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} →
          ∀ γ ≤ (eΘ node.1).1, Set (Set X) :=
        fun 𝒱 ↦ ordBranchPlay T.cover node.1 (extBr default) 𝒱.1
      let σ_node : {𝒱 : basisOpenCovers ℬ // 𝒱.1 ∈ properOpenCovers X} → Finset (Set X) :=
        fun 𝒱 ↦ σ (eΘ node.1).1 (Set.mem_Iio.mp (eΘ node.1).2) (u_node 𝒱)
      have hσ_node : ∀ 𝒱, (σ_node 𝒱 : Set (Set X)) ⊆ 𝒱.1.1 := fun 𝒱 ↦ by
        refine ((isLegalFinSelectionStrategyOrd_iff.mp hleg) (eΘ node.1).1
          (Set.mem_Iio.mp (eΘ node.1).2) (u_node 𝒱) fun γ _ ↦ ?_).trans
          (by simp [eΘ, u_node, ordBranchPlay])
        dsimp only [u_node, ordBranchPlay]; split_ifs with hlt
        exacts [T.cover_mem_proper _, 𝒱.2]
      obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ :=
        iInter_properBasis_cover_aux hℬ op hop_mono hop_univ σ_node hσ_node 𝒰 hopen hcov
      refine ⟨ℱ, hsub, hfin, fun x hx ↦ hcovℱ (mem_iInter.mpr fun 𝒱 ↦ ?_)⟩
      have hxa := mem_iInter.mp hx (liftBasisFinset ℬ (σ_node 𝒱))
      have heq := T.cover_spec node.1 node.2 𝒱.1 𝒱.2
      have hplay_eq : ∀ a : Finset ↥ℬ,
          ordBranchPlay T.cover node.1 (extBr a) 𝒱.1 =
          ordBranchPlay T.cover node.1 (extBr default) 𝒱.1 := fun a ↦ by
        funext γ _; dsimp only [ordBranchPlay]; split_ifs with hlt
        · refine congrArg (fun b ↦ (T.cover ⟨_, b⟩).1) (funext fun δ ↦ ?_)
          have hδlt : δ.1 < node.1 := lt_of_le_of_lt δ.2
            (eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact hlt))
          simp [extBr, hδlt]
        · rfl
      dsimp only at heq; rw [hplay_eq] at heq
      dsimp only [body, σ_node] at hxa ⊢; rwa [heq]
    · exact ordBasisTree_sUnion_eq_univ T body fun U hU ↦ by
        have heq : (⋃ (β : Ordinal.{u}) (hβ : β < α),
              body (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)))) =
            (⋃ W ∈ (⋃ (β : Ordinal.{u}) (hβ : β < α),
              (σ β hβ (fun γ hγ ↦ U γ (lt_of_le_of_lt hγ hβ)) : Set (Set X))), op W) := by
          ext y; simp only [body, mem_iUnion]
          exact ⟨fun ⟨β, hβ, W, hW, hy⟩ ↦ ⟨W, ⟨β, hβ, hW⟩, hy⟩,
            fun ⟨W, ⟨β, hβ, hW⟩, hy⟩ ↦ ⟨β, hβ, W, hW, hy⟩⟩
        rw [heq]; exact htarget _ (hwin U hU)

end OrdBasisTrees

/-! ### Theorem 4.4 and almost Menger transfinite analogues -/

section Theorem44

private lemma card_Iio_ordToType {α : Ordinal.{u}} (t : α.ToType) :
    #(Set.Iio t) = (Ordinal.ToType.mk.symm t).1.card := by
  let eΘ : α.ToType ≃o Set.Iio α := Ordinal.ToType.mk.symm
  let e : Set.Iio t ≃ Set.Iio (eΘ t).1 :=
    { toFun := fun s ↦ ⟨(eΘ s.1).1, Set.mem_Iio.mpr (eΘ.lt_iff_lt.mpr s.2)⟩
      invFun := fun x ↦ ⟨eΘ.symm ⟨x.1, Set.mem_Iio.mpr
        (lt_trans (Set.mem_Iio.mp x.2) (Set.mem_Iio.mp (eΘ t).2))⟩,
        eΘ.lt_iff_lt.mp (by rw [eΘ.apply_symm_apply]; exact Set.mem_Iio.mp x.2)⟩
      left_inv := fun s ↦ Subtype.ext (by simp)
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have h : Cardinal.lift.{u + 1, u} #(Set.Iio t) = #(Set.Iio (eΘ t).1) := by
    simpa using Cardinal.lift_mk_eq.{u, u + 1, 0}.mpr ⟨e⟩
  rw [Ordinal.cardinalMk_Iio] at h
  exact Cardinal.lift_inj.mp h

/-- Exact cardinality of the ordinal Scheepers basis-tree node index type when `#ℬ = κ ≥ ℵ₀`. -/
theorem card_ordNode_eq_sum_pow {X : Type u} {ℬ : Set (Set X)} {κ : Cardinal.{u}}
    (hκ_inf : Cardinal.aleph0 ≤ κ) (hℬcard : #ℬ = κ) :
    #(Σ (t : κ.ord.ToType), (Set.Iio t → Finset ↥ℬ)) =
      Cardinal.sum (fun t : κ.ord.ToType ↦ κ ^ #(Set.Iio t)) := by
  have hB_inf : Infinite ↥ℬ := Cardinal.infinite_iff.mpr (hℬcard ▸ hκ_inf)
  rw [Cardinal.mk_sigma]
  refine congrArg Cardinal.sum (funext fun t ↦ ?_)
  rw [Cardinal.mk_arrow, Cardinal.mk_finset_of_infinite ↥ℬ, hℬcard,
    Cardinal.lift_id, Cardinal.lift_id]

private lemma card_ordNode_le_of_pow {X : Type u} {ℬ : Set (Set X)} {κ : Cardinal.{u}}
    (hκ_inf : Cardinal.aleph0 ≤ κ) (hℬcard : #ℬ = κ)
    (hκ : ∀ μ < κ, κ ^ μ ≤ κ) :
    #(Σ (t : κ.ord.ToType), (Set.Iio t → Finset ↥ℬ)) ≤ κ := by
  let eΘ : κ.ord.ToType ≃o Set.Iio κ.ord := Ordinal.ToType.mk.symm
  rw [card_ordNode_eq_sum_pow hκ_inf hℬcard]
  calc Cardinal.sum (fun t : κ.ord.ToType ↦ κ ^ #(Set.Iio t))
      ≤ Cardinal.sum (fun _ : κ.ord.ToType ↦ κ) := Cardinal.sum_le_sum _ _ fun t ↦ by
        have hlt_κ : #(Set.Iio t) < κ := by
          rw [card_Iio_ordToType]
          exact ((Ordinal.isInitial_ord κ).card_lt_card.mpr
            (Set.mem_Iio.mp (eΘ t).2)).trans_eq (Cardinal.card_ord κ)
        exact hκ #(Set.Iio t) hlt_κ
    _ = #κ.ord.ToType * κ := by rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ = κ := by rw [Cardinal.mk_ord_toType, Cardinal.mul_eq_self hκ_inf]

private lemma card_omegaNode_le {X : Type u} {ℬ : Set (Set X)} {κ : Cardinal.{u}}
    (hκ_inf : Cardinal.aleph0 ≤ κ) (hℬcard : #ℬ = κ) :
    #(Σ (t : Ordinal.omega0.{u}.ToType), (Set.Iio t → Finset ↥ℬ)) ≤ κ := by
  let eΘ : Ordinal.omega0.{u}.ToType ≃o Set.Iio Ordinal.omega0.{u} := Ordinal.ToType.mk.symm
  have hB_inf : Infinite ↥ℬ := Cardinal.infinite_iff.mpr (hℬcard ▸ hκ_inf)
  have hκ_ne : κ ≠ 0 := ne_of_gt (lt_of_lt_of_le Cardinal.aleph0_pos hκ_inf)
  rw [Cardinal.mk_sigma]
  calc Cardinal.sum (fun t : Ordinal.omega0.{u}.ToType ↦ #(Set.Iio t → Finset ↥ℬ))
      ≤ Cardinal.sum (fun _ : Ordinal.omega0.{u}.ToType ↦ κ) :=
        Cardinal.sum_le_sum _ _ fun t ↦ by
          rw [Cardinal.mk_arrow, Cardinal.mk_finset_of_infinite ↥ℬ, hℬcard]
          simp only [Cardinal.lift_id]
          obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Set.mem_Iio.mp (eΘ t).2)
          let φ : Set.Iio t → Fin n := fun s ↦ ⟨toNatOrd (eΘ s.1).1, by
            have hs_lt : (eΘ s.1).1 < (n : Ordinal.{u}) :=
              (Subtype.mk_lt_mk.mp (eΘ.lt_iff_lt.mpr s.2)).trans_eq hn
            have hs_omega : (eΘ s.1).1 < Ordinal.omega0.{u} :=
              lt_trans hs_lt (Ordinal.natCast_lt_omega0 n)
            exact Nat.cast_lt.mp (by rw [natCast_toNatOrd hs_omega]; exact hs_lt)⟩
          have hφ : Function.Injective φ := fun s₁ s₂ h ↦ by
            have hval : toNatOrd (eΘ s₁.1).1 = toNatOrd (eΘ s₂.1).1 := congrArg Fin.val h
            have h1 : (eΘ s₁.1).1 < Ordinal.omega0.{u} :=
              lt_trans ((Subtype.mk_lt_mk.mp (eΘ.lt_iff_lt.mpr s₁.2)).trans_eq hn)
                (Ordinal.natCast_lt_omega0 n)
            have h2 : (eΘ s₂.1).1 < Ordinal.omega0.{u} :=
              lt_trans ((Subtype.mk_lt_mk.mp (eΘ.lt_iff_lt.mpr s₂.2)).trans_eq hn)
                (Ordinal.natCast_lt_omega0 n)
            have heq_ord : (eΘ s₁.1).1 = (eΘ s₂.1).1 := by
              rw [← natCast_toNatOrd h1, ← natCast_toNatOrd h2, hval]
            exact Subtype.ext (eΘ.injective (Subtype.ext heq_ord))
          have hle_n : #(Set.Iio t) ≤ (n : Cardinal.{u}) := by
            simpa using Cardinal.lift_mk_le.{0, u, 0}.mpr ⟨⟨φ, hφ⟩⟩
          rcases Nat.eq_zero_or_pos n with rfl | hn_pos
          · have h0 : #(Set.Iio t) = 0 := nonpos_iff_eq_zero.mp (by simpa using hle_n)
            rw [h0, Cardinal.power_zero]
            exact le_trans Cardinal.one_le_aleph0 hκ_inf
          · exact (Cardinal.power_le_power_left hκ_ne hle_n).trans_eq
              (Cardinal.power_nat_eq hκ_inf hn_pos)
    _ = #Ordinal.omega0.{u}.ToType * κ := by
        rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
    _ = Cardinal.aleph0.{u} * κ := by
        rw [← Cardinal.ord_aleph0, Cardinal.mk_ord_toType]
    _ = κ := le_antisymm
        ((mul_le_mul_of_nonneg_right hκ_inf zero_le).trans_eq (Cardinal.mul_eq_self hκ_inf))
        (by simpa using mul_le_mul_of_nonneg_right Cardinal.one_le_aleph0 zero_le)

private lemma exists_compact_union_of_topologicalWeight_lt_aleph0
    {X : Type u} [TopologicalSpace X] (hκ_fin : topologicalWeight X < Cardinal.aleph0) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    exact ⟨PEmpty.{u + 1}, by simp, PEmpty.elim, fun i ↦ PEmpty.elim i,
      eq_univ_of_forall fun x ↦ isEmptyElim x⟩
  | inr hne =>
    have hcomp := isCompact_univ_of_finite_basis hℬ
      (Cardinal.lt_aleph0_iff_set_finite.mp (hℬcard ▸ hκ_fin))
    have hκ_ne : topologicalWeight X ≠ 0 :=
      mt (topologicalWeight_eq_zero_iff X).mp (not_isEmpty_of_nonempty X)
    exact ⟨PUnit.{u + 1}, by simpa using Cardinal.one_le_iff_ne_zero.mpr hκ_ne,
      fun _ ↦ Set.univ, fun _ ↦ hcomp, iUnion_const _⟩

private lemma exists_bobWinningStrategyOrd_topologicalWeight_op_aux
    {X : Type u} [TopologicalSpace X]
    (op : Set X → Set X) {target : Set (Set (Set X))}
    (htarget_empty : IsEmpty X → ∅ ∈ target)
    (htarget_cov : ∀ ℱ : Set (Set X), (∀ W ∈ ℱ, IsOpen W) → Set.univ ∉ ℱ →
      (⋃ W ∈ ℱ, op W) = Set.univ → ℱ ∈ target)
    (h : ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
        ∃ ℱ ⊆ 𝒰, ℱ.Finite ∧ K i ⊆ ⋃ U ∈ ℱ, op U) ∧ ⋃ i, K i = Set.univ) :
    HasBobWinningStrategyOrd (properOpenCovers X) target (topologicalWeight X).ord := by
  classical
  obtain ⟨ι, hcard, K, hK, hcov⟩ := h
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    have hXempty : IsEmpty X := ⟨fun x ↦
      let ⟨i, _⟩ := mem_iUnion.mp (hcov ▸ mem_univ x); isEmptyElim i⟩
    refine hasBobWinningStrategyOrd_iff.mpr
      ⟨fun _ _ _ ↦ ∅, fun _ _ _ _ ↦ by simp, fun _ _ ↦ by simpa using htarget_empty hXempty⟩
  | inr hne =>
    set κ := topologicalWeight X
    let eΘ : κ.ord.ToType ≃o Set.Iio κ.ord := Ordinal.ToType.mk.symm
    have hcard' : #ι ≤ #κ.ord.ToType := by rwa [Cardinal.mk_ord_toType]
    obtain ⟨inj⟩ := (Cardinal.le_def _ _).mp hcard'
    let σ : FinSelectionStrategyOrd X κ.ord := fun β _ u ↦
      if hex : (∃ i : ι, inj i = eΘ.symm ⟨β, Set.mem_Iio.mpr ‹β < κ.ord›⟩) ∧
          (∀ γ (hγ : γ ≤ β), u γ hγ ∈ properOpenCovers X) then
        let i := hex.1.choose
        let hlast := mem_properOpenCovers_iff.mp (hex.2 β le_rfl)
        (hK i (u β le_rfl) hlast.1 (isProperCover_iff.mp hlast.2).1).choose_spec.2.1.toFinset
      else ∅
    refine hasBobWinningStrategyOrd_iff.mpr
      ⟨σ, fun β hβ u hu ↦ ?_, fun U hU ↦ htarget_cov _ ?_ ?_ ?_⟩
    · dsimp only [σ]; split_ifs with hex
      · rw [Set.Finite.coe_toFinset]
        let hlast := mem_properOpenCovers_iff.mp (hex.2 β le_rfl)
        exact (hK hex.1.choose (u β le_rfl) hlast.1
          (isProperCover_iff.mp hlast.2).1).choose_spec.1
      · simp
    · intro W hW; obtain ⟨β, hW₁⟩ := mem_iUnion.mp hW; obtain ⟨hβ, hW₂⟩ := mem_iUnion.mp hW₁
      dsimp only [σ] at hW₂; split_ifs at hW₂ with hex
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hW₂
        let hlast := mem_properOpenCovers_iff.mp (hU β hβ)
        exact hlast.1 W ((hK hex.1.choose (U β hβ) hlast.1
          (isProperCover_iff.mp hlast.2).1).choose_spec.1 hW₂)
      · simp at hW₂
    · intro huniv; obtain ⟨β, hW₁⟩ := mem_iUnion.mp huniv; obtain ⟨hβ, hW₂⟩ := mem_iUnion.mp hW₁
      dsimp only [σ] at hW₂; split_ifs at hW₂ with hex
      · rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hW₂
        let hlast := mem_properOpenCovers_iff.mp (hU β hβ)
        exact (isProperCover_iff.mp hlast.2).2 ((hK hex.1.choose (U β hβ) hlast.1
          (isProperCover_iff.mp hlast.2).1).choose_spec.1 hW₂)
      · simp at hW₂
    · refine eq_univ_iff_forall.mpr fun x ↦ ?_
      obtain ⟨i, hxi⟩ := mem_iUnion.mp (hcov ▸ mem_univ x)
      let β : Ordinal.{u} := (eΘ (inj i)).1
      have hβ : β < κ.ord := Set.mem_Iio.mp (eΘ (inj i)).2
      have hβ_eq : eΘ.symm ⟨β, Set.mem_Iio.mpr hβ⟩ = inj i := by
        dsimp [β]; exact eΘ.symm_apply_apply (inj i)
      have hex : (∃ j : ι, inj j = eΘ.symm ⟨β, Set.mem_Iio.mpr hβ⟩) ∧
          (∀ γ (hγ : γ ≤ β), U γ (lt_of_le_of_lt hγ hβ) ∈ properOpenCovers X) :=
        ⟨⟨i, hβ_eq.symm⟩, fun γ _ ↦ hU γ _⟩
      let j := hex.1.choose
      have hj_eq : j = i := inj.injective (hex.1.choose_spec.trans hβ_eq)
      have hxj : x ∈ K j := hj_eq ▸ hxi
      let hlast := mem_properOpenCovers_iff.mp (hex.2 β le_rfl)
      have hspec := (hK j (U β hβ) hlast.1
        (isProperCover_iff.mp hlast.2).1).choose_spec.2.2 hxj
      obtain ⟨W, hW, hxW⟩ := mem_iUnion₂.mp hspec
      refine mem_iUnion₂.mpr ⟨W, mem_iUnion.mpr ⟨β, mem_iUnion.mpr ⟨hβ, ?_⟩⟩, hxW⟩
      dsimp only [σ]; split_ifs
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]; exact hW

/-- **Theorem 4.4, general forward direction**: for a topological space $X$
of weight $\kappa = w(X)$ satisfying $\kappa^\mu \le \kappa$ for all $\mu < \kappa$, if Bob has a
winning strategy in $\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X), \mathcal{O}(X))$, then
$X$ is a union of at most $\kappa$ relatively compact sets (without regularity assumptions on
$X$). -/
theorem exists_relativelyCompact_union_of_bobWinningStrategyOrd {X : Type u} [TopologicalSpace X]
    (hκ : ∀ μ < topologicalWeight X, topologicalWeight X ^ μ ≤ topologicalWeight X)
    (h : HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsRelativelyCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · obtain ⟨ι, hcard, K, hK, hcov⟩ := exists_compact_union_of_topologicalWeight_lt_aleph0 hκ_fin
    exact ⟨ι, hcard, K, fun i ↦ isRelativelyCompact_of_isCompact (hK i), hcov⟩
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    obtain ⟨K, hK, hcov⟩ := exists_ordBasisTree_iUnion_iInter hℬ κ.ord id (fun _ _ hsub ↦ hsub)
      (fun _ _ hx ↦ hx) (fun _ ↦ mem_univ _) h fun ℱ hℱ ↦ by
        have heq : (⋃ W ∈ ℱ, id W) = ⋃₀ ℱ := sUnion_eq_biUnion.symm
        rw [heq]; exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hℱ).2).1
    refine ⟨_, card_ordNode_le_of_pow hκ_inf hℬcard hκ, K,
      fun node ↦ isRelativelyCompact_iff.mpr fun 𝒰 hopen hcov𝒰 ↦ ?_, hcov⟩
    obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := hK node 𝒰 hopen hcov𝒰
    exact ⟨ℱ, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcovℱ⟩

/-- **Theorem 4.4, unconditional ZFC forward bound**: without assuming
cardinal-power closure, if Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \mathcal{O}(X))$, then $X$ is a union of at
most $\max(w(X), \sum_{t < w(X)} w(X)^{\#(\mathrm{Iio}\, t)})$ relatively compact sets. -/
theorem exists_relativelyCompact_union_of_bobWinningStrategyOrd_unconditional
    {X : Type u} [TopologicalSpace X]
    (h : HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord) :
    ∃ (ι : Type u)
      (_ : #ι ≤ max (topologicalWeight X)
        (Cardinal.sum fun t : (topologicalWeight X).ord.ToType ↦
          topologicalWeight X ^ #(Set.Iio t)))
      (K : ι → Set X), (∀ i, IsRelativelyCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · obtain ⟨ι, hcard, K, hK, hcov⟩ := exists_compact_union_of_topologicalWeight_lt_aleph0 hκ_fin
    exact ⟨ι, hcard.trans (le_max_left _ _), K,
      fun i ↦ isRelativelyCompact_of_isCompact (hK i), hcov⟩
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    obtain ⟨K, hK, hcov⟩ := exists_ordBasisTree_iUnion_iInter hℬ κ.ord id (fun _ _ hsub ↦ hsub)
      (fun _ _ hx ↦ hx) (fun _ ↦ mem_univ _) h fun ℱ hℱ ↦ by
        have heq : (⋃ W ∈ ℱ, id W) = ⋃₀ ℱ := sUnion_eq_biUnion.symm
        rw [heq]; exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp hℱ).2).1
    refine ⟨_, (card_ordNode_eq_sum_pow hκ_inf hℬcard).le.trans (le_max_right _ _), K,
      fun node ↦ isRelativelyCompact_iff.mpr fun 𝒰 hopen hcov𝒰 ↦ ?_, hcov⟩
    obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := hK node 𝒰 hopen hcov𝒰
    exact ⟨ℱ, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcovℱ⟩

/-- **Theorem 4.4, unconditional ZFC forward bound for regular spaces**:
without assuming cardinal-power closure, if $X$ is regular and Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \mathcal{O}(X))$, then $X$ is a union of at
most $\max(w(X), \sum_{t < w(X)} w(X)^{\#(\mathrm{Iio}\, t)})$ compact sets. -/
theorem exists_compact_union_of_bobWinningStrategyOrd_unconditional
    {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (h : HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord) :
    ∃ (ι : Type u)
      (_ : #ι ≤ max (topologicalWeight X)
        (Cardinal.sum fun t : (topologicalWeight X).ord.ToType ↦
          topologicalWeight X ^ #(Set.Iio t)))
      (K : ι → Set X), (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
  exists_compact_union_of_relativelyCompact_union
    (exists_relativelyCompact_union_of_bobWinningStrategyOrd_unconditional h)

/-- Backward direction of Theorem 4.4 in the relatively compact form,
requiring neither `RegularSpace X` nor cardinal-exponentiation closure `hκ`. -/
theorem exists_bobWinningStrategyOrd_topologicalWeight_of_relativelyCompact_union
    {X : Type u} [TopologicalSpace X]
    (h : ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsRelativelyCompact (K i)) ∧ ⋃ i, K i = Set.univ) :
    HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord :=
  let ⟨ι, hcard, K, hK, hcov⟩ := h
  exists_bobWinningStrategyOrd_topologicalWeight_op_aux id
    (fun hX ↦ mem_properOpenCovers_iff.mpr ⟨fun _ hW ↦ by simp at hW,
      isProperCover_iff.mpr ⟨eq_univ_of_forall fun x ↦ isEmptyElim x,
        fun huniv ↦ by simp at huniv⟩⟩)
    (fun _ hopen huniv hcovℱ ↦ mem_properOpenCovers_iff.mpr ⟨hopen,
      isProperCover_iff.mpr ⟨by simpa [sUnion_eq_biUnion] using hcovℱ, huniv⟩⟩)
    ⟨ι, hcard, K, fun i 𝒰 hopen hcov𝒰 ↦ by
      obtain ⟨ℱ, hsub, hfin, hcovℱ⟩ := isRelativelyCompact_iff.mp (hK i) 𝒰 hopen hcov𝒰
      exact ⟨ℱ, hsub, hfin, by simpa [sUnion_eq_biUnion] using hcovℱ⟩, hcov⟩

/-- **Theorem 4.4, unconditional backward direction**: if a topological space
$X$ of weight $\kappa = w(X)$ is a union of at most $\kappa$ compact sets, then Bob has a winning
strategy in $\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X), \mathcal{O}(X))$ (requiring neither
`RegularSpace X` nor cardinal-power closure `hκ`). -/
theorem exists_bobWinningStrategyOrd_topologicalWeight_of_compact_union
    {X : Type u} [TopologicalSpace X]
    (h : ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ) :
    HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord :=
  let ⟨ι, hcard, K, hK, hcov⟩ := h
  exists_bobWinningStrategyOrd_topologicalWeight_of_relativelyCompact_union
    ⟨ι, hcard, K, fun i ↦ isRelativelyCompact_of_isCompact (hK i), hcov⟩

/-- **Theorem 4.4**: let $X$ be a regular topological space of weight
$\kappa = w(X)$ satisfying $\kappa^\mu \le \kappa$ for all $\mu < \kappa$. Bob has a winning
strategy in the transfinite Menger game $\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X),
\mathcal{O}(X))$ if and only if $X$ is a union of at most $\kappa$ compact sets. -/
theorem hasBobWinningStrategyOrd_topologicalWeight_iff_exists_compact_union
    {X : Type u} [TopologicalSpace X] [RegularSpace X]
    (hκ : ∀ μ < topologicalWeight X, topologicalWeight X ^ μ ≤ topologicalWeight X) :
    HasBobWinningStrategyOrd (properOpenCovers X) (properOpenCovers X)
      (topologicalWeight X).ord ↔
      ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
        (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
  ⟨fun h ↦ exists_compact_union_of_relativelyCompact_union
      (exists_relativelyCompact_union_of_bobWinningStrategyOrd hκ h),
    exists_bobWinningStrategyOrd_topologicalWeight_of_compact_union⟩

/-- **Almost Menger analogue of Theorem 4.4, forward direction**: for a topological space $X$ of
weight $\kappa = w(X)$ satisfying $\kappa^\mu \le \kappa$ for all $\mu < \kappa$ (without
separation hypotheses), if Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X), \overline{\mathcal{O}}(X))$, then $X$ is a
union of at most $\kappa$ relatively almost compact sets. -/
theorem exists_relativelyAlmostCompact_union_of_bobWinningStrategyOrd_closureOpenCovers
    {X : Type u} [TopologicalSpace X]
    (hκ : ∀ μ < topologicalWeight X, topologicalWeight X ^ μ ≤ topologicalWeight X)
    (h : HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
      (topologicalWeight X).ord) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · obtain ⟨ι, hcard, K, hK, hcov⟩ := exists_compact_union_of_topologicalWeight_lt_aleph0 hκ_fin
    exact ⟨ι, hcard, K, fun i ↦ (isRelativelyCompact_of_isCompact (hK i)).isRelativelyAlmostCompact,
      hcov⟩
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    obtain ⟨K, hK, hcov⟩ := exists_ordBasisTree_iUnion_iInter hℬ κ.ord closure
      (fun _ _ hsub ↦ closure_mono hsub) (fun _ _ hx ↦ subset_closure hx)
      (fun _ ↦ subset_closure (mem_univ _)) h fun ℱ hℱ ↦
        (isClosureCover_iff.mp (mem_closureOpenCovers_iff.mp hℱ)).2
    refine ⟨_, card_ordNode_le_of_pow hκ_inf hℬcard hκ, K,
      fun node ↦ isRelativelyAlmostCompact_iff.mpr fun 𝒰 hopen hcov𝒰 ↦
        hK node 𝒰 hopen hcov𝒰, hcov⟩

/-- **Almost Menger analogue of Theorem 4.4, unconditional ZFC forward bound**: without
regularity or cardinal-power closure hypotheses, if Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^{w(X)}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$, then $X$ is a
union of at most $\max(w(X), \sum_{t < w(X)} w(X)^{\#(\mathrm{Iio}\, t)})$ relatively almost
compact sets. -/
theorem
    exists_relativelyAlmostCompact_union_of_bobWinningStrategyOrd_closureOpenCovers_unconditional
    {X : Type u} [TopologicalSpace X]
    (h : HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
      (topologicalWeight X).ord) :
    ∃ (ι : Type u)
      (_ : #ι ≤ max (topologicalWeight X)
        (Cardinal.sum fun t : (topologicalWeight X).ord.ToType ↦
          topologicalWeight X ^ #(Set.Iio t)))
      (K : ι → Set X), (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · obtain ⟨ι, hcard, K, hK, hcov⟩ := exists_compact_union_of_topologicalWeight_lt_aleph0 hκ_fin
    exact ⟨ι, hcard.trans (le_max_left _ _), K,
      fun i ↦ (isRelativelyCompact_of_isCompact (hK i)).isRelativelyAlmostCompact, hcov⟩
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    obtain ⟨K, hK, hcov⟩ := exists_ordBasisTree_iUnion_iInter hℬ κ.ord closure
      (fun _ _ hsub ↦ closure_mono hsub) (fun _ _ hx ↦ subset_closure hx)
      (fun _ ↦ subset_closure (mem_univ _)) h fun ℱ hℱ ↦
        (isClosureCover_iff.mp (mem_closureOpenCovers_iff.mp hℱ)).2
    refine ⟨_, (card_ordNode_eq_sum_pow hκ_inf hℬcard).le.trans (le_max_right _ _), K,
      fun node ↦ isRelativelyAlmostCompact_iff.mpr fun 𝒰 hopen hcov𝒰 ↦
        hK node 𝒰 hopen hcov𝒰, hcov⟩

/-- **Almost Menger analogue of Theorem 4.4, unconditional backward direction**: if a topological
space $X$ of weight $\kappa = w(X)$ is a union of at most $\kappa$ relatively almost compact sets,
then Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X), \overline{\mathcal{O}}(X))$ (without regularity
or cardinal-power closure hypotheses). -/
theorem exists_bobWinningStrategyOrd_closureOpenCovers_of_relativelyAlmostCompact_union
    {X : Type u} [TopologicalSpace X]
    (h : ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ) :
    HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
      (topologicalWeight X).ord :=
  let ⟨ι, hcard, K, hK, hcov⟩ := h
  exists_bobWinningStrategyOrd_topologicalWeight_op_aux closure
    (fun hX ↦ mem_closureOpenCovers_iff.mpr (isClosureCover_iff.mpr
      ⟨fun _ hW ↦ by simp at hW, eq_univ_of_forall fun x ↦ isEmptyElim x⟩))
    (fun _ hopen _ hcovℱ ↦ mem_closureOpenCovers_iff.mpr (isClosureCover_iff.mpr ⟨hopen, hcovℱ⟩))
    ⟨ι, hcard, K, fun i 𝒰 hopen hcov𝒰 ↦
      isRelativelyAlmostCompact_iff.mp (hK i) 𝒰 hopen hcov𝒰, hcov⟩

/-- **Almost Menger analogue of Theorem 4.4** (without separation
hypotheses): for a topological space $X$ of weight $\kappa = w(X)$ satisfying
$\kappa^\mu \le \kappa$ for all $\mu < \kappa$, Bob has a winning strategy in
$\mathsf{G}_{\mathrm{fin}}^\kappa(\mathcal{O}(X), \overline{\mathcal{O}}(X))$ if and only if
$X$ is a union of at most $\kappa$ relatively almost compact sets. -/
theorem hasBobWinningStrategyOrd_closureOpenCovers_iff_exists_relativelyAlmostCompact_union
    {X : Type u} [TopologicalSpace X]
    (hκ : ∀ μ < topologicalWeight X, topologicalWeight X ^ μ ≤ topologicalWeight X) :
    HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
      (topologicalWeight X).ord ↔
      ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
        (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
  ⟨exists_relativelyAlmostCompact_union_of_bobWinningStrategyOrd_closureOpenCovers hκ,
    exists_bobWinningStrategyOrd_closureOpenCovers_of_relativelyAlmostCompact_union⟩

/-- **Almost Menger analogue of Corollary 4.5** (requiring neither
`RegularSpace X` nor cardinal-power closure `hκ`): if Bob has a winning strategy in the ordinary
almost Menger game $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$ on a
space $X$ of weight $\kappa = w(X)$, then $X$ is a union of at most $\kappa$ relatively almost
compact sets. -/
theorem exists_relativelyAlmostCompact_union_of_bobWinningStrategyNat_closureOpenCovers
    {X : Type u} [TopologicalSpace X]
    (h : HasBobWinningStrategyNat (properOpenCovers X) (closureOpenCovers X)) :
    ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight X) (K : ι → Set X),
      (∀ i, IsRelativelyAlmostCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  classical
  set κ := topologicalWeight X
  rcases lt_or_ge κ Cardinal.aleph0 with hκ_fin | hκ_inf
  · obtain ⟨ι, hcard, K, hK, hcov⟩ := exists_compact_union_of_topologicalWeight_lt_aleph0 hκ_fin
    exact ⟨ι, hcard, K, fun i ↦ (isRelativelyCompact_of_isCompact (hK i)).isRelativelyAlmostCompact,
      hcov⟩
  · obtain ⟨ℬ, hℬ, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
    have hord : HasBobWinningStrategyOrd (properOpenCovers X) (closureOpenCovers X)
        Ordinal.omega0.{u} :=
      hasBobWinningStrategyOrd_omega0_iff_nat.mpr h
    obtain ⟨K, hK, hcov⟩ := exists_ordBasisTree_iUnion_iInter hℬ Ordinal.omega0.{u} closure
      (fun _ _ hsub ↦ closure_mono hsub) (fun _ _ hx ↦ subset_closure hx)
      (fun _ ↦ subset_closure (mem_univ _)) hord fun ℱ hℱ ↦
        (isClosureCover_iff.mp (mem_closureOpenCovers_iff.mp hℱ)).2
    refine ⟨_, card_omegaNode_le hκ_inf hℬcard, K,
      fun node ↦ isRelativelyAlmostCompact_iff.mpr fun 𝒰 hopen hcov𝒰 ↦
        hK node 𝒰 hopen hcov𝒰, hcov⟩

end Theorem44

/-! ### Failure of the converse of Corollary 4.5 and game witnesses -/

section CounterexamplesAndWitnesses

/-- The topological weight of any discrete topological space equals its cardinality:
$w(X) = \#X$. -/
theorem topologicalWeight_eq_card_of_discreteTopology {X : Type u} [TopologicalSpace X]
    [DiscreteTopology X] :
    topologicalWeight X = #X := by
  let ℬ₀ : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have hℬ₀ : IsTopologicalBasis ℬ₀ := by
    refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact isOpen_discrete _
    · intro x U hxU _; exact ⟨{x}, ⟨x, rfl⟩, mem_singleton x, singleton_subset_iff.mpr hxU⟩
  have hle : topologicalWeight X ≤ #X :=
    (topologicalWeight_le_card_of_isTopologicalBasis hℬ₀).trans Cardinal.mk_range_le
  have hge : #X ≤ topologicalWeight X := by
    rw [topologicalWeight_def]
    refine le_csInf (nonempty_topologicalWeight_set X) ?_
    rintro κ ⟨ℬ, hℬ, rfl⟩
    have hsub : ℬ₀ ⊆ ℬ := by
      rintro _ ⟨x, rfl⟩
      obtain ⟨B, hBℬ, hxB, hBsub⟩ :=
        hℬ.exists_subset_of_mem_open (mem_singleton x) (isOpen_discrete {x})
      have hBeq : B = {x} := Subset.antisymm hBsub (singleton_subset_iff.mpr hxB)
      rwa [hBeq] at hBℬ
    have heq : #ℬ₀ = #X :=
      Cardinal.mk_range_eq (fun x : X ↦ ({x} : Set X)) fun _ _ hxy ↦ singleton_injective hxy
    exact heq ▸ Cardinal.mk_le_mk_of_subset hsub
  exact le_antisymm hle hge

/-- On any uncountable discrete space $X$, Bob has no winning strategy in the ordinary Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$. -/
theorem not_hasBobWinningStrategyNat_of_discreteTopology_not_countable {X : Type*}
    [TopologicalSpace X] [DiscreteTopology X] (hunc : ¬ Countable X) :
    ¬ HasBobWinningStrategyNat (properOpenCovers X) (properOpenCovers X) := by
  intro h
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
  let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒰 : 𝒰 ∈ properOpenCovers X := by
    refine mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩; exact isOpen_discrete _
    · exact eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, mem_singleton x⟩
    · rintro ⟨x, hx⟩
      apply hunc
      refine ⟨⟨fun _ ↦ 0, fun y z _ ↦ ?_⟩⟩
      have hy : y ∈ ({x} : Set X) := by rw [show ({x} : Set X) = Set.univ from hx]; trivial
      have hz : z ∈ ({x} : Set X) := by rw [show ({x} : Set X) = Set.univ from hx]; trivial
      rw [mem_singleton_iff.mp hy, mem_singleton_iff.mp hz]
  have hcov : ⋃₀ (⋃ n : ℕ, (σ n (fun _ ↦ 𝒰) : Set (Set X))) = Set.univ :=
    (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hwin (fun _ ↦ 𝒰) (fun _ ↦ h𝒰))).2).1
  have hcnt : (⋃₀ (⋃ n : ℕ, (σ n (fun _ ↦ 𝒰) : Set (Set X)))).Countable := by
    refine (countable_iUnion fun n ↦
      (σ n (fun _ ↦ 𝒰)).finite_toSet.countable).sUnion fun W hW ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp hW
    have hW𝒰 : W ∈ 𝒰 :=
      (isLegalFinSelectionStrategyNat_iff.mp hleg) n (fun _ ↦ 𝒰) (fun _ ↦ h𝒰) hn
    obtain ⟨x, rfl⟩ := hW𝒰
    exact countable_singleton x
  rw [hcov] at hcnt
  exact hunc (countable_univ_iff.mp hcnt)

/-- On any uncountable discrete space $X$, Bob has no winning strategy in the ordinary almost
Menger game $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \overline{\mathcal{O}}(X))$. -/
theorem not_hasBobWinningStrategyNat_closureOpenCovers_of_discreteTopology_not_countable
    {X : Type*} [TopologicalSpace X] [DiscreteTopology X] (hunc : ¬ Countable X) :
    ¬ HasBobWinningStrategyNat (properOpenCovers X) (closureOpenCovers X) := by
  intro h
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
  let 𝒰 : Set (Set X) := Set.range fun x : X ↦ ({x} : Set X)
  have h𝒰 : 𝒰 ∈ properOpenCovers X := by
    refine mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨x, rfl⟩; exact isOpen_discrete _
    · exact eq_univ_iff_forall.mpr fun x ↦ mem_sUnion.mpr ⟨{x}, ⟨x, rfl⟩, mem_singleton x⟩
    · rintro ⟨x, hx⟩
      apply hunc
      refine ⟨⟨fun _ ↦ 0, fun y z _ ↦ ?_⟩⟩
      have hy : y ∈ ({x} : Set X) := by rw [show ({x} : Set X) = Set.univ from hx]; trivial
      have hz : z ∈ ({x} : Set X) := by rw [show ({x} : Set X) = Set.univ from hx]; trivial
      rw [mem_singleton_iff.mp hy, mem_singleton_iff.mp hz]
  have hcov : (⋃ W ∈ (⋃ n : ℕ, (σ n (fun _ ↦ 𝒰) : Set (Set X))), closure W) = Set.univ :=
    (isClosureCover_iff.mp
      (mem_closureOpenCovers_iff.mp (hwin (fun _ ↦ 𝒰) (fun _ ↦ h𝒰)))).2
  have hcnt : (⋃ W ∈ (⋃ n : ℕ, (σ n (fun _ ↦ 𝒰) : Set (Set X))), closure W).Countable := by
    refine (countable_iUnion fun n ↦
      (σ n (fun _ ↦ 𝒰)).finite_toSet.countable).biUnion fun W hW ↦ ?_
    obtain ⟨n, hn⟩ := mem_iUnion.mp hW
    have hW𝒰 : W ∈ 𝒰 :=
      (isLegalFinSelectionStrategyNat_iff.mp hleg) n (fun _ ↦ 𝒰) (fun _ ↦ h𝒰) hn
    obtain ⟨x, rfl⟩ := hW𝒰
    rw [(isClosed_discrete ({x} : Set X)).closure_eq]
    exact countable_singleton x
  rw [hcov] at hcnt
  exact hunc (countable_univ_iff.mp hcnt)

/-- **Counterexample to the converse of Corollary 4.5** (`23-01-30BookPfsII.tex`, lines 867–870):
the discrete topological space $X = \omega_1$ of cardinality $\aleph_1$ is regular, has topological
weight $w(X) = \aleph_1$, is a union of at most $\aleph_1$ compact sets (its singletons), and
gives Bob a winning strategy in $\mathsf{G}_{\mathrm{fin}}^{\omega_1}(\mathcal{O}(X),
\mathcal{O}(X))$, yet Bob has no winning strategy in the ordinary Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(X), \mathcal{O}(X))$. -/
theorem converse_corMgame2_false_discrete_alephOne :
    let _ : TopologicalSpace (Ordinal.omega.{u} 1).ToType := ⊥
    DiscreteTopology (Ordinal.omega.{u} 1).ToType ∧
      RegularSpace (Ordinal.omega.{u} 1).ToType ∧
      topologicalWeight (Ordinal.omega.{u} 1).ToType = Cardinal.aleph.{u} 1 ∧
      (∃ (ι : Type u) (_ : #ι ≤ topologicalWeight (Ordinal.omega.{u} 1).ToType)
        (K : ι → Set (Ordinal.omega.{u} 1).ToType),
          (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ) ∧
      HasBobWinningStrategyOrd
        (properOpenCovers (Ordinal.omega.{u} 1).ToType)
        (properOpenCovers (Ordinal.omega.{u} 1).ToType)
        (topologicalWeight (Ordinal.omega.{u} 1).ToType).ord ∧
      ¬ HasBobWinningStrategyNat
        (properOpenCovers (Ordinal.omega.{u} 1).ToType)
        (properOpenCovers (Ordinal.omega.{u} 1).ToType) := by
  let _ : TopologicalSpace (Ordinal.omega.{u} 1).ToType := ⊥
  have hdisc : DiscreteTopology (Ordinal.omega.{u} 1).ToType :=
    discreteTopology_bot (Ordinal.omega.{u} 1).ToType
  have hreg : RegularSpace (Ordinal.omega.{u} 1).ToType :=
    ⟨fun {s a} _ ha ↦ Filter.disjoint_iff.mpr
      ⟨s, (isOpen_discrete s).mem_nhdsSet.mpr Subset.rfl,
       {a}, (isOpen_discrete {a}).mem_nhds rfl, disjoint_singleton_right.mpr ha⟩⟩
  have hwt : topologicalWeight (Ordinal.omega.{u} 1).ToType = Cardinal.aleph.{u} 1 := by
    rw [topologicalWeight_eq_card_of_discreteTopology, Cardinal.mk_toType, Ordinal.card_omega]
  have hcomp : ∃ (ι : Type u) (_ : #ι ≤ topologicalWeight (Ordinal.omega.{u} 1).ToType)
      (K : ι → Set (Ordinal.omega.{u} 1).ToType),
        (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
    ⟨(Ordinal.omega.{u} 1).ToType,
      by rw [topologicalWeight_eq_card_of_discreteTopology],
      fun x ↦ {x}, fun _ ↦ isCompact_singleton, iUnion_of_singleton _⟩
  have hord : HasBobWinningStrategyOrd
      (properOpenCovers (Ordinal.omega.{u} 1).ToType)
      (properOpenCovers (Ordinal.omega.{u} 1).ToType)
      (topologicalWeight (Ordinal.omega.{u} 1).ToType).ord :=
    exists_bobWinningStrategyOrd_topologicalWeight_of_compact_union hcomp
  have hunc : ¬ Countable (Ordinal.omega.{u} 1).ToType := by
    intro hcnt
    have hle : #((Ordinal.omega.{u} 1).ToType) ≤ Cardinal.aleph0.{u} :=
      Cardinal.mk_le_aleph0_iff.mpr hcnt
    rw [Cardinal.mk_toType, Ordinal.card_omega] at hle
    exact not_lt_of_ge hle (Cardinal.aleph0_lt_aleph.mpr zero_lt_one)
  exact ⟨hdisc, hreg, hwt, hcomp, hord,
    not_hasBobWinningStrategyNat_of_discreteTopology_not_countable hunc⟩

/-- Positive witness on $\mathbb{N}$: Bob has a winning strategy in the ordinary Menger game
$\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathbb{N}), \mathcal{O}(\mathbb{N}))$ by picking at
round $n$ a single cover element containing $n$. -/
theorem hasBobWinningStrategyNat_properOpenCovers_nat :
    HasBobWinningStrategyNat (properOpenCovers ℕ) (properOpenCovers ℕ) := by
  classical
  let σ : FinSelectionStrategyNat ℕ := fun n u ↦
    if h : u (Fin.last n) ∈ properOpenCovers ℕ then
      let hcov := (isProperCover_iff.mp (mem_properOpenCovers_iff.mp h).2).1
      {(mem_sUnion.mp (hcov ▸ mem_univ n)).choose}
    else ∅
  refine hasBobWinningStrategyNat_iff.mpr
    ⟨σ, isLegalFinSelectionStrategyNat_iff.mpr fun n u hu ↦ ?_, fun U hU ↦ ?_⟩
  · dsimp only [σ]; split_ifs with h
    · simp only [Finset.coe_singleton, singleton_subset_iff]
      let hcov := (isProperCover_iff.mp (mem_properOpenCovers_iff.mp h).2).1
      exact (mem_sUnion.mp (hcov ▸ mem_univ n)).choose_spec.1
    · exact (h (hu (Fin.last n))).elim
  · refine mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · intro W hW; obtain ⟨n, hn⟩ := mem_iUnion.mp hW
      simp only [σ, Fin.val_last, hU n, ↓reduceDIte, Finset.mem_coe, Finset.mem_singleton] at hn
      subst hn
      let hcov := (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).1
      exact (mem_properOpenCovers_iff.mp (hU n)).1 _
        (mem_sUnion.mp (hcov ▸ mem_univ n)).choose_spec.1
    · refine eq_univ_iff_forall.mpr fun n ↦ ?_
      let hcov := (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).1
      let W := (mem_sUnion.mp (hcov ▸ mem_univ n)).choose
      have hW_mem : n ∈ W := (mem_sUnion.mp (hcov ▸ mem_univ n)).choose_spec.2
      refine mem_sUnion.mpr ⟨W, mem_iUnion.mpr ⟨n, ?_⟩, hW_mem⟩
      simp only [σ, Fin.val_last, hU n, ↓reduceDIte, Finset.mem_coe, Finset.mem_singleton]
      rfl
    · intro huniv; obtain ⟨n, hn⟩ := mem_iUnion.mp huniv
      simp only [σ, Fin.val_last, hU n, ↓reduceDIte, Finset.mem_coe, Finset.mem_singleton] at hn
      let hcov := (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).1
      have hW_in := (mem_sUnion.mp (hcov ▸ mem_univ n)).choose_spec.1
      rw [← hn] at hW_in
      exact (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hU n)).2).2 hW_in

/-- Negative witness on Baire space $\mathbb{N}^{\mathbb{N}}$: Bob has no winning strategy in
the ordinary Menger game $\mathsf{G}_{\mathrm{fin}}(\mathcal{O}(\mathbb{N}^{\mathbb{N}}),
\mathcal{O}(\mathbb{N}^{\mathbb{N}}))$, proved directly by diagonalizing against the
coordinate-cylinder covers $\mathcal{U}_n = \{\{f \mid f(n) = k\} : k \in \mathbb{N}\}$. -/
theorem not_hasBobWinningStrategyNat_properOpenCovers_baire :
    ¬ HasBobWinningStrategyNat (properOpenCovers (ℕ → ℕ)) (properOpenCovers (ℕ → ℕ)) := by
  classical
  intro h
  obtain ⟨σ, hleg, hwin⟩ := hasBobWinningStrategyNat_iff.mp h
  let cyl : ℕ → ℕ → Set (ℕ → ℕ) := fun n k ↦ {f | f n = k}
  let 𝒰 : ℕ → Set (Set (ℕ → ℕ)) := fun n ↦ Set.range (cyl n)
  have h𝒰 : ∀ n, 𝒰 n ∈ properOpenCovers (ℕ → ℕ) := fun n ↦ by
    refine mem_properOpenCovers_iff.mpr ⟨?_, isProperCover_iff.mpr ⟨?_, ?_⟩⟩
    · rintro _ ⟨k, rfl⟩
      exact (isOpen_discrete ({k} : Set ℕ)).preimage (continuous_apply (A := fun _ ↦ ℕ) n)
    · exact eq_univ_iff_forall.mpr fun f ↦ mem_sUnion.mpr ⟨cyl n (f n), ⟨f n, rfl⟩, rfl⟩
    · rintro ⟨k, hk⟩
      have hmem : (fun _ : ℕ ↦ k + 1) ∈ cyl n k := hk ▸ mem_univ _
      simp [cyl] at hmem
  let F : ℕ → Finset (Set (ℕ → ℕ)) := fun n ↦ σ n (fun i ↦ 𝒰 i.1)
  let bound : ℕ → ℕ := fun n ↦ (F n).attach.sup fun W ↦
    if hW : ∃ k : ℕ, cyl n k = W.1 then hW.choose + 1 else 0
  have hcov : ⋃₀ (⋃ n : ℕ, (F n : Set (Set (ℕ → ℕ)))) = Set.univ :=
    (isProperCover_iff.mp (mem_properOpenCovers_iff.mp (hwin 𝒰 h𝒰)).2).1
  obtain ⟨W, hW_un, hmemW⟩ := mem_sUnion.mp (hcov ▸ mem_univ bound)
  obtain ⟨n, hWn⟩ := mem_iUnion.mp hW_un
  have hW𝒰 : W ∈ 𝒰 n :=
    (isLegalFinSelectionStrategyNat_iff.mp hleg) n (fun i ↦ 𝒰 i.1) (fun i ↦ h𝒰 i.1) hWn
  have hex : ∃ k : ℕ, cyl n k = W := hW𝒰
  let k := hex.choose
  have hle : k + 1 ≤ bound n := by
    have hsup := Finset.le_sup (f := fun W : {x // x ∈ F n} ↦
      if hW : ∃ k : ℕ, cyl n k = W.1 then hW.choose + 1 else 0)
      (Finset.mem_attach (F n) ⟨W, hWn⟩)
    dsimp only [bound] at hsup ⊢
    simpa [hex, k] using hsup
  have hfeq : bound n = k := by
    change bound ∈ cyl n k
    rw [hex.choose_spec]; exact hmemW
  omega

/-- Explicit ZFC joint-hypothesis witness for
`hasBobWinningStrategyOrd_topologicalWeight_iff_exists_compact_union` on $\mathbb{N}$: $\mathbb{N}$
is regular, satisfies $\aleph_0^\mu \le \aleph_0$ for all $\mu < \aleph_0$, gives Bob a winning
strategy of length $w(\mathbb{N}) = \omega$, and is a union of $\aleph_0$ compact singletons. -/
theorem hasBobWinningStrategyOrd_topologicalWeight_iff_exists_compact_union_nat :
    RegularSpace ℕ ∧
      (∀ μ < topologicalWeight ℕ, topologicalWeight ℕ ^ μ ≤ topologicalWeight ℕ) ∧
      HasBobWinningStrategyOrd (properOpenCovers ℕ) (properOpenCovers ℕ)
        (topologicalWeight ℕ).ord ∧
      ∃ (ι : Type) (_ : #ι ≤ topologicalWeight ℕ) (K : ι → Set ℕ),
        (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ := by
  have hwt : topologicalWeight ℕ = Cardinal.aleph0.{0} := by
    rw [topologicalWeight_eq_card_of_discreteTopology, Cardinal.mk_nat]
  have hpow : ∀ μ < topologicalWeight ℕ, topologicalWeight ℕ ^ μ ≤ topologicalWeight ℕ := by
    intro μ hμ
    rw [hwt] at hμ ⊢
    obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.mp hμ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, Cardinal.power_zero]; exact Cardinal.one_le_aleph0
    · exact (Cardinal.power_nat_eq le_rfl hn).le
  have hord : HasBobWinningStrategyOrd (properOpenCovers ℕ) (properOpenCovers ℕ)
      (topologicalWeight ℕ).ord := by
    rw [hwt, Cardinal.ord_aleph0]
    exact hasBobWinningStrategyOrd_omega0_iff_nat.mpr hasBobWinningStrategyNat_properOpenCovers_nat
  have hcomp : ∃ (ι : Type) (_ : #ι ≤ topologicalWeight ℕ) (K : ι → Set ℕ),
      (∀ i, IsCompact (K i)) ∧ ⋃ i, K i = Set.univ :=
    ⟨ℕ, by rw [topologicalWeight_eq_card_of_discreteTopology], fun n ↦ {n},
      fun _ ↦ isCompact_singleton, iUnion_of_singleton _⟩
  exact ⟨inferInstance, hpow, hord, hcomp⟩

/-- ZFC failure of the cardinal-exponentiation hypothesis $\kappa^\mu \le \kappa$
($\forall \mu < \kappa$) at the singular cardinal $\kappa = \aleph_\omega$, since
$\mathrm{cf}(\aleph_\omega) = \aleph_0 < \aleph_\omega < \aleph_\omega^{\aleph_0}$ by König's
cofinality theorem (`23-01-30BookPfsII.tex:855-856`). -/
theorem not_cardinal_power_le_of_aleph_omega0 :
    ¬ (∀ μ < Cardinal.aleph.{u} Ordinal.omega0.{u},
      (Cardinal.aleph.{u} Ordinal.omega0.{u}) ^ μ ≤ Cardinal.aleph.{u} Ordinal.omega0.{u}) := by
  intro hpow
  set κ := Cardinal.aleph.{u} Ordinal.omega0.{u}
  have hcof_eq : κ.ord.cof = Cardinal.aleph0.{u} := by
    dsimp only [κ]
    rw [Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  have hcof_lt : κ.ord.cof < κ := by
    rw [hcof_eq]
    exact Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  have hlt : κ < κ ^ κ.ord.cof := Cardinal.lt_power_cof_ord (Cardinal.aleph0_le_aleph _)
  exact not_lt_of_ge (hpow κ.ord.cof hcof_lt) hlt

/-- ZFC basis-tree cardinality disproof at `23-01-30BookPfsII.tex:855-856`: on the discrete space
$X = \omega_\omega$ of weight $w(X) = \aleph_\omega$, every topological basis $\mathcal{B}$ of
minimal cardinality $w(X)$ has strictly more than $w(X)$ Scheepers basis-tree nodes. -/
theorem topologicalWeight_lt_card_ordNode_discrete_aleph_omega0 :
    let X := (Ordinal.omega.{u} Ordinal.omega0.{u}).ToType
    let _ : TopologicalSpace X := ⊥
    topologicalWeight X = Cardinal.aleph.{u} Ordinal.omega0.{u} ∧
      ∀ (ℬ : Set (Set X)), IsTopologicalBasis ℬ → #ℬ = topologicalWeight X →
        topologicalWeight X <
          #(Σ (t : (topologicalWeight X).ord.ToType), (Set.Iio t → Finset ↥ℬ)) := by
  let X := (Ordinal.omega.{u} Ordinal.omega0.{u}).ToType
  let _ : TopologicalSpace X := ⊥
  have hdisc : DiscreteTopology X := discreteTopology_bot X
  have hwt : topologicalWeight X = Cardinal.aleph.{u} Ordinal.omega0.{u} := by
    rw [topologicalWeight_eq_card_of_discreteTopology, Cardinal.mk_toType, Ordinal.card_omega]
  refine ⟨hwt, fun ℬ _ hℬcard ↦ ?_⟩
  set κ := topologicalWeight X
  have hκ_inf : Cardinal.aleph0.{u} ≤ κ := hwt ▸ Cardinal.aleph0_le_aleph _
  have hκ_lt : Cardinal.aleph0.{u} < κ :=
    hwt ▸ Cardinal.aleph0_lt_aleph.mpr Ordinal.omega0_pos
  have hω_lt : Ordinal.omega0.{u} < κ.ord := by
    simpa only [Cardinal.ord_aleph0] using Cardinal.ord_lt_ord.mpr hκ_lt
  let t₀ : κ.ord.ToType := Ordinal.ToType.mk ⟨Ordinal.omega0.{u}, Set.mem_Iio.mpr hω_lt⟩
  have ht₀_card : #(Set.Iio t₀) = Cardinal.aleph0.{u} := by
    rw [card_Iio_ordToType]
    change (Ordinal.ToType.mk.symm (Ordinal.ToType.mk ⟨Ordinal.omega0.{u}, _⟩)).1.card = _
    rw [OrderIso.symm_apply_apply]
    exact Ordinal.card_omega0
  have hcof_eq : κ.ord.cof = Cardinal.aleph0.{u} := by
    rw [hwt, Cardinal.ord_aleph, Ordinal.cof_omega Ordinal.isSuccLimit_omega0, Ordinal.cof_omega0]
  have hlt_pow : κ < κ ^ #(Set.Iio t₀) := by
    rw [ht₀_card, ← hcof_eq]
    exact Cardinal.lt_power_cof_ord hκ_inf
  rw [card_ordNode_eq_sum_pow hκ_inf hℬcard]
  exact hlt_pow.trans_le (Cardinal.le_sum (fun t : κ.ord.ToType ↦ κ ^ #(Set.Iio t)) t₀)

/-- Under $\neg\mathrm{CH}$ ($\aleph_1 < \mathfrak{c}$), the cardinal-exponentiation hypothesis
$\kappa^\mu \le \kappa$ ($\forall \mu < \kappa$) already fails at $\kappa = \aleph_1$
(`23-01-30BookPfsII.tex:855-856`). -/
theorem not_cardinal_power_le_aleph_one_of_aleph_one_lt_continuum
    (hnc : Cardinal.aleph.{0} 1 < Cardinal.continuum.{0}) :
    ¬ (∀ μ < Cardinal.aleph.{0} 1, (Cardinal.aleph.{0} 1) ^ μ ≤ Cardinal.aleph.{0} 1) := by
  intro hpow
  have h1 : Cardinal.aleph0.{0} < Cardinal.aleph.{0} 1 :=
    Cardinal.aleph0_lt_aleph.mpr zero_lt_one
  have h2 : (2 : Cardinal.{0}) ≤ Cardinal.aleph.{0} 1 :=
    (le_of_lt Cardinal.ofNat_lt_aleph0).trans h1.le
  have hle : Cardinal.continuum.{0} ≤ (Cardinal.aleph.{0} 1) ^ Cardinal.aleph0.{0} := by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_right h2
  exact not_lt_of_ge (hle.trans (hpow Cardinal.aleph0.{0} h1)) hnc

end CounterexamplesAndWitnesses

end Papers.arxiv_2301_13158
