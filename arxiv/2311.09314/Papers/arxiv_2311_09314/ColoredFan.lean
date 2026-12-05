module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Clader, Chiara Damiolini, Christopher
   Eur, Daoji Huang, Shiyue Li, "Multimatroids and Rational Curves with Cyclic Action",
   arXiv:2311.09314, https://arxiv.org/abs/2311.09314v2, DOI:
   https://doi.org/10.1093/imrn/rnae069. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09314.MultimatroidBasic
public import PaperLib.Combinatorics.MatroidHodge.FanBalancing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The `π`-Colored Fan, Inner Product, and Balancing

Formalizes Section 2 (`def:Sigma`) and the fan-balancing (`eq:balancing`) and inner-product setup
of Section 3.2 of Clader, Damiolini, Eur, Huang, and Li, *Multimatroids and Rational Curves with
Cyclic Action* (`arXiv:2311.09314`, compiled source `CDEHLV2.tex`).

## Main declarations

- `fiber`, `NonemptyColored`, `IsColoredChain`, `maxChains`, `maxChainsWithTop`,
  `maxChains_eq_biUnion_maxChainsWithTop`.
- `FiberQuot`, `zeroSumSubmodule`, `fiberQuotEquivZeroSum`, `NpiSpace`, `toNpi`, `eBar`,
  `eBarSet`, `coloredCone`, `instInnerProductSpaceNpiSpace`, `orthonormal_eBar_of_isColored`,
  `linearIndependent_eBarSet_chain`.
- `coloredFanLinMap`, `coloredFan`, `isBalanced_coloredFan`, `coloredDeg`,
  `coloredDeg_coneMonomial`.

## Formalization Notes

Section 2 of `CDEHLV2.tex` (`arXiv:2311.09314`) assumes only surjectivity `π : E → [n]`, omitting
`2 ≤ |E_i|` for every color `i` (see `ColoredChow.lean` for compiling counterexamples when
`|E_i| = 1`). We make `∀ i, 2 ≤ (fiber π i).card` explicit throughout.
-/

@[expose] public section

namespace Papers.arxiv_2311_09314

open Multimatroid SimplicialFan
open scoped InnerProductSpace

/-! ### 1. Fibers, Nonempty Colored Sets, and Colored Chains -/

section ColoredChains
variable {E ι : Type*}

/-- The color fiber `E_i = π⁻¹({i})` as a finite subset of `E`. -/
def fiber [Fintype E] [DecidableEq ι] (π : E → ι) (i : ι) : Finset E :=
  Finset.univ.filter (fun e ↦ π e = i)

@[simp] theorem mem_fiber [Fintype E] [DecidableEq ι] {π : E → ι} {e : E} {i : ι} :
    e ∈ fiber π i ↔ π e = i := by simp [fiber]

/-- If every fiber of `π : E → ι` has cardinality at least `2`, then `π` is surjective. -/
theorem surjective_of_two_le_card_fiber [Fintype E] [DecidableEq ι] {π : E → ι}
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) : Function.Surjective π := fun i ↦ by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by have := hfib i; omega : 0 < (fiber π i).card)
  exact ⟨e, mem_fiber.mp he⟩

/-- The poset `R_π^×` of nonempty `π`-colored finite subsets of `E`, ordered by inclusion. -/
abbrev NonemptyColored (π : E → ι) := {S : ColoredFinset π // S.1.Nonempty}

theorem NonemptyColored.le_iff {π : E → ι} {S T : NonemptyColored π} : S ≤ T ↔ S.1.1 ⊆ T.1.1 :=
  Iff.rfl
theorem NonemptyColored.card_pos {π : E → ι} (S : NonemptyColored π) : 0 < S.1.1.card :=
  Finset.card_pos.mpr S.2
theorem NonemptyColored.card_le [Fintype ι] {π : E → ι} (S : NonemptyColored π) :
    S.1.1.card ≤ Fintype.card ι := S.1.isColored.card_le

/-- The singleton `{e}` as an element of `NonemptyColored π`. -/
def NonemptyColored.singleton (π : E → ι) (e : E) : NonemptyColored π :=
  ⟨ColoredFinset.singleton π e, Finset.singleton_nonempty e⟩

@[simp] theorem NonemptyColored.coe_singleton (π : E → ι) (e : E) :
    (NonemptyColored.singleton π e).1.1 = {e} := rfl

/-- A finite set `σ` of nonempty `π`-colored subsets is a *colored chain* if its elements are
pairwise comparable under inclusion. -/
def IsColoredChain (π : E → ι) (σ : Finset (NonemptyColored π)) : Prop :=
  ∀ S ∈ σ, ∀ T ∈ σ, S.1.1 ⊆ T.1.1 ∨ T.1.1 ⊆ S.1.1

theorem isColoredChain_iff {π : E → ι} {σ : Finset (NonemptyColored π)} :
    IsColoredChain π σ ↔ ∀ S ∈ σ, ∀ T ∈ σ, S ≤ T ∨ T ≤ S := Iff.rfl

/-- Decidability of `IsColoredChain π`. -/
instance instDecidablePredIsColoredChain [DecidableEq E] (π : E → ι) :
    DecidablePred (IsColoredChain π) := fun σ ↦ by unfold IsColoredChain; infer_instance

@[simp] theorem isColoredChain_empty (π : E → ι) : IsColoredChain π ∅ :=
  fun _ h ↦ absurd h (Finset.notMem_empty _)
@[simp] theorem isColoredChain_singleton (π : E → ι) (S : NonemptyColored π) :
    IsColoredChain π {S} := fun A hA B hB ↦ by
  rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]; exact Or.inl Finset.Subset.rfl
theorem IsColoredChain.subset {π : E → ι} {σ τ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) (hτσ : τ ⊆ σ) : IsColoredChain π τ :=
  fun _ hA _ hB ↦ hσ _ (hτσ hA) _ (hτσ hB)

private lemma isColoredChain_insert [DecidableEq E] {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) {R : NonemptyColored π}
    (hcomp : ∀ U ∈ σ, U.1.1 ⊆ R.1.1 ∨ R.1.1 ⊆ U.1.1) : IsColoredChain π (insert R σ) := by
  intro S hS T hT
  rcases Finset.mem_insert.mp hS with rfl | hS' <;> rcases Finset.mem_insert.mp hT with rfl | hT'
  · exact Or.inl Finset.Subset.rfl
  · exact (hcomp T hT').symm
  · exact hcomp S hS'
  · exact hσ S hS' T hT'

theorem IsColoredChain.injOn_card {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) :
    Set.InjOn (fun S : NonemptyColored π ↦ S.1.1.card) (σ : Set (NonemptyColored π)) :=
  fun A hA B hB hc ↦ Subtype.ext (ColoredFinset.ext ((hσ A hA B hB).elim
    (fun h ↦ Finset.eq_of_subset_of_card_le h hc.ge)
    (fun h ↦ (Finset.eq_of_subset_of_card_le h hc.le).symm)))

theorem IsColoredChain.card_le [Fintype ι] {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) : σ.card ≤ Fintype.card ι := by
  classical
  have hsub : σ.image (fun S : NonemptyColored π ↦ S.1.1.card) ⊆ Finset.Icc 1 (Fintype.card ι) :=
    fun k hk ↦ by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨S.card_pos, S.card_le⟩
  calc σ.card = (σ.image (fun S : NonemptyColored π ↦ S.1.1.card)).card :=
        (Finset.card_image_of_injOn hσ.injOn_card).symm
    _ ≤ (Finset.Icc 1 (Fintype.card ι)).card := Finset.card_le_card hsub
    _ = Fintype.card ι := by simp

theorem IsColoredChain.exists_max_of_nonempty {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) (hne : σ.Nonempty) : ∃ M ∈ σ, ∀ S ∈ σ, S ≤ M := by
  obtain ⟨M, hM, hmax⟩ := Finset.exists_max_image σ (fun S : NonemptyColored π ↦ S.1.1.card) hne
  exact ⟨M, hM, fun S hS ↦ (hσ S hS M hM).elim id fun hMS ↦
    (Subtype.ext (ColoredFinset.ext (Finset.eq_of_subset_of_card_le hMS (hmax S hS)))).symm.le⟩

theorem IsColoredChain.exists_min_of_nonempty {π : E → ι} {σ : Finset (NonemptyColored π)}
    (hσ : IsColoredChain π σ) (hne : σ.Nonempty) : ∃ m ∈ σ, ∀ S ∈ σ, m ≤ S := by
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image σ (fun S : NonemptyColored π ↦ S.1.1.card) hne
  exact ⟨m, hm, fun S hS ↦ (hσ m hm S hS).elim id fun hSm ↦
    (Subtype.ext (ColoredFinset.ext (Finset.eq_of_subset_of_card_le hSm (hmin S hS)))).symm.le⟩

private lemma exists_insert_chain_of_card_lt [Finite E] [DecidableEq E] [Fintype ι] {π : E → ι}
    (hπ : Function.Surjective π) {σ : Finset (NonemptyColored π)} (hσ : IsColoredChain π σ)
    (hlt : σ.card < Fintype.card ι) :
    ∃ R : NonemptyColored π, R ∉ σ ∧ IsColoredChain π (insert R σ) := by
  have hsub : σ.image (fun S : NonemptyColored π ↦ S.1.1.card) ⊆ Finset.Icc 1 (Fintype.card ι) :=
    fun k hk ↦ by
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_Icc.mpr ⟨S.card_pos, S.card_le⟩
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Finset.card_image_of_injOn hσ.injOn_card]
    omega)
  obtain ⟨hk_icc, hk_not⟩ := Finset.mem_sdiff.mp hk; obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_icc
  let lo := σ.filter (fun S ↦ S.1.1.card < k); let hi := σ.filter (fun S ↦ k < S.1.1.card)
  obtain ⟨A, hA_card, hA_ge, hA_le_hi⟩ :
      ∃ A : ColoredFinset π, A.1.card < k ∧ (∀ S ∈ lo, S.1 ≤ A) ∧ ∀ B ∈ hi, A ≤ B.1 := by
    by_cases hlo : lo.Nonempty
    · obtain ⟨A, hAm, hAmax⟩ := (hσ.subset (Finset.filter_subset _ _)).exists_max_of_nonempty hlo
      refine ⟨A.1, (Finset.mem_filter.mp hAm).2, hAmax, fun B hB ↦ ?_⟩
      have hAc := (Finset.mem_filter.mp hAm).2; have hBc := (Finset.mem_filter.mp hB).2
      exact (hσ A (Finset.mem_filter.mp hAm).1 B (Finset.mem_filter.mp hB).1).elim id fun h2 ↦
        absurd (Finset.card_le_card h2) (by omega)
    · exact ⟨⊥, by simp; omega, fun S hS ↦ False.elim (hlo ⟨S, hS⟩), fun _ _ ↦ bot_le⟩
  obtain ⟨B, hAB, hBk, hB_le⟩ :
      ∃ B : ColoredFinset π, A ≤ B ∧ k ≤ B.1.card ∧ ∀ S ∈ hi, B ≤ S.1 := by
    by_cases hhi : hi.Nonempty
    · obtain ⟨B, hBm, hBmin⟩ := (hσ.subset (Finset.filter_subset _ _)).exists_min_of_nonempty hhi
      exact ⟨B.1, hA_le_hi B hBm, by have := (Finset.mem_filter.mp hBm).2; omega, hBmin⟩
    · obtain ⟨B, hAB, hBmax⟩ := A.exists_le_isMaxColored hπ
      exact ⟨B, hAB, hBmax.card_eq ▸ hkn, fun S hS ↦ False.elim (hhi ⟨S, hS⟩)⟩
  obtain ⟨D, hD_sub, hD_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_sdiff_of_subset hAB]; omega : k - A.1.card ≤ (B.1 \ A.1).card)
  have hAD_sub : A.1 ∪ D ⊆ B.1 := Finset.union_subset hAB (hD_sub.trans Finset.sdiff_subset)
  have hAD_card : (A.1 ∪ D).card = k := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hD_sub), hD_card]; omega
  let R : NonemptyColored π :=
    ⟨⟨A.1 ∪ D, B.isColored.subset hAD_sub⟩, Finset.card_pos.mp (hAD_card.symm ▸ hk1)⟩
  refine ⟨R, fun hR ↦ hk_not (Finset.mem_image.mpr ⟨R, hR, hAD_card⟩),
    isColoredChain_insert hσ fun U hU ↦ ?_⟩
  rcases lt_or_gt_of_ne (fun h ↦ hk_not (Finset.mem_image.mpr ⟨U, hU, h⟩)) with hlt' | hgt'
  · exact Or.inl ((hA_ge U (Finset.mem_filter.mpr ⟨hU, hlt'⟩)).trans Finset.subset_union_left)
  · exact Or.inr (hAD_sub.trans (hB_le U (Finset.mem_filter.mpr ⟨hU, hgt'⟩)))

/-- When `E` is finite and `π : E → ι` is surjective, every colored chain extends to a maximal
colored chain of cardinality `Fintype.card ι`. -/
theorem IsColoredChain.exists_maxChain [Finite E] [Fintype ι] {π : E → ι}
    (hπ : Function.Surjective π) {σ : Finset (NonemptyColored π)} (hσ : IsColoredChain π σ) :
    ∃ τ : Finset (NonemptyColored π), IsColoredChain π τ ∧ σ ⊆ τ ∧ τ.card = Fintype.card ι := by
  classical
  suffices h : ∀ d σ, IsColoredChain π σ → Fintype.card ι - σ.card = d →
      ∃ τ, IsColoredChain π τ ∧ σ ⊆ τ ∧ τ.card = Fintype.card ι from
    h (Fintype.card ι - σ.card) σ hσ rfl
  intro d; induction d with
  | zero => intro σ hσ hg; exact ⟨σ, hσ, Finset.Subset.rfl, by have := hσ.card_le; omega⟩
  | succ d ih =>
    intro σ hσ hg
    obtain ⟨R, hRn, hRc⟩ := exists_insert_chain_of_card_lt hπ hσ (by omega)
    obtain ⟨τ, hτ, hsub, hc⟩ := ih (insert R σ) hRc
      (by rw [Finset.card_insert_of_notMem hRn]; omega)
    exact ⟨τ, hτ, (Finset.subset_insert R σ).trans hsub, hc⟩

/-- The finite set `MaxChain(R_π)` of maximal colored chains of cardinality `Fintype.card ι`. -/
noncomputable def maxChains [Fintype E] [DecidableEq E] [Fintype ι] (π : E → ι) :
    Finset (Finset (NonemptyColored π)) :=
  Finset.univ.filter (fun σ ↦ IsColoredChain π σ ∧ σ.card = Fintype.card ι)

@[simp] theorem mem_maxChains_iff [Fintype E] [DecidableEq E] [Fintype ι] {π : E → ι}
    {σ : Finset (NonemptyColored π)} :
    σ ∈ maxChains π ↔ IsColoredChain π σ ∧ σ.card = Fintype.card ι := by simp [maxChains]

/-- The set `MaxChain(T)` of maximal colored chains whose elements are all contained in `T`. -/
noncomputable def maxChainsWithTop [Fintype E] [DecidableEq E] [Fintype ι] (π : E → ι)
    (T : ColoredFinset π) : Finset (Finset (NonemptyColored π)) :=
  (maxChains π).filter (fun σ ↦ ∀ S ∈ σ, S.1.1 ⊆ T.1)

@[simp] theorem mem_maxChainsWithTop_iff [Fintype E] [DecidableEq E] [Fintype ι] {π : E → ι}
    {T : ColoredFinset π} {σ : Finset (NonemptyColored π)} :
    σ ∈ maxChainsWithTop π T ↔ σ ∈ maxChains π ∧ ∀ S ∈ σ, S.1 ≤ T := by
  simp [maxChainsWithTop, ColoredFinset.le_iff]

theorem existsUnique_mem_card_of_mem_maxChains [Fintype E] [DecidableEq E] [Fintype ι]
    {π : E → ι} {σ : Finset (NonemptyColored π)} (hσ : σ ∈ maxChains π) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card ι) :
    ∃! S : NonemptyColored π, S ∈ σ ∧ S.1.1.card = k := by
  obtain ⟨hch, hcard⟩ := mem_maxChains_iff.mp hσ
  have hEq : σ.image (fun S : NonemptyColored π ↦ S.1.1.card) = Finset.Icc 1 (Fintype.card ι) := by
    refine Finset.eq_of_subset_of_card_le (fun m hm ↦ ?_)
      (by rw [Finset.card_image_of_injOn hch.injOn_card, hcard]; simp)
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_Icc.mpr ⟨S.card_pos, S.card_le⟩
  obtain ⟨S, hSσ, hSc⟩ := Finset.mem_image.mp (hEq.symm ▸ Finset.mem_Icc.mpr ⟨hk1, hkn⟩)
  exact ⟨S, ⟨hSσ, hSc⟩, fun T ⟨hTσ, hTc⟩ ↦ hch.injOn_card hTσ hSσ (hTc.trans hSc.symm)⟩

theorem top_mem_of_mem_maxChainsWithTop [Fintype E] [DecidableEq E] [Fintype ι] {π : E → ι}
    {T : ColoredFinset π} {σ : Finset (NonemptyColored π)}
    (hσ : σ ∈ maxChainsWithTop π T) (hT : T.1.Nonempty) : ⟨T, hT⟩ ∈ σ ∧ IsMaxColored π T.1 := by
  obtain ⟨hmax, hle⟩ := mem_maxChainsWithTop_iff.mp hσ
  obtain ⟨M, ⟨hMσ, hMc⟩, _⟩ := existsUnique_mem_card_of_mem_maxChains hmax
    (lt_of_lt_of_le (Finset.card_pos.mpr hT) T.isColored.card_le) le_rfl
  have hEq := Finset.eq_of_subset_of_card_le (hle M hMσ) (hMc.symm ▸ T.isColored.card_le)
  exact ⟨(Subtype.ext (ColoredFinset.ext hEq) : M = ⟨T, hT⟩) ▸ hMσ,
    isMaxColored_iff_isColored_and_card_eq.mpr ⟨T.isColored, hEq ▸ hMc⟩⟩

theorem maxChainsWithTop_disjoint [Fintype E] [DecidableEq E] [Fintype ι] {π : E → ι}
    {T₁ T₂ : ColoredFinset π} (hne : T₁ ≠ T₂) :
    Disjoint (maxChainsWithTop π T₁) (maxChainsWithTop π T₂) := by
  rw [Finset.disjoint_left]; intro σ h1 h2
  by_cases hpos : 0 < Fintype.card ι
  · obtain ⟨M, ⟨hMσ, hMc⟩, _⟩ :=
      existsUnique_mem_card_of_mem_maxChains (mem_maxChainsWithTop_iff.mp h1).1 hpos le_rfl
    have h1' := Finset.eq_of_subset_of_card_le
      ((mem_maxChainsWithTop_iff.mp h1).2 M hMσ) (hMc.symm ▸ T₁.isColored.card_le)
    have h2' := Finset.eq_of_subset_of_card_le
      ((mem_maxChainsWithTop_iff.mp h2).2 M hMσ) (hMc.symm ▸ T₂.isColored.card_le)
    exact hne (ColoredFinset.ext (h1'.symm.trans h2'))
  · have h0 : Fintype.card ι = 0 := by omega
    exact hne (ColoredFinset.ext
      ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 ▸ T₁.isColored.card_le))).trans
       (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h0 ▸ T₂.isColored.card_le))).symm))

theorem maxChains_eq_biUnion_maxChainsWithTop [Fintype E] [DecidableEq E] [Fintype ι] (π : E → ι) :
    maxChains π =
      (Finset.univ.filter (fun T : ColoredFinset π ↦ T.1.card = Fintype.card ι)).biUnion
        (maxChainsWithTop π) := by
  ext σ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_maxChainsWithTop_iff]
  refine ⟨fun hσ ↦ ?_, fun ⟨_, _, hσ, _⟩ ↦ hσ⟩
  by_cases hne : σ.Nonempty
  · obtain ⟨M, _, hMmax⟩ := (mem_maxChains_iff.mp hσ).1.exists_max_of_nonempty hne
    have hpos : 0 < Fintype.card ι := by
      have := (mem_maxChains_iff.mp hσ).2; have := Finset.card_pos.mpr hne; omega
    obtain ⟨N, ⟨hNσ, hNc⟩, _⟩ := existsUnique_mem_card_of_mem_maxChains hσ hpos le_rfl
    exact ⟨M.1, le_antisymm M.card_le (hNc ▸ Finset.card_le_card (hMmax N hNσ)), hσ, hMmax⟩
  · have hσ0 := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : Fintype.card ι = 0 := by
      have := (mem_maxChains_iff.mp hσ).2; simp [hσ0] at this; exact this.symm
    exact ⟨⊥, by simp [h0], hσ, fun S hS ↦ by simp [hσ0] at hS⟩

end ColoredChains

/-! ### 2. Ambient Space `NpiSpace`, Inner Product, and Colored Cones -/

section FiberQuotDef
variable {E ι : Type*} [Fintype E] [DecidableEq ι]

/-- The quotient vector space `ℝ^{E_i} / ℝ · 1` for the color fiber `E_i = fiber π i`. -/
abbrev FiberQuot (π : E → ι) (i : ι) :=
  (↥(fiber π i) → ℝ) ⧸
    Submodule.span ℝ ({fun _ : ↥(fiber π i) ↦ (1 : ℝ)} : Set (↥(fiber π i) → ℝ))

/-- The zero-sum hyperplane `{v : ℝ^{E_i} | ∑ x, v x = 0}` on the fiber `E_i`. -/
def zeroSumSubmodule (π : E → ι) (i : ι) : Submodule ℝ (↥(fiber π i) → ℝ) where
  carrier := {v | ∑ x : ↥(fiber π i), v x = 0}
  add_mem' {a b} ha hb := by
    change ∑ x, (a x + b x) = 0; rw [Finset.sum_add_distrib, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c {v} hv := by change ∑ x, c * v x = 0; rw [← Finset.mul_sum, hv, mul_zero]

/-- Canonical linear isomorphism `FiberQuot π i ≃ₗ[ℝ] zeroSumSubmodule π i` when `E_i` is
nonempty. -/
noncomputable def fiberQuotEquivZeroSum (π : E → ι) (i : ι) (hi : 0 < (fiber π i).card) :
    FiberQuot π i ≃ₗ[ℝ] zeroSumSubmodule π i := by
  let c : ℝ := (fiber π i).card; have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hi)
  let proj : (↥(fiber π i) → ℝ) →ₗ[ℝ] zeroSumSubmodule π i :=
    { toFun := fun v ↦ ⟨fun x ↦ v x - c⁻¹ * ∑ y : ↥(fiber π i), v y, by
        change ∑ x : ↥(fiber π i), (v x - c⁻¹ * ∑ y : ↥(fiber π i), v y) = 0
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
          nsmul_eq_mul]
        change (∑ x, v x) - c * (c⁻¹ * ∑ y, v y) = 0
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul, sub_self]⟩
      map_add' := fun u v ↦ by
        ext x; change u x + v x - c⁻¹ * ∑ y, (u y + v y) =
          (u x - c⁻¹ * ∑ y, u y) + (v x - c⁻¹ * ∑ y, v y)
        rw [Finset.sum_add_distrib]; ring
      map_smul' := fun r v ↦ by
        ext x; change r * v x - c⁻¹ * ∑ y, r * v y = r * (v x - c⁻¹ * ∑ y, v y)
        rw [← Finset.mul_sum]; ring }
  have hker : Submodule.span ℝ ({fun _ : ↥(fiber π i) ↦ (1 : ℝ)} : Set (↥(fiber π i) → ℝ)) ≤
      LinearMap.ker proj := by
    rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    ext x; change (1 : ℝ) - c⁻¹ * ∑ _ : ↥(fiber π i), (1 : ℝ) = 0
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one]
    change 1 - c⁻¹ * c = 0; rw [inv_mul_cancel₀ hc, sub_self]
  refine LinearEquiv.ofLinearMap (Submodule.liftQ _ proj hker)
    ((Submodule.mkQ _).comp (zeroSumSubmodule π i).subtype) ?_ ?_
  · ext ⟨v, hv⟩ x; change v x - c⁻¹ * ∑ y : ↥(fiber π i), v y = v x
    rw [show ∑ y : ↥(fiber π i), v y = 0 from hv, mul_zero, sub_zero]
  · apply Submodule.linearMap_qext; ext v
    change Submodule.Quotient.mk (fun x ↦ v x - c⁻¹ * ∑ y, v y) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq, show (fun x : ↥(fiber π i) ↦ v x - c⁻¹ * ∑ y, v y) - v =
      (-(c⁻¹ * ∑ y, v y)) • (fun _ : ↥(fiber π i) ↦ (1 : ℝ)) from by ext x; simp [sub_eq_add_neg]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

@[simp] theorem fiberQuotEquivZeroSum_mk (π : E → ι) (i : ι) (hi : 0 < (fiber π i).card)
    (v : ↥(fiber π i) → ℝ) (x : ↥(fiber π i)) :
    (fiberQuotEquivZeroSum π i hi (Submodule.Quotient.mk v)).1 x =
      v x - ((fiber π i).card : ℝ)⁻¹ * ∑ y : ↥(fiber π i), v y := rfl
@[simp] theorem fiberQuotEquivZeroSum_symm_apply (π : E → ι) (i : ι) (hi : 0 < (fiber π i).card)
    (v : zeroSumSubmodule π i) :
    (fiberQuotEquivZeroSum π i hi).symm v = Submodule.Quotient.mk v.1 := rfl

/-- The ambient real vector space `N^π_ℝ = ∏_i ℝ^{E_i} / ℝ e_{E_i}` (`eq:NpiR`). -/
@[ext]
structure NpiSpace (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) where
  /-- Component in `FiberQuot π i` for each color `i : ι`. -/
  val : ∀ i : ι, FiberQuot π i

section NpiAlg
variable {π : E → ι} {hfib : ∀ i : ι, 2 ≤ (fiber π i).card}

/-- Pointwise `AddCommGroup` structure on `NpiSpace π hfib`. -/
instance instAddCommGroupNpiSpace : AddCommGroup (NpiSpace π hfib) where
  add u v := ⟨u.val + v.val⟩; zero := ⟨0⟩; neg u := ⟨-u.val⟩; sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩; zsmul n u := ⟨n • u.val⟩
  add_assoc _ _ _ := NpiSpace.ext (add_assoc _ _ _)
  zero_add _ := NpiSpace.ext (zero_add _); add_zero _ := NpiSpace.ext (add_zero _)
  neg_add_cancel _ := NpiSpace.ext (neg_add_cancel _)
  add_comm _ _ := NpiSpace.ext (add_comm _ _)
  sub_eq_add_neg _ _ := NpiSpace.ext (sub_eq_add_neg _ _)
  nsmul_zero _ := NpiSpace.ext (zero_nsmul _); nsmul_succ _ _ := NpiSpace.ext (succ_nsmul _ _)
  zsmul_zero' _ := NpiSpace.ext (zero_zsmul _)
  zsmul_succ' n u := NpiSpace.ext (funext fun i ↦ by
    change ((n.succ : ℤ) • u.val i) = (n : ℤ) • u.val i + u.val i
    rw [Nat.cast_succ, add_zsmul, one_zsmul])
  zsmul_neg' n u := NpiSpace.ext (funext fun i ↦ by
    change (Int.negSucc n • u.val i) = -((n.succ : ℤ) • u.val i)
    rw [negSucc_zsmul, natCast_zsmul])

/-- Pointwise `ℝ`-scalar multiplication on `NpiSpace π hfib`. -/
instance instSMulRealNpiSpace : SMul ℝ (NpiSpace π hfib) := ⟨fun r u ↦ ⟨r • u.val⟩⟩

/-- Pointwise `ℝ`-module structure on `NpiSpace π hfib`. -/
instance instModuleNpiSpace : Module ℝ (NpiSpace π hfib) where
  one_smul _ := NpiSpace.ext (one_smul ℝ _); mul_smul _ _ _ := NpiSpace.ext (mul_smul _ _ _)
  smul_zero _ := NpiSpace.ext (smul_zero _); smul_add _ _ _ := NpiSpace.ext (smul_add _ _ _)
  add_smul _ _ _ := NpiSpace.ext (add_smul _ _ _); zero_smul _ := NpiSpace.ext (zero_smul ℝ _)

@[simp] theorem NpiSpace.val_zero (i : ι) : (0 : NpiSpace π hfib).val i = 0 := rfl
@[simp] theorem NpiSpace.val_add (u v : NpiSpace π hfib) (i : ι) :
    (u + v).val i = u.val i + v.val i := rfl
@[simp] theorem NpiSpace.val_smul (r : ℝ) (u : NpiSpace π hfib) (i : ι) :
    (r • u).val i = r • u.val i := rfl
theorem NpiSpace.val_sum {α : Type*} (s : Finset α) (f : α → NpiSpace π hfib) (i : ι) :
    (∑ a ∈ s, f a).val i = ∑ a ∈ s, (f a).val i := by
  classical induction s using Finset.induction_on <;> simp [*]

/-- The zero-sum representative of `u : NpiSpace π hfib` on the fiber `E_i`. -/
noncomputable def NpiSpace.proj (u : NpiSpace π hfib) (i : ι) : ↥(fiber π i) → ℝ :=
  (fiberQuotEquivZeroSum π i (by have := hfib i; omega) (u.val i)).1
theorem NpiSpace.sum_proj (u : NpiSpace π hfib) (i : ι) :
    ∑ x : ↥(fiber π i), u.proj i x = 0 :=
  (fiberQuotEquivZeroSum π i (by have := hfib i; omega) (u.val i)).2

/-- `NpiSpace π hfib` is finite-dimensional over `ℝ` whenever `ι` is finite. -/
instance instFiniteDimensionalNpiSpace [Finite ι] :
    FiniteDimensional ℝ (NpiSpace π hfib) := by
  let e : NpiSpace π hfib ≃ₗ[ℝ] ∀ i : ι, zeroSumSubmodule π i :=
    { toFun := fun u i ↦ fiberQuotEquivZeroSum π i (by have := hfib i; omega) (u.val i)
      invFun := fun f ↦ ⟨fun i ↦ (fiberQuotEquivZeroSum π i (by have := hfib i; omega)).symm (f i)⟩
      map_add' := fun _ _ ↦ by ext i x; simp
      map_smul' := fun _ _ ↦ by ext i x; simp
      left_inv := fun u ↦ by ext i; simp
      right_inv := fun f ↦ funext fun i ↦
        (fiberQuotEquivZeroSum π i (by have := hfib i; omega)).apply_symm_apply (f i) }
  exact Module.Finite.equiv e.symm

end NpiAlg

/-- The canonical projection `ℝ^E → N^π_ℝ` restricting a vector to each fiber `E_i` modulo
`ℝ e_{E_i}`. -/
noncomputable def toNpi (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (E → ℝ) →ₗ[ℝ] NpiSpace π hfib where
  toFun x := ⟨fun i ↦ Submodule.Quotient.mk (fun e : ↥(fiber π i) ↦ x e.1)⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl

@[simp] theorem toNpi_val (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (x : E → ℝ) (i : ι) :
    (toNpi π hfib x).val i = Submodule.Quotient.mk (fun e : ↥(fiber π i) ↦ x e.1) := rfl

section NpiBasisVecs
variable [DecidableEq E]

/-- The image `ē_e ∈ N^π_ℝ` of the standard basis vector `e_e ∈ ℝ^E`. -/
noncomputable def eBar (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (e : E) :
    NpiSpace π hfib := toNpi π hfib (Pi.single e 1)
/-- The image `ē_S = ∑_{e ∈ S} ē_e ∈ N^π_ℝ` of the indicator vector of a finite set `S ⊆ E`. -/
noncomputable def eBarSet (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : Finset E) :
    NpiSpace π hfib := ∑ e ∈ S, eBar π hfib e

theorem toNpi_eq_sum_eBar (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (x : E → ℝ) :
    toNpi π hfib x = ∑ e : E, x e • eBar π hfib e := by
  have hx : x = ∑ e : E, x e • Pi.single e (1 : ℝ) := by
    ext a; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum]
  exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, eBar]

/-- The vectors `ē_e` in any color fiber `E_i` sum to `0` in `N^π_ℝ`. -/
theorem sum_eBar_fiber (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (i : ι) :
    ∑ e ∈ fiber π i, eBar π hfib e = 0 := by
  ext j; rw [NpiSpace.val_sum, NpiSpace.val_zero]
  have hmk : ∑ e ∈ fiber π i, (eBar π hfib e).val j =
      Submodule.Quotient.mk (fun x : ↥(fiber π j) ↦ ∑ e ∈ fiber π i, Pi.single e (1 : ℝ) x.1) := by
    change ∑ e ∈ fiber π i, (Submodule.mkQ _) (fun x : ↥(fiber π j) ↦ Pi.single e (1 : ℝ) x.1) =
      (Submodule.mkQ _) _
    rw [← map_sum]; congr 1; ext x; simp
  rw [hmk, Submodule.Quotient.mk_eq_zero]
  by_cases hij : j = i
  · subst hij
    rw [show (fun x : ↥(fiber π j) ↦ ∑ e ∈ fiber π j, Pi.single e (1 : ℝ) x.1) = fun _ ↦ 1 from
      funext fun x ↦ by simp [Pi.single_apply, x.2]]
    exact Submodule.subset_span (Set.mem_singleton _)
  · rw [show (fun x : ↥(fiber π j) ↦ ∑ e ∈ fiber π i, Pi.single e (1 : ℝ) x.1) = 0 from
      funext fun x ↦ Finset.sum_eq_zero fun e he ↦ by
        have hne : x.1 ≠ e := fun h ↦ hij ((mem_fiber.mp x.2).symm.trans (h ▸ mem_fiber.mp he))
        simp [hne]]
    exact Submodule.zero_mem _

private lemma eBar_proj_of_ne (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (e : E) {i : ι} (hi : i ≠ π e) (x : ↥(fiber π i)) : (eBar π hfib e).proj i x = 0 := by
  have hs : ∀ y : ↥(fiber π i), Pi.single (M := fun _ ↦ ℝ) e 1 y.1 = 0 := fun y ↦ by
    have hne : y.1 ≠ e := fun hy ↦ hi ((mem_fiber.mp y.2).symm.trans (congrArg π hy))
    simp [hne]
  simp [NpiSpace.proj, eBar, hs]

private lemma eBar_proj_of_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {e : E} {i : ι} (hi : π e = i) (x : ↥(fiber π i)) :
    (eBar π hfib e).proj i x = (if x.1 = e then (1 : ℝ) else 0) - ((fiber π i).card : ℝ)⁻¹ := by
  have hsum : ∑ y : ↥(fiber π i), Pi.single (M := fun _ ↦ ℝ) e 1 y.1 = 1 := by
    rw [Finset.sum_eq_single ⟨e, mem_fiber.mpr hi⟩
      (fun y _ hne ↦ by have hy : y.1 ≠ e := fun h ↦ hne (Subtype.ext h); simp [hy])
      (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rw [NpiSpace.proj, eBar, toNpi_val, fiberQuotEquivZeroSum_mk, hsum, mul_one, Pi.single_apply]

/-- The pointed cone `σ_C = cone {ē_S | S ∈ C}` in `N^π_ℝ` (`def:Sigma`). -/
noncomputable def coloredCone (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (σ : Finset (NonemptyColored π)) : PointedCone ℝ (NpiSpace π hfib) :=
  PointedCone.hull ℝ ((fun S : NonemptyColored π ↦ eBarSet π hfib S.1.1) '' (σ : Set _))

theorem mem_coloredCone_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} {m : NpiSpace π hfib} :
    m ∈ coloredCone π hfib σ ↔
      ∃ c : ↥σ → ℝ, (∀ S, 0 ≤ c S) ∧ m = ∑ S : ↥σ, c S • eBarSet π hfib S.1.1.1 := by
  classical
  refine ⟨fun hm ↦ ?_, fun ⟨c, hc, hEq⟩ ↦ hEq ▸ Submodule.sum_mem _ fun S _ ↦
    PointedCone.smul_mem _ (hc S) (PointedCone.subset_hull ⟨S.1, S.2, rfl⟩)⟩
  obtain ⟨d, hsupp, hnn, hsum⟩ := PointedCone.mem_hull_set.mp hm
  have hpre : ∀ y : ↥d.support, ∃ S : ↥σ, eBarSet π hfib S.1.1.1 = y.1 := fun y ↦ by
    obtain ⟨S, hS, hEq⟩ := hsupp y.2; exact ⟨⟨S, hS⟩, hEq⟩
  let rep : ↥d.support → ↥σ := fun y ↦ (hpre y).choose
  refine ⟨fun S ↦ ∑ y ∈ d.support.attach.filter (fun y ↦ rep y = S), d y.1,
    fun _ ↦ Finset.sum_nonneg fun y _ ↦ hnn y.1, ?_⟩
  rw [← hsum, Finsupp.sum, ← Finset.sum_attach d.support,
    ← Finset.sum_fiberwise_of_maps_to (g := rep) (fun _ _ ↦ Finset.mem_univ _)]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun y hy ↦ by
      rw [← (hpre y).choose_spec, show (hpre y).choose = S from (Finset.mem_filter.mp hy).2]

end NpiBasisVecs
end FiberQuotDef

section NpiInner
variable {E ι : Type*} [Fintype E] [Fintype ι] [DecidableEq ι]

/-- Symmetric positive-definite inner product core on `NpiSpace π hfib` (Section 3.2). -/
@[instance_reducible]
noncomputable def npiInnerCore (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    InnerProductSpace.Core ℝ (NpiSpace π hfib) where
  inner u v := ∑ i : ι, ((fiber π i).card : ℝ) / (((fiber π i).card : ℝ) - 1) *
    ∑ x : ↥(fiber π i), u.proj i x * v.proj i x
  conj_inner_symm _ _ := by
    simp only [starRingEnd_apply, star_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
  re_inner_nonneg u := Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (by have hi : (2 : ℝ) ≤ (fiber π i).card := by exact_mod_cast hfib i
        exact div_nonneg (by linarith) (by linarith))
    (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  definite u hu := by
    have hpos : ∀ i : ι, 0 < ((fiber π i).card : ℝ) / (((fiber π i).card : ℝ) - 1) := fun i ↦ by
      have hi : (2 : ℝ) ≤ (fiber π i).card := by exact_mod_cast hfib i
      exact div_pos (by linarith) (by linarith)
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg (hpos i).le (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)).mp hu
    ext i
    have hs0 := (mul_eq_zero.mp (hi0 i (Finset.mem_univ i))).resolve_left (hpos i).ne'
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (u.proj i x)).mp hs0
    have hp0 : fiberQuotEquivZeroSum π i (by have := hfib i; omega) (u.val i) = 0 := by
      ext x; exact mul_self_eq_zero.mp (hx0 x (Finset.mem_univ x))
    exact (fiberQuotEquivZeroSum π i (by have := hfib i; omega)).injective
      (hp0.trans (map_zero _).symm)
  add_left u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ by
        have h : (u + v).proj i x = u.proj i x + v.proj i x := by
          simp only [NpiSpace.proj, NpiSpace.val_add, map_add]; rfl
        rw [h, add_mul])
  smul_left u v r := by
    simp only [starRingEnd_apply, star_trivial]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmul : ∑ x : ↥(fiber π i), (r • u).proj i x * v.proj i x =
        r * ∑ x : ↥(fiber π i), u.proj i x * v.proj i x := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h : (r • u).proj i x = r * u.proj i x := by
        simp only [NpiSpace.proj, NpiSpace.val_smul, map_smul]; rfl
      rw [h, mul_assoc]
    rw [hmul]; ring

/-- Normed abelian group structure on `NpiSpace π hfib` induced by `npiInnerCore`. -/
noncomputable instance instNormedAddCommGroupNpiSpace {π : E → ι}
    {hfib : ∀ i : ι, 2 ≤ (fiber π i).card} : NormedAddCommGroup (NpiSpace π hfib) :=
  (npiInnerCore π hfib).toNormedAddCommGroup
/-- Real inner product space structure on `NpiSpace π hfib` induced by `npiInnerCore`. -/
noncomputable instance instInnerProductSpaceNpiSpace {π : E → ι}
    {hfib : ∀ i : ι, 2 ≤ (fiber π i).card} : InnerProductSpace ℝ (NpiSpace π hfib) :=
  InnerProductSpace.ofCore (npiInnerCore π hfib).toCore

theorem NpiSpace.inner_def {π : E → ι} {hfib : ∀ i : ι, 2 ≤ (fiber π i).card}
    (u v : NpiSpace π hfib) :
    ⟪u, v⟫_ℝ = ∑ i : ι, ((fiber π i).card : ℝ) / (((fiber π i).card : ℝ) - 1) *
      ∑ x : ↥(fiber π i), u.proj i x * v.proj i x := rfl

theorem inner_eBar_eq [DecidableEq E] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (m : NpiSpace π hfib) (e : E) :
    ⟪m, eBar π hfib e⟫_ℝ = ((fiber π (π e)).card : ℝ) / (((fiber π (π e)).card : ℝ) - 1) *
      m.proj (π e) ⟨e, mem_fiber.mpr rfl⟩ := by
  rw [NpiSpace.inner_def, Finset.sum_eq_single (π e)
    (fun i _ hi ↦ by
      rw [Finset.sum_eq_zero fun x _ ↦ by rw [eBar_proj_of_ne π hfib e hi x, mul_zero], mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  congr 1
  have hrew : ∑ x : ↥(fiber π (π e)), m.proj (π e) x * (eBar π hfib e).proj (π e) x =
      ∑ x : ↥(fiber π (π e)), m.proj (π e) x * (if x.1 = e then (1 : ℝ) else 0) -
        ((fiber π (π e)).card : ℝ)⁻¹ * ∑ x : ↥(fiber π (π e)), m.proj (π e) x := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [eBar_proj_of_eq π hfib rfl]; ring
  rw [hrew, m.sum_proj (π e), mul_zero, sub_zero, Finset.sum_eq_single ⟨e, mem_fiber.mpr rfl⟩
    (fun x _ hne ↦ by have hx : x.1 ≠ e := fun h ↦ hne (Subtype.ext h); simp [hx])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

theorem inner_eBar_self [DecidableEq E] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (e : E) : ⟪eBar π hfib e, eBar π hfib e⟫_ℝ = 1 := by
  rw [inner_eBar_eq, eBar_proj_of_eq π hfib rfl]
  have hge : (2 : ℝ) ≤ (fiber π (π e)).card := by exact_mod_cast hfib (π e)
  simp only [ite_true]; field_simp [show ((fiber π (π e)).card : ℝ) ≠ 0 by linarith,
    show ((fiber π (π e)).card : ℝ) - 1 ≠ 0 by linarith]

theorem inner_eBar_of_same_color [DecidableEq E] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {e e' : E} (hπ : π e = π e') (hne : e ≠ e') :
    ⟪eBar π hfib e, eBar π hfib e'⟫_ℝ = - (1 / (((fiber π (π e)).card : ℝ) - 1)) := by
  have hcard : (fiber π (π e')).card = (fiber π (π e)).card := by rw [hπ]
  rw [inner_eBar_eq, eBar_proj_of_eq π hfib hπ, hcard]
  have hge : (2 : ℝ) ≤ (fiber π (π e)).card := by exact_mod_cast hfib (π e)
  simp only [Ne.symm hne, ite_false, zero_sub]
  field_simp [show ((fiber π (π e)).card : ℝ) ≠ 0 by linarith,
    show ((fiber π (π e)).card : ℝ) - 1 ≠ 0 by linarith]

theorem inner_eBar_of_ne_color [DecidableEq E] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {e e' : E} (hπ : π e ≠ π e') : ⟪eBar π hfib e, eBar π hfib e'⟫_ℝ = 0 := by
  rw [inner_eBar_eq, eBar_proj_of_ne π hfib e (Ne.symm hπ), mul_zero]

theorem orthonormal_eBar_of_isColored [DecidableEq E] (π : E → ι)
    (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) (S : ColoredFinset π) :
    Orthonormal ℝ (fun e : ↥S.1 ↦ eBar π hfib e.1) := by
  rw [orthonormal_iff_ite]; intro a b
  by_cases hab : a = b
  · subst hab; simp only [ite_true, inner_eBar_self]
  · simp only [hab, ite_false]
    exact inner_eBar_of_ne_color π hfib fun h ↦ hab (Subtype.ext (S.isColored a.2 b.2 h))

theorem inner_eBarSet_eBar [DecidableEq E] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) {e : E} (he : e ∈ S.1) : ⟪eBarSet π hfib S.1, eBar π hfib e⟫_ℝ = 1 := by
  rw [eBarSet, sum_inner, Finset.sum_eq_single e
    (fun x hx hne ↦ inner_eBar_of_ne_color π hfib fun h ↦ hne (S.isColored hx he h))
    (fun h ↦ absurd he h), inner_eBar_self]

theorem inner_toNpi_of_colored (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (S : ColoredFinset π) (x y : E → ℝ) (hx : ∀ e ∉ S.1, x e = 0) (hy : ∀ e ∉ S.1, y e = 0) :
    ⟪toNpi π hfib x, toNpi π hfib y⟫_ℝ = ∑ e ∈ S.1, x e * y e := by
  classical
  have hsupp : ∀ z : E → ℝ, (∀ e ∉ S.1, z e = 0) →
      toNpi π hfib z = ∑ e ∈ S.1, z e • eBar π hfib e := fun z hz ↦ by
    rw [toNpi_eq_sum_eBar]
    exact (Finset.sum_subset (Finset.subset_univ S.1) fun e _ he ↦ by simp [hz e he]).symm
  rw [hsupp x hx, hsupp y hy, sum_inner]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  rw [inner_sum, Finset.sum_eq_single e
    (fun e' he' hne ↦ by rw [real_inner_smul_left, real_inner_smul_right,
      inner_eBar_of_ne_color π hfib fun h ↦ hne (S.isColored he' he h.symm), mul_zero, mul_zero])
    (fun h ↦ absurd he h), real_inner_smul_left, real_inner_smul_right, inner_eBar_self, mul_one]

end NpiInner

/-- The ray generators `{ē_S | S ∈ σ}` of any colored chain `σ` are linearly independent
over `ℝ`. -/
theorem linearIndependent_eBarSet_chain {E ι : Type*} [Fintype E] [DecidableEq E] [Finite ι]
    [DecidableEq ι] (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} (hσ : IsColoredChain π σ) :
    LinearIndependent ℝ (fun S : ↥σ ↦ eBarSet π hfib S.1.1.1) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]; intro c hc
  by_contra hnot; push Not at hnot
  let supp : Finset (NonemptyColored π) := σ.filter (fun S ↦ ∃ hS : S ∈ σ, c ⟨S, hS⟩ ≠ 0)
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨S, hS⟩ := hnot; exact ⟨S.1, Finset.mem_filter.mpr ⟨S.2, S.2, hS⟩⟩
  obtain ⟨M, hMsupp, hMmax⟩ :=
    (hσ.subset (Finset.filter_subset _ _)).exists_max_of_nonempty hsupp_ne
  obtain ⟨hMσ, _, hcM⟩ := Finset.mem_filter.mp hMsupp
  obtain ⟨e, heM, he_not⟩ : ∃ e ∈ M.1.1, ∀ S ∈ supp, S ≠ M → e ∉ S.1.1 := by
    by_cases hprev : (supp.erase M).Nonempty
    · obtain ⟨P, hPprev, hPmax⟩ := (hσ.subset ((Finset.erase_subset M supp).trans
        (Finset.filter_subset _ _))).exists_max_of_nonempty hprev
      obtain ⟨e, heM, heP⟩ := Finset.exists_of_ssubset (lt_of_le_of_ne
        (hMmax P (Finset.mem_of_mem_erase hPprev))
        fun h ↦ (Finset.mem_erase.mp hPprev).1 (Subtype.ext (ColoredFinset.ext h)))
      exact ⟨e, heM, fun S hS hSM hm ↦ heP (hPmax S (Finset.mem_erase.mpr ⟨hSM, hS⟩) hm)⟩
    · obtain ⟨e, heM⟩ := M.2
      exact ⟨e, heM, fun S hS hSM _ ↦ hprev ⟨S, Finset.mem_erase.mpr ⟨hSM, hS⟩⟩⟩
  have h0 : ∑ S : ↥σ, ⟪c S • eBarSet π hfib S.1.1.1, eBar π hfib e⟫_ℝ = 0 := by
    rw [← sum_inner, hc, inner_zero_left]
  rw [Finset.sum_eq_single ⟨M, hMσ⟩] at h0
  · rw [real_inner_smul_left, inner_eBarSet_eBar π hfib M.1 heM, mul_one] at h0; exact hcM h0
  · intro S _ hne
    by_cases hcS : c S = 0
    · simp [hcS]
    · have hSsupp : S.1 ∈ supp := Finset.mem_filter.mpr ⟨S.2, S.2, hcS⟩
      rw [real_inner_smul_left, eBarSet, sum_inner, Finset.sum_eq_zero fun x hx ↦
        inner_eBar_of_ne_color π hfib fun h ↦ he_not S.1 hSsupp (fun h' ↦ hne (Subtype.ext h'))
          ((M.1.isColored (hMmax S.1 hSsupp hx) heM h) ▸ hx), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 3. The `π`-Colored Simplicial Fan, Balancing, and Chow Ring -/

section ColoredFanAndChow

variable {E ι : Type} [Fintype E] [DecidableEq E] [Fintype ι] [DecidableEq ι]

/-- Linear evaluation map `N^π_ℝ → (NonemptyColored π → ℝ)` sending `m` to `S ↦ ⟪m, ē_S⟫`. -/
noncomputable def coloredFanLinMap (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    NpiSpace π hfib →ₗ[ℝ] (NonemptyColored π → ℝ) where
  toFun m S := ⟪m, eBarSet π hfib S.1.1⟫_ℝ
  map_add' _ _ := by ext S; exact inner_add_left _ _ _
  map_smul' _ _ := by ext S; exact real_inner_smul_left _ _ _

/-- The `π`-colored simplicial fan `Σ^π` on `NonemptyColored π` (`def:Sigma`). -/
noncomputable def coloredFan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    SimplicialFan (NonemptyColored π) where
  dim := Fintype.card ι
  cones := Finset.univ.filter (IsColoredChain π)
  empty_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isColoredChain_empty π⟩
  singleton_mem S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isColoredChain_singleton π S⟩
  down_closed hσ hτσ := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2.subset hτσ⟩
  card_le_dim hσ := (Finset.mem_filter.mp hσ).2.card_le
  pure hσ := by
    obtain ⟨τ, hτ, hsub, hcard⟩ :=
      (Finset.mem_filter.mp hσ).2.exists_maxChain (surjective_of_two_le_card_fiber hfib)
    exact ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩, hsub, hcard⟩
  linForms := LinearMap.range (coloredFanLinMap π hfib)
  simplicial {σ} hσ c := by
    let v : ↥σ → NpiSpace π hfib := fun S ↦ eBarSet π hfib S.1.1.1
    let b := Module.Basis.span (linearIndependent_eBarSet_chain π hfib (Finset.mem_filter.mp hσ).2)
    let K : Submodule ℝ (NpiSpace π hfib) := Submodule.span ℝ (Set.range v)
    obtain ⟨L, hKL⟩ := Submodule.exists_isCompl K
    let φ : NpiSpace π hfib →ₗ[ℝ] ℝ :=
      (b.constr ℝ (fun S : ↥σ ↦ c S.1)).comp (K.projectionOnto L hKL)
    let m : NpiSpace π hfib :=
      (InnerProductSpace.toDual ℝ (NpiSpace π hfib)).symm φ.toContinuousLinearMap
    refine ⟨coloredFanLinMap π hfib m, ⟨m, rfl⟩, fun S hS ↦ ?_⟩
    let xK : K := ⟨v ⟨S, hS⟩, Submodule.subset_span ⟨⟨S, hS⟩, rfl⟩⟩
    have hm : ⟪m, v ⟨S, hS⟩⟫_ℝ = φ xK.1 := by
      change (InnerProductSpace.toDual ℝ (NpiSpace π hfib) m) xK.1 = _; simp [m]
    have hbv : b ⟨S, hS⟩ = xK := by ext; simp [b, xK, v]
    calc coloredFanLinMap π hfib m S = (b.constr ℝ (fun T : ↥σ ↦ c T.1))
            (K.projectionOnto L hKL xK.1) := hm
      _ = (b.constr ℝ (fun T : ↥σ ↦ c T.1)) (b ⟨S, hS⟩) := by
          rw [hbv, Submodule.projectionOnto_apply_left hKL xK]
      _ = c S := b.constr_basis ℝ _ ⟨S, hS⟩

@[simp] theorem coloredFan_dim (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).dim = Fintype.card ι := rfl

@[simp] theorem mem_coloredFan_cones_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} : σ ∈ (coloredFan π hfib).cones ↔ IsColoredChain π σ := by
  simp [coloredFan]

theorem coloredFan_linForms_eq (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).linForms = LinearMap.range (coloredFanLinMap π hfib) := rfl

/-- Characterization of linear forms on `coloredFan π hfib`: `f ∈ linForms` iff
`f S = ∑_{e ∈ S} w e` for some fiberwise zero-sum weight `w : E → ℝ`. -/
theorem mem_coloredFan_linForms_iff (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    (f : NonemptyColored π → ℝ) :
    f ∈ (coloredFan π hfib).linForms ↔
      ∃ w : E → ℝ, (∀ i : ι, ∑ e ∈ fiber π i, w e = 0) ∧
        ∀ S : NonemptyColored π, f S = ∑ e ∈ S.1.1, w e := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun e ↦ ⟪m, eBar π hfib e⟫_ℝ,
      fun i ↦ by rw [← inner_sum, sum_eBar_fiber, inner_zero_right],
      fun S ↦ by simp only [coloredFanLinMap, LinearMap.coe_mk, AddHom.coe_mk, eBarSet, inner_sum]⟩
  · rintro ⟨w, hw, hf⟩
    let m : NpiSpace π hfib :=
      ⟨fun i ↦ Submodule.Quotient.mk fun x : ↥(fiber π i) ↦
        (((fiber π i).card : ℝ) - 1) / ((fiber π i).card : ℝ) * w x.1⟩
    refine ⟨m, ?_⟩; ext S; rw [hf S]
    simp only [coloredFanLinMap, LinearMap.coe_mk, AddHom.coe_mk, eBarSet, inner_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [inner_eBar_eq]
    have hsum0 : ∑ y : ↥(fiber π (π e)),
        (((fiber π (π e)).card : ℝ) - 1) / ((fiber π (π e)).card : ℝ) * w y.1 = 0 := by
      rw [← Finset.mul_sum, Finset.sum_coe_sort (fiber π (π e)) w, hw (π e), mul_zero]
    have hproj : m.proj (π e) ⟨e, mem_fiber.mpr rfl⟩ =
        (((fiber π (π e)).card : ℝ) - 1) / ((fiber π (π e)).card : ℝ) * w e := by
      change (fiberQuotEquivZeroSum π (π e) _ (Submodule.Quotient.mk _)).1 _ = _
      rw [fiberQuotEquivZeroSum_mk, hsum0, mul_zero, sub_zero]
    rw [hproj]
    have hge : (2 : ℝ) ≤ (fiber π (π e)).card := by exact_mod_cast hfib (π e)
    field_simp [show ((fiber π (π e)).card : ℝ) ≠ 0 by linarith,
      show ((fiber π (π e)).card : ℝ) - 1 ≠ 0 by linarith]

/-- The `π`-colored fan `coloredFan π hfib` is balanced with constant weight `1`
(`eq:balancing`). -/
theorem isBalanced_coloredFan (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).IsBalanced := by
  intro τ hτ hcard f hf hfz
  rw [mem_coloredFan_cones_iff] at hτ; rw [coloredFan_dim] at hcard
  obtain ⟨w, hw_sum, hf_eq⟩ := (mem_coloredFan_linForms_iff π hfib f).mp hf
  let n := Fintype.card ι
  let cards := τ.image (fun S : NonemptyColored π ↦ S.1.1.card)
  have hcards_sub : cards ⊆ Finset.Icc 1 n := fun m hm ↦ by
    obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hm; exact Finset.mem_Icc.mpr ⟨S.card_pos, S.card_le⟩
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp (by
    rw [Finset.card_sdiff_of_subset hcards_sub, Nat.card_Icc,
      Finset.card_image_of_injOn hτ.injOn_card]; omega : (Finset.Icc 1 n \ cards).card = 1)
  obtain ⟨hk_icc, hk_not⟩ := Finset.mem_sdiff.mp (hk_eq.symm ▸ Finset.mem_singleton_self k)
  obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk_icc
  have hcmem : ∀ m, 1 ≤ m → m ≤ n → m ≠ k → m ∈ cards := fun m hm1 hmn hmk ↦ by
    by_contra hm; exact hmk (Finset.mem_singleton.mp (hk_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨hm1, hmn⟩, hm⟩))
  have hRcard : ∀ R, R ∉ τ → IsColoredChain π (insert R τ) → R.1.1.card = k := fun R hRn hRc ↦
    Finset.mem_singleton.mp (hk_eq ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_Icc.mpr ⟨R.card_pos, R.card_le⟩, fun hm ↦ by
        obtain ⟨S, hSτ, hSc⟩ := Finset.mem_image.mp hm
        exact hRn ((hRc.injOn_card (Finset.mem_insert_self R τ)
          (Finset.mem_insert_of_mem hSτ) hSc.symm) ▸ hSτ)⟩)
  obtain ⟨S_lo, hlo_c, hlo_w, hlo_ge, hlo_le, hlo_gt⟩ :
      ∃ S_lo : ColoredFinset π, S_lo.1.card = k - 1 ∧ (∑ e ∈ S_lo.1, w e = 0) ∧
        (∀ S ∈ τ, S.1.1.card < k → S.1.1 ⊆ S_lo.1) ∧
        (∀ R, R ∉ τ → IsColoredChain π (insert R τ) → S_lo.1 ⊆ R.1.1) ∧
        (∀ S ∈ τ, k < S.1.1.card → S_lo.1 ⊆ S.1.1) := by
    by_cases hk1_eq : k = 1
    · exact ⟨⊥, by simp [hk1_eq], by simp, fun S _ h ↦ by have := S.card_pos; omega,
        fun _ _ _ ↦ Finset.empty_subset _, fun _ _ _ ↦ Finset.empty_subset _⟩
    · obtain ⟨L, hLτ, hLc⟩ := Finset.mem_image.mp (hcmem (k - 1) (by omega) (by omega) (by omega))
      have hLc' : L.1.1.card = k - 1 := hLc
      refine ⟨L.1, hLc', (hf_eq L).symm.trans (hfz L hLτ),
        fun S hS hlt ↦ (hτ S hS L hLτ).elim id fun h2 ↦
          (Finset.eq_of_subset_of_card_le h2 (by omega)).symm.subset,
        fun R hRn hRc ↦ (hRc L (Finset.mem_insert_of_mem hLτ) R (Finset.mem_insert_self R τ)).elim
          id fun h2 ↦ absurd (Finset.card_le_card h2) (by have := hRcard R hRn hRc; omega),
        fun S hS hgt ↦ (hτ L hLτ S hS).elim id fun h2 ↦
          absurd (Finset.card_le_card h2) (by omega)⟩
  by_cases hkn_lt : k < n
  · obtain ⟨H, hHτ, hHc⟩ := Finset.mem_image.mp (hcmem (k + 1) (by omega) (by omega) (by omega))
    have hHc' : H.1.1.card = k + 1 := hHc
    have hloH : S_lo.1 ⊆ H.1.1 := hlo_gt H hHτ (by omega)
    obtain ⟨a, b, hab, hdiff⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_sdiff_of_subset hloH, hHc', hlo_c]; omega : (H.1.1 \ S_lo.1).card = 2)
    obtain ⟨haH, ha_not⟩ := Finset.mem_sdiff.mp (by rw [hdiff]; simp : a ∈ H.1.1 \ S_lo.1)
    obtain ⟨hbH, hb_not⟩ := Finset.mem_sdiff.mp (by rw [hdiff]; simp : b ∈ H.1.1 \ S_lo.1)
    let Ra : NonemptyColored π :=
      ⟨⟨insert a S_lo.1, H.1.isColored.subset (Finset.insert_subset haH hloH)⟩,
        Finset.insert_nonempty a _⟩
    let Rb : NonemptyColored π :=
      ⟨⟨insert b S_lo.1, H.1.isColored.subset (Finset.insert_subset hbH hloH)⟩,
        Finset.insert_nonempty b _⟩
    have hRab : Ra ≠ Rb := fun h ↦ by
      have hset : insert a S_lo.1 = insert b S_lo.1 :=
        congrArg (fun S : NonemptyColored π ↦ S.1.1) h
      exact (Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self a S_lo.1)).elim hab ha_not
    have hmk : ∀ R : NonemptyColored π, S_lo.1 ⊆ R.1.1 → R.1.1 ⊆ H.1.1 → R.1.1.card = k →
        R ∉ τ ∧ IsColoredChain π (insert R τ) := fun R hSR hRH hRc ↦
      ⟨fun hRτ ↦ hk_not (Finset.mem_image.mpr ⟨R, hRτ, hRc⟩),
       isColoredChain_insert hτ fun S hS ↦ by
         rcases lt_or_gt_of_ne (fun h ↦ hk_not (Finset.mem_image.mpr ⟨S, hS, h⟩)) with hlt | hgt
         · exact Or.inl ((hlo_ge S hS hlt).trans hSR)
         · exact Or.inr ((hτ H hHτ S hS).elim hRH.trans fun h2 ↦
             (Finset.eq_of_subset_of_card_le h2 (by omega)).symm ▸ hRH)⟩
    have hfil : Finset.univ.filter
        (fun R : NonemptyColored π ↦ R ∉ τ ∧ insert R τ ∈ (coloredFan π hfib).cones) =
        {Ra, Rb} := by
      ext R
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_coloredFan_cones_iff,
        Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hRn, hRc⟩ ↦ ?_, fun h ↦ h.elim
        (fun h ↦ h ▸ hmk Ra (Finset.subset_insert _ _) (Finset.insert_subset haH hloH) (by
          change (insert a S_lo.1).card = k
          rw [Finset.card_insert_of_notMem ha_not, hlo_c]; omega))
        (fun h ↦ h ▸ hmk Rb (Finset.subset_insert _ _) (Finset.insert_subset hbH hloH) (by
          change (insert b S_lo.1).card = k
          rw [Finset.card_insert_of_notMem hb_not, hlo_c]; omega))⟩
      have hRk := hRcard R hRn hRc; have hSR := hlo_le R hRn hRc
      have hRH : R.1.1 ⊆ H.1.1 :=
        (hRc R (Finset.mem_insert_self R τ) H (Finset.mem_insert_of_mem hHτ)).elim id fun h2 ↦
          absurd (Finset.card_le_card h2) (by omega)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp
        (by rw [Finset.card_sdiff_of_subset hSR, hRk, hlo_c]; omega : (R.1.1 \ S_lo.1).card = 1)
      have hxin := Finset.sdiff_subset_sdiff hRH Finset.Subset.rfl
        (hx.symm ▸ Finset.mem_singleton_self x)
      rw [hdiff, Finset.mem_insert, Finset.mem_singleton] at hxin
      have hReq : R.1.1 = insert x S_lo.1 := by
        have := Finset.sdiff_union_of_subset hSR; rw [hx, Finset.singleton_union] at this
        exact this.symm
      rcases hxin with rfl | rfl
      · exact Or.inl (Subtype.ext (ColoredFinset.ext hReq))
      · exact Or.inr (Subtype.ext (ColoredFinset.ext hReq))
    rw [hfil, Finset.sum_pair hRab, hf_eq Ra, hf_eq Rb]
    have hH0 : w a + w b + ∑ e ∈ S_lo.1, w e = 0 := by
      rw [← Finset.sum_pair hab, ← hdiff, ← Finset.sum_union Finset.sdiff_disjoint,
        Finset.sdiff_union_of_subset hloH]
      exact (hf_eq H).symm.trans (hfz H hHτ)
    change (∑ e ∈ insert a S_lo.1, w e) + (∑ e ∈ insert b S_lo.1, w e) = 0
    rw [Finset.sum_insert ha_not, Finset.sum_insert hb_not]; linarith
  · have hkn_eq : k = n := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp (by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Finset.card_image_of_injOn S_lo.isColored, hlo_c, hkn_eq]
      change n - (n - 1) = 1; omega : (Finset.univ \ S_lo.1.image π).card = 1)
    have hi₀_not : i₀ ∉ S_lo.1.image π :=
      (Finset.mem_sdiff.mp (hi₀.symm ▸ Finset.mem_singleton_self i₀)).2
    have hext : ∀ e ∈ fiber π i₀, e ∉ S_lo.1 ∧ IsColored π (insert e S_lo.1) := fun e he ↦ by
      have hpe : π e = i₀ := mem_fiber.mp he
      have hnot : e ∉ S_lo.1 := fun hm ↦ hi₀_not (hpe ▸ Finset.mem_image_of_mem π hm)
      exact ⟨hnot, (S_lo.isColored.insert_iff_of_notMem hnot).mpr fun x hx hpx ↦
        hi₀_not (hpe ▸ hpx ▸ Finset.mem_image_of_mem π hx)⟩
    have hbij : ∑ R ∈ Finset.univ.filter
          (fun R : NonemptyColored π ↦ R ∉ τ ∧ insert R τ ∈ (coloredFan π hfib).cones), f R =
        ∑ e ∈ fiber π i₀, w e := by
      symm
      refine Finset.sum_bij
        (fun e he ↦ (⟨⟨insert e S_lo.1, (hext e he).2⟩, Finset.insert_nonempty e _⟩ :
          NonemptyColored π)) ?_ ?_ ?_ ?_
      · intro e he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hm ↦ hk_not
          (Finset.mem_image.mpr ⟨_, hm, by
            change (insert e S_lo.1).card = k
            rw [Finset.card_insert_of_notMem (hext e he).1, hlo_c]; omega⟩),
          (mem_coloredFan_cones_iff π hfib).mpr (isColoredChain_insert hτ fun S hS ↦
            Or.inl ((hlo_ge S hS (by
              have hne : S.1.1.card ≠ k := fun h ↦ hk_not (Finset.mem_image.mpr ⟨S, hS, h⟩)
              have := S.card_le; omega)).trans (Finset.subset_insert e _)))⟩
      · intro e₁ he₁ e₂ _ hEq
        have hset : insert e₁ S_lo.1 = insert e₂ S_lo.1 :=
          congrArg (fun S : NonemptyColored π ↦ S.1.1) hEq
        exact (Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self e₁ S_lo.1)).elim
          id fun h2 ↦ False.elim ((hext e₁ he₁).1 h2)
      · intro R hR; obtain ⟨_, hRn, hRc⟩ := Finset.mem_filter.mp hR
        rw [mem_coloredFan_cones_iff] at hRc; have hSR := hlo_le R hRn hRc
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp
          (by rw [Finset.card_sdiff_of_subset hSR, hRcard R hRn hRc, hlo_c]; omega :
            (R.1.1 \ S_lo.1).card = 1)
        obtain ⟨heR, he_not⟩ := Finset.mem_sdiff.mp (he.symm ▸ Finset.mem_singleton_self e)
        have hpe : π e = i₀ := Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hm ↦ by
            obtain ⟨x, hx, hpx⟩ := Finset.mem_image.mp hm
            exact he_not ((R.1.isColored (hSR hx) heR hpx) ▸ hx)⟩)
        have hReq : insert e S_lo.1 = R.1.1 := by
          have := Finset.sdiff_union_of_subset hSR; rwa [he, Finset.singleton_union] at this
        exact ⟨e, mem_fiber.mpr hpe, Subtype.ext (ColoredFinset.ext hReq)⟩
      · intro e he; rw [hf_eq]; change w e = ∑ x ∈ insert e S_lo.1, w x
        rw [Finset.sum_insert (hext e he).1, hlo_w, add_zero]
    rw [hbij, hw_sum i₀]

/-- The unique normalized degree functional `∫_{Σ^π} : A^n(Σ^π) → ℝ`. -/
noncomputable def coloredDeg (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card) :
    (coloredFan π hfib).piece (Fintype.card ι) →ₗ[ℝ] ℝ :=
  (coloredFan π hfib).balancedDeg (isBalanced_coloredFan π hfib)

@[simp] theorem coloredDeg_coneMonomial (π : E → ι) (hfib : ∀ i : ι, 2 ≤ (fiber π i).card)
    {σ : Finset (NonemptyColored π)} (hσ : IsColoredChain π σ) (hc : σ.card = Fintype.card ι) :
    coloredDeg π hfib ⟨(coloredFan π hfib).coneMonomial σ,
      hc ▸ (coloredFan π hfib).coneMonomial_mem_piece σ⟩ = 1 :=
  (coloredFan π hfib).balancedDeg_coneMonomial (isBalanced_coloredFan π hfib)
    ((mem_coloredFan_cones_iff π hfib).mpr hσ) hc


end ColoredFanAndChow

end Papers.arxiv_2311_09314
