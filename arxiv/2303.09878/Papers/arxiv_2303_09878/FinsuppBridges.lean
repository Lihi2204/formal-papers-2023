module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Z. Kiss and Csaba Sándor,
   "Unique representations of integers by linear forms", arXiv:2303.09878,
   https://arxiv.org/abs/2303.09878, Journal of Combinatorial Theory, Series A (2025),
   doi:10.1016/j.jcta.2025.106007. Original paper copyright (c) 2023-2025 Sándor Z. Kiss and
   Csaba Sándor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09878.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Fin

/-!
# Finitely Supported Unique-Representation Bridges

Unified finitely supported unique-representation predicate `IsUniqueFinsuppRep` and equivalences
with finite linear-form tuple counts (`linearRepCount`), infinite series representations
(`HasSum`), zero-inserted digit sets (`insert 0 A`), and strictly increasing finite index-tuple
representations for Sándor Z. Kiss and Csaba Sándor, *"Unique representations of integers by
linear forms"* ([arXiv:2303.09878](https://arxiv.org/abs/2303.09878)).

## Main declarations

* `Papers.arxiv_2303_09878.IsUniqueFinsuppRep`: unified unique-representation predicate on
  `(Λ, A)` via finitely supported functions `f : ℕ →₀ ℕ`.
* `Papers.arxiv_2303_09878.forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep`: equivalence
  between `∀ n, linearRepCount A lam n = 1` and `IsUniqueFinsuppRep (Set.range lam) A`.
* `Papers.arxiv_2303_09878.forall_existsUnique_hasSum_iff_isUniqueFinsuppRep`: equivalence
  between `∀ n, ∃! idx, HasSum (fun j ↦ lam j * a (idx j)) n` and
  `IsUniqueFinsuppRep (Set.range lam) (Set.range a)`.
* `Papers.arxiv_2303_09878.isUniqueFinsuppRep_insert_zero_iff`: equivalence between
  `IsUniqueFinsuppRep Λ (insert 0 A)` and unique representations of `n ≥ 1` with nonzero digits in
  `A \ {0}`.
* `Papers.arxiv_2303_09878.forall_existsUnique_finTuple_iff_isUniqueFinsuppRep`: equivalence
  between unique finite strictly increasing index-tuple representations for `n ≥ 1` and
  `IsUniqueFinsuppRep (Set.range lam) (insert 0 (Set.range a))`.

## Source correspondence

Corresponds to the three representation models in Section 1 (`main.tex`, lines 144–187) of
`arXiv:2303.09878`:
* Finite linear forms (`main.tex`, lines 144–154):
  `forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep`.
* Infinite series representations (`main.tex`, lines 158–171):
  `forall_existsUnique_hasSum_iff_isUniqueFinsuppRep`.
* Positive-integer finite-length representations (`main.tex`, lines 173–187):
  `isUniqueFinsuppRep_insert_zero_iff` and
  `forall_existsUnique_finTuple_iff_isUniqueFinsuppRep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_09878

/-- Unified unique-representation predicate for a coefficient set `Λ ⊆ ℕ` and digit set `A ⊆ ℕ`:
`0 ∈ A`, every `μ ∈ Λ` satisfies `1 ≤ μ`, and every `n : ℕ` admits a unique finitely supported
representation `f : ℕ →₀ ℕ` with support in `Λ`, nonzero values in `A`, and weighted sum
`f.sum (fun μ c ↦ μ * c) = n`. -/
def IsUniqueFinsuppRep (Λ A : Set ℕ) : Prop :=
  0 ∈ A ∧ (∀ μ ∈ Λ, 1 ≤ μ) ∧
    ∀ n : ℕ, ∃! f : ℕ →₀ ℕ,
      (↑f.support : Set ℕ) ⊆ Λ ∧ (∀ μ ∈ f.support, f μ ∈ A) ∧ f.sum (fun μ c ↦ μ * c) = n

/-- Definitional unfolding of `IsUniqueFinsuppRep`. -/
theorem isUniqueFinsuppRep_def (Λ A : Set ℕ) :
    IsUniqueFinsuppRep Λ A =
      (0 ∈ A ∧ (∀ μ ∈ Λ, 1 ≤ μ) ∧
        ∀ n : ℕ, ∃! f : ℕ →₀ ℕ,
          (↑f.support : Set ℕ) ⊆ Λ ∧ (∀ μ ∈ f.support, f μ ∈ A) ∧
            f.sum (fun μ c ↦ μ * c) = n) := rfl

theorem isUniqueFinsuppRep_iff {Λ A : Set ℕ} :
    IsUniqueFinsuppRep Λ A ↔
      0 ∈ A ∧ (∀ μ ∈ Λ, 1 ≤ μ) ∧
        ∀ n : ℕ, ∃! f : ℕ →₀ ℕ,
          (↑f.support : Set ℕ) ⊆ Λ ∧ (∀ μ ∈ f.support, f μ ∈ A) ∧
            f.sum (fun μ c ↦ μ * c) = n := Iff.rfl

private lemma existsUnique_iff_of_inv {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (f : Subtype P → Subtype Q) (g : Subtype Q → Subtype P)
    (hfg : ∀ x, (g (f x)).1 = x.1) (hgf : ∀ y, (f (g y)).1 = y.1) :
    (∃! x, P x) ↔ (∃! y, Q y) := by
  constructor
  · rintro ⟨x, hx, huniq⟩
    refine ⟨(f ⟨x, hx⟩).1, (f ⟨x, hx⟩).2, fun y hy ↦ ?_⟩
    have heq : g ⟨y, hy⟩ = ⟨x, hx⟩ := Subtype.ext (huniq _ (g ⟨y, hy⟩).2)
    exact (hgf ⟨y, hy⟩).symm.trans (congrArg Subtype.val (congrArg f heq))
  · rintro ⟨y, hy, huniq⟩
    refine ⟨(g ⟨y, hy⟩).1, (g ⟨y, hy⟩).2, fun x hx ↦ ?_⟩
    have heq : f ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext (huniq _ (f ⟨x, hx⟩).2)
    exact (hfg ⟨x, hx⟩).symm.trans (congrArg Subtype.val (congrArg g heq))

private noncomputable def tupleToFinsupp {m : ℕ} {lam : Fin m → ℕ} (hinj : Function.Injective lam)
    (a : Fin m → ℕ) : ℕ →₀ ℕ :=
  Finsupp.embDomain ⟨lam, hinj⟩ (Finsupp.equivFunOnFinite.symm a)

private lemma tupleToFinsupp_apply_lam {m : ℕ} {lam : Fin m → ℕ} (hinj : Function.Injective lam)
    (a : Fin m → ℕ) (i : Fin m) : tupleToFinsupp hinj a (lam i) = a i := by
  simpa [tupleToFinsupp] using
    Finsupp.embDomain_apply_self ⟨lam, hinj⟩ (Finsupp.equivFunOnFinite.symm a) i

private lemma tupleToFinsupp_support_subset {m : ℕ} {lam : Fin m → ℕ}
    (hinj : Function.Injective lam) (a : Fin m → ℕ) :
    (↑(tupleToFinsupp hinj a).support : Set ℕ) ⊆ Set.range lam := by
  intro μ hμ
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hμ
  by_contra hnot
  exact hμ (Finsupp.embDomain_of_notMem_range _ _ _ hnot)

private lemma tupleToFinsupp_sum {m : ℕ} {lam : Fin m → ℕ} (hinj : Function.Injective lam)
    (a : Fin m → ℕ) :
    (tupleToFinsupp hinj a).sum (fun μ c ↦ μ * c) = ∑ i : Fin m, lam i * a i := by
  rw [tupleToFinsupp, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rfl

private lemma tupleToFinsupp_of_finsupp {m : ℕ} {lam : Fin m → ℕ} (hinj : Function.Injective lam)
    {f : ℕ →₀ ℕ} (hsupp : (↑f.support : Set ℕ) ⊆ Set.range lam) :
    tupleToFinsupp hinj (fun i ↦ f (lam i)) = f := by
  ext μ
  by_cases hμ : μ ∈ Set.range lam
  · obtain ⟨i, rfl⟩ := hμ
    exact tupleToFinsupp_apply_lam hinj _ i
  · rw [tupleToFinsupp, Finsupp.embDomain_of_notMem_range _ _ _ hμ]
    by_contra hne
    exact hμ (hsupp (Finsupp.mem_support_iff.mpr (Ne.symm hne)))

/-- Equivalence between finite linear-form uniqueness (`∀ n, linearRepCount A lam n = 1`) and
`IsUniqueFinsuppRep (Set.range lam) A` for strictly increasing positive coefficients `lam`. -/
theorem forall_linearRepCount_eq_one_iff_isUniqueFinsuppRep {m : ℕ} {lam : Fin m → ℕ}
    (hlam_pos : ∀ i, 1 ≤ lam i) (hlam_mono : StrictMono lam) {A : Set ℕ} :
    (∀ n : ℕ, linearRepCount A lam n = 1) ↔ IsUniqueFinsuppRep (Set.range lam) A := by
  have hinj : Function.Injective lam := hlam_mono.injective
  have hbij : ∀ (h0 : 0 ∈ A) (n : ℕ),
      (∃! a : Fin m → ℕ, (∀ i, a i ∈ A) ∧ ∑ i, lam i * a i = n) ↔
        (∃! f : ℕ →₀ ℕ,
          (↑f.support : Set ℕ) ⊆ Set.range lam ∧ (∀ μ ∈ f.support, f μ ∈ A) ∧
            f.sum (fun μ c ↦ μ * c) = n) := fun h0 n ↦
    existsUnique_iff_of_inv
      (fun ⟨a, haA, hasum⟩ ↦ ⟨tupleToFinsupp hinj a, tupleToFinsupp_support_subset hinj a,
        fun μ hμ ↦ by
          obtain ⟨i, rfl⟩ := tupleToFinsupp_support_subset hinj a hμ
          rw [tupleToFinsupp_apply_lam hinj a i]
          exact haA i,
        by rw [tupleToFinsupp_sum hinj a, hasum]⟩)
      (fun ⟨f, hfsupp, hfA, hfsum⟩ ↦ ⟨fun i ↦ f (lam i),
        fun i ↦ by
          dsimp only
          by_cases hi : lam i ∈ f.support
          · exact hfA (lam i) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact h0,
        by rw [← tupleToFinsupp_sum hinj, tupleToFinsupp_of_finsupp hinj hfsupp, hfsum]⟩)
      (fun ⟨a, _⟩ ↦ funext fun i ↦ tupleToFinsupp_apply_lam hinj a i)
      (fun ⟨_, hfsupp, _, _⟩ ↦ tupleToFinsupp_of_finsupp hinj hfsupp)
  simp_rw [linearRepCount_eq_one_iff hlam_pos, isUniqueFinsuppRep_iff]
  constructor
  · intro hall
    cases m with
    | zero =>
      obtain ⟨_, ⟨-, ha1⟩, -⟩ := hall 1
      simp at ha1
    | succ _ =>
      have h0 : 0 ∈ A := by
        obtain ⟨a, ⟨haA, ha0⟩, -⟩ := hall 0
        have hmul0 : lam 0 * a 0 = 0 := (Finset.sum_eq_zero_iff.mp ha0) 0 (Finset.mem_univ 0)
        have ha0_eq : a 0 = 0 := by
          rcases mul_eq_zero.mp hmul0 with hlam0 | ha0'
          · have := hlam_pos 0; omega
          · exact ha0'
        exact ha0_eq ▸ haA 0
      exact ⟨h0, by rintro _ ⟨i, rfl⟩; exact hlam_pos i, fun n ↦ (hbij h0 n).mp (hall n)⟩
  · rintro ⟨h0, -, hall⟩ n
    exact (hbij h0 n).mpr (hall n)

private lemma hasSum_nat_iff {g : ℕ → ℕ} {n : ℕ} :
    HasSum g n ↔ ∃ S : Finset ℕ, (∀ j ∉ S, g j = 0) ∧ ∑ j ∈ S, g j = n := by
  constructor
  · intro h
    rw [HasSum, nhds_discrete, Filter.tendsto_pure] at h
    change ∀ᶠ x : Finset ℕ in Filter.atTop, ∑ b ∈ x, g b = n at h
    obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp h
    refine ⟨S, fun j hj ↦ ?_, hS S Finset.Subset.rfl⟩
    have h1 := hS (insert j S) (Finset.subset_insert j S)
    have h2 := hS S Finset.Subset.rfl
    rw [Finset.sum_insert hj] at h1
    omega
  · rintro ⟨S, h0, rfl⟩
    exact hasSum_sum_of_ne_finset_zero fun j hj ↦ h0 j hj

private noncomputable def seqToFinsupp {lam a : ℕ → ℕ} (hlam_pos : ∀ j, 1 ≤ lam j)
    (hlam_inj : Function.Injective lam) {n : ℕ}
    (x : {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n}) : ℕ →₀ ℕ :=
  let h := hasSum_nat_iff.mp x.2
  Finsupp.embDomain ⟨lam, hlam_inj⟩
    (Finsupp.onFinset (Classical.choose h) (fun j ↦ a (x.1 j)) fun j hj ↦ by
      by_contra hjS
      rcases mul_eq_zero.mp ((Classical.choose_spec h).1 j hjS) with h0 | ha'
      · have := hlam_pos j; omega
      · exact hj ha')

private lemma seqToFinsupp_apply_lam {lam a : ℕ → ℕ} (hlam_pos : ∀ j, 1 ≤ lam j)
    (hlam_inj : Function.Injective lam) {n : ℕ}
    (x : {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n}) (j : ℕ) :
    seqToFinsupp hlam_pos hlam_inj x (lam j) = a (x.1 j) := by
  unfold seqToFinsupp
  exact (Finsupp.embDomain_apply_self ⟨lam, hlam_inj⟩ _ j).trans (Finsupp.onFinset_apply)

private lemma seqToFinsupp_support_subset {lam a : ℕ → ℕ} (hlam_pos : ∀ j, 1 ≤ lam j)
    (hlam_inj : Function.Injective lam) {n : ℕ}
    (x : {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n}) :
    (↑(seqToFinsupp hlam_pos hlam_inj x).support : Set ℕ) ⊆ Set.range lam := by
  intro μ hμ
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hμ
  by_contra hnot
  exact hμ (Finsupp.embDomain_of_notMem_range _ _ _ hnot)

private lemma seqToFinsupp_sum {lam a : ℕ → ℕ} (hlam_pos : ∀ j, 1 ≤ lam j)
    (hlam_inj : Function.Injective lam) {n : ℕ}
    (x : {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n}) :
    (seqToFinsupp hlam_pos hlam_inj x).sum (fun μ c ↦ μ * c) = n := by
  unfold seqToFinsupp
  dsimp only
  rw [Finsupp.sum_embDomain,
    Finsupp.sum_of_support_subset _ Finsupp.support_onFinset_subset _ (fun _ _ ↦ by simp)]
  simpa only [Finsupp.onFinset_apply, Function.Embedding.coeFn_mk] using
    (Classical.choose_spec (hasSum_nat_iff.mp x.2)).2

/-- Equivalence between infinite series uniqueness
(`∀ n, ∃! idx, HasSum (fun j ↦ lam j * a (idx j)) n`) and
`IsUniqueFinsuppRep (Set.range lam) (Set.range a)` for strictly increasing positive coefficients
`lam` and strictly increasing digits `a`. -/
theorem forall_existsUnique_hasSum_iff_isUniqueFinsuppRep {lam a : ℕ → ℕ}
    (hlam_pos : ∀ j, 1 ≤ lam j) (hlam_mono : StrictMono lam) (ha_mono : StrictMono a) :
    (∀ n : ℕ, ∃! idx : ℕ → ℕ, HasSum (fun j ↦ lam j * a (idx j)) n) ↔
      IsUniqueFinsuppRep (Set.range lam) (Set.range a) := by
  classical
  have hlam_inj : Function.Injective lam := hlam_mono.injective
  have ha_inj : Function.Injective a := ha_mono.injective
  have hbij : ∀ (ha0 : a 0 = 0) (n : ℕ),
      (∃! idx : ℕ → ℕ, HasSum (fun j ↦ lam j * a (idx j)) n) ↔
        (∃! f : ℕ →₀ ℕ,
          (↑f.support : Set ℕ) ⊆ Set.range lam ∧ (∀ μ ∈ f.support, f μ ∈ Set.range a) ∧
            f.sum (fun μ c ↦ μ * c) = n) := by
    intro ha0 n
    have hmem_range : ∀ (f : ℕ →₀ ℕ),
        (∀ μ ∈ f.support, f μ ∈ Set.range a) → ∀ j : ℕ, ∃ k, a k = f (lam j) := by
      intro f hfA j
      by_cases hj : lam j ∈ f.support
      · exact hfA (lam j) hj
      · rw [Finsupp.notMem_support_iff.mp hj]
        exact ⟨0, ha0⟩
    let fwd : {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n} →
        {f : ℕ →₀ ℕ // (↑f.support : Set ℕ) ⊆ Set.range lam ∧
          (∀ μ ∈ f.support, f μ ∈ Set.range a) ∧ f.sum (fun μ c ↦ μ * c) = n} :=
      fun x ↦ ⟨seqToFinsupp hlam_pos hlam_inj x,
        seqToFinsupp_support_subset hlam_pos hlam_inj x,
        fun μ hμ ↦ by
          obtain ⟨j, rfl⟩ := seqToFinsupp_support_subset hlam_pos hlam_inj x hμ
          exact ⟨x.1 j, (seqToFinsupp_apply_lam hlam_pos hlam_inj x j).symm⟩,
        seqToFinsupp_sum hlam_pos hlam_inj x⟩
    let bwd : {f : ℕ →₀ ℕ // (↑f.support : Set ℕ) ⊆ Set.range lam ∧
          (∀ μ ∈ f.support, f μ ∈ Set.range a) ∧ f.sum (fun μ c ↦ μ * c) = n} →
        {idx : ℕ → ℕ // HasSum (fun j ↦ lam j * a (idx j)) n} :=
      fun ⟨f, hfsupp, hfA, hfsum⟩ ↦
        let idx : ℕ → ℕ := fun j ↦ Classical.choose (hmem_range f hfA j)
        have hspec : ∀ j, a (idx j) = f (lam j) :=
          fun j ↦ Classical.choose_spec (hmem_range f hfA j)
        ⟨idx, hasSum_nat_iff.mpr ⟨f.support.preimage lam hlam_inj.injOn, fun j hj ↦ by
          rw [Finset.mem_preimage, Finsupp.mem_support_iff, not_not] at hj
          rw [hspec, hj, mul_zero], by
          simp_rw [hspec]
          rw [Finset.sum_preimage lam f.support hlam_inj.injOn (fun μ ↦ μ * f μ)]
          · exact hfsum
          · intro μ hμ hnot; exact (hnot (hfsupp hμ)).elim⟩⟩
    refine existsUnique_iff_of_inv fwd bwd (fun x ↦ funext fun j ↦ ha_inj <|
      (Classical.choose_spec (hmem_range (fwd x).1 (fwd x).2.2.1 j)).trans
        (seqToFinsupp_apply_lam hlam_pos hlam_inj x j)) ?_
    rintro y
    ext μ
    by_cases hμ : μ ∈ Set.range lam
    · obtain ⟨j, rfl⟩ := hμ
      exact (seqToFinsupp_apply_lam hlam_pos hlam_inj (bwd y) j).trans
        (Classical.choose_spec (hmem_range y.1 y.2.2.1 j))
    · have h1 : μ ∉ y.1.support := fun hm ↦ hμ (y.2.1 hm)
      have h2 : μ ∉ (seqToFinsupp hlam_pos hlam_inj (bwd y)).support :=
        fun hm ↦ hμ (seqToFinsupp_support_subset hlam_pos hlam_inj (bwd y) hm)
      rw [Finsupp.notMem_support_iff.mp h2, Finsupp.notMem_support_iff.mp h1]
  rw [isUniqueFinsuppRep_iff]
  constructor
  · intro hall
    have ha0 : a 0 = 0 := by
      obtain ⟨idx₀, hsum₀, -⟩ := hall 0
      obtain ⟨S, hout, hsumS⟩ := hasSum_nat_iff.mp hsum₀
      have hmul : lam 0 * a (idx₀ 0) = 0 :=
        if h0 : 0 ∈ S then (Finset.sum_eq_zero_iff.mp hsumS) 0 h0 else hout 0 h0
      have ha_idx0 : a (idx₀ 0) = 0 := by
        rcases mul_eq_zero.mp hmul with hlam0 | ha'
        · have := hlam_pos 0; omega
        · exact ha'
      rcases eq_or_lt_of_le (Nat.zero_le (idx₀ 0)) with h0 | hpos
      · rw [← h0] at ha_idx0; exact ha_idx0
      · have hlt := ha_mono hpos; omega
    exact ⟨⟨0, ha0⟩, by rintro _ ⟨j, rfl⟩; exact hlam_pos j, fun n ↦ (hbij ha0 n).mp (hall n)⟩
  · rintro ⟨⟨k, hk⟩, -, hall⟩
    have ha0 : a 0 = 0 := by
      rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hpos
      · exact hk
      · have hlt := ha_mono hpos; omega
    exact fun n ↦ (hbij ha0 n).mpr (hall n)

/-- Bridge between `IsUniqueFinsuppRep Λ (insert 0 A)` and unique representations of positive
integers `n ≥ 1` using nonzero digits in `A \ {0}`. -/
theorem isUniqueFinsuppRep_insert_zero_iff {Λ A : Set ℕ} (hΛ : ∀ μ ∈ Λ, 1 ≤ μ) :
    IsUniqueFinsuppRep Λ (insert 0 A) ↔
      ∀ n : ℕ, 1 ≤ n → ∃! f : ℕ →₀ ℕ,
        (↑f.support : Set ℕ) ⊆ Λ ∧ (∀ μ ∈ f.support, f μ ∈ A \ {0}) ∧
          f.sum (fun μ c ↦ μ * c) = n := by
  have hmem_congr : ∀ f : ℕ →₀ ℕ,
      (∀ μ ∈ f.support, f μ ∈ insert 0 A) ↔ (∀ μ ∈ f.support, f μ ∈ A \ {0}) := fun f ↦
    forall₂_congr fun μ hμ ↦ by
      have hne : f μ ≠ 0 := Finsupp.mem_support_iff.mp hμ
      simp [Set.mem_insert_iff, hne]
  rw [isUniqueFinsuppRep_iff]
  constructor
  · rintro ⟨-, -, hall⟩ n _
    simpa only [hmem_congr] using hall n
  · intro hall
    refine ⟨Set.mem_insert 0 A, hΛ, fun n ↦ ?_⟩
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · refine ⟨0, ⟨by simp, by simp, by simp⟩, ?_⟩
      rintro f ⟨hfsupp, -, hfsum⟩
      ext μ
      by_contra hne
      have hμ : μ ∈ f.support := Finsupp.mem_support_iff.mpr hne
      have hterm_pos : 1 ≤ μ * f μ := Nat.mul_pos (hΛ μ (hfsupp hμ)) (Nat.pos_of_ne_zero hne)
      have hle : μ * f μ ≤ f.sum (fun ν c ↦ ν * c) :=
        Finset.single_le_sum (f := fun ν ↦ ν * f ν) (fun _ _ ↦ Nat.zero_le _) hμ
      omega
    · simpa only [hmem_congr] using hall n hn

private noncomputable def finTupleToFinsupp (lam a : ℕ → ℕ) {k : ℕ} (i j : Fin k → ℕ)
    (hj : StrictMono j) (hlam_inj : Function.Injective lam) : ℕ →₀ ℕ :=
  Finsupp.embDomain ⟨fun h : Fin k ↦ lam (j h), hlam_inj.comp hj.injective⟩
    (Finsupp.equivFunOnFinite.symm (fun h : Fin k ↦ a (i h)))

private lemma finTupleToFinsupp_apply (lam a : ℕ → ℕ) {k : ℕ} (i j : Fin k → ℕ)
    (hj : StrictMono j) (hlam_inj : Function.Injective lam) (h : Fin k) :
    finTupleToFinsupp lam a i j hj hlam_inj (lam (j h)) = a (i h) := by
  simpa [finTupleToFinsupp] using
    Finsupp.embDomain_apply_self ⟨fun r : Fin k ↦ lam (j r), hlam_inj.comp hj.injective⟩
      (Finsupp.equivFunOnFinite.symm (fun r : Fin k ↦ a (i r))) h

private lemma finTupleToFinsupp_support_subset (lam a : ℕ → ℕ) {k : ℕ} (i j : Fin k → ℕ)
    (hj : StrictMono j) (hlam_inj : Function.Injective lam) :
    (↑(finTupleToFinsupp lam a i j hj hlam_inj).support : Set ℕ) ⊆ Set.range lam := by
  intro μ hμ
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hμ
  by_contra hnot
  refine hμ (Finsupp.embDomain_of_notMem_range _ _ _ ?_)
  rintro ⟨h, rfl⟩
  exact hnot ⟨j h, rfl⟩

private lemma finTupleToFinsupp_sum (lam a : ℕ → ℕ) {k : ℕ} (i j : Fin k → ℕ)
    (hj : StrictMono j) (hlam_inj : Function.Injective lam) :
    (finTupleToFinsupp lam a i j hj hlam_inj).sum (fun μ c ↦ μ * c) =
      ∑ h : Fin k, lam (j h) * a (i h) := by
  rw [finTupleToFinsupp, Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  rfl

private lemma sigmaTuple_ext {k₁ k₂ : ℕ} {i₁ j₁ : Fin k₁ → ℕ} {i₂ j₂ : Fin k₂ → ℕ}
    (hk : k₁ = k₂)
    (hi : ∀ h : Fin k₁, i₁ h = i₂ (Fin.cast hk h))
    (hj : ∀ h : Fin k₁, j₁ h = j₂ (Fin.cast hk h)) :
    (⟨k₁, (i₁, j₁)⟩ : Σ m : ℕ, (Fin m → ℕ) × (Fin m → ℕ)) = ⟨k₂, (i₂, j₂)⟩ := by
  subst hk
  exact Sigma.ext rfl (heq_of_eq (Prod.ext (funext hi) (funext hj)))

/-- Equivalence between unique finite strictly increasing index-tuple representations
`∃! p : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ), StrictMono p.2.2 ∧ ∑ h, lam (p.2.2 h) * a (p.2.1 h) = n`
for all `n ≥ 1` and `IsUniqueFinsuppRep (Set.range lam) (insert 0 (Set.range a))`, when
`1 ≤ lam r`, `StrictMono lam`, `1 ≤ a r`, and `StrictMono a`. -/
theorem forall_existsUnique_finTuple_iff_isUniqueFinsuppRep {lam a : ℕ → ℕ}
    (hlam_pos : ∀ r, 1 ≤ lam r) (hlam_mono : StrictMono lam)
    (ha_pos : ∀ r, 1 ≤ a r) (ha_mono : StrictMono a) :
    (∀ n : ℕ, 1 ≤ n → ∃! p : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ),
      StrictMono p.2.2 ∧ (∑ h : Fin p.1, lam (p.2.2 h) * a (p.2.1 h)) = n) ↔
      IsUniqueFinsuppRep (Set.range lam) (insert 0 (Set.range a)) := by
  classical
  have hlam_inj : Function.Injective lam := hlam_mono.injective
  have ha_inj : Function.Injective a := ha_mono.injective
  have h0_not_mem : (0 : ℕ) ∉ Set.range a := by
    rintro ⟨r, hr⟩; have := ha_pos r; omega
  have hdiff : Set.range a \ {0} = Set.range a := Set.sdiff_singleton_eq_self h0_not_mem
  rw [isUniqueFinsuppRep_insert_zero_iff (by rintro _ ⟨r, rfl⟩; exact hlam_pos r), hdiff]
  refine forall₂_congr fun n _ ↦ ?_
  let fwd : {p : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono p.2.2 ∧ (∑ h : Fin p.1, lam (p.2.2 h) * a (p.2.1 h)) = n} →
      {f : ℕ →₀ ℕ // (↑f.support : Set ℕ) ⊆ Set.range lam ∧
        (∀ μ ∈ f.support, f μ ∈ Set.range a) ∧ f.sum (fun μ c ↦ μ * c) = n} :=
    fun ⟨⟨k, ⟨i, j⟩⟩, hj, hsum⟩ ↦
      ⟨finTupleToFinsupp lam a i j hj hlam_inj,
        finTupleToFinsupp_support_subset lam a i j hj hlam_inj,
        fun μ hμ ↦ by
          rw [Finsupp.mem_support_iff] at hμ
          have hmem : μ ∈ Set.range fun h : Fin k ↦ lam (j h) := by
            by_contra hnot
            exact hμ (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
          obtain ⟨h, rfl⟩ := hmem
          rw [finTupleToFinsupp_apply lam a i j hj hlam_inj h]
          exact ⟨i h, rfl⟩,
        (finTupleToFinsupp_sum lam a i j hj hlam_inj).trans hsum⟩
  let bwd : {f : ℕ →₀ ℕ // (↑f.support : Set ℕ) ⊆ Set.range lam ∧
        (∀ μ ∈ f.support, f μ ∈ Set.range a) ∧ f.sum (fun μ c ↦ μ * c) = n} →
      {p : Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ) //
        StrictMono p.2.2 ∧ (∑ h : Fin p.1, lam (p.2.2 h) * a (p.2.1 h)) = n} :=
    fun ⟨f, hfsupp, hfA, hfsum⟩ ↦
      let J : Finset ℕ := f.support.preimage lam hlam_inj.injOn
      let j : Fin J.card → ℕ := J.orderEmbOfFin rfl
      have hj_mono : StrictMono j := (J.orderEmbOfFin rfl).strictMono
      have hj_mem_supp : ∀ h : Fin J.card, lam (j h) ∈ f.support := fun h ↦
        Finset.mem_preimage.mp (J.orderEmbOfFin_mem rfl h)
      let i : Fin J.card → ℕ := fun h ↦ Classical.choose (hfA (lam (j h)) (hj_mem_supp h))
      have hi_spec : ∀ h : Fin J.card, a (i h) = f (lam (j h)) :=
        fun h ↦ Classical.choose_spec (hfA (lam (j h)) (hj_mem_supp h))
      ⟨⟨J.card, (i, j)⟩, hj_mono, by
        simp_rw [hi_spec]
        have himg : J.image lam = f.support := by
          ext μ
          simp only [J, Finset.mem_image, Finset.mem_preimage]
          refine ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hμ ↦ ?_⟩
          obtain ⟨r, rfl⟩ := hfsupp hμ
          exact ⟨r, hμ, rfl⟩
        rw [← hfsum, Finsupp.sum, ← himg, Finset.sum_image hlam_inj.injOn]
        exact Finset.sum_bij (fun h _ ↦ j h)
          (fun h _ ↦ J.orderEmbOfFin_mem rfl h)
          (fun _ _ _ _ heq ↦ hj_mono.injective heq)
          (fun r hr ↦ by
            have hr' : r ∈ Set.range (J.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin]; exact hr
            obtain ⟨h, hh⟩ := hr'
            exact ⟨h, Finset.mem_univ h, hh⟩)
          (fun _ _ ↦ rfl)⟩
  refine existsUnique_iff_of_inv fwd bwd (fun x ↦ ?_) (fun y ↦ ?_)
  · obtain ⟨⟨k, ⟨i, j⟩⟩, hj, hsum⟩ := x
    let f := finTupleToFinsupp lam a i j hj hlam_inj
    have hf_supp : f.support = Finset.univ.image (fun h : Fin k ↦ lam (j h)) := by
      ext μ
      simp only [f, Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hne
        have hmem : μ ∈ Set.range fun h : Fin k ↦ lam (j h) := by
          by_contra hnot
          exact hne (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
        obtain ⟨h, rfl⟩ := hmem
        exact ⟨h, rfl⟩
      · rintro ⟨h, rfl⟩
        rw [finTupleToFinsupp_apply lam a i j hj hlam_inj h]
        have := ha_pos (i h); omega
    let J := f.support.preimage lam hlam_inj.injOn
    have hJ : J = Finset.univ.image j := by
      ext r
      simp only [J, Finset.mem_preimage, hf_supp, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hlam_inj hh⟩, fun ⟨h, hh⟩ ↦ ⟨h, congrArg lam hh⟩⟩
    have hcard : J.card = k := by
      rw [hJ, Finset.card_image_of_injective _ hj.injective, Finset.card_fin]
    have hj_eq : ∀ h : Fin J.card, J.orderEmbOfFin rfl h = j (Fin.cast hcard h) := by
      have hcast_eq :
          OrderEmbedding.ofStrictMono (fun h : Fin J.card ↦ j (Fin.cast hcard h))
            (fun _ _ hlt ↦ hj hlt) = J.orderEmbOfFin rfl := by
        apply Finset.orderEmbOfFin_unique' rfl
        intro h
        have hm : j (Fin.cast hcard h) ∈ Finset.image j Finset.univ :=
          Finset.mem_image_of_mem j (Finset.mem_univ _)
        exact Eq.mp (congrArg (j (Fin.cast hcard h) ∈ ·) hJ.symm) hm
      intro h
      exact (DFunLike.congr_fun hcast_eq h).symm
    dsimp only [bwd]
    refine sigmaTuple_ext hcard (fun h ↦ ha_inj ?_) hj_eq
    have hspec := Classical.choose_spec ((fwd ⟨⟨k, ⟨i, j⟩⟩, hj, hsum⟩).2.2.1
      (lam (J.orderEmbOfFin rfl h))
      (Finset.mem_preimage.mp (J.orderEmbOfFin_mem rfl h)))
    have hfin : (fwd ⟨⟨k, ⟨i, j⟩⟩, hj, hsum⟩).1 (lam (J.orderEmbOfFin rfl h)) =
        a (i (Fin.cast hcard h)) := by
      have h1 : lam (J.orderEmbOfFin rfl h) = lam (j (Fin.cast hcard h)) := congrArg lam (hj_eq h)
      dsimp only [fwd]
      rw [h1]
      exact finTupleToFinsupp_apply lam a i j hj hlam_inj (Fin.cast hcard h)
    exact hspec.trans hfin
  · obtain ⟨f, hfsupp, hfA, hfsum⟩ := y
    ext μ
    by_cases hμ : μ ∈ f.support
    · obtain ⟨r, rfl⟩ := hfsupp hμ
      let J := f.support.preimage lam hlam_inj.injOn
      have hrJ : r ∈ Set.range (J.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_preimage.mpr hμ
      obtain ⟨h, hjh⟩ := hrJ
      dsimp only [fwd, bwd]
      rw [← hjh, finTupleToFinsupp_apply lam a _ _ (J.orderEmbOfFin rfl).strictMono hlam_inj h]
      exact Classical.choose_spec (hfA (lam (J.orderEmbOfFin rfl h))
        (Finset.mem_preimage.mp (J.orderEmbOfFin_mem rfl h)))
    · have hnot_mem : μ ∉ (fwd (bwd ⟨f, hfsupp, hfA, hfsum⟩)).1.support := by
        intro hm
        dsimp only [fwd, bwd] at hm
        rw [Finsupp.mem_support_iff] at hm
        have hrange : μ ∈ Set.range fun h : Fin (f.support.preimage lam hlam_inj.injOn).card ↦
            lam ((f.support.preimage lam hlam_inj.injOn).orderEmbOfFin rfl h) := by
          by_contra hnot
          exact hm (Finsupp.embDomain_of_notMem_range _ _ _ hnot)
        obtain ⟨h, rfl⟩ := hrange
        have hmem := Finset.mem_preimage.mp
          ((f.support.preimage lam hlam_inj.injOn).orderEmbOfFin_mem rfl h)
        exact hμ hmem
      rw [Finsupp.notMem_support_iff.mp hnot_mem, Finsupp.notMem_support_iff.mp hμ]

end Papers.arxiv_2303_09878

end
