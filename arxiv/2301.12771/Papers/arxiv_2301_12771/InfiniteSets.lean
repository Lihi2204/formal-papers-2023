module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Camerlo and Carla Massaza, "Reducibility by polynomial functions", arXiv:2301.12771 (v1),
https://arxiv.org/abs/2301.12771 (published in Journal of Pure and Applied Algebra, 2025,
https://doi.org/10.1016/j.jpaa.2025.107907). Original paper copyright (c) 2023-2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Topology.Homeomorph.Lemmas
public import Papers.arxiv_2301_12771.Basic

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Sets That Are Infinite and Coinfinite

This module formalizes Section 3.0 ("Sets that are infinite and coinfinite") of Riccardo Camerlo
and Carla Massaza, *Reducibility by polynomial functions* (`arXiv:2301.12771v1`,
`main.tex`, lines 1674–1768).

## Main declarations

- **Cardinality invariants & maximality of singletons/cosingletons**:
  `incomparable_of_infinite_coinfinite_of_finite`,
  `incomparable_of_infinite_coinfinite_of_cofinite`,
  `infinite_coinfinite_and_cardinal_mk_eq_of_comparable`,
  `cardinal_mk_eq_of_infinite_coinfinite_comparable`, `isMax_polyClass_of_finSubsetSet_one`,
  `isMax_polyClass_singleton`, `isMax_polyClass_of_compl_finSubsetSet_one`,
  `isMax_polyClass_compl_singleton`.
- **Maximal classes in $\Sigma_\kappa \cap \check{\Sigma}_\kappa$**: `EquicardClasses`,
  `MaximalEquicardClasses`, `isMax_subtype_equicardClasses_iff`,
  `cardinal_mk_maximalEquicardClasses`.
- **Cantor-like powerset topology & Baire category**: `powersetProductTopology`,
  `powersetBasicOpen`, `powersetHomeomorphPiBool`, `isClopen_powersetBasicOpen`,
  `powerset_isTopologicalBasis`, `powersetHomeomorphNatToBool`, `powerset_compactSpace`,
  `powerset_t2Space`, `powerset_baireSpace`, `comeagre_isMax_polyClass`, `MinAboveTrivial`,
  `isMeagre_minAboveTrivial`, `erratum_1722_empty_and_univ`,
  `erratum_080420221014_quantifier_domain`.

## Source correspondence

- `\label{tornacardinalita}` and remark on singletons/cosingletons:
  `incomparable_of_infinite_coinfinite_of_finite`,
  `incomparable_of_infinite_coinfinite_of_cofinite`,
  `infinite_coinfinite_and_cardinal_mk_eq_of_comparable`,
  `cardinal_mk_eq_of_infinite_coinfinite_comparable`,
  `isMax_polyClass_of_finSubsetSet_one`, `isMax_polyClass_singleton`,
  `isMax_polyClass_of_compl_finSubsetSet_one`, `isMax_polyClass_compl_singleton`.
- `\label{maximalinfinite}`: `EquicardClasses`, `MaximalEquicardClasses`,
  `isMax_subtype_equicardClasses_iff`, `cardinal_mk_maximalEquicardClasses`.
- Cantor-like topology (`\label{050420221932}`, and meagreness
  proposition): `powersetProductTopology`, `powersetBasicOpen`, `powersetHomeomorphPiBool`,
  `isClopen_powersetBasicOpen`, `powerset_isTopologicalBasis`, `powersetHomeomorphNatToBool`,
  `powerset_compactSpace`, `powerset_t2Space`, `powerset_baireSpace`,
  `comeagre_isMax_polyClass`, `MinAboveTrivial`, `isMeagre_minAboveTrivial`,
  `erratum_1722_empty_and_univ`, `erratum_080420221014_quantifier_domain`.

## Formalization Notes

- `main.tex` lines 1722–1726 (proof of `\label{050420221932}`,
  `arXiv:2301.12771v1`): the proof states that $A$ is $\le_p$-maximal iff for every $P$ of degree
  $\ge 2$ either $A \ne P^{-1}(P(A))$ or $\exists Q, P(A) = Q^{-1}(A)$; for $A = \emptyset$ and
  $A = k$ the second condition holds with $Q = X$, even though neither is $\le_p$-maximal
  (`erratum_1722_empty_and_univ`). The remainder of the proof establishes maximality on the dense
  $G_\delta$ intersection of the open sets where the first condition holds, which excludes
  $\emptyset$ and $k$ (`comeagre_isMax_polyClass`).
- `main.tex` line 1761 (`\label{080420221014}`,
  `arXiv:2301.12771v1`): the quantifier domain characterizing $A = (PQ)^{-1}(A)$ is written
  $\forall a \in A$ instead of $\forall a \in k$ (for instance $P = X^2, Q = X, A = \{0, 1\}$
  satisfies $\forall a \in A, (a \in A \iff a^2 \in A)$ while $A \ne (X^2)^{-1}(A)$; see
  `erratum_080420221014_quantifier_domain`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12771

open Polynomial Set
open scoped Topology

universe u

/-! ### Cardinality invariants and maximality of singletons -/

section CardinalityAndSingletons

private lemma compl_ne_empty_of_ne_univ {α : Type*} {s : Set α} (hs : s ≠ Set.univ) : sᶜ ≠ ∅ :=
  fun h ↦ hs (Set.compl_empty_iff.mp h)

private lemma compl_ne_univ_of_ne_empty {α : Type*} {s : Set α} (hs : s ≠ ∅) : sᶜ ≠ Set.univ :=
  fun h ↦ hs (Set.compl_univ_iff.mp h)

private lemma natDegree_ne_zero_of_preimage {k : Type*} [Field k] {A B : Set k}
    (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) {P : Polynomial k} (hP : A = P.eval ⁻¹' B) :
    P.natDegree ≠ 0 := by
  intro hd; obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hd; rw [← hc] at hP
  by_cases hcB : c ∈ B
  · exact hAuniv (by rw [hP]; ext x; simp [hcB])
  · exact hAne (by rw [hP]; ext x; simp [hcB])

/-- An infinite and coinfinite subset of an algebraically closed field is `≤_p`-incomparable with
every nonempty finite subset. -/
theorem incomparable_of_infinite_coinfinite_of_finite {k : Type*} [Field k] [IsAlgClosed k]
    {A B : Set k} (hAinf : A.Infinite) (hAcinf : Aᶜ.Infinite) (hBne : B ≠ ∅) (hBfin : B.Finite) :
    ¬ PolyReducible A B ∧ ¬ PolyReducible B A := by
  have hAne : A ≠ ∅ := hAinf.nonempty.ne_empty
  have hAuniv : A ≠ Set.univ := fun h ↦ hAcinf.nonempty.ne_empty (by rw [h, compl_univ])
  have hBuniv : B ≠ Set.univ := fun h ↦ (h ▸ Set.infinite_univ : B.Infinite) hBfin
  exact ⟨fun hAB ↦ (polyReducible_cardinality hAne hAuniv hAB).elim (fun h ↦ hAinf h.1)
      fun h ↦ h.2.1 hBfin,
    fun hBA ↦ (polyReducible_cardinality hBne hBuniv hBA).elim (fun h ↦ hAinf h.2.1)
      fun h ↦ h.1 hBfin⟩

/-- An infinite and coinfinite subset of an algebraically closed field is `≤_p`-incomparable with
every proper cofinite subset. -/
theorem incomparable_of_infinite_coinfinite_of_cofinite {k : Type*} [Field k] [IsAlgClosed k]
    {A B : Set k} (hAinf : A.Infinite) (hAcinf : Aᶜ.Infinite)
    (hBuniv : B ≠ Set.univ) (hBcfin : Bᶜ.Finite) : ¬ PolyReducible A B ∧ ¬ PolyReducible B A := by
  simpa only [polyReducible_compl_iff] using incomparable_of_infinite_coinfinite_of_finite
    (A := Aᶜ) (B := Bᶜ) hAcinf (by simpa using hAinf) (compl_ne_empty_of_ne_univ hBuniv) hBcfin

/-- If `A` is infinite and coinfinite, `B ∉ {∅, Set.univ}`, and `A, B` are `≤_p`-comparable, then
`B` is also infinite and coinfinite and satisfies `#A = #B` and `#(Aᶜ) = #(Bᶜ)`. -/
theorem infinite_coinfinite_and_cardinal_mk_eq_of_comparable {k : Type u} [Field k] [IsAlgClosed k]
    {A B : Set k} (hAinf : A.Infinite) (hAcinf : Aᶜ.Infinite) (hBne : B ≠ ∅) (hBuniv : B ≠ Set.univ)
    (hcomp : PolyReducible A B ∨ PolyReducible B A) :
    B.Infinite ∧ Bᶜ.Infinite ∧
      Cardinal.mk A = Cardinal.mk B ∧ Cardinal.mk (Aᶜ : Set k) = Cardinal.mk (Bᶜ : Set k) := by
  have hAne : A ≠ ∅ := hAinf.nonempty.ne_empty
  have hAuniv : A ≠ Set.univ := fun h ↦ hAcinf.nonempty.ne_empty (by rw [h, compl_univ])
  rcases hcomp with hAB | hBA
  · have h1 := (polyReducible_cardinality hAne hAuniv hAB).resolve_left (fun h ↦ hAinf h.1)
    have h2 := (polyReducible_cardinality (compl_ne_empty_of_ne_univ hAuniv)
      (compl_ne_univ_of_ne_empty hAne) hAB.compl).resolve_left (fun h ↦ hAcinf h.1)
    exact ⟨h1.2.1, h2.2.1, h1.2.2, h2.2.2⟩
  · have h1 := (polyReducible_cardinality hBne hBuniv hBA).resolve_left (fun h ↦ hAinf h.2.1)
    have h2 := (polyReducible_cardinality (compl_ne_empty_of_ne_univ hBuniv)
      (compl_ne_univ_of_ne_empty hBne) hBA.compl).resolve_left (fun h ↦ hAcinf h.2.1)
    exact ⟨h1.1, h2.1, h1.2.2.symm, h2.2.2.symm⟩

/-- Equation `\label{tornacardinalita}`: if two infinite and coinfinite subsets `A, B` of an
algebraically closed field are `≤_p`-comparable, then `#A = #B` and `#(Aᶜ) = #(Bᶜ)`. -/
theorem cardinal_mk_eq_of_infinite_coinfinite_comparable {k : Type u} [Field k] [IsAlgClosed k]
    {A B : Set k} (hAinf : A.Infinite) (hAcinf : Aᶜ.Infinite)
    (hBinf : B.Infinite) (hBcinf : Bᶜ.Infinite) (hcomp : PolyReducible A B ∨ PolyReducible B A) :
    Cardinal.mk A = Cardinal.mk B ∧ Cardinal.mk (Aᶜ : Set k) = Cardinal.mk (Bᶜ : Set k) := by
  have h := infinite_coinfinite_and_cardinal_mk_eq_of_comparable hAinf hAcinf
    hBinf.nonempty.ne_empty (fun h ↦ hBcinf.nonempty.ne_empty (by rw [h, compl_univ])) hcomp
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Over an algebraically closed field, every singleton polynomial class is `≤_p`-maximal in
`PolyClass k`. -/
theorem isMax_polyClass_of_finSubsetSet_one {k : Type*} [Field k] [IsAlgClosed k]
    {A : Set k} (hA : A ∈ FinSubsetSet k 1) : IsMax (PolyClass.mk A) := by
  intro Θ hle; induction Θ using PolyClass.induction with | h B =>
  rw [PolyClass.le_iff] at hle ⊢
  have hAne : A ≠ ∅ := fun hAe ↦ by
    have : (1 : ℕ) = 0 := (mem_finSubsetSet_iff.mp hA).2.symm.trans (hAe ▸ Set.ncard_empty k)
    omega
  have hAuniv : A ≠ Set.univ := fun hAu ↦
    (hAu ▸ Set.infinite_univ : A.Infinite) (mem_finSubsetSet_iff.mp hA).1
  rcases polyReducible_cardinality hAne hAuniv hle with ⟨_, hBfin, hBcard⟩ | ⟨hAinf, _⟩
  · have hBpos : 0 < B.ncard := (Set.ncard_pos hBfin).mpr
      (Set.nonempty_iff_ne_empty.mpr fun hBe ↦ hAne (eq_empty_of_polyReducible_empty (hBe ▸ hle)))
    have hA1 : A.ncard = 1 := (mem_finSubsetSet_iff.mp hA).2
    have hB1 : B.ncard = 1 := by omega
    exact polyReducible_finSubsetSet_one (mem_finSubsetSet_iff.mpr ⟨hBfin, hB1⟩) hA
  · exact (hAinf (mem_finSubsetSet_iff.mp hA).1).elim

/-- The polynomial class of `{a}` is `≤_p`-maximal in `PolyClass k`. -/
theorem isMax_polyClass_singleton {k : Type*} [Field k] [IsAlgClosed k] (a : k) :
    IsMax (PolyClass.mk ({a} : Set k)) :=
  isMax_polyClass_of_finSubsetSet_one
    (mem_finSubsetSet_iff.mpr ⟨Set.finite_singleton a, Set.ncard_singleton a⟩)

/-- Over an algebraically closed field, the polynomial class of the complement of a singleton is
`≤_p`-maximal in `PolyClass k`. -/
theorem isMax_polyClass_of_compl_finSubsetSet_one {k : Type*} [Field k] [IsAlgClosed k]
    {A : Set k} (hA : Aᶜ ∈ FinSubsetSet k 1) : IsMax (PolyClass.mk A) := by
  intro Θ hle; induction Θ using PolyClass.induction with | h B =>
  have hle' : PolyClass.mk Aᶜ ≤ PolyClass.mk Bᶜ := by
    simpa only [PolyClass.le_iff, polyReducible_compl_iff] using hle
  simpa only [PolyClass.le_iff, polyReducible_compl_iff] using
    isMax_polyClass_of_finSubsetSet_one hA hle'

/-- The polynomial class of `{a}ᶜ` is `≤_p`-maximal in `PolyClass k`. -/
theorem isMax_polyClass_compl_singleton {k : Type*} [Field k] [IsAlgClosed k] (a : k) :
    IsMax (PolyClass.mk ({a}ᶜ : Set k)) :=
  isMax_polyClass_of_compl_finSubsetSet_one (by
    rw [compl_compl]
    exact mem_finSubsetSet_iff.mpr ⟨Set.finite_singleton a, Set.ncard_singleton a⟩)

end CardinalityAndSingletons

/-! ### Shared polynomial root helper -/

section Helpers

private lemma not_mem_image_derivative_roots_exists_two {k : Type*} [Field k] [IsAlgClosed k]
    {P : Polynomial k} (hP : 2 ≤ P.natDegree) {d : k}
    (hd : d ∉ P.eval '' {r : k | P.derivative.IsRoot r}) :
    ∃ a b : k, a ≠ b ∧ P.eval a = d ∧ P.eval b = d := by
  classical
  let Q : Polynomial k := P - Polynomial.C d
  have hQdeg : Q.natDegree = P.natDegree := Polynomial.natDegree_sub_C
  have hQne : Q ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hQdeg]; omega)
  have hQcard : 2 ≤ Q.roots.card := by rw [IsAlgClosed.card_roots_eq_natDegree, hQdeg]; exact hP
  have hne_all : ∃ a b : k, a ∈ Q.roots ∧ b ∈ Q.roots ∧ a ≠ b := by
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < Q.roots.card)
    by_contra h; push Not at h
    have hcount : Q.roots.count a = Q.roots.card :=
      Multiset.count_eq_card.mpr fun x hx ↦ h a x ha hx
    have hmult : 1 < Q.rootMultiplicity a := by
      rw [← Polynomial.count_roots Q, hcount]; exact hQcard
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hQne] at hmult
    have hderiv : Q.derivative = P.derivative := by
      simp [Q, Polynomial.derivative_sub, Polynomial.derivative_C]
    have hPa : P.eval a = d := sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using hmult.1)
    exact hd ⟨a, hderiv ▸ hmult.2, hPa⟩
  obtain ⟨a, b, ha, hb, hab⟩ := hne_all
  exact ⟨a, b, hab,
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots ha),
    sub_eq_zero.mp (by simpa [Q, Polynomial.IsRoot.def] using Polynomial.isRoot_of_mem_roots hb)⟩

private lemma exists_two_preimage_not_mem {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {P : Polynomial k} (hP : 2 ≤ P.natDegree) {S : Set k} (hS : Cardinal.mk S < Cardinal.mk k) :
    ∃ a b : k, a ≠ b ∧ a ∉ S ∧ b ∉ S ∧ P.eval a = P.eval b := by
  have hinf : Infinite k := CharZero.infinite k
  have hder_fin : (P.eval '' {r : k | P.derivative.IsRoot r}).Finite :=
    (Polynomial.finite_setOfPred_isRoot (Polynomial.derivative_ne_zero.mpr (by omega))).image P.eval
  have hbad_lt : Cardinal.mk (P.eval '' S ∪ P.eval '' {r : k | P.derivative.IsRoot r} : Set k) <
      Cardinal.mk k :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk k)
      (Cardinal.mk_image_le.trans_lt hS)
      ((Cardinal.lt_aleph0_iff_finite.mpr hder_fin.to_subtype).trans_le (Cardinal.aleph0_le_mk k)))
  have hne : ((P.eval '' S ∪ P.eval '' {r : k | P.derivative.IsRoot r} : Set k)ᶜ).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact hbad_lt.ne (by rw [h]; exact Cardinal.mk_univ)
  obtain ⟨d, hd⟩ := hne; simp only [Set.mem_compl_iff, Set.mem_union, not_or] at hd
  obtain ⟨a, b, hab, ha, hb⟩ := not_mem_image_derivative_roots_exists_two hP hd.2
  exact ⟨a, b, hab, fun haS ↦ hd.1 ⟨a, haS, ha⟩, fun hbS ↦ hd.1 ⟨b, hbS, hb⟩, ha.trans hb.symm⟩

end Helpers

/-! ### Theorem `\label{maximalinfinite}`: $2^\kappa$ maximal classes -/

section MaximalInfinite

/-- The intersection $\Sigma_\mu \cap \check{\Sigma}_\mu$ as a subset of `PolyClass k`. -/
def EquicardClasses (k : Type u) [CommSemiring k] (μ : Cardinal.{u}) : Set (PolyClass k) :=
  {Θ : PolyClass k | (∃ A ∈ CardSubsetSet k μ, PolyClass.mk A = Θ) ∧
    (∃ A ∈ CoCardSubsetSet k μ, PolyClass.mk A = Θ)}

lemma equicardClasses_def (k : Type u) [CommSemiring k] (μ : Cardinal.{u}) :
    EquicardClasses k μ = {Θ : PolyClass k | (∃ A ∈ CardSubsetSet k μ, PolyClass.mk A = Θ) ∧
      (∃ A ∈ CoCardSubsetSet k μ, PolyClass.mk A = Θ)} := rfl

@[simp, grind =]
lemma mem_equicardClasses_iff {k : Type u} [CommSemiring k] {μ : Cardinal.{u}} {Θ : PolyClass k} :
    Θ ∈ EquicardClasses k μ ↔ (∃ A ∈ CardSubsetSet k μ, PolyClass.mk A = Θ) ∧
      (∃ A ∈ CoCardSubsetSet k μ, PolyClass.mk A = Θ) := Iff.rfl

/-- Over an algebraically closed field, a polynomial class lies in `EquicardClasses k μ` iff all
of its representatives satisfy `#A = μ` and `#(Aᶜ) = μ`. -/
lemma mem_equicardClasses_iff_forall {k : Type u} [Field k] [IsAlgClosed k]
    {μ : Cardinal.{u}} {Θ : PolyClass k} :
    Θ ∈ EquicardClasses k μ ↔
      (∀ A : Set k, PolyClass.mk A = Θ → Cardinal.mk A = μ ∧ Cardinal.mk (Aᶜ : Set k) = μ) := by
  constructor
  · rintro ⟨⟨A₁, hA₁, h1⟩, ⟨A₂, hA₂, h2⟩⟩ A hA
    exact ⟨mem_cardSubsetSet_of_polyBireducible hA₁ (PolyClass.eq_iff.mp (hA.trans h1.symm)).symm,
      mem_coCardSubsetSet_of_polyBireducible hA₂ (PolyClass.eq_iff.mp (hA.trans h2.symm)).symm⟩
  · intro h; induction Θ using PolyClass.induction with | h A =>
    obtain ⟨h1, h2⟩ := h A rfl
    exact ⟨⟨A, mem_cardSubsetSet_iff.mpr h1, rfl⟩, ⟨A, mem_coCardSubsetSet_iff.mpr h2, rfl⟩⟩

/-- For an infinite cardinal `μ`, maximality in `EquicardClasses k μ` coincides with maximality in
`PolyClass k`. -/
theorem isMax_subtype_equicardClasses_iff {k : Type u} [Field k] [IsAlgClosed k]
    {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) {Θ : PolyClass k}
    (hΘ : Θ ∈ EquicardClasses k μ) : IsMax (⟨Θ, hΘ⟩ : EquicardClasses k μ) ↔ IsMax Θ := by
  refine ⟨fun hmax Ξ hle ↦ ?_, fun hmax _ hle ↦ hmax hle⟩
  induction Θ using PolyClass.induction with | h A =>
  induction Ξ using PolyClass.induction with | h B =>
  have hAcard := (mem_equicardClasses_iff_forall.mp hΘ) A rfl
  have hAinf : A.Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, hAcard.1]; exact hμ
  have hAcinf : Aᶜ.Infinite := by
    rw [← Set.infinite_coe_iff, ← Cardinal.aleph0_le_mk_iff, hAcard.2]; exact hμ
  have hAne : A ≠ ∅ := hAinf.nonempty.ne_empty
  have hAuniv : A ≠ Set.univ := fun h ↦ hAcinf.nonempty.ne_empty (by rw [h, compl_univ])
  rw [PolyClass.le_iff] at hle
  have hcmp := infinite_coinfinite_and_cardinal_mk_eq_of_comparable hAinf hAcinf
    (fun h ↦ hAne (eq_empty_of_polyReducible_empty (h ▸ hle)))
    (fun h ↦ hAuniv (eq_univ_of_polyReducible_univ (h ▸ hle))) (Or.inl hle)
  exact hmax (b := ⟨PolyClass.mk B, ⟨⟨B, mem_cardSubsetSet_iff.mpr (hAcard.1 ▸ hcmp.2.2.1.symm),
    rfl⟩, ⟨B, mem_coCardSubsetSet_iff.mpr (hAcard.2 ▸ hcmp.2.2.2.symm), rfl⟩⟩⟩) hle

/-- The set of `≤_p`-maximal classes in $\Sigma_\kappa \cap \check{\Sigma}_\kappa$
($\kappa = \#k$). -/
def MaximalEquicardClasses (k : Type u) [CommSemiring k] : Set (PolyClass k) :=
  {Θ : PolyClass k | Θ ∈ EquicardClasses k (Cardinal.mk k) ∧ IsMax Θ}

lemma maximalEquicardClasses_def (k : Type u) [CommSemiring k] :
    MaximalEquicardClasses k =
      {Θ : PolyClass k | Θ ∈ EquicardClasses k (Cardinal.mk k) ∧ IsMax Θ} := rfl

@[simp, grind =]
lemma mem_maximalEquicardClasses_iff {k : Type u} [CommSemiring k] {Θ : PolyClass k} :
    Θ ∈ MaximalEquicardClasses k ↔ Θ ∈ EquicardClasses k (Cardinal.mk k) ∧ IsMax Θ := Iff.rfl

private lemma cardinal_mk_polyClass_le_mk {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {Θ : PolyClass k} {A : Set k} (hΘ : PolyClass.mk A = Θ) (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ) :
    Cardinal.mk {B : Set k | PolyClass.mk B = Θ} ≤ Cardinal.mk k := by
  let S : Set (Set k) := {B : Set k | PolyClass.mk B = Θ}
  choose P hP using fun B : S ↦ polyReducible_iff.mp (PolyClass.eq_iff.mp (B.2.trans hΘ.symm)).2
  have hinj : Function.Injective P := fun B₁ B₂ hPQ ↦ by
    have hdeg₁ := natDegree_ne_zero_of_preimage hAne hAuniv (hP B₁)
    exact Subtype.ext (by rw [← image_eval_eq_of_preimage_eq hdeg₁ (hP B₁),
      ← image_eval_eq_of_preimage_eq (hPQ ▸ hdeg₁) (hP B₂), hPQ])
  have hinf : Infinite k := CharZero.infinite k
  exact (Cardinal.mk_le_of_injective hinj).trans_eq
    (by rw [Polynomial.cardinalMk_eq_max, max_eq_left (Cardinal.aleph0_le_mk k)])

private lemma cardinal_le_of_two_pow_le_mul {κ μ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (h : 2 ^ κ ≤ μ * κ) : 2 ^ κ ≤ μ := by
  by_contra hlt; push Not at hlt
  have hmul : μ * κ ≤ max μ κ :=
    (mul_le_mul' (le_max_left μ κ) (le_max_right μ κ)).trans_eq
      (Cardinal.mul_eq_self (hκ.trans (le_max_right μ κ)))
  rcases le_total μ κ with hle | hle
  · rw [max_eq_right hle] at hmul; exact (Cardinal.cantor κ).not_ge (h.trans hmul)
  · rw [max_eq_left hle] at hmul; exact hlt.not_ge (h.trans hmul)

private lemma isMax_of_not_preimage_ge_two {k : Type*} [Field k] [IsAlgClosed k]
    {A : Set k} (hAne : A ≠ ∅) (hAuniv : A ≠ Set.univ)
    (hge2 : ∀ P : Polynomial k, 2 ≤ P.natDegree → A ≠ P.eval ⁻¹' (P.eval '' A)) :
    IsMax (PolyClass.mk A) := by
  intro Θ hle; induction Θ using PolyClass.induction with | h B =>
  rw [PolyClass.le_iff] at hle ⊢; obtain ⟨P, hP⟩ := hle
  have hdeg0 := natDegree_ne_zero_of_preimage hAne hAuniv hP
  have himg := image_eval_eq_of_preimage_eq hdeg0 hP
  have hlt2 : P.natDegree < 2 := by by_contra hge; push Not at hge; exact hge2 P hge (himg ▸ hP)
  have hdeg1 : P.natDegree = 1 := by omega
  obtain ⟨L, rfl⟩ := LinearPoly.exists_linearPoly_of_natDegree_eq_one hdeg1
  exact (LinearPoly.polyBireducible_of_smul L
    ((L.preimage_eq_iff_image_eq A B).mp (by simpa [LinearPoly.eval_toPoly] using hP))).2

private lemma cardinal_mk_triple_iUnion_lt {k : Type u} [Field k] [CharZero k] {ι : Type u}
    [Preorder ι] {α : ι} (hlt : Cardinal.mk (Set.Iio α) < Cardinal.mk k)
    (f : ∀ β : ι, β < α → k × k × k) :
    Cardinal.mk (⋃ (β : Set.Iio α),
      ({(f β.1 β.2).1, (f β.1 β.2).2.1, (f β.1 β.2).2.2} : Set k)) < Cardinal.mk k := by
  have hinf : Infinite k := CharZero.infinite k
  let S : Set k := ⋃ (β : Set.Iio α),
    ({(f β.1 β.2).1, (f β.1 β.2).2.1, (f β.1 β.2).2.2} : Set k)
  let φ : Set.Iio α × Fin 3 → k := fun ⟨β, i⟩ ↦
    match i with | 0 => (f β.1 β.2).1 | 1 => (f β.1 β.2).2.1 | 2 => (f β.1 β.2).2.2
  have hle : Cardinal.mk S ≤ Cardinal.mk (Set.Iio α × Fin 3) := by
    refine Cardinal.mk_le_of_surjective (f := fun p ↦ (⟨φ p, ?_⟩ : S)) ?_
    · rcases p with ⟨β, i⟩; refine Set.mem_iUnion.mpr ⟨β, ?_⟩; fin_cases i <;> simp [φ]
    · rintro ⟨x, hx⟩; rcases Set.mem_iUnion.mp hx with ⟨β, hβ⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hβ
      rcases hβ with rfl | rfl | rfl
      · exact ⟨⟨β, 0⟩, rfl⟩
      · exact ⟨⟨β, 1⟩, rfl⟩
      · exact ⟨⟨β, 2⟩, rfl⟩
  have hprod : Cardinal.mk (Set.Iio α × ULift.{u} (Fin 3)) < Cardinal.mk k := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Cardinal.mk_fintype (Fin 3), Fintype.card_fin, Cardinal.lift_natCast]
    have h3 : (3 : Cardinal.{u}) < Cardinal.aleph0 := Cardinal.natCast_lt_aleph0
    exact Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk k) hlt
      (h3.trans_le (Cardinal.aleph0_le_mk k))
  have hle' : Cardinal.mk (Set.Iio α × Fin 3) = Cardinal.mk (Set.Iio α × ULift.{u} (Fin 3)) :=
    Cardinal.mk_congr (Equiv.prodCongr (Equiv.refl _) Equiv.ulift.symm)
  exact (hle.trans_eq hle').trans_lt hprod

private lemma nonempty_compl_union_pair {k : Type u} [Field k] [CharZero k] {S : Set k}
    (hS : Cardinal.mk S < Cardinal.mk k) (a b : k) : ((S ∪ {a, b} : Set k)ᶜ).Nonempty := by
  have hinf : Infinite k := CharZero.infinite k
  have hlt : Cardinal.mk (S ∪ {a, b} : Set k) < Cardinal.mk k :=
    (Cardinal.mk_union_le _ _).trans_lt (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk k) hS
      ((Cardinal.lt_aleph0_iff_finite.mpr ((Set.finite_singleton b).insert a).to_subtype).trans_le
        (Cardinal.aleph0_le_mk k)))
  by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
  exact hlt.ne (by rw [h]; exact Cardinal.mk_univ)

private noncomputable def maximalStep {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {ι : Type u} [Preorder ι] (P : ι → {Q : Polynomial k // 2 ≤ Q.natDegree})
    (hlt : ∀ α : ι, Cardinal.mk (Set.Iio α) < Cardinal.mk k)
    (α : ι) (rec : ∀ β : ι, β < α → k × k × k) : k × k × k :=
  let hS := cardinal_mk_triple_iUnion_lt (hlt α) rec
  let hpair := exists_two_preimage_not_mem (P α).2 hS
  let a := Classical.choose hpair
  let b := Classical.choose (Classical.choose_spec hpair)
  (a, b, Classical.choose (nonempty_compl_union_pair hS a b))

private lemma maximalStep_spec {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {ι : Type u} [Preorder ι] (P : ι → {Q : Polynomial k // 2 ≤ Q.natDegree})
    (hlt : ∀ α : ι, Cardinal.mk (Set.Iio α) < Cardinal.mk k)
    (α : ι) (rec : ∀ β : ι, β < α → k × k × k) :
    let t := maximalStep P hlt α rec
    let S : Set k := ⋃ (β : Set.Iio α),
      ({(rec β.1 β.2).1, (rec β.1 β.2).2.1, (rec β.1 β.2).2.2} : Set k)
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      (P α).1.eval t.1 = (P α).1.eval t.2.1 ∧ t.1 ∉ S ∧ t.2.1 ∉ S ∧ t.2.2 ∉ S := by
  dsimp only [maximalStep]
  have hS := cardinal_mk_triple_iUnion_lt (hlt α) rec
  have hpair := exists_two_preimage_not_mem (P α).2 hS
  have hspec1 := Classical.choose_spec hpair
  have hspec2 := Classical.choose_spec hspec1
  have hc := Classical.choose_spec (nonempty_compl_union_pair hS
    (Classical.choose hpair) (Classical.choose hspec1))
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    not_or] at hc
  exact ⟨hspec2.1, fun h ↦ hc.2.1 h.symm, fun h ↦ hc.2.2 h.symm, hspec2.2.2.2,
    hspec2.2.1, hspec2.2.2.1, hc.1⟩

private lemma exists_maximal_triple_family (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    let ι := (Cardinal.mk k).ord.ToType
    ∃ (eP : ι ≃ {P : Polynomial k // 2 ≤ P.natDegree}) (a b c : ι → k),
      Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
      Disjoint (Set.range a) (Set.range b) ∧ Disjoint (Set.range a) (Set.range c) ∧
      Disjoint (Set.range b) (Set.range c) ∧
      ∀ α : ι, (eP α).1.eval (a α) = (eP α).1.eval (b α) := by
  classical
  have hinfk : Infinite k := CharZero.infinite k
  let PolyGe2 := {P : Polynomial k // 2 ≤ P.natDegree}
  have hmk_polyGe2 : Cardinal.mk PolyGe2 = Cardinal.mk k := by
    have hle1 : Cardinal.mk PolyGe2 ≤ Cardinal.mk (Polynomial k) :=
      Cardinal.mk_subtype_le _
    refine le_antisymm (hle1.trans_eq (by
      rw [Polynomial.cardinalMk_eq_max (R := k), max_eq_left (Cardinal.aleph0_le_mk k)])) ?_
    refine Cardinal.mk_le_of_injective
      (f := fun c : k ↦ ⟨Polynomial.X ^ 2 + Polynomial.C c, by
        rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
          (by simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega),
          Polynomial.natDegree_X_pow]⟩) ?_
    intro c₁ c₂ h; simpa using congrArg (fun p : PolyGe2 ↦ p.1.eval 0) h
  let ι := (Cardinal.mk k).ord.ToType
  have hmk_ι : Cardinal.mk ι = Cardinal.mk k := Cardinal.mk_ord_toType (Cardinal.mk k)
  obtain ⟨eP⟩ := Cardinal.eq.mp (hmk_ι.trans hmk_polyGe2.symm)
  have hlt_ι : ∀ α : ι, Cardinal.mk (Set.Iio α) < Cardinal.mk k := fun α ↦ by
    have hord : (Cardinal.mk ι).ord = @Ordinal.type ι (· < ·) inferInstance := by
      rw [hmk_ι, Ordinal.type_toType]
    simpa [hmk_ι] using Cardinal.mk_Iio_lt α hord
  let triple : ι → k × k × k := wellFounded_lt.fix (maximalStep eP hlt_ι)
  let a : ι → k := fun α ↦ (triple α).1
  let b : ι → k := fun α ↦ (triple α).2.1
  let c : ι → k := fun α ↦ (triple α).2.2
  have hspec : ∀ α : ι, a α ≠ b α ∧ a α ≠ c α ∧ b α ≠ c α ∧
      (eP α).1.eval (a α) = (eP α).1.eval (b α) ∧ ∀ β : ι, β < α →
        a α ∉ ({a β, b β, c β} : Set k) ∧ b α ∉ ({a β, b β, c β} : Set k) ∧
          c α ∉ ({a β, b β, c β} : Set k) := fun α ↦ by
    have hfix : triple α = maximalStep eP hlt_ι α (fun β _ ↦ triple β) :=
      wellFounded_lt.fix_eq (maximalStep eP hlt_ι) α
    have hs := maximalStep_spec eP hlt_ι α (fun β _ ↦ triple β)
    dsimp only [a, b, c]; rw [hfix]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, fun β hβα ↦ ?_⟩
    have hsub : ({(triple β).1, (triple β).2.1, (triple β).2.2} : Set k) ⊆
        ⋃ (γ : Set.Iio α), ({(triple γ.1).1, (triple γ.1).2.1, (triple γ.1).2.2} : Set k) :=
      Set.subset_iUnion (fun γ : Set.Iio α ↦
        ({(triple γ.1).1, (triple γ.1).2.1, (triple γ.1).2.2} : Set k)) ⟨β, hβα⟩
    exact ⟨fun h ↦ hs.2.2.2.2.1 (hsub h), fun h ↦ hs.2.2.2.2.2.1 (hsub h),
      fun h ↦ hs.2.2.2.2.2.2 (hsub h)⟩
  refine ⟨eP, a, b, c, ?_, ?_, ?_, ?_, ?_, ?_, fun α ↦ (hspec α).2.2.2.1⟩
  · exact fun α β h ↦ (lt_trichotomy α β).elim
      (fun hlt ↦ (((hspec β).2.2.2.2 α hlt).1 (h ▸ Set.mem_insert _ _)).elim) fun h' ↦ h'.elim id
      fun hgt ↦ (((hspec α).2.2.2.2 β hgt).1 (h.symm ▸ Set.mem_insert _ _)).elim
  · exact fun α β h ↦ (lt_trichotomy α β).elim (fun hlt ↦ (((hspec β).2.2.2.2 α hlt).2.1
        (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).elim)
      fun h' ↦ h'.elim id fun hgt ↦
      (((hspec α).2.2.2.2 β hgt).2.1 (h.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))).elim
  · exact fun α β h ↦ (lt_trichotomy α β).elim (fun hlt ↦ (((hspec β).2.2.2.2 α hlt).2.2
      (h ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).elim)
      fun h' ↦ h'.elim id fun hgt ↦ (((hspec α).2.2.2.2 β hgt).2.2
      (h.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).elim
  · exact Set.disjoint_iff.mpr fun _ ⟨⟨α, ha⟩, ⟨β, hb⟩⟩ ↦ by
      subst ha; rcases lt_trichotomy α β with hlt | rfl | hgt
      · exact ((hspec β).2.2.2.2 α hlt).2.1 (hb ▸ Set.mem_insert _ _)
      · exact (hspec α).1 hb.symm
      · exact ((hspec α).2.2.2.2 β hgt).1 (hb.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  · exact Set.disjoint_iff.mpr fun _ ⟨⟨α, ha⟩, ⟨β, hc⟩⟩ ↦ by
      subst ha; rcases lt_trichotomy α β with hlt | rfl | hgt
      · exact ((hspec β).2.2.2.2 α hlt).2.2 (hc ▸ Set.mem_insert _ _)
      · exact (hspec α).2.1 hc.symm
      · exact ((hspec α).2.2.2.2 β hgt).1
          (hc.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · exact Set.disjoint_iff.mpr fun _ ⟨⟨α, hb⟩, ⟨β, hc⟩⟩ ↦ by
      subst hb; rcases lt_trichotomy α β with hlt | rfl | hgt
      · exact ((hspec β).2.2.2.2 α hlt).2.2 (hc ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      · exact (hspec α).2.2.1 hc.symm
      · exact ((hspec α).2.2.2.2 β hgt).2.1
          (hc.symm ▸ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))

/-- Theorem `\label{maximalinfinite}`: over an algebraically closed field of characteristic `0`,
there exist $2^{\#k}$ $\le_p$-maximal elements in $\Sigma_\kappa \cap \check{\Sigma}_\kappa$
($\kappa = \#k$). -/
theorem cardinal_mk_maximalEquicardClasses (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    Cardinal.mk (MaximalEquicardClasses k) = 2 ^ Cardinal.mk k := by
  classical
  have hinfk : Infinite k := CharZero.infinite k
  have hupper : Cardinal.mk (MaximalEquicardClasses k) ≤ 2 ^ Cardinal.mk k := by
    simpa [Cardinal.mk_set] using (Cardinal.mk_set_le (MaximalEquicardClasses k)).trans
      (Cardinal.mk_le_of_surjective fun Θ : PolyClass k ↦ Quotient.exists_rep Θ)
  let ι := (Cardinal.mk k).ord.ToType
  have hmk_ι : Cardinal.mk ι = Cardinal.mk k := Cardinal.mk_ord_toType (Cardinal.mk k)
  obtain ⟨eP, a, b, c, ha_inj, hb_inj, hc_inj, hdisj_ab, hdisj_ac, hdisj_bc, heval⟩ :=
    exists_maximal_triple_family k
  let A_of : Set ι → Set k := fun C ↦ Set.range a ∪ c '' C
  have hA_inj : Function.Injective A_of := fun C₁ C₂ hC ↦ by
    have hinter : ∀ C : Set ι, A_of C ∩ Set.range c = c '' C := fun C ↦ by
      ext x; simp only [A_of, Set.mem_inter_iff, Set.mem_union, Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨⟨α, rfl⟩ | ⟨α, hα, rfl⟩, ⟨β, hβ⟩⟩
        · exact (Set.disjoint_left.mp hdisj_ac ⟨α, rfl⟩ ⟨β, hβ⟩).elim
        · exact ⟨α, hα, rfl⟩
      · rintro ⟨α, hα, rfl⟩; exact ⟨Or.inr ⟨α, hα, rfl⟩, ⟨α, rfl⟩⟩
    exact hc_inj.image_injective (by rw [← hinter C₁, ← hinter C₂, hC])
  have hne_ι : Nonempty ι := by
    rw [← Cardinal.mk_ne_zero_iff, hmk_ι]
    exact (Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_mk k)).ne'
  have hb_sub : ∀ C : Set ι, Set.range b ⊆ (A_of C)ᶜ := fun C _ ⟨α, hα⟩ hmem ↦ by
    subst hα
    exact hmem.elim (fun ⟨β, hba⟩ ↦ Set.disjoint_left.mp hdisj_ab ⟨β, hba⟩ ⟨α, rfl⟩)
      fun ⟨β, _, hbc⟩ ↦ Set.disjoint_left.mp hdisj_bc ⟨α, rfl⟩ ⟨β, hbc⟩
  have hA_mem : ∀ C : Set ι, PolyClass.mk (A_of C) ∈ MaximalEquicardClasses k := fun C ↦ by
    have ha_card : Cardinal.mk (A_of C) = Cardinal.mk k := le_antisymm (Cardinal.mk_set_le _)
      (hmk_ι ▸ Cardinal.mk_le_of_injective (f := fun α ↦ (⟨a α, Or.inl ⟨α, rfl⟩⟩ : A_of C))
        fun _ _ h ↦ ha_inj (congrArg Subtype.val h))
    have hAc_card : Cardinal.mk ↥((A_of C)ᶜ) = Cardinal.mk k := le_antisymm (Cardinal.mk_set_le _)
      (hmk_ι ▸ Cardinal.mk_le_of_injective (f := fun α ↦ (⟨b α, hb_sub C ⟨α, rfl⟩⟩ : ↥((A_of C)ᶜ)))
        fun _ _ h ↦ hb_inj (congrArg Subtype.val h))
    obtain ⟨α₀⟩ := hne_ι
    refine ⟨⟨⟨A_of C, mem_cardSubsetSet_iff.mpr ha_card, rfl⟩,
      ⟨A_of C, mem_coCardSubsetSet_iff.mpr hAc_card, rfl⟩⟩,
      isMax_of_not_preimage_ge_two (Set.Nonempty.ne_empty ⟨a α₀, Or.inl ⟨α₀, rfl⟩⟩)
        (fun h ↦ hb_sub C ⟨α₀, rfl⟩ (h ▸ Set.mem_univ _)) fun P hP hpre ↦ ?_⟩
    let α : ι := eP.symm ⟨P, hP⟩
    have hePα : (eP α).1 = P := congrArg Subtype.val (eP.apply_symm_apply ⟨P, hP⟩)
    have hb_pre : b α ∈ P.eval ⁻¹' (P.eval '' A_of C) := by
      rw [Set.mem_preimage, ← hePα, ← heval α, hePα]; exact ⟨a α, Or.inl ⟨α, rfl⟩, rfl⟩
    exact hb_sub C ⟨α, rfl⟩ (hpre ▸ hb_pre)
  let Φ : Set ι → MaximalEquicardClasses k := fun C ↦ ⟨PolyClass.mk (A_of C), hA_mem C⟩
  have hfib : ∀ Θ : Set.range Φ, Cardinal.mk (Φ ⁻¹' {Θ.1}) ≤ Cardinal.mk k := by
    rintro ⟨Θ, C₀, rfl⟩; obtain ⟨α₀⟩ := hne_ι
    have hinj' : Function.Injective (fun C : Φ ⁻¹' {⟨PolyClass.mk (A_of C₀), hA_mem C₀⟩} ↦
        (⟨A_of C.1, congrArg (fun x : MaximalEquicardClasses k ↦ x.1) C.2⟩ :
          {B : Set k | PolyClass.mk B = PolyClass.mk (A_of C₀)})) :=
      fun _ _ h ↦ Subtype.ext (hA_inj (congrArg Subtype.val h))
    exact (Cardinal.mk_le_of_injective hinj').trans
      (cardinal_mk_polyClass_le_mk rfl (Set.Nonempty.ne_empty ⟨a α₀, Or.inl ⟨α₀, rfl⟩⟩)
        fun h ↦ hb_sub C₀ ⟨α₀, rfl⟩ (h ▸ Set.mem_univ _))
  have hpow_le : 2 ^ Cardinal.mk k ≤ Cardinal.mk (MaximalEquicardClasses k) * Cardinal.mk k := by
    have hcov : (Set.univ : Set (Set ι)) = ⋃ Θ : Set.range Φ, Φ ⁻¹' {Θ.1} := by
      ext C; simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff,
        true_iff]
      exact ⟨⟨Φ C, ⟨C, rfl⟩⟩, rfl⟩
    have hsum : Cardinal.mk (Set ι) ≤ Cardinal.mk (Set.range Φ) * Cardinal.mk k := calc
      Cardinal.mk (Set ι) = Cardinal.mk (Set.univ : Set (Set ι)) := (Cardinal.mk_univ).symm
      _ = Cardinal.mk (⋃ Θ : Set.range Φ, Φ ⁻¹' {Θ.1}) := by rw [hcov]
      _ ≤ Cardinal.sum (fun Θ : Set.range Φ ↦ Cardinal.mk (Φ ⁻¹' {Θ.1})) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : Set.range Φ ↦ Cardinal.mk k) := Cardinal.sum_le_sum _ _ hfib
      _ = Cardinal.mk (Set.range Φ) * Cardinal.mk k := by simp
    rw [Cardinal.mk_set, hmk_ι] at hsum
    exact hsum.trans (mul_le_mul_left (Cardinal.mk_set_le (Set.range Φ)) _)
  exact le_antisymm hupper (cardinal_le_of_two_pow_le_mul (Cardinal.aleph0_le_mk k) hpow_le)

end MaximalInfinite

/-! ### Cantor-like topology on $\mathcal{P}(k)$ and Baire category results -/

section PowersetTopology

/-- The Cantor-like product topology on `Set k`, induced by
`Set.boolIndicator : Set k → (k → Bool)`. -/
@[instance_reducible]
noncomputable def powersetProductTopology (k : Type*) : TopologicalSpace (Set k) :=
  TopologicalSpace.induced Set.boolIndicator Pi.topologicalSpace

/-- Basic clopen cylinder
$U_u^v = \{A \subseteq k \mid u \subseteq A \land v \cap A = \emptyset\}$. -/
def powersetBasicOpen {k : Type*} (u v : Finset k) : Set (Set k) :=
  {A : Set k | (∀ x ∈ u, x ∈ A) ∧ (∀ x ∈ v, x ∉ A)}

lemma powersetBasicOpen_def {k : Type*} (u v : Finset k) :
    powersetBasicOpen u v = {A : Set k | (∀ x ∈ u, x ∈ A) ∧ (∀ x ∈ v, x ∉ A)} := rfl

@[simp, grind =]
lemma mem_powersetBasicOpen_iff {k : Type*} {u v : Finset k} {A : Set k} :
    A ∈ powersetBasicOpen u v ↔ (∀ x ∈ u, x ∈ A) ∧ (∀ x ∈ v, x ∉ A) := Iff.rfl

/-- Explicit homeomorphism between `(Set k, powersetProductTopology k)` and `k → Bool`. -/
noncomputable def powersetHomeomorphPiBool (k : Type*) :
    @Homeomorph (Set k) (k → Bool) (powersetProductTopology k) Pi.topologicalSpace :=
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  { toFun := Set.boolIndicator
    invFun := fun f ↦ {x : k | f x = true}
    left_inv := Set.preimage_boolIndicator_true
    right_inv := fun f ↦ by
      ext x; cases h : f x
      · exact (Set.notMem_iff_boolIndicator {y : k | f y = true} x).mp (by simp [h])
      · exact (Set.mem_iff_boolIndicator {y : k | f y = true} x).mp (by simp [h])
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr (by
      simpa only [Function.comp_def] using
        (continuous_id : Continuous (fun f : k → Bool ↦ f)).congr fun f ↦ by
          ext x; change f x = ({y : k | f y = true}).boolIndicator x
          cases h : f x
          · exact ((Set.notMem_iff_boolIndicator {y : k | f y = true} x).mp (by simp [h])).symm
          · exact ((Set.mem_iff_boolIndicator {y : k | f y = true} x).mp (by simp [h])).symm) }

@[simp, grind =]
lemma powersetHomeomorphPiBool_apply {k : Type*} (A : Set k) :
    powersetHomeomorphPiBool k A = A.boolIndicator := rfl

@[simp]
lemma powersetHomeomorphPiBool_symm_apply {k : Type*} (f : k → Bool) :
    (@Homeomorph.symm (Set k) (k → Bool) (powersetProductTopology k) Pi.topologicalSpace
      (powersetHomeomorphPiBool k)) f = {x : k | f x = true} := rfl

/-- When `k` is countably infinite, `(Set k, powersetProductTopology k)` is homeomorphic to Cantor
space `ℕ → Bool`. -/
noncomputable def powersetHomeomorphNatToBool (k : Type*) [Countable k] [Infinite k] :
    @Homeomorph (Set k) (ℕ → Bool) (powersetProductTopology k) Pi.topologicalSpace :=
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  let _ : Encodable k := Encodable.ofCountable k
  let _ : Denumerable k := Denumerable.ofEncodableOfInfinite k
  (powersetHomeomorphPiBool k).trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Bool) (Denumerable.eqv k))

private lemma powersetBasicOpen_eq_preimage {k : Type*} [DecidableEq k] (u v : Finset k)
    (huv : Disjoint u v) :
    powersetBasicOpen u v = Set.boolIndicator ⁻¹' ((u ∪ v : Finset k) : Set k).pi
      (fun x ↦ if x ∈ u then {true} else {false}) := by
  ext A; simp only [mem_powersetBasicOpen_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
    Finset.mem_union]
  constructor
  · rintro ⟨hu, hv⟩ x (hx | hx)
    · simp only [hx, ite_true]; exact (A.mem_iff_boolIndicator x).mp (hu x hx)
    · have hxu : x ∉ u := Finset.disjoint_right.mp huv hx
      simp only [hxu, ite_false]; exact (A.notMem_iff_boolIndicator x).mp (hv x hx)
  · intro h; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · have hx' := h x (Or.inl hx); simp only [hx, ite_true] at hx'
      exact (A.mem_iff_boolIndicator x).mpr hx'
    · have hxu : x ∉ u := Finset.disjoint_right.mp huv hx
      have hx' := h x (Or.inr hx); simp only [hxu, ite_false] at hx'
      exact (A.notMem_iff_boolIndicator x).mpr hx'

/-- Every basic cylinder `powersetBasicOpen u v` is clopen in `powersetProductTopology k`. -/
theorem isClopen_powersetBasicOpen {k : Type*} (u v : Finset k) :
    @IsClopen (Set k) (powersetProductTopology k) (powersetBasicOpen u v) := by
  classical
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  by_cases huv : Disjoint u v
  · rw [powersetBasicOpen_eq_preimage u v huv]
    have hcl : IsClopen (((u ∪ v : Finset k) : Set k).pi
        (fun x ↦ if x ∈ u then ({true} : Set Bool) else {false})) :=
      ⟨isClosed_set_pi fun _ _ ↦ by split_ifs <;> exact isClosed_discrete _,
       isOpen_set_pi (Finset.finite_toSet _) fun _ _ ↦ by split_ifs <;> exact isOpen_discrete _⟩
    exact hcl.preimage (powersetHomeomorphPiBool k).continuous
  · have hempty : powersetBasicOpen u v = ∅ := by
      rw [Finset.not_disjoint_iff] at huv; obtain ⟨x, hxu, hxv⟩ := huv
      ext A; simp only [mem_powersetBasicOpen_iff, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hu hv ↦ hv x hxv (hu x hxu)
    rw [hempty]; exact isClopen_empty

/-- The cylinders `powersetBasicOpen u v` with disjoint `u, v : Finset k` form a topological basis
for `powersetProductTopology k`. -/
theorem powerset_isTopologicalBasis (k : Type*) :
    @TopologicalSpace.IsTopologicalBasis (Set k) (powersetProductTopology k)
      {U : Set (Set k) | ∃ u v : Finset k, Disjoint u v ∧ U = powersetBasicOpen u v} := by
  classical
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  have hpi : TopologicalSpace.IsTopologicalBasis
      {S : Set (k → Bool) | ∃ (U : k → Set Bool) (F : Finset k),
        (∀ i ∈ F, ∃ b : Bool, U i = {b}) ∧ S = (F : Set k).pi U} :=
    isTopologicalBasis_pi fun _ ↦ isTopologicalBasis_singletons Bool
  have heq : (Set.preimage (powersetHomeomorphPiBool k) ''
      {S : Set (k → Bool) | ∃ (U : k → Set Bool) (F : Finset k),
        (∀ i ∈ F, ∃ b : Bool, U i = {b}) ∧ S = (F : Set k).pi U}) =
      {U : Set (Set k) | ∃ u v : Finset k, Disjoint u v ∧ U = powersetBasicOpen u v} := by
    ext W; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨S, ⟨U, F, hU, rfl⟩, rfl⟩
      let u := F.filter (fun i ↦ U i = {true}); let v := F.filter (fun i ↦ U i = {false})
      have huv : Disjoint u v := Finset.disjoint_left.mpr fun i hiu hiv ↦ by
        rw [Finset.mem_filter] at hiu hiv
        have hmem : true ∈ ({false} : Set Bool) := (hiu.2.symm.trans hiv.2) ▸ Set.mem_singleton true
        simp at hmem
      refine ⟨u, v, huv, ?_⟩; ext A
      simp only [Set.mem_preimage, powersetHomeomorphPiBool_apply, Set.mem_pi, Finset.mem_coe,
        mem_powersetBasicOpen_iff, Finset.mem_filter, u, v]
      constructor
      · intro h; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
        · have hx' := h x hx.1; rw [hx.2] at hx'; exact (A.mem_iff_boolIndicator x).mpr hx'
        · have hx' := h x hx.1; rw [hx.2] at hx'; exact (A.notMem_iff_boolIndicator x).mpr hx'
      · rintro ⟨hu, hv⟩ x hx; rcases hU x hx with ⟨b, hb⟩; rw [hb]
        cases b
        · exact (A.notMem_iff_boolIndicator x).mp (hv x ⟨hx, hb⟩)
        · exact (A.mem_iff_boolIndicator x).mp (hu x ⟨hx, hb⟩)
    · rintro ⟨u, v, huv, rfl⟩
      refine ⟨((u ∪ v : Finset k) : Set k).pi (fun x ↦ if x ∈ u then {true} else {false}),
        ⟨fun x ↦ if x ∈ u then {true} else {false}, u ∪ v, fun i _ ↦ ?_, rfl⟩,
        (powersetBasicOpen_eq_preimage u v huv).symm⟩
      by_cases hi : i ∈ u
      · exact ⟨true, by simp [hi]⟩
      · exact ⟨false, by simp [hi]⟩
  rw [← heq]; exact (powersetHomeomorphPiBool k).isOpenEmbedding.isTopologicalBasis hpi

/-- `(Set k, powersetProductTopology k)` is compact. -/
theorem powerset_compactSpace (k : Type*) : @CompactSpace (Set k) (powersetProductTopology k) := by
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  exact (powersetHomeomorphPiBool k).symm.compactSpace

/-- `(Set k, powersetProductTopology k)` is Hausdorff (`T2Space`). -/
theorem powerset_t2Space (k : Type*) : @T2Space (Set k) (powersetProductTopology k) := by
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  exact (powersetHomeomorphPiBool k).isEmbedding.t2Space

/-- `(Set k, powersetProductTopology k)` is a Baire space. -/
theorem powerset_baireSpace (k : Type*) : @BaireSpace (Set k) (powersetProductTopology k) := by
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  let _ : CompactSpace (Set k) := powerset_compactSpace k
  let _ : T2Space (Set k) := powerset_t2Space k
  infer_instance

private lemma nonempty_open_subset_powersetBasicOpen {k : Type*} {W : Set (Set k)}
    (hWo : @IsOpen (Set k) (powersetProductTopology k) W) (hWne : W.Nonempty) :
    ∃ u v : Finset k, Disjoint u v ∧ powersetBasicOpen u v ⊆ W := by
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  obtain ⟨A, hAW⟩ := hWne
  obtain ⟨_, ⟨u, v, huv, rfl⟩, _, hUW⟩ := (powerset_isTopologicalBasis k).isOpen_iff.mp hWo A hAW
  exact ⟨u, v, huv, hUW⟩

/-- Theorem `\label{050420221932}`: over a countable algebraically closed field of
characteristic `0`, the family of `≤_p`-maximal subsets of `k` is comeagre in
`(Set k, powersetProductTopology k)`. -/
theorem comeagre_isMax_polyClass (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Countable k] :
    {A : Set k | IsMax (PolyClass.mk A)} ∈ @residual (Set k) (powersetProductTopology k) := by
  classical
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  let PolyGe2 := {P : Polynomial k // 2 ≤ P.natDegree}
  let U : PolyGe2 → Set (Set k) := fun P ↦ {A : Set k | A ≠ P.1.eval ⁻¹' (P.1.eval '' A)}
  have hsub : (⋂ P : PolyGe2, U P) ⊆ {A : Set k | IsMax (PolyClass.mk A)} := fun A hA ↦ by
    rw [Set.mem_iInter] at hA
    have hAX2 := hA ⟨Polynomial.X ^ 2, by rw [Polynomial.natDegree_X_pow]⟩
    exact isMax_of_not_preimage_ge_two (fun h ↦ hAX2 (by rw [h]; simp)) (fun h ↦ hAX2 (by
      rw [h, Set.image_univ, (surjective_eval_of_natDegree_ne_zero (by
        rw [Polynomial.natDegree_X_pow]; omega :
        (Polynomial.X ^ 2 : Polynomial k).natDegree ≠ 0)).range_eq, Set.preimage_univ]))
      fun P hP ↦ hA ⟨P, hP⟩
  have hopen : ∀ P : PolyGe2, IsOpen (U P) := fun P ↦ by
    have hUeq : U P = ⋃ a : k,
        (⋃ a' ∈ (P.1.eval ⁻¹' {P.1.eval a}), powersetBasicOpen {a'} ∅) ∩
          powersetBasicOpen ∅ {a} := by
      ext A; simp only [U, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
        mem_powersetBasicOpen_iff, Finset.mem_singleton, forall_eq, Finset.notMem_empty,
        IsEmpty.forall_iff, implies_true, and_true, true_and, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · intro hne
        have hex : ∃ a ∈ P.1.eval ⁻¹' (P.1.eval '' A), a ∉ A := by
          by_contra hall; push Not at hall
          exact hne (Set.Subset.antisymm (fun x hx ↦ ⟨x, hx, rfl⟩) hall)
        obtain ⟨a, ⟨a', ha'A, ha'eq⟩, ha_not⟩ := hex; exact ⟨a, ⟨a', ha'eq, ha'A⟩, ha_not⟩
      · rintro ⟨a, ⟨a', ha'eq, ha'A⟩, ha_not⟩ hEq
        exact ha_not (hEq ▸ (⟨a', ha'A, ha'eq⟩ : a ∈ P.1.eval ⁻¹' (P.1.eval '' A)))
    rw [hUeq]; refine isOpen_iUnion fun a ↦ IsOpen.inter ?_
      (isClopen_powersetBasicOpen ∅ {a}).isOpen
    exact isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ (isClopen_powersetBasicOpen _ ∅).isOpen
  have hdense : ∀ P : PolyGe2, Dense (U P) := fun P ↦ by
    rw [dense_iff_inter_open]; intro W hWo hWne
    obtain ⟨u, v, huv, hsubW⟩ := nonempty_open_subset_powersetBasicOpen hWo hWne
    have hS_lt : Cardinal.mk ((u ∪ v : Finset k) : Set k) < Cardinal.mk k :=
      (Cardinal.lt_aleph0_iff_finite.mpr (Finset.finite_toSet _).to_subtype).trans_le
        (Cardinal.aleph0_le_mk k)
    obtain ⟨x, y, hxy, hxuv, hyuv, hPxy⟩ := exists_two_preimage_not_mem P.2 hS_lt
    let A : Set k := insert x (u : Set k)
    refine ⟨A, hsubW ⟨fun z hz ↦ Or.inr hz, fun z hz hzx ↦ ?_⟩, fun hEq ↦ ?_⟩
    · exact hzx.elim (fun h ↦ hxuv (Finset.mem_coe.mpr (Finset.mem_union_right u (h ▸ hz))))
        (Finset.disjoint_right.mp huv hz)
    · have hy_mem : y ∈ P.1.eval ⁻¹' (P.1.eval '' A) := by
        rw [Set.mem_preimage, ← hPxy]; exact ⟨x, Set.mem_insert x _, rfl⟩
      rw [← hEq] at hy_mem
      exact hy_mem.elim (fun h ↦ hxy h.symm)
        fun hyu ↦ hyuv (Finset.mem_coe.mpr (Finset.mem_union_left v hyu))
  have hcnt : Countable (Polynomial k) := by
    rw [← Cardinal.mk_le_aleph0_iff, Polynomial.cardinalMk_eq_max (R := k)]
    exact max_le Cardinal.mk_le_aleph0 le_rfl
  have hcnt2 : Countable PolyGe2 := Subtype.countable
  exact Filter.mem_of_superset
    (countable_iInter_mem.mpr fun P ↦ residual_of_dense_open (hopen P) (hdense P)) hsub

/-- A subset `A : Set k` is `≤_p`-minimal above `∅, Set.univ` if `A ∉ {∅, Set.univ}` and every
`B ∉ {∅, Set.univ}` polynomially reducible to `A` is polynomially bireducible with `A`. -/
def MinAboveTrivial {k : Type*} [CommSemiring k] (A : Set k) : Prop :=
  A ≠ ∅ ∧ A ≠ Set.univ ∧
    ∀ B : Set k, B ≠ ∅ → B ≠ Set.univ → PolyReducible B A → PolyBireducible B A

lemma minAboveTrivial_def {k : Type*} [CommSemiring k] (A : Set k) :
    MinAboveTrivial A = (A ≠ ∅ ∧ A ≠ Set.univ ∧
      ∀ B : Set k, B ≠ ∅ → B ≠ Set.univ → PolyReducible B A → PolyBireducible B A) := rfl

@[simp, grind =]
lemma minAboveTrivial_iff {k : Type*} [CommSemiring k] {A : Set k} :
    MinAboveTrivial A ↔ A ≠ ∅ ∧ A ≠ Set.univ ∧
      ∀ B : Set k, B ≠ ∅ → B ≠ Set.univ → PolyReducible B A → PolyBireducible B A := Iff.rfl

/-- Characterization of `MinAboveTrivial A` inside `PolyClass k`. -/
lemma minAboveTrivial_iff_polyClass {k : Type*} [CommSemiring k] {A : Set k} :
    MinAboveTrivial A ↔
      PolyClass.mk A ≠ PolyClass.mk ∅ ∧ PolyClass.mk A ≠ PolyClass.mk Set.univ ∧
        ∀ Θ : PolyClass k, Θ ≠ PolyClass.mk ∅ → Θ ≠ PolyClass.mk Set.univ →
          Θ ≤ PolyClass.mk A → Θ = PolyClass.mk A := by
  have h0 : ∀ S : Set k, PolyClass.mk S ≠ PolyClass.mk ∅ ↔ S ≠ ∅ := fun S ↦ not_congr ⟨fun h ↦ by
    have hm : S ∈ {X : Set k | PolyClass.mk X = PolyClass.mk ∅} := h
    rw [PolyClass.class_empty, Set.mem_singleton_iff] at hm; exact hm, fun h ↦ h ▸ rfl⟩
  have hu : ∀ S : Set k, PolyClass.mk S ≠ PolyClass.mk Set.univ ↔ S ≠ Set.univ := fun S ↦
    not_congr ⟨fun h ↦ by
      have hm : S ∈ {X : Set k | PolyClass.mk X = PolyClass.mk Set.univ} := h
      rw [PolyClass.class_univ, Set.mem_singleton_iff] at hm; exact hm, fun h ↦ h ▸ rfl⟩
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨(h0 A).mpr h1, (hu A).mpr h2, fun Θ hΘ0 hΘu hle ↦ ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨(h0 A).mp h1, (hu A).mp h2, fun B hB0 hBu hle ↦
      PolyClass.eq_iff.mp (h3 (PolyClass.mk B) ((h0 B).mpr hB0) ((hu B).mpr hBu) hle)⟩⟩
  induction Θ using PolyClass.induction with | h B =>
  exact PolyClass.eq_iff.mpr (h3 B ((h0 B).mp hΘ0) ((hu B).mp hΘu) hle)

/-- Proposition (lines 1748–1767): over a countable algebraically closed field of
characteristic `0`, the family of subsets `A : Set k` that are `≤_p`-minimal above `∅, Set.univ`
is meagre in `(Set k, powersetProductTopology k)`. -/
theorem isMeagre_minAboveTrivial (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] [Countable k] :
    @IsMeagre (Set k) (powersetProductTopology k) {A : Set k | MinAboveTrivial A} := by
  classical
  let _ : TopologicalSpace (Set k) := powersetProductTopology k
  let PolyGe2 := {R : Polynomial k // 2 ≤ R.natDegree}
  let F : PolyGe2 → Set (Set k) := fun R ↦ {A : Set k | A = R.1.eval ⁻¹' A}
  have hsub : {A : Set k | MinAboveTrivial A} ⊆ ⋃ R : PolyGe2, F R := by
    intro A ⟨hAne, hAuniv, hmin⟩
    let P₀ : Polynomial k := Polynomial.X ^ 2
    have hP₀deg : P₀.natDegree = 2 := Polynomial.natDegree_X_pow 2
    have hP₀surj := surjective_eval_of_natDegree_ne_zero (P := P₀) (by rw [hP₀deg]; omega)
    let B : Set k := P₀.eval ⁻¹' A
    have hBne : B ≠ ∅ := by
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hAne; obtain ⟨x, hx⟩ := hP₀surj a
      exact Set.Nonempty.ne_empty ⟨x, by simpa [B, hx] using ha⟩
    have hBuniv : B ≠ Set.univ := by
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr (compl_ne_empty_of_ne_univ hAuniv)
      obtain ⟨x, hx⟩ := hP₀surj a
      exact fun h ↦ ha (by simpa [B, hx] using (h ▸ Set.mem_univ x : x ∈ B))
    obtain ⟨Q, hQ⟩ := (hmin B hBne hBuniv ⟨P₀, rfl⟩).2
    have hcomp_eq : A = (P₀.comp Q).eval ⁻¹' A := by
      ext x; simpa only [Set.mem_preimage, Polynomial.eval_comp, B] using Set.ext_iff.mp hQ x
    have hcomp_ne0 := natDegree_ne_zero_of_preimage hAne hAuniv hcomp_eq
    have hQne0 : Q.natDegree ≠ 0 := fun hd ↦ by
      rw [Polynomial.natDegree_comp, hd, mul_zero] at hcomp_ne0; exact hcomp_ne0 rfl
    have hdeg_ge2 : 2 ≤ (P₀.comp Q).natDegree := by
      rw [Polynomial.natDegree_comp, hP₀deg]
      exact le_mul_of_one_le_right (by omega) (Nat.pos_of_ne_zero hQne0)
    exact Set.mem_iUnion.mpr ⟨⟨P₀.comp Q, hdeg_ge2⟩, hcomp_eq⟩
  have hopen : ∀ R : PolyGe2, IsOpen (F R)ᶜ := fun R ↦ by
    have heq : (F R)ᶜ = ⋃ a : k,
        (powersetBasicOpen {a} {R.1.eval a} ∪ powersetBasicOpen {R.1.eval a} {a}) := by
      ext A; simp only [Set.mem_compl_iff, F, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union,
        mem_powersetBasicOpen_iff, Finset.mem_singleton, forall_eq]
      constructor
      · intro hne; by_contra hall; push Not at hall; apply hne; ext a
        exact ⟨fun ha ↦ (hall a).1 ha, fun ha ↦ (hall a).2 ha⟩
      · rintro ⟨a, ⟨ha, hna⟩ | ⟨ha, hna⟩⟩ hEq
        · have hm : a ∈ R.1.eval ⁻¹' A := hEq ▸ ha; exact hna hm
        · have hm : a ∈ A := hEq ▸ (ha : a ∈ R.1.eval ⁻¹' A); exact hna hm
    rw [heq]; exact isOpen_iUnion fun _ ↦
      (isClopen_powersetBasicOpen _ _).isOpen.union (isClopen_powersetBasicOpen _ _).isOpen
  have hdense : ∀ R : PolyGe2, Dense (F R)ᶜ := fun R ↦ by
    rw [dense_iff_inter_open]; intro W hWo hWne
    obtain ⟨u, v, huv, hsubW⟩ := nonempty_open_subset_powersetBasicOpen hWo hWne
    have hRgt1 : (Polynomial.X : Polynomial k).natDegree < R.1.natDegree := by
      rw [Polynomial.natDegree_X]; have := R.2; omega
    have hRsubX_ne : R.1 - Polynomial.X ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hRgt1]; have := R.2; omega)
    have hfix_fin : {x : k | R.1.eval x = x}.Finite := by
      have hset : {x : k | R.1.eval x = x} = {x : k | (R.1 - Polynomial.X).IsRoot x} := by
        ext x; simp [Polynomial.IsRoot.def, sub_eq_zero]
      rw [hset]; exact Polynomial.finite_setOfPred_isRoot hRsubX_ne
    have hbad_fin := ((Finset.finite_toSet (u ∪ v)).union
      ((Finset.finite_toSet (u ∪ v)).image R.1.eval)).union hfix_fin
    have hinf : Infinite k := CharZero.infinite k
    obtain ⟨b, hb⟩ := hbad_fin.infinite_compl.nonempty
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_image, Finset.mem_coe,
      Set.mem_ofPred_eq, not_or] at hb
    obtain ⟨a, ha⟩ := surjective_eval_of_natDegree_ne_zero
      (by have := R.2; omega : R.1.natDegree ≠ 0) b
    have ha' : R.1.eval a = b := ha
    have hauv : a ∉ (u ∪ v : Finset k) := fun h ↦ hb.1.2 ⟨a, h, ha'⟩
    have hab : a ≠ b := fun h ↦ hb.2 (by rw [← h, ha', h])
    let A : Set k := insert a (u : Set k)
    refine ⟨A, hsubW ⟨fun z hz ↦ Or.inr hz, fun z hz hzu ↦ ?_⟩, fun hEq ↦ ?_⟩
    · exact hzu.elim (fun h ↦ hauv (Finset.mem_union_right u (h ▸ hz)))
        (Finset.disjoint_right.mp huv hz)
    · have ha_mem : a ∈ R.1.eval ⁻¹' A := hEq ▸ Set.mem_insert a _
      rw [Set.mem_preimage, ha'] at ha_mem
      exact ha_mem.elim (fun h ↦ hab h.symm) fun hbu ↦ hb.1.1 (Finset.mem_union_left v hbu)
  have hcnt : Countable (Polynomial k) := by
    rw [← Cardinal.mk_le_aleph0_iff, Polynomial.cardinalMk_eq_max (R := k)]
    exact max_le Cardinal.mk_le_aleph0 le_rfl
  have hcnt2 : Countable PolyGe2 := Subtype.countable
  rw [IsMeagre]; refine Filter.mem_of_superset
    (countable_iInter_mem.mpr fun R ↦ residual_of_dense_open (hopen R) (hdense R)) ?_
  rw [← Set.compl_iUnion]; exact Set.compl_subset_compl.mpr hsub

/-- Counterexample to the literal equivalence on lines 1722–1726 (`arXiv:2301.12771v1`): both
`A = ∅` and `A = Set.univ` satisfy `∀ P, 2 ≤ P.natDegree → A ≠ P⁻¹(P(A)) ∨ ∃ Q, P(A) = Q⁻¹(A)`
(via `Q = X`), yet neither `[∅]` nor `[Set.univ]` is `≤_p`-maximal in `PolyClass k`. -/
theorem erratum_1722_empty_and_univ (k : Type*) [Field k] [IsAlgClosed k] :
    ((∀ P : Polynomial k, 2 ≤ P.natDegree →
        (∅ : Set k) ≠ P.eval ⁻¹' (P.eval '' (∅ : Set k)) ∨
          ∃ Q : Polynomial k, P.eval '' (∅ : Set k) = Q.eval ⁻¹' (∅ : Set k)) ∧
      ¬ IsMax (PolyClass.mk (∅ : Set k))) ∧
    ((∀ P : Polynomial k, 2 ≤ P.natDegree →
        (Set.univ : Set k) ≠ P.eval ⁻¹' (P.eval '' (Set.univ : Set k)) ∨
          ∃ Q : Polynomial k, P.eval '' (Set.univ : Set k) = Q.eval ⁻¹' (Set.univ : Set k)) ∧
      ¬ IsMax (PolyClass.mk (Set.univ : Set k))) := by
  have h0_ne_univ : PolyClass.mk ({0} : Set k) ≠ PolyClass.mk Set.univ := fun h ↦ by
    have h0 := eq_univ_of_polyReducible_univ (PolyClass.eq_iff.mp h).1
    exact one_ne_zero (Set.mem_singleton_iff.mp (h0 ▸ Set.mem_univ (1 : k)))
  have h0_ne_empty : PolyClass.mk ({0} : Set k) ≠ PolyClass.mk ∅ := fun h ↦
    Set.singleton_ne_empty (0 : k) (eq_empty_of_polyReducible_empty (PolyClass.eq_iff.mp h).1)
  have hnot_empty : ¬ IsMax (PolyClass.mk (∅ : Set k)) := fun hmax ↦ by
    have hle : PolyClass.mk (∅ : Set k) ≤ PolyClass.mk ({0} : Set k) :=
      PolyClass.empty_le h0_ne_univ
    exact h0_ne_empty (le_antisymm hle (hmax hle)).symm
  have hnot_univ : ¬ IsMax (PolyClass.mk (Set.univ : Set k)) := fun hmax ↦ by
    have hle : PolyClass.mk (Set.univ : Set k) ≤ PolyClass.mk ({0} : Set k) :=
      PolyClass.univ_le h0_ne_empty
    exact h0_ne_univ (le_antisymm hle (hmax hle)).symm
  refine ⟨⟨fun P _ ↦ Or.inr ⟨Polynomial.X, by simp⟩, hnot_empty⟩,
    ⟨fun P hP ↦ Or.inr ⟨Polynomial.X, ?_⟩, hnot_univ⟩⟩
  rw [Set.image_univ,
    (surjective_eval_of_natDegree_ne_zero (by omega : P.natDegree ≠ 0)).range_eq]
  simp

/-- Counterexample to the literal quantifier domain `∀ a ∈ A` in `\eqref{080420221014}` (line 1761,
`arXiv:2301.12771v1`): for `P = X^2`, `Q = X`, and `A = {0, 1}`, every `a ∈ A` satisfies
`a ∈ A ↔ (P.comp Q).eval a ∈ A`, yet `A ≠ Q.eval ⁻¹' (P.eval ⁻¹' A)` since `-1` lies in the
preimage but not in `A`. -/
theorem erratum_080420221014_quantifier_domain (k : Type*) [Field k] [CharZero k] :
    let P : Polynomial k := Polynomial.X ^ 2
    let Q : Polynomial k := Polynomial.X
    let A : Set k := {0, 1}
    2 ≤ P.natDegree ∧
      (∀ a ∈ A, (a ∈ A ↔ (P.comp Q).eval a ∈ A)) ∧
      A ≠ Q.eval ⁻¹' (P.eval ⁻¹' A) := by
  intro P Q A
  refine ⟨by rw [Polynomial.natDegree_X_pow], fun a ha ↦ ?_, fun hEq ↦ ?_⟩
  · rcases ha with rfl | rfl <;> simp [P, Q, A]
  · have hmem : (-1 : k) ∈ Q.eval ⁻¹' (P.eval ⁻¹' A) := by simp [P, Q, A]
    rw [← hEq] at hmem
    rcases hmem with h0 | h1
    · norm_num at h0
    · norm_num at h1

end PowersetTopology

end Papers.arxiv_2301_12771
