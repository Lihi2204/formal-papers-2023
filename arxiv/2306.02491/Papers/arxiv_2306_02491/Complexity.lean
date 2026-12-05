module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Bell, Daniel Smertnig, Hellis Tamm,
   "Duality of Lattices Associated to Left and Right Quotients", arXiv:2306.02491,
   https://arxiv.org/abs/2306.02491, DOI: https://doi.org/10.4204/EPTCS.386.5. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02491.LatticeDuality

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Complexity of Quotient Union and Intersection Lattices

This module formalizes Section 8 (`sec:complexity`) of Bell, Smertnig, and Tamm,
*Duality of Lattices Associated to Left and Right Quotients* (`arXiv:2306.02491`), establishing
necessary and sufficient conditions for `Latt(L, ∪, L)` and `Latt(L, ∩, L)` to attain maximal
cardinality `2^n`, where `n` is the number of distinct left quotients of `L`.

## Main results

* `card_leftUnionLattice_eq_right`, `card_leftInterLattice_eq_right`,
  `card_leftUnionLattice_le_two_pow_min`, `card_leftInterLattice_le_two_pow_min`:
  equality of left and right lattice cardinalities and the `2^{min(m, n)}` upper bound
  (`main.tex:1057-1060`).
* `card_leftUnionLattice_eq_two_pow_iff` (Proposition 13, `prop:union-complexity`).
* `card_leftInterLattice_eq_two_pow_iff` (Proposition 14, `prop:intersec-complexity`).
* `maximal_complexity_iff_extremal_atoms`, `card_extremalAtomicInters_eq_two_mul`
  (Corollary 15, `cor:cor`).
-/

public section

namespace Papers.arxiv_2306_02491

universe u

variable {α : Type u}

/-! ### Cardinality Equalities and Upper Bounds -/

/-- By Theorem 1(a), the left and right quotient union lattices have the same cardinality. -/
theorem card_leftUnionLattice_eq_right (L : Language α) :
    Nat.card (LeftUnionLattice L) = Nat.card (RightUnionLattice L) := by
  exact Nat.card_congr ((unionLatticeDualIso L).toEquiv.trans OrderDual.ofDual)

/-- By Theorem 1(b), the left and right quotient intersection lattices have the same cardinality. -/
theorem card_leftInterLattice_eq_right (L : Language α) :
    Nat.card (LeftInterLattice L) = Nat.card (RightInterLattice L) := by
  exact Nat.card_congr ((interLatticeDualIso L).toEquiv.trans OrderDual.ofDual)

private theorem natCard_set_eq_two_pow {β : Type*} [Finite β] :
    Nat.card (Set β) = 2 ^ Nat.card β := by
  classical
  have : Fintype β := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have e : Set β ≃ (β → Bool) :=
    { toFun := fun s x ↦ decide (x ∈ s)
      invFun := fun f ↦ { x | f x = true }
      left_inv := fun s ↦ by ext x; simp
      right_inv := fun f ↦ by funext x; simp }
  rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]

/-- There are at most `2^n` unions of left quotients of a regular language `L`. -/
theorem card_leftUnionLattice_le_two_pow {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftUnionLattice L) ≤ 2 ^ Nat.card (LeftQuotient L) := by
  have : Finite (LeftQuotient L) := finite_leftQuotient hL
  rw [← natCard_set_eq_two_pow (β := LeftQuotient L)]
  refine Nat.card_le_card_of_surjective
    (fun S : Set (LeftQuotient L) ↦ (⟨⨆ K ∈ S, K.val, S, rfl⟩ : LeftUnionLattice L)) ?_
  rintro ⟨X, S, rfl⟩
  exact ⟨S, rfl⟩

/-- There are at most `2^m` unions of right quotients of a regular language `L`. -/
theorem card_rightUnionLattice_le_two_pow {L : Language α} (hL : L.IsRegular) :
    Nat.card (RightUnionLattice L) ≤ 2 ^ Nat.card (RightQuotient L) := by
  have : Finite (RightQuotient L) := finite_rightQuotient hL
  rw [← natCard_set_eq_two_pow (β := RightQuotient L)]
  refine Nat.card_le_card_of_surjective
    (fun S : Set (RightQuotient L) ↦ (⟨⨆ R ∈ S, R.val, S, rfl⟩ : RightUnionLattice L)) ?_
  rintro ⟨Y, S, rfl⟩
  exact ⟨S, rfl⟩

/-- Upper bound `|Latt(L, ∪, L)| ≤ 2^{min(m, n)}` (`main.tex:1057-1060`). -/
theorem card_leftUnionLattice_le_two_pow_min {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftUnionLattice L) ≤
      2 ^ min (Nat.card (RightQuotient L)) (Nat.card (LeftQuotient L)) := by
  rcases le_total (Nat.card (RightQuotient L)) (Nat.card (LeftQuotient L)) with h | h
  · rw [min_eq_left h, card_leftUnionLattice_eq_right]
    exact card_rightUnionLattice_le_two_pow hL
  · rw [min_eq_right h]
    exact card_leftUnionLattice_le_two_pow hL

/-- There are at most `2^n` intersections of left quotients of a regular language `L`. -/
theorem card_leftInterLattice_le_two_pow {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftInterLattice L) ≤ 2 ^ Nat.card (LeftQuotient L) := by
  have : Finite (LeftQuotient L) := finite_leftQuotient hL
  rw [← natCard_set_eq_two_pow (β := LeftQuotient L)]
  refine Nat.card_le_card_of_surjective
    (fun S : Set (LeftQuotient L) ↦ (⟨⨅ K ∈ S, K.val, S, rfl⟩ : LeftInterLattice L)) ?_
  rintro ⟨X, S, rfl⟩
  exact ⟨S, rfl⟩

/-- There are at most `2^m` intersections of right quotients of a regular language `L`. -/
theorem card_rightInterLattice_le_two_pow {L : Language α} (hL : L.IsRegular) :
    Nat.card (RightInterLattice L) ≤ 2 ^ Nat.card (RightQuotient L) := by
  have : Finite (RightQuotient L) := finite_rightQuotient hL
  rw [← natCard_set_eq_two_pow (β := RightQuotient L)]
  refine Nat.card_le_card_of_surjective
    (fun S : Set (RightQuotient L) ↦ (⟨⨅ R ∈ S, R.val, S, rfl⟩ : RightInterLattice L)) ?_
  rintro ⟨Y, S, rfl⟩
  exact ⟨S, rfl⟩

/-- Upper bound `|Latt(L, ∩, L)| ≤ 2^{min(m, n)}`. -/
theorem card_leftInterLattice_le_two_pow_min {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftInterLattice L) ≤
      2 ^ min (Nat.card (RightQuotient L)) (Nat.card (LeftQuotient L)) := by
  rcases le_total (Nat.card (RightQuotient L)) (Nat.card (LeftQuotient L)) with h | h
  · rw [min_eq_left h, card_leftInterLattice_eq_right]
    exact card_rightInterLattice_le_two_pow hL
  · rw [min_eq_right h]
    exact card_leftInterLattice_le_two_pow hL

/-! ### Proposition 13 (`prop:union-complexity`) -/

/-- **Proposition 13** (`prop:union-complexity`, `main.tex:1068-1073`):
for a regular language `L` with `n` left quotients, `|Latt(L, ∪, L)| = 2^n` if and only if every
left atomic intersection `I_{K}` with one uncomplemented and `n - 1` complemented left quotients
is nonempty. -/
theorem card_leftUnionLattice_eq_two_pow_iff {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftUnionLattice L) = 2 ^ Nat.card (LeftQuotient L) ↔
      ∀ K : LeftQuotient L, leftAtomicInter L {K} ≠ ⊥ := by
  classical
  have hfinQ : Finite (LeftQuotient L) := finite_leftQuotient hL
  have hfinU : Finite (LeftUnionLattice L) := finite_leftUnionLattice hL
  have hftS : Fintype (Set (LeftQuotient L)) := Fintype.ofFinite _
  have hftU : Fintype (LeftUnionLattice L) := Fintype.ofFinite _
  let f : Set (LeftQuotient L) → LeftUnionLattice L := fun S ↦ ⟨⨆ K ∈ S, K.val, S, rfl⟩
  have hf_surj : Function.Surjective f := by
    rintro ⟨X, S, rfl⟩
    exact ⟨S, rfl⟩
  have hcard_iff_inj :
      Nat.card (LeftUnionLattice L) = 2 ^ Nat.card (LeftQuotient L) ↔ Function.Injective f := by
    rw [← natCard_set_eq_two_pow (β := LeftQuotient L), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    constructor
    · intro hcard
      exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf_surj, hcard.symm⟩).1
    · intro hinj
      exact (Fintype.card_of_bijective ⟨hinj, hf_surj⟩).symm
  rw [hcard_iff_inj]
  constructor
  · intro hinj K hbot
    have hle : K.val ≤ ⨆ J ∈ ({K}ᶜ : Set (LeftQuotient L)), J.val := by
      rw [language_le_iff]
      intro w hwK
      rw [mem_biSup_language]
      by_contra hnot
      push Not at hnot
      have hw_atom : w ∈ leftAtomicInter L {K} := by
        rw [mem_leftAtomicInter]
        intro J
        rw [Set.mem_singleton_iff]
        constructor
        · intro hwJ
          by_contra hJK
          exact hnot J hJK hwJ
        · rintro rfl
          exact hwK
      rw [hbot] at hw_atom
      exact notMem_bot_language w hw_atom
    have heq : f ({K}ᶜ) = f Set.univ := by
      ext1
      change (⨆ J ∈ ({K}ᶜ : Set (LeftQuotient L)), J.val) =
        ⨆ J ∈ (Set.univ : Set (LeftQuotient L)), J.val
      apply le_antisymm
      · exact iSup₂_le fun J _ ↦ le_iSup₂ (f := fun J (_ : J ∈ Set.univ) ↦ J.val) J trivial
      · refine iSup₂_le fun J _ ↦ ?_
        by_cases hJK : J = K
        · subst hJK
          exact hle
        · exact le_iSup₂ (f := fun J (_ : J ∈ ({K}ᶜ : Set (LeftQuotient L))) ↦ J.val) J hJK
    have hset : ({K}ᶜ : Set (LeftQuotient L)) = Set.univ := hinj heq
    have hmem : K ∈ ({K}ᶜ : Set (LeftQuotient L)) := hset.symm ▸ Set.mem_univ K
    exact hmem rfl
  · intro hne S₁ S₂ hfeq
    have hcar : (⨆ K ∈ S₁, K.val) = ⨆ K ∈ S₂, K.val := congrArg LeftUnionLattice.carrier hfeq
    ext K
    rcases language_ne_bot_iff.mp (hne K) with ⟨w, hw⟩
    rw [mem_leftAtomicInter] at hw
    have hmem_iff : ∀ S : Set (LeftQuotient L), w ∈ (⨆ J ∈ S, J.val) ↔ K ∈ S := by
      intro S
      rw [mem_biSup_language]
      constructor
      · rintro ⟨J, hJS, hwJ⟩
        have hJK : J = K := Set.mem_singleton_iff.mp ((hw J).mp hwJ)
        rwa [← hJK]
      · intro hKS
        exact ⟨K, hKS, (hw K).mpr rfl⟩
    have h1 := hmem_iff S₁
    have h2 := hmem_iff S₂
    rw [hcar] at h1
    exact h1.symm.trans h2

/-! ### Proposition 14 (`prop:intersec-complexity`) -/

/-- **Proposition 14** (`prop:intersec-complexity`, `main.tex:1089-1094`):
for a regular language `L` with `n` left quotients, `|Latt(L, ∩, L)| = 2^n` if and only if every
left atomic intersection `I_{{K}ᶜ}` with `n - 1` uncomplemented and one complemented left
quotients is nonempty. -/
theorem card_leftInterLattice_eq_two_pow_iff {L : Language α} (hL : L.IsRegular) :
    Nat.card (LeftInterLattice L) = 2 ^ Nat.card (LeftQuotient L) ↔
      ∀ K : LeftQuotient L, leftAtomicInter L ({K}ᶜ) ≠ ⊥ := by
  classical
  have hfinQ : Finite (LeftQuotient L) := finite_leftQuotient hL
  have hfinI : Finite (LeftInterLattice L) := finite_leftInterLattice hL
  have hftS : Fintype (Set (LeftQuotient L)) := Fintype.ofFinite _
  have hftI : Fintype (LeftInterLattice L) := Fintype.ofFinite _
  let g : Set (LeftQuotient L) → LeftInterLattice L := fun S ↦ ⟨⨅ K ∈ S, K.val, S, rfl⟩
  have hg_surj : Function.Surjective g := by
    rintro ⟨X, S, rfl⟩
    exact ⟨S, rfl⟩
  have hcard_iff_inj :
      Nat.card (LeftInterLattice L) = 2 ^ Nat.card (LeftQuotient L) ↔ Function.Injective g := by
    rw [← natCard_set_eq_two_pow (β := LeftQuotient L), Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    constructor
    · intro hcard
      exact ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, hcard.symm⟩).1
    · intro hinj
      exact (Fintype.card_of_bijective ⟨hinj, hg_surj⟩).symm
  rw [hcard_iff_inj]
  constructor
  · intro hinj K hbot
    have hle : (⨅ J ∈ ({K}ᶜ : Set (LeftQuotient L)), J.val) ≤ K.val := by
      rw [language_le_iff]
      intro w hw
      rw [mem_biInf_language] at hw
      by_contra hwK
      have hw_atom : w ∈ leftAtomicInter L ({K}ᶜ) := by
        rw [mem_leftAtomicInter]
        intro J
        rw [Set.mem_compl_iff, Set.mem_singleton_iff]
        constructor
        · intro hwJ hJK
          subst hJK
          exact hwK hwJ
        · intro hJK
          exact hw J hJK
      rw [hbot] at hw_atom
      exact notMem_bot_language w hw_atom
    have heq : g ({K}ᶜ) = g Set.univ := by
      ext1
      change (⨅ J ∈ ({K}ᶜ : Set (LeftQuotient L)), J.val) =
        ⨅ J ∈ (Set.univ : Set (LeftQuotient L)), J.val
      apply le_antisymm
      · refine le_iInf₂ fun J _ ↦ ?_
        by_cases hJK : J = K
        · subst hJK
          exact hle
        · exact iInf₂_le (f := fun J (_ : J ∈ ({K}ᶜ : Set (LeftQuotient L))) ↦ J.val) J hJK
      · exact le_iInf₂ fun J _ ↦ iInf₂_le (f := fun J (_ : J ∈ Set.univ) ↦ J.val) J trivial
    have hset : ({K}ᶜ : Set (LeftQuotient L)) = Set.univ := hinj heq
    have hmem : K ∈ ({K}ᶜ : Set (LeftQuotient L)) := hset.symm ▸ Set.mem_univ K
    exact hmem rfl
  · intro hne S₁ S₂ hgeq
    have hcar : (⨅ K ∈ S₁, K.val) = ⨅ K ∈ S₂, K.val := congrArg LeftInterLattice.carrier hgeq
    ext K
    rcases language_ne_bot_iff.mp (hne K) with ⟨w, hw⟩
    rw [mem_leftAtomicInter] at hw
    have hmem_iff : ∀ S : Set (LeftQuotient L), w ∈ (⨅ J ∈ S, J.val) ↔ K ∉ S := by
      intro S
      rw [mem_biInf_language]
      constructor
      · intro h hKS
        have hnot : w ∉ K.val := fun hwK ↦ (hw K).mp hwK rfl
        exact hnot (h K hKS)
      · intro hKnS J hJS
        have hJK : J ≠ K := fun h ↦ hKnS (h ▸ hJS)
        exact (hw J).mpr hJK
    have h1 := hmem_iff S₁
    have h2 := hmem_iff S₂
    rw [hcar] at h1
    exact not_iff_not.mp (h1.symm.trans h2)

/-! ### Corollary 15 (`cor:cor`) -/

/-- The family of extremal left atomic intersections from Propositions 13 and 14: those indexed by
singletons `{K}` and co-singletons `{K}ᶜ`. -/
def extremalAtomicInters (L : Language α) : Set (Language α) :=
  (Set.range fun K : LeftQuotient L ↦ leftAtomicInter L {K}) ∪
    (Set.range fun K : LeftQuotient L ↦ leftAtomicInter L ({K}ᶜ))

/-- Distinct nonempty left atomic intersections have distinct defining subsets. -/
theorem leftAtomicInter_eq_imp_eq_of_ne_bot {L : Language α} {S T : Set (LeftQuotient L)}
    (hS : leftAtomicInter L S ≠ ⊥) (heq : leftAtomicInter L S = leftAtomicInter L T) :
    S = T := by
  rcases language_ne_bot_iff.mp hS with ⟨w, hwS⟩
  have hwT : w ∈ leftAtomicInter L T := heq ▸ hwS
  rw [mem_leftAtomicInter] at hwS hwT
  ext K
  exact (hwS K).symm.trans (hwT K)

/-- **Corollary 15 (equivalence)** (`cor:cor`, `main.tex:1107-1114`):
a regular language `L` satisfies `|Latt(L, ∪, L)| = |Latt(L, ∩, L)| = 2^n` if and only if all
singleton-indexed and co-singleton-indexed left atomic intersections are nonempty. -/
theorem maximal_complexity_iff_extremal_atoms {L : Language α} (hL : L.IsRegular) :
    (Nat.card (LeftUnionLattice L) = 2 ^ Nat.card (LeftQuotient L) ∧
      Nat.card (LeftInterLattice L) = 2 ^ Nat.card (LeftQuotient L)) ↔
      ∀ K : LeftQuotient L, leftAtomicInter L {K} ≠ ⊥ ∧ leftAtomicInter L ({K}ᶜ) ≠ ⊥ := by
  rw [card_leftUnionLattice_eq_two_pow_iff hL, card_leftInterLattice_eq_two_pow_iff hL,
    forall_and]

/-- **Corollary 15 (exact count `2n` for `n > 2`)** (`cor:cor`, `main.tex:1107-1114`):
when `n = |LeftQuotient L| > 2` and all singleton- and co-singleton-indexed left atomic
intersections are nonempty, `extremalAtomicInters L` consists of precisely `2n` distinct left
atoms of `L`. -/
theorem card_extremalAtomicInters_eq_two_mul {L : Language α} (hL : L.IsRegular)
    (hn : 2 < Nat.card (LeftQuotient L))
    (hnonempty : ∀ K : LeftQuotient L,
      leftAtomicInter L {K} ≠ ⊥ ∧ leftAtomicInter L ({K}ᶜ) ≠ ⊥) :
    extremalAtomicInters L ⊆ leftAtoms L ∧
      Nat.card (extremalAtomicInters L) = 2 * Nat.card (LeftQuotient L) := by
  classical
  have hfinQ : Finite (LeftQuotient L) := finite_leftQuotient hL
  have hftQ : Fintype (LeftQuotient L) := Fintype.ofFinite _
  constructor
  · rintro A (⟨K, rfl⟩ | ⟨K, rfl⟩)
    · exact mem_leftAtoms_iff.mpr ⟨{K}, rfl, (hnonempty K).1⟩
    · exact mem_leftAtoms_iff.mpr ⟨{K}ᶜ, rfl, (hnonempty K).2⟩
  · let f : Sum (LeftQuotient L) (LeftQuotient L) → extremalAtomicInters L := fun x ↦
      match x with
      | Sum.inl K => ⟨leftAtomicInter L {K}, Or.inl ⟨K, rfl⟩⟩
      | Sum.inr K => ⟨leftAtomicInter L ({K}ᶜ), Or.inr ⟨K, rfl⟩⟩
    have hf_surj : Function.Surjective f := by
      rintro ⟨A, ⟨K, rfl⟩ | ⟨K, rfl⟩⟩
      · exact ⟨Sum.inl K, rfl⟩
      · exact ⟨Sum.inr K, rfl⟩
    have hf_inj : Function.Injective f := by
      have hne_set : ∀ K₁ K₂ : LeftQuotient L, ({K₁} : Set (LeftQuotient L)) ≠ {K₂}ᶜ := by
        intro K₁ K₂ hEq
        have hfin1 : ({K₁} : Finset (LeftQuotient L)).card = 1 := Finset.card_singleton K₁
        have hfin2 :
            ({K₂}ᶜ : Finset (LeftQuotient L)).card = Fintype.card (LeftQuotient L) - 1 := by
          rw [Finset.card_compl, Finset.card_singleton]
        have hfin_eq : ({K₁} : Finset (LeftQuotient L)) = ({K₂}ᶜ : Finset (LeftQuotient L)) := by
          ext K
          have hmem := Set.ext_iff.mp hEq K
          simpa using hmem
        have hcard_eq : 1 = Fintype.card (LeftQuotient L) - 1 :=
          hfin1.symm.trans ((congrArg Finset.card hfin_eq).trans hfin2)
        rw [Nat.card_eq_fintype_card] at hn
        omega
      intro x₁ x₂ h
      have hval : (f x₁).val = (f x₂).val := congrArg Subtype.val h
      cases x₁ with
      | inl K₁ =>
        cases x₂ with
        | inl K₂ =>
          have hs : ({K₁} : Set (LeftQuotient L)) = {K₂} :=
            leftAtomicInter_eq_imp_eq_of_ne_bot (hnonempty K₁).1 hval
          exact congrArg Sum.inl (Set.singleton_eq_singleton_iff.mp hs)
        | inr K₂ =>
          have hs : ({K₁} : Set (LeftQuotient L)) = {K₂}ᶜ :=
            leftAtomicInter_eq_imp_eq_of_ne_bot (hnonempty K₁).1 hval
          exact absurd hs (hne_set K₁ K₂)
      | inr K₁ =>
        cases x₂ with
        | inl K₂ =>
          have hs : ({K₂} : Set (LeftQuotient L)) = {K₁}ᶜ :=
            leftAtomicInter_eq_imp_eq_of_ne_bot (hnonempty K₂).1 hval.symm
          exact absurd hs (hne_set K₂ K₁)
        | inr K₂ =>
          have hs : ({K₁}ᶜ : Set (LeftQuotient L)) = {K₂}ᶜ :=
            leftAtomicInter_eq_imp_eq_of_ne_bot (hnonempty K₁).2 hval
          have hs' : ({K₁} : Set (LeftQuotient L)) = {K₂} := compl_injective hs
          exact congrArg Sum.inr (Set.singleton_eq_singleton_iff.mp hs')
    have hbij := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    rw [← Nat.card_congr hbij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, two_mul]

end Papers.arxiv_2306_02491

end
