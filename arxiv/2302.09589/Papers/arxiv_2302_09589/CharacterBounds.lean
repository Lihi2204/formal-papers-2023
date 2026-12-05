module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09589.Basic
public import TauCeti.RepresentationTheory.CharacterTable.Table

import TauCeti.RepresentationTheory.CharacterTable.Eigenrow
import TauCeti.RepresentationTheory.CharacterTable.RealClasses

/-!
# Character-Theoretic Formulas and Conjugacy-Class Bounds for Generalized Order

This module formalizes the finite-group character theory, conjugacy-class bounds, and core-free
subgroup index bounds for generalized order and generalized exponent in Raimundo Bastos, Csaba
Schneider, and Danilo Silveira, *"Generalized torsion elements in groups"* (`arXiv:2302.09589v1`),
Section 3, under standard Lean axioms.

## Main declarations

* `realNonidentityCount`, `nonrealCount`, `nonrealPairCount`, `even_nonrealCount`,
  `two_mul_nonrealPairCount_eq_nonrealCount`,
  `natCard_conjClasses_eq_one_add_realNonidentityCount_add_two_mul_nonrealPairCount`:
  decomposition $m = 1 + \lambda + 2\mu$ into real and non-real conjugacy classes.
* `prodOneTupleCount_eq_sum_characterTable`, `prodOneTupleCount_eq_sum_irreducibleCharacters`:
  character-table and $\mathrm{Irr}(G)$ formulas for $\alpha_{C, k}$.
* `generalizedOrder_le_ncard_conjClasses_pow`, `generalizedOrder_le_natCard_conjClasses_pow`,
  `generalizedOrder_le_two_mul_nonrealPairCount_add_two`,
  `generalizedOrder_le_nonrealCount_add_two`:
  upper bounds on $o_{\bullet}(g)$.
* `perm_orderOf_le_two_pow_natCard_sub_one`,
  `genExponent_le_two_pow_index_sub_one_of_normalCore_eq_bot`: permutation order bound and
  core-free subgroup bound $\exp_{\bullet}(G) \le 2^{[G : H] - 1}$.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`), Section 3: class count $m = 1 + \lambda + 2\mu$, ,
, , and the core-free subgroup index bound.
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

section RealNonrealDecomposition

/-- The number $\lambda$ of real conjugacy classes of $G$ distinct from $\{1\}$. -/
noncomputable def realNonidentityCount (G : Type*) [Group G] : ℕ :=
  Nat.card {C : ConjClasses G // TauCeti.IsRealClass C ∧ C ≠ 1}

/-- Definitional formula for `realNonidentityCount`. -/
theorem realNonidentityCount_def (G : Type*) [Group G] :
    realNonidentityCount G = Nat.card {C : ConjClasses G // TauCeti.IsRealClass C ∧ C ≠ 1} := by
  rfl

/-- The number of non-real conjugacy classes of $G$. -/
noncomputable def nonrealCount (G : Type*) [Group G] : ℕ :=
  Nat.card {C : ConjClasses G // ¬ TauCeti.IsRealClass C}

/-- Definitional formula for `nonrealCount`. -/
theorem nonrealCount_def (G : Type*) [Group G] :
    nonrealCount G = Nat.card {C : ConjClasses G // ¬ TauCeti.IsRealClass C} := by
  rfl

/-- The number $\mu$ of inverse pairs $\{C, C^{-1}\}$ of non-real conjugacy classes of $G$. -/
noncomputable def nonrealPairCount (G : Type*) [Group G] : ℕ :=
  nonrealCount G / 2

/-- Definitional formula for `nonrealPairCount`. -/
theorem nonrealPairCount_def (G : Type*) [Group G] :
    nonrealPairCount G = nonrealCount G / 2 := by
  rfl

/-- In a finite group, the number of non-real conjugacy classes is even, as class inversion acts
without fixed points on non-real classes. -/
theorem even_nonrealCount {G : Type*} [Group G] [Finite G] : Even (nonrealCount G) := by
  classical
  let α := {C : ConjClasses G // ¬ TauCeti.IsRealClass C}
  let _ : Fintype α := Fintype.ofFinite α
  have hinv : ∀ C : ConjClasses G, ¬ TauCeti.IsRealClass C → ¬ TauCeti.IsRealClass C⁻¹ :=
    fun C hC hi ↦ hC (TauCeti.isRealClass_iff_inv_eq.mpr <| by
      have h := TauCeti.isRealClass_iff_inv_eq.mp hi; rw [inv_inv] at h; exact h.symm)
  have hsum : ∑ x : α, (1 : ZMod 2) = 0 :=
    Finset.sum_ninvolution (fun x ↦ ⟨x.1⁻¹, hinv x.1 x.2⟩) (fun _ ↦ by decide)
      (fun x _ hf ↦ x.2 (TauCeti.isRealClass_iff_inv_eq.mpr (congrArg Subtype.val hf)))
      (fun _ ↦ Finset.mem_univ _) (fun x ↦ Subtype.ext (inv_inv x.1))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [nonrealCount_def, Nat.card_eq_fintype_card]
  exact (ZMod.natCast_eq_zero_iff_even).mp hsum

/-- Twice `nonrealPairCount G` equals `nonrealCount G` for a finite group $G$. -/
theorem two_mul_nonrealPairCount_eq_nonrealCount {G : Type*} [Group G] [Finite G] :
    2 * nonrealPairCount G = nonrealCount G := by
  obtain ⟨m, hm⟩ := even_nonrealCount (G := G)
  rw [nonrealPairCount_def, hm, ← two_mul, Nat.mul_div_right _ Nat.zero_lt_two]

/-- For a finite group $G$, the total number of conjugacy classes decomposes as
$m = 1 + \lambda + 2\mu$. -/
theorem natCard_conjClasses_eq_one_add_realNonidentityCount_add_two_mul_nonrealPairCount
    {G : Type*} [Group G] [Finite G] :
    Nat.card (ConjClasses G) = 1 + realNonidentityCount G + 2 * nonrealPairCount G := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  rw [two_mul_nonrealPairCount_eq_nonrealCount, realNonidentityCount_def, nonrealCount_def]
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hone : TauCeti.IsRealClass (1 : ConjClasses G) :=
    TauCeti.isRealClass_iff_inv_eq.mpr ConjClasses.inv_one
  have hins : (Finset.univ.filter fun C : ConjClasses G ↦ TauCeti.IsRealClass C) =
      insert (1 : ConjClasses G)
        (Finset.univ.filter fun C : ConjClasses G ↦ TauCeti.IsRealClass C ∧ C ≠ 1) := by
    ext C; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hC : C = 1
    · subst hC; exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hone⟩
    · simp [hC]
  have hreal : (Finset.univ.filter fun C : ConjClasses G ↦ TauCeti.IsRealClass C).card =
      1 + (Finset.univ.filter fun C : ConjClasses G ↦ TauCeti.IsRealClass C ∧ C ≠ 1).card := by
    rw [hins, Finset.card_insert_of_notMem (by simp), add_comm]
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ConjClasses G))) (p := TauCeti.IsRealClass)
  rw [Finset.card_univ, hreal] at htot; omega

end RealNonrealDecomposition

section CharacterFormula

private noncomputable def prodTupleCount {G : Type*} [Group G] (C : ConjClasses G) (k : ℕ)
    (x : G) : ℕ :=
  Nat.card {t : Fin k → G // (∀ j, t j ∈ C.carrier) ∧ (List.ofFn t).prod = x}

private lemma sum_carrier_characterTable_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (C : ConjClasses G) (i : Fin (Nat.card (ConjClasses G))) (x : G) :
    ∑ y : C.carrier, TauCeti.characterTable ℂ G i (ConjClasses.mk (x⁻¹ * (y : G))) =
      (Nat.card C.carrier : ℂ) * TauCeti.characterTable ℂ G i C *
        TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) /
        (TauCeti.characterDegree ℂ i : ℂ) := by
  let ρ := TauCeti.irreducibleRepresentation ℂ (G := G) i
  have hdeg : (TauCeti.characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
  have hterm : ∀ y : C.carrier,
      TauCeti.characterTable ℂ G i (ConjClasses.mk (x⁻¹ * (y : G))) =
        LinearMap.trace ℂ _ (ρ x⁻¹ * ρ (y : G)) := fun y ↦ by
    rw [TauCeti.characterTable_apply, ← TauCeti.character_irreducibleRepresentation ℂ i]
    change LinearMap.trace ℂ _ (ρ (x⁻¹ * (y : G))) = _; rw [map_mul]
  calc
    ∑ y : C.carrier, TauCeti.characterTable ℂ G i (ConjClasses.mk (x⁻¹ * (y : G)))
        = LinearMap.trace ℂ _ (ρ x⁻¹ * ∑ y : C.carrier, ρ (y : G)) := by
          simp_rw [hterm, ← map_sum, ← Finset.mul_sum]
    _ = LinearMap.trace ℂ _ (ρ x⁻¹ *
          (TauCeti.Representation.centralCharacter ρ (TauCeti.classSumCenter C) •
            LinearMap.id)) := by
          rw [← TauCeti.Representation.asAlgebraHom_classSum ρ C, ← TauCeti.classSumCenter_coe,
            TauCeti.Representation.asAlgebraHom_center ρ (TauCeti.classSumCenter C)]
    _ = TauCeti.centralCharacterTable ℂ G i C *
          TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) := by
          rw [← Module.End.one_eq_id, mul_smul_comm, mul_one, map_smul, smul_eq_mul,
            ← TauCeti.centralCharacterTable_apply]
          congr 1; rw [TauCeti.characterTable_apply,
            ← TauCeti.character_irreducibleRepresentation]; rfl
    _ = (Nat.card C.carrier : ℂ) * TauCeti.characterTable ℂ G i C *
          TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) /
          (TauCeti.characterDegree ℂ i : ℂ) := by
          rw [TauCeti.centralCharacterTable_eq_div i hdeg C, div_mul_eq_mul_div]

private lemma prodTupleCount_eq_sum_characterTable {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) :
    ∀ (k : ℕ) (x : G), (prodTupleCount C k x : ℂ) =
      (Nat.card C.carrier : ℂ) ^ k / Nat.card G *
        ∑ i : Fin (Nat.card (ConjClasses G)),
          TauCeti.characterTable ℂ G i C ^ k *
            TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) /
            (TauCeti.characterDegree ℂ i : ℂ) ^ ((k : ℤ) - 1) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  intro k
  induction k with
  | zero =>
    intro x
    have horth := TauCeti.card_conjClass_mul_sum_characterTable_mul_characterTable_inv
      (k := ℂ) (1 : G) x
    rw [ConjClasses.card_carrier_mk_one, Nat.cast_one, one_mul] at horth
    have hconj : IsConj (1 : G) x ↔ x = 1 :=
      ⟨fun h ↦ by obtain ⟨c, hc⟩ := isConj_iff.mp h; simpa using hc.symm,
        fun h ↦ h ▸ IsConj.refl (1 : G)⟩
    have hsum : ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.characterTable ℂ G i C ^ 0 *
          TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) /
          (TauCeti.characterDegree ℂ i : ℂ) ^ ((0 : ℕ) - 1 : ℤ) =
        if x = 1 then (Nat.card G : ℂ) else 0 := by
      calc
        _ = ∑ i : Fin (Nat.card (ConjClasses G)),
              TauCeti.characterTable ℂ G i (ConjClasses.mk 1) *
                TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [_root_.pow_zero, one_mul, show ((0 : ℕ) - 1 : ℤ) = -1 by norm_num, zpow_neg_one,
                div_inv_eq_mul, mul_comm, TauCeti.characterTable_one]
        _ = if x = 1 then (Nat.card G : ℂ) else 0 := by rw [horth]; simp only [hconj]
    rw [hsum, _root_.pow_zero, one_div]
    by_cases hx : x = 1
    · subst hx
      have : Unique {t : Fin 0 → G // (∀ j, t j ∈ C.carrier) ∧ (List.ofFn t).prod = 1} :=
        { default := ⟨Fin.elim0, fun j ↦ Fin.elim0 j, by simp⟩
          uniq := fun ⟨t, _⟩ ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j) }
      rw [prodTupleCount, Nat.card_unique, Nat.cast_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h, inv_mul_cancel₀ hG]
    · have hemp : IsEmpty {t : Fin 0 → G // (∀ j, t j ∈ C.carrier) ∧ (List.ofFn t).prod = x} :=
        ⟨fun ⟨t, _, hp⟩ ↦ hx (by simpa using hp.symm)⟩
      rw [prodTupleCount, Nat.card_eq_zero.mpr (Or.inl hemp), Nat.cast_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx, mul_zero]
  | succ k ih =>
    intro x
    let e : {t : Fin (k + 1) → G // (∀ j, t j ∈ C.carrier) ∧ (List.ofFn t).prod = x} ≃
        Σ y : C.carrier,
          {s : Fin k → G // (∀ j, s j ∈ C.carrier) ∧ (List.ofFn s).prod = (y : G)⁻¹ * x} :=
      { toFun := fun ⟨t, ht, hp⟩ ↦ ⟨⟨t 0, ht 0⟩, ⟨Fin.tail t, fun j ↦ ht j.succ, by
          rw [List.ofFn_succ, List.prod_cons] at hp; exact eq_inv_mul_of_mul_eq hp⟩⟩
        invFun := fun ⟨y, s, hs, hp⟩ ↦ ⟨Fin.cons (y : G) s, Fin.cases y.2 hs, by
          rw [List.ofFn_succ, Fin.cons_zero]
          simp only [Fin.cons_succ, List.prod_cons, hp, mul_inv_cancel_left]⟩
        left_inv := fun ⟨t, _, _⟩ ↦ Subtype.ext (Fin.cons_self_tail t)
        right_inv := fun ⟨y, s, _, _⟩ ↦ congrArg (Sigma.mk y)
          (Subtype.ext (funext fun j ↦ @Fin.cons_succ k (fun _ ↦ G) (y : G) s j)) }
    have hcard : (prodTupleCount C (k + 1) x : ℂ) =
        ∑ y : C.carrier, (prodTupleCount C k ((y : G)⁻¹ * x) : ℂ) := by
      rw [prodTupleCount, Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]; rfl
    rw [hcard]; simp_rw [ih]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ i : Fin (Nat.card (ConjClasses G)),
        ∑ y : C.carrier,
          TauCeti.characterTable ℂ G i C ^ k *
            TauCeti.characterTable ℂ G i (ConjClasses.mk ((y : G)⁻¹ * x)⁻¹) /
            (TauCeti.characterDegree ℂ i : ℂ) ^ ((k : ℤ) - 1) =
        (Nat.card C.carrier : ℂ) *
          (TauCeti.characterTable ℂ G i C ^ (k + 1) *
            TauCeti.characterTable ℂ G i (ConjClasses.mk x⁻¹) /
            (TauCeti.characterDegree ℂ i : ℂ) ^ (((k + 1 : ℕ) : ℤ) - 1)) := by
      intro i
      have hdeg : (TauCeti.characterDegree ℂ i : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
      simp_rw [show ∀ y : C.carrier,
          TauCeti.characterTable ℂ G i C ^ k *
            TauCeti.characterTable ℂ G i (ConjClasses.mk ((y : G)⁻¹ * x)⁻¹) /
            (TauCeti.characterDegree ℂ i : ℂ) ^ ((k : ℤ) - 1) =
          (TauCeti.characterTable ℂ G i C ^ k /
            (TauCeti.characterDegree ℂ i : ℂ) ^ ((k : ℤ) - 1)) *
            TauCeti.characterTable ℂ G i (ConjClasses.mk (x⁻¹ * (y : G))) from
        fun y ↦ by rw [mul_inv_rev, inv_inv, div_mul_eq_mul_div],
        ← Finset.mul_sum, sum_carrier_characterTable_mul]
      rw [show (((k + 1 : ℕ) : ℤ) - 1) = ((k : ℤ) - 1) + 1 by push_cast; ring,
        zpow_add_one₀ hdeg, _root_.pow_succ]; ring
    simp_rw [hinner, ← Finset.mul_sum]; rw [_root_.pow_succ]; ring

/-- Character-table formula for `prodOneTupleCount`: for a conjugacy class $C$ of a finite group
$G$ and every $k \in \mathbb{N}$,
$\alpha_{C, k} = \frac{|C|^k}{|G|} \sum_i \frac{\chi_i(C)^k}{\chi_i(1)^{k - 2}}$. -/
theorem prodOneTupleCount_eq_sum_characterTable {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) (k : ℕ) :
    (prodOneTupleCount C k : ℂ) = (Nat.card C.carrier : ℂ) ^ k / Nat.card G *
      ∑ i : Fin (Nat.card (ConjClasses G)),
        TauCeti.characterTable ℂ G i C ^ k /
          (TauCeti.characterDegree ℂ i : ℂ) ^ ((k : ℤ) - 2) := by
  have h := prodTupleCount_eq_sum_characterTable C k 1
  rw [prodTupleCount, ← prodOneTupleCount_def] at h
  rw [h]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdeg : (TauCeti.characterDegree ℂ i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
  rw [_root_.inv_one, TauCeti.characterTable_one,
    show ((k : ℤ) - 1) = ((k : ℤ) - 2) + 1 by ring, zpow_add_one₀ hdeg,
    mul_div_mul_right _ _ hdeg]

/-- Irreducible-character sum formula for `prodOneTupleCount`: for $g \in C$ in a finite group $G$
and every $k \in \mathbb{N}$,
$\alpha_{C, k} = \frac{|C|^k}{|G|} \sum_{\chi \in \mathrm{Irr}(G)}
  \frac{\chi(g)^k}{\chi(1)^{k - 2}}$. -/
theorem prodOneTupleCount_eq_sum_irreducibleCharacters {G : Type*} [Group G] [Finite G]
    {C : ConjClasses G} {g : G} (hg : g ∈ C.carrier) (k : ℕ) :
    (prodOneTupleCount C k : ℂ) = (Nat.card C.carrier : ℂ) ^ k / Nat.card G *
      ∑ᶠ χ ∈ TauCeti.irreducibleCharacters ℂ G, χ g ^ k / χ 1 ^ ((k : ℤ) - 2) := by
  classical
  let _ : Fintype (TauCeti.irreducibleCharacters ℂ G) := Fintype.ofFinite _
  have hC : C = ConjClasses.mk g := (ConjClasses.mem_carrier_iff_mk_eq.mp hg).symm
  rw [prodOneTupleCount_eq_sum_characterTable C k]; congr 1
  rw [finsum_mem_eq_toFinset_sum]
  have hsub : ∑ χ ∈ (TauCeti.irreducibleCharacters ℂ G).toFinset,
        χ g ^ k / χ 1 ^ ((k : ℤ) - 2) =
      ∑ χ : TauCeti.irreducibleCharacters ℂ G,
        (χ : G → ℂ) g ^ k / (χ : G → ℂ) 1 ^ ((k : ℤ) - 2) :=
    Finset.sum_bij (fun χ hχ ↦ ⟨χ, Set.mem_toFinset.mp hχ⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨χ, hχ⟩ _ ↦ ⟨χ, Set.mem_toFinset.mpr hχ, rfl⟩) (fun _ _ ↦ rfl)
  rw [hsub, ← (TauCeti.finEquivIrreducibleCharacters ℂ G).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.coe_finEquivIrreducibleCharacters_apply, hC, TauCeti.characterTable_apply,
    TauCeti.irreducibleCharacter_one]

end CharacterFormula

section PowerClassBound

private def conjProdSet {G : Type*} [Group G] (g : G) (k : ℕ) : Set G :=
  {x : G | ∃ m ∈ Set.Icc 1 k, ∃ l : List G, l.length = m ∧ (∀ y ∈ l, IsConj g y) ∧ l.prod = x}

private lemma mem_conjProdSet_one {G : Type*} [Group G] (g : G) : g ∈ conjProdSet g 1 :=
  ⟨1, ⟨le_rfl, le_rfl⟩, [g], rfl,
    fun y hy ↦ by simp only [List.mem_singleton] at hy; subst hy; rfl, List.prod_singleton⟩

private lemma conjProdSet_mono {G : Type*} [Group G] (g : G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    conjProdSet g k₁ ⊆ conjProdSet g k₂ :=
  fun _ ⟨m, ⟨hm1, hmk⟩, l, hl⟩ ↦ ⟨m, ⟨hm1, hmk.trans hk⟩, l, hl⟩

private lemma conjProdSet_isConj {G : Type*} [Group G] {g x x' : G} {k : ℕ}
    (hx : x ∈ conjProdSet g k) (hc : IsConj x x') : x' ∈ conjProdSet g k := by
  obtain ⟨m, hm, l, hlen, hconj, hprod⟩ := hx
  obtain ⟨c, rfl⟩ := isConj_iff.mp hc
  refine ⟨m, hm, l.map (MulAut.conj c).toMonoidHom, by simp [hlen], fun y hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    exact (hconj z hz).trans (isConj_iff.mpr ⟨c, rfl⟩)
  · rw [List.prod_hom _ (MulAut.conj c).toMonoidHom, hprod]; rfl

private lemma generalizedOrder_le_of_list_isConj {G : Type*} [Group G] {g : G} {l : List G}
    (hl : l ≠ []) (hconj : ∀ y ∈ l, IsConj g y) (hprod : l.prod = 1) :
    Group.generalizedOrder g ≤ l.length := by
  have hch : ∀ i : Fin l.length, ∃ c : G, c⁻¹ * g * c = l[i] := fun i ↦ by
    obtain ⟨u, hu⟩ := isConj_iff.mp (hconj l[i] (List.getElem_mem i.2))
    exact ⟨u⁻¹, by simpa using hu⟩
  choose c hc using hch
  have heval : Group.evalConjWord c g = 1 := by
    rw [Group.evalConjWord_def,
      show (fun i : Fin l.length ↦ (c i)⁻¹ * g * c i) = fun i : Fin l.length ↦ l[(i : ℕ)] from
        funext hc, List.ofFn_getElem, hprod]
  exact Group.generalizedOrder_le_of_evalConjWord_eq_one (List.length_pos_iff.mpr hl) heval

private lemma generalizedOrder_le_of_conjProdSet_stabilize {G : Type*} [Group G] [Finite G] (g : G)
    {k : ℕ} (hk : 1 ≤ k)
    (hstab : ConjClasses.mk '' (conjProdSet g (k + 1) ∩ Set.range (g ^ ·)) =
      ConjClasses.mk '' (conjProdSet g k ∩ Set.range (g ^ ·))) :
    Group.generalizedOrder g ≤ k := by
  let P : Set G := Set.range (g ^ ·)
  let S : Set G := conjProdSet g k ∩ P
  have hmem_iff : ∀ {x : G} {n : ℕ}, x ∈ P →
      (ConjClasses.mk x ∈ ConjClasses.mk '' (conjProdSet g n ∩ P) ↔ x ∈ conjProdSet g n ∩ P) :=
    fun hxP ↦ ⟨fun ⟨y, ⟨hyU, _⟩, hyx⟩ ↦
      ⟨conjProdSet_isConj hyU (ConjClasses.mk_eq_mk_iff_isConj.mp hyx), hxP⟩,
      fun hx ↦ ⟨_, hx, rfl⟩⟩
  have hmul : ∀ z ∈ S, z * g ∈ S := by
    rintro z ⟨⟨m, ⟨hm1, hmk⟩, l, hlen, hconj, hprod⟩, ⟨n, rfl⟩⟩
    have hzgP : l.prod * g ∈ P := by rw [hprod, ← pow_succ]; exact ⟨n + 1, rfl⟩
    have hzgU : l.prod * g ∈ conjProdSet g (k + 1) := by
      refine ⟨m + 1, ⟨by omega, by omega⟩, l ++ [g], by simp [hlen], fun y hy ↦ ?_, by simp⟩
      rw [List.mem_append, List.mem_singleton] at hy
      exact hy.elim (hconj y) (fun h ↦ h ▸ IsConj.refl g)
    rw [hprod] at hzgP hzgU
    exact (hmem_iff hzgP).mp (hstab ▸ (hmem_iff hzgP).mpr ⟨hzgU, hzgP⟩)
  let f : S → S := fun z ↦ ⟨z.1 * g, hmul z.1 z.2⟩
  obtain ⟨⟨z, hzU, _⟩, hzg⟩ := Finite.surjective_of_injective
    (fun _ _ (h : f _ = f _) ↦ Subtype.ext (mul_right_cancel (congrArg Subtype.val h)))
    ⟨g, ⟨conjProdSet_mono g hk (mem_conjProdSet_one g), ⟨1, pow_one g⟩⟩⟩
  have hz1 : z = 1 := mul_right_cancel ((congrArg Subtype.val hzg).trans (one_mul g).symm)
  rw [hz1] at hzU
  obtain ⟨m, ⟨hm1, hmk⟩, l, hlen, hconj, hprod⟩ := hzU
  have hle := generalizedOrder_le_of_list_isConj (List.ne_nil_of_length_pos (by omega)) hconj hprod
  exact hle.trans (hlen.trans_le hmk)

/-- In a finite group $G$, the generalized order $o_{\bullet}(g)$ is at most the `Set.ncard` of
conjugacy classes containing powers of $g$. -/
theorem generalizedOrder_le_ncard_conjClasses_pow {G : Type*} [Group G] [Finite G] (g : G) :
    Group.generalizedOrder g ≤ {C : ConjClasses G | ∃ n : ℕ, g ^ n ∈ C.carrier}.ncard := by
  let P : Set G := Set.range (g ^ ·)
  let K : ℕ → Set (ConjClasses G) := fun k ↦ ConjClasses.mk '' (conjProdSet g k ∩ P)
  have hchain : ∀ k : ℕ, 1 ≤ k → k ≤ Group.generalizedOrder g → k ≤ (K k).ncard := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hk1)) with hk0 | hkpos
      · have h0 : k = 0 := by omega
        subst h0
        have hne : (K 1).Nonempty :=
          ⟨ConjClasses.mk g, g, ⟨mem_conjProdSet_one g, 1, pow_one g⟩, rfl⟩
        exact hne.ncard_pos
      · have hk1' : 1 ≤ k := by omega
        have hprev : k ≤ (K k).ncard := ih hk1' (by omega)
        have hsub : K k ⊆ K (k + 1) :=
          Set.image_mono (Set.inter_subset_inter_left P (conjProdSet_mono g (Nat.le_succ k)))
        have hne : K (k + 1) ≠ K k := fun heq ↦
          not_le.mpr (show k < Group.generalizedOrder g by omega)
            (generalizedOrder_le_of_conjProdSet_stabilize g hk1' heq)
        have hlt := Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hne.symm)
        omega
  have hsubP : K (Group.generalizedOrder g) ⊆
      {C : ConjClasses G | ∃ n : ℕ, g ^ n ∈ C.carrier} := by
    rintro _ ⟨x, ⟨_, n, rfl⟩, rfl⟩; exact ⟨n, ConjClasses.mem_carrier_mk⟩
  have hpos : 1 ≤ Group.generalizedOrder g :=
    Group.generalizedOrder_pos_iff.mpr (Group.IsGeneralizedTorsion.of_isOfFinOrder
      (isOfFinOrder_of_finite g))
  exact (hchain (Group.generalizedOrder g) hpos le_rfl).trans (Set.ncard_le_ncard hsubP)

/-- In a finite group $G$, the generalized order $o_{\bullet}(g)$ is at most the number of
conjugacy classes of $G$ that contain powers of $g$. -/
theorem generalizedOrder_le_natCard_conjClasses_pow {G : Type*} [Group G] [Finite G] (g : G) :
    Group.generalizedOrder g ≤ Nat.card {C : ConjClasses G // ∃ n : ℕ, g ^ n ∈ C.carrier} := by
  change Group.generalizedOrder g ≤ Nat.card ↑{C : ConjClasses G | ∃ n : ℕ, g ^ n ∈ C.carrier}
  rw [Nat.card_coe_set_eq]; exact generalizedOrder_le_ncard_conjClasses_pow g

end PowerClassBound

section NonrealClassBound

private lemma exists_dual_row {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    ∃ j : Fin (Nat.card (ConjClasses G)),
      ∀ C : ConjClasses G,
        TauCeti.characterTable ℂ G j C = (starRingEnd ℂ) (TauCeti.characterTable ℂ G i C) := by
  let _ : Fintype G := Fintype.ofFinite G
  let f := TauCeti.ClassFunction.invMap
    (TauCeti.ClassFunction.ofCharacter (TauCeti.irreducibleRepresentation ℂ (G := G) i))
  have hmem : (f : G → ℂ) ∈ TauCeti.virtualCharacters ℂ G := by
    have hdual : (f : G → ℂ) =
        (FDRep.of (TauCeti.irreducibleRepresentation ℂ (G := G) i).dual).character := by
      dsimp only [f]; rw [TauCeti.ClassFunction.invMap_ofCharacter]
      exact funext fun x ↦ TauCeti.ClassFunction.ofCharacter_apply _ x
    rw [hdual]; exact TauCeti.character_mem_virtualCharacters _
  have hnorm : TauCeti.ClassFunction.characterPairing f f = 1 := by
    rw [TauCeti.ClassFunction.characterPairing_invMap_invMap,
      TauCeti.ClassFunction.characterPairing_ofCharacter_self]
  obtain ⟨j, hj⟩ := TauCeti.exists_eq_irreducibleCharacter_or_neg hmem hnorm
  have hone : (f : G → ℂ) 1 = (TauCeti.characterDegree ℂ i : ℂ) := by simp [f]
  have hval : (f : G → ℂ) = TauCeti.irreducibleCharacter ℂ j := by
    refine hj.resolve_right fun h ↦ absurd (TauCeti.characterDegree_pos ℂ i) (Nat.not_lt.mpr ?_)
    rw [h] at hone
    have hzero := Nat.cast_injective (R := ℂ)
      (by push_cast; rw [← hone]; simp :
        ((TauCeti.characterDegree ℂ i + TauCeti.characterDegree ℂ j : ℕ) : ℂ) = ((0 : ℕ) : ℂ))
    omega
  refine ⟨j, fun C ↦ ?_⟩
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  have hx := congrFun hval x
  simp only [f, TauCeti.ClassFunction.invMap_apply, TauCeti.ClassFunction.ofCharacter_apply,
    TauCeti.character_irreducibleRepresentation] at hx
  rw [TauCeti.characterTable_apply, TauCeti.characterTable_apply,
    TauCeti.conj_irreducibleCharacter, hx]

private noncomputable def dualRow {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) : Fin (Nat.card (ConjClasses G)) :=
  (exists_dual_row (G := G) i).choose

private lemma characterTable_dualRow {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) (C : ConjClasses G) :
    TauCeti.characterTable ℂ G (dualRow i) C =
      (starRingEnd ℂ) (TauCeti.characterTable ℂ G i C) :=
  (exists_dual_row (G := G) i).choose_spec C

private lemma dualRow_involutive {G : Type*} [Group G] [Finite G] :
    Function.Involutive (dualRow (G := G)) := fun i ↦ by
  refine TauCeti.irreducibleCharacter_injective ℂ (funext fun x ↦ ?_)
  have h1 := characterTable_dualRow (dualRow i) (ConjClasses.mk x)
  rw [characterTable_dualRow i (ConjClasses.mk x), RingHomCompTriple.comp_apply,
    RingHom.id_apply] at h1
  simpa only [TauCeti.characterTable_apply] using h1

private lemma characterDegree_dualRow {G : Type*} [Group G] [Finite G]
    (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterDegree ℂ (dualRow i) = TauCeti.characterDegree ℂ i := by
  refine Nat.cast_injective (R := ℂ) ?_
  have h1 := characterTable_dualRow i (ConjClasses.mk 1)
  rwa [TauCeti.characterTable_one, TauCeti.characterTable_one, map_natCast] at h1

private lemma normalizedChar_dualRow {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) (i : Fin (Nat.card (ConjClasses G))) :
    TauCeti.characterTable ℂ G (dualRow i) C / (TauCeti.characterDegree ℂ (dualRow i) : ℂ) =
      (starRingEnd ℂ)
        (TauCeti.characterTable ℂ G i C / (TauCeti.characterDegree ℂ i : ℂ)) := by
  rw [map_div₀, characterTable_dualRow i C, characterDegree_dualRow i, map_natCast]

private lemma card_pos_im_le_nonrealPairCount {G : Type*} [Group G] [Finite G]
    (C : ConjClasses G) :
    (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
      0 < (TauCeti.characterTable ℂ G i C /
        (TauCeti.characterDegree ℂ i : ℂ)).im).card ≤ nonrealPairCount G := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite (ConjClasses G)
  let z : Fin (Nat.card (ConjClasses G)) → ℂ := fun i ↦
    TauCeti.characterTable ℂ G i C / (TauCeti.characterDegree ℂ i : ℂ)
  let Jpos := Finset.univ.filter fun i ↦ 0 < (z i).im
  let Jneg := Finset.univ.filter fun i ↦ (z i).im < 0
  let Jne := Finset.univ.filter fun i ↦ (z i).im ≠ 0
  have hbij : Jpos.card = Jneg.card :=
    Finset.card_bij (fun i _ ↦ dualRow i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [z]; rw [normalizedChar_dualRow, Complex.conj_im, Left.neg_neg_iff]
        exact (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ dualRow_involutive.injective h)
      (fun j hj ↦ ⟨dualRow j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [z]; rw [normalizedChar_dualRow, Complex.conj_im, Left.neg_pos_iff]
        exact (Finset.mem_filter.mp hj).2⟩, dualRow_involutive j⟩)
  have hunion : Jpos ∪ Jneg = Jne := by
    ext i; simp only [Jpos, Jneg, Jne, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim ne_of_gt ne_of_lt, fun h ↦ (lt_or_gt_of_ne h).symm⟩
  have htwo : 2 * Jpos.card = Jne.card := by
    have hdisj : Disjoint Jpos Jneg := Finset.disjoint_left.mpr fun i hp hn ↦
      not_lt_of_gt (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hn).2
    have hcu := Finset.card_union_of_disjoint hdisj; rw [hunion, ← hbij] at hcu; omega
  have hsub : Jne ⊆ Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦
      ¬ ∀ D : ConjClasses G,
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i D) = TauCeti.characterTable ℂ G i D := by
    intro i hi; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hall ↦ ?_⟩
    have him0 : (TauCeti.characterTable ℂ G i C).im = 0 := Complex.conj_eq_iff_im.mp (hall C)
    apply (Finset.mem_filter.mp hi).2
    dsimp only [z]; rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, him0, zero_div]
  have hreal_eq := TauCeti.card_realValued_eq_card_realClasses G
  have hm_rows : Nat.card (ConjClasses G) =
      Nat.card {i : Fin (Nat.card (ConjClasses G)) // ∀ D : ConjClasses G,
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i D) = TauCeti.characterTable ℂ G i D} +
      (Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦ ¬ ∀ D : ConjClasses G,
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i D) =
          TauCeti.characterTable ℂ G i D).card := by
    rw [Nat.card_eq_fintype_card (α := {i : Fin (Nat.card (ConjClasses G)) // _}),
      Fintype.card_subtype]
    simpa [Finset.card_fin] using (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (Nat.card (ConjClasses G)))))
      (p := fun i ↦ ∀ D : ConjClasses G,
        (starRingEnd ℂ) (TauCeti.characterTable ℂ G i D) = TauCeti.characterTable ℂ G i D)).symm
  have hm_cols : Nat.card (ConjClasses G) =
      Nat.card {D : ConjClasses G // TauCeti.IsRealClass D} + nonrealCount G := by
    rw [nonrealCount_def]; simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (ConjClasses G))) (p := TauCeti.IsRealClass)).symm
  have hcard_le := Finset.card_le_card hsub
  have hpair := two_mul_nonrealPairCount_eq_nonrealCount (G := G)
  dsimp only [Jpos, z] at htwo; omega

private noncomputable def nonrealTestPoly {m : ℕ} (z : Fin m → ℂ) (J : Finset (Fin m)) :
    Polynomial ℝ :=
  (∏ j ∈ J, ((Polynomial.X - Polynomial.C (z j).re) ^ 2 + Polynomial.C ((z j).im ^ 2))) *
    Polynomial.X ^ 2

private lemma nonrealTestPoly_natDegree_le {m : ℕ} (z : Fin m → ℂ) (J : Finset (Fin m)) :
    (nonrealTestPoly z J).natDegree ≤ 2 + 2 * J.card := by
  have hQ : (∏ j ∈ J, ((Polynomial.X - Polynomial.C (z j).re) ^ 2 +
      Polynomial.C ((z j).im ^ 2))).natDegree ≤ 2 * J.card := by
    refine (Polynomial.natDegree_prod_le J _).trans ?_
    have hs : ∑ j ∈ J, ((Polynomial.X - Polynomial.C (z j).re) ^ 2 +
        Polynomial.C ((z j).im ^ 2)).natDegree ≤ ∑ _j ∈ J, 2 :=
      Finset.sum_le_sum fun j _ ↦ (Polynomial.natDegree_add_le _ _).trans
        (max_le (Polynomial.natDegree_pow_le.trans (by simp)) (by simp))
    exact hs.trans_eq (by rw [Finset.sum_const, smul_eq_mul, mul_comm])
  have hX2 := Polynomial.natDegree_X_pow_le (R := ℝ) 2
  have hmul := Polynomial.natDegree_mul_le (q := Polynomial.X ^ 2)
    (p := ∏ j ∈ J, ((Polynomial.X - Polynomial.C (z j).re) ^ 2 + Polynomial.C ((z j).im ^ 2)))
  dsimp only [nonrealTestPoly]; omega

private lemma nonrealTestPoly_eval_nonneg {m : ℕ} (z : Fin m → ℂ) (J : Finset (Fin m)) (r : ℝ) :
    0 ≤ Polynomial.eval r (nonrealTestPoly z J) := by
  simp only [nonrealTestPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg r)

private lemma nonrealTestPoly_eval_one_pos {m : ℕ} (z : Fin m → ℂ)
    (J : Finset (Fin m)) (hJ : ∀ j ∈ J, 0 < (z j).im) :
    0 < Polynomial.eval 1 (nonrealTestPoly z J) := by
  simp only [nonrealTestPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    one_pow, mul_one, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_C]
  exact Finset.prod_pos fun j hj ↦ add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hJ j hj))

private lemma nonrealTestPoly_aeval_of_mem {m : ℕ} {z : Fin m → ℂ} {J : Finset (Fin m)}
    {w : ℂ} {j : Fin m} (hj : j ∈ J) (hre : w.re = (z j).re) (him : w.im ^ 2 = (z j).im ^ 2) :
    Polynomial.aeval w (nonrealTestPoly z J) = 0 := by
  simp only [nonrealTestPoly, map_mul, map_pow, Polynomial.aeval_X, map_prod, map_add, map_sub,
    Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  refine mul_eq_zero_of_left (Finset.prod_eq_zero hj ?_) _
  have hw : w - ((z j).re : ℂ) = (w.im : ℂ) * Complex.I := by
    rw [← hre]; nth_rw 1 [← Complex.re_add_im w]; ring
  have hc : ((w.im : ℂ) ^ 2) = (((z j).im : ℂ) ^ 2) := by exact_mod_cast him
  rw [hw, mul_pow, Complex.I_sq, hc]; ring

/-- For any element $g$ of a finite group $G$, $o_{\bullet}(g) \le 2\mu + 2$, where $\mu$ is
`nonrealPairCount G`. -/
theorem generalizedOrder_le_two_mul_nonrealPairCount_add_two {G : Type*} [Group G] [Finite G]
    (g : G) : Group.generalizedOrder g ≤ 2 * nonrealPairCount G + 2 := by
  classical
  by_cases hg1 : g = 1
  · subst hg1; simp
  let C := ConjClasses.mk g
  let z : Fin (Nat.card (ConjClasses G)) → ℂ := fun i ↦
    TauCeti.characterTable ℂ G i C / (TauCeti.characterDegree ℂ i : ℂ)
  have hz_σ : ∀ i, z (dualRow i) = (starRingEnd ℂ) (z i) := normalizedChar_dualRow C
  let J := Finset.univ.filter fun i : Fin (Nat.card (ConjClasses G)) ↦ 0 < (z i).im
  have hJ_le : J.card ≤ nonrealPairCount G := card_pos_im_le_nonrealPairCount C
  let P : Polynomial ℝ := nonrealTestPoly z J
  let N := 2 + 2 * J.card
  have hP_deg : P.natDegree ≤ N := nonrealTestPoly_natDegree_le z J
  have hcoeff0 : P.coeff 0 = 0 := by simp [P, nonrealTestPoly]
  have hcoeff1 : P.coeff 1 = 0 := by
    dsimp only [P, nonrealTestPoly]; rw [Polynomial.coeff_mul_X_pow']; simp
  have haeval_im : ∀ i, (z i).im ≠ 0 → Polynomial.aeval (z i) P = 0 := fun i him ↦ by
    rcases lt_or_gt_of_ne him with hneg | hpos
    · exact nonrealTestPoly_aeval_of_mem
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hz_σ, Complex.conj_im]; linarith⟩)
        (by rw [hz_σ, Complex.conj_re]) (by rw [hz_σ, Complex.conj_im]; ring)
    · exact nonrealTestPoly_aeval_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩) rfl rfl
  obtain ⟨i₀, hi₀⟩ := TauCeti.exists_irreducibleCharacter_eq_one ℂ G
  have hdeg_i₀ : TauCeti.characterDegree ℂ i₀ = 1 :=
    Nat.cast_injective (R := ℂ) (by rw [← TauCeti.irreducibleCharacter_one, hi₀, Nat.cast_one])
  have hz_i₀ : z i₀ = 1 := by
    dsimp only [z, C]; rw [TauCeti.characterTable_apply, hi₀, hdeg_i₀, Nat.cast_one, div_one]
  have hmoment : ∀ k : ℕ,
      ((Nat.card G : ℂ) / (Nat.card C.carrier : ℂ) ^ k) * (prodOneTupleCount C k : ℂ) =
        ∑ i : Fin (Nat.card (ConjClasses G)),
          (TauCeti.characterDegree ℂ i : ℂ) ^ 2 * z i ^ k := by
    intro k
    have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have hC : (Nat.card C.carrier : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ConjClasses.card_carrier_pos C).ne'
    rw [prodOneTupleCount_eq_sum_characterTable C k, ← mul_assoc,
      show (Nat.card G : ℂ) / (Nat.card C.carrier : ℂ) ^ k *
        ((Nat.card C.carrier : ℂ) ^ k / (Nat.card G : ℂ)) = 1 by field_simp, one_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdeg : (TauCeti.characterDegree ℂ i : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (TauCeti.characterDegree_pos ℂ i).ne'
    dsimp only [z]; set d := (TauCeti.characterDegree ℂ i : ℂ)
    rw [div_pow, div_eq_mul_inv, div_eq_mul_inv, mul_comm (d ^ 2), mul_assoc]
    congr 1; rw [← zpow_natCast d 2, ← zpow_natCast d k, ← zpow_neg, ← zpow_neg, ← zpow_add₀ hdeg]
    push_cast; congr 1; ring
  have hsum_eq :
      (∑ k ∈ Finset.range (N + 1), (P.coeff k : ℂ) *
        (((Nat.card G : ℂ) / (Nat.card C.carrier : ℂ) ^ k) * (prodOneTupleCount C k : ℂ))) =
      ((∑ i ∈ Finset.univ.filter (fun i ↦ (z i).im = 0),
        (TauCeti.characterDegree ℂ i : ℝ) ^ 2 * Polynomial.eval (z i).re P : ℝ) : ℂ) := by
    simp_rw [hmoment, Finset.mul_sum]; rw [Finset.sum_comm]
    have hrow : ∀ i, ∑ k ∈ Finset.range (N + 1),
          (P.coeff k : ℂ) * ((TauCeti.characterDegree ℂ i : ℂ) ^ 2 * z i ^ k) =
        (TauCeti.characterDegree ℂ i : ℂ) ^ 2 * Polynomial.aeval (z i) P := fun i ↦ by
      conv_rhs => rw [Polynomial.as_sum_range' P (N + 1) (Nat.lt_succ_of_le hP_deg)]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
      ring
    simp_rw [hrow]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ (z i).im = 0)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ (z i).im = 0),
        (TauCeti.characterDegree ℂ i : ℂ) ^ 2 * Polynomial.aeval (z i) P = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [haeval_im i (Finset.mem_filter.mp hi).2, mul_zero]
    rw [hzero, add_zero, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hz_r : z i = algebraMap ℝ ℂ (z i).re :=
      Complex.ext rfl (by simp [(Finset.mem_filter.mp hi).2])
    rw [hz_r, Polynomial.aeval_algebraMap_apply]; push_cast; rfl
  have hre_pos : 0 < ∑ i ∈ Finset.univ.filter (fun i ↦ (z i).im = 0),
      (TauCeti.characterDegree ℂ i : ℝ) ^ 2 * Polynomial.eval (z i).re P := by
    refine Finset.sum_pos'
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (nonrealTestPoly_eval_nonneg z J _))
      ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz_i₀]⟩, ?_⟩
    rw [hdeg_i₀, hz_i₀, Complex.one_re]
    simpa using nonrealTestPoly_eval_one_pos z J fun j hj ↦ (Finset.mem_filter.mp hj).2
  have hlhs_real :
      (∑ k ∈ Finset.range (N + 1), P.coeff k *
        ((Nat.card G : ℝ) / (Nat.card C.carrier : ℝ) ^ k * (prodOneTupleCount C k : ℝ))) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ (z i).im = 0),
        (TauCeti.characterDegree ℂ i : ℝ) ^ 2 * Polynomial.eval (z i).re P :=
    Complex.ofReal_injective (by rw [← hsum_eq, Complex.ofReal_sum]; push_cast; rfl)
  rw [← hlhs_real] at hre_pos
  have hex : ∃ k ∈ Finset.range (N + 1), 2 ≤ k ∧ prodOneTupleCount C k ≠ 0 := by
    by_contra! hall
    have hvanish : ∑ k ∈ Finset.range (N + 1), P.coeff k *
        ((Nat.card G : ℝ) / (Nat.card C.carrier : ℝ) ^ k * (prodOneTupleCount C k : ℝ)) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
        · simp [hcoeff0]
        · simp [hcoeff1]
        · simp [hall k hk hk2]
    linarith
  obtain ⟨k, hk_range, hk2, hk_ne⟩ := hex
  rw [Finset.mem_range] at hk_range
  have hle_k : Group.generalizedOrder g ≤ k :=
    (isLeast_prodOneTupleCount_pos_generalizedOrder (ConjClasses.mem_carrier_mk : g ∈ C.carrier)).2
      ⟨by omega, Nat.pos_of_ne_zero hk_ne⟩
  dsimp only [N] at hk_range; omega

/-- For any element $g$ of a finite group $G$, $o_{\bullet}(g)$ is at most the number of non-real
conjugacy classes of $G$ plus $2$. -/
theorem generalizedOrder_le_nonrealCount_add_two {G : Type*} [Group G] [Finite G] (g : G) :
    Group.generalizedOrder g ≤ nonrealCount G + 2 := by
  rw [← two_mul_nonrealPairCount_eq_nonrealCount]
  exact generalizedOrder_le_two_mul_nonrealPairCount_add_two g

end NonrealClassBound

section CoreFreeBound

private lemma self_le_two_pow_sub_one {c : ℕ} (hc : 1 ≤ c) : c ≤ 2 ^ (c - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hc; simp only [Nat.add_sub_cancel]
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 := ih (by omega); have h2 : 1 ≤ 2 ^ d := Nat.one_le_two_pow; rw [pow_succ]; omega

private lemma multiset_prod_le_two_pow_sum_sub_card {L : Multiset ℕ} (hL : ∀ c ∈ L, 1 ≤ c) :
    L.card ≤ L.sum ∧ L.prod ≤ 2 ^ (L.sum - L.card) := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a L ih =>
    have ha := hL a (Multiset.mem_cons_self a L)
    obtain ⟨hcard, hprod⟩ := ih fun c hc ↦ hL c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.card_cons, Multiset.sum_cons, Multiset.prod_cons]
    refine ⟨by omega, ?_⟩
    have hsub : a + L.sum - (L.card + 1) = (a - 1) + (L.sum - L.card) := by omega
    rw [hsub, pow_add]; exact Nat.mul_le_mul (self_le_two_pow_sub_one ha) hprod

/-- Every permutation $\sigma$ of a finite type $\Omega$ satisfies
$o(\sigma) \le 2^{|\Omega| - 1}$. -/
theorem perm_orderOf_le_two_pow_natCard_sub_one {Ω : Type*} [Finite Ω]
    (σ : Equiv.Perm Ω) : orderOf σ ≤ 2 ^ (Nat.card Ω - 1) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  rw [Nat.card_eq_fintype_card]
  by_cases hσ : σ = 1
  · rw [hσ, orderOf_one]; exact Nat.one_le_two_pow
  · have hmem2 : ∀ c ∈ σ.cycleType, 2 ≤ c := fun _ hc ↦ Equiv.Perm.two_le_of_mem_cycleType hc
    have hprod_pos : 0 < σ.cycleType.prod := Nat.pos_of_ne_zero fun h0 ↦
      absurd (hmem2 0 (Multiset.prod_eq_zero_iff.mp h0)) (by omega)
    have hlcm_le : orderOf σ ≤ σ.cycleType.prod := by
      rw [← Equiv.Perm.lcm_cycleType σ]
      exact Nat.le_of_dvd hprod_pos (Multiset.lcm_dvd.mpr fun c hc ↦ Multiset.dvd_prod hc)
    have hcard_pos : 1 ≤ σ.cycleType.card :=
      Multiset.card_pos.mpr (mt Equiv.Perm.cycleType_eq_zero.mp hσ)
    obtain ⟨_, hprod_le⟩ := multiset_prod_le_two_pow_sum_sub_card (L := σ.cycleType)
      fun c hc ↦ (hmem2 c hc).trans' (by omega)
    have hsum_le : σ.cycleType.sum ≤ Fintype.card Ω := Equiv.Perm.sum_cycleType_le σ
    have hexp_le : σ.cycleType.sum - σ.cycleType.card ≤ Fintype.card Ω - 1 := by omega
    exact hlcm_le.trans (hprod_le.trans (Nat.pow_le_pow_right Nat.zero_lt_two hexp_le))

/-- If $H$ is a core-free subgroup of a finite group $G$, then
$\exp_{\bullet}(G) \le 2^{[G : H] - 1}$. -/
theorem genExponent_le_two_pow_index_sub_one_of_normalCore_eq_bot {G : Type*} [Group G]
    [Finite G] {H : Subgroup G} (hcore : H.normalCore = ⊥) :
    Group.genExponent G ≤ 2 ^ (H.index - 1) := by
  rw [Group.genExponent_le_iff_of_finite Nat.one_le_two_pow]
  intro g
  have hinj : Function.Injective (MulAction.toPermHom G (G ⧸ H)) := fun x y hxy ↦ by
    have hker : x⁻¹ * y ∈ (MulAction.toPermHom G (G ⧸ H)).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hxy, inv_mul_cancel]
    rwa [← H.normalCore_eq_ker, hcore, Subgroup.mem_bot, inv_mul_eq_one] at hker
  calc
    Group.generalizedOrder g ≤ orderOf g :=
      Group.generalizedOrder_le_orderOf (isOfFinOrder_of_finite g)
    _ = orderOf (MulAction.toPermHom G (G ⧸ H) g) := (orderOf_injective _ hinj g).symm
    _ ≤ 2 ^ (Nat.card (G ⧸ H) - 1) := perm_orderOf_le_two_pow_natCard_sub_one _
    _ = 2 ^ (H.index - 1) := by rw [H.index_eq_card]

end CoreFreeBound

end Papers.arxiv_2302_09589
