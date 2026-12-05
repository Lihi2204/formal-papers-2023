module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Igor S. Sergeev, "An explicit finite $B_k$-sequence", arXiv:2304.03988 (2023-04-08 preprint),
https://arxiv.org/abs/2304.03988. Original paper copyright (c) 2023 Igor S. Sergeev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical definitions, statements, and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.HigherSidon
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Bose–Chowla, Bose, and Alekseev–Ruzsa Modular $B_k$- and Sidon Constructions

This module formalizes three classical explicit constructions of dense modular Sidon sets and
$B_k$-sequences recalled in the History section of Igor S. Sergeev,
*An explicit finite $B_k$-sequence* (`arXiv:2304.03988v1`, 2023-04-08 preprint), on genuine
finite-field and modular-arithmetic carriers:

1. **Bose–Chowla (1962) construction $D[q, k]$** and its $k = 2$ specialization (**Bose 1942**):
   for a finite field `F` ($|F| = q$), a degree-$k$ extension `E / F` ($k \ge 2$), and a primitive
   element `x : Eˣ`, the discrete logarithms `d` with $x^d = x + \alpha$ ($1 \le d < q^k - 1$,
   $\alpha \in F$) form a $q$-element additive $B_k[1]$-set in $\mathbb{Z}/(q^k - 1)\mathbb{Z}$.
2. **Alekseev (1981) / Ruzsa (1993) Sidon sequence**: for a prime `p` and a primitive root
   `g : (ZMod p)ˣ`, the CRT image of $\{(g^j \bmod p, j) : 0 \le j < p - 1\}$ forms a
   $(p - 1)$-element additive Sidon set in $\mathbb{Z}/(p^2 - p)\mathbb{Z}$.

## Main declarations

* `boseChowlaExp`, `boseChowlaExp_lt_card`, `boseChowlaExp_spec`, `boseChowlaExp_eq_of`,
  `boseChowlaExp_injective`, `boseChowlaExp_zmod_injective`, `boseChowlaFinset`,
  `boseChowlaFinset_def`, `mem_boseChowlaFinset_iff`, `card_boseChowlaFinset`,
  `isAddSidonOfOrder_boseChowlaFinset`, `exists_boseChowla_sidonOfOrder`,
  `exists_boseChowla_sidonOfOrder_of_isPrimePow`:
  Bose–Chowla $B_k[1]$-set $D[q, k]$ of size $q$ in $\mathbb{Z}/(|E| - 1)\mathbb{Z}$ and
  general existence in $\mathbb{Z}/(q^k - 1)\mathbb{Z}$ for finite fields and prime powers.
* `isAddSidon_boseChowlaFinset`, `bose_sidon_of_boseChowla`, `exists_bose_sidon`,
  `exists_bose_sidon_of_isPrimePow`, `boseChowla_gf2_gf4`:
  Bose's $k = 2$ affine Sidon specialization in $\mathbb{Z}/(q^2 - 1)\mathbb{Z}$ and concrete
  `GF(2) ⊂ GF(4)` witness.
* `alekseevRuzsaEquiv`, `alekseevRuzsaEquiv_apply`, `alekseevRuzsaFinset`,
  `alekseevRuzsaFinset_def`, `mem_alekseevRuzsaFinset_iff`, `card_alekseevRuzsaFinset`,
  `isAddSidon_alekseevRuzsaFinset`, `isAddSidonOfOrder_alekseevRuzsaFinset`,
  `exists_alekseevRuzsa_sidon`, `alekseevRuzsa_prime_five`:
  Alekseev–Ruzsa Sidon construction of size $p - 1$ in $\mathbb{Z}/(p^2 - p)\mathbb{Z}$.

## Source correspondence

Covers Bose–Chowla (1962), Bose (1942), and Alekseev (1981) / Ruzsa (1993) in the **History**
section of `main.tex` (`arXiv:2304.03988v1`).
-/

public section

namespace Papers.arxiv_2304_03988

open Finset Polynomial

/-! ### Private Helpers for Modular Powers and Finite-Field Generators -/

section Helpers

private lemma units_orderOf_eq_card_sub_one {E : Type*} [Field E] [Fintype E] {x : Eˣ}
    (hx : Subgroup.zpowers x = ⊤) : orderOf x = Fintype.card E - 1 := by
  classical
  rw [orderOf_eq_card_of_forall_mem_zpowers (fun u ↦ hx ▸ Subgroup.mem_top u),
    Nat.card_eq_fintype_card, Fintype.card_units]

private lemma coe_pow_eq_of_zmod_eq {E : Type*} [Field E] [Fintype E] (x : Eˣ)
    {a b : ℕ} (h : (a : ZMod (Fintype.card E - 1)) = (b : ZMod (Fintype.card E - 1))) :
    (x : E) ^ a = (x : E) ^ b := by
  classical
  have hmod : a ≡ b [MOD (Fintype.card E - 1)] := (ZMod.natCast_eq_natCast_iff a b _).mp h
  have hxpow : x ^ (Fintype.card E - 1) = 1 := Fintype.card_units E ▸ pow_card_eq_one
  have hpow (n : ℕ) : x ^ n = x ^ (n % (Fintype.card E - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod n (Fintype.card E - 1)]
    rw [pow_add, pow_mul, hxpow, one_pow, one_mul]
  have hxab : x ^ a = x ^ b := by rw [hpow a, hpow b, hmod]
  simpa only [Units.val_pow_eq_pow_val] using congrArg Units.val hxab

private lemma pow_multiset_sum {M : Type*} [CommMonoid M] (a : M) (s : Multiset ℕ) :
    a ^ s.sum = (s.map (fun d ↦ a ^ d)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d s ih => simp [pow_add, ih]

private lemma adjoin_simple_eq_top_of_zpowers {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {x : Eˣ} (hx : Subgroup.zpowers x = ⊤) :
    IntermediateField.adjoin F {(x : E)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  rcases eq_or_ne y 0 with rfl | hy
  · exact zero_mem _
  · obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (hx ▸ Subgroup.mem_top (Units.mk0 y hy))
    rw [← show (x : E) ^ n = y by simpa using congrArg Units.val hn]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self F (x : E)) n

private lemma minpoly_natDegree_eq_finrank_of_zpowers {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {x : Eˣ} (hx : Subgroup.zpowers x = ⊤) :
    (minpoly F (x : E)).natDegree = Module.finrank F E := by
  have hint : IsIntegral F (x : E) := Algebra.IsIntegral.isIntegral (x : E)
  rw [← IntermediateField.adjoin.finrank hint, adjoin_simple_eq_top_of_zpowers hx,
    IntermediateField.finrank_top']

private lemma coe_notMem_range_of_zpowers {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {x : Eˣ} (hk : 2 ≤ Module.finrank F E) (hx : Subgroup.zpowers x = ⊤) :
    (x : E) ∉ Set.range (algebraMap F E) := by
  have hint : IsIntegral F (x : E) := Algebra.IsIntegral.isIntegral (x : E)
  have hdeg : 2 ≤ (minpoly F (x : E)).natDegree := by
    rw [minpoly_natDegree_eq_finrank_of_zpowers hx]
    exact hk
  exact fun hmem ↦ (minpoly.two_le_natDegree_iff hint).mp hdeg (RingHom.mem_range.mpr hmem)

private lemma isAddSidonOfOrder_map_addEquiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (e : A ≃+ B) {S : Finset A} {h g : ℕ} (hS : Set.IsAddSidonOfOrder (S : Set A) h g) :
    Set.IsAddSidonOfOrder ((S.map e.toEquiv.toEmbedding : Finset B) : Set B) h g := by
  classical
  have hinj : Function.Injective (Sym.map e.symm : Sym B h → Sym A h) := by
    intro m₁ m₂ hm
    have hid (m : Sym B h) : (m.map e.symm).map e = m := by
      rw [Sym.map_map]
      exact (Sym.map_congr fun b _ ↦ e.apply_symm_apply b).trans (Sym.map_id' m)
    rw [← hid m₁, ← hid m₂, hm]
  intro p F hF
  rw [← Finset.card_image_of_injective F hinj]
  refine hS (e.symm p) (F.image (Sym.map e.symm)) fun m' hm' ↦ ?_
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Sym.mem_map.mp ha
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp ((hF m hm).1 b hb))
    simpa using ha₀
  · rw [Sym.coe_map, ← AddEquiv.coe_toAddMonoidHom, ← map_multiset_sum]
    exact congrArg (e.symm : B →+ A) (hF m hm).2

private lemma isAddSidon_map_addEquiv {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (e : A ≃+ B) {S : Finset A} (hS : Set.IsAddSidon (S : Set A)) :
    Set.IsAddSidon ((S.map e.toEquiv.toEmbedding : Finset B) : Set B) :=
  Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp
    (isAddSidonOfOrder_map_addEquiv e (Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mpr hS))

end Helpers

/-! ### Bose–Chowla (1962) Construction $D[q, k]$ and Bose (1942) Specialization -/

section BoseChowla

variable (F E : Type*) [Field F] [Field E] [Fintype E] [Algebra F E]

/-- The Bose–Chowla discrete logarithm `d` associated to `α : F` with respect to a primitive
element `x : Eˣ`, chosen as the least `1 ≤ d < Fintype.card E - 1` satisfying
`(x : E) ^ d = (x : E) + algebraMap F E α` (defaulting to `0` if no such `d` exists). -/
noncomputable def boseChowlaExp (x : Eˣ) (α : F) : ℕ := by
  classical
  exact if h : ∃ d : ℕ, 1 ≤ d ∧ d < Fintype.card E - 1 ∧
      (x : E) ^ d = (x : E) + algebraMap F E α
    then Nat.find h else 0

variable {F E}

private lemma exists_boseChowlaExp {x : Eˣ} (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) (α : F) :
    ∃ d : ℕ, 1 ≤ d ∧ d < Fintype.card E - 1 ∧ (x : E) ^ d = (x : E) + algebraMap F E α := by
  have hx_not_mem := coe_notMem_range_of_zpowers hk hx
  have hne0 : (x : E) + algebraMap F E α ≠ 0 := fun h0 ↦
    hx_not_mem ⟨-α, by rw [map_neg]; exact (eq_neg_iff_add_eq_zero.mpr h0).symm⟩
  have hne1 : (x : E) + algebraMap F E α ≠ 1 := fun h1 ↦
    hx_not_mem ⟨1 - α, by rw [map_sub, map_one]; exact (eq_sub_iff_add_eq.mpr h1).symm⟩
  let u : Eˣ := Units.mk0 ((x : E) + algebraMap F E α) hne0
  obtain ⟨k, hk_pow⟩ := mem_powers_iff_mem_zpowers.mpr (hx ▸ Subgroup.mem_top u)
  let d : ℕ := k % orderOf x
  have hd_lt : d < Fintype.card E - 1 :=
    units_orderOf_eq_card_sub_one hx ▸ Nat.mod_lt k (orderOf_pos x)
  have hd_pow : (x : E) ^ d = (x : E) + algebraMap F E α := by
    dsimp only [d]
    rw [← Units.val_pow_eq_pow_val, pow_mod_orderOf]
    exact congrArg Units.val hk_pow
  have hd_ne0 : d ≠ 0 := fun hd0 ↦ hne1 (by simpa [hd0] using hd_pow.symm)
  exact ⟨d, Nat.pos_of_ne_zero hd_ne0, hd_lt, hd_pow⟩

/-- Unconditional upper bound `boseChowlaExp F E x α < Fintype.card E - 1`. -/
theorem boseChowlaExp_lt_card (x : Eˣ) (α : F) :
    boseChowlaExp F E x α < Fintype.card E - 1 := by
  classical
  dsimp only [boseChowlaExp]
  split_ifs with h
  · exact (Nat.find_spec h).2.1
  · exact Nat.sub_pos_of_lt Fintype.one_lt_card

/-- Defining specification of `boseChowlaExp`: when `2 ≤ Module.finrank F E` and
`Subgroup.zpowers x = ⊤`, `d = boseChowlaExp F E x α` satisfies `1 ≤ d < Fintype.card E - 1` and
`(x : E) ^ d = (x : E) + algebraMap F E α`. -/
theorem boseChowlaExp_spec {x : Eˣ} (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) (α : F) :
    1 ≤ boseChowlaExp F E x α ∧ boseChowlaExp F E x α < Fintype.card E - 1 ∧
      (x : E) ^ boseChowlaExp F E x α = (x : E) + algebraMap F E α := by
  classical
  have hex := exists_boseChowlaExp hk hx α
  dsimp only [boseChowlaExp]
  split_ifs
  exact Nat.find_spec ‹_›

/-- Uniqueness characterization of `boseChowlaExp`: any `d < Fintype.card E - 1` with
`(x : E) ^ d = (x : E) + algebraMap F E α` equals `boseChowlaExp F E x α`. -/
theorem boseChowlaExp_eq_of {x : Eˣ} (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) {α : F} {d : ℕ} (hd_lt : d < Fintype.card E - 1)
    (hd_pow : (x : E) ^ d = (x : E) + algebraMap F E α) :
    boseChowlaExp F E x α = d := by
  have hspec := boseChowlaExp_spec hk hx α
  have hpow : x ^ boseChowlaExp F E x α = x ^ d :=
    Units.val_injective (by simpa only [Units.val_pow_eq_pow_val] using hspec.2.2.trans hd_pow.symm)
  rw [pow_inj_mod, units_orderOf_eq_card_sub_one hx, Nat.mod_eq_of_lt hspec.2.1,
    Nat.mod_eq_of_lt hd_lt] at hpow
  exact hpow

/-- Injectivity of `boseChowlaExp F E x` on `F` when `2 ≤ Module.finrank F E` and
`Subgroup.zpowers x = ⊤`. -/
theorem boseChowlaExp_injective {x : Eˣ} (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) :
    Function.Injective (boseChowlaExp F E x) := by
  intro α β h
  have hα := (boseChowlaExp_spec hk hx α).2.2
  rw [h] at hα
  exact (algebraMap F E).injective
    (add_left_cancel (hα.symm.trans (boseChowlaExp_spec hk hx β).2.2))

/-- Injectivity of the modular Bose–Chowla exponent map into `ZMod (Fintype.card E - 1)`. -/
theorem boseChowlaExp_zmod_injective {x : Eˣ} (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) :
    Function.Injective fun α : F ↦ (boseChowlaExp F E x α : ZMod (Fintype.card E - 1)) := by
  intro α β h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (boseChowlaExp_lt_card x α),
    ZMod.val_natCast_of_lt (boseChowlaExp_lt_card x β)] at hv
  exact boseChowlaExp_injective hk hx hv

end BoseChowla

section BoseChowlaFinset

variable (F E : Type*) [Field F] [Field E] [Fintype F] [Fintype E] [Algebra F E]

/-- The Bose–Chowla (1962) set `D[q, k]` in `ZMod (Fintype.card E - 1)` associated to a finite
field extension `E / F` and a primitive element `x : Eˣ`. -/
noncomputable def boseChowlaFinset (x : Eˣ) : Finset (ZMod (Fintype.card E - 1)) :=
  Finset.univ.image fun α : F ↦ (boseChowlaExp F E x α : ZMod (Fintype.card E - 1))

/-- Definitional equality unfolding `boseChowlaFinset`. -/
theorem boseChowlaFinset_def (x : Eˣ) :
    boseChowlaFinset F E x =
      Finset.univ.image fun α : F ↦ (boseChowlaExp F E x α : ZMod (Fintype.card E - 1)) := by
  unfold boseChowlaFinset
  rfl

variable {F E}

/-- Membership characterization for `boseChowlaFinset`. -/
@[simp, grind =]
theorem mem_boseChowlaFinset_iff (x : Eˣ) (d : ZMod (Fintype.card E - 1)) :
    d ∈ boseChowlaFinset F E x ↔
      ∃ α : F, (boseChowlaExp F E x α : ZMod (Fintype.card E - 1)) = d := by
  simp [boseChowlaFinset_def]

/-- The Bose–Chowla set `D[q, k]` has cardinality `Fintype.card F`. -/
theorem card_boseChowlaFinset (x : Eˣ) (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) :
    (boseChowlaFinset F E x).card = Fintype.card F := by
  rw [boseChowlaFinset_def, Finset.card_image_of_injective _ (boseChowlaExp_zmod_injective hk hx),
    Finset.card_univ]

/-- **Bose–Chowla (1962) theorem**: for any degree-`k` extension `E / F` of finite fields with
`2 ≤ k` and any primitive element `x : Eˣ`, `boseChowlaFinset F E x` is an additive
$B_k[1]$-sequence in `ZMod (Fintype.card E - 1)`. -/
theorem isAddSidonOfOrder_boseChowlaFinset (x : Eˣ) (hk : 2 ≤ Module.finrank F E)
    (hx : Subgroup.zpowers x = ⊤) :
    Set.IsAddSidonOfOrder
      (boseChowlaFinset F E x : Set (ZMod (Fintype.card E - 1))) (Module.finrank F E) 1 := by
  classical
  set k := Module.finrank F E
  set N := Fintype.card E - 1
  intro p F' hF'
  refine Finset.card_le_one.mpr fun m₁ hm₁ m₂ hm₂ ↦ ?_
  let inv : ZMod N → F := fun z ↦
    if hz : ∃ α : F, (boseChowlaExp F E x α : ZMod N) = z then hz.choose else 0
  have hinv : ∀ z ∈ boseChowlaFinset F E x, (boseChowlaExp F E x (inv z) : ZMod N) = z := by
    intro z hz
    have hex : ∃ α : F, (boseChowlaExp F E x α : ZMod N) = z := (mem_boseChowlaFinset_iff x z).mp hz
    dsimp only [inv]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hs_map (m : Sym (ZMod N) k) (hm : m ∈ F') :
      (m.map inv).map (fun α ↦ (boseChowlaExp F E x α : ZMod N)) = m := by
    rw [Sym.map_map]
    exact (Sym.map_congr fun z hz ↦ hinv z (Finset.mem_coe.mp ((hF' m hm).1 z hz))).trans
      (Sym.map_id' m)
  let s₁ : Sym F k := m₁.map inv
  let s₂ : Sym F k := m₂.map inv
  have hsum_m (m : Sym (ZMod N) k) (hm : m ∈ F') :
      ((((m.map inv : Sym F k) : Multiset F).map (boseChowlaExp F E x)).sum : ZMod N) = p := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    simpa only [Function.comp_def, ← Sym.coe_map, hs_map m hm] using (hF' m hm).2
  have hpow_sum :
      (x : E) ^ ((s₁ : Multiset F).map (boseChowlaExp F E x)).sum =
        (x : E) ^ ((s₂ : Multiset F).map (boseChowlaExp F E x)).sum :=
    coe_pow_eq_of_zmod_eq x ((hsum_m m₁ hm₁).trans (hsum_m m₂ hm₂).symm)
  have hprod_eval (s : Sym F k) :
      (x : E) ^ ((s : Multiset F).map (boseChowlaExp F E x)).sum =
        ((s : Multiset F).map fun α ↦ (x : E) + algebraMap F E α).prod := by
    rw [pow_multiset_sum, Multiset.map_map]
    exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ (boseChowlaExp_spec hk hx α).2.2)
  have hprod_eq :
      ((s₁ : Multiset F).map fun α ↦ (x : E) + algebraMap F E α).prod =
        ((s₂ : Multiset F).map fun α ↦ (x : E) + algebraMap F E α).prod := by
    rw [← hprod_eval s₁, ← hprod_eval s₂, hpow_sum]
  let P₁ : F[X] := ((s₁ : Multiset F).map fun α ↦ X + C α).prod
  let P₂ : F[X] := ((s₂ : Multiset F).map fun α ↦ X + C α).prod
  have hP_monic (s : Sym F k) : ((s : Multiset F).map fun α ↦ X + C α).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun α _ ↦ monic_X_add_C α
  have hP_natDeg (s : Sym F k) : ((s : Multiset F).map fun α ↦ X + C α).prod.natDegree = k := by
    rw [natDegree_multiset_prod_of_monic _ (fun f hf ↦ by
      obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hf
      exact monic_X_add_C α), Multiset.map_map]
    simp
  have haeval_sub : Polynomial.aeval (x : E) (P₁ - P₂) = 0 := by
    have haeval_s (s : Sym F k) :
        Polynomial.aeval (x : E) ((s : Multiset F).map fun α ↦ X + C α).prod =
          ((s : Multiset F).map fun α ↦ (x : E) + algebraMap F E α).prod := by
      rw [map_multiset_prod, Multiset.map_map]
      simp
    rw [map_sub, haeval_s s₁, haeval_s s₂, hprod_eq, sub_self]
  have hP_eq : P₁ = P₂ := by
    by_contra hne
    have hdeg_lt : (P₁ - P₂).degree < (k : WithBot ℕ) := by
      have hdeg1 : P₁.degree = k := by rw [degree_eq_natDegree (hP_monic s₁).ne_zero, hP_natDeg s₁]
      have hdeg2 : P₂.degree = k := by rw [degree_eq_natDegree (hP_monic s₂).ne_zero, hP_natDeg s₂]
      have hlc : P₁.leadingCoeff = P₂.leadingCoeff :=
        (hP_monic s₁).leadingCoeff.trans (hP_monic s₂).leadingCoeff.symm
      simpa only [hdeg1] using degree_sub_lt_left (hdeg1.trans hdeg2.symm) (hP_monic s₁).ne_zero hlc
    have hmin_le := minpoly.degree_le_of_ne_zero F (x : E) (sub_ne_zero.mpr hne) haeval_sub
    have hmin_deg : (minpoly F (x : E)).degree = k := by
      rw [degree_eq_natDegree (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (x : E))),
        minpoly_natDegree_eq_finrank_of_zpowers hx]
    exact (lt_of_le_of_lt (hmin_deg ▸ hmin_le) hdeg_lt).false
  have hroots : (s₁ : Multiset F).map Neg.neg = (s₂ : Multiset F).map Neg.neg := by
    have hP_sub (s : Sym F k) :
        ((s : Multiset F).map fun α ↦ X + C α).prod =
          (((s : Multiset F).map Neg.neg).map fun β ↦ X - C β).prod := by
      rw [Multiset.map_map]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun α _ ↦ by simp [sub_eq_add_neg])
    simpa only [P₁, P₂, hP_sub, roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hP_eq
  have hs_eq : s₁ = s₂ := Sym.coe_injective (Multiset.map_injective neg_injective hroots)
  rw [← hs_map m₁ hm₁, ← hs_map m₂ hm₂, ← show s₁ = m₁.map inv from rfl,
    ← show s₂ = m₂.map inv from rfl, hs_eq]

/-- **Bose (1942) specialization ($k = 2$)**: when `Module.finrank F E = 2` and
`Subgroup.zpowers x = ⊤`, `boseChowlaFinset F E x` is an additive Sidon set in
`ZMod (Fintype.card E - 1)`. -/
theorem isAddSidon_boseChowlaFinset (x : Eˣ) (hk : Module.finrank F E = 2)
    (hx : Subgroup.zpowers x = ⊤) :
    Set.IsAddSidon (boseChowlaFinset F E x : Set (ZMod (Fintype.card E - 1))) := by
  have horder := isAddSidonOfOrder_boseChowlaFinset x (le_of_eq hk.symm) hx
  rwa [hk, Set.isAddSidonOfOrder_two_one_iff_isAddSidon] at horder

end BoseChowlaFinset

/-- **Existence of Bose–Chowla (1962) $B_k[1]$-sets**: for every finite field `F` and integer
`2 ≤ k`, there exists an additive $B_k[1]$-set in `ZMod (Fintype.card F ^ k - 1)` of cardinality
`Fintype.card F`. -/
theorem exists_boseChowla_sidonOfOrder (F : Type*) [Field F] [Fintype F] {k : ℕ} (hk : 2 ≤ k) :
    ∃ A : Finset (ZMod (Fintype.card F ^ k - 1)),
      A.card = Fintype.card F ∧
        Set.IsAddSidonOfOrder (A : Set (ZMod (Fintype.card F ^ k - 1))) k 1 := by
  obtain ⟨p, _⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hk_ne : NeZero k := ⟨by omega⟩
  let E := FiniteField.Extension F p k
  have hfin : Fintype E := Fintype.ofFinite E
  have hrank : Module.finrank F E = k := FiniteField.finrank_extension F p k
  obtain ⟨x, hx_gen⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hx : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx_gen y
  have hcard : Fintype.card E - 1 = Fintype.card F ^ k - 1 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hrank]
  let e : ZMod (Fintype.card E - 1) ≃+ ZMod (Fintype.card F ^ k - 1) :=
    (ZMod.ringEquivCongr hcard).toAddEquiv
  refine ⟨(boseChowlaFinset F E x).map e.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, card_boseChowlaFinset x (le_trans hk (le_of_eq hrank.symm)) hx]
  · have hsidon := isAddSidonOfOrder_boseChowlaFinset x (le_trans hk (le_of_eq hrank.symm)) hx
    rw [hrank] at hsidon
    exact isAddSidonOfOrder_map_addEquiv e hsidon

/-- **Existence of Bose–Chowla (1962) $B_k[1]$-sets for prime powers**: for every prime power `q`
and integer `2 ≤ k`, there exists an additive $B_k[1]$-set in `ZMod (q ^ k - 1)` of cardinality
`q`. -/
theorem exists_boseChowla_sidonOfOrder_of_isPrimePow {q k : ℕ} (hq : IsPrimePow q)
    (hk : 2 ≤ k) :
    ∃ A : Finset (ZMod (q ^ k - 1)),
      A.card = q ∧ Set.IsAddSidonOfOrder (A : Set (ZMod (q ^ k - 1))) k 1 := by
  obtain ⟨p, m, hp, hm, hpm⟩ := (isPrimePow_def q).mp hq
  have hp_prime : Fact p.Prime := ⟨Nat.prime_iff.mpr hp⟩
  let F := GaloisField p m
  have hfin : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p m hm.ne', hpm]
  obtain ⟨A, hA_card, hA_sidon⟩ := exists_boseChowla_sidonOfOrder F hk
  have hmod : Fintype.card F ^ k - 1 = q ^ k - 1 := by rw [hcard]
  let e : ZMod (Fintype.card F ^ k - 1) ≃+ ZMod (q ^ k - 1) :=
    (ZMod.ringEquivCongr hmod).toAddEquiv
  refine ⟨A.map e.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, hA_card, hcard]
  · exact isAddSidonOfOrder_map_addEquiv e hA_sidon

section Bose1942

/-- **Bose (1942) theorem**: from a degree-$2$ extension `E / F` of finite fields and a primitive
element `x : Eˣ`, there exists an additive Sidon set in `ZMod (Fintype.card F ^ 2 - 1)` of
cardinality `Fintype.card F`. -/
theorem bose_sidon_of_boseChowla {F E : Type*} [Field F] [Field E] [Fintype F] [Algebra F E]
    (x : Eˣ) (hk : Module.finrank F E = 2) (hx : Subgroup.zpowers x = ⊤) :
    ∃ A : Finset (ZMod (Fintype.card F ^ 2 - 1)),
      A.card = Fintype.card F ∧ Set.IsAddSidon (A : Set (ZMod (Fintype.card F ^ 2 - 1))) := by
  have hfin_mod : Module.Finite F E := Module.finite_of_finrank_eq_succ hk
  have hfin_E : Finite E := Module.finite_of_finite F
  let _ : Fintype E := Fintype.ofFinite E
  have hcard : Fintype.card E - 1 = Fintype.card F ^ 2 - 1 := by
    rw [Module.card_eq_pow_finrank (K := F) (V := E), hk]
  let e : ZMod (Fintype.card E - 1) ≃+ ZMod (Fintype.card F ^ 2 - 1) :=
    (ZMod.ringEquivCongr hcard).toAddEquiv
  refine ⟨(boseChowlaFinset F E x).map e.toEquiv.toEmbedding, ?_, ?_⟩
  · rw [Finset.card_map, card_boseChowlaFinset x (le_of_eq hk.symm) hx]
  · exact isAddSidon_map_addEquiv e (isAddSidon_boseChowlaFinset x hk hx)

/-- **Existence of Bose (1942) Sidon sets**: every finite field `F` admits an additive Sidon set
in `ZMod (Fintype.card F ^ 2 - 1)` of cardinality `Fintype.card F`. -/
theorem exists_bose_sidon (F : Type*) [Field F] [Fintype F] :
    ∃ A : Finset (ZMod (Fintype.card F ^ 2 - 1)),
      A.card = Fintype.card F ∧ Set.IsAddSidon (A : Set (ZMod (Fintype.card F ^ 2 - 1))) := by
  obtain ⟨p, _⟩ := CharP.exists F
  have hp_prime : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let E := FiniteField.Extension F p 2
  have hfin : Fintype E := Fintype.ofFinite E
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := Eˣ)
  exact bose_sidon_of_boseChowla (F := F) (E := E) x
    (FiniteField.finrank_extension F p 2) (eq_top_iff.mpr fun y _ ↦ hx y)

/-- **Existence of Bose (1942) Sidon sets for prime powers**: every prime power `q` admits an
additive Sidon set in `ZMod (q ^ 2 - 1)` of cardinality `q`. -/
theorem exists_bose_sidon_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) :
    ∃ A : Finset (ZMod (q ^ 2 - 1)),
      A.card = q ∧ Set.IsAddSidon (A : Set (ZMod (q ^ 2 - 1))) := by
  obtain ⟨A, hcard, hsidon⟩ := exists_boseChowla_sidonOfOrder_of_isPrimePow (k := 2) hq (by decide)
  exact ⟨A, hcard, Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mp hsidon⟩

end Bose1942

/-! ### Concrete Intended-Domain Witness for Bose–Chowla (`GF(2) ⊂ GF(4)`) -/

section BoseChowlaWitness

/-- Concrete Bose–Chowla instantiation on `GF(2) = ZMod 2` and `GF(4) = GaloisField 2 2`:
there exists a primitive element `x : (GaloisField 2 2)ˣ` whose transported Bose–Chowla set in
`ZMod 3` equals `{1, 2}`, has cardinality `2`, and is an additive $B_2[1]$-sequence (hence an
additive Sidon set). -/
theorem boseChowla_gf2_gf4 :
    ∃ (x : (GaloisField 2 2)ˣ) (A : Finset (ZMod (Fintype.card (ZMod 2) ^ 2 - 1))),
      Subgroup.zpowers x = ⊤ ∧ A.card = 2 ∧ A = {1, 2} ∧
        Set.IsAddSidonOfOrder (A : Set (ZMod (Fintype.card (ZMod 2) ^ 2 - 1))) 2 1 ∧
        Set.IsAddSidon (A : Set (ZMod (Fintype.card (ZMod 2) ^ 2 - 1))) := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hk : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨x, hx_gen⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hx : Subgroup.zpowers x = ⊤ := eq_top_iff.mpr fun y _ ↦ hx_gen y
  have hcardE : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, hk]; norm_num
  have hcard3 : Fintype.card (GaloisField 2 2) - 1 = Fintype.card (ZMod 2) ^ 2 - 1 := by
    rw [hcardE, ZMod.card]; norm_num
  have hd0 : boseChowlaExp (ZMod 2) (GaloisField 2 2) x 0 = 1 :=
    boseChowlaExp_eq_of (le_of_eq hk.symm) hx (by omega) (by simp)
  have hd1 : boseChowlaExp (ZMod 2) (GaloisField 2 2) x 1 = 2 := by
    have hspec1 := boseChowlaExp_spec (le_of_eq hk.symm) hx (1 : ZMod 2)
    have hne1 : boseChowlaExp (ZMod 2) (GaloisField 2 2) x 1 ≠ 1 := by
      intro h1
      have hpow := hspec1.2.2
      rw [h1, pow_one, map_one] at hpow
      exact one_ne_zero (add_left_cancel (hpow.symm.trans (add_zero (x : GaloisField 2 2)).symm))
    omega
  let e : ZMod (Fintype.card (GaloisField 2 2) - 1) ≃+*
      ZMod (Fintype.card (ZMod 2) ^ 2 - 1) := ZMod.ringEquivCongr hcard3
  let A : Finset (ZMod (Fintype.card (ZMod 2) ^ 2 - 1)) :=
    (boseChowlaFinset (ZMod 2) (GaloisField 2 2) x).map e.toEquiv.toEmbedding
  have he1 : e.toEquiv (1 : ZMod (Fintype.card (GaloisField 2 2) - 1)) = 1 := map_one e
  have he2 : e.toEquiv (2 : ZMod (Fintype.card (GaloisField 2 2) - 1)) = 2 := by
    change e 2 = 2
    rw [show (2 : ZMod (Fintype.card (GaloisField 2 2) - 1)) = 1 + 1 by norm_num, map_add, map_one]
    norm_num
  have hcases2 : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hset : A = {1, 2} := by
    ext z
    simp only [A, Finset.mem_map, Equiv.coe_toEmbedding, mem_boseChowlaFinset_iff,
      Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨α, rfl⟩, rfl⟩
      rcases hcases2 α with rfl | rfl
      · exact Or.inl (by rw [hd0, Nat.cast_one, he1])
      · exact Or.inr (by rw [hd1, Nat.cast_ofNat, he2])
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨0, by rw [hd0, Nat.cast_one]⟩, he1⟩
      · exact ⟨2, ⟨1, by rw [hd1, Nat.cast_ofNat]⟩, he2⟩
  have hsidon : Set.IsAddSidon (A : Set (ZMod (Fintype.card (ZMod 2) ^ 2 - 1))) :=
    isAddSidon_map_addEquiv e.toAddEquiv (isAddSidon_boseChowlaFinset x hk hx)
  refine ⟨x, A, hx, ?_, hset, Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mpr hsidon, hsidon⟩
  rw [Finset.card_map, card_boseChowlaFinset x (le_of_eq hk.symm) hx, ZMod.card]

end BoseChowlaWitness

/-! ### Alekseev (1981) / Ruzsa (1993) Sidon Sequence -/

section AlekseevRuzsa

/-- The Chinese Remainder ring isomorphism `ZMod p × ZMod (p - 1) ≃+* ZMod (p ^ 2 - p)` for a
prime `p`. -/
@[expose] def alekseevRuzsaEquiv (p : ℕ) [hp : Fact p.Prime] :
    ZMod p × ZMod (p - 1) ≃+* ZMod (p ^ 2 - p) :=
  (ZMod.chineseRemainder (by
    refine Nat.coprime_of_dvd' fun k _ hkp hkpm1 ↦ ?_
    have hsub := Nat.dvd_sub hkp hkpm1
    rwa [Nat.sub_sub_self hp.out.pos] at hsub)).symm.trans
    (ZMod.ringEquivCongr (by rw [Nat.mul_sub_one, sq]))

/-- Evaluation of `alekseevRuzsaEquiv` at a pair `(a, b)`. -/
@[simp]
theorem alekseevRuzsaEquiv_apply (p : ℕ) [Fact p.Prime] (a : ZMod p) (b : ZMod (p - 1)) :
    alekseevRuzsaEquiv p (a, b) =
      ZMod.ringEquivCongr (by rw [Nat.mul_sub_one, sq])
        ((ZMod.chineseRemainder (by
          refine Nat.coprime_of_dvd' fun k _ hkp hkpm1 ↦ ?_
          have hsub := Nat.dvd_sub hkp hkpm1
          rwa [Nat.sub_sub_self (Fact.out : p.Prime).pos] at hsub)).symm (a, b)) :=
  rfl

/-- The Alekseev (1981) / Ruzsa (1993) set in `ZMod (p ^ 2 - p)` associated to a prime `p` and
a unit `g : (ZMod p)ˣ`, defined as the CRT image of `{((g ^ j : ZMod p), (j : ZMod (p - 1))) |
0 ≤ j < p - 1}`. -/
@[expose] def alekseevRuzsaFinset (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    Finset (ZMod (p ^ 2 - p)) :=
  (Finset.range (p - 1)).image fun j : ℕ ↦
    alekseevRuzsaEquiv p (((g ^ j : (ZMod p)ˣ) : ZMod p), (j : ZMod (p - 1)))

/-- Definitional equality unfolding `alekseevRuzsaFinset`. -/
theorem alekseevRuzsaFinset_def (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    alekseevRuzsaFinset p g =
      (Finset.range (p - 1)).image fun j : ℕ ↦
        alekseevRuzsaEquiv p (((g ^ j : (ZMod p)ˣ) : ZMod p), (j : ZMod (p - 1))) :=
  rfl

/-- Membership characterization for `alekseevRuzsaFinset`. -/
@[simp, grind =]
theorem mem_alekseevRuzsaFinset_iff (p : ℕ) [hp : Fact p.Prime] (g : (ZMod p)ˣ)
    (x : ZMod (p ^ 2 - p)) :
    x ∈ alekseevRuzsaFinset p g ↔
      ∃ j : ZMod (p - 1), alekseevRuzsaEquiv p (((g ^ j.val : (ZMod p)ˣ) : ZMod p), j) = x := by
  have hne : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  rw [alekseevRuzsaFinset_def, Finset.mem_image]
  refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), by simpa using hj⟩⟩
  rintro ⟨k, hk, rfl⟩
  exact ⟨(k : ZMod (p - 1)), by rw [ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)]⟩

/-- The Alekseev–Ruzsa set `alekseevRuzsaFinset p g` has cardinality `p - 1`. -/
theorem card_alekseevRuzsaFinset (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ) :
    (alekseevRuzsaFinset p g).card = p - 1 := by
  rw [alekseevRuzsaFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j₁ hj₁ j₂ hj₂ h
  have hz : (j₁ : ZMod (p - 1)) = (j₂ : ZMod (p - 1)) :=
    (Prod.mk.inj ((alekseevRuzsaEquiv p).injective h)).2
  simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hj₁)),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_coe.mp hj₂))] using
    congrArg ZMod.val hz

private lemma pow_val_add_zmod {p : ℕ} [hp : Fact p.Prime] (g : (ZMod p)ˣ)
    (j₁ j₂ : ZMod (p - 1)) :
    g ^ (j₁ + j₂).val = g ^ j₁.val * g ^ j₂.val := by
  have hne : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  have hflt : g ^ (p - 1) = 1 := ZMod.units_pow_card_sub_one_eq_one p g
  have hmod (n : ℕ) : g ^ (n % (p - 1)) = g ^ n := by
    conv_rhs => rw [← Nat.div_add_mod n (p - 1)]
    rw [pow_add, pow_mul, hflt, one_pow, one_mul]
  rw [ZMod.val_add, hmod, pow_add]

private lemma pow_val_injective_of_zpowers {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    Function.Injective fun j : ZMod (p - 1) ↦ ((g ^ j.val : (ZMod p)ˣ) : ZMod p) := by
  intro j₁ j₂ h
  have hne : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt hp.out.one_lt⟩
  have hunit : g ^ j₁.val = g ^ j₂.val := Units.val_injective h
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun u ↦ hg ▸ Subgroup.mem_top u),
      Nat.card_eq_fintype_card, ZMod.card_units p]
  rw [pow_inj_mod, hord, Nat.mod_eq_of_lt (ZMod.val_lt j₁),
    Nat.mod_eq_of_lt (ZMod.val_lt j₂)] at hunit
  exact ZMod.val_injective (p - 1) hunit

/-- **Alekseev (1981) / Ruzsa (1993) theorem**: for any prime `p` and primitive root
`g : (ZMod p)ˣ`, `alekseevRuzsaFinset p g` is an additive Sidon set in `ZMod (p ^ 2 - p)`. -/
theorem isAddSidon_alekseevRuzsaFinset {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    Set.IsAddSidon (alekseevRuzsaFinset p g : Set (ZMod (p ^ 2 - p))) := by
  intro x₁ hx₁ x₂ hx₂ x₃ hx₃ x₄ hx₄ hsum
  simp only [Finset.mem_coe, mem_alekseevRuzsaFinset_iff] at hx₁ hx₂ hx₃ hx₄
  rcases hx₁ with ⟨j₁, rfl⟩; rcases hx₂ with ⟨j₂, rfl⟩
  rcases hx₃ with ⟨j₃, rfl⟩; rcases hx₄ with ⟨j₄, rfl⟩
  have he_sum :
      ((((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) + ((g ^ j₂.val : (ZMod p)ˣ) : ZMod p)), j₁ + j₂) =
        ((((g ^ j₃.val : (ZMod p)ˣ) : ZMod p) + ((g ^ j₄.val : (ZMod p)ˣ) : ZMod p)),
          j₃ + j₄) :=
    (alekseevRuzsaEquiv p).injective
      (by rw [← Prod.mk_add_mk, ← Prod.mk_add_mk, map_add, map_add]; exact hsum)
  obtain ⟨hadd, hj_add⟩ := Prod.mk.inj he_sum
  have hpow_eq : g ^ (j₁ + j₂).val = g ^ (j₃ + j₄).val := by rw [hj_add]
  rw [pow_val_add_zmod g j₁ j₂, pow_val_add_zmod g j₃ j₄] at hpow_eq
  have hmul :
      ((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) * ((g ^ j₂.val : (ZMod p)ˣ) : ZMod p) =
        ((g ^ j₃.val : (ZMod p)ˣ) : ZMod p) * ((g ^ j₄.val : (ZMod p)ˣ) : ZMod p) := by
    simpa only [Units.val_mul] using congrArg Units.val hpow_eq
  have hquad :
      (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) - ((g ^ j₃.val : (ZMod p)ˣ) : ZMod p)) *
        (((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) - ((g ^ j₄.val : (ZMod p)ˣ) : ZMod p)) = 0 := by
    linear_combination ((g ^ j₁.val : (ZMod p)ˣ) : ZMod p) * hadd - hmul
  rcases mul_eq_zero.mp hquad with h13 | h14
  · have hj13 : j₁ = j₃ := pow_val_injective_of_zpowers hg (sub_eq_zero.mp h13)
    have hj24 : j₂ = j₄ := add_left_cancel (hj13 ▸ hj_add)
    exact Or.inl ⟨by rw [hj13], by rw [hj24]⟩
  · have hj14 : j₁ = j₄ := pow_val_injective_of_zpowers hg (sub_eq_zero.mp h14)
    have hj23 : j₂ = j₃ := add_left_cancel (hj14 ▸ hj_add.trans (add_comm j₃ j₄))
    exact Or.inr ⟨by rw [hj14], by rw [hj23]⟩

/-- The Alekseev–Ruzsa set `alekseevRuzsaFinset p g` is an additive $B_2[1]$-sequence in
`ZMod (p ^ 2 - p)`. -/
theorem isAddSidonOfOrder_alekseevRuzsaFinset {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : Subgroup.zpowers g = ⊤) :
    Set.IsAddSidonOfOrder (alekseevRuzsaFinset p g : Set (ZMod (p ^ 2 - p))) 2 1 :=
  Set.isAddSidonOfOrder_two_one_iff_isAddSidon.mpr (isAddSidon_alekseevRuzsaFinset hg)

/-- **Existence of Alekseev–Ruzsa Sidon sets**: for every prime `p`, there exists an additive
Sidon set in `ZMod (p ^ 2 - p)` of cardinality `p - 1`. -/
theorem exists_alekseevRuzsa_sidon (p : ℕ) [Fact p.Prime] :
    ∃ A : Finset (ZMod (p ^ 2 - p)),
      A.card = p - 1 ∧ Set.IsAddSidon (A : Set (ZMod (p ^ 2 - p))) := by
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hg : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun u _ ↦ hg_gen u
  exact ⟨alekseevRuzsaFinset p g, card_alekseevRuzsaFinset p g,
    isAddSidon_alekseevRuzsaFinset hg⟩

/-- Concrete Alekseev–Ruzsa witness at `p = 5` with primitive root `2 : (ZMod 5)ˣ`, producing
a $4$-element additive Sidon set in `ZMod 20`. -/
theorem alekseevRuzsa_prime_five :
    ∃ A : Finset (ZMod (5 ^ 2 - 5)),
      A.card = 4 ∧ Set.IsAddSidon (A : Set (ZMod (5 ^ 2 - 5))) := by
  let g : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hg : Subgroup.zpowers g = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : u = 1 ∨ u = g ∨ u = g ^ 2 ∨ u = g ^ 3 := by
      fin_cases u <;> decide
    rcases hu with rfl | rfl | rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers g
    · exact pow_mem (Subgroup.mem_zpowers g) 2
    · exact pow_mem (Subgroup.mem_zpowers g) 3
  exact ⟨alekseevRuzsaFinset 5 g, card_alekseevRuzsaFinset 5 g,
    isAddSidon_alekseevRuzsaFinset hg⟩

end AlekseevRuzsa

end Papers.arxiv_2304_03988

end
