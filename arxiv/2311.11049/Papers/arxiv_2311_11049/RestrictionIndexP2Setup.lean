module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sumana Hatui, "On Projective
   representations of direct product of groups", arXiv:2311.11049,
   https://arxiv.org/abs/2311.11049. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_11049.RestrictionIndexP

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Index-`p^2` Subgroups (`(A)`, `(B)`, `(C)`, `(D)`) and Radical Indices (`arXiv:2311.11049`, §4)

This module sets up the index-`p^2` subgroup analysis for `AbelianPProd p r s` in Section 4 of
Sumana Hatui, *On Projective representations of direct product of groups* (`arXiv:2311.11049`,
`lines 1029–1089`):

1. Order-preserving double index-skipping embedding `skipTwo : Fin (n - 2) ↪ Fin n` and finite
   sum splitting.
2. Index-`p^2` subgroup families Forms `(A)`, `(B)`, `(C)`, and the omitted Form `(D)`
   (`formASubgroup`, `formBSubgroup`, `formCSubgroup`, `formDSubgroup`), their indices, and their
   restricted skew-pairing radical indices.

## Main declarations

* `Papers.arxiv_2311_11049.skipTwo`, `Papers.arxiv_2311_11049.skipTwo_ne_left`,
  `Papers.arxiv_2311_11049.skipTwo_ne_right`, `Papers.arxiv_2311_11049.exists_skipTwo_eq`,
  `Papers.arxiv_2311_11049.sum_fin_eq_add_add_sum_skipTwo`.
* `Papers.arxiv_2311_11049.formASubgroup`, `Papers.arxiv_2311_11049.index_formASubgroup`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formASubgroup`.
* `Papers.arxiv_2311_11049.castToZModPSq`, `Papers.arxiv_2311_11049.formBSubgroup`,
  `Papers.arxiv_2311_11049.index_formBSubgroup`,
  `Papers.arxiv_2311_11049.formBSubgroup_le_formXSubgroup`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formBSubgroup`,
  `Papers.arxiv_2311_11049.not_skewPairingRadical_le_formBSubgroup`.
* `Papers.arxiv_2311_11049.formCSubgroup`, `Papers.arxiv_2311_11049.index_formCSubgroup`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formCSubgroup`.
* `Papers.arxiv_2311_11049.formDSubgroup`, `Papers.arxiv_2311_11049.index_formDSubgroup`,
  `Papers.arxiv_2311_11049.index_skewPairingRadical_formDSubgroup`.

## Source correspondence

* `Proj_Abelian.tex` (`arXiv:2311.11049`):
  - Section 4 (`lines 1029–1037`): Forms `(A)`, `(B)`, `(C)` index-`p^2` subgroups (repaired
    with `2 ≤ r i` for Form `(B)` and the omitted Form `(D)`).

## Formalization Notes

* `Proj_Abelian.tex` (`lines 1029–1037`): omits Form `(D)` (`G₁ × ∏_{l ≠ j₁, j₂} ⟨y_l⟩` for
  `s ≥ 2`, `H ⊈ G₂` when `t ≥ 1`) and omits `r_i ≥ 2` in Form `(B)`. Disproofs and the repaired
  subgroup classification appear in `RestrictionIndexP2Classification` and `RestrictionIndexP2`.
-/

public section

namespace Papers.arxiv_2311_11049

open TauCeti ProjectiveRep groupCohomology
open scoped Matrix

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-! ### 1. Double Index Skipping Embedding `skipTwo` -/

section SkipTwo

private theorem card_erase_erase {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ((Finset.univ.erase i).erase j).card = n - 2 := by
  rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  omega

/-- Canonical order-preserving embedding `Fin (n - 2) ↪ Fin n` skipping distinct indices
`i, j : Fin n` (when `2 ≤ n`). -/
def skipTwo {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) : Fin (n - 2) ↪ Fin n :=
  (((Finset.univ.erase i).erase j).orderEmbOfFin (card_erase_erase hn hij)).toEmbedding

/-- `skipTwo hn hij` never takes the value `i`. -/
theorem skipTwo_ne_left {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (k : Fin (n - 2)) :
    skipTwo hn hij k ≠ i :=
  (Finset.mem_erase.mp (Finset.mem_erase.mp
    (Finset.orderEmbOfFin_mem ((Finset.univ.erase i).erase j) (card_erase_erase hn hij) k)).2).1

/-- `skipTwo hn hij` never takes the value `j`. -/
theorem skipTwo_ne_right {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) (k : Fin (n - 2)) :
    skipTwo hn hij k ≠ j :=
  (Finset.mem_erase.mp
    (Finset.orderEmbOfFin_mem ((Finset.univ.erase i).erase j) (card_erase_erase hn hij) k)).1

/-- Every element `x` in `Fin n` distinct from `i` and `j` lies in the range of `skipTwo`. -/
theorem exists_skipTwo_eq {n : ℕ} (hn : 2 ≤ n) {i j : Fin n} (hij : i ≠ j) {x : Fin n}
    (hxi : x ≠ i) (hxj : x ≠ j) :
    ∃ k : Fin (n - 2), skipTwo hn hij k = x := by
  have hx : x ∈ (((Finset.univ.erase i).erase j : Finset (Fin n)) : Set (Fin n)) :=
    Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxj, Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩⟩)
  rwa [← Finset.range_orderEmbOfFin ((Finset.univ.erase i).erase j) (card_erase_erase hn hij)]
    at hx

/-- Splitting a finite sum over `Fin n` at distinct indices `i` and `j` using `skipTwo`. -/
theorem sum_fin_eq_add_add_sum_skipTwo {M : Type*} [AddCommMonoid M] {n : ℕ} (hn : 2 ≤ n)
    {i j : Fin n} (hij : i ≠ j) (f : Fin n → M) :
    (∑ k : Fin n, f k) = f i + f j + ∑ k' : Fin (n - 2), f (skipTwo hn hij k') := by
  have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)).symm
  have h2 := (Finset.add_sum_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)).symm
  have hmap : Finset.univ.map (skipTwo hn hij) = (Finset.univ.erase i).erase j := by
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨hk ▸ skipTwo_ne_right hn hij k, hk ▸ skipTwo_ne_left hn hij k⟩,
      fun ⟨hxj, hxi⟩ ↦ exists_skipTwo_eq hn hij hxi hxj⟩
  rw [h1, h2, ← add_assoc, ← hmap, Finset.sum_map]

end SkipTwo

/-! ### 2. Index-`p^2` Subgroup Forms `(A)`, `(B)`, `(C)`, `(D)` and Radical Indices -/

section IndexPSqForms

private theorem index_eq_card_of_surjective {G Q : Type*} [Group G] [Group Q]
    (H : Subgroup G) (φ : G →* Q) (hker : φ.ker = H) (hsurj : Function.Surjective φ) :
    H.index = Nat.card Q := by
  rw [← hker, Subgroup.index_eq_card,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hsurj).toEquiv]

private theorem prod_xGen_embed_ne {p t m : ℕ} {r : Fin t → ℕ} (f : Fin m ↪ Fin t)
    (v : Fin m → ZMod p) {z : Fin t} (hz : ∀ k', f k' ≠ z) :
    (∏ k' : Fin m, xGen p r (f k') ^ (v k').val) z = 1 := by
  simp only [Finset.prod_apply, Pi.pow_apply]
  exact Finset.prod_eq_one fun k' _ ↦ by simp [xGen_apply, (hz k').symm]

private theorem prod_yGen_embed_ne {p s n : ℕ} (g : Fin n ↪ Fin s) (w : Fin n → ZMod p)
    {z : Fin s} (hz : ∀ l', g l' ≠ z) :
    (∏ l' : Fin n, yGen p s (g l') ^ (w l').val) z = 1 := by
  simp only [Finset.prod_apply, Pi.pow_apply]
  exact Finset.prod_eq_one fun l' _ ↦ by simp [yGen_apply, (hz l').symm]

private theorem sum_embed_of_eq_zero {M : Type*} [AddCommMonoid M] {m t : ℕ}
    (f : Fin m ↪ Fin t) (F : Fin t → M) (h0 : ∀ k, k ∉ Set.range f → F k = 0) :
    (∑ k : Fin t, F k) = ∑ k' : Fin m, F (f k') := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)), Finset.sum_image]
  · intro a _ b _ h; exact f.injective h
  · intro k _ hk; exact h0 k (by simpa using hk)

private theorem index_skewPairingRadical_submatrix (p : ℕ) [Fact p.Prime] {t s m n : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (H : Subgroup (AbelianPProd p r s))
    (f : Fin m ↪ Fin t) (g : Fin n ↪ Fin s) (C : Matrix (Fin t) (Fin s) (ZMod p))
    (hmem : ∀ (v : Fin m → ZMod p) (w : Fin n → ZMod p),
      (∏ k' : Fin m, xGen p r (f k') ^ (v k').val,
       ∏ l' : Fin n, yGen p s (g l') ^ (w l').val) ∈ H)
    (ha0 : ∀ (u : G₁ p r) (v : G₂ p s), (u, v) ∈ H →
      ∀ k, k ∉ Set.range f → castToZModP p (hr k) (u k).toAdd = 0)
    (hb0 : ∀ (u : G₁ p r) (v : G₂ p s), (u, v) ∈ H →
      ∀ l, l ∉ Set.range g → (v l).toAdd = 0) :
    (skewPairingRadical
      (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix f g).rank) := by
  let C' : Matrix (Fin m) (Fin n) (ZMod p) := C.submatrix f g
  let coord : ↥H →* Multiplicative (Fin m ⊕ Fin n → ZMod p) :=
    { toFun z := Multiplicative.ofAdd (Sum.elim
        (fun k' ↦ castToZModP p (hr (f k')) (z.1.1 (f k')).toAdd)
        (fun l' ↦ (z.1.2 (g l')).toAdd))
      map_one' := by apply Multiplicative.toAdd.injective; ext x; rcases x with k' | l' <;> simp
      map_mul' z₁ z₂ := by
        rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext x
        rcases x with k' | l' <;> simp }
  refine index_skewPairingRadical_of_coord p hr H C C' coord ?_ ?_
  · intro w
    let v := w.toAdd
    let a : G₁ p r := ∏ k' : Fin m, xGen p r (f k') ^ (v (Sum.inl k')).val
    let b : G₂ p s := ∏ l' : Fin n, yGen p s (g l') ^ (v (Sum.inr l')).val
    refine ⟨⟨(a, b), hmem (fun k' ↦ v (Sum.inl k')) (fun l' ↦ v (Sum.inr l'))⟩,
      Multiplicative.toAdd.injective ?_⟩
    ext x; rcases x with k₀ | l₀
    · simp only [coord, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inl]
      rw [show a (f k₀) = Multiplicative.ofAdd ((v (Sum.inl k₀)).val : ZMod (p ^ r (f k₀))) from
        prod_xGen_embed_apply f (fun k' ↦ v (Sum.inl k')) k₀, toAdd_ofAdd,
        castToZModP_natCast, ZMod.natCast_zmod_val]
    · simp only [coord, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Sum.elim_inr]
      rw [show b (g l₀) = Multiplicative.ofAdd ((v (Sum.inr l₀)).val : ZMod p) from
        prod_yGen_embed_apply g (fun l' ↦ v (Sum.inr l')) l₀, toAdd_ofAdd, ZMod.natCast_zmod_val]
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, ha'b'⟩
    have hsp : skewPairing (fun x y : H ↦ bilinearCocycleOfMatrix p hr C x y)
        ⟨(a, b), hab⟩ ⟨(a', b'), ha'b'⟩ =
        skewPairing (bilinearCocycleOfMatrix p hr C) (a, b) (a', b') := by
      rw [skewPairing_def, skewPairing_def]
    rw [hsp, skewPairing_bilinearCocycleOfMatrix]; congr 2
    dsimp only [coord, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [dotProduct_skewBlockMatrix_mulVec_gen]
    have hsum : ∀ (u : G₁ p r) (v₁ : G₂ p s) (u' : G₁ p r) (v' : G₂ p s),
        (u, v₁) ∈ H → (u', v') ∈ H →
        (∑ k : Fin t, ∑ l : Fin s, castToZModP p (hr k) (u k).toAdd * C k l * (v' l).toAdd) =
          ∑ k' : Fin m, ∑ l' : Fin n,
            castToZModP p (hr (f k')) (u (f k')).toAdd * C' k' l' * (v' (g l')).toAdd := by
      intro u v₁ u' v' huv hu'v'
      rw [sum_embed_of_eq_zero f _ fun k hk ↦ by simp [ha0 u v₁ huv k hk]]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [sum_embed_of_eq_zero g _ fun l hl ↦ by simp [hb0 u' v' hu'v' l hl]]; rfl
    rw [hsum a' b' a b ha'b' hab, hsum a b a' b' hab ha'b']

/-- Form `(A)` index-`p^2` subgroup `⟨x_i^p⟩ × ⟨x_j^p⟩ × ∏_{k ≠ i, j} ⟨x_k⟩ × G₂`
(`Proj_Abelian.tex`, line 1031), consisting of pairs `(a, b)` whose `i`-th and `j`-th
`G₁`-coordinates vanish modulo `p`. -/
def formASubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i j : Fin t) :
    Subgroup (AbelianPProd p r s) where
  carrier := {g | castToZModP p (hr i) (g.1 i).toAdd = 0 ∧
    castToZModP p (hr j) (g.1 j).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    dsimp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by dsimp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha.1, ha.2]

/-- Set-theoretic unfolding of `formASubgroup`. -/
theorem coe_formASubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i j : Fin t) :
    (formASubgroup (s := s) p hr i j : Set (AbelianPProd p r s)) =
      {g | castToZModP p (hr i) (g.1 i).toAdd = 0 ∧
        castToZModP p (hr j) (g.1 j).toAdd = 0} := by rfl

/-- Membership characterization for `formASubgroup`. -/
@[simp] theorem mem_formASubgroup_iff (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (i j : Fin t) {g : AbelianPProd p r s} :
    g ∈ formASubgroup p hr i j ↔
      castToZModP p (hr i) (g.1 i).toAdd = 0 ∧
        castToZModP p (hr j) (g.1 j).toAdd = 0 := Iff.rfl

/-- Every Form `(A)` subgroup with `i ≠ j` has index `p ^ 2` in `AbelianPProd p r s`. -/
theorem index_formASubgroup (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    {i j : Fin t} (hij : i ≠ j) :
    (formASubgroup (s := s) p hr i j).index = p ^ 2 := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod p × ZMod p) :=
    { toFun g := Multiplicative.ofAdd
        (castToZModP p (hr i) (g.1 i).toAdd, castToZModP p (hr j) (g.1 j).toAdd)
      map_one' := by simp
      map_mul' a b := by rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext <;> simp }
  have hker : φ.ker = formASubgroup (s := s) p hr i j := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(xGen p r i ^ c.toAdd.1.val * xGen p r j ^ c.toAdd.2.val, 1),
      Multiplicative.toAdd.injective
        (by ext <;> simp [φ, xGen_apply, hij, hij.symm, ← ofAdd_nsmul])⟩
  rw [index_eq_card_of_surjective _ φ hker hsurj, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, sq]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(A)`
`formASubgroup p hr i j` equals `p ^ (2 * (C.submatrix (skipTwo ht hij) id).rank)`. -/
theorem index_skewPairingRadical_formASubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (ht : 2 ≤ t) {i j : Fin t} (hij : i ≠ j)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formASubgroup (s := s) p hr i j ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix (skipTwo ht hij) id).rank) := by
  refine index_skewPairingRadical_submatrix p hr _ (skipTwo ht hij)
    (Function.Embedding.refl (Fin s)) C ?_ ?_ (fun _ _ _ l hl ↦ absurd ⟨l, rfl⟩ hl)
  · intro v _
    exact ⟨by dsimp only; rw [prod_xGen_embed_ne (skipTwo ht hij) v (skipTwo_ne_left ht hij),
                toAdd_one, map_zero],
           by dsimp only; rw [prod_xGen_embed_ne (skipTwo ht hij) v (skipTwo_ne_right ht hij),
                toAdd_one, map_zero]⟩
  · intro u _ huv k hk
    by_cases hki : k = i
    · subst hki; exact huv.1
    · by_cases hkj : k = j
      · subst hkj; exact huv.2
      · exact absurd (exists_skipTwo_eq ht hij hki hkj) hk

/-- Canonical additive projection `ZMod (p ^ m) →+ ZMod (p ^ 2)` whenever `2 ≤ m`. -/
def castToZModPSq (p : ℕ) {m : ℕ} (hm : 2 ≤ m) : ZMod (p ^ m) →+ ZMod (p ^ 2) :=
  (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 2))).toAddMonoidHom

/-- Definitional unfolding of `castToZModPSq`. -/
theorem castToZModPSq_def (p : ℕ) {m : ℕ} (hm : 2 ≤ m) :
    castToZModPSq p hm = (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 2))).toAddMonoidHom := by rfl

/-- Evaluation of `castToZModPSq` on a natural cast `(k : ZMod (p ^ m))`. -/
theorem castToZModPSq_natCast (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    castToZModPSq p hm (k : ZMod (p ^ m)) = (k : ZMod (p ^ 2)) :=
  map_natCast (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 2))) k

private theorem castToZModPSq_mul (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (x y : ZMod (p ^ m)) :
    castToZModPSq p hm (x * y) = castToZModPSq p hm x * castToZModPSq p hm y :=
  map_mul (ZMod.castHom (pow_dvd_pow p hm) (ZMod (p ^ 2))) x y

/-- Compatibility of `castToZModP` and `castToZModPSq`. -/
theorem castToZModP_castToZModPSq (p : ℕ) [NeZero p] {m : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ m)
    (x : ZMod (p ^ m)) :
    castToZModP p (show 1 ≤ 2 by decide) (castToZModPSq p hm x) = castToZModP p hr x := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m (NeZero.ne p)⟩
  rw [← ZMod.natCast_zmod_val x, castToZModPSq_natCast, castToZModP_natCast, castToZModP_natCast]

/-- Form `(B)` index-`p^2` subgroup `⟨x_i^{p^2}⟩ × ∏_{k ≠ i} ⟨x_k⟩ × G₂` (`Proj_Abelian.tex`,
line 1033, requiring `2 ≤ r i`), consisting of pairs `(a, b)` whose `i`-th `G₁`-coordinate
vanishes modulo `p ^ 2`. -/
def formBSubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (i : Fin t) (hi : 2 ≤ r i) :
    Subgroup (AbelianPProd p r s) where
  carrier := {g | castToZModPSq p hi (g.1 i).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by dsimp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha, hb]
  inv_mem' {a} ha := by dsimp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha]

/-- Set-theoretic unfolding of `formBSubgroup`. -/
theorem coe_formBSubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (i : Fin t) (hi : 2 ≤ r i) :
    (formBSubgroup (s := s) p i hi : Set (AbelianPProd p r s)) =
      {g | castToZModPSq p hi (g.1 i).toAdd = 0} := by rfl

/-- Membership characterization for `formBSubgroup`. -/
@[simp] theorem mem_formBSubgroup_iff (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (i : Fin t)
    (hi : 2 ≤ r i) {g : AbelianPProd p r s} :
    g ∈ formBSubgroup p i hi ↔ castToZModPSq p hi (g.1 i).toAdd = 0 := Iff.rfl

/-- Cyclic-power characterization of the `i`-th coordinate in `formBSubgroup` (`⟨x_i^{p^2}⟩`). -/
theorem mem_formBSubgroup_iff_zpowers (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (i : Fin t)
    (hi : 2 ≤ r i) {g : AbelianPProd p r s} :
    g ∈ formBSubgroup p i hi ↔ g.1 i ∈ Subgroup.zpowers ((xGen p r i ^ (p ^ 2)) i) := by
  have : NeZero (p ^ r i) := ⟨pow_ne_zero (r i) (NeZero.ne p)⟩
  rw [mem_formBSubgroup_iff]
  constructor
  · intro h0
    have hval : ((g.1 i).toAdd.val : ZMod (p ^ 2)) = 0 := by
      rwa [← ZMod.natCast_zmod_val (g.1 i).toAdd, castToZModPSq_natCast] at h0
    obtain ⟨k, hk⟩ := (ZMod.natCast_eq_zero_iff (g.1 i).toAdd.val (p ^ 2)).mp hval
    refine Subgroup.mem_zpowers_iff.mpr ⟨(k : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_toAdd ((xGen p r i ^ (p ^ 2)) i), ← ofAdd_zsmul, toAdd_ofAdd]
    calc (k : ℤ) • ((xGen p r i ^ (p ^ 2)) i).toAdd
        = (k : ZMod (p ^ r i)) * ((p ^ 2 : ℕ) : ZMod (p ^ r i)) := by
            simp [xGen_apply, ← ofAdd_nsmul]
      _ = ((p ^ 2 * k : ℕ) : ZMod (p ^ r i)) := by push_cast; ring
      _ = (g.1 i).toAdd := by rw [← hk, ZMod.natCast_zmod_val]
  · intro hz; obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hz; rw [← hz]
    simp only [Pi.pow_apply, xGen_apply, ↓reduceIte, ← ofAdd_nsmul, ← ofAdd_zsmul, toAdd_ofAdd]
    rw [map_zsmul, nsmul_eq_mul, mul_one, castToZModPSq_natCast, ZMod.natCast_self, smul_zero]

/-- Every Form `(B)` subgroup has index `p ^ 2` in `AbelianPProd p r s`. -/
theorem index_formBSubgroup (p : ℕ) [NeZero p] {t s : ℕ} {r : Fin t → ℕ} (i : Fin t)
    (hi : 2 ≤ r i) :
    (formBSubgroup (s := s) p i hi).index = p ^ 2 := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod (p ^ 2)) :=
    { toFun g := Multiplicative.ofAdd (castToZModPSq p hi (g.1 i).toAdd)
      map_one' := by simp
      map_mul' a b := by simp [← ofAdd_add] }
  have hker : φ.ker = formBSubgroup (s := s) p i hi := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(xGen p r i ^ c.toAdd.val, 1), Multiplicative.toAdd.injective (by
      have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (NeZero.ne p)⟩
      simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, Pi.pow_apply, xGen_apply,
        ↓reduceIte, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      rw [castToZModPSq_natCast, ZMod.natCast_zmod_val])⟩
  rw [index_eq_card_of_surjective _ φ hker hsurj, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

/-- Every Form `(B)` subgroup is contained in the corresponding Form `(X)` subgroup. -/
theorem formBSubgroup_le_formXSubgroup (p : ℕ) {t s : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (i : Fin t) (hi : 2 ≤ r i) :
    formBSubgroup (s := s) p i hi ≤ formXSubgroup (s := s) p hr i := by
  intro g hg; rw [mem_formXSubgroup_iff]; rw [mem_formBSubgroup_iff] at hg
  by_cases hp : p = 0
  · subst hp; simpa [castToZModP_def, castToZModPSq_def] using hg
  · have : NeZero p := ⟨hp⟩
    rw [← castToZModP_castToZModPSq p hi (hr i) (g.1 i).toAdd, hg, map_zero]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(B)`
`formBSubgroup p i hi` equals `p ^ (2 * (C.submatrix (skipFin ht i) id).rank)`. -/
theorem index_skewPairingRadical_formBSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (i : Fin t) (hi : 2 ≤ r i)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formBSubgroup (s := s) p i hi ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix (skipFin ht i) id).rank) := by
  refine index_skewPairingRadical_submatrix p hr _ (skipFin ht i)
    (Function.Embedding.refl (Fin s)) C ?_ ?_ (fun _ _ _ l hl ↦ absurd ⟨l, rfl⟩ hl)
  · intro v _
    rw [mem_formBSubgroup_iff]
    dsimp only
    rw [prod_xGen_embed_ne (skipFin ht i) v (skipFin_ne ht i), toAdd_one, map_zero]
  · intro u _ huv k hk
    by_cases hki : k = i
    · subst hki
      exact (mem_formXSubgroup_iff p hr k).mp (formBSubgroup_le_formXSubgroup p hr k hi huv)
    · exact absurd (exists_skipFin_eq ht hki) hk

/-- The radical `skewPairingRadical (bilinearCocycleOfMatrix p hr C)` is never contained in
Form `(B)` (`formBSubgroup p i hi`), witnessed by `(xGen p r i ^ p, 1)`. -/
theorem not_skewPairingRadical_le_formBSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (i : Fin t) (hi : 2 ≤ r i)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    ¬ skewPairingRadical (bilinearCocycleOfMatrix p hr C) ≤ formBSubgroup (s := s) p i hi := by
  intro hle
  have hmem_rad : (xGen p r i ^ p, (1 : G₂ p s)) ∈
      skewPairingRadical (bilinearCocycleOfMatrix p hr C) :=
    pPowSubgroupG₁_prod_bot_le_skewPairingRadical p hr
      (isBilinearCocycle_bilinearCocycleOfMatrix p hr C)
      ⟨xGen_pow_mem_pPowSubgroupG₁ p hr i, Subgroup.mem_bot.mpr rfl⟩
  have hp0 : (p : ZMod (p ^ 2)) = 0 := by
    simpa [xGen_apply, ← ofAdd_nsmul, castToZModPSq_natCast] using
      (mem_formBSubgroup_iff p i hi).mp (hle hmem_rad)
  have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
  have hlt : p < p ^ 2 := by rw [sq]; exact lt_mul_self (Nat.Prime.one_lt Fact.out)
  have hle' : p ^ 2 ≤ p := Nat.le_of_dvd (Nat.Prime.pos Fact.out) hdvd
  omega

/-- Form `(C)` index-`p^2` subgroup `⟨x_i^p⟩ × ∏_{k ≠ i} ⟨x_k⟩ × ∏_{l ≠ j} ⟨y_l⟩`
(`Proj_Abelian.tex`, line 1036), consisting of pairs `(a, b)` whose `i`-th `G₁`-coordinate
vanishes modulo `p` and whose `j`-th `G₂`-coordinate is trivial. -/
def formCSubgroup (p : ℕ) {t : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (s : ℕ)
    (i : Fin t) (j : Fin s) : Subgroup (AbelianPProd p r s) where
  carrier := {g | castToZModP p (hr i) (g.1 i).toAdd = 0 ∧ (g.2 j).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    dsimp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by dsimp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha.1, ha.2]

/-- Set-theoretic unfolding of `formCSubgroup`. -/
theorem coe_formCSubgroup (p : ℕ) {t : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (s : ℕ)
    (i : Fin t) (j : Fin s) :
    (formCSubgroup p hr s i j : Set (AbelianPProd p r s)) =
      {g | castToZModP p (hr i) (g.1 i).toAdd = 0 ∧ (g.2 j).toAdd = 0} := by rfl

/-- Membership characterization for `formCSubgroup`. -/
@[simp] theorem mem_formCSubgroup_iff (p : ℕ) {t : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (s : ℕ) (i : Fin t) (j : Fin s) {g : AbelianPProd p r s} :
    g ∈ formCSubgroup p hr s i j ↔
      castToZModP p (hr i) (g.1 i).toAdd = 0 ∧ (g.2 j).toAdd = 0 := Iff.rfl

/-- Every Form `(C)` subgroup has index `p ^ 2` in `AbelianPProd p r s`. -/
theorem index_formCSubgroup (p : ℕ) [NeZero p] {t : ℕ} {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k)
    (s : ℕ) (i : Fin t) (j : Fin s) :
    (formCSubgroup p hr s i j).index = p ^ 2 := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod p × ZMod p) :=
    { toFun g := Multiplicative.ofAdd (castToZModP p (hr i) (g.1 i).toAdd, (g.2 j).toAdd)
      map_one' := by simp
      map_mul' a b := by rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext <;> simp }
  have hker : φ.ker = formCSubgroup p hr s i j := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(xGen p r i ^ c.toAdd.1.val, yGen p s j ^ c.toAdd.2.val),
      Multiplicative.toAdd.injective (by ext <;> simp [φ, xGen_apply, yGen_apply, ← ofAdd_nsmul])⟩
  rw [index_eq_card_of_surjective _ φ hker hsurj, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, sq]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(C)`
`formCSubgroup p hr s i j` equals `p ^ (2 * (C.submatrix (skipFin ht i) (skipFin hs j)).rank)`.
-/
theorem index_skewPairingRadical_formCSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (ht : 1 ≤ t) (hs : 1 ≤ s) (i : Fin t) (j : Fin s)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formCSubgroup p hr s i j ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix (skipFin ht i) (skipFin hs j)).rank) := by
  refine index_skewPairingRadical_submatrix p hr _ (skipFin ht i) (skipFin hs j) C ?_ ?_ ?_
  · intro v w
    exact ⟨by dsimp only; rw [prod_xGen_embed_ne (skipFin ht i) v (skipFin_ne ht i),
                toAdd_one, map_zero],
           by dsimp only; rw [prod_yGen_embed_ne (skipFin hs j) w (skipFin_ne hs j), toAdd_one]⟩
  · intro u _ huv k hk
    by_cases hki : k = i
    · subst hki; exact huv.1
    · exact absurd (exists_skipFin_eq ht hki) hk
  · intro _ v huv l hl
    by_cases hlj : l = j
    · subst hlj; exact huv.2
    · exact absurd (exists_skipFin_eq hs hlj) hl

/-- Form `(D)` index-`p^2` subgroup `G₁ × ∏_{l ≠ j₁, j₂} ⟨y_l⟩` (omitted from `Proj_Abelian.tex`,
lines 1029–1037), consisting of pairs `(a, b)` whose `j₁`-th and `j₂`-th `G₂`-coordinates are
trivial. -/
def formDSubgroup (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j₁ j₂ : Fin s) :
    Subgroup (AbelianPProd p r s) where
  carrier := {g | (g.2 j₁).toAdd = 0 ∧ (g.2 j₂).toAdd = 0}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    dsimp only [Set.mem_ofPred_eq] at ha hb ⊢; simp [ha.1, ha.2, hb.1, hb.2]
  inv_mem' {a} ha := by dsimp only [Set.mem_ofPred_eq] at ha ⊢; simp [ha.1, ha.2]

/-- Set-theoretic unfolding of `formDSubgroup`. -/
theorem coe_formDSubgroup (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j₁ j₂ : Fin s) :
    (formDSubgroup p r s j₁ j₂ : Set (AbelianPProd p r s)) =
      {g | (g.2 j₁).toAdd = 0 ∧ (g.2 j₂).toAdd = 0} := by rfl

/-- Membership characterization for `formDSubgroup`. -/
@[simp] theorem mem_formDSubgroup_iff (p : ℕ) {t : ℕ} (r : Fin t → ℕ) (s : ℕ) (j₁ j₂ : Fin s)
    {g : AbelianPProd p r s} :
    g ∈ formDSubgroup p r s j₁ j₂ ↔ (g.2 j₁).toAdd = 0 ∧ (g.2 j₂).toAdd = 0 := Iff.rfl

/-- Every Form `(D)` subgroup with `j₁ ≠ j₂` has index `p ^ 2` in `AbelianPProd p r s`. -/
theorem index_formDSubgroup (p : ℕ) [NeZero p] {t : ℕ} (r : Fin t → ℕ) (s : ℕ)
    {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂) :
    (formDSubgroup p r s j₁ j₂).index = p ^ 2 := by
  let φ : AbelianPProd p r s →* Multiplicative (ZMod p × ZMod p) :=
    { toFun g := Multiplicative.ofAdd ((g.2 j₁).toAdd, (g.2 j₂).toAdd)
      map_one' := by simp
      map_mul' a b := by rw [← ofAdd_add]; apply Multiplicative.toAdd.injective; ext <;> simp }
  have hker : φ.ker = formDSubgroup p r s j₁ j₂ := by ext g; simp [φ, MonoidHom.mem_ker]
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(1, yGen p s j₁ ^ c.toAdd.1.val * yGen p s j₂ ^ c.toAdd.2.val),
      Multiplicative.toAdd.injective (by ext <;> simp [φ, yGen_apply, hj, hj.symm, ← ofAdd_nsmul])⟩
  rw [index_eq_card_of_surjective _ φ hker hsurj, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_prod, ZMod.card, sq]

/-- Radical index of `bilinearCocycleOfMatrix p hr C` restricted to Form `(D)`
`formDSubgroup p r s j₁ j₂` equals `p ^ (2 * (C.submatrix id (skipTwo hs hj)).rank)`. -/
theorem index_skewPairingRadical_formDSubgroup (p : ℕ) [Fact p.Prime] {t s : ℕ}
    {r : Fin t → ℕ} (hr : ∀ k, 1 ≤ r k) (hs : 2 ≤ s) {j₁ j₂ : Fin s} (hj : j₁ ≠ j₂)
    (C : Matrix (Fin t) (Fin s) (ZMod p)) :
    (skewPairingRadical
      (fun x y : formDSubgroup p r s j₁ j₂ ↦
        bilinearCocycleOfMatrix p hr C x y)).index =
      p ^ (2 * (C.submatrix id (skipTwo hs hj)).rank) := by
  refine index_skewPairingRadical_submatrix p hr _ (Function.Embedding.refl (Fin t))
    (skipTwo hs hj) C ?_ (fun _ _ _ k hk ↦ absurd ⟨k, rfl⟩ hk) ?_
  · intro _ w
    exact ⟨by
        dsimp only
        rw [prod_yGen_embed_ne (skipTwo hs hj) w (skipTwo_ne_left hs hj), toAdd_one],
      by
        dsimp only
        rw [prod_yGen_embed_ne (skipTwo hs hj) w (skipTwo_ne_right hs hj), toAdd_one]⟩
  · intro _ v huv l hl
    by_cases h1 : l = j₁
    · subst h1; exact huv.1
    · by_cases h2 : l = j₂
      · subst h2; exact huv.2
      · exact absurd (exists_skipTwo_eq hs hj h1 h2) hl

end IndexPSqForms

end Papers.arxiv_2311_11049
