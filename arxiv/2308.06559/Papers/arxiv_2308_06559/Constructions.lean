module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki, Benjamin
   Sambale, "Common transversals and complements in abelian groups", arXiv:2308.06559,
   https://arxiv.org/abs/2308.06559, DOI: https://doi.org/10.1007/s10801-024-01299-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06559.Defs

/-!
# Explicit Common Transversal Constructions

This module formalizes Section 5 of Aivazidis, Loukaki, and Sambale (`arXiv:2308.06559`),
establishing explicit common left transversal constructions in finite abelian groups:

* Inserting an equal-order direct factor `A` into an indexed family `B : ι → Subgroup G` whose
  subgroups already admit a common transversal in `⨆ i, B i`.
* Specialization to three subgroups `A, B, C ≤ G` of equal order with `Disjoint A (B ⊔ C)`.
* The explicit common transversal `oddPrimePowerCyclicSet` for three cyclic subgroups of odd
  prime-power order `p ^ n` meeting pairwise trivially with `Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m`,
  together with existence of adapted generators and an explicit non-vacuity witness on
  `Multiplicative (ZMod 9 × ZMod 9 × ZMod 3)`.

## Main declarations

* `iSupProdCommonTransversal_mem_commonTransversals`,
  `iSupProdCommonTransversal_mem_commonTransversals_of_sup_eq_top`,
  `commonTransversals_insert_nonempty_of_disjoint_iSup`: explicit common transversal
  construction inside `A ⊔ ⨆ i, B i` (and `G`) when `Disjoint A (⨆ i, B i)`.
* `pairProdCommonTransversal_mem_commonTransversals`,
  `pairProdCommonTransversal_mem_commonTransversals_of_sup_eq_top`,
  `commonTransversals_finThree_nonempty_of_disjoint_sup`: three-subgroup specializations.
* `oddPrimePowerCyclicSet`, `oddPrimePowerCyclicSet_def`, `mem_oddPrimePowerCyclicSet_iff`,
  `disjoint_left_right_of_zpowers_pow_eq_mul`, `oddPrimePowerCyclicSet_mem_commonTransversals`,
  `exists_generators_and_commonTransversal_odd_prime_pow`: explicit odd prime-power cyclic
  transversal construction, redundancy of `Disjoint A B` and `Disjoint A C` given the generator
  power relation, and generator existence.
* `oddPrimePowerCyclicSet_zmod_witness`: concrete non-vacuity witness on
  `Multiplicative (ZMod 9 × ZMod 9 × ZMod 3)` for `p = 3`, `n = 2`, `m = 1`.

## Source correspondence

* `main.tex` (`arXiv:2308.06559`), Section 5:
  - `\label{Thm:AxB_i}` (`L819–875`):
    `iSupProdCommonTransversal_mem_commonTransversals`,
    `iSupProdCommonTransversal_mem_commonTransversals_of_sup_eq_top`,
    `commonTransversals_insert_nonempty_of_disjoint_iSup`.
  - Unlabelled corollary (`L881–886`):
    `pairProdCommonTransversal_mem_commonTransversals`,
    `pairProdCommonTransversal_mem_commonTransversals_of_sup_eq_top`,
    `commonTransversals_finThree_nonempty_of_disjoint_sup`.
  - Unlabelled final theorem (`L897–944`):
    `oddPrimePowerCyclicSet`, `oddPrimePowerCyclicSet_def`, `mem_oddPrimePowerCyclicSet_iff`,
    `disjoint_left_right_of_zpowers_pow_eq_mul`, `oddPrimePowerCyclicSet_mem_commonTransversals`,
    `exists_generators_and_commonTransversal_odd_prime_pow`.

## Implementation notes

* In `\label{Thm:AxB_i}` (`L819–824`), choosing $b \in B_1$ (`L831`) uses a nonempty family
  (`i₀ : ι`); `commonTransversals_insert_nonempty_of_disjoint_iSup` handles the empty-index case
  (`IsEmpty ι`) separately.
* In the final theorem (`L897–907`), once generators `a, b, c` satisfy
  $a^{p^{n-m}} = (bc)^{p^{n-m}}$, the conditions $A \cap B = 1$ and $A \cap C = 1$ follow
  automatically from $B \cap C = 1$ and $|A \cap BC| = p^m$
  (`disjoint_left_right_of_zpowers_pow_eq_mul`). Accordingly,
  `oddPrimePowerCyclicSet_mem_commonTransversals` omits those two redundant disjointness
  hypotheses, while `exists_generators_and_commonTransversal_odd_prime_pow` (`L910`) retains both
  to construct such generators `b, c`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup
open scoped Pointwise

/-! ### Private helpers -/

private lemma iSup_option_elim' {α ι : Type*} [CompleteLattice α] (a : α) (b : ι → α) :
    (⨆ o : Option ι, Option.elim' a b o) = a ⊔ ⨆ i, b i := by
  refine le_antisymm (iSup_le fun o ↦ ?_) (sup_le (le_iSup (Option.elim' a b) none) ?_)
  · cases o with
    | none => exact le_sup_left
    | some i => exact le_sup_of_le_right (le_iSup b i)
  · exact iSup_le fun i ↦ le_iSup (Option.elim' a b) (some i)

private lemma iSup_finTwo {α : Type*} [CompleteLattice α] (f : Fin 2 → α) :
    (⨆ i : Fin 2, f i) = f 0 ⊔ f 1 := by
  refine le_antisymm (iSup_le fun i ↦ ?_) (sup_le (le_iSup f 0) (le_iSup f 1))
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

private def finThreeEquivOptionFinTwo : Fin 3 ≃ Option (Fin 2) where
  toFun
    | 0 => none
    | 1 => some 0
    | 2 => some 1
  invFun
    | none => 0
    | some 0 => 1
    | some 1 => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv o := by
    rcases o with _ | i
    · rfl
    · fin_cases i <;> rfl

private lemma map_subgroupCongr_subgroupOf {G : Type*} [Group G] {H K₁ K₂ : Subgroup G}
    (h : K₁ = K₂) :
    (H.subgroupOf K₁).map (MulEquiv.subgroupCongr h).toMonoidHom = H.subgroupOf K₂ := by
  ext x
  simp only [mem_map, mem_subgroupOf, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    exact ⟨(MulEquiv.subgroupCongr h).symm x, hx, (MulEquiv.subgroupCongr h).apply_symm_apply x⟩

private lemma map_subgroupCongr_top_eq {G : Type*} [Group G] {H K : Subgroup G}
    (hK : K = ⊤) (hHK : H ≤ K) :
    (H.subgroupOf K).map ((MulEquiv.subgroupCongr hK).trans Subgroup.topEquiv).toMonoidHom = H := by
  ext g
  simp only [mem_map, mem_subgroupOf, MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply,
    MulEquiv.subgroupCongr_apply, topEquiv_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hg
    exact ⟨⟨g, hHK hg⟩, hg, rfl⟩

private lemma natCard_sup_mul_natCard_inf {G : Type*} [CommGroup G] (H K : Subgroup G) :
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K) = Nat.card H * Nat.card K := by
  have hq : Nat.card (H ⧸ K.subgroupOf H) = Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) :=
    (relIndex_sup_right H K).symm
  have h1 : Nat.card (K.subgroupOf H) * Nat.card (H ⧸ K.subgroupOf H) = Nat.card H :=
    (K.subgroupOf H).card_mul_index
  have h2 : Nat.card (K.subgroupOf (H ⊔ K)) * Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K)) =
      Nat.card ↥(H ⊔ K) :=
    (K.subgroupOf (H ⊔ K)).card_mul_index
  have hHK : Nat.card (K.subgroupOf H) = Nat.card ↥(H ⊓ K) := by
    rw [Nat.card_congr ((K.subgroupOf H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv,
      subgroupOf_map_subtype, inf_comm]
  have hK : Nat.card (K.subgroupOf (H ⊔ K)) = Nat.card K :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)).toEquiv
  calc
    Nat.card ↥(H ⊔ K) * Nat.card ↥(H ⊓ K)
      = (Nat.card (K.subgroupOf (H ⊔ K)) * Nat.card (↥(H ⊔ K) ⧸ K.subgroupOf (H ⊔ K))) *
          Nat.card (K.subgroupOf H) := by rw [h2, hHK]
    _ = (Nat.card (K.subgroupOf H) * Nat.card (H ⧸ K.subgroupOf H)) *
          Nat.card (K.subgroupOf (H ⊔ K)) := by rw [hq]; ring
    _ = Nat.card H * Nat.card K := by rw [h1, hK]

private lemma cancel_mid_one {G : Type*} [CommGroup G] (u v w y z : G) :
    u * ((u * v * w)⁻¹ * (y * z)) * y⁻¹ = (v * w)⁻¹ * z := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private lemma cancel_comm_four {G : Type*} [CommGroup G] (u v w y z : G) :
    ((u * v * w)⁻¹ * (y * z)) * (v * w) * z⁻¹ = u⁻¹ * y := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private lemma cancel_comm_left_pair {G : Type*} [CommGroup G] (a b t x : G) :
    t⁻¹ * (b⁻¹ * x) = (a * b * t)⁻¹ * (a * x) := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-! ### Inserting a disjoint equal-order direct factor -/

section DirectProductExtension

/-- Explicit common transversal construction for inserting a disjoint subgroup `A` into a family
`B : ι → Subgroup G` inside `A ⊔ ⨆ i, B i`, given bijections `Fin m ≃ A`, `Fin m ≃ B i₀` and a
common transversal `T` of `(B i).subgroupOf (⨆ i, B i)` inside `⨆ i, B i`. -/
theorem iSupProdCommonTransversal_mem_commonTransversals
    {G : Type*} [CommGroup G] {ι : Type*} {A : Subgroup G} {B : ι → Subgroup G} {m : ℕ}
    (h_disj : Disjoint A (⨆ i, B i)) (i₀ : ι) (eA : Fin m ≃ A) (eB : Fin m ≃ B i₀)
    {T : Set ↥(⨆ i, B i)}
    (hT : T ∈ commonTransversals (fun i ↦ (B i).subgroupOf (⨆ i, B i))) :
    (A ⊔ ⨆ i, B i).subtype ⁻¹'
      (⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)) ∈
      commonTransversals (fun o ↦ (Option.elim' A B o).subgroupOf (A ⊔ ⨆ i, B i)) := by
  let X : Subgroup G := ⨆ i, B i
  let K : Subgroup G := A ⊔ X
  let D : Set G := ⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)
  have hAK : A ≤ K := le_sup_left
  have hXK : X ≤ K := le_sup_right
  have hBX : ∀ i, B i ≤ X := fun i ↦ le_iSup B i
  have hD_mem : ∀ k : Fin m, ∀ t ∈ T,
      (eA k : G) * (eB k : G) * (t : G) ∈ K := fun k t _ ↦
    K.mul_mem (K.mul_mem (hAK (eA k).2) (hXK (hBX i₀ (eB k).2))) (hXK t.2)
  have hpre_iff : ∀ d : K, d ∈ K.subtype ⁻¹' D ↔
      ∃ k : Fin m, ∃ t ∈ T, (d : G) = (eA k : G) * (eB k : G) * (t : G) := by
    intro d
    simp only [D, Set.mem_preimage, coe_subtype, Set.mem_iUnion, Set.mem_smul_set,
      Set.mem_image, smul_eq_mul]
    constructor
    · rintro ⟨k, _, ⟨t, ht, rfl⟩, hdt⟩
      exact ⟨k, t, ht, by simpa [mul_assoc] using hdt.symm⟩
    · rintro ⟨k, t, ht, hdt⟩
      exact ⟨k, t, ⟨t, ht, rfl⟩, by simpa [mul_assoc] using hdt.symm⟩
  rw [mem_commonTransversals_iff]
  intro o
  rw [isComplement_iff_existsUnique_inv_mul_mem]
  intro g
  obtain ⟨a, ha, x, hx, hax⟩ := mem_sup.mp g.2
  cases o with
  | none =>
    change ∃! d : ↥(K.subtype ⁻¹' D), _
    obtain ⟨⟨t, ht⟩, htx, huniq_t⟩ :=
      isComplement_iff_existsUnique_inv_mul_mem.mp (mem_commonTransversals_iff.mp hT i₀) ⟨x, hx⟩
    let b : B i₀ := ⟨(t : G)⁻¹ * x, mem_subgroupOf.mp htx⟩
    let k : Fin m := eB.symm b
    have hbt : (eB k : G) * (t : G) = x := by
      have hbk : (eB k : G) = (t : G)⁻¹ * x := by simp [k, b]
      rw [hbk, mul_comm ((t : G)⁻¹) x, mul_assoc, inv_mul_cancel, mul_one]
    let d : K := ⟨(eA k : G) * (eB k : G) * (t : G), hD_mem k t ht⟩
    have hd_mem : d ∈ K.subtype ⁻¹' D := (hpre_iff d).mpr ⟨k, t, ht, rfl⟩
    refine ⟨⟨d, hd_mem⟩, ?_, ?_⟩
    · dsimp only
      rw [SetLike.mem_coe, mem_subgroupOf]
      change (d : G)⁻¹ * (g : G) ∈ A
      rw [← hax]
      have heq : (d : G)⁻¹ * (a * x) = (eA k : G)⁻¹ * a := by
        calc
          ((eA k : G) * (eB k : G) * (t : G))⁻¹ * (a * x)
            = ((eA k : G) * ((eB k : G) * (t : G)))⁻¹ * (a * x) := by rw [mul_assoc]
          _ = ((eA k : G) * x)⁻¹ * (a * x) := by rw [hbt]
          _ = (eA k : G)⁻¹ * a * (x⁻¹ * x) := by simp only [mul_inv_rev]; ac_rfl
          _ = (eA k : G)⁻¹ * a := by rw [inv_mul_cancel, mul_one]
      rw [heq]
      exact A.mul_mem (A.inv_mem (eA k).2) ha
    · rintro ⟨d', hd'⟩ hd'_mem
      dsimp only at hd'_mem
      rw [SetLike.mem_coe, mem_subgroupOf] at hd'_mem
      obtain ⟨k', t', ht', hd'eq⟩ := (hpre_iff d').mp hd'
      have hdg : (d' : G)⁻¹ * (g : G) ∈ A := hd'_mem
      let z : G := ((eB k' : G) * (t' : G))⁻¹ * x
      have hzA : z ∈ A := by
        have hzeq : z = (eA k' : G) * ((d' : G)⁻¹ * (g : G)) * a⁻¹ := by
          rw [← hax, hd'eq]
          exact (cancel_mid_one (eA k' : G) (eB k' : G) (t' : G) a x).symm
        rw [hzeq]
        exact A.mul_mem (A.mul_mem (eA k').2 hdg) (A.inv_mem ha)
      have hzX : z ∈ X :=
        X.mul_mem (X.inv_mem (X.mul_mem (hBX i₀ (eB k').2) t'.2)) hx
      have hz1 : z = 1 := mem_bot.mp ((disjoint_iff.mp h_disj) ▸ ⟨hzA, hzX⟩)
      have hbt' : (eB k' : G) * (t' : G) = x := eq_of_inv_mul_eq_one hz1
      have ht'_mem : t'⁻¹ * ⟨x, hx⟩ ∈ (B i₀).subgroupOf X := by
        rw [mem_subgroupOf]
        change (t' : G)⁻¹ * x ∈ B i₀
        rw [← hbt', mul_comm (eB k' : G) (t' : G), inv_mul_cancel_left]
        exact (eB k').2
      have ht'_eq : t' = t := Subtype.ext_iff.mp (huniq_t ⟨t', ht'⟩ ht'_mem)
      have hk'_eq : k' = k := eB.injective <| Subtype.ext <| by
        have hmul : (eB k' : G) * (t : G) = (eB k : G) * (t : G) := by
          calc
            (eB k' : G) * (t : G) = (eB k' : G) * (t' : G) := by rw [ht'_eq]
            _ = x := hbt'
            _ = (eB k : G) * (t : G) := hbt.symm
        exact mul_right_cancel hmul
      exact Subtype.ext (Subtype.ext (by rw [hd'eq, hk'_eq, ht'_eq]))
  | some i =>
    let k : Fin m := eA.symm ⟨a, ha⟩
    have hka : (eA k : G) = a := congrArg Subtype.val (eA.apply_symm_apply ⟨a, ha⟩)
    let bx : X := ⟨(eB k : G)⁻¹ * x, X.mul_mem (X.inv_mem (hBX i₀ (eB k).2)) hx⟩
    obtain ⟨⟨t, ht⟩, htx, huniq_t⟩ :=
      isComplement_iff_existsUnique_inv_mul_mem.mp (mem_commonTransversals_iff.mp hT i) bx
    let d : K := ⟨(eA k : G) * (eB k : G) * (t : G), hD_mem k t ht⟩
    have hd_mem : d ∈ K.subtype ⁻¹' D := (hpre_iff d).mpr ⟨k, t, ht, rfl⟩
    refine ⟨⟨d, hd_mem⟩, ?_, ?_⟩
    · dsimp only
      rw [SetLike.mem_coe, mem_subgroupOf]
      change (d : G)⁻¹ * (g : G) ∈ B i
      have hdeq : (d : G)⁻¹ * (g : G) = (t : G)⁻¹ * ((eB k : G)⁻¹ * x) := by
        rw [← hax]
        simpa only [d, hka] using (cancel_comm_left_pair a (eB k : G) (t : G) x).symm
      rw [hdeq]
      exact mem_subgroupOf.mp htx
    · rintro ⟨d', hd'⟩ hd'_mem
      dsimp only at hd'_mem
      rw [SetLike.mem_coe, mem_subgroupOf] at hd'_mem
      obtain ⟨k', t', ht', hd'eq⟩ := (hpre_iff d').mp hd'
      have hdg : (d' : G)⁻¹ * (g : G) ∈ B i := hd'_mem
      let w : G := (eA k' : G)⁻¹ * a
      have hwA : w ∈ A := A.mul_mem (A.inv_mem (eA k').2) ha
      have hwX : w ∈ X := by
        have hweq : w = ((d' : G)⁻¹ * (g : G)) * ((eB k' : G) * (t' : G)) * x⁻¹ := by
          rw [← hax, hd'eq]
          exact (cancel_comm_four (eA k' : G) (eB k' : G) (t' : G) a x).symm
        rw [hweq]
        exact X.mul_mem (X.mul_mem (hBX i hdg) (X.mul_mem (hBX i₀ (eB k').2) t'.2)) (X.inv_mem hx)
      have hw1 : w = 1 := mem_bot.mp ((disjoint_iff.mp h_disj) ▸ ⟨hwA, hwX⟩)
      have hk'_a : (eA k' : G) = a := eq_of_inv_mul_eq_one hw1
      have hk'_eq : k' = k := eA.injective (Subtype.ext (hk'_a.trans hka.symm))
      have ht'_mem : t'⁻¹ * bx ∈ (B i).subgroupOf X := by
        rw [mem_subgroupOf]
        change (t' : G)⁻¹ * ((eB k : G)⁻¹ * x) ∈ B i
        have hteq : (t' : G)⁻¹ * ((eB k : G)⁻¹ * x) = (d' : G)⁻¹ * (g : G) := by
          rw [← hax, hd'eq, hk'_eq, hka]
          exact cancel_comm_left_pair a (eB k : G) (t' : G) x
        rw [hteq]
        exact hdg
      have ht'_eq : t' = t := Subtype.ext_iff.mp (huniq_t ⟨t', ht'⟩ ht'_mem)
      exact Subtype.ext (Subtype.ext (by rw [hd'eq, hk'_eq, ht'_eq]))

/-- Ambient-group form of `iSupProdCommonTransversal_mem_commonTransversals` when
`A ⊔ ⨆ i, B i = ⊤`. -/
theorem iSupProdCommonTransversal_mem_commonTransversals_of_sup_eq_top
    {G : Type*} [CommGroup G] {ι : Type*} {A : Subgroup G} {B : ι → Subgroup G} {m : ℕ}
    (h_top : A ⊔ ⨆ i, B i = ⊤) (h_disj : Disjoint A (⨆ i, B i))
    (i₀ : ι) (eA : Fin m ≃ A) (eB : Fin m ≃ B i₀)
    {T : Set ↥(⨆ i, B i)}
    (hT : T ∈ commonTransversals (fun i ↦ (B i).subgroupOf (⨆ i, B i))) :
    (⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)) ∈
      commonTransversals (Option.elim' A B) := by
  let K : Subgroup G := A ⊔ ⨆ i, B i
  let D : Set G := ⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)
  let e : K ≃* G := (MulEquiv.subgroupCongr h_top).trans Subgroup.topEquiv
  have hK := image_mem_commonTransversals_of_mulEquiv e
    (iSupProdCommonTransversal_mem_commonTransversals h_disj i₀ eA eB hT)
  have himg : e '' (K.subtype ⁻¹' D) = D := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, coe_subtype, e, MulEquiv.trans_apply,
      MulEquiv.subgroupCongr_apply, topEquiv_apply]
    refine ⟨fun ⟨_, hx, hxeq⟩ ↦ hxeq ▸ hx, fun hg ↦ ?_⟩
    exact ⟨⟨g, show g ∈ A ⊔ ⨆ i, B i by rw [h_top]; exact mem_top g⟩, hg, rfl⟩
  have hsub : (fun o ↦ ((Option.elim' A B o).subgroupOf K).map (e : K →* G)) =
      Option.elim' A B := funext fun o ↦
    map_subgroupCongr_top_eq h_top
      (show Option.elim' A B o ≤ A ⊔ ⨆ i, B i by rw [h_top]; exact le_top)
  rw [himg, hsub] at hK
  exact hK

/-- If `A` and `B i` are finite subgroups of the same order `m` in a finite abelian group `G`,
`A` is disjoint from `⨆ i, B i`, and the family `B` admits a common transversal inside
`⨆ i, B i`, then `Option.elim' A B` admits a common transversal in `G`. -/
theorem commonTransversals_insert_nonempty_of_disjoint_iSup
    {G : Type*} [CommGroup G] [Finite G] {ι : Type*}
    {A : Subgroup G} {B : ι → Subgroup G} {m : ℕ}
    (hA : Nat.card A = m) (hB : ∀ i, Nat.card (B i) = m)
    (h_disj : Disjoint A (⨆ i, B i))
    (h_tr : (commonTransversals (fun i ↦ (B i).subgroupOf (⨆ i, B i))).Nonempty) :
    (commonTransversals (Option.elim' A B)).Nonempty := by
  rcases isEmpty_or_nonempty ι with hι | hne
  · refine ⟨Set.range (Quotient.out : G ⧸ A → G), ?_⟩
    rw [mem_commonTransversals_iff]
    intro o
    cases o with
    | none => exact isComplement_range_left QuotientGroup.out_eq'
    | some i => exact hι.elim i
  · obtain ⟨i₀⟩ := hne
    obtain ⟨T, hT⟩ := h_tr
    let eA : Fin m ≃ A := (Finite.equivFinOfCardEq hA).symm
    let eB : Fin m ≃ B i₀ := (Finite.equivFinOfCardEq (hB i₀)).symm
    have hK := iSupProdCommonTransversal_mem_commonTransversals h_disj i₀ eA eB hT
    let φ : ↥(A ⊔ ⨆ i, B i) ≃* ↥(⨆ o : Option ι, Option.elim' A B o) :=
      MulEquiv.subgroupCongr (iSup_option_elim' A B).symm
    have hK' := image_mem_commonTransversals_of_mulEquiv φ hK
    have hsub : (fun o ↦ ((Option.elim' A B o).subgroupOf (A ⊔ ⨆ i, B i)).map (φ : _ →* _)) =
        (fun o ↦ (Option.elim' A B o).subgroupOf (⨆ o, Option.elim' A B o)) :=
      funext fun _ ↦ map_subgroupCongr_subgroupOf (iSup_option_elim' A B).symm
    rw [hsub] at hK'
    exact (commonTransversals_nonempty_iff_iSup (Option.elim' A B)).mpr ⟨_, hK'⟩

end DirectProductExtension

/-! ### Three-subgroup corollary -/

section ThreeSubgroups

/-- Explicit common transversal of `A`, `B`, and `C` inside `A ⊔ B ⊔ C` built from a common
transversal `T` of `B` and `C` inside `B ⊔ C` and bijections `Fin m ≃ A` and `Fin m ≃ B`, assuming
`Disjoint A (B ⊔ C)`. -/
theorem pairProdCommonTransversal_mem_commonTransversals
    {G : Type*} [CommGroup G] {A B C : Subgroup G} {m : ℕ}
    (h_disj : Disjoint A (B ⊔ C)) (eA : Fin m ≃ A) (eB : Fin m ≃ B)
    {T : Set ↥(B ⊔ C)}
    (hT : T ∈ commonTransversals ![B.subgroupOf (B ⊔ C), C.subgroupOf (B ⊔ C)]) :
    (A ⊔ B ⊔ C).subtype ⁻¹'
      (⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)) ∈
      commonTransversals (fun i : Fin 3 ↦ (![A, B, C] i).subgroupOf (A ⊔ B ⊔ C)) := by
  let B₂ : Fin 2 → Subgroup G := ![B, C]
  have hBC : (⨆ i : Fin 2, B₂ i) = B ⊔ C := iSup_finTwo B₂
  have hABC : A ⊔ (⨆ i : Fin 2, B₂ i) = A ⊔ B ⊔ C := by rw [hBC, sup_assoc]
  have h_disj' : Disjoint A (⨆ i : Fin 2, B₂ i) := hBC.symm ▸ h_disj
  let φBC : ↥(B ⊔ C) ≃* ↥(⨆ i : Fin 2, B₂ i) := MulEquiv.subgroupCongr hBC.symm
  have hT' : φBC '' T ∈ commonTransversals (fun i : Fin 2 ↦ (B₂ i).subgroupOf (⨆ i, B₂ i)) := by
    have himg := image_mem_commonTransversals_of_mulEquiv φBC hT
    have hmap : (fun i : Fin 2 ↦
          ((![B.subgroupOf (B ⊔ C), C.subgroupOf (B ⊔ C)] i).map (φBC : _ →* _))) =
        (fun i : Fin 2 ↦ (B₂ i).subgroupOf (⨆ i, B₂ i)) := funext fun i ↦ by
      fin_cases i
      · exact map_subgroupCongr_subgroupOf hBC.symm
      · exact map_subgroupCongr_subgroupOf hBC.symm
    rwa [hmap] at himg
  have hbase := iSupProdCommonTransversal_mem_commonTransversals h_disj' 0 eA eB hT'
  have hval : Subtype.val '' (φBC '' T) = Subtype.val '' T := by
    rw [← Set.image_comp]
    rfl
  rw [hval] at hbase
  let D : Set G := ⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)
  let φABC : ↥(A ⊔ ⨆ i : Fin 2, B₂ i) ≃* ↥(A ⊔ B ⊔ C) := MulEquiv.subgroupCongr hABC
  have himg := image_mem_commonTransversals_of_mulEquiv φABC hbase
  have himg_set : φABC '' ((A ⊔ ⨆ i, B₂ i).subtype ⁻¹' D) = (A ⊔ B ⊔ C).subtype ⁻¹' D := by
    ext ⟨x, hx⟩
    simp only [Set.mem_image, Set.mem_preimage, coe_subtype]
    constructor
    · rintro ⟨⟨y, hy⟩, hyD, hyx⟩
      have hvy : y = x := congrArg Subtype.val hyx
      rwa [← hvy]
    · intro hxD
      exact ⟨⟨x, hABC.symm ▸ hx⟩, hxD, rfl⟩
  have hmap' : (fun o : Option (Fin 2) ↦
        ((Option.elim' A B₂ o).subgroupOf (A ⊔ ⨆ i, B₂ i)).map (φABC : _ →* _)) =
      (fun o ↦ (Option.elim' A B₂ o).subgroupOf (A ⊔ B ⊔ C)) :=
    funext fun _ ↦ map_subgroupCongr_subgroupOf hABC
  change φABC '' ((A ⊔ ⨆ i, B₂ i).subtype ⁻¹' D) ∈ _ at himg
  rw [himg_set, hmap'] at himg
  have hcomp : (fun i : Fin 3 ↦ (![A, B, C] i).subgroupOf (A ⊔ B ⊔ C)) =
      (fun o ↦ (Option.elim' A B₂ o).subgroupOf (A ⊔ B ⊔ C)) ∘ finThreeEquivOptionFinTwo := by
    funext i
    fin_cases i <;> rfl
  change (A ⊔ B ⊔ C).subtype ⁻¹' D ∈ commonTransversals _
  rw [hcomp, commonTransversals_reindex finThreeEquivOptionFinTwo]
  exact himg

/-- Ambient-group form of `pairProdCommonTransversal_mem_commonTransversals` when
`A ⊔ B ⊔ C = ⊤`. -/
theorem pairProdCommonTransversal_mem_commonTransversals_of_sup_eq_top
    {G : Type*} [CommGroup G] {A B C : Subgroup G} {m : ℕ}
    (h_top : A ⊔ B ⊔ C = ⊤) (h_disj : Disjoint A (B ⊔ C)) (eA : Fin m ≃ A) (eB : Fin m ≃ B)
    {T : Set ↥(B ⊔ C)}
    (hT : T ∈ commonTransversals ![B.subgroupOf (B ⊔ C), C.subgroupOf (B ⊔ C)]) :
    (⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)) ∈
      commonTransversals ![A, B, C] := by
  let K : Subgroup G := A ⊔ B ⊔ C
  let D : Set G := ⋃ k : Fin m, ((eA k : G) * (eB k : G)) • (Subtype.val '' T)
  let e : K ≃* G := (MulEquiv.subgroupCongr h_top).trans Subgroup.topEquiv
  have hK := image_mem_commonTransversals_of_mulEquiv e
    (pairProdCommonTransversal_mem_commonTransversals h_disj eA eB hT)
  have himg : e '' (K.subtype ⁻¹' D) = D := by
    ext g
    simp only [Set.mem_image, Set.mem_preimage, coe_subtype, e, MulEquiv.trans_apply,
      MulEquiv.subgroupCongr_apply, topEquiv_apply]
    refine ⟨fun ⟨_, hx, hxeq⟩ ↦ hxeq ▸ hx, fun hg ↦ ?_⟩
    exact ⟨⟨g, show g ∈ A ⊔ B ⊔ C by rw [h_top]; exact mem_top g⟩, hg, rfl⟩
  have hsub : (fun i : Fin 3 ↦ ((![A, B, C] i).subgroupOf K).map (e : K →* G)) = ![A, B, C] :=
    funext fun i ↦
      map_subgroupCongr_top_eq h_top (show ![A, B, C] i ≤ A ⊔ B ⊔ C by rw [h_top]; exact le_top)
  rw [himg, hsub] at hK
  exact hK

/-- Any three subgroups `A, B, C` of the same order in a finite abelian group `G` satisfying
`Disjoint A (B ⊔ C)` admit a common left transversal in `G`. -/
theorem commonTransversals_finThree_nonempty_of_disjoint_sup
    {G : Type*} [CommGroup G] [Finite G] {A B C : Subgroup G}
    (h_disj : Disjoint A (B ⊔ C)) (hAB : Nat.card A = Nat.card B)
    (hBC : Nat.card B = Nat.card C) :
    (commonTransversals ![A, B, C]).Nonempty := by
  let B₂ : Fin 2 → Subgroup G := ![B, C]
  have hB₂_sup : (⨆ i : Fin 2, B₂ i) = B ⊔ C := iSup_finTwo B₂
  let B' : Subgroup ↥(B ⊔ C) := B.subgroupOf (B ⊔ C)
  let C' : Subgroup ↥(B ⊔ C) := C.subgroupOf (B ⊔ C)
  have hB'_card : Nat.card B' = Nat.card B :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_left : B ≤ B ⊔ C)).toEquiv
  have hC'_card : Nat.card C' = Nat.card C :=
    Nat.card_congr (subgroupOfEquivOfLe (le_sup_right : C ≤ B ⊔ C)).toEquiv
  have hidx : B'.index = C'.index := by
    have hmul : Nat.card B' * B'.index = Nat.card B' * C'.index := by
      calc
        Nat.card B' * B'.index = Nat.card ↥(B ⊔ C) := B'.card_mul_index
        _ = Nat.card C' * C'.index := C'.card_mul_index.symm
        _ = Nat.card B' * C'.index := by rw [hC'_card, ← hBC, ← hB'_card]
    exact Nat.mul_left_cancel Nat.card_pos hmul
  obtain ⟨T, hT, -⟩ := exists_mem_commonTransversals_pair_of_index_eq hidx
  let φ : ↥(B ⊔ C) ≃* ↥(⨆ i : Fin 2, B₂ i) := MulEquiv.subgroupCongr hB₂_sup.symm
  have hT' : φ '' T ∈ commonTransversals (fun i : Fin 2 ↦ (B₂ i).subgroupOf (⨆ i, B₂ i)) := by
    have himg := image_mem_commonTransversals_of_mulEquiv φ hT
    have hmap : (fun i : Fin 2 ↦ ((![B', C'] i).map (φ : _ →* _))) =
        (fun i : Fin 2 ↦ (B₂ i).subgroupOf (⨆ i, B₂ i)) := funext fun i ↦ by
      fin_cases i
      · exact map_subgroupCongr_subgroupOf hB₂_sup.symm
      · exact map_subgroupCongr_subgroupOf hB₂_sup.symm
    rwa [hmap] at himg
  have h_disj' : Disjoint A (⨆ i : Fin 2, B₂ i) := hB₂_sup.symm ▸ h_disj
  have hB_card : ∀ i : Fin 2, Nat.card (B₂ i) = Nat.card A := fun i ↦ by
    fin_cases i
    · exact hAB.symm
    · exact (hAB.trans hBC).symm
  obtain ⟨D, hD⟩ := commonTransversals_insert_nonempty_of_disjoint_iSup rfl hB_card h_disj' ⟨_, hT'⟩
  refine ⟨D, ?_⟩
  have hcomp : (![A, B, C] : Fin 3 → Subgroup G) =
      Option.elim' A B₂ ∘ finThreeEquivOptionFinTwo := by
    funext i
    fin_cases i <;> rfl
  rw [hcomp, commonTransversals_reindex finThreeEquivOptionFinTwo]
  exact hD

end ThreeSubgroups

/-! ### Explicit odd prime-power cyclic common transversal -/

section OddPrimePowerCyclic

/-- Explicit subset
`{a ^ i * b ^ (j - i) * c ^ (-j) | i ∈ Finset.Icc 1 r, j ∈ Finset.Icc 1 N}` of a group `G`,
using integer exponents so `j - i` and `-j` do not truncate in `ℕ`. -/
def oddPrimePowerCyclicSet {G : Type*} [Group G] (a b c : G) (r N : ℕ) : Set G :=
  {g : G | ∃ i ∈ Finset.Icc 1 r, ∃ j ∈ Finset.Icc 1 N,
    g = a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ))}

/-- Definitional unfolding of `oddPrimePowerCyclicSet`. -/
theorem oddPrimePowerCyclicSet_def {G : Type*} [Group G] (a b c : G) (r N : ℕ) :
    oddPrimePowerCyclicSet a b c r N =
      {g : G | ∃ i ∈ Finset.Icc 1 r, ∃ j ∈ Finset.Icc 1 N,
        g = a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ))} := (rfl)

/-- Membership characterization of `oddPrimePowerCyclicSet`. -/
@[simp, grind =]
theorem mem_oddPrimePowerCyclicSet_iff {G : Type*} [Group G] {a b c : G} {r N : ℕ} {g : G} :
    g ∈ oddPrimePowerCyclicSet a b c r N ↔
      ∃ i ∈ Finset.Icc 1 r, ∃ j ∈ Finset.Icc 1 N,
        g = a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ)) := (Iff.rfl)

private lemma le_of_natCard_inf_eq_pow {G : Type*} [Group G] {p n m : ℕ}
    (hp : p.Prime) {A B C : Subgroup G}
    (hA_card : Nat.card A = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m) :
    m ≤ n := by
  have hdvd : p ^ m ∣ p ^ n := by
    rw [← hABC_card, ← hA_card]
    exact card_dvd_of_le inf_le_left
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd

private lemma zpowers_pow_eq_of_card {G : Type*} [Group G] [Finite G] {p n m : ℕ}
    (hp : p.Prime) (hmn : m ≤ n) {A H : Subgroup G} {a : G}
    (ha : Subgroup.zpowers a = A) (hA_card : Nat.card A = p ^ n)
    (hHA : H ≤ A) (hH_card : Nat.card H = p ^ m) :
    H = Subgroup.zpowers (a ^ (p ^ (n - m))) := by
  have ha_ord : orderOf a = p ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hle : H ≤ Subgroup.zpowers (a ^ (p ^ (n - m))) := by
    intro x hx
    have hxH : x ∈ H := hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (ha ▸ hHA hxH)
    have hx_pow : (a ^ k) ^ (p ^ m) = 1 := by
      have hx_coe : orderOf (a ^ k) ∣ p ^ m := hH_card ▸ Subgroup.orderOf_dvd_natCard H hxH
      exact orderOf_dvd_iff_pow_eq_one.mp hx_coe
    rw [← zpow_natCast, ← zpow_mul] at hx_pow
    have hdvd : (p ^ n : ℤ) ∣ k * (p ^ m : ℤ) := by
      have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hx_pow
      rw [ha_ord, Nat.cast_pow] at h1
      simpa [Nat.cast_pow] using h1
    have hsplit : (p ^ n : ℤ) = (p ^ (n - m) : ℤ) * (p ^ m : ℤ) := by
      exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hmn] : p ^ n = p ^ (n - m) * p ^ m)
    rw [hsplit] at hdvd
    have hpm_ne : (p ^ m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (pow_ne_zero m hp.ne_zero)
    obtain ⟨q, hq⟩ := (Int.mul_dvd_mul_iff_right hpm_ne).mp hdvd
    rw [mem_zpowers_iff]
    refine ⟨q, ?_⟩
    rw [hq, ← zpow_natCast, ← zpow_mul]
    simp [Nat.cast_pow]
  have hcard_eq : Nat.card (Subgroup.zpowers (a ^ (p ^ (n - m)))) = Nat.card H := by
    rw [Nat.card_zpowers, orderOf_pow, ha_ord, hH_card]
    have hdvd_pow : p ^ (n - m) ∣ p ^ n := Nat.pow_dvd_pow p (Nat.sub_le n m)
    rw [Nat.gcd_eq_right hdvd_pow]
    have hsplit : p ^ n = p ^ (n - m) * p ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    nth_rw 1 [hsplit]
    rw [Nat.mul_div_cancel_left _ (pow_pos hp.pos _)]
  exact eq_of_le_of_card_ge hle hcard_eq.le

private lemma eq_of_mem_Icc_of_dvd_sub {i u R : ℕ}
    (hi : i ∈ Finset.Icc 1 R) (hu : u ∈ Finset.Icc 1 R)
    (hdvd : (R : ℤ) ∣ (i : ℤ) - (u : ℤ)) :
    i = u := by
  have hi' := Finset.mem_Icc.mp hi
  have hu' := Finset.mem_Icc.mp hu
  have hzero : (i : ℤ) - (u : ℤ) = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd hdvd
    rw [abs_lt]
    constructor <;> omega
  omega

private lemma isComplement_range_of_bijective_mk {G α : Type*} [Group G] (H : Subgroup G)
    (φ : α → G) (hbij : Function.Bijective fun x : α ↦ (φ x : G ⧸ H)) :
    IsComplement (Set.range φ) (H : Set G) := by
  let e : α ≃ G ⧸ H := Equiv.ofBijective _ hbij
  rw [← e.symm.surjective.range_comp φ]
  exact isComplement_range_left fun q ↦ by
    change (φ (e.symm q) : G ⧸ H) = q
    exact e.apply_symm_apply q

private lemma disjoint_of_zpowers_pow_eq_mul_aux {G : Type*} [CommGroup G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {A B C : Subgroup G} (hBC : Disjoint B C)
    (hA_card : Nat.card A = p ^ n) (hC_card : Nat.card C = p ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m) {a b c : G}
    (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) (hrel : a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))) :
    Disjoint A B := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hbot : A ⊓ (B ⊔ C) = ⊥ := card_eq_one.mp (by simpa using hABC_card)
    exact disjoint_iff.mpr (le_bot_iff.mp (hbot ▸ inf_le_inf_left A le_sup_left))
  · have hn_pos : 0 < n := lt_of_lt_of_le hm_pos hmn
    rw [disjoint_iff]
    by_contra hne
    have hinf_le : A ⊓ B ≤ A := inf_le_left
    have hdvd : Nat.card ↥(A ⊓ B) ∣ p ^ n := hA_card ▸ card_dvd_of_le hinf_le
    obtain ⟨k, hk_le, hk_card⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_zero : k = 0 := by omega
      rw [hk_zero, pow_zero] at hk_card
      exact hne (card_eq_one.mp hk_card)
    have hAB_eq := zpowers_pow_eq_of_card hp hk_le ha hA_card hinf_le hk_card
    have hmemB : a ^ (p ^ (n - 1)) ∈ B := by
      have hpow_mem : (a ^ (p ^ (n - k))) ^ (p ^ (k - 1)) ∈ A ⊓ B :=
        hAB_eq ▸ Subgroup.pow_mem _ (mem_zpowers _) _
      have hexp : (n - k) + (k - 1) = n - 1 := by omega
      rw [← pow_mul, ← pow_add, hexp] at hpow_mem
      exact hpow_mem.2
    have hrel_pow : a ^ (p ^ (n - 1)) = b ^ (p ^ (n - 1)) * c ^ (p ^ (n - 1)) := by
      have hexp : (n - m) + (m - 1) = n - 1 := by omega
      calc
        a ^ (p ^ (n - 1)) = (a ^ (p ^ (n - m))) ^ (p ^ (m - 1)) := by
          rw [← pow_mul, ← pow_add, hexp]
        _ = ((b * c) ^ (p ^ (n - m))) ^ (p ^ (m - 1)) := by rw [hrel]
        _ = (b * c) ^ (p ^ (n - 1)) := by rw [← pow_mul, ← pow_add, hexp]
        _ = b ^ (p ^ (n - 1)) * c ^ (p ^ (n - 1)) := mul_pow _ _ _
    have hc_mem : c ^ (p ^ (n - 1)) ∈ B ⊓ C := by
      refine ⟨?_, C.pow_mem (hc ▸ mem_zpowers c) _⟩
      have hdiv : c ^ (p ^ (n - 1)) = (b ^ (p ^ (n - 1)))⁻¹ * a ^ (p ^ (n - 1)) := by
        rw [hrel_pow, inv_mul_cancel_left]
      rw [hdiv]
      exact B.mul_mem (B.inv_mem (B.pow_mem (hb ▸ mem_zpowers b) _)) hmemB
    have hc1 : c ^ (p ^ (n - 1)) = 1 := mem_bot.mp ((disjoint_iff.mp hBC) ▸ hc_mem)
    have hcdvd := orderOf_dvd_iff_pow_eq_one.mpr hc1
    have hc_ord : orderOf c = p ^ n := by rw [← Nat.card_zpowers, hc, hC_card]
    rw [hc_ord] at hcdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hcdvd
    omega

/-- In the odd prime-power cyclic setting, `a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))`
together with `Disjoint B C` and `Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m` automatically implies
`Disjoint A B` and `Disjoint A C`. -/
theorem disjoint_left_right_of_zpowers_pow_eq_mul
    {G : Type*} [CommGroup G] [Finite G] {p n m : ℕ} (hp : p.Prime)
    {A B C : Subgroup G} (hBC : Disjoint B C)
    (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hC_card : Nat.card C = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a b c : G} (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) (hrel : a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))) :
    Disjoint A B ∧ Disjoint A C := by
  have hmn : m ≤ n := le_of_natCard_inf_eq_pow hp hA_card hABC_card
  refine ⟨disjoint_of_zpowers_pow_eq_mul_aux hp hmn hBC hA_card hC_card hABC_card ha hb hc hrel,
    ?_⟩
  rw [sup_comm] at hABC_card
  rw [mul_comm] at hrel
  exact disjoint_of_zpowers_pow_eq_mul_aux hp hmn hBC.symm hA_card hB_card hABC_card ha hc hb hrel

private lemma oddPrimePowerCyclic_diff_eq {G : Type*} [CommGroup G] (a b c : G) (i j u v : ℕ) :
    (a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ)))⁻¹ *
      (a ^ (u : ℤ) * b ^ ((v : ℤ) - (u : ℤ)) * c ^ (-(v : ℤ))) =
    a ^ ((u : ℤ) - (i : ℤ)) *
      b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
      c ^ ((j : ℤ) - (v : ℤ)) := by
  have hreord : c ^ (j : ℤ) * (b ^ (-((j : ℤ) - (i : ℤ))) * a ^ (-(i : ℤ))) *
        (a ^ (u : ℤ) * b ^ ((v : ℤ) - (u : ℤ)) * c ^ (-(v : ℤ))) =
      (a ^ (-(i : ℤ)) * a ^ (u : ℤ)) *
        (b ^ (-((j : ℤ) - (i : ℤ))) * b ^ ((v : ℤ) - (u : ℤ))) *
        (c ^ (j : ℤ) * c ^ (-(v : ℤ))) := by ac_rfl
  rw [mul_inv_rev, mul_inv_rev, ← zpow_neg, ← zpow_neg, ← zpow_neg, neg_neg, hreord,
    ← zpow_add, ← zpow_add, ← zpow_add]
  rw [show -(i : ℤ) + (u : ℤ) = (u : ℤ) - (i : ℤ) by ring,
    show -((j : ℤ) - (i : ℤ)) + ((v : ℤ) - (u : ℤ)) =
      ((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ)) by ring,
    show (j : ℤ) + -(v : ℤ) = (j : ℤ) - (v : ℤ) by ring]

private lemma oddPrimePowerCyclic_index_eq {G : Type*} [CommGroup G]
    {p n m : ℕ} (hp : p.Prime) {A B C : Subgroup G}
    (hG : A ⊔ B ⊔ C = ⊤) (hBC : Disjoint B C)
    (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hC_card : Nat.card C = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m) :
    ∀ H : Subgroup G, Nat.card H = p ^ n → H.index = p ^ (2 * n - m) := by
  have hBC_card : Nat.card ↥(B ⊔ C) = p ^ (2 * n) := by
    have hmul := natCard_sup_mul_natCard_inf B C
    have hbot : B ⊓ C = ⊥ := disjoint_iff.mp hBC
    rwa [hbot, card_bot, mul_one, hB_card, hC_card, ← pow_add, ← two_mul] at hmul
  have hG_card : Nat.card G = p ^ n * p ^ (2 * n - m) := by
    have hmul := natCard_sup_mul_natCard_inf A (B ⊔ C)
    have htop : A ⊔ (B ⊔ C) = ⊤ := by rw [← sup_assoc, hG]
    rw [htop, card_top, hABC_card, hA_card, hBC_card] at hmul
    have hmn : m ≤ n := le_of_natCard_inf_eq_pow hp hA_card hABC_card
    have hm2 : m ≤ 2 * n := by omega
    have hpow : p ^ n * p ^ (2 * n) = (p ^ n * p ^ (2 * n - m)) * p ^ m := by
      rw [mul_assoc, ← pow_add p (2 * n - m) m, Nat.sub_add_cancel hm2]
    rw [hpow] at hmul
    exact Nat.mul_right_cancel (pow_pos hp.pos m) hmul
  intro H hH
  have hmul := H.card_mul_index
  rw [hH, hG_card] at hmul
  exact Nat.mul_left_cancel (pow_pos hp.pos n) hmul

private lemma oddPrimePowerCyclic_pr_dvd_of_mem_inf {G : Type*} [CommGroup G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {A B C : Subgroup G}
    (hA_card : Nat.card A = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a : G} (ha : Subgroup.zpowers a = A) {k : ℤ} (hk : a ^ k ∈ A ⊓ (B ⊔ C)) :
    (p ^ (n - m) : ℤ) ∣ k := by
  have ha_ord : orderOf a = p ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hABC_eq_a := zpowers_pow_eq_of_card hp hmn ha hA_card inf_le_left hABC_card
  rw [hABC_eq_a, mem_zpowers_iff] at hk
  obtain ⟨t, ht⟩ := hk
  rw [← zpow_natCast, ← zpow_mul] at ht
  have hmod := zpow_eq_zpow_iff_modEq.mp ht.symm
  rw [ha_ord, Int.modEq_iff_dvd] at hmod
  have hmod' : (p ^ n : ℤ) ∣ (p ^ (n - m) : ℤ) * t - k := by
    simpa [Nat.cast_pow] using hmod
  have hpr_dvd_pnZ : (p ^ (n - m) : ℤ) ∣ (p ^ n : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le n m)
  have hd1 := dvd_trans hpr_dvd_pnZ hmod'
  have hd2 : (p ^ (n - m) : ℤ) ∣ (p ^ (n - m) : ℤ) * t := dvd_mul_right _ _
  simpa only [sub_sub_cancel] using dvd_sub hd2 hd1

private lemma oddPrimePowerCyclic_inj_B {G : Type*} [CommGroup G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {A B C : Subgroup G}
    (hBC : Disjoint B C) (hA_card : Nat.card A = p ^ n) (hC_card : Nat.card C = p ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a b c : G} (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) :
    Function.Injective fun x : ↥(Finset.Icc 1 (p ^ (n - m)) ×ˢ Finset.Icc 1 (p ^ n)) ↦
      ((a ^ (x.1.1 : ℤ) * b ^ ((x.1.2 : ℤ) - (x.1.1 : ℤ)) * c ^ (-(x.1.2 : ℤ)) : G) : G ⧸ B) := by
  have hc_ord : orderOf c = p ^ n := by rw [← Nat.card_zpowers, hc, hC_card]
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨u, v⟩, huv⟩ hq
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hmem : (a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ)))⁻¹ *
      (a ^ (u : ℤ) * b ^ ((v : ℤ) - (u : ℤ)) * c ^ (-(v : ℤ))) ∈ B := QuotientGroup.eq.mp hq
  rw [oddPrimePowerCyclic_diff_eq] at hmem
  have hb_mem : b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) ∈ B :=
    B.zpow_mem (hb ▸ mem_zpowers b) _
  have hac_mem : a ^ ((u : ℤ) - (i : ℤ)) * c ^ ((j : ℤ) - (v : ℤ)) ∈ B := by
    have h1 := B.mul_mem hmem (B.inv_mem hb_mem)
    have heq : (a ^ ((u : ℤ) - (i : ℤ)) * b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
          c ^ ((j : ℤ) - (v : ℤ))) *
          (b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))))⁻¹ =
        a ^ ((u : ℤ) - (i : ℤ)) * c ^ ((j : ℤ) - (v : ℤ)) := by
      calc
        _ = a ^ ((u : ℤ) - (i : ℤ)) * c ^ ((j : ℤ) - (v : ℤ)) *
              (b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
                (b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))))⁻¹) := by ac_rfl
        _ = a ^ ((u : ℤ) - (i : ℤ)) * c ^ ((j : ℤ) - (v : ℤ)) := by
          rw [mul_inv_cancel, mul_one]
    rwa [heq] at h1
  have ha_inf : a ^ ((u : ℤ) - (i : ℤ)) ∈ A ⊓ (B ⊔ C) := by
    refine ⟨A.zpow_mem (ha ▸ mem_zpowers a) _, ?_⟩
    have heq : a ^ ((u : ℤ) - (i : ℤ)) =
        (a ^ ((u : ℤ) - (i : ℤ)) * c ^ ((j : ℤ) - (v : ℤ))) * c ^ ((v : ℤ) - (j : ℤ)) := by
      rw [mul_assoc, ← zpow_add]
      simp
    rw [heq]
    exact (B ⊔ C).mul_mem (mem_sup_left hac_mem)
      (mem_sup_right (C.zpow_mem (hc ▸ mem_zpowers c) _))
  have hiu : i = u := (eq_of_mem_Icc_of_dvd_sub hu hi
    (oddPrimePowerCyclic_pr_dvd_of_mem_inf hp hmn hA_card hABC_card ha ha_inf)).symm
  subst hiu
  have hc_mem : c ^ ((j : ℤ) - (v : ℤ)) ∈ B ⊓ C := by
    simp only [sub_self, zpow_zero, one_mul] at hac_mem
    exact ⟨hac_mem, C.zpow_mem (hc ▸ mem_zpowers c) _⟩
  have hc1 : c ^ ((j : ℤ) - (v : ℤ)) = 1 := mem_bot.mp ((disjoint_iff.mp hBC) ▸ hc_mem)
  have hdv_c : (p ^ n : ℤ) ∣ (j : ℤ) - (v : ℤ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hc1
    rw [hc_ord, Nat.cast_pow] at h1
    simpa [Nat.cast_pow] using h1
  have hjv : j = v := eq_of_mem_Icc_of_dvd_sub hj hv hdv_c
  subst hjv
  rfl

private lemma oddPrimePowerCyclic_inj_C {G : Type*} [CommGroup G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {A B C : Subgroup G}
    (hBC : Disjoint B C) (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a b c : G} (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) :
    Function.Injective fun x : ↥(Finset.Icc 1 (p ^ (n - m)) ×ˢ Finset.Icc 1 (p ^ n)) ↦
      ((a ^ (x.1.1 : ℤ) * b ^ ((x.1.2 : ℤ) - (x.1.1 : ℤ)) * c ^ (-(x.1.2 : ℤ)) : G) : G ⧸ C) := by
  have hb_ord : orderOf b = p ^ n := by rw [← Nat.card_zpowers, hb, hB_card]
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨u, v⟩, huv⟩ hq
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hmem : (a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ)))⁻¹ *
      (a ^ (u : ℤ) * b ^ ((v : ℤ) - (u : ℤ)) * c ^ (-(v : ℤ))) ∈ C := QuotientGroup.eq.mp hq
  rw [oddPrimePowerCyclic_diff_eq] at hmem
  have hc_mem : c ^ ((j : ℤ) - (v : ℤ)) ∈ C := C.zpow_mem (hc ▸ mem_zpowers c) _
  have hab_mem : a ^ ((u : ℤ) - (i : ℤ)) *
      b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) ∈ C := by
    have h1 := C.mul_mem hmem (C.inv_mem hc_mem)
    rwa [mul_assoc, mul_inv_cancel, mul_one] at h1
  have ha_inf : a ^ ((u : ℤ) - (i : ℤ)) ∈ A ⊓ (B ⊔ C) := by
    refine ⟨A.zpow_mem (ha ▸ mem_zpowers a) _, ?_⟩
    have heq : a ^ ((u : ℤ) - (i : ℤ)) =
        (a ^ ((u : ℤ) - (i : ℤ)) * b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ)))) *
          b ^ (((j : ℤ) - (i : ℤ)) - ((v : ℤ) - (u : ℤ))) := by
      rw [mul_assoc, ← zpow_add]
      simp
    rw [heq]
    exact (B ⊔ C).mul_mem (mem_sup_right hab_mem)
      (mem_sup_left (B.zpow_mem (hb ▸ mem_zpowers b) _))
  have hiu : i = u := (eq_of_mem_Icc_of_dvd_sub hu hi
    (oddPrimePowerCyclic_pr_dvd_of_mem_inf hp hmn hA_card hABC_card ha ha_inf)).symm
  subst hiu
  have hb_mem : b ^ ((v : ℤ) - (j : ℤ)) ∈ B ⊓ C := by
    simp only [sub_self, zpow_zero, one_mul, sub_sub_sub_cancel_right] at hab_mem
    exact ⟨B.zpow_mem (hb ▸ mem_zpowers b) _, hab_mem⟩
  have hb1 : b ^ ((v : ℤ) - (j : ℤ)) = 1 := mem_bot.mp ((disjoint_iff.mp hBC) ▸ hb_mem)
  have hdv_b : (p ^ n : ℤ) ∣ (v : ℤ) - (j : ℤ) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hb1
    rw [hb_ord, Nat.cast_pow] at h1
    simpa [Nat.cast_pow] using h1
  have hjv : j = v := (eq_of_mem_Icc_of_dvd_sub hv hj hdv_b).symm
  subst hjv
  rfl

private lemma oddPrimePowerCyclic_inj_A {G : Type*} [CommGroup G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2) (hmn : m ≤ n) {A B C : Subgroup G}
    (hBC : Disjoint B C) (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hC_card : Nat.card C = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a b c : G} (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) (hrel : a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))) :
    Function.Injective fun x : ↥(Finset.Icc 1 (p ^ (n - m)) ×ˢ Finset.Icc 1 (p ^ n)) ↦
      ((a ^ (x.1.1 : ℤ) * b ^ ((x.1.2 : ℤ) - (x.1.1 : ℤ)) * c ^ (-(x.1.2 : ℤ)) : G) : G ⧸ A) := by
  let r : ℕ := n - m
  have hb_ord : orderOf b = p ^ n := by rw [← Nat.card_zpowers, hb, hB_card]
  have hc_ord : orderOf c = p ^ n := by rw [← Nat.card_zpowers, hc, hC_card]
  have hABC_eq_bc : A ⊓ (B ⊔ C) = Subgroup.zpowers ((b * c) ^ (p ^ r)) := by
    rw [zpowers_pow_eq_of_card hp hmn ha hA_card inf_le_left hABC_card, hrel]
  have hpr_dvd_pnZ : (p ^ r : ℤ) ∣ (p ^ n : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow p (Nat.sub_le n m)
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨u, v⟩, huv⟩ hq
  obtain ⟨hi, hj⟩ := Finset.mem_product.mp hij
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  have hmem : (a ^ (i : ℤ) * b ^ ((j : ℤ) - (i : ℤ)) * c ^ (-(j : ℤ)))⁻¹ *
      (a ^ (u : ℤ) * b ^ ((v : ℤ) - (u : ℤ)) * c ^ (-(v : ℤ))) ∈ A := QuotientGroup.eq.mp hq
  rw [oddPrimePowerCyclic_diff_eq] at hmem
  have ha_mem : a ^ ((u : ℤ) - (i : ℤ)) ∈ A := A.zpow_mem (ha ▸ mem_zpowers a) _
  have hbc_mem : b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
      c ^ ((j : ℤ) - (v : ℤ)) ∈ A := by
    have h1 := A.mul_mem (A.inv_mem ha_mem) hmem
    rwa [← mul_assoc (a ^ _)⁻¹, ← mul_assoc (a ^ _)⁻¹, inv_mul_cancel, one_mul] at h1
  have hbc_inf : b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
      c ^ ((j : ℤ) - (v : ℤ)) ∈ A ⊓ (B ⊔ C) :=
    ⟨hbc_mem, (B ⊔ C).mul_mem (mem_sup_left (B.zpow_mem (hb ▸ mem_zpowers b) _))
      (mem_sup_right (C.zpow_mem (hc ▸ mem_zpowers c) _))⟩
  rw [hABC_eq_bc, mem_zpowers_iff] at hbc_inf
  obtain ⟨t, ht⟩ := hbc_inf
  rw [← zpow_natCast, ← zpow_mul, mul_zpow] at ht
  have hmul_eq : b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) * c ^ ((j : ℤ) - (v : ℤ)) =
      b ^ ((p ^ r : ℤ) * t) * c ^ ((p ^ r : ℤ) * t) := by
    simpa [Nat.cast_pow] using ht.symm
  have hbc1 : b ^ ((((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t) =
      c ^ ((p ^ r : ℤ) * t - ((j : ℤ) - (v : ℤ))) := by
    rw [zpow_sub b (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) ((p ^ r : ℤ) * t),
      zpow_sub c ((p ^ r : ℤ) * t) ((j : ℤ) - (v : ℤ)), eq_mul_inv_iff_mul_eq]
    calc
      b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) *
          (b ^ ((p ^ r : ℤ) * t))⁻¹ * c ^ ((j : ℤ) - (v : ℤ))
        = (b ^ (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) * c ^ ((j : ℤ) - (v : ℤ))) *
            (b ^ ((p ^ r : ℤ) * t))⁻¹ := by ac_rfl
      _ = (b ^ ((p ^ r : ℤ) * t) * c ^ ((p ^ r : ℤ) * t)) *
            (b ^ ((p ^ r : ℤ) * t))⁻¹ := by rw [hmul_eq]
      _ = c ^ ((p ^ r : ℤ) * t) := by rw [mul_comm (b ^ _) (c ^ _), mul_inv_cancel_right]
  have hB_bot : b ^ ((((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t) = 1 := by
    have hmemBC : b ^ ((((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t) ∈
        B ⊓ C := by
      refine ⟨B.zpow_mem (hb ▸ mem_zpowers b) _, ?_⟩
      rw [hbc1]
      exact C.zpow_mem (hc ▸ mem_zpowers c) _
    exact mem_bot.mp ((disjoint_iff.mp hBC) ▸ hmemBC)
  have hC_bot : c ^ ((p ^ r : ℤ) * t - ((j : ℤ) - (v : ℤ))) = 1 := hbc1 ▸ hB_bot
  have hdvd1 : (p ^ n : ℤ) ∣
      (((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hB_bot
    rw [hb_ord, Nat.cast_pow] at h1
    simpa [Nat.cast_pow] using h1
  have hdvd2 : (p ^ n : ℤ) ∣ (p ^ r : ℤ) * t - ((j : ℤ) - (v : ℤ)) := by
    have h1 := orderOf_dvd_iff_zpow_eq_one.mpr hC_bot
    rw [hc_ord, Nat.cast_pow] at h1
    simpa [Nat.cast_pow] using h1
  have hdvd_iu : (p ^ r : ℤ) ∣ (i : ℤ) - (u : ℤ) := by
    have hd_sub := dvd_sub (dvd_trans hpr_dvd_pnZ hdvd1) (dvd_trans hpr_dvd_pnZ hdvd2)
    have hlin2 : ((((v : ℤ) - (u : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t) -
        ((p ^ r : ℤ) * t - ((j : ℤ) - (v : ℤ))) =
        ((i : ℤ) - (u : ℤ)) - 2 * ((p ^ r : ℤ) * t) := by ring
    rw [hlin2] at hd_sub
    have htwo : (p ^ r : ℤ) ∣ 2 * ((p ^ r : ℤ) * t) := by
      rw [← mul_assoc, mul_comm 2 (p ^ r : ℤ), mul_assoc]
      exact dvd_mul_right _ _
    simpa only [sub_add_cancel] using dvd_add hd_sub htwo
  have hiu : i = u := eq_of_mem_Icc_of_dvd_sub hi hu hdvd_iu
  subst hiu
  have hdvd_two_jv : (p ^ n : ℤ) ∣ 2 * ((j : ℤ) - (v : ℤ)) := by
    have hsum := dvd_add hdvd1 hdvd2
    have hlin : ((((v : ℤ) - (i : ℤ)) - ((j : ℤ) - (i : ℤ))) - (p ^ r : ℤ) * t) +
        ((p ^ r : ℤ) * t - ((j : ℤ) - (v : ℤ))) = -(2 * ((j : ℤ) - (v : ℤ))) := by ring
    rw [hlin, dvd_neg] at hsum
    exact hsum
  have hnp : ¬ p ∣ 2 := fun hd ↦ by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h1 | h2
    · exact hp.ne_one h1
    · exact hp_odd h2
  have hcop : Nat.Coprime (p ^ n) 2 := (hp.coprime_iff_not_dvd.mpr hnp).pow_left n
  have hdvd_jv_nat : p ^ n ∣ ((j : ℤ) - (v : ℤ)).natAbs := by
    have h1 : p ^ n ∣ (2 * ((j : ℤ) - (v : ℤ))).natAbs := Int.natCast_dvd.mp hdvd_two_jv
    rw [Int.natAbs_mul, show (2 : ℤ).natAbs = 2 from rfl] at h1
    exact hcop.dvd_of_dvd_mul_left h1
  have hjv : j = v := eq_of_mem_Icc_of_dvd_sub hj hv (Int.natCast_dvd.mpr hdvd_jv_nat)
  subst hjv
  rfl

/-- For cyclic subgroups `A, B, C` of equal odd prime-power order `p ^ n` generating a finite
abelian group `G` (`A ⊔ B ⊔ C = ⊤`) with `Disjoint B C`, `Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m`, and
generators `a, b, c` satisfying `a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))`, the explicit set
`oddPrimePowerCyclicSet a b c (p ^ (n - m)) (p ^ n)` is a common left transversal of `A`, `B`, and
`C` in `G`. (By `disjoint_left_right_of_zpowers_pow_eq_mul`, `Disjoint A B` and
`Disjoint A C` follow automatically from `hBC`, `hABC_card`, and `hrel`.) -/
theorem oddPrimePowerCyclicSet_mem_commonTransversals
    {G : Type*} [CommGroup G] [Finite G] {p n m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {A B C : Subgroup G} (hG : A ⊔ B ⊔ C = ⊤) (hBC : Disjoint B C)
    (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hC_card : Nat.card C = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m)
    {a b c : G} (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B)
    (hc : Subgroup.zpowers c = C) (hrel : a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))) :
    oddPrimePowerCyclicSet a b c (p ^ (n - m)) (p ^ n) ∈ commonTransversals ![A, B, C] := by
  classical
  let _ := Fintype.ofFinite (G ⧸ A)
  let _ := Fintype.ofFinite (G ⧸ B)
  let _ := Fintype.ofFinite (G ⧸ C)
  have hmn : m ≤ n := le_of_natCard_inf_eq_pow hp hA_card hABC_card
  have hidx_eq := oddPrimePowerCyclic_index_eq hp hG hBC hA_card hB_card hC_card hABC_card
  let S : Finset (ℕ × ℕ) := Finset.Icc 1 (p ^ (n - m)) ×ˢ Finset.Icc 1 (p ^ n)
  let φ : S → G := fun x ↦
    a ^ (x.1.1 : ℤ) * b ^ ((x.1.2 : ℤ) - (x.1.1 : ℤ)) * c ^ (-(x.1.2 : ℤ))
  have hrange : Set.range φ = oddPrimePowerCyclicSet a b c (p ^ (n - m)) (p ^ n) := by
    ext g
    simp only [Set.mem_range, Subtype.exists, Prod.exists, S, Finset.mem_product,
      mem_oddPrimePowerCyclicSet_iff, φ]
    exact ⟨fun ⟨i, j, ⟨hi, hj⟩, h⟩ ↦ ⟨i, hi, j, hj, h.symm⟩,
      fun ⟨i, hi, j, hj, h⟩ ↦ ⟨i, j, ⟨hi, hj⟩, h.symm⟩⟩
  have hcard_S : Fintype.card S = p ^ (2 * n - m) := by
    rw [Fintype.card_coe, Finset.card_product, Nat.card_Icc, Nat.card_Icc]
    simp only [Nat.add_sub_cancel, ← pow_add]
    congr 1
    omega
  rw [← hrange, mem_commonTransversals_iff]
  intro i
  fin_cases i
  · apply isComplement_range_of_bijective_mk A φ
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨oddPrimePowerCyclic_inj_A hp hp_odd hmn hBC hA_card hB_card hC_card hABC_card ha hb hc hrel,
        ?_⟩
    rw [hcard_S, ← Nat.card_eq_fintype_card, ← index_eq_card, hidx_eq A hA_card]
  · apply isComplement_range_of_bijective_mk B φ
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨oddPrimePowerCyclic_inj_B hp hmn hBC hA_card hC_card hABC_card ha hb hc, ?_⟩
    rw [hcard_S, ← Nat.card_eq_fintype_card, ← index_eq_card, hidx_eq B hB_card]
  · apply isComplement_range_of_bijective_mk C φ
    refine (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨oddPrimePowerCyclic_inj_C hp hmn hBC hA_card hB_card hABC_card ha hb hc, ?_⟩
    rw [hcard_S, ← Nat.card_eq_fintype_card, ← index_eq_card, hidx_eq C hC_card]

private lemma exists_generator_of_isCyclic {G : Type*} [Group G] (H : Subgroup G) [IsCyclic H] :
    ∃ h : G, Subgroup.zpowers h = H := by
  obtain ⟨x, hx⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := H)).mp inferInstance
  refine ⟨(x : G), ?_⟩
  have hmap := congrArg (Subgroup.map H.subtype) hx
  simpa only [MonoidHom.map_zpowers, coe_subtype, Subgroup.map_top, range_subtype] using hmap

private lemma orderOf_mul_eq_lcm_of_disjoint {G : Type*} [CommGroup G]
    {B C : Subgroup G} (hBC : Disjoint B C) {x y : G} (hx : x ∈ B) (hy : y ∈ C) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, mul_pow]
    have hx1 : x ^ Nat.lcm (orderOf x) (orderOf y) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
    have hy1 : y ^ Nat.lcm (orderOf x) (orderOf y) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
    rw [hx1, hy1, mul_one]
  · refine Nat.lcm_dvd ?_ ?_ <;> rw [orderOf_dvd_iff_pow_eq_one]
    · have hpow : (x * y) ^ orderOf (x * y) = 1 := pow_orderOf_eq_one _
      rw [mul_pow, mul_eq_one_iff_eq_inv] at hpow
      have hmem : x ^ orderOf (x * y) ∈ B ⊓ C := by
        refine ⟨B.pow_mem hx _, ?_⟩
        rw [hpow]
        exact C.inv_mem (C.pow_mem hy _)
      exact mem_bot.mp ((disjoint_iff.mp hBC) ▸ hmem)
    · have hpow : (x * y) ^ orderOf (x * y) = 1 := pow_orderOf_eq_one _
      rw [mul_pow, mul_eq_one_iff_inv_eq] at hpow
      have hmem : y ^ orderOf (x * y) ∈ B ⊓ C := by
        refine ⟨?_, C.pow_mem hy _⟩
        rw [← hpow]
        exact B.inv_mem (B.pow_mem hx _)
      exact mem_bot.mp ((disjoint_iff.mp hBC) ▸ hmem)

private lemma orderOf_component_eq_of_disjoint {G : Type*} [CommGroup G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {A C : Subgroup G}
    (hAC : Disjoint A C) {a x y : G} (ha : Subgroup.zpowers a = A)
    (ha_ord : orderOf a = p ^ n) (hyC : y ∈ C) (hxy : a ^ (p ^ (n - m)) = x * y)
    (hx_dvd : orderOf x ∣ p ^ m) :
    orderOf x = p ^ m := by
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp hx_dvd
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hk0 : k = 0 := by omega
    rw [hk, hk0]
  · by_contra hne
    have hk_lt : k < m := lt_of_le_of_ne hk_le fun h ↦ hne (by rw [hk, h])
    have hx_pow : x ^ (p ^ (m - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow p (by omega))
    have ha_pow : a ^ (p ^ (n - 1)) = y ^ (p ^ (m - 1)) := by
      have hadd : (n - m) + (m - 1) = n - 1 := by omega
      calc
        a ^ (p ^ (n - 1)) = (a ^ (p ^ (n - m))) ^ (p ^ (m - 1)) := by
          rw [← pow_mul, ← pow_add, hadd]
        _ = x ^ (p ^ (m - 1)) * y ^ (p ^ (m - 1)) := by rw [hxy, mul_pow]
        _ = y ^ (p ^ (m - 1)) := by rw [hx_pow, one_mul]
    have ha_inf : a ^ (p ^ (n - 1)) ∈ A ⊓ C := by
      refine ⟨A.pow_mem (ha ▸ mem_zpowers a) _, ?_⟩
      rw [ha_pow]
      exact C.pow_mem hyC _
    have ha_1 : a ^ (p ^ (n - 1)) = 1 := mem_bot.mp ((disjoint_iff.mp hAC) ▸ ha_inf)
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr ha_1
    rw [ha_ord] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega

private lemma exists_generator_pow_eq_of_orderOf {G : Type*} [Group G] [Finite G]
    {p n m : ℕ} (hp : p.Prime) (hmn : m ≤ n) {B : Subgroup G} {b₀ x : G}
    (hb₀ : Subgroup.zpowers b₀ = B) (hB_card : Nat.card B = p ^ n)
    (hx : x ∈ B) (hx_ord : orderOf x = p ^ m) :
    ∃ b : G, Subgroup.zpowers b = B ∧ b ^ (p ^ (n - m)) = x := by
  have hb₀_ord : orderOf b₀ = p ^ n := by rw [← Nat.card_zpowers, hb₀, hB_card]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp (by simpa using hx_ord)
    refine ⟨b₀, hb₀, ?_⟩
    rw [Nat.sub_zero, ← hb₀_ord, pow_orderOf_eq_one, hx1]
  · obtain ⟨u, hu⟩ := mem_powers_iff_mem_zpowers.mpr (hb₀ ▸ hx)
    dsimp only at hu
    have hdiv : p ^ n / Nat.gcd (p ^ n) u = p ^ m := by
      rw [← hb₀_ord, ← orderOf_pow, hu, hx_ord]
    have hgcd_mul : Nat.gcd (p ^ n) u * p ^ m = p ^ n := by
      have hdvd : Nat.gcd (p ^ n) u ∣ p ^ n := Nat.gcd_dvd_left _ _
      calc
        Nat.gcd (p ^ n) u * p ^ m = Nat.gcd (p ^ n) u * (p ^ n / Nat.gcd (p ^ n) u) := by
          rw [hdiv]
        _ = p ^ n := Nat.mul_div_cancel' hdvd
    have hgcd : Nat.gcd (p ^ n) u = p ^ (n - m) := by
      have hsplit : p ^ n = p ^ (n - m) * p ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmn]
      nth_rw 2 [hsplit] at hgcd_mul
      exact Nat.mul_right_cancel (pow_pos hp.pos m) hgcd_mul
    obtain ⟨s, hs⟩ := hgcd ▸ Nat.gcd_dvd_right (p ^ n) u
    have hndvd : ¬ p ∣ s := by
      rintro ⟨t, rfl⟩
      have hdvd_u : p ^ (n - m + 1) ∣ u := by
        refine ⟨t, ?_⟩
        rw [hs, pow_succ]
        ring
      have hdvd_pn : p ^ (n - m + 1) ∣ p ^ n := Nat.pow_dvd_pow p (by omega)
      have hdvd_gcd : p ^ (n - m + 1) ∣ p ^ (n - m) := hgcd ▸ Nat.dvd_gcd hdvd_pn hdvd_u
      have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd_gcd
      omega
    have hcop : Nat.Coprime s (p ^ n) := ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right n
    refine ⟨b₀ ^ s, ?_, ?_⟩
    · apply le_antisymm
      · rw [← hb₀, Subgroup.zpowers_le]
        exact Subgroup.pow_mem _ (Subgroup.mem_zpowers b₀) s
      · rw [← hb₀, Subgroup.zpowers_le]
        exact mem_zpowers_pow_iff.mpr (hb₀_ord ▸ hcop)
    · rw [← pow_mul, mul_comm s (p ^ (n - m)), ← hs, hu]

/-- Given cyclic subgroups `A, B, C` of equal odd prime-power order `p ^ n` generating a finite
abelian group `G` with pairwise trivial intersections and `Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m`, there
exist generators `a, b, c` with `a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m))` yielding an explicit
common transversal
`oddPrimePowerCyclicSet a b c (p ^ (n - m)) (p ^ n) ∈ commonTransversals ![A, B, C]`. -/
theorem exists_generators_and_commonTransversal_odd_prime_pow
    {G : Type*} [CommGroup G] [Finite G] {p n m : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    {A B C : Subgroup G} [IsCyclic A] [IsCyclic B] [IsCyclic C]
    (hG : A ⊔ B ⊔ C = ⊤) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA_card : Nat.card A = p ^ n) (hB_card : Nat.card B = p ^ n)
    (hC_card : Nat.card C = p ^ n) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = p ^ m) :
    (∃ a b c : G, Subgroup.zpowers a = A ∧ Subgroup.zpowers b = B ∧ Subgroup.zpowers c = C ∧
      a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m)) ∧
      oddPrimePowerCyclicSet a b c (p ^ (n - m)) (p ^ n) ∈ commonTransversals ![A, B, C]) ∧
    (commonTransversals ![A, B, C]).Nonempty := by
  have hmn : m ≤ n := le_of_natCard_inf_eq_pow hp hA_card hABC_card
  obtain ⟨a, ha⟩ := exists_generator_of_isCyclic A
  obtain ⟨b₀, hb₀⟩ := exists_generator_of_isCyclic B
  obtain ⟨c₀, hc₀⟩ := exists_generator_of_isCyclic C
  have ha_ord : orderOf a = p ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hABC_eq : A ⊓ (B ⊔ C) = Subgroup.zpowers (a ^ (p ^ (n - m))) :=
    zpowers_pow_eq_of_card hp hmn ha hA_card inf_le_left hABC_card
  have ha_mem : a ^ (p ^ (n - m)) ∈ B ⊔ C :=
    (hABC_eq ▸ mem_zpowers (a ^ (p ^ (n - m)))).2
  obtain ⟨x, hxB, y, hyC, hxy⟩ := mem_sup.mp ha_mem
  have hord_lcm : Nat.lcm (orderOf x) (orderOf y) = p ^ m := by
    rw [← orderOf_mul_eq_lcm_of_disjoint hBC hxB hyC, hxy, ← Nat.card_zpowers, ← hABC_eq,
      hABC_card]
  have hx_ord : orderOf x = p ^ m :=
    orderOf_component_eq_of_disjoint hp hmn hAC ha ha_ord hyC hxy.symm
      (hord_lcm ▸ Nat.dvd_lcm_left _ _)
  have hy_ord : orderOf y = p ^ m :=
    orderOf_component_eq_of_disjoint hp hmn hAB ha ha_ord hxB
      (hxy.symm.trans (mul_comm x y)) (hord_lcm ▸ Nat.dvd_lcm_right _ _)
  obtain ⟨b, hb, hbx⟩ := exists_generator_pow_eq_of_orderOf hp hmn hb₀ hB_card hxB hx_ord
  obtain ⟨c, hc, hcy⟩ := exists_generator_pow_eq_of_orderOf hp hmn hc₀ hC_card hyC hy_ord
  have hrel : a ^ (p ^ (n - m)) = (b * c) ^ (p ^ (n - m)) := by
    rw [mul_pow, hbx, hcy, hxy]
  have hT := oddPrimePowerCyclicSet_mem_commonTransversals hp hp_odd hG hBC
    hA_card hB_card hC_card hABC_card ha hb hc hrel
  exact ⟨⟨a, b, c, ha, hb, hc, hrel, hT⟩, ⟨_, hT⟩⟩

end OddPrimePowerCyclic

/-! ### Non-vacuity witness -/

section Witness

private lemma orderOf_eq_nine_of_zmod9_coord
    {G : Type*} [Group G] (x : G) (coord : G → ZMod 9)
    (hx9 : x ^ 9 = 1) (hcoord : ∀ k : ℕ, coord (x ^ k) = (k : ZMod 9)) :
    orderOf x = 9 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨hx9, fun k hk9 hk0 hxk ↦ ?_⟩
  have h1 : (k : ZMod 9) = 0 := by
    rw [← hcoord k, hxk]
    simpa using hcoord 0
  exact Nat.not_dvd_of_pos_of_lt hk0 hk9 ((ZMod.natCast_eq_zero_iff k 9).mp h1)

private lemma disjoint_zpowers_of_coord_eq_zero
    {G : Type*} [Group G] (x y : G) (hx9 : orderOf x = 9) (coord : G → ZMod 9)
    (hx_coord : ∀ k : ℤ, coord (x ^ k) = (k : ZMod 9))
    (hy_coord : ∀ l : ℤ, coord (y ^ l) = 0) :
    Disjoint (Subgroup.zpowers x) (Subgroup.zpowers y) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro g ⟨hgx, hgy⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgx
  obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hgy
  have hk9 : (k : ZMod 9) = 0 := by rw [← hx_coord k, ← hl, hy_coord l]
  rw [mem_bot, ← orderOf_dvd_iff_zpow_eq_one, hx9]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 9).mp hk9

/-- Concrete non-vacuity witness on `Multiplicative (ZMod 9 × ZMod 9 × ZMod 3)` for
`p = 3`, `n = 2`, `m = 1`: all hypotheses of `oddPrimePowerCyclicSet_mem_commonTransversals` and
`exists_generators_and_commonTransversal_odd_prime_pow` are jointly inhabited by non-degenerate
cyclic subgroups with `0 < m < n`. -/
theorem oddPrimePowerCyclicSet_zmod_witness :
    let G := Multiplicative (ZMod 9 × ZMod 9 × ZMod 3)
    let a : G := Multiplicative.ofAdd (1, 1, 1)
    let b : G := Multiplicative.ofAdd (1, 0, 0)
    let c : G := Multiplicative.ofAdd (0, 1, 0)
    let A : Subgroup G := Subgroup.zpowers a
    let B : Subgroup G := Subgroup.zpowers b
    let C : Subgroup G := Subgroup.zpowers c
    A ⊔ B ⊔ C = ⊤ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Nat.card A = 3 ^ 2 ∧ Nat.card B = 3 ^ 2 ∧ Nat.card C = 3 ^ 2 ∧
      Nat.card ↥(A ⊓ (B ⊔ C)) = 3 ^ 1 ∧
      a ^ (3 ^ (2 - 1)) = (b * c) ^ (3 ^ (2 - 1)) ∧
      oddPrimePowerCyclicSet a b c (3 ^ (2 - 1)) (3 ^ 2) ∈ commonTransversals ![A, B, C] := by
  intro G a b c A B C
  have ha_zpow :
      ∀ k : ℤ, a ^ k = Multiplicative.ofAdd ((k : ZMod 9), (k : ZMod 9), (k : ZMod 3)) :=
    fun k ↦ Multiplicative.toAdd.injective (by
      change k • ((1, 1, 1) : ZMod 9 × ZMod 9 × ZMod 3) = _
      ext <;> simp)
  have hb_zpow : ∀ k : ℤ, b ^ k = Multiplicative.ofAdd ((k : ZMod 9), 0, 0) := fun k ↦
    Multiplicative.toAdd.injective (by
      change k • ((1, 0, 0) : ZMod 9 × ZMod 9 × ZMod 3) = _
      ext <;> simp)
  have hc_zpow : ∀ k : ℤ, c ^ k = Multiplicative.ofAdd (0, (k : ZMod 9), 0) := fun k ↦
    Multiplicative.toAdd.injective (by
      change k • ((0, 1, 0) : ZMod 9 × ZMod 9 × ZMod 3) = _
      ext <;> simp)
  have ha_pow : ∀ k : ℕ, a ^ k = Multiplicative.ofAdd ((k : ZMod 9), (k : ZMod 9), (k : ZMod 3)) :=
    fun k ↦ by simpa [zpow_natCast] using ha_zpow (k : ℤ)
  have hb_pow : ∀ k : ℕ, b ^ k = Multiplicative.ofAdd ((k : ZMod 9), 0, 0) := fun k ↦ by
    simpa [zpow_natCast] using hb_zpow (k : ℤ)
  have hc_pow : ∀ k : ℕ, c ^ k = Multiplicative.ofAdd (0, (k : ZMod 9), 0) := fun k ↦ by
    simpa [zpow_natCast] using hc_zpow (k : ℤ)
  have ha_ord : orderOf a = 9 :=
    orderOf_eq_nine_of_zmod9_coord a (fun x : G ↦ x.toAdd.1) (by rw [ha_pow]; rfl)
      fun k ↦ by rw [ha_pow]; rfl
  have hb_ord : orderOf b = 9 :=
    orderOf_eq_nine_of_zmod9_coord b (fun x : G ↦ x.toAdd.1) (by rw [hb_pow]; rfl)
      fun k ↦ by rw [hb_pow]; rfl
  have hc_ord : orderOf c = 9 :=
    orderOf_eq_nine_of_zmod9_coord c (fun x : G ↦ x.toAdd.2.1) (by rw [hc_pow]; rfl)
      fun k ↦ by rw [hc_pow]; rfl
  have hA_card : Nat.card A = 3 ^ 2 := by rw [Nat.card_zpowers, ha_ord]; norm_num
  have hB_card : Nat.card B = 3 ^ 2 := by rw [Nat.card_zpowers, hb_ord]; norm_num
  have hC_card : Nat.card C = 3 ^ 2 := by rw [Nat.card_zpowers, hc_ord]; norm_num
  have hG : A ⊔ B ⊔ C = ⊤ := by
    rw [eq_top_iff]
    intro g _
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    let u : ℤ := (z.val : ℤ)
    let v : ℤ := ((x - (u : ZMod 9)).val : ℤ)
    let w : ℤ := ((y - (u : ZMod 9)).val : ℤ)
    have hprod : a ^ u * b ^ v * c ^ w = Multiplicative.ofAdd (x, y, z) := by
      rw [ha_zpow, hb_zpow, hc_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
      ext
      · change (u : ZMod 9) + (v : ZMod 9) + 0 = x
        simp [v]
      · change (u : ZMod 9) + 0 + (w : ZMod 9) = y
        simp [w]
      · change (u : ZMod 3) + 0 + 0 = z
        simp [u]
    rw [← hprod]
    exact mul_mem (mul_mem (mem_sup_left (mem_sup_left (mem_zpowers_iff.mpr ⟨u, rfl⟩)))
      (mem_sup_left (mem_sup_right (mem_zpowers_iff.mpr ⟨v, rfl⟩))))
      (mem_sup_right (mem_zpowers_iff.mpr ⟨w, rfl⟩))
  have hAB : Disjoint A B :=
    disjoint_zpowers_of_coord_eq_zero a b ha_ord (fun x : G ↦ x.toAdd.2.1)
      (fun k ↦ by rw [ha_zpow]; rfl) (fun l ↦ by rw [hb_zpow]; rfl)
  have hAC : Disjoint A C :=
    disjoint_zpowers_of_coord_eq_zero a c ha_ord (fun x : G ↦ x.toAdd.1)
      (fun k ↦ by rw [ha_zpow]; rfl) (fun l ↦ by rw [hc_zpow]; rfl)
  have hBC : Disjoint B C :=
    disjoint_zpowers_of_coord_eq_zero b c hb_ord (fun x : G ↦ x.toAdd.1)
      (fun k ↦ by rw [hb_zpow]; rfl) (fun l ↦ by rw [hc_zpow]; rfl)
  have hrel : a ^ (3 ^ (2 - 1)) = (b * c) ^ (3 ^ (2 - 1)) := by
    rw [show 3 ^ (2 - 1) = 3 by norm_num, mul_pow, ha_pow, hb_pow, hc_pow]
    apply Multiplicative.toAdd.injective
    ext <;> decide
  have hABC_eq : A ⊓ (B ⊔ C) = Subgroup.zpowers (a ^ 3) := by
    apply le_antisymm
    · rintro g ⟨hgA, hgBC⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgA
      have hthird_zero : ∀ y ∈ B ⊔ C, y.toAdd.2.2 = (0 : ZMod 3) := by
        intro y hy
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hy
        obtain ⟨lu, rfl⟩ := mem_zpowers_iff.mp hu
        obtain ⟨lv, rfl⟩ := mem_zpowers_iff.mp hv
        rw [hb_zpow, hc_zpow]
        rfl
      have hk3 : (k : ZMod 3) = 0 := by
        have hz := hthird_zero (a ^ k) hgBC
        rwa [ha_zpow] at hz
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 3).mp hk3
      rw [mem_zpowers_iff]
      exact ⟨t, by rw [ht, ← zpow_natCast, ← zpow_mul]⟩
    · rw [zpowers_le]
      refine ⟨A.pow_mem (mem_zpowers a) 3, ?_⟩
      rw [show a ^ 3 = (b * c) ^ 3 from hrel, mul_pow]
      exact (B ⊔ C).mul_mem (mem_sup_left (B.pow_mem (mem_zpowers b) 3))
        (mem_sup_right (C.pow_mem (mem_zpowers c) 3))
  have hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 3 ^ 1 := by
    rw [hABC_eq, Nat.card_zpowers, orderOf_pow, ha_ord]
    norm_num
  have hT := oddPrimePowerCyclicSet_mem_commonTransversals Nat.prime_three (by decide)
    hG hBC hA_card hB_card hC_card hABC_card rfl rfl rfl hrel
  exact ⟨hG, hAB, hAC, hBC, hA_card, hB_card, hC_card, hABC_card, hrel, hT⟩

end Witness

end Papers.arxiv_2308_06559
