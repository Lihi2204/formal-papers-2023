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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2308_06559.Defs

import PaperLib.GroupTheory.LatticeNormalReflection.DedekindPGroup

/-!
# Common Transversals and Complements for Three Cyclic Subgroups in $2$-Groups

This module formalizes the first half of Section 4 of Aivazidis, Loukaki, and Sambale
(`arXiv:2308.06559`), treating the non-existence criterion for three cyclic subgroups whose
Sylow $2$-subgroups pairwise complement one another, together with all $k = 0$ cases of the
three-cyclic-subgroup $2$-group classification and an explicit non-vacuity witness on
`Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)`:

* Group-product parity non-existence (`commonTransversals_eq_empty_of_sylowTwo_direct_product`):
  if $A, B, C \le G$ are cyclic subgroups of a finite abelian group $G$ whose Sylow $2$-parts
  satisfy $G_2 = A_2 \times B_2 = A_2 \times C_2 = B_2 \times C_2 \ne 1$, then
  $\mathcal{T}_G(A, B, C) = \emptyset$.
* Case $m = 0$ (`commonComplements_nonempty_of_isPGroup_two_m_zero`): three cyclic subgroups of
  order $2^n$ forming an internal direct product $G = A \times B \times C$ share the common
  complement $\langle ac, bc \rangle$.
* Case $m = n > 0$ (`commonTransversals_eq_empty_of_isPGroup_two_m_eq_n`): no common transversal
  exists.
* Case $0 < m < n$ no-complement (`commonComplements_eq_empty_of_isPGroup_two_lt`): no common
  complement exists, proved via Dedekind's modular law and uniqueness of the diagonal involution
  in $B \times C$.
* Case $0 < m < n$ explicit common transversal (`twoGroupTransversalPerm`, `twoGroupCyclicSet`,
  `twoGroupCyclicSet_mem_commonTransversals`, `exists_adapted_generators_twoGroup`,
  `commonTransversals_nonempty_of_isPGroup_two_lt`): explicit permutation $\sigma$ on
  $\{0, \dots, 2^{m+r} - 1\}$ and common transversal $Y \in \mathcal{T}_G(A, B, C)$.
* Non-vacuity witness (`twoGroupCyclicSet_zmod_witness`) on
  `Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)` with $n = 2$, $m = 1$, $r = 1$.

## Main declarations

* `commonTransversals_eq_empty_of_sylowTwo_direct_product`
* `commonComplements_nonempty_of_isPGroup_two_m_zero`
* `commonTransversals_eq_empty_of_isPGroup_two_m_eq_n`
* `commonComplements_eq_empty_of_isPGroup_two_lt`
* `twoGroupTransversalPerm`, `twoGroupTransversalPerm_def`, `twoGroupTransversalPerm_lt`,
  `twoGroupTransversalPerm_leftInverse`, `twoGroupTransversalPerm_injOn`,
  `twoGroupTransversalPerm_sub_eq`, `twoGroupTransversalPerm_sub_eq_ediv`
* `twoGroupCyclicSet`, `twoGroupCyclicSet_def`, `mem_twoGroupCyclicSet_iff`,
  `twoGroupCyclicSet_mem_commonTransversals`, `exists_adapted_generators_twoGroup`,
  `commonTransversals_nonempty_of_isPGroup_two_lt`
* `twoGroupCyclicSet_zmod_witness`

## Source correspondence

* `main.tex` (`arXiv:2308.06559`), Section 4:
  - `\label{Lem:noccr}` (`L621–625`): `commonTransversals_eq_empty_of_sylowTwo_direct_product`.
  - `\label{Thm:ccrExistencefor3evensubs}` ($k = 0$ cases, `L635–774`):
    - Part (i) ($m = 0$, `L645`, `L657–660`):
      `commonComplements_nonempty_of_isPGroup_two_m_zero`.
    - Part (ii) ($m = n$, `L646–647`, `L662–664`):
      `commonTransversals_eq_empty_of_isPGroup_two_m_eq_n`.
    - Part (iii) ($0 < m < n$, no common complement, `L648`, `L666–691`):
      `commonComplements_eq_empty_of_isPGroup_two_lt`.
    - Part (iii) ($0 < m < n$, permutation $\sigma$, `\eqref{eq:ccr2gr}`, and transversal $Y$,
      `L649`, `L693–773`): `twoGroupTransversalPerm`, `twoGroupTransversalPerm_sub_eq`,
      `twoGroupCyclicSet`, `twoGroupCyclicSet_mem_commonTransversals`,
      `exists_adapted_generators_twoGroup`, `commonTransversals_nonempty_of_isPGroup_two_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_06559

open Subgroup

/-! ### Private helpers for cyclic groups, complements, and primary projections -/

section PrivateHelpers

private lemma isComplement'_iff_disjoint_sup {G : Type*} [CommGroup G] {H K : Subgroup G} :
    H.IsComplement' K ↔ Disjoint H K ∧ H ⊔ K = ⊤ := by
  have h := mem_commonComplements_iff_disjoint_and_sup_eq_top (A := fun _ : Unit ↦ H) (H := K)
  have hc : H.IsComplement' K ↔ K ∈ commonComplements (fun _ : Unit ↦ H) := by
    simp [mem_commonComplements_iff]
  rw [hc, h]; simp only [forall_const]
  exact ⟨fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm K H ▸ hs⟩,
    fun ⟨hd, hs⟩ ↦ ⟨hd.symm, sup_comm H K ▸ hs⟩⟩

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

private noncomputable def mulEquivQuotientOfIsComplement' {G : Type*} [CommGroup G]
    {H K : Subgroup G} (hHK : H.IsComplement' K) : K ≃* G ⧸ H :=
  MulEquiv.ofBijective ((QuotientGroup.mk' H).comp K.subtype) (by
    obtain ⟨hd, hsup⟩ := isComplement'_iff_disjoint_sup.mp hHK
    refine ⟨fun x y hxy ↦ ?_, fun q ↦ ?_⟩
    · have h1 : (x : G)⁻¹ * (y : G) = 1 :=
        mem_bot.mp ((disjoint_iff.mp hd) ▸ ⟨QuotientGroup.eq.mp hxy, K.mul_mem (K.inv_mem x.2) y.2⟩)
      exact Subtype.ext (inv_mul_eq_one.mp h1)
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
      obtain ⟨h, hh, k, hk, rfl⟩ := mem_sup.mp (hsup ▸ mem_top g)
      refine ⟨⟨k, hk⟩, ?_⟩
      change (k : G ⧸ H) = (h : G ⧸ H) * (k : G ⧸ H)
      rw [(QuotientGroup.eq_one_iff h).mpr hh, one_mul])

private lemma exists_generator_of_isCyclic {G : Type*} [Group G] {H : Subgroup G}
    (hH : IsCyclic H) : ∃ h : G, Subgroup.zpowers h = H := by
  obtain ⟨x, hx⟩ := (isCyclic_iff_exists_zpowers_eq_top (α := H)).mp hH
  have hmap := congrArg (Subgroup.map H.subtype) hx
  exact ⟨(x : G), by simpa only [MonoidHom.map_zpowers, coe_subtype, Subgroup.map_top,
    range_subtype] using hmap⟩

private lemma isCyclic_subgroupOf {G : Type*} [Group G] {A K : Subgroup G} (hA : IsCyclic A) :
    IsCyclic (A.subgroupOf K) := by
  let _ : IsCyclic A := hA
  let e : A.subgroupOf K ≃* K.subgroupOf A :=
    { toFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, y.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  exact isCyclic_of_surjective e.symm e.symm.surjective

private lemma orderOf_eq_two_of_sq_eq_one {G : Type*} [Group G] {x : G}
    (h2 : x ^ 2 = 1) (hne : x ≠ 1) : orderOf x = 2 := by
  rw [orderOf_eq_iff (by decide)]
  exact ⟨h2, fun k hk2 hk0 h1 ↦ hne (by rwa [show k = 1 by omega, pow_one] at h1)⟩

private lemma exists_orderOf_eq_two_of_isCyclic {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsCyclic Q) (heven : 2 ∣ Nat.card Q) : ∃ q : Q, orderOf q = 2 := by
  obtain ⟨g, hg⟩ := hQ
  have hztop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hg_ord : orderOf g = Nat.card Q := by rw [← Nat.card_zpowers, hztop, card_top]
  obtain ⟨k, hk⟩ := heven
  have hk_pos : 0 < k := by have := Nat.card_pos (α := Q); omega
  refine ⟨g ^ k, ?_⟩
  rw [orderOf_pow, hg_ord, hk, Nat.gcd_eq_right (dvd_mul_left k 2), Nat.mul_div_cancel 2 hk_pos]

private lemma eq_of_orderOf_eq_two_of_isCyclic {Q : Type*} [Group Q] [Finite Q]
    (hQ : IsCyclic Q) {x y : Q} (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  obtain ⟨g, hg⟩ := hQ
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hrep : ∀ z : Q, orderOf z = 2 → z = g ^ (orderOf g / 2) := by
    intro z hz
    obtain ⟨k, hk⟩ := hg z
    dsimp only at hk
    have hnonneg : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (by omega)
    set i : ℕ := (k % (orderOf g : ℤ)).toNat
    have hi_lt : i < orderOf g := by
      have h2 := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < orderOf g)
      omega
    have hi_eq : g ^ i = z := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnonneg, zpow_mod_orderOf, hk]
    have h2 : orderOf g ∣ 2 * i := by
      rw [mul_comm, orderOf_dvd_iff_pow_eq_one, pow_mul, hi_eq, ← hz, pow_orderOf_eq_one]
    have h1 : ¬ orderOf g ∣ i := fun hd ↦ by
      have hz1 : z = 1 := hi_eq ▸ orderOf_dvd_iff_pow_eq_one.mp hd
      rw [hz1, orderOf_one] at hz; omega
    obtain ⟨t, ht⟩ := h2
    have ht1 : t = 1 := by
      have ht_pos : 0 < t := by
        rcases Nat.eq_zero_or_pos t with rfl | htp
        · exact (h1 (by rw [show i = 0 by omega]; exact dvd_zero _)).elim
        · exact htp
      have : t < 2 := by nlinarith
      omega
    rw [← hi_eq, show i = orderOf g / 2 by rw [ht1, mul_one] at ht; omega]
  rw [hrep x hx, hrep y hy]

private lemma exists_orderOf_two_components {G : Type*} [CommGroup G] {U V : Subgroup G}
    (hUV : Disjoint U V) {z : G} (hzK : z ∈ U ⊔ V) (hz2 : orderOf z = 2)
    (hnoU : z ∉ U) (hnoV : z ∉ V) :
    ∃ (u : U) (v : V), z = (u : G) * (v : G) ∧ orderOf u = 2 ∧ orderOf v = 2 := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_sup.mp hzK
  have hz_sq : z ^ 2 = 1 := hz2 ▸ pow_orderOf_eq_one z
  have hsq : u ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, huv, hz_sq]
  have hu2 : u ^ 2 = 1 := mem_bot.mp ((disjoint_iff.mp hUV) ▸
    ⟨U.pow_mem hu 2, (mul_eq_one_iff_eq_inv.mp hsq) ▸ V.inv_mem (V.pow_mem hv 2)⟩)
  have hv2 : v ^ 2 = 1 := by rwa [hu2, one_mul] at hsq
  have hu_ne : u ≠ 1 := by rintro rfl; rw [one_mul] at huv; exact hnoV (huv ▸ hv)
  have hv_ne : v ≠ 1 := by rintro rfl; rw [mul_one] at huv; exact hnoU (huv ▸ hu)
  refine ⟨⟨u, hu⟩, ⟨v, hv⟩, huv.symm, ?_, ?_⟩
  · rw [← Subgroup.orderOf_coe]; exact orderOf_eq_two_of_sq_eq_one hu2 hu_ne
  · rw [← Subgroup.orderOf_coe]; exact orderOf_eq_two_of_sq_eq_one hv2 hv_ne

private lemma orderOf_univ_prod_eq_two_of_isCyclic {Q : Type*} [CommGroup Q] [Fintype Q]
    (hQ : IsCyclic Q) (heven : 2 ∣ Fintype.card Q) :
    orderOf (∏ q : Q, q) = 2 := by
  obtain ⟨g, hg⟩ := hQ
  let m : ℕ := Fintype.card Q
  have hztop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg x
  have hg_ord : orderOf g = m := by
    rw [← Nat.card_zpowers, hztop, card_top, Nat.card_eq_fintype_card]
  have hbij : Function.Bijective (fun i : Fin m ↦ g ^ (i : ℕ)) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun i j hij ↦ Fin.ext (pow_injOn_Iio_orderOf (hg_ord.symm ▸ i.2) (hg_ord.symm ▸ j.2) hij),
        by simp [m]⟩
  have hprod : ∏ q : Q, q = g ^ (∑ i : Fin m, (i : ℕ)) := by
    rw [← Fintype.prod_equiv (Equiv.ofBijective _ hbij) (fun i : Fin m ↦ g ^ (i : ℕ))
      (fun q : Q ↦ q) (fun _ ↦ rfl), Finset.prod_pow_eq_pow_sum]
  obtain ⟨k, hk⟩ := heven
  have hk_pos : 0 < k := by have := Fintype.card_pos (α := Q); omega
  have hsum : ∑ i : Fin m, (i : ℕ) = k * (2 * k - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) m, Finset.sum_range_id, show m = 2 * k from hk,
      show 2 * k * (2 * k - 1) = 2 * (k * (2 * k - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hprod, hsum]
  refine orderOf_eq_two_of_sq_eq_one ?_ ?_
  · rw [← pow_mul, show k * (2 * k - 1) * 2 = m * (2 * k - 1) by
        rw [show m = 2 * k from hk]; ring,
      pow_mul, ← hg_ord, pow_orderOf_eq_one, one_pow]
  · intro h1
    have hdvd' : m ∣ k * (2 * k - 1) := hg_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr h1
    have hdvd : k * 2 ∣ k * (2 * k - 1) := by
      simpa [mul_comm, show m = 2 * k from hk] using hdvd'
    have h2 : 2 ∣ 2 * k - 1 := (Nat.mul_dvd_mul_iff_left hk_pos).mp hdvd
    omega

private lemma prod_map_eq_prod_pow_ker_card {Q₁ Q₂ : Type*} [CommGroup Q₁] [CommGroup Q₂]
    [Fintype Q₁] [Fintype Q₂] (ψ : Q₁ →* Q₂) (hsurj : Function.Surjective ψ) :
    ∏ q : Q₁, ψ q = (∏ u : Q₂, u) ^ Nat.card ψ.ker := by
  classical
  have hfib : ∀ u : Q₂, (Finset.univ.filter fun q : Q₁ ↦ ψ q = u).card = Nat.card ψ.ker := by
    intro u
    obtain ⟨q₀, hq₀⟩ := hsurj u
    let e : ψ.ker ≃ {q : Q₁ // q ∈ Finset.univ.filter fun q : Q₁ ↦ ψ q = u} :=
      { toFun := fun x ↦ ⟨q₀ * x.1, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by rw [map_mul, hq₀, MonoidHom.mem_ker.mp x.2, mul_one]⟩⟩
        invFun := fun y ↦ ⟨q₀⁻¹ * y.1, by
          rw [MonoidHom.mem_ker, map_mul, map_inv, hq₀, (Finset.mem_filter.mp y.2).2,
            inv_mul_cancel]⟩
        left_inv := fun x ↦ Subtype.ext (inv_mul_cancel_left q₀ x.1)
        right_inv := fun y ↦ Subtype.ext (mul_inv_cancel_left q₀ y.1) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  calc
    ∏ q : Q₁, ψ q =
        ∏ u : Q₂, ∏ q ∈ Finset.univ.filter (fun q : Q₁ ↦ ψ q = u), ψ q :=
      (Finset.prod_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∏ u : Q₂, ∏ _q ∈ Finset.univ.filter (fun q : Q₁ ↦ ψ q = u), u :=
      Finset.prod_congr rfl fun u _ ↦ Finset.prod_congr rfl fun q hq ↦ (Finset.mem_filter.mp hq).2
    _ = ∏ u : Q₂, u ^ Nat.card ψ.ker :=
      Finset.prod_congr rfl fun u _ ↦ by rw [Finset.prod_const, hfib u]
    _ = (∏ u : Q₂, u) ^ Nat.card ψ.ker := Finset.prod_pow _ _ _

private lemma mem_subgroupOf_primaryComponent_of_mem {G : Type*} [CommGroup G] [Finite G]
    {H : Subgroup G} {x : G} (hx : x ∈ H) (p : (Nat.card G).primeFactors) :
    (primaryComponentMulEquiv G).symm x p ∈ H.subgroupOf (CommGroup.primaryComponent G p.1) := by
  have heq : H = ⨆ q : (Nat.card G).primeFactors,
      (H.subgroupOf (CommGroup.primaryComponent G q.1)).map
        (CommGroup.primaryComponent G q.1).subtype :=
    (eq_iSup_inf_primaryComponent H).trans (iSup_congr fun q ↦ (subgroupOf_map_subtype H _).symm)
  exact (mem_iSup_map_primaryComponent_iff _).mp (heq ▸ hx) p

private lemma orderOf_pow_odd_of_orderOf_eq_two {G : Type*} [Group G] {x : G}
    (hx : orderOf x = 2) {m : ℕ} (hm : Odd m) : orderOf (x ^ m) = 2 := by
  obtain ⟨k, rfl⟩ := hm
  rw [pow_add, pow_mul, ← hx, pow_orderOf_eq_one, one_pow, one_mul, pow_one, hx]

private lemma eq_of_lt_of_dvd_sub {i u R : ℕ} (hi : i < R) (hu : u < R)
    (hdvd : (R : ℤ) ∣ (i : ℤ) - (u : ℤ)) : i = u := by
  have hzero : (i : ℤ) - (u : ℤ) = 0 :=
    Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  omega

private lemma isComplement_range_of_bijective_mk {G α : Type*} [Group G] (H : Subgroup G)
    (φ : α → G) (hbij : Function.Bijective fun x : α ↦ (φ x : G ⧸ H)) :
    IsComplement (Set.range φ) (H : Set G) := by
  let e : α ≃ G ⧸ H := Equiv.ofBijective _ hbij
  rw [← e.symm.surjective.range_comp φ]
  exact isComplement_range_left fun q ↦ e.apply_symm_apply q

private lemma le_of_natCard_inf_eq_pow_two {G : Type*} [Group G] {n m : ℕ}
    {A B C : Subgroup G} (hA_card : Nat.card A = 2 ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) : m ≤ n := by
  have hdvd : 2 ^ m ∣ 2 ^ n := by rw [← hABC_card, ← hA_card]; exact card_dvd_of_le inf_le_left
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd

private lemma zpowers_pow_eq_of_card_two {G : Type*} [Group G] [Finite G] {n m : ℕ}
    (hmn : m ≤ n) {A H : Subgroup G} {a : G} (ha : Subgroup.zpowers a = A)
    (hA_card : Nat.card A = 2 ^ n) (hHA : H ≤ A) (hH_card : Nat.card H = 2 ^ m) :
    H = Subgroup.zpowers (a ^ (2 ^ (n - m))) := by
  have ha_ord : orderOf a = 2 ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hle : H ≤ Subgroup.zpowers (a ^ (2 ^ (n - m))) := by
    intro x hx
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp (ha ▸ hHA hx)
    have hx_pow : (a ^ k) ^ (2 ^ m) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hH_card ▸ Subgroup.orderOf_dvd_natCard H hx)
    rw [← zpow_natCast, ← zpow_mul] at hx_pow
    have hdvd : (2 ^ n : ℤ) ∣ k * (2 ^ m : ℤ) := by
      simpa [ha_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hx_pow
    have hsplit : (2 ^ n : ℤ) = (2 ^ (n - m) : ℤ) * (2 ^ m : ℤ) := by
      exact_mod_cast (by rw [← pow_add, Nat.sub_add_cancel hmn] : 2 ^ n = 2 ^ (n - m) * 2 ^ m)
    rw [hsplit] at hdvd
    obtain ⟨q, hq⟩ := (Int.mul_dvd_mul_iff_right (by positivity : (2 ^ m : ℤ) ≠ 0)).mp hdvd
    exact mem_zpowers_iff.mpr ⟨q, by rw [hq, ← zpow_natCast, ← zpow_mul]; simp [Nat.cast_pow]⟩
  have hcard_eq : Nat.card (Subgroup.zpowers (a ^ (2 ^ (n - m)))) = Nat.card H := by
    rw [Nat.card_zpowers, orderOf_pow, ha_ord, hH_card,
      Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (Nat.sub_le n m))]
    have hsplit : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
    nth_rw 1 [hsplit]
    rw [Nat.mul_div_cancel_left _ (pow_pos (by decide) _)]
  exact eq_of_le_of_card_ge hle hcard_eq.le

end PrivateHelpers

/-! ### Non-existence of common transversals from Sylow $2$-direct products -/

section NoCommonTransversal

/-- If $A, B, C$ are cyclic subgroups of a finite abelian group $G$ whose Sylow $2$-subgroups
satisfy $G_2 = A_2 \times B_2 = A_2 \times C_2 = B_2 \times C_2 \ne 1$, then $A, B, C$ admit no
common left transversal in $G$. -/
theorem commonTransversals_eq_empty_of_sylowTwo_direct_product
    {G : Type*} [CommGroup G] [Finite G] {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hAB : (A.subgroupOf (CommGroup.primaryComponent G 2)).IsComplement'
      (B.subgroupOf (CommGroup.primaryComponent G 2)))
    (hAC : (A.subgroupOf (CommGroup.primaryComponent G 2)).IsComplement'
      (C.subgroupOf (CommGroup.primaryComponent G 2)))
    (hBC : (B.subgroupOf (CommGroup.primaryComponent G 2)).IsComplement'
      (C.subgroupOf (CommGroup.primaryComponent G 2)))
    (hnt : Nontrivial (CommGroup.primaryComponent G 2)) :
    commonTransversals ![A, B, C] = ∅ := by
  classical
  let _ := Fintype.ofFinite G
  let G₂ : Subgroup G := CommGroup.primaryComponent G 2
  let _ := Fintype.ofFinite G₂
  let A₂ : Subgroup G₂ := A.subgroupOf G₂
  let B₂ : Subgroup G₂ := B.subgroupOf G₂
  let C₂ : Subgroup G₂ := C.subgroupOf G₂
  have hA₂_cyc : IsCyclic A₂ := isCyclic_subgroupOf hA
  have hB₂_cyc : IsCyclic B₂ := isCyclic_subgroupOf hB
  have hC₂_cyc : IsCyclic C₂ := isCyclic_subgroupOf hC
  have hG₂_card : Nat.card G₂ = 2 ^ (Nat.card G).factorization 2 :=
    natCard_primaryComponent G Nat.prime_two
  have hG₂_gt : 1 < Nat.card G₂ := Finite.one_lt_card_iff_nontrivial.mpr hnt
  have hfac_pos : 0 < (Nat.card G).factorization 2 := by
    by_contra h0; rw [show (Nat.card G).factorization 2 = 0 by omega, pow_zero] at hG₂_card; omega
  have hp₂_mem : 2 ∈ (Nat.card G).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      Nat.dvd_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hfac_pos.ne'), Nat.card_pos.ne'⟩
  let p₂ : (Nat.card G).primeFactors := ⟨2, hp₂_mem⟩
  let eB_A : B₂ ≃* G₂ ⧸ A₂ := mulEquivQuotientOfIsComplement' hAB
  let eA_B : A₂ ≃* G₂ ⧸ B₂ := mulEquivQuotientOfIsComplement' hAB.symm
  let eA_C : A₂ ≃* G₂ ⧸ C₂ := mulEquivQuotientOfIsComplement' hAC.symm
  have hcard_AB : Nat.card A₂ * Nat.card B₂ = Nat.card G₂ :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hAB).1
  have hcard_AC : Nat.card A₂ * Nat.card C₂ = Nat.card G₂ :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hAC).1
  have hcard_BC : Nat.card B₂ * Nat.card C₂ = Nat.card G₂ :=
    (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hBC).1
  have hcard_eq_AB : Nat.card A₂ = Nat.card B₂ :=
    Nat.mul_right_cancel Nat.card_pos (hcard_AC.trans hcard_BC.symm)
  have hcard_eq_AC : Nat.card A₂ = Nat.card C₂ :=
    Nat.mul_right_cancel Nat.card_pos (by rw [mul_comm (Nat.card C₂), hcard_BC, ← hcard_AB])
  have hA₂_even : 2 ∣ Nat.card A₂ := by
    have hgt : 1 < Nat.card A₂ := by
      by_contra hle
      have ha1 : Nat.card A₂ = 1 := by have := Nat.card_pos (α := A₂); omega
      rw [← hcard_eq_AB, ha1, mul_one] at hcard_AB; omega
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
      (hG₂_card ▸ hcard_AB ▸ dvd_mul_right (Nat.card A₂) (Nat.card B₂))
    have hk_pos : 0 < k := by
      by_contra h0; rw [show k = 0 by omega, pow_zero] at hk; omega
    exact hk ▸ dvd_pow_self 2 hk_pos.ne'
  let π : G →* G₂ :=
    (Pi.evalMonoidHom (fun p : (Nat.card G).primeFactors ↦
      CommGroup.primaryComponent G p.1) p₂).comp (primaryComponentMulEquiv G).symm.toMonoidHom
  have hπ_coe : ∀ x : G₂, π (x : G) = x := fun x ↦ by
    change (primaryComponentMulEquiv G).symm (x : G) p₂ = x
    rw [primaryComponentMulEquiv_symm_coe p₂ x, Pi.mulSingle_eq_same]
  rw [Set.eq_empty_iff_forall_notMem]
  intro T hT
  have hT_fin : T.Finite := Set.toFinite T
  let P : G₂ := ∏ t ∈ hT_fin.toFinset, π t
  have hP_ord : ∀ (D : Subgroup G), IsComplement T (D : Set G) →
      IsCyclic (G₂ ⧸ D.subgroupOf G₂) → 2 ∣ Nat.card (G₂ ⧸ D.subgroupOf G₂) →
      orderOf (P : G₂ ⧸ D.subgroupOf G₂) = 2 := by
    intro D hTD hQ_cyc hQ_even
    let D₂ : Subgroup G₂ := D.subgroupOf G₂
    let _ := Fintype.ofFinite (G ⧸ D)
    let _ := Fintype.ofFinite (G₂ ⧸ D₂)
    let ψ : (G ⧸ D) →* (G₂ ⧸ D₂) :=
      QuotientGroup.map D D₂ π fun d hd ↦ mem_subgroupOf_primaryComponent_of_mem hd p₂
    have hψ_surj : Function.Surjective ψ := fun q ↦ by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective D₂ q
      exact ⟨QuotientGroup.mk' D (x : G), by
        change QuotientGroup.mk' D₂ (π (x : G)) = _; rw [hπ_coe]⟩
    have hker_odd : Odd (Nat.card ψ.ker) := by
      have hcard_Q : Nat.card (G ⧸ D) = Nat.card (G₂ ⧸ D₂) * Nat.card ψ.ker := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj).toEquiv,
          ← Subgroup.index_eq_card (H := ψ.ker), mul_comm, ψ.ker.card_mul_index]
      let MG : ℕ := ∏ p ∈ Finset.univ.erase p₂, Nat.card (CommGroup.primaryComponent G p.1)
      let MD : ℕ := ∏ p ∈ Finset.univ.erase p₂,
        Nat.card (D.subgroupOf (CommGroup.primaryComponent G p.1))
      have hG_prod : Nat.card G = Nat.card G₂ * MG := by
        rw [← Nat.card_congr (primaryComponentMulEquiv G).toEquiv, Nat.card_pi,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₂)]
      have hD_prod : Nat.card D = Nat.card D₂ * MD := by
        rw [natCard_eq_prod_natCard_subgroupOf_primaryComponent D,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₂)]
      have hG_eq : Nat.card G₂ * MG = Nat.card G₂ * (Nat.card ψ.ker * MD) := calc
        Nat.card G₂ * MG = Nat.card G := hG_prod.symm
        _ = Nat.card D * Nat.card (G ⧸ D) := by rw [← Subgroup.index_eq_card, D.card_mul_index]
        _ = (Nat.card D₂ * MD) * (Nat.card (G₂ ⧸ D₂) * Nat.card ψ.ker) := by rw [hD_prod, hcard_Q]
        _ = (Nat.card D₂ * Nat.card (G₂ ⧸ D₂)) * (Nat.card ψ.ker * MD) := by ring
        _ = Nat.card G₂ * (Nat.card ψ.ker * MD) := by
          rw [← Subgroup.index_eq_card, D₂.card_mul_index]
      have hMG_odd : Odd MG := Finset.prod_induction _ Odd (fun _ _ ha hb ↦ ha.mul hb) odd_one
        fun p hp ↦ by
          have hp_p := Nat.prime_of_mem_primeFactors p.2
          rw [natCard_primaryComponent G hp_p]
          exact (hp_p.odd_of_ne_two fun h ↦ (Finset.mem_erase.mp hp).1 (Subtype.ext h)).pow
      exact hMG_odd.of_dvd_nat ⟨MD, Nat.mul_left_cancel Nat.card_pos hG_eq⟩
    have hcomp := isComplement_subgroup_right_iff_existsUnique_quotientGroupMk.mp hTD
    let eT : hT_fin.toFinset ≃ G ⧸ D := Equiv.ofBijective (fun t ↦ (t.1 : G ⧸ D))
      ⟨fun t₁ t₂ ht ↦ Subtype.ext <| congrArg (Subtype.val : T → G) <|
        (hcomp (t₁.1 : G ⧸ D)).unique (y₁ := ⟨t₁.1, hT_fin.mem_toFinset.mp t₁.2⟩)
          (y₂ := ⟨t₂.1, hT_fin.mem_toFinset.mp t₂.2⟩) rfl ht.symm,
       fun q ↦ let ⟨⟨t, ht⟩, htq⟩ := (hcomp q).exists; ⟨⟨t, hT_fin.mem_toFinset.mpr ht⟩, htq⟩⟩
    have hP_mk : (P : G₂ ⧸ D₂) = (∏ u : G₂ ⧸ D₂, u) ^ Nat.card ψ.ker := calc
      (P : G₂ ⧸ D₂) = QuotientGroup.mk' D₂ (∏ t ∈ hT_fin.toFinset, π t) := rfl
      _ = ∏ t ∈ hT_fin.toFinset, QuotientGroup.mk' D₂ (π t) :=
        map_prod (QuotientGroup.mk' D₂) _ _
      _ = ∏ t : hT_fin.toFinset, ψ (eT t) := by rw [← Finset.prod_attach]; rfl
      _ = ∏ q : G ⧸ D, ψ q := Fintype.prod_equiv eT (fun t ↦ ψ (eT t)) ψ (fun _ ↦ rfl)
      _ = (∏ u : G₂ ⧸ D₂, u) ^ Nat.card ψ.ker := prod_map_eq_prod_pow_ker_card ψ hψ_surj
    rw [hP_mk]
    exact orderOf_pow_odd_of_orderOf_eq_two
      (orderOf_univ_prod_eq_two_of_isCyclic hQ_cyc (by rwa [← Nat.card_eq_fintype_card])) hker_odd
  have hT' := mem_commonTransversals_iff.mp hT
  have hP_A : orderOf (P : G₂ ⧸ A₂) = 2 :=
    hP_ord A (by simpa using hT' 0) (isCyclic_of_surjective eB_A eB_A.surjective)
      (by rw [← Nat.card_congr eB_A.toEquiv, ← hcard_eq_AB]; exact hA₂_even)
  have hP_B : orderOf (P : G₂ ⧸ B₂) = 2 :=
    hP_ord B (by simpa using hT' 1) (isCyclic_of_surjective eA_B eA_B.surjective)
      (by rwa [← Nat.card_congr eA_B.toEquiv])
  have hP_C : orderOf (P : G₂ ⧸ C₂) = 2 :=
    hP_ord C (by simpa using hT' 2) (isCyclic_of_surjective eA_C eA_C.surjective)
      (by rwa [← Nat.card_congr eA_C.toEquiv])
  obtain ⟨hdisj_AB, hsup_AB⟩ := isComplement'_iff_disjoint_sup.mp hAB
  obtain ⟨hdisj_AC, _⟩ := isComplement'_iff_disjoint_sup.mp hAC
  obtain ⟨hdisj_BC, _⟩ := isComplement'_iff_disjoint_sup.mp hBC
  obtain ⟨a, ha, b, hb, hab⟩ := mem_sup.mp (hsup_AB ▸ mem_top P)
  have ha_ord : orderOf (⟨a, ha⟩ : A₂) = 2 := by
    have hmk : eA_B ⟨a, ha⟩ = (P : G₂ ⧸ B₂) := by
      change (a : G₂ ⧸ B₂) = (P : G₂ ⧸ B₂)
      rw [← hab, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff b).mpr hb, mul_one]
    rw [← orderOf_injective eA_B.toMonoidHom eA_B.injective, MulEquiv.coe_toMonoidHom, hmk, hP_B]
  have hb_ord : orderOf (⟨b, hb⟩ : B₂) = 2 := by
    have hmk : eB_A ⟨b, hb⟩ = (P : G₂ ⧸ A₂) := by
      change (b : G₂ ⧸ A₂) = (P : G₂ ⧸ A₂)
      rw [← hab, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff a).mpr ha, one_mul]
    rw [← orderOf_injective eB_A.toMonoidHom eB_A.injective, MulEquiv.coe_toMonoidHom, hmk, hP_A]
  obtain ⟨⟨c, hc⟩, hc_ord⟩ :=
    exists_orderOf_eq_two_of_isCyclic hC₂_cyc (hcard_eq_AC ▸ hA₂_even)
  have hc_ord' : orderOf c = 2 := (Subgroup.orderOf_coe ⟨c, hc⟩).trans hc_ord
  obtain ⟨a', b', hc_eq, ha'_ord, hb'_ord⟩ := exists_orderOf_two_components hdisj_AB
    (hsup_AB ▸ mem_top c) hc_ord'
    (fun h ↦ by
      have h1 : c = 1 := mem_bot.mp ((disjoint_iff.mp hdisj_AC) ▸ ⟨h, hc⟩)
      rw [h1, orderOf_one] at hc_ord'; omega)
    (fun h ↦ by
      have h1 : c = 1 := mem_bot.mp ((disjoint_iff.mp hdisj_BC) ▸ ⟨h, hc⟩)
      rw [h1, orderOf_one] at hc_ord'; omega)
  have ha_eq : (a' : G₂) = a :=
    congrArg Subtype.val (eq_of_orderOf_eq_two_of_isCyclic hA₂_cyc ha'_ord ha_ord)
  have hb_eq : (b' : G₂) = b :=
    congrArg Subtype.val (eq_of_orderOf_eq_two_of_isCyclic hB₂_cyc hb'_ord hb_ord)
  have hP_one : (P : G₂ ⧸ C₂) = 1 := (QuotientGroup.eq_one_iff P).mpr (by
    rw [← hab, ← ha_eq, ← hb_eq, ← hc_eq]; exact hc)
  rw [hP_one, orderOf_one] at hP_C; omega

end NoCommonTransversal

/-! ### Three cyclic subgroups of order $2^n$: cases $m = 0$, $m = n$, and no complement -/

section TwoGroupCases

/-- If cyclic subgroups $A, B, C$ of equal order $2^n$ generate an abelian group $G$ with
$B \cap C = 1$ and $|A \cap BC| = 1$, then $A, B, C$ share a common complement in $G$ (namely
$\langle ac, bc \rangle$ for generators $a, b, c$ of $A, B, C$). -/
theorem commonComplements_nonempty_of_isPGroup_two_m_zero
    {G : Type*} [CommGroup G] {n : ℕ} {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n) (hC_card : Nat.card C = 2 ^ n)
    (hBC : Disjoint B C) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 1) :
    (commonComplements ![A, B, C]).Nonempty := by
  obtain ⟨a, ha⟩ := exists_generator_of_isCyclic hA
  obtain ⟨b, hb⟩ := exists_generator_of_isCyclic hB
  obtain ⟨c, hc⟩ := exists_generator_of_isCyclic hC
  have ha_ord : orderOf a = 2 ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hb_ord : orderOf b = 2 ^ n := by rw [← Nat.card_zpowers, hb, hB_card]
  have hc_ord : orderOf c = 2 ^ n := by rw [← Nat.card_zpowers, hc, hC_card]
  have hABC : Disjoint A (B ⊔ C) := disjoint_iff.mpr (card_eq_one.mp hABC_card)
  let H : Subgroup G := Subgroup.zpowers (a * c) ⊔ Subgroup.zpowers (b * c)
  have ha_mem : a ∈ A := ha ▸ mem_zpowers a
  have hb_mem : b ∈ B := hb ▸ mem_zpowers b
  have hc_mem : c ∈ C := hc ▸ mem_zpowers c
  have hac_H : a * c ∈ H := mem_sup_left (mem_zpowers (a * c))
  have hbc_H : b * c ∈ H := mem_sup_right (mem_zpowers (b * c))
  have htriv : ∀ i j k : ℤ, a ^ i * b ^ j * c ^ k = 1 →
      (2 ^ n : ℤ) ∣ i ∧ (2 ^ n : ℤ) ∣ j ∧ (2 ^ n : ℤ) ∣ k := by
    intro i j k hprod
    have hai : a ^ i = 1 := mem_bot.mp ((disjoint_iff.mp hABC) ▸ ⟨A.zpow_mem ha_mem i, by
      have hinv : a ^ i = (b ^ j * c ^ k)⁻¹ :=
        mul_eq_one_iff_eq_inv.mp (by rw [← mul_assoc]; exact hprod)
      rw [hinv]
      exact (B ⊔ C).inv_mem ((B ⊔ C).mul_mem (mem_sup_left (B.zpow_mem hb_mem j))
        (mem_sup_right (C.zpow_mem hc_mem k)))⟩)
    rw [hai, one_mul] at hprod
    have hbj : b ^ j = 1 := mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨B.zpow_mem hb_mem j,
      (mul_eq_one_iff_eq_inv.mp hprod) ▸ C.inv_mem (C.zpow_mem hc_mem k)⟩)
    rw [hbj, one_mul] at hprod
    exact ⟨by simpa [ha_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hai,
      by simpa [hb_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hbj,
      by simpa [hc_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hprod⟩
  have hH_elem : ∀ x ∈ H, ∃ i j : ℤ, x = a ^ i * b ^ j * c ^ (i + j) := by
    intro x hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp hu
    obtain ⟨j, rfl⟩ := mem_zpowers_iff.mp hv
    exact ⟨i, j, by rw [mul_zpow, mul_zpow, zpow_add]; ac_rfl⟩
  have hclose : ∀ {i j : ℤ}, (2 ^ n : ℤ) ∣ i → (2 ^ n : ℤ) ∣ j →
      a ^ i * b ^ j * c ^ (i + j) ∈ (⊥ : Subgroup G) := fun {i j} hi hj ↦ by
    have hij := dvd_add hi hj
    rw [orderOf_dvd_iff_zpow_eq_one.mp (by simpa [ha_ord, Nat.cast_pow] using hi),
      orderOf_dvd_iff_zpow_eq_one.mp (by simpa [hb_ord, Nat.cast_pow] using hj),
      orderOf_dvd_iff_zpow_eq_one.mp (by simpa [hc_ord, Nat.cast_pow] using hij), one_mul, one_mul]
    exact mem_bot.mpr rfl
  have htop : ∀ {K : Subgroup G}, a ∈ K → b ∈ K → c ∈ K → K = ⊤ := fun {K} haK hbK hcK ↦
    eq_top_iff.mpr <| hG_eq ▸ sup_le (sup_le (ha ▸ zpowers_le.mpr haK) (hb ▸ zpowers_le.mpr hbK))
      (hc ▸ zpowers_le.mpr hcK)
  refine ⟨H, ?_⟩
  rw [mem_commonComplements_iff_disjoint_and_sup_eq_top]
  simp only [forall_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxH, hxA⟩
    obtain ⟨i, j, rfl⟩ := hH_elem x hxH
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (ha ▸ hxA)
    obtain ⟨_, hj, hij⟩ := htriv (i - k) j (i + j) (by
      rw [zpow_sub, mul_right_comm (a ^ i), mul_right_comm (a ^ i * b ^ j), ← hk, mul_inv_cancel])
    exact hclose (by simpa using dvd_sub hij hj) hj
  · have ha' : a ∈ H ⊔ A := mem_sup_right ha_mem
    have hc' : c ∈ H ⊔ A := by
      simpa [inv_mul_cancel_left] using (H ⊔ A).mul_mem ((H ⊔ A).inv_mem ha') (mem_sup_left hac_H)
    have hb' : b ∈ H ⊔ A := by
      simpa [mul_inv_cancel_right] using (H ⊔ A).mul_mem (mem_sup_left hbc_H) ((H ⊔ A).inv_mem hc')
    exact htop ha' hb' hc'
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxH, hxB⟩
    obtain ⟨i, j, rfl⟩ := hH_elem x hxH
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hb ▸ hxB)
    obtain ⟨hi, _, hij⟩ := htriv i (j - k) (i + j) (by
      rw [zpow_sub, show a ^ i * (b ^ j * (b ^ k)⁻¹) * c ^ (i + j) =
        (a ^ i * b ^ j * c ^ (i + j)) * (b ^ k)⁻¹ by ac_rfl, ← hk, mul_inv_cancel])
    exact hclose hi (by simpa using dvd_sub hij hi)
  · have hb' : b ∈ H ⊔ B := mem_sup_right hb_mem
    have hc' : c ∈ H ⊔ B := by
      simpa [inv_mul_cancel_left] using (H ⊔ B).mul_mem ((H ⊔ B).inv_mem hb') (mem_sup_left hbc_H)
    have ha' : a ∈ H ⊔ B := by
      simpa [mul_inv_cancel_right] using (H ⊔ B).mul_mem (mem_sup_left hac_H) ((H ⊔ B).inv_mem hc')
    exact htop ha' hb' hc'
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxH, hxC⟩
    obtain ⟨i, j, rfl⟩ := hH_elem x hxH
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp (hc ▸ hxC)
    obtain ⟨hi, hj, _⟩ := htriv i j (i + j - k)
      (by rw [zpow_sub, ← mul_assoc, ← hk, mul_inv_cancel])
    exact hclose hi hj
  · have hc' : c ∈ H ⊔ C := mem_sup_right hc_mem
    have ha' : a ∈ H ⊔ C := by
      simpa [mul_inv_cancel_right] using (H ⊔ C).mul_mem (mem_sup_left hac_H) ((H ⊔ C).inv_mem hc')
    have hb' : b ∈ H ⊔ C := by
      simpa [mul_inv_cancel_right] using (H ⊔ C).mul_mem (mem_sup_left hbc_H) ((H ⊔ C).inv_mem hc')
    exact htop ha' hb' hc'

/-- If cyclic subgroups $A, B, C$ of equal order $2^n$ ($n > 0$) generate an abelian group $G$
with pairwise trivial intersections and $|A \cap BC| = 2^n$, then $A, B, C$ admit no common
left transversal in $G$. -/
theorem commonTransversals_eq_empty_of_isPGroup_two_m_eq_n
    {G : Type*} [CommGroup G] [Finite G] {n : ℕ} (hn : 0 < n) {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n) (hC_card : Nat.card C = 2 ^ n)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ n) :
    commonTransversals ![A, B, C] = ∅ := by
  have hA_le_BC : A ≤ B ⊔ C :=
    inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left (by rw [hABC_card, hA_card]))
  have hBC_top : B ⊔ C = ⊤ := by rw [← hG_eq, sup_assoc]; exact (sup_eq_right.mpr hA_le_BC).symm
  have hBC_comp : B.IsComplement' C := isComplement'_iff_disjoint_sup.mpr ⟨hBC, hBC_top⟩
  have hG_card : Nat.card G = 2 ^ (2 * n) := by
    have hmul := (Subgroup.isComplement'_iff_card_mul_and_disjoint.mp hBC_comp).1
    rw [hB_card, hC_card, ← pow_add, ← two_mul] at hmul; exact hmul.symm
  have hAB_comp : A.IsComplement' B := Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr
    ⟨by rw [hA_card, hB_card, hG_card, ← pow_add, ← two_mul], hAB⟩
  have hAC_comp : A.IsComplement' C := Subgroup.isComplement'_iff_card_mul_and_disjoint.mpr
    ⟨by rw [hA_card, hC_card, hG_card, ← pow_add, ← two_mul], hAC⟩
  have hp₂ : 2 ∈ (Nat.card G).primeFactors := by
    rw [hG_card, Nat.primeFactors_pow _ (by omega), Nat.Prime.primeFactors Nat.prime_two]
    exact Finset.mem_singleton_self 2
  have hnt : Nontrivial (CommGroup.primaryComponent G 2) :=
    Finite.one_lt_card_iff_nontrivial.mp (by
      rw [natCard_primaryComponent G Nat.prime_two, hG_card,
        Nat.Prime.factorization_pow Nat.prime_two]
      simpa using Nat.one_lt_pow (by omega : 2 * n ≠ 0) (by decide : 1 < 2))
  exact commonTransversals_eq_empty_of_sylowTwo_direct_product hA hB hC
    ((isComplement'_iff_forall_subgroupOf_primaryComponent A B).mp hAB_comp ⟨2, hp₂⟩)
    ((isComplement'_iff_forall_subgroupOf_primaryComponent A C).mp hAC_comp ⟨2, hp₂⟩)
    ((isComplement'_iff_forall_subgroupOf_primaryComponent B C).mp hBC_comp ⟨2, hp₂⟩) hnt

/-- If $A, B, C$ are pairwise disjoint cyclic subgroups of a finite abelian group $G$ with
$|C| = 2^n$ ($n > 0$) and $|A \cap BC| = 2^m$ ($m > 0$), then $A, B, C$ admit no common
complement in $G$. In particular, this rules out common complements whenever $0 < m < n$. -/
theorem commonComplements_eq_empty_of_isPGroup_two_lt
    {G : Type*} [CommGroup G] [Finite G] {n m : ℕ} (hm : 0 < m) (hn : 0 < n)
    {A B C : Subgroup G} (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hC_card : Nat.card C = 2 ^ n)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) :
    commonComplements ![A, B, C] = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro H hH
  rw [mem_commonComplements_iff_disjoint_and_sup_eq_top] at hH
  simp only [forall_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] at hH
  obtain ⟨⟨hHA_disj, _⟩, ⟨hHB_disj, hHB_sup⟩, ⟨hHC_disj, _⟩⟩ := hH
  let K : Subgroup G := B ⊔ C
  let B' : Subgroup K := B.subgroupOf K
  let C' : Subgroup K := C.subgroupOf K
  let H' : Subgroup K := H.subgroupOf K
  have hB'C' : B'.IsComplement' C' := isComplement'_iff_disjoint_sup.mpr
    ⟨by rw [disjoint_iff, eq_bot_iff]; rintro ⟨x, hx⟩ ⟨hxB, hxC⟩
        exact Subtype.ext (mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨hxB, hxC⟩)),
     eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
      obtain ⟨b, hb, c, hc, hbc⟩ := mem_sup.mp hx
      rw [show (⟨x, hx⟩ : K) = ⟨b, mem_sup_left hb⟩ * ⟨c, mem_sup_right hc⟩ from
        Subtype.ext hbc.symm]
      exact (B' ⊔ C').mul_mem (mem_sup_left hb) (mem_sup_right hc)⟩
  have hB'H' : B'.IsComplement' H' := isComplement'_iff_disjoint_sup.mpr
    ⟨by rw [disjoint_iff, eq_bot_iff]; rintro ⟨x, hx⟩ ⟨hxB, hxH⟩
        exact Subtype.ext (mem_bot.mp ((disjoint_iff.mp hHB_disj) ▸ ⟨hxH, hxB⟩)),
     eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦ by
      obtain ⟨h, hh, b, hb, hhb⟩ := mem_sup.mp (hHB_sup ▸ mem_top x)
      have hhK : h ∈ K := by
        rw [show h = x * b⁻¹ by rw [← hhb, mul_inv_cancel_right]]
        exact K.mul_mem hx (K.inv_mem (mem_sup_left hb))
      rw [show (⟨x, hx⟩ : K) = ⟨b, mem_sup_left hb⟩ * ⟨h, hhK⟩ from
        Subtype.ext (mul_comm b h ▸ hhb).symm]
      exact (B' ⊔ H').mul_mem (mem_sup_left hb) (mem_sup_right hh)⟩
  let eC : C' ≃* C :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, mem_sup_right y.2⟩, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eHC : H' ≃* C :=
    ((mulEquivQuotientOfIsComplement' hB'H').trans
      (mulEquivQuotientOfIsComplement' hB'C').symm).trans eC
  obtain ⟨u, hu_ord⟩ := exists_orderOf_eq_two_of_isCyclic
    (isCyclic_of_surjective eHC.symm eHC.symm.surjective)
    (by rw [Nat.card_congr eHC.toEquiv, hC_card]; exact dvd_pow_self 2 hn.ne')
  have hx_ord' : orderOf (u.1 : G) = 2 := by
    rw [Subgroup.orderOf_coe, Subgroup.orderOf_coe, hu_ord]
  let eABC : (A.subgroupOf K) ≃* ↥(A ⊓ K) :=
    { toFun := fun v ↦ ⟨v.1.1, v.2, v.1.2⟩
      invFun := fun v ↦ ⟨⟨v.1, v.2.2⟩, v.2.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let _ : IsCyclic (A.subgroupOf K) := isCyclic_subgroupOf hA
  obtain ⟨v, hv_ord⟩ := exists_orderOf_eq_two_of_isCyclic
    (isCyclic_of_surjective eABC eABC.surjective)
    (by rw [show K = B ⊔ C from rfl, hABC_card]; exact dvd_pow_self 2 hm.ne')
  have hy_ord' : orderOf (v : G) = 2 := by rw [Subgroup.orderOf_coe, hv_ord]
  obtain ⟨bx, cx, hxeq, hbx, hcx⟩ := exists_orderOf_two_components hBC u.1.2 hx_ord'
    (fun hb ↦ by
      have h1 : (u.1 : G) = 1 := mem_bot.mp ((disjoint_iff.mp hHB_disj) ▸ ⟨u.2, hb⟩)
      rw [h1, orderOf_one] at hx_ord'; omega)
    (fun hc ↦ by
      have h1 : (u.1 : G) = 1 := mem_bot.mp ((disjoint_iff.mp hHC_disj) ▸ ⟨u.2, hc⟩)
      rw [h1, orderOf_one] at hx_ord'; omega)
  obtain ⟨by_, cy, hyeq, hby, hcy⟩ := exists_orderOf_two_components hBC v.2.2 hy_ord'
    (fun hb ↦ by
      have h1 : (v : G) = 1 := mem_bot.mp ((disjoint_iff.mp hAB) ▸ ⟨v.2.1, hb⟩)
      rw [h1, orderOf_one] at hy_ord'; omega)
    (fun hc ↦ by
      have h1 : (v : G) = 1 := mem_bot.mp ((disjoint_iff.mp hAC) ▸ ⟨v.2.1, hc⟩)
      rw [h1, orderOf_one] at hy_ord'; omega)
  have hxy : (u.1 : G) = (v : G) := by
    rw [hxeq, hyeq, eq_of_orderOf_eq_two_of_isCyclic hB hbx hby,
      eq_of_orderOf_eq_two_of_isCyclic hC hcx hcy]
  have hx1 : (u.1 : G) = 1 := mem_bot.mp ((disjoint_iff.mp hHA_disj) ▸ ⟨u.2, hxy ▸ v.2.1⟩)
  rw [hx1, orderOf_one] at hx_ord'; omega

end TwoGroupCases

/-! ### Explicit permutation $\sigma$ and common transversal $Y$ for $0 < m < n$ -/

section TwoGroupTransversal

/-- The bit-rotation permutation $\sigma(i) = (i \bmod 2^r) \cdot 2^m + \lfloor i / 2^r \rfloor$
on $\{0, \dots, 2^{m+r} - 1\}$. -/
def twoGroupTransversalPerm (m r : ℕ) (i : ℕ) : ℕ :=
  (i % 2 ^ r) * 2 ^ m + i / 2 ^ r

/-- Definitional unfolding of `twoGroupTransversalPerm`. -/
theorem twoGroupTransversalPerm_def (m r i : ℕ) :
    twoGroupTransversalPerm m r i = (i % 2 ^ r) * 2 ^ m + i / 2 ^ r := (rfl)

/-- `twoGroupTransversalPerm m r` maps $\{0, \dots, 2^{m+r} - 1\}$ into itself. -/
theorem twoGroupTransversalPerm_lt {m r i : ℕ} (hi : i < 2 ^ (m + r)) :
    twoGroupTransversalPerm m r i < 2 ^ (m + r) := by
  rw [twoGroupTransversalPerm_def]
  have h2r : 0 < 2 ^ r := pow_pos (by decide) r
  have ht : i % 2 ^ r < 2 ^ r := Nat.mod_lt i h2r
  have hq : i / 2 ^ r < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul h2r, ← pow_add]; exact hi
  calc
    (i % 2 ^ r) * 2 ^ m + i / 2 ^ r < (i % 2 ^ r) * 2 ^ m + 2 ^ m := Nat.add_lt_add_left hq _
    _ = (i % 2 ^ r + 1) * 2 ^ m := by ring
    _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ ht
    _ = 2 ^ (m + r) := by rw [mul_comm, ← pow_add]

/-- Swapping `m` and `r` yields the two-sided inverse of `twoGroupTransversalPerm m r` on
$\{0, \dots, 2^{m+r} - 1\}$. -/
theorem twoGroupTransversalPerm_leftInverse {m r i : ℕ} (hi : i < 2 ^ (m + r)) :
    twoGroupTransversalPerm r m (twoGroupTransversalPerm m r i) = i := by
  rw [twoGroupTransversalPerm_def, twoGroupTransversalPerm_def]
  have h2r : 0 < 2 ^ r := pow_pos (by decide) r
  have h2m : 0 < 2 ^ m := pow_pos (by decide) m
  have hq : i / 2 ^ r < 2 ^ m := by rw [Nat.div_lt_iff_lt_mul h2r, ← pow_add]; exact hi
  have hmod : ((i % 2 ^ r) * 2 ^ m + i / 2 ^ r) % 2 ^ m = i / 2 ^ r := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hq]
  have hdiv : ((i % 2 ^ r) * 2 ^ m + i / 2 ^ r) / 2 ^ m = i % 2 ^ r := by
    rw [mul_comm (i % 2 ^ r), Nat.mul_add_div h2m, Nat.div_eq_of_lt hq, add_zero]
  rw [hmod, hdiv, Nat.div_add_mod']

/-- `twoGroupTransversalPerm m r` is injective on `Set.Iio (2 ^ (m + r))`. -/
theorem twoGroupTransversalPerm_injOn (m r : ℕ) :
    Set.InjOn (twoGroupTransversalPerm m r) (Set.Iio (2 ^ (m + r))) := by
  intro i hi j hj hij
  have h := congrArg (twoGroupTransversalPerm r m) hij
  rwa [twoGroupTransversalPerm_leftInverse hi, twoGroupTransversalPerm_leftInverse hj] at h

/-- When $i \equiv v \pmod{2^r}$, the difference $(i - \sigma(i)) - (v - \sigma(v))$ equals
$(\lfloor i / 2^r \rfloor - \lfloor v / 2^r \rfloor)(2^r - 1)$ in $\mathbb{Z}$. -/
theorem twoGroupTransversalPerm_sub_eq {m r i v : ℕ} (hmod : i % 2 ^ r = v % 2 ^ r) :
    ((i : ℤ) - (twoGroupTransversalPerm m r i : ℤ)) -
      ((v : ℤ) - (twoGroupTransversalPerm m r v : ℤ)) =
      (((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)) * ((2 ^ r : ℤ) - 1) := by
  have hi_eq : (i : ℤ) = ((i / 2 ^ r : ℕ) : ℤ) * (2 ^ r : ℤ) + ((i % 2 ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod' i (2 ^ r)).symm
  have hv_eq : (v : ℤ) = ((v / 2 ^ r : ℕ) : ℤ) * (2 ^ r : ℤ) + ((v % 2 ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod' v (2 ^ r)).symm
  simp only [twoGroupTransversalPerm_def, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
  rw [hi_eq, hv_eq, hmod]
  ring

/-- Quotient form of `twoGroupTransversalPerm_sub_eq`: when $i \equiv v \pmod{2^r}$,
$(i - \sigma(i)) - (v - \sigma(v)) = \frac{(i - v)(2^r - 1)}{2^r}$ in $\mathbb{Z}$. -/
theorem twoGroupTransversalPerm_sub_eq_ediv {m r i v : ℕ} (hmod : i % 2 ^ r = v % 2 ^ r) :
    ((i : ℤ) - (twoGroupTransversalPerm m r i : ℤ)) -
      ((v : ℤ) - (twoGroupTransversalPerm m r v : ℤ)) =
      (((i : ℤ) - (v : ℤ)) * ((2 ^ r : ℤ) - 1)) / (2 ^ r : ℤ) := by
  have hi_eq : (i : ℤ) = ((i / 2 ^ r : ℕ) : ℤ) * (2 ^ r : ℤ) + ((i % 2 ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod' i (2 ^ r)).symm
  have hv_eq : (v : ℤ) = ((v / 2 ^ r : ℕ) : ℤ) * (2 ^ r : ℤ) + ((v % 2 ^ r : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod' v (2 ^ r)).symm
  have hdiff : ((i : ℤ) - (v : ℤ)) * ((2 ^ r : ℤ) - 1) =
      ((((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)) * ((2 ^ r : ℤ) - 1)) * (2 ^ r : ℤ) := by
    rw [hi_eq, hv_eq, hmod]; ring
  rw [twoGroupTransversalPerm_sub_eq hmod, hdiff,
    Int.mul_ediv_cancel _ (by positivity : (2 ^ r : ℤ) ≠ 0)]

/-- The explicit common left transversal
$Y = \{ a^j c^{j 2^m} b^i c^{\sigma(i)} \mid 0 \le j < 2^r,\; 0 \le i < 2^{m+r} \}$
constructed from generators $a, b, c$ with $a^{2^r} = (bc)^{2^r}$. -/
def twoGroupCyclicSet {G : Type*} [Group G] (a b c : G) (m r : ℕ) : Set G :=
  {g | ∃ j < 2 ^ r, ∃ i < 2 ^ (m + r),
    g = a ^ j * c ^ (j * 2 ^ m) * (b ^ i * c ^ twoGroupTransversalPerm m r i)}

/-- Definitional unfolding of `twoGroupCyclicSet`. -/
theorem twoGroupCyclicSet_def {G : Type*} [Group G] (a b c : G) (m r : ℕ) :
    twoGroupCyclicSet a b c m r =
      {g | ∃ j < 2 ^ r, ∃ i < 2 ^ (m + r),
        g = a ^ j * c ^ (j * 2 ^ m) * (b ^ i * c ^ twoGroupTransversalPerm m r i)} := (rfl)

/-- Membership characterization for `twoGroupCyclicSet`. -/
@[simp, grind =]
theorem mem_twoGroupCyclicSet_iff {G : Type*} [Group G] {a b c g : G} {m r : ℕ} :
    g ∈ twoGroupCyclicSet a b c m r ↔
      ∃ j < 2 ^ r, ∃ i < 2 ^ (m + r),
        g = a ^ j * c ^ (j * 2 ^ m) * (b ^ i * c ^ twoGroupTransversalPerm m r i) := (Iff.rfl)

private lemma twoGroupCyclic_diff_eq {G : Type*} [CommGroup G] (a b c : G) (m r j i u v : ℕ) :
    (a ^ u * c ^ (u * 2 ^ m) * (b ^ v * c ^ twoGroupTransversalPerm m r v))⁻¹ *
      (a ^ j * c ^ (j * 2 ^ m) * (b ^ i * c ^ twoGroupTransversalPerm m r i)) =
    a ^ ((j : ℤ) - u) * b ^ ((i : ℤ) - v) *
      c ^ ((((j : ℤ) - u) * (2 ^ m : ℤ)) +
        ((twoGroupTransversalPerm m r i : ℤ) - twoGroupTransversalPerm m r v)) := by
  have h1 : ∀ x : G, ∀ p q : ℕ, (x ^ p)⁻¹ * x ^ q = x ^ ((q : ℤ) - p) := fun x p q ↦ by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, sub_eq_neg_add]
  have h2 : (a ^ u * c ^ (u * 2 ^ m) * (b ^ v * c ^ twoGroupTransversalPerm m r v))⁻¹ *
        (a ^ j * c ^ (j * 2 ^ m) * (b ^ i * c ^ twoGroupTransversalPerm m r i)) =
      ((a ^ u)⁻¹ * a ^ j) * ((b ^ v)⁻¹ * b ^ i) *
        (((c ^ (u * 2 ^ m))⁻¹ * c ^ (j * 2 ^ m)) *
          ((c ^ twoGroupTransversalPerm m r v)⁻¹ * c ^ twoGroupTransversalPerm m r i)) := by
    simp only [mul_inv_rev]; ac_rfl
  rw [h2, h1, h1, h1, h1, ← zpow_add]; congr 1; push_cast; ring

private lemma twoGroupCyclic_twoPow_dvd_of_mem_inf {G : Type*} [CommGroup G] [Finite G]
    {m r : ℕ} {A B C : Subgroup G} (hA_card : Nat.card A = 2 ^ (m + r))
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) {a : G} (ha : Subgroup.zpowers a = A)
    {k : ℤ} (hk : a ^ k ∈ A ⊓ (B ⊔ C)) : (2 ^ r : ℤ) ∣ k := by
  have ha_ord : orderOf a = 2 ^ (m + r) := by rw [← Nat.card_zpowers, ha, hA_card]
  have hABC_eq := zpowers_pow_eq_of_card_two (Nat.le_add_right m r) ha hA_card inf_le_left hABC_card
  rw [Nat.add_sub_cancel_left] at hABC_eq
  obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hABC_eq ▸ hk)
  rw [← zpow_natCast, ← zpow_mul] at ht
  have hmod' : (2 ^ (m + r) : ℤ) ∣ (2 ^ r : ℤ) * t - k := by
    simpa [ha_ord, Nat.cast_pow] using Int.modEq_iff_dvd.mp (zpow_eq_zpow_iff_modEq.mp ht.symm)
  have h2r_dvd : (2 ^ r : ℤ) ∣ (2 ^ (m + r) : ℤ) := by
    exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_add_left r m)
  simpa only [sub_sub_cancel] using dvd_sub (dvd_mul_right (2 ^ r : ℤ) t) (dvd_trans h2r_dvd hmod')

private lemma twoGroupCyclic_index_eq {G : Type*} [CommGroup G]
    {m r : ℕ} {A B C : Subgroup G} (hG_eq : A ⊔ B ⊔ C = ⊤) (hBC : Disjoint B C)
    (hA_card : Nat.card A = 2 ^ (m + r)) (hB_card : Nat.card B = 2 ^ (m + r))
    (hC_card : Nat.card C = 2 ^ (m + r)) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) :
    ∀ H : Subgroup G, Nat.card H = 2 ^ (m + r) → H.index = 2 ^ r * 2 ^ (m + r) := by
  have hBC_card : Nat.card ↥(B ⊔ C) = 2 ^ (m + r) * 2 ^ (m + r) := by
    have hmul := Group.card_sup_mul_card_inf_of_normal B C
    rwa [disjoint_iff.mp hBC, card_bot, mul_one, hB_card, hC_card] at hmul
  have hG_card : Nat.card G = 2 ^ (m + r) * (2 ^ r * 2 ^ (m + r)) := by
    have hmul := Group.card_sup_mul_card_inf_of_normal A (B ⊔ C)
    rw [show A ⊔ (B ⊔ C) = ⊤ by rw [← sup_assoc, hG_eq], card_top, hABC_card, hA_card,
      hBC_card] at hmul
    rw [show 2 ^ (m + r) * (2 ^ (m + r) * 2 ^ (m + r)) =
      (2 ^ (m + r) * (2 ^ r * 2 ^ (m + r))) * 2 ^ m by rw [pow_add 2 m r]; ring] at hmul
    exact Nat.mul_right_cancel (pow_pos (by decide) m) hmul
  intro H hH
  have hmul := H.card_mul_index
  rw [hH, hG_card] at hmul
  exact Nat.mul_left_cancel (pow_pos (by decide) (m + r)) hmul

/-- Given generators `a, b, c` of cyclic subgroups `A, B, C` of order `2 ^ (m + r)` (`0 < r`)
generating a finite abelian group `G` with `Disjoint B C`, `|A ∩ BC| = 2 ^ m`, and
`a ^ (2 ^ r) = (b * c) ^ (2 ^ r)`, the explicit set `twoGroupCyclicSet a b c m r` is a common
left transversal of `A`, `B`, and `C`. -/
theorem twoGroupCyclicSet_mem_commonTransversals
    {G : Type*} [CommGroup G] [Finite G] {m r : ℕ} (hr : 0 < r)
    {A B C : Subgroup G} {a b c : G}
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hBC : Disjoint B C)
    (hA_card : Nat.card A = 2 ^ (m + r)) (hB_card : Nat.card B = 2 ^ (m + r))
    (hC_card : Nat.card C = 2 ^ (m + r)) (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m)
    (ha : Subgroup.zpowers a = A) (hb : Subgroup.zpowers b = B) (hc : Subgroup.zpowers c = C)
    (hrel : a ^ (2 ^ r) = (b * c) ^ (2 ^ r)) :
    twoGroupCyclicSet a b c m r ∈ commonTransversals ![A, B, C] := by
  classical
  let _ := Fintype.ofFinite G
  let φ : Fin (2 ^ r) × Fin (2 ^ (m + r)) → G := fun x ↦
    a ^ x.1.1 * c ^ (x.1.1 * 2 ^ m) * (b ^ x.2.1 * c ^ twoGroupTransversalPerm m r x.2.1)
  have hrange : Set.range φ = twoGroupCyclicSet a b c m r := by
    ext g; simp [mem_twoGroupCyclicSet_iff, Prod.exists, Fin.exists_iff, φ, eq_comm]
  have hidx := twoGroupCyclic_index_eq hG_eq hBC hA_card hB_card hC_card hABC_card
  have hb_ord : orderOf b = 2 ^ (m + r) := by rw [← Nat.card_zpowers, hb, hB_card]
  have hc_ord : orderOf c = 2 ^ (m + r) := by rw [← Nat.card_zpowers, hc, hC_card]
  have hABC_eq : A ⊓ (B ⊔ C) = Subgroup.zpowers (a ^ (2 ^ r)) := by
    simpa [Nat.add_sub_cancel_left] using
      zpowers_pow_eq_of_card_two (Nat.le_add_right m r) ha hA_card inf_le_left hABC_card
  have hcomp_of_inj : ∀ H : Subgroup G, Nat.card H = 2 ^ (m + r) →
      Function.Injective (fun x : Fin (2 ^ r) × Fin (2 ^ (m + r)) ↦ (φ x : G ⧸ H)) →
      IsComplement (Set.range φ) (H : Set G) := fun H hH hinj ↦ by
    let _ := Fintype.ofFinite (G ⧸ H)
    refine isComplement_range_of_bijective_mk H φ
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card, hidx H hH]
  rw [← hrange, mem_commonTransversals_iff]
  simp only [forall_fin_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  refine ⟨hcomp_of_inj A hA_card ?_, hcomp_of_inj B hB_card ?_, hcomp_of_inj C hC_card ?_⟩
  · -- Distinct modulo A
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hq
    have hmem : (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) ∈ A := QuotientGroup.eq.mp hq.symm
    rw [show (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) = _ from
      twoGroupCyclic_diff_eq a b c m r j i u v] at hmem
    set kC : ℤ := ((j : ℤ) - u) * (2 ^ m : ℤ) +
      ((twoGroupTransversalPerm m r i : ℤ) - twoGroupTransversalPerm m r v)
    have hbc_inf : b ^ ((i : ℤ) - v) * c ^ kC ∈ A ⊓ (B ⊔ C) :=
      ⟨by
        have h1 := A.mul_mem (A.inv_mem (A.zpow_mem (ha ▸ mem_zpowers a) ((j : ℤ) - u))) hmem
        rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul] at h1,
       (B ⊔ C).mul_mem (mem_sup_left (B.zpow_mem (hb ▸ mem_zpowers b) _))
        (mem_sup_right (C.zpow_mem (hc ▸ mem_zpowers c) _))⟩
    obtain ⟨t, ht⟩ := mem_zpowers_iff.mp (hABC_eq ▸ hbc_inf)
    rw [hrel, mul_pow, mul_zpow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul] at ht
    have hbc_eq : b ^ ((i : ℤ) - v - (2 ^ r : ℤ) * t) = c ^ ((2 ^ r : ℤ) * t - kC) := by
      rw [zpow_sub b ((i : ℤ) - v) ((2 ^ r : ℤ) * t), zpow_sub c ((2 ^ r : ℤ) * t) kC,
        mul_inv_eq_iff_eq_mul,
        show c ^ ((2 ^ r : ℤ) * t) * (c ^ kC)⁻¹ * b ^ ((2 ^ r : ℤ) * t) =
          (b ^ ((2 ^ r : ℤ) * t) * c ^ ((2 ^ r : ℤ) * t)) * (c ^ kC)⁻¹ by ac_rfl,
        show b ^ ((2 ^ r : ℤ) * t) * c ^ ((2 ^ r : ℤ) * t) = b ^ ((i : ℤ) - v) * c ^ kC by
          simpa [Nat.cast_pow] using ht,
        mul_inv_cancel_right]
    have hb1 : b ^ ((i : ℤ) - v - (2 ^ r : ℤ) * t) = 1 := mem_bot.mp ((disjoint_iff.mp hBC) ▸
      ⟨B.zpow_mem (hb ▸ mem_zpowers b) _, hbc_eq ▸ C.zpow_mem (hc ▸ mem_zpowers c) _⟩)
    have hc1 : c ^ ((2 ^ r : ℤ) * t - kC) = 1 := hbc_eq ▸ hb1
    have hdvd_b : (2 ^ (m + r) : ℤ) ∣ (i : ℤ) - v - (2 ^ r : ℤ) * t := by
      simpa [hb_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hb1
    have hdvd_c : (2 ^ (m + r) : ℤ) ∣ (2 ^ r : ℤ) * t - kC := by
      simpa [hc_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hc1
    have hdvd_r : (2 ^ r : ℤ) ∣ (i : ℤ) - v := by
      have h2r : (2 ^ r : ℤ) ∣ (2 ^ (m + r) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_add_left r m)
      simpa using dvd_add (dvd_trans h2r hdvd_b) (dvd_mul_right (2 ^ r : ℤ) t)
    have hmod_iv : i % 2 ^ r = v % 2 ^ r := by
      have hmeq : (i : ℤ) ≡ (v : ℤ) [ZMOD (2 ^ r : ℤ)] :=
        Int.modEq_iff_dvd.mpr (by simpa [neg_sub] using hdvd_r.neg_right)
      exact_mod_cast hmeq
    have hdvd_sum : (2 ^ (m + r) : ℤ) ∣
        (((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)) * ((2 ^ r : ℤ) - 1) -
          ((j : ℤ) - u) * (2 ^ m : ℤ) := by
      have hsum := dvd_add hdvd_b hdvd_c
      have hident : ((i : ℤ) - v - (2 ^ r : ℤ) * t) + ((2 ^ r : ℤ) * t - kC) =
          (((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)) * ((2 ^ r : ℤ) - 1) -
            ((j : ℤ) - u) * (2 ^ m : ℤ) := by
        rw [← twoGroupTransversalPerm_sub_eq (m := m) hmod_iv]; simp only [kC]; ring
      rwa [hident] at hsum
    have hdvd_2m : (2 ^ m : ℤ) ∣
        (((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)) * ((2 ^ r : ℤ) - 1) := by
      have h2m : (2 ^ m : ℤ) ∣ (2 ^ (m + r) : ℤ) := by
        exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_add_right m r)
      simpa using dvd_add (dvd_trans h2m hdvd_sum) (dvd_mul_left (2 ^ m : ℤ) ((j : ℤ) - u))
    have hodd : Odd (2 ^ r - 1) := by
      obtain ⟨w, hw⟩ := even_iff_two_dvd.mpr (dvd_pow_self 2 hr.ne')
      have hw_pos : 0 < w := by have := pow_pos (a := 2) (by decide) r; omega
      exact ⟨w - 1, by omega⟩
    have hncop : Nat.Coprime (2 ^ m) (2 ^ r - 1) :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ by obtain ⟨w, hw⟩ := hodd; omega).pow_left m
    have hdvd_q : (2 ^ m : ℤ) ∣ ((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ) := by
      have hcast : ((2 ^ r - 1 : ℕ) : ℤ) = (2 ^ r : ℤ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_pow r 2 (by decide))]; push_cast; rfl
      rw [← hcast] at hdvd_2m
      have hnat : 2 ^ m ∣
          (((i / 2 ^ r : ℕ) : ℤ) - ((v / 2 ^ r : ℕ) : ℤ)).natAbs * (2 ^ r - 1) := by
        have h1 := Int.natCast_dvd.mp hdvd_2m
        rwa [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact Int.natCast_dvd.mpr (hncop.dvd_of_dvd_mul_right hnat)
    have hq_eq : i / 2 ^ r = v / 2 ^ r := eq_of_lt_of_dvd_sub
      (by rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) r), ← pow_add]; exact hi)
      (by rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) r), ← pow_add]; exact hv) hdvd_q
    have hiv : i = v := by
      rw [← Nat.div_add_mod' i (2 ^ r), ← Nat.div_add_mod' v (2 ^ r), hq_eq, hmod_iv]
    rw [hq_eq, sub_self, zero_mul, zero_sub, dvd_neg,
      show (2 ^ (m + r) : ℤ) = (2 ^ r : ℤ) * (2 ^ m : ℤ) by rw [pow_add, mul_comm]] at hdvd_sum
    have hju : j = u := eq_of_lt_of_dvd_sub hj hu
      ((Int.mul_dvd_mul_iff_right (by positivity : (2 ^ m : ℤ) ≠ 0)).mp hdvd_sum)
    exact Prod.ext (Fin.ext hju) (Fin.ext hiv)
  · -- Distinct modulo B
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hq
    have hmem : (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) ∈ B := QuotientGroup.eq.mp hq.symm
    rw [show (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) = _ from
      twoGroupCyclic_diff_eq a b c m r j i u v] at hmem
    set kC : ℤ := ((j : ℤ) - u) * (2 ^ m : ℤ) +
      ((twoGroupTransversalPerm m r i : ℤ) - twoGroupTransversalPerm m r v)
    have hacB : a ^ ((j : ℤ) - u) * c ^ kC ∈ B := by
      have h1 := B.mul_mem hmem (B.inv_mem (B.zpow_mem (hb ▸ mem_zpowers b) ((i : ℤ) - v)))
      rwa [show a ^ ((j : ℤ) - u) * b ^ ((i : ℤ) - v) * c ^ kC * (b ^ ((i : ℤ) - v))⁻¹ =
        a ^ ((j : ℤ) - u) * c ^ kC * (b ^ ((i : ℤ) - v) * (b ^ ((i : ℤ) - v))⁻¹) by ac_rfl,
        mul_inv_cancel, mul_one] at h1
    have ha_inf : a ^ ((j : ℤ) - u) ∈ A ⊓ (B ⊔ C) :=
      ⟨A.zpow_mem (ha ▸ mem_zpowers a) _, by
        rw [← mul_inv_cancel_right (a ^ ((j : ℤ) - u)) (c ^ kC)]
        exact (B ⊔ C).mul_mem (mem_sup_left hacB)
          (mem_sup_right (C.inv_mem (C.zpow_mem (hc ▸ mem_zpowers c) kC)))⟩
    have hju : j = u := eq_of_lt_of_dvd_sub hj hu
      (twoGroupCyclic_twoPow_dvd_of_mem_inf hA_card hABC_card ha ha_inf)
    subst hju
    have hc1 : c ^ ((twoGroupTransversalPerm m r i : ℤ) - twoGroupTransversalPerm m r v) = 1 :=
      mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨by simpa [kC] using hacB,
        C.zpow_mem (hc ▸ mem_zpowers c) _⟩)
    have hσ_eq : twoGroupTransversalPerm m r i = twoGroupTransversalPerm m r v :=
      eq_of_lt_of_dvd_sub (twoGroupTransversalPerm_lt hi) (twoGroupTransversalPerm_lt hv)
        (by simpa [hc_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hc1)
    exact Prod.ext rfl (Fin.ext (twoGroupTransversalPerm_injOn m r hi hv hσ_eq))
  · -- Distinct modulo C
    rintro ⟨⟨j, hj⟩, ⟨i, hi⟩⟩ ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ hq
    have hmem : (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) ∈ C := QuotientGroup.eq.mp hq.symm
    rw [show (φ (⟨u, hu⟩, ⟨v, hv⟩))⁻¹ * φ (⟨j, hj⟩, ⟨i, hi⟩) = _ from
      twoGroupCyclic_diff_eq a b c m r j i u v] at hmem
    set kC : ℤ := ((j : ℤ) - u) * (2 ^ m : ℤ) +
      ((twoGroupTransversalPerm m r i : ℤ) - twoGroupTransversalPerm m r v)
    have habC : a ^ ((j : ℤ) - u) * b ^ ((i : ℤ) - v) ∈ C := by
      have h1 := C.mul_mem hmem (C.inv_mem (C.zpow_mem (hc ▸ mem_zpowers c) kC))
      rwa [mul_inv_cancel_right] at h1
    have ha_inf : a ^ ((j : ℤ) - u) ∈ A ⊓ (B ⊔ C) :=
      ⟨A.zpow_mem (ha ▸ mem_zpowers a) _, by
        rw [← mul_inv_cancel_right (a ^ ((j : ℤ) - u)) (b ^ ((i : ℤ) - v))]
        exact (B ⊔ C).mul_mem (mem_sup_right habC)
          (mem_sup_left (B.inv_mem (B.zpow_mem (hb ▸ mem_zpowers b) _)))⟩
    have hju : j = u := eq_of_lt_of_dvd_sub hj hu
      (twoGroupCyclic_twoPow_dvd_of_mem_inf hA_card hABC_card ha ha_inf)
    subst hju
    have hb1 : b ^ ((i : ℤ) - v) = 1 :=
      mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨B.zpow_mem (hb ▸ mem_zpowers b) _, by simpa using habC⟩)
    exact Prod.ext rfl (Fin.ext (eq_of_lt_of_dvd_sub hi hv
      (by simpa [hb_ord, Nat.cast_pow] using orderOf_dvd_iff_zpow_eq_one.mpr hb1)))

private lemma orderOf_mul_eq_lcm_of_disjoint {G : Type*} [CommGroup G]
    {B C : Subgroup G} (hBC : Disjoint B C) {x y : G} (hx : x ∈ B) (hy : y ∈ C) :
    orderOf (x * y) = Nat.lcm (orderOf x) (orderOf y) := by
  apply Nat.dvd_antisymm
  · rw [orderOf_dvd_iff_pow_eq_one, mul_pow,
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _),
      orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _), mul_one]
  · refine Nat.lcm_dvd ?_ ?_ <;> rw [orderOf_dvd_iff_pow_eq_one]
    · have hpow : x ^ orderOf (x * y) = (y ^ orderOf (x * y))⁻¹ :=
        mul_eq_one_iff_eq_inv.mp (by rw [← mul_pow, pow_orderOf_eq_one])
      exact mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨B.pow_mem hx _, hpow ▸ C.inv_mem (C.pow_mem hy _)⟩)
    · have hpow : (x ^ orderOf (x * y))⁻¹ = y ^ orderOf (x * y) :=
        mul_eq_one_iff_inv_eq.mp (by rw [← mul_pow, pow_orderOf_eq_one])
      exact mem_bot.mp ((disjoint_iff.mp hBC) ▸ ⟨hpow ▸ B.inv_mem (B.pow_mem hx _), C.pow_mem hy _⟩)

private lemma orderOf_component_eq_twoPow {G : Type*} [CommGroup G] {n m : ℕ} (hmn : m ≤ n)
    {A C : Subgroup G} (hAC : Disjoint A C) {a x y : G} (ha : Subgroup.zpowers a = A)
    (ha_ord : orderOf a = 2 ^ n) (hyC : y ∈ C) (hxy : a ^ (2 ^ (n - m)) = x * y)
    (hx_dvd : orderOf x ∣ 2 ^ m) : orderOf x = 2 ^ m := by
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx_dvd
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · rw [hk, show k = 0 by omega]
  · by_contra hne
    have hk_lt : k < m := lt_of_le_of_ne hk_le fun h ↦ hne (by rw [hk, h])
    have hx_pow : x ^ (2 ^ (m - 1)) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hk ▸ Nat.pow_dvd_pow 2 (by omega))
    have ha_pow : a ^ (2 ^ (n - 1)) = y ^ (2 ^ (m - 1)) := calc
      a ^ (2 ^ (n - 1)) = (a ^ (2 ^ (n - m))) ^ (2 ^ (m - 1)) := by
        rw [← pow_mul, ← pow_add, show (n - m) + (m - 1) = n - 1 by omega]
      _ = x ^ (2 ^ (m - 1)) * y ^ (2 ^ (m - 1)) := by rw [hxy, mul_pow]
      _ = y ^ (2 ^ (m - 1)) := by rw [hx_pow, one_mul]
    have ha_1 : a ^ (2 ^ (n - 1)) = 1 := mem_bot.mp ((disjoint_iff.mp hAC) ▸
      ⟨A.pow_mem (ha ▸ mem_zpowers a) _, ha_pow ▸ C.pow_mem hyC _⟩)
    have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
      (ha_ord ▸ orderOf_dvd_iff_pow_eq_one.mpr ha_1)
    omega

private lemma exists_generator_pow_eq_twoPow {G : Type*} [Group G] [Finite G]
    {n m : ℕ} (hmn : m ≤ n) {B : Subgroup G} {b₀ x : G}
    (hb₀ : Subgroup.zpowers b₀ = B) (hB_card : Nat.card B = 2 ^ n)
    (hx : x ∈ B) (hx_ord : orderOf x = 2 ^ m) :
    ∃ b : G, Subgroup.zpowers b = B ∧ b ^ (2 ^ (n - m)) = x := by
  have hb₀_ord : orderOf b₀ = 2 ^ n := by rw [← Nat.card_zpowers, hb₀, hB_card]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · have hx1 : x = 1 := orderOf_eq_one_iff.mp (by simpa using hx_ord)
    exact ⟨b₀, hb₀, by rw [Nat.sub_zero, ← hb₀_ord, pow_orderOf_eq_one, hx1]⟩
  · obtain ⟨u, hu⟩ := mem_powers_iff_mem_zpowers.mpr (hb₀ ▸ hx)
    dsimp only at hu
    have hdiv : 2 ^ n / Nat.gcd (2 ^ n) u = 2 ^ m := by rw [← hb₀_ord, ← orderOf_pow, hu, hx_ord]
    have hgcd_mul : Nat.gcd (2 ^ n) u * 2 ^ m = 2 ^ n := by
      rw [← hdiv, Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)]
    have hgcd : Nat.gcd (2 ^ n) u = 2 ^ (n - m) := by
      have hsplit : 2 ^ n = 2 ^ (n - m) * 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hmn]
      nth_rw 2 [hsplit] at hgcd_mul
      exact Nat.mul_right_cancel (pow_pos (by decide) m) hgcd_mul
    obtain ⟨s, hs⟩ := hgcd ▸ Nat.gcd_dvd_right (2 ^ n) u
    have hndvd : ¬ 2 ∣ s := by
      rintro ⟨t, rfl⟩
      have hdvd_gcd : 2 ^ (n - m + 1) ∣ 2 ^ (n - m) :=
        hgcd ▸ Nat.dvd_gcd (Nat.pow_dvd_pow 2 (by omega)) ⟨t, by rw [hs, pow_succ]; ring⟩
      have hle := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hdvd_gcd
      omega
    have hcop : Nat.Coprime s (2 ^ n) :=
      ((Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm).pow_right n
    refine ⟨b₀ ^ s, le_antisymm ?_ ?_, by rw [← pow_mul, mul_comm s, ← hs, hu]⟩
    · rw [← hb₀, zpowers_le]; exact Subgroup.pow_mem _ (mem_zpowers b₀) s
    · rw [← hb₀, zpowers_le]; exact mem_zpowers_pow_iff.mpr (hb₀_ord ▸ hcop)

/-- Given pairwise disjoint cyclic subgroups $A, B, C$ of equal order $2^n$ in a finite abelian
group $G$ with $|A \cap BC| = 2^m$, there exist generators $a, b, c$ of $A, B, C$ satisfying
$a^{2^{n-m}} = (bc)^{2^{n-m}}$. -/
theorem exists_adapted_generators_twoGroup
    {G : Type*} [CommGroup G] [Finite G] {n m : ℕ} {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n) (hC_card : Nat.card C = 2 ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) :
    ∃ a b c : G, Subgroup.zpowers a = A ∧ Subgroup.zpowers b = B ∧ Subgroup.zpowers c = C ∧
      a ^ (2 ^ (n - m)) = (b * c) ^ (2 ^ (n - m)) := by
  have hmn : m ≤ n := le_of_natCard_inf_eq_pow_two hA_card hABC_card
  obtain ⟨a, ha⟩ := exists_generator_of_isCyclic hA
  obtain ⟨b₀, hb₀⟩ := exists_generator_of_isCyclic hB
  obtain ⟨c₀, hc₀⟩ := exists_generator_of_isCyclic hC
  have ha_ord : orderOf a = 2 ^ n := by rw [← Nat.card_zpowers, ha, hA_card]
  have hABC_eq := zpowers_pow_eq_of_card_two hmn ha hA_card inf_le_left hABC_card
  obtain ⟨x, hxB, y, hyC, hxy⟩ := mem_sup.mp (hABC_eq ▸ mem_zpowers (a ^ (2 ^ (n - m)))).2
  have hord_lcm : Nat.lcm (orderOf x) (orderOf y) = 2 ^ m := by
    rw [← orderOf_mul_eq_lcm_of_disjoint hBC hxB hyC, hxy, ← Nat.card_zpowers, ← hABC_eq,
      hABC_card]
  have hx_ord : orderOf x = 2 ^ m :=
    orderOf_component_eq_twoPow hmn hAC ha ha_ord hyC hxy.symm (hord_lcm ▸ Nat.dvd_lcm_left _ _)
  have hy_ord : orderOf y = 2 ^ m :=
    orderOf_component_eq_twoPow hmn hAB ha ha_ord hxB (hxy.symm.trans (mul_comm x y))
      (hord_lcm ▸ Nat.dvd_lcm_right _ _)
  obtain ⟨b, hb, hbx⟩ := exists_generator_pow_eq_twoPow hmn hb₀ hB_card hxB hx_ord
  obtain ⟨c, hc, hcy⟩ := exists_generator_pow_eq_twoPow hmn hc₀ hC_card hyC hy_ord
  exact ⟨a, b, c, ha, hb, hc, by rw [mul_pow, hbx, hcy, hxy]⟩

/-- If pairwise disjoint cyclic subgroups $A, B, C$ of equal order $2^n$ generate a finite abelian
group $G$ with $|A \cap BC| = 2^m$ and $m < n$, then $A, B, C$ admit a common left transversal in
$G$. -/
theorem commonTransversals_nonempty_of_isPGroup_two_lt
    {G : Type*} [CommGroup G] [Finite G] {n m : ℕ} (hmn : m < n) {A B C : Subgroup G}
    (hA : IsCyclic A) (hB : IsCyclic B) (hC : IsCyclic C)
    (hG_eq : A ⊔ B ⊔ C = ⊤) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hA_card : Nat.card A = 2 ^ n) (hB_card : Nat.card B = 2 ^ n) (hC_card : Nat.card C = 2 ^ n)
    (hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ m) :
    (commonTransversals ![A, B, C]).Nonempty := by
  obtain ⟨a, b, c, ha, hb, hc, hrel⟩ :=
    exists_adapted_generators_twoGroup hA hB hC hAB hAC hBC hA_card hB_card hC_card hABC_card
  set r : ℕ := n - m
  have hr : 0 < r := Nat.sub_pos_of_lt hmn
  rw [← Nat.add_sub_of_le hmn.le] at hA_card hB_card hC_card
  exact ⟨twoGroupCyclicSet a b c m r,
    twoGroupCyclicSet_mem_commonTransversals hr hG_eq hBC hA_card hB_card hC_card hABC_card
      ha hb hc hrel⟩

end TwoGroupTransversal

/-! ### Concrete non-vacuity witness on `Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)` -/

section Witness

private lemma orderOf_eq_four_of_zmod4_coord {G : Type*} [Group G] (x : G) (coord : G → ZMod 4)
    (hx4 : x ^ 4 = 1) (hcoord : ∀ k : ℕ, coord (x ^ k) = (k : ZMod 4)) : orderOf x = 4 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨hx4, fun k hk4 hk0 hxk ↦ ?_⟩
  have h1 : (k : ZMod 4) = 0 := by rw [← hcoord k, hxk]; simpa using hcoord 0
  exact Nat.not_dvd_of_pos_of_lt hk0 hk4 ((ZMod.natCast_eq_zero_iff k 4).mp h1)

private lemma disjoint_zpowers_four_of_coord {G : Type*} [Group G] (x y : G)
    (hx4 : orderOf x = 4) (coord : G → ZMod 4)
    (hx_coord : ∀ k : ℤ, coord (x ^ k) = (k : ZMod 4)) (hy_coord : ∀ l : ℤ, coord (y ^ l) = 0) :
    Disjoint (Subgroup.zpowers x) (Subgroup.zpowers y) := by
  rw [disjoint_iff, eq_bot_iff]
  rintro g ⟨hgx, hgy⟩
  obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgx
  obtain ⟨l, hl⟩ := mem_zpowers_iff.mp hgy
  rw [mem_bot, ← orderOf_dvd_iff_zpow_eq_one, hx4]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd k 4).mp (by rw [← hx_coord k, ← hl, hy_coord l])

/-- Concrete non-vacuity witness on `Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)` with $n = 2$,
$m = 1$, $r = 1$: the three cyclic subgroups generated by $(1, 1, 1)$, $(1, 0, 0)$, and
$(0, 1, 0)$ satisfy all hypotheses of the $0 < m < n$ case, admit no common complement, and admit
the explicit common transversal `twoGroupCyclicSet a b c 1 1`. -/
theorem twoGroupCyclicSet_zmod_witness :
    let G := Multiplicative (ZMod 4 × ZMod 4 × ZMod 2)
    let a : G := Multiplicative.ofAdd (1, 1, 1)
    let b : G := Multiplicative.ofAdd (1, 0, 0)
    let c : G := Multiplicative.ofAdd (0, 1, 0)
    let A : Subgroup G := Subgroup.zpowers a
    let B : Subgroup G := Subgroup.zpowers b
    let C : Subgroup G := Subgroup.zpowers c
    IsPGroup 2 G ∧ A ⊔ B ⊔ C = ⊤ ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      Nat.card A = 2 ^ 2 ∧ Nat.card B = 2 ^ 2 ∧ Nat.card C = 2 ^ 2 ∧
      Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ 1 ∧ a ^ 2 = (b * c) ^ 2 ∧
      commonComplements ![A, B, C] = ∅ ∧
      twoGroupCyclicSet a b c 1 1 ∈ commonTransversals ![A, B, C] := by
  intro G a b c A B C
  have ha_zpow :
      ∀ k : ℤ, a ^ k = Multiplicative.ofAdd ((k : ZMod 4), (k : ZMod 4), (k : ZMod 2)) := fun k ↦
    Multiplicative.toAdd.injective (by
      change k • ((1, 1, 1) : ZMod 4 × ZMod 4 × ZMod 2) = _; ext <;> simp)
  have hb_zpow : ∀ k : ℤ, b ^ k = Multiplicative.ofAdd ((k : ZMod 4), 0, 0) := fun k ↦
    Multiplicative.toAdd.injective (by
      change k • ((1, 0, 0) : ZMod 4 × ZMod 4 × ZMod 2) = _; ext <;> simp)
  have hc_zpow : ∀ k : ℤ, c ^ k = Multiplicative.ofAdd (0, (k : ZMod 4), 0) := fun k ↦
    Multiplicative.toAdd.injective (by
      change k • ((0, 1, 0) : ZMod 4 × ZMod 4 × ZMod 2) = _; ext <;> simp)
  have ha_pow : ∀ k : ℕ, a ^ k = Multiplicative.ofAdd ((k : ZMod 4), (k : ZMod 4), (k : ZMod 2)) :=
    fun k ↦ by simpa [zpow_natCast] using ha_zpow k
  have hb_pow : ∀ k : ℕ, b ^ k = Multiplicative.ofAdd ((k : ZMod 4), 0, 0) :=
    fun k ↦ by simpa [zpow_natCast] using hb_zpow k
  have hc_pow : ∀ k : ℕ, c ^ k = Multiplicative.ofAdd (0, (k : ZMod 4), 0) :=
    fun k ↦ by simpa [zpow_natCast] using hc_zpow k
  have hG_p : IsPGroup 2 G := fun g ↦ ⟨2, Multiplicative.toAdd.injective (by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    change (4 : ℕ) • (x, y, z) = (0, 0, 0)
    ext
    · change (4 : ℕ) • x = 0; rw [nsmul_eq_mul]; exact zero_mul x
    · change (4 : ℕ) • y = 0; rw [nsmul_eq_mul]; exact zero_mul y
    · change (4 : ℕ) • z = 0; rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 2) = 0 by decide, zero_mul])⟩
  have ha_ord : orderOf a = 4 := orderOf_eq_four_of_zmod4_coord a (fun x : G ↦ x.toAdd.1)
    (by rw [ha_pow]; rfl) fun k ↦ by rw [ha_pow]; rfl
  have hb_ord : orderOf b = 4 := orderOf_eq_four_of_zmod4_coord b (fun x : G ↦ x.toAdd.1)
    (by rw [hb_pow]; rfl) fun k ↦ by rw [hb_pow]; rfl
  have hc_ord : orderOf c = 4 := orderOf_eq_four_of_zmod4_coord c (fun x : G ↦ x.toAdd.2.1)
    (by rw [hc_pow]; rfl) fun k ↦ by rw [hc_pow]; rfl
  have hA_card : Nat.card A = 2 ^ 2 := by rw [Nat.card_zpowers, ha_ord]; rfl
  have hB_card : Nat.card B = 2 ^ 2 := by rw [Nat.card_zpowers, hb_ord]; rfl
  have hC_card : Nat.card C = 2 ^ 2 := by rw [Nat.card_zpowers, hc_ord]; rfl
  have hG_eq : A ⊔ B ⊔ C = ⊤ := eq_top_iff.mpr fun g _ ↦ by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
    let u : ℤ := (z.val : ℤ)
    let v : ℤ := ((x - (u : ZMod 4)).val : ℤ)
    let w : ℤ := ((y - (u : ZMod 4)).val : ℤ)
    have hprod : a ^ u * b ^ v * c ^ w = Multiplicative.ofAdd (x, y, z) := by
      rw [ha_zpow, hb_zpow, hc_zpow]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
      ext
      · change (u : ZMod 4) + (v : ZMod 4) + 0 = x; simp [v]
      · change (u : ZMod 4) + 0 + (w : ZMod 4) = y; simp [w]
      · change (u : ZMod 2) + 0 + 0 = z; simp [u]
    rw [← hprod]
    exact mul_mem (mul_mem (mem_sup_left (mem_sup_left (mem_zpowers_iff.mpr ⟨u, rfl⟩)))
      (mem_sup_left (mem_sup_right (mem_zpowers_iff.mpr ⟨v, rfl⟩))))
      (mem_sup_right (mem_zpowers_iff.mpr ⟨w, rfl⟩))
  have hAB : Disjoint A B := disjoint_zpowers_four_of_coord a b ha_ord (fun x : G ↦ x.toAdd.2.1)
    (fun k ↦ by rw [ha_zpow]; rfl) (fun l ↦ by rw [hb_zpow]; rfl)
  have hAC : Disjoint A C := disjoint_zpowers_four_of_coord a c ha_ord (fun x : G ↦ x.toAdd.1)
    (fun k ↦ by rw [ha_zpow]; rfl) (fun l ↦ by rw [hc_zpow]; rfl)
  have hBC : Disjoint B C := disjoint_zpowers_four_of_coord b c hb_ord (fun x : G ↦ x.toAdd.1)
    (fun k ↦ by rw [hb_zpow]; rfl) (fun l ↦ by rw [hc_zpow]; rfl)
  have hrel : a ^ 2 = (b * c) ^ 2 := by
    rw [mul_pow, ha_pow, hb_pow, hc_pow]; exact Multiplicative.toAdd.injective (by ext <;> decide)
  have hABC_eq : A ⊓ (B ⊔ C) = Subgroup.zpowers (a ^ 2) := by
    apply le_antisymm
    · rintro g ⟨hgA, hgBC⟩
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hgA
      have hthird : ∀ y ∈ B ⊔ C, y.toAdd.2.2 = (0 : ZMod 2) := fun y hy ↦ by
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hy
        obtain ⟨lu, rfl⟩ := mem_zpowers_iff.mp hu
        obtain ⟨lv, rfl⟩ := mem_zpowers_iff.mp hv
        rw [hb_zpow, hc_zpow]; rfl
      have hk2 : (k : ZMod 2) = 0 := by have hz := hthird (a ^ k) hgBC; rwa [ha_zpow] at hz
      obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd k 2).mp hk2
      exact mem_zpowers_iff.mpr ⟨t, by rw [ht, ← zpow_natCast, ← zpow_mul]⟩
    · rw [zpowers_le]
      refine ⟨A.pow_mem (mem_zpowers a) 2, ?_⟩
      rw [hrel, mul_pow]
      exact (B ⊔ C).mul_mem (mem_sup_left (B.pow_mem (mem_zpowers b) 2))
        (mem_sup_right (C.pow_mem (mem_zpowers c) 2))
  have hABC_card : Nat.card ↥(A ⊓ (B ⊔ C)) = 2 ^ 1 := by
    rw [hABC_eq, Nat.card_zpowers, orderOf_pow, ha_ord]; decide
  have hno_comp : commonComplements ![A, B, C] = ∅ :=
    commonComplements_eq_empty_of_isPGroup_two_lt (by decide) (by decide)
      inferInstance inferInstance inferInstance hC_card hAB hAC hBC hABC_card
  have hT : twoGroupCyclicSet a b c 1 1 ∈ commonTransversals ![A, B, C] :=
    twoGroupCyclicSet_mem_commonTransversals (m := 1) (r := 1) (by decide) hG_eq hBC
      hA_card hB_card hC_card hABC_card rfl rfl rfl (by simpa using hrel)
  exact ⟨hG_p, hG_eq, hAB, hAC, hBC, hA_card, hB_card, hC_card, hABC_card, hrel, hno_comp, hT⟩

end Witness

end Papers.arxiv_2308_06559
