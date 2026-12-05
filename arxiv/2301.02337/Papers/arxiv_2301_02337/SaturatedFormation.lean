module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhenya Liu and Wenbin Guo, "The permutability of $\sigma_i$-sylowizers of some
$\sigma_i$-subgroups in finite groups", arXiv:2301.02337 (v1), https://arxiv.org/abs/2301.02337v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Formation.Saturated
public import Papers.arxiv_2301_02337.Preliminaries

import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting
import PaperLib.GroupTheory.Nilpotent.SylowTower
import Papers.arxiv_2301_02337.Supersolubility

/-!
# Saturated Formation Criterion from $c$-Permutable $\sigma_i$-Sylowizers

This module formalizes Theorem 2.6 of Zhenya Liu and Wenbin Guo,
*"The permutability of $\sigma_i$-sylowizers of some $\sigma_i$-subgroups in finite groups"*,
`arXiv:2301.02337v1` (Section 2, lines 259–344):

- **Normal-extension criterion for finite soluble saturated formations containing $\mathfrak{U}$**:
  `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable` and its
  finite-tuple complete Hall $\sigma$-set corollary
  `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range` (together
  with bundled `Group.SaturatedFormation` specializations
`Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable`
  and `Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCompleteHallSigmaSet_range`):
  if $\mathfrak{F}$ (`hF : Group.IsFiniteSaturatedFormation ℭ`) is a saturated formation of finite
  groups consisting of soluble groups and containing all finite supersoluble groups,
  $E \trianglelefteq G$ is normal in a finite $\sigma$-full group $G$ of Sylow type with
  $G / E \in \mathfrak{F}$, $\mathcal{H}$ is a complete Hall $\sigma$-set of $G$ consisting of
  nilpotent subgroups, and for every $i \in \mathrm{Group.sigmaIndices}\;\sigma\;E$ every maximal
  subgroup of any non-cyclic $H \sqcap E$ ($H \in \mathcal{H}$ a Hall $\sigma(i)$-subgroup of $G$)
  admits a $\sigma(i)$-sylowizer in $G$ that is $c$-permutable with every member of $\mathcal{H}$,
  then $G \in \mathfrak{F}$.
- **Axiom / pillar disclosure**: Claim (1) deduces `Group.IsSupersolvable E` via Theorem 2.5
  (`Papers.arxiv_2301_02337.isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable`),
  which transitively uses the Feit–Thompson Odd Order theorem (`Group.isSolvable_of_odd_natCard`);
  all remaining arguments in Claims (1)–(4) are proved in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable`
- `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range`
-
`Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable`
- `Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCompleteHallSigmaSet_range`

## Source correspondence

- `main.tex` (`arXiv:2301.02337v1`, Section 2, lines 259–344):
  - **Theorem 2.6** (lines 259–344):
    `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable`,
    `Papers.arxiv_2301_02337.mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range`,
`Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable`,
    and `Papers.arxiv_2301_02337.mem_saturatedFormation_of_isCompleteHallSigmaSet_range`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise IsMulCommutative

universe u

namespace Papers.arxiv_2301_02337

open Group
open Nat (IsPiNumber)
open PaperLib (GroupClass solvableClass_apply)

/-! ### Private structural helpers for Theorem 2.6 -/

section Helpers

private abbrev HasNormalCoatomSylowizers {ι : Type*} {G : Type*} [Group G]
    (σ : ι → Set ℕ) (E : Subgroup G) (ℋ : Set (Subgroup G)) : Prop :=
  ∀ i ∈ sigmaIndices σ E, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) →
    ¬ IsCyclic ↥(H ⊓ E) → ∀ M : Subgroup ↥(H ⊓ E), IsCoatom M →
      ∃ S : Subgroup G, (M.map (H ⊓ E).subtype).IsPiSylowizer (σ i) S ∧
        ∀ K ∈ ℋ, S.AreCPermutable K

private lemma card_mul_relIndex_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact (A.subgroupOf B).card_mul_index

private lemma relIndex_mul_relIndex_of_le {G : Type*} [Group G] [Finite G] {A B C : Subgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) : A.relIndex B * B.relIndex C = A.relIndex C := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
  rw [← mul_assoc, card_mul_relIndex_of_le hAB, card_mul_relIndex_of_le hBC,
    card_mul_relIndex_of_le (hAB.trans hBC)]

private lemma eq_of_le_of_relIndex_eq_one {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A ≤ B) (h1 : A.relIndex B = 1) : B = A := by
  have hm := card_mul_relIndex_of_le hAB; rw [h1, mul_one] at hm
  exact (Subgroup.eq_of_le_of_card_ge hAB hm.ge).symm

private lemma relIndex_sup_eq_inf_relIndex_of_normal {G : Type*} [Group G] [Finite G]
    (A N : Subgroup G) [N.Normal] : A.relIndex (A ⊔ N) = (A ⊓ N).relIndex N := by
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.card_pos (α := A)) (Nat.card_pos (α := ↥(A ⊓ N))))
  calc (Nat.card A * Nat.card ↥(A ⊓ N)) * A.relIndex (A ⊔ N)
      = (Nat.card A * A.relIndex (A ⊔ N)) * Nat.card ↥(A ⊓ N) := by ac_rfl
    _ = Nat.card ↥(A ⊔ N) * Nat.card ↥(A ⊓ N) := by rw [card_mul_relIndex_of_le le_sup_left]
    _ = Nat.card A * Nat.card N :=
          (Subgroup.ArePermutable.of_normal_right A (K := N)).sup_card_mul_inf_card
    _ = Nat.card A * (Nat.card ↥(A ⊓ N) * (A ⊓ N).relIndex N) := by
          rw [card_mul_relIndex_of_le inf_le_right]
    _ = (Nat.card A * Nat.card ↥(A ⊓ N)) * (A ⊓ N).relIndex N := by ac_rfl

private lemma isNilpotent_of_le {G : Type*} [Group G] {A B : Subgroup G} (h : A ≤ B)
    [Group.IsNilpotent B] : Group.IsNilpotent A :=
  Group.nilpotent_of_surjective (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
    (Subgroup.subgroupOfEquivOfLe h).surjective

private lemma card_map_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H) (K : Subgroup G) :
    Nat.card ↥(K.map e.toMonoidHom) = Nat.card K :=
  Nat.card_congr (K.equivMapOfInjective e.toMonoidHom e.injective).symm.toEquiv

private lemma index_map_mulEquiv {G H : Type*} [Group G] [Finite G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : (K.map e.toMonoidHom).index = K.index := by
  have : Finite H := Finite.of_equiv G e.toEquiv
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K))
  rw [← card_map_mulEquiv e K, (K.map e.toMonoidHom).card_mul_index, card_map_mulEquiv e K,
    Nat.card_congr e.symm.toEquiv, K.card_mul_index]

private lemma exists_hall_le_of_normal_le_sup {ι : Type*} {G : Type*} [Group G] [Finite G]
    {σ : ι → Set ℕ} (hG : Group.IsSigmaFullOfSylowType σ G) {j : ι} {E_j N M_G : Subgroup G}
    [N.Normal] (hEN_hall : (E_j.subgroupOf (E_j ⊔ N)).IsHallPiSubgroup (σ j)) (hN_MG : N ≤ M_G)
    (hMG_EN : M_G ≤ E_j ⊔ N) (hUbar_pi : IsPiGroup (σ j) ↥(M_G.map (QuotientGroup.mk' N))) :
    ∃ J_sj : Subgroup G, J_sj ≤ E_j ∧ J_sj ⊔ N = M_G ∧
      (J_sj.subgroupOf M_G).IsHallPiSubgroup (σ j) ∧
      J_sj.relIndex E_j = M_G.relIndex (E_j ⊔ N) := by
  have hEj_pi : IsPiGroup (σ j) E_j :=
    hEN_hall.isPiGroup.of_equiv (Subgroup.subgroupOfEquivOfLe le_sup_left)
  obtain ⟨J₀, hJ₀⟩ := (isSigmaFullOfSylowType_iff.mp hG j M_G).exists_isHallPiSubgroup
  let J : Subgroup G := J₀.map M_G.subtype
  have hJ_MG : J ≤ M_G := Subgroup.map_subtype_le J₀
  have hJ_EN : J ≤ E_j ⊔ N := hJ_MG.trans hMG_EN
  have hJ_sub_pi : IsPiGroup (σ j) ↥(J.subgroupOf (E_j ⊔ N)) :=
    (hJ₀.isPiGroup.map M_G.subtype).of_equiv (Subgroup.subgroupOfEquivOfLe hJ_EN).symm
  obtain ⟨K₀, hK₀_hall, hJ_le_K₀⟩ :=
    (isSigmaFullOfSylowType_iff.mp hG j (E_j ⊔ N)).exists_le_isHallPiSubgroup hJ_sub_pi
  obtain ⟨x, hx⟩ :=
    (isSigmaFullOfSylowType_iff.mp hG j (E_j ⊔ N)).exists_conj_eq hK₀_hall hEN_hall
  have hxJ_le : ∀ z ∈ J, (x : G) * z * (x : G)⁻¹ ∈ E_j := fun z hz ↦ by
    have hconj : MulAut.conj x ⟨z, hJ_EN hz⟩ ∈ MulAut.conj x • K₀ :=
      Subgroup.smul_mem_pointwise_smul _ (MulAut.conj x) K₀ (hJ_le_K₀ hz)
    rwa [hx] at hconj
  have hx_inv_mul : (x : G)⁻¹ ∈ (N : Set G) * (E_j : Set G) := by
    rw [← Subgroup.normal_mul, sup_comm]; exact (E_j ⊔ N).inv_mem x.2
  obtain ⟨n₀, hn₀, e₀, he₀, hne₀⟩ := Set.mem_mul.mp hx_inv_mul
  let e : G := e₀⁻¹; let n : G := n₀⁻¹
  have he : e ∈ E_j := E_j.inv_mem he₀; have hn : n ∈ N := N.inv_mem hn₀
  have hen : e * n = (x : G) := by rw [← mul_inv_rev, hne₀, inv_inv]
  let J_sj : Subgroup G := MulAut.conj n • J
  have hJsj_Ej : J_sj ≤ E_j := by
    rintro _ ⟨z, hz, rfl⟩; change n * z * n⁻¹ ∈ E_j
    have hxz : (e * n) * z * (e * n)⁻¹ ∈ E_j := hen.symm ▸ hxJ_le z hz
    exact (by group : n * z * n⁻¹ = e⁻¹ * ((e * n) * z * (e * n)⁻¹) * e) ▸
      E_j.mul_mem (E_j.mul_mem (E_j.inv_mem he) hxz) he
  have hJsj_MG : J_sj ≤ M_G := by
    rintro _ ⟨z, hz, rfl⟩
    exact M_G.mul_mem (M_G.mul_mem (hN_MG hn) (hJ_MG hz)) (M_G.inv_mem (hN_MG hn))
  let n_M : M_G := ⟨n, hN_MG hn⟩
  have hJsj_sub_eq : J_sj.subgroupOf M_G = MulAut.conj n_M • J₀ := by
    ext m; rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change n⁻¹ * (m : G) * n ∈ J₀.map M_G.subtype ↔ n_M⁻¹ * m * n_M ∈ J₀
    refine ⟨fun ⟨y, hy, hy_eq⟩ ↦ ?_, fun hm ↦ ⟨n_M⁻¹ * m * n_M, hm, rfl⟩⟩
    have hy_eq' : y = n_M⁻¹ * m * n_M := Subtype.ext hy_eq; rwa [← hy_eq']
  have hJsj_hall : (J_sj.subgroupOf M_G).IsHallPiSubgroup (σ j) :=
    hJsj_sub_eq ▸ hJ₀.conj_smul n_M
  have hle_MG : J_sj ⊔ N ≤ M_G := sup_le hJsj_MG hN_MG
  have hJsjN_eq : J_sj ⊔ N = M_G := by
    have hd_compl : IsPiNumber (σ j)ᶜ ((J_sj ⊔ N).relIndex M_G) :=
      hJsj_hall.isPiNumber_compl_index.of_dvd ⟨J_sj.relIndex (J_sj ⊔ N),
        ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le le_sup_left hle_MG)).symm⟩
    let q := QuotientGroup.mk' N; let ψ : M_G →* ↥(M_G.map q) := q.subgroupMap M_G
    have hψ_ker : ψ.ker = N.subgroupOf M_G := by
      ext m; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (m : G)
    have hN_rel_MG : N.relIndex M_G = Nat.card ↥(M_G.map q) :=
      (N.subgroupOf M_G).index_eq_card.trans <| Nat.card_congr <|
        ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ (q.subgroupMap_surjective M_G))).toEquiv
    have hd_pi : IsPiNumber (σ j) ((J_sj ⊔ N).relIndex M_G) :=
      (hN_rel_MG ▸ isPiGroup_iff_isPiNumber_card.mp hUbar_pi).of_dvd ⟨N.relIndex (J_sj ⊔ N),
        ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le le_sup_right hle_MG)).symm⟩
    exact (eq_of_le_of_relIndex_eq_one hle_MG
      (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hd_pi hd_compl)).symm
  have hJsjN_inf_hall : ((J_sj ⊓ N).subgroupOf N).IsHallPiSubgroup (σ j) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite inf_le_right
      ((hEj_pi.to_le hJsj_Ej).to_le inf_le_left)).mpr ?_
    rw [← relIndex_sup_eq_inf_relIndex_of_normal J_sj N, hJsjN_eq]
    exact hJsj_hall.isPiNumber_compl_index
  have hEjN_inf_hall : ((E_j ⊓ N).subgroupOf N).IsHallPiSubgroup (σ j) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite inf_le_right
      (hEj_pi.to_le inf_le_left)).mpr ?_
    rw [← relIndex_sup_eq_inf_relIndex_of_normal E_j N]
    exact (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hEj_pi).mp hEN_hall
  have hcard_inf_eq : Nat.card ↥(J_sj ⊓ N) = Nat.card ↥(E_j ⊓ N) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : J_sj ⊓ N ≤ N)).toEquiv,
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : E_j ⊓ N ≤ N)).toEquiv]
    exact hJsjN_inf_hall.natCard_eq hEjN_inf_hall
  have hrel_eq : J_sj.relIndex E_j = M_G.relIndex (E_j ⊔ N) := by
    have h1 := (Subgroup.ArePermutable.of_normal_right J_sj (K := N)).sup_card_mul_inf_card
    rw [hJsjN_eq] at h1
    have h2 := (Subgroup.ArePermutable.of_normal_right E_j (K := N)).sup_card_mul_inf_card
    apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.card_pos (α := J_sj)) (Nat.card_pos (α := N)))
    calc (Nat.card J_sj * Nat.card N) * J_sj.relIndex E_j
        = (Nat.card J_sj * J_sj.relIndex E_j) * Nat.card N := by ac_rfl
      _ = Nat.card E_j * Nat.card N := by rw [card_mul_relIndex_of_le hJsj_Ej]
      _ = Nat.card ↥(E_j ⊔ N) * Nat.card ↥(E_j ⊓ N) := h2.symm
      _ = (Nat.card M_G * M_G.relIndex (E_j ⊔ N)) * Nat.card ↥(J_sj ⊓ N) := by
            rw [card_mul_relIndex_of_le hMG_EN, hcard_inf_eq]
      _ = (Nat.card M_G * Nat.card ↥(J_sj ⊓ N)) * M_G.relIndex (E_j ⊔ N) := by ac_rfl
      _ = (Nat.card J_sj * Nat.card N) * M_G.relIndex (E_j ⊔ N) := by rw [h1]
  exact ⟨J_sj, hJsj_Ej, hJsjN_eq, hJsj_hall, hrel_eq⟩

-- Claim (1) of Theorem 2.6: `E` satisfies Theorem 2.5 and is therefore supersolvable.
private lemma isSupersolvable_normal_of_hypotheses {ι : Type*} {G : Type u} [Group G] [Finite G]
    {E : Subgroup G} [E.Normal] {σ : ι → Set ℕ} (hσ : IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : HasNormalCoatomSylowizers σ E ℋ) : Group.IsSupersolvable E := by
  let ℋ_E : Set (Subgroup E) := {(H ⊓ E).subgroupOf E | H ∈ ℋ}
  have hG_E : Group.IsSigmaFullOfSylowType σ E := hG.subgroup E
  have hℋ_E : Subgroup.IsCompleteHallSigmaSet σ ℋ_E := hℋ.inf_normal hσ E
  have hNil_E : ∀ H_E ∈ ℋ_E, Group.IsNilpotent H_E := by
    rintro _ ⟨H, hH_mem, rfl⟩
    have : Group.IsNilpotent H := hNil H hH_mem
    have : Group.IsNilpotent ↥(H ⊓ E) := isNilpotent_of_le inf_le_left
    exact Group.nilpotent_of_surjective
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ E ≤ E)).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe (inf_le_right : H ⊓ E ≤ E)).symm.surjective
  refine isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable hσ hG_E hℋ_E hNil_E ?_
  intro i hi H_E hHE_mem hHE_hall hHE_ncyc M₀ hM₀_coat
  obtain ⟨H_i, ⟨hHi_mem, hHi_hall⟩, -⟩ :=
    (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 i (sigmaIndices_subgroup_subset σ E hi)
  let H_iE : Subgroup E := (H_i ⊓ E).subgroupOf E
  have hHiE_hall : H_iE.IsHallPiSubgroup (σ i) := hHi_hall.subgroupOf_inf_normal E
  have hHE_eq : H_E = H_iE :=
    hℋ_E.eq_of_mem_sigmaIndices hi hHE_mem ⟨H_i, hHi_mem, rfl⟩ hHE_hall hHiE_hall
  let e : H_E ≃* ↥(H_i ⊓ E) :=
    (MulEquiv.subgroupCongr hHE_eq).trans (Subgroup.subgroupOfEquivOfLe inf_le_right)
  have hHiE_ncyc : ¬ IsCyclic ↥(H_i ⊓ E) := fun hcyc ↦ hHE_ncyc (e.isCyclic.mpr hcyc)
  have : Group.IsNilpotent H_E := hNil_E H_E hHE_mem
  have hM₀_prime : M₀.index.Prime :=
    (Group.IsNilpotent.normal_and_prime_index_of_isCoatom hM₀_coat).2
  let M : Subgroup ↥(H_i ⊓ E) := M₀.map e.toMonoidHom
  have hM_coat : IsCoatom M :=
    Subgroup.isCoatom_of_index_prime ((index_map_mulEquiv e M₀).symm ▸ hM₀_prime)
  have hcomp_sub : (H_i ⊓ E).subtype.comp e.toMonoidHom = E.subtype.comp H_E.subtype := by
    ext x; rfl
  let R : Subgroup G := (M₀.map H_E.subtype).map E.subtype
  have hM_map_eq : M.map (H_i ⊓ E).subtype = R := by
    change (M₀.map e.toMonoidHom).map (H_i ⊓ E).subtype = (M₀.map H_E.subtype).map E.subtype
    rw [Subgroup.map_map, Subgroup.map_map, hcomp_sub]
  have hR_sub : R.subgroupOf E = M₀.map H_E.subtype :=
    Subgroup.comap_map_eq_self_of_injective E.subtype_injective _
  obtain ⟨S, hS_syl, hS_cp⟩ := hSyl i hi H_i hHi_mem hHi_hall hHiE_ncyc M hM_coat
  rw [hM_map_eq] at hS_syl
  have hS_idx : IsPiNumber (σ i) S.index :=
    (forall_mem_areCPermutable_iff_isPiNumber_index hσ hG hℋ hS_syl).mp hS_cp
  let Y : Subgroup E := (S ⊓ E).subgroupOf E
  have hY_syl : (M₀.map H_E.subtype).IsPiSylowizer (σ i) Y :=
    hR_sub ▸ isPiSylowizer_inf_normal_of_isPiNumber_index hS_syl (Subgroup.map_subtype_le _) hS_idx
  have hY_idx_eq : Y.index = S.relIndex (S ⊔ E) :=
    (relIndex_sup_eq_inf_relIndex_of_normal S E).symm
  have hY_idx : IsPiNumber (σ i) Y.index :=
    hY_idx_eq ▸ hS_idx.of_dvd (Subgroup.relIndex_dvd_index_of_le le_sup_left)
  exact ⟨Y, hY_syl,
    (forall_mem_areCPermutable_iff_isPiNumber_index hσ hG_E hℋ_E hY_syl).mpr hY_idx⟩

-- Claim (2) of Theorem 2.6: quotient inheritance from `(G, E)` to `(G ⧸ N, E.map q)`.
private lemma quotient_normal_satisfies_hypotheses {ι : Type*} {G : Type u} [Group G] [Finite G]
    {ℭ : GroupClass.{u}} (hF : Group.IsFiniteSaturatedFormation ℭ)
    {E : Subgroup G} [E.Normal] (hGE : ℭ (G ⧸ E))
    {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : HasNormalCoatomSylowizers σ E ℋ) (N : Subgroup G) [N.Normal] (hNE : N ≤ E) :
    let q := QuotientGroup.mk' N
    let Ebar : Subgroup (G ⧸ N) := E.map q
    let ℋ_Q : Set (Subgroup (G ⧸ N)) := {H.map q | H ∈ ℋ}
    ℭ ((G ⧸ N) ⧸ Ebar) ∧
      Group.IsSigmaFullOfSylowType σ (G ⧸ N) ∧
      Subgroup.IsCompleteHallSigmaSet σ ℋ_Q ∧
      (∀ Hbar ∈ ℋ_Q, Group.IsNilpotent Hbar) ∧
      HasNormalCoatomSylowizers σ Ebar ℋ_Q := by
  let q := QuotientGroup.mk' N
  have hhq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let Ebar : Subgroup (G ⧸ N) := E.map q
  let ℋ_Q : Set (Subgroup (G ⧸ N)) := {H.map q | H ∈ ℋ}
  have hF_quot : ℭ ((G ⧸ N) ⧸ Ebar) :=
    hF.isFiniteFormation.of_mulEquiv
      (QuotientGroup.quotientQuotientEquivQuotient N E hNE).symm hGE
  have hℋ_Q : Subgroup.IsCompleteHallSigmaSet σ ℋ_Q := hℋ.map_quotient hσ N
  have hNil_Q : ∀ Hbar ∈ ℋ_Q, Group.IsNilpotent Hbar := by
    rintro _ ⟨H, hH_mem, rfl⟩
    have : Group.IsNilpotent H := hNil H hH_mem
    exact Group.nilpotent_of_surjective (q.subgroupMap H) (q.subgroupMap_surjective H)
  refine ⟨hF_quot, hG.quotient N, hℋ_Q, hNil_Q, ?_⟩
  intro j hjEbar Hbar hHbar_mem hHbar_hall hHbarE_ncyc Mbar hMbar_coat
  have hjE : j ∈ sigmaIndices σ E := by
    obtain ⟨r, hr, hdvdEbar, hrj⟩ := mem_sigmaIndices_iff.mp hjEbar
    let fE : E →* Ebar := q.subgroupMap E
    have hcard_eq : Nat.card Ebar = fE.ker.index :=
      (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fE
        (q.subgroupMap_surjective E)).symm.toEquiv).trans fE.ker.index_eq_card.symm
    exact mem_sigmaIndices_iff.mpr ⟨r, hr, (hcard_eq ▸ hdvdEbar).trans fE.ker.index_dvd_card, hrj⟩
  have hjG : j ∈ sigmaIndices σ G := sigmaIndices_subgroup_subset σ E hjE
  have hjQ : j ∈ sigmaIndices σ (G ⧸ N) := sigmaIndices_subgroup_subset σ Ebar hjEbar
  obtain ⟨H_j, ⟨hHj_mem, hHj_hall⟩, -⟩ := (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 j hjG
  have hHjq_hall : (H_j.map q).IsHallPiSubgroup (σ j) := hHj_hall.map_quotient N
  have hHbar_eq : Hbar = H_j.map q :=
    hℋ_Q.eq_of_mem_sigmaIndices hjQ hHbar_mem ⟨H_j, hHj_mem, rfl⟩ hHbar_hall hHjq_hall
  let E_j : Subgroup G := H_j ⊓ E
  have hEj_map_le : E_j.map q ≤ Hbar ⊓ Ebar :=
    hHbar_eq ▸ le_inf (Subgroup.map_mono inf_le_left) (Subgroup.map_mono inf_le_right)
  have hEj_map_eq : Hbar ⊓ Ebar = E_j.map q := by
    let fE : E →* Ebar := q.subgroupMap E
    have hmap_fE : (E_j.subgroupOf E).map fE = (E_j.map q).subgroupOf Ebar := by
      ext y; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨(x : G), hx, rfl⟩,
        fun ⟨g, hg, hgy⟩ ↦ ⟨⟨g, hg.2⟩, hg, Subtype.ext hgy⟩⟩
    have h1_hall : ((E_j.map q).subgroupOf Ebar).IsHallPiSubgroup (σ j) :=
      hmap_fE ▸ (hHj_hall.subgroupOf_inf_normal E).map_of_surjective (q.subgroupMap_surjective E)
    have h2_hall : ((Hbar ⊓ Ebar).subgroupOf Ebar).IsHallPiSubgroup (σ j) :=
      hHbar_hall.subgroupOf_inf_normal Ebar
    have hsub_eq : (E_j.map q).subgroupOf Ebar = (Hbar ⊓ Ebar).subgroupOf Ebar :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.subgroupOf_mono Ebar hEj_map_le)
        (h1_hall.natCard_eq h2_hall).ge
    have hm := congrArg (Subgroup.map Ebar.subtype) hsub_eq
    rw [Subgroup.map_subgroupOf_eq_of_le (hEj_map_le.trans inf_le_right),
      Subgroup.map_subgroupOf_eq_of_le inf_le_right] at hm
    exact hm.symm
  have hEj_ncyc : ¬ IsCyclic ↥E_j := fun hcyc ↦ hHbarE_ncyc <|
    (MulEquiv.subgroupCongr hEj_map_eq).isCyclic.mpr
      (isCyclic_of_surjective _ (q.subgroupMap_surjective E_j))
  have : Group.IsNilpotent Hbar := hNil_Q Hbar hHbar_mem
  have : Group.IsNilpotent ↥(Hbar ⊓ Ebar) := isNilpotent_of_le inf_le_left
  have hMbar_prime : Mbar.index.Prime :=
    (Group.IsNilpotent.normal_and_prime_index_of_isCoatom hMbar_coat).2
  let Ubar : Subgroup (G ⧸ N) := Mbar.map (Hbar ⊓ Ebar).subtype
  have hUbar_le : Ubar ≤ Hbar ⊓ Ebar := Subgroup.map_subtype_le Mbar
  let M_G : Subgroup G := Ubar.comap q
  have hN_MG : N ≤ M_G := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Ubar)
  have hHEbar_comap : (Hbar ⊓ Ebar).comap q = E_j ⊔ N := by
    rw [hEj_map_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hMG_EN : M_G ≤ E_j ⊔ N := hHEbar_comap ▸ Subgroup.comap_mono hUbar_le
  have hMG_map : M_G.map q = Ubar := Subgroup.map_comap_eq_self_of_surjective hhq Ubar
  have hUbar_pi : IsPiGroup (σ j) ↥(M_G.map q) :=
    hMG_map.symm ▸ (hHbar_hall.isPiGroup.to_le inf_le_left).to_le hUbar_le
  have hMG_rel : M_G.relIndex (E_j ⊔ N) = Mbar.index := by
    have hUbar_rel : Ubar.relIndex (Hbar ⊓ Ebar) = Mbar.index := by
      change (Ubar.subgroupOf (Hbar ⊓ Ebar)).index = Mbar.index
      rw [Subgroup.subgroupOf,
        Subgroup.comap_map_eq_self_of_injective (Hbar ⊓ Ebar).subtype_injective]
    apply mul_right_cancel₀ (E_j ⊔ N).index_ne_zero_of_finite
    rw [Subgroup.relIndex_mul_index hMG_EN, Ubar.index_comap_of_surjective hhq, ← hUbar_rel,
      show (E_j ⊔ N).index = (Hbar ⊓ Ebar).index from
        hHEbar_comap ▸ (Hbar ⊓ Ebar).index_comap_of_surjective hhq,
      Subgroup.relIndex_mul_index hUbar_le]
  have hEj_pi : IsPiGroup (σ j) E_j := hHj_hall.isPiGroup.to_le inf_le_left
  have hEN_hall : (E_j.subgroupOf (E_j ⊔ N)).IsHallPiSubgroup (σ j) :=
    (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hEj_pi).mpr <|
      ((Subgroup.isHallPiSubgroup_subgroupOf_iff_finite inf_le_right hEj_pi).mp
        (hHj_hall.subgroupOf_inf_normal E)).of_dvd ⟨(E_j ⊔ N).relIndex E,
          (relIndex_mul_relIndex_of_le le_sup_left (sup_le inf_le_right hNE)).symm⟩
  obtain ⟨J_sj, hJsj_Ej, hJsjN_eq, hJsj_hall, hJsj_rel⟩ :=
    exists_hall_le_of_normal_le_sup hG hEN_hall hN_MG hMG_EN hUbar_pi
  let M₀ : Subgroup ↥E_j := J_sj.subgroupOf E_j
  have hM₀_idx : M₀.index = Mbar.index := hJsj_rel.trans hMG_rel
  have hM₀_coat : IsCoatom M₀ := Subgroup.isCoatom_of_index_prime (hM₀_idx.symm ▸ hMbar_prime)
  obtain ⟨S, hS_syl, hS_cp⟩ := hSyl j hjE H_j hHj_mem hHj_hall hEj_ncyc M₀ hM₀_coat
  rw [Subgroup.map_subgroupOf_eq_of_le hJsj_Ej] at hS_syl
  have hJsj_RN : (J_sj.subgroupOf (J_sj ⊔ N)).IsHallPiSubgroup (σ j) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hS_syl.isPiGroup).mpr ?_
    rw [hJsjN_eq]; exact hJsj_hall.isPiNumber_compl_index
  have hSbar_syl : ((J_sj ⊔ N).map q).IsPiSylowizer (σ j) (S.map q) :=
    ((isPiSylowizer_iff_le_and_sup_map_quotient hJsj_RN).mp hS_syl).2
  rw [hJsjN_eq, hMG_map] at hSbar_syl
  refine ⟨S.map q, hSbar_syl, ?_⟩
  rintro _ ⟨K, hK_mem, rfl⟩; exact (hS_cp K hK_mem).map q

-- Claim (3) of Theorem 2.6: minimal normal `p`-subgroup `N ≤ E` at largest prime `p ∣ |E|`.
private lemma exists_minimalNormal_le_isPGroup_max_prime {G : Type*} [Group G] [Finite G]
    {E : Subgroup G} [E.Normal] [Group.IsSupersolvable E] (hE_ne : E ≠ ⊥) :
    ∃ (p : ℕ) (N : Subgroup G), p.Prime ∧ p ∣ Nat.card E ∧
      PaperLib.Subgroup.IsMinimalNormal N ∧ N ≤ E ∧ IsPGroup p N := by
  have hpf_ne : (Nat.card E).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (E.one_lt_card_iff_ne_bot.mpr hE_ne)
  let p : ℕ := (Nat.card E).primeFactors.max' hpf_ne
  obtain ⟨hp, hp_dvd_E, -⟩ := Nat.mem_primeFactors.mp (Finset.max'_mem _ hpf_ne)
  have hmax : ∀ q : ℕ, q.Prime → q ∣ Nat.card E → q ≤ p := fun q hq hqdvd ↦
    Finset.le_max' _ q (Nat.mem_primeFactors.mpr ⟨hq, hqdvd, (Nat.card_pos (α := E)).ne'⟩)
  let P_E : Subgroup E := Subgroup.pCore p E
  have hPE_hall : P_E.IsHallPiSubgroup {p} :=
    Group.IsSupersolvable.isHallPiSubgroup_pCore_of_max_prime hp hmax
  have hPE_ne : P_E ≠ ⊥ := fun hbot ↦
    hPE_hall.not_dvd_index hp rfl (by rwa [hbot, Subgroup.index_bot])
  let E_P : Subgroup G := P_E.map E.subtype
  have hEP_norm : E_P.Normal := ⟨fun x hx g ↦ by
    obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.mp hx
    refine ⟨MulAut.conjNormal g y, ?_, rfl⟩
    dsimp only [P_E]; rw [← (MulAut.conjNormal g : E ≃* E).map_pCore p]
    exact Subgroup.mem_map_of_mem (MulAut.conjNormal g : E ≃* E).toMonoidHom hy⟩
  have hEP_ne : E_P ≠ ⊥ := fun hbot ↦ hPE_ne <| le_bot_iff.mp fun y hy ↦
    Subgroup.mem_bot.mpr <| E.subtype_injective <|
      Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem E.subtype hy)
  let EP_ns : PaperLib.NormalSubgroup G := ⟨E_P, hEP_norm⟩
  have hEP_ns_ne : EP_ns ≠ ⊥ := fun hb ↦ hEP_ne (congrArg PaperLib.NormalSubgroup.toSubgroup hb)
  obtain ⟨A, hA_atom, hA_le⟩ :=
    (IsAtomic.eq_bot_or_exists_atom_le EP_ns).resolve_left hEP_ns_ne
  have hN_le_EP : A.toSubgroup ≤ E_P := hA_le
  exact ⟨p, A.toSubgroup, hp, hp_dvd_E, (PaperLib.NormalSubgroup.isAtom_iff A).mp hA_atom,
    hN_le_EP.trans (Subgroup.map_subtype_le P_E),
    ((Subgroup.isPGroup_pCore p E).map E.subtype).to_le hN_le_EP⟩

private lemma card_eq_prime_of_isMinimalNormal_isPGroup_isCyclic {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {p : ℕ} (hp : p.Prime) {N : Subgroup G}
    (hN_min : PaperLib.Subgroup.IsMinimalNormal N) (hN_p : IsPGroup p N) [IsCyclic N] :
    Nat.card N = p := by
  obtain ⟨-, q, hq, hN_q, hexp⟩ := hN_min.exists_prime_isPGroup_exponent_of_isSolvable
  have h1_lt : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN_min.ne_bot
  have : Fact p.Prime := ⟨hp⟩; have : Fact q.Prime := ⟨hq⟩
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hN_p; obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hN_q
  have hb0 : b ≠ 0 := fun h0 ↦ h1_lt.ne' (by rw [hb, h0, pow_zero])
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow (ha ▸ hb ▸ dvd_pow_self q hb0))
  obtain ⟨g, hg_gen⟩ := IsCyclic.exists_generator (α := N)
  have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ ↦ hg_gen x
  have hg_ne : g ≠ 1 := fun h1 ↦ h1_lt.ne' <| by
    rw [← Subgroup.card_top (G := N), ← htop, h1, Subgroup.zpowers_one_eq_bot, Subgroup.card_bot]
  have hgp : g ^ p = 1 := Subtype.ext (hqp ▸ hexp g.1 g.2)
  rw [← Subgroup.card_top (G := N), ← htop, Nat.card_zpowers, orderOf_eq_prime hgp hg_ne]

private lemma sup_inf_and_relIndex_of_isComplement' {G : Type*} [Group G] [Finite G]
    {N M B : Subgroup G} [N.Normal] (hcomp : N.IsComplement' M) (hNB : N ≤ B) :
    N ⊔ (M ⊓ B) = B ∧ (M ⊓ B).relIndex B = Nat.card N := by
  have hsup : N ⊔ (M ⊓ B) = B := by
    refine le_antisymm (sup_le hNB inf_le_right) fun b hb ↦ ?_
    have hmul : (N : Set G) * (M : Set G) = Set.univ := by
      rw [← Subgroup.normal_mul, hcomp.sup_eq_top, Subgroup.coe_top]
    obtain ⟨n, hn, m, hm, rfl⟩ := Set.mem_mul.mp (hmul ▸ Set.mem_univ b)
    have hmB : m ∈ B := (by group : m = n⁻¹ * (n * m)) ▸ B.mul_mem (B.inv_mem (hNB hn)) hb
    exact (N ⊔ (M ⊓ B)).mul_mem (Subgroup.mem_sup_left hn) (Subgroup.mem_sup_right ⟨hm, hmB⟩)
  have hinf : N ⊓ (M ⊓ B) = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left N inf_le_left).trans (disjoint_iff.mp hcomp.disjoint).le)
  have hm := (Subgroup.ArePermutable.of_normal_left (M ⊓ B) (H := N)).sup_card_mul_inf_card
  rw [hsup, hinf, Subgroup.card_bot, mul_one,
    ← card_mul_relIndex_of_le (inf_le_right : M ⊓ B ≤ B), mul_comm (Nat.card N)] at hm
  exact ⟨hsup, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ↥(M ⊓ B))) hm⟩

private lemma hall_compl_and_mul_of_isPiNumber_index {G : Type*} [Group G] [Finite G]
    {π : Set ℕ} {K A : Subgroup G} (hK_idx : IsPiNumber π K.index) (hAK : A ≤ K)
    (hA_hall : (A.subgroupOf K).IsHallPiSubgroup π) {B₀ : Subgroup K}
    (hB₀ : B₀.IsHallPiSubgroup πᶜ) :
    B₀.map K.subtype ≤ K ∧ (B₀.map K.subtype).IsHallPiSubgroup πᶜ ∧
      IsPiNumber π ((B₀.map K.subtype).relIndex K) ∧
      (A : Set G) * ((B₀.map K.subtype : Subgroup G) : Set G) = (K : Set G) := by
  let B : Subgroup G := B₀.map K.subtype
  have hBK : B ≤ K := Subgroup.map_subtype_le B₀
  have hB_rel : B.relIndex K = B₀.index := by
    change (B.subgroupOf K).index = B₀.index
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective K.subtype_injective]
  have hB_rel_pi : IsPiNumber π (B.relIndex K) := by
    rw [hB_rel]; simpa [compl_compl] using hB₀.isPiNumber_compl_index
  have hB_idx_pi : IsPiNumber π B.index := by
    rw [← Subgroup.relIndex_mul_index hBK]; exact hB_rel_pi.mul hK_idx
  have hB_hall : B.IsHallPiSubgroup πᶜ := Subgroup.isHallPiSubgroup_iff_of_finite.mpr
    ⟨hB₀.isPiGroup.map K.subtype, fun p hp hp_compl hdvd ↦
      hp_compl (hB_idx_pi.mem_of_prime_dvd hp hdvd)⟩
  let A₀ : Subgroup K := A.subgroupOf K
  have hcop : A₀.index.Coprime B₀.index :=
    IsPiNumber.coprime_of_disjoint disjoint_compl_left hA_hall.isPiNumber_compl_index
      (hB_rel ▸ hB_rel_pi)
  have hA₀B₀_perm : A₀.ArePermutable B₀ := Subgroup.arePermutable_of_coprime_index hcop
  have hAB_perm : A.ArePermutable B := by
    have hm := (Subgroup.arePermutable_map_subtype_iff A₀ B₀).mpr hA₀B₀_perm
    rwa [Subgroup.map_subgroupOf_eq_of_le hAK] at hm
  have hA₀B₀_top : A₀ ⊔ B₀ = ⊤ := by
    rw [← SetLike.coe_set_eq, Subgroup.arePermutable_iff_coe_sup_eq_mul.mp hA₀B₀_perm,
      Subgroup.coe_top]
    exact Subgroup.mul_eq_univ_of_coprime_index hcop
  have hAB_eq_K : A ⊔ B = K := by
    have hm := congrArg (Subgroup.map K.subtype) hA₀B₀_top
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hAK, Subgroup.map_top,
      Subgroup.range_subtype] at hm
  refine ⟨hBK, hB_hall, hB_rel_pi, ?_⟩
  rw [← Subgroup.arePermutable_iff_coe_sup_eq_mul.mp hAB_perm, hAB_eq_K]

-- Claim (4) of Theorem 2.6: if `N ≤ E` is a minimal normal `p`-subgroup with `¬ N ≤ frattini G`,
-- then `Nat.card N = p`.
private lemma card_minimalNormal_eq_prime_of_not_le_frattini {ι : Type*} {G : Type u} [Group G]
    [Finite G] [Group.IsSolvable G] {E : Subgroup G} [E.Normal] {p : ℕ} (hp : p.Prime)
    (hp_dvd_E : p ∣ Nat.card E) {N : Subgroup G} (hN_min : PaperLib.Subgroup.IsMinimalNormal N)
    (hN_le_E : N ≤ E) (hN_p : IsPGroup p N) (hnot_N_Φ : ¬ N ≤ frattini G)
    {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : HasNormalCoatomSylowizers σ E ℋ) : Nat.card N = p := by
  have : N.Normal := hN_min.normal; have : Fact p.Prime := ⟨hp⟩
  have : IsMulCommutative N := hN_min.isMulCommutative_of_isSolvable
  obtain ⟨i, hpi⟩ := hσ.exists_mem hp
  have hiE : i ∈ sigmaIndices σ E := mem_sigmaIndices_iff.mpr ⟨p, hp, hp_dvd_E, hpi⟩
  obtain ⟨H_i, ⟨hHi_mem, hHi_hall⟩, -⟩ :=
    (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 i (sigmaIndices_subgroup_subset σ E hiE)
  have : Group.IsNilpotent H_i := hNil H_i hHi_mem
  let E_i : Subgroup G := H_i ⊓ E
  have hN_pi : IsPiGroup (σ i) N :=
    (isPiGroup_singleton_iff_isPGroup.mpr hN_p).mono (Set.singleton_subset_iff.mpr hpi)
  have hN_Hi : N ≤ H_i := (Subgroup.le_piCore_of_isPiGroup hN_pi).trans
    ((hG.satisfiesPiSylow i).normalCore_eq_piCore hHi_hall ▸ H_i.normalCore_le)
  have hN_Ei : N ≤ E_i := le_inf hN_Hi hN_le_E
  by_cases hEi_cyc : IsCyclic ↥E_i
  · have : IsCyclic N := Subgroup.isCyclic_of_le hN_Ei
    exact card_eq_prime_of_isMinimalNormal_isPGroup_isCyclic hp hN_min hN_p
  obtain ⟨M, hM_coat, hNM_comp⟩ :=
    (PaperLib.Subgroup.IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini
      hN_min).mpr hnot_N_Φ
  have hM_idx_pi : IsPiNumber (σ i) M.index :=
    hNM_comp.index_eq_card ▸ isPiGroup_iff_isPiNumber_card.mp hN_pi
  let M_i : Subgroup G := M ⊓ H_i
  obtain ⟨hN_Mi_eq, hMi_rel_Hi⟩ := sup_inf_and_relIndex_of_isComplement' hNM_comp hN_Hi
  obtain ⟨-, hMEi_rel_Ei⟩ := sup_inf_and_relIndex_of_isComplement' hNM_comp hN_Ei
  have hMi_M_hall : (M_i.subgroupOf M).IsHallPiSubgroup (σ i) := by
    have hcop_M_Hi : M.index.Coprime H_i.index :=
      IsPiNumber.coprime_of_disjoint disjoint_compl_right hM_idx_pi hHi_hall.isPiNumber_compl_index
    have hinf_idx : M_i.index = M.index * H_i.index := le_antisymm Subgroup.index_inf_le <|
      Nat.le_of_dvd (Nat.pos_of_ne_zero M_i.index_ne_zero_of_finite) <|
        hcop_M_Hi.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left)
          (Subgroup.index_dvd_of_le inf_le_right)
    have hMi_rel_M : M_i.relIndex M = H_i.index := by
      apply mul_left_cancel₀ M.index_ne_zero_of_finite
      rw [mul_comm, Subgroup.relIndex_mul_index inf_le_left, hinf_idx]
    exact (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite inf_le_left
      (hHi_hall.isPiGroup.to_le inf_le_right)).mpr (hMi_rel_M ▸ hHi_hall.isPiNumber_compl_index)
  have h1_lt_N : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hN_min.ne_bot
  have hMi_ne_top : M_i.subgroupOf H_i ≠ ⊤ := fun htop ↦
    h1_lt_N.ne' (hMi_rel_Hi ▸ Subgroup.index_eq_one.mpr htop)
  obtain ⟨P₀, hP₀_coat, hMi_le_P₀⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (M_i.subgroupOf H_i)).resolve_left hMi_ne_top
  obtain ⟨hP₀_norm, hP₀_prime⟩ := Group.IsNilpotent.normal_and_prime_index_of_isCoatom hP₀_coat
  let P : Subgroup G := P₀.map H_i.subtype
  have hP_Hi : P ≤ H_i := Subgroup.map_subtype_le P₀
  have hMi_P : M_i ≤ P := by
    have hm := Subgroup.map_mono (f := H_i.subtype) hMi_le_P₀
    rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right] at hm
  have hP₀_eq_sub : P.subgroupOf H_i = P₀ :=
    Subgroup.comap_map_eq_self_of_injective H_i.subtype_injective P₀
  have hP_rel_Hi : P.relIndex H_i = p := by
    have hP_rel_eq : P.relIndex H_i = P₀.index := congrArg Subgroup.index hP₀_eq_sub
    obtain ⟨d, hcardN_pd⟩ := IsPGroup.iff_card.mp hN_p
    have hdvd : P₀.index ∣ p ^ d := by
      rw [← hcardN_pd, ← hMi_rel_Hi, ← relIndex_mul_relIndex_of_le hMi_P hP_Hi, hP_rel_eq]
      exact dvd_mul_left _ _
    exact hP_rel_eq.trans
      ((Nat.prime_dvd_prime_iff_eq hP₀_prime hp).mp (hP₀_prime.dvd_of_dvd_pow hdvd))
  let R : Subgroup G := E_i ⊓ P
  have hR_Ei : R ≤ E_i := inf_le_left; have hR_P : R ≤ P := inf_le_right
  have hR_Hi : R ≤ H_i := hR_P.trans hP_Hi
  have hEiP_eq : E_i ⊔ P = H_i :=
    le_antisymm (sup_le inf_le_left hP_Hi) (hN_Mi_eq ▸ sup_le_sup hN_Ei hMi_P)
  have hconj_Hi : ∀ {x : G}, x ∈ H_i → ∀ {r : G}, r ∈ R → x * r * x⁻¹ ∈ R :=
    fun {x} hx {r} hr ↦ ⟨⟨H_i.mul_mem (H_i.mul_mem hx (hR_Hi hr)) (H_i.inv_mem hx),
      ‹E.Normal›.conj_mem r hr.1.2 x⟩,
      ⟨⟨x, hx⟩ * ⟨r, hR_Hi hr⟩ * ⟨x, hx⟩⁻¹,
        hP₀_norm.conj_mem _ (hP₀_eq_sub ▸ hr.2) ⟨x, hx⟩, rfl⟩⟩
  have hsmul_R_Hi : ∀ {x : G}, x ∈ H_i → MulAut.conj x • R = R := fun {x} hx ↦ by
    ext z; rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    exact ⟨fun hz ↦ by simpa [MulAut.conj_apply, mul_assoc] using hconj_Hi hx hz,
      fun hz ↦ by simpa [MulAut.conj_apply, mul_assoc] using hconj_Hi (H_i.inv_mem hx) hz⟩
  have hR_Mi_perm : R.ArePermutable M_i := by
    rw [Subgroup.arePermutable_iff]; ext z; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, m, hm, rfl⟩
      refine ⟨m, hm, m⁻¹ * r * m, ?_, by group⟩; simpa using hconj_Hi (H_i.inv_mem hm.2) hr
    · rintro ⟨m, hm, r, hr, rfl⟩
      exact ⟨m * r * m⁻¹, hconj_Hi hm.2 hr, m, hm, by group⟩
  have hR_rel_Ei : R.relIndex E_i = p := by
    have hEiP_perm : E_i.ArePermutable P := by
      have hm := (Subgroup.arePermutable_map_subtype_iff (E_i.subgroupOf H_i) P₀).mpr
        (Subgroup.ArePermutable.of_normal_right _)
      rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_left] at hm
    have hmul := hEiP_perm.sup_card_mul_inf_card
    change Nat.card ↥(E_i ⊔ P) * Nat.card R = Nat.card E_i * Nat.card P at hmul
    rw [hEiP_eq, ← card_mul_relIndex_of_le hP_Hi, ← card_mul_relIndex_of_le hR_Ei, hP_rel_Hi]
      at hmul
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.card_pos (α := P)) (Nat.card_pos (α := R))) (by linarith)
  let R₀ : Subgroup ↥E_i := R.subgroupOf E_i
  have hR₀_idx : R₀.index = p := hR_rel_Ei
  have hR₀_coat : IsCoatom R₀ := Subgroup.isCoatom_of_index_prime (hR₀_idx.symm ▸ hp)
  have hR₀_map : R₀.map E_i.subtype = R := Subgroup.map_subgroupOf_eq_of_le hR_Ei
  obtain ⟨S, hS_syl, hS_cp⟩ := hSyl i hiE H_i hHi_mem hHi_hall hEi_cyc R₀ hR₀_coat
  rw [hR₀_map] at hS_syl
  have hS_idx_pi : IsPiNumber (σ i) S.index :=
    (forall_mem_areCPermutable_iff_isPiNumber_index hσ hG hℋ hS_syl).mp hS_cp
  obtain ⟨S'₀, hS'₀⟩ := (Group.IsSolvable.satisfiesPiSylow (G := S) (σ i)ᶜ).exists_isHallPiSubgroup
  obtain ⟨M'₀, hM'₀⟩ := (Group.IsSolvable.satisfiesPiSylow (G := M) (σ i)ᶜ).exists_isHallPiSubgroup
  let S' : Subgroup G := S'₀.map S.subtype; let M' : Subgroup G := M'₀.map M.subtype
  obtain ⟨hS'_S, hS'_hall, hS'_rel_pi, -⟩ :=
    hall_compl_and_mul_of_isPiNumber_index hS_idx_pi hS_syl.le hS_syl.isHallPiSubgroup hS'₀
  obtain ⟨-, hM'_hall, -, hM_mul⟩ :=
    hall_compl_and_mul_of_isPiNumber_index hM_idx_pi inf_le_left hMi_M_hall hM'₀
  obtain ⟨g, hg⟩ :=
    (Group.IsSolvable.satisfiesPiSylow (G := G) (σ i)ᶜ).exists_conj_eq hS'_hall hM'_hall
  have hg' : MulAut.conj g • S' = M' := hg
  let S_g : Subgroup G := MulAut.conj g • S
  have hM'_Sg : M' ≤ S_g := by
    rw [← hg']; exact Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hS'_S
  have hSg_card : Nat.card S_g = Nat.card S := card_map_mulEquiv (MulAut.conj g) S
  have hcop_Sg_Hi : S_g.index.Coprime H_i.index :=
    IsPiNumber.coprime_of_disjoint disjoint_compl_right
      ((index_map_mulEquiv (MulAut.conj g) S) ▸ hS_idx_pi) hHi_hall.isPiNumber_compl_index
  obtain ⟨y, hy, x, hx, hyx⟩ :=
    Set.mem_mul.mp (Subgroup.mul_eq_univ_of_coprime_index hcop_Sg_Hi ▸ Set.mem_univ g)
  have hyR_le : MulAut.conj y • R ≤ S_g := by
    calc MulAut.conj y • R = MulAut.conj y • (MulAut.conj x • R) := by rw [hsmul_R_Hi hx]
      _ = MulAut.conj g • R := by rw [← mul_smul, ← map_mul, hyx]
      _ ≤ S_g := Subgroup.map_mono (f := (MulAut.conj g).toMonoidHom) hS_syl.le
  have hR_Sg : R ≤ S_g := fun r hr ↦
    (by group : r = y⁻¹ * (y * r * y⁻¹) * y) ▸ S_g.mul_mem
      (S_g.mul_mem (S_g.inv_mem hy) (hyR_le (Subgroup.smul_mem_pointwise_smul r _ R hr))) hy
  have hR_M'_perm : R.ArePermutable M' := by
    have hR_rel_Sg : R.relIndex S_g = R.relIndex S := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := R))
      rw [card_mul_relIndex_of_le hR_Sg, hSg_card, card_mul_relIndex_of_le hS_syl.le]
    have hM'_card : Nat.card M' = Nat.card S' := hg' ▸ card_map_mulEquiv (MulAut.conj g) S'
    have hM'_rel_Sg : M'.relIndex S_g = S'.relIndex S := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := S'))
      rw [← hM'_card, card_mul_relIndex_of_le hM'_Sg, hM'_card, hSg_card,
        card_mul_relIndex_of_le hS'_S]
    have hRS_compl : IsPiNumber (σ i)ᶜ (R.relIndex S) :=
      (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite hS_syl.le hS_syl.isPiGroup).mp
        hS_syl.isHallPiSubgroup
    have hcop_in_Sg : (R.subgroupOf S_g).index.Coprime (M'.subgroupOf S_g).index :=
      IsPiNumber.coprime_of_disjoint disjoint_compl_left
        (show IsPiNumber (σ i)ᶜ (R.relIndex S_g) from hR_rel_Sg ▸ hRS_compl)
        (show IsPiNumber (σ i) (M'.relIndex S_g) from hM'_rel_Sg ▸ hS'_rel_pi)
    have hm := (Subgroup.arePermutable_map_subtype_iff (R.subgroupOf S_g)
      (M'.subgroupOf S_g)).mpr (Subgroup.arePermutable_of_coprime_index hcop_in_Sg)
    rwa [Subgroup.map_subgroupOf_eq_of_le hR_Sg, Subgroup.map_subgroupOf_eq_of_le hM'_Sg] at hm
  have hRM_perm : R.ArePermutable M := Subgroup.arePermutable_iff.mpr <| by
    have hM_mul' : (M_i : Set G) * (M' : Set G) = (M : Set G) := hM_mul
    calc (R : Set G) * (M : Set G)
        = ((R : Set G) * (M_i : Set G)) * (M' : Set G) := by rw [← hM_mul', mul_assoc]
      _ = ((M_i : Set G) * (R : Set G)) * (M' : Set G) := by
            rw [Subgroup.arePermutable_iff.mp hR_Mi_perm]
      _ = (M_i : Set G) * ((M' : Set G) * (R : Set G)) := by
            rw [mul_assoc, Subgroup.arePermutable_iff.mp hR_M'_perm]
      _ = (M : Set G) * (R : Set G) := by rw [← mul_assoc, hM_mul']
  have hRM_ne_top : R ⊔ M ≠ ⊤ := fun htop ↦ by
    have hmul_univ : (R : Set G) * (M : Set G) = Set.univ := by
      rw [← Subgroup.arePermutable_iff_coe_sup_eq_mul.mp hRM_perm, htop, Subgroup.coe_top]
    have hHi_le_P : H_i ≤ P := fun h hh ↦ by
      obtain ⟨r, hr, m, hm, rfl⟩ := Set.mem_mul.mp (hmul_univ ▸ Set.mem_univ h)
      have hm_Hi : m ∈ H_i :=
        (by group : m = r⁻¹ * (r * m)) ▸ H_i.mul_mem (H_i.inv_mem (hR_Hi hr)) hh
      exact P.mul_mem (hR_P hr) (hMi_P ⟨hm, hm_Hi⟩)
    exact hp.ne_one (hP_rel_Hi.symm.trans (le_antisymm hP_Hi hHi_le_P ▸ P.relIndex_self))
  have hRM_eq : R ⊔ M = M := (hM_coat.le_iff.mp le_sup_right).resolve_left hRM_ne_top
  have hR_le_MEi : R ≤ M ⊓ E_i := le_inf (le_sup_left.trans hRM_eq.le) hR_Ei
  have hMEi_ne_top : (M ⊓ E_i).subgroupOf E_i ≠ ⊤ := fun htop ↦
    h1_lt_N.ne' (hMEi_rel_Ei ▸ Subgroup.index_eq_one.mpr htop)
  have hMEi_sub_eq : (M ⊓ E_i).subgroupOf E_i = R₀ :=
    (hR₀_coat.le_iff.mp (Subgroup.subgroupOf_mono E_i hR_le_MEi)).resolve_left hMEi_ne_top
  have hMEi_eq_R : M ⊓ E_i = R := by
    have hm := congrArg (Subgroup.map E_i.subtype) hMEi_sub_eq
    rwa [Subgroup.map_subgroupOf_eq_of_le inf_le_right, hR₀_map] at hm
  rw [← hMEi_rel_Ei, hMEi_eq_R, hR_rel_Ei]

end Helpers

/-! ### 1. Saturated formation criterion from $c$-permutable $\sigma_i$-sylowizers -/

/-- Let $\mathfrak{F}$ (`hF : Group.IsFiniteSaturatedFormation ℭ`) be a saturated formation of
finite groups consisting of soluble groups and containing all finite supersoluble groups, and let
$E$ be a normal subgroup of a finite group $G$ with $G / E \in \mathfrak{F}$. Suppose that $G$ is
$\sigma$-full of Sylow type for a prime partition $\sigma$ and $\mathcal{H}$ is a complete Hall
$\sigma$-set of $G$ whose members are all nilpotent. If for every
$i \in \mathrm{Group.sigmaIndices}\;\sigma\;E$, every maximal subgroup of any non-cyclic
$H \sqcap E$ ($H \in \mathcal{H}$ a Hall $\sigma(i)$-subgroup of $G$) has a $\sigma(i)$-sylowizer
in $G$ that is $c$-permutable with every member of $\mathcal{H}$, then $G \in \mathfrak{F}$. -/
theorem mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable
    {ι : Type*} {G : Type u} [Group G] [Finite G]
    {ℭ : GroupClass.{u}} (hF : Group.IsFiniteSaturatedFormation ℭ)
    (hF_solv : ∀ (H : Type u) [Group H] [Finite H], ℭ H → Group.IsSolvable H)
    (hF_sup : ∀ (H : Type u) [Group H] [Finite H], Group.IsSupersolvable H → ℭ H)
    {E : Subgroup G} [E.Normal]
    (hGE : ℭ (G ⧸ E))
    {σ : ι → Set ℕ} (hσ : Group.IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ Group.sigmaIndices σ E, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) →
      ¬ IsCyclic ↥(H ⊓ E) → ∀ M : Subgroup ↥(H ⊓ E), IsCoatom M →
        ∃ S : Subgroup G, (M.map (H ⊓ E).subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K) :
    ℭ G := by
  suffices ∀ (n : ℕ) (K : Type u) [Group K] [Finite K], Nat.card K = n →
      ∀ {E : Subgroup K} [E.Normal], ℭ (K ⧸ E) →
        Group.IsSigmaFullOfSylowType σ K →
        ∀ {ℋ : Set (Subgroup K)}, Subgroup.IsCompleteHallSigmaSet σ ℋ →
          (∀ H ∈ ℋ, Group.IsNilpotent H) → HasNormalCoatomSylowizers σ E ℋ →
          ℭ K from
    this (Nat.card G) G rfl hGE hG hℋ hNil hSyl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K _ _ hn E _ hKE hK ℋK hℋK hNilK hSylK
    by_cases hE_bot : E = ⊥
    · exact hF.isFiniteFormation.of_mulEquiv
        ((QuotientGroup.quotientMulEquivOfEq hE_bot).trans QuotientGroup.quotientBot) hKE
    have : Group.IsSupersolvable E :=
      isSupersolvable_normal_of_hypotheses hσ hK hℋK hNilK hSylK
    have : Group.IsSolvable (K ⧸ E) := hF_solv (K ⧸ E) hKE
    have : Group.IsSolvable K := Group.isSolvable_of_subgroup_quotient E
    have hquot : ∀ (N : Subgroup K) [N.Normal], N ≤ E → N ≠ ⊥ →
        ℭ (K ⧸ N) := fun N _ hNE hN_ne ↦ by
      have hlt : Nat.card (K ⧸ N) < n := by
        rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
        exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne)
      obtain ⟨hFQ, hKQ, hℋQ, hNilQ, hSylQ⟩ :=
        quotient_normal_satisfies_hypotheses hF hKE hσ hK hℋK hNilK hSylK N hNE
      exact ih (Nat.card (K ⧸ N)) hlt (K ⧸ N) rfl hFQ hKQ hℋQ hNilQ hSylQ
    obtain ⟨p, N, hp, hp_dvd_E, hN_min, hN_le_E, hN_p⟩ :=
      exists_minimalNormal_le_isPGroup_max_prime hE_bot
    have : N.Normal := hN_min.normal
    have hKN : ℭ (K ⧸ N) := hquot N hN_le_E hN_min.ne_bot
    by_cases hN_Φ : N ≤ frattini K
    · exact hF.of_le_frattini hN_Φ hKN
    have hcardN : Nat.card N = p :=
      card_minimalNormal_eq_prime_of_not_le_frattini hp hp_dvd_E hN_min hN_le_E hN_p hN_Φ
        hσ hK hℋK hNilK hSylK
    exact hF.mem_of_normal_prime_card_of_supersolvable_le hF_sup hp hcardN hKN

/-- Finite-tuple complete Hall $\sigma$-set corollary for a finite saturated formation
`Group.IsFiniteSaturatedFormation ℭ`: if $\mathfrak{F}$ consists of soluble finite groups and
contains all finite supersoluble groups, $E \trianglelefteq G$ satisfies $G / E \in \mathfrak{F}$,
$G$ is a finite $\sigma$-full group of Sylow type for a prime partition $\sigma$, `Set.range H` is
a complete Hall $\sigma$-set of $G$ where each $H_r$ ($r : \mathrm{Fin}\;t$) is a nilpotent
$\sigma(\mathrm{idx}\;r)$-subgroup, and for every $r$ with
$\mathrm{idx}\;r \in \mathrm{Group.sigmaIndices}\;\sigma\;E$ and $H_r \sqcap E$ non-cyclic, every
maximal subgroup of $H_r \sqcap E$ admits a $\sigma(\mathrm{idx}\;r)$-sylowizer in $G$ that is
$c$-permutable with every $H_s$, then $G \in \mathfrak{F}$. -/
theorem mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range
    {ι : Type*} {G : Type u} [Group G] [Finite G]
    {ℭ : GroupClass.{u}} (hF : Group.IsFiniteSaturatedFormation ℭ)
    (hF_solv : ∀ (H : Type u) [Group H] [Finite H], ℭ H → Group.IsSolvable H)
    (hF_sup : ∀ (H : Type u) [Group H] [Finite H], Group.IsSupersolvable H → ℭ H)
    {E : Subgroup G} [E.Normal]
    (hGE : ℭ (G ⧸ E))
    {σ : ι → Set ℕ} (hσ : Group.IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {t : ℕ} {idx : Fin t → ι} {H : Fin t → Subgroup G}
    (hℋ : Subgroup.IsCompleteHallSigmaSet σ (Set.range H))
    (hPi : ∀ r : Fin t, IsPiGroup (σ (idx r)) (H r))
    (hNil : ∀ r : Fin t, Group.IsNilpotent (H r))
    (hSyl : ∀ r : Fin t, idx r ∈ Group.sigmaIndices σ E → ¬ IsCyclic ↥(H r ⊓ E) →
      ∀ M : Subgroup ↥(H r ⊓ E), IsCoatom M →
        ∃ S : Subgroup G, (M.map (H r ⊓ E).subtype).IsPiSylowizer (σ (idx r)) S ∧
          ∀ s : Fin t, S.AreCPermutable (H s)) :
    ℭ G := by
  refine mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable
    hF hF_solv hF_sup hGE hσ hG hℋ ?_ ?_
  · rintro _ ⟨r, rfl⟩
    exact hNil r
  · rintro i hi _ ⟨r, rfl⟩ hHr_hall hHrE_ncyc M hM
    have hiG : i ∈ Group.sigmaIndices σ G := Group.sigmaIndices_subgroup_subset σ E hi
    have h1 : 1 < Nat.card (H r) :=
      (H r).one_lt_card_iff_ne_bot.mpr (hHr_hall.ne_bot_of_mem_sigmaIndices hiG)
    let p := (Nat.card (H r)).minFac
    have hp : p.Prime := Nat.minFac_prime h1.ne'
    have hdvd : p ∣ Nat.card (H r) := Nat.minFac_dvd (Nat.card (H r))
    have hidx_eq : idx r = i := hσ.eq_of_mem
      ((isPiGroup_iff_prime_dvd_card.mp (hPi r)) p hp hdvd)
      ((isPiGroup_iff_prime_dvd_card.mp hHr_hall.isPiGroup) p hp hdvd)
    obtain ⟨S, hS, hScp⟩ := hSyl r (hidx_eq.symm ▸ hi) hHrE_ncyc M hM
    refine ⟨S, hidx_eq ▸ hS, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hScp s

/-- Specialization of `mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable` to a bundled
`Group.SaturatedFormation` satisfying `F ≤ Group.solvableSaturatedFormation` and
`Group.supersolvableSaturatedFormation ≤ F`. -/
theorem mem_saturatedFormation_of_isCoatom_exists_isPiSylowizer_areCPermutable
    {ι : Type*} {G : Type u} [Group G] [Finite G]
    (F : Group.SaturatedFormation.{u})
    (hF_solv : F ≤ Group.solvableSaturatedFormation.{u})
    (hF_sup : Group.supersolvableSaturatedFormation.{u} ≤ F)
    {E : Subgroup G} [E.Normal]
    (hGE : (F : GroupClass.{u}) (G ⧸ E))
    {σ : ι → Set ℕ} (hσ : Group.IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ Group.sigmaIndices σ E, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) →
      ¬ IsCyclic ↥(H ⊓ E) → ∀ M : Subgroup ↥(H ⊓ E), IsCoatom M →
        ∃ S : Subgroup G, (M.map (H ⊓ E).subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K) :
    (F : GroupClass.{u}) G :=
  mem_finiteSaturatedFormation_of_isPiSylowizer_areCPermutable F.toFiniteSaturatedFormation
    (fun H _ _ hH ↦ (solvableClass_apply H).mp (hF_solv H inferInstance hH))
    (fun H _ _ hH ↦ hF_sup H inferInstance ((supersolvableClass_apply H).mpr hH))
    hGE hσ hG hℋ hNil hSyl

/-- Specialization of `mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range` to a bundled
`Group.SaturatedFormation` satisfying `F ≤ Group.solvableSaturatedFormation` and
`Group.supersolvableSaturatedFormation ≤ F`. -/
theorem mem_saturatedFormation_of_isCompleteHallSigmaSet_range
    {ι : Type*} {G : Type u} [Group G] [Finite G]
    (F : Group.SaturatedFormation.{u})
    (hF_solv : F ≤ Group.solvableSaturatedFormation.{u})
    (hF_sup : Group.supersolvableSaturatedFormation.{u} ≤ F)
    {E : Subgroup G} [E.Normal]
    (hGE : (F : GroupClass.{u}) (G ⧸ E))
    {σ : ι → Set ℕ} (hσ : Group.IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {t : ℕ} {idx : Fin t → ι} {H : Fin t → Subgroup G}
    (hℋ : Subgroup.IsCompleteHallSigmaSet σ (Set.range H))
    (hPi : ∀ r : Fin t, IsPiGroup (σ (idx r)) (H r))
    (hNil : ∀ r : Fin t, Group.IsNilpotent (H r))
    (hSyl : ∀ r : Fin t, idx r ∈ Group.sigmaIndices σ E → ¬ IsCyclic ↥(H r ⊓ E) →
      ∀ M : Subgroup ↥(H r ⊓ E), IsCoatom M →
        ∃ S : Subgroup G, (M.map (H r ⊓ E).subtype).IsPiSylowizer (σ (idx r)) S ∧
          ∀ s : Fin t, S.AreCPermutable (H s)) :
    (F : GroupClass.{u}) G :=
  mem_finiteSaturatedFormation_of_isCompleteHallSigmaSet_range F.toFiniteSaturatedFormation
    (fun H _ _ hH ↦ (solvableClass_apply H).mp (hF_solv H inferInstance hH))
    (fun H _ _ hH ↦ hF_sup H inferInstance ((supersolvableClass_apply H).mpr hH))
    hGE hσ hG hℋ hPi hNil hSyl

end Papers.arxiv_2301_02337
