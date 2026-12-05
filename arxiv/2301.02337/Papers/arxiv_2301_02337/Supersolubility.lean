module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhenya Liu and Wenbin Guo, "The permutability of $\sigma_i$-sylowizers of some
$\sigma_i$-subgroups in finite groups", arXiv:2301.02337 (v1), https://arxiv.org/abs/2301.02337v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Nilpotent.Supersolvable
public import Papers.arxiv_2301_02337.Preliminaries

import PaperLib.GroupTheory.Finite.TateCriterion
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder
import PaperLib.GroupTheory.Formation.Saturated
import PaperLib.GroupTheory.Finite.Gaschutz.FrattiniSplitting

/-!
# Supersolubility from $c$-Permutable $\sigma_i$-Sylowizers of Maximal Subgroups

This module formalizes Theorem 2.5 of Zhenya Liu and Wenbin Guo,
*"The permutability of $\sigma_i$-sylowizers of some $\sigma_i$-subgroups in finite groups"*,
`arXiv:2301.02337v1` (Section 2, lines 185–253):

- **Supersolubility criterion via $c$-permutable $\sigma_i$-sylowizers**
  (`Papers.arxiv_2301_02337.isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable` and
  its finite-tuple complete Hall $\sigma$-set corollary
  `Papers.arxiv_2301_02337.isSupersolvable_of_isCompleteHallSigmaSet_range`):
  if $G$ is a finite $\sigma$-full group of Sylow type for a prime partition $\sigma$, $\mathcal{H}$
  is a complete Hall $\sigma$-set of $G$ consisting of nilpotent subgroups, and for every
  $i \in \mathrm{Group.sigmaIndices}\;\sigma\;G$ every maximal subgroup of any non-cyclic Hall
  $\sigma(i)$-subgroup $H \in \mathcal{H}$ admits a $\sigma(i)$-sylowizer in $G$ that is
  conditionally permutable ($c$-permutable) with every member of $\mathcal{H}$, then $G$ is
  supersolvable (`Group.IsSupersolvable G`).
- **Axiom / pillar disclosure**: Claim (3) of the proof invokes the Feit–Thompson Odd Order theorem
  (`Group.isSolvable_of_not_two_dvd_natCard` from
  `PaperLib.GroupTheory.FiniteSimpleGroup.OddOrder`) to ensure that any non-solvable minimal
  normal subgroup has even order and that any finite $2$-nilpotent group has solvable $2'$-core;
  all other ingredients (quotient sylowizer correspondence, index criterion for $c$-permutability,
  Burnside's cyclic Sylow $2$-nilpotency criterion, Tate's $2$-nilpotency theorem, Huppert's
  Frattini supersolvability theorem, and Gaschütz's minimal-normal complementation theorem) are
  proved in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2301_02337.isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable`.
- `Papers.arxiv_2301_02337.isSupersolvable_of_isCompleteHallSigmaSet_range`.

## Source correspondence

- `main.tex` (`arXiv:2301.02337v1`, Section 2, lines 185–253):
  - **Theorem 2.5** (lines 185–253):
    `Papers.arxiv_2301_02337.isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable`
    (canonical set-based complete Hall $\sigma$-set formulation) and
    `Papers.arxiv_2301_02337.isSupersolvable_of_isCompleteHallSigmaSet_range` (finite-tuple
    formulation $\mathcal{H} = \{H_1, \dots, H_t\}$).

## Formalization Notes

None.
-/

public section

open scoped Pointwise IsMulCommutative

universe u

namespace Papers.arxiv_2301_02337

open Group
open Nat (IsPiNumber)

/-! ### Private structural helpers for Theorem 2.5 -/

section Helpers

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
  have hcard : Nat.card A = Nat.card B := by
    have hm := card_mul_relIndex_of_le hAB
    rwa [h1, mul_one] at hm
  exact (Subgroup.eq_of_le_of_card_ge hAB hcard.ge).symm

private lemma relIndex_sup_eq_inf_relIndex_of_normal {G : Type*} [Group G] [Finite G]
    (A N : Subgroup G) [N.Normal] : A.relIndex (A ⊔ N) = (A ⊓ N).relIndex N := by
  have hmul : (Nat.card A * Nat.card ↥(A ⊓ N)) * A.relIndex (A ⊔ N) =
      (Nat.card A * Nat.card ↥(A ⊓ N)) * (A ⊓ N).relIndex N := by
    calc (Nat.card A * Nat.card ↥(A ⊓ N)) * A.relIndex (A ⊔ N)
        = (Nat.card A * A.relIndex (A ⊔ N)) * Nat.card ↥(A ⊓ N) := by ac_rfl
      _ = Nat.card ↥(A ⊔ N) * Nat.card ↥(A ⊓ N) := by rw [card_mul_relIndex_of_le le_sup_left]
      _ = Nat.card A * Nat.card N :=
            (Subgroup.ArePermutable.of_normal_right A (K := N)).sup_card_mul_inf_card
      _ = Nat.card A * (Nat.card ↥(A ⊓ N) * (A ⊓ N).relIndex N) := by
            rw [card_mul_relIndex_of_le inf_le_right]
      _ = (Nat.card A * Nat.card ↥(A ⊓ N)) * (A ⊓ N).relIndex N := by ac_rfl
  exact Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.card_pos (α := A)) (Nat.card_pos (α := ↥(A ⊓ N)))) hmul

private lemma sylowizer_index_eq_of_prime_relIndex {G : Type*} [Group G] [Finite G] {π : Set ℕ}
    {R H S : Subgroup G} (hRH : R ≤ H) (hHall : H.IsHallPiSubgroup π)
    (hS : R.IsPiSylowizer π S) (hS_idx : IsPiNumber π S.index) (hp : (R.relIndex H).Prime) :
    S.index = R.relIndex H := by
  have hcop : S.index.Coprime H.index :=
    IsPiNumber.coprime_of_disjoint disjoint_compl_right hS_idx hHall.isPiNumber_compl_index
  have hdvd_inf : S.index * H.index ∣ (S ⊓ H).index :=
    hcop.mul_dvd_of_dvd_of_dvd (Subgroup.index_dvd_of_le inf_le_left)
      (Subgroup.index_dvd_of_le inf_le_right)
  have hinf_idx : (S ⊓ H).index = S.index * H.index :=
    le_antisymm Subgroup.index_inf_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero (S ⊓ H).index_ne_zero_of_finite) hdvd_inf)
  have hS_eq_rel : S.index = (S ⊓ H).relIndex H := by
    apply mul_right_cancel₀ H.index_ne_zero_of_finite
    rw [← hinf_idx, Subgroup.relIndex_mul_index inf_le_right]
  have hRSH : R ≤ S ⊓ H := le_inf hS.le hRH
  have hdvd_rel : S.index ∣ R.relIndex H :=
    hS_eq_rel ▸ ⟨R.relIndex (S ⊓ H),
      ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le hRSH inf_le_right)).symm⟩
  rcases (Nat.dvd_prime hp).mp hdvd_rel with h1 | heq
  · exfalso
    have hS_top : S = ⊤ := Subgroup.index_eq_one.mp h1
    have hRT_compl : IsPiNumber πᶜ R.index := by
      rw [← Subgroup.relIndex_top_right R, ← hS_top]
      exact (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp
        hS.isHallPiSubgroup
    have hRH_compl : IsPiNumber πᶜ (R.relIndex H) :=
      hRT_compl.of_dvd ⟨H.index, (Subgroup.relIndex_mul_index hRH).symm⟩
    have hRH_pi : IsPiNumber π (R.relIndex H) :=
      hHall.isPiNumber_card.of_dvd
        ⟨Nat.card R, ((mul_comm _ _).trans (card_mul_relIndex_of_le hRH)).symm⟩
    exact hp.ne_one (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hRH_pi hRH_compl)
  · exact heq

private lemma exists_hall_le_of_normal_le_sup {ι : Type*} {G : Type*} [Group G] [Finite G]
    {σ : ι → Set ℕ} (hG : Group.IsSigmaFullOfSylowType σ G) {i : ι} {H_i N M_G : Subgroup G}
    [N.Normal] (hHi_hall : H_i.IsHallPiSubgroup (σ i)) (hN_MG : N ≤ M_G)
    (hMG_HN : M_G ≤ H_i ⊔ N) (hUbar_pi : IsPiGroup (σ i) ↥(M_G.map (QuotientGroup.mk' N))) :
    ∃ H_si : Subgroup G, H_si ≤ H_i ∧ H_si ⊔ N = M_G ∧
      (H_si.subgroupOf M_G).IsHallPiSubgroup (σ i) ∧
      H_si.relIndex H_i = M_G.relIndex (H_i ⊔ N) := by
  have hHi_HN_hall : (H_i.subgroupOf (H_i ⊔ N)).IsHallPiSubgroup (σ i) :=
    (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hHi_hall.isPiGroup).mpr
      (hHi_hall.isPiNumber_compl_index.of_dvd (Subgroup.relIndex_dvd_index_of_le le_sup_left))
  obtain ⟨J₀, hJ₀⟩ := (isSigmaFullOfSylowType_iff.mp hG i M_G).exists_isHallPiSubgroup
  let J : Subgroup G := J₀.map M_G.subtype
  have hJ_MG : J ≤ M_G := Subgroup.map_subtype_le J₀
  have hJ_HN : J ≤ H_i ⊔ N := hJ_MG.trans hMG_HN
  have hJ_pi : IsPiGroup (σ i) J := hJ₀.isPiGroup.map M_G.subtype
  have hJ_sub_pi : IsPiGroup (σ i) ↥(J.subgroupOf (H_i ⊔ N)) :=
    hJ_pi.of_equiv (Subgroup.subgroupOfEquivOfLe hJ_HN).symm
  obtain ⟨K₀, hK₀_hall, hJ_le_K₀⟩ :=
    (isSigmaFullOfSylowType_iff.mp hG i (H_i ⊔ N)).exists_le_isHallPiSubgroup hJ_sub_pi
  obtain ⟨x, hx⟩ :=
    (isSigmaFullOfSylowType_iff.mp hG i (H_i ⊔ N)).exists_conj_eq hK₀_hall hHi_HN_hall
  have hxJ_le : ∀ j ∈ J, (x : G) * j * (x : G)⁻¹ ∈ H_i := fun j hj ↦ by
    have hjK₀ : (⟨j, hJ_HN hj⟩ : ↥(H_i ⊔ N)) ∈ K₀ := hJ_le_K₀ hj
    have hconj : MulAut.conj x ⟨j, hJ_HN hj⟩ ∈ MulAut.conj x • K₀ :=
      Subgroup.smul_mem_pointwise_smul _ (MulAut.conj x) K₀ hjK₀
    rw [hx] at hconj
    exact hconj
  have hx_inv_mul : (x : G)⁻¹ ∈ (N : Set G) * (H_i : Set G) := by
    rw [← Subgroup.normal_mul, sup_comm]
    exact (H_i ⊔ N).inv_mem x.2
  obtain ⟨n₀, hn₀, h₀, hh₀, hnh₀⟩ := Set.mem_mul.mp hx_inv_mul
  let h : G := h₀⁻¹
  let n : G := n₀⁻¹
  have hh : h ∈ H_i := H_i.inv_mem hh₀
  have hn : n ∈ N := N.inv_mem hn₀
  have hhn : h * n = (x : G) := by
    calc h * n = (n₀ * h₀)⁻¹ := (mul_inv_rev n₀ h₀).symm
      _ = ((x : G)⁻¹)⁻¹ := by rw [hnh₀]
      _ = (x : G) := inv_inv (x : G)
  let H_si : Subgroup G := MulAut.conj n • J
  have hHsi_Hi : H_si ≤ H_i := by
    rintro _ ⟨j, hj, rfl⟩
    change n * j * n⁻¹ ∈ H_i
    have hxj : (h * n) * j * (h * n)⁻¹ ∈ H_i := hhn.symm ▸ hxJ_le j hj
    have heq : n * j * n⁻¹ = h⁻¹ * ((h * n) * j * (h * n)⁻¹) * h := by group
    rw [heq]
    exact H_i.mul_mem (H_i.mul_mem (H_i.inv_mem hh) hxj) hh
  have hHsi_MG : H_si ≤ M_G := by
    rintro _ ⟨j, hj, rfl⟩
    exact M_G.mul_mem (M_G.mul_mem (hN_MG hn) (hJ_MG hj)) (M_G.inv_mem (hN_MG hn))
  let n_M : M_G := ⟨n, hN_MG hn⟩
  have hHsi_sub_eq : H_si.subgroupOf M_G = MulAut.conj n_M • J₀ := by
    ext m
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem,
      Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change n⁻¹ * (m : G) * n ∈ J₀.map M_G.subtype ↔ n_M⁻¹ * m * n_M ∈ J₀
    refine ⟨fun ⟨y, hy, hy_eq⟩ ↦ ?_, fun hm ↦ ⟨n_M⁻¹ * m * n_M, hm, rfl⟩⟩
    have hy_eq' : M_G.subtype y = M_G.subtype (n_M⁻¹ * m * n_M) := hy_eq
    exact M_G.subtype_injective hy_eq' ▸ hy
  have hHsi_hall : (H_si.subgroupOf M_G).IsHallPiSubgroup (σ i) :=
    hHsi_sub_eq ▸ hJ₀.conj_smul n_M
  have hle_MG : H_si ⊔ N ≤ M_G := sup_le hHsi_MG hN_MG
  have hHsiN_eq : H_si ⊔ N = M_G := by
    have hd_compl : IsPiNumber (σ i)ᶜ ((H_si ⊔ N).relIndex M_G) :=
      hHsi_hall.isPiNumber_compl_index.of_dvd
        ⟨H_si.relIndex (H_si ⊔ N),
          ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le le_sup_left hle_MG)).symm⟩
    let q := QuotientGroup.mk' N
    let ψ : M_G →* ↥(M_G.map q) := q.subgroupMap M_G
    have hψ_ker : ψ.ker = N.subgroupOf M_G := by
      ext m; rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff (m : G)
    have hN_rel_MG : N.relIndex M_G = Nat.card ↥(M_G.map q) :=
      (N.subgroupOf M_G).index_eq_card.trans <| Nat.card_congr <|
        ((QuotientGroup.quotientMulEquivOfEq hψ_ker.symm).trans
          (QuotientGroup.quotientKerEquivOfSurjective ψ (q.subgroupMap_surjective M_G))).toEquiv
    have hN_MG_pi : IsPiNumber (σ i) (N.relIndex M_G) :=
      hN_rel_MG ▸ isPiGroup_iff_isPiNumber_card.mp hUbar_pi
    have hd_pi : IsPiNumber (σ i) ((H_si ⊔ N).relIndex M_G) :=
      hN_MG_pi.of_dvd ⟨N.relIndex (H_si ⊔ N),
        ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le le_sup_right hle_MG)).symm⟩
    exact (eq_of_le_of_relIndex_eq_one hle_MG
      (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hd_pi hd_compl)).symm
  have hHsi_pi : IsPiGroup (σ i) H_si := hHi_hall.isPiGroup.to_le hHsi_Hi
  have hHsiN_inf_hall : ((H_si ⊓ N).subgroupOf N).IsHallPiSubgroup (σ i) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite inf_le_right
      (hHsi_pi.to_le inf_le_left)).mpr ?_
    rw [← relIndex_sup_eq_inf_relIndex_of_normal H_si N, hHsiN_eq]
    exact hHsi_hall.isPiNumber_compl_index
  have hHiN_inf_hall : ((H_i ⊓ N).subgroupOf N).IsHallPiSubgroup (σ i) :=
    hHi_hall.subgroupOf_inf_normal N
  have hcard_inf_eq : Nat.card ↥(H_si ⊓ N) = Nat.card ↥(H_i ⊓ N) := by
    rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H_si ⊓ N ≤ N)).toEquiv,
      ← Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inf_le_right : H_i ⊓ N ≤ N)).toEquiv]
    exact hHsiN_inf_hall.natCard_eq hHiN_inf_hall
  have hrel_eq : H_si.relIndex H_i = M_G.relIndex (H_i ⊔ N) := by
    have h1 := (Subgroup.ArePermutable.of_normal_right H_si (K := N)).sup_card_mul_inf_card
    rw [hHsiN_eq] at h1
    have h2 := (Subgroup.ArePermutable.of_normal_right H_i (K := N)).sup_card_mul_inf_card
    have hmul : (Nat.card H_si * Nat.card N) * H_si.relIndex H_i =
        (Nat.card H_si * Nat.card N) * M_G.relIndex (H_i ⊔ N) := by
      calc (Nat.card H_si * Nat.card N) * H_si.relIndex H_i
          = (Nat.card H_si * H_si.relIndex H_i) * Nat.card N := by ac_rfl
        _ = Nat.card H_i * Nat.card N := by rw [card_mul_relIndex_of_le hHsi_Hi]
        _ = Nat.card ↥(H_i ⊔ N) * Nat.card ↥(H_i ⊓ N) := h2.symm
        _ = (Nat.card M_G * M_G.relIndex (H_i ⊔ N)) * Nat.card ↥(H_si ⊓ N) := by
              rw [card_mul_relIndex_of_le hMG_HN, hcard_inf_eq]
        _ = (Nat.card M_G * Nat.card ↥(H_si ⊓ N)) * M_G.relIndex (H_i ⊔ N) := by ac_rfl
        _ = (Nat.card H_si * Nat.card N) * M_G.relIndex (H_i ⊔ N) := by rw [h1]
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.card_pos (α := H_si)) (Nat.card_pos (α := N))) hmul
  exact ⟨H_si, hHsi_Hi, hHsiN_eq, hHsi_hall, hrel_eq⟩

private lemma quotient_satisfies_hypotheses {ι : Type*} {G : Type u} [Group G] [Finite G]
    {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ sigmaIndices σ G, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) → ¬ IsCyclic H →
      ∀ M : Subgroup H, IsCoatom M →
        ∃ S : Subgroup G, (M.map H.subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K)
    (N : Subgroup G) [N.Normal] :
    let q := QuotientGroup.mk' N
    let ℋ_Q : Set (Subgroup (G ⧸ N)) := {H.map q | H ∈ ℋ}
    Group.IsSigmaFullOfSylowType σ (G ⧸ N) ∧
      Subgroup.IsCompleteHallSigmaSet σ ℋ_Q ∧
      (∀ Hbar ∈ ℋ_Q, Group.IsNilpotent Hbar) ∧
      (∀ i ∈ sigmaIndices σ (G ⧸ N), ∀ Hbar ∈ ℋ_Q, Hbar.IsHallPiSubgroup (σ i) →
        ¬ IsCyclic Hbar → ∀ Mbar : Subgroup Hbar, IsCoatom Mbar →
          ∃ Sbar : Subgroup (G ⧸ N), (Mbar.map Hbar.subtype).IsPiSylowizer (σ i) Sbar ∧
            ∀ Kbar ∈ ℋ_Q, Sbar.AreCPermutable Kbar) := by
  let q := QuotientGroup.mk' N
  have hhq : Function.Surjective q := QuotientGroup.mk'_surjective N
  let ℋ_Q : Set (Subgroup (G ⧸ N)) := {H.map q | H ∈ ℋ}
  have hℋ_Q : Subgroup.IsCompleteHallSigmaSet σ ℋ_Q := hℋ.map_quotient hσ N
  have hNil_Q : ∀ Hbar ∈ ℋ_Q, Group.IsNilpotent Hbar := by
    rintro _ ⟨H, hH_mem, rfl⟩
    have : Group.IsNilpotent H := hNil H hH_mem
    exact Group.nilpotent_of_surjective (q.subgroupMap H) (q.subgroupMap_surjective H)
  refine ⟨hG.quotient N, hℋ_Q, hNil_Q, ?_⟩
  intro i hi Hbar hHbar_mem hHbar_hall hHbar_ncyc Mbar hMbar
  have hiG : i ∈ sigmaIndices σ G := sigmaIndices_quotient_subset σ N hi
  obtain ⟨H_i, ⟨hHi_mem, hHi_hall⟩, -⟩ := (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 i hiG
  have hHiq_hall : (H_i.map q).IsHallPiSubgroup (σ i) := hHi_hall.map_quotient N
  have hHiq_mem : H_i.map q ∈ ℋ_Q := ⟨H_i, hHi_mem, rfl⟩
  have hHbar_eq : Hbar = H_i.map q :=
    hℋ_Q.eq_of_mem_sigmaIndices hi hHbar_mem hHiq_mem hHbar_hall hHiq_hall
  have hHi_ncyc : ¬ IsCyclic H_i := fun hcyc ↦ hHbar_ncyc <| by
    have hcycq : IsCyclic ↥(H_i.map q) := isCyclic_of_surjective _ (q.subgroupMap_surjective H_i)
    exact (MulEquiv.subgroupCongr hHbar_eq).isCyclic.mpr hcycq
  have : Group.IsNilpotent Hbar := hNil_Q Hbar hHbar_mem
  have hMbar_prime : Mbar.index.Prime :=
    (Group.IsNilpotent.normal_and_prime_index_of_isCoatom hMbar).2
  let Ubar : Subgroup (G ⧸ N) := Mbar.map Hbar.subtype
  have hUbar_Hbar : Ubar ≤ Hbar := Subgroup.map_subtype_le Mbar
  let M_G : Subgroup G := Ubar.comap q
  have hN_MG : N ≤ M_G := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Ubar)
  have hHbar_comap : Hbar.comap q = H_i ⊔ N := by
    rw [hHbar_eq, Subgroup.comap_map_eq, QuotientGroup.ker_mk']
  have hMG_HN : M_G ≤ H_i ⊔ N := hHbar_comap ▸ Subgroup.comap_mono hUbar_Hbar
  have hMG_map : M_G.map q = Ubar := Subgroup.map_comap_eq_self_of_surjective hhq Ubar
  have hUbar_pi : IsPiGroup (σ i) ↥(M_G.map q) :=
    hMG_map.symm ▸ hHbar_hall.isPiGroup.to_le hUbar_Hbar
  have hMG_rel : M_G.relIndex (H_i ⊔ N) = Mbar.index := by
    have hUbar_rel : Ubar.relIndex Hbar = Mbar.index := by
      change (Ubar.subgroupOf Hbar).index = Mbar.index
      rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Hbar.subtype_injective]
    have hMG_idx : M_G.index = Ubar.index := Ubar.index_comap_of_surjective hhq
    have hHN_idx : (H_i ⊔ N).index = Hbar.index :=
      hHbar_comap ▸ Hbar.index_comap_of_surjective hhq
    apply mul_right_cancel₀ (H_i ⊔ N).index_ne_zero_of_finite
    rw [Subgroup.relIndex_mul_index hMG_HN, hMG_idx, ← hUbar_rel, hHN_idx,
      Subgroup.relIndex_mul_index hUbar_Hbar]
  obtain ⟨H_si, hHsi_Hi, hHsiN_eq, hHsi_hall, hHsi_rel⟩ :=
    exists_hall_le_of_normal_le_sup hG hHi_hall hN_MG hMG_HN hUbar_pi
  let M₀ : Subgroup H_i := H_si.subgroupOf H_i
  have hM₀_idx : M₀.index = Mbar.index := hHsi_rel.trans hMG_rel
  have hM₀_coat : IsCoatom M₀ :=
    Subgroup.isCoatom_of_index_prime (hM₀_idx.symm ▸ hMbar_prime)
  have hM₀_map : M₀.map H_i.subtype = H_si := Subgroup.map_subgroupOf_eq_of_le hHsi_Hi
  obtain ⟨S, hS_syl, hS_cp⟩ := hSyl i hiG H_i hHi_mem hHi_hall hHi_ncyc M₀ hM₀_coat
  rw [hM₀_map] at hS_syl
  have hHsi_RN : (H_si.subgroupOf (H_si ⊔ N)).IsHallPiSubgroup (σ i) := by
    refine (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hS_syl.isPiGroup).mpr ?_
    rw [hHsiN_eq]
    exact hHsi_hall.isPiNumber_compl_index
  have hSbar_syl : ((H_si ⊔ N).map q).IsPiSylowizer (σ i) (S.map q) :=
    ((isPiSylowizer_iff_le_and_sup_map_quotient hHsi_RN).mp hS_syl).2
  rw [hHsiN_eq, hMG_map] at hSbar_syl
  refine ⟨S.map q, hSbar_syl, ?_⟩
  rintro _ ⟨K, hK_mem, rfl⟩
  exact (hS_cp K hK_mem).map q

private lemma isSolvable_of_isPNilpotent_two {K : Type*} [Group K] [Finite K]
    (hK : Group.IsPNilpotent 2 K) : Group.IsSolvable K := by
  let O := Subgroup.piCore ({2}ᶜ : Set ℕ) K
  have hO_ndvd : ¬ 2 ∣ Nat.card O := fun hdvd ↦
    (isPiGroup_iff_prime_dvd_card.mp (Subgroup.isPiGroup_piCore ({2}ᶜ : Set ℕ) K)
      2 Nat.prime_two hdvd) rfl
  have : Group.IsSolvable O := Group.isSolvable_of_not_two_dvd_natCard hO_ndvd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ2 : IsPGroup 2 (K ⧸ O) := Group.isPNilpotent_iff_isPGroup_quotient_piCore.mp hK
  have : Group.IsNilpotent (K ⧸ O) := hQ2.isNilpotent
  exact Group.isSolvable_of_subgroup_quotient O

private lemma isSolvable_of_isMinimalNormal {ι : Type*} {G : Type u} [Group G] [Finite G]
    {σ : ι → Set ℕ} (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ sigmaIndices σ G, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) → ¬ IsCyclic H →
      ∀ M : Subgroup H, IsCoatom M →
        ∃ S : Subgroup G, (M.map H.subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K)
    {N : Subgroup G} (hN_min : PaperLib.Subgroup.IsMinimalNormal N) : Group.IsSolvable N := by
  have : N.Normal := hN_min.normal
  by_contra hnsolv
  have h2N : 2 ∣ Nat.card N := by
    by_contra hndvd
    exact hnsolv (Group.isSolvable_of_not_two_dvd_natCard hndvd)
  have h2G : 2 ∣ Nat.card G := h2N.trans N.card_subgroup_dvd_card
  obtain ⟨i, h2i⟩ := hσ.exists_mem Nat.prime_two
  have hi : i ∈ sigmaIndices σ G := mem_sigmaIndices_iff.mpr ⟨2, Nat.prime_two, h2G, h2i⟩
  obtain ⟨H_i, ⟨hHi_mem, hHi_hall⟩, -⟩ := (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 i hi
  have : Group.IsNilpotent H_i := hNil H_i hHi_mem
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ : Nonempty (Sylow 2 H_i) := inferInstance
  let P_G : Subgroup G := (P : Subgroup H_i).map H_i.subtype
  have hPG_2 : IsPGroup 2 P_G := P.isPGroup.map H_i.subtype
  have hPG_ndvd : ¬ 2 ∣ P_G.index := by
    rw [Subgroup.index_map_subtype (P : Subgroup H_i)]
    exact Nat.prime_two.not_dvd_mul P.not_dvd_index (hHi_hall.not_dvd_index Nat.prime_two h2i)
  let P_syl : Sylow 2 G := hPG_2.toSylow hPG_ndvd
  have hHi_ncyc : ¬ IsCyclic H_i := fun hcyc ↦ hnsolv <| by
    have hcycP : IsCyclic P_syl := Subgroup.isCyclic_of_le (Subgroup.map_subtype_le _)
    exact isSolvable_of_isPNilpotent_two
      ((Group.isPNilpotent_two_of_isCyclic_sylow ⟨P_syl, hcycP⟩).subgroup N)
  let N_2 : Subgroup G := N ⊓ P_G
  have hN2_Hi : N_2 ≤ H_i := inf_le_right.trans (Subgroup.map_subtype_le _)
  have hnot_frat : ¬ N_2.subgroupOf H_i ≤ frattini H_i := fun hle ↦ hnsolv <| by
    have hP_hall : (P : Subgroup H_i).IsHallPiSubgroup {2} :=
      Subgroup.isHallPiSubgroup_singleton_iff.mpr ⟨P, rfl⟩
    have hfrat_P : (frattini H_i).subgroupOf (P : Subgroup H_i) ≤ frattini (P : Subgroup H_i) :=
      Group.IsNilpotent.subgroupOf_frattini_le_frattini hP_hall
    let eP : (P : Subgroup H_i) ≃* P_G :=
      (P : Subgroup H_i).equivMapOfInjective H_i.subtype H_i.subtype_injective
    have hle_frat_PG : N.subgroupOf (P_syl : Subgroup G) ≤ frattini (P_syl : Subgroup G) := by
      intro x hx
      let y : (P : Subgroup H_i) := eP.symm x
      have hy_val : ((y : H_i) : G) = (x : G) :=
        congrArg Subtype.val (eP.apply_symm_apply x)
      have hy_N2 : (y : H_i) ∈ N_2.subgroupOf H_i := by
        change ((y : H_i) : G) ∈ N ⊓ P_G
        rw [hy_val]; exact ⟨hx, x.2⟩
      have hy_frat : y ∈ frattini (P : Subgroup H_i) := hfrat_P (hle hy_N2)
      have hmap : eP y ∈ frattini P_G := frattini_le_comap_frattini_of_surjective
        (φ := eP.toMonoidHom) (show Function.Surjective eP.toMonoidHom from eP.surjective) hy_frat
      have hePy : eP y = x := eP.apply_symm_apply x
      rwa [hePy] at hmap
    exact isSolvable_of_isPNilpotent_two
      (Group.isPNilpotent_of_normal_subgroupOf_le_frattini Nat.prime_two P_syl hle_frat_PG)
  have hex_K₀ : ∃ K₀ : Subgroup H_i, IsCoatom K₀ ∧ ¬ N_2.subgroupOf H_i ≤ K₀ := by
    by_contra! hall
    exact hnot_frat (le_iInf₂ hall)
  obtain ⟨K₀, hK₀_coat, hnot_K₀⟩ := hex_K₀
  obtain ⟨hK₀_norm, hK₀_prime⟩ := Group.IsNilpotent.normal_and_prime_index_of_isCoatom hK₀_coat
  have hsup_K₀ : K₀ ⊔ N_2.subgroupOf H_i = ⊤ :=
    hK₀_coat.2 _ (lt_of_le_of_ne le_sup_left fun h ↦ hnot_K₀ (h ▸ le_sup_right))
  let K : Subgroup G := K₀.map H_i.subtype
  have hK_Hi : K ≤ H_i := Subgroup.map_subtype_le K₀
  have hKN2 : K ⊔ N_2 = H_i := by
    have hm := congrArg (Subgroup.map H_i.subtype) hsup_K₀
    rwa [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hN2_Hi, Subgroup.map_top,
      Subgroup.range_subtype] at hm
  have hK₀_idx : K₀.index = 2 := by
    have hperm : K₀.ArePermutable (N_2.subgroupOf H_i) :=
      Subgroup.ArePermutable.of_normal_left _
    have hmul := hperm.sup_card_mul_inf_card
    rw [hsup_K₀, Subgroup.card_top, ← K₀.card_mul_index] at hmul
    have hdvd_sub : K₀.index ∣ Nat.card ↥(N_2.subgroupOf H_i) :=
      ⟨Nat.card ↥(K₀ ⊓ N_2.subgroupOf H_i),
        (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := K₀)) (by linarith)).symm⟩
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hN2_Hi).toEquiv] at hdvd_sub
    obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp (hPG_2.to_le inf_le_right)
    rw [hm] at hdvd_sub
    exact (Nat.prime_dvd_prime_iff_eq hK₀_prime Nat.prime_two).mp
      (hK₀_prime.dvd_of_dvd_pow hdvd_sub)
  have hK_rel : K.relIndex H_i = 2 := by
    change (K.subgroupOf H_i).index = 2
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H_i.subtype_injective]
    exact hK₀_idx
  obtain ⟨S₀, hS₀, hS₀_cp⟩ := hSyl i hi H_i hHi_mem hHi_hall hHi_ncyc K₀ hK₀_coat
  have hS₀_pi : IsPiNumber (σ i) S₀.index :=
    (forall_mem_areCPermutable_iff_isPiNumber_index hσ hG hℋ hS₀).mp hS₀_cp
  have hS₀_idx : S₀.index = 2 :=
    (sylowizer_index_eq_of_prime_relIndex hK_Hi hHi_hall hS₀ hS₀_pi
      (hK_rel ▸ Nat.prime_two)).trans hK_rel
  have hcop : S₀.index.Coprime H_i.index :=
    IsPiNumber.coprime_of_disjoint disjoint_compl_right hS₀_pi hHi_hall.isPiNumber_compl_index
  have hS₀Hi_top : S₀ ⊔ H_i = ⊤ := by
    rw [eq_top_iff]
    intro g _
    have hmem : g ∈ (S₀ : Set G) * (H_i : Set G) :=
      Subgroup.mul_eq_univ_of_coprime_index hcop ▸ Set.mem_univ g
    obtain ⟨s, hs, h, hh, rfl⟩ := Set.mem_mul.mp hmem
    exact (S₀ ⊔ H_i).mul_mem (Subgroup.mem_sup_left hs) (Subgroup.mem_sup_right hh)
  have hS₀N_top : S₀ ⊔ N = ⊤ := eq_top_iff.mpr <| by
    rw [← hS₀Hi_top, ← hKN2, sup_le_iff]
    exact ⟨le_sup_left, sup_le (hS₀.le.trans le_sup_left) (inf_le_left.trans le_sup_right)⟩
  have : S₀.Normal := Subgroup.normal_of_index_eq_two hS₀_idx
  have hNS₀_rel : (N ⊓ S₀).relIndex N = 2 := by
    rw [inf_comm, ← relIndex_sup_eq_inf_relIndex_of_normal S₀ N, hS₀N_top,
      Subgroup.relIndex_top_right]
    exact hS₀_idx
  have hNS₀_ne : N ⊓ S₀ ≠ N := fun heq ↦ by
    rw [heq, Subgroup.relIndex_self] at hNS₀_rel; omega
  have hNS₀_bot : N ⊓ S₀ = ⊥ :=
    (hN_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal N S₀) inf_le_left).resolve_right hNS₀_ne
  have hcardN : Nat.card N = 2 := by
    rw [← card_mul_relIndex_of_le (inf_le_left : N ⊓ S₀ ≤ N), hNS₀_rel, hNS₀_bot,
      Subgroup.card_bot, one_mul]
  have : IsCyclic N := isCyclic_of_prime_card hcardN
  exact hnsolv inferInstance

private lemma isSupersolvable_of_frattini_eq_bot_of_isMinimalNormal_solvable
    {ι : Type*} {G : Type u} [Group G] [Finite G] {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ sigmaIndices σ G, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) → ¬ IsCyclic H →
      ∀ M : Subgroup H, IsCoatom M →
        ∃ S : Subgroup G, (M.map H.subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K)
    (hΦ_bot : frattini G = ⊥) {N : Subgroup G} [N.Normal]
    (hN_min : PaperLib.Subgroup.IsMinimalNormal N)
    [Group.IsSolvable N] [Group.IsSupersolvable (G ⧸ N)] :
    Group.IsSupersolvable G := by
  have : Group.IsSolvable G := Group.isSolvable_of_subgroup_quotient N
  obtain ⟨hN_comm, q, hq, hNq, -⟩ := hN_min.exists_prime_isPGroup_exponent_of_isSolvable
  have : Fact q.Prime := ⟨hq⟩
  have : IsMulCommutative N := hN_comm
  obtain ⟨d, hcardN_qd⟩ := IsPGroup.iff_card.mp hNq
  have hd0 : d ≠ 0 := fun h0 ↦
    (N.one_lt_card_iff_ne_bot.mpr hN_min.ne_bot).ne' (by rw [hcardN_qd, h0, pow_zero])
  have hqN : q ∣ Nat.card N := hcardN_qd ▸ dvd_pow_self q hd0
  obtain ⟨j, hqj⟩ := hσ.exists_mem hq
  have hj : j ∈ sigmaIndices σ G :=
    mem_sigmaIndices_iff.mpr ⟨q, hq, hqN.trans N.card_subgroup_dvd_card, hqj⟩
  obtain ⟨H_j, ⟨hHj_mem, hHj_hall⟩, -⟩ := (Subgroup.isCompleteHallSigmaSet_iff.mp hℋ).1 j hj
  have : Group.IsNilpotent H_j := hNil H_j hHj_mem
  have hN_pi : IsPiGroup (σ j) N :=
    (isPiGroup_singleton_iff_isPGroup.mpr hNq).mono (Set.singleton_subset_iff.mpr hqj)
  have hN_le_Hj : N ≤ H_j :=
    (Subgroup.le_piCore_of_isPiGroup hN_pi).trans
      ((hG.satisfiesPiSylow j).normalCore_eq_piCore hHj_hall ▸ H_j.normalCore_le)
  by_cases hHj_cyc : IsCyclic H_j
  · have hCycN : IsCyclic N := Subgroup.isCyclic_of_le hN_le_Hj
    have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
      (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCycN
    exact Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)
  have hnot_le_Φ : ¬ N ≤ frattini G := fun hle ↦ hN_min.ne_bot (le_bot_iff.mp (hΦ_bot ▸ hle))
  obtain ⟨T, -, hcomp⟩ :=
    (PaperLib.Subgroup.IsMinimalNormal.exists_isCoatom_and_isComplement'_iff_not_le_frattini
      hN_min).mpr hnot_le_Φ
  obtain ⟨T₀, hT₀⟩ := (isSigmaFullOfSylowType_iff.mp hG j T).exists_isHallPiSubgroup
  let U : Subgroup G := T₀.map T.subtype
  have hU_T : U ≤ T := Subgroup.map_subtype_le T₀
  have hUN_bot : U ⊓ N = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right N hU_T).trans
      (inf_comm T N ▸ (disjoint_iff.mp hcomp.disjoint).le))
  have hcard_U : Nat.card U = Nat.card T₀ :=
    Nat.card_congr (T₀.equivMapOfInjective T.subtype T.subtype_injective).symm.toEquiv
  have hcard_UN : Nat.card ↥(U ⊔ N) = Nat.card U * Nat.card N := by
    have hm := (Subgroup.ArePermutable.of_normal_right U (K := N)).sup_card_mul_inf_card
    rwa [hUN_bot, Subgroup.card_bot, mul_one] at hm
  have hUN_pi : IsPiGroup (σ j) ↥(U ⊔ N) :=
    isPiGroup_iff_isPiNumber_card.mpr <| hcard_UN ▸
      (hcard_U ▸ hT₀.isPiNumber_card).mul (isPiGroup_iff_isPiNumber_card.mp hN_pi)
  have hUN_idx : (U ⊔ N).index = T₀.index := by
    have hmul : (Nat.card U * Nat.card N) * (U ⊔ N).index =
        (Nat.card U * Nat.card N) * T₀.index := by
      calc (Nat.card U * Nat.card N) * (U ⊔ N).index
          = Nat.card ↥(U ⊔ N) * (U ⊔ N).index := by rw [← hcard_UN]
        _ = Nat.card G := (U ⊔ N).card_mul_index
        _ = Nat.card T * T.index := T.card_mul_index.symm
        _ = (Nat.card T₀ * T₀.index) * Nat.card N := by
              rw [← T₀.card_mul_index, hcomp.index_eq_card]
        _ = (Nat.card U * Nat.card N) * T₀.index := by rw [hcard_U]; ac_rfl
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.mul_pos (Nat.card_pos (α := U)) (Nat.card_pos (α := N))) hmul
  have hUN_hall : (U ⊔ N).IsHallPiSubgroup (σ j) :=
    Subgroup.isHallPiSubgroup_iff_of_finite.mpr
      ⟨hUN_pi, fun p hp hpj hdvd ↦ by
        rw [hUN_idx] at hdvd
        exact hT₀.not_dvd_index hp hpj hdvd⟩
  obtain ⟨g, hg⟩ := (hG.satisfiesPiSylow j).exists_conj_eq hUN_hall hHj_hall
  let T_sj : Subgroup G := MulAut.conj g • U
  have hconjN : MulAut.conj g • N = N := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change g⁻¹ * x * g ∈ N ↔ x ∈ N
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa [mul_assoc] using ‹N.Normal›.conj_mem x hx g⁻¹⟩
    simpa [mul_assoc] using ‹N.Normal›.conj_mem (g⁻¹ * x * g) hx g
  have hTsj_sup : T_sj ⊔ N = H_j := by
    have hmap_sup : MulAut.conj g • (U ⊔ N) = (MulAut.conj g • U) ⊔ (MulAut.conj g • N) :=
      Subgroup.map_sup U N (MulAut.conj g).toMonoidHom
    rw [← hg, hmap_sup, hconjN]
  have hTsj_inf : T_sj ⊓ N = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxT : x ∈ MulAut.conj g • U := hx.1
    have hxN : x ∈ N := hx.2
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hxT
    have hxN' : MulAut.conj g⁻¹ x ∈ N := by
      simpa [MulAut.conj_apply, mul_assoc] using ‹N.Normal›.conj_mem x hxN g⁻¹
    have h1 : MulAut.conj g⁻¹ x = 1 :=
      Subgroup.mem_bot.mp (hUN_bot ▸ ⟨by simpa using hxT, hxN'⟩)
    exact Subgroup.mem_bot.mpr ((MulAut.conj g⁻¹).injective (h1.trans (map_one _).symm))
  have hTsj_ne_top : T_sj.subgroupOf H_j ≠ ⊤ := fun htop ↦ hN_min.ne_bot <| by
    have hHj_le : H_j ≤ T_sj := Subgroup.subgroupOf_eq_top.mp htop
    exact le_bot_iff.mp (hTsj_inf ▸ le_inf (hN_le_Hj.trans hHj_le) le_rfl)
  obtain ⟨Q₀, hQ₀_coat, hTsj_le_Q₀⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (T_sj.subgroupOf H_j)).resolve_left hTsj_ne_top
  have hQ₀_prime : Q₀.index.Prime :=
    (Group.IsNilpotent.normal_and_prime_index_of_isCoatom hQ₀_coat).2
  let Q : Subgroup G := Q₀.map H_j.subtype
  have hQ_Hj : Q ≤ H_j := Subgroup.map_subtype_le Q₀
  have hTsj_Q : T_sj ≤ Q := by
    have hm := Subgroup.map_mono (f := H_j.subtype) hTsj_le_Q₀
    rwa [Subgroup.map_subgroupOf_eq_of_le (le_sup_left.trans hTsj_sup.le)] at hm
  have hQN_eq : Q ⊔ N = H_j :=
    le_antisymm (sup_le hQ_Hj hN_le_Hj) (hTsj_sup ▸ sup_le_sup_right hTsj_Q N)
  have hQ_rel : Q.relIndex H_j = q := by
    have hQ_idx_eq : Q.relIndex H_j = Q₀.index := by
      change (Q.subgroupOf H_j).index = Q₀.index
      rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H_j.subtype_injective]
    have hm := (Subgroup.ArePermutable.of_normal_right Q (K := N)).sup_card_mul_inf_card
    rw [hQN_eq, ← card_mul_relIndex_of_le hQ_Hj] at hm
    have hdvd_N : Q.relIndex H_j ∣ Nat.card N :=
      ⟨Nat.card ↥(Q ⊓ N),
        (Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q)) (by linarith)).symm⟩
    rw [hcardN_qd] at hdvd_N
    have hprime_rel : (Q.relIndex H_j).Prime := hQ_idx_eq ▸ hQ₀_prime
    exact (Nat.prime_dvd_prime_iff_eq hprime_rel hq).mp (hprime_rel.dvd_of_dvd_pow hdvd_N)
  obtain ⟨Y, hY, hY_cp⟩ := hSyl j hj H_j hHj_mem hHj_hall hHj_cyc Q₀ hQ₀_coat
  have hY_pi : IsPiNumber (σ j) Y.index :=
    (forall_mem_areCPermutable_iff_isPiNumber_index hσ hG hℋ hY).mp hY_cp
  have hY_idx : Y.index = q :=
    (sylowizer_index_eq_of_prime_relIndex hQ_Hj hHj_hall hY hY_pi (hQ_rel ▸ hq)).trans hQ_rel
  have hnot_NY : ¬ N ≤ Y := fun hNY ↦ by
    have hHj_Y : H_j ≤ Y := hQN_eq ▸ sup_le hY.le hNY
    have hQY_compl : IsPiNumber (σ j)ᶜ (Q.relIndex Y) :=
      (Subgroup.isHallPiSubgroup_subgroupOf_iff_finite hY.le hY.isPiGroup).mp hY.isHallPiSubgroup
    have hq_dvd_QY : q ∣ Q.relIndex Y :=
      ⟨H_j.relIndex Y, (hQ_rel ▸ relIndex_mul_relIndex_of_le hQ_Hj hHj_Y).symm⟩
    exact hQY_compl.mem_of_prime_dvd hq hq_dvd_QY hqj
  have hY_coat : IsCoatom Y := Subgroup.isCoatom_of_index_prime (hY_idx.symm ▸ hq)
  have hNY_top : N ⊔ Y = ⊤ :=
    hY_coat.2 (N ⊔ Y) (lt_of_le_of_ne le_sup_right fun h ↦ hnot_NY (le_sup_left.trans h.symm.le))
  have hNY_norm : (N ⊓ Y).Normal :=
    PaperLib.Subgroup.normal_inf_of_normal_comm_of_sup_eq_top hNY_top
  have hNY_bot : N ⊓ Y = ⊥ :=
    (hN_min.eq_bot_or_eq_self hNY_norm inf_le_left).resolve_right
      fun h ↦ hnot_NY (inf_eq_left.mp h)
  have hYN_rel : (Y ⊓ N).relIndex N = q := by
    rw [← relIndex_sup_eq_inf_relIndex_of_normal Y N, sup_comm, hNY_top,
      Subgroup.relIndex_top_right]
    exact hY_idx
  have hcardN_q : Nat.card N = q := by
    rw [← card_mul_relIndex_of_le (inf_le_right : Y ⊓ N ≤ N), hYN_rel, inf_comm, hNY_bot,
      Subgroup.card_bot, one_mul]
  have hCycN : IsCyclic N := isCyclic_of_prime_card hcardN_q
  have : IsCyclic ↥(QuotientGroup.mk' N).ker :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' N)).isCyclic.mpr hCycN
  exact Group.IsSupersolvable.of_isCyclic_ker (f := QuotientGroup.mk' N)

end Helpers

/-! ### 1. Supersolubility from $c$-permutable $\sigma_i$-sylowizers -/

/-- Let $G$ be a finite $\sigma$-full group of Sylow type for a prime partition $\sigma$, and let
$\mathcal{H}$ be a complete Hall $\sigma$-set of $G$ whose members are all nilpotent. If for every
$i \in \mathrm{sigmaIndices}\;\sigma\;G$, every maximal subgroup of any non-cyclic Hall
$\sigma(i)$-subgroup $H \in \mathcal{H}$ has a $\sigma(i)$-sylowizer in $G$ that is conditionally
permutable ($c$-permutable) with every member of $\mathcal{H}$, then $G$ is supersolvable. -/
theorem isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable
    {ι : Type*} {G : Type u} [Group G] [Finite G] {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : Subgroup.IsCompleteHallSigmaSet σ ℋ)
    (hNil : ∀ H ∈ ℋ, Group.IsNilpotent H)
    (hSyl : ∀ i ∈ sigmaIndices σ G, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) → ¬ IsCyclic H →
      ∀ M : Subgroup H, IsCoatom M →
        ∃ S : Subgroup G, (M.map H.subtype).IsPiSylowizer (σ i) S ∧
          ∀ K ∈ ℋ, S.AreCPermutable K) :
    Group.IsSupersolvable G := by
  suffices ∀ (n : ℕ) (K : Type u) [Group K] [Finite K], Nat.card K = n →
      Group.IsSigmaFullOfSylowType σ K →
      ∀ {ℋ : Set (Subgroup K)}, Subgroup.IsCompleteHallSigmaSet σ ℋ →
        (∀ H ∈ ℋ, Group.IsNilpotent H) →
        (∀ i ∈ sigmaIndices σ K, ∀ H ∈ ℋ, H.IsHallPiSubgroup (σ i) → ¬ IsCyclic H →
          ∀ M : Subgroup H, IsCoatom M →
            ∃ S : Subgroup K, (M.map H.subtype).IsPiSylowizer (σ i) S ∧
              ∀ L ∈ ℋ, S.AreCPermutable L) →
        Group.IsSupersolvable K from
    this (Nat.card G) G rfl hG hℋ hNil hSyl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro K _ _ hn hK ℋK hℋK hNilK hSylK
    by_cases hsub : Subsingleton K
    · infer_instance
    have : Nontrivial K := not_subsingleton_iff_nontrivial.mp hsub
    have hquot : ∀ (N : Subgroup K) [N.Normal], N ≠ ⊥ → Group.IsSupersolvable (K ⧸ N) :=
      fun N _ hN_ne ↦ by
        have hlt : Nat.card (K ⧸ N) < n := by
          rw [← hn, Subgroup.card_eq_card_quotient_mul_card_subgroup N]
          exact lt_mul_of_one_lt_right Nat.card_pos ((Subgroup.one_lt_card_iff_ne_bot N).mpr hN_ne)
        obtain ⟨hKQ, hℋQ, hNilQ, hSylQ⟩ :=
          quotient_satisfies_hypotheses hσ hK hℋK hNilK hSylK N
        exact ih (Nat.card (K ⧸ N)) hlt (K ⧸ N) rfl hKQ hℋQ hNilQ hSylQ
    by_cases hΦ_ne : frattini K ≠ ⊥
    · exact Group.isSupersolvable_of_isSupersolvable_quotient_frattini (hquot (frattini K) hΦ_ne)
    push Not at hΦ_ne
    have htop_ns_ne : (⊤ : PaperLib.NormalSubgroup K) ≠ ⊥ := fun hbt ↦
      top_ne_bot (congrArg PaperLib.NormalSubgroup.toSubgroup hbt : (⊤ : Subgroup K) = ⊥)
    obtain ⟨A, hA_atom, -⟩ :=
      (IsAtomic.eq_bot_or_exists_atom_le (⊤ : PaperLib.NormalSubgroup K)).resolve_left htop_ns_ne
    let N : Subgroup K := A.toSubgroup
    have hN_min : PaperLib.Subgroup.IsMinimalNormal N :=
      (PaperLib.NormalSubgroup.isAtom_iff A).mp hA_atom
    have : N.Normal := hN_min.normal
    have : Group.IsSolvable N := isSolvable_of_isMinimalNormal hσ hK hℋK hNilK hSylK hN_min
    have : Group.IsSupersolvable (K ⧸ N) := hquot N hN_min.ne_bot
    exact isSupersolvable_of_frattini_eq_bot_of_isMinimalNormal_solvable
      hσ hK hℋK hNilK hSylK hΦ_ne hN_min

/-- Finite-tuple complete Hall $\sigma$-set corollary: if $G$ is a finite $\sigma$-full group of
Sylow type for a prime partition $\sigma$, `Set.range H` is a complete Hall $\sigma$-set of $G$
where each $H_r$ ($r : \mathrm{Fin}\;t$) is a nilpotent $\sigma(\mathrm{idx}\;r)$-subgroup, and
for every $r$ with $\mathrm{idx}\;r \in \mathrm{sigmaIndices}\;\sigma\;G$ and $H_r$ non-cyclic,
every maximal subgroup of $H_r$ admits a $\sigma(\mathrm{idx}\;r)$-sylowizer in $G$ that is
$c$-permutable with every $H_s$, then $G$ is supersolvable. -/
theorem isSupersolvable_of_isCompleteHallSigmaSet_range
    {ι : Type*} {G : Type u} [Group G] [Finite G] {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ)
    (hG : Group.IsSigmaFullOfSylowType σ G)
    {t : ℕ} {idx : Fin t → ι} {H : Fin t → Subgroup G}
    (hℋ : Subgroup.IsCompleteHallSigmaSet σ (Set.range H))
    (hPi : ∀ r : Fin t, IsPiGroup (σ (idx r)) (H r))
    (hNil : ∀ r : Fin t, Group.IsNilpotent (H r))
    (hSyl : ∀ r : Fin t, idx r ∈ sigmaIndices σ G → ¬ IsCyclic (H r) →
      ∀ M : Subgroup (H r), IsCoatom M →
        ∃ S : Subgroup G, (M.map (H r).subtype).IsPiSylowizer (σ (idx r)) S ∧
          ∀ s : Fin t, S.AreCPermutable (H s)) :
    Group.IsSupersolvable G := by
  refine isSupersolvable_of_isCoatom_exists_isPiSylowizer_areCPermutable hσ hG hℋ ?_ ?_
  · rintro _ ⟨r, rfl⟩
    exact hNil r
  · rintro i hi _ ⟨r, rfl⟩ hHr_hall hHr_ncyc M hM
    have h1 : 1 < Nat.card (H r) :=
      (H r).one_lt_card_iff_ne_bot.mpr (hHr_hall.ne_bot_of_mem_sigmaIndices hi)
    let p := (Nat.card (H r)).minFac
    have hp : p.Prime := Nat.minFac_prime h1.ne'
    have hdvd : p ∣ Nat.card (H r) := Nat.minFac_dvd (Nat.card (H r))
    have hidx_eq : idx r = i := hσ.eq_of_mem
      ((isPiGroup_iff_prime_dvd_card.mp (hPi r)) p hp hdvd)
      ((isPiGroup_iff_prime_dvd_card.mp hHr_hall.isPiGroup) p hp hdvd)
    obtain ⟨S, hS, hScp⟩ := hSyl r (hidx_eq.symm ▸ hi) hHr_ncyc M hM
    refine ⟨S, hidx_eq ▸ hS, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact hScp s

end Papers.arxiv_2301_02337
