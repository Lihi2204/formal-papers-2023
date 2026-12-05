module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhenya Liu and Wenbin Guo, "The permutability of $\sigma_i$-sylowizers of some
$\sigma_i$-subgroups in finite groups", arXiv:2301.02337 (v1), https://arxiv.org/abs/2301.02337v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Finite.Sylowizer

import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Preliminary Lemmas on $\pi$-Sylowizers and $\sigma_i$-Sylowizers

This module formalizes Section 2 (*Preliminaries*, Lemmas 2.1–2.4) of Zhenya Liu and Wenbin Guo,
*"The permutability of $\sigma_i$-sylowizers of some $\sigma_i$-subgroups in finite groups"*,
`arXiv:2301.02337v1`:

1. **Extension of sylowizers from intermediate subgroups**
   (`Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq`,
   `Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq_of_le`) and restriction of $\pi$-index
   sylowizers to subgroups
   (`Papers.arxiv_2301_02337.isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index`,
   `Papers.arxiv_2301_02337.isPiSylowizer_inf_subgroupOf_of_isPiNumber_relIndex`,
   `Papers.arxiv_2301_02337.isPiSylowizer_inf_normal_of_isPiNumber_index`).
2. **Quotient correspondence for sylowizers**
   (`Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_map_quotient`,
   `Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_sup_map_quotient`,
   `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff`,
   `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff_map`).
3. **$\sigma$-permutable $\sigma_i$-sylowizers and the $\sigma_i$-residual**
   (`Papers.arxiv_2301_02337.piResidual_le_of_isSigmaPermutable`,
   `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_piResidual_le`,
   `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_isSigmaPermutable`).
4. **Index characterization of $c$-permutability with Hall $\sigma_j$-subgroups**
   (`Papers.arxiv_2301_02337.forall_areCPermutable_iff_isPiNumber_index`,
   `Papers.arxiv_2301_02337.forall_mem_areCPermutable_iff_isPiNumber_index`).
5. **Concrete `[Nontrivial]` sanity witness** on $\mathrm{Sym}(3)$ (`Equiv.Perm (Fin 3)`) with
   `Group.evenOddPrimePartition`
   (`Papers.arxiv_2301_02337.isPiSylowizer_preliminaries_perm_fin_three`).

## Main declarations

- `Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq`,
  `Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq_of_le`,
  `Papers.arxiv_2301_02337.isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index`,
  `Papers.arxiv_2301_02337.isPiSylowizer_inf_subgroupOf_of_isPiNumber_relIndex`,
  `Papers.arxiv_2301_02337.isPiSylowizer_inf_normal_of_isPiNumber_index`.
- `Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_map_quotient`,
  `Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_sup_map_quotient`,
  `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff`,
  `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff_map`.
- `Papers.arxiv_2301_02337.piResidual_le_of_isSigmaPermutable`,
  `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_piResidual_le`,
  `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_isSigmaPermutable`.
- `Papers.arxiv_2301_02337.forall_areCPermutable_iff_isPiNumber_index`,
  `Papers.arxiv_2301_02337.forall_mem_areCPermutable_iff_isPiNumber_index`.
- `Papers.arxiv_2301_02337.isPiSylowizer_preliminaries_perm_fin_three`.

## Source correspondence

- `main.tex` (`arXiv:2301.02337v1`, Section 2, lines 115–183):
  - **Lemma 2.1** (lines 115–126): `Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq` and
    `Papers.arxiv_2301_02337.exists_isPiSylowizer_inf_eq_of_le` (generalized from
    $\sigma_i \in \sigma(G)$ to an arbitrary set $\pi \subseteq \mathbb{N}$).
  - **Lemma 2.2** (lines 130–152):
    `Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_map_quotient`,
    `Papers.arxiv_2301_02337.isPiSylowizer_iff_le_and_sup_map_quotient`,
    `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff`, and
    `Papers.arxiv_2301_02337.isPiSylowizer_comap_quotient_iff_map` (generalized to arbitrary
    $\pi \subseteq \mathbb{N}$, making explicit the containment $N \le S$ implicit in the
    quotient-subgroup notation $S / N \le G / N$).
  - **Lemma 2.3** (lines 155–167):
    `Papers.arxiv_2301_02337.piResidual_le_of_isSigmaPermutable`,
    `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_piResidual_le`, and
    `Papers.arxiv_2301_02337.eq_sup_piResidual_and_unique_of_isSigmaPermutable` (omitting
    redundant $\sigma$-fullness and active-index hypotheses since `Subgroup.IsSigmaPermutable`
    already implies `Group.IsSigmaFull`).
  - **Lemma 2.4** (lines 169–182):
    `Papers.arxiv_2301_02337.forall_areCPermutable_iff_isPiNumber_index` and the complete Hall
    $\sigma$-set form `Papers.arxiv_2301_02337.forall_mem_areCPermutable_iff_isPiNumber_index`
    (generalized to arbitrary index $i \in \iota$ without requiring
    $i \in \mathrm{Group.sigmaIndices}\;\sigma\;G$).

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2301_02337

open Group Subgroup
open Nat (IsPiNumber)

/-! ### Helper arithmetic and quotient lemmas -/

section Helpers

variable {G : Type*} [Group G]

private lemma card_mul_relIndex_of_le {A B : Subgroup G} (h : A ≤ B) :
    Nat.card A * A.relIndex B = Nat.card B := by
  rw [← Nat.card_congr (subgroupOfEquivOfLe h).toEquiv]
  exact (A.subgroupOf B).card_mul_index

private lemma relIndex_mul_relIndex_of_le [Finite G] {A B C : Subgroup G}
    (hAB : A ≤ B) (hBC : B ≤ C) : A.relIndex B * B.relIndex C = A.relIndex C := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := A))
  rw [← mul_assoc, card_mul_relIndex_of_le hAB, card_mul_relIndex_of_le hBC,
    card_mul_relIndex_of_le (hAB.trans hBC)]

private lemma eq_of_le_of_relIndex_eq_one [Finite G] {A B : Subgroup G}
    (hAB : A ≤ B) (h1 : A.relIndex B = 1) : B = A := by
  have hcard : Nat.card A = Nat.card B := by
    have hm := card_mul_relIndex_of_le hAB
    rwa [h1, mul_one] at hm
  exact (eq_of_le_of_card_ge hAB hcard.ge).symm

private lemma sup_normal_relIndex_dvd [Finite G] {R S : Subgroup G} (N : Subgroup G) [N.Normal]
    (hRS : R ≤ S) : (R ⊔ N).relIndex (S ⊔ N) ∣ R.relIndex S := by
  have hSN := (ArePermutable.of_normal_right S (K := N)).sup_card_mul_inf_card
  have hRN := (ArePermutable.of_normal_right R (K := N)).sup_card_mul_inf_card
  have hle_sup : R ⊔ N ≤ S ⊔ N := sup_le_sup_right hRS N
  have hle_inf : R ⊓ N ≤ S ⊓ N := inf_le_inf_right N hRS
  have hmul : (Nat.card R * Nat.card N) *
      ((R ⊔ N).relIndex (S ⊔ N) * (R ⊓ N).relIndex (S ⊓ N)) =
      (Nat.card R * Nat.card N) * R.relIndex S := by
    calc (Nat.card R * Nat.card N) * ((R ⊔ N).relIndex (S ⊔ N) * (R ⊓ N).relIndex (S ⊓ N))
        = (Nat.card ↥(R ⊔ N) * Nat.card ↥(R ⊓ N)) *
            ((R ⊔ N).relIndex (S ⊔ N) * (R ⊓ N).relIndex (S ⊓ N)) := by rw [hRN]
      _ = (Nat.card ↥(R ⊔ N) * (R ⊔ N).relIndex (S ⊔ N)) *
            (Nat.card ↥(R ⊓ N) * (R ⊓ N).relIndex (S ⊓ N)) := by ac_rfl
      _ = Nat.card ↥(S ⊔ N) * Nat.card ↥(S ⊓ N) := by
            rw [card_mul_relIndex_of_le hle_sup, card_mul_relIndex_of_le hle_inf]
      _ = Nat.card S * Nat.card N := hSN
      _ = (Nat.card R * R.relIndex S) * Nat.card N := by rw [card_mul_relIndex_of_le hRS]
      _ = (Nat.card R * Nat.card N) * R.relIndex S := by ac_rfl
  have hpos : 0 < Nat.card R * Nat.card N := Nat.mul_pos Nat.card_pos Nat.card_pos
  exact ⟨(R ⊓ N).relIndex (S ⊓ N), (Nat.eq_of_mul_eq_mul_left hpos hmul).symm⟩

private lemma sup_normal_map_mk'_eq (R N : Subgroup G) [N.Normal] :
    (R ⊔ N).map (QuotientGroup.mk' N) = R.map (QuotientGroup.mk' N) := by
  have hN : N.map (QuotientGroup.mk' N) = ⊥ := eq_bot_iff.mpr <| map_le_iff_le_comap.mpr
    fun x hx ↦ mem_comap.mpr (mem_bot.mpr ((QuotientGroup.eq_one_iff x).mpr hx))
  rw [Subgroup.map_sup, hN, sup_bot_eq]

private lemma relIndex_eq_of_arePermutable [Finite G] {S Q : Subgroup G}
    (hperm : S.ArePermutable Q) : S.relIndex (S ⊔ Q) = (S ⊓ Q).relIndex Q := by
  have hmul : Nat.card S * S.relIndex (S ⊔ Q) * Nat.card ↥(S ⊓ Q) =
      Nat.card S * (Nat.card ↥(S ⊓ Q) * (S ⊓ Q).relIndex Q) := by
    rw [card_mul_relIndex_of_le le_sup_left, card_mul_relIndex_of_le inf_le_right,
      hperm.sup_card_mul_inf_card]
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.mul_pos (Nat.card_pos (α := S)) (Nat.card_pos (α := ↥(S ⊓ Q))))
  calc (Nat.card S * Nat.card ↥(S ⊓ Q)) * S.relIndex (S ⊔ Q)
      = Nat.card S * S.relIndex (S ⊔ Q) * Nat.card ↥(S ⊓ Q) := by ac_rfl
    _ = Nat.card S * (Nat.card ↥(S ⊓ Q) * (S ⊓ Q).relIndex Q) := hmul
    _ = (Nat.card S * Nat.card ↥(S ⊓ Q)) * (S ⊓ Q).relIndex Q := by ac_rfl

private lemma le_of_isPiSylowizer_of_arePermutable_of_disjoint [Finite G] {π₁ π₂ : Set ℕ}
    (hdisj : Disjoint π₁ π₂) {R S Q : Subgroup G} (hS : R.IsPiSylowizer π₁ S)
    (hQ : IsPiGroup π₂ Q) (hperm : S.ArePermutable Q) : Q ≤ S := by
  have hrel_eq : S.relIndex (S ⊔ Q) = (S ⊓ Q).relIndex Q := relIndex_eq_of_arePermutable hperm
  have hdvdQ : S.relIndex (S ⊔ Q) ∣ Nat.card Q :=
    hrel_eq ▸ ((S ⊓ Q).subgroupOf Q).index_dvd_card
  have hSQ_pi₂ : IsPiNumber π₂ (S.relIndex (S ⊔ Q)) :=
    (isPiGroup_iff_isPiNumber_card.mp hQ).of_dvd hdvdQ
  have hSQ_compl : IsPiNumber π₁ᶜ (S.relIndex (S ⊔ Q)) :=
    hSQ_pi₂.mono (Disjoint.subset_compl_left hdisj)
  have hRS_compl : IsPiNumber π₁ᶜ (R.relIndex S) :=
    (isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp hS.isHallPiSubgroup
  have hRSQ_compl : IsPiNumber π₁ᶜ (R.relIndex (S ⊔ Q)) := by
    rw [← relIndex_mul_relIndex_of_le hS.le le_sup_left]
    exact hRS_compl.mul hSQ_compl
  have hHall : (R.subgroupOf (S ⊔ Q)).IsHallPiSubgroup π₁ :=
    (isHallPiSubgroup_subgroupOf_iff_finite (hS.le.trans le_sup_left) hS.isPiGroup).mpr hRSQ_compl
  exact le_sup_right.trans (hS.eq_of_le le_sup_left hHall).le

private lemma le_normalCore_of_forall_conj_le {K S : Subgroup G}
    (h : ∀ x : G, MulAut.conj x • K ≤ S) : K ≤ S.normalCore := by
  let M : Subgroup G := ⨆ x : G, MulAut.conj x • K
  have hM_norm : M.Normal := ⟨fun y hy g ↦ by
    have hmap : M.map (MulAut.conj g).toMonoidHom ≤ M := map_le_iff_le_comap.mpr
      (iSup_le fun x ↦ map_le_iff_le_comap.mp (le_iSup_of_le (g * x) (by
        change MulAut.conj g • (MulAut.conj x • K) ≤ MulAut.conj (g * x) • K
        rw [← mul_smul, map_mul])))
    exact hmap (mem_map_of_mem (MulAut.conj g).toMonoidHom hy)⟩
  have hKM : K ≤ M := by simpa using le_iSup (fun x : G ↦ MulAut.conj x • K) 1
  exact hKM.trans (normal_le_normalCore.mpr (iSup_le h))

private lemma areCPermutable_conj_right_iff {H K : Subgroup G} (g : G) :
    H.AreCPermutable (MulAut.conj g • K) ↔ H.AreCPermutable K := by
  rw [areCPermutable_iff, areCPermutable_iff]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x * g, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨x * g⁻¹, ?_⟩⟩
  · rwa [map_mul, mul_smul]
  · rwa [← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

end Helpers

/-! ### 1. Extension and restriction of $\pi$-sylowizers -/

section Subgroups

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G]

/-- If $H \le K \le G$ in a finite group $G$ and $T \le K$ is a $\pi$-sylowizer of `H.subgroupOf K`
in $K$, then there exists a $\pi$-sylowizer $S$ of $H$ in $G$ such that `(S ⊓ K).subgroupOf K = T`
and `T.map K.subtype = S ⊓ K`. -/
theorem exists_isPiSylowizer_inf_eq {H K : Subgroup G} {T : Subgroup K} (hHK : H ≤ K)
    (hT : (H.subgroupOf K).IsPiSylowizer π T) :
    ∃ S : Subgroup G, H.IsPiSylowizer π S ∧ (S ⊓ K).subgroupOf K = T ∧
      T.map K.subtype = S ⊓ K := by
  let T₀ : Subgroup G := T.map K.subtype
  have hHT₀ : H ≤ T₀ := fun x hx ↦ ⟨⟨x, hHK hx⟩, hT.le hx, rfl⟩
  let e : T ≃* T₀ := T.equivMapOfInjective K.subtype K.subtype_injective
  have hmap_eq : ((H.subgroupOf K).subgroupOf T).map e.toMonoidHom = H.subgroupOf T₀ := by
    ext y
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ hz, fun hy ↦ ⟨e.symm y, by
      have hval : ((e.symm y : T) : G) = (y : G) :=
        congrArg Subtype.val (e.apply_symm_apply y)
      change ((e.symm y : T) : G) ∈ H
      rwa [hval], e.apply_symm_apply y⟩⟩
  have hHall_T₀ : (H.subgroupOf T₀).IsHallPiSubgroup π :=
    hmap_eq ▸ hT.isHallPiSubgroup.map_mulEquiv e
  obtain ⟨S, hT₀S, hS⟩ := exists_isPiSylowizer_ge hHT₀ hHall_T₀
  let U : Subgroup K := (S ⊓ K).subgroupOf K
  have hTU : T ≤ U := fun z hz ↦ ⟨hT₀S ⟨z, hz, rfl⟩, z.2⟩
  have hHSK : H ≤ S ⊓ K := le_inf hS.le hHK
  have hHall_SK : (H.subgroupOf (S ⊓ K)).IsHallPiSubgroup π := by
    have hRS_idx : IsPiNumber πᶜ (H.relIndex S) :=
      (isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp hS.isHallPiSubgroup
    have hdvd : H.relIndex (S ⊓ K) ∣ H.relIndex S :=
      ⟨(S ⊓ K).relIndex S, (relIndex_mul_relIndex_of_le hHSK inf_le_left).symm⟩
    exact (isHallPiSubgroup_subgroupOf_iff_finite hHSK hS.isPiGroup).mpr (hRS_idx.of_dvd hdvd)
  let eU : U ≃* ↥(S ⊓ K) := subgroupOfEquivOfLe inf_le_right
  have hmap_U : (H.subgroupOf (S ⊓ K)).map eU.symm.toMonoidHom = (H.subgroupOf K).subgroupOf U := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨(z : G), z.2⟩, hz, rfl⟩⟩
  have hHall_U : ((H.subgroupOf K).subgroupOf U).IsHallPiSubgroup π :=
    hmap_U ▸ hHall_SK.map_mulEquiv eU.symm
  have hUT : U = T := hT.eq_of_le hTU hHall_U
  refine ⟨S, hS, hUT, ?_⟩
  rw [← hUT, subgroupOf_map_subtype, inf_assoc, inf_idem]

/-- Ambient-subgroup form of sylowizer extension: if $H \le K \le G$, $T \le K$, and
`T.subgroupOf K` is a $\pi$-sylowizer of `H.subgroupOf K` in $K$, then there exists a
$\pi$-sylowizer $S$ of $H$ in $G$ such that $S \sqcap K = T$. -/
theorem exists_isPiSylowizer_inf_eq_of_le {H K T : Subgroup G} (hHK : H ≤ K) (hTK : T ≤ K)
    (hT : (H.subgroupOf K).IsPiSylowizer π (T.subgroupOf K)) :
    ∃ S : Subgroup G, H.IsPiSylowizer π S ∧ S ⊓ K = T := by
  obtain ⟨S, hS, -, hmap⟩ := exists_isPiSylowizer_inf_eq hHK hT
  rw [subgroupOf_map_subtype, inf_eq_left.mpr hTK] at hmap
  exact ⟨S, hS, hmap.symm⟩

/-- In a finite group $G$, any subgroup $S \ge R$ containing $R$ as a Hall $\pi$-subgroup whose
index $[G : S]$ is a $\pi$-number is a $\pi$-sylowizer of $R$ in $G$. -/
theorem isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index {R S : Subgroup G} (hRS : R ≤ S)
    (hHall : (R.subgroupOf S).IsHallPiSubgroup π) (hidx : IsPiNumber π S.index) :
    R.IsPiSylowizer π S := by
  have hR_pi : IsPiGroup π R := hHall.isPiGroup.of_equiv (subgroupOfEquivOfLe hRS)
  refine isPiSylowizer_iff.mpr ⟨hRS, hHall, fun T hST hRT ↦ ?_⟩
  have hpi : IsPiNumber π (S.relIndex T) := hidx.of_dvd (relIndex_dvd_index_of_le hST)
  have hRT_compl : IsPiNumber πᶜ (R.relIndex T) :=
    (isHallPiSubgroup_subgroupOf_iff_finite (hRS.trans hST) hR_pi).mp hRT
  have hcompl : IsPiNumber πᶜ (S.relIndex T) := hRT_compl.of_dvd
    ⟨R.relIndex S, ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le hRS hST)).symm⟩
  exact eq_of_le_of_relIndex_eq_one hST
    (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hpi hcompl)

/-- If $S$ is a $\pi$-sylowizer of $R$ in a finite group $G$, $R \le K \le G$, and `S.relIndex K` is
a $\pi$-number, then `(S ⊓ K).subgroupOf K` is a $\pi$-sylowizer of `R.subgroupOf K` in $K$. -/
theorem isPiSylowizer_inf_subgroupOf_of_isPiNumber_relIndex {R S K : Subgroup G}
    (hS : R.IsPiSylowizer π S) (hRK : R ≤ K) (hidx : IsPiNumber π (S.relIndex K)) :
    (R.subgroupOf K).IsPiSylowizer π ((S ⊓ K).subgroupOf K) := by
  have hRSK : R ≤ S ⊓ K := le_inf hS.le hRK
  have hRS_compl : IsPiNumber πᶜ (R.relIndex S) :=
    (isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp hS.isHallPiSubgroup
  have hHall_SK : (R.subgroupOf (S ⊓ K)).IsHallPiSubgroup π :=
    (isHallPiSubgroup_subgroupOf_iff_finite hRSK hS.isPiGroup).mpr <|
      hRS_compl.of_dvd ⟨(S ⊓ K).relIndex S, (relIndex_mul_relIndex_of_le hRSK inf_le_left).symm⟩
  let e : ↥((S ⊓ K).subgroupOf K) ≃* ↥(S ⊓ K) := subgroupOfEquivOfLe inf_le_right
  have hmap : (R.subgroupOf (S ⊓ K)).map e.symm.toMonoidHom =
      (R.subgroupOf K).subgroupOf ((S ⊓ K).subgroupOf K) := by
    ext z
    exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ hw, fun hz ↦ ⟨⟨(z : G), z.2⟩, hz, rfl⟩⟩
  have hidx_eq : ((S ⊓ K).subgroupOf K).index = S.relIndex K := by
    rw [inf_subgroupOf_right]; rfl
  exact isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index
    (fun z hz ↦ ⟨hS.le hz, z.2⟩) (hmap ▸ hHall_SK.map_mulEquiv e.symm) (hidx_eq ▸ hidx)

/-- If $S$ is a $\pi$-sylowizer of $R$ in a finite group $G$ whose index $[G : S]$ is a
$\pi$-number and $E \trianglelefteq G$ contains $R$, then `(S ⊓ E).subgroupOf E` is a
$\pi$-sylowizer of `R.subgroupOf E` in $E$. -/
theorem isPiSylowizer_inf_normal_of_isPiNumber_index {R S E : Subgroup G} [E.Normal]
    (hS : R.IsPiSylowizer π S) (hRE : R ≤ E) (hidx : IsPiNumber π S.index) :
    (R.subgroupOf E).IsPiSylowizer π ((S ⊓ E).subgroupOf E) := by
  have hrel_eq : S.relIndex E = S.relIndex (S ⊔ E) := by
    have hinf : (S ⊓ E).relIndex E = S.relIndex E :=
      congrArg index (inf_subgroupOf_right S E)
    exact hinf.symm.trans (relIndex_eq_of_arePermutable (ArePermutable.of_normal_right S)).symm
  exact isPiSylowizer_inf_subgroupOf_of_isPiNumber_relIndex hS hRE
    (hrel_eq ▸ hidx.of_dvd (relIndex_dvd_index_of_le le_sup_left))

end Subgroups

/-! ### 2. Quotient correspondence for $\pi$-sylowizers -/

section Quotients

variable {π : Set ℕ} {G : Type*} [Group G] [Finite G]

private lemma isHallPiSubgroup_quotient_iff_of_le {R N T : Subgroup G} [N.Normal]
    (hRN : (R.subgroupOf (R ⊔ N)).IsHallPiSubgroup π) (hRT : R ≤ T) (hNT : N ≤ T) :
    (((R ⊔ N).map (QuotientGroup.mk' N)).subgroupOf
      (T.map (QuotientGroup.mk' N))).IsHallPiSubgroup π ↔
      (R.subgroupOf T).IsHallPiSubgroup π := by
  let q := QuotientGroup.mk' N
  have hhq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hR_pi : IsPiGroup π R := hRN.isPiGroup.of_equiv (subgroupOfEquivOfLe le_sup_left)
  have hRN_compl : IsPiNumber πᶜ (R.relIndex (R ⊔ N)) :=
    (isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hR_pi).mp hRN
  have hRNT : R ⊔ N ≤ T := sup_le hRT hNT
  let A' := (R ⊔ N).map q
  let B' := T.map q
  have hA'_pi : IsPiGroup π A' := by
    rw [show A' = (R ⊔ N).map q from rfl, sup_normal_map_mk'_eq]
    exact hR_pi.map q
  have hA'_comap : A'.comap q = R ⊔ N := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_assoc, sup_idem]
  have hB'_comap : B'.comap q = T := by
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNT]
  have hA'_idx : A'.index = (R ⊔ N).index := by
    rw [← hA'_comap, A'.index_comap_of_surjective hhq]
  have hB'_idx : B'.index = T.index := by
    rw [← hB'_comap, B'.index_comap_of_surjective hhq]
  have hrel_eq : A'.relIndex B' = (R ⊔ N).relIndex T := by
    apply mul_right_cancel₀ T.index_ne_zero_of_finite
    calc A'.relIndex B' * T.index = A'.relIndex B' * B'.index := by rw [hB'_idx]
      _ = A'.index := relIndex_mul_index (map_mono hRNT)
      _ = (R ⊔ N).index := hA'_idx
      _ = (R ⊔ N).relIndex T * T.index := (relIndex_mul_index hRNT).symm
  rw [isHallPiSubgroup_subgroupOf_iff_finite (map_mono hRNT) hA'_pi,
    isHallPiSubgroup_subgroupOf_iff_finite hRT hR_pi, hrel_eq,
    ← relIndex_mul_relIndex_of_le le_sup_left hRNT]
  exact ⟨fun h ↦ hRN_compl.mul h,
    fun h ↦ h.of_dvd ⟨R.relIndex (R ⊔ N), mul_comm _ _⟩⟩

/-- **Quotient characterization of $\pi$-sylowizers** (`(R ⊔ N).map` form): if $N \trianglelefteq G$
in a finite group $G$ and $R$ is a Hall $\pi$-subgroup of $R \sqcup N$, then $S$ is a
$\pi$-sylowizer of $R$ in $G$ if and only if $N \le S$ and `S.map (QuotientGroup.mk' N)` is a
$\pi$-sylowizer of `(R ⊔ N).map (QuotientGroup.mk' N)` in $G / N$. -/
theorem isPiSylowizer_iff_le_and_sup_map_quotient {R N S : Subgroup G} [N.Normal]
    (hRN : (R.subgroupOf (R ⊔ N)).IsHallPiSubgroup π) :
    R.IsPiSylowizer π S ↔
      N ≤ S ∧ ((R ⊔ N).map (QuotientGroup.mk' N)).IsPiSylowizer π
        (S.map (QuotientGroup.mk' N)) := by
  let q := QuotientGroup.mk' N
  have hhq : Function.Surjective q := QuotientGroup.mk'_surjective N
  have hR_pi : IsPiGroup π R := hRN.isPiGroup.of_equiv (subgroupOfEquivOfLe le_sup_left)
  refine ⟨fun hS ↦ ?_, fun ⟨hNS, hSbar⟩ ↦ ?_⟩
  · have hNS : N ≤ S := by
      have hRS_compl : IsPiNumber πᶜ (R.relIndex S) :=
        (isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp hS.isHallPiSubgroup
      have hRN_compl : IsPiNumber πᶜ (R.relIndex (R ⊔ N)) :=
        (isHallPiSubgroup_subgroupOf_iff_finite le_sup_left hR_pi).mp hRN
      have hRSN_compl : IsPiNumber πᶜ (R.relIndex (S ⊔ N)) := by
        rw [← relIndex_mul_relIndex_of_le le_sup_left (sup_le_sup_right hS.le N)]
        exact hRN_compl.mul (hRS_compl.of_dvd (sup_normal_relIndex_dvd N hS.le))
      have hHall_SN : (R.subgroupOf (S ⊔ N)).IsHallPiSubgroup π :=
        (isHallPiSubgroup_subgroupOf_iff_finite (hS.le.trans le_sup_left) hR_pi).mpr hRSN_compl
      exact le_sup_right.trans (hS.eq_of_le le_sup_left hHall_SN).le
    refine ⟨hNS, isPiSylowizer_iff.mpr ⟨map_mono (sup_le hS.le hNS),
      (isHallPiSubgroup_quotient_iff_of_le hRN hS.le hNS).mpr hS.isHallPiSubgroup, ?_⟩⟩
    intro Ubar hSUbar hHall_Ubar
    let U : Subgroup G := Ubar.comap q
    have hNU : N ≤ U := (QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap q Ubar)
    have hSU : S ≤ U := by
      have hm := comap_mono (f := q) hSUbar
      rwa [comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNS] at hm
    have hU_map : U.map q = Ubar := map_comap_eq_self_of_surjective hhq Ubar
    have hHall_U : (R.subgroupOf U).IsHallPiSubgroup π :=
      (isHallPiSubgroup_quotient_iff_of_le hRN (hS.le.trans hSU) hNU).mp (hU_map ▸ hHall_Ubar)
    rw [← hU_map, hS.eq_of_le hSU hHall_U]
  · have hRS : R ≤ S := by
      have hm := comap_mono (f := q) hSbar.le
      rw [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.mpr hNS] at hm
      exact le_sup_left.trans (le_sup_left.trans hm)
    refine isPiSylowizer_iff.mpr
      ⟨hRS, (isHallPiSubgroup_quotient_iff_of_le hRN hRS hNS).mp hSbar.isHallPiSubgroup, ?_⟩
    intro T hST hHall_T
    have hNT : N ≤ T := hNS.trans hST
    have hTq : T.map q = S.map q := hSbar.eq_of_le (map_mono hST)
      ((isHallPiSubgroup_quotient_iff_of_le hRN (hRS.trans hST) hNT).mpr hHall_T)
    have hc := congrArg (comap q) hTq
    rwa [comap_map_eq, comap_map_eq, QuotientGroup.ker_mk',
      sup_eq_left.mpr hNT, sup_eq_left.mpr hNS] at hc

/-- **Quotient characterization of $\pi$-sylowizers** (`R.map` form): if $N \trianglelefteq G$ in a
finite group $G$ and $R$ is a Hall $\pi$-subgroup of $R \sqcup N$, then $S$ is a $\pi$-sylowizer of
$R$ in $G$ if and only if $N \le S$ and `S.map (QuotientGroup.mk' N)` is a $\pi$-sylowizer of
`R.map (QuotientGroup.mk' N)` in $G / N$. -/
theorem isPiSylowizer_iff_le_and_map_quotient {R N S : Subgroup G} [N.Normal]
    (hRN : (R.subgroupOf (R ⊔ N)).IsHallPiSubgroup π) :
    R.IsPiSylowizer π S ↔
      N ≤ S ∧ (R.map (QuotientGroup.mk' N)).IsPiSylowizer π (S.map (QuotientGroup.mk' N)) := by
  rw [isPiSylowizer_iff_le_and_sup_map_quotient hRN, sup_normal_map_mk'_eq]

/-- Preimage form of the quotient $\pi$-sylowizer correspondence (`(R ⊔ N).map` form): for any
subgroup $\bar S \le G / N$ and $R \le G$ that is a Hall $\pi$-subgroup of $R \sqcup N$,
`Sbar.comap (QuotientGroup.mk' N)` is a $\pi$-sylowizer of $R$ in $G$ if and only if $\bar S$ is a
$\pi$-sylowizer of `(R ⊔ N).map (QuotientGroup.mk' N)` in $G / N$. -/
theorem isPiSylowizer_comap_quotient_iff {R N : Subgroup G} [N.Normal]
    (hRN : (R.subgroupOf (R ⊔ N)).IsHallPiSubgroup π) (Sbar : Subgroup (G ⧸ N)) :
    R.IsPiSylowizer π (Sbar.comap (QuotientGroup.mk' N)) ↔
      ((R ⊔ N).map (QuotientGroup.mk' N)).IsPiSylowizer π Sbar := by
  rw [isPiSylowizer_iff_le_and_sup_map_quotient hRN,
    map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N) Sbar]
  exact and_iff_right ((QuotientGroup.ker_mk' N).symm.le.trans (MonoidHom.ker_le_comap _ Sbar))

/-- Preimage form of the quotient $\pi$-sylowizer correspondence (`R.map` form). -/
theorem isPiSylowizer_comap_quotient_iff_map {R N : Subgroup G} [N.Normal]
    (hRN : (R.subgroupOf (R ⊔ N)).IsHallPiSubgroup π) (Sbar : Subgroup (G ⧸ N)) :
    R.IsPiSylowizer π (Sbar.comap (QuotientGroup.mk' N)) ↔
      (R.map (QuotientGroup.mk' N)).IsPiSylowizer π Sbar := by
  rw [isPiSylowizer_comap_quotient_iff hRN, sup_normal_map_mk'_eq]

end Quotients

/-! ### 3. $\sigma$-permutable $\sigma_i$-sylowizers and the $\sigma_i$-residual -/

section SigmaPermutableSylowizer

variable {ι : Type*} {G : Type*} [Group G] [Finite G]

/-- If $S$ is a $\pi$-sylowizer of $R$ in a finite group $G$ containing the $\pi$-residual
$O^\pi(G)$, then $S = R \sqcup O^\pi(G)$ and $S$ is the unique $\pi$-sylowizer of $R$ in $G$. -/
theorem eq_sup_piResidual_and_unique_of_piResidual_le {π : Set ℕ}
    {R S : Subgroup G} (hS : R.IsPiSylowizer π S) (hres : piResidual π G ≤ S) :
    S = R ⊔ piResidual π G ∧ ∀ S' : Subgroup G, R.IsPiSylowizer π S' → S' = S := by
  let O := piResidual π G
  have hO_idx : IsPiNumber π O.index := by
    rw [O.index_eq_card]
    exact isPiGroup_iff_isPiNumber_card.mp (isPiGroup_quotient_piResidual π G)
  have hRO_idx : IsPiNumber π (R ⊔ O).index := hO_idx.of_dvd (index_dvd_of_le le_sup_right)
  have hROS : R ⊔ O ≤ S := sup_le hS.le hres
  have hRS_compl : IsPiNumber πᶜ (R.relIndex S) :=
    (isHallPiSubgroup_subgroupOf_iff_finite hS.le hS.isPiGroup).mp hS.isHallPiSubgroup
  have hS_eq : S = R ⊔ O := by
    have hpi : IsPiNumber π ((R ⊔ O).relIndex S) :=
      hRO_idx.of_dvd (relIndex_dvd_index_of_le hROS)
    have hcompl : IsPiNumber πᶜ ((R ⊔ O).relIndex S) := hRS_compl.of_dvd
      ⟨R.relIndex (R ⊔ O),
        ((mul_comm _ _).trans (relIndex_mul_relIndex_of_le le_sup_left hROS)).symm⟩
    exact eq_of_le_of_relIndex_eq_one hROS
      (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hpi hcompl)
  refine ⟨hS_eq, fun S' hS' ↦ ?_⟩
  have hRS'_compl : IsPiNumber πᶜ (R.relIndex S') :=
    (isHallPiSubgroup_subgroupOf_iff_finite hS'.le hS'.isPiGroup).mp hS'.isHallPiSubgroup
  have hle_sup : R ⊔ O ≤ S' ⊔ O := sup_le_sup_right hS'.le O
  have hpi' : IsPiNumber π ((R ⊔ O).relIndex (S' ⊔ O)) :=
    hRO_idx.of_dvd (relIndex_dvd_index_of_le hle_sup)
  have hcompl' : IsPiNumber πᶜ ((R ⊔ O).relIndex (S' ⊔ O)) :=
    hRS'_compl.of_dvd (sup_normal_relIndex_dvd O hS'.le)
  have hsup_eq : S' ⊔ O = R ⊔ O := eq_of_le_of_relIndex_eq_one hle_sup
    (IsPiNumber.eq_one_of_disjoint disjoint_compl_right hpi' hcompl')
  have hS'_le_S : S' ≤ S := le_sup_left.trans (hsup_eq.le.trans hS_eq.symm.le)
  exact (hS'.eq_of_le hS'_le_S hS.isHallPiSubgroup).symm

/-- If $\sigma$ is a prime partition and $S$ is a $\sigma$-permutable $\sigma(i)$-sylowizer of $R$
in a finite group $G$, then $O^{\sigma(i)}(G) \le S$. -/
theorem piResidual_le_of_isSigmaPermutable {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) {i : ι} {R S : Subgroup G}
    (hS : R.IsPiSylowizer (σ i) S) (hS_perm : S.IsSigmaPermutable σ) :
    piResidual (σ i) G ≤ S := by
  obtain ⟨ℋ, hℋ, hperm⟩ := isSigmaPermutable_iff.mp hS_perm
  let N : Subgroup G := S.normalCore
  have hquot_pi : IsPiGroup (σ i) (G ⧸ N) := by
    refine isPiGroup_iff_prime_dvd_card.mpr fun p hp hdvd ↦ ?_
    have hpN : p ∣ N.index := N.index_eq_card ▸ hdvd
    have hpG : p ∣ Nat.card G := hpN.trans N.index_dvd_card
    obtain ⟨j, hpj⟩ := hσ.exists_mem hp
    by_contra hji
    have hj_ne_i : j ≠ i := fun h ↦ hji (h ▸ hpj)
    have hj_mem : j ∈ sigmaIndices σ G := mem_sigmaIndices_iff.mpr ⟨p, hp, hpG, hpj⟩
    obtain ⟨K, ⟨hK_mem, hK_hall⟩, -⟩ := (isCompleteHallSigmaSet_iff.mp hℋ).1 j hj_mem
    have hK_le_N : K ≤ N := le_normalCore_of_forall_conj_le fun x ↦
      le_of_isPiSylowizer_of_arePermutable_of_disjoint (hσ.disjoint hj_ne_i.symm) hS
        (hK_hall.conj_smul x).isPiGroup (hperm K hK_mem x)
    exact hK_hall.not_dvd_index hp hpj (hpN.trans (index_dvd_of_le hK_le_N))
  exact (piResidual_le_of_isPiGroup_quotient hquot_pi).trans S.normalCore_le

/-- If $\sigma$ is a prime partition and $S$ is a $\sigma$-permutable $\sigma(i)$-sylowizer of $R$
in a finite group $G$, then $S = R \sqcup O^{\sigma(i)}(G)$ and $S$ is the unique
$\sigma(i)$-sylowizer of $R$ in $G$. -/
theorem eq_sup_piResidual_and_unique_of_isSigmaPermutable {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) {i : ι} {R S : Subgroup G}
    (hS : R.IsPiSylowizer (σ i) S) (hS_perm : S.IsSigmaPermutable σ) :
    S = R ⊔ piResidual (σ i) G ∧ ∀ S' : Subgroup G, R.IsPiSylowizer (σ i) S' → S' = S :=
  eq_sup_piResidual_and_unique_of_piResidual_le hS
    (piResidual_le_of_isSigmaPermutable hσ hS hS_perm)

end SigmaPermutableSylowizer

/-! ### 4. Conditional permutability of $\sigma_i$-sylowizers with Hall $\sigma_j$-subgroups -/

section CPermutableSylowizer

variable {ι : Type*} {G : Type*} [Group G] [Finite G]

/-- Let $G$ be a finite $\sigma$-full group of Sylow type for a prime partition $\sigma$, and let
$S$ be a $\sigma(i)$-sylowizer of $R$ in $G$. Then $S$ is conditionally permutable with every Hall
$\sigma(j)$-subgroup of $G$ for all $j \in \mathrm{Group.sigmaIndices}\;\sigma\;G$ if and only if
$[G : S]$ is a $\sigma(i)$-number. -/
theorem forall_areCPermutable_iff_isPiNumber_index {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G) {i : ι}
    {R S : Subgroup G} (hS : R.IsPiSylowizer (σ i) S) :
    (∀ j ∈ sigmaIndices σ G,
      ∀ Q : Subgroup G, Q.IsHallPiSubgroup (σ j) → S.AreCPermutable Q) ↔
      IsPiNumber (σ i) S.index := by
  refine ⟨fun hcp ↦ Nat.isPiNumber_iff.mpr ⟨S.index_ne_zero_of_finite, fun p hp hdvd ↦ ?_⟩,
    fun hidx j _ Q hQ ↦ ?_⟩
  · have hpG : p ∣ Nat.card G := hdvd.trans S.index_dvd_card
    obtain ⟨j, hpj⟩ := hσ.exists_mem hp
    by_contra hji
    have hj_ne_i : j ≠ i := fun h ↦ hji (h ▸ hpj)
    have hj_mem : j ∈ sigmaIndices σ G := mem_sigmaIndices_iff.mpr ⟨p, hp, hpG, hpj⟩
    obtain ⟨Q, hQ⟩ := (hG.satisfiesPiSylow j).exists_isHallPiSubgroup
    obtain ⟨x, hx⟩ := areCPermutable_iff.mp (hcp j hj_mem Q hQ)
    have hQx_le_S : MulAut.conj x • Q ≤ S :=
      le_of_isPiSylowizer_of_arePermutable_of_disjoint (hσ.disjoint hj_ne_i.symm) hS
        (hQ.conj_smul x).isPiGroup hx
    exact (hQ.conj_smul x).not_dvd_index hp hpj (hdvd.trans (index_dvd_of_le hQx_le_S))
  · by_cases hji : j = i
    · subst hji
      exact AreCPermutable.of_arePermutable <| arePermutable_of_coprime_index <|
        IsPiNumber.coprime_of_disjoint disjoint_compl_right hidx hQ.isPiNumber_compl_index
    · obtain ⟨Q₀, hQ₀⟩ := ((Group.isSigmaFullOfSylowType_iff.mp hG) j S).exists_isHallPiSubgroup
      let Q₁ : Subgroup G := Q₀.map S.subtype
      have hcard_Q₁ : Nat.card Q₁ = Nat.card Q₀ :=
        Nat.card_congr (Q₀.equivMapOfInjective S.subtype S.subtype_injective).symm.toEquiv
      have hidx_Q₁ : Q₁.index = Q₀.index * S.index := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Q₀))
        rw [← hcard_Q₁, Q₁.card_mul_index, hcard_Q₁, ← mul_assoc,
          Q₀.card_mul_index, S.card_mul_index]
      have hQ₁_compl : IsPiNumber (σ j)ᶜ Q₁.index := by
        rw [hidx_Q₁]
        exact hQ₀.isPiNumber_compl_index.mul
          (hidx.mono (hσ.subset_compl_of_ne (show j ≠ i from hji)))
      have hQ₁_hall : Q₁.IsHallPiSubgroup (σ j) :=
        isHallPiSubgroup_iff_of_finite.mpr
          ⟨hQ₀.isPiGroup.map S.subtype, fun p hp hpj hdvd ↦
            hQ₁_compl.mem_of_prime_dvd hp hdvd hpj⟩
      obtain ⟨x, hx⟩ := (hG.satisfiesPiSylow j).exists_conj_eq hQ hQ₁_hall
      exact AreCPermutable.of_conj_le (hx.le.trans (map_subtype_le Q₀))

/-- Complete Hall $\sigma$-set form: if $G$ is a finite $\sigma$-full group of Sylow type for a
prime partition $\sigma$, $\mathcal{H}$ is a complete Hall $\sigma$-set of $G$, and $S$ is a
$\sigma(i)$-sylowizer of $R$ in $G$, then $S$ is conditionally permutable with every member of
$\mathcal{H}$ if and only if $[G : S]$ is a $\sigma(i)$-number. -/
theorem forall_mem_areCPermutable_iff_isPiNumber_index {σ : ι → Set ℕ}
    (hσ : IsPrimePartition σ) (hG : Group.IsSigmaFullOfSylowType σ G)
    {ℋ : Set (Subgroup G)} (hℋ : IsCompleteHallSigmaSet σ ℋ) {i : ι}
    {R S : Subgroup G} (hS : R.IsPiSylowizer (σ i) S) :
    (∀ H ∈ ℋ, S.AreCPermutable H) ↔ IsPiNumber (σ i) S.index := by
  rw [← forall_areCPermutable_iff_isPiNumber_index hσ hG hS]
  refine ⟨fun h j hj Q hQ ↦ ?_, fun h H hH ↦ ?_⟩
  · obtain ⟨H, ⟨hH_mem, hH_hall⟩, -⟩ := (isCompleteHallSigmaSet_iff.mp hℋ).1 j hj
    obtain ⟨g, rfl⟩ := (hG.satisfiesPiSylow j).exists_conj_eq hH_hall hQ
    exact (areCPermutable_conj_right_iff g).mpr (h H hH_mem)
  · by_cases hH_bot : H = ⊥
    · subst hH_bot; exact AreCPermutable.of_normal_right S
    · obtain ⟨j, hj, hH_hall⟩ := (isCompleteHallSigmaSet_iff.mp hℋ).2 H hH hH_bot
      exact h j hj H hH_hall

end CPermutableSylowizer

/-! ### 5. Concrete `[Nontrivial]` sanity witness on $\mathrm{Sym}(3)$ -/

section ConcreteWitness

/-- Concrete sanity witness on $\mathrm{Sym}(3)$ with `Group.evenOddPrimePartition`:
1. $A_3$ is a $\sigma$-permutable `{2}`-sylowizer of $\bot$, equals $O^{\{2\}}(\mathrm{Sym}(3))$,
   is the unique `{2}`-sylowizer of $\bot$, restricts to $\bot$ on $\langle (0\ 1) \rangle$, and
   maps to the `{2}`-sylowizer $\bot$ in $\mathrm{Sym}(3) / A_3$;
2. $\langle (0\ 1) \rangle$ is an odd-prime-sylowizer of $\bot$ whose index $3$ is an odd prime so
   it is $c$-permutable with every Hall `evenOddPrimePartition j`-subgroup of $\mathrm{Sym}(3)$, yet
   fails `IsSigmaPermutable evenOddPrimePartition` and is not the unique odd-prime-sylowizer of
   $\bot$. -/
theorem isPiSylowizer_preliminaries_perm_fin_three :
    Nontrivial (Equiv.Perm (Fin 3)) ∧
      (∃ S : Subgroup (Equiv.Perm (Fin 3)),
        IsPiSylowizer ({2} : Set ℕ) ⊥ S ∧
          S ⊓ zpowers (Equiv.swap (0 : Fin 3) 1) = ⊥) ∧
      piResidual ({2} : Set ℕ) (Equiv.Perm (Fin 3)) = alternatingGroup (Fin 3) ∧
      (∀ S' : Subgroup (Equiv.Perm (Fin 3)),
        IsPiSylowizer ({2} : Set ℕ) ⊥ S' → S' = alternatingGroup (Fin 3)) ∧
      IsPiSylowizer ({2} : Set ℕ)
        ((⊥ : Subgroup (Equiv.Perm (Fin 3))).map
          (QuotientGroup.mk' (alternatingGroup (Fin 3))))
        ((alternatingGroup (Fin 3)).map
          (QuotientGroup.mk' (alternatingGroup (Fin 3)))) ∧
      IsPiSylowizer (evenOddPrimePartition true) ⊥
        (zpowers (Equiv.swap (0 : Fin 3) 1)) ∧
      (∀ j ∈ sigmaIndices evenOddPrimePartition (Equiv.Perm (Fin 3)),
        ∀ Q : Subgroup (Equiv.Perm (Fin 3)),
          Q.IsHallPiSubgroup (evenOddPrimePartition j) →
          (zpowers (Equiv.swap (0 : Fin 3) 1)).AreCPermutable Q) ∧
      ¬ (zpowers (Equiv.swap (0 : Fin 3) 1)).IsSigmaPermutable evenOddPrimePartition := by
  let G := Equiv.Perm (Fin 3)
  let A := alternatingGroup (Fin 3)
  let K := zpowers (Equiv.swap (0 : Fin 3) 1)
  have hσ : IsPrimePartition evenOddPrimePartition := isPrimePartition_evenOddPrimePartition
  have hG : Group.IsSigmaFullOfSylowType evenOddPrimePartition G :=
    Group.isSigmaFullOfSylowType_evenOdd_perm_fin_three
  obtain ⟨hnt, hA_syl, -⟩ := isPiSylowizer_alternatingGroup_and_swap_perm_fin_three
  have hA_syl_false : IsPiSylowizer (evenOddPrimePartition false) ⊥ A := by
    rwa [evenOddPrimePartition_false]
  have hA_perm : A.IsSigmaPermutable evenOddPrimePartition :=
    IsSigmaPermutable.of_normal (hG.isSigmaFull hσ) A
  obtain ⟨hA_eq, hA_uniq⟩ :=
    eq_sup_piResidual_and_unique_of_isSigmaPermutable hσ hA_syl_false hA_perm
  rw [evenOddPrimePartition_false, bot_sup_eq] at hA_eq
  rw [evenOddPrimePartition_false] at hA_uniq
  have hRN : ((⊥ : Subgroup G).subgroupOf (⊥ ⊔ A)).IsHallPiSubgroup ({2} : Set ℕ) := by
    rw [bot_sup_eq]
    exact hA_syl.isHallPiSubgroup
  have hquot_syl := ((isPiSylowizer_iff_le_and_map_quotient hRN).mp hA_syl).2
  have hcardG : Nat.card G = 6 := by rw [Nat.card_perm, Nat.card_fin]; rfl
  have hcardK : Nat.card K = 2 := by
    rw [Nat.card_zpowers, Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
  have hidxK : K.index = 3 := by
    have hm := K.card_mul_index; rw [hcardK, hcardG] at hm; omega
  have hbotK_pi : IsPiGroup ({2} : Set ℕ) ↥((⊥ : Subgroup G).subgroupOf K) :=
    (IsPiGroup.of_bot {2} G).of_equiv (subgroupOfEquivOfLe (bot_le : (⊥ : Subgroup G) ≤ K)).symm
  have hbot_in_K_syl :
      ((⊥ : Subgroup G).subgroupOf K).IsPiSylowizer ({2} : Set ℕ)
        ((⊥ : Subgroup G).subgroupOf K) :=
    isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index le_rfl
      ((isHallPiSubgroup_subgroupOf_iff_finite le_rfl hbotK_pi).mpr
        (by rw [relIndex_self]; exact IsPiNumber.one _))
      (Nat.isPiNumber_iff.mpr
        ⟨by change (⊥ : Subgroup G).relIndex K ≠ 0; rw [relIndex_bot_left, hcardK]; decide,
          fun p hp hdvd ↦ by
            change p ∣ (⊥ : Subgroup G).relIndex K at hdvd
            rw [relIndex_bot_left, hcardK] at hdvd
            exact Set.mem_singleton_iff.mpr
              ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)⟩)
  have hex_inf := exists_isPiSylowizer_inf_eq_of_le (K := K) bot_le bot_le hbot_in_K_syl
  have hbot_pi : IsPiGroup (evenOddPrimePartition true) (⊥ : Subgroup G) := IsPiGroup.of_bot _ G
  have hbotK_hall : ((⊥ : Subgroup G).subgroupOf K).IsHallPiSubgroup
      (evenOddPrimePartition true) := by
    refine (isHallPiSubgroup_subgroupOf_iff_finite bot_le hbot_pi).mpr
      (Nat.isPiNumber_iff.mpr ⟨?_, fun p _ hdvd hp ↦ ?_⟩)
    · rw [relIndex_bot_left, hcardK]; decide
    · rw [evenOddPrimePartition_true] at hp
      rw [relIndex_bot_left, hcardK] at hdvd
      exact hp.2 ((Nat.prime_dvd_prime_iff_eq hp.1 Nat.prime_two).mp hdvd)
  have hidxK_pi : IsPiNumber (evenOddPrimePartition true) K.index := by
    rw [hidxK, evenOddPrimePartition_true]
    refine Nat.isPiNumber_iff.mpr ⟨by decide, fun p hp hdvd ↦ ⟨hp, ?_⟩⟩
    rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd]
    decide
  have hK_syl : IsPiSylowizer (evenOddPrimePartition true) ⊥ K :=
    isPiSylowizer_of_isHallPiSubgroup_of_isPiNumber_index bot_le hbotK_hall hidxK_pi
  have hK_cperm :=
    (forall_areCPermutable_iff_isPiNumber_index hσ hG hK_syl).mpr hidxK_pi
  have hK_not_sperm : ¬ K.IsSigmaPermutable evenOddPrimePartition := fun hsperm ↦ by
    obtain ⟨-, huniq⟩ := eq_sup_piResidual_and_unique_of_isSigmaPermutable hσ hK_syl hsperm
    have hconj := hK_syl.conj_smul (Equiv.swap (0 : Fin 3) 2)
    have hbot_smul : MulAut.conj (Equiv.swap (0 : Fin 3) 2) • (⊥ : Subgroup G) = ⊥ := by
      change (⊥ : Subgroup G).map (MulAut.conj (Equiv.swap (0 : Fin 3) 2)).toMonoidHom = ⊥
      exact map_bot _
    rw [hbot_smul, conj_swap_zero_two_smul_zpowers_swap_zero_one_fin_three] at hconj
    exact zpowers_swap_zero_one_ne_zpowers_swap_one_two_fin_three (huniq _ hconj).symm
  exact ⟨hnt, hex_inf, hA_eq.symm, hA_uniq, hquot_syl, hK_syl, hK_cperm, hK_not_sperm⟩

end ConcreteWitness

end Papers.arxiv_2301_02337
