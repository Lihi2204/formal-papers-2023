module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Duan, Lijian An, "On quadratic
   conjecture", arXiv:2309.10474, https://arxiv.org/abs/2309.10474v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.MaximalClassDegree
public import Papers.arxiv_2309_10474.QuadraticElements

import PaperLib.GroupTheory.PGroup.MaximalClassBlackburn
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Quadratic Conjecture for $p$-Groups of Maximal Class of Order $p^6$, $p^7$, and $p^8$

This module formalizes Theorem 4.7, Theorem 4.8, Lemma 4.9, and Theorem 4.10 of
Jingjing Duan and Lijian An, *On quadratic conjecture* (`arXiv:2309.10474v1`), under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_pow_six`: Theorem 4.7
  (every $p$-group of maximal class of order $p^6$ satisfies the Quadratic Conjecture).
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_pow_seven`: Theorem 4.8
  (every $p$-group of maximal class of order $p^7$ satisfies the Quadratic Conjecture, proved for
  all primes $p$ and in particular odd primes).
- `Papers.arxiv_2309_10474.commutator_mulEquiv_quotient_inf_center` and
  `Papers.arxiv_2309_10474.natCard_commutator_eq_natCard_quotient_center`: Lemma 4.9
  (`\label{tec}`, $[B, G] \cong B / (B \cap Z(G))$ for cyclic $G/A$ with $B \le A$ abelian normal).
- `Papers.arxiv_2309_10474.satisfiesQuadraticConjecture_maximalClass_pow_eight`: Theorem 4.10
  (for odd prime $p$, every $p$-group of maximal class of order $p^8$ satisfies the Quadratic
  Conjecture).
-/

public section

namespace Papers.arxiv_2309_10474

open scoped commutatorElement Pointwise

/-! ### Private Group-Theoretic Helpers -/

section PrivateHelpers

private lemma eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) (hcard : Nat.card ↥A = Nat.card ↥B) : A = B :=
  SetLike.coe_injective <| Set.eq_of_subset_of_ncard_le (SetLike.coe_subset_coe.mpr hle) (by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]; exact hcard.ge)

private lemma natCard_le_of_le {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hle : A ≤ B) : Nat.card ↥A ≤ Nat.card ↥B :=
  Nat.card_le_card_of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma natCard_lt_of_lt {G : Type*} [Group G] [Finite G] {A B : Subgroup G}
    (hlt : A < B) : Nat.card ↥A < Nat.card ↥B :=
  lt_of_le_of_ne (natCard_le_of_le hlt.le) fun heq ↦
    hlt.ne (eq_of_le_of_natCard_eq hlt.le heq)

private lemma isMulCommutative_of_commutator_self_eq_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : ⁅H, H⁆ = ⊥) : IsMulCommutative ↥H :=
  ⟨⟨fun x y ↦ Subtype.ext <| commutatorElement_eq_one_iff_mul_comm.mp <|
    Subgroup.mem_bot.mp (h ▸ Subgroup.commutator_mem_commutator x.2 y.2)⟩⟩

private lemma commutator_self_eq_bot_of_isMulCommutative {G : Type*} [Group G] {H : Subgroup G}
    (h : IsMulCommutative ↥H) : ⁅H, H⁆ = ⊥ := by
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact congrArg (Subtype.val : ↥H → G) (@mul_comm' ↥H _ h ⟨a, ha⟩ ⟨b, hb⟩)

private lemma exists_commutator_ne_one_of_commutator_ne_bot {G : Type*} [Group G]
    {A B : Subgroup G} (h : ⁅A, B⁆ ≠ ⊥) : ∃ a ∈ A, ∃ b ∈ B, ⁅a, b⁆ ≠ 1 := by
  by_contra hall; push Not at hall
  exact h <| le_bot_iff.mp <| Subgroup.commutator_le.mpr fun a ha b hb ↦
    Subgroup.mem_bot.mpr (hall a ha b hb)

private lemma commutator_normalClosure_eq_bot {G : Type*} [Group G] {A B : Subgroup G}
    [B.Normal] (h : ⁅A, B⁆ = ⊥) : ⁅Subgroup.normalClosure (A : Set G), B⁆ = ⊥ := by
  have hCB_norm : (Subgroup.centralizer (B : Set G)).Normal := ⟨fun x hx g ↦
    Subgroup.mem_centralizer_iff.mpr fun b hb ↦ by
      have hgb : g⁻¹ * b * g ∈ B := by simpa using ‹B.Normal›.conj_mem b hb g⁻¹
      have hcomm := Subgroup.mem_centralizer_iff.mp hx (g⁻¹ * b * g) hgb
      have h' := congrArg (fun t ↦ g * t * g⁻¹) hcomm
      simpa [mul_assoc] using h'⟩
  have hA_le : (A : Set G) ⊆ (Subgroup.centralizer (B : Set G) : Set G) := fun a ha ↦
    Subgroup.mem_centralizer_iff.mpr fun b hb ↦
      (commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (h ▸ Subgroup.commutator_mem_commutator ha hb))).symm
  have hle : Subgroup.normalClosure (A : Set G) ≤ Subgroup.centralizer (B : Set G) :=
    Subgroup.normalClosure_le_normal hA_le
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro x hx b hb
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact (Subgroup.mem_centralizer_iff.mp (hle hx) b hb).symm

private lemma commutator_le_of_le_normalizer {G : Type*} [Group G] {H E : Subgroup G}
    (h : H ≤ Subgroup.normalizer (E : Set G)) : ⁅H, E⁆ ≤ E := by
  rw [Subgroup.commutator_le]
  intro g hg x hx
  rw [show ⁅g, x⁆ = (g * x * g⁻¹) * x⁻¹ by simp [commutatorElement_def, mul_assoc]]
  exact E.mul_mem ((Subgroup.mem_normalizer_iff.mp (h hg) x).mp hx) (E.inv_mem hx)

private lemma commutator_sup_le_of_le_normalizer {G : Type*} [Group G] {H₁ H₂ B N : Subgroup G}
    (h1 : ⁅H₁, B⁆ ≤ N) (h2 : ⁅H₂, B⁆ ≤ N)
    (hN : H₁ ⊔ H₂ ≤ Subgroup.normalizer (N : Set G)) : ⁅H₁ ⊔ H₂, B⁆ ≤ N := by
  let M : Subgroup G :=
    { carrier := {x : G | x ∈ H₁ ⊔ H₂ ∧ ∀ b ∈ B, ⁅x, b⁆ ∈ N}
      one_mem' := ⟨(H₁ ⊔ H₂).one_mem, fun _ _ ↦ by simp⟩
      mul_mem' := fun {x y} hx hy ↦ ⟨(H₁ ⊔ H₂).mul_mem hx.1 hy.1, fun b hb ↦ by
        rw [show ⁅x * y, b⁆ = (x * ⁅y, b⁆ * x⁻¹) * ⁅x, b⁆ by
          simp [commutatorElement_def, mul_assoc]]
        exact N.mul_mem ((Subgroup.mem_normalizer_iff.mp (hN hx.1) _).mp (hy.2 b hb)) (hx.2 b hb)⟩
      inv_mem' := fun {x} hx ↦ ⟨(H₁ ⊔ H₂).inv_mem hx.1, fun b hb ↦ by
        rw [show ⁅x⁻¹, b⁆ = x⁻¹ * ⁅x, b⁆⁻¹ * x by simp [commutatorElement_def, mul_assoc]]
        have hinv := (Subgroup.mem_normalizer_iff.mp (hN ((H₁ ⊔ H₂).inv_mem hx.1)) _).mp
          (N.inv_mem (hx.2 b hb))
        simpa using hinv⟩ }
  have hle : H₁ ⊔ H₂ ≤ M := sup_le
    (fun x hx ↦ ⟨Subgroup.mem_sup_left hx,
      fun b hb ↦ h1 (Subgroup.commutator_mem_commutator hx hb)⟩)
    (fun x hx ↦ ⟨Subgroup.mem_sup_right hx,
      fun b hb ↦ h2 (Subgroup.commutator_mem_commutator hx hb)⟩)
  rw [Subgroup.commutator_le]
  intro x hx b hb
  exact (hle hx).2 b hb

private lemma le_normalizer_of_normal {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H ≤ Subgroup.normalizer (N : Set G) := fun x _ ↦
  Subgroup.mem_normalizer_iff.mpr fun t ↦
    ⟨fun ht ↦ ‹N.Normal›.conj_mem t ht x, fun ht ↦ by
      have h := ‹N.Normal›.conj_mem _ ht x⁻¹; simpa [mul_assoc] using h⟩

private lemma commutator_sup_le_sup_commutator {G : Type*} [Group G] (K M B : Subgroup G)
    [M.Normal] [B.Normal] : ⁅K ⊔ M, B⁆ ≤ ⁅K, B⁆ ⊔ ⁅M, B⁆ := by
  let N : Subgroup G := ⁅K, B⁆ ⊔ ⁅M, B⁆
  have hKB_leB : ⁅K, B⁆ ≤ B :=
    commutator_le_of_le_normalizer (le_normalizer_of_normal K B)
  have hN_norm_K : K ≤ Subgroup.normalizer (N : Set G) := by
    intro k hk
    have hconj : ∀ x ∈ K, ∀ u ∈ N, x * u * x⁻¹ ∈ N := fun x hx u hu ↦ by
      have h1 : ∀ w ∈ ⁅K, B⁆, x * w * x⁻¹ ∈ ⁅K, B⁆ := fun w hw ↦ by
        have hmem : w ∈ ⁅K, B⁆.map (MulAut.conj x⁻¹).toMonoidHom := by
          rw [Subgroup.map_commutator]
          have hKmap : K.map (MulAut.conj x⁻¹).toMonoidHom = K := by
            ext z; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            exact ⟨fun ⟨a, ha, haz⟩ ↦ by
                rw [← haz, inv_inv]; exact K.mul_mem (K.mul_mem (K.inv_mem hx) ha) hx,
              fun hz ↦ ⟨x * z * x⁻¹, K.mul_mem (K.mul_mem hx hz) (K.inv_mem hx), by group⟩⟩
          have hBmap : B.map (MulAut.conj x⁻¹).toMonoidHom = B := by
            ext z; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
            exact ⟨fun ⟨a, ha, haz⟩ ↦ haz ▸ ‹B.Normal›.conj_mem a ha x⁻¹,
              fun hz ↦ ⟨x * z * x⁻¹, ‹B.Normal›.conj_mem z hz x, by group⟩⟩
          rw [hKmap, hBmap]; exact hw
        rcases hmem with ⟨a, ha, haw⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at haw
        exact (show x * w * x⁻¹ = a by rw [← haw]; group) ▸ ha
      have hle_sup : N ≤ N.comap (MulAut.conj x).toMonoidHom :=
        sup_le (fun w hw ↦ Subgroup.mem_sup_left (h1 w hw))
          (fun w hw ↦ Subgroup.mem_sup_right ((inferInstance : ⁅M, B⁆.Normal).conj_mem w hw x))
      exact hle_sup hu
    rw [Subgroup.mem_normalizer_iff]
    intro t
    exact ⟨hconj k hk t, fun hkt ↦ by
      have := hconj k⁻¹ (K.inv_mem hk) _ hkt; simpa [mul_assoc] using this⟩
  have hN_norm_M : M ≤ Subgroup.normalizer (N : Set G) := by
    intro g hg
    have hconj : ∀ x ∈ M, ∀ u ∈ N, x * u * x⁻¹ ∈ N := fun x hx u hu ↦ by
      have hle_sup : N ≤ N.comap (MulAut.conj x).toMonoidHom := sup_le
        (fun w hw ↦ by
          change x * w * x⁻¹ ∈ N
          rw [show x * w * x⁻¹ = ⁅x, w⁆ * w by simp [commutatorElement_def, mul_assoc]]
          exact N.mul_mem
            (Subgroup.mem_sup_right (Subgroup.commutator_mem_commutator hx (hKB_leB hw)))
            (Subgroup.mem_sup_left hw))
        (fun w hw ↦ Subgroup.mem_sup_right ((inferInstance : ⁅M, B⁆.Normal).conj_mem w hw x))
      exact hle_sup hu
    rw [Subgroup.mem_normalizer_iff]
    intro t
    exact ⟨hconj g hg t, fun hgt ↦ by
      have := hconj g⁻¹ (M.inv_mem hg) _ hgt; simpa [mul_assoc] using this⟩
  exact commutator_sup_le_of_le_normalizer le_sup_left le_sup_right (sup_le hN_norm_K hN_norm_M)

private lemma natCard_sup_le_mul_of_commutator_eq_bot {G : Type*} [Group G] [Finite G]
    {A B : Subgroup G} (hcomm : ⁅A, B⁆ = ⊥) :
    Nat.card ↥(A ⊔ B) ≤ Nat.card ↥A * Nat.card ↥B := by
  have hle : A ≤ Subgroup.normalizer (B : Set G) :=
    Subgroup.le_normalizer_iff.mpr fun a ha b hb ↦ by
      have hc : a * b = b * a := commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (hcomm ▸ Subgroup.commutator_mem_commutator ha hb))
      rwa [hc, mul_assoc, mul_inv_cancel, mul_one]
  have := Subgroup.normal_subgroupOf_of_le_normalizer hle
  have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hle
  have hrel : B.relIndex (A ⊔ B) = B.relIndex A :=
    Nat.card_congr (QuotientGroup.quotientInfEquivProdNormalizerQuotient A B hle).toEquiv.symm
  have h1 : B.relIndex (A ⊔ B) * Nat.card ↥B = Nat.card ↥(A ⊔ B) := by
    simpa [inf_eq_left.mpr (le_sup_right : B ≤ A ⊔ B)] using Subgroup.relIndex_mul_card B (A ⊔ B)
  have h2 : B.relIndex A * Nat.card ↥(A ⊓ B) = Nat.card ↥A := by
    simpa [inf_comm] using Subgroup.relIndex_mul_card B A
  have hmul : Nat.card ↥(A ⊔ B) * Nat.card ↥(A ⊓ B) = Nat.card ↥A * Nat.card ↥B := by
    rw [← h1, mul_right_comm, hrel, h2]
  exact le_trans (Nat.le_mul_of_pos_right _ Nat.card_pos) hmul.le

private lemma natCard_inf_le_quotient_of_inf_eq_bot {G : Type*} [Group G] [Finite G]
    {E A B : Subgroup G} [B.Normal] (hBA : B ≤ A) (hbot : E ⊓ B = ⊥) :
    Nat.card ↥(E ⊓ A) * Nat.card ↥B ≤ Nat.card ↥A := by
  let f : ↥(E ⊓ A) →* ↥A ⧸ B.subgroupOf A :=
    (QuotientGroup.mk' (B.subgroupOf A)).comp (Subgroup.inclusion inf_le_right)
  have hinj : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp <|
    eq_bot_iff.mpr fun x hx ↦ by
      rw [Subgroup.mem_bot]
      have hxB : x.1 ∈ B := (QuotientGroup.eq_one_iff (⟨x.1, x.2.2⟩ : ↥A)).mp hx
      exact Subtype.ext (Subgroup.mem_bot.mp (hbot ▸ ⟨x.2.1, hxB⟩))
  have hle := Nat.card_le_card_of_injective f hinj
  have hcardB : Nat.card ↥(B.subgroupOf A) = Nat.card ↥B := by
    have h1 := Nat.card_congr
      ((B.subgroupOf A).equivMapOfInjective A.subtype A.subtype_injective).toEquiv
    rw [Subgroup.map_subgroupOf_eq_of_le hBA] at h1
    exact h1
  have hlag : Nat.card ↥(B.subgroupOf A) * Nat.card (↥A ⧸ B.subgroupOf A) = Nat.card ↥A := by
    have h := Subgroup.card_mul_index (B.subgroupOf A)
    rwa [Subgroup.index_eq_card] at h
  calc Nat.card ↥(E ⊓ A) * Nat.card ↥B
      ≤ Nat.card (↥A ⧸ B.subgroupOf A) * Nat.card ↥B := Nat.mul_le_mul_right _ hle
    _ = Nat.card ↥(B.subgroupOf A) * Nat.card (↥A ⧸ B.subgroupOf A) := by rw [hcardB, mul_comm]
    _ = Nat.card ↥A := hlag

private lemma isMulCommutative_of_index_center_eq_prime {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] {H Z : Subgroup G} (hZH : Z ≤ H) (hZcomm : ⁅Z, H⁆ = ⊥)
    (hcard : Nat.card ↥H = p * Nat.card ↥Z) : IsMulCommutative ↥H := by
  have hZ_lt : Z < H := lt_of_le_of_ne hZH fun h ↦ by
    rw [h] at hcard
    have h1 : 1 * Nat.card ↥H = p * Nat.card ↥H := by rw [one_mul]; exact hcard
    exact (Fact.out : p.Prime).ne_one (Nat.eq_of_mul_eq_mul_right Nat.card_pos h1).symm
  obtain ⟨x, hxH, hxZ⟩ : ∃ x ∈ H, x ∉ Z := by
    by_contra hall; push Not at hall; exact hZ_lt.ne (le_antisymm hZH hall)
  let K : Subgroup G := Subgroup.zpowers x ⊔ Z
  have hKH : K ≤ H := sup_le (Subgroup.zpowers_le.mpr hxH) hZH
  have hZK : Z < K := lt_of_le_of_ne le_sup_right fun h ↦
    hxZ (h ▸ Subgroup.mem_sup_left (Subgroup.mem_zpowers x))
  have hZ_dvd_K : Nat.card ↥Z ∣ Nat.card ↥K := by
    have h := Subgroup.card_mul_index (Z.subgroupOf K)
    have hcardZ : Nat.card ↥(Z.subgroupOf K) = Nat.card ↥Z := by
      have h1 := Nat.card_congr
        ((Z.subgroupOf K).equivMapOfInjective K.subtype K.subtype_injective).toEquiv
      rwa [Subgroup.map_subgroupOf_eq_of_le hZK.le] at h1
    exact ⟨(Z.subgroupOf K).index, by rw [← hcardZ, h]⟩
  have hK_dvd_H : Nat.card ↥K ∣ Nat.card ↥H := by
    have h := Subgroup.card_mul_index (K.subgroupOf H)
    have hcardK : Nat.card ↥(K.subgroupOf H) = Nat.card ↥K := by
      have h1 := Nat.card_congr
        ((K.subgroupOf H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv
      rwa [Subgroup.map_subgroupOf_eq_of_le hKH] at h1
    exact ⟨(K.subgroupOf H).index, by rw [← hcardK, h]⟩
  obtain ⟨a, ha⟩ := hZ_dvd_K
  obtain ⟨b, hb⟩ := hK_dvd_H
  have ha_gt1 : 1 < a := by
    have hlt := natCard_lt_of_lt hZK; rw [ha] at hlt
    by_contra hle; push Not at hle
    have : Nat.card ↥Z * a ≤ Nat.card ↥Z * 1 := Nat.mul_le_mul_left _ hle
    omega
  have hab : a * b = p := by
    have h1 : Nat.card ↥Z * (a * b) = Nat.card ↥Z * p := by
      rw [← mul_assoc, ← ha, ← hb, mul_comm]; exact hcard
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1
  have hb1 : b = 1 := by
    rcases (Fact.out : p.Prime).eq_one_or_self_of_dvd a ⟨b, hab.symm⟩ with ha1 | hap
    · omega
    · rw [hap] at hab
      exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos (hab.trans (mul_one p).symm)
  have hKH_eq : K = H := eq_of_le_of_natCard_eq hKH (by rw [hb, hb1, mul_one])
  rw [← hKH_eq]
  apply isMulCommutative_of_commutator_self_eq_bot
  have hZ_norm : Subgroup.zpowers x ≤ Subgroup.normalizer (Z : Set G) :=
    Subgroup.le_normalizer_iff.mpr fun g hg z hz ↦ by
      have hc : z * g = g * z := commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (hZcomm ▸ Subgroup.commutator_mem_commutator hz
          (Subgroup.zpowers_le.mpr hxH hg)))
      rwa [← hc, mul_assoc, mul_inv_cancel, mul_one]
  have hK_mul : ((K : Subgroup G) : Set G) = (Subgroup.zpowers x : Set G) * (Z : Set G) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ Z hZ_norm
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro u hu v hv
  have hu' : u ∈ (Subgroup.zpowers x : Set G) * (Z : Set G) := hK_mul ▸ SetLike.mem_coe.mpr hu
  have hv' : v ∈ (Subgroup.zpowers x : Set G) * (Z : Set G) := hK_mul ▸ SetLike.mem_coe.mpr hv
  rcases Set.mem_mul.mp hu' with ⟨_, ⟨i, rfl⟩, z₁, hz₁, rfl⟩
  rcases Set.mem_mul.mp hv' with ⟨_, ⟨j, rfl⟩, z₂, hz₂, rfl⟩
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  have hz12 : z₁ * z₂ = z₂ * z₁ := commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hZcomm ▸ Subgroup.commutator_mem_commutator hz₁ (hZH hz₂)))
  have hcx1 : x ^ i * z₂ = z₂ * x ^ i := (commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hZcomm ▸ Subgroup.commutator_mem_commutator hz₂
      (Subgroup.zpowers_le.mpr hxH ⟨i, rfl⟩)))).symm
  have hcx2 : z₁ * x ^ j = x ^ j * z₁ := commutatorElement_eq_one_iff_mul_comm.mp
    (Subgroup.mem_bot.mp (hZcomm ▸ Subgroup.commutator_mem_commutator hz₁
      (Subgroup.zpowers_le.mpr hxH ⟨j, rfl⟩)))
  have hxx : x ^ i * x ^ j = x ^ j * x ^ i := by rw [← zpow_add, ← zpow_add, add_comm]
  calc (x ^ i * z₁) * (x ^ j * z₂) = x ^ i * (z₁ * x ^ j) * z₂ := by group
    _ = (x ^ i * x ^ j) * (z₁ * z₂) := by rw [hcx2]; group
    _ = (x ^ j * x ^ i) * (z₂ * z₁) := by rw [hxx, hz12]
    _ = x ^ j * (x ^ i * z₂) * z₁ := by group
    _ = (x ^ j * z₂) * (x ^ i * z₁) := by rw [hcx1]; group

private lemma center_map_normal_of_normal {G : Type*} [Group G] (H : Subgroup G) [H.Normal] :
    ((Subgroup.center ↥H).map H.subtype).Normal := ⟨by
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨⟨g * x.1 * g⁻¹, ‹H.Normal›.conj_mem x.1 x.2 g⟩, ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_center_iff]
  intro y
  apply Subtype.ext
  have hgy : g⁻¹ * y.1 * g ∈ H := by simpa using ‹H.Normal›.conj_mem y.1 y.2 g⁻¹
  have hc := congrArg (Subtype.val : ↥H → G)
    (Subgroup.mem_center_iff.mp hx ⟨g⁻¹ * y.1 * g, hgy⟩)
  have h' := congrArg (fun t ↦ g * t * g⁻¹) hc
  simpa [mul_assoc] using h'⟩

private lemma center_commutator_map_le_maximalClassSeries_four {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsMaximalClassPGroup p G) {n : ℕ}
    (hcard : Nat.card G = p ^ n) (hn : 6 ≤ n)
    (hnc : ¬ IsMulCommutative ↥(_root_.commutator G)) :
    (Subgroup.center ↥(_root_.commutator G)).map (_root_.commutator G).subtype ≤
      Group.maximalClassSeries G 4 := by
  have := hG.finite
  let ZG' : Subgroup G :=
    (Subgroup.center ↥(_root_.commutator G)).map (_root_.commutator G).subtype
  have hZG'_norm : ZG'.Normal := center_map_normal_of_normal (_root_.commutator G)
  have hZG'_le : ZG' ≤ _root_.commutator G := fun _ ⟨x, _, h⟩ ↦ h ▸ x.2
  obtain ⟨k, hk2, hkn, hk_eq⟩ := hG.eq_maximalClassSeries_of_normal_le_commutator hcard hZG'_le
  have hk4 : 4 ≤ k := by
    by_contra hlt; push Not at hlt
    have hcomm_ZG' : ⁅ZG', _root_.commutator G⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]
      rintro _ ⟨x, hx, rfl⟩ y hy
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (congrArg (Subtype.val : ↥(_root_.commutator G) → G)
        (Subgroup.mem_center_iff.mp hx ⟨y, hy⟩)).symm
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · rw [Group.maximalClassSeries_two] at hk_eq
      exact hnc (isMulCommutative_of_commutator_self_eq_bot (hk_eq ▸ hcomm_ZG'))
    · have hcard2 : Nat.card ↥(_root_.commutator G) = p ^ (n - 2) :=
        hG.natCard_commutator hcard
      have hcard3 : Nat.card ↥ZG' = p ^ (n - 3) := by
        rw [hk_eq]; exact hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      have hidx : Nat.card ↥(_root_.commutator G) = p * Nat.card ↥ZG' := by
        rw [hcard2, hcard3, ← pow_succ', show n - 3 + 1 = n - 2 by omega]
      exact hnc (isMulCommutative_of_index_center_eq_prime hZG'_le hcomm_ZG' hidx)
  change ZG' ≤ Group.maximalClassSeries G 4
  exact hk_eq ▸ Group.maximalClassSeries_antitone G hk4

private lemma satisfiesQuadraticConjecture_of_no_weaklyClosed_counterexample.{u, v}
    {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G)
    (h : ∀ (V : Type v) [AddCommGroup V] [Module (ZMod p) V] [Finite V]
      (ρ : Representation (ZMod p) G V), ρ.IsFModule p → Function.Injective ρ →
      (∀ g ∈ (Subgroup.center G).ohm p 1, ¬ ρ.IsQuadraticElem g) →
      ∀ E : Subgroup G, ρ.IsQuadraticOffender p E → ρ.IsOffender p E →
      E.IsWeaklyClosedAbelian → False) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G := by
  have := hG.finite
  rw [Group.satisfiesQuadraticConjecture_iff]
  intro V _ _ _ ρ hF
  by_contra hno; push Not at hno
  obtain ⟨E, hEq, hwc, _⟩ := ρ.exists_weaklyClosed_isQuadraticOffender hF
  exact h V ρ hF (Representation.isFModule_iff.mp hF).1 hno E hEq
    (Representation.isQuadraticOffender_iff.mp hEq).1 hwc

end PrivateHelpers

/-! ### Theorem 4.7 (Order $p^6$) -/

section Theorem47

/-- Every $p$-group of maximal class of order $p^6$ satisfies the Quadratic Conjecture. -/
theorem satisfiesQuadraticConjecture_maximalClass_pow_six.{u, v} {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) (hcard : Nat.card G = p ^ 6) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G :=
  satisfiesQuadraticConjecture_of_no_weaklyClosed_counterexample hG
    fun V _ _ _ ρ hF hfaith hno E hEq hEoff hwc ↦ by
  have := hG.finite
  have hZ4 : Subgroup.upperCentralSeries G 4 = _root_.commutator G := by
    rw [← Group.maximalClassSeries_two,
      ← hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 4) (by omega)]
  have hZ3 : Subgroup.upperCentralSeries G 3 = Group.maximalClassSeries G 3 :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 3) (by omega)).symm
  have hZ2 : Subgroup.upperCentralSeries G 2 = Group.maximalClassSeries G 4 :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 2) (by omega)).symm
  have hZ1 : Subgroup.center G = Group.maximalClassSeries G 5 :=
    (hG.maximalClassSeries_pred_eq_center hcard).symm
  have hcomm4 : ⁅_root_.commutator G, E⁆ ≤ Group.maximalClassSeries G 3 ⊓ E := by
    have h := commutator_upperCentralSeries_four_le hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ4, hZ3] at h
  have hcomm_ne : ⁅_root_.commutator G, E⁆ ≠ ⊥ :=
    commutator_derived_ne_bot_of_isOffender hG.isPGroup ρ hfaith hno hEoff
  have hinf3_ne : E ⊓ Group.maximalClassSeries G 3 ≠ ⊥ := fun hbot ↦
    hcomm_ne (le_bot_iff.mp (hcomm4.trans (by rw [inf_comm, hbot])))
  have hG'_norm : _root_.commutator G ≤ Subgroup.normalizer (E : Set G) := by
    have h := upperCentralSeries_four_le_normalizer hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ4] at h
  have hinf2_bot : Subgroup.upperCentralSeries G 2 ⊓ E = ⊥ :=
    (inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot hG.isPGroup ρ hF hno hEq hwc).1
  have hinf5_bot : E ⊓ Group.maximalClassSeries G 5 = ⊥ := by
    have h5le4 : Group.maximalClassSeries G 5 ≤ Group.maximalClassSeries G 4 :=
      Group.maximalClassSeries_antitone G (by omega)
    rw [inf_comm]
    exact le_bot_iff.mp ((inf_le_inf_right E h5le4).trans (hZ2 ▸ hinf2_bot).le)
  have hcomm_inf3 : ⁅E ⊓ Group.maximalClassSeries G 3, _root_.commutator G⁆ = ⊥ := by
    have hleE : ⁅_root_.commutator G, E ⊓ Group.maximalClassSeries G 3⁆ ≤ E :=
      (Subgroup.commutator_mono le_rfl inf_le_left).trans (commutator_le_of_le_normalizer hG'_norm)
    have hle5 : ⁅E ⊓ Group.maximalClassSeries G 3, _root_.commutator G⁆ ≤
        Group.maximalClassSeries G 5 := by
      rw [← Group.maximalClassSeries_two]
      exact (Subgroup.commutator_mono inf_le_right le_rfl).trans
        (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
    rw [Subgroup.commutator_comm] at hleE
    exact le_bot_iff.mp (hinf5_bot ▸ le_inf hleE hle5)
  have hnc : ¬ IsMulCommutative ↥(_root_.commutator G) := fun hcomm ↦ by
    obtain ⟨g, hg, hq⟩ := (Group.satisfiesQuadraticConjecture_iff p G).mp
      (satisfiesQuadraticConjecture_of_isMulCommutative_commutator hG.isPGroup hcomm) V ρ hF
    exact hno g hg hq
  have hZG'_le4 := center_commutator_map_le_maximalClassSeries_four hG hcard (by omega) hnc
  have hinf3_le_ZG' : E ⊓ Group.maximalClassSeries G 3 ≤
      (Subgroup.center ↥(_root_.commutator G)).map (_root_.commutator G).subtype := by
    intro x ⟨hxE, hx3⟩
    have hx2 : x ∈ _root_.commutator G :=
      Group.maximalClassSeries_two G ▸ Group.maximalClassSeries_antitone G (by omega : 2 ≤ 3) hx3
    refine ⟨⟨x, hx2⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_, rfl⟩
    exact (commutatorElement_eq_one_iff_mul_comm.mp
      (Subgroup.mem_bot.mp (hcomm_inf3 ▸ Subgroup.commutator_mem_commutator ⟨hxE, hx3⟩ y.2))).symm
  have hinf3_le4 : E ⊓ Group.maximalClassSeries G 3 ≤ Group.maximalClassSeries G 4 :=
    hinf3_le_ZG'.trans hZG'_le4
  have hle_bot : E ⊓ Group.maximalClassSeries G 3 ≤ ⊥ := by
    rw [← hinf2_bot, hZ2]
    exact le_inf hinf3_le4 inf_le_left
  exact hinf3_ne (le_bot_iff.mp hle_bot)

end Theorem47

/-! ### Theorem 4.8 (Order $p^7$) -/

section Theorem48

/-- Every $p$-group of maximal class of order $p^7$ satisfies the Quadratic Conjecture
(valid for all primes $p$, in particular odd primes). -/
theorem satisfiesQuadraticConjecture_maximalClass_pow_seven.{u, v} {p : ℕ} [Fact p.Prime]
    {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G) (hcard : Nat.card G = p ^ 7) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G :=
  satisfiesQuadraticConjecture_of_no_weaklyClosed_counterexample hG
    fun V _ _ _ ρ hF hfaith hno E hEq hEoff hwc ↦ by
  have := hG.finite
  have hZ4 : Subgroup.upperCentralSeries G 4 = Group.maximalClassSeries G 3 :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 4) (by omega)).symm
  have hZ3 : Subgroup.upperCentralSeries G 3 = Group.maximalClassSeries G 4 :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 3) (by omega)).symm
  have hZ2 : Subgroup.upperCentralSeries G 2 = Group.maximalClassSeries G 5 :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 2) (by omega)).symm
  have hG3_norm : Group.maximalClassSeries G 3 ≤ Subgroup.normalizer (E : Set G) := by
    have h := upperCentralSeries_four_le_normalizer hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ4] at h
  have hcomm_G4_E : ⁅Group.maximalClassSeries G 4, E⁆ = ⊥ := by
    have h := commutator_upperCentralSeries_three_eq_bot hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ3] at h
  have hE_le_tsc3 : E ≤ Group.twoStepCentralizer G 3 := by
    rw [Group.le_twoStepCentralizer_iff_commutator_le]
    have h4 : (⊤ : Subgroup G).lowerCentralSeries 3 = Group.maximalClassSeries G 4 :=
      (Group.maximalClassSeries_add_two G 2).symm
    rw [h4, Subgroup.commutator_comm, hcomm_G4_E]
    exact bot_le
  have hnot_exc : ¬ IsExceptionalMaximalClassPGroup p G :=
    hG.not_isExceptional_of_odd hcard (by omega) ⟨3, rfl⟩
  have hdeg_pos : 0 < IsMaximalClassPGroup.degreeOfCommutativity G 7 :=
    hG.degreeOfCommutativity_pos_of_odd hcard (by omega) ⟨3, rfl⟩
  have hE_le_G1 : E ≤ Group.maximalClassSeries G 1 := by
    rw [Group.maximalClassSeries_one,
      ← (hG.not_isExceptional_iff_twoStepCentralizer_eq hcard (by omega)).mp hnot_exc 3
        (by omega) (by omega)]
    exact hE_le_tsc3
  have hcomm_G3_E : ⁅Group.maximalClassSeries G 3, E⁆ = ⊥ := by
    have hleE : ⁅Group.maximalClassSeries G 3, E⁆ ≤ E := commutator_le_of_le_normalizer hG3_norm
    have hle5 : ⁅Group.maximalClassSeries G 3, E⁆ ≤ Group.maximalClassSeries G 5 :=
      (Subgroup.commutator_mono le_rfl hE_le_G1).trans
        (hG.commutator_maximalClassSeries_le_of_le_degreeOfCommutativity hcard (by omega)
          (l := 1) hdeg_pos (by omega) (by omega))
    have hinf2 := (inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot
      hG.isPGroup ρ hF hno hEq hwc).1
    rw [hZ2] at hinf2
    exact le_bot_iff.mp (hinf2 ▸ le_inf hle5 hleE)
  have hG3_comm : IsMulCommutative ↥(Group.maximalClassSeries G 3) := by
    apply isMulCommutative_of_commutator_self_eq_bot
    rw [hG.commutator_maximalClassSeries_self_eq hcard (by omega) 3]
    exact le_bot_iff.mp <|
      (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)).trans
        (hG.maximalClassSeries_eq_bot_of_ge hcard (i := 7) le_rfl).le
  have hE_not_le3 : ¬ E ≤ Group.maximalClassSeries G 3 := fun hle ↦
    not_isOffender_of_le_normal_abelian hG.isPGroup ρ hfaith hno hG3_comm hle hEoff
  have hG'_le_EG : _root_.commutator G ≤ Subgroup.normalClosure (E : Set G) :=
    hG.commutator_le_of_normal_not_le_third fun hle ↦
      hE_not_le3 (Subgroup.subset_normalClosure.trans hle)
  have hEG_G3_bot : ⁅Subgroup.normalClosure (E : Set G), Group.maximalClassSeries G 3⁆ = ⊥ :=
    commutator_normalClosure_eq_bot (by rwa [Subgroup.commutator_comm])
  have hG'_comm : IsMulCommutative ↥(_root_.commutator G) := by
    apply isMulCommutative_of_commutator_self_eq_bot
    rw [← Group.maximalClassSeries_two,
      hG.commutator_maximalClassSeries_self_eq hcard (by omega) 2, Group.maximalClassSeries_two]
    exact le_bot_iff.mp ((Subgroup.commutator_mono hG'_le_EG le_rfl).trans hEG_G3_bot.le)
  obtain ⟨g, hg, hq⟩ := (Group.satisfiesQuadraticConjecture_iff p G).mp
    (satisfiesQuadraticConjecture_of_isMulCommutative_commutator hG.isPGroup hG'_comm) V ρ hF
  exact hno g hg hq

end Theorem48

/-! ### Lemma 4.9 -/

section Lemma49

/-- If $A \trianglelefteq G$ is abelian normal, $G / A = \langle xA \rangle$ is cyclic, and
$B \le A$ is normal in $G$, then $[B, G] \cong B / (B \cap Z(G))$. -/
theorem commutator_mulEquiv_quotient_inf_center {G : Type*} [Group G] {A B : Subgroup G}
    [A.Normal] (hA : IsMulCommutative ↥A) {x : G}
    (hcyc : Subgroup.zpowers (QuotientGroup.mk x : G ⧸ A) = ⊤) (hBA : B ≤ A) [B.Normal] :
    Nonempty (↥⁅B, (⊤ : Subgroup G)⁆ ≃* ↥B ⧸ (Subgroup.center G).subgroupOf B) := by
  let φ : ↥B →* G :=
    { toFun := fun b ↦ ⁅b.1, x⁆
      map_one' := by simp
      map_mul' := fun b₁ b₂ ↦ by
        change ⁅b₁.1 * b₂.1, x⁆ = ⁅b₁.1, x⁆ * ⁅b₂.1, x⁆
        have hc1A : ⁅b₁.1, x⁆ ∈ A := by
          rw [show ⁅b₁.1, x⁆ = b₁.1 * (x * b₁.1⁻¹ * x⁻¹) by simp [commutatorElement_def, mul_assoc]]
          exact A.mul_mem (hBA b₁.2) (‹A.Normal›.conj_mem _ (A.inv_mem (hBA b₁.2)) x)
        have hc2A : ⁅b₂.1, x⁆ ∈ A := by
          rw [show ⁅b₂.1, x⁆ = b₂.1 * (x * b₂.1⁻¹ * x⁻¹) by simp [commutatorElement_def, mul_assoc]]
          exact A.mul_mem (hBA b₂.2) (‹A.Normal›.conj_mem _ (A.inv_mem (hBA b₂.2)) x)
        have hcomm1 : b₁.1 * ⁅b₂.1, x⁆ = ⁅b₂.1, x⁆ * b₁.1 :=
          congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA ⟨b₁.1, hBA b₁.2⟩ ⟨_, hc2A⟩)
        have hcomm2 : ⁅b₂.1, x⁆ * ⁅b₁.1, x⁆ = ⁅b₁.1, x⁆ * ⁅b₂.1, x⁆ :=
          congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA ⟨_, hc2A⟩ ⟨_, hc1A⟩)
        calc ⁅b₁.1 * b₂.1, x⁆ = (b₁.1 * ⁅b₂.1, x⁆ * b₁.1⁻¹) * ⁅b₁.1, x⁆ := by
                simp [commutatorElement_def, mul_assoc]
          _ = ⁅b₂.1, x⁆ * ⁅b₁.1, x⁆ := by rw [hcomm1, mul_inv_cancel_right]
          _ = ⁅b₁.1, x⁆ * ⁅b₂.1, x⁆ := hcomm2 }
  have hG_eq : ∀ g : G, ∃ k : ℤ, ∃ a ∈ A, g = x ^ k * a := fun g ↦ by
    have hmem : (QuotientGroup.mk g : G ⧸ A) ∈ Subgroup.zpowers (QuotientGroup.mk x : G ⧸ A) :=
      hcyc.symm ▸ Subgroup.mem_top _
    rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨k, hk⟩
    have ha : (x ^ k)⁻¹ * g ∈ A := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' A ((x ^ k)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_zpow]
      change ((QuotientGroup.mk x : G ⧸ A) ^ k)⁻¹ * QuotientGroup.mk g = 1
      rw [hk, inv_mul_cancel]
    exact ⟨k, (x ^ k)⁻¹ * g, ha, by group⟩
  have hrange_norm : φ.range.Normal := ⟨by
    rintro _ ⟨b, rfl⟩ g
    obtain ⟨k, a, haA, rfl⟩ := hG_eq g
    have hbgB : (x ^ k * a) * b.1 * (x ^ k * a)⁻¹ ∈ B := ‹B.Normal›.conj_mem b.1 b.2 _
    refine ⟨⟨(x ^ k * a) * b.1 * (x ^ k * a)⁻¹, hbgB⟩, ?_⟩
    change ⁅(x ^ k * a) * b.1 * (x ^ k * a)⁻¹, x⁆ = (x ^ k * a) * ⁅b.1, x⁆ * (x ^ k * a)⁻¹
    have hax : (x ^ k * a) * x * (x ^ k * a)⁻¹ = x * (x⁻¹ * (x ^ k * a) * x * (x ^ k * a)⁻¹) := by
      group
    have hcommA : x⁻¹ * (x ^ k * a) * x * (x ^ k * a)⁻¹ ∈ A := by
      rw [show x⁻¹ * (x ^ k * a) * x * (x ^ k * a)⁻¹ =
        (x ^ k * (x⁻¹ * a * x) * (x ^ k)⁻¹) * (x ^ k * a⁻¹ * (x ^ k)⁻¹) by
          have hx_comm : x⁻¹ * x ^ k = x ^ k * x⁻¹ := by
            rw [← zpow_neg_one, ← zpow_add, ← zpow_add, add_comm]
          calc x⁻¹ * (x ^ k * a) * x * (x ^ k * a)⁻¹
              = (x⁻¹ * x ^ k) * a * x * a⁻¹ * (x ^ k)⁻¹ := by group
            _ = (x ^ k * x⁻¹) * a * x * a⁻¹ * (x ^ k)⁻¹ := by rw [hx_comm]
            _ = (x ^ k * (x⁻¹ * a * x) * (x ^ k)⁻¹) * (x ^ k * a⁻¹ * (x ^ k)⁻¹) := by group]
      exact A.mul_mem
        (‹A.Normal›.conj_mem _ (by simpa using ‹A.Normal›.conj_mem a haA x⁻¹) (x ^ k))
        (‹A.Normal›.conj_mem _ (A.inv_mem haA) (x ^ k))
    let c : G := x⁻¹ * (x ^ k * a) * x * (x ^ k * a)⁻¹
    let b' : G := (x ^ k * a) * b.1 * (x ^ k * a)⁻¹
    have hb'A : b' ∈ A := hBA hbgB
    have hcomm_b'c : b' * c = c * b' :=
      congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA ⟨b', hb'A⟩ ⟨c, hcommA⟩)
    have hbx_conj : (x ^ k * a) * ⁅b.1, x⁆ * (x ^ k * a)⁻¹ = ⁅b', x * c⁆ := by
      rw [← hax]; simp only [b', commutatorElement_def]; group
    rw [hbx_conj]
    symm
    calc ⁅b', x * c⁆ = b' * x * c * b'⁻¹ * c⁻¹ * x⁻¹ := by simp [commutatorElement_def, mul_assoc]
      _ = b' * x * (c * b'⁻¹ * c⁻¹) * x⁻¹ := by group
      _ = b' * x * b'⁻¹ * x⁻¹ := by
          rw [show c * b'⁻¹ * c⁻¹ = b'⁻¹ by
            calc c * b'⁻¹ * c⁻¹ = (b'⁻¹ * (b' * c)) * b'⁻¹ * c⁻¹ := by group
              _ = (b'⁻¹ * (c * b')) * b'⁻¹ * c⁻¹ := by rw [hcomm_b'c]
              _ = b'⁻¹ := by group]
      _ = ⁅b', x⁆ := by simp [commutatorElement_def, mul_assoc]⟩
  have hrange_eq : φ.range = ⁅B, (⊤ : Subgroup G)⁆ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨b, rfl⟩
      exact Subgroup.commutator_mem_commutator b.2 (Subgroup.mem_top x)
    · rw [Subgroup.commutator_le]
      intro b hb g _
      obtain ⟨k, a, haA, rfl⟩ := hG_eq g
      have hba : b * a = a * b :=
        congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA ⟨b, hBA hb⟩ ⟨a, haA⟩)
      have hbxk : ⁅b, x ^ k * a⁆ = ⁅b, x ^ k⁆ := by
        simp only [commutatorElement_def]
        calc b * (x ^ k * a) * b⁻¹ * (x ^ k * a)⁻¹
            = b * x ^ k * (a * b⁻¹ * a⁻¹) * (x ^ k)⁻¹ := by group
          _ = b * x ^ k * b⁻¹ * (x ^ k)⁻¹ := by
              rw [show a * b⁻¹ * a⁻¹ = b⁻¹ by
                calc a * b⁻¹ * a⁻¹ = (b⁻¹ * (b * a)) * b⁻¹ * a⁻¹ := by group
                  _ = (b⁻¹ * (a * b)) * b⁻¹ * a⁻¹ := by rw [hba]
                  _ = b⁻¹ := by group]
      rw [hbxk]
      have hpow : ∀ (m : ℤ) (b : G), b ∈ B → ⁅b, x ^ m⁆ ∈ φ.range := fun m ↦ by
        induction m using Int.induction_on with
        | zero => intro b _; simp
        | succ m ih =>
            intro b hb
            rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one]
            rw [show ⁅b, x * x ^ (m : ℤ)⁆ = ⁅b, x⁆ * (x * ⁅b, x ^ (m : ℤ)⁆ * x⁻¹) by
              simp [commutatorElement_def, mul_assoc]]
            exact φ.range.mul_mem ⟨⟨b, hb⟩, rfl⟩ (hrange_norm.conj_mem _ (ih b hb) x)
        | pred m ih =>
            intro b hb
            rw [show -(m : ℤ) - 1 = (-1) + -(m : ℤ) by ring, zpow_add, zpow_neg_one]
            have hxb : x⁻¹ * b * x ∈ B := by simpa using ‹B.Normal›.conj_mem b hb x⁻¹
            have h1 : ⁅b, x⁻¹ * x ^ (-(m : ℤ))⁆ =
                ⁅x⁻¹ * b * x, x⁆⁻¹ * (x⁻¹ * ⁅b, x ^ (-(m : ℤ))⁆ * x) := by
              simp only [commutatorElement_def]; group
            rw [h1]
            exact φ.range.mul_mem (φ.range.inv_mem ⟨⟨_, hxb⟩, rfl⟩)
              (by simpa using hrange_norm.conj_mem _ (ih b hb) x⁻¹)
      exact hpow k b hb
  have hker_eq : φ.ker = (Subgroup.center G).subgroupOf B := by
    ext ⟨b, hb⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_center_iff]
    change ⁅b, x⁆ = 1 ↔ ∀ g : G, g * b = b * g
    rw [commutatorElement_eq_one_iff_mul_comm]
    constructor
    · intro hbx g
      obtain ⟨k, a, haA, rfl⟩ := hG_eq g
      have hba : a * b = b * a :=
        congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA ⟨a, haA⟩ ⟨b, hBA hb⟩)
      have hxk : x ^ k * b = b * x ^ k := ((Commute.symm hbx).zpow_left k)
      calc (x ^ k * a) * b = x ^ k * (a * b) := by group
        _ = (x ^ k * b) * a := by rw [hba]; group
        _ = b * (x ^ k * a) := by rw [hxk]; group
    · intro hg; exact (hg x).symm
  exact ⟨(MulEquiv.subgroupCongr hrange_eq).symm.trans
    ((QuotientGroup.quotientKerEquivRange φ).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hker_eq))⟩

/-- For a group $G$ with abelian normal $A \trianglelefteq G$, cyclic quotient
$G / A = \langle xA \rangle$, and normal $B \le A$, we have $|[B, G]| \cdot |B \cap Z(G)| = |B|$. -/
theorem natCard_commutator_eq_natCard_quotient_center {G : Type*} [Group G]
    {A B : Subgroup G} [A.Normal] (hA : IsMulCommutative ↥A) {x : G}
    (hcyc : Subgroup.zpowers (QuotientGroup.mk x : G ⧸ A) = ⊤) (hBA : B ≤ A) [B.Normal] :
    Nat.card ↥⁅B, (⊤ : Subgroup G)⁆ * Nat.card ↥(B ⊓ Subgroup.center G) = Nat.card ↥B := by
  obtain ⟨e⟩ := commutator_mulEquiv_quotient_inf_center hA hcyc hBA
  have h1 : Nat.card ↥⁅B, (⊤ : Subgroup G)⁆ =
      Nat.card (↥B ⧸ (Subgroup.center G).subgroupOf B) := Nat.card_congr e.toEquiv
  have hcard_inf : Nat.card ↥((Subgroup.center G).subgroupOf B) =
      Nat.card ↥(B ⊓ Subgroup.center G) := by
    have he := Nat.card_congr
      (((Subgroup.center G).subgroupOf B).equivMapOfInjective B.subtype B.subtype_injective).toEquiv
    have hmap : ((Subgroup.center G).subgroupOf B).map B.subtype = B ⊓ Subgroup.center G := by
      ext y; simp [and_comm]
    rw [hmap] at he
    exact he
  have hlag := Subgroup.card_mul_index ((Subgroup.center G).subgroupOf B)
  rw [Subgroup.index_eq_card, hcard_inf, ← h1, mul_comm] at hlag
  exact hlag

end Lemma49

/-! ### Private Subgroup Bridge for Lemma 4.9 and Theorem 4.10 -/

section Theorem410Helpers

private lemma natCard_commutator_mul_inf_centralizer_eq {p : ℕ} [Fact p.Prime] {G : Type*}
    [Group G] [Finite G] {H A B : Subgroup G} (hAH : A ≤ H) (hBA : B ≤ A)
    (hA_comm : IsMulCommutative ↥A)
    (hA_norm : H ≤ Subgroup.normalizer (A : Set G))
    (hB_norm : H ≤ Subgroup.normalizer (B : Set G))
    (hcard_HA : Nat.card ↥H = p * Nat.card ↥A) :
    Nat.card ↥⁅B, H⁆ * Nat.card ↥(B ⊓ Subgroup.centralizer (H : Set G)) = Nat.card ↥B := by
  let A' : Subgroup ↥H := A.subgroupOf H
  let B' : Subgroup ↥H := B.subgroupOf H
  have hA'_norm : A'.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hA_norm
  have hB'_norm : B'.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hB_norm
  have hB'A' : B' ≤ A' := fun _ hx ↦ hBA hx
  have hA'_comm : IsMulCommutative ↥A' := ⟨⟨fun x y ↦ Subtype.ext <| Subtype.ext <|
    congrArg (Subtype.val : ↥A → G) (@mul_comm' ↥A _ hA_comm ⟨x.1.1, x.2⟩ ⟨y.1.1, y.2⟩)⟩⟩
  have hcardA' : Nat.card ↥A' = Nat.card ↥A := by
    have h := Nat.card_congr (A'.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hAH] at h
  have hcardQ : Nat.card (↥H ⧸ A') = p := by
    have hlag := Subgroup.card_mul_index A'
    rw [Subgroup.index_eq_card, hcardA', hcard_HA, mul_comm p] at hlag
    exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hlag
  have hcycQ : IsCyclic (↥H ⧸ A') := isCyclic_of_prime_card hcardQ
  obtain ⟨q, hq⟩ := hcycQ
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hcyc : Subgroup.zpowers (QuotientGroup.mk x : ↥H ⧸ A') = ⊤ :=
    eq_top_iff.mpr fun y _ ↦ hq y
  have hlem := natCard_commutator_eq_natCard_quotient_center hA'_comm hcyc hB'A'
  have hcard_comm : Nat.card ↥⁅B', (⊤ : Subgroup ↥H)⁆ = Nat.card ↥⁅B, H⁆ := by
    have hmap : ⁅B', (⊤ : Subgroup ↥H)⁆.map H.subtype = ⁅B, H⁆ := by
      rw [Subgroup.map_commutator, Subgroup.map_subgroupOf_eq_of_le (hBA.trans hAH),
        Subgroup.map_top, Subgroup.range_subtype]
    have h := Nat.card_congr
      (⁅B', (⊤ : Subgroup ↥H)⁆.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
    rwa [hmap] at h
  have hcard_B' : Nat.card ↥B' = Nat.card ↥B := by
    have h := Nat.card_congr (B'.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le (hBA.trans hAH)] at h
  have hcard_inf : Nat.card ↥(B' ⊓ Subgroup.center ↥H) =
      Nat.card ↥(B ⊓ Subgroup.centralizer (H : Set G)) := by
    have hmap : (B' ⊓ Subgroup.center ↥H).map H.subtype = B ⊓ Subgroup.centralizer (H : Set G) := by
      ext g
      simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_center_iff,
        Subgroup.mem_centralizer_iff, Subgroup.coe_subtype]
      constructor
      · rintro ⟨⟨y, hyH⟩, ⟨hyB, hyZ⟩, rfl⟩
        exact ⟨hyB, fun h hh ↦ congrArg (Subtype.val : ↥H → G) (hyZ ⟨h, hh⟩)⟩
      · rintro ⟨hgB, hgC⟩
        exact ⟨⟨g, hAH (hBA hgB)⟩, ⟨hgB, fun h ↦ Subtype.ext (hgC h.1 h.2)⟩, rfl⟩
    have h := Nat.card_congr
      ((B' ⊓ Subgroup.center ↥H).equivMapOfInjective H.subtype H.subtype_injective).toEquiv
    rwa [hmap] at h
  rwa [hcard_comm, hcard_B', hcard_inf] at hlem

end Theorem410Helpers

/-! ### Theorem 4.10 (Order $p^8$) -/

section Theorem410

/-- For an odd prime $p$, every $p$-group of maximal class of order $p^8$ satisfies the Quadratic
Conjecture. -/
theorem satisfiesQuadraticConjecture_maximalClass_pow_eight.{u, v} {p : ℕ} [Fact p.Prime]
    (hp_odd : Odd p) {G : Type u} [Group G] (hG : IsMaximalClassPGroup p G)
    (hcard : Nat.card G = p ^ 8) :
    Group.SatisfiesQuadraticConjecture.{u, v} p G :=
  satisfiesQuadraticConjecture_of_no_weaklyClosed_counterexample hG
    fun V _ _ _ ρ hF hfaith hno E hEq hEoff hwc ↦ by
  have := hG.finite
  have hEquad : ρ.IsQuadraticSubgroup E := (Representation.isQuadraticOffender_iff.mp hEq).2
  have hEcomm : IsMulCommutative ↥E := (Representation.isOffender_iff.mp hEoff).1.1
  let G₂ : Subgroup G := Group.maximalClassSeries G 2
  let G₃ : Subgroup G := Group.maximalClassSeries G 3
  let G₄ : Subgroup G := Group.maximalClassSeries G 4
  let G₅ : Subgroup G := Group.maximalClassSeries G 5
  let G₆ : Subgroup G := Group.maximalClassSeries G 6
  let G₇ : Subgroup G := Group.maximalClassSeries G 7
  have hG₂_eq : G₂ = _root_.commutator G := Group.maximalClassSeries_two G
  have hZ4 : Subgroup.upperCentralSeries G 4 = G₄ :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 4) (by omega)).symm
  have hZ3 : Subgroup.upperCentralSeries G 3 = G₅ :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 3) (by omega)).symm
  have hZ2 : Subgroup.upperCentralSeries G 2 = G₆ :=
    (hG.maximalClassSeries_sub_eq_upperCentralSeries hcard (j := 2) (by omega)).symm
  have hZ1 : Subgroup.center G = G₇ := (hG.maximalClassSeries_pred_eq_center hcard).symm
  have hG4_normE : G₄ ≤ Subgroup.normalizer (E : Set G) := by
    have h := upperCentralSeries_four_le_normalizer hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ4] at h
  have hcomm_G5_E : ⁅G₅, E⁆ = ⊥ := by
    have h := commutator_upperCentralSeries_three_eq_bot hG.isPGroup ρ hF hno hEq hwc
    rwa [hZ3] at h
  have hinf6_bot : G₆ ⊓ E = ⊥ := by
    have h := (inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot
      hG.isPGroup ρ hF hno hEq hwc).1
    rwa [hZ2] at h
  have hcomm_G6_E : ⁅G₆, E⁆ = ⊥ := by
    have h := (inf_upperCentralSeries_two_eq_bot_and_commutator_eq_bot
      hG.isPGroup ρ hF hno hEq hwc).2
    rwa [hZ2] at h
  -- G* = C_G(G_5 / G_7) = twoStepCentralizer G 4 (normal maximal subgroup of order p^7).
  let Gstar : Subgroup G := Group.twoStepCentralizer G 4
  have hGstar_norm : Gstar.Normal := Group.twoStepCentralizer_normal G 4
  have hG₂_le_Gstar : G₂ ≤ Gstar := hG₂_eq ▸ Group.commutator_le_twoStepCentralizer G 4
  have hcard_Gstar : Nat.card ↥Gstar = p ^ 7 :=
    hG.natCard_twoStepCentralizer hcard (by omega) (by omega) (by omega)
  -- Eq. (4.1): E ≤ G*.
  have hE_le_Gstar : E ≤ Gstar := by
    rw [Group.le_twoStepCentralizer_iff_commutator_le]
    have h5 : (⊤ : Subgroup G).lowerCentralSeries 4 = G₅ :=
      (Group.maximalClassSeries_add_two G 3).symm
    rw [h5, Subgroup.commutator_comm, hcomm_G5_E]; exact bot_le
  -- Eq. (4.2): G' is not abelian, hence Z(G') ≤ G_4.
  have hG'_nc : ¬ IsMulCommutative ↥(_root_.commutator G) := fun hcomm ↦ by
    obtain ⟨g, hg, hq⟩ := (Group.satisfiesQuadraticConjecture_iff p G).mp
      (satisfiesQuadraticConjecture_of_isMulCommutative_commutator hG.isPGroup hcomm) V ρ hF
    exact hno g hg hq
  have hZG'_le4 : (Subgroup.center ↥(_root_.commutator G)).map (_root_.commutator G).subtype ≤ G₄ :=
    center_commutator_map_le_maximalClassSeries_four hG hcard (by omega) hG'_nc
  have hno_Z1 : ∀ z ∈ G₇, ¬ ρ.IsQuadraticElem z := fun z hz hq ↦
    hno z (Subgroup.mem_ohm_of_pow_eq_one (hZ1.symm ▸ hz)
      (by rw [pow_one]; exact hq.pow_prime_eq_one hfaith)) hq
  -- Claim 1: E ≰ G_3.
  have hE_not_le3 : ¬ E ≤ G₃ := fun hE3 ↦ by
    have hcomm_3E_le7 : ⁅G₃, E⁆ ≤ G₇ := by
      have h33 : ⁅G₃, G₃⁆ ≤ G₇ := by
        rw [show ⁅G₃, G₃⁆ = ⁅G₃, G₄⁆ from
          hG.commutator_maximalClassSeries_self_eq hcard (by omega) 3]
        exact Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)
      exact (Subgroup.commutator_mono le_rfl hE3).trans h33
    have hcomm_3EE : ⁅⁅G₃, E⁆, E⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro x hx y _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp (hZ1.symm ▸ hcomm_3E_le7 hx) y).symm
    have hG3_normE : G₃ ≤ Subgroup.normalizer (E : Set G) :=
      hwc.mem_normalizer_of_commutator_commutator_eq_bot hcomm_3EE
    have hcomm_3E_bot : ⁅G₃, E⁆ = ⊥ := by
      have hleE := commutator_le_of_le_normalizer hG3_normE
      have hle76 : G₇ ≤ G₆ := Group.maximalClassSeries_antitone G (by omega)
      exact le_bot_iff.mp (hinf6_bot ▸ le_inf (hcomm_3E_le7.trans hle76) hleE)
    let ZG₃ : Subgroup G := (Subgroup.center ↥G₃).map G₃.subtype
    have hZG₃_norm : ZG₃.Normal := center_map_normal_of_normal G₃
    have hZG₃_comm : IsMulCommutative ↥ZG₃ := ⟨⟨fun x y ↦ Subtype.ext <| by
      rcases x.2 with ⟨a, ha, hax⟩; rcases y.2 with ⟨b, _, hby⟩
      change x.1 * y.1 = y.1 * x.1
      rw [← hax, ← hby]
      exact (congrArg (Subtype.val : ↥G₃ → G) (Subgroup.mem_center_iff.mp ha b)).symm⟩⟩
    have hE_le_ZG₃ : E ≤ ZG₃ := fun x hx ↦
      ⟨⟨x, hE3 hx⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext <|
        commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (hcomm_3E_bot ▸ Subgroup.commutator_mem_commutator y.2 hx)), rfl⟩
    exact not_isOffender_of_le_normal_abelian hG.isPGroup ρ hfaith hno hZG₃_comm hE_le_ZG₃ hEoff
  -- Claim 2: E ≰ G_2 = G'.
  have hE_not_le2 : ¬ E ≤ G₂ := fun hE2 ↦ by
    have hEG_eq : Subgroup.normalClosure (E : Set G) = G₂ := le_antisymm
      (Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr hE2))
      (hG₂_eq ▸ hG.commutator_le_of_normal_not_le_third fun hle ↦
        hE_not_le3 (Subgroup.subset_normalClosure.trans hle))
    have hcomm_E4_bot : ⁅G₄, E⁆ = ⊥ := by
      have hleE := commutator_le_of_le_normalizer hG4_normE
      have hle6 : ⁅G₄, E⁆ ≤ G₆ := (Subgroup.commutator_mono le_rfl hE2).trans
        (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
      exact le_bot_iff.mp (hinf6_bot ▸ le_inf hle6 hleE)
    have hcomm_24_bot : ⁅G₂, G₄⁆ = ⊥ := by
      rw [← hEG_eq]; exact commutator_normalClosure_eq_bot (by rwa [Subgroup.commutator_comm])
    have hG3_comm : IsMulCommutative ↥G₃ := by
      have h4le3 : G₄ ≤ G₃ := Group.maximalClassSeries_antitone G (by omega)
      have h3le2 : G₃ ≤ G₂ := Group.maximalClassSeries_antitone G (by omega)
      have hcomm43 : ⁅G₄, G₃⁆ = ⊥ := by
        rw [Subgroup.commutator_comm]
        exact le_bot_iff.mp ((Subgroup.commutator_mono h3le2 le_rfl).trans hcomm_24_bot.le)
      have hcard3 : Nat.card ↥G₃ = p ^ 5 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      have hcard4 : Nat.card ↥G₄ = p ^ 4 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      exact isMulCommutative_of_index_center_eq_prime h4le3 hcomm43 (by rw [hcard3, hcard4]; ring)
    have hsup_eq : E ⊔ G₃ = G₂ := by
      have hle : E ⊔ G₃ ≤ G₂ := sup_le hE2 (Group.maximalClassSeries_antitone G (by omega))
      have h3lt : G₃ < E ⊔ G₃ := lt_of_le_of_ne le_sup_right fun h ↦
        hE_not_le3 (le_sup_left.trans h.symm.le)
      have hcard3 : Nat.card ↥G₃ = p ^ 5 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      have hcard2 : Nat.card ↥G₂ = p ^ 6 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      have hcard_sup : Nat.card ↥(E ⊔ G₃) = p ^ 6 := by
        have hlt := natCard_lt_of_lt h3lt
        have hle' := natCard_le_of_le hle
        rw [hcard3] at hlt; rw [hcard2] at hle'
        obtain ⟨k, hk⟩ := (hG.isPGroup.to_subgroup (E ⊔ G₃)).exists_card_eq
        rw [hk] at hlt hle'
        have h5lt : 5 < k := by
          by_contra h; push Not at h
          exact hlt.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)
        have hk6 : k ≤ 6 := by
          by_contra h; push Not at h
          exact hle'.not_gt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h)
        rw [hk, show k = 6 by omega]
      exact eq_of_le_of_natCard_eq hle (hcard_sup.trans hcard2.symm)
    obtain ⟨g, hg, hq⟩ := exists_isQuadraticElem_center_of_normalClosure_eq_sup_abelian
      hG.isPGroup ρ hfaith hEq hG3_comm (hEG_eq.trans hsup_eq.symm)
    exact hno g hg hq
  -- Eq. (4.3): E^G = G* = E ⊔ G'.
  have hEG_eq_Gstar : Subgroup.normalClosure (E : Set G) = Gstar := by
    have hG₂_le_EG : G₂ ≤ Subgroup.normalClosure (E : Set G) :=
      hG₂_eq ▸ hG.commutator_le_of_normal_not_le_commutator fun hle ↦
        hE_not_le2 (hG₂_eq ▸ Subgroup.subset_normalClosure.trans hle)
    have hEG_le : Subgroup.normalClosure (E : Set G) ≤ Gstar :=
      Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr hE_le_Gstar)
    have h2lt : G₂ < Subgroup.normalClosure (E : Set G) := lt_of_le_of_ne hG₂_le_EG fun h ↦
      hE_not_le2 (Subgroup.subset_normalClosure.trans h.symm.le)
    have hcard2 : Nat.card ↥G₂ = p ^ 6 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hlt := natCard_lt_of_lt h2lt
    have hle' := natCard_le_of_le hEG_le
    rw [hcard2] at hlt; rw [hcard_Gstar] at hle'
    obtain ⟨k, hk⟩ := (hG.isPGroup.to_subgroup (Subgroup.normalClosure (E : Set G))).exists_card_eq
    rw [hk] at hlt hle'
    have h6lt : 6 < k := by
      by_contra h; push Not at h
      exact hlt.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)
    have hk7 : k ≤ 7 := by
      by_contra h; push Not at h
      exact hle'.not_gt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h)
    exact eq_of_le_of_natCard_eq hEG_le (by rw [hk, show k = 7 by omega, hcard_Gstar])
  have hGstar_eq_sup : Gstar = E ⊔ G₂ := by
    have hle : E ⊔ G₂ ≤ Gstar := sup_le hE_le_Gstar hG₂_le_Gstar
    have h2lt : G₂ < E ⊔ G₂ := lt_of_le_of_ne le_sup_right fun h ↦
      hE_not_le2 (le_sup_left.trans h.symm.le)
    have hcard2 : Nat.card ↥G₂ = p ^ 6 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hlt := natCard_lt_of_lt h2lt
    have hle' := natCard_le_of_le hle
    rw [hcard2] at hlt; rw [hcard_Gstar] at hle'
    obtain ⟨k, hk⟩ := (hG.isPGroup.to_subgroup (E ⊔ G₂)).exists_card_eq
    rw [hk] at hlt hle'
    have h6lt : 6 < k := by
      by_contra h; push Not at h
      exact hlt.not_ge (Nat.pow_le_pow_right (Fact.out : p.Prime).pos h)
    have hk7 : k ≤ 7 := by
      by_contra h; push Not at h
      exact hle'.not_gt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt h)
    exact (eq_of_le_of_natCard_eq hle (by rw [hk, show k = 7 by omega, hcard_Gstar])).symm
  -- Eq. (4.4): [E, G_3] ≠ 1.
  have hcomm_E_G3_ne : ⁅E, G₃⁆ ≠ ⊥ := fun hbot ↦ by
    have hEG_G3 : ⁅Gstar, G₃⁆ = ⊥ := hEG_eq_Gstar ▸ commutator_normalClosure_eq_bot hbot
    have h23 : ⁅G₂, G₃⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono hG₂_le_Gstar le_rfl).trans hEG_G3.le)
    have h22 : ⁅G₂, G₂⁆ = ⊥ := by
      rw [show ⁅G₂, G₂⁆ = ⁅G₂, G₃⁆ from
        hG.commutator_maximalClassSeries_self_eq hcard (by omega) 2]
      exact h23
    exact hG'_nc (isMulCommutative_of_commutator_self_eq_bot (hG₂_eq ▸ h22))
  -- Also [G_5, G*] = 1 (since [G_5, E] = 1).
  have hcomm_G5_Gstar : ⁅Gstar, G₅⁆ = ⊥ :=
    hEG_eq_Gstar ▸ commutator_normalClosure_eq_bot (by rwa [Subgroup.commutator_comm])
  -- Helper: if G_3 is abelian, G_4 centralizes G_2, and [E ⊓ G_2, G_2] ≠ 1, contradiction!
  have hcontra_of_G4_cent_G2 :
      ⁅G₂, G₄⁆ = ⊥ → ⁅E ⊓ G₂, G₂⁆ ≠ ⊥ → False := fun h24 hne ↦ by
    have h4le3 : G₄ ≤ G₃ := Group.maximalClassSeries_antitone G (by omega)
    have h3le2 : G₃ ≤ G₂ := Group.maximalClassSeries_antitone G (by omega)
    have hG3_comm : IsMulCommutative ↥G₃ := by
      have hcomm43 : ⁅G₄, G₃⁆ = ⊥ := by
        rw [Subgroup.commutator_comm]
        exact le_bot_iff.mp ((Subgroup.commutator_mono h3le2 le_rfl).trans h24.le)
      have hcard3 : Nat.card ↥G₃ = p ^ 5 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      have hcard4 : Nat.card ↥G₄ = p ^ 4 :=
        hG.natCard_maximalClassSeries hcard (by omega) (by omega)
      exact isMulCommutative_of_index_center_eq_prime h4le3 hcomm43 (by rw [hcard3, hcard4]; ring)
    have hcard2 : Nat.card ↥G₂ = p ^ 6 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard3 : Nat.card ↥G₃ = p ^ 5 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard4 : Nat.card ↥G₄ = p ^ 4 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hlem := natCard_commutator_mul_inf_centralizer_eq (p := p) h3le2 le_rfl hG3_comm
      (le_normalizer_of_normal G₂ G₃) (le_normalizer_of_normal G₂ G₃) (by rw [hcard2, hcard3]; ring)
    have h4_le_inf : G₄ ≤ G₃ ⊓ Subgroup.centralizer (G₂ : Set G) :=
      le_inf h4le3 fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
        commutatorElement_eq_one_iff_mul_comm.mp
          (Subgroup.mem_bot.mp (h24 ▸ Subgroup.commutator_mem_commutator hy hx))
    have hcard_32_le : Nat.card ↥⁅G₃, G₂⁆ ≤ p := by
      have hmul : Nat.card ↥⁅G₃, G₂⁆ * p ^ 4 ≤ p ^ 5 := by
        calc Nat.card ↥⁅G₃, G₂⁆ * p ^ 4
            = Nat.card ↥⁅G₃, G₂⁆ * Nat.card ↥G₄ := by rw [hcard4]
          _ ≤ Nat.card ↥⁅G₃, G₂⁆ * Nat.card ↥(G₃ ⊓ Subgroup.centralizer (G₂ : Set G)) :=
              Nat.mul_le_mul_left _ (natCard_le_of_le h4_le_inf)
          _ = p ^ 5 := hlem.trans hcard3
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hmul)
        (pow_pos (Fact.out : p.Prime).pos 4)
    have h32_le2 : ⁅G₃, G₂⁆ ≤ _root_.commutator G := by
      rw [← hG₂_eq, Subgroup.commutator_comm]
      exact (commutator_le_of_le_normalizer (le_normalizer_of_normal G₂ G₃)).trans h3le2
    have h32_le7 : ⁅G₃, G₂⁆ ≤ G₇ :=
      hG.le_maximalClassSeries_of_normal_le_commutator_of_card_le hcard h32_le2 (by omega)
        (by simpa using hcard_32_le)
    have h22_le7 : ⁅G₂, G₂⁆ ≤ G₇ := by
      rw [show ⁅G₂, G₂⁆ = ⁅G₂, G₃⁆ from
        hG.commutator_maximalClassSeries_self_eq hcard (by omega) 2, Subgroup.commutator_comm]
      exact h32_le7
    have hne7 : ⁅E ⊓ G₂, G₂⁆ ≤ G₇ := (Subgroup.commutator_mono inf_le_right le_rfl).trans h22_le7
    obtain ⟨a, ⟨haE, ha2⟩, b, hb2, hab_ne⟩ := exists_commutator_ne_one_of_commutator_ne_bot hne
    have hab7 : ⁅a, b⁆ ∈ G₇ := hne7 (Subgroup.commutator_mem_commutator ⟨haE, ha2⟩ hb2)
    have ha1 : a ≠ 1 := fun h ↦ hab_ne (by rw [h]; simp)
    have hca : ⁅a, b⁆ * a = a * ⁅a, b⁆ := (Subgroup.mem_center_iff.mp (hZ1.symm ▸ hab7) a).symm
    have hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆ := (Subgroup.mem_center_iff.mp (hZ1.symm ▸ hab7) b).symm
    exact hno_Z1 ⁅a, b⁆ hab7 (isQuadraticElem_commutator_of_mem_centralizer hp_odd ρ hfaith
      hab_ne hca hcb (hEquad.isQuadraticElem hfaith haE ha1))
  -- Case split on [E ⊓ G', G'] ≠ 1 vs [E ⊓ G', G'] = 1.
  by_cases hcase : ⁅E ⊓ G₂, G₂⁆ ≠ ⊥
  · -- Case 1: [E ⊓ G', G'] ≠ 1.
    -- Eq. (4.5): E ⊓ G' ≰ G_4.
    have hnot_le4 : ¬ E ⊓ G₂ ≤ G₄ := fun hle4 ↦ by
      have hle6 : ⁅E ⊓ G₂, G₂⁆ ≤ G₆ :=
        (Subgroup.commutator_mono hle4 le_rfl).trans
          (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
      obtain ⟨a, ⟨haE, ha2⟩, b, hb2, hab_ne⟩ := exists_commutator_ne_one_of_commutator_ne_bot hcase
      have hab6 : ⁅a, b⁆ ∈ G₆ := hle6 (Subgroup.commutator_mem_commutator ⟨haE, ha2⟩ hb2)
      have ha1 : a ≠ 1 := fun h ↦ hab_ne (by rw [h]; simp)
      have hca : ⁅a, b⁆ * a = a * ⁅a, b⁆ := commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (hcomm_G6_E ▸ Subgroup.commutator_mem_commutator hab6 haE))
      have h62_bot : ⁅G₆, G₂⁆ = ⊥ := le_bot_iff.mp <|
        (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega)).trans
          (hG.maximalClassSeries_eq_bot_of_ge hcard (i := 8) le_rfl).le
      have hcb : ⁅a, b⁆ * b = b * ⁅a, b⁆ := commutatorElement_eq_one_iff_mul_comm.mp
        (Subgroup.mem_bot.mp (h62_bot ▸ Subgroup.commutator_mem_commutator hab6 hb2))
      exact no_isQuadraticElem_upperCentralSeries_two hG.isPGroup ρ hF hno (hZ2.symm ▸ hab6)
        (isQuadraticElem_commutator_of_mem_centralizer hp_odd ρ hfaith hab_ne hca hcb
          (hEquad.isQuadraticElem hfaith haE ha1))
    -- Eq. (4.6): [(E ⊓ G')^G, G_4] = 1.
    have hcomm_EG2_4 : ⁅Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G), G₄⁆ = ⊥ := by
      have h1 : ⁅E ⊓ G₂, G₄⁆ = ⊥ := by
        have hleE : ⁅G₄, E ⊓ G₂⁆ ≤ E :=
          (Subgroup.commutator_mono le_rfl inf_le_left).trans
            (commutator_le_of_le_normalizer hG4_normE)
        have hle6 : ⁅E ⊓ G₂, G₄⁆ ≤ G₆ :=
          (Subgroup.commutator_mono inf_le_right le_rfl).trans
            (Group.commutator_maximalClassSeries_le_add G (by omega) (by omega))
        rw [Subgroup.commutator_comm] at hleE
        exact le_bot_iff.mp (hinf6_bot ▸ le_inf hle6 hleE)
      exact commutator_normalClosure_eq_bot h1
    -- Claim: E ⊓ G' ≤ G_3.
    have hinf2_le3 : E ⊓ G₂ ≤ G₃ := by
      by_contra hnot3
      have hG₂_le_nc : G₂ ≤ Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G) := by
        have h1 := hG.commutator_le_of_normal_not_le_third
          (N := Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G)) fun hle ↦
            hnot3 (Subgroup.subset_normalClosure.trans hle)
        rwa [← hG₂_eq] at h1
      have hnc_eq2 : Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G) = G₂ := le_antisymm
        (Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr inf_le_right)) hG₂_le_nc
      exact hcontra_of_G4_cent_G2 (hnc_eq2 ▸ hcomm_EG2_4) hcase
    -- Eq. (4.7): (E ⊓ G')^G = G_3.
    have hnc_eq3 : Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G) = G₃ := by
      have hle3 : Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G) ≤ G₃ :=
        Subgroup.normalClosure_le_normal (SetLike.coe_subset_coe.mpr hinf2_le3)
      have hle2 : Subgroup.normalClosure ((E ⊓ G₂ : Subgroup G) : Set G) ≤ _root_.commutator G :=
        hG₂_eq ▸ hle3.trans (Group.maximalClassSeries_antitone G (by omega))
      obtain ⟨k, hk2, hkn, hk_eq⟩ :=
        hG.eq_maximalClassSeries_of_normal_le_commutator hcard hle2
      have hk3 : k = 3 := by
        have h3le : 3 ≤ k := by
          by_contra hlt; push Not at hlt
          have h2 : k = 2 := by omega
          have hcard_le := natCard_le_of_le (hk_eq ▸ hle3)
          rw [h2, hG.natCard_maximalClassSeries hcard (by omega) (by omega),
            hG.natCard_maximalClassSeries hcard (by omega) (by omega)] at hcard_le
          have hlt' : p ^ 5 < p ^ 6 := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
          exact hlt'.not_ge hcard_le
        have hlt4 : k < 4 := by
          by_contra hge; push Not at hge
          exact hnot_le4 (Subgroup.subset_normalClosure.trans
            (hk_eq.symm ▸ Group.maximalClassSeries_antitone G hge))
        omega
      exact hk_eq.trans (by rw [hk3])
    -- Hence G_3 is abelian!
    have hG3_comm : IsMulCommutative ↥G₃ := by
      apply isMulCommutative_of_commutator_self_eq_bot
      rw [show ⁅G₃, G₃⁆ = ⁅G₃, G₄⁆ from
        hG.commutator_maximalClassSeries_self_eq hcard (by omega) 3]
      exact hnc_eq3 ▸ hcomm_EG2_4
    -- Eq. (4.8): [G', G_4] ≤ G_7.
    have hcard2 : Nat.card ↥G₂ = p ^ 6 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard3 : Nat.card ↥G₃ = p ^ 5 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard4 : Nat.card ↥G₄ = p ^ 4 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard5 : Nat.card ↥G₅ = p ^ 3 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have h3le2 : G₃ ≤ G₂ := Group.maximalClassSeries_antitone G (by omega)
    have h4le3 : G₄ ≤ G₃ := Group.maximalClassSeries_antitone G (by omega)
    have h5le4 : G₅ ≤ G₄ := Group.maximalClassSeries_antitone G (by omega)
    have hcomm_G2_G4_card : Nat.card ↥⁅G₄, G₂⁆ ≤ p := by
      have hlem := natCard_commutator_mul_inf_centralizer_eq (p := p) h3le2 h4le3 hG3_comm
        (le_normalizer_of_normal G₂ G₃) (le_normalizer_of_normal G₂ G₄)
        (by rw [hcard2, hcard3]; ring)
      have h5le : G₅ ≤ G₄ ⊓ Subgroup.centralizer (G₂ : Set G) :=
        le_inf h5le4 fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
            (hcomm_G5_Gstar ▸ Subgroup.commutator_mem_commutator (hG₂_le_Gstar hy) hx))
      have hmul : Nat.card ↥⁅G₄, G₂⁆ * p ^ 3 ≤ p ^ 4 := by
        calc Nat.card ↥⁅G₄, G₂⁆ * p ^ 3
            = Nat.card ↥⁅G₄, G₂⁆ * Nat.card ↥G₅ := by rw [hcard5]
          _ ≤ Nat.card ↥⁅G₄, G₂⁆ * Nat.card ↥(G₄ ⊓ Subgroup.centralizer (G₂ : Set G)) :=
              Nat.mul_le_mul_left _ (natCard_le_of_le h5le)
          _ = p ^ 4 := hlem.trans hcard4
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hmul)
        (pow_pos (Fact.out : p.Prime).pos 3)
    have hcomm_G4_G2_le7 : ⁅G₄, G₂⁆ ≤ G₇ := by
      have h42_le2 : ⁅G₄, G₂⁆ ≤ _root_.commutator G := by
        rw [← hG₂_eq, Subgroup.commutator_comm]
        exact (commutator_le_of_le_normalizer (le_normalizer_of_normal G₂ G₄)).trans
          (h4le3.trans h3le2)
      exact hG.le_maximalClassSeries_of_normal_le_commutator_of_card_le hcard h42_le2 (by omega)
        (by simpa using hcomm_G2_G4_card)
    -- Let K = E ⊔ G_3; show |K| = p * |G_3| so Lemma 4.9 applies to K with A = G_3, B = G_4.
    let K : Subgroup G := E ⊔ G₃
    have hE_inf_G3 : E ⊓ G₃ = E ⊓ G₂ := le_antisymm
      (inf_le_inf_left E h3le2) (le_inf inf_le_left hinf2_le3)
    have hcard_K : Nat.card ↥K = p * Nat.card ↥G₃ := by
      have hG3_norm_E : E ≤ Subgroup.normalizer (G₃ : Set G) := le_normalizer_of_normal E G₃
      have hG2_norm_E : E ≤ Subgroup.normalizer (G₂ : Set G) := le_normalizer_of_normal E G₂
      have := Subgroup.normal_subgroupOf_of_le_normalizer hG3_norm_E
      have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hG3_norm_E
      have := Subgroup.normal_subgroupOf_of_le_normalizer hG2_norm_E
      have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hG2_norm_E
      have hrel3 : G₃.relIndex K = G₃.relIndex E :=
        Nat.card_congr
          (QuotientGroup.quotientInfEquivProdNormalizerQuotient E G₃ hG3_norm_E).toEquiv.symm
      have hrel2 : G₂.relIndex Gstar = G₂.relIndex E := by
        rw [hGstar_eq_sup]
        exact Nat.card_congr
          (QuotientGroup.quotientInfEquivProdNormalizerQuotient E G₂ hG2_norm_E).toEquiv.symm
      have hrel_eq : G₃.relIndex E = G₂.relIndex E := by
        have h1 : G₃.relIndex E * Nat.card ↥(E ⊓ G₃) = Nat.card ↥E := by
          simpa [inf_comm] using Subgroup.relIndex_mul_card G₃ E
        have h2 : G₂.relIndex E * Nat.card ↥(E ⊓ G₂) = Nat.card ↥E := by
          simpa [inf_comm] using Subgroup.relIndex_mul_card G₂ E
        rw [hE_inf_G3] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.trans h2.symm)
      have hrel2_eq : G₂.relIndex Gstar = p := by
        have h := Subgroup.relIndex_mul_card G₂ Gstar
        rw [inf_eq_left.mpr hG₂_le_Gstar, hcard2, hcard_Gstar] at h
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos 6)
          (by simpa [pow_succ'] using h)
      have h1 : G₃.relIndex K * Nat.card ↥G₃ = Nat.card ↥K := by
        have h := Subgroup.relIndex_mul_card G₃ K
        rwa [inf_eq_left.mpr (le_sup_right : G₃ ≤ K)] at h
      rw [← h1, hrel3, hrel_eq, ← hrel2, hrel2_eq]
    have hcomm_G4_K_card : Nat.card ↥⁅G₄, K⁆ ≤ p := by
      have hlem := natCard_commutator_mul_inf_centralizer_eq (p := p) (le_sup_right : G₃ ≤ K) h4le3
        hG3_comm (le_normalizer_of_normal K G₃) (le_normalizer_of_normal K G₄) hcard_K
      have hK_le_Gstar : K ≤ Gstar := sup_le hE_le_Gstar (h3le2.trans hG₂_le_Gstar)
      have h5le : G₅ ≤ G₄ ⊓ Subgroup.centralizer (K : Set G) :=
        le_inf h5le4 fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
            (hcomm_G5_Gstar ▸ Subgroup.commutator_mem_commutator (hK_le_Gstar hy) hx))
      have hmul : Nat.card ↥⁅G₄, K⁆ * p ^ 3 ≤ p ^ 4 := by
        calc Nat.card ↥⁅G₄, K⁆ * p ^ 3
            = Nat.card ↥⁅G₄, K⁆ * Nat.card ↥G₅ := by rw [hcard5]
          _ ≤ Nat.card ↥⁅G₄, K⁆ * Nat.card ↥(G₄ ⊓ Subgroup.centralizer (K : Set G)) :=
              Nat.mul_le_mul_left _ (natCard_le_of_le h5le)
          _ = p ^ 4 := hlem.trans hcard4
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hmul)
        (pow_pos (Fact.out : p.Prime).pos 3)
    -- Eq. (4.9): [G*, G_4] ≤ G_6.
    have hK4_le4 : ⁅K, G₄⁆ ≤ G₄ := commutator_le_of_le_normalizer (le_normalizer_of_normal K G₄)
    have h24_le4 : ⁅G₂, G₄⁆ ≤ G₄ := commutator_le_of_le_normalizer (le_normalizer_of_normal G₂ G₄)
    have hGstar_eq_KG2 : Gstar = K ⊔ G₂ := le_antisymm
      (hGstar_eq_sup ▸ sup_le_sup_right le_sup_left G₂)
      (sup_le (sup_le hE_le_Gstar (h3le2.trans hG₂_le_Gstar)) hG₂_le_Gstar)
    have hGstar_G4_le_N : ⁅Gstar, G₄⁆ ≤ ⁅K, G₄⁆ ⊔ ⁅G₂, G₄⁆ :=
      hGstar_eq_KG2 ▸ commutator_sup_le_sup_commutator K G₂ G₄
    have hcomm_N_bot : ⁅⁅K, G₄⁆, ⁅G₂, G₄⁆⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono (hK4_le4.trans h4le3) (h24_le4.trans h4le3)).trans
        (commutator_self_eq_bot_of_isMulCommutative hG3_comm).le)
    have hcard_Gstar_G4 : Nat.card ↥⁅Gstar, G₄⁆ ≤ p ^ 2 := by
      calc Nat.card ↥⁅Gstar, G₄⁆ ≤ Nat.card ↥(⁅K, G₄⁆ ⊔ ⁅G₂, G₄⁆) := natCard_le_of_le hGstar_G4_le_N
        _ ≤ Nat.card ↥⁅K, G₄⁆ * Nat.card ↥⁅G₂, G₄⁆ :=
            natCard_sup_le_mul_of_commutator_eq_bot hcomm_N_bot
        _ = Nat.card ↥⁅G₄, K⁆ * Nat.card ↥⁅G₄, G₂⁆ := by
            rw [Subgroup.commutator_comm K G₄, Subgroup.commutator_comm G₂ G₄]
        _ ≤ p * p := Nat.mul_le_mul hcomm_G4_K_card hcomm_G2_G4_card
        _ = p ^ 2 := (sq p).symm
    have hGstar_G4_le6 : ⁅Gstar, G₄⁆ ≤ G₆ := by
      have hle2 : ⁅Gstar, G₄⁆ ≤ _root_.commutator G :=
        hG₂_eq ▸ (commutator_le_of_le_normalizer (le_normalizer_of_normal Gstar G₄)).trans
          (h4le3.trans h3le2)
      exact hG.le_maximalClassSeries_of_normal_le_commutator_of_card_le hcard hle2 (by omega)
        (by simpa using hcard_Gstar_G4)
    have hE_G4_bot : ⁅E, G₄⁆ = ⊥ := by
      have hle6 : ⁅E, G₄⁆ ≤ G₆ :=
        (Subgroup.commutator_mono hE_le_Gstar le_rfl).trans hGstar_G4_le6
      have hleE : ⁅G₄, E⁆ ≤ E := commutator_le_of_le_normalizer hG4_normE
      rw [Subgroup.commutator_comm] at hleE
      exact le_bot_iff.mp (hinf6_bot ▸ le_inf hle6 hleE)
    have hG2_G4_bot : ⁅G₂, G₄⁆ = ⊥ := by
      have hGstar_G4_bot : ⁅Gstar, G₄⁆ = ⊥ :=
        hEG_eq_Gstar ▸ commutator_normalClosure_eq_bot hE_G4_bot
      exact le_bot_iff.mp ((Subgroup.commutator_mono hG₂_le_Gstar le_rfl).trans hGstar_G4_bot.le)
    exact hcontra_of_G4_cent_G2 hG2_G4_bot hcase
  · -- Case 2: [E ⊓ G', G'] = 1.
    push Not at hcase
    -- E ⊓ G' ≤ Z(G*) ≤ Z(G') ≤ G_4, hence Eq. (4.10): E ⊓ G' = E ⊓ G_4.
    let ZGstar : Subgroup G := (Subgroup.center ↥Gstar).map Gstar.subtype
    have hZGstar_norm : ZGstar.Normal := center_map_normal_of_normal Gstar
    have hinf2_le_ZGstar : E ⊓ G₂ ≤ ZGstar := fun x ⟨hxE, hx2⟩ ↦ by
      refine ⟨⟨x, hE_le_Gstar hxE⟩, Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext ?_, rfl⟩
      have hle : Gstar ≤ Subgroup.centralizer ({x} : Set G) := by
        rw [hGstar_eq_sup]
        refine sup_le ?_ ?_
        · intro a ha
          rw [Subgroup.mem_centralizer_iff]; intro z hz
          rw [Set.mem_singleton_iff.mp hz]
          exact congrArg (Subtype.val : ↥E → G) (@mul_comm' ↥E _ hEcomm ⟨x, hxE⟩ ⟨a, ha⟩)
        · intro b hb
          rw [Subgroup.mem_centralizer_iff]; intro z hz
          rw [Set.mem_singleton_iff.mp hz]
          exact commutatorElement_eq_one_iff_mul_comm.mp
            (Subgroup.mem_bot.mp (hcase ▸ Subgroup.commutator_mem_commutator ⟨hxE, hx2⟩ hb))
      exact (Subgroup.mem_centralizer_iff.mp (hle y.2) x rfl).symm
    have hZGstar_inf2_le_ZG' : ZGstar ⊓ G₂ ≤
        (Subgroup.center ↥(_root_.commutator G)).map (_root_.commutator G).subtype := by
      rintro _ ⟨⟨⟨y, _⟩, hyZ, rfl⟩, hx2⟩
      refine ⟨⟨y, hG₂_eq ▸ hx2⟩, Subgroup.mem_center_iff.mpr fun z ↦ Subtype.ext ?_, rfl⟩
      exact congrArg (Subtype.val : ↥Gstar → G)
        (Subgroup.mem_center_iff.mp hyZ ⟨z.1, hG₂_le_Gstar (hG₂_eq.symm ▸ z.2)⟩)
    have hinf2_le4 : E ⊓ G₂ ≤ G₄ :=
      (le_inf hinf2_le_ZGstar inf_le_right).trans (hZGstar_inf2_le_ZG'.trans hZG'_le4)
    have h4le2 : G₄ ≤ G₂ := Group.maximalClassSeries_antitone G (by omega)
    have h3le2 : G₃ ≤ G₂ := Group.maximalClassSeries_antitone G (by omega)
    have h4le3 : G₄ ≤ G₃ := Group.maximalClassSeries_antitone G (by omega)
    have h5le4 : G₅ ≤ G₄ := Group.maximalClassSeries_antitone G (by omega)
    have h6le5 : G₆ ≤ G₅ := Group.maximalClassSeries_antitone G (by omega)
    have hE_inf2_eq4 : E ⊓ G₂ = E ⊓ G₄ := le_antisymm
      (le_inf inf_le_left hinf2_le4) (inf_le_inf_left E h4le2)
    have hcard2 : Nat.card ↥G₂ = p ^ 6 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard3 : Nat.card ↥G₃ = p ^ 5 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard4 : Nat.card ↥G₄ = p ^ 4 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard5 : Nat.card ↥G₅ = p ^ 3 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    have hcard6 : Nat.card ↥G₆ = p ^ 2 := hG.natCard_maximalClassSeries hcard (by omega) (by omega)
    -- |E ⊓ G_4| ≥ p^2 (from |E| ≥ p^3 by Lemma 2.5(2) and |E : E ⊓ G'| = p).
    have hE_ge3 : p ^ 3 ≤ Nat.card ↥E :=
      prime_cube_le_card_of_weaklyClosed_isOffender hG.isPGroup ρ hF hno hEoff hwc
    have hcard_E_inf2 : p * Nat.card ↥(E ⊓ G₂) = Nat.card ↥E := by
      have hG2_norm_E : E ≤ Subgroup.normalizer (G₂ : Set G) := le_normalizer_of_normal E G₂
      have := Subgroup.normal_subgroupOf_of_le_normalizer hG2_norm_E
      have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hG2_norm_E
      have hrel : G₂.relIndex Gstar = G₂.relIndex E := by
        rw [hGstar_eq_sup]
        exact Nat.card_congr
          (QuotientGroup.quotientInfEquivProdNormalizerQuotient E G₂ hG2_norm_E).toEquiv.symm
      have hrel_p : G₂.relIndex Gstar = p := by
        have h := Subgroup.relIndex_mul_card G₂ Gstar
        rw [inf_eq_left.mpr hG₂_le_Gstar, hcard2, hcard_Gstar] at h
        exact Nat.eq_of_mul_eq_mul_right (pow_pos (Fact.out : p.Prime).pos 6)
          (by simpa [pow_succ'] using h)
      have hmul : G₂.relIndex E * Nat.card ↥(E ⊓ G₂) = Nat.card ↥E := by
        simpa [inf_comm] using Subgroup.relIndex_mul_card G₂ E
      rwa [← hrel, hrel_p] at hmul
    have hinf4_ge2 : p ^ 2 ≤ Nat.card ↥(E ⊓ G₄) := by
      rw [← hE_inf2_eq4]
      have hmul : p * p ^ 2 ≤ p * Nat.card ↥(E ⊓ G₂) := by
        rw [hcard_E_inf2, ← pow_succ']; exact hE_ge3
      exact Nat.le_of_mul_le_mul_left hmul (Fact.out : p.Prime).pos
    -- E ⊓ G_4 ≰ G_5 (since E ⊓ G_6 = 1 and |G_5 / G_6| = p).
    have hnot_le5 : ¬ E ⊓ G₂ ≤ G₅ := fun hle5 ↦ by
      have hcard_le : Nat.card ↥(E ⊓ G₅) * Nat.card ↥G₆ ≤ Nat.card ↥G₅ :=
        natCard_inf_le_quotient_of_inf_eq_bot h6le5 (by rwa [inf_comm])
      rw [hcard5, hcard6] at hcard_le
      have hle_p : Nat.card ↥(E ⊓ G₅) ≤ p :=
        Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hcard_le)
          (pow_pos (Fact.out : p.Prime).pos 2)
      have h4_le_5 : E ⊓ G₄ ≤ E ⊓ G₅ := hE_inf2_eq4 ▸ le_inf inf_le_left hle5
      have hp2_le_p : p ^ 2 ≤ p := hinf4_ge2.trans ((natCard_le_of_le h4_le_5).trans hle_p)
      have : p < p ^ 2 := by nlinarith [(Fact.out : p.Prime).one_lt]
      exact this.not_ge hp2_le_p
    -- Hence Z(G*) ⊓ G' = G_4, so G_4 ≤ Z(G*) and Z(G') = G_4!
    have hZGstar_inf2_eq4 : ZGstar ⊓ G₂ = G₄ := by
      have hle2 : ZGstar ⊓ G₂ ≤ _root_.commutator G := hG₂_eq ▸ inf_le_right
      obtain ⟨k, hk2, hkn, hk_eq⟩ :=
        hG.eq_maximalClassSeries_of_normal_le_commutator hcard hle2
      have hle4 : ZGstar ⊓ G₂ ≤ G₄ := hZGstar_inf2_le_ZG'.trans hZG'_le4
      have hk4 : k = 4 := by
        have h4le : 4 ≤ k := by
          by_contra hlt; push Not at hlt
          have hcard_le := natCard_le_of_le (hk_eq ▸ hle4)
          rw [hG.natCard_maximalClassSeries hcard (by omega) (by omega), hcard4] at hcard_le
          have hlt' : p ^ 4 < p ^ (8 - k) :=
            Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
          exact hlt'.not_ge hcard_le
        have hlt5 : k < 5 := by
          by_contra hge; push Not at hge
          exact hnot_le5 ((le_inf hinf2_le_ZGstar inf_le_right).trans
            (hk_eq.symm ▸ Group.maximalClassSeries_antitone G hge))
        omega
      exact hk_eq.trans (by rw [hk4])
    have hG4_le_ZGstar : G₄ ≤ ZGstar := hZGstar_inf2_eq4 ▸ inf_le_left
    have hcomm_G4_Gstar : ⁅Gstar, G₄⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]
      intro a ha b hb
      rcases hG4_le_ZGstar hb with ⟨y, hyZ, rfl⟩
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
      exact congrArg (Subtype.val : ↥Gstar → G) (Subgroup.mem_center_iff.mp hyZ ⟨a, ha⟩)
    -- Hence G_3 is abelian.
    have hG3_comm : IsMulCommutative ↥G₃ := by
      have hcomm43 : ⁅G₄, G₃⁆ = ⊥ := by
        rw [Subgroup.commutator_comm]
        exact le_bot_iff.mp
          ((Subgroup.commutator_mono (h3le2.trans hG₂_le_Gstar) le_rfl).trans hcomm_G4_Gstar.le)
      exact isMulCommutative_of_index_center_eq_prime h4le3 hcomm43 (by rw [hcard3, hcard4]; ring)
    -- Let K = E ⊔ G_3; |K| = p * |G_3| since E ⊓ G_3 = E ⊓ G_2.
    let K : Subgroup G := E ⊔ G₃
    have hE_inf_G3 : E ⊓ G₃ = E ⊓ G₂ := le_antisymm
      (inf_le_inf_left E h3le2) (le_inf inf_le_left (hinf2_le4.trans h4le3))
    have hcard_K : Nat.card ↥K = p * Nat.card ↥G₃ := by
      have hG3_norm_E : E ≤ Subgroup.normalizer (G₃ : Set G) := le_normalizer_of_normal E G₃
      have := Subgroup.normal_subgroupOf_of_le_normalizer hG3_norm_E
      have := Subgroup.normal_subgroupOf_sup_of_le_normalizer hG3_norm_E
      have hrel3 : G₃.relIndex K = G₃.relIndex E :=
        Nat.card_congr
          (QuotientGroup.quotientInfEquivProdNormalizerQuotient E G₃ hG3_norm_E).toEquiv.symm
      have hrel3_p : G₃.relIndex E = p := by
        have h1 : G₃.relIndex E * Nat.card ↥(E ⊓ G₃) = Nat.card ↥E := by
          simpa [inf_comm] using Subgroup.relIndex_mul_card G₃ E
        rw [hE_inf_G3, ← hcard_E_inf2] at h1
        exact Nat.eq_of_mul_eq_mul_right Nat.card_pos h1
      have h1 : G₃.relIndex K * Nat.card ↥G₃ = Nat.card ↥K := by
        have h := Subgroup.relIndex_mul_card G₃ K
        rwa [inf_eq_left.mpr (le_sup_right : G₃ ≤ K)] at h
      rw [← h1, hrel3, hrel3_p]
    -- Apply Lemma 4.9 to K (A = B = G_3) and to G_2 (A = B = G_3).
    have hK_le_Gstar : K ≤ Gstar := sup_le hE_le_Gstar (h3le2.trans hG₂_le_Gstar)
    have hcomm_G3_K_card : Nat.card ↥⁅G₃, K⁆ ≤ p := by
      have hlem := natCard_commutator_mul_inf_centralizer_eq (p := p) (le_sup_right : G₃ ≤ K)
        le_rfl hG3_comm (le_normalizer_of_normal K G₃) (le_normalizer_of_normal K G₃) hcard_K
      have h4le : G₄ ≤ G₃ ⊓ Subgroup.centralizer (K : Set G) :=
        le_inf h4le3 fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
            (hcomm_G4_Gstar ▸ Subgroup.commutator_mem_commutator (hK_le_Gstar hy) hx))
      have hmul : Nat.card ↥⁅G₃, K⁆ * p ^ 4 ≤ p ^ 5 := by
        calc Nat.card ↥⁅G₃, K⁆ * p ^ 4
            = Nat.card ↥⁅G₃, K⁆ * Nat.card ↥G₄ := by rw [hcard4]
          _ ≤ Nat.card ↥⁅G₃, K⁆ * Nat.card ↥(G₃ ⊓ Subgroup.centralizer (K : Set G)) :=
              Nat.mul_le_mul_left _ (natCard_le_of_le h4le)
          _ = p ^ 5 := hlem.trans hcard3
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hmul)
        (pow_pos (Fact.out : p.Prime).pos 4)
    have hcomm_G3_G2_card : Nat.card ↥⁅G₃, G₂⁆ ≤ p := by
      have hlem := natCard_commutator_mul_inf_centralizer_eq (p := p) h3le2 le_rfl hG3_comm
        (le_normalizer_of_normal G₂ G₃) (le_normalizer_of_normal G₂ G₃)
        (by rw [hcard2, hcard3]; ring)
      have h4le : G₄ ≤ G₃ ⊓ Subgroup.centralizer (G₂ : Set G) :=
        le_inf h4le3 fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun y hy ↦
          commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp
            (hcomm_G4_Gstar ▸ Subgroup.commutator_mem_commutator (hG₂_le_Gstar hy) hx))
      have hmul : Nat.card ↥⁅G₃, G₂⁆ * p ^ 4 ≤ p ^ 5 := by
        calc Nat.card ↥⁅G₃, G₂⁆ * p ^ 4
            = Nat.card ↥⁅G₃, G₂⁆ * Nat.card ↥G₄ := by rw [hcard4]
          _ ≤ Nat.card ↥⁅G₃, G₂⁆ * Nat.card ↥(G₃ ⊓ Subgroup.centralizer (G₂ : Set G)) :=
              Nat.mul_le_mul_left _ (natCard_le_of_le h4le)
          _ = p ^ 5 := hlem.trans hcard3
      exact Nat.le_of_mul_le_mul_right (by simpa [pow_succ'] using hmul)
        (pow_pos (Fact.out : p.Prime).pos 4)
    -- Hence [G*, G_3] ≤ [K, G_3] ⊔ [G', G_3] has order ≤ p^2, so [G*, G_3] ≤ G_6!
    have hK3_le3 : ⁅K, G₃⁆ ≤ G₃ := commutator_le_of_le_normalizer (le_normalizer_of_normal K G₃)
    have h23_le3 : ⁅G₂, G₃⁆ ≤ G₃ := commutator_le_of_le_normalizer (le_normalizer_of_normal G₂ G₃)
    have hGstar_eq_KG2 : Gstar = K ⊔ G₂ := le_antisymm
      (hGstar_eq_sup ▸ sup_le_sup_right le_sup_left G₂) (sup_le hK_le_Gstar hG₂_le_Gstar)
    have hGstar_G3_le_N : ⁅Gstar, G₃⁆ ≤ ⁅K, G₃⁆ ⊔ ⁅G₂, G₃⁆ :=
      hGstar_eq_KG2 ▸ commutator_sup_le_sup_commutator K G₂ G₃
    have hcomm_N_bot : ⁅⁅K, G₃⁆, ⁅G₂, G₃⁆⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono hK3_le3 h23_le3).trans
        (commutator_self_eq_bot_of_isMulCommutative hG3_comm).le)
    have hcard_Gstar_G3 : Nat.card ↥⁅Gstar, G₃⁆ ≤ p ^ 2 := by
      calc Nat.card ↥⁅Gstar, G₃⁆ ≤ Nat.card ↥(⁅K, G₃⁆ ⊔ ⁅G₂, G₃⁆) := natCard_le_of_le hGstar_G3_le_N
        _ ≤ Nat.card ↥⁅K, G₃⁆ * Nat.card ↥⁅G₂, G₃⁆ :=
            natCard_sup_le_mul_of_commutator_eq_bot hcomm_N_bot
        _ = Nat.card ↥⁅G₃, K⁆ * Nat.card ↥⁅G₃, G₂⁆ := by
            rw [Subgroup.commutator_comm K G₃, Subgroup.commutator_comm G₂ G₃]
        _ ≤ p * p := Nat.mul_le_mul hcomm_G3_K_card hcomm_G3_G2_card
        _ = p ^ 2 := (sq p).symm
    have hGstar_G3_le6 : ⁅Gstar, G₃⁆ ≤ G₆ := by
      have hle2 : ⁅Gstar, G₃⁆ ≤ _root_.commutator G :=
        hG₂_eq ▸ (commutator_le_of_le_normalizer (le_normalizer_of_normal Gstar G₃)).trans h3le2
      exact hG.le_maximalClassSeries_of_normal_le_commutator_of_card_le hcard hle2 (by omega)
        (by simpa using hcard_Gstar_G3)
    have hG3_E_le6 : ⁅G₃, E⁆ ≤ G₆ := by
      rw [Subgroup.commutator_comm]
      exact (Subgroup.commutator_mono hE_le_Gstar le_rfl).trans hGstar_G3_le6
    have hG3_EE_bot : ⁅⁅G₃, E⁆, E⁆ = ⊥ :=
      le_bot_iff.mp ((Subgroup.commutator_mono hG3_E_le6 le_rfl).trans hcomm_G6_E.le)
    have hG3_normE : G₃ ≤ Subgroup.normalizer (E : Set G) :=
      hwc.mem_normalizer_of_commutator_commutator_eq_bot hG3_EE_bot
    have hE_G3_bot : ⁅E, G₃⁆ = ⊥ := by
      have hleE := commutator_le_of_le_normalizer hG3_normE
      rw [Subgroup.commutator_comm]
      exact le_bot_iff.mp (hinf6_bot ▸ le_inf hG3_E_le6 hleE)
    exact hcomm_E_G3_ne hE_G3_bot

end Theorem410

end Papers.arxiv_2309_10474

end
