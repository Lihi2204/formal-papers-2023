module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Aistleitner, Lorenz Frühwirth,
   Joscha Prochno, "Diophantine conditions in the law of the iterated logarithm for lacunary
   systems", arXiv:2310.20257, https://arxiv.org/abs/2310.20257, DOI:
   https://doi.org/10.1007/s00440-024-01272-6. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2310_20257.DiophantineCrossBlock

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Intra-Block Dyadic Diophantine Analysis and Optimal Logarithmic-Saving Bound

This module completes the two-variable linear Diophantine analysis in Section 2 of
Christoph Aistleitner, Lorenz Frühwirth, and Joscha Prochno, *Diophantine conditions in the law
of the iterated logarithm for lacunary systems* (`arXiv:2310.20257`,
`LiL_Lacunary.tex`),
establishing the intra-block dyadic regimes `(iii)(a)` and `(iii)(b)` of Lemma 2 and the uniform
logarithmic-saving Diophantine estimate `L(N, a, b, c) = O(N / (log N)^{1 - ε})` (Corollary 4).

## Main declarations

* `Papers.arxiv_2310_20257.intCast_eq_superScale_mul_zpow_sub_one_iff`,
  `Papers.arxiv_2310_20257.exists_abs_card_block_nSeq_sub_le_of_div_eq_two_zpow`,
  `Papers.arxiv_2310_20257.card_block_nSeq_le_of_div_eq_two_zpow_of_forall_ne`: intra-block
  resonant `(iii)(a)` and non-resonant `(iii)(b)` regimes of Lemma 2.
* `Papers.arxiv_2310_20257.exists_diophantineCount_nSeq_le`,
  `Papers.arxiv_2310_20257.exists_diophantineCount_nSeq_le_of_ne_or_ne_zero`,
  `Papers.arxiv_2310_20257.exists_diophantineCount_nSeq_chooseR_le`,
  `Papers.arxiv_2310_20257.isBigO_diophantineCount_nSeq`,
  `Papers.arxiv_2310_20257.exists_diophantine_witness_half`: Corollary 4 uniform
  `O(N / (log N)^{1 - ε})` Diophantine bounds and concrete active witness at `ε = 1 / 2`.

## Source correspondence

* `arXiv:2310.20257`, `LiL_Lacunary.tex`, Section 2:
  - `\label{lemma_dio}` (Lemma 2(iii)(a)–(b)): `intCast_eq_superScale_mul_zpow_sub_one_iff`,
    `exists_abs_card_block_nSeq_sub_le_of_div_eq_two_zpow`,
    `card_block_nSeq_le_of_div_eq_two_zpow_of_forall_ne`.
  - `\label{cor_dio}` (Corollary 4) & `\label{dio_LIL_2}`: `exists_diophantineCount_nSeq_le`,
    `exists_diophantineCount_nSeq_le_of_ne_or_ne_zero`,
    `exists_diophantineCount_nSeq_chooseR_le`, `isBigO_diophantineCount_nSeq`,
    `exists_diophantine_witness_half`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_20257

private lemma card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    s.card = (s.filter p).card + (s.filter fun x ↦ ¬ p x).card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x ↦ ¬ p x) :=
    Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
      (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  have hunion : s = s.filter p ∪ s.filter (fun x ↦ ¬ p x) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; by_cases h : p x <;> simp [h]
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

private lemma card_prod_self_swap (S : Finset ℕ) (n : ℕ → ℕ) (a b : ℕ) (c : ℤ) :
    ((S ×ˢ S).filter fun p ↦ (a : ℤ) * (n p.1 : ℤ) - (b : ℤ) * (n p.2 : ℤ) = c).card =
      ((S ×ˢ S).filter fun p ↦ (b : ℤ) * (n p.1 : ℤ) - (a : ℤ) * (n p.2 : ℤ) = -c).card := by
  refine Finset.card_bij (fun p _ ↦ p.swap) ?_ (fun _ _ _ _ h ↦ Prod.swap_injective h) ?_
  · rintro ⟨k, l⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp at hp ⊢; linarith [hp.2]⟩
  · rintro ⟨l, k⟩ hp
    refine ⟨(k, l), ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by dsimp at hp ⊢; linarith [hp.2]⟩

private lemma finite_ncard_of_swap {S T : Set (ℕ × ℕ)} (hfin : T.Finite)
    (hmaps : ∀ p ∈ S, p.swap ∈ T) :
    S.Finite ∧ S.ncard ≤ T.ncard := by
  have hinj : Set.InjOn Prod.swap S := fun _ _ _ _ h ↦ Prod.swap_injective h
  refine ⟨Set.Finite.of_finite_image
    (hfin.subset (by rintro q ⟨p, hp, rfl⟩; exact hmaps p hp)) hinj,
    Set.ncard_le_ncard_of_injOn Prod.swap hmaps hinj hfin⟩

private lemma finset_card_le_ncard {α : Type*} {F : Finset α} {S : Set α}
    (hfin : S.Finite) (hsub : (F : Set α) ⊆ S) : F.card ≤ S.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub hfin


/-! ### Section 4c: Intra-block dyadic-ratio Diophantine solutions (Lemma 2(iii)) -/

private lemma pos_of_div_eq_two_zpow {a b : ℕ} {r : ℤ}
    (hr_eq : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r) : 1 ≤ a ∧ 1 ≤ b := by
  have hz : (0 : ℝ) < (2 : ℝ) ^ r := zpow_pos two_pos r
  have ha0 : a ≠ 0 := by rintro rfl; simp only [Nat.cast_zero, zero_div] at hr_eq; linarith
  have hb0 : b ≠ 0 := by rintro rfl; simp only [Nat.cast_zero, div_zero] at hr_eq; linarith
  omega

/-- Equivalence between the real resonant shift `2^{2^{i^4}} b m (2^r - 1)` in Lemma 2(iii) and
the integer expression `(superScale i : ℤ) * m * (a - b)` whenever `(a : ℝ) / (b : ℝ) = 2 ^ r`. -/
theorem intCast_eq_superScale_mul_zpow_sub_one_iff {a b : ℕ} {r : ℤ}
    (hr_eq : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r) (i m : ℕ) (c : ℤ) :
    (c : ℝ) = (2 : ℝ) ^ (2 ^ (i ^ 4)) * (b : ℝ) * (m : ℝ) * ((2 : ℝ) ^ r - 1) ↔
      c = (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ)) := by
  obtain ⟨_, hb⟩ := pos_of_div_eq_two_zpow hr_eq
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : (a : ℝ) = (2 : ℝ) ^ r * (b : ℝ) := (div_eq_iff hb_ne).mp hr_eq
  let z : ℤ := (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ))
  have hrhs : (z : ℝ) = (2 : ℝ) ^ (2 ^ (i ^ 4)) * (b : ℝ) * (m : ℝ) * ((2 : ℝ) ^ r - 1) := by
    dsimp [z]; rw [superScale_def]; push_cast; rw [ha_eq]; ring
  change (c : ℝ) = _ ↔ c = z
  rw [← hrhs, Int.cast_inj]

private lemma not_two_pow_sub_eq_of_lt {v₁ v₂ s₁ s₂ : ℕ} (hlt : v₁ < v₂) (hs₁ : 1 ≤ s₁)
    (hfac : (2 ^ v₁ : ℤ) * ((2 ^ s₁ : ℤ) - 1) = (2 ^ v₂ : ℤ) * ((2 ^ s₂ : ℤ) - 1)) : False := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (by omega : v₁ + 1 ≤ v₂)
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le hs₁
  have hv_ne : (2 ^ v₁ : ℤ) ≠ 0 := by positivity
  have hmul : (2 ^ v₁ : ℤ) * ((2 ^ (1 + d₁) : ℤ) - 1) =
      (2 ^ v₁ : ℤ) * ((2 ^ (1 + e) : ℤ) * ((2 ^ s₂ : ℤ) - 1)) :=
    hfac.trans (by rw [show v₁ + 1 + e = v₁ + (1 + e) by omega, pow_add]; ring)
  have hpar := mul_left_cancel₀ hv_ne hmul
  have heven : (2 ^ (1 + d₁) : ℤ) - 1 = 2 * ((2 ^ e : ℤ) * ((2 ^ s₂ : ℤ) - 1)) := by
    rw [hpar, show (1 + e : ℕ) = e + 1 by omega, pow_succ']; ring
  have h2d : (2 ^ (1 + d₁) : ℤ) = 2 * (2 ^ d₁ : ℤ) := by
    rw [show (1 + d₁ : ℕ) = d₁ + 1 by omega, pow_succ']
  omega

private lemma two_pow_sub_two_pow_inj_of_lt {v₁ u₁ v₂ u₂ : ℕ}
    (h₁ : v₁ < u₁) (h₂ : v₂ < u₂)
    (heq : (2 ^ u₁ : ℤ) - (2 ^ v₁ : ℤ) = (2 ^ u₂ : ℤ) - (2 ^ v₂ : ℤ)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  obtain ⟨d₁, rfl⟩ := Nat.exists_eq_add_of_le (by omega : v₁ + 1 ≤ u₁)
  obtain ⟨d₂, rfl⟩ := Nat.exists_eq_add_of_le (by omega : v₂ + 1 ≤ u₂)
  have hfac : (2 ^ v₁ : ℤ) * ((2 ^ (1 + d₁) : ℤ) - 1) =
      (2 ^ v₂ : ℤ) * ((2 ^ (1 + d₂) : ℤ) - 1) := by
    have hA : (2 ^ (v₁ + 1 + d₁) : ℤ) - (2 ^ v₁ : ℤ) =
        (2 ^ v₁ : ℤ) * ((2 ^ (1 + d₁) : ℤ) - 1) := by
      rw [show v₁ + 1 + d₁ = v₁ + (1 + d₁) by omega, pow_add]; ring
    have hB : (2 ^ (v₂ + 1 + d₂) : ℤ) - (2 ^ v₂ : ℤ) =
        (2 ^ v₂ : ℤ) * ((2 ^ (1 + d₂) : ℤ) - 1) := by
      rw [show v₂ + 1 + d₂ = v₂ + (1 + d₂) by omega, pow_add]; ring
    linarith
  have hv_eq : v₁ = v₂ := by
    rcases lt_trichotomy v₁ v₂ with hlt | rfl | hgt
    · exact False.elim (not_two_pow_sub_eq_of_lt hlt (by omega) hfac)
    · rfl
    · exact False.elim (not_two_pow_sub_eq_of_lt hgt (by omega) hfac.symm)
  subst hv_eq
  have hv_ne : (2 ^ v₁ : ℤ) ≠ 0 := by positivity
  have hd_pow := mul_left_cancel₀ hv_ne hfac
  have hd_nat : 2 ^ (1 + d₁) = 2 ^ (1 + d₂) := by
    exact_mod_cast (by linarith : (2 ^ (1 + d₁) : ℤ) = (2 ^ (1 + d₂) : ℤ))
  have hd_eq : 1 + d₁ = 1 + d₂ := Nat.pow_right_injective (by decide : 1 < 2) hd_nat
  exact ⟨by omega, rfl⟩

private lemma two_pow_sub_two_pow_inj {u₁ v₁ u₂ v₂ : ℕ} (hne₁ : u₁ ≠ v₁) (hne₂ : u₂ ≠ v₂)
    (heq : (2 ^ u₁ : ℤ) - (2 ^ v₁ : ℤ) = (2 ^ u₂ : ℤ) - (2 ^ v₂ : ℤ)) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  rcases lt_or_gt_of_ne hne₁ with hlt₁ | hgt₁ <;> rcases lt_or_gt_of_ne hne₂ with hlt₂ | hgt₂
  · have hswap := two_pow_sub_two_pow_inj_of_lt hlt₁ hlt₂ (by linarith)
    exact ⟨hswap.2, hswap.1⟩
  · have hp1 : (2 ^ u₁ : ℤ) < (2 ^ v₁ : ℤ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt₁
    have hp2 : (2 ^ v₂ : ℤ) < (2 ^ u₂ : ℤ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hgt₂
    linarith
  · have hp1 : (2 ^ v₁ : ℤ) < (2 ^ u₁ : ℤ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hgt₁
    have hp2 : (2 ^ u₂ : ℤ) < (2 ^ v₂ : ℤ) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1 < 2) hlt₂
    linarith
  · exact two_pow_sub_two_pow_inj_of_lt hgt₁ hgt₂ heq

private lemma card_filter_Icc_add_mem (A B s : ℕ) :
    ((Finset.Icc A B).filter fun k ↦ k + s ∈ Finset.Icc A B).card =
      (Finset.Icc A B).card - s := by
  by_cases h : A + s ≤ B
  · have hset : ((Finset.Icc A B).filter fun k ↦ k + s ∈ Finset.Icc A B) =
        Finset.Icc A (B - s) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hset, Nat.card_Icc, Nat.card_Icc]; omega
  · have hemp : ((Finset.Icc A B).filter fun k ↦ k + s ∈ Finset.Icc A B) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    rw [hemp, Finset.card_empty, Nat.card_Icc]; omega

private lemma mem_subBlock_and_bounds {R i k : ℕ} (hR : 2 ≤ R) (ε : ℝ) (hk : k ∈ block R i) :
    k ∈ subBlock R ε i (subBlockIndex R ε k) ∧
      1 ≤ subBlockIndex R ε k ∧ subBlockIndex R ε k ≤ subBlockCount ε i := by
  have hk1 := one_le_of_mem_block hk
  have hbi := blockIndex_eq_of_mem_block hR hk
  have hmem := mem_subBlock_subBlockIndex hR ε hk1
  have hbds := subBlockIndex_bounds hR ε hk1
  rw [hbi] at hmem hbds
  exact ⟨hmem, hbds⟩

private lemma block_dyadic_pos_decomp {R i s b : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hb : 1 ≤ b) (c : ℤ) :
    let a := 2 ^ s * b
    let F_all := (block R i ×ˢ block R i).filter fun p ↦
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c
    let F_same := F_all.filter fun p ↦
      p.1 + s = p.2 ∧ subBlockIndex R ε p.1 = subBlockIndex R ε p.2
    ∃ E : ℕ, F_all.card = F_same.card + E ∧ E ≤ (s + 1) * i ^ 2 := by
  intro a F_all F_same
  let F_rest := F_all.filter fun p ↦
    ¬ (p.1 + s = p.2 ∧ subBlockIndex R ε p.1 = subBlockIndex R ε p.2)
  refine ⟨F_rest.card, card_filter_add_not F_all _, ?_⟩
  let F_neq := F_all.filter fun p ↦ p.1 + s ≠ p.2
  let F_diff := (block R i ×ˢ block R i).filter fun p ↦
    p.1 + s = p.2 ∧ subBlockIndex R ε p.1 ≠ subBlockIndex R ε p.2
  have hrest_sub : F_rest ⊆ F_neq ∪ F_diff := by
    rintro ⟨k, l⟩ hp
    rw [Finset.mem_filter] at hp
    rw [Finset.mem_union]
    by_cases hks : k + s = l
    · exact Or.inr (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp.1).1, hks,
        fun hm ↦ hp.2 ⟨hks, hm⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hp.1, hks⟩)
  set M := subBlockCount ε i
  have hM_le : M ≤ i := subBlockCount_le_self hε0 hi
  have hneq_le : F_neq.card ≤ i ^ 2 := by
    have hcard_prod : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).card = M ^ 2 := by
      rw [Finset.card_product, Nat.card_Icc, show M + 1 - 1 = M by omega, sq]
    refine (Finset.card_le_card_of_injOn
      (fun p ↦ (subBlockIndex R ε p.1, subBlockIndex R ε p.2)) ?_ ?_).trans
      (hcard_prod.trans_le (Nat.pow_le_pow_left hM_le 2))
    · rintro ⟨k, l⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr (mem_subBlock_and_bounds hR ε hp.1.1.1).2,
          Finset.mem_Icc.mpr (mem_subBlock_and_bounds hR ε hp.1.1.2).2⟩)
    · rintro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ hm_eq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      dsimp at hp₁ hp₂ hm_eq
      obtain ⟨hm₁_eq, hm₂_eq⟩ := Prod.mk.inj hm_eq
      set m₁ := subBlockIndex R ε k₁
      set m₂ := subBlockIndex R ε l₁
      have hk₁_sub : k₁ ∈ subBlock R ε i m₁ := (mem_subBlock_and_bounds hR ε hp₁.1.1.1).1
      have hl₁_sub : l₁ ∈ subBlock R ε i m₂ := (mem_subBlock_and_bounds hR ε hp₁.1.1.2).1
      have hk₂_sub : k₂ ∈ subBlock R ε i m₁ := by
        have h := (mem_subBlock_and_bounds hR ε hp₂.1.1.1).1; rwa [← hm₁_eq] at h
      have hl₂_sub : l₂ ∈ subBlock R ε i m₂ := by
        have h := (mem_subBlock_and_bounds hR ε hp₂.1.1.2).1; rwa [← hm₂_eq] at h
      have heq₁ := hp₁.1.2
      rw [nSeq_eq_of_mem_subBlock hR hk₁_sub, nSeq_eq_of_mem_subBlock hR hl₁_sub] at heq₁
      have heq₂ := hp₂.1.2
      rw [nSeq_eq_of_mem_subBlock hR hk₂_sub, nSeq_eq_of_mem_subBlock hR hl₂_sub] at heq₂
      set S0 : ℤ := ((2 ^ (2 ^ (i ^ 4)) : ℕ) : ℤ) * (b : ℤ)
      have hS0_ne : S0 ≠ 0 := by positivity
      have hId : ∀ k l : ℕ, (a : ℤ) * ((2 ^ (2 ^ (i ^ 4)) * (2 ^ k + m₁) : ℕ) : ℤ) -
          (b : ℤ) * ((2 ^ (2 ^ (i ^ 4)) * (2 ^ l + m₂) : ℕ) : ℤ) =
          S0 * (((2 ^ (k + s) : ℤ) - (2 ^ l : ℤ)) + (2 ^ s : ℤ) * (m₁ : ℤ) - (m₂ : ℤ)) := by
        intro k l; dsimp [a, S0]; rw [pow_add]; ring
      have hmul_eq :
          S0 * (((2 ^ (k₁ + s) : ℤ) - (2 ^ l₁ : ℤ)) + (2 ^ s : ℤ) * (m₁ : ℤ) - (m₂ : ℤ)) =
          S0 * (((2 ^ (k₂ + s) : ℤ) - (2 ^ l₂ : ℤ)) + (2 ^ s : ℤ) * (m₁ : ℤ) - (m₂ : ℤ)) := by
        linarith [hId k₁ l₁, hId k₂ l₂]
      have hlin := mul_left_cancel₀ hS0_ne hmul_eq
      obtain ⟨_, hl_eq⟩ := two_pow_sub_two_pow_inj hp₁.2 hp₂.2 (by linarith)
      exact Prod.ext (by omega) hl_eq
  have hdiff_le : F_diff.card ≤ s * i ^ 2 := by
    have hcard_prod : (Finset.Icc 1 M ×ˢ Finset.range s).card = M * s := by
      rw [Finset.card_product, Nat.card_Icc, Finset.card_range, show M + 1 - 1 = M by omega]
    have hMs : M * s ≤ s * i ^ 2 := by nlinarith [show i ≤ i ^ 2 by nlinarith]
    refine (Finset.card_le_card_of_injOn
      (fun p ↦ (subBlockIndex R ε p.1, subBlockMax R ε i (subBlockIndex R ε p.1) - p.1))
      ?_ ?_).trans (hcard_prod.trans_le hMs)
    · rintro ⟨k, l⟩ hp
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp; dsimp at hp ⊢
      obtain ⟨hk_sub, hmk⟩ := mem_subBlock_and_bounds hR ε hp.1.1
      set m₁ := subBlockIndex R ε k
      rw [subBlock_eq_Icc hi hmk.1 hmk.2, Finset.mem_Icc] at hk_sub
      have hgt_max : subBlockMax R ε i m₁ < k + s := by
        by_contra hle_max
        have hl_mem : l ∈ subBlock R ε i m₁ := by
          rw [subBlock_eq_Icc hi hmk.1 hmk.2, Finset.mem_Icc]; omega
        exact hp.2.2 (subBlockIndex_eq_of_mem_subBlock hR hl_mem).2.symm
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr hmk, Finset.mem_range.mpr (by omega)⟩)
    · rintro ⟨k₁, l₁⟩ hp₁ ⟨k₂, l₂⟩ hp₂ heq
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂; dsimp at hp₁ hp₂ heq
      obtain ⟨hm_eq, hsub_eq⟩ := Prod.mk.inj heq
      obtain ⟨hk₁_sub, hmk₁⟩ := mem_subBlock_and_bounds hR ε hp₁.1.1
      obtain ⟨hk₂_sub, _⟩ := mem_subBlock_and_bounds hR ε hp₂.1.1
      rw [← hm_eq] at hk₂_sub hsub_eq
      rw [subBlock_eq_Icc hi hmk₁.1 hmk₁.2, Finset.mem_Icc] at hk₁_sub hk₂_sub
      exact Prod.ext (by omega) (by omega)
  exact (Finset.card_le_card hrest_sub).trans
    ((Finset.card_union_le _ _).trans
      ((Nat.add_le_add hneq_le hdiff_le).trans_eq (by ring)))

private lemma block_dyadic_pos_same_eval {R i s b : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hi : 1 ≤ i) (hs : 1 ≤ s) (hb : 1 ≤ b) :
    let a := 2 ^ s * b
    (∀ m ∈ Finset.Icc 1 (subBlockCount ε i),
      let c := (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ))
      (((block R i ×ˢ block R i).filter fun p ↦
          (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).filter fun p ↦
          p.1 + s = p.2 ∧ subBlockIndex R ε p.1 = subBlockIndex R ε p.2).card =
        (subBlock R ε i m).card - s) ∧
    (∀ c : ℤ,
      (∀ m ∈ Finset.Icc 1 (subBlockCount ε i),
        c ≠ (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ))) →
      (((block R i ×ˢ block R i).filter fun p ↦
          (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).filter fun p ↦
          p.1 + s = p.2 ∧ subBlockIndex R ε p.1 = subBlockIndex R ε p.2).card = 0) := by
  intro a
  have hval : ∀ {k l : ℕ}, k ∈ block R i → l ∈ block R i → k + s = l →
      subBlockIndex R ε k = subBlockIndex R ε l →
      (a : ℤ) * (nSeq R ε k : ℤ) - (b : ℤ) * (nSeq R ε l : ℤ) =
        (superScale i : ℤ) * (subBlockIndex R ε k : ℤ) * ((a : ℤ) - (b : ℤ)) := by
    intro k l hk hl hks hm
    have hk_sub := (mem_subBlock_and_bounds hR ε hk).1
    have hl_sub : l ∈ subBlock R ε i (subBlockIndex R ε k) := by
      have h := (mem_subBlock_and_bounds hR ε hl).1; rwa [← hm] at h
    rw [nSeq_eq_of_mem_subBlock hR hk_sub, nSeq_eq_of_mem_subBlock hR hl_sub,
      superScale_def, ← hks]
    dsimp [a]; rw [pow_add]; ring
  constructor
  · intro m hm_mem c
    rw [Finset.mem_Icc] at hm_mem
    have hab_gt : b < a := by
      have : 2 ≤ 2 ^ s := by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs
      dsimp [a]; nlinarith
    have hfac_ne : (superScale i : ℤ) * ((a : ℤ) - (b : ℤ)) ≠ 0 :=
      ne_of_gt (mul_pos (Nat.cast_pos.mpr (superScale_pos i)) (by omega))
    have hset : (((block R i ×ˢ block R i).filter fun p ↦
          (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).filter fun p ↦
          p.1 + s = p.2 ∧ subBlockIndex R ε p.1 = subBlockIndex R ε p.2) =
        ((subBlock R ε i m).filter fun k ↦ k + s ∈ subBlock R ε i m).image
          (fun k ↦ (k, k + s)) := by
      ext ⟨k, l⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨hk_blk, hl_blk⟩, heq⟩, hks, hm_eq⟩
        rw [hval hk_blk hl_blk hks hm_eq] at heq
        have hm_k : subBlockIndex R ε k = m := Nat.cast_injective (mul_left_cancel₀ hfac_ne
          (by dsimp [c] at heq; linarith))
        have hk_sub : k ∈ subBlock R ε i m := by
          have h := (mem_subBlock_and_bounds hR ε hk_blk).1; rwa [hm_k] at h
        have hl_sub : k + s ∈ subBlock R ε i m := by
          rw [hks]; have h := (mem_subBlock_and_bounds hR ε hl_blk).1; rwa [← hm_eq, hm_k] at h
        exact ⟨k, ⟨hk_sub, hl_sub⟩, rfl, hks⟩
      · rintro ⟨j, ⟨hj_sub, hjs_sub⟩, rfl, rfl⟩
        have hj_blk := subBlock_subset_block R ε i m hj_sub
        have hjs_blk := subBlock_subset_block R ε i m hjs_sub
        have hm1 := (subBlockIndex_eq_of_mem_subBlock hR hj_sub).2
        have hm2 := (subBlockIndex_eq_of_mem_subBlock hR hjs_sub).2
        have hm_eq := hm1.trans hm2.symm
        exact ⟨⟨⟨hj_blk, hjs_blk⟩, by rw [hval hj_blk hjs_blk rfl hm_eq, hm1]⟩, rfl, hm_eq⟩
    rw [hset, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
      subBlock_eq_Icc hi hm_mem.1 hm_mem.2, card_filter_Icc_add_mem]
  · intro c hc
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨k, l⟩ hp ⟨hks, hm_eq⟩
    rw [Finset.mem_filter, Finset.mem_product] at hp; dsimp at hp hks hm_eq
    exact hc _ (Finset.mem_Icc.mpr (mem_subBlock_and_bounds hR ε hp.1.1).2)
      (hp.2.symm.trans (hval hp.1.1 hp.1.2 hks hm_eq))

private lemma dyadic_nat_rel_of_zpow {a b : ℕ} {r : ℤ} (hr0 : r ≠ 0)
    (hr_eq : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r) :
    (0 < r ∧ a = 2 ^ r.natAbs * b) ∨ (r < 0 ∧ b = 2 ^ r.natAbs * a) := by
  obtain ⟨_, hb⟩ := pos_of_div_eq_two_zpow hr_eq
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · refine Or.inr ⟨hneg, ?_⟩
    rw [show r = -(r.natAbs : ℤ) by omega, zpow_neg, zpow_natCast, div_eq_iff hb_ne] at hr_eq
    have hpow_ne : (2 : ℝ) ^ r.natAbs ≠ 0 := pow_ne_zero _ two_ne_zero
    have hb_real : (b : ℝ) = (2 : ℝ) ^ r.natAbs * (a : ℝ) := by rw [hr_eq]; field_simp [hpow_ne]
    exact_mod_cast hb_real
  · refine Or.inl ⟨hpos, ?_⟩
    rw [show r = (r.natAbs : ℤ) by omega, zpow_natCast, div_eq_iff hb_ne] at hr_eq
    exact_mod_cast hr_eq

/-- Lemma 2(iii)(b): when `(a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r` (`r ≠ 0`), for every `i ≥ 1` and
every `c : ℤ` not of the resonant form `(superScale i : ℤ) * m * (a - b)` for
`m ∈ Finset.Icc 1 (subBlockCount ε i)`, the intra-block solution count in `block R i ×ˢ block R i`
is at most `(r.natAbs + 1) * i ^ 2`. -/
theorem card_block_nSeq_le_of_div_eq_two_zpow_of_forall_ne {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) {a b : ℕ} {r : ℤ} (hr0 : r ≠ 0)
    (hr_eq : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r) {i : ℕ} (hi : 1 ≤ i) {c : ℤ}
    (hc : ∀ m ∈ Finset.Icc 1 (subBlockCount ε i),
      c ≠ (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ))) :
    ((block R i ×ˢ block R i).filter fun p ↦
      (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).card ≤
      (r.natAbs + 1) * i ^ 2 := by
  obtain ⟨ha, hb⟩ := pos_of_div_eq_two_zpow hr_eq
  have hs : 1 ≤ r.natAbs := Int.natAbs_pos.mpr hr0
  rcases dyadic_nat_rel_of_zpow hr0 hr_eq with ⟨_, ha_eq⟩ | ⟨_, hb_eq⟩
  · subst ha_eq
    obtain ⟨E, hcard, hE⟩ := block_dyadic_pos_decomp hR hε0 hi hs hb c
    rw [hcard, (block_dyadic_pos_same_eval (ε := ε) hR hi hs hb).2 c hc, zero_add]; exact hE
  · subst hb_eq
    rw [card_prod_self_swap (block R i) (nSeq R ε) a (2 ^ r.natAbs * a) c]
    obtain ⟨E, hcard, hE⟩ := block_dyadic_pos_decomp hR hε0 hi hs ha (-c)
    rw [hcard, (block_dyadic_pos_same_eval (ε := ε) hR hi hs ha).2 (-c)
      (fun m hm heq ↦ hc m hm (by linarith)), zero_add]
    exact hE

/-- Lemma 2(iii)(a): when `(a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r` (`r ≠ 0`), there exists `C > 0`
(depending only on `r`) such that for every `i ≥ 1` and `m ∈ Finset.Icc 1 (subBlockCount ε i)`,
at the resonant shift `c = (superScale i : ℤ) * m * (a - b)` (`= 2^{2^{i^4}} b m (2^r - 1)`),
`|(#solutions_in_Δ_i : ℝ) - (R^i / subBlockCount ε i - r)| ≤ C * i^2`. -/
theorem exists_abs_card_block_nSeq_sub_le_of_div_eq_two_zpow {R : ℕ} (hR : 2 ≤ R)
    {ε : ℝ} (hε0 : 0 ≤ ε) {a b : ℕ} {r : ℤ} (hr0 : r ≠ 0)
    (hr_eq : (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r) :
    ∃ C > (0 : ℝ), ∀ i : ℕ, 1 ≤ i → ∀ m ∈ Finset.Icc 1 (subBlockCount ε i),
      ∀ c : ℤ, c = (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ)) →
        |(((block R i ×ˢ block R i).filter fun p ↦
            (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).card : ℝ) -
          ((R : ℝ) ^ i / (subBlockCount ε i : ℝ) - (r : ℝ))| ≤ C * (i : ℝ) ^ 2 := by
  obtain ⟨ha, hb⟩ := pos_of_div_eq_two_zpow hr_eq
  set s := r.natAbs
  have hs : 1 ≤ s := Int.natAbs_pos.mpr hr0
  refine ⟨(3 * s + 2 : ℝ), by positivity, fun i hi m hm c hc_eq ↦ ?_⟩
  have hm_bounds := Finset.mem_Icc.mp hm
  have hcard_approx := abs_card_subBlock_sub_div_le_one R hi hm_bounds.1 hm_bounds.2
  have hi_sq : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi; nlinarith
  have hr_abs : |(r : ℝ)| = (s : ℝ) := by
    rcases le_or_gt 0 r with hr_nn | hr_neg
    · rw [show r = (s : ℤ) by omega, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg s)]
    · rw [show r = -(s : ℤ) by omega, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg s)]
  have habs_r_le := le_abs_self (r : ℝ)
  have hneg_r_le := neg_le_abs (r : ℝ)
  have hmain_count : ∃ E : ℕ,
      ((block R i ×ˢ block R i).filter fun p ↦
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c).card =
        ((subBlock R ε i m).card - s) + E ∧ E ≤ (s + 1) * i ^ 2 := by
    rcases dyadic_nat_rel_of_zpow hr0 hr_eq with ⟨_, ha_eq⟩ | ⟨_, hb_eq⟩
    · subst ha_eq; subst hc_eq
      obtain ⟨E, hcard, hE⟩ := block_dyadic_pos_decomp hR hε0 hi hs hb
        ((superScale i : ℤ) * (m : ℤ) * (((2 ^ s * b : ℕ) : ℤ) - (b : ℤ)))
      have hsame := (block_dyadic_pos_same_eval (ε := ε) hR hi hs hb).1 m hm
      exact ⟨E, hcard.trans (congrArg (· + E) hsame), hE⟩
    · subst hb_eq
      rw [card_prod_self_swap (block R i) (nSeq R ε) a (2 ^ s * a) c,
        show -c = (superScale i : ℤ) * (m : ℤ) * (((2 ^ s * a : ℕ) : ℤ) - (a : ℤ)) by
          subst hc_eq; ring]
      obtain ⟨E, hcard, hE⟩ := block_dyadic_pos_decomp hR hε0 hi hs ha
        ((superScale i : ℤ) * (m : ℤ) * (((2 ^ s * a : ℕ) : ℤ) - (a : ℤ)))
      have hsame := (block_dyadic_pos_same_eval (ε := ε) hR hi hs ha).1 m hm
      exact ⟨E, hcard.trans (congrArg (· + E) hsame), hE⟩
  obtain ⟨E, hcard_eq, hE_le⟩ := hmain_count
  rw [hcard_eq]; push_cast
  have hE_real : (E : ℝ) ≤ ((s : ℝ) + 1) * (i : ℝ) ^ 2 := by exact_mod_cast hE_le
  have hE_nn : (0 : ℝ) ≤ (E : ℝ) := Nat.cast_nonneg E
  have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  set S_card := (subBlock R ε i m).card
  have hsub_bounds : (S_card : ℝ) - (s : ℝ) ≤ ((S_card - s : ℕ) : ℝ) ∧
      ((S_card - s : ℕ) : ℝ) ≤ (S_card : ℝ) := by
    rcases le_or_gt s S_card with hle | hgt
    · rw [Nat.cast_sub hle]; exact ⟨le_rfl, by linarith⟩
    · rw [Nat.sub_eq_zero_of_le hgt.le, Nat.cast_zero]
      have : (S_card : ℝ) ≤ (s : ℝ) := by exact_mod_cast hgt.le
      exact ⟨by linarith, Nat.cast_nonneg S_card⟩
  rw [abs_le] at hcard_approx ⊢
  have hs_i2 : (s : ℝ) ≤ (s : ℝ) * (i : ℝ) ^ 2 := by nlinarith
  constructor <;> linarith

/-! ### Section 5: Uniform Diophantine saving `O(N / (log N)^{1 - ε})` (Corollary 4) -/

private lemma cube_le_four_mul_two_pow (i : ℕ) : i ^ 3 ≤ 4 * 2 ^ i := by
  match i with
  | 0 | 1 | 2 | 3 => decide
  | k + 4 =>
    induction k with
    | zero => decide
    | succ m ih =>
      set j := m + 4
      have hj : 4 ≤ j := by omega
      have hstep : (j + 1) ^ 3 ≤ 2 * j ^ 3 := by
        have h1 : 3 * j + 1 ≤ j ^ 2 := by nlinarith
        have h2 : j ^ 3 = j * j ^ 2 := by ring
        have h3 : (j + 1) ^ 3 = j ^ 3 + 3 * j ^ 2 + 3 * j + 1 := by ring
        nlinarith
      calc
        (m + 1 + 4) ^ 3 = (j + 1) ^ 3 := by rw [show m + 1 + 4 = j + 1 by omega]
        _ ≤ 2 * (4 * 2 ^ j) := hstep.trans (Nat.mul_le_mul_left 2 ih)
        _ = 4 * 2 ^ (m + 1 + 4) := by rw [show m + 1 + 4 = j + 1 by omega, pow_succ']; ring

private lemma sq_le_four_mul_pow_div_rpow {R i : ℕ} (hR : 2 ≤ R) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hi : 1 ≤ i) : (i : ℝ) ^ 2 ≤ 4 * ((R : ℝ) ^ i / (i : ℝ) ^ (1 - ε)) := by
  have hrpow_pos : 0 < (i : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) (1 - ε)
  have hrpow_le : (i : ℝ) ^ (1 - ε) ≤ (i : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hi) (by linarith)).trans_eq
      (Real.rpow_one _)
  have hcube : (i : ℝ) ^ 3 ≤ 4 * (R : ℝ) ^ i := by
    have h1 : (i : ℝ) ^ 3 ≤ 4 * (2 : ℝ) ^ i := by exact_mod_cast cube_le_four_mul_two_pow i
    have h2 : (2 : ℝ) ^ i ≤ (R : ℝ) ^ i := by exact_mod_cast Nat.pow_le_pow_left hR i
    linarith
  rw [mul_div_assoc', le_div_iff₀ hrpow_pos]
  exact (mul_le_mul_of_nonneg_left hrpow_le (sq_nonneg _)).trans
    ((by ring : (i : ℝ) ^ 2 * (i : ℝ) = (i : ℝ) ^ 3).trans_le hcube)

private lemma sum_Icc_pow_div_rpow_le {R I : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hI : 1 ≤ I) :
    (∑ i ∈ Finset.Icc 1 I, (R : ℝ) ^ i / (i : ℝ) ^ (1 - ε)) ≤
      4 * ((R : ℝ) ^ I / (I : ℝ) ^ (1 - ε)) := by
  induction I, hI using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, Real.one_rpow,
      div_one]
    linarith [Nat.cast_nonneg (α := ℝ) R]
  | succ j hj ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]
    have hR_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    rcases eq_or_lt_of_le hj with rfl | hj2
    · simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, Nat.cast_one, Real.one_rpow,
        div_one, Nat.reduceAdd, Nat.cast_ofNat]
      have h2_le : (2 : ℝ) ^ (1 - ε) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      have h2_pos : 0 < (2 : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos two_pos (1 - ε)
      have hR_le : (R : ℝ) ≤ (R : ℝ) ^ 2 / (2 : ℝ) ^ (1 - ε) := by
        rw [le_div_iff₀ h2_pos]; nlinarith
      have hdiv_nn : 0 ≤ (R : ℝ) ^ 2 / (2 : ℝ) ^ (1 - ε) := by positivity
      linarith
    · have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
      have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
      have hj_rpow_pos : 0 < (j : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hj_pos _
      have hj1_rpow_pos : 0 < ((j + 1 : ℕ) : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos hj1_pos _
      have h32_le : (3 / 2 : ℝ) ^ (1 - ε) ≤ 3 / 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one (3 / 2))
      have hratio : ((j + 1 : ℕ) : ℝ) ^ (1 - ε) ≤ (3 / 2 : ℝ) * (j : ℝ) ^ (1 - ε) :=
        (Real.rpow_le_rpow hj1_pos.le (by push_cast; linarith) (by linarith)).trans
          ((Real.mul_rpow (by norm_num) hj_pos.le).trans_le
            (mul_le_mul_of_nonneg_right h32_le hj_rpow_pos.le))
      have hstep_div : 4 * ((R : ℝ) ^ j / (j : ℝ) ^ (1 - ε)) ≤
          3 * ((R : ℝ) ^ (j + 1) / ((j + 1 : ℕ) : ℝ) ^ (1 - ε)) := by
        rw [mul_div_assoc', mul_div_assoc', div_le_div_iff₀ hj_rpow_pos hj1_rpow_pos]
        have hRpow : 2 * (R : ℝ) ^ j ≤ (R : ℝ) ^ (j + 1) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right hR_real (by positivity)
        have hmul1 := mul_le_mul_of_nonneg_left hratio (by positivity : (0 : ℝ) ≤ 4 * (R : ℝ) ^ j)
        nlinarith [hj_rpow_pos]
      linarith

private lemma one_le_div_log_rpow {N : ℕ} (hN : 2 ≤ N) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : (1 : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos _), one_mul]
  have hlog_le : Real.log (N : ℝ) ≤ (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rcases le_or_gt (Real.log (N : ℝ)) 1 with hle1 | hgt1
  · have h1 : (Real.log (N : ℝ)) ^ (1 - ε) ≤ 1 :=
      Real.rpow_le_one hlog_pos.le hle1 (by linarith)
    linarith
  · have h2 : (Real.log (N : ℝ)) ^ (1 - ε) ≤ Real.log (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hgt1.le (by linarith)).trans_eq (Real.rpow_one _)
    linarith

private lemma pow_blockIndex_div_rpow_le {R N : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε1 : ε ≤ 1) (hN : 2 ≤ N) :
    (R : ℝ) ^ (blockIndex R N) / (blockIndex R N : ℝ) ^ (1 - ε) ≤
      (R : ℝ) * (2 * Real.log (R : ℝ)) ^ (1 - ε) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
  have hN1 : 1 ≤ N := by omega
  set I := blockIndex R N
  have hI1 : 1 ≤ I := one_le_blockIndex hR hN1
  have hnum : (R : ℝ) ^ I ≤ (R : ℝ) * (N : ℝ) := by
    have hsub := pow_blockIndex_sub_one_le hR hN1
    have hnat : R ^ I ≤ R * N := by
      rw [show I = (I - 1) + 1 by omega, pow_succ']; exact Nat.mul_le_mul_left R hsub
    exact_mod_cast hnat
  have hN_pow : N ≤ R ^ (2 * I) := by
    calc
      N ≤ R * R ^ I := (le_two_mul_pow_blockIndex hR hN1).trans (Nat.mul_le_mul_right _ hR)
      _ = R ^ (I + 1) := (pow_succ' R I).symm
      _ ≤ R ^ (2 * I) := Nat.pow_le_pow_right (by omega) (by omega)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog_le : Real.log (N : ℝ) ≤ (2 * I : ℝ) * Real.log (R : ℝ) := by
    have hcast : (N : ℝ) ≤ (R : ℝ) ^ (2 * I) := by exact_mod_cast hN_pow
    exact (Real.log_le_log (by positivity) hcast).trans_eq
      ((Real.log_pow (R : ℝ) (2 * I)).trans (by push_cast; ring))
  have hden : (Real.log (N : ℝ)) ^ (1 - ε) / (2 * Real.log (R : ℝ)) ^ (1 - ε) ≤
      (I : ℝ) ^ (1 - ε) := by
    rw [← Real.div_rpow hlogN_pos.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity)
      ((div_le_iff₀ (by positivity)).mpr (by linarith)) (by linarith)
  have hI_rpow_pos : 0 < (I : ℝ) ^ (1 - ε) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hI1) _
  have hlogN_rpow_pos : 0 < (Real.log (N : ℝ)) ^ (1 - ε) := Real.rpow_pos_of_pos hlogN_pos _
  have h2logR_rpow_pos : 0 < (2 * Real.log (R : ℝ)) ^ (1 - ε) :=
    Real.rpow_pos_of_pos (by positivity) _
  have hden' : (Real.log (N : ℝ)) ^ (1 - ε) ≤
      (2 * Real.log (R : ℝ)) ^ (1 - ε) * (I : ℝ) ^ (1 - ε) := by
    linarith [(div_le_iff₀ h2logR_rpow_pos).mp hden]
  rw [← mul_div_assoc, div_le_div_iff₀ hI_rpow_pos hlogN_rpow_pos]
  exact (mul_le_mul hnum hden' hlogN_rpow_pos.le (by positivity)).trans_eq (by ring)

/-- Unified Corollary 4 bound: for `2 ≤ R`, `0 ≤ ε ≤ 1`, `1 ≤ a`, and `1 ≤ b`, there exists
`C > 0` such that for all `2 ≤ N` and all `c : ℤ` with `a ≠ b ∨ c ≠ 0`,
`diophantineCount (nSeq R ε) N a b c ≤ C * N / (log N)^{1 - ε}`. -/
theorem exists_diophantineCount_nSeq_le_of_ne_or_ne_zero {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (c : ℤ), (a ≠ b ∨ c ≠ 0) →
      (diophantineCount (nSeq R ε) N a b c : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by
  by_cases hab_eq : a = b
  · subst hab_eq
    set Z := Real.zygmundDiffBound (3 / 2)
    refine ⟨(Z : ℝ) + 1, by positivity, fun N hN c hcond ↦ ?_⟩
    have hc : c ≠ 0 := hcond.resolve_left (not_not.mpr rfl)
    have hcast : (diophantineCount (nSeq R ε) N a a c : ℝ) ≤ (Z : ℝ) := by
      exact_mod_cast diophantineCount_nSeq_self_le hR hε0 N ha hc
    rw [mul_div_assoc]
    exact (by linarith : (diophantineCount (nSeq R ε) N a a c : ℝ) ≤ ((Z : ℝ) + 1) * 1).trans
      (mul_le_mul_of_nonneg_left (one_le_div_log_rpow hN hε0 hε1) (by positivity))
  · by_cases hdyad : ∃ r : ℤ, (a : ℝ) / (b : ℝ) = (2 : ℝ) ^ r
    · obtain ⟨r, hr_eq⟩ := hdyad
      have hr0 : r ≠ 0 := by
        rintro rfl
        rw [zpow_zero, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr (by omega))] at hr_eq
        exact hab_eq (Nat.cast_injective hr_eq)
      obtain ⟨C_cross, hC_cross⟩ := exists_ncard_crossBlock_nSeq_le hR hε0 ha hb
      obtain ⟨C_res, hCres_pos, hC_res⟩ :=
        exists_abs_card_block_nSeq_sub_le_of_div_eq_two_zpow hR hε0 hr0 hr_eq
      set C_blk : ℝ := C_res + |(r : ℝ)| + ((r.natAbs + 1 : ℕ) : ℝ)
      have hCblk_pos : 0 < C_blk := by positivity
      set K_sum : ℝ := 4 * (1 + 4 * C_blk) * ((R : ℝ) * (2 * Real.log (R : ℝ)) ^ (1 - ε))
      have hR_ge2 : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      have hK_nn : 0 ≤ K_sum := by
        have : 0 < Real.log (R : ℝ) := Real.log_pos (by linarith); positivity
      refine ⟨(C_cross : ℝ) + K_sum + 1, by positivity, fun N hN c _ ↦ ?_⟩
      set I := blockIndex R N
      have hI1 : 1 ≤ I := one_le_blockIndex hR (by omega)
      let F_N := (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun p ↦
        (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c
      let F_same := F_N.filter fun p ↦ blockIndex R p.1 = blockIndex R p.2
      let F_cross := F_N.filter fun p ↦ ¬ blockIndex R p.1 = blockIndex R p.2
      have hsplit : F_N.card = F_same.card + F_cross.card := card_filter_add_not F_N _
      have hcross_bound : F_cross.card ≤ C_cross := by
        refine (finset_card_le_ncard (hC_cross c).1 ?_).trans (hC_cross c).2
        rintro ⟨k, l⟩ hp
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_Icc] at hp
        exact ⟨hp.1.1.1.1, hp.1.1.2.1, hp.2, hp.1.2⟩
      let B_fn : ℕ → Finset (ℕ × ℕ) := fun i ↦
        (block R i ×ˢ block R i).filter fun p ↦
          (a : ℤ) * (nSeq R ε p.1 : ℤ) - (b : ℤ) * (nSeq R ε p.2 : ℤ) = c
      have hsame_sub : F_same ⊆ (Finset.Icc 1 I).biUnion B_fn := by
        rintro ⟨k, l⟩ hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
          Finset.mem_Icc] at hp
        dsimp at hp
        refine Finset.mem_biUnion.mpr ⟨blockIndex R k, Finset.mem_Icc.mpr
          ⟨one_le_blockIndex hR hp.1.1.1.1, monotone_blockIndex hR hp.1.1.1.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem_block_blockIndex hR hp.1.1.1.1,
            by rw [hp.2]; exact mem_block_blockIndex hR hp.1.1.2.1⟩, hp.1.2⟩⟩
      have hsame_sum : (F_same.card : ℝ) ≤ ∑ i ∈ Finset.Icc 1 I, ((B_fn i).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsame_sub).trans Finset.card_biUnion_le
      have hper_block : ∀ i ∈ Finset.Icc 1 I,
          ((B_fn i).card : ℝ) ≤ (1 + 4 * C_blk) * ((R : ℝ) ^ i / (i : ℝ) ^ (1 - ε)) := by
        intro i hi_mem
        have hi : 1 ≤ i := (Finset.mem_Icc.mp hi_mem).1
        have hi_sq : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (i : ℝ) := Nat.one_le_cast.mpr hi; nlinarith
        have hmain_i : ((B_fn i).card : ℝ) ≤
            (R : ℝ) ^ i / (i : ℝ) ^ (1 - ε) + C_blk * (i : ℝ) ^ 2 := by
          by_cases hres : ∃ m ∈ Finset.Icc 1 (subBlockCount ε i),
              c = (superScale i : ℤ) * (m : ℤ) * ((a : ℤ) - (b : ℤ))
          · obtain ⟨m, hm, hc_eq⟩ := hres
            have hub := (abs_le.mp (hC_res i hi m hm c hc_eq)).2
            have hdiv_le : (R : ℝ) ^ i / (subBlockCount ε i : ℝ) ≤
                (R : ℝ) ^ i / (i : ℝ) ^ (1 - ε) :=
              div_le_div_of_nonneg_left (by positivity)
                (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hi) _) (rpow_le_subBlockCount ε i)
            have hr_le : -(r : ℝ) ≤ |(r : ℝ)| * (i : ℝ) ^ 2 := by
              nlinarith [neg_le_abs (r : ℝ), abs_nonneg (r : ℝ)]
            have hblk_ge : C_res * (i : ℝ) ^ 2 + |(r : ℝ)| * (i : ℝ) ^ 2 ≤
                C_blk * (i : ℝ) ^ 2 := by dsimp [C_blk]; nlinarith
            linarith
          · push Not at hres
            have hcard_off : (B_fn i).card ≤ (r.natAbs + 1) * i ^ 2 :=
              card_block_nSeq_le_of_div_eq_two_zpow_of_forall_ne hR hε0 hr0 hr_eq hi hres
            have hoff_real : ((B_fn i).card : ℝ) ≤ ((r.natAbs + 1 : ℕ) : ℝ) * (i : ℝ) ^ 2 := by
              simpa only [Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ)).mpr hcard_off
            have hdiv_nn : 0 ≤ (R : ℝ) ^ i / (i : ℝ) ^ (1 - ε) := by positivity
            have hblk_ge : ((r.natAbs + 1 : ℕ) : ℝ) * (i : ℝ) ^ 2 ≤ C_blk * (i : ℝ) ^ 2 := by
              dsimp [C_blk]; nlinarith [abs_nonneg (r : ℝ)]
            linarith
        nlinarith [sq_le_four_mul_pow_div_rpow hR hε0 hi]
      have hsum_blocks : ∑ i ∈ Finset.Icc 1 I, ((B_fn i).card : ℝ) ≤
          K_sum * ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
        calc
          ∑ i ∈ Finset.Icc 1 I, ((B_fn i).card : ℝ)
              ≤ (1 + 4 * C_blk) * ∑ i ∈ Finset.Icc 1 I, (R : ℝ) ^ i / (i : ℝ) ^ (1 - ε) := by
                rw [Finset.mul_sum]; exact Finset.sum_le_sum hper_block
          _ ≤ 4 * (1 + 4 * C_blk) * ((R : ℝ) ^ I / (I : ℝ) ^ (1 - ε)) := by
                linarith [mul_le_mul_of_nonneg_left (sum_Icc_pow_div_rpow_le hR hε0 hε1 hI1)
                  (by positivity : 0 ≤ 1 + 4 * C_blk)]
          _ ≤ K_sum * ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
                dsimp [K_sum]
                have := mul_le_mul_of_nonneg_left (pow_blockIndex_div_rpow_le hR hε1 hN)
                  (by positivity : 0 ≤ 4 * (1 + 4 * C_blk))
                linarith
      have hcross_real : (F_cross.card : ℝ) ≤ ((C_cross : ℝ) + 1) *
          ((N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
        have hcast : (F_cross.card : ℝ) ≤ (C_cross : ℝ) := by exact_mod_cast hcross_bound
        exact (by linarith : (F_cross.card : ℝ) ≤ ((C_cross : ℝ) + 1) * 1).trans
          (mul_le_mul_of_nonneg_left (one_le_div_log_rpow hN hε0 hε1) (by positivity))
      rw [diophantineCount_def]
      change (F_N.card : ℝ) ≤ _
      rw [hsplit, Nat.cast_add, mul_div_assoc]
      linarith
    · push Not at hdyad
      obtain ⟨C₁, hC₁⟩ :=
        exists_diophantineCount_nSeq_le_of_div_ne_two_zpow hR hε0 ha hb hdyad
      refine ⟨(C₁ : ℝ) + 1, by positivity, fun N hN c _ ↦ ?_⟩
      have hcast : (diophantineCount (nSeq R ε) N a b c : ℝ) ≤ (C₁ : ℝ) := by
        exact_mod_cast hC₁ N c
      rw [mul_div_assoc]
      exact (by linarith : (diophantineCount (nSeq R ε) N a b c : ℝ) ≤ ((C₁ : ℝ) + 1) * 1).trans
        (mul_le_mul_of_nonneg_left (one_le_div_log_rpow hN hε0 hε1) (by positivity))

/-- Corollary 4 (`\label{cor_dio}`): for `2 ≤ R`, `0 ≤ ε ≤ 1`, and distinct positive integers
`a ≠ b`, `diophantineCount (nSeq R ε) N a b c ≤ C * N / (log N)^{1 - ε}` holds for all `2 ≤ N`
uniformly across all `c : ℤ`. -/
theorem exists_diophantineCount_nSeq_le {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (c : ℤ),
      (diophantineCount (nSeq R ε) N a b c : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_diophantineCount_nSeq_le_of_ne_or_ne_zero hR hε0 hε1 ha hb
  exact ⟨C, hC_pos, fun N hN c ↦ hC N hN c (Or.inl hab)⟩

/-- Paper-parameter specialization of Corollary 4 (`R = chooseR ε`, `0 < ε < 1`): for all
`1 ≤ a`, `1 ≤ b` with `a ≠ b`, `diophantineCount (nSeq (chooseR ε) ε) N a b c` is bounded by
`C * N / (log N)^{1 - ε}` uniformly in `N ≥ 2` and `c : ℤ`. -/
theorem exists_diophantineCount_nSeq_chooseR_le {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (c : ℤ),
      (diophantineCount (nSeq (chooseR ε) ε) N a b c : ℝ) ≤
        C * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) :=
  exists_diophantineCount_nSeq_le (two_le_chooseR ε) hε.le hε1.le ha hb hab

/-- Asymptotic `=O[Filter.atTop]` form of Corollary 4 for any `2 ≤ R`, `0 ≤ ε ≤ 1`, `1 ≤ a`,
`1 ≤ b`, `a ≠ b`, and `c : ℤ`. -/
theorem isBigO_diophantineCount_nSeq {R : ℕ} (hR : 2 ≤ R) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b)
    (c : ℤ) :
    (fun N : ℕ ↦ (diophantineCount (nSeq R ε) N a b c : ℝ)) =O[Filter.atTop]
      (fun N : ℕ ↦ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε)) := by
  obtain ⟨C, _, hC⟩ := exists_diophantineCount_nSeq_le hR hε0 hε1 ha hb hab
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  have hrhs_nn : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ (1 - ε) :=
    div_nonneg (Nat.cast_nonneg N) (Real.rpow_pos_of_pos hlog_pos _).le
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hrhs_nn, ← mul_div_assoc]
  exact hC N hN c

/-! ### Active concrete witness (`ε = 1 / 2`, `R = chooseR (1 / 2)`) -/

/-- Concrete active witness at `ε = 1 / 2` and `R = chooseR (1 / 2)` simultaneously verifying
Hadamard lacunarity, the diagonal sharpness identity `L(10, 1, 1, 0) = 10`, the equal-coefficient
Zygmund bound `L(10, 1, 1, 1) ≤ zygmundDiffBound (3 / 2)`, the non-dyadic `O(1)` bound at
`(a, b) = (3, 1)`, and the dyadic Corollary 4 `O(N / (log N)^{1 / 2})` bound at
`(a, b) = (2, 1)`. -/
theorem exists_diophantine_witness_half :
    let ε : ℝ := 1 / 2
    let R : ℕ := chooseR ε
    Real.IsLacunarySeq (fun k : ℕ ↦ (nSeq R ε (k + 1) : ℝ)) ∧
      diophantineCount (nSeq R ε) 10 1 1 0 = 10 ∧
      diophantineCount (nSeq R ε) 10 1 1 1 ≤ Real.zygmundDiffBound (3 / 2) ∧
      (∃ C₁ : ℕ, ∀ (N : ℕ) (c : ℤ), diophantineCount (nSeq R ε) N 3 1 c ≤ C₁) ∧
      (∃ C₂ > (0 : ℝ), ∀ (N : ℕ), 2 ≤ N → ∀ (c : ℤ),
        (diophantineCount (nSeq R ε) N 2 1 c : ℝ) ≤
          C₂ * (N : ℝ) / (Real.log (N : ℝ)) ^ (1 / 2 : ℝ)) := by
  intro ε R
  have hε : 0 < ε := by norm_num [ε]
  have hR2 : 2 ≤ R := two_le_chooseR ε
  have h31 : ∀ r : ℤ, ((3 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≠ (2 : ℝ) ^ r := fun r hr ↦ by
    norm_num at hr
    rcases le_or_gt r 0 with hr0 | hr_pos
    · linarith [zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 2) hr0]
    · rcases eq_or_lt_of_le (Int.add_one_le_iff.mpr hr_pos) with rfl | hr2
      · norm_num at hr
      · linarith [(by norm_num : (4 : ℝ) = (2 : ℝ) ^ (2 : ℤ)),
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : (2 : ℤ) ≤ r)]
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_diophantineCount_nSeq_chooseR_le hε (by norm_num [ε])
    (by decide) (by decide) (by decide : 2 ≠ 1)
  refine ⟨isLacunarySeq_nSeq_succ hR2 hε.le,
    diophantineCount_self_zero_of_injOn (injOn_nSeq_Ici_one hR2 hε.le) 10 (le_refl 1),
    diophantineCount_nSeq_self_le hR2 hε.le 10 (le_refl 1) one_ne_zero,
    exists_diophantineCount_nSeq_le_of_div_ne_two_zpow hR2 hε.le (by decide) (by decide) h31,
    ⟨C₂, hC₂_pos, fun N hN c ↦ ?_⟩⟩
  simpa [show (1 : ℝ) - ε = 1 / 2 by norm_num [ε]] using hC₂ N hN c

end Papers.arxiv_2310_20257
