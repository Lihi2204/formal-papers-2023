module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12123.IrregularHitchin
public import Papers.arxiv_2311_12123.CoulombSpectrum
public import Papers.arxiv_2311_12123.CentralCharges

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Type I Closed-Form Central Charges and Gauging Partition Construction

Formalization of closed-form Type I UV/IR rank and central charge formulas, the $\widetilde{Y}$
gauging partition construction (`eq:Ytilde`, `eq:typeIwEMD`), vector/hypermultiplet contributions,
and the $\alpha = 1$ Type I IR flavour central charge formula from Section 3.3 of
Beem--Martone--Sacchi--Singh--Stedman (`arXiv:2311.12123v1`).

## Source correspondence (`main.tex`, `arXiv:2311.12123v1`)

- `subsec:typeIEMCgen` (`eq:Ytilde`, `eq:typeIwEMD`, L2045--2115):
  `adRank_typeI_ones`, `cCentralChargeUV_typeI_eq`, `c_sub_a_UV_typeI`, `c_sub_a_IR_typeI`,
  `yTildePosParts`, `yTildeNegParts`, `yTildeZeroCount`, `rGauge`, `gaugingTopSize`,
  `gaugingBotSize`, `gaugingTopPartition`, `gaugingBotPartition`, `gcd_gaugingTop`,
  `gcd_gaugingBot`, `vectorMultipletCB`, `cVector`, `aVector`, `cFundHyper`, `aFundHyper`,
  `flavourCentralChargeIR_typeI_one`.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2311_12123

open scoped BigOperators

/-! ### 1. Exact Closed-Form Type I UV and IR Central Charge Identities -/

section TypeIClosedForms

private def posLinearGridSum (p N : ℕ) : ℕ :=
  ∑ i ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico 1 p, if k * N < i * p then i * p - k * N else 0

private theorem grid_reflect {p N i k : ℕ} (hi : i ≤ N) (hk : k ≤ p) :
    (N - i) * p + i * p = N * p ∧ (p - k) * N + k * N = N * p :=
  ⟨by rw [← Nat.add_mul, Nat.sub_add_cancel hi],
   by rw [← Nat.add_mul, Nat.sub_add_cancel hk, Nat.mul_comm]⟩

private theorem coulombPairs_typeI_ones_sum {p N : ℕ} (g : ℕ × ℕ → ℕ) :
    ((coulombPairs p N N (TauCeti.Nat.Partition.ones N)).map
        fun x ↦ g (x.1 - 1, x.2)).sum =
      ∑ x ∈ (Finset.Ico 1 N ×ˢ Finset.Ico 1 p).filter fun x ↦ x.2 * N < x.1 * p, g x := by
  rw [← List.sum_toFinset _ (nodup_coulombPairs p N N _)]
  refine Finset.sum_bij (fun x _ ↦ (x.1 - 1, x.2)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · rintro ⟨i, k⟩ hx; rw [List.mem_toFinset, mem_coulombPairs] at hx
    rcases hx with ⟨hi₁, hi₂, hk₁, hk₂, _, hgt⟩
    have : (i - 1) * p + p = i * p := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨hk₁, hk₂⟩⟩, by omega⟩
  · rintro ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq
    rw [List.mem_toFinset, mem_coulombPairs] at h₁ h₂
    rcases Prod.mk.inj heq with ⟨hi, hk⟩; ext <;> omega
  · rintro ⟨i', k⟩ hx; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
    rcases hx with ⟨⟨⟨hi₁, hi₂⟩, ⟨hk₁, hk₂⟩⟩, hlt⟩
    refine ⟨(i' + 1, k), ?_, Prod.ext (by omega) rfl⟩
    rw [List.mem_toFinset, mem_coulombPairs, boxesUpToCol_ones, ite_eq_right (by omega : k ≠ 0)]
    exact ⟨by omega, by omega, hk₁, hk₂, by omega, by rw [Nat.add_one_mul]; omega⟩

/-- **Exact Type I maximal-puncture rank**: for `1 ≤ p` and `1 ≤ N`,
`2 * adRank p N N [1^N] + (p + N + gcd(p, N)) = p * N + 2`. -/
theorem adRank_typeI_ones {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    2 * adRank p N N (TauCeti.Nat.Partition.ones N) + (p + N + Nat.gcd p N) = p * N + 2 := by
  let G := Finset.Ico 1 N ×ˢ Finset.Ico 1 p
  let Slt := G.filter fun x ↦ x.2 * N < x.1 * p
  let Sgt := G.filter fun x ↦ x.1 * p < x.2 * N
  let Seq := G.filter fun x ↦ x.2 * N = x.1 * p
  have hrank : adRank p N N (TauCeti.Nat.Partition.ones N) = Slt.card := by
    have h := coulombPairs_typeI_ones_sum (p := p) (N := N) (fun _ ↦ 1)
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one, Finset.sum_const] at h
    rw [adRank_def, coulombSpectrum_def, Multiset.coe_card, List.length_map, h]
  have hSlt_eq_Sgt : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun x _ ↦ (N - x.1, p - x.2)) (fun ⟨i, k⟩ hx ↦ by
      simp only [Slt, Sgt, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
      have := grid_reflect hx.1.1.2.le hx.1.2.2.le
      exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩)
      (fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
        simp only [Slt, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h₁ h₂
        rcases Prod.mk.inj heq with ⟨hi, hk⟩; ext <;> omega)
      (fun ⟨i, k⟩ hx ↦ by
        simp only [Slt, Sgt, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx ⊢
        have := grid_reflect hx.1.1.2.le hx.1.2.2.le
        exact ⟨(N - i, p - k),
          ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by dsimp only; omega⟩,
          Prod.ext (by omega) (by omega)⟩)
  set m := Nat.gcd p N; set q := p / m; set n := N / m
  have hmpos : 0 < m := Nat.gcd_pos_of_pos_left N hp
  have hp_eq : m * q = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)
  have hN_eq : m * n = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)
  have hcop : Nat.Coprime q n := Nat.coprime_div_gcd_div_gcd hmpos
  have hqpos : 0 < q := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hp_eq; omega
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hN_eq; omega
  have hSeq_card : Seq.card = m - 1 := by
    rw [← Nat.card_Ico 1 m]; symm
    refine Finset.card_bij (fun t _ ↦ (t * n, t * q)) (fun t ht ↦ by
      rw [Finset.mem_Ico] at ht
      simp only [Seq, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      refine ⟨⟨⟨Nat.mul_pos ht.1 hnpos, hN_eq ▸ Nat.mul_lt_mul_of_pos_right ht.2 hnpos⟩,
        ⟨Nat.mul_pos ht.1 hqpos, hp_eq ▸ Nat.mul_lt_mul_of_pos_right ht.2 hqpos⟩⟩, ?_⟩
      rw [← hN_eq, ← hp_eq]; ring)
      (fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_right hnpos (Prod.mk.inj heq).1) (fun ⟨i, k⟩ hx ↦ by
      simp only [Seq, G, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hx
      have heq' : k * n = i * q := Nat.eq_of_mul_eq_mul_left hmpos (by
        calc m * (k * n) = k * (m * n) := by ring
          _ = i * (m * q) := by rw [hN_eq, hp_eq]; exact hx.2
          _ = m * (i * q) := by ring)
      have hni : n ∣ i := hcop.symm.dvd_of_dvd_mul_right ⟨k, by linarith⟩
      rcases hni with ⟨t, rfl⟩
      have hkq : k = t * q := Nat.eq_of_mul_eq_mul_right hnpos (by linarith)
      have ht1 : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hx; omega
      have htm : t < m := by
        by_contra h
        have : N ≤ n * t := by
          rw [← hN_eq, mul_comm m n]; exact Nat.mul_le_mul_left n (by omega)
        omega
      exact ⟨t, Finset.mem_Ico.mpr ⟨ht1, htm⟩, Prod.ext (mul_comm t n) hkq.symm⟩)
  have hpart : G.card = Slt.card + Sgt.card + Seq.card := by
    have hunion : (Slt ∪ Sgt) ∪ Seq = G := by
      ext x; simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
      exact ⟨by rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h, fun hx ↦ by
        rcases lt_trichotomy (x.2 * N) (x.1 * p) with h | h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl (Or.inr ⟨hx, h⟩)⟩
    rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2; omega),
      Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
  have hGcard : G.card = (N - 1) * (p - 1) := by simp [G, Finset.card_product]
  have hrel : 2 * adRank p N N (TauCeti.Nat.Partition.ones N) + (m - 1) = (N - 1) * (p - 1) := by
    omega
  zify [hp, hN, hmpos] at hrel ⊢; nlinarith

private theorem posLinearGridSum_comm (p N : ℕ) :
    posLinearGridSum p N = posLinearGridSum N p := by
  rw [posLinearGridSum, posLinearGridSum, ← Finset.sum_product', ← Finset.sum_product']
  refine Finset.sum_bij (fun x _ ↦ (p - x.2, N - x.1))
    (fun ⟨i, k⟩ hx ↦ by simp only [Finset.mem_product, Finset.mem_Ico] at hx ⊢; omega)
    (fun ⟨i₁, k₁⟩ h₁ ⟨i₂, k₂⟩ h₂ heq ↦ by
      simp only [Finset.mem_product, Finset.mem_Ico] at h₁ h₂
      rcases Prod.mk.inj heq with ⟨hk, hi⟩; ext <;> omega)
    (fun ⟨k, i⟩ hx ↦ by
      simp only [Finset.mem_product, Finset.mem_Ico] at hx ⊢
      exact ⟨(N - i, p - k), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
        Prod.ext (by omega) (by omega)⟩)
    (fun ⟨i, k⟩ hx ↦ by
      simp only [Finset.mem_product, Finset.mem_Ico] at hx
      have := grid_reflect hx.1.2.le hx.2.2.le; dsimp only; split_ifs <;> omega)

private theorem six_mul_sum_sq_Ico {N : ℕ} (hN : 1 ≤ N) :
    6 * (∑ i ∈ Finset.Ico 1 N, (i : ℤ) ^ 2) =
      ((N : ℤ) - 1) * (N : ℤ) * (2 * (N : ℤ) - 1) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add, ih, Nat.cast_add, Nat.cast_one]; ring

private theorem six_mul_sum_tri_Ico {N : ℕ} (hN : 1 ≤ N) :
    6 * (∑ i ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico 1 i, ((i : ℤ) - (k : ℤ))) =
      (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
  have hinner : ∀ n : ℕ, 1 ≤ n →
      2 * (∑ k ∈ Finset.Ico 1 n, ((n : ℤ) - (k : ℤ))) = (n : ℤ) * ((n : ℤ) - 1) := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ m hm ihm =>
      rw [Finset.sum_Ico_succ_top hm, Nat.cast_add, Nat.cast_one,
        show (m : ℤ) + 1 - m = 1 by ring,
        show ∑ k ∈ Finset.Ico 1 m, ((m : ℤ) + 1 - (k : ℤ)) =
          ∑ k ∈ Finset.Ico 1 m, (((m : ℤ) - (k : ℤ)) + 1) from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub hm, Nat.cast_one]; linarith
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add, ih, Nat.cast_add, Nat.cast_one]
    linear_combination 3 * hinner n hn

private theorem posLinearGridSum_add_right {p' N : ℕ} (hp' : 1 ≤ p') :
    (posLinearGridSum (p' + N) N : ℤ) =
      (p' : ℤ) * (∑ i ∈ Finset.Ico 1 N, (i : ℤ) ^ 2) +
        (N : ℤ) * (∑ i ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico 1 i, ((i : ℤ) - (k : ℤ))) +
        (posLinearGridSum p' N : ℤ) := by
  have hrow : ∀ i ∈ Finset.Ico 1 N,
      ((∑ k ∈ Finset.Ico 1 (p' + N),
        if k * N < i * (p' + N) then i * (p' + N) - k * N else 0 : ℕ) : ℤ) =
        (p' : ℤ) * (i : ℤ) ^ 2 + (N : ℤ) * (∑ k ∈ Finset.Ico 1 i, ((i : ℤ) - (k : ℤ))) +
          ((∑ j ∈ Finset.Ico 1 p',
            if j * N < i * p' then i * p' - j * N else 0 : ℕ) : ℤ) := by
    intro i hi; rw [Finset.mem_Ico] at hi
    rw [show Finset.Ico 1 (p' + N) = Finset.Ico 1 (i + 1) ∪ Finset.Ico (i + 1) (p' + N) from
        (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _),
      show Finset.Ico (i + 1) (p' + N) =
          Finset.Ico (i + 1) (i + p') ∪ Finset.Ico (i + p') (p' + N)
        from (Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)).symm,
      Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _)]
    have h3 : ∑ k ∈ Finset.Ico (i + p') (p' + N),
        (if k * N < i * (p' + N) then i * (p' + N) - k * N else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; rw [ite_eq_right (Nat.not_lt.mpr (by nlinarith))]
    have h2 : ∑ k ∈ Finset.Ico (i + 1) (i + p'),
        (if k * N < i * (p' + N) then i * (p' + N) - k * N else 0) =
        ∑ j ∈ Finset.Ico 1 p', if j * N < i * p' then i * p' - j * N else 0 := by
      refine Finset.sum_bij (fun k _ ↦ k - i) (fun k hk ↦ by rw [Finset.mem_Ico] at hk ⊢; omega)
        (fun k₁ h₁ k₂ h₂ heq ↦ by rw [Finset.mem_Ico] at h₁ h₂; omega)
        (fun j hj ↦ by rw [Finset.mem_Ico] at hj; exact ⟨j + i, Finset.mem_Ico.mpr ⟨by omega,
          by omega⟩, by omega⟩) (fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        rw [show k * N = (k - i) * N + i * N by rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)],
          Nat.mul_add]; split_ifs <;> omega)
    rw [h3, add_zero, h2, Nat.cast_add, Nat.cast_sum, Finset.sum_congr rfl fun k hk ↦ show
        ((if k * N < i * (p' + N) then i * (p' + N) - k * N else 0 : ℕ) : ℤ) =
          (i : ℤ) * (p' : ℤ) + (N : ℤ) * ((i : ℤ) - (k : ℤ)) by
      rw [Finset.mem_Ico] at hk; have hlt : k * N < i * (p' + N) := by nlinarith
      rw [ite_eq_left hlt, Nat.cast_sub hlt.le, Nat.cast_mul, Nat.cast_add, Nat.cast_mul]; ring,
      Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, show i + 1 - 1 = i by omega,
      nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_Ico_succ_top hi.1, sub_self, add_zero]; ring
  rw [posLinearGridSum, posLinearGridSum, Nat.cast_sum, Finset.sum_congr rfl hrow,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Nat.cast_sum]

/-- **Exact lattice-point linear sum identity**: for `1 ≤ p` and `1 ≤ N`,
`12 * ∑_{1 ≤ i < N, 1 ≤ k < p, kN < ip} (ip - kN) + (3 N^2 p + 3 N p^2 + gcd(p, N)^2)
= 2 N^2 p^2 + 3 N p + p^2 + N^2`. -/
theorem sum_pos_linear_grid {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    12 * (∑ i ∈ Finset.Ico 1 N, ∑ k ∈ Finset.Ico 1 p,
        if k * N < i * p then i * p - k * N else 0) +
      (3 * N ^ 2 * p + 3 * N * p ^ 2 + (Nat.gcd p N) ^ 2) =
      2 * N ^ 2 * p ^ 2 + 3 * N * p + p ^ 2 + N ^ 2 := by
  change 12 * posLinearGridSum p N + _ = _
  suffices h : ∀ s p N : ℕ, p + N = s → 1 ≤ p → 1 ≤ N →
      (12 * posLinearGridSum p N : ℤ) +
        (3 * (N : ℤ) ^ 2 * (p : ℤ) + 3 * (N : ℤ) * (p : ℤ) ^ 2 + (Nat.gcd p N : ℤ) ^ 2) =
        2 * (N : ℤ) ^ 2 * (p : ℤ) ^ 2 + 3 * (N : ℤ) * (p : ℤ) + (p : ℤ) ^ 2 + (N : ℤ) ^ 2 by
    exact_mod_cast h (p + N) p N rfl hp hN
  intro s; induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p N hsum hp hN; rcases lt_trichotomy p N with hlt | rfl | hgt
    · set N' := N - p
      rw [posLinearGridSum_comm p N, Nat.gcd_comm p N, show N = N' + p by omega,
        posLinearGridSum_add_right (by omega : 1 ≤ N'), Nat.gcd_add_self_left]
      push_cast; linear_combination ih (N' + p) (by omega) N' p rfl (by omega) hp +
        2 * (N' : ℤ) * six_mul_sum_sq_Ico hp + 2 * (p : ℤ) * six_mul_sum_tri_Ico hp
    · have hdiag : (posLinearGridSum p p : ℤ) =
          (p : ℤ) * ∑ i ∈ Finset.Ico 1 p, ∑ k ∈ Finset.Ico 1 i, ((i : ℤ) - (k : ℤ)) := by
        rw [posLinearGridSum, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
        have hzero : ∑ k ∈ Finset.Ico i p,
            ((if k * p < i * p then i * p - k * p else 0 : ℕ) : ℤ) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Ico] at hk
            rw [ite_eq_right (Nat.not_lt.mpr (Nat.mul_le_mul_right p hk.1)), Nat.cast_zero]
        rw [Nat.cast_sum, Finset.mul_sum,
          show Finset.Ico 1 p = Finset.Ico 1 i ∪ Finset.Ico i p from
            (Finset.Ico_union_Ico_eq_Ico hi.1 hi.2.le).symm,
          Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), hzero, add_zero]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [Finset.mem_Ico] at hk
          have hlt' : k * p < i * p := Nat.mul_lt_mul_of_pos_right hk.2 hp
          rw [ite_eq_left hlt', Nat.cast_sub hlt'.le, Nat.cast_mul, Nat.cast_mul]; ring
      rw [hdiag, Nat.gcd_self]; linear_combination 2 * (p : ℤ) * six_mul_sum_tri_Ico hp
    · set p' := p - N
      rw [show p = p' + N by omega, posLinearGridSum_add_right (by omega : 1 ≤ p'),
        Nat.gcd_add_self_left]
      push_cast; linear_combination ih (p' + N) (by omega) p' N rfl (by omega) hN +
        2 * (p' : ℤ) * six_mul_sum_sq_Ico hN + 2 * (N : ℤ) * six_mul_sum_tri_Ico hN

/-- **Closed form for Type I UV central charge $c$** (`1 ≤ p`, `1 ≤ N`). -/
theorem cCentralChargeUV_typeI_eq {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    cCentralChargeUV p N N =
      ((N * (N - 1) * (p - 1) : ℕ) : ℚ) / 12 +
        (adRank p N N (TauCeti.Nat.Partition.ones N) : ℚ) / 6 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr := adRank_typeI_ones hp hN
  have hgcd : 1 ≤ Nat.gcd p N := Nat.gcd_pos_of_pos_left N hp
  have hsum : 2 * adRank p N N (TauCeti.Nat.Partition.ones N) +
      manifestFlavourRank p N N (TauCeti.Nat.Partition.ones N) = p * (N - 1) := by
    rw [manifestFlavourRank_typeI_ones, Nat.gcd_comm N p]
    have : p * (N - 1) + p = p * N := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hN]
    omega
  rw [cCentralChargeUV_def, hsum, deltaMaxUV_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hN, Nat.cast_sub hp, Nat.cast_one]; field_simp

private theorem shapereTachikawa_typeI_ones_eq {p N : ℕ} (hp : 1 ≤ p) :
    4 * (p : ℚ) * shapereTachikawa (coulombSpectrum p N N (TauCeti.Nat.Partition.ones N)) =
      (p : ℚ) * (adRank p N N (TauCeti.Nat.Partition.ones N) : ℚ) +
        2 * (posLinearGridSum p N : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [shapereTachikawa_def, coulombSpectrum_def, adRank_def, coulombSpectrum_def,
    Multiset.coe_card, List.length_map, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  have hmul : (p : ℚ) * (((coulombPairs p N N (TauCeti.Nat.Partition.ones N)).map
      ((fun Δ : ℚ ↦ 2 * Δ - 1) ∘ fun x ↦ ((x.1 * p - x.2 * N : ℕ) : ℚ) / (p : ℚ))).sum) =
      ((coulombPairs p N N (TauCeti.Nat.Partition.ones N)).map
        fun x ↦ (p : ℚ) + 2 * (((x.1 - 1) * p - x.2 * N : ℕ) : ℚ)).sum := by
    rw [← List.sum_map_mul_left]; refine congrArg List.sum (List.map_congr_left fun ⟨i, k⟩ hx ↦ ?_)
    rw [mem_coulombPairs] at hx; rcases hx with ⟨hi₁, _, _, _, _, hgt⟩
    have : (i - 1) * p + p = i * p := by rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    simp only [Function.comp_def]
    rw [Nat.cast_sub (by omega : k * N ≤ i * p), Nat.cast_sub (by omega : k * N ≤ (i - 1) * p),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ i), Nat.cast_one]
    field_simp; ring
  have hgrid : ((coulombPairs p N N (TauCeti.Nat.Partition.ones N)).map
      fun x ↦ (((x.1 - 1) * p - x.2 * N : ℕ) : ℚ)).sum = (posLinearGridSum p N : ℚ) := by
    have hnat : ((coulombPairs p N N (TauCeti.Nat.Partition.ones N)).map
        fun x ↦ (x.1 - 1) * p - x.2 * N).sum = posLinearGridSum p N := by
      rw [posLinearGridSum, ← Finset.sum_product', ← Finset.sum_filter]
      exact coulombPairs_typeI_ones_sum fun x ↦ x.1 * p - x.2 * N
    rw [← hnat, Nat.cast_list_sum, List.map_map]; rfl
  rw [List.sum_map_add, List.map_const', List.sum_replicate, nsmul_eq_mul,
    List.sum_map_mul_left, hgrid] at hmul; linear_combination hmul

/-- **Closed form for Type I UV $48(c - a)$** (`1 ≤ p`, `1 ≤ N`). -/
theorem c_sub_a_UV_typeI {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) :
    48 * (cCentralChargeUV p N N - aCentralChargeUV p N N) =
      (((p : ℚ) - 1) * (N : ℚ) ^ 2 + (Nat.gcd p N : ℚ) ^ 2) / (p : ℚ) +
        (Nat.gcd p N : ℚ) - 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc := cCentralChargeUV_typeI_eq hp hN
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN, Nat.cast_sub hp, Nat.cast_one] at hc
  have hr : 2 * (adRank p N N (TauCeti.Nat.Partition.ones N) : ℚ) +
      ((p : ℚ) + (N : ℚ) + (Nat.gcd p N : ℚ)) = (p : ℚ) * (N : ℚ) + 2 := by
    exact_mod_cast adRank_typeI_ones hp hN
  have hgrid : 12 * (posLinearGridSum p N : ℚ) +
      (3 * (N : ℚ) ^ 2 * (p : ℚ) + 3 * (N : ℚ) * (p : ℚ) ^ 2 + (Nat.gcd p N : ℚ) ^ 2) =
      2 * (N : ℚ) ^ 2 * (p : ℚ) ^ 2 + 3 * (N : ℚ) * (p : ℚ) + (p : ℚ) ^ 2 + (N : ℚ) ^ 2 := by
    exact_mod_cast sum_pos_linear_grid hp hN
  field_simp
  linear_combination 24 * (p : ℚ) * hc - 24 * (p : ℚ) * two_mul_aUV_sub_cUV p N N -
    6 * shapereTachikawa_typeI_ones_eq hp - (p : ℚ) * hr - hgrid

/-- **Closed form for Type I IR $48(c - a)$** (`1 ≤ p`, `1 ≤ N`, any `Y : Nat.Partition N`). -/
theorem c_sub_a_IR_typeI {p N : ℕ} (hp : 1 ≤ p) (hN : 1 ≤ N) (Y : Nat.Partition N) :
    48 * (cCentralChargeIR p N N Y - aCentralChargeIR p N N Y) =
      (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) -
        ((N : ℚ) ^ 2 - (Nat.gcd p N : ℚ) ^ 2) / (p : ℚ) + (Nat.gcd p N : ℚ) - 2 := by
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hng : 2 * (ngCount Y : ℚ) + (((Y.conjugate.parts.map (· ^ 2)).sum : ℕ) : ℚ) =
      (N : ℚ) ^ 2 := by exact_mod_cast two_mul_ngCount_add_sum_sq_conjugate_parts Y
  have h1 : 48 * (cCentralChargeIR p N N Y - aCentralChargeIR p N N Y) =
      48 * (cCentralChargeUV p N N - aCentralChargeUV p N N) - 2 * (ngCount Y : ℚ) := by
    linarith [aIR_sub_cIR_eq p N N Y]
  rw [h1, c_sub_a_UV_typeI hp hN]; field_simp; linear_combination -((p : ℚ) * hng)

end TypeIClosedForms

/-! ### 2. General Gauging Partition Construction (`eq:Ytilde` and `eq:typeIwEMD`) -/

section GaugingConstruction

/-- Positive part $[\widetilde{Y}_+]$ of $[\widetilde{Y}]$ (`eq:Ytilde`), collecting `q - y`
for all parts `y ∈ Y.parts` strictly below `q`. -/
def yTildePosParts (q : ℕ) {N : ℕ} (Y : Nat.Partition N) : Multiset ℕ :=
  (Y.parts.filter (· < q)).map (q - ·)
theorem yTildePosParts_def (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    yTildePosParts q Y = (Y.parts.filter (· < q)).map (q - ·) := by rfl

/-- Negative part $[\widetilde{Y}_-]$ of $[\widetilde{Y}]$ (`eq:Ytilde`), collecting `y - q`
for all parts `y ∈ Y.parts` strictly above `q`. -/
def yTildeNegParts (q : ℕ) {N : ℕ} (Y : Nat.Partition N) : Multiset ℕ :=
  (Y.parts.filter (q < ·)).map (· - q)
theorem yTildeNegParts_def (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    yTildeNegParts q Y = (Y.parts.filter (q < ·)).map (· - q) := by rfl

/-- Multiplicity $\widetilde{N}_0 = l_q$ of parts equal to `q` in `Y` (`eq:Ytilde`). -/
def yTildeZeroCount (q : ℕ) {N : ℕ} (Y : Nat.Partition N) : ℕ := Y.parts.count q
theorem yTildeZeroCount_def (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    yTildeZeroCount q Y = Y.parts.count q := by rfl

private theorem sum_min_add_filter_sub (q : ℕ) (s : Multiset ℕ) :
    (s.map (min q)).sum + ((s.filter (q < ·)).map (· - q)).sum = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons]
    split_ifs <;> simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons,
      zero_add] <;> omega

private theorem sum_filter_lt_sub_add_min (q : ℕ) (s : Multiset ℕ) :
    ((s.filter (· < q)).map (q - ·)).sum + (s.map (min q)).sum = q * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons, Multiset.card_cons,
      Nat.mul_succ]
    split_ifs <;> simp only [Multiset.singleton_add, Multiset.map_cons, Multiset.sum_cons,
      zero_add] <;> omega

/-- Exact box decomposition `boxesUpToCol Y q + (yTildeNegParts q Y).sum = N`. -/
theorem boxesUpToCol_add_yTildeNegParts_sum (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    boxesUpToCol Y q + (yTildeNegParts q Y).sum = N := by
  rw [boxesUpToCol_def, yTildeNegParts_def, sum_min_add_filter_sub, Y.parts_sum]

/-- Box count below height `q`: `(yTildeNegParts q Y).sum = N - boxesUpToCol Y q`. -/
theorem yTildeNegParts_sum_eq_sub_boxesUpToCol (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    (yTildeNegParts q Y).sum = N - boxesUpToCol Y q := by
  have := boxesUpToCol_add_yTildeNegParts_sum q Y; omega

/-- Upper-rectangle complement box sum `(yTildePosParts q Y).sum + boxesUpToCol Y q = q * L`. -/
theorem yTildePosParts_sum_add_boxesUpToCol (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    (yTildePosParts q Y).sum + boxesUpToCol Y q = q * Y.parts.card := by
  rw [yTildePosParts_def, boxesUpToCol_def, sum_filter_lt_sub_add_min]

/-- Signed sum identity `(yTildePosParts q Y).sum - (yTildeNegParts q Y).sum = q * L - N`. -/
theorem yTildePos_sub_yTildeNeg (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    ((yTildePosParts q Y).sum : ℤ) - ((yTildeNegParts q Y).sum : ℤ) =
      (q : ℤ) * (Y.parts.card : ℤ) - (N : ℤ) := by
  have := yTildePosParts_sum_add_boxesUpToCol q Y
  have := boxesUpToCol_add_yTildeNegParts_sum q Y; omega

/-- Part-count decomposition `L_+ + Ñ_0 + L_- = L` relative to height `q`. -/
theorem card_filter_lt_add_zeroCount_add_gt (q : ℕ) {N : ℕ} (Y : Nat.Partition N) :
    (Y.parts.filter (· < q)).card + yTildeZeroCount q Y + (Y.parts.filter (q < ·)).card =
      Y.parts.card := by
  rw [yTildeZeroCount_def]
  induction Y.parts using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.filter_cons, Multiset.count_cons, Multiset.card_cons]
    rcases lt_trichotomy a q with h | rfl | h
    · simp only [h, show ¬ (q < a) by omega, h.ne', ↓reduceIte, Multiset.singleton_add,
        Multiset.card_cons, zero_add, add_zero]; omega
    · simp only [lt_irrefl, ↓reduceIte, zero_add]; omega
    · simp only [h, show ¬ (a < q) by omega, h.ne, ↓reduceIte, Multiset.singleton_add,
        Multiset.card_cons, zero_add, add_zero]; omega

/-- Positivity of `p / gcd(p, N)` when `0 < p`. -/
theorem div_gcd_pos_left {p : ℕ} (hp : 0 < p) (N : ℕ) : 0 < p / Nat.gcd p N :=
  Nat.pos_of_ne_zero fun h0 ↦ by
    have := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N); rw [h0, mul_zero] at this; omega

/-- **Non-negativity of gauge rank**: if every part of `Y : Nat.Partition N` is at most `p`,
then `N / gcd(p, N) ≤ boxesUpToCol Y (p / gcd(p, N))`. -/
theorem div_gcd_le_boxesUpToCol_of_le {p N : ℕ} (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    N / Nat.gcd p N ≤ boxesUpToCol Y (p / Nat.gcd p N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rcases Multiset.exists_mem_of_ne_zero (s := Y.parts) fun h0 ↦ by
        have hs := Y.parts_sum; rw [h0] at hs; simp at hs; omega with ⟨y₀, hy₀⟩
    set m := Nat.gcd p N
    have hm : 0 < m := Nat.gcd_pos_of_pos_left N (lt_of_lt_of_le (Y.parts_pos hy₀) (hY y₀ hy₀))
    have hp_eq : m * (p / m) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p N)
    refine Nat.le_of_mul_le_mul_left ?_ hm
    calc m * (N / m) = (Y.parts.map id).sum := by
          rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right p N), Multiset.map_id, Y.parts_sum]
      _ ≤ (Y.parts.map fun y ↦ m * min (p / m) y).sum :=
          Multiset.sum_map_le_sum_map _ _ fun y hy ↦ by
            rcases le_total y (p / m) with h1 | h1
            · rw [min_eq_right h1, id_eq]; exact Nat.le_mul_of_pos_left y hm
            · rw [min_eq_left h1, id_eq]; exact (hY y hy).trans hp_eq.symm.le
      _ = m * boxesUpToCol Y (p / m) := by rw [boxesUpToCol_def, ← Multiset.sum_map_mul_left]

/-- Bounding `N / gcd(p, N) ≤ (p / gcd(p, N)) * Y.parts.card` when parts of `Y` are `≤ p`. -/
theorem div_gcd_le_mul_card {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    N / Nat.gcd p N ≤ (p / Nat.gcd p N) * Y.parts.card := by
  have := div_gcd_le_boxesUpToCol_of_le Y hY
  have := yTildePosParts_sum_add_boxesUpToCol (p / Nat.gcd p N) Y; omega

/-- Rank $r = \mathrm{boxesUpToCol}(Y, q) - N / m$ of the gauged $\mathfrak{su}(r)$ algebra
(`eq:typeIwEMD`). -/
def rGauge (p N : ℕ) (Y : Nat.Partition N) : ℕ :=
  boxesUpToCol Y (p / Nat.gcd p N) - N / Nat.gcd p N
theorem rGauge_def (p N : ℕ) (Y : Nat.Partition N) :
    rGauge p N Y = boxesUpToCol Y (p / Nat.gcd p N) - N / Nat.gcd p N := by rfl

/-- Additive box-count identity `N / m + rGauge p N Y = boxesUpToCol Y q`. -/
theorem div_gcd_add_rGauge {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    N / Nat.gcd p N + rGauge p N Y = boxesUpToCol Y (p / Nat.gcd p N) := by
  rw [rGauge_def, Nat.add_sub_cancel' (div_gcd_le_boxesUpToCol_of_le Y hY)]

/-- Explicit paper formula `rGauge p N Y = N - N / m - (yTildeNegParts q Y).sum`. -/
theorem rGauge_eq_sub {p N : ℕ} (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    rGauge p N Y = N - N / Nat.gcd p N - (yTildeNegParts (p / Nat.gcd p N) Y).sum := by
  have := boxesUpToCol_add_yTildeNegParts_sum (p / Nat.gcd p N) Y
  have := div_gcd_le_boxesUpToCol_of_le Y hY; rw [rGauge_def]; omega

/-- Rank $N_{\mathrm{top}} = q L - N / m$ of the top Type I theory in `eq:typeIwEMD`. -/
def gaugingTopSize (p N : ℕ) (Y : Nat.Partition N) : ℕ :=
  (p / Nat.gcd p N) * Y.parts.card - N / Nat.gcd p N
theorem gaugingTopSize_def (p N : ℕ) (Y : Nat.Partition N) :
    gaugingTopSize p N Y = (p / Nat.gcd p N) * Y.parts.card - N / Nat.gcd p N := by rfl

/-- Rank $N_{\mathrm{bot}} = N - N / m = (m - 1)(N / m)$ of the bottom Type I theory. -/
def gaugingBotSize (p N : ℕ) : ℕ := N - N / Nat.gcd p N
theorem gaugingBotSize_def (p N : ℕ) : gaugingBotSize p N = N - N / Nat.gcd p N := by rfl

/-- Product form `gaugingBotSize p N = (m - 1) * (N / m)`. -/
theorem gaugingBotSize_eq_mul (p N : ℕ) :
    gaugingBotSize p N = (Nat.gcd p N - 1) * (N / Nat.gcd p N) := by
  rcases Nat.eq_zero_or_pos (Nat.gcd p N) with hm0 | hm
  · simp [gaugingBotSize_def, (Nat.gcd_eq_zero_iff.mp hm0).2]
  · rw [gaugingBotSize_def, Nat.sub_mul, one_mul, Nat.mul_div_cancel' (Nat.gcd_dvd_right p N)]

/-- Top partition $[\widetilde{Y}_+, 1^{r}]$ of `gaugingTopSize p N Y` in `eq:typeIwEMD`. -/
def gaugingTopPartition (p N : ℕ) (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    Nat.Partition (gaugingTopSize p N Y) where
  parts := yTildePosParts (p / Nat.gcd p N) Y + Multiset.replicate (rGauge p N Y) 1
  parts_pos := fun hz ↦ by
    rcases Multiset.mem_add.mp hz with h | h
    · rcases Multiset.mem_map.mp (yTildePosParts_def _ _ ▸ h) with ⟨y, hy, rfl⟩
      have := (Multiset.mem_filter.mp hy).2; omega
    · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, gaugingTopSize_def]
    have := yTildePosParts_sum_add_boxesUpToCol (p / Nat.gcd p N) Y
    have := div_gcd_add_rGauge Y hY; omega

@[simp] theorem gaugingTopPartition_parts (p N : ℕ) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    (gaugingTopPartition p N Y hY).parts =
      yTildePosParts (p / Nat.gcd p N) Y + Multiset.replicate (rGauge p N Y) 1 := by rfl

/-- Bottom partition $[\widetilde{Y}_-, 1^{r}]$ of `gaugingBotSize p N` in `eq:typeIwEMD`. -/
def gaugingBotPartition (p N : ℕ) (Y : Nat.Partition N) (hY : ∀ y ∈ Y.parts, y ≤ p) :
    Nat.Partition (gaugingBotSize p N) where
  parts := yTildeNegParts (p / Nat.gcd p N) Y + Multiset.replicate (rGauge p N Y) 1
  parts_pos := fun hz ↦ by
    rcases Multiset.mem_add.mp hz with h | h
    · rcases Multiset.mem_map.mp (yTildeNegParts_def _ _ ▸ h) with ⟨y, hy, rfl⟩
      have := (Multiset.mem_filter.mp hy).2; omega
    · rw [(Multiset.mem_replicate.mp h).2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, gaugingBotSize_def]
    have := boxesUpToCol_add_yTildeNegParts_sum (p / Nat.gcd p N) Y
    have := div_gcd_add_rGauge Y hY; omega

@[simp] theorem gaugingBotPartition_parts (p N : ℕ) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    (gaugingBotPartition p N Y hY).parts =
      yTildeNegParts (p / Nat.gcd p N) Y + Multiset.replicate (rGauge p N Y) 1 := by rfl

/-- **Top theory has no EMDs** (L2105): `gcd(p / m, gaugingTopSize p N Y) = 1`. -/
theorem gcd_gaugingTop {p N : ℕ} (hp : 0 < p) (Y : Nat.Partition N)
    (hY : ∀ y ∈ Y.parts, y ≤ p) :
    Nat.gcd (p / Nat.gcd p N) (gaugingTopSize p N Y) = 1 := by
  have hle : N / Nat.gcd p N ≤ (p / Nat.gcd p N) * Y.parts.card := div_gcd_le_mul_card Y hY
  have heq : gaugingTopSize p N Y + N / Nat.gcd p N = (p / Nat.gcd p N) * Y.parts.card := by
    rw [gaugingTopSize_def, Nat.sub_add_cancel hle]
  have hd1 := Nat.gcd_dvd_left (p / Nat.gcd p N) (gaugingTopSize p N Y)
  have hcop := (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left N hp)).gcd_eq_one
  exact Nat.eq_one_of_dvd_one <| hcop ▸ Nat.dvd_gcd hd1
    ((Nat.dvd_add_right (Nat.gcd_dvd_right _ _)).mp (heq ▸ dvd_mul_of_dvd_left hd1 _))

/-- **Bottom theory reduces gcd by 1** (L2111):
`gcd((m - 1) * (p / m), gaugingBotSize p N) = m - 1` for `0 < p`. -/
theorem gcd_gaugingBot {p N : ℕ} (hp : 0 < p) :
    Nat.gcd ((Nat.gcd p N - 1) * (p / Nat.gcd p N)) (gaugingBotSize p N) = Nat.gcd p N - 1 := by
  rw [gaugingBotSize_eq_mul, Nat.gcd_mul_left,
    (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left N hp)).gcd_eq_one, mul_one]

end GaugingConstruction

/-! ### 3. Vector/Hypermultiplet Invariants and $\alpha = 1$ Flavour Central Charge -/

section MultipletsAndFlavour

/-- Coulomb branch operator dimensions `{2, 3, ..., r}` contributed by an $\mathfrak{su}(r)$
vector multiplet (empty for `r ≤ 1`). -/
def vectorMultipletCB (r : ℕ) : Multiset ℚ :=
  ((List.range' 2 (r - 1)).map (Nat.cast : ℕ → ℚ) : Multiset ℚ)
theorem vectorMultipletCB_def (r : ℕ) :
    vectorMultipletCB r = ((List.range' 2 (r - 1)).map (Nat.cast : ℕ → ℚ) : Multiset ℚ) := by rfl

/-- Identification of `vectorMultipletCB r` with `(Finset.Icc 2 r).val.map Nat.cast`. -/
theorem vectorMultipletCB_eq_Icc (r : ℕ) :
    vectorMultipletCB r = (Finset.Icc 2 r).val.map Nat.cast := by
  rw [vectorMultipletCB_def, ← Multiset.map_coe]
  refine congrArg (Multiset.map (Nat.cast : ℕ → ℚ)) (Multiset.ext.mpr fun x ↦ ?_)
  have hnodup : (List.range' 2 (r - 1) : Multiset ℕ).Nodup := List.nodup_range'
  by_cases hx : 2 ≤ x ∧ x ≤ r
  · rw [Multiset.count_eq_one_of_mem hnodup
        (Multiset.mem_coe.mpr (List.mem_range'_1.mpr ⟨hx.1, by omega⟩)),
      Multiset.count_eq_one_of_mem (Finset.nodup _) (Finset.mem_val.mpr (Finset.mem_Icc.mpr hx))]
  · rw [Multiset.count_eq_zero.mpr fun hm ↦ hx (by
        have := List.mem_range'_1.mp (Multiset.mem_coe.mp hm); omega),
      Multiset.count_eq_zero.mpr fun hm ↦ hx (Finset.mem_Icc.mp (Finset.mem_val.mp hm))]

/-- Central charge $c_{\mathrm{vec}} = (r^2 - 1)/6$ of an $\mathfrak{su}(r)$ vector multiplet. -/
def cVector (r : ℕ) : ℚ := ((r ^ 2 - 1 : ℕ) : ℚ) / 6
theorem cVector_def (r : ℕ) : cVector r = ((r ^ 2 - 1 : ℕ) : ℚ) / 6 := by rfl

/-- Central charge $a_{\mathrm{vec}} = 5(r^2 - 1)/24$ of an $\mathfrak{su}(r)$ vector multiplet. -/
def aVector (r : ℕ) : ℚ := 5 * ((r ^ 2 - 1 : ℕ) : ℚ) / 24
theorem aVector_def (r : ℕ) : aVector r = 5 * ((r ^ 2 - 1 : ℕ) : ℚ) / 24 := by rfl

/-- Central charge $c_{\mathrm{hyp}} = N_0 r / 12$ of `N0` fundamental hypermultiplets. -/
def cFundHyper (N0 r : ℕ) : ℚ := (N0 * r : ℚ) / 12
theorem cFundHyper_def (N0 r : ℕ) : cFundHyper N0 r = (N0 * r : ℚ) / 12 := by rfl

/-- Central charge $a_{\mathrm{hyp}} = N_0 r / 24$ of `N0` fundamental hypermultiplets. -/
def aFundHyper (N0 r : ℕ) : ℚ := (N0 * r : ℚ) / 24
theorem aFundHyper_def (N0 r : ℕ) : aFundHyper N0 r = (N0 * r : ℚ) / 24 := by rfl

/-- Closed form for `kNG Y 1`: `-2 * (N - Y.parts.card)`. -/
theorem kNG_one {N : ℕ} (Y : Nat.Partition N) :
    kNG Y 1 = -2 * ((N : ℚ) - (Y.parts.card : ℚ)) := by
  rw [kNG_eq_sum_parts, show Y.parts.map (ngPairCount 1) =
      Y.parts.map fun y : ℕ ↦ ((y : ℚ) - 1) / 2 from
    Multiset.map_congr rfl fun y hy ↦ ngPairCount_one_left (Y.parts_pos hy)]
  have h1 : ∀ s : Multiset ℕ,
      (s.map fun y : ℕ ↦ ((y : ℚ) - 1) / 2).sum = ((s.sum : ℚ) - (s.card : ℚ)) / 2 := fun s ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, ih]; ring
  rw [h1 Y.parts, Y.parts_sum]; ring

/-- Type I IR flavour central charge at $\alpha = 1$: `2 * (Y.parts.card - N / p)`. -/
theorem flavourCentralChargeIR_typeI_one (p N : ℕ) (Y : Nat.Partition N) :
    flavourCentralChargeIR p N N Y 1 = 2 * ((Y.parts.card : ℚ) - (N : ℚ) / (p : ℚ)) := by
  rw [flavourCentralChargeIR_def, flavourCentralChargeUV_def, kNG_one, Nat.cast_one, one_mul]; ring

end MultipletsAndFlavour

end Papers.arxiv_2311_12123
