module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Meszka, A. Pasotti, M. A. Pellegrini,
   "The seating couple problem in even case", arXiv:2308.16553v1,
   https://arxiv.org/abs/2308.16553v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16553.KingPrime

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Length Case of the Odd-Order Seating Couple Problem

This module formalizes in Lean with standard Lean axioms the two-distinct-length case ($|S| = 2$)
of the odd-order seating couple characterization on $K_{2n+1}$ (Theorem `\label{thm:MPP}` of
Meszka, Pasotti, and Pellegrini):

- **Divisor reduction**: from `PasottiPellegriniDivisorCond` on $\{x^{n - a}, y^a\}$
  ($1 \le x, y \le n$, $x \ne y$, $1 \le a < n$), $\gcd(x, y, 2n + 1) = 1$, giving four symmetric
  regimes (coprime small-multiplicity or composite grid).
- **Coprime linear builder**: via `relabelUnit`, reduces $\{x^{n - a}, y^a\}$ with
  $\gcd(x, 2n + 1) = 1$ and $a \le \lfloor n / 2 \rfloor$ to $\{1^{n - a}, y'^a\}$
  ($2 \le y' \le n$).
- **Composite grid builder**: for $d = \gcd(x, 2n + 1) \ge 3$ and
  $(d - 1) / 2 \le a \le ((2n + 1) / d) \cdot (d - 1) / 2$, bijects
  `Fin ((2 * n + 1) / d) × Fin d` onto `Fin (2 * n + 1)` via $(i, j) \mapsto (i x + j y) \bmod v$.
- **Characterizations**: proves sufficiency and full equivalence for $|S| = 2$ and $|S| \le 2$.

## Main declarations

- `Papers.«arxiv-2308.16553».exists_isNearOneFactor_twoLengths_odd_order`
- `Papers.«arxiv-2308.16553».pasottiPellegriniConjectureFor_of_card_toFinset_eq_two`
- `Papers.«arxiv-2308.16553».pasottiPellegriniConjectureFor_of_card_toFinset_le_two`

## Source correspondence

- Introduction, Theorem `\label{thm:MPP}` (`main.tex` lines 133–138, $|S| = 2$ case):
  `exists_isNearOneFactor_twoLengths_odd_order`,
  `pasottiPellegriniConjectureFor_of_card_toFinset_eq_two`, and
  `pasottiPellegriniConjectureFor_of_card_toFinset_le_two`.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Generic Two-Length Near 1-Factor Builder -/

private theorem injective_sumElim_of_cover_ne {ι α : Type*} [Fintype ι] [Fintype α]
    {n : ℕ} {u w : ι → α} (king : α)
    (hcard_ι : Fintype.card ι = n) (hcard_α : Fintype.card α = 2 * n + 1)
    (hcov : ∀ z : α, z ≠ king → (∃ i, u i = z) ∨ (∃ i, w i = z)) :
    Function.Injective (Sum.elim u w) := by
  classical
  have hsub : Finset.univ.erase king ⊆ Finset.univ.image (Sum.elim u w) := by
    intro z hz
    rcases hcov z (Finset.ne_of_mem_erase hz) with ⟨i, hi⟩ | ⟨i, hi⟩
    · exact Finset.mem_image.mpr ⟨Sum.inl i, Finset.mem_univ _, hi⟩
    · exact Finset.mem_image.mpr ⟨Sum.inr i, Finset.mem_univ _, hi⟩
  have hle1 : 2 * n ≤ (Finset.univ.image (Sum.elim u w)).card := by
    have hcard_erase : (Finset.univ.erase king).card = 2 * n := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ king), Finset.card_univ, hcard_α]; omega
    exact hcard_erase ▸ Finset.card_le_card hsub
  have hle2 : (Finset.univ.image (Sum.elim u w)).card ≤ (Finset.univ : Finset (ι ⊕ ι)).card :=
    Finset.card_image_le
  have hcard_sum : (Finset.univ : Finset (ι ⊕ ι)).card = 2 * n := by
    rw [Finset.card_univ, Fintype.card_sum, hcard_ι]; omega
  have hinjOn := Finset.card_image_iff.mp (by omega :
    (Finset.univ.image (Sum.elim u w)).card = (Finset.univ : Finset (ι ⊕ ι)).card)
  exact fun p q hpq ↦ hinjOn (Finset.mem_univ p) (Finset.mem_univ q) hpq

private theorem univ_val_sum {α β : Type*} [Fintype α] [Fintype β] :
    (Finset.univ : Finset (α ⊕ β)).val =
      (Finset.univ : Finset α).val.map Sum.inl + (Finset.univ : Finset β).val.map Sum.inr := by
  classical
  have hfin : (Finset.univ : Finset (α ⊕ β)) =
      (Finset.univ : Finset α).disjSum (Finset.univ : Finset β) := by ext x; cases x <;> simp
  rw [hfin]; rfl

private theorem exists_isNearOneFactor_of_twoType_pairs {α β : Type*} [Fintype α] [Fintype β]
    {n x y a : ℕ} (ha : a ≤ n)
    (uA wA : α → Fin (2 * n + 1)) (uB wB : β → Fin (2 * n + 1))
    (hcardA : Fintype.card α = n - a) (hcardB : Fintype.card β = a)
    (hdistA : ∀ i, circDist (uA i) (wA i) = x) (hdistB : ∀ j, circDist (uB j) (wB j) = y)
    (king : Fin (2 * n + 1))
    (hcov : ∀ z : Fin (2 * n + 1), z ≠ king →
      (∃ i, uA i = z) ∨ (∃ i, wA i = z) ∨ (∃ j, uB j = z) ∨ (∃ j, wB j = z)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  let u : α ⊕ β → Fin (2 * n + 1) := Sum.elim uA uB
  let w : α ⊕ β → Fin (2 * n + 1) := Sum.elim wA wB
  have hcard : Fintype.card (α ⊕ β) = n := by rw [Fintype.card_sum, hcardA, hcardB]; omega
  have hinj : Function.Injective (Sum.elim u w) := by
    refine injective_sumElim_of_cover_ne king hcard (Fintype.card_fin (2 * n + 1)) fun z hz ↦ ?_
    rcases hcov z hz with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨Sum.inl i, hi⟩
    · exact Or.inr ⟨Sum.inl i, hi⟩
    · exact Or.inl ⟨Sum.inr j, hj⟩
    · exact Or.inr ⟨Sum.inr j, hj⟩
  refine ⟨subgraphOfDisjointPairs u w hinj,
    isNearOneFactor_subgraphOfDisjointPairs u w hinj hcard, ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs, univ_val_sum, Multiset.map_add,
    Multiset.map_map, Multiset.map_map]
  have hA : ((Finset.univ : Finset α).val.map ((fun e ↦ circDist (u e) (w e)) ∘ Sum.inl)) =
      Multiset.replicate (n - a) x := by
    have hcongr : ((Finset.univ : Finset α).val.map ((fun e ↦ circDist (u e) (w e)) ∘ Sum.inl)) =
        (Finset.univ : Finset α).val.map (fun _ ↦ x) := Multiset.map_congr rfl fun i _ ↦ hdistA i
    rw [hcongr, Multiset.map_const', Finset.card_val, Finset.card_univ, hcardA]
  have hB : ((Finset.univ : Finset β).val.map ((fun e ↦ circDist (u e) (w e)) ∘ Sum.inr)) =
      Multiset.replicate a y := by
    have hcongr : ((Finset.univ : Finset β).val.map ((fun e ↦ circDist (u e) (w e)) ∘ Sum.inr)) =
        (Finset.univ : Finset β).val.map (fun _ ↦ y) := Multiset.map_congr rfl fun j _ ↦ hdistB j
    rw [hcongr, Multiset.map_const', Finset.card_val, Finset.card_univ, hcardB]
  rw [hA, hB]

private theorem odd_of_dvd_two_mul_add_one {n d : ℕ} (hd : d ∣ 2 * n + 1) : d % 2 = 1 := by
  rcases hd with ⟨m, hm⟩
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · exfalso; have hmul : (d * m) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
    rw [← hm] at hmul; omega
  · exact h1

/-! ### 2. Builder 1: Coprime Linear Matching Construction -/

private theorem circDist_fin_step {n d : ℕ} (hd : d ≤ n) {u w : Fin (2 * n + 1)}
    (hw : w.val = u.val + d) : circDist u w = d := by
  have hlin : linearDist u w = d := by rw [linearDist_eq_sub_of_le (by omega)]; omega
  rw [circDist_eq_linearDist_of_le (by rw [hlin]; omega), hlin]

private theorem mul_add_div_mod {b yp t : ℕ} (ht : t < yp) :
    (b * yp + t) / yp = b ∧ (b * yp + t) % yp = t :=
  ⟨by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, add_zero],
   by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]⟩

/-- Realizes `{1^(n - a), yp^a}` on `K_{2n+1}` when `2 ≤ yp ≤ n` and `1 ≤ a ≤ n / 2`. -/
private theorem exists_isNearOneFactor_one_and_yp {n yp a : ℕ}
    (hyp2 : 2 ≤ yp) (hypn : yp ≤ n) (ha1 : 1 ≤ a) (ha_half : a ≤ n / 2) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) 1 + Multiset.replicate a yp := by
  let q := a / yp
  let r := a % yp
  have hqr : q * yp + r = a := by
    have := Nat.div_add_mod a yp; rw [Nat.mul_comm] at this; exact this
  have hr_lt : r < yp := Nat.mod_lt a (by omega)
  let B := 2 * q * yp
  have hB_def : B = 2 * (q * yp) := by dsimp only [B]; ring
  have h2a_le : 2 * a ≤ n := by omega
  have huB_bound : ∀ i : Fin a, 2 * (i.val / yp) * yp + i.val % yp + yp < 2 * n + 1 := by
    intro i
    have hq_le : i.val / yp ≤ q := Nat.div_le_div_right i.isLt.le
    by_cases hlt : i.val / yp < q
    · have hmul : (i.val / yp + 1) * yp ≤ q * yp := Nat.mul_le_mul_right yp hlt
      have hm := Nat.mod_lt i.val (show 0 < yp by omega)
      have h1 : 2 * (i.val / yp) * yp = 2 * ((i.val / yp) * yp) := by ring
      have h2 : (i.val / yp + 1) * yp = (i.val / yp) * yp + yp := by ring
      omega
    · have heq : i.val / yp = q := by omega
      have hdm := Nat.div_add_mod i.val yp
      have hi := i.isLt
      rw [heq] at hdm; rw [heq]
      have h1 : 2 * q * yp = 2 * (q * yp) := by ring
      have h3 : q * yp + i.val % yp < q * yp + r := by
        have hdm' : q * yp + i.val % yp = i.val := by rw [Nat.mul_comm]; exact hdm
        omega
      omega
  let uB : Fin a → Fin (2 * n + 1) :=
    fun i ↦ ⟨2 * (i.val / yp) * yp + i.val % yp, by have := huB_bound i; omega⟩
  let wB : Fin a → Fin (2 * n + 1) :=
    fun i ↦ ⟨2 * (i.val / yp) * yp + i.val % yp + yp, huB_bound i⟩
  have hdistB : ∀ i : Fin a, circDist (uB i) (wB i) = yp := fun i ↦ circDist_fin_step hypn rfl
  have hcov_blocks : ∀ z : Fin (2 * n + 1), z.val < B →
      (∃ i : Fin a, uB i = z) ∨ (∃ i : Fin a, wB i = z) := by
    intro z hz
    let b := z.val / (2 * yp)
    let rem := z.val % (2 * yp)
    have hdm : 2 * yp * b + rem = z.val := Nat.div_add_mod z.val (2 * yp)
    have hrem : rem < 2 * yp := Nat.mod_lt z.val (by omega)
    have hB_eq : B = q * (2 * yp) := by dsimp only [B]; ring
    have hb_lt : b < q := (Nat.mul_lt_mul_left (by omega : 0 < 2 * yp)).mp (by
      rw [hB_eq, Nat.mul_comm q (2 * yp)] at hz; omega)
    have hby_lt : (b + 1) * yp ≤ q * yp := Nat.mul_le_mul_right yp hb_lt
    have hby_add : (b + 1) * yp = b * yp + yp := by ring
    by_cases hrem_lt : rem < yp
    · refine Or.inl ⟨⟨b * yp + rem, by omega⟩, Fin.ext ?_⟩
      rcases mul_add_div_mod (b := b) hrem_lt with ⟨hd, hm⟩
      dsimp only [uB]; rw [hd, hm]
      have : 2 * b * yp = 2 * yp * b := by ring
      omega
    · refine Or.inr ⟨⟨b * yp + (rem - yp), by omega⟩, Fin.ext ?_⟩
      rcases mul_add_div_mod (b := b) (by omega : rem - yp < yp) with ⟨hd, hm⟩
      dsimp only [wB]; rw [hd, hm]
      have : 2 * b * yp + (rem - yp) + yp = 2 * yp * b + rem := by ring_nf; omega
      omega
  by_cases hr0 : r = 0
  · have hB_eq : B = 2 * a := by rw [hB_def]; omega
    let uA : Fin (n - a) → Fin (2 * n + 1) := fun k ↦ ⟨B + 2 * k.val, by omega⟩
    let wA : Fin (n - a) → Fin (2 * n + 1) := fun k ↦ ⟨B + 2 * k.val + 1, by omega⟩
    refine exists_isNearOneFactor_of_twoType_pairs (by omega) uA wA uB wB
      (Fintype.card_fin (n - a)) (Fintype.card_fin a)
      (fun _ ↦ circDist_fin_step (by omega) rfl) hdistB ⟨2 * n, by omega⟩ fun z hz ↦ ?_
    by_cases hzB : z.val < B
    · rcases hcov_blocks z hzB with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · have hne : z.val ≠ 2 * n := fun heq ↦ hz (Fin.ext heq)
      by_cases hpar : (z.val - B) % 2 = 0
      · exact Or.inl ⟨⟨(z.val - B) / 2, by omega⟩, Fin.ext (by dsimp only [uA]; omega)⟩
      · exact Or.inr (Or.inl ⟨⟨(z.val - B) / 2, by omega⟩, Fin.ext (by dsimp only [wA]; omega)⟩)
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
    let L1 := yp - r
    have hB_r_eq : B + r = 2 * a - r := by rw [hB_def]; omega
    have hTailStart : B + yp + r ≤ 2 * n - 1 := by omega
    let L2 := 2 * n + 1 - (B + yp + r)
    have hLsum : L1 + L2 = 2 * (n - a) + 1 := by omega
    let uA : Fin (L1 / 2) ⊕ Fin (L2 / 2) → Fin (2 * n + 1) :=
      Sum.elim (fun k ↦ ⟨B + r + 2 * k.val, by omega⟩)
        (fun k ↦ ⟨B + yp + r + 2 * k.val, by omega⟩)
    let wA : Fin (L1 / 2) ⊕ Fin (L2 / 2) → Fin (2 * n + 1) :=
      Sum.elim (fun k ↦ ⟨B + r + 2 * k.val + 1, by omega⟩)
        (fun k ↦ ⟨B + yp + r + 2 * k.val + 1, by omega⟩)
    have hcardA : Fintype.card (Fin (L1 / 2) ⊕ Fin (L2 / 2)) = n - a := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
    let king : Fin (2 * n + 1) :=
      if L1 % 2 = 0 then ⟨2 * n, by omega⟩ else ⟨B + yp - 1, by omega⟩
    refine exists_isNearOneFactor_of_twoType_pairs (by omega) uA wA uB wB hcardA
      (Fintype.card_fin a) (by rintro (k | k) <;> exact circDist_fin_step (by omega) rfl)
      hdistB king fun z hz ↦ ?_
    by_cases hzB : z.val < B
    · rcases hcov_blocks z hzB with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · by_cases hz1 : z.val < B + r
      · refine Or.inr (Or.inr (Or.inl ⟨⟨q * yp + (z.val - B), by omega⟩, Fin.ext ?_⟩))
        rcases mul_add_div_mod (b := q) (by omega : z.val - B < yp) with ⟨hd, hm⟩
        dsimp only [uB]; rw [hd, hm]; omega
      · by_cases hz2 : z.val < B + yp
        · have hz_gap : z.val < B + r + 2 * (L1 / 2) := by
            by_cases hpar : L1 % 2 = 0
            · omega
            · have hking : king = ⟨B + yp - 1, by omega⟩ :=
                (ite_eq_right_iff.mpr fun h ↦ (hpar h).elim)
              have hne : z.val ≠ B + yp - 1 := fun heq ↦ hz (hking ▸ Fin.ext heq)
              omega
          by_cases hpar : (z.val - (B + r)) % 2 = 0
          · exact Or.inl ⟨Sum.inl ⟨(z.val - (B + r)) / 2, by omega⟩,
              Fin.ext (by simp only [uA, Sum.elim_inl]; omega)⟩
          · exact Or.inr (Or.inl ⟨Sum.inl ⟨(z.val - (B + r)) / 2, by omega⟩,
              Fin.ext (by simp only [wA, Sum.elim_inl]; omega)⟩)
        · by_cases hz3 : z.val < B + yp + r
          · refine Or.inr (Or.inr (Or.inr ⟨⟨q * yp + (z.val - (B + yp)), by omega⟩, Fin.ext ?_⟩))
            rcases mul_add_div_mod (b := q) (by omega : z.val - (B + yp) < yp) with ⟨hd, hm⟩
            dsimp only [wB]; rw [hd, hm]; omega
          · have hz_tail : z.val < B + yp + r + 2 * (L2 / 2) := by
              by_cases hpar : L1 % 2 = 0
              · have hking : king = ⟨2 * n, by omega⟩ :=
                  (ite_eq_left_iff.mpr fun h ↦ (h hpar).elim)
                have hne : z.val ≠ 2 * n := fun heq ↦ hz (hking ▸ Fin.ext heq)
                omega
              · omega
            by_cases hpar : (z.val - (B + yp + r)) % 2 = 0
            · exact Or.inl ⟨Sum.inr ⟨(z.val - (B + yp + r)) / 2, by omega⟩,
                Fin.ext (by simp only [uA, Sum.elim_inr]; omega)⟩
            · exact Or.inr (Or.inl ⟨Sum.inr ⟨(z.val - (B + yp + r)) / 2, by omega⟩,
                Fin.ext (by simp only [wA, Sum.elim_inr]; omega)⟩)

private theorem min_mod_eq_of_zmod_eq_or_neg {n r y : ℕ} (hr : r < 2 * n + 1)
    (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hz : (r : ZMod (2 * n + 1)) = (y : ZMod (2 * n + 1)) ∨
      (r : ZMod (2 * n + 1)) = -(y : ZMod (2 * n + 1))) :
    min r (2 * n + 1 - r) = y := by
  rcases hz with hpos | hneg
  · have hmod := (ZMod.natCast_eq_natCast_iff' r y (2 * n + 1)).mp hpos
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at hmod; omega
  · have hcast : (r : ZMod (2 * n + 1)) = ((2 * n + 1 - y : ℕ) : ZMod (2 * n + 1)) := by
      have hc : (((2 * n + 1 - y) + y : ℕ) : ZMod (2 * n + 1)) =
          ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) := congrArg Nat.cast (by omega)
      rw [Nat.cast_add, ZMod.natCast_self, add_eq_zero_iff_eq_neg] at hc
      exact hneg.trans hc.symm
    have hmod := (ZMod.natCast_eq_natCast_iff' r (2 * n + 1 - y) (2 * n + 1)).mp hcast
    rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Realizes `{x^(n - a), y^a}` on `K_{2n+1}` when `gcd(x, 2n + 1) = 1` and `1 ≤ a ≤ n / 2`. -/
private theorem exists_isNearOneFactor_coprime_branch {n x y a : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n) (hxy : x ≠ y)
    (ha1 : 1 ≤ a) (ha_half : a ≤ n / 2) (hcop : Nat.Coprime x (2 * n + 1)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  let kFin : Fin (2 * n + 1) := (relabelUnitEquiv x hcop).symm ⟨1, by omega⟩
  let k : ℕ := kFin.val
  have hxk_mod : (x * k) % (2 * n + 1) = 1 := by
    have hval := congrArg Fin.val ((relabelUnitEquiv x hcop).apply_symm_apply ⟨1, by omega⟩)
    rwa [val_relabelUnitEquiv] at hval
  have hxk_zmod : (x : ZMod (2 * n + 1)) * (k : ZMod (2 * n + 1)) = 1 := by
    have hc : (((x * k) % (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) = (1 : ZMod (2 * n + 1)) := by
      rw [hxk_mod]; simp
    simpa [ZMod.natCast_mod, Nat.cast_mul] using hc
  let m := (k * y) % (2 * n + 1)
  let yp := min m (2 * n + 1 - m)
  have hm_lt : m < 2 * n + 1 := Nat.mod_lt _ (by omega)
  have hyp_le : yp ≤ n := by omega
  have hmap_yp : min ((x * yp) % (2 * n + 1)) (2 * n + 1 - (x * yp) % (2 * n + 1)) = y := by
    refine min_mod_eq_of_zmod_eq_or_neg (Nat.mod_lt _ (by omega)) hy1 hyn ?_
    have hm_z : (m : ZMod (2 * n + 1)) = (k : ZMod (2 * n + 1)) * (y : ZMod (2 * n + 1)) := by
      simp [m, ZMod.natCast_mod, Nat.cast_mul]
    have hvm_z : ((2 * n + 1 - m : ℕ) : ZMod (2 * n + 1)) =
        -((k : ZMod (2 * n + 1)) * (y : ZMod (2 * n + 1))) := by
      have hc : (((2 * n + 1 - m) + m : ℕ) : ZMod (2 * n + 1)) =
          ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) := congrArg Nat.cast (by omega)
      rw [Nat.cast_add, ZMod.natCast_self, add_eq_zero_iff_eq_neg, hm_z] at hc; exact hc
    rcases min_choice m (2 * n + 1 - m) with hmin | hmin
    · left
      have : (((x * yp) % (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) =
          (x : ZMod (2 * n + 1)) * (m : ZMod (2 * n + 1)) := by
        simp [yp, hmin, ZMod.natCast_mod, Nat.cast_mul]
      rw [this, hm_z, ← mul_assoc, hxk_zmod, one_mul]
    · right
      have : (((x * yp) % (2 * n + 1) : ℕ) : ZMod (2 * n + 1)) =
          (x : ZMod (2 * n + 1)) * ((2 * n + 1 - m : ℕ) : ZMod (2 * n + 1)) := by
        simp [yp, hmin, ZMod.natCast_mod, Nat.cast_mul]
      rw [this, hvm_z, mul_neg, ← mul_assoc, hxk_zmod, one_mul]
  have hmap_one : min ((x * 1) % (2 * n + 1)) (2 * n + 1 - (x * 1) % (2 * n + 1)) = x := by
    rw [mul_one, Nat.mod_eq_of_lt (by omega)]; omega
  have hyp2 : 2 ≤ yp := by
    by_contra hlt
    rcases (by omega : yp = 0 ∨ yp = 1) with h0 | h1
    · rw [h0, mul_zero, Nat.zero_mod, Nat.sub_zero, min_eq_left (Nat.zero_le _)] at hmap_yp; omega
    · rw [h1] at hmap_yp; exact hxy (hmap_one.symm.trans hmap_yp)
  rcases exists_isNearOneFactor_one_and_yp hyp2 hyp_le ha1 ha_half with ⟨F₀, hF₀, hlen₀⟩
  refine ⟨relabelUnit x hcop F₀, (isNearOneFactor_relabelUnit x hcop).mpr hF₀, ?_⟩
  rw [edgeLengths_relabelUnit, hlen₀, Multiset.map_add, Multiset.map_replicate,
    Multiset.map_replicate, hmap_one, hmap_yp]

/-! ### 3. Builder 2: Composite Grid Matching Construction -/

private theorem grid_map_injective {n x y dx M : ℕ}
    (hdx : dx = Nat.gcd x (2 * n + 1)) (hM : dx * M = 2 * n + 1) (hcop_y : Nat.Coprime dx y) :
    Function.Injective fun p : Fin M × Fin dx ↦
      (⟨(p.1.val * x + p.2.val * y) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩ : Fin (2 * n + 1)) := by
  have hdx_pos : 0 < dx := Nat.pos_of_dvd_of_pos ⟨M, hM.symm⟩ (by omega)
  have hdx_x : dx ∣ x := hdx ▸ Nat.gcd_dvd_left x (2 * n + 1)
  rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
  have hmod_v : i₁.val * x + j₁.val * y ≡ i₂.val * x + j₂.val * y [MOD 2 * n + 1] :=
    congrArg Fin.val h
  have hmod_dx := hmod_v.of_dvd ⟨M, hM.symm⟩
  rcases hdx_x with ⟨x₀, hx₀⟩
  have hj_mod : y * j₁.val ≡ y * j₂.val [MOD dx] := by
    have h1 : i₁.val * x + j₁.val * y ≡ y * j₁.val [MOD dx] := by
      rw [Nat.ModEq, hx₀, show i₁.val * (dx * x₀) + j₁.val * y = y * j₁.val + dx * (i₁.val * x₀)
        by ring, Nat.add_mul_mod_self_left]
    have h2 : i₂.val * x + j₂.val * y ≡ y * j₂.val [MOD dx] := by
      rw [Nat.ModEq, hx₀, show i₂.val * (dx * x₀) + j₂.val * y = y * j₂.val + dx * (i₂.val * x₀)
        by ring, Nat.add_mul_mod_self_left]
    exact h1.symm.trans (hmod_dx.trans h2)
  have hj_eq : j₁ = j₂ := Fin.ext <|
    (hj_mod.cancel_left_of_coprime hcop_y).eq_of_lt_of_lt j₁.isLt j₂.isLt
  subst hj_eq
  have hi_mod_v := Nat.ModEq.add_right_cancel' (j₁.val * y) hmod_v
  have hcop_x₀ : Nat.Coprime M x₀ := by
    have hgcd : dx * Nat.gcd x₀ M = dx := by
      rw [← Nat.gcd_mul_left, ← hx₀, hM]; exact hdx.symm
    exact (Nat.coprime_iff_gcd_eq_one.mpr
      (Nat.eq_of_mul_eq_mul_left hdx_pos (by simpa using hgcd))).symm
  have hi_mod_dxM : dx * (x₀ * i₁.val) ≡ dx * (x₀ * i₂.val) [MOD dx * M] := by
    rw [hM, show dx * (x₀ * i₁.val) = i₁.val * (dx * x₀) by ring,
      show dx * (x₀ * i₂.val) = i₂.val * (dx * x₀) by ring, ← hx₀]
    exact hi_mod_v
  have hi_mod_M : x₀ * i₁.val ≡ x₀ * i₂.val [MOD M] := by
    rw [Nat.ModEq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hi_mod_dxM
    exact Nat.eq_of_mul_eq_mul_left hdx_pos hi_mod_dxM
  exact Prod.ext
    (Fin.ext <| (hi_mod_M.cancel_left_of_coprime hcop_x₀).eq_of_lt_of_lt i₁.isLt i₂.isLt) rfl

private theorem grid_split_exists {M dx a : ℕ}
    (hdx3 : 3 ≤ dx) (hdx_odd : dx % 2 = 1) (hM3 : 3 ≤ M) (hM_odd : M % 2 = 1)
    (ha_lo : (dx - 1) / 2 ≤ a) (ha_hi : a ≤ M * ((dx - 1) / 2)) :
    ∃ (h0 : ℕ) (c : Fin ((dx - 3) / 2) → ℕ),
      1 ≤ h0 ∧ h0 ≤ M ∧ (∀ l, 1 ≤ c l ∧ c l ≤ M ∧ c l % 2 = 1) ∧
      h0 + ∑ l : Fin ((dx - 3) / 2), c l = a := by
  let P := (dx - 3) / 2
  let C := (M - 1) / 2
  have hdx_eq : dx = 2 * P + 3 := by omega
  have hM_eq : M = 2 * C + 1 := by omega
  have hC_pos : 0 < C := by omega
  have hhi' : a ≤ M * (P + 1) := by
    have hP1 : (dx - 1) / 2 = P + 1 := by omega
    rwa [hP1] at ha_hi
  have hPM_eq : P * M = P + 2 * (C * P) := by rw [hM_eq]; ring
  by_cases hle : a ≤ 1 + P + 2 * (C * P)
  · let R := (a - 1 - P) / 2
    let q := R / C
    let rem := R % C
    let u : Fin P → ℕ := fun l ↦ if l.val < q then C else if l.val = q then rem else 0
    let c : Fin P → ℕ := fun l ↦ 1 + 2 * u l
    let h0 := 1 + (a - 1 - P) % 2
    have hR_le : R ≤ C * P := by omega
    have hq_le : q ≤ P := Nat.div_le_of_le_mul (by nlinarith)
    have hrem_lt : rem < C := Nat.mod_lt R hC_pos
    have hq_rem : q * C + rem = R := by
      have := Nat.div_add_mod R C; rw [Nat.mul_comm] at this; exact this
    have hsum_u : ∑ l : Fin P, u l = R := by
      by_cases hqP : q = P
      · have hrem0 : rem = 0 := by nlinarith
        have hval : ∀ l : Fin P, u l = C := fun l ↦ by
          dsimp only [u]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
        simp only [hval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        nlinarith
      · have hq_lt : q < P := by omega
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin P ↦ l.val < q)]
        have h1 : (∑ l ∈ Finset.univ.filter (fun l : Fin P ↦ l.val < q), u l) = q * C := by
          have hcongr : ∀ l ∈ Finset.univ.filter (fun l : Fin P ↦ l.val < q), u l = C :=
            fun l hl ↦ by
              dsimp only [u]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_filter.mp hl).2)]
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
          let S := Finset.univ.filter (fun l : Fin P ↦ l.val < q)
          have hS : S.card = (Finset.univ : Finset (Fin q)).card :=
            Finset.card_bij (s := S) (t := (Finset.univ : Finset (Fin q)))
              (fun l hl ↦ ⟨l.val, (Finset.mem_filter.mp hl).2⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun k _ ↦ ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩,
                Fin.ext rfl⟩)
          rw [show (Finset.univ.filter (fun l : Fin P ↦ l.val < q)).card = S.card from rfl, hS,
            Finset.card_univ, Fintype.card_fin]
        have h2 : (∑ l ∈ Finset.univ.filter (fun l : Fin P ↦ ¬ l.val < q), u l) = rem := by
          rw [Finset.sum_eq_single (⟨q, hq_lt⟩ : Fin P)]
          · simp [u]
          · intro l hl hne
            have hge := (Finset.mem_filter.mp hl).2
            have hne' : l.val ≠ q := fun h ↦ hne (Fin.ext h)
            simp [u, hge, hne']
          · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        rw [h1, h2, hq_rem]
    refine ⟨h0, c, by omega, by omega, fun l ↦ by dsimp only [c, u]; split_ifs <;> omega, ?_⟩
    have hsum_c : ∑ l : Fin P, c l = P + 2 * R := by
      simp only [c, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.mul_sum, hsum_u]
    rw [hsum_c]; omega
  · have ha_le_PM : a ≤ P * M + M := by rw [Nat.mul_add, mul_one] at hhi'; rwa [Nat.mul_comm P M]
    have hPM_gt : P * M < a := by have : P * M = P + 2 * (C * P) := hPM_eq; omega
    have hsum_M : (∑ _l : Fin P, M) = P * M := by simp
    have h0_ge1 : 1 ≤ a - P * M := by omega
    have h0_leM : a - P * M ≤ M := by omega
    exact ⟨a - P * M, fun _ ↦ M, h0_ge1, h0_leM, fun _ ↦ ⟨by linarith, le_rfl, hM_odd⟩,
      by rw [hsum_M]; omega⟩

private theorem pt_pair_eq {M dx n : ℕ} (pt : Fin M × Fin dx ≃ Fin (2 * n + 1))
    {a b : ℕ} {ha : a < M} {hb : b < dx} {i : Fin M} {j : Fin dx}
    (h1 : a = i.val) (h2 : b = j.val) : pt (⟨a, ha⟩, ⟨b, hb⟩) = pt (i, j) :=
  congrArg pt (Prod.ext (Fin.ext h1) (Fin.ext h2))

/-- Realizes `{x^(n - a), y^a}` on `K_{2n+1}` in the composite grid regime
`dx = gcd(x, 2n + 1) ≥ 3` and `(dx - 1) / 2 ≤ a ≤ ((2n + 1) / dx) * ((dx - 1) / 2)`. -/
private theorem exists_isNearOneFactor_grid_branch {n x y a : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hyn : y ≤ n) (ha : a < n)
    (hdx3 : 3 ≤ Nat.gcd x (2 * n + 1)) (hcop_y : Nat.Coprime (Nat.gcd x (2 * n + 1)) y)
    (ha_lo : (Nat.gcd x (2 * n + 1) - 1) / 2 ≤ a)
    (ha_hi : a ≤ ((2 * n + 1) / Nat.gcd x (2 * n + 1)) * ((Nat.gcd x (2 * n + 1) - 1) / 2)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  let dx := Nat.gcd x (2 * n + 1)
  let M := (2 * n + 1) / dx
  have hdx_dvd : dx ∣ 2 * n + 1 := Nat.gcd_dvd_right x (2 * n + 1)
  have hM_mul : dx * M = 2 * n + 1 := Nat.mul_div_cancel' hdx_dvd
  have hdx_odd : dx % 2 = 1 := odd_of_dvd_two_mul_add_one hdx_dvd
  have hM_dvd : M ∣ 2 * n + 1 := ⟨dx, by rw [← hM_mul, Nat.mul_comm]⟩
  have hM_odd : M % 2 = 1 := odd_of_dvd_two_mul_add_one hM_dvd
  have hdx_le_n : dx ≤ n := (Nat.gcd_le_left (2 * n + 1) (by omega)).trans hxn
  have hM3 : 3 ≤ M := by
    by_contra hlt
    have hM_pos : 0 < M := Nat.pos_of_dvd_of_pos hM_dvd (by omega)
    have hM1 : M = 1 := by omega
    rw [hM1, mul_one] at hM_mul; omega
  let ptFun : Fin M × Fin dx → Fin (2 * n + 1) :=
    fun p ↦ ⟨(p.1.val * x + p.2.val * y) % (2 * n + 1), Nat.mod_lt _ (by omega)⟩
  have hpt_bij : Function.Bijective ptFun := by
    refine (Fintype.bijective_iff_injective_and_card ptFun).mpr
      ⟨grid_map_injective rfl hM_mul hcop_y, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm,
      hM_mul]
  let pt : Fin M × Fin dx ≃ Fin (2 * n + 1) := Equiv.ofBijective ptFun hpt_bij
  have hvert_dist : ∀ (i j : ℕ) (hi : i + 1 < M) (hj : j < dx),
      circDist (pt (⟨i, by omega⟩, ⟨j, hj⟩)) (pt (⟨i + 1, hi⟩, ⟨j, hj⟩)) = x := fun i j _ _ ↦ by
    change circDist ⟨(i * x + j * y) % (2 * n + 1), _⟩
      ⟨((i + 1) * x + j * y) % (2 * n + 1), _⟩ = x
    have hstep : (i + 1) * x + j * y = (i * x + j * y) + x := by ring
    simp_rw [hstep]; exact circDist_mod_add (i * x + j * y) (by omega)
  have hhorz_dist : ∀ (i j : ℕ) (hi : i < M) (hj : j + 1 < dx),
      circDist (pt (⟨i, hi⟩, ⟨j, by omega⟩)) (pt (⟨i, hi⟩, ⟨j + 1, hj⟩)) = y := fun i j _ _ ↦ by
    change circDist ⟨(i * x + j * y) % (2 * n + 1), _⟩
      ⟨(i * x + (j + 1) * y) % (2 * n + 1), _⟩ = y
    have hstep : i * x + (j + 1) * y = (i * x + j * y) + y := by ring
    simp_rw [hstep]; exact circDist_mod_add (i * x + j * y) (by omega)
  rcases grid_split_exists hdx3 hdx_odd hM3 hM_odd ha_lo ha_hi with
    ⟨h0, c, hh0_1, hh0_M, hc_spec, hsum_a⟩
  let P := (dx - 3) / 2
  have hdx_eq : dx = 2 * P + 3 := by omega
  have hP_card_V : ∑ l : Fin P, (2 * ((M - c l) / 2)) = P * M - ∑ l : Fin P, c l := by
    have hterm : ∀ l : Fin P, 2 * ((M - c l) / 2) = M - c l := fun l ↦ by have := hc_spec l; omega
    have hadd : (∑ l : Fin P, (M - c l)) + ∑ l : Fin P, c l = P * M := by
      rw [← Finset.sum_add_distrib]
      calc ∑ l : Fin P, (M - c l + c l) = ∑ _l : Fin P, M :=
          Finset.sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hc_spec l).2.1
        _ = P * M := by simp
    rw [Finset.sum_congr rfl fun l _ ↦ hterm l]; omega
  have hsum_c_le : ∑ l : Fin P, c l ≤ P * M := by
    calc ∑ l : Fin P, c l ≤ ∑ _l : Fin P, M := Finset.sum_le_sum fun l _ ↦ (hc_spec l).2.1
      _ = P * M := by simp
  have hsum_a' : h0 + ∑ l : Fin P, c l = a := hsum_a
  have hn_grid : 2 * n + 1 = 2 * (P * M) + 3 * M := by rw [← hM_mul, hdx_eq]; ring
  let tailHu : (Σ l : Fin P, Fin (c l)) → Fin (2 * n + 1) :=
    fun ⟨l, i⟩ ↦ pt (⟨i.val, lt_of_lt_of_le i.isLt (hc_spec l).2.1⟩, ⟨3 + 2 * l.val, by omega⟩)
  let tailHw : (Σ l : Fin P, Fin (c l)) → Fin (2 * n + 1) :=
    fun ⟨l, i⟩ ↦ pt (⟨i.val, lt_of_lt_of_le i.isLt (hc_spec l).2.1⟩, ⟨3 + 2 * l.val + 1, by omega⟩)
  let tailVu : (Σ l : Fin P, Fin 2 × Fin ((M - c l) / 2)) → Fin (2 * n + 1) := fun ⟨l, s, k⟩ ↦
    pt (⟨c l + 2 * k.val, by have := hc_spec l; omega⟩, ⟨3 + 2 * l.val + s.val, by omega⟩)
  let tailVw : (Σ l : Fin P, Fin 2 × Fin ((M - c l) / 2)) → Fin (2 * n + 1) := fun ⟨l, s, k⟩ ↦
    pt (⟨c l + 2 * k.val + 1, by have := hc_spec l; omega⟩, ⟨3 + 2 * l.val + s.val, by omega⟩)
  have htailH_dist : ∀ e, circDist (tailHu e) (tailHw e) = y := fun ⟨l, i⟩ ↦
    hhorz_dist i.val (3 + 2 * l.val) (lt_of_lt_of_le i.isLt (hc_spec l).2.1) (by omega)
  have htailV_dist : ∀ e, circDist (tailVu e) (tailVw e) = x := fun ⟨l, s, k⟩ ↦
    hvert_dist (c l + 2 * k.val) (3 + 2 * l.val + s.val) (by have := hc_spec l; omega) (by omega)
  have htail_cov : ∀ (i : Fin M) (j : Fin dx), 3 ≤ j.val →
      (∃ e, tailVu e = pt (i, j)) ∨ (∃ e, tailVw e = pt (i, j)) ∨
      (∃ e, tailHu e = pt (i, j)) ∨ (∃ e, tailHw e = pt (i, j)) := by
    intro i j hj3
    let l : Fin P := ⟨(j.val - 3) / 2, by omega⟩
    let s : Fin 2 := ⟨(j.val - 3) % 2, Nat.mod_lt _ (by omega)⟩
    have hj_eq : 3 + 2 * l.val + s.val = j.val := by dsimp only [l, s]; omega
    by_cases hi : i.val < c l
    · by_cases hs0 : s.val = 0
      · exact Or.inr (Or.inr (Or.inl ⟨⟨l, ⟨i.val, hi⟩⟩, pt_pair_eq pt rfl (by omega)⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨l, ⟨i.val, hi⟩⟩, pt_pair_eq pt rfl (by omega)⟩))
    · have hcl := hc_spec l
      let k : Fin ((M - c l) / 2) := ⟨(i.val - c l) / 2, by omega⟩
      by_cases hpar : (i.val - c l) % 2 = 0
      · exact Or.inl ⟨⟨l, s, k⟩, pt_pair_eq pt (by dsimp only [k]; omega) hj_eq⟩
      · exact Or.inr (Or.inl ⟨⟨l, s, k⟩, pt_pair_eq pt (by dsimp only [k]; omega) hj_eq⟩)
  by_cases hh0_par : h0 % 2 = 1
  · let α := (Fin 2 × Fin ((M - h0) / 2)) ⊕ Fin ((M - 1) / 2) ⊕
      (Σ l : Fin P, Fin 2 × Fin ((M - c l) / 2))
    let β := Fin h0 ⊕ (Σ l : Fin P, Fin (c l))
    let uA : α → Fin (2 * n + 1) :=
      Sum.elim (fun ⟨s, k⟩ ↦ pt (⟨h0 + 2 * k.val, by omega⟩, ⟨s.val, by omega⟩))
        (Sum.elim (fun k ↦ pt (⟨1 + 2 * k.val, by omega⟩, ⟨2, by omega⟩)) tailVu)
    let wA : α → Fin (2 * n + 1) :=
      Sum.elim (fun ⟨s, k⟩ ↦ pt (⟨h0 + 2 * k.val + 1, by omega⟩, ⟨s.val, by omega⟩))
        (Sum.elim (fun k ↦ pt (⟨1 + 2 * k.val + 1, by omega⟩, ⟨2, by omega⟩)) tailVw)
    let uB : β → Fin (2 * n + 1) :=
      Sum.elim (fun i ↦ pt (⟨i.val, by omega⟩, ⟨0, by omega⟩)) tailHu
    let wB : β → Fin (2 * n + 1) :=
      Sum.elim (fun i ↦ pt (⟨i.val, by omega⟩, ⟨1, by omega⟩)) tailHw
    have hcardA : Fintype.card α = n - a := by
      simp only [α, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
      rw [hP_card_V]; omega
    have hcardB : Fintype.card β = a := by
      simp only [β, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]; exact hsum_a'
    have hdistA : ∀ e : α, circDist (uA e) (wA e) = x := by
      rintro (⟨s, k⟩ | k | e)
      · exact hvert_dist (h0 + 2 * k.val) s.val (by omega) (by omega)
      · exact hvert_dist (1 + 2 * k.val) 2 (by omega) (by omega)
      · exact htailV_dist e
    have hdistB : ∀ e : β, circDist (uB e) (wB e) = y := by
      rintro (i | e)
      · exact hhorz_dist i.val 0 (by omega) (by omega)
      · exact htailH_dist e
    refine exists_isNearOneFactor_of_twoType_pairs ha.le uA wA uB wB hcardA hcardB hdistA hdistB
      (pt (⟨0, by omega⟩, ⟨2, by omega⟩)) fun z hz ↦ ?_
    rcases pt.surjective z with ⟨⟨i, j⟩, rfl⟩
    by_cases hj3 : 3 ≤ j.val
    · rcases htail_cov i j hj3 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
      · exact Or.inl ⟨Sum.inr (Sum.inr e), he⟩
      · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inr e), he⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Sum.inr e, he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Sum.inr e, he⟩))
    · by_cases hj2 : j.val = 2
      · have hi_pos : 1 ≤ i.val := by
          by_contra hi0; exact hz (pt_pair_eq pt (by omega) hj2.symm).symm
        let k : Fin ((M - 1) / 2) := ⟨(i.val - 1) / 2, by omega⟩
        by_cases hpar : (i.val - 1) % 2 = 0
        · exact Or.inl ⟨Sum.inr (Sum.inl k), pt_pair_eq pt (by dsimp only [k]; omega) hj2.symm⟩
        · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inl k),
            pt_pair_eq pt (by dsimp only [k]; omega) hj2.symm⟩)
      · by_cases hi : i.val < h0
        · by_cases hj0 : j.val = 0
          · exact Or.inr (Or.inr (Or.inl ⟨Sum.inl ⟨i.val, hi⟩, pt_pair_eq pt rfl hj0.symm⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl ⟨i.val, hi⟩, pt_pair_eq pt rfl (by omega)⟩))
        · let s : Fin 2 := ⟨j.val, by omega⟩
          let k : Fin ((M - h0) / 2) := ⟨(i.val - h0) / 2, by omega⟩
          by_cases hpar : (i.val - h0) % 2 = 0
          · exact Or.inl ⟨Sum.inl (s, k), pt_pair_eq pt (by dsimp only [k]; omega) rfl⟩
          · exact Or.inr (Or.inl ⟨Sum.inl (s, k), pt_pair_eq pt (by dsimp only [k]; omega) rfl⟩)
  · have hh0_ge2 : 2 ≤ h0 := by omega
    have hh0_ltM : h0 ≤ M - 1 := by omega
    let α := Fin ((M - (h0 - 1)) / 2) ⊕ Fin ((M - 1 - h0) / 2) ⊕ Fin ((M - 1) / 2) ⊕
      (Σ l : Fin P, Fin 2 × Fin ((M - c l) / 2))
    let β := Fin (h0 - 1) ⊕ Unit ⊕ (Σ l : Fin P, Fin (c l))
    let uA : α → Fin (2 * n + 1) :=
      Sum.elim (fun k ↦ pt (⟨h0 - 1 + 2 * k.val, by omega⟩, ⟨0, by omega⟩))
        (Sum.elim (fun k ↦ pt (⟨h0 + 2 * k.val, by omega⟩, ⟨1, by omega⟩))
          (Sum.elim (fun k ↦ pt (⟨2 * k.val, by omega⟩, ⟨2, by omega⟩)) tailVu))
    let wA : α → Fin (2 * n + 1) :=
      Sum.elim (fun k ↦ pt (⟨h0 - 1 + 2 * k.val + 1, by omega⟩, ⟨0, by omega⟩))
        (Sum.elim (fun k ↦ pt (⟨h0 + 2 * k.val + 1, by omega⟩, ⟨1, by omega⟩))
          (Sum.elim (fun k ↦ pt (⟨2 * k.val + 1, by omega⟩, ⟨2, by omega⟩)) tailVw))
    let uB : β → Fin (2 * n + 1) :=
      Sum.elim (fun i ↦ pt (⟨i.val, by omega⟩, ⟨0, by omega⟩))
        (Sum.elim (fun _ ↦ pt (⟨M - 1, by omega⟩, ⟨1, by omega⟩)) tailHu)
    let wB : β → Fin (2 * n + 1) :=
      Sum.elim (fun i ↦ pt (⟨i.val, by omega⟩, ⟨1, by omega⟩))
        (Sum.elim (fun _ ↦ pt (⟨M - 1, by omega⟩, ⟨2, by omega⟩)) tailHw)
    have hcardA : Fintype.card α = n - a := by
      simp only [α, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
      rw [hP_card_V]; omega
    have hcardB : Fintype.card β = a := by
      simp only [β, Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]
      omega
    have hdistA : ∀ e : α, circDist (uA e) (wA e) = x := by
      rintro (k | k | k | e)
      · exact hvert_dist (h0 - 1 + 2 * k.val) 0 (by omega) (by omega)
      · exact hvert_dist (h0 + 2 * k.val) 1 (by omega) (by omega)
      · exact hvert_dist (2 * k.val) 2 (by omega) (by omega)
      · exact htailV_dist e
    have hdistB : ∀ e : β, circDist (uB e) (wB e) = y := by
      rintro (i | ⟨⟩ | e)
      · exact hhorz_dist i.val 0 (by omega) (by omega)
      · exact hhorz_dist (M - 1) 1 (by omega) (by omega)
      · exact htailH_dist e
    refine exists_isNearOneFactor_of_twoType_pairs ha.le uA wA uB wB hcardA hcardB hdistA hdistB
      (pt (⟨h0 - 1, by omega⟩, ⟨1, by omega⟩)) fun z hz ↦ ?_
    rcases pt.surjective z with ⟨⟨i, j⟩, rfl⟩
    by_cases hj3 : 3 ≤ j.val
    · rcases htail_cov i j hj3 with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
      · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr e)), he⟩
      · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inr e)), he⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨Sum.inr (Sum.inr e), he⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Sum.inr (Sum.inr e), he⟩))
    · by_cases hj0 : j.val = 0
      · by_cases hi : i.val < h0 - 1
        · exact Or.inr (Or.inr (Or.inl ⟨Sum.inl ⟨i.val, hi⟩, pt_pair_eq pt rfl hj0.symm⟩))
        · let k : Fin ((M - (h0 - 1)) / 2) := ⟨(i.val - (h0 - 1)) / 2, by omega⟩
          by_cases hpar : (i.val - (h0 - 1)) % 2 = 0
          · exact Or.inl ⟨Sum.inl k, pt_pair_eq pt (by dsimp only [k]; omega) hj0.symm⟩
          · exact Or.inr (Or.inl ⟨Sum.inl k, pt_pair_eq pt (by dsimp only [k]; omega) hj0.symm⟩)
      · by_cases hj1 : j.val = 1
        · by_cases hi : i.val < h0 - 1
          · exact Or.inr (Or.inr (Or.inr ⟨Sum.inl ⟨i.val, hi⟩, pt_pair_eq pt rfl hj1.symm⟩))
          · by_cases hi_top : i.val = M - 1
            · exact Or.inr (Or.inr (Or.inl ⟨Sum.inr (Sum.inl ()),
                pt_pair_eq pt hi_top.symm hj1.symm⟩))
            · have hi_ge : h0 ≤ i.val := by
                have hne : i.val ≠ h0 - 1 := fun heq ↦ hz (pt_pair_eq pt heq.symm hj1.symm).symm
                omega
              let k : Fin ((M - 1 - h0) / 2) := ⟨(i.val - h0) / 2, by omega⟩
              by_cases hpar : (i.val - h0) % 2 = 0
              · exact Or.inl ⟨Sum.inr (Sum.inl k),
                  pt_pair_eq pt (by dsimp only [k]; omega) hj1.symm⟩
              · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inl k),
                  pt_pair_eq pt (by dsimp only [k]; omega) hj1.symm⟩)
        · have hj2 : j.val = 2 := by omega
          by_cases hi_top : i.val = M - 1
          · exact Or.inr (Or.inr (Or.inr ⟨Sum.inr (Sum.inl ()),
              pt_pair_eq pt hi_top.symm hj2.symm⟩))
          · let k : Fin ((M - 1) / 2) := ⟨i.val / 2, by omega⟩
            by_cases hpar : i.val % 2 = 0
            · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl k)),
                pt_pair_eq pt (by dsimp only [k]; omega) hj2.symm⟩
            · exact Or.inr (Or.inl ⟨Sum.inr (Sum.inr (Sum.inl k)),
                pt_pair_eq pt (by dsimp only [k]; omega) hj2.symm⟩)

/-! ### 4. Divisor Reduction and Main Two-Length Characterization Theorems -/

private theorem twoLengths_gcd_eq_one {n x y a : ℕ} (ha : a ≤ n)
    (hcond :
      PasottiPellegriniDivisorCond n (Multiset.replicate (n - a) x + Multiset.replicate a y)) :
    Nat.gcd x (Nat.gcd y (2 * n + 1)) = 1 := by
  let d := Nat.gcd x (Nat.gcd y (2 * n + 1))
  have hd_v : d ∣ 2 * n + 1 := (Nat.gcd_dvd_right x _).trans (Nat.gcd_dvd_right y _)
  have hd_x : d ∣ x := Nat.gcd_dvd_left x _
  have hd_y : d ∣ y := (Nat.gcd_dvd_right x _).trans (Nat.gcd_dvd_left y _)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_v (by omega)
  have hflt : (Multiset.replicate (n - a) x + Multiset.replicate a y).filter (d ∣ ·) =
      Multiset.replicate (n - a) x + Multiset.replicate a y := by
    refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
    rcases Multiset.mem_add.mp hz with hzx | hzy
    · exact (Multiset.eq_of_mem_replicate hzx) ▸ hd_x
    · exact (Multiset.eq_of_mem_replicate hzy) ▸ hd_y
  have hle := (pasottiPellegriniDivisorCond_iff.mp hcond) d hd_v
  rw [hflt, Multiset.card_add, Multiset.card_replicate, Multiset.card_replicate,
    Nat.sub_add_cancel ha] at hle
  have hd_le : d ≤ 2 * n + 1 := Nat.le_of_dvd (by omega) hd_v
  have hd_odd : d % 2 = 1 := odd_of_dvd_two_mul_add_one hd_v
  change d = 1; omega

private theorem twoLengths_lower_bound {n x y a : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n) (ha : a ≤ n)
    (hcond :
      PasottiPellegriniDivisorCond n (Multiset.replicate (n - a) x + Multiset.replicate a y)) :
    (Nat.gcd x (2 * n + 1) - 1) / 2 ≤ a := by
  let dx := Nat.gcd x (2 * n + 1)
  have hdx_v : dx ∣ 2 * n + 1 := Nat.gcd_dvd_right x (2 * n + 1)
  have hdx_x : dx ∣ x := Nat.gcd_dvd_left x (2 * n + 1)
  have hdx_le : dx ≤ n := (Nat.gcd_le_left (2 * n + 1) (by omega)).trans hxn
  have hdx_odd : dx % 2 = 1 := odd_of_dvd_two_mul_add_one hdx_v
  have hsub : n - a ≤
      ((Multiset.replicate (n - a) x + Multiset.replicate a y).filter (dx ∣ ·)).card := by
    rw [Multiset.filter_add, Multiset.card_add]
    have hfx : (Multiset.replicate (n - a) x).filter (dx ∣ ·) = Multiset.replicate (n - a) x :=
      Multiset.filter_eq_self.mpr fun z hz ↦ (Multiset.eq_of_mem_replicate hz) ▸ hdx_x
    rw [hfx, Multiset.card_replicate]; exact Nat.le_add_right _ _
  have hle := hsub.trans ((pasottiPellegriniDivisorCond_iff.mp hcond) dx hdx_v)
  omega

private theorem odd_dvd_cap_double {n d : ℕ} (hd : d ∣ 2 * n + 1) :
    2 * (((2 * n + 1) / d) * ((d - 1) / 2)) = 2 * n + 1 - (2 * n + 1) / d := by
  let M := (2 * n + 1) / d
  have hmul : d * M = 2 * n + 1 := Nat.mul_div_cancel' hd
  have hd_odd : d % 2 = 1 := odd_of_dvd_two_mul_add_one hd
  have h2 : 2 * ((d - 1) / 2) = d - 1 := by omega
  calc 2 * (M * ((d - 1) / 2)) = M * (2 * ((d - 1) / 2)) := by ring
    _ = M * (d - 1) := by rw [h2]
    _ = M * d - M := by rw [Nat.mul_sub_left_distrib, mul_one]
    _ = 2 * n + 1 - M := by rw [Nat.mul_comm, hmul]

private theorem three_mul_div_le {v d : ℕ} (hd3 : 3 ≤ d) (hd : d ∣ v) : 3 * (v / d) ≤ v :=
  (Nat.mul_le_mul_right _ hd3).trans (Nat.mul_div_cancel' hd).le

/-- **Two-length sufficiency on $K_{2n+1}$**: if `1 ≤ x, y ≤ n`, `x ≠ y`, `1 ≤ a < n`, and
`Multiset.replicate (n - a) x + Multiset.replicate a y` satisfies `PasottiPellegriniDivisorCond n`,
then there exists a near $1$-factor of $K_{2n+1}$ realizing those edge lengths. -/
theorem exists_isNearOneFactor_twoLengths_odd_order {n x y a : ℕ}
    (hx1 : 1 ≤ x) (hxn : x ≤ n) (hy1 : 1 ≤ y) (hyn : y ≤ n)
    (hxy : x ≠ y) (ha1 : 1 ≤ a) (han : a < n) (hcond :
      PasottiPellegriniDivisorCond n (Multiset.replicate (n - a) x + Multiset.replicate a y)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
      IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  let dx := Nat.gcd x (2 * n + 1)
  let dy := Nat.gcd y (2 * n + 1)
  have hgcd1 : Nat.gcd x (Nat.gcd y (2 * n + 1)) = 1 := twoLengths_gcd_eq_one han.le hcond
  have hcop_dx_y : Nat.Coprime dx y := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one
    (hgcd1 ▸ Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left x _))
      (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right x _))))
  have hcop_dy_x : Nat.Coprime dy x := Nat.coprime_iff_gcd_eq_one.mpr <| Nat.eq_one_of_dvd_one
    (hgcd1 ▸ Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left y _))
        ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right y _))))
  have hcond_swap : PasottiPellegriniDivisorCond n
      (Multiset.replicate (n - (n - a)) y + Multiset.replicate (n - a) x) := by
    rwa [Nat.sub_sub_self han.le, add_comm]
  have hdx_odd : dx % 2 = 1 := odd_of_dvd_two_mul_add_one (Nat.gcd_dvd_right x _)
  have hdy_odd : dy % 2 = 1 := odd_of_dvd_two_mul_add_one (Nat.gcd_dvd_right y _)
  have hswap : (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph, IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - (n - a)) y + Multiset.replicate (n - a) x) →
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph, IsNearOneFactor F ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
    rintro ⟨F, hF, hlen⟩; exact ⟨F, hF, by rw [hlen, Nat.sub_sub_self han.le, add_comm]⟩
  by_cases hdx1 : dx = 1
  · by_cases ha_half : a ≤ n / 2
    · exact exists_isNearOneFactor_coprime_branch hx1 hxn hy1 hyn hxy ha1 ha_half hdx1
    · by_cases hdy1 : dy = 1
      · exact hswap (exists_isNearOneFactor_coprime_branch hy1 hyn hx1 hxn hxy.symm
          (by omega) (by omega) hdy1)
      · have hdy3 : 3 ≤ dy := by omega
        have hMy_le := three_mul_div_le hdy3 (Nat.gcd_dvd_right y _)
        have hcap := odd_dvd_cap_double (d := dy) (Nat.gcd_dvd_right y _)
        have hhi : n - a ≤ ((2 * n + 1) / dy) * ((dy - 1) / 2) := by omega
        exact hswap (exists_isNearOneFactor_grid_branch hy1 hyn hxn (by omega) hdy3 hcop_dy_x
          (twoLengths_lower_bound hy1 hyn (by omega) hcond_swap) hhi)
  · have hdx3 : 3 ≤ dx := by omega
    by_cases ha_hi : a ≤ ((2 * n + 1) / dx) * ((dx - 1) / 2)
    · exact exists_isNearOneFactor_grid_branch hx1 hxn hyn han hdx3 hcop_dx_y
        (twoLengths_lower_bound hx1 hxn han.le hcond) ha_hi
    · have hMx_le := three_mul_div_le hdx3 (Nat.gcd_dvd_right x _)
      have hcapx := odd_dvd_cap_double (d := dx) (Nat.gcd_dvd_right x _)
      by_cases hdy1 : dy = 1
      · exact hswap (exists_isNearOneFactor_coprime_branch hy1 hyn hx1 hxn hxy.symm
          (by omega) (by omega) hdy1)
      · have hdy3 : 3 ≤ dy := by omega
        have hMy_le := three_mul_div_le hdy3 (Nat.gcd_dvd_right y _)
        have hcapy := odd_dvd_cap_double (d := dy) (Nat.gcd_dvd_right y _)
        have hhi : n - a ≤ ((2 * n + 1) / dy) * ((dy - 1) / 2) := by omega
        exact hswap (exists_isNearOneFactor_grid_branch hy1 hyn hxn (by omega) hdy3 hcop_dy_x
          (twoLengths_lower_bound hy1 hyn (by omega) hcond_swap) hhi)

/-- The Pasotti–Pellegrini conjecture holds unconditionally for every list $L$ of $n$ elements in
$[1, n]$ whose underlying set `L.toFinset` has cardinality exactly $2$. -/
theorem pasottiPellegriniConjectureFor_of_card_toFinset_eq_two {n : ℕ} {L : Multiset ℕ}
    (hcard : L.card = n) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hsupp : L.toFinset.card = 2) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
        IsNearOneFactor F ∧ edgeLengths F = L) ↔ PasottiPellegriniDivisorCond n L := by
  refine ⟨fun ⟨_, hF, hFL⟩ ↦ pasottiPellegriniDivisorCond_of_isNearOneFactor hF hFL, fun hcond ↦ ?_⟩
  rcases Finset.card_eq_two.mp hsupp with ⟨x, y, hxy, hset⟩
  have hx_mem : x ∈ L := Multiset.mem_toFinset.mp (hset ▸ Finset.mem_insert_self x {y})
  have hy_mem : y ∈ L :=
    Multiset.mem_toFinset.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
  have hx_pos : 0 < L.count x := Multiset.count_pos.mpr hx_mem
  have hy_pos : 0 < L.count y := Multiset.count_pos.mpr hy_mem
  have hL_eq : L = Multiset.replicate (L.count x) x + Multiset.replicate (L.count y) y := by
    ext z; simp only [Multiset.count_add, Multiset.count_replicate]
    by_cases hzx : z = x
    · subst hzx; simp [Ne.symm hxy]
    · by_cases hzy : z = y
      · subst hzy; simp [hxy]
      · have hz_not : z ∉ L := fun hz ↦ by
          have hz' : z ∈ ({x, y} : Finset ℕ) := hset ▸ Multiset.mem_toFinset.mpr hz
          simp [hzx, hzy] at hz'
        simp [Ne.symm hzx, Ne.symm hzy, Multiset.count_eq_zero.mpr hz_not]
  have hsum_card : L.count x + L.count y = n := by
    have := congrArg Multiset.card hL_eq; simpa [hcard] using this.symm
  have hL_rep : L = Multiset.replicate (n - L.count y) x + Multiset.replicate (L.count y) y := by
    rw [show n - L.count y = L.count x by omega]; exact hL_eq
  rw [hL_rep] at hcond ⊢
  exact exists_isNearOneFactor_twoLengths_odd_order (hL x hx_mem).1 (hL x hx_mem).2
    (hL y hy_mem).1 (hL y hy_mem).2 hxy hy_pos (by omega) hcond

/-- The Pasotti–Pellegrini conjecture holds unconditionally for every list $L$ of $n$ elements in
$[1, n]$ whose underlying set `L.toFinset` has cardinality at most $2$. -/
theorem pasottiPellegriniConjectureFor_of_card_toFinset_le_two {n : ℕ} {L : Multiset ℕ}
    (hcard : L.card = n) (hL : ∀ x ∈ L, 1 ≤ x ∧ x ≤ n) (hsupp : L.toFinset.card ≤ 2) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n + 1))).Subgraph,
        IsNearOneFactor F ∧ edgeLengths F = L) ↔ PasottiPellegriniDivisorCond n L := by
  by_cases h1 : L.toFinset.card ≤ 1
  · exact pasottiPellegriniConjectureFor_of_card_toFinset_le_one hcard hL h1
  · exact pasottiPellegriniConjectureFor_of_card_toFinset_eq_two hcard hL (by omega)

end Papers.arxiv_2308_16553
