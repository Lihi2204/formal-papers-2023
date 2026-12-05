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

public import Papers.arxiv_2308_16553.TwoLengthsOddLarge
public import Papers.arxiv_2308_16553.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-Length Perfect Matchings with Odd Lengths and Coprime Divisor GCDs

This module formalizes in Lean with standard axioms Theorem 3.9 (`\label{thm:x odd}`) and
Example 3.10 from Section 3 of Meszka, Pasotti, and Pellegrini, *The seating couple problem in
even case* (`arXiv:2308.16553`):

- Full characterization of perfect matchings of $K_{2n}$ realizing $\{x^{n-a}, y^a\}$ when $x, y$
  are distinct odd integers in $[1, n]$, $1 \le a < n$, and $\gcd(d_x, d_y) = 1$ for
  $d_x = \gcd(x, 2n)$ and $d_y = \gcd(y, 2n)$ (`exists_perfectMatching_two_odd_coprime`).
- Concrete verification of the $n = 9, x = 3, y = 5, a = 3$ boundary case on $K_{18}$ showing
  both the shifted matching $B'$ realizing $\{3^6, 5^3\}$ (`oddCoprimeK18Witness_spec`) and the
  vertex overlap of the unshifted formula for $B$ with $A_0(\{4, 5\})$
  (`oddCoprimeK18_naiveB_overlap`).
- Explicit construction and verification of Example 3.10: $\bar{F}$ on $K_{28}$ realizing
  $\{7, 5^{13}\}$ (`oddCoprimeExampleBarF`, `oddCoprimeExampleBarF_spec`) and $F$ on $K_{84}$
  realizing $\{15^{25}, 35^{17}\}$ (`oddCoprimeExampleK84`, `oddCoprimeExampleK84_spec`).

## Main declarations

- `Papers.«arxiv-2308.16553».exists_perfectMatching_two_odd_coprime`
- `Papers.«arxiv-2308.16553».oddCoprimeK18Witness`,
  `Papers.«arxiv-2308.16553».oddCoprimeK18Witness_spec`,
  `Papers.«arxiv-2308.16553».oddCoprimeK18_naiveB_overlap`
- `Papers.«arxiv-2308.16553».oddCoprimeExampleBarF`,
  `Papers.«arxiv-2308.16553».oddCoprimeExampleBarF_spec`
- `Papers.«arxiv-2308.16553».oddCoprimeExampleK84`,
  `Papers.«arxiv-2308.16553».oddCoprimeExampleK84_spec`

## Source correspondence

- Section 3 (`main.tex` lines 634–723, Theorem `\label{thm:x odd}`):
  `exists_perfectMatching_two_odd_coprime`.
- Section 3 (`main.tex` lines 727–765, Example 3.10):
  `oddCoprimeExampleBarF`, `edgeSet_oddCoprimeExampleBarF`,
  `isPerfectMatching_oddCoprimeExampleBarF`, `edgeLengths_oddCoprimeExampleBarF`,
  `oddCoprimeExampleBarF_spec`, `oddCoprimeExampleK84`, `isPerfectMatching_oddCoprimeExampleK84`,
  `edgeLengths_oddCoprimeExampleK84`, and `oddCoprimeExampleK84_spec`.

## Formalization notes

In the proof of Theorem 3.9 (`main.tex` lines 673 and 696–700):
- Line 673 writes $1 \le z < m$; when $x = n$ (possible when $n$ is odd and $a$ is even), $m = 1$
  and $z = 1 = m$, and Case I still succeeds with $\bar{F} = F'$ on $K_2$.
- Lines 698–700 define $B = \{\{2iy, (2i+1)y\} : i \in [0, d-1]\}$ assuming $\bar{y} \equiv y$
  $\pmod{2m}$; when $\bar{y} \equiv -y \pmod{2m}$ (for instance $n = 9, x = 3, y = 5, a = 3$),
  the unshifted $B$ collides with $A_0$, and replacing $B$ by
  $\{\{d\bar{y} + 2iy, d\bar{y} + (2i+1)y\} : i \in [0, d-1]\}$ covers $\{0 + iy, d\bar{y} + iy\}$.
-/

public section

namespace Papers.arxiv_2308_16553

/-! ### 1. Arithmetic, Modular, and Multiset Helpers -/

private theorem odd_of_dvd_odd {d x : ℕ} (hd : d ∣ x) (hx : Odd x) : Odd d :=
  Nat.not_even_iff_odd.mp fun hev ↦
    (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (dvd_trans (even_iff_two_dvd.mp hev) hd))

private theorem dvd_half_of_dvd_two_mul_of_odd {d n : ℕ}
    (hdn : d ∣ 2 * n) (hd : Odd d) : d ∣ n :=
  (Nat.coprime_two_right.mpr hd).dvd_of_dvd_mul_left hdn

private theorem coprime_gcd_left_of_coprime_gcd {n x y : ℕ}
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n))) :
    Nat.Coprime (Nat.gcd x (2 * n)) y := by
  rw [Nat.coprime_iff_gcd_eq_one] at hcop ⊢
  have hg1 : Nat.gcd (Nat.gcd x (2 * n)) y ∣ Nat.gcd x (2 * n) := Nat.gcd_dvd_left _ _
  exact Nat.eq_one_of_dvd_one
    (hcop ▸ Nat.dvd_gcd hg1 (Nat.dvd_gcd (Nat.gcd_dvd_right _ _)
      (dvd_trans hg1 (Nat.gcd_dvd_right x (2 * n)))))

private theorem odd_of_mul_mod_eq_one {n x p : ℕ} (hmod : (x * p) % (2 * n) = 1) : Odd p := by
  by_contra hp
  rcases Nat.not_odd_iff_even.mp hp with ⟨k, rfl⟩
  have h2_rem : 2 ∣ (x * (k + k)) % (2 * n) := (Nat.dvd_mod_iff ⟨n, rfl⟩).mpr ⟨x * k, by ring⟩
  omega

private theorem odd_mod_two_mul {m t : ℕ} (ht : Odd t) : Odd (t % (2 * m)) :=
  Nat.not_even_iff_odd.mp fun hev ↦
    ht.not_two_dvd_nat ((Nat.dvd_mod_iff ⟨m, rfl⟩).mp (even_iff_two_dvd.mp hev))

private theorem odd_min_sub_of_odd {m q : ℕ} (hq : Odd q) (hq_lt : q < 2 * m) :
    Odd (min q (2 * m - q)) := by
  rcases min_choice q (2 * m - q) with hmin | hmin
  · rw [hmin]; exact hq
  · rcases hq with ⟨k, hk⟩; rw [hmin]; exact ⟨m - k - 1, by omega⟩

private theorem zmod_sub_natCast_eq_neg {m a : ℕ} (ha : a ≤ m) :
    ((m - a : ℕ) : ZMod m) = -(a : ZMod m) := by
  rw [Nat.cast_sub ha, ZMod.natCast_self, zero_sub]

private theorem mod_inv_of_coprime {m a : ℕ} (hm : 1 < m) (hcop : Nat.Coprime a m) :
    ∃ p : ℕ, p < m ∧ (a * p) % m = 1 ∧ (a : ZMod m) * (p : ZMod m) = 1 := by
  let pFin := (relabelUnitEquiv a hcop).symm ⟨1, hm⟩
  have hmod : (a * pFin.val) % m = 1 := by
    have happ := congrArg Fin.val ((relabelUnitEquiv a hcop).apply_symm_apply ⟨1, hm⟩)
    rwa [val_relabelUnitEquiv] at happ
  exact ⟨pFin.val, pFin.isLt, hmod, by
    simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' (a * pFin.val) 1 m).mpr
      (by rw [hmod, Nat.mod_eq_of_lt hm])⟩

private theorem count_finset_sum_multiset {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → Multiset β) (c : β) :
    (∑ a ∈ s, f a).count c = ∑ a ∈ s, (f a).count c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, Multiset.count_add, ih]

private theorem sum_replicate_finset {α β : Type*} (s : Finset α) (f : α → ℕ) (a : β) :
    ∑ x ∈ s, Multiset.replicate (f x) a = Multiset.replicate (∑ x ∈ s, f x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => simp [hx, Multiset.replicate_add, ih]

private theorem multiset_map_sum_prod {α β γ : Type*} [Fintype α] [Fintype β] (f : α → β → γ) :
    (Finset.univ : Finset (α × β)).val.map (fun p ↦ f p.1 p.2) =
      ∑ a : α, (Finset.univ : Finset β).val.map (f a) := by
  classical
  ext c
  rw [Multiset.count_map, count_finset_sum_multiset]; simp_rw [Multiset.count_map]
  change (Finset.univ.filter fun p : α × β ↦ c = f p.1 p.2).card =
    ∑ a : α, (Finset.univ.filter fun b : β ↦ c = f a b).card
  simp only [Finset.card_filter, Fintype.sum_prod_type]

private theorem card_fin_lt {m b : ℕ} (hb : b ≤ m) :
    (Finset.univ.filter fun e : Fin m ↦ e.val < b).card = b := by
  let f : Fin b ↪ Fin m := ⟨Fin.castLE hb, Fin.castLE_injective hb⟩
  have hset : (Finset.univ.filter fun e : Fin m ↦ e.val < b) = Finset.univ.map f := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk, f]
    exact ⟨fun he ↦ ⟨⟨e.val, he⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ ↦ hi ▸ i.isLt⟩
  rw [hset, Finset.card_map, Finset.card_fin]

private theorem multiset_map_ite_fin (d c x y : ℕ) (hc : c ≤ d) :
    (Finset.univ : Finset (Fin d)).val.map (fun j : Fin d ↦ if j.val < c then y else x) =
      Multiset.replicate c y + Multiset.replicate (d - c) x := by
  classical
  ext t
  rw [Multiset.count_map, Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
  change (Finset.univ.filter fun j : Fin d ↦ t = if j.val < c then y else x).card = _
  have heq : (∑ j : Fin d, if t = if j.val < c then y else x then 1 else 0) =
      ∑ j : Fin d, if j.val < c then (if t = y then 1 else 0) else (if t = x then 1 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> rfl
  have hnot : (Finset.univ.filter fun j : Fin d ↦ ¬ j.val < c).card = d - c := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin d)))
      (fun j ↦ j.val < c)
    rw [card_fin_lt hc, Finset.card_fin] at hsum; omega
  rw [Finset.card_filter, heq, Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul,
    smul_eq_mul, card_fin_lt hc, hnot]
  split_ifs <;> omega

private theorem sum_ite_fin_prefix_step {m b c : ℕ} (hb : b < m) (v : ℕ) :
    (∑ e : Fin m, if e.val < b then v else if e.val = b then c else 0) = b * v + c := by
  have hsplit : (∑ e : Fin m, if e.val < b then v else if e.val = b then c else 0) =
      (∑ e : Fin m, if e.val < b then v else 0) + (∑ e : Fin m, if e.val = b then c else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> omega
  have h1 : (∑ e : Fin m, if e.val < b then v else 0) = b * v := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      card_fin_lt hb.le]
  have h2 : (∑ e : Fin m, if e.val = b then c else 0) = c := by
    have heq : (∑ e : Fin m, if e.val = b then c else 0) =
        ∑ e : Fin m, if e = ⟨b, hb⟩ then c else 0 :=
      Finset.sum_congr rfl fun e _ ↦ by simp [Fin.ext_iff]
    rw [heq, Finset.sum_ite_eq']; simp
  rw [hsplit, h1, h2]

private theorem zmod_mul_left_sub_eq (d m a b z : ℕ)
    (h : (a : ZMod (2 * m)) - (b : ZMod (2 * m)) = (z : ZMod (2 * m))) :
    ((d * a : ℕ) : ZMod (2 * (d * m))) - ((d * b : ℕ) : ZMod (2 * (d * m))) =
      ((d * z : ℕ) : ZMod (2 * (d * m))) := by
  have hmod : a % (2 * m) = (b + z) % (2 * m) := (ZMod.natCast_eq_natCast_iff' a (b + z) (2 * m)).mp
    (by rw [Nat.cast_add, ← sub_eq_iff_eq_add']; exact h)
  have hmod_mul : (d * a) % (2 * (d * m)) = (d * b + d * z) % (2 * (d * m)) := by
    rw [show 2 * (d * m) = d * (2 * m) by ring, Nat.mul_mod_mul_left, hmod,
      ← Nat.mul_mod_mul_left, Nat.mul_add]
  have hcast := (ZMod.natCast_eq_natCast_iff' (d * a) (d * b + d * z) (2 * (d * m))).mpr hmod_mul
  rw [Nat.cast_add] at hcast
  exact sub_eq_iff_eq_add'.mpr hcast

/-! ### 2. Necessity Proof for Theorem 3.9 -/

private theorem even_or_gcd_le_of_exists_pm {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_ge : 1 ≤ y) (hy_le : y ≤ n) (ha_le : a ≤ n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n)))
    (hex : ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate a y + Multiset.replicate (n - a) x) :
    Even a ∨ Nat.gcd x (2 * n) ≤ a := by
  by_contra hcon
  push Not at hcon
  rcases hcon with ⟨ha_not_even, ha_lt_dx⟩
  rcases hex with ⟨F, hF, hlen⟩
  rcases exists_signed_sum_modEq_of_odd_two_lengths hx_odd hy_odd ⟨hx_ge, hx_le⟩
      ⟨hy_ge, hy_le⟩ ha_le hF hlen with ⟨ε₁, ε₂, hε₁, _, hmod⟩
  let dx := Nat.gcd x (2 * n)
  let s : ℤ := ∑ i : Fin a, ε₁ i
  have hdx_odd : Odd dx := odd_of_dvd_odd (Nat.gcd_dvd_left x (2 * n)) hx_odd
  have hdx_dvd_n : dx ∣ n := dvd_half_of_dvd_two_mul_of_odd (Nat.gcd_dvd_right x (2 * n)) hdx_odd
  have hmod_dvd : (2 * (n : ℤ)) ∣ (y : ℤ) * s + (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) - n :=
    Int.modEq_iff_dvd.mp hmod.symm
  have hdx_dvd_ys : (dx : ℤ) ∣ (y : ℤ) * s := by
    have h1 : (dx : ℤ) ∣ (2 * (n : ℤ)) := by exact_mod_cast Nat.gcd_dvd_right x (2 * n)
    have h3 : (dx : ℤ) ∣ (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) :=
      dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left x (2 * n))) _
    have heq : (y : ℤ) * s = ((y : ℤ) * s + (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) - n) -
        (x : ℤ) * (∑ j : Fin (n - a), ε₂ j) + n := by ring
    rw [heq]
    exact dvd_add (dvd_sub (dvd_trans h1 hmod_dvd) h3) (Int.natCast_dvd_natCast.mpr hdx_dvd_n)
  have hdx_dvd_s_abs : dx ∣ s.natAbs := (coprime_gcd_left_of_coprime_gcd hcop).dvd_of_dvd_mul_left
    (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdx_dvd_ys)
  have hs_ne : s ≠ 0 := by
    have hs_parity : (2 : ℤ) ∣ s - (a : ℤ) := by
      have heq : s - (a : ℤ) = ∑ i : Fin a, (ε₁ i - 1) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
      rw [heq]; refine Finset.dvd_sum fun i _ ↦ ?_; rcases hε₁ i with h | h <;> rw [h] <;> norm_num
    intro hs0; rw [hs0, zero_sub, dvd_neg] at hs_parity
    exact (Nat.not_even_iff_odd.mpr ha_not_even)
      (even_iff_two_dvd.mpr (Int.natCast_dvd_natCast.mp hs_parity))
  have hs_le : s ≤ (a : ℤ) := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) fun i _ ↦
      (by rcases hε₁ i with h | h <;> [rw [h]; (rw [h]; norm_num)] : ε₁ i ≤ 1)
  have hs_ge : -(a : ℤ) ≤ s := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin a))) fun i _ ↦
      (by rcases hε₁ i with h | h <;> [(rw [h]; norm_num); rw [h]] : (-1 : ℤ) ≤ ε₁ i)
  have hle_abs : dx ≤ s.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hs_ne) hdx_dvd_s_abs
  omega

private theorem exists_perfectMatching_two_odd_coprime_mp {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_ge : 1 ≤ y) (hy_le : y ≤ n) (ha_le : a ≤ n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n)))
    (hex : ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) :
    (Even a ∨ Nat.gcd x (2 * n) ≤ a) ∧ (Even (n - a) ∨ Nat.gcd y (2 * n) ≤ n - a) := by
  rcases hex with ⟨F, hF, hlen⟩
  have hsub : n - (n - a) = a := by omega
  exact ⟨even_or_gcd_le_of_exists_pm hx_odd hy_odd hx_ge hx_le hy_ge hy_le ha_le hcop
      ⟨F, hF, hlen.trans (add_comm _ _)⟩,
    even_or_gcd_le_of_exists_pm hy_odd hx_odd hy_ge hy_le hx_ge hx_le (by omega) hcop.symm
      ⟨F, hF, by rw [hsub]; exact hlen⟩⟩

/-! ### 3. Sufficiency Case $d_x = 1$ -/

private theorem min_mod_eq_of_zmod_eq_or_neg {n k y : ℕ} (hy_ge : 1 ≤ y) (hy_le : y ≤ n)
    (h : (k : ZMod (2 * n)) = (y : ZMod (2 * n)) ∨ (k : ZMod (2 * n)) = -(y : ZMod (2 * n))) :
    min (k % (2 * n)) (2 * n - k % (2 * n)) = y := by
  have hn_pos : 0 < n := by omega
  rcases h with hpos | hneg
  · have hmod := (ZMod.natCast_eq_natCast_iff' k y (2 * n)).mp hpos
    rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
  · have hmod := (ZMod.natCast_eq_natCast_iff' k (2 * n - y) (2 * n)).mp
      (hneg.trans (zmod_sub_natCast_eq_neg (by omega)).symm)
    rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega

private theorem exists_pm_two_odd_coprime_of_coprime {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y) (hxy : x ≠ y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_ge : 1 ≤ y) (hy_le : y ≤ n)
    (ha_ge : 1 ≤ a) (ha_lt : a < n) (ha_half : 2 * a ≤ n)
    (hcop : Nat.Coprime x (2 * n))
    (hcond2 : Even (n - a) ∨ Nat.gcd y (2 * n) ≤ n - a) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  rcases mod_inv_of_coprime (by omega : 1 < 2 * n) hcop with ⟨p, _, hxp_mod, hxp_zmod⟩
  let q : ℕ := (y * p) % (2 * n)
  have hq_lt : q < 2 * n := Nat.mod_lt _ (by omega)
  have hxq_zmod : (x : ZMod (2 * n)) * (q : ZMod (2 * n)) = (y : ZMod (2 * n)) := by
    have hq_zmod : (q : ZMod (2 * n)) = (y : ZMod (2 * n)) * (p : ZMod (2 * n)) := by
      simp [q, ZMod.natCast_mod, Nat.cast_mul]
    rw [hq_zmod, mul_left_comm, hxp_zmod, mul_one]
  have hq_odd : Odd q := odd_mod_two_mul (hy_odd.mul (odd_of_mul_mod_eq_one hxp_mod))
  have hq_ne_one : q ≠ 1 := by
    intro hq1; rw [hq1, Nat.cast_one, mul_one] at hxq_zmod
    have hmod := (ZMod.natCast_eq_natCast_iff' x y (2 * n)).mp hxq_zmod
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hxy hmod
  have hq_ne_last : q ≠ 2 * n - 1 := by
    intro hql
    have hcast : ((q : ℕ) : ZMod (2 * n)) = (-1 : ZMod (2 * n)) := by
      rw [hql]; simpa using zmod_sub_natCast_eq_neg (by omega : 1 ≤ 2 * n)
    rw [hcast, mul_neg_one] at hxq_zmod
    have hdvd : 2 * n ∣ x + y := (ZMod.natCast_eq_zero_iff (x + y) (2 * n)).mp
      (by rw [Nat.cast_add, ← hxq_zmod, add_neg_cancel])
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  let r : ℕ := min q (2 * n - q)
  have hr_odd : Odd r := odd_min_sub_of_odd hq_odd hq_lt
  have hr_gt : 1 < r := by rcases hq_odd with ⟨k, hk⟩; omega
  have hxr_mul : min ((x * r) % (2 * n)) (2 * n - (x * r) % (2 * n)) = y := by
    apply min_mod_eq_of_zmod_eq_or_neg hy_ge hy_le
    rcases min_choice q (2 * n - q) with hmin | hmin
    · left; change ((x * min q (2 * n - q) : ℕ) : ZMod (2 * n)) = _
      rw [hmin, Nat.cast_mul, hxq_zmod]
    · right; change ((x * min q (2 * n - q) : ℕ) : ZMod (2 * n)) = _
      rw [hmin, Nat.cast_mul, zmod_sub_natCast_eq_neg hq_lt.le, mul_neg, hxq_zmod]
  have hx1_mul : min ((x * 1) % (2 * n)) (2 * n - (x * 1) % (2 * n)) = x := by
    rw [mul_one, Nat.mod_eq_of_lt (by omega)]; omega
  by_cases hr_lt : r < n
  · rcases exists_perfectMatching_one_odd_of_half_le hr_odd hr_gt hr_lt (by omega : n ≤ 2 * (n - a))
      (by omega : n - a < n) with ⟨F', hF'_pm, hF'_len⟩
    refine ⟨relabelUnit x hcop F', (isPerfectMatching_relabelUnit x hcop).mpr hF'_pm, ?_⟩
    rw [edgeLengths_relabelUnit, hF'_len, (by omega : n - (n - a) = a), Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, hx1_mul, hxr_mul]
  · have hr_eq : r = n := by omega
    have hq_eq : q = n := by omega
    have hy_eq : y = n := by
      have hxn_zmod : (x : ZMod (2 * n)) * (n : ZMod (2 * n)) = (n : ZMod (2 * n)) := by
        rcases hx_odd with ⟨k, rfl⟩
        have hmod : ((2 * k + 1) * n) % (2 * n) = n % (2 * n) := by
          rw [show (2 * k + 1) * n = k * (2 * n) + n by ring, Nat.mul_add_mod']
        simpa [Nat.cast_mul] using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hmod
      rw [hq_eq, hxn_zmod] at hxq_zmod
      have hmod := (ZMod.natCast_eq_natCast_iff' n y (2 * n)).mp hxq_zmod
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod.symm
    have hna_even : Even (n - a) := hcond2.elim id fun hle ↦ by
      have hdy : Nat.gcd y (2 * n) = n := by rw [hy_eq]; exact Nat.gcd_eq_left ⟨2, mul_comm 2 n⟩
      omega
    have hna_ge : 2 ≤ n - a := by rcases hna_even with ⟨k, hk⟩; omega
    rcases exists_perfectMatching_one_halfOrder (hr_eq ▸ hr_odd) hna_even hna_ge (by omega) with
      ⟨F', hF'_pm, hF'_len⟩
    refine ⟨relabelUnit x hcop F', (isPerfectMatching_relabelUnit x hcop).mpr hF'_pm, ?_⟩
    rw [edgeLengths_relabelUnit, hF'_len, (by omega : n - (n - a) = a), Multiset.map_add,
      Multiset.map_replicate, Multiset.map_replicate, hx1_mul, ← hxr_mul, hr_eq]

/-! ### 4. Sufficiency Case $d_x > 1$ -/

private def blockVertex {d m y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (u : Fin (2 * m)) (i : Fin d) : Fin (2 * (d * m)) :=
  ⟨(d * u.val + i.val * y) % (2 * (d * m)), Nat.mod_lt _ (by nlinarith)⟩

private theorem blockVertex_injective {d m y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hcop : Nat.Coprime d y) :
    Function.Injective (fun p : Fin (2 * m) × Fin d ↦ blockVertex (y := y) hd hm p.1 p.2) := by
  intro p₁ p₂ hp
  have hmod : (d * p₁.1.val + p₁.2.val * y) % (2 * (d * m)) =
      (d * p₂.1.val + p₂.2.val * y) % (2 * (d * m)) := congrArg Fin.val hp
  have hi_eq : p₁.2 = p₂.2 := by
    have hmod_d := congrArg (· % d) hmod
    rw [Nat.mod_mod_of_dvd _ ⟨2 * m, by ring⟩, Nat.mod_mod_of_dvd _ ⟨2 * m, by ring⟩,
      Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left] at hmod_d
    exact Fin.ext ((Nat.ModEq.cancel_right_of_coprime hcop.gcd_eq_one hmod_d).eq_of_lt_of_lt
      p₁.2.isLt p₂.2.isLt)
  have hu_eq : p₁.1 = p₂.1 := by
    have hmeq : d * p₁.1.val + p₁.2.val * y ≡ d * p₂.1.val + p₁.2.val * y [MOD d * (2 * m)] := by
      rw [Nat.ModEq, show d * (2 * m) = 2 * (d * m) by ring, hmod, hi_eq]
    exact Fin.ext ((Nat.ModEq.mul_left_cancel' hd.ne'
      (Nat.ModEq.add_right_cancel' (p₁.2.val * y) hmeq)).eq_of_lt_of_lt p₁.1.isLt p₂.1.isLt)
  exact Prod.ext hu_eq hi_eq

private theorem blockVertex_surjective {d m y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hcop : Nat.Coprime d y) :
    Function.Surjective (fun p : Fin (2 * m) × Fin d ↦ blockVertex (y := y) hd hm p.1 p.2) :=
  ((Fintype.bijective_iff_injective_and_card _).mpr ⟨blockVertex_injective hd hm hcop,
    by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; ring⟩).2

private theorem circDist_blockVertex {d m y z : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hz : z ≤ m) {u w : Fin (2 * m)} (hdist : circDist u w = z) (i : Fin d) :
    circDist (blockVertex (y := y) hd hm u i) (blockVertex (y := y) hd hm w i) = d * z := by
  have hdz_le : d * z ≤ (2 * (d * m)) / 2 := by
    have := Nat.mul_le_mul_left d hz; omega
  rw [circDist_eq_iff_zmod_sub _ _ hdz_le]
  have hmod : ∀ v : Fin (2 * m), ((blockVertex (y := y) hd hm v i).val : ZMod (2 * (d * m))) =
      ((d * v.val : ℕ) : ZMod (2 * (d * m))) + ((i.val * y : ℕ) : ZMod (2 * (d * m))) := by
    intro v; simp [blockVertex, ZMod.natCast_mod, Nat.cast_add]
  rw [hmod u, hmod w]
  rcases (circDist_eq_iff_zmod_sub u w (by omega : z ≤ (2 * m) / 2)).mp hdist with hpos | hneg
  · left; rw [← zmod_mul_left_sub_eq d m u.val w.val z hpos]; ring
  · right; rw [← zmod_mul_left_sub_eq d m w.val u.val z hneg]; ring

private def blockAU {d m y : ℕ} (hd : 0 < d) (hm : 0 < m) (k : ℕ) (hk : 2 * k ≤ d)
    (u w : Fin (2 * m)) (j : Fin d) : Fin (2 * (d * m)) :=
  if _hj1 : j.val < k then blockVertex (y := y) hd hm u ⟨2 * j.val, by omega⟩
  else if _hj2 : j.val < 2 * k then blockVertex (y := y) hd hm w ⟨2 * (j.val - k), by omega⟩
  else blockVertex (y := y) hd hm u j

private def blockAW {d m y : ℕ} (hd : 0 < d) (hm : 0 < m) (k : ℕ) (hk : 2 * k ≤ d)
    (u w : Fin (2 * m)) (j : Fin d) : Fin (2 * (d * m)) :=
  if _hj1 : j.val < k then blockVertex (y := y) hd hm u ⟨2 * j.val + 1, by omega⟩
  else if _hj2 : j.val < 2 * k then blockVertex (y := y) hd hm w ⟨2 * (j.val - k) + 1, by omega⟩
  else blockVertex (y := y) hd hm w j

private theorem blockA_covers {d m y : ℕ} (hd : 0 < d) (hm : 0 < m) (k : ℕ) (hk : 2 * k ≤ d)
    (u w : Fin (2 * m)) (i : Fin d) :
    (∃ j : Fin d,
      blockAU (y := y) hd hm k hk u w j = blockVertex (y := y) hd hm u i ∨
      blockAW (y := y) hd hm k hk u w j = blockVertex (y := y) hd hm u i) ∧
    (∃ j : Fin d,
      blockAU (y := y) hd hm k hk u w j = blockVertex (y := y) hd hm w i ∨
      blockAW (y := y) hd hm k hk u w j = blockVertex (y := y) hd hm w i) := by
  refine ⟨?_, ?_⟩
  · by_cases hi : i.val < 2 * k
    · refine ⟨⟨i.val / 2, by omega⟩, ?_⟩
      have hj1 : (⟨i.val / 2, by omega⟩ : Fin d).val < k := by simp; omega
      by_cases hpar : i.val % 2 = 0
      · left; simp only [blockAU, hj1, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      · right; simp only [blockAW, hj1, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    · have h1 : ¬ i.val < k := by omega
      exact ⟨i, Or.inl (by simp only [blockAU, h1, hi, ↓reduceDIte])⟩
  · by_cases hi : i.val < 2 * k
    · refine ⟨⟨k + i.val / 2, by omega⟩, ?_⟩
      have hj1 : ¬ (⟨k + i.val / 2, by omega⟩ : Fin d).val < k := by simp
      have hj2 : (⟨k + i.val / 2, by omega⟩ : Fin d).val < 2 * k := by simp; omega
      by_cases hpar : i.val % 2 = 0
      · left; simp only [blockAU, hj1, hj2, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
      · right; simp only [blockAW, hj1, hj2, ↓reduceDIte]; congr 1; exact Fin.ext (by simp; omega)
    · have h1 : ¬ i.val < k := by omega
      exact ⟨i, Or.inr (by simp only [blockAW, h1, hi, ↓reduceDIte])⟩

private theorem circDist_blockVertex_step {d m y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hy : y ≤ d * m) (u : Fin (2 * m)) {r : ℕ} (hr : r + 1 < d) :
    circDist (blockVertex (y := y) hd hm u ⟨r, by omega⟩)
      (blockVertex (y := y) hd hm u ⟨r + 1, hr⟩) = y := by
  have h2 : blockVertex (y := y) hd hm u ⟨r + 1, hr⟩ =
      ⟨((d * u.val + r * y) + y) % (2 * (d * m)), Nat.mod_lt _ (by nlinarith)⟩ := by
    apply Fin.ext; change (d * u.val + (r + 1) * y) % (2 * (d * m)) = _; congr 1; ring
  rw [h2]; exact circDist_mod_add (d * u.val + r * y) (by omega : y ≤ (2 * (d * m)) / 2)

private theorem blockA_lengths {d m y z : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hy : y ≤ d * m) (hz : z ≤ m) (k : ℕ) (hk : 2 * k ≤ d)
    {u w : Fin (2 * m)} (hdist : circDist u w = z) :
    (Finset.univ : Finset (Fin d)).val.map (fun j ↦
      circDist (blockAU (y := y) hd hm k hk u w j) (blockAW (y := y) hd hm k hk u w j)) =
      Multiset.replicate (2 * k) y + Multiset.replicate (d - 2 * k) (d * z) := by
  have heq : ∀ j : Fin d,
      circDist (blockAU (y := y) hd hm k hk u w j) (blockAW (y := y) hd hm k hk u w j) =
        if j.val < 2 * k then y else d * z := fun j ↦ by
    by_cases hj1 : j.val < k
    · have hj2 : j.val < 2 * k := by omega
      simp only [blockAU, blockAW, hj1, hj2, ↓reduceDIte, ↓reduceIte]
      exact circDist_blockVertex_step hd hm hy u (by omega)
    · by_cases hj2 : j.val < 2 * k
      · simp only [blockAU, blockAW, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        exact circDist_blockVertex_step hd hm hy w (by omega)
      · simp only [blockAU, blockAW, hj1, hj2, ↓reduceDIte, ↓reduceIte]
        exact circDist_blockVertex hd hm hz hdist j
  rw [Multiset.map_congr rfl fun j _ ↦ heq j]
  exact multiset_map_ite_fin d (2 * k) (d * z) y hk

private def blockBU {d m y : ℕ} (hm : 0 < m) (hd : 0 < d) (j : Fin d) : Fin (2 * (d * m)) :=
  let xi := y % (2 * m); let yBar := min xi (2 * m - xi)
  ⟨((if yBar = xi then 0 else d * yBar) + 2 * j.val * y) % (2 * (d * m)),
    Nat.mod_lt _ (by nlinarith)⟩

private def blockBW {d m y : ℕ} (hm : 0 < m) (hd : 0 < d) (j : Fin d) : Fin (2 * (d * m)) :=
  let xi := y % (2 * m); let yBar := min xi (2 * m - xi)
  ⟨((if yBar = xi then 0 else d * yBar) + (2 * j.val + 1) * y) % (2 * (d * m)),
    Nat.mod_lt _ (by nlinarith)⟩

private theorem blockB_covers {d m y : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hyBar_lt : min (y % (2 * m)) (2 * m - y % (2 * m)) < 2 * m) (i : Fin d) :
    (∃ j : Fin d,
      blockBU (y := y) hm hd j = blockVertex (y := y) hd hm ⟨0, by omega⟩ i ∨
      blockBW (y := y) hm hd j = blockVertex (y := y) hd hm ⟨0, by omega⟩ i) ∧
    (∃ j : Fin d,
      blockBU (y := y) hm hd j =
        blockVertex (y := y) hd hm ⟨min (y % (2 * m)) (2 * m - y % (2 * m)), hyBar_lt⟩ i ∨
      blockBW (y := y) hm hd j =
        blockVertex (y := y) hd hm ⟨min (y % (2 * m)) (2 * m - y % (2 * m)), hyBar_lt⟩ i) := by
  let xi := y % (2 * m); let yBar := min xi (2 * m - xi)
  let offset := if yBar = xi then 0 else d * yBar
  have hmem_k : ∀ k < 2 * d, ∀ v : Fin (2 * (d * m)),
      v.val = (offset + k * y) % (2 * (d * m)) →
      ∃ j : Fin d, blockBU (y := y) hm hd j = v ∨ blockBW (y := y) hm hd j = v := by
    intro k hk v hv; refine ⟨⟨k / 2, by omega⟩, ?_⟩
    by_cases hpar : k % 2 = 0
    · left; apply Fin.ext; rw [hv]
      change (offset + 2 * (k / 2) * y) % (2 * (d * m)) = _; rw [show 2 * (k / 2) = k by omega]
    · right; apply Fin.ext; rw [hv]
      change (offset + (2 * (k / 2) + 1) * y) % (2 * (d * m)) = _
      rw [show 2 * (k / 2) + 1 = k by omega]
  have hdiv : y = (y / (2 * m)) * (2 * m) + xi := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod y (2 * m)).symm
  by_cases hxi : yBar = xi
  · have hoff : offset = 0 := by simp [offset, hxi]
    have hdy_mod : (d * yBar) % (2 * (d * m)) = (d * y) % (2 * (d * m)) := by
      have hcalc : d * y = (y / (2 * m)) * (2 * (d * m)) + d * yBar := by
        rw [hxi]; (conv_lhs => rw [hdiv]); ring
      rw [hcalc, Nat.mul_add_mod']
    refine ⟨hmem_k i.val (by omega) _ ?_, hmem_k (d + i.val) (by omega) _ ?_⟩
    · change (d * 0 + i.val * y) % (2 * (d * m)) = _; rw [hoff]; simp
    · change (d * yBar + i.val * y) % (2 * (d * m)) = _
      rw [hoff, zero_add, Nat.add_mul, Nat.add_mod, hdy_mod, ← Nat.add_mod]
  · have hoff : offset = d * yBar := by simp [offset, hxi]
    have hyBar_eq : yBar = 2 * m - xi := (min_choice xi (2 * m - xi)).resolve_left hxi
    have hxi_lt : xi < 2 * m := Nat.mod_lt _ (by omega)
    have hdvd_sum : d * yBar + d * y = (1 + y / (2 * m)) * (2 * (d * m)) := by
      rw [hyBar_eq]; (conv_lhs => rhs; rw [hdiv]); zify [hxi_lt.le]; ring
    refine ⟨hmem_k (d + i.val) (by omega) _ ?_, hmem_k i.val (by omega) _ ?_⟩
    · change (d * 0 + i.val * y) % (2 * (d * m)) = _
      have hcalc : offset + (d + i.val) * y =
          (1 + y / (2 * m)) * (2 * (d * m)) + (d * 0 + i.val * y) := by
        rw [hoff, mul_zero, zero_add]; linarith
      rw [hcalc, Nat.mul_add_mod']
    · change (d * yBar + i.val * y) % (2 * (d * m)) = _; rw [hoff]

private theorem blockB_lengths {d m y : ℕ} (hm : 0 < m) (hd : 0 < d) (hy : y ≤ d * m) :
    (Finset.univ : Finset (Fin d)).val.map
        (fun j ↦ circDist (blockBU (y := y) hm hd j) (blockBW (y := y) hm hd j)) =
      Multiset.replicate d y := by
  let xi := y % (2 * m); let yBar := min xi (2 * m - xi)
  let offset := if yBar = xi then 0 else d * yBar
  have hdist : ∀ j : Fin d,
      circDist (blockBU (y := y) hm hd j) (blockBW (y := y) hm hd j) = y := fun j ↦ by
    have h2 : blockBW (y := y) hm hd j =
        ⟨((offset + 2 * j.val * y) + y) % (2 * (d * m)), Nat.mod_lt _ (by nlinarith)⟩ := by
      apply Fin.ext; change (offset + (2 * j.val + 1) * y) % (2 * (d * m)) = _; congr 1; ring
    rw [h2]; exact circDist_mod_add (offset + 2 * j.val * y) (by omega)
  rw [Multiset.map_congr rfl fun j _ ↦ hdist j, Multiset.map_const']
  change Multiset.replicate (Finset.univ : Finset (Fin d)).card y = Multiset.replicate d y
  rw [Finset.card_fin]

private theorem assemble_blocks_pm {d m y : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hcop_dy : Nat.Coprime d y) (uBar wBar : Fin m → Fin (2 * m))
    (hcov_bar : ∀ u : Fin (2 * m), ∃ e : Fin m, uBar e = u ∨ wBar e = u)
    (uBlk wBlk : Fin m → Fin d → Fin (2 * (d * m)))
    (hcov_blk : ∀ (e : Fin m) (i : Fin d),
      (∃ j : Fin d, uBlk e j = blockVertex (y := y) hd hm (uBar e) i ∨
        wBlk e j = blockVertex (y := y) hd hm (uBar e) i) ∧
      (∃ j : Fin d, uBlk e j = blockVertex (y := y) hd hm (wBar e) i ∨
        wBlk e j = blockVertex (y := y) hd hm (wBar e) i)) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * (d * m)))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = ∑ e : Fin m,
          (Finset.univ : Finset (Fin d)).val.map fun j ↦ circDist (uBlk e j) (wBlk e j) := by
  let uTot : Fin m × Fin d → Fin (2 * (d * m)) := fun p ↦ uBlk p.1 p.2
  let wTot : Fin m × Fin d → Fin (2 * (d * m)) := fun p ↦ wBlk p.1 p.2
  have hcard : Fintype.card (Fin m × Fin d) = d * m := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hsurj : Function.Surjective (Sum.elim uTot wTot) := fun v ↦ by
    rcases blockVertex_surjective (y := y) hd hm hcop_dy v with ⟨⟨u₀, i⟩, rfl⟩
    rcases hcov_bar u₀ with ⟨e, he | he⟩
    · rcases (hcov_blk e i).1 with ⟨j, hj | hj⟩
      · exact ⟨.inl (e, j), by simpa [uTot, he] using hj⟩
      · exact ⟨.inr (e, j), by simpa [wTot, he] using hj⟩
    · rcases (hcov_blk e i).2 with ⟨j, hj | hj⟩
      · exact ⟨.inl (e, j), by simpa [uTot, he] using hj⟩
      · exact ⟨.inr (e, j), by simpa [wTot, he] using hj⟩
  have hinj := injective_sumElim_of_surjective hcard hsurj
  refine ⟨subgraphOfDisjointPairs uTot wTot hinj,
    isPerfectMatching_subgraphOfDisjointPairs uTot wTot hinj hcard, ?_⟩
  rw [edgeLengths_subgraphOfDisjointPairs]
  exact multiset_map_sum_prod (fun e j ↦ circDist (uBlk e j) (wBlk e j))

private theorem div_mod_pred_lt {d m a : ℕ} (hd_odd : Odd d) (hd_gt : 1 < d) (hm : 0 < m)
    (ha_half : 2 * a ≤ d * m) : a / (d - 1) < m := by
  have hd3 : 3 ≤ d := by rcases hd_odd with ⟨kd, rfl⟩; omega
  have hle1 : (d - 1) * (a / (d - 1)) ≤ a := Nat.mul_div_le a (d - 1)
  have hlt2 : d * m < 2 * (d - 1) * m := Nat.mul_lt_mul_of_pos_right (by omega : d < 2 * (d - 1)) hm
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_mul_lt_mul_left
    (by calc 2 * ((d - 1) * (a / (d - 1))) ≤ 2 * a := Nat.mul_le_mul_left 2 hle1
      _ < 2 * ((d - 1) * m) := by linarith))

private theorem sum_complement_fin {m d s : ℕ} (f : Fin m → ℕ)
    (hf : ∀ e : Fin m, f e ≤ d) (hs : (∑ e : Fin m, f e) = s) :
    (∑ e : Fin m, (d - f e)) = d * m - s := by
  have htot : (∑ e : Fin m, f e) + (∑ e : Fin m, (d - f e)) = d * m := by
    rw [← Finset.sum_add_distrib]
    simp_rw [fun e : Fin m ↦ (by have := hf e; omega : f e + (d - f e) = d),
      Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm m d]
  omega

private theorem exists_pm_two_odd_coprime_even {d m y z a : ℕ}
    (hd_odd : Odd d) (hd_gt : 1 < d) (hm : 0 < m)
    (hz_ge : 1 ≤ z) (hz_le : z ≤ m)
    (hy_le : y ≤ d * m) (hcop_dy : Nat.Coprime d y) (hcop_zm : Nat.Coprime z (2 * m))
    (ha_even : Even a) (ha_half : 2 * a ≤ d * m) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * (d * m)))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (d * m - a) (d * z) + Multiset.replicate a y := by
  have hd_pos : 0 < d := by omega
  rcases (exists_isPerfectMatching_replicate_iff hz_ge hz_le).mpr
      (by rw [hcop_zm]; exact one_dvd m) with ⟨F', hF'_pm, hF'_len⟩
  let E : Finset (Sym2 (Fin (2 * m))) := (Set.toFinite F'.edgeSet).toFinset
  have hE_card : E.card = m := (Set.ncard_eq_toFinset_card F'.edgeSet (Set.toFinite _)).symm.trans
    (ncard_edgeSet_of_isPerfectMatching hF'_pm)
  let eEquiv : Fin m ≃ E := (Fintype.equivFinOfCardEq (by simp [hE_card])).symm
  let uBar : Fin m → Fin (2 * m) := fun e ↦ (Quot.out (eEquiv e).1).1
  let wBar : Fin m → Fin (2 * m) := fun e ↦ (Quot.out (eEquiv e).1).2
  have hcov_bar : ∀ u : Fin (2 * m), ∃ e : Fin m, uBar e = u ∨ wBar e = u := fun u ↦ by
    rcases hF'_pm.1 (hF'_pm.2 u) with ⟨w, hadj, _⟩
    let e : Fin m := eEquiv.symm ⟨s(u, w), (Set.Finite.mem_toFinset _).mpr hadj⟩
    have hsw : s(uBar e, wBar e) = s(u, w) := (Quot.out_eq (eEquiv e).1).trans
      (congrArg Subtype.val (eEquiv.apply_symm_apply _))
    rcases Sym2.eq_iff.mp hsw with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact ⟨e, Or.inl h1⟩
    · exact ⟨e, Or.inr h2⟩
  have hdist_bar : ∀ e : Fin m, circDist (uBar e) (wBar e) = z := fun e ↦ by
    have hmem : edgeLength (eEquiv e).1 ∈ edgeLengths F' := by
      rw [edgeLengths_def, Multiset.mem_map]; exact ⟨(eEquiv e).1, (eEquiv e).2, rfl⟩
    rw [hF'_len] at hmem
    have heq := Multiset.eq_of_mem_replicate hmem
    rwa [← Quot.out_eq (eEquiv e).1, edgeLength_mk] at heq
  let b := a / (d - 1); let c := a % (d - 1)
  have habc : a = b * (d - 1) + c := by
    dsimp [b, c]; rw [Nat.mul_comm]; exact (Nat.div_add_mod a (d - 1)).symm
  have hc_lt : c < d - 1 := Nat.mod_lt a (by omega)
  have hc_even : Even c := by
    rcases hd_odd with ⟨kd, rfl⟩; rcases ha_even with ⟨ka, hka⟩
    rw [show 2 * kd + 1 - 1 = 2 * kd by omega] at habc
    have : 2 * ka = 2 * (b * kd) + c := by linarith [habc]
    exact ⟨ka - b * kd, by omega⟩
  have hb_lt : b < m := div_mod_pred_lt hd_odd hd_gt hm ha_half
  let kOf : Fin m → ℕ := fun e ↦ if e.val < b then (d - 1) / 2 else if e.val = b then c / 2 else 0
  have hk_le : ∀ e : Fin m, 2 * kOf e ≤ d := fun e ↦ by dsimp [kOf]; split_ifs <;> omega
  let uBlk := fun e ↦ blockAU (y := y) hd_pos hm (kOf e) (hk_le e) (uBar e) (wBar e)
  let wBlk := fun e ↦ blockAW (y := y) hd_pos hm (kOf e) (hk_le e) (uBar e) (wBar e)
  rcases assemble_blocks_pm hd_pos hm hcop_dy uBar wBar hcov_bar uBlk wBlk
      (fun e i ↦ blockA_covers hd_pos hm (kOf e) (hk_le e) (uBar e) (wBar e) i) with
    ⟨F, hF_pm, hF_len⟩
  have hsum_blk : (∑ e : Fin m,
      (Finset.univ : Finset (Fin d)).val.map fun j ↦ circDist (uBlk e j) (wBlk e j)) =
      ∑ e : Fin m,
        (Multiset.replicate (2 * kOf e) y + Multiset.replicate (d - 2 * kOf e) (d * z)) :=
    Finset.sum_congr rfl fun e _ ↦
      blockA_lengths hd_pos hm hy_le hz_le (kOf e) (hk_le e) (hdist_bar e)
  have hy_sum : (∑ e : Fin m, 2 * kOf e) = a := by
    have heq : ∀ e : Fin m,
        2 * kOf e = if e.val < b then (d - 1) else if e.val = b then c else 0 := fun e ↦ by
      dsimp [kOf]; rcases hd_odd with ⟨kd, rfl⟩; rcases hc_even with ⟨kc, hkc⟩; split_ifs <;> omega
    simp_rw [heq]; rw [sum_ite_fin_prefix_step hb_lt (d - 1), ← habc]
  refine ⟨F, hF_pm, ?_⟩
  rw [hF_len, hsum_blk, Finset.sum_add_distrib, sum_replicate_finset, sum_replicate_finset,
    hy_sum, sum_complement_fin (fun e ↦ 2 * kOf e) hk_le hy_sum, add_comm]

private theorem exists_pm_two_odd_coprime_odd {d m y z a : ℕ}
    (hd_odd : Odd d) (hd_gt : 1 < d) (hm_ge : 2 ≤ m)
    (hz_ge : 1 ≤ z) (hz_lt : z < m)
    (hy_odd : Odd y) (hy_le : y ≤ d * m) (hcop_dy : Nat.Coprime d y)
    (hcop_zm : Nat.Coprime z (2 * m))
    (ha_odd : Odd a) (ha_ge : d ≤ a) (ha_half : 2 * a ≤ d * m) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * (d * m)))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (d * m - a) (d * z) + Multiset.replicate a y := by
  have hd_pos : 0 < d := by omega
  have hm_pos : 0 < m := by omega
  rcases mod_inv_of_coprime (by omega : 1 < 2 * m) hcop_zm with ⟨mu, _, hzmu_mod, hzmu_zmod⟩
  let xi := y % (2 * m)
  have hxi_lt : xi < 2 * m := Nat.mod_lt _ (by omega)
  let yBar := min xi (2 * m - xi)
  have hyBar_odd : Odd yBar := odd_min_sub_of_odd (odd_mod_two_mul hy_odd) hxi_lt
  have hyBar_lt : yBar < 2 * m := by omega
  let theta := (yBar * mu) % (2 * m)
  have htheta_odd : Odd theta := odd_mod_two_mul (hyBar_odd.mul (odd_of_mul_mod_eq_one hzmu_mod))
  have htheta_lt : theta < 2 * m := Nat.mod_lt _ (by omega)
  let t0 := (theta - 1) / 2
  have ht0_eq : 2 * t0 + 1 = theta := by rcases htheta_odd with ⟨k, hk⟩; omega
  have hztheta_mod : (z * theta) % (2 * m) = yBar := by
    have htheta_z : (theta : ZMod (2 * m)) = (yBar : ZMod (2 * m)) * (mu : ZMod (2 * m)) := by
      simp [theta, ZMod.natCast_mod, Nat.cast_mul]
    have hztheta_z : ((z * theta : ℕ) : ZMod (2 * m)) = (yBar : ZMod (2 * m)) := by
      rw [Nat.cast_mul, htheta_z, ← mul_assoc, mul_comm (z : ZMod (2 * m)), mul_assoc,
        hzmu_zmod, mul_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' (z * theta) yBar (2 * m)).mp hztheta_z
    rwa [Nat.mod_eq_of_lt hyBar_lt] at hmod
  let preU : Fin m → Fin (2 * m) := fun e ↦ if _h0 : e.val = 0 then ⟨0, by omega⟩
    else if _h1 : e.val - 1 < t0 then ⟨2 * (e.val - 1) + 1, by omega⟩
    else ⟨2 * (e.val - 1) + 2, by omega⟩
  let preW : Fin m → Fin (2 * m) := fun e ↦ if _h0 : e.val = 0 then ⟨theta, htheta_lt⟩
    else if _h1 : e.val - 1 < t0 then ⟨2 * (e.val - 1) + 2, by omega⟩
    else ⟨2 * (e.val - 1) + 3, by omega⟩
  have hcov_pre : ∀ v : Fin (2 * m), ∃ e : Fin m, preU e = v ∨ preW e = v := fun v ↦ by
    have hv_lt := v.isLt
    by_cases hv0 : v.val = 0
    · exact ⟨⟨0, hm_pos⟩, Or.inl (Fin.ext (by simp [preU, hv0]))⟩
    · by_cases hv_theta : v.val = theta
      · exact ⟨⟨0, hm_pos⟩, Or.inr (Fin.ext (by simp [preW, hv_theta]))⟩
      · by_cases hv_lo : v.val < theta
        · let k := (v.val - 1) / 2; have he_lt : 1 + k < m := by omega
          have h0' : ¬ (⟨1 + k, he_lt⟩ : Fin m).val = 0 := by simp
          have h1' : (⟨1 + k, he_lt⟩ : Fin m).val - 1 < t0 := by simp; omega
          by_cases hpar : (v.val - 1) % 2 = 0
          · exact ⟨⟨1 + k, he_lt⟩,
              Or.inl (Fin.ext (by simp only [preU, h0', h1', ↓reduceDIte]; omega))⟩
          · exact ⟨⟨1 + k, he_lt⟩,
              Or.inr (Fin.ext (by simp only [preW, h0', h1', ↓reduceDIte]; omega))⟩
        · let k := (v.val - 2) / 2; have he_lt : 1 + k < m := by omega
          have h0' : ¬ (⟨1 + k, he_lt⟩ : Fin m).val = 0 := by simp
          have h1' : ¬ (⟨1 + k, he_lt⟩ : Fin m).val - 1 < t0 := by simp; omega
          by_cases hpar : v.val % 2 = 0
          · exact ⟨⟨1 + k, he_lt⟩,
              Or.inl (Fin.ext (by simp only [preU, h0', h1', ↓reduceDIte]; omega))⟩
          · exact ⟨⟨1 + k, he_lt⟩,
              Or.inr (Fin.ext (by simp only [preW, h0', h1', ↓reduceDIte]; omega))⟩
  let uBar : Fin m → Fin (2 * m) := fun e ↦ relabelUnitEquiv z hcop_zm (preU e)
  let wBar : Fin m → Fin (2 * m) := fun e ↦ relabelUnitEquiv z hcop_zm (preW e)
  have hcov_bar : ∀ u : Fin (2 * m), ∃ e : Fin m, uBar e = u ∨ wBar e = u := fun u ↦ by
    rcases hcov_pre ((relabelUnitEquiv z hcop_zm).symm u) with ⟨e, he | he⟩ <;>
      [exact ⟨e, Or.inl (by simp [uBar, he])⟩; exact ⟨e, Or.inr (by simp [wBar, he])⟩]
  have hu0 : uBar ⟨0, hm_pos⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [uBar, preU])
  have hw0 : wBar ⟨0, hm_pos⟩ = ⟨yBar, hyBar_lt⟩ :=
    Fin.ext (by simp only [wBar, val_relabelUnitEquiv, preW, ↓reduceDIte]; exact hztheta_mod)
  have hdist_bar : ∀ e : Fin m, e.val ≠ 0 → circDist (uBar e) (wBar e) = z := fun e he0 ↦ by
    have hlin : linearDist (preU e) (preW e) = 1 := by
      by_cases h1 : e.val - 1 < t0 <;> simp [preU, preW, he0, h1, linearDist_def]
    rw [circDist_relabelUnitEquiv, circDist_eq_linearDist_of_le (by omega), hlin, mul_one,
      Nat.mod_eq_of_lt (by omega)]; omega
  let b := a / (d - 1); let c := a % (d - 1)
  have habc : a = b * (d - 1) + c := by
    dsimp [b, c]; rw [Nat.mul_comm]; exact (Nat.div_add_mod a (d - 1)).symm
  have hc_lt : c < d - 1 := Nat.mod_lt a (by omega)
  have hb_ge : 1 ≤ b := Nat.div_pos (by omega) (by omega)
  have hc_odd : Odd c := by
    rcases hd_odd with ⟨kd, rfl⟩; rcases ha_odd with ⟨ka, hka⟩
    rw [show 2 * kd + 1 - 1 = 2 * kd by omega] at habc
    have : 2 * ka + 1 = 2 * (b * kd) + c := by linarith [habc]
    exact ⟨ka - b * kd, by omega⟩
  have hc_ge : 1 ≤ c := by rcases hc_odd with ⟨k, hk⟩; omega
  have hb_lt : b < m := div_mod_pred_lt hd_odd hd_gt hm_pos ha_half
  let kOf : Fin m → ℕ := fun e ↦
    if e.val = 0 then 0 else if e.val - 1 < b - 1 then (d - 1) / 2
    else if e.val - 1 = b - 1 then (c - 1) / 2 else 0
  have hk_le : ∀ e : Fin m, 2 * kOf e ≤ d := fun e ↦ by dsimp [kOf]; split_ifs <;> omega
  let uBlk : Fin m → Fin d → Fin (2 * (d * m)) := fun e ↦
    if _h0 : e.val = 0 then blockBU (y := y) hm_pos hd_pos
    else blockAU (y := y) hd_pos hm_pos (kOf e) (hk_le e) (uBar e) (wBar e)
  let wBlk : Fin m → Fin d → Fin (2 * (d * m)) := fun e ↦
    if _h0 : e.val = 0 then blockBW (y := y) hm_pos hd_pos
    else blockAW (y := y) hd_pos hm_pos (kOf e) (hk_le e) (uBar e) (wBar e)
  have hcov_blk : ∀ (e : Fin m) (i : Fin d),
      (∃ j : Fin d, uBlk e j = blockVertex (y := y) hd_pos hm_pos (uBar e) i ∨
        wBlk e j = blockVertex (y := y) hd_pos hm_pos (uBar e) i) ∧
      (∃ j : Fin d, uBlk e j = blockVertex (y := y) hd_pos hm_pos (wBar e) i ∨
        wBlk e j = blockVertex (y := y) hd_pos hm_pos (wBar e) i) := fun e i ↦ by
    by_cases he0 : e.val = 0
    · obtain rfl : e = ⟨0, hm_pos⟩ := Fin.ext he0
      simp only [uBlk, wBlk, ↓reduceDIte, hu0, hw0]; exact blockB_covers hm_pos hd_pos hyBar_lt i
    · simp only [uBlk, wBlk, he0, ↓reduceDIte]
      exact blockA_covers hd_pos hm_pos (kOf e) (hk_le e) (uBar e) (wBar e) i
  rcases assemble_blocks_pm hd_pos hm_pos hcop_dy uBar wBar hcov_bar uBlk wBlk hcov_blk with
    ⟨F, hF_pm, hF_len⟩
  let yCount : Fin m → ℕ := fun e ↦ if e.val = 0 then d else 2 * kOf e
  have hyCount_le : ∀ e : Fin m, yCount e ≤ d := fun e ↦ by
    dsimp [yCount]; split_ifs <;> [exact le_rfl; exact hk_le e]
  have hsum_blk : (∑ e : Fin m,
      (Finset.univ : Finset (Fin d)).val.map fun j ↦ circDist (uBlk e j) (wBlk e j)) =
      ∑ e : Fin m, (Multiset.replicate (yCount e) y + Multiset.replicate (d - yCount e) (d * z)) :=
    Finset.sum_congr rfl fun e _ ↦ by
      by_cases he0 : e.val = 0
      · simp only [uBlk, wBlk, yCount, he0, ↓reduceDIte, ↓reduceIte, Nat.sub_self,
          Multiset.replicate_zero, add_zero]
        exact blockB_lengths hm_pos hd_pos hy_le
      · simp only [uBlk, wBlk, yCount, he0, ↓reduceDIte, ↓reduceIte]
        exact blockA_lengths hd_pos hm_pos hy_le hz_lt.le (kOf e) (hk_le e) (hdist_bar e he0)
  have hy_sum : (∑ e : Fin m, yCount e) = a := by
    have hm_eq : m = (m - 1) + 1 := by omega
    rw [← (Equiv.sum_comp (finCongr hm_eq.symm) yCount), Fin.sum_univ_succ]
    have hg0 : yCount (finCongr hm_eq.symm 0) = d := by simp [yCount]
    have hg_succ : ∀ i : Fin (m - 1), yCount (finCongr hm_eq.symm i.succ) =
        if i.val < b - 1 then (d - 1) else if i.val = b - 1 then c - 1 else 0 := fun i ↦ by
      have hval : (finCongr hm_eq.symm i.succ).val = i.val + 1 := rfl
      have hne : i.val + 1 ≠ 0 := by omega
      simp only [yCount, kOf, hval, hne, ↓reduceIte, Nat.add_sub_cancel]
      rcases hd_odd with ⟨kd, rfl⟩; rcases hc_odd with ⟨kc, hkc⟩; split_ifs <;> omega
    simp_rw [hg_succ]
    rw [hg0, sum_ite_fin_prefix_step (by omega : b - 1 < m - 1) (d - 1)]
    have hcalc : d + ((b - 1) * (d - 1) + (c - 1)) = b * (d - 1) + c := by
      zify [hb_ge, hc_ge, (show 1 ≤ d by omega)]; ring
    rw [hcalc, ← habc]
  refine ⟨F, hF_pm, ?_⟩
  rw [hF_len, hsum_blk, Finset.sum_add_distrib, sum_replicate_finset, sum_replicate_finset,
    hy_sum, sum_complement_fin yCount hyCount_le hy_sum, add_comm]

private theorem exists_pm_two_odd_coprime_of_gcd_gt_one {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_le : y ≤ n) (ha_half : 2 * a ≤ n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n)))
    (hd_gt : 1 < Nat.gcd x (2 * n)) (hcond1 : Even a ∨ Nat.gcd x (2 * n) ≤ a) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  let d := Nat.gcd x (2 * n)
  have hd_pos : 0 < d := by omega
  have hd_odd : Odd d := odd_of_dvd_odd (Nat.gcd_dvd_left x (2 * n)) hx_odd
  have hd_dvd_x : d ∣ x := Nat.gcd_dvd_left x (2 * n)
  have hd_dvd_n : d ∣ n := dvd_half_of_dvd_two_mul_of_odd (Nat.gcd_dvd_right x (2 * n)) hd_odd
  let m := n / d; let z := x / d
  have hn_eq : d * m = n := Nat.mul_div_cancel' hd_dvd_n
  have hx_eq : d * z = x := Nat.mul_div_cancel' hd_dvd_x
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_n) hd_pos
  have hz_ge : 1 ≤ z := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd_x) hd_pos
  have hcop_dy : Nat.Coprime d y := coprime_gcd_left_of_coprime_gcd hcop
  have hcop_zm : Nat.Coprime z (2 * m) := by
    have h2n_div : (2 * n) / d = 2 * m := by
      rw [show 2 * n = d * (2 * m) by nlinarith, Nat.mul_div_right _ hd_pos]
    have hcop_raw : (x / d).Coprime ((2 * n) / d) := Nat.coprime_div_gcd_div_gcd hd_pos
    rwa [h2n_div] at hcop_raw
  have hex_scaled :
      ∃ F : (SimpleGraph.completeGraph (Fin (2 * (d * m)))).Subgraph,
        F.IsPerfectMatching ∧
          edgeLengths F = Multiset.replicate (d * m - a) (d * z) + Multiset.replicate a y := by
    by_cases ha_even : Even a
    · exact exists_pm_two_odd_coprime_even hd_odd hd_gt hm_pos hz_ge (by nlinarith) (by omega)
        hcop_dy hcop_zm ha_even (by omega)
    · have hm_ge : 2 ≤ m := by have := hcond1.resolve_left ha_even; nlinarith
      have hz_lt : z < m := by
        by_contra hzm; have hz_eq_m : z = m := by nlinarith
        rw [hz_eq_m, Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left ⟨2, mul_comm 2 m⟩] at hcop_zm
        omega
      exact exists_pm_two_odd_coprime_odd hd_odd hd_gt hm_ge hz_ge hz_lt hy_odd (by omega)
        hcop_dy hcop_zm (Nat.not_even_iff_odd.mp ha_even) (hcond1.resolve_left ha_even) (by omega)
  rcases hex_scaled with ⟨F, hF_pm, hF_len⟩
  refine ⟨castSubgraph (congrArg (2 * ·) hn_eq) F, (isPerfectMatching_castSubgraph _).mpr hF_pm, ?_⟩
  rw [edgeLengths_castSubgraph, hF_len, hn_eq, hx_eq]

private theorem exists_pm_two_odd_coprime_of_le {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y) (hxy : x ≠ y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_ge : 1 ≤ y) (hy_le : y ≤ n)
    (ha_ge : 1 ≤ a) (ha_lt : a < n) (ha_half : 2 * a ≤ n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n)))
    (hcond1 : Even a ∨ Nat.gcd x (2 * n) ≤ a)
    (hcond2 : Even (n - a) ∨ Nat.gcd y (2 * n) ≤ n - a) :
    ∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y := by
  have hd_pos : 0 < Nat.gcd x (2 * n) := Nat.gcd_pos_of_pos_left (2 * n) (by omega)
  by_cases hd1 : Nat.gcd x (2 * n) = 1
  · exact exists_pm_two_odd_coprime_of_coprime hx_odd hy_odd hxy hx_ge hx_le hy_ge hy_le
      ha_ge ha_lt ha_half (Nat.coprime_iff_gcd_eq_one.mpr hd1) hcond2
  · exact exists_pm_two_odd_coprime_of_gcd_gt_one hx_odd hy_odd hx_ge hx_le hy_le
      ha_half hcop (by omega) hcond1

/-! ### 5. Main Theorem 3.9, Boundary Witnesses, and Example 3.10 -/

/-- Theorem 3.9 (`\label{thm:x odd}`): Let $n, x, y, a$ be positive integers with $x, y$ odd,
$x \ne y$, $1 \le x, y \le n$, $1 \le a < n$, and $\gcd(d_x, d_y) = 1$ where
$d_x = \gcd(x, 2n)$ and $d_y = \gcd(y, 2n)$. There exists a perfect matching $F$ of $K_{2n}$ with
$\ell(F) = \{x^{n-a}, y^a\}$ if and only if:
(1) $a$ is even or $a \ge d_x$, and
(2) $n - a$ is even or $n - a \ge d_y$. -/
theorem exists_perfectMatching_two_odd_coprime {n x y a : ℕ}
    (hx_odd : Odd x) (hy_odd : Odd y) (hxy : x ≠ y)
    (hx_ge : 1 ≤ x) (hx_le : x ≤ n) (hy_ge : 1 ≤ y) (hy_le : y ≤ n)
    (ha_ge : 1 ≤ a) (ha_lt : a < n)
    (hcop : Nat.Coprime (Nat.gcd x (2 * n)) (Nat.gcd y (2 * n))) :
    (∃ F : (SimpleGraph.completeGraph (Fin (2 * n))).Subgraph,
      F.IsPerfectMatching ∧
        edgeLengths F = Multiset.replicate (n - a) x + Multiset.replicate a y) ↔
      (Even a ∨ Nat.gcd x (2 * n) ≤ a) ∧
        (Even (n - a) ∨ Nat.gcd y (2 * n) ≤ n - a) := by
  refine ⟨exists_perfectMatching_two_odd_coprime_mp hx_odd hy_odd hx_ge hx_le hy_ge hy_le
    ha_lt.le hcop, ?_⟩
  rintro ⟨hcond1, hcond2⟩
  by_cases ha_half : 2 * a ≤ n
  · exact exists_pm_two_odd_coprime_of_le hx_odd hy_odd hxy hx_ge hx_le hy_ge hy_le
      ha_ge ha_lt ha_half hcop hcond1 hcond2
  · have hsub : n - (n - a) = a := by omega
    rcases exists_pm_two_odd_coprime_of_le hy_odd hx_odd hxy.symm hy_ge hy_le hx_ge hx_le
        (by omega) (by omega) (by omega) hcop.symm hcond2 (by rwa [hsub]) with
      ⟨F, hF_pm, hF_len⟩
    refine ⟨F, hF_pm, ?_⟩; rw [hsub, add_comm] at hF_len; exact hF_len

/-! #### Boundary Witness for $n = 9, x = 3, y = 5, a = 3$ ($\bar{y} \equiv -y \pmod{2m}$) -/

/-- Explicit perfect matching of $K_{18}$ for $n = 9, x = 3, y = 5, a = 3$ ($\bar{y} = 1 \equiv -y$
$\pmod{6}$), using the shifted matching $B' = \{\{3, 8\}, \{13, 0\}, \{5, 10\}\}$ for $\{0, 1\}$
together with $A_0(\{2, 3\})$ and $A_0(\{4, 5\})$. -/
def oddCoprimeK18Witness : (SimpleGraph.completeGraph (Fin 18)).Subgraph :=
  subgraphOfDisjointPairs (![3, 13, 5, 6, 11, 16, 12, 17, 4] : Fin 9 → Fin 18)
    ![8, 0, 10, 9, 14, 1, 15, 2, 7] (by decide)

/-- `oddCoprimeK18Witness` is a perfect matching of $K_{18}$ realizing $\{3^6, 5^3\}$. -/
theorem oddCoprimeK18Witness_spec :
    oddCoprimeK18Witness.IsPerfectMatching ∧
      edgeLengths oddCoprimeK18Witness = Multiset.replicate 6 3 + Multiset.replicate 3 5 := by
  refine ⟨isPerfectMatching_subgraphOfDisjointPairs (n := 9) _ _ _ rfl, ?_⟩
  rw [oddCoprimeK18Witness, edgeLengths_subgraphOfDisjointPairs]
  simp only [circDist_def, linearDist_def]; decide

/-- For $n = 9, x = 3, y = 5, a = 3$, the unshifted matching
$B_{\mathrm{naive}} = \{\{2iy, (2i+1)y\} \bmod 18 : i \in [0, 2]\}$ shares vertices
(specifically vertex $2$) with the $A_0$ block for $\{4, 5\}$. -/
theorem oddCoprimeK18_naiveB_overlap :
    let naiveB : Fin 3 → Fin 18 × Fin 18 := fun i ↦
      (⟨(2 * i.val * 5) % 18, Nat.mod_lt _ (by omega)⟩,
        ⟨((2 * i.val + 1) * 5) % 18, Nat.mod_lt _ (by omega)⟩)
    let blockA0 : Fin 3 → Fin 18 × Fin 18 := fun i ↦
      (⟨(3 * 4 + i.val * 5) % 18, Nat.mod_lt _ (by omega)⟩,
        ⟨(3 * 5 + i.val * 5) % 18, Nat.mod_lt _ (by omega)⟩)
    (∃ i : Fin 3, (naiveB i).1 = 2 ∨ (naiveB i).2 = 2) ∧
      (∃ j : Fin 3, (blockA0 j).1 = 2 ∨ (blockA0 j).2 = 2) := by decide

/-! #### Explicit Example 3.10 on $K_{28}$ and $K_{84}$ -/

/-- The auxiliary perfect matching $\bar{F}$ of $K_{28}$ in Example 3.10 ($m = 14, z = 5,$
$\bar{y} = 7, \vartheta = 7$) realizing $\{7, 5^{13}\}$. -/
def oddCoprimeExampleBarF : (SimpleGraph.completeGraph (Fin 28)).Subgraph :=
  subgraphOfDisjointPairs (![0, 5, 15, 25, 12, 22, 4, 14, 24, 6, 16, 26, 8, 18] : Fin 14 → Fin 28)
    ![7, 10, 20, 2, 17, 27, 9, 19, 1, 11, 21, 3, 13, 23] (by decide)

/-- Explicit edge set of `oddCoprimeExampleBarF`. -/
theorem edgeSet_oddCoprimeExampleBarF :
    oddCoprimeExampleBarF.edgeSet =
      {s(0, 7), s(5, 10), s(15, 20), s(25, 2), s(12, 17), s(22, 27), s(4, 9), s(14, 19),
        s(24, 1), s(6, 11), s(16, 21), s(26, 3), s(8, 13), s(18, 23)} := by
  ext e; simp only [oddCoprimeExampleBarF, edgeSet_subgraphOfDisjointPairs, Set.mem_range,
    Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  simp [eq_comm]

/-- `oddCoprimeExampleBarF` is a perfect matching of $K_{28}$. -/
theorem isPerfectMatching_oddCoprimeExampleBarF : oddCoprimeExampleBarF.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 14) _ _ _ rfl

/-- The circular edge-length multiset of `oddCoprimeExampleBarF` is $\{7, 5^{13}\}$. -/
theorem edgeLengths_oddCoprimeExampleBarF :
    edgeLengths oddCoprimeExampleBarF = {7} + Multiset.replicate 13 5 := by
  rw [oddCoprimeExampleBarF, edgeLengths_subgraphOfDisjointPairs]
  simp only [circDist_def, linearDist_def]; decide

/-- Combined specification for $\bar{F}$ on $K_{28}$ in Example 3.10. -/
theorem oddCoprimeExampleBarF_spec :
    oddCoprimeExampleBarF.IsPerfectMatching ∧
      edgeLengths oddCoprimeExampleBarF = {7} + Multiset.replicate 13 5 :=
  ⟨isPerfectMatching_oddCoprimeExampleBarF, edgeLengths_oddCoprimeExampleBarF⟩

private def exampleK84LeftList : List (Fin 84) :=
  [0, 70, 56, 15, 30, 1, 45, 60, 31, 75, 6, 61, 36, 51, 22, 66, 81, 52, 12, 27, 82,
   42, 57, 28, 72, 23, 58, 18, 53, 4, 48, 83, 34, 78, 29, 64, 24, 59, 10, 54, 5, 40]

private def exampleK84RightList : List (Fin 84) :=
  [35, 21, 7, 50, 65, 16, 80, 11, 46, 26, 41, 76, 71, 2, 37, 17, 32, 67, 47, 62, 13,
   77, 8, 43, 3, 38, 73, 33, 68, 19, 63, 14, 49, 9, 44, 79, 39, 74, 25, 69, 20, 55]

private def exampleK84Left : Fin 42 → Fin 84 :=
  fun i ↦ exampleK84LeftList[i.val]'(by change i.val < 42; exact i.isLt)

private def exampleK84Right : Fin 42 → Fin 84 :=
  fun i ↦ exampleK84RightList[i.val]'(by change i.val < 42; exact i.isLt)

private theorem exampleK84_nodup : (exampleK84LeftList ++ exampleK84RightList).Nodup := by decide

private theorem exampleK84_inj : Function.Injective (Sum.elim exampleK84Left exampleK84Right) := by
  let f : Fin 84 → Fin 84 := fun i ↦
    if h : i.val < 42 then exampleK84Left ⟨i.val, h⟩ else exampleK84Right ⟨i.val - 42, by omega⟩
  have hofFn : List.ofFn f = exampleK84LeftList ++ exampleK84RightList :=
    List.ext_getElem rfl fun i _ _ ↦ by
      simp only [List.getElem_ofFn, f]; split_ifs with hi
      · rw [List.getElem_append_left (by change i < 42; exact hi)]; rfl
      · rw [List.getElem_append_right (by change 42 ≤ i; omega)]; rfl
  have hf_inj : Function.Injective f := (List.nodup_ofFn).mp (hofFn ▸ exampleK84_nodup)
  let toFin : Fin 42 ⊕ Fin 42 → Fin 84
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨42 + j.val, by omega⟩
  have htoFin : Function.Injective toFin := by
    rintro (a | a) (b | b) h <;> have hv := congrArg Fin.val h <;> simp only [toFin] at hv <;>
      [exact congrArg Sum.inl (Fin.ext hv); omega; omega;
        exact congrArg Sum.inr (Fin.ext (by omega))]
  have hcomp : ∀ x, f (toFin x) = Sum.elim exampleK84Left exampleK84Right x := by
    rintro (i | j) <;> [simp [f, toFin, i.isLt]; simp [f, toFin]]
  intro a b hab; exact htoFin (hf_inj (by rw [hcomp, hcomp, hab]))

/-- The perfect matching $F = B \cup A_2^1 \cup \dots \cup A_2^7 \cup A_0^1 \cup \dots \cup A_0^6$
of $K_{84}$ in Example 3.10 ($n = 42, x = 15, y = 35, a = 17$) realizing $\{15^{25}, 35^{17}\}$. -/
def oddCoprimeExampleK84 : (SimpleGraph.completeGraph (Fin 84)).Subgraph :=
  subgraphOfDisjointPairs exampleK84Left exampleK84Right exampleK84_inj

/-- `oddCoprimeExampleK84` is a perfect matching of $K_{84}$. -/
theorem isPerfectMatching_oddCoprimeExampleK84 : oddCoprimeExampleK84.IsPerfectMatching :=
  isPerfectMatching_subgraphOfDisjointPairs (n := 42) _ _ _ (Fintype.card_fin 42)

/-- The circular edge-length multiset of `oddCoprimeExampleK84` is $\{15^{25}, 35^{17}\}$. -/
theorem edgeLengths_oddCoprimeExampleK84 :
    edgeLengths oddCoprimeExampleK84 = Multiset.replicate 25 15 + Multiset.replicate 17 35 := by
  rw [oddCoprimeExampleK84, edgeLengths_subgraphOfDisjointPairs]
  simp only [circDist_def, linearDist_def]; decide

/-- Combined specification for the $K_{84}$ perfect matching in Example 3.10 realizing
$\{15^{25}, 35^{17}\}$. -/
theorem oddCoprimeExampleK84_spec :
    oddCoprimeExampleK84.IsPerfectMatching ∧
      edgeLengths oddCoprimeExampleK84 = Multiset.replicate 25 15 + Multiset.replicate 17 35 :=
  ⟨isPerfectMatching_oddCoprimeExampleK84, edgeLengths_oddCoprimeExampleK84⟩

end Papers.arxiv_2308_16553
