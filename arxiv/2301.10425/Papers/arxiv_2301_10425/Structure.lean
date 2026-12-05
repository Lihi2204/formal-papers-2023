module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi V, M S Sunitha, "k-Power Graphs of
   Finite Groups", arXiv:2301.10425 (v1), https://arxiv.org/abs/2301.10425v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.KonigRay
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2301_10425.Basic

import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Clique Number, Chromatic Number, Star Graphs, Empty Graphs, and Forests for $k$-Power Graphs

This module formalizes the second half of Section 2 of Swathi V V and M S Sunitha,
*"k-Power Graphs of Finite Groups"* (`arXiv:2301.10425v1`), under standard Lean axioms:

1. **Clique number**: every $k$-power graph `kPowerGraph G k` of a monoid is $K_4$-free
   (`cliqueFree_kPowerGraph_four`), so for finite groups its clique number is at most $3$
   (`cliqueNum_kPowerGraph_le_three`), with equality `= 3` characterized by the existence of an
   element of order $m > 3$ dividing $k^3 - 1$ and not dividing $k - 1$
   (`cliqueNum_kPowerGraph_eq_three_iff`).
2. **Chromatic number and perfection**: every finite $k$-power graph is $3$-colorable
   (`colorable_kPowerGraph_three`, `chromaticNumber_kPowerGraph_le_three`), while `cyclicKPowerGraph
   31 2` is isomorphic to the disjoint union of an isolated vertex and six $5$-cycles
   (`cyclicKPowerGraph31TwoIso`), has clique number $2$ (`cliqueNum_cyclicKPowerGraph_31_2`) and
   chromatic number $3$ (`chromaticNumber_cyclicKPowerGraph_31_2`), and is therefore not
   Berge-perfect (`not_isPerfect_cyclicKPowerGraph_31_2`).
3. **Star $k$-power graphs**: a complete classification of finite groups whose $k$-power graph is a
   star graph (`isStar_kPowerGraph_iff` and its specialization
   `isStar_kPowerGraph_iff_of_le_natCard` for $k \le |G|$), reducing via Burnside's
   unique-involution $p$-group theorem to groups of exponent dividing $k$, $\mathbb{Z}_4$
   ($k \equiv 2 \pmod 4$), and $Q_8$ ($k \equiv 2 \pmod 4$).
4. **Empty and acyclic $k$-power graphs**: exact characterizations of when `kPowerGraph G k = ⊥`
   (`kPowerGraph_eq_bot_iff`) and when `kPowerGraph G k` is a forest (`isAcyclic_kPowerGraph_iff`).
5. **Intended-domain witnesses**: simultaneous non-degenerate benchmarks on
   `Multiplicative (ZMod 7)` at $k = 2$, `QuaternionGroup 2` at $k = 2, 6$, and the Klein
   four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` at $k = 3$
   (`kPowerGraph_kleinFour_three_eq_bot`, `kPowerGraph_kleinFour_three_witness`).

## Main declarations

- `Papers.arxiv_2301_10425.cliqueFree_kPowerGraph_four`
- `Papers.arxiv_2301_10425.cliqueNum_kPowerGraph_le_three`
- `Papers.arxiv_2301_10425.cliqueNum_kPowerGraph_eq_three_iff_of_one_le`
- `Papers.arxiv_2301_10425.cliqueNum_kPowerGraph_eq_three_iff`
- `Papers.arxiv_2301_10425.colorable_kPowerGraph_three`
- `Papers.arxiv_2301_10425.chromaticNumber_kPowerGraph_le_three`
- `Papers.arxiv_2301_10425.cliqueNum_cyclicKPowerGraph_31_2`
- `Papers.arxiv_2301_10425.chromaticNumber_cyclicKPowerGraph_31_2`
- `Papers.arxiv_2301_10425.not_isPerfect_cyclicKPowerGraph_31_2`
- `Papers.arxiv_2301_10425.cyclicKPowerGraph31TwoIso`
- `Papers.arxiv_2301_10425.kPowerGraph_quaternion_two_eq_starGraph`
- `Papers.arxiv_2301_10425.isStar_kPowerGraph_iff`
- `Papers.arxiv_2301_10425.isStar_kPowerGraph_iff_of_le_natCard`
- `Papers.arxiv_2301_10425.kPowerGraph_eq_bot_iff`
- `Papers.arxiv_2301_10425.isAcyclic_kPowerGraph_iff`
- `Papers.arxiv_2301_10425.kPowerGraph_structure_benchmark`
- `Papers.arxiv_2301_10425.kPowerGraph_kleinFour_three_eq_bot`
- `Papers.arxiv_2301_10425.kPowerGraph_kleinFour_three_witness`

## Source correspondence

- `main.tex`:
  - Section 2, Theorem 5 (`lines 356–372`): `cliqueFree_kPowerGraph_four`,
    `cliqueNum_kPowerGraph_le_three`, `cliqueNum_kPowerGraph_eq_three_iff_of_one_le`,
    `cliqueNum_kPowerGraph_eq_three_iff`.
  - Section 2, Theorem 6 (`lines 376–381`): `colorable_kPowerGraph_three`,
    `chromaticNumber_kPowerGraph_le_three`.
  - Section 2, Remark 1 (`lines 386–388`): `cliqueNum_cyclicKPowerGraph_31_2`,
    `chromaticNumber_cyclicKPowerGraph_31_2`, `not_isPerfect_cyclicKPowerGraph_31_2`,
    `cyclicKPowerGraph31TwoIso`.
  - Section 2, Theorem 7 (`lines 392–408`): `kPowerGraph_quaternion_two_eq_starGraph`,
    `isStar_kPowerGraph_iff`, `isStar_kPowerGraph_iff_of_le_natCard`.
  - Section 2, Theorem 8 (`lines 410–412`): `kPowerGraph_eq_bot_iff`,
    `kPowerGraph_kleinFour_three_eq_bot`, `kPowerGraph_kleinFour_three_witness`.
  - Section 2, Theorem 9 (`lines 414–421`): `isAcyclic_kPowerGraph_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_10425

open Finset

/-! ### Clique Number of $k$-Power Graphs -/

section CliqueNumber

/-- No $k$-power graph of a monoid contains a clique of size `4`. -/
theorem cliqueFree_kPowerGraph_four (G : Type*) [Monoid G] (k : ℕ) :
    (kPowerGraph G k).CliqueFree 4 := by
  intro s hs
  let f : Fin 4 → s := (Finset.equivFinOfCardEq hs.card_eq).symm
  have hinj : Function.Injective (fun i : Fin 4 ↦ (f i).1) :=
    Subtype.val_injective.comp (Finset.equivFinOfCardEq hs.card_eq).symm.injective
  have hadj : ∀ i j : Fin 4, i ≠ j → (kPowerGraph G k).Adj (f i).1 (f j).1 :=
    fun i j hij ↦ hs.isClique (f i).2 (f j).2 (hinj.ne hij)
  rcases (hadj 0 1 (by decide)).2 with h01 | h10
  · have h20 : (f 2).1 ^ k = (f 0).1 :=
      (hadj 0 2 (by decide)).2.resolve_left fun h ↦ hinj.ne (by decide) (h01.symm.trans h)
    have h30 : (f 3).1 ^ k = (f 0).1 :=
      (hadj 0 3 (by decide)).2.resolve_left fun h ↦ hinj.ne (by decide) (h01.symm.trans h)
    rcases (hadj 2 3 (by decide)).2 with h | h
    · exact hinj.ne (by decide) (h20.symm.trans h)
    · exact hinj.ne (by decide) (h30.symm.trans h)
  · have h21 : (f 2).1 ^ k = (f 1).1 :=
      (hadj 1 2 (by decide)).2.resolve_left fun h ↦ hinj.ne (by decide) (h10.symm.trans h)
    have h31 : (f 3).1 ^ k = (f 1).1 :=
      (hadj 1 3 (by decide)).2.resolve_left fun h ↦ hinj.ne (by decide) (h10.symm.trans h)
    rcases (hadj 2 3 (by decide)).2 with h | h
    · exact hinj.ne (by decide) (h21.symm.trans h)
    · exact hinj.ne (by decide) (h31.symm.trans h)

/-- The clique number of the $k$-power graph of any monoid is at most `3`. -/
theorem cliqueNum_kPowerGraph_le_three (G : Type*) [Monoid G] (k : ℕ) :
    (kPowerGraph G k).cliqueNum ≤ 3 := by
  by_contra! h
  obtain ⟨s, hs⟩ := (kPowerGraph G k).exists_isNClique_cliqueNum
  exact hs.not_cliqueFree ((cliqueFree_kPowerGraph_four G k).mono h)

private lemma three_lt_of_dvd_cube_sub_one_not_dvd_sub_one {m k : ℕ} (hk : 1 ≤ k)
    (h3 : m ∣ k ^ 3 - 1) (h1 : ¬ m ∣ k - 1) : 3 < m := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hk1 : k = 1 := by
      have h0 : k ^ 3 - 1 = 0 := zero_dvd_iff.mp h3
      have hle : k ^ 3 ≤ 1 := Nat.sub_eq_zero_iff_le.mp h0
      by_contra hne
      have hk_gt : 1 < k := by omega
      have hpow : 1 < k ^ 3 := Nat.one_lt_pow (by decide : 3 ≠ 0) hk_gt
      omega
    exact h1 (by simp [hk1])
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact h1 (one_dvd _)
  have hm2 : m ≠ 2 := by
    rintro rfl
    apply h1
    have h0 : ((k ^ 3 - 1 : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr h3
    have hge1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one] at h0
    have hk_mod : (k : ZMod 2) = 1 :=
      (by decide : ∀ a : ZMod 2, a ^ 3 = 1 → a = 1) _ (sub_eq_zero.mp h0)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, hk_mod, sub_self]
  have hm3 : m ≠ 3 := by
    rintro rfl
    apply h1
    have h0 : ((k ^ 3 - 1 : ℕ) : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ 3).mpr h3
    have hge1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    rw [Nat.cast_sub hge1, Nat.cast_pow, Nat.cast_one] at h0
    have hk_mod : (k : ZMod 3) = 1 :=
      (by decide : ∀ a : ZMod 3, a ^ 3 = 1 → a = 1) _ (sub_eq_zero.mp h0)
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, hk_mod, sub_self]
  omega

private lemma dvd_sub_one_of_dvd_cube_sub_one_of_dvd_sq_sub_one {m k : ℕ} (hk : 1 ≤ k)
    (h3 : m ∣ k ^ 3 - 1) (h2 : m ∣ k ^ 2 - 1) : m ∣ k - 1 := by
  have hge2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
  have hge3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
  have hz3 : (m : ℤ) ∣ (k : ℤ) ^ 3 - 1 := by exact_mod_cast h3
  have hz2 : (m : ℤ) ∣ (k : ℤ) ^ 2 - 1 := by exact_mod_cast h2
  have hz1 : (m : ℤ) ∣ (k : ℤ) - 1 := by
    have heq : (k : ℤ) - 1 = ((k : ℤ) ^ 3 - 1) - (k : ℤ) * ((k : ℤ) ^ 2 - 1) := by ring
    rw [heq]
    exact dvd_sub hz3 (dvd_mul_of_dvd_right hz2 _)
  exact_mod_cast hz1

/-- Characterization of when `kPowerGraph G k` achieves clique number `3` for `1 ≤ k`. -/
theorem cliqueNum_kPowerGraph_eq_three_iff_of_one_le {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : 1 ≤ k) :
    (kPowerGraph G k).cliqueNum = 3 ↔
      ∃ x : G, 3 < orderOf x ∧ orderOf x ∣ k ^ 3 - 1 ∧ ¬ orderOf x ∣ k - 1 := by
  constructor
  · intro hclique
    obtain ⟨s, hs⟩ := (kPowerGraph G k).exists_isNClique_cliqueNum
    rw [hclique] at hs
    let f : Fin 3 → s := (Finset.equivFinOfCardEq hs.card_eq).symm
    let a : G := (f 0).1
    let b : G := (f 1).1
    let c : G := (f 2).1
    have hinj : Function.Injective (fun i : Fin 3 ↦ (f i).1) :=
      Subtype.val_injective.comp (Finset.equivFinOfCardEq hs.card_eq).symm.injective
    have hab : a ≠ b := hinj.ne (by decide)
    have hbc : b ≠ c := hinj.ne (by decide)
    have hac : a ≠ c := hinj.ne (by decide)
    have hadj_ab : (kPowerGraph G k).Adj a b := hs.isClique (f 0).2 (f 1).2 hab
    have hadj_bc : (kPowerGraph G k).Adj b c := hs.isClique (f 1).2 (f 2).2 hbc
    have hadj_ac : (kPowerGraph G k).Adj a c := hs.isClique (f 0).2 (f 2).2 hac
    have hge1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    have ha_cycle : a ^ (k ^ 3) = a ∧ a ^ k ≠ a := by
      rcases hadj_ab.2 with hak | hbk
      · have hck : c ^ k = a := hadj_ac.2.resolve_left (fun h ↦ hbc (hak.symm.trans h))
        have hbk' : b ^ k = c := hadj_bc.2.resolve_right (fun h ↦ hab (h.symm.trans hck).symm)
        refine ⟨?_, fun h ↦ hab (hak.symm.trans h).symm⟩
        rw [show k ^ 3 = k * k * k by ring, pow_mul, pow_mul, hak, hbk', hck]
      · have hck : c ^ k = b := hadj_bc.2.resolve_left (fun h ↦ hac (hbk.symm.trans h))
        have hak' : a ^ k = c := hadj_ac.2.resolve_right (fun h ↦ hab (h.symm.trans hck))
        refine ⟨?_, fun h ↦ hac (hak'.symm.trans h).symm⟩
        rw [show k ^ 3 = k * k * k by ring, pow_mul, pow_mul, hak', hck, hbk]
    have hd3 : orderOf a ∣ k ^ 3 - 1 := (pow_eq_self_iff_orderOf_dvd_sub_one hge1).mp ha_cycle.1
    have hnd1 : ¬ orderOf a ∣ k - 1 :=
      fun h ↦ ha_cycle.2 ((pow_eq_self_iff_orderOf_dvd_sub_one hk).mpr h)
    exact ⟨a, three_lt_of_dvd_cube_sub_one_not_dvd_sub_one hk hd3 hnd1, hd3, hnd1⟩
  · rintro ⟨x, -, hd3, hnd1⟩
    have hge1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k hk
    have hxk3 : x ^ (k ^ 3) = x := (pow_eq_self_iff_orderOf_dvd_sub_one hge1).mpr hd3
    have hxk_ne_x : x ^ k ≠ x :=
      fun h ↦ hnd1 ((pow_eq_self_iff_orderOf_dvd_sub_one hk).mp h)
    have hxk2_ne_x : x ^ (k ^ 2) ≠ x := by
      intro h
      have hge2 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k hk
      have hd2 : orderOf x ∣ k ^ 2 - 1 := (pow_eq_self_iff_orderOf_dvd_sub_one hge2).mp h
      exact hnd1 (dvd_sub_one_of_dvd_cube_sub_one_of_dvd_sq_sub_one hk hd3 hd2)
    have hxk_ne_xk2 : x ^ k ≠ x ^ (k ^ 2) := by
      intro h
      apply hxk2_ne_x
      calc
        x ^ (k ^ 2) = (x ^ k) ^ k := by rw [← pow_mul, mul_comm, sq]
        _ = (x ^ (k ^ 2)) ^ k := by rw [h]
        _ = x ^ (k ^ 3) := by rw [← pow_mul, ← pow_succ]
        _ = x := hxk3
    classical
    let s : Finset G := {x, x ^ k, x ^ (k ^ 2)}
    have hs_clique : (kPowerGraph G k).IsClique (s : Set G) := by
      intro u hu v hv huv
      simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact (huv rfl).elim
      · exact ⟨huv, .inl rfl⟩
      · exact ⟨huv, .inr (by rw [← pow_mul, ← pow_succ, hxk3])⟩
      · exact ⟨huv, .inr rfl⟩
      · exact (huv rfl).elim
      · exact ⟨huv, .inl (by rw [← pow_mul, ← sq])⟩
      · exact ⟨huv, .inl (by rw [← pow_mul, ← pow_succ, hxk3])⟩
      · exact ⟨huv, .inr (by rw [← pow_mul, ← sq])⟩
      · exact (huv rfl).elim
    have hs_card : s.card = 3 := by
      dsimp only [s]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [hxk_ne_xk2]
      · simp [hxk_ne_x.symm, hxk2_ne_x.symm]
    have hle : 3 ≤ (kPowerGraph G k).cliqueNum := by
      simpa [hs_card] using hs_clique.card_le_cliqueNum
    exact le_antisymm (cliqueNum_kPowerGraph_le_three G k) hle

/-- **Clique number `= 3` characterization**: for a finite group `G` and `2 ≤ k`, the clique
number of `kPowerGraph G k` equals `3` if and only if `G` contains an element of order `m > 3`
satisfying `m ∣ k ^ 3 - 1` and `¬ m ∣ k - 1`. -/
theorem cliqueNum_kPowerGraph_eq_three_iff {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : 2 ≤ k) :
    (kPowerGraph G k).cliqueNum = 3 ↔
      ∃ x : G, 3 < orderOf x ∧ orderOf x ∣ k ^ 3 - 1 ∧ ¬ orderOf x ∣ k - 1 :=
  cliqueNum_kPowerGraph_eq_three_iff_of_one_le (Nat.le_of_succ_le hk)

end CliqueNumber

/-! ### Chromatic Number of $k$-Power Graphs and Non-Perfection of `cyclicKPowerGraph 31 2` -/

section ChromaticNumber

private def InCycle {V : Type*} (f : V → V) (x : V) : Prop :=
  ∃ m : ℕ, 0 < m ∧ f^[m] x = x

private lemma inCycle_iterate_mul {V : Type*} {f : V → V} {x : V} {p : ℕ}
    (hp : f^[p] x = x) : ∀ k : ℕ, f^[k * p] x = x
  | 0 => by simp
  | k + 1 => by rw [Nat.add_mul, one_mul, Function.iterate_add_apply, hp, inCycle_iterate_mul hp k]

private lemma exists_inCycle_iterate {V : Type*} [Finite V] (f : V → V) (x : V) :
    ∃ d : ℕ, InCycle f (f^[d] x) := by
  have hninj : ¬ Function.Injective (fun n : ℕ ↦ f^[n] x) :=
    not_injective_infinite_finite _
  dsimp only [Function.Injective] at hninj
  push Not at hninj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hninj
  rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hlt
  · refine ⟨a, b - a, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab_eq]
  · refine ⟨b, a - b, Nat.sub_pos_of_lt hlt, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hab_eq.symm]

private noncomputable def distToCycle {V : Type*} [Finite V] (f : V → V) (x : V) : ℕ := by
  classical
  exact Nat.find (exists_inCycle_iterate f x)

private lemma inCycle_iterate_distToCycle {V : Type*} [Finite V] (f : V → V) (x : V) :
    InCycle f (f^[distToCycle f x] x) := by
  classical
  exact Nat.find_spec (exists_inCycle_iterate f x)

private lemma distToCycle_eq_zero_iff {V : Type*} [Finite V] {f : V → V} {x : V} :
    distToCycle f x = 0 ↔ InCycle f x := by
  classical
  constructor
  · intro h
    have hs := inCycle_iterate_distToCycle f x
    rwa [h, Function.iterate_zero_apply] at hs
  · intro hx
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (exists_inCycle_iterate f x) hx)

private lemma distToCycle_succ {V : Type*} [Finite V] {f : V → V} {x : V}
    (hx : ¬ InCycle f x) : distToCycle f x = distToCycle f (f x) + 1 := by
  classical
  refine le_antisymm ?_ ?_
  · refine Nat.find_min' (exists_inCycle_iterate f x) ?_
    rw [Function.iterate_succ_apply]
    exact inCycle_iterate_distToCycle f (f x)
  · have hne0 : distToCycle f x ≠ 0 := fun h ↦ hx (distToCycle_eq_zero_iff.mp h)
    have hle : distToCycle f (f x) ≤ distToCycle f x - 1 := by
      refine Nat.find_min' (exists_inCycle_iterate f (f x)) ?_
      rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)]
      exact inCycle_iterate_distToCycle f x
    omega

private lemma inCycle_map {V : Type*} {f : V → V} {x : V} (hx : InCycle f x) :
    InCycle f (f x) := by
  obtain ⟨m, hm, hfix⟩ := hx
  exact ⟨m, hm, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hfix]⟩

private def cycleSetoid {V : Type*} (f : V → V) : Setoid {x : V // InCycle f x} where
  r a b := ∃ n : ℕ, f^[n] a.1 = b.1
  iseqv :=
    { refl := fun _ ↦ ⟨0, rfl⟩
      symm := by
        rintro ⟨a, ha⟩ ⟨b, -⟩ ⟨n, rfl⟩
        obtain ⟨p, hp, hpa⟩ := ha
        have hle : n ≤ n * p := Nat.le_mul_of_pos_right n hp
        refine ⟨n * p - n, ?_⟩
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
        exact inCycle_iterate_mul hpa n
      trans := by
        rintro a b c ⟨n, h1⟩ ⟨m, h2⟩
        exact ⟨m + n, by rw [Function.iterate_add_apply, h1, h2]⟩ }

private lemma cycleRel_out {V : Type*} (f : V → V) (y : {x : V // InCycle f x}) :
    ∃ n : ℕ, f^[n] (Quotient.out (Quotient.mk (cycleSetoid f) y)).1 = y.1 :=
  Quotient.exact (Quotient.out_eq (Quotient.mk (cycleSetoid f) y))

private noncomputable def cyclePeriod {V : Type*} (f : V → V) (r : {x : V // InCycle f x}) : ℕ :=
  @Nat.find _ (Classical.decPred _) r.2

private lemma cyclePeriod_pos {V : Type*} (f : V → V) (r : {x : V // InCycle f x}) :
    0 < cyclePeriod f r := (@Nat.find_spec _ (Classical.decPred _) r.2).1

private lemma iterate_cyclePeriod {V : Type*} (f : V → V) (r : {x : V // InCycle f x}) :
    f^[cyclePeriod f r] r.1 = r.1 := (@Nat.find_spec _ (Classical.decPred _) r.2).2

private lemma cyclePeriod_minimal {V : Type*} (f : V → V) (r : {x : V // InCycle f x})
    {j : ℕ} (hj0 : 0 < j) (hjl : j < cyclePeriod f r) : f^[j] r.1 ≠ r.1 :=
  fun heq ↦ @Nat.find_min _ (Classical.decPred _) r.2 j hjl ⟨hj0, heq⟩

private lemma iterate_mod_cyclePeriod {V : Type*} (f : V → V) (r : {x : V // InCycle f x})
    (n : ℕ) : f^[n % cyclePeriod f r] r.1 = f^[n] r.1 := by
  have hdiv := Nat.div_add_mod n (cyclePeriod f r)
  conv_rhs => rw [← hdiv, add_comm, Function.iterate_add_apply, mul_comm,
    inCycle_iterate_mul (iterate_cyclePeriod f r)]

private noncomputable def cycleIdx {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) : ℕ := @Nat.find _ (Classical.decPred _) hry

private lemma cycleIdx_le {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) {n : ℕ} (hn : f^[n] r.1 = y.1) :
    cycleIdx f r y hry ≤ n := @Nat.find_min' _ (Classical.decPred _) hry n hn

private lemma cycleIdx_lt_min {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) {j : ℕ} (hj : j < cycleIdx f r y hry) :
    f^[j] r.1 ≠ y.1 := @Nat.find_min _ (Classical.decPred _) hry j hj

private lemma cycleIdx_lt {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) : cycleIdx f r y hry < cyclePeriod f r := by
  rcases hry with ⟨n, hn⟩
  have hlt : n % cyclePeriod f r < cyclePeriod f r := Nat.mod_lt n (cyclePeriod_pos f r)
  exact Nat.lt_of_le_of_lt
    (cycleIdx_le f r y ⟨n, hn⟩ ((iterate_mod_cyclePeriod f r n).trans hn)) hlt

private lemma iterate_cycleIdx {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) : f^[cycleIdx f r y hry] r.1 = y.1 :=
  @Nat.find_spec _ (Classical.decPred _) hry

private lemma cycleIdx_succ {V : Type*} (f : V → V) (r y : {x : V // InCycle f x})
    (hry : ∃ n : ℕ, f^[n] r.1 = y.1) (hry' : ∃ n : ℕ, f^[n] r.1 = f y.1) :
    cycleIdx f r ⟨f y.1, inCycle_map y.2⟩ hry' =
      if cycleIdx f r y hry + 1 = cyclePeriod f r then 0 else cycleIdx f r y hry + 1 := by
  set L := cyclePeriod f r
  set i := cycleIdx f r y hry
  set j := cycleIdx f r ⟨f y.1, inCycle_map y.2⟩ hry'
  have hi_lt : i < L := cycleIdx_lt f r y hry
  have hfi : f^[i + 1] r.1 = f y.1 := by rw [Function.iterate_succ_apply', iterate_cycleIdx]
  have hfj : f^[j] r.1 = f y.1 := iterate_cycleIdx f r ⟨f y.1, inCycle_map y.2⟩ hry'
  split_ifs with hlast
  · have h0 : f^[0] r.1 = f y.1 := by simpa [L, i, hlast, iterate_cyclePeriod] using hfi
    exact Nat.eq_zero_of_le_zero (cycleIdx_le f r ⟨f y.1, inCycle_map y.2⟩ hry' h0)
  · have hilt : i + 1 < L := lt_of_le_of_ne hi_lt hlast
    have hj_le : j ≤ i + 1 := cycleIdx_le f r ⟨f y.1, inCycle_map y.2⟩ hry' hfi
    have hj_ge : i + 1 ≤ j := by
      by_contra hlt
      have hj_le_i : j ≤ i := by omega
      rcases Nat.eq_zero_or_pos j with hj0 | hjpos
      · exact cyclePeriod_minimal f r (Nat.succ_pos i) hilt
          (by simpa [hj0] using hfi.trans hfj.symm)
      · have hprev : f^[j - 1] r.1 = y.1 := by
          calc
            f^[j - 1] r.1 = f^[j - 1] (f^[L] r.1) := by rw [iterate_cyclePeriod]
            _ = f^[L - 1] (f^[j] r.1) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
            _ = f^[L - 1] (f^[i + 1] r.1) := by rw [hfj, hfi]
            _ = f^[i] (f^[L] r.1) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]; congr 1; omega
            _ = f^[i] r.1 := by rw [iterate_cyclePeriod]
            _ = y.1 := iterate_cycleIdx f r y hry
        exact cycleIdx_lt_min f r y hry (by omega : j - 1 < i) hprev
    exact le_antisymm hj_le hj_ge

private noncomputable def cycleBaseColorAux {V : Type*} (f : V → V)
    (r y : {x : V // InCycle f x}) (hry : ∃ n : ℕ, f^[n] r.1 = y.1) : ZMod 3 :=
  if cyclePeriod f r ≤ 1 then 0
  else if cycleIdx f r y hry + 1 = cyclePeriod f r then 2
  else (((cycleIdx f r y hry) % 2 : ℕ) : ZMod 3)

private lemma cycleBaseColorAux_congr_left {V : Type*} (f : V → V)
    {r₁ r₂ y : {x : V // InCycle f x}} (hr : r₁ = r₂)
    (h1 : ∃ n : ℕ, f^[n] r₁.1 = y.1) (h2 : ∃ n : ℕ, f^[n] r₂.1 = y.1) :
    cycleBaseColorAux f r₁ y h1 = cycleBaseColorAux f r₂ y h2 := by subst hr; rfl

private noncomputable def cycleBaseColor {V : Type*} (f : V → V) (y : V) : ZMod 3 := by
  classical
  exact if hy : InCycle f y then
    let ys : {x : V // InCycle f x} := ⟨y, hy⟩
    let r : {x : V // InCycle f x} := Quotient.out (Quotient.mk (cycleSetoid f) ys)
    cycleBaseColorAux f r ys (cycleRel_out f ys)
  else 0

private lemma cycleBaseColor_ne_of_inCycle {V : Type*} (f : V → V) {y : V} (hy : InCycle f y)
    (hfy : f y ≠ y) : cycleBaseColor f y ≠ cycleBaseColor f (f y) := by
  classical
  let ys : {x : V // InCycle f x} := ⟨y, hy⟩
  let fys : {x : V // InCycle f x} := ⟨f y, inCycle_map hy⟩
  have hrel : (cycleSetoid f).r ys fys := ⟨1, rfl⟩
  have hq : Quotient.mk (cycleSetoid f) ys = Quotient.mk (cycleSetoid f) fys :=
    Quotient.sound hrel
  let r : {x : V // InCycle f x} := Quotient.out (Quotient.mk (cycleSetoid f) ys)
  let r' : {x : V // InCycle f x} := Quotient.out (Quotient.mk (cycleSetoid f) fys)
  have hr : r' = r := congrArg Quotient.out hq.symm
  have hry : ∃ n : ℕ, f^[n] r.1 = y := cycleRel_out f ys
  have hrfy : ∃ n : ℕ, f^[n] r.1 = f y := (cycleSetoid f).trans hry hrel
  have hc1 : cycleBaseColor f y = cycleBaseColorAux f r ys hry := by
    simp only [cycleBaseColor, hy, ↓reduceDIte]; rfl
  have hc2 : cycleBaseColor f (f y) = cycleBaseColorAux f r fys hrfy := by
    simp only [cycleBaseColor, inCycle_map hy, ↓reduceDIte]
    exact cycleBaseColorAux_congr_left f hr _ _
  have hL_gt1 : 1 < cyclePeriod f r := by
    by_contra hle
    have hL1 : cyclePeriod f r = 1 := by have := cyclePeriod_pos f r; omega
    have hi0 : cycleIdx f r ys hry = 0 := by have := cycleIdx_lt f r ys hry; omega
    have hyr : y = r.1 := by
      calc y = f^[cycleIdx f r ys hry] r.1 := (iterate_cycleIdx f r ys hry).symm
        _ = r.1 := by rw [hi0, Function.iterate_zero_apply]
    have hfr : f r.1 = r.1 := by simpa [hL1] using iterate_cyclePeriod f r
    exact hfy (by rw [hyr, hfr])
  have hnot_le1 : ¬ cyclePeriod f r ≤ 1 := by omega
  rw [hc1, hc2]
  dsimp only [cycleBaseColorAux]
  rw [ite_eq_right_iff.mpr (fun h ↦ (hnot_le1 h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hnot_le1 h).elim),
    cycleIdx_succ f r ys hry hrfy]
  have hi_lt : cycleIdx f r ys hry < cyclePeriod f r := cycleIdx_lt f r ys hry
  by_cases hi1 : cycleIdx f r ys hry + 1 = cyclePeriod f r
  · simp only [hi1, ↓reduceIte]
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
    decide
  · simp only [hi1, ↓reduceIte]
    by_cases hi2 : cycleIdx f r ys hry + 1 + 1 = cyclePeriod f r
    · simp only [hi2, ↓reduceIte]
      rcases Nat.mod_two_eq_zero_or_one (cycleIdx f r ys hry) with hm | hm <;> rw [hm] <;> decide
    · simp only [hi2, ↓reduceIte]
      have hmod : (cycleIdx f r ys hry + 1) % 2 = 1 - cycleIdx f r ys hry % 2 := by omega
      rcases Nat.mod_two_eq_zero_or_one (cycleIdx f r ys hry) with hm | hm <;>
        rw [hm] at hmod ⊢ <;> rw [hmod] <;> decide

private lemma exists_coloring_three_of_fun {V : Type*} [Finite V] (f : V → V) :
    ∃ col : V → Fin 3, ∀ x : V, f x ≠ x → col x ≠ col (f x) := by
  let c : V → ZMod 3 := fun x ↦
    cycleBaseColor f (f^[distToCycle f x] x) + (distToCycle f x : ZMod 3)
  let col : V → Fin 3 := fun x ↦ ⟨(c x).val, (c x).val_lt⟩
  refine ⟨col, fun x hfx heq ↦ ?_⟩
  have hceq : c x = c (f x) := ZMod.val_injective 3 (congrArg Fin.val heq)
  by_cases hx : InCycle f x
  · have hdx : distToCycle f x = 0 := distToCycle_eq_zero_iff.mpr hx
    have hdfx : distToCycle f (f x) = 0 := distToCycle_eq_zero_iff.mpr (inCycle_map hx)
    simp only [c, hdx, hdfx, Function.iterate_zero_apply, Nat.cast_zero, add_zero] at hceq
    exact cycleBaseColor_ne_of_inCycle f hx hfx hceq
  · have hdx : distToCycle f x = distToCycle f (f x) + 1 := distToCycle_succ hx
    simp only [c, hdx, Function.iterate_succ_apply, Nat.cast_add, Nat.cast_one] at hceq
    rw [← add_assoc] at hceq
    conv_rhs at hceq =>
      rw [← add_zero (cycleBaseColor f (f^[distToCycle f (f x)] (f x)) +
        (distToCycle f (f x) : ZMod 3))]
    exact absurd (add_left_cancel hceq) (by decide)

/-- Every finite $k$-power graph `kPowerGraph G k` is `3`-colorable. -/
theorem colorable_kPowerGraph_three (G : Type*) [Monoid G] [Finite G] (k : ℕ) :
    (kPowerGraph G k).Colorable 3 := by
  obtain ⟨col, hcol⟩ := exists_coloring_three_of_fun (fun x : G ↦ x ^ k)
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro x y hadj
  rcases hadj.2 with rfl | rfl
  · exact hcol x hadj.1.symm
  · exact (hcol y hadj.1).symm

/-- The chromatic number of the $k$-power graph of any finite monoid is at most `3`. -/
theorem chromaticNumber_kPowerGraph_le_three (G : Type*) [Monoid G] [Finite G] (k : ℕ) :
    (kPowerGraph G k).chromaticNumber ≤ 3 :=
  (colorable_kPowerGraph_three G k).chromaticNumber_le

/-- The clique number of `cyclicKPowerGraph 31 2` is `2`. -/
theorem cliqueNum_cyclicKPowerGraph_31_2 :
    (cyclicKPowerGraph 31 2).cliqueNum = 2 := by
  have h2_le : 2 ≤ (cyclicKPowerGraph 31 2).cliqueNum := by
    let s : Finset (ZMod 31) := {1, 2}
    have hs_clique : (cyclicKPowerGraph 31 2).IsClique (s : Set (ZMod 31)) := by
      intro a ha b hb hab
      simp only [s, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact ⟨hab, .inl (by decide)⟩
      · exact ⟨hab, .inr (by decide)⟩
      · exact (hab rfl).elim
    have hs_card : s.card = 2 := by decide
    simpa [hs_card] using hs_clique.card_le_cliqueNum
  have hle3 : (cyclicKPowerGraph 31 2).cliqueNum ≤ 3 := by
    rw [SimpleGraph.cliqueNum_congr (cyclicKPowerGraphIsoMultiplicative 31 2)]
    exact cliqueNum_kPowerGraph_le_three (Multiplicative (ZMod 31)) 2
  have hne3 : (cyclicKPowerGraph 31 2).cliqueNum ≠ 3 := by
    intro h3
    rw [SimpleGraph.cliqueNum_congr (cyclicKPowerGraphIsoMultiplicative 31 2),
      cliqueNum_kPowerGraph_eq_three_iff (by decide : 2 ≤ 2)] at h3
    obtain ⟨x, hxgt, hdvd7, -⟩ := h3
    have hdvd31 : orderOf x ∣ 31 := by
      simpa [Fintype.card_multiplicative, ZMod.card] using orderOf_dvd_card (x := x)
    have hdvd1 : orderOf x ∣ Nat.gcd (2 ^ 3 - 1) 31 := Nat.dvd_gcd hdvd7 hdvd31
    have hgcd : Nat.gcd (2 ^ 3 - 1) 31 = 1 := by decide
    rw [hgcd] at hdvd1
    have := Nat.le_of_dvd (by decide) hdvd1
    omega
  omega

/-- The chromatic number of `cyclicKPowerGraph 31 2` is `3`. -/
theorem chromaticNumber_cyclicKPowerGraph_31_2 :
    (cyclicKPowerGraph 31 2).chromaticNumber = 3 := by
  have hle3 : (cyclicKPowerGraph 31 2).chromaticNumber ≤ 3 := by
    rw [SimpleGraph.chromaticNumber_congr (cyclicKPowerGraphIsoMultiplicative 31 2)]
    exact chromaticNumber_kPowerGraph_le_three (Multiplicative (ZMod 31)) 2
  have hnot_col2 : ¬ (cyclicKPowerGraph 31 2).Colorable 2 := by
    rintro ⟨C⟩
    have hv : ∀ u v : ZMod 31, (cyclicKPowerGraph 31 2).Adj u v → (C u).val ≠ (C v).val :=
      fun _ _ hadj h ↦ C.valid hadj (Fin.ext h)
    have h12 := hv 1 2 (by decide)
    have h24 := hv 2 4 (by decide)
    have h48 := hv 4 8 (by decide)
    have h816 := hv 8 16 (by decide)
    have h161 := hv 16 1 (by decide)
    have h1 := (C 1).isLt; have h2 := (C 2).isLt; have h4 := (C 4).isLt
    have h8 := (C 8).isLt; have h16 := (C 16).isLt
    omega
  have hnot_le2 : ¬ (cyclicKPowerGraph 31 2).chromaticNumber ≤ 2 :=
    mt SimpleGraph.chromaticNumber_le_iff_colorable.mp hnot_col2
  have hge3 : (3 : ℕ∞) ≤ (cyclicKPowerGraph 31 2).chromaticNumber := by
    rcases eq_or_ne (cyclicKPowerGraph 31 2).chromaticNumber ⊤ with htop | hne
    · simp [htop]
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hn] at hnot_le2 ⊢
      norm_cast at hnot_le2 ⊢
      omega
  exact le_antisymm hle3 hge3

/-- `cyclicKPowerGraph 31 2` is not Berge-perfect. -/
theorem not_isPerfect_cyclicKPowerGraph_31_2 : ¬ (cyclicKPowerGraph 31 2).IsPerfect := by
  intro hperf
  rw [SimpleGraph.isPerfect_iff] at hperf
  have heq := hperf (Set.toFinite (Set.univ : Set (ZMod 31)))
  let e : (cyclicKPowerGraph 31 2).induce Set.univ ≃g cyclicKPowerGraph 31 2 :=
    { toFun := Subtype.val
      invFun := fun x ↦ ⟨x, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [SimpleGraph.chromaticNumber_congr e, SimpleGraph.cliqueNum_congr e,
    chromaticNumber_cyclicKPowerGraph_31_2, cliqueNum_cyclicKPowerGraph_31_2] at heq
  norm_num at heq

private def sumProdOfZMod31Aux : ℕ → ZMod 31 → Fin 1 ⊕ (Fin 6 × Fin 5)
  | 0, _ => .inl 0
  | n + 1, x =>
    let c : Fin 6 := ⟨(n % 30) / 5, Nat.div_lt_of_lt_mul (by omega)⟩
    let i : Fin 5 := ⟨n % 5, Nat.mod_lt n (by decide)⟩
    if (3 : ZMod 31) ^ c.val * (2 : ZMod 31) ^ i.val = x then .inr (c, i)
    else sumProdOfZMod31Aux n x

private def zmod31EquivSumProd : ZMod 31 ≃ Fin 1 ⊕ (Fin 6 × Fin 5) where
  toFun := sumProdOfZMod31Aux 30
  invFun := Sum.elim (fun _ ↦ 0) (fun p ↦ (3 : ZMod 31) ^ p.1.val * (2 : ZMod 31) ^ p.2.val)
  left_inv := by decide
  right_inv := by decide

private def sumProdStep : Fin 1 ⊕ (Fin 6 × Fin 5) → Fin 1 ⊕ (Fin 6 × Fin 5) :=
  Sum.map id (fun p ↦ (p.1, p.2 + 1))

private lemma zmod31EquivSumProd_two_nsmul (x : ZMod 31) :
    zmod31EquivSumProd (2 • x) = sumProdStep (zmod31EquivSumProd x) := by
  revert x; decide

private lemma sumProdGraph_adj_iff (u v : Fin 1 ⊕ (Fin 6 × Fin 5)) :
    ((⊥ : SimpleGraph (Fin 1)) ⊕g
      ((⊥ : SimpleGraph (Fin 6)) □ SimpleGraph.cycleGraph 5)).Adj u v ↔
      u ≠ v ∧ (sumProdStep u = v ∨ sumProdStep v = u) := by
  rcases u with a | ⟨c₁, i₁⟩ <;> rcases v with b | ⟨c₂, i₂⟩
  · fin_cases a; fin_cases b; simp [sumProdStep]
  · simp [sumProdStep]
  · simp [sumProdStep]
  · simp only [SimpleGraph.sum_adj_inr, SimpleGraph.boxProd_adj, SimpleGraph.bot_adj, false_and,
      false_or, ne_eq, Sum.inr.injEq, sumProdStep, Sum.map_inr, Prod.mk.injEq]
    by_cases hc : c₁ = c₂
    · subst hc
      simp only [and_true, true_and]
      revert i₁ i₂
      decide
    · simp [hc, Ne.symm hc]

/-- `cyclicKPowerGraph 31 2` is isomorphic to the disjoint union of an isolated vertex `K_1`
and six `5`-cycles
(`(⊥ : SimpleGraph (Fin 1)) ⊕g ((⊥ : SimpleGraph (Fin 6)) □ SimpleGraph.cycleGraph 5)`). -/
def cyclicKPowerGraph31TwoIso :
    cyclicKPowerGraph 31 2 ≃g
      (⊥ : SimpleGraph (Fin 1)) ⊕g
        ((⊥ : SimpleGraph (Fin 6)) □ SimpleGraph.cycleGraph 5) where
  toEquiv := zmod31EquivSumProd
  map_rel_iff' {a b} := by
    rw [sumProdGraph_adj_iff, cyclicKPowerGraph_adj]
    simp only [ne_eq, zmod31EquivSumProd.injective.eq_iff, ← zmod31EquivSumProd_two_nsmul]

@[simp, grind =]
theorem cyclicKPowerGraph31TwoIso_symm_inl (a : Fin 1) :
    cyclicKPowerGraph31TwoIso.symm (.inl a) = 0 := by
  rfl

@[simp, grind =]
theorem cyclicKPowerGraph31TwoIso_symm_inr (p : Fin 6 × Fin 5) :
    cyclicKPowerGraph31TwoIso.symm (.inr p) =
      (3 : ZMod 31) ^ p.1.val * (2 : ZMod 31) ^ p.2.val := by
  rfl

theorem cyclicKPowerGraph31TwoIso_symm_apply (u : Fin 1 ⊕ (Fin 6 × Fin 5)) :
    cyclicKPowerGraph31TwoIso.symm u =
      Sum.elim (fun _ ↦ 0) (fun p ↦ (3 : ZMod 31) ^ p.1.val * (2 : ZMod 31) ^ p.2.val) u := by
  rfl

end ChromaticNumber

/-! ### Star Graph Characterization -/

section StarGraph

private lemma isStar_iff_exists_eq_starGraph {V : Type*} {G : SimpleGraph V} :
    G.IsStar ↔ ∃ c : V, G = SimpleGraph.starGraph c := by
  rw [SimpleGraph.isStar_iff_exists_center_adj_iff]
  refine exists_congr fun c ↦ ?_
  constructor
  · intro h
    ext u v
    rw [h, SimpleGraph.starGraph_adj]
  · rintro rfl u v
    exact SimpleGraph.starGraph_adj

private lemma Iso.isStar_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.IsStar ↔ H.IsStar := by
  rw [isStar_iff_exists_eq_starGraph, isStar_iff_exists_eq_starGraph]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨e c, ?_⟩
    ext u v
    rw [← e.symm.map_adj_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
      e.symm.injective.ne_iff]
    simp [e.symm_apply_eq]
  · rintro ⟨c, rfl⟩
    refine ⟨e.symm c, ?_⟩
    ext u v
    rw [← e.map_adj_iff, SimpleGraph.starGraph_adj, SimpleGraph.starGraph_adj,
      e.injective.ne_iff]
    simp [RelIso.eq_symm_apply, eq_comm]

/-- For every `k` satisfying `k % 4 = 2`, the $k$-power graph of `QuaternionGroup 2` ($Q_8$) is
the star graph centered at `QuaternionGroup.a 2`. -/
theorem kPowerGraph_quaternion_two_eq_starGraph {k : ℕ} (hk : k % 4 = 2) :
    kPowerGraph (QuaternionGroup 2) k = SimpleGraph.starGraph (QuaternionGroup.a 2) := by
  have hpow4 : ∀ g : QuaternionGroup 2, g ^ 4 = 1 := by
    rintro (i | i)
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one,
        QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a,
        QuaternionGroup.one_def]
      congr 1
      fin_cases i <;> decide
    · exact QuaternionGroup.xa_pow_four i
  have hpow2 : ∀ g : QuaternionGroup 2, g ^ k = g ^ 2 := by
    intro g
    have hdiv := Nat.div_add_mod k 4
    conv_lhs => rw [← hdiv, hk, pow_add, pow_mul, hpow4 g, one_pow, one_mul]
  have hval : ∀ g : QuaternionGroup 2,
      (g = 1 ∨ g = QuaternionGroup.a 2 → g ^ k = 1) ∧
        (g ≠ 1 ∧ g ≠ QuaternionGroup.a 2 → g ^ k = QuaternionGroup.a 2) := by
    intro g
    rw [hpow2 g]
    rcases g with i | i
    · simp only [sq, QuaternionGroup.a_mul_a, QuaternionGroup.one_def, QuaternionGroup.a.injEq]
      revert i
      decide
    · rw [QuaternionGroup.xa_sq]
      refine ⟨fun h ↦ ?_, fun _ ↦ rfl⟩
      rcases h with h | h
      · rw [QuaternionGroup.one_def] at h
        nomatch h
      · nomatch h
  have hane : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1 := by
    intro h
    rw [QuaternionGroup.one_def] at h
    exact absurd (QuaternionGroup.a.inj h) (by decide)
  ext u v
  rw [kPowerGraph_adj, SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨hne, hu | hv⟩
    · refine ⟨hne, ?_⟩
      by_cases hu1 : u = 1
      · subst hu1
        exfalso
        exact hne ((hval 1).1 (.inl rfl) ▸ hu)
      · by_cases hu2 : u = QuaternionGroup.a 2
        · exact .inl hu2
        · exact .inr (hu.symm.trans ((hval u).2 ⟨hu1, hu2⟩))
    · refine ⟨hne, ?_⟩
      by_cases hv1 : v = 1
      · subst hv1
        exfalso
        exact hne.symm ((hval 1).1 (.inl rfl) ▸ hv)
      · by_cases hv2 : v = QuaternionGroup.a 2
        · exact .inr hv2
        · exact .inl (hv.symm.trans ((hval v).2 ⟨hv1, hv2⟩))
  · rintro ⟨hne, rfl | rfl⟩
    · refine ⟨hne, ?_⟩
      by_cases hv1 : v = 1
      · subst hv1
        exact .inl ((hval (QuaternionGroup.a 2)).1 (.inr rfl))
      · exact .inr ((hval v).2 ⟨hv1, hne.symm⟩)
    · refine ⟨hne, ?_⟩
      by_cases hu1 : u = 1
      · subst hu1
        exact .inr ((hval (QuaternionGroup.a 2)).1 (.inr rfl))
      · exact .inl ((hval u).2 ⟨hu1, hne⟩)

/-- **Characterization of star $k$-power graphs (unrestricted `k`)**: for a finite group `G`,
`kPowerGraph G k` is a star graph if and only if either every element order divides `k`, or
`k % 4 = 2` and `G` is isomorphic to `Multiplicative (ZMod 4)` or `QuaternionGroup 2`. -/
theorem isStar_kPowerGraph_iff {G : Type*} [Group G] [Finite G] {k : ℕ} :
    (kPowerGraph G k).IsStar ↔
      (∀ x : G, orderOf x ∣ k) ∨
        (k % 4 = 2 ∧
          (Nonempty (G ≃* Multiplicative (ZMod 4)) ∨ Nonempty (G ≃* QuaternionGroup 2))) := by
  constructor
  · intro hstar
    obtain ⟨c, hc_graph⟩ := isStar_iff_exists_eq_starGraph.mp hstar
    have hc_adj : ∀ u v : G, (kPowerGraph G k).Adj u v ↔ u ≠ v ∧ (u = c ∨ v = c) := by
      intro u v
      rw [hc_graph, SimpleGraph.starGraph_adj]
    by_cases hc1 : c = 1
    · refine .inl fun x ↦ ?_
      by_cases hx1 : x = 1
      · simp [hx1]
      · have hadj : (kPowerGraph G k).Adj x 1 := (hc_adj x 1).mpr ⟨hx1, .inr hc1.symm⟩
        rcases hadj.2 with hxk | h1k
        · exact orderOf_dvd_of_pow_eq_one hxk
        · rw [one_pow] at h1k
          exact absurd h1k.symm hx1
    · have hc_pow : c ^ k = 1 := by
        have hadj : (kPowerGraph G k).Adj 1 c := (hc_adj 1 c).mpr ⟨Ne.symm hc1, .inr rfl⟩
        rcases hadj.2 with h1c | hck
        · rw [one_pow] at h1c
          exact absurd h1c.symm hc1
        · exact hck
      by_cases htwo : ∀ x : G, x = 1 ∨ x = c
      · refine .inl fun x ↦ ?_
        rcases htwo x with rfl | rfl
        · simp
        · exact orderOf_dvd_of_pow_eq_one hc_pow
      · push Not at htwo
        obtain ⟨x₀, hx₀1, hx₀c⟩ := htwo
        have hx_pow_k : ∀ x : G, x ≠ 1 → x ≠ c → x ^ k = c := by
          intro x hx1 hxc
          have hadj : (kPowerGraph G k).Adj x c := (hc_adj x c).mpr ⟨hxc, .inr rfl⟩
          rcases hadj.2 with hxk | hck
          · exact hxk
          · exact absurd (hc_pow.symm.trans hck) hx1.symm
        have hx_sq : ∀ x : G, x ≠ 1 → x ≠ c → x ^ 2 = c := by
          intro x hx1 hxc
          by_contra hx2c
          by_cases hx21 : x ^ 2 = 1
          · rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
            · have hxk1 : x ^ (t + t) = 1 := by
                rw [← two_mul, pow_mul, hx21, one_pow]
              exact hc1 ((hx_pow_k x hx1 hxc).symm.trans hxk1)
            · have hxkx : x ^ (2 * t + 1) = x := by
                rw [pow_add, pow_mul, hx21, one_pow, one_mul, pow_one]
              exact hxc (hxkx.symm.trans (hx_pow_k x hx1 hxc))
          · have hx2k : (x ^ 2) ^ k = c := hx_pow_k (x ^ 2) hx21 hx2c
            have hcsq : c ^ 2 = c := by
              calc
                c ^ 2 = (x ^ k) ^ 2 := by rw [hx_pow_k x hx1 hxc]
                _ = (x ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
                _ = c := hx2k
            have hc_eq1 : c = 1 := mul_right_cancel (b := c) (by simpa [sq] using hcsq)
            exact hc1 hc_eq1
        have hc_sq : c ^ 2 = 1 := by
          calc
            c ^ 2 = (x₀ ^ k) ^ 2 := by rw [hx_pow_k x₀ hx₀1 hx₀c]
            _ = (x₀ ^ 2) ^ k := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ = c ^ k := by rw [hx_sq x₀ hx₀1 hx₀c]
            _ = 1 := hc_pow
        have hc_ord : orderOf c = 2 := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          exact orderOf_eq_prime_iff.mpr ⟨hc_sq, hc1⟩
        have hx_ord : ∀ x : G, x ≠ 1 → x ≠ c → orderOf x = 4 := by
          intro x hx1 hxc
          have hx2 : x ^ 2 = c := hx_sq x hx1 hxc
          have hx4 : x ^ 4 = 1 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hx2, hc_sq]
          have hdvd4 : orderOf x ∣ 4 := orderOf_dvd_of_pow_eq_one hx4
          have hpos : 0 < orderOf x := orderOf_pos x
          have hord1 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
          have hord2 : orderOf x ≠ 2 := fun h ↦ by
            have : x ^ 2 = 1 := h ▸ pow_orderOf_eq_one x
            exact hc1 (hx2.symm.trans this)
          have hle4 : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
          have hdiv3 : orderOf x ≠ 3 := fun h ↦ by
            rw [h] at hdvd4
            exact absurd hdvd4 (by decide)
          omega
        have hk_mod : k % 4 = 2 := by
          have hrem : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
          have hx0_4 : x₀ ^ 4 = 1 := by
            rw [← hx_ord x₀ hx₀1 hx₀c, pow_orderOf_eq_one]
          have hcx : c = x₀ ^ (k % 4) := by
            calc
              c = x₀ ^ k := (hx_pow_k x₀ hx₀1 hx₀c).symm
              _ = x₀ ^ (4 * (k / 4) + k % 4) := by conv_lhs => rw [hrem]
              _ = (x₀ ^ 4) ^ (k / 4) * x₀ ^ (k % 4) := by rw [pow_add, pow_mul]
              _ = x₀ ^ (k % 4) := by rw [hx0_4, one_pow, one_mul]
          have hlt4 : k % 4 < 4 := Nat.mod_lt k (by decide)
          interval_cases r : k % 4
          · rw [pow_zero] at hcx; exact (hc1 hcx).elim
          · rw [pow_one] at hcx; exact (hx₀c hcx.symm).elim
          · rfl
          · have hx3 : x₀ ^ 3 = c * x₀ := by
              rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hx_sq x₀ hx₀1 hx₀c]
            rw [hx3] at hcx
            have hx0_eq1 : x₀ = 1 := mul_left_cancel (a := c) (by simpa using hcx.symm)
            exact absurd hx0_eq1 hx₀1
        refine .inr ⟨hk_mod, ?_⟩
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have : Nontrivial G := ⟨⟨c, 1, hc1⟩⟩
        have hg4 : ∀ g : G, g ^ 2 ^ 2 = 1 := fun g ↦ by
          by_cases hg1 : g = 1
          · simp [hg1]
          · by_cases hgc : g = c
            · rw [hgc, show (2 ^ 2 : ℕ) = 2 * 2 by rfl, pow_mul, hc_sq, one_pow]
            · rw [show (2 ^ 2 : ℕ) = 4 by rfl, ← hx_ord g hg1 hgc, pow_orderOf_eq_one]
        have hP : IsPGroup 2 G := fun g ↦ ⟨2, hg4 g⟩
        have huniq : ∃! H : Subgroup G, Nat.card H = 2 := by
          refine ⟨Subgroup.zpowers c, ?_, fun H hH ↦ ?_⟩
          · dsimp only
            rw [Nat.card_zpowers, hc_ord]
          · have hHnt : Nontrivial H := Finite.one_lt_card_iff_nontrivial.mp (by rw [hH]; decide)
            obtain ⟨g, hg⟩ := exists_ne (1 : H)
            have hg1 : g.1 ≠ 1 := fun h ↦ hg (Subtype.ext h)
            have hg2 : g.1 ^ 2 = 1 := by
              have hg_ord : orderOf g.1 ∣ 2 := by
                rw [Subgroup.orderOf_coe, ← hH]
                exact orderOf_dvd_natCard g
              exact orderOf_dvd_iff_pow_eq_one.mp hg_ord
            have hgc : g.1 = c := by
              by_contra hne
              have h4 : orderOf g.1 = 4 := hx_ord g.1 hg1 hne
              have hdvd : 4 ∣ 2 := h4 ▸ orderOf_dvd_of_pow_eq_one hg2
              exact absurd hdvd (by decide)
            have hle : Subgroup.zpowers c ≤ H := by
              rw [Subgroup.zpowers_le, ← hgc]
              exact g.2
            exact (Subgroup.eq_of_le_of_card_ge hle
              (by rw [hH, Nat.card_zpowers, hc_ord])).symm
        rcases (IsPGroup.existsUnique_subgroup_card_eq_prime_iff hP).mp huniq with
          hcyc | ⟨-, m, hm1, ⟨e⟩⟩
        · obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
          have h4dvd : 4 ∣ Nat.card G := by
            rw [← hx_ord x₀ hx₀1 hx₀c]
            exact orderOf_dvd_natCard x₀
          have hdvd4 : Nat.card G ∣ 4 := by
            rw [← ha]
            exact orderOf_dvd_of_pow_eq_one (hg4 a)
          have hcard4 : Nat.card G = 4 := Nat.dvd_antisymm hdvd4 h4dvd
          refine .inl ⟨(zmodCyclicMulEquiv hcyc).symm.trans ?_⟩
          rw [hcard4]
        · have ha1_ord : orderOf (e.symm (QuaternionGroup.a 1 : QuaternionGroup (2 ^ m))) =
              2 * 2 ^ m := by
            rw [MulEquiv.orderOf_eq, QuaternionGroup.orderOf_a_one]
          have hdvd4 : 2 * 2 ^ m ∣ 4 := by
            rw [← ha1_ord]
            exact orderOf_dvd_of_pow_eq_one (hg4 _)
          have hle4 : 2 * 2 ^ m ≤ 4 := Nat.le_of_dvd (by decide) hdvd4
          have hm_le : m ≤ 1 := by
            by_contra hgt
            have hpow : 2 ^ 2 ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hm_eq : m = 1 := le_antisymm hm_le hm1
          subst hm_eq
          exact .inr ⟨e⟩
  · rintro (hall | ⟨hk4, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩)
    · rw [isStar_iff_exists_eq_starGraph]
      refine ⟨1, ?_⟩
      ext u v
      rw [kPowerGraph_adj, SimpleGraph.starGraph_adj]
      have hpow1 : ∀ x : G, x ^ k = 1 := fun x ↦ orderOf_dvd_iff_pow_eq_one.mp (hall x)
      simp [hpow1, eq_comm, or_comm]
    · rw [Iso.isStar_iff (kPowerGraphIso e k),
        ← Iso.isStar_iff (cyclicKPowerGraphIsoMultiplicative 4 k)]
      have hmod : k ≡ 2 [MOD 4] := by
        change k % 4 = 2 % 4
        rw [hk4]
      rw [cyclicKPowerGraph_eq_of_modEq hmod, cyclicKPowerGraph_four_two_eq_starGraph]
      exact isStar_iff_exists_eq_starGraph.mpr ⟨(2 : ZMod 4), rfl⟩
    · rw [Iso.isStar_iff (kPowerGraphIso e k), kPowerGraph_quaternion_two_eq_starGraph hk4,
        isStar_iff_exists_eq_starGraph]
      exact ⟨QuaternionGroup.a 2, rfl⟩

/-- **Characterization of star $k$-power graphs under `k ≤ Nat.card G`**: matches the three-case
classification for `2 ≤ k ≤ |G|`. -/
theorem isStar_kPowerGraph_iff_of_le_natCard {G : Type*} [Group G] [Finite G] {k : ℕ}
    (hk : k ≤ Nat.card G) :
    (kPowerGraph G k).IsStar ↔
      (∀ x : G, orderOf x ∣ k) ∨
        (Nonempty (G ≃* Multiplicative (ZMod 4)) ∧ k = 2) ∨
        (Nonempty (G ≃* QuaternionGroup 2) ∧ (k = 2 ∨ k = 6)) := by
  rw [isStar_kPowerGraph_iff]
  constructor
  · rintro (hall | ⟨hk4, ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩⟩)
    · exact .inl hall
    · have hcard : Nat.card G = 4 := by
        rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      refine .inr (.inl ⟨⟨e⟩, by omega⟩)
    · have hcard : Nat.card G = 8 := by
        rw [Nat.card_congr e.toEquiv, QuaternionGroup.nat_card]
      refine .inr (.inr ⟨⟨e⟩, by omega⟩)
  · rintro (hall | ⟨he, rfl⟩ | ⟨he, rfl | rfl⟩)
    · exact .inl hall
    · exact .inr ⟨by decide, .inl he⟩
    · exact .inr ⟨by decide, .inr he⟩
    · exact .inr ⟨by decide, .inr he⟩

end StarGraph

/-! ### Empty Graph and Forest Characterizations -/

section EmptyAndForest

/-- **Empty $k$-power graph characterization**: for `1 ≤ k`, `kPowerGraph G k = ⊥` if and only
if `orderOf x ∣ k - 1` for every `x : G`. -/
theorem kPowerGraph_eq_bot_iff {G : Type*} [Group G] {k : ℕ} (hk : 1 ≤ k) :
    kPowerGraph G k = ⊥ ↔ ∀ x : G, orderOf x ∣ k - 1 := by
  constructor
  · intro hbot x
    rw [← pow_eq_self_iff_orderOf_dvd_sub_one hk]
    by_contra hne
    have hadj : (kPowerGraph G k).Adj x (x ^ k) := kPowerGraph_adj_pow_self hne
    rw [hbot] at hadj
    exact hadj
  · intro hall
    have hfix : ∀ x : G, x ^ k = x :=
      fun x ↦ (pow_eq_self_iff_orderOf_dvd_sub_one hk).mpr (hall x)
    ext x y
    simp only [kPowerGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    rintro hne (h | h)
    · exact hne ((hfix x).symm.trans h)
    · exact hne.symm ((hfix y).symm.trans h)

/-- For the Klein four-group `Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` and `k = 3`,
every element has order dividing `3 - 1 = 2`, so `kPowerGraph` is the empty graph `⊥`. -/
theorem kPowerGraph_kleinFour_three_eq_bot :
    kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 3 = ⊥ := by
  rw [kPowerGraph_eq_bot_iff (by decide : 1 ≤ 3)]
  intro x
  exact orderOf_dvd_of_pow_eq_one (by revert x; decide)

/-- Non-degenerate witness for `kPowerGraph_eq_bot_iff` with `k = 3 > 1` on a non-cyclic
group of order `4`: `kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 3 = ⊥`
while `kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 ≠ ⊥`. -/
theorem kPowerGraph_kleinFour_three_witness :
    kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 3 = ⊥ ∧
      kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2 ≠ ⊥ := by
  refine ⟨kPowerGraph_kleinFour_three_eq_bot, fun h ↦ ?_⟩
  have hadj :
      (kPowerGraph (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) 2).Adj
        (Multiplicative.ofAdd (1 : ZMod 2), 1) (1, 1) := by
    decide
  rw [h] at hadj
  exact hadj

/-- **Forest characterization of $k$-power graphs**: for any finite group `G`, `kPowerGraph G k`
is acyclic if and only if `G` contains no element of order `m > 1` coprime to `k` such that
`2 < mulOrderMod m k`. -/
theorem isAcyclic_kPowerGraph_iff {G : Type*} [Group G] [Finite G] {k : ℕ} :
    (kPowerGraph G k).IsAcyclic ↔
      ¬ ∃ x : G, 1 < orderOf x ∧ Nat.Coprime k (orderOf x) ∧ 2 < mulOrderMod (orderOf x) k := by
  constructor
  · rintro hacyc ⟨x, hm1, hcop, hl2⟩
    set m := orderOf x
    set l := mulOrderMod m k
    have hk_pos : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · have hm_eq1 : m = 1 := (Nat.coprime_zero_left m).mp hcop
        omega
      · exact hpos
    let v : ℕ → G := fun i ↦ x ^ (k ^ i)
    have hvl : x ^ (k ^ l) = x := by
      calc
        x ^ (k ^ l) = x ^ (k ^ l % m) := (pow_mod_orderOf x (k ^ l)).symm
        _ = x ^ (1 % m) := by rw [pow_mulOrderMod_modEq_one]
        _ = x ^ 1 := by rw [Nat.mod_eq_of_lt hm1]
        _ = x := pow_one x
    have hv_add : ∀ n : ℕ, v (n + l) = v n := fun n ↦ by
      dsimp only [v]
      rw [add_comm, pow_add, pow_mul, hvl]
    have hv_mod : ∀ n : ℕ, v (n % l) = v n := by
      intro n
      have hdiv := Nat.div_add_mod n l
      have hmul : ∀ q r : ℕ, v (q * l + r) = v r := by
        intro q
        induction q with
        | zero => intro r; simp
        | succ q ih =>
          intro r
          rw [Nat.add_mul, one_mul, add_assoc, add_comm l r, ← add_assoc, hv_add, ih r]
      conv_rhs => rw [← hdiv, mul_comm, hmul (n / l) (n % l)]
    have hvinj : Set.InjOn v (Set.Iio l) := by
      intro i hi j hj hvij
      rw [Set.mem_Iio] at hi hj
      by_contra hij
      wlog hlt : i < j generalizing i j
      · exact this hj hi hvij.symm (Ne.symm hij)
          (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hij))
      have hpow_le : k ^ i ≤ k ^ j := Nat.pow_le_pow_right hk_pos hlt.le
      have hdiff_pow : x ^ (k ^ j - k ^ i) = 1 := by
        apply mul_right_cancel (b := x ^ (k ^ i))
        rw [← pow_add, Nat.sub_add_cancel hpow_le, one_mul]
        exact hvij.symm
      have hdvd_diff : m ∣ k ^ j - k ^ i := orderOf_dvd_of_pow_eq_one hdiff_pow
      have hfact : k ^ j - k ^ i = k ^ i * (k ^ (j - i) - 1) := by
        rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [hfact] at hdvd_diff
      have hcop_pow : Nat.Coprime m (k ^ i) := (hcop.symm).pow_right i
      have hdvd_sub1 : m ∣ k ^ (j - i) - 1 := hcop_pow.dvd_of_dvd_mul_left hdvd_diff
      have hmod1 : k ^ (j - i) ≡ 1 [MOD m] := by
        have hge1 : 1 ≤ k ^ (j - i) := Nat.one_le_pow (j - i) k hk_pos
        exact ((Nat.modEq_iff_dvd' hge1).mpr hdvd_sub1).symm
      have hle_l : l ≤ j - i := mulOrderMod_le_of_pow_modEq_one (Nat.sub_pos_of_lt hlt) hmod1
      omega
    have : NeZero l := ⟨by omega⟩
    have : Fact (1 < l) := ⟨by omega⟩
    let f : ZMod l ↪ G :=
      ⟨fun i ↦ v i.val, fun i j hij ↦ ZMod.val_injective l (hvinj i.val_lt j.val_lt hij)⟩
    let H : SimpleGraph (ZMod l) := (kPowerGraph G k).comap f
    have hH_acyc : H.IsAcyclic := hacyc.of_comap f
    classical
    obtain ⟨i, hi_deg⟩ := hH_acyc.exists_degree_le_one
    have hadj_succ : ∀ a : ZMod l, H.Adj a (a + 1) := by
      intro a
      change (kPowerGraph G k).Adj (v a.val) (v (a + 1).val)
      have ha_ne : a ≠ a + 1 := by
        intro heq
        have h10 : (1 : ZMod l) = 0 := by simpa using congrArg (fun t ↦ t - a) heq.symm
        exact one_ne_zero h10
      have hvk : (v a.val) ^ k = v (a + 1).val := by
        calc
          (v a.val) ^ k = x ^ (k ^ a.val * k) := by rw [← pow_mul]
          _ = v (a.val + 1) := by rw [← pow_succ]
          _ = v ((a.val + 1) % l) := (hv_mod (a.val + 1)).symm
          _ = v (a + 1).val := by rw [ZMod.val_add, ZMod.val_one]
      exact ⟨f.injective.ne ha_ne, .inl hvk⟩
    have hadj_pred : H.Adj i (i - 1) := by
      simpa [sub_add_cancel] using (hadj_succ (i - 1)).symm
    have hne_sp : i + 1 ≠ i - 1 := by
      intro heq
      have h20 : (2 : ZMod l) = 0 := by
        rw [show (2 : ZMod l) = (i + 1) - (i - 1) by ring, heq, sub_self]
      have hdvd : l ∣ 2 := (ZMod.natCast_eq_zero_iff 2 l).mp h20
      have hle2 := Nat.le_of_dvd (by decide) hdvd
      omega
    have hsub : ({i + 1, i - 1} : Finset (ZMod l)) ⊆ H.neighborFinset i := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hadj_succ i
      · exact hadj_pred
    have h2le : 2 ≤ H.degree i := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← card_pair hne_sp]
      exact card_le_card hsub
    omega
  · intro hno
    by_contra hacyc
    apply hno
    rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hacyc
    obtain ⟨u, c, hc⟩ := hacyc
    classical
    let C : Finset G := c.support.tail.toFinset
    let E : Finset (Sym2 G) := c.edges.toFinset
    let C' : Finset G := C.filter (fun z ↦ z ^ k ≠ z)
    let φ : G → Sym2 G := fun z ↦ s(z, z ^ k)
    have hmem_C_of_support : ∀ v : G, v ∈ c.support → v ∈ C := by
      intro v hv
      rw [List.mem_toFinset]
      have htail : c.support = u :: c.support.tail := (c.cons_tail_support).symm
      rw [htail, List.mem_cons] at hv
      rcases hv with rfl | hv'
      · exact c.end_mem_tail_support hc.not_nil
      · exact hv'
    have hE_sub : E ⊆ C'.image φ := by
      intro e he
      induction e using Sym2.ind with | h a b => ?_
      have he_edges : s(a, b) ∈ c.edges := List.mem_toFinset.mp he
      have hadj : (kPowerGraph G k).Adj a b := c.adj_of_mem_edges he_edges
      have haC : a ∈ C := hmem_C_of_support a (c.fst_mem_support_of_mem_edges he_edges)
      have hbC : b ∈ C := hmem_C_of_support b (c.snd_mem_support_of_mem_edges he_edges)
      rw [kPowerGraph_adj] at hadj
      rw [mem_image]
      rcases hadj.2 with rfl | rfl
      · exact ⟨a, mem_filter.mpr ⟨haC, hadj.1.symm⟩, rfl⟩
      · exact ⟨b, mem_filter.mpr ⟨hbC, hadj.1⟩, Sym2.eq_swap⟩
    have hC_card : C.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.support_nodup]
      have hlen := congrArg List.length c.cons_tail_support
      rw [List.length_cons, c.length_support] at hlen
      omega
    have hE_card : E.card = c.length := by
      rw [List.toFinset_card_of_nodup hc.edges_nodup, c.length_edges]
    have hle1 : E.card ≤ (C'.image φ).card := card_le_card hE_sub
    have hle2 : (C'.image φ).card ≤ C'.card := card_image_le
    have hle3 : C'.card ≤ C.card := card_filter_le C _
    have hC'_eq_C : C' = C :=
      Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have hE_eq : E = C.image φ := by
      rw [← hC'_eq_C]
      exact Finset.eq_of_subset_of_card_le hE_sub (by omega)
    have hinj : Set.InjOn φ (C : Set G) := by
      rw [← hC'_eq_C]
      exact Finset.card_image_iff.mp (by omega)
    have hpow_ne : ∀ z ∈ C, z ^ k ≠ z := fun z hz ↦ by
      have hz' : z ∈ C' := hC'_eq_C.symm ▸ hz
      exact (mem_filter.mp hz').2
    have hpow_mem : ∀ z ∈ C, z ^ k ∈ C := by
      intro z hz
      have hmemE : s(z, z ^ k) ∈ E := hE_eq ▸ mem_image_of_mem φ hz
      exact hmem_C_of_support (z ^ k) (c.snd_mem_support_of_mem_edges (List.mem_toFinset.mp hmemE))
    have hpow_pow_ne : ∀ z ∈ C, (z ^ k) ^ k ≠ z := by
      intro z hz heq
      have hzkC : z ^ k ∈ C := hpow_mem z hz
      have hφeq : φ (z ^ k) = φ z := by dsimp only [φ]; rw [heq, Sym2.eq_swap]
      exact hpow_ne z hz (hinj hzkC hz hφeq)
    obtain ⟨u₀, hu₀⟩ := card_pos.mp (by have := hc.three_le_length; omega : 0 < C.card)
    let f : G → G := fun z ↦ z ^ k
    have hf_iter_mem : ∀ n : ℕ, f^[n] u₀ ∈ C := by
      intro n
      induction n with
      | zero => exact hu₀
      | succ n ih => rw [Function.iterate_succ_apply']; exact hpow_mem _ ih
    have hf_iter_pow : ∀ (z : G) (n : ℕ), f^[n] z = z ^ (k ^ n) := by
      intro z n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih]
        dsimp only [f]
        rw [← pow_mul, ← pow_succ]
    obtain ⟨d, p, hp_pos, hxp⟩ := exists_inCycle_iterate f u₀
    let x : G := f^[d] u₀
    have hxC : x ∈ C := hf_iter_mem d
    have hxp_pow : x ^ (k ^ p) = x := by rwa [hf_iter_pow] at hxp
    have hx1 : x ≠ 1 := by
      intro hxeq
      rw [hxeq] at hxC
      exact hpow_ne 1 hxC (one_pow k)
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk_eq0 : k = 0 := by omega
      have h1C : (1 : G) ∈ C := by
        have := hpow_mem x hxC
        simpa [hk_eq0] using this
      exact hpow_ne 1 h1C (one_pow k)
    have hord_gt1 : 1 < orderOf x := by
      have hpos := orderOf_pos x
      have hne1 : orderOf x ≠ 1 := fun h ↦ hx1 (orderOf_eq_one_iff.mp h)
      omega
    have hcop : Nat.Coprime k (orderOf x) := by
      have hge1 : 1 ≤ k ^ p := Nat.one_le_pow p k hk_pos
      have hdvd : orderOf x ∣ k ^ p - 1 :=
        (pow_eq_self_iff_orderOf_dvd_sub_one hge1).mp hxp_pow
      rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      rw [← Nat.sub_sub_self hge1]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left k (orderOf x)).trans (dvd_pow_self k hp_pos.ne'))
        ((Nat.gcd_dvd_right k (orderOf x)).trans hdvd)
    have hmul_pos : 0 < mulOrderMod (orderOf x) k := mulOrderMod_pos hcop
    have hxr : x ^ (k ^ mulOrderMod (orderOf x) k) = x := by
      calc x ^ (k ^ mulOrderMod (orderOf x) k)
          = x ^ (k ^ mulOrderMod (orderOf x) k % orderOf x) := (pow_mod_orderOf x _).symm
        _ = x ^ (1 % orderOf x) := by rw [pow_mulOrderMod_modEq_one]
        _ = x ^ 1 := by rw [Nat.mod_eq_of_lt hord_gt1]
        _ = x := pow_one x
    have hr_ne1 : mulOrderMod (orderOf x) k ≠ 1 := fun h ↦ by
      rw [h, pow_one] at hxr
      exact hpow_ne x hxC hxr
    have hr_ne2 : mulOrderMod (orderOf x) k ≠ 2 := fun h ↦ by
      rw [h, sq, pow_mul] at hxr
      exact hpow_pow_ne x hxC hxr
    exact ⟨x, hord_gt1, hcop, by omega⟩

end EmptyAndForest

/-! ### Intended-Domain Joint Non-Vacuity Benchmark -/

section NonVacuity

/-- **Intended-domain joint non-vacuity benchmark**:
1. On `Multiplicative (ZMod 7)` with `k = 2`, `kPowerGraph` attains clique number `3`, chromatic
   number `3`, and is non-acyclic (realizing the tight upper bounds and cyclic obstruction).
2. On `QuaternionGroup 2` ($Q_8$), `kPowerGraph` is a star graph for both `k = 2` and `k = 6`
   (realizing the non-abelian $Q_8$ branch of the star characterization). -/
theorem kPowerGraph_structure_benchmark :
    (kPowerGraph (Multiplicative (ZMod 7)) 2).cliqueNum = 3 ∧
      (kPowerGraph (Multiplicative (ZMod 7)) 2).chromaticNumber = 3 ∧
      ¬ (kPowerGraph (Multiplicative (ZMod 7)) 2).IsAcyclic ∧
      (kPowerGraph (QuaternionGroup 2) 2).IsStar ∧
      (kPowerGraph (QuaternionGroup 2) 6).IsStar := by
  let x : Multiplicative (ZMod 7) := Multiplicative.ofAdd (1 : ZMod 7)
  have hx_ord : orderOf x = 7 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hcl : (kPowerGraph (Multiplicative (ZMod 7)) 2).cliqueNum = 3 := by
    rw [cliqueNum_kPowerGraph_eq_three_iff (by decide : 2 ≤ 2)]
    exact ⟨x, by rw [hx_ord]; decide, by rw [hx_ord]; decide, by rw [hx_ord]; decide⟩
  have hch : (kPowerGraph (Multiplicative (ZMod 7)) 2).chromaticNumber = 3 := by
    refine le_antisymm (chromaticNumber_kPowerGraph_le_three _ 2) ?_
    have hle := SimpleGraph.cliqueNum_le_chromaticNumber
      (G := kPowerGraph (Multiplicative (ZMod 7)) 2)
    rwa [hcl] at hle
  have hnot_acyc : ¬ (kPowerGraph (Multiplicative (ZMod 7)) 2).IsAcyclic := by
    rw [isAcyclic_kPowerGraph_iff]
    push Not
    have hmord : mulOrderMod 7 2 = 3 := by
      rw [mulOrderMod_eq_orderOf]
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      exact orderOf_eq_prime_iff.mpr ⟨by decide, by decide⟩
    exact ⟨x, by rw [hx_ord]; decide, by rw [hx_ord]; decide, by rw [hx_ord, hmord]; decide⟩
  have hq2 : (kPowerGraph (QuaternionGroup 2) 2).IsStar :=
    (isStar_kPowerGraph_iff).mpr (.inr ⟨by decide, .inr ⟨MulEquiv.refl _⟩⟩)
  have hq6 : (kPowerGraph (QuaternionGroup 2) 6).IsStar :=
    (isStar_kPowerGraph_iff).mpr (.inr ⟨by decide, .inr ⟨MulEquiv.refl _⟩⟩)
  exact ⟨hcl, hch, hnot_acyc, hq2, hq6⟩

end NonVacuity

end Papers.arxiv_2301_10425
