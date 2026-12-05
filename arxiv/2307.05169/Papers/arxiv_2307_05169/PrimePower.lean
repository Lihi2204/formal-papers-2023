module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rupali S. Jain, B. Surendranath Reddy,
   Wajid M. Shaikh, "Construction of Linear Codes from the Unit Graph $G(\mathbb{Z}_{n})$",
   arXiv:2307.05169, https://arxiv.org/abs/2307.05169. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_05169.Section2

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

/-!
# Linear Codes from Incidence Matrices of Unit Graphs $G(\mathbb{Z}_{p^n})$

This module constructs and computes the parameters of binary and $q$-ary linear incidence codes
and their Euclidean duals for unit graphs `unitGraph (ZMod (p ^ n))` (`p` prime, `1 ≤ n`).

## Main declarations

* `unitGraph_primePow_connected_card`: connectivity, vertex count `p ^ n`, and edge count
  `(p ^ n - 1) * (p ^ n).totient / 2` for odd prime `p` and `1 ≤ n`.
* `unitGraph_primePow_diam_and_edgeConnectivity`: `diam ≤ 2` and edge connectivity
  `(p ^ n).totient - 1` for odd prime `p` and `1 ≤ n`.
* `unitGraph_primePow_girth`: girth `3` for odd prime `p` and `1 ≤ n` with `p ^ n ≠ 3`.
* `unitGraph_twoPow_adj_iff`, `unitGraph_twoPow_completeBipartite`: adjacency characterization and
  complete bipartite structure of `unitGraph (ZMod (2 ^ n))` (`1 ≤ n`).
* `unitGraph_twoPow_card_edgeConnectivity`, `unitGraph_twoPow_girth`: vertex count `2 ^ n`, edge
  count `2 ^ (2 * (n - 1))`, edge connectivity `(2 ^ n).totient`, and girth `4` (`2 ≤ n`).
* `incidenceCode_primePow_parameters`, `incidenceCode_twoPow_parameters`: primal
  incidence-code parameters for `ZMod (p ^ n)` and `ZMod (2 ^ n)`.
* `dual_incidenceCode_primePow_parameters`, `dual_incidenceCode_twoPow_parameters`: dual
  incidence-code parameters (with `2 ≤ n` in the `2 ^ n` case).

## Source correspondence

`Construction_code_unit_graphs_2.tex` (`arXiv:2307.05169`),
Section 3:
* `\label{thm21}`: `unitGraph_primePow_connected_card`.
* `\label{thm22}`: `unitGraph_primePow_diam_and_edgeConnectivity`.
* `\label{thm26}`: `unitGraph_primePow_girth`.
* `\label{thm23}`: `unitGraph_twoPow_adj_iff`.
* `\label{thm24}`: `unitGraph_twoPow_completeBipartite`.
* `\label{thm25}`: `unitGraph_twoPow_card_edgeConnectivity`.
* Unlabelled primal and dual theorems: `incidenceCode_primePow_parameters`,
  `incidenceCode_twoPow_parameters`, `dual_incidenceCode_primePow_parameters`,
  `dual_incidenceCode_twoPow_parameters`.
-/

@[expose] public section

namespace Papers.arxiv_2307_05169

open SimpleGraph TauCeti

private lemma isUnit_zmod_primePow_iff_not_dvd {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (x : ZMod (p ^ n)) : IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
  refine ⟨fun hcop hdvd ↦ ?_, fun hndvd ↦ (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right n⟩
  have hp_pow : p ∣ p ^ n := dvd_pow_self p (by omega)
  exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd hp_pow)

private lemma isUnit_zmod_twoPow_iff_odd {n : ℕ} (hn : 1 ≤ n) (x : ZMod (2 ^ n)) :
    IsUnit x ↔ Odd x.val :=
  (isUnit_zmod_primePow_iff_not_dvd Nat.prime_two hn x).trans
    (by rw [← even_iff_two_dvd, Nat.not_even_iff_odd])

private lemma even_add_mod_twoPow_iff {n : ℕ} (hn : 1 ≤ n) (x y : ZMod (2 ^ n)) :
    Odd (x + y).val ↔ (Odd x.val ∧ Even y.val) ∨ (Even x.val ∧ Odd y.val) := by
  have hpow : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
  have hval : (x + y).val % 2 = (x.val + y.val) % 2 := by
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ hpow]
  rw [Nat.odd_iff, hval, Nat.add_mod]
  simp only [Nat.odd_iff, Nat.even_iff]
  omega

/-- For an odd prime `p` and `1 ≤ n`, the unit graph of `ZMod (p ^ n)` is connected with
`p ^ n` vertices and `(p ^ n - 1) * (p ^ n).totient / 2` edges. -/
theorem unitGraph_primePow_connected_card {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    (have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    (unitGraph (ZMod (p ^ n))).Connected ∧
      Fintype.card (ZMod (p ^ n)) = p ^ n ∧
      (unitGraph (ZMod (p ^ n))).edgeFinset.card = (p ^ n - 1) * (p ^ n).totient / 2) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have hodd : Odd (p ^ n) := hp_odd.pow
  have h0_nu : ¬ IsUnit (0 : ZMod (p ^ n)) := by
    rw [isUnit_zmod_primePow_iff_not_dvd hp hn, ZMod.val_zero]
    exact not_not.mpr (dvd_zero p)
  have h01 : (unitGraph (ZMod (p ^ n))).Adj 0 1 :=
    ⟨fun h ↦ h0_nu (h ▸ isUnit_one), by simp⟩
  have hto0 : ∀ z : ZMod (p ^ n), (unitGraph (ZMod (p ^ n))).Reachable z 0 := by
    intro z
    by_cases hz : IsUnit z
    · exact Adj.reachable ⟨fun h ↦ h0_nu (h ▸ hz), by simpa using hz⟩
    · have hpz : p ∣ z.val :=
        by_contra fun hnd ↦ hz ((isUnit_zmod_primePow_iff_not_dvd hp hn z).mpr hnd)
      have hnd1 : ¬ p ∣ z.val + 1 := fun hd ↦ hp.not_dvd_one ((Nat.dvd_add_right hpz).mp hd)
      have hz1_u : IsUnit (z + 1) := by
        have hu : IsUnit (((z.val + 1 : ℕ) : ZMod (p ^ n))) :=
          (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hnd1).symm.pow_right n)
        simpa [ZMod.natCast_zmod_val] using hu
      have hz1 : (unitGraph (ZMod (p ^ n))).Adj z 1 :=
        ⟨fun h ↦ hz (h ▸ isUnit_one), hz1_u⟩
      exact hz1.reachable.trans h01.symm.reachable
  have hconn : (unitGraph (ZMod (p ^ n))).Connected :=
    Connected.mk fun x y ↦ (hto0 x).trans (hto0 y).symm
  exact ⟨hconn, ZMod.card (p ^ n), card_edgeFinset_unitGraph_zmod_of_odd hodd⟩

/-- For an odd prime `p` and `1 ≤ n`, the unit graph of `ZMod (p ^ n)` has diameter at most `2`
and edge connectivity `(p ^ n).totient - 1`. -/
theorem unitGraph_primePow_diam_and_edgeConnectivity {p n : ℕ} (hp : p.Prime)
    (hp_odd : Odd p) (hn : 1 ≤ n) :
    (have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    (unitGraph (ZMod (p ^ n))).diam ≤ 2 ∧
      (unitGraph (ZMod (p ^ n))).edgeConnectivity = ((p ^ n).totient - 1 : ℕ) ∧
      (unitGraph (ZMod (p ^ n))).edgeConnectivity.toNat = (p ^ n).totient - 1) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h2 : 2 ≤ p ^ n := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have : Fact (1 < p ^ n) := ⟨by omega⟩
  have hodd : Odd (p ^ n) := hp_odd.pow
  have hconn := (unitGraph_primePow_connected_card hp hp_odd hn).1
  have hdiam : (unitGraph (ZMod (p ^ n))).diam ≤ 2 := diam_unitGraph_zmod_le_two_of_odd hodd
  obtain ⟨hec, hec_nat⟩ := chartrand_edgeConnectivity (unitGraph (ZMod (p ^ n))) hconn hdiam
  have hmin : (unitGraph (ZMod (p ^ n))).minDegree = (p ^ n).totient - 1 := by
    rw [minDegree_unitGraph_of_isUnit_two ((isUnit_two_zmod_iff_odd (p ^ n)).mpr hodd),
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact ⟨hdiam, by rw [hec, hmin], by rw [hec_nat, hmin]⟩

/-- For an odd prime `p` and `1 ≤ n` with `p ^ n ≠ 3`, the unit graph of `ZMod (p ^ n)` has
girth `3`. -/
theorem unitGraph_primePow_girth {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p) (hn : 1 ≤ n)
    (hne3 : p ^ n ≠ 3) :
    (unitGraph (ZMod (p ^ n))).girth = 3 := by
  have hodd : Odd (p ^ n) := hp_odd.pow
  have h2 : 2 ≤ p ^ n := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have hgt3 : 3 < p ^ n := by
    obtain ⟨k, hk⟩ := hodd
    omega
  exact girth_unitGraph_zmod_eq_three_of_odd_of_three_lt hodd hgt3

/-- For `1 ≤ n`, two vertices `x y : ZMod (2 ^ n)` are adjacent in `unitGraph (ZMod (2 ^ n))`
if and only if one is a unit and the other is a non-unit. -/
theorem unitGraph_twoPow_adj_iff {n : ℕ} (hn : 1 ≤ n) (x y : ZMod (2 ^ n)) :
    (unitGraph (ZMod (2 ^ n))).Adj x y ↔
      (IsUnit x ∧ ¬ IsUnit y) ∨ (¬ IsUnit x ∧ IsUnit y) := by
  rw [unitGraph_adj, isUnit_zmod_twoPow_iff_odd hn, isUnit_zmod_twoPow_iff_odd hn,
    isUnit_zmod_twoPow_iff_odd hn, even_add_mod_twoPow_iff hn x y]
  simp only [Nat.not_odd_iff_even]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Nat.not_odd_iff_even.mpr h2 h1
    · exact Nat.not_odd_iff_even.mpr h1 h2

/-- For `1 ≤ n`, the unit graph of `ZMod (2 ^ n)` is complete bipartite with parts consisting of
elements with even and odd `.val` respectively. -/
theorem unitGraph_twoPow_completeBipartite {n : ℕ} (hn : 1 ≤ n) :
    (unitGraph (ZMod (2 ^ n))).IsBipartiteWith {x : ZMod (2 ^ n) | Even x.val}
      {x : ZMod (2 ^ n) | Odd x.val} ∧
    ∀ x y : ZMod (2 ^ n), Even x.val → Odd y.val → (unitGraph (ZMod (2 ^ n))).Adj x y := by
  have heven : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  refine ⟨isBipartiteWith_unitGraph_zmod_of_even heven, fun x y hx hy ↦ ?_⟩
  rw [unitGraph_twoPow_adj_iff hn, isUnit_zmod_twoPow_iff_odd hn, isUnit_zmod_twoPow_iff_odd hn]
  exact Or.inr ⟨Nat.not_odd_iff_even.mpr hx, hy⟩

/-- For `1 ≤ n`, `unitGraph (ZMod (2 ^ n))` has `2 ^ n` vertices, `2 ^ (2 * (n - 1))` edges, and
edge connectivity `(2 ^ n).totient`. -/
theorem unitGraph_twoPow_card_edgeConnectivity {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (ZMod (2 ^ n)) = 2 ^ n ∧
      (unitGraph (ZMod (2 ^ n))).edgeFinset.card = 2 ^ (2 * (n - 1)) ∧
      (unitGraph (ZMod (2 ^ n))).edgeConnectivity = (2 ^ n).totient ∧
      (unitGraph (ZMod (2 ^ n))).edgeConnectivity.toNat = (2 ^ n).totient := by
  have heven : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have : Fact (1 < 2 ^ n) := ⟨by omega⟩
  have hconn := connected_unitGraph_zmod_of_even heven
  have hbip := (unitGraph_twoPow_completeBipartite hn).1.isBipartite
  have hdiam : (unitGraph (ZMod (2 ^ n))).diam ≤ 3 := diam_unitGraph_zmod_le_three_of_even heven
  obtain ⟨hec, hec_nat⟩ :=
    plesnikZnam_edgeConnectivity (unitGraph (ZMod (2 ^ n))) hconn hbip hdiam
  have hn2 : ¬ IsUnit (2 : ZMod (2 ^ n)) :=
    (isUnit_two_zmod_iff_odd (2 ^ n)).not.mpr (Nat.not_odd_iff_even.mpr heven)
  have hmin : (unitGraph (ZMod (2 ^ n))).minDegree = (2 ^ n).totient := by
    rw [minDegree_unitGraph_of_not_isUnit_two hn2, Nat.card_eq_fintype_card,
      ZMod.card_units_eq_totient]
  have hedge : (unitGraph (ZMod (2 ^ n))).edgeFinset.card = 2 ^ (2 * (n - 1)) := by
    rw [card_edgeFinset_unitGraph_zmod_of_even heven, Nat.totient_prime_pow Nat.prime_two hn]
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [hpow, show 2 - 1 = 1 by decide, mul_one, mul_comm (2 ^ (n - 1)) 2, mul_assoc,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2), ← pow_add, ← two_mul]
  exact ⟨ZMod.card (2 ^ n), hedge, by rw [hec, hmin], by rw [hec_nat, hmin]⟩

/-- For `2 ≤ n`, the complete bipartite unit graph `unitGraph (ZMod (2 ^ n))` has girth `4`. -/
theorem unitGraph_twoPow_girth {n : ℕ} (hn : 2 ≤ n) :
    (unitGraph (ZMod (2 ^ n))).girth = 4 := by
  have hn1 : 1 ≤ n := by omega
  have h4 : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  have : Fact (1 < 2 ^ n) := ⟨by omega⟩
  have hv0 : (0 : ZMod (2 ^ n)).val = 0 := ZMod.val_zero
  have hv1 : (1 : ZMod (2 ^ n)).val = 1 := ZMod.val_one (2 ^ n)
  have hv2 : (2 : ZMod (2 ^ n)).val = 2 := ZMod.val_ofNat_of_lt (n := 2 ^ n) (a := 2) (by omega)
  have hv3 : (3 : ZMod (2 ^ n)).val = 3 := ZMod.val_ofNat_of_lt (n := 2 ^ n) (a := 3) (by omega)
  have hcomp := (unitGraph_twoPow_completeBipartite hn1).2
  have hadj01 : (unitGraph (ZMod (2 ^ n))).Adj 0 1 :=
    hcomp 0 1 (by simp [hv0]) (by simp [hv1])
  have hadj12 : (unitGraph (ZMod (2 ^ n))).Adj 1 2 :=
    (hcomp 2 1 (by simp [hv2]) (by simp [hv1])).symm
  have hadj23 : (unitGraph (ZMod (2 ^ n))).Adj 2 3 :=
    hcomp 2 3 (by simp [hv2]) (by rw [hv3]; decide)
  have hadj30 : (unitGraph (ZMod (2 ^ n))).Adj 3 0 :=
    (hcomp 0 3 (by simp [hv0]) (by rw [hv3]; decide)).symm
  let w : (unitGraph (ZMod (2 ^ n))).Walk 0 0 :=
    .cons hadj01 (.cons hadj12 (.cons hadj23 (.cons hadj30 .nil)))
  have hw : w.IsCycle := by
    have h02 : (0 : ZMod (2 ^ n)) ≠ 2 := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [hv0, hv2] at hv
      omega
    have h13 : (1 : ZMod (2 ^ n)) ≠ 3 := fun h ↦ by
      have hv := congrArg ZMod.val h
      rw [hv1, hv3] at hv
      omega
    have h01 : (0 : ZMod (2 ^ n)) ≠ 1 := hadj01.ne
    have h12 : (1 : ZMod (2 ^ n)) ≠ 2 := hadj12.ne
    have h23 : (2 : ZMod (2 ^ n)) ≠ 3 := hadj23.ne
    have h30 : (3 : ZMod (2 ^ n)) ≠ 0 := hadj30.ne
    refine { edges_nodup := ?_, ne_nil := by simp [w], support_nodup := ?_ }
    · simp [w, h02, h02.symm, h12, h13, h23, h30, h01.symm, h30.symm]
    · simp [w, h02.symm, h12, h13, h23, h30, h01.symm]
  have hcyc : ¬ (unitGraph (ZMod (2 ^ n))).IsAcyclic := fun h ↦ h w hw
  have hle4 : (unitGraph (ZMod (2 ^ n))).girth ≤ 4 := hw.girth_le_length
  have hge3 : 3 ≤ (unitGraph (ZMod (2 ^ n))).girth := three_le_girth hcyc
  have hbip : (unitGraph (ZMod (2 ^ n))).IsBipartite :=
    (unitGraph_twoPow_completeBipartite hn1).1.isBipartite
  obtain ⟨u, c, hc, hclen⟩ := exists_girth_eq_length.mpr hcyc
  have heven_girth : Even (unitGraph (ZMod (2 ^ n))).girth :=
    hclen ▸ (SimpleGraph.isBipartite_iff_forall_walk_even_length).mp hbip u c
  obtain ⟨k, hk⟩ := heven_girth
  omega

/-- For an odd prime `p` and `1 ≤ n`, the binary incidence code of `unitGraph (ZMod (p ^ n))` has
parameters `[(p ^ n).totient * (p ^ n - 1) / 2, p ^ n - 1, (p ^ n).totient - 1]`. -/
theorem incidenceCode_primePow_parameters {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 1 ≤ n) :
    (have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    HasCodeParameters ((unitGraph (ZMod (p ^ n))).incidenceCode (ZMod 2))
      ((p ^ n).totient * (p ^ n - 1) / 2) (p ^ n - 1) ((p ^ n).totient - 1)) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have h2 : 2 ≤ p ^ n := hp.two_le.trans (Nat.le_self_pow (by omega) p)
  have : Fact (1 < p ^ n) := ⟨by omega⟩
  obtain ⟨hconn, hV, hE⟩ := unitGraph_primePow_connected_card hp hp_odd hn
  obtain ⟨_, _, hec⟩ := unitGraph_primePow_diam_and_edgeConnectivity hp hp_odd hn
  have hparams := (binary_incidenceCode_parameters (unitGraph (ZMod (p ^ n))) hconn).1
  rwa [hE, mul_comm (p ^ n - 1), hV, hec] at hparams

/-- For `1 ≤ n` and any prime `q`, the `q`-ary incidence code of `unitGraph (ZMod (2 ^ n))` has
parameters `[2 ^ (2 * (n - 1)), 2 ^ n - 1, 2 ^ (n - 1)]`. -/
theorem incidenceCode_twoPow_parameters {n : ℕ} (hn : 1 ≤ n) (q : ℕ) [Fact q.Prime] :
    HasCodeParameters ((unitGraph (ZMod (2 ^ n))).incidenceCode (ZMod q))
      (2 ^ (2 * (n - 1))) (2 ^ n - 1) (2 ^ (n - 1)) := by
  have heven : Even (2 ^ n) := even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega))
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have : Fact (1 < 2 ^ n) := ⟨by omega⟩
  have hconn := connected_unitGraph_zmod_of_even heven
  have hbip := (unitGraph_twoPow_completeBipartite hn).1.isBipartite
  obtain ⟨hV, hE, _, hec⟩ := unitGraph_twoPow_card_edgeConnectivity hn
  have hparams := (bipartite_incidenceCode_parameters (unitGraph (ZMod (2 ^ n))) hconn hbip q).1
  rwa [hE, hV, hec, Nat.totient_prime_pow Nat.prime_two hn, show 2 - 1 = 1 by decide,
    mul_one] at hparams

/-- For an odd prime `p` and `1 ≤ n` with `p ^ n ≠ 3`, the Euclidean dual of the binary incidence
code of `unitGraph (ZMod (p ^ n))` has parameters
`[(p ^ n - 1) * (p ^ n).totient / 2, (p ^ n - 1) * ((p ^ n).totient - 2) / 2, 3]`. -/
theorem dual_incidenceCode_primePow_parameters {p n : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hn : 1 ≤ n) (hne3 : p ^ n ≠ 3) :
    (have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    HasCodeParameters ((unitGraph (ZMod (p ^ n))).incidenceCode (ZMod 2)).euclideanDual
      ((p ^ n - 1) * (p ^ n).totient / 2) ((p ^ n - 1) * ((p ^ n).totient - 2) / 2) 3) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  obtain ⟨_, _, hE⟩ := unitGraph_primePow_connected_card hp hp_odd hn
  obtain ⟨hlen, hdim, _⟩ := incidenceCode_primePow_parameters hp hp_odd hn
  have hgirth := unitGraph_primePow_girth hp hp_odd hn hne3
  have hcyc : ¬ (unitGraph (ZMod (p ^ n))).IsAcyclic := fun h ↦ by
    rw [h.girth_eq_zero] at hgirth
    omega
  have hdist := dual_incidenceCode_hammingMinDist (unitGraph (ZMod (p ^ n))) hcyc 2 (Or.inl rfl)
  rw [hgirth] at hdist
  have hdual_dim : Module.finrank (ZMod 2)
      ((unitGraph (ZMod (p ^ n))).incidenceCode (ZMod 2)).euclideanDual =
      (p ^ n - 1) * ((p ^ n).totient - 2) / 2 := by
    rw [dual_finrank_eq, hlen, hdim]
    have htot_eq : (p ^ n).totient = p ^ (n - 1) * (p - 1) := Nat.totient_prime_pow hp hn
    have hpm1_even : Even (p - 1) := by
      obtain ⟨k, hk⟩ := hp_odd
      exact ⟨k, by omega⟩
    have htot_even : Even (p ^ n).totient := by
      rw [htot_eq]
      exact hpm1_even.mul_left _
    obtain ⟨m, hm⟩ := htot_even
    rw [hm, show m + m - 2 = 2 * (m - 1) by omega, show m + m = 2 * m by omega,
      show 2 * m * (p ^ n - 1) = 2 * ((p ^ n - 1) * m) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show (p ^ n - 1) * (2 * (m - 1)) = 2 * ((p ^ n - 1) * (m - 1)) by ring,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2),
      show (p ^ n - 1) * m - (p ^ n - 1) = (p ^ n - 1) * m - (p ^ n - 1) * 1 by rw [mul_one],
      ← Nat.mul_sub_left_distrib]
  exact ⟨(Fintype.card_coe _).trans hE, hdual_dim, hdist⟩

/-- For `2 ≤ n` and any prime `q`, the Euclidean dual of the `q`-ary incidence code of
`unitGraph (ZMod (2 ^ n))` has parameters
`[2 ^ (2 * (n - 1)), 2 ^ n * (2 ^ (n - 2) - 1) + 1, 4]`. -/
theorem dual_incidenceCode_twoPow_parameters {n : ℕ} (hn : 2 ≤ n) (q : ℕ) [Fact q.Prime] :
    HasCodeParameters ((unitGraph (ZMod (2 ^ n))).incidenceCode (ZMod q)).euclideanDual
      (2 ^ (2 * (n - 1))) (2 ^ n * (2 ^ (n - 2) - 1) + 1) 4 := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlen, hdim, _⟩ := incidenceCode_twoPow_parameters hn1 q
  have hgirth := unitGraph_twoPow_girth hn
  have hcyc : ¬ (unitGraph (ZMod (2 ^ n))).IsAcyclic := fun h ↦ by
    rw [h.girth_eq_zero] at hgirth
    omega
  have hdist := dual_incidenceCode_hammingMinDist (unitGraph (ZMod (2 ^ n))) hcyc q
    (Or.inr (by rw [hgirth]; decide))
  rw [hgirth] at hdist
  have hdual_dim : Module.finrank (ZMod q)
      ((unitGraph (ZMod (2 ^ n))).incidenceCode (ZMod q)).euclideanDual =
      2 ^ n * (2 ^ (n - 2) - 1) + 1 := by
    rw [dual_finrank_eq, hlen, hdim]
    have hpow1 : 2 ^ (2 * (n - 1)) = 2 ^ n * 2 ^ (n - 2) := by
      rw [← pow_add]
      congr 1
      omega
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    have h2 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_pow _ _ (by decide)
    have hsub_le : 2 ^ n - 1 ≤ 2 ^ n := Nat.sub_le _ _
    have hle : 2 ^ n - 1 ≤ 2 ^ n * 2 ^ (n - 2) := by nlinarith
    rw [hpow1]
    zify [hle, h1, h2]
    ring
  exact ⟨(Fintype.card_coe _).trans (unitGraph_twoPow_card_edgeConnectivity hn1).2.1,
    hdual_dim, hdist⟩

end Papers.arxiv_2307_05169
