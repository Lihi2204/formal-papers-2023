module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Bašić, Aleksandar Ilić, Aleksandar
   Stamenković, "Maximal diameter of integral circulant graphs", arXiv:2307.09081,
   https://arxiv.org/abs/2307.09081v1, DOI: https://doi.org/10.1016/j.ic.2024.105208. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Papers.arxiv_2307_09081.FullRankExtremal
public import Papers.arxiv_2307_09081.SpecialFamilies

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2307_09081.SubRankBound

/-!
# Generator Diameter Bounds and Coprime Extension Maximal Theorems

This module formalizes Theorem 1.1 and Eq. (1) (`\label{enq:main}`, Section 1) together with
Theorem 3.6 and the `2k + 1` extremal characterization (Section 3, lines
1016–1038) of Milan Bašić, Aleksandar Ilić, and Aleksandar Stamenković, *Maximal diameter of
integral circulant graphs* (`arXiv:2307.09081v1`, `arXiv:2307.09081`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_09081.addSubgroup_closure_eq_top_iff_gcd_eq_one`,
  `Papers.arxiv_2307_09081.addSubgroup_closure_eq_top_iff_connected`,
  `Papers.arxiv_2307_09081.exists_min_additive_generating_subset`,
  `Papers.arxiv_2307_09081.saxena_severini_shparlinski_generator_bounds`: equivalence between
  generating `ZMod n` additively and `D.gcd id = 1`, existence of a minimal generating subset,
  and Theorem 1.1 (`t ≤ diam ≤ 2 * t + 1`).
* `Papers.arxiv_2307_09081.diam_icgGraph_le_two_mul_card_add_one`,
  `Papers.arxiv_2307_09081.two_le_diam_icgGraph_iff`,
  `Papers.arxiv_2307_09081.diam_icgGraph_two_one`: Eq. (1) upper bound, sharp `2 ≤ diam`
  characterization (`D ⊂ n.properDivisors`), and `n = 2, D = {1}` boundary counterexample.
* `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_le_maxDiamBound`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_maxDiamBound_iff`: Theorem 3.6.
* `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_le_two_mul_card_add_one`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_two_mul_card_add_one_iff_of_two_lt_diam`,
  `Papers.arxiv_2307_09081.diam_icgGraph_mul_coprime_eq_two_mul_card_add_one_iff_of_two_le_card`:
  `2k + 1` coprime extension bound and exact equality characterizations.
* `Papers.arxiv_2307_09081.counterexample_two_k_add_one_three_two`,
  `Papers.arxiv_2307_09081.counterexample_two_k_add_one_two_three`: `k = 1` boundary notes for
  lines 1031–1038.

## Source correspondence

* `elsarticle-template-1-num.tex`, Section 1 (lines 308–318),
  Theorem 1.1 and Eq. (1).
* Section 3, Theorem 3.6 (`\label{thm:main}`, lines 1016–1024) and the `2k + 1` characterization
  (lines 1030–1038).
-/

public section

namespace Papers.arxiv_2307_09081

open SimpleGraph

/-! ### 1. Theorem 1.1 and Eq. (1): Additive Generator Diameter Bounds -/

private lemma exists_fin_enum_cm {α : Type*} [DecidableEq α] (S : Finset α) :
    ∃ f : Fin S.card → α, Finset.univ.image f = S := by
  let e : Fin S.card ≃ S := S.equivFin.symm
  refine ⟨fun i ↦ (e i).1, ?_⟩
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩

private lemma two_le_of_two_lt_diam {n : ℕ} [NeZero n] {D : Set ℕ}
    (hd : 2 < (icgGraph n D).diam) : 2 ≤ n := by
  by_contra hlt
  have hn1 : n = 1 := by have := NeZero.pos n; omega
  subst hn1
  have hconn : (icgGraph 1 D).Connected :=
    ⟨fun u v ↦ by rw [Subsingleton.elim u v]⟩
  have hsub : (icgGraph 1 D).diam ≤ 0 :=
    (diam_icgGraph_le_iff_forall_dist_zero_le hconn 0).mpr fun l ↦ by
      rw [Subsingleton.elim l 0]; simp
  omega

/-- For `2 ≤ n` (`[NeZero n]`) and `D ⊆ n.properDivisors`, the image of `D` in `ZMod n` generates
`ZMod n` additively if and only if `D.gcd id = 1` (equivalently, `icgGraph n D` is connected). -/
theorem addSubgroup_closure_eq_top_iff_gcd_eq_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) :
    AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (D : Set ℕ)) = ⊤ ↔ D.gcd id = 1 := by
  let S : Set (ZMod n) := (fun d : ℕ ↦ (d : ZMod n)) '' (D : Set ℕ)
  constructor
  · intro htop
    have h1_mem : (1 : ZMod n) ∈ AddSubgroup.closure S := by rw [htop]; trivial
    have hD_ne : D.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      subst hemp
      simp only [Finset.coe_empty, Set.image_empty, AddSubgroup.closure_empty, S] at h1_mem
      have h10 : (1 : ZMod n) = 0 := AddSubgroup.mem_bot.mp h1_mem
      let _ : Fact (1 < n) := ⟨by omega⟩
      exact one_ne_zero h10
    obtain ⟨d₀, hd₀⟩ := hD_ne
    have hgn : D.gcd id ∣ n := (Finset.gcd_dvd hd₀).trans (Nat.mem_properDivisors.mp (hD hd₀)).1
    let g := D.gcd id
    let φ : ZMod n →+ ZMod g := (ZMod.castHom hgn (ZMod g)).toAddMonoidHom
    have hS_le : AddSubgroup.closure S ≤ φ.ker := by
      rw [AddSubgroup.closure_le]
      intro x hx
      obtain ⟨d, hd, rfl⟩ := hx
      change φ (d : ZMod n) = 0
      simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_natCast]
      exact (ZMod.natCast_eq_zero_iff d g).mpr (Finset.gcd_dvd hd)
    have h1_ker : (1 : ZMod g) = 0 := by
      have hmem := hS_le h1_mem
      change φ (1 : ZMod n) = 0 at hmem
      simpa only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_one] using hmem
    have hg0 : g ≠ 0 := fun h0 ↦ by
      have h0' : D.gcd id = 0 := h0
      rw [h0', zero_dvd_iff] at hgn; omega
    by_contra hg1
    let _ : Fact (1 < g) := ⟨by omega⟩
    exact one_ne_zero h1_ker
  · intro hgcd
    have hconn : (icgGraph n (D : Set ℕ)).Connected :=
      (icgGraph_connected_iff_gcd_eq_one hn hD).mpr hgcd
    obtain ⟨x, hsum, hgcd_x⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 1)
    have hx_mem : ∀ i, (x i : ZMod n) ∈ AddSubgroup.closure S := fun i ↦ by
      let di := Int.gcd (x i) n
      have hdi_D : di ∈ D := hgcd_x i
      obtain ⟨c, hc⟩ := Int.gcd_dvd_left (x i) n
      have hcast : (x i : ZMod n) = c • (di : ZMod n) := by
        rw [hc, Int.cast_mul, Int.cast_natCast, mul_comm, zsmul_eq_mul]
      have hdi_mem : (di : ZMod n) ∈ AddSubgroup.closure S :=
        AddSubgroup.subset_closure ⟨di, hdi_D, rfl⟩
      rw [hcast]
      exact AddSubgroup.zsmul_mem _ hdi_mem c
    have h1_mem : (1 : ZMod n) ∈ AddSubgroup.closure S := by
      rw [← hsum]; exact AddSubgroup.sum_mem _ fun i _ ↦ hx_mem i
    rw [eq_top_iff]
    intro z _
    have hz : z = z.val • (1 : ZMod n) := by simp
    rw [hz]
    exact AddSubgroup.nsmul_mem _ h1_mem z.val

/-- Equivalence between `icgGraph n D` connectedness and additive generation of `ZMod n` by
`D`. -/
theorem addSubgroup_closure_eq_top_iff_connected {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) :
    AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (D : Set ℕ)) = ⊤ ↔
      (icgGraph n (D : Set ℕ)).Connected :=
  (addSubgroup_closure_eq_top_iff_gcd_eq_one hn hD).trans
    (icgGraph_connected_iff_gcd_eq_one hn hD).symm

/-- Every connected divisor system `D ⊆ n.properDivisors` (`2 ≤ n`) admits an additive-generating
subset `D' ⊆ D` of minimum cardinality. -/
theorem exists_min_additive_generating_subset {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    ∃ D' ⊆ D, AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (D' : Set ℕ)) = ⊤ ∧
      ∀ S ⊆ D, AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (S : Set ℕ)) = ⊤ →
        D'.card ≤ S.card := by
  classical
  let P : Finset ℕ → Prop := fun S ↦ S ⊆ D ∧
    AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (S : Set ℕ)) = ⊤
  have hex : ∃ S ∈ D.powerset, P S :=
    ⟨D, Finset.mem_powerset.mpr subset_rfl, subset_rfl,
      (addSubgroup_closure_eq_top_iff_connected hn hD).mpr hconn⟩
  let G := D.powerset.filter P
  have hG_ne : G.Nonempty := let ⟨S, hSp, hPS⟩ := hex; ⟨S, Finset.mem_filter.mpr ⟨hSp, hPS⟩⟩
  obtain ⟨D', hD'_mem, hD'_min⟩ := G.exists_min_image Finset.card hG_ne
  obtain ⟨_, hsub, hgen⟩ := Finset.mem_filter.mp hD'_mem
  refine ⟨D', hsub, hgen, fun S hSD hSgen ↦ ?_⟩
  exact hD'_min S (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSD, hSD, hSgen⟩)

/-- Theorem 1.1 (Saxena, Severini, and Shparlinski 2007): if `D' ⊆ D ⊆ n.properDivisors` is a
minimum-cardinality subset of `D` generating `ZMod n` additively, then
`D'.card ≤ (icgGraph n D).diam ≤ 2 * D'.card + 1`. -/
theorem saxena_severini_shparlinski_generator_bounds {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D D' : Finset ℕ} (hD : D ⊆ n.properDivisors) (hD' : D' ⊆ D)
    (hgen : AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (D' : Set ℕ)) = ⊤)
    (hmin : ∀ S ⊆ D, AddSubgroup.closure ((fun d : ℕ ↦ (d : ZMod n)) '' (S : Set ℕ)) = ⊤ →
      D'.card ≤ S.card) :
    D'.card ≤ (icgGraph n (D : Set ℕ)).diam ∧
      (icgGraph n (D : Set ℕ)).diam ≤ 2 * D'.card + 1 := by
  classical
  have hD'_sub : D' ⊆ n.properDivisors := hD'.trans hD
  have hconn' : (icgGraph n (D' : Set ℕ)).Connected :=
    (addSubgroup_closure_eq_top_iff_connected hn hD'_sub).mp hgen
  have hconn : (icgGraph n (D : Set ℕ)).Connected :=
    (icgGraph_connected_iff_gcd_eq_one hn hD).mpr
      (Nat.dvd_one.mp (by
        have hgcd' := (icgGraph_connected_iff_gcd_eq_one hn hD'_sub).mp hconn'
        simpa [hgcd'] using Finset.gcd_mono (f := id) hD'))
  constructor
  · obtain ⟨x, hsum, hgcd_x⟩ := exists_int_steps_eq_dist_of_reachable (hconn 0 1)
    let S := Finset.univ.image fun i ↦ Int.gcd (x i) n
    have hS_sub : S ⊆ D := Finset.image_subset_iff.mpr fun i _ ↦ hgcd_x i
    have hS_card : S.card ≤ (icgGraph n (D : Set ℕ)).diam :=
      Finset.card_image_le.trans ((Finset.card_fin _).le.trans
        (dist_le_diam (connected_iff_ediam_ne_top.mp hconn)))
    have hpos_dist : 0 < (icgGraph n (D : Set ℕ)).dist 0 1 := by
      let _ : Fact (1 < n) := ⟨by omega⟩
      exact hconn.pos_dist_of_ne zero_ne_one
    have hS_gcd : S.gcd id = 1 := by
      let g := S.gcd id
      have h0 : Fin ((icgGraph n (D : Set ℕ)).dist 0 1) := ⟨0, hpos_dist⟩
      have hgi₀ : g ∣ Int.gcd (x h0) n :=
        Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hgn : g ∣ n := hgi₀.trans (Nat.mem_properDivisors.mp (hD (hgcd_x h0))).1
      have hg_x : ∀ i, (g : ℤ) ∣ x i := fun i ↦
        (Int.ofNat_dvd.mpr (Finset.gcd_dvd (Finset.mem_image_of_mem _ (Finset.mem_univ _)))).trans
          (Int.gcd_dvd_left (x i) n)
      have hn_sub : (n : ℤ) ∣ (∑ i, x i) - 1 := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_sum, hsum, Int.cast_one,
          sub_self]
      exact Nat.dvd_one.mp (Int.ofNat_dvd.mp (by
        have h1_eq : (∑ i, x i) - ((∑ i, x i) - 1) = (1 : ℤ) := by ring
        change (g : ℤ) ∣ (1 : ℤ)
        rw [← h1_eq]
        exact dvd_sub (Finset.dvd_sum fun i _ ↦ hg_x i)
          ((Int.ofNat_dvd.mpr hgn).trans hn_sub)))
    have hS_gen := (addSubgroup_closure_eq_top_iff_gcd_eq_one hn (hS_sub.trans hD)).mpr hS_gcd
    exact (hmin S hS_sub hS_gen).trans hS_card
  · obtain ⟨d, hd_img⟩ := exists_fin_enum_cm D'
    have hmono := diam_icgGraph_le_of_subset (Finset.coe_subset.mpr hD') hconn'
    rcases Nat.even_or_odd n with heven | hodd
    · exact hmono.trans (diam_icgGraph_le_two_mul_add_one_of_even hn heven hD'_sub hconn' hd_img)
    · exact hmono.trans
        ((diam_icgGraph_le_two_mul_of_odd hn hodd hD'_sub hconn' hd_img).trans (by omega))

/-- Upper bound of Eq. (1): for every `2 ≤ n` (`[NeZero n]`) and connected
`D ⊆ n.properDivisors`, `(icgGraph n D).diam ≤ 2 * D.card + 1`. -/
theorem diam_icgGraph_le_two_mul_card_add_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    (icgGraph n (D : Set ℕ)).diam ≤ 2 * D.card + 1 := by
  obtain ⟨D', hD', hgen, hmin⟩ := exists_min_additive_generating_subset hn hD hconn
  exact (saxena_severini_shparlinski_generator_bounds hn hD hD' hgen hmin).2.trans
    (by have := Finset.card_le_card hD'; omega)

/-- Sharpness equivalence for the lower bound of Eq. (1): for `2 ≤ n` and
connected `D ⊆ n.properDivisors`, `2 ≤ (icgGraph n D).diam` holds if and only if
`D ⊂ n.properDivisors`. -/
theorem two_le_diam_icgGraph_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) (hconn : (icgGraph n (D : Set ℕ)).Connected) :
    2 ≤ (icgGraph n (D : Set ℕ)).diam ↔ D ⊂ n.properDivisors := by
  constructor
  · intro h2
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hD, fun heq ↦ ?_⟩
    subst heq
    rw [diam_icgGraph_properDivisors hn] at h2
    omega
  · intro hssub
    obtain ⟨d, hd_prop, hd_not⟩ := Finset.exists_of_ssubset hssub
    obtain ⟨hd_dvd, hd_lt⟩ := Nat.mem_properDivisors.mp hd_prop
    refine (le_dist_zero_of_forall_lt_int_steps hconn (l := (d : ZMod n))
      fun m hm x hx hsum ↦ ?_).trans (dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
      have hd0 : d % n = 0 := by simpa [ZMod.val_natCast] using congrArg ZMod.val hsum.symm
      rw [Nat.mod_eq_of_lt hd_lt] at hd0
      have := Nat.pos_of_dvd_of_pos hd_dvd (NeZero.pos n); omega
    · rw [Fin.sum_univ_one] at hsum; have hg := hx 0
      rw [← nat_gcd_zmod_intCast (n := n) (x 0), hsum, ZMod.val_natCast_of_lt hd_lt,
        Nat.gcd_eq_left hd_dvd] at hg
      exact hd_not hg

/-- Boundary counterexample for Eq. (1): at `n = 2` and `D = {1}`,
`(icgGraph 2 {1}).diam = 1 < 2`. -/
theorem diam_icgGraph_two_one : (icgGraph 2 ({1} : Set ℕ)).diam = 1 := by
  have heq : ({1} : Set ℕ) = ((2 : ℕ).properDivisors : Set ℕ) := by
    rw [← Finset.coe_singleton]
    exact congrArg (fun S : Finset ℕ ↦ (S : Set ℕ)) (by decide)
  rw [heq]
  exact diam_icgGraph_properDivisors (m := 2) le_rfl

/-! ### 2. Theorem 3.6 and the `2k + 1` Coprime Extension Characterization -/

private lemma maxDiamBound_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ maxDiamBound n := by
  rw [maxDiamBound_def]
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hpf : n.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, by omega⟩⟩
  have hpos := Finset.card_pos.mpr hpf
  omega

private lemma maxDiamBound_eq_one_iff {n : ℕ} (hn : 2 ≤ n) :
    maxDiamBound n = 1 ↔ n.Prime := by
  constructor
  · rw [maxDiamBound_def]
    intro heq
    obtain ⟨p₀, hp₀_prime, hp₀_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have hpf : n.primeFactors.Nonempty :=
      ⟨p₀, Nat.mem_primeFactors.mpr ⟨hp₀_prime, hp₀_dvd, by omega⟩⟩
    have hcard1 : n.primeFactors.card = 1 := by have := Finset.card_pos.mpr hpf; omega
    have hfilt0 : (n.primeFactors.filter (fun p ↦ 1 < padicValNat p n)).card = 0 := by omega
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
    have hp_pf : p ∈ n.primeFactors := hp ▸ Finset.mem_singleton_self p
    have hp_pr := Nat.prime_of_mem_primeFactors hp_pf
    have hnot_gt : ¬ 1 < padicValNat p n := fun hgt ↦ by
      have hmem : p ∈ n.primeFactors.filter (fun q ↦ 1 < padicValNat q n) :=
        Finset.mem_filter.mpr ⟨hp_pf, hgt⟩
      rw [Finset.card_eq_zero.mp hfilt0] at hmem; simp at hmem
    have hval1 : padicValNat p n = 1 := by
      have hpos : 1 ≤ padicValNat p n := by
        rw [Nat.padicValNat_def, ← Nat.factorization_def n hp_pr]
        exact hp_pr.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_pf)
      omega
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    let m := n / p
    have hm_mul : p * m = n := Nat.mul_div_cancel' hpn
    rcases eq_or_ne m 1 with hm1 | hm_ne1
    · rw [← hm_mul, hm1, mul_one]; exact hp_pr
    · exfalso
      obtain ⟨q, hq_pr, hq_dvd⟩ := Nat.exists_prime_and_dvd hm_ne1
      have hq_pf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hq_pr, hq_dvd.trans (hm_mul ▸ dvd_mul_left m p), by omega⟩
      have hqp : q = p := Finset.mem_singleton.mp (hp ▸ hq_pf)
      have hsq : p ^ 2 ∣ n := by
        rw [sq, ← hm_mul]; exact Nat.mul_dvd_mul_left p (hqp ▸ hq_dvd)
      rw [Nat.padicValNat_def, ← Nat.factorization_def n hp_pr] at hval1
      have := (hp_pr.pow_dvd_iff_le_factorization (by omega)).mp hsq
      omega
  · intro hp
    rw [maxDiamBound_prime hp]

/-- Theorem 3.6, upper bound: for `2 < (icgGraph n D).diam`, `1 < n'`,
`Nat.Coprime n n'`, and a full-rank private-prime divisor set `D`,
`(icgGraph (n * n') D).diam ≤ maxDiamBound (n * n')`. -/
theorem diam_icgGraph_mul_coprime_le_maxDiamBound {n n' : ℕ} [NeZero n] [NeZero n']
    (hn' : 1 < n') (hcop : Nat.Coprime n n') {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    {d p : Fin n.primeFactors.card → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (hdiam : 2 < (icgGraph n (D : Set ℕ)).diam) :
    (icgGraph (n * n') (D : Set ℕ)).diam ≤ maxDiamBound (n * n') := by
  have hn : 2 ≤ n := two_le_of_two_lt_diam hdiam
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have h1 := diam_icgGraph_mul_coprime_of_two_lt hn hn' hcop hD hconn hdiam
  have h2 := diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div
  have h3 := maxDiamBound_coprime_mul hcop (by omega) (by omega)
  have h4 := maxDiamBound_ge_one (by omega : 2 ≤ n')
  rw [h1, h3]; split_ifs <;> omega

/-- Theorem 3.6, equality characterization: when `2 < (icgGraph n D).diam`,
`1 < n'`, `Nat.Coprime n n'`, and `D` is full-rank private-prime for `n`,
`(icgGraph (n * n') D).diam = maxDiamBound (n * n')` if and only if `n' = 2`, `Odd n`,
`∀ x ∈ D, Odd x`, and `FullRankExtremalCondI n d p`. -/
theorem diam_icgGraph_mul_coprime_eq_maxDiamBound_iff {n n' : ℕ} [NeZero n] [NeZero n']
    (hn' : 1 < n') (hcop : Nat.Coprime n n') {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    {d p : Fin n.primeFactors.card → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i)
    (hdiam : 2 < (icgGraph n (D : Set ℕ)).diam) :
    (icgGraph (n * n') (D : Set ℕ)).diam = maxDiamBound (n * n') ↔
      n' = 2 ∧ Odd n ∧ (∀ x ∈ D, Odd x) ∧ FullRankExtremalCondI n d p := by
  have hn : 2 ≤ n := two_le_of_two_lt_diam hdiam
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hcop_ext := diam_icgGraph_mul_coprime_of_two_lt hn hn' hcop hD hconn hdiam
  have hle_n := diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div
  have hmul := maxDiamBound_coprime_mul hcop (by omega : n ≠ 0) (by omega : n' ≠ 0)
  have hge1 := maxDiamBound_ge_one (by omega : 2 ≤ n')
  constructor
  · intro heq
    rw [hcop_ext, hmul] at heq
    have heven' : Even n' := by by_contra hno; simp [hno] at heq; omega
    have hodd_n : Odd n := by
      rcases Nat.even_or_odd n with he | ho
      · exfalso
        have h2d : 2 ∣ Nat.gcd n n' :=
          Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp heven')
        rw [hcop.gcd_eq_one] at h2d; omega
      · exact ho
    have hr1 : maxDiamBound n' = 1 := by simp [heven'] at heq; omega
    have hn'_prime : n'.Prime := (maxDiamBound_eq_one_iff (by omega : 2 ≤ n')).mp hr1
    have hn'_two : n' = 2 := by
      rcases hn'_prime.eq_two_or_odd' with rfl | hodd'
      · rfl
      · exfalso
        obtain ⟨k, hk⟩ := even_iff_two_dvd.mp heven'
        obtain ⟨m, hm⟩ := hodd'
        omega
    have hdiam_n : (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by
      simp [heven', hr1] at heq
      omega
    have hcond := (diam_icgGraph_eq_maxDiamBound_iff_of_full_rank hn hD hd_img hp_mem hp_inj
      h_nondiv h_div).mp hdiam_n
    have hI : FullRankExtremalCondI n d p := hcond.elim id fun hII ↦ by
      have h4 := ((FullRankExtremalCondII_def n d p).mp hII).1
      obtain ⟨k, hk⟩ := hodd_n; omega
    have hodd_D : ∀ x ∈ D, Odd x := fun x hx ↦
      Odd.of_dvd_nat hodd_n (Nat.mem_properDivisors.mp (hD hx)).1
    exact ⟨hn'_two, hodd_n, hodd_D, hI⟩
  · rintro ⟨rfl, _, _, hI⟩
    have hdiam_eq := diam_eq_maxDiamBound_of_condI hn hD hd_img hp_mem hp_inj h_nondiv h_div hI
    rw [hcop_ext, hmul, maxDiamBound_prime Nat.prime_two, hdiam_eq]
    simp [even_iff_two_dvd]

/-- Unconditional upper bound from lines 1031–1034: for any `2 ≤ n`, `1 < n'`, `Nat.Coprime n n'`,
and full-rank private-prime `D ⊆ n.properDivisors`,
`(icgGraph (n * n') D).diam ≤ 2 * n.primeFactors.card + 1`. -/
theorem diam_icgGraph_mul_coprime_le_two_mul_card_add_one {n n' : ℕ} [NeZero n] [NeZero n']
    (hn : 2 ≤ n) (hn' : 1 < n') (_hcop : Nat.Coprime n n') {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i) :
    (icgGraph (n * n') (D : Set ℕ)).diam ≤ 2 * n.primeFactors.card + 1 := by
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hconn' := icgGraph_mul_connected hn hn' hD hconn
  have hD' : D ⊆ (n * n').properDivisors := subset_properDivisors_mul (by omega) hn' hD
  have hle : D.card ≤ n.primeFactors.card :=
    hd_img ▸ Finset.card_image_le.trans (Finset.card_fin _).le
  have hn2' : 2 ≤ n * n' := hn.trans (Nat.le_mul_of_pos_right n (by omega))
  exact (diam_icgGraph_le_two_mul_card_add_one hn2' hD' hconn').trans (by omega)

private lemma full_rank_two_le_card_of_two_lt_diam {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (hdiam : 2 < (icgGraph n (D : Set ℕ)).diam) :
    2 ≤ n.primeFactors.card := by
  have h := diam_icgGraph_le_two_mul_card_of_full_rank hn hD hd_img hp_mem hp_inj h_nondiv h_div
  omega

/-- Coprime-extension `2k + 1` characterization (Section 3, lines 1030–1038) under
`2 ≤ n.primeFactors.card`: `(icgGraph (n * n') D).diam = 2 * n.primeFactors.card + 1` if and only
if `Even n'`, every `d i` is odd, and `(p j) ^ 2 ∣ d i` for all `i ≠ j` (equivalently `Even n'`,
`Odd n`, `∀ j, 1 < padicValNat (p j) n`, and `FullRankExtremalCondI n d p`). -/
theorem diam_icgGraph_mul_coprime_eq_two_mul_card_add_one_iff_of_two_le_card {n n' : ℕ}
    [NeZero n] [NeZero n'] (hn : 2 ≤ n) (hn' : 1 < n') (hcop : Nat.Coprime n n')
    (hk2 : 2 ≤ n.primeFactors.card) {D : Finset ℕ} (hD : D ⊆ n.properDivisors)
    {d p : Fin n.primeFactors.card → ℕ} (hd_img : Finset.univ.image d = D)
    (hp_mem : ∀ i, p i ∈ n.primeFactors) (hp_inj : Function.Injective p)
    (h_nondiv : ∀ i, ¬ p i ∣ d i) (h_div : ∀ i j, j ≠ i → p j ∣ d i) :
    ((icgGraph (n * n') (D : Set ℕ)).diam = 2 * n.primeFactors.card + 1 ↔
        Even n' ∧ Odd n ∧ (∀ j, 1 < padicValNat (p j) n) ∧ FullRankExtremalCondI n d p) ∧
      ((icgGraph (n * n') (D : Set ℕ)).diam = 2 * n.primeFactors.card + 1 ↔
        Even n' ∧ (∀ i, Odd (d i)) ∧ (∀ i j, j ≠ i → (p j) ^ 2 ∣ d i)) := by
  have hconn := icgGraph_connected_of_full_rank_private hn hD hd_img hp_mem hp_inj h_nondiv
  have hd0 : ∀ i, d i ≠ 0 := fun i ↦ (Nat.pos_of_dvd_of_pos
    (Nat.mem_properDivisors.mp (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1
      (by omega)).ne'
  have heq_cond : (Even n' ∧ Odd n ∧ (∀ j, 1 < padicValNat (p j) n) ∧
        FullRankExtremalCondI n d p) ↔
      (Even n' ∧ (∀ i, Odd (d i)) ∧ (∀ i j, j ≠ i → (p j) ^ 2 ∣ d i)) := by
    constructor
    · rintro ⟨heven', hodd_n, hα, hI⟩
      refine ⟨heven', fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hd_dvd : d i ∣ n := (Nat.mem_properDivisors.mp
          (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1
        exact Odd.of_dvd_nat hodd_n hd_dvd
      · have hpj := Nat.prime_of_mem_primeFactors (hp_mem j)
        have hlt := (FullRankExtremalCondI_def n d p).mp hI j (hα j) i hij.symm
        rw [Nat.padicValNat_def, ← Nat.factorization_def (d i) hpj] at hlt
        exact (hpj.pow_dvd_iff_le_factorization (hd0 i)).mpr hlt
    · rintro ⟨heven', hodd_d, hsq⟩
      have hodd_n : Odd n := by
        rcases Nat.even_or_odd n with he | ho
        · exfalso
          have h2d : 2 ∣ Nat.gcd n n' :=
            Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp heven')
          rw [hcop.gcd_eq_one] at h2d; omega
        · exact ho
      have hα : ∀ j, 1 < padicValNat (p j) n := fun j ↦ by
        obtain ⟨i, hi_ne⟩ : ∃ i : Fin n.primeFactors.card, i ≠ j := by
          by_cases hj0 : j.1 = 0
          · refine ⟨⟨1, by omega⟩, fun h ↦ ?_⟩
            have := congrArg Fin.val h; dsimp at this; omega
          · refine ⟨⟨0, by omega⟩, fun h ↦ ?_⟩
            have := congrArg Fin.val h; dsimp at this; omega
        have hsq_n : (p j) ^ 2 ∣ n := (hsq i j hi_ne.symm).trans (Nat.mem_properDivisors.mp
          (hD (hd_img ▸ Finset.mem_image_of_mem d (Finset.mem_univ i)))).1
        have hpj := Nat.prime_of_mem_primeFactors (hp_mem j)
        rw [Nat.padicValNat_def, ← Nat.factorization_def n hpj]
        have := (hpj.pow_dvd_iff_le_factorization (by omega)).mp hsq_n; omega
      have hI : FullRankExtremalCondI n d p := (FullRankExtremalCondI_def n d p).mpr
        fun j _ i hij ↦ by
          have hpj := Nat.prime_of_mem_primeFactors (hp_mem j)
          rw [Nat.padicValNat_def, ← Nat.factorization_def (d i) hpj]
          have := (hpj.pow_dvd_iff_le_factorization (hd0 i)).mp (hsq i j hij.symm); omega
      exact ⟨heven', hodd_n, hα, hI⟩
  have h1 : (icgGraph (n * n') (D : Set ℕ)).diam = 2 * n.primeFactors.card + 1 ↔
      Even n' ∧ Odd n ∧ (∀ j, 1 < padicValNat (p j) n) ∧ FullRankExtremalCondI n d p := by
    constructor
    · intro hdiam'
      have hdiam_gt : 2 < (icgGraph n (D : Set ℕ)).diam := by
        by_contra hle2
        push Not at hle2
        rcases Nat.even_or_odd n' with heven' | hodd'
        · have hmax3 := diam_icgGraph_mul_coprime_eq_max_three_of_even hn hn' hcop heven' hD hconn
          omega
        · have hmax3 := diam_icgGraph_mul_coprime_le_max_three_of_odd hn hn' hcop hodd' hD hconn
          omega
      rw [diam_icgGraph_mul_coprime_of_two_lt hn hn' hcop hD hconn hdiam_gt] at hdiam'
      have hle_n := diam_icgGraph_le_maxDiamBound_of_full_rank hn hD hd_img hp_mem hp_inj
        h_nondiv h_div
      have hle_r := maxDiamBound_le_two_mul_card n
      have heven' : Even n' := by by_contra hno; simp [hno] at hdiam'; omega
      have hodd_n : Odd n := by
        rcases Nat.even_or_odd n with he | ho
        · exfalso
          have h2d : 2 ∣ Nat.gcd n n' :=
            Nat.dvd_gcd (even_iff_two_dvd.mp he) (even_iff_two_dvd.mp heven')
          rw [hcop.gcd_eq_one] at h2d; omega
        · exact ho
      simp only [heven', ↓reduceIte] at hdiam'
      have hdiam_n : (icgGraph n (D : Set ℕ)).diam = maxDiamBound n := by omega
      have hr_eq : maxDiamBound n = 2 * n.primeFactors.card := by omega
      have hs0 : simplePrimeCount n = 0 := by
        have := maxDiamBound_add_simplePrimeCount n; omega
      have hα : ∀ j, 1 < padicValNat (p j) n := fun j ↦ by
        have hpj := Nat.prime_of_mem_primeFactors (hp_mem j)
        have hpos : 1 ≤ padicValNat (p j) n := by
          rw [Nat.padicValNat_def, ← Nat.factorization_def n hpj]
          exact hpj.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors (hp_mem j))
        by_contra hnot
        have hmem : p j ∈ n.primeFactors.filter (fun q ↦ padicValNat q n = 1) :=
          Finset.mem_filter.mpr ⟨hp_mem j, by omega⟩
        rw [simplePrimeCount_def, Finset.card_eq_zero] at hs0
        simp [hs0] at hmem
      have hcond := (diam_icgGraph_eq_maxDiamBound_iff_of_full_rank hn hD hd_img hp_mem hp_inj
        h_nondiv h_div).mp hdiam_n
      have hI : FullRankExtremalCondI n d p := hcond.elim id fun hII ↦ by
        have h4 := ((FullRankExtremalCondII_def n d p).mp hII).1
        obtain ⟨k, hk⟩ := hodd_n; omega
      exact ⟨heven', hodd_n, hα, hI⟩
    · rintro ⟨heven', hodd_n, hα, hI⟩
      have hr_eq : maxDiamBound n = 2 * n.primeFactors.card := by
        rw [maxDiamBound_def, Finset.filter_true_of_mem fun q hq ↦ by
          have : q ∈ Finset.univ.image p := by
            have heq : Finset.univ.image p = n.primeFactors := by
              refine Finset.eq_of_subset_of_card_le (fun q hq' ↦ ?_)
                (by rw [Finset.card_image_of_injective _ hp_inj, Finset.card_fin])
              obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hq'; exact hp_mem i
            rwa [heq]
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp this
          exact hα j]
        omega
      have hdiam_eq := diam_eq_maxDiamBound_of_condI hn hD hd_img hp_mem hp_inj h_nondiv h_div hI
      rw [hr_eq] at hdiam_eq
      have hdiam_gt : 2 < (icgGraph n (D : Set ℕ)).diam := by omega
      rw [diam_icgGraph_mul_coprime_even hn hn' hcop heven' hD hconn hdiam_gt, hdiam_eq]
  exact ⟨h1, h1.trans heq_cond⟩

/-- Coprime-extension `2k + 1` characterization under Theorem 3.6's standing hypothesis
`2 < (icgGraph n D).diam` (Section 3, lines 1031–1037). -/
theorem diam_icgGraph_mul_coprime_eq_two_mul_card_add_one_iff_of_two_lt_diam {n n' : ℕ}
    [NeZero n] [NeZero n'] (hn' : 1 < n') (hcop : Nat.Coprime n n') {D : Finset ℕ}
    (hD : D ⊆ n.properDivisors) {d p : Fin n.primeFactors.card → ℕ}
    (hd_img : Finset.univ.image d = D) (hp_mem : ∀ i, p i ∈ n.primeFactors)
    (hp_inj : Function.Injective p) (h_nondiv : ∀ i, ¬ p i ∣ d i)
    (h_div : ∀ i j, j ≠ i → p j ∣ d i) (hdiam : 2 < (icgGraph n (D : Set ℕ)).diam) :
    (icgGraph (n * n') (D : Set ℕ)).diam = 2 * n.primeFactors.card + 1 ↔
      Even n' ∧ (∀ j, 1 < padicValNat (p j) n) ∧ (∀ x ∈ D, Odd x) ∧
        FullRankExtremalCondI n d p := by
  have hn := two_le_of_two_lt_diam hdiam
  have hk2 := full_rank_two_le_card_of_two_lt_diam hn hD hd_img hp_mem hp_inj h_nondiv h_div hdiam
  rw [(diam_icgGraph_mul_coprime_eq_two_mul_card_add_one_iff_of_two_le_card hn hn' hcop hk2
    hD hd_img hp_mem hp_inj h_nondiv h_div).1]
  refine ⟨fun ⟨he, ho, hα, hI⟩ ↦ ⟨he, hα, fun x hx ↦ ?_, hI⟩,
    fun ⟨he, hα, hodd_D, hI⟩ ↦ ⟨he, ?_, hα, hI⟩⟩
  · exact Odd.of_dvd_nat ho (Nat.mem_properDivisors.mp (hD hx)).1
  · rcases Nat.even_or_odd n with hne | ho
    · exfalso
      have h2d : 2 ∣ Nat.gcd n n' :=
        Nat.dvd_gcd (even_iff_two_dvd.mp hne) (even_iff_two_dvd.mp he)
      rw [hcop.gcd_eq_one] at h2d; omega
    · exact ho

/-- Boundary counterexample at `k = 1` for lines 1031–1035: for `n = 3`, `n' = 2`, and `D = {1}`,
`padicValNat 3 3 = 1` and `(icgGraph 3 {1}).diam = 1`, yet `(icgGraph (3 * 2) {1}).diam = 3 =
2 * (3).primeFactors.card + 1` (exceeding `(icgGraph 3 {1}).diam + 1 = 2` and `maxDiamBound 3 + 1
= 2`). -/
theorem counterexample_two_k_add_one_three_two :
    (3 : ℕ).primeFactors.card = 1 ∧ padicValNat 3 3 = 1 ∧
      (icgGraph 3 ({1} : Set ℕ)).diam = 1 ∧ maxDiamBound 3 = 1 ∧
      (icgGraph (3 * 2) ({1} : Set ℕ)).diam = 2 * (3 : ℕ).primeFactors.card + 1 := by
  have hpf : (3 : ℕ).primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_three, Finset.card_singleton]
  have hval : padicValNat 3 3 = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def 3 Nat.prime_three,
      Nat.prime_three.factorization_self]
  have hd3 : (icgGraph 3 ({1} : Set ℕ)).diam = 1 := by
    have heq : ({1} : Set ℕ) = ((3 : ℕ).properDivisors : Set ℕ) := by
      rw [← Finset.coe_singleton]
      exact congrArg (fun S : Finset ℕ ↦ (S : Set ℕ)) (by decide)
    rw [heq]
    exact diam_icgGraph_properDivisors (m := 3) (by decide)
  have h6 := diam_icgGraph_two_mul_odd_prime_one Nat.prime_three (by decide : 2 < 3)
  have hd6 : (icgGraph (3 * 2) ({1} : Set ℕ)).diam = 3 := by
    rw [diam_icgGraph_congr (by norm_num : 3 * 2 = 2 * 3), h6.1, h6.2]
  exact ⟨hpf, hval, hd3, maxDiamBound_prime Nat.prime_three, by rw [hpf, hd6]⟩

/-- Boundary counterexample at `k = 1` for line 1037: for `n = 2`, `n' = 3`, and `D = {1}`,
`Nat.Coprime 2 3` and `Odd 3` (so `¬ Even n'`), yet `(icgGraph (2 * 3) {1}).diam = 3 =
2 * (2).primeFactors.card + 1`. -/
theorem counterexample_two_k_add_one_two_three :
    (2 : ℕ).primeFactors.card = 1 ∧ Odd 3 ∧ Nat.Coprime 2 3 ∧
      (icgGraph (2 * 3) ({1} : Set ℕ)).diam = 2 * (2 : ℕ).primeFactors.card + 1 := by
  have hpf : (2 : ℕ).primeFactors.card = 1 := by
    rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton]
  have h6 := diam_icgGraph_two_mul_odd_prime_one Nat.prime_three (by decide : 2 < 3)
  have hd6 : (icgGraph (2 * 3) ({1} : Set ℕ)).diam = 3 := by
    rw [h6.1, h6.2]
  exact ⟨hpf, by decide, by decide, by rw [hpf, hd6]⟩

end Papers.arxiv_2307_09081
