module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Goodman, "On Power Sums and the
   Kummer Congruences", arXiv:2305.05522, https://arxiv.org/abs/2305.05522v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05522.Preliminaries
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement

import Papers.arxiv_2305_05522.ShiftEquivariance
import Papers.arxiv_2305_05522.StabilizerInclusion
import Papers.arxiv_2305_05522.BalancedMultisets
import Papers.arxiv_2305_05522.CosetBalancedness
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Complete Classification of $\mathrm{Stab}(\mathfrak{S})$ (`arXiv:2305.05522`, Theorem 3)

Classification of the multiplicative stabilizer $\mathrm{Stab}(\mathfrak{S}) \le
(\mathbb{Z}/p^{3a+t+v+2}\mathbb{Z})^\times$ for Samuel Goodman, *"On Power Sums and the
Kummer Congruences"* (`arXiv:2305.05522`).

## Main declarations

* `Papers.arxiv_2305_05522.pow_dParam_eq_one_of_coprime_mem_stabilizer`:
  elements of $\mathrm{Stab}(\mathfrak{S})$ of order coprime to $p$ satisfy $g^d = 1$.
* `Papers.arxiv_2305_05522.theorem3_stabilizer_iff`:
  membership characterization $g \in \mathrm{Stab}(\mathfrak{S}) \iff g^n = 1$, where
  $n = d p^a$ if $v < t$ and $n = d$ if $v = t$.
* `Papers.arxiv_2305_05522.theorem3_stabilizer_eq`:
  set equality $\mathrm{Stab}(\mathfrak{S}) = \{g \mid g^n = 1\}$.
* `Papers.arxiv_2305_05522.theorem3_stabilizer_card`:
  exact cardinality $|\mathrm{Stab}(\mathfrak{S})| = n$.
* `Papers.arxiv_2305_05522.theorem3_stabilizer_card_witness_lt`,
  `Papers.arxiv_2305_05522.theorem3_stabilizer_card_witness_eq`:
  non-degenerate joint-hypothesis and branch-separation witnesses for Theorem 3 at
  $(p, a, t, k) = (5, 1, 1, 125)$ ($v < t$, $|\mathrm{Stab}(\mathfrak{S})| = 20$) and
  $(5, 1, 1, 625)$ ($v = t$, $|\mathrm{Stab}(\mathfrak{S})| = 4$).

## Source correspondence

* `main.tex`:
  - Section "Theorem 3": `pow_dParam_eq_one_of_coprime_mem_stabilizer`,
    `theorem3_stabilizer_iff`, `theorem3_stabilizer_eq`, `theorem3_stabilizer_card`,
    `theorem3_stabilizer_card_witness_lt`, `theorem3_stabilizer_card_witness_eq`.
-/

public section

open Finset Nat

namespace Papers.arxiv_2305_05522

/-! ### Prime-to-$p$ Stabilizer Classification -/

/-- Any element $g \in \mathrm{Stab}(\mathfrak{S})$ whose order is coprime to $p$ satisfies
$g^d = 1$, where $d = (p - 1)/\gcd(k, p - 1)$. -/
theorem pow_dParam_eq_one_of_coprime_mem_stabilizer {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    {g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ}
    (hg_stab : g ∈ MulAction.stabilizer (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ
      (residueMultiset p a t k))
    (hg_cop : (orderOf g).Coprime p) :
    g ^ dParam p k = 1 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let v := vParam p a t k
  let M := modulusExp a t v
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  have hM1 : 1 ≤ M := by omega
  have hr1 : IsUnit (((goodmanPoly p a t k).eval (1 : ℤ) : ℤ) : ZMod (p ^ M)) :=
    (isUnit_goodmanPoly_eval_iff hp hp_odd hk_pos hk_dvd 1).mpr hp.not_dvd_one
  set u₁ : (ZMod (p ^ M))ˣ := hr1.unit
  have h1_mem : (1 : ℕ) ∈ (Finset.Icc 1 (p ^ (a + 1))).val :=
    Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow _ _ hp.pos⟩)
  have hu₁_mem : u₁ ∈ residueMultiset p a t k := by
    rw [residueMultiset_def, Multiset.mem_filterMap]
    refine ⟨1, h1_mem, ?_⟩
    simp only [Nat.cast_one]
    split_ifs with h
    · rfl
    · exact absurd hr1 h
  have hgu₁_mem : g * u₁ ∈ residueMultiset p a t k := by
    have hact : g • residueMultiset p a t k = residueMultiset p a t k := hg_stab
    rw [← hact, residueMultiset_smul, Multiset.mem_map]
    exact ⟨u₁, hu₁_mem, rfl⟩
  rw [residueMultiset_def, Multiset.mem_filterMap] at hgu₁_mem
  obtain ⟨n₀, hn₀_val, hn₀_opt⟩ := hgu₁_mem
  dsimp only at hn₀_opt
  split_ifs at hn₀_opt with hn₀_eval_unit
  have hgu₁_eq : (g * u₁ : (ZMod (p ^ M))ˣ) = hn₀_eval_unit.unit :=
    Option.some.inj hn₀_opt.symm
  have hn₀_ndvd : ¬ p ∣ n₀ :=
    (isUnit_goodmanPoly_eval_iff hp hp_odd hk_pos hk_dvd n₀).mp hn₀_eval_unit
  let π_p := ZMod.castHom (dvd_pow_self p (by omega : M ≠ 0)) (ZMod p)
  have hπ_eval : ∀ z : ℤ, π_p (z : ZMod (p ^ M)) = (z : ZMod p) := fun z ↦
    DFunLike.congr_fun
      (Subsingleton.elim (π_p.comp (Int.castRingHom (ZMod (p ^ M))))
        (Int.castRingHom (ZMod p))) z
  have hπ_u₁ : π_p (u₁ : ZMod (p ^ M)) = 2 := by
    have hspec : (u₁ : ZMod (p ^ M)) =
        (((goodmanPoly p a t k).eval (1 : ℤ) : ℤ) : ZMod (p ^ M)) := hr1.unit_spec
    rw [hspec, hπ_eval, show (1 : ℤ) = ((1 : ℕ) : ℤ) by rfl,
      goodmanPoly_eval_zmod_prime hp hk_pos hk_dvd hp.not_dvd_one, Nat.cast_one, one_pow,
      mul_one]
  have hπ_n₀ : π_p ((hn₀_eval_unit.unit : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) =
      2 * (n₀ : ZMod p) ^ (k / p ^ padicValNat p k) := by
    rw [hn₀_eval_unit.unit_spec, hπ_eval]
    exact goodmanPoly_eval_zmod_prime hp hk_pos hk_dvd hn₀_ndvd
  have hπ_mul : π_p (g : ZMod (p ^ M)) * 2 =
      2 * (n₀ : ZMod p) ^ (k / p ^ padicValNat p k) := by
    have hval := congrArg (fun x : (ZMod (p ^ M))ˣ ↦ π_p (x : ZMod (p ^ M))) hgu₁_eq
    rw [Units.val_mul, map_mul, hπ_u₁, hπ_n₀] at hval
    exact hval
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    obtain ⟨q, rfl⟩ := hp_odd
    have := Nat.le_of_dvd (by decide) hdvd2
    have := hp.two_le
    omega
  have hπ_g : π_p (g : ZMod (p ^ M)) = (n₀ : ZMod p) ^ (k / p ^ padicValNat p k) :=
    mul_right_cancel₀ h2_ne (by rw [mul_comm 2 _] at hπ_mul; exact hπ_mul)
  set d := dParam p k
  set k' := k / p ^ padicValNat p k
  have hdvd_pred : p - 1 ∣ k' * d := by
    have hgcd : Nat.gcd k' (p - 1) = Nat.gcd k (p - 1) := gcd_div_pow_padicValNat hp hk_pos
    obtain ⟨q, hq⟩ : Nat.gcd k (p - 1) ∣ k' := hgcd ▸ Nat.gcd_dvd_left k' (p - 1)
    refine ⟨q, ?_⟩
    calc k' * d = (Nat.gcd k (p - 1) * q) * d := by rw [hq]
      _ = (Nat.gcd k (p - 1) * d) * q := by ring
      _ = (p - 1) * q := by rw [gcd_mul_dParam]
  have hn₀_flt : (n₀ : ZMod p) ^ (p - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one (by rwa [Ne, ZMod.natCast_eq_zero_iff])
  have hπ_gd : π_p ((g ^ d : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) = 1 := by
    rw [Units.val_pow_eq_pow_val, map_pow, hπ_g, ← pow_mul]
    obtain ⟨q, hq⟩ := hdvd_pred
    rw [hq, pow_mul, hn₀_flt, one_pow]
  set x := g ^ d
  set X : ℤ := ((x : ZMod (p ^ M)).val : ℤ)
  have hX_cast : (X : ZMod (p ^ M)) = (x : ZMod (p ^ M)) := by simp [X]
  have hp_dvd_X : (p : ℤ) ∣ X - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, sub_eq_zero,
      ← hπ_eval X, hX_cast]
    exact hπ_gd
  obtain ⟨y, hy⟩ := hp_dvd_X
  have hX_eq : X = 1 + (p : ℤ) ^ 1 * y := by linarith
  have hlte := int_pow_add_prime_pow_sub_pow hp hp_odd (k := 1) le_rfl 1 y (p ^ (M - 1))
  rw [← hX_eq, one_pow, Nat.padicValNat_def, Nat.multiplicity_prime_pow (M - 1),
    Nat.add_sub_cancel' hM1, ← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hlte
  push_cast at hlte
  rw [hX_cast, ← Units.val_pow_eq_pow_val, sub_eq_zero] at hlte
  have hx_pow : x ^ (p ^ (M - 1)) = 1 := Units.ext hlte
  have hord_dvd_pm : orderOf x ∣ p ^ (M - 1) := orderOf_dvd_of_pow_eq_one hx_pow
  have hord_dvd_g : orderOf x ∣ orderOf g := by
    refine orderOf_dvd_of_pow_eq_one ?_
    dsimp only [x]
    rw [← pow_mul, mul_comm d _, pow_mul, pow_orderOf_eq_one, one_pow]
  have hcop_ord : (orderOf x).Coprime (p ^ (M - 1)) :=
    (hg_cop.coprime_dvd_left hord_dvd_g).pow_right (M - 1)
  have hord_one : orderOf x = 1 := Nat.eq_one_of_dvd_coprimes hcop_ord dvd_rfl hord_dvd_pm
  exact orderOf_eq_one_iff.mp hord_one

/-! ### Complete Stabilizer Classification (Theorem 3) -/

/-- **Theorem 3 (Membership Characterization)**: Under the hypotheses of Theorem 1, an element
$g \in (\mathbb{Z}/p^{3a+t+v+2}\mathbb{Z})^\times$ stabilizes $\mathfrak{S}$ if and only if
$g^n = 1$, where $n = d p^a$ when $v < t$ and $n = d$ when $v = t$. -/
theorem theorem3_stabilizer_iff {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k)
    (g : (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) :
    g ∈ MulAction.stabilizer (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ
          (residueMultiset p a t k) ↔
      g ^ (if vParam p a t k < t then dParam p k * p ^ a else dParam p k) = 1 := by
  let v := vParam p a t k
  let M := modulusExp a t v
  let d := dParam p k
  let S := residueMultiset p a t k
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  have hv_le : v ≤ t := vParam_le_right p a t k
  constructor
  · intro hg_stab
    set r := padicValNat p (orderOf g)
    set m := orderOf g / p ^ r
    obtain ⟨hord_eq, hm_cop⟩ := pow_padicValNat_mul_div_and_coprime hp (orderOf_pos g).ne'
    have hpr_dvd : p ^ r ∣ orderOf g := ⟨m, hord_eq.symm⟩
    set g₁ := g ^ (p ^ r)
    have hg₁_stab : g₁ ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S :=
      (MulAction.stabilizer (ZMod (p ^ M))ˣ S).pow_mem hg_stab (p ^ r)
    have hord_g₁ : orderOf g₁ = m := by
      rw [orderOf_pow, Nat.gcd_eq_right hpr_dvd, ← hord_eq,
        Nat.mul_div_cancel_left m (pow_pos hp.pos r)]
    have hg₁_d : g₁ ^ d = 1 :=
      pow_dParam_eq_one_of_coprime_mem_stabilizer hp hp_odd hk_pos hk_dvd hg₁_stab
        (hord_g₁ ▸ hm_cop)
    have hm_dvd_d : m ∣ d := hord_g₁ ▸ orderOf_dvd_of_pow_eq_one hg₁_d
    let e := if v < t then a else 0
    have hr_le : r ≤ e := by
      by_contra hgt
      have he1_le : e + 1 ≤ r := by omega
      have hpe1_dvd : p ^ (e + 1) ∣ orderOf g :=
        dvd_trans (pow_dvd_pow p he1_le) hpr_dvd
      have hbal : IsJBalanced p M (e + 1) (S.map Units.val) :=
        isJBalanced_of_dvd_stabilizer hp hp_odd (by omega : 1 ≤ e + 1)
          (by dsimp only [e]; split_ifs <;> omega : e + 1 < M) S hg_stab hpe1_dvd
      by_cases hvt : v < t
      · have he_eq : e = a := ite_eq_left_iff.mpr fun h ↦ absurd hvt h
        rw [he_eq] at hbal
        exact residueMultiset_not_isJBalanced_succ hp hp_odd hk_pos hk_dvd hbal
      · have hv_eq : v = t := by omega
        have he_eq : e = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hvt
        rw [he_eq] at hbal
        rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
        · have hbal' : IsJBalanced p M (a + 1) (S.map Units.val) := by
            rw [ha0]
            exact hbal
          exact residueMultiset_not_isJBalanced_succ hp hp_odd hk_pos hk_dvd hbal'
        · exact residueMultiset_not_one_balanced_of_eq hp hp_odd ha_pos hk_pos hk_dvd hv_eq hbal
    have hord_dvd : orderOf g ∣ if v < t then d * p ^ a else d := by
      have hpm_dvd : p ^ r * m ∣ p ^ e * d := mul_dvd_mul (pow_dvd_pow p hr_le) hm_dvd_d
      rw [hord_eq, mul_comm (p ^ e) d] at hpm_dvd
      dsimp only [e] at hpm_dvd
      split_ifs at hpm_dvd ⊢
      · exact hpm_dvd
      · rwa [pow_zero, mul_one] at hpm_dvd
    exact orderOf_dvd_iff_pow_eq_one.mp hord_dvd
  · intro hg_pow
    by_cases hvt : v < t
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hvt h] at hg_pow
      rcases Nat.eq_zero_or_pos a with ha0 | ha_pos
      · have hpa1 : p ^ a = 1 := by rw [ha0, pow_zero]
        rw [hpa1, mul_one] at hg_pow
        exact theorem1_stabilizer hp hp_odd hk_pos hk_dvd g hg_pow
      · have hcop : d.Coprime (p ^ a) :=
          ((prime_pow_coprime_pred hp a).coprime_dvd_right (dParam_dvd p k)).symm
        have hbez : (1 : ℤ) = (d : ℤ) * Nat.gcdA d (p ^ a) +
            ((p ^ a : ℕ) : ℤ) * Nat.gcdB d (p ^ a) := by
          have h := Nat.gcd_eq_gcd_ab d (p ^ a)
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h
        have hg_d_pow : (g ^ d) ^ (p ^ a) = 1 := by rwa [← pow_mul]
        have hg_pa_pow : (g ^ (p ^ a)) ^ d = 1 := by rwa [← pow_mul, mul_comm (p ^ a) d]
        have hg_pa_stab : g ^ (p ^ a) ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S :=
          theorem1_stabilizer hp hp_odd hk_pos hk_dvd (g ^ (p ^ a)) hg_pa_pow
        have hS_bal : IsJBalanced p M a (S.map Units.val) :=
          residueMultiset_isJBalanced_of_lt hp hp_odd ha_pos hk_pos hk_dvd hvt
        have hg_d_stab : g ^ d ∈ MulAction.stabilizer (ZMod (p ^ M))ˣ S :=
          mul_mem_stabilizer_of_isJBalanced hp hp_odd ha_pos (by omega : a < M) S hS_bal hg_d_pow
        have hg_eq : g = (g ^ d) ^ Nat.gcdA d (p ^ a) * (g ^ (p ^ a)) ^ Nat.gcdB d (p ^ a) :=
          calc g = g ^ (1 : ℤ) := (zpow_one g).symm
            _ = g ^ ((d : ℤ) * Nat.gcdA d (p ^ a) +
                ((p ^ a : ℕ) : ℤ) * Nat.gcdB d (p ^ a)) := by rw [← hbez]
            _ = g ^ ((d : ℤ) * Nat.gcdA d (p ^ a)) *
                g ^ (((p ^ a : ℕ) : ℤ) * Nat.gcdB d (p ^ a)) := zpow_add g _ _
            _ = (g ^ (d : ℤ)) ^ Nat.gcdA d (p ^ a) *
                (g ^ ((p ^ a : ℕ) : ℤ)) ^ Nat.gcdB d (p ^ a) := by rw [zpow_mul, zpow_mul]
            _ = (g ^ d) ^ Nat.gcdA d (p ^ a) * (g ^ (p ^ a)) ^ Nat.gcdB d (p ^ a) := by
                rw [zpow_natCast, zpow_natCast]
        rw [hg_eq]
        exact (MulAction.stabilizer (ZMod (p ^ M))ˣ S).mul_mem
          ((MulAction.stabilizer (ZMod (p ^ M))ˣ S).zpow_mem hg_d_stab _)
          ((MulAction.stabilizer (ZMod (p ^ M))ˣ S).zpow_mem hg_pa_stab _)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hvt] at hg_pow
      exact theorem1_stabilizer hp hp_odd hk_pos hk_dvd g hg_pow

/-- **Theorem 3 (Subgroup Equality)**: Under the hypotheses of Theorem 1, the stabilizer
$\mathrm{Stab}(\mathfrak{S})$ equals $\{g \in (\mathbb{Z}/p^{3a+t+v+2}\mathbb{Z})^\times \mid
g^n = 1\} = \mu_n$, where $n = d p^a$ if $v < t$ and $n = d$ if $v = t$. -/
theorem theorem3_stabilizer_eq {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    (MulAction.stabilizer (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ
      (residueMultiset p a t k) : Set (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ) =
      {g | g ^ (if vParam p a t k < t then dParam p k * p ^ a else dParam p k) = 1} := by
  ext g
  exact theorem3_stabilizer_iff hp hp_odd hk_pos hk_dvd g

/-- **Theorem 3 (Stabilizer Cardinality)**: Under the hypotheses of Theorem 1,
$|\mathrm{Stab}(\mathfrak{S})| = d p^a$ if $v < t$ and $|\mathrm{Stab}(\mathfrak{S})| = d$ if
$v = t$. -/
theorem theorem3_stabilizer_card {p a t k : ℕ} (hp : p.Prime) (hp_odd : Odd p)
    (hk_pos : 0 < k) (hk_dvd : p ^ (2 * a + 1) ∣ k) :
    Nat.card (MulAction.stabilizer (ZMod (p ^ modulusExp a t (vParam p a t k)))ˣ
      (residueMultiset p a t k)) =
      if vParam p a t k < t then dParam p k * p ^ a else dParam p k := by
  let v := vParam p a t k
  let M := modulusExp a t v
  let n := if v < t then dParam p k * p ^ a else dParam p k
  have hM_def : M = 3 * a + t + v + 2 := modulusExp_def a t v
  obtain ⟨γ, hγ_gen, hγ_ord⟩ := cyclic_unit_generator (p := p) (m := M) hp hp_odd (by omega)
  have hd_pos : 0 < dParam p k := dParam_pos hp.one_lt k
  have hd_dvd : dParam p k ∣ p - 1 := dParam_dvd p k
  have hn_pos : 0 < n := by
    dsimp only [n]
    split_ifs
    · exact Nat.mul_pos hd_pos (pow_pos hp.pos a)
    · exact hd_pos
  have hn_dvd : n ∣ orderOf γ := by
    rw [hγ_ord, mul_comm (p ^ (M - 1)) (p - 1)]
    dsimp only [n]
    split_ifs
    · exact mul_dvd_mul hd_dvd (pow_dvd_pow p (by omega : a ≤ M - 1))
    · exact dvd_mul_of_dvd_left hd_dvd (p ^ (M - 1))
  set q := orderOf γ / n
  have hqn : q * n = orderOf γ := Nat.div_mul_cancel hn_dvd
  have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
    rw [hq0, zero_mul] at hqn
    exact (orderOf_pos γ).ne' hqn.symm
  set δ := γ ^ q
  have hord_δ : orderOf δ = n := by
    rw [orderOf_pow, ← hqn, Nat.gcd_eq_right (dvd_mul_right q n),
      Nat.mul_div_cancel_left n hq_pos]
  have hstab_eq : MulAction.stabilizer (ZMod (p ^ M))ˣ (residueMultiset p a t k) =
      Subgroup.zpowers δ := by
    ext g
    rw [theorem3_stabilizer_iff hp hp_odd hk_pos hk_dvd g]
    constructor
    · intro hg_pow
      obtain ⟨m, rfl⟩ := cyclic_zpowers_nat_pow γ g (hγ_gen g)
      have hγ_mn : γ ^ (m * n) = 1 := by rwa [pow_mul]
      have hdiv_mn : q * n ∣ m * n := hqn ▸ orderOf_dvd_of_pow_eq_one hγ_mn
      obtain ⟨c, hc⟩ := Nat.dvd_of_mul_dvd_mul_right hn_pos hdiv_mn
      rw [hc, pow_mul, ← zpow_natCast]
      exact Subgroup.mem_zpowers_iff.mpr ⟨(c : ℤ), rfl⟩
    · intro hg_mem
      obtain ⟨c, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_mem
      have hδn : δ ^ n = 1 := hord_δ ▸ pow_orderOf_eq_one δ
      calc (δ ^ c) ^ n = (δ ^ c) ^ (n : ℤ) := (zpow_natCast _ n).symm
        _ = δ ^ (c * (n : ℤ)) := (zpow_mul δ c (n : ℤ)).symm
        _ = δ ^ ((n : ℤ) * c) := by rw [mul_comm c (n : ℤ)]
        _ = (δ ^ (n : ℤ)) ^ c := zpow_mul δ (n : ℤ) c
        _ = (δ ^ n) ^ c := by rw [zpow_natCast]
        _ = 1 ^ c := by rw [hδn]
        _ = 1 := one_zpow c
  rw [hstab_eq, Nat.card_zpowers, hord_δ]

/-- Non-degenerate intended-domain witness for the $v < t$ branch of Theorem 3 at
$(p, a, t, k) = (5, 1, 1, 125)$ ($v = 0 < 1 = t$, $d = 4$, $|\mathrm{Stab}(\mathfrak{S})| = 20$).
-/
theorem theorem3_stabilizer_card_witness_lt :
    (5 : ℕ).Prime ∧ Odd 5 ∧ 0 < 125 ∧ 5 ^ (2 * 1 + 1) ∣ 125 ∧
      vParam 5 1 1 125 < 1 ∧ dParam 5 125 = 4 ∧
      Nat.card (MulAction.stabilizer (ZMod (5 ^ modulusExp 1 1 (vParam 5 1 1 125)))ˣ
        (residueMultiset 5 1 1 125)) = 20 := by
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hv125 : padicValNat 5 125 = 3 := by
    rw [Nat.padicValNat_def, show (125 : ℕ) = 5 ^ 3 by norm_num]
    exact Nat.multiplicity_prime_pow 3
  have hv0 : vParam 5 1 1 125 = 0 := by rw [vParam_def, hv125]; norm_num
  have hd : dParam 5 125 = 4 := by rw [dParam_def]; decide
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hdvd : 5 ^ (2 * 1 + 1) ∣ 125 := by decide
  refine ⟨hp5, hodd, by decide, hdvd, by omega, hd, ?_⟩
  have hcard := theorem3_stabilizer_card (p := 5) (a := 1) (t := 1) (k := 125)
    hp5 hodd (by decide) hdvd
  simpa [hv0, hd] using hcard

/-- Non-degenerate intended-domain witness for the $v = t$ branch of Theorem 3 at
$(p, a, t, k) = (5, 1, 1, 625)$ ($v = 1 = t$, $d = 4$, $|\mathrm{Stab}(\mathfrak{S})| = 4$).
-/
theorem theorem3_stabilizer_card_witness_eq :
    (5 : ℕ).Prime ∧ Odd 5 ∧ 0 < 625 ∧ 5 ^ (2 * 1 + 1) ∣ 625 ∧
      vParam 5 1 1 625 = 1 ∧ dParam 5 625 = 4 ∧
      Nat.card (MulAction.stabilizer (ZMod (5 ^ modulusExp 1 1 (vParam 5 1 1 625)))ˣ
        (residueMultiset 5 1 1 625)) = 4 := by
  have hp5 : Nat.Prime 5 := by decide
  have : Fact (Nat.Prime 5) := ⟨hp5⟩
  have hv625 : padicValNat 5 625 = 4 := by
    rw [Nat.padicValNat_def, show (625 : ℕ) = 5 ^ 4 by norm_num]
    exact Nat.multiplicity_prime_pow 4
  have hv1 : vParam 5 1 1 625 = 1 := by rw [vParam_def, hv625]; norm_num
  have hd : dParam 5 625 = 4 := by rw [dParam_def]; decide
  have hodd : Odd 5 := ⟨2, rfl⟩
  have hdvd : 5 ^ (2 * 1 + 1) ∣ 625 := by decide
  refine ⟨hp5, hodd, by decide, hdvd, hv1, hd, ?_⟩
  have hcard := theorem3_stabilizer_card (p := 5) (a := 1) (t := 1) (k := 625)
    hp5 hodd (by decide) hdvd
  simpa [hv1, hd] using hcard

end Papers.arxiv_2305_05522
