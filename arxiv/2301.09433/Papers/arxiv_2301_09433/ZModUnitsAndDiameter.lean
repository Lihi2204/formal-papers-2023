module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Randhir Singh, S. C. Patekar, "On the Clean
   Graph of a Ring", arXiv:2301.09433, https://arxiv.org/abs/2301.09433v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09433.ConnectivityAndDiameter
public import Papers.arxiv_2301_09433.ZModIdempotents

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Self-Inverse Units and Diameter of $Cl_2(\mathbb{Z}_n)$

This module formalizes Proposition 3.1 and Proposition 3.2
of Randhir Singh and S. C. Patekar, *On the Clean Graph of a Ring* (`arXiv:2301.09433`),
computing $|U'(\mathbb{Z}_n)|$ via the $2$-adic valuation of $n$ and determining the extended
diameter $\mathrm{ediam}(Cl_2(\mathbb{Z}_n))$ for all $n \ge 1$.

## Main declarations

- `Papers.arxiv_2301_09433.card_selfInvUnits_zmod`,
  `Papers.arxiv_2301_09433.card_selfInvUnits_zmod_primeProd`: Proposition 3.1, determining
  $|U'(\mathbb{Z}_n)| \in \{2^k, 2^{k+1}, 2^{k+2}\}$ according to the $2$-adic valuation of $n$.
- `Papers.arxiv_2301_09433.ediam_nonzeroCleanGraph_zmod_two`,
  `Papers.arxiv_2301_09433.ediam_nonzeroCleanGraph_zmod_primePow`,
  `Papers.arxiv_2301_09433.ediam_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one`,
  `Papers.arxiv_2301_09433.ediam_nonzeroCleanGraph_zmod_of_two_le_primeFactors`:
  Proposition 3.2, determining $\mathrm{diam}(Cl_2(\mathbb{Z}_n))$.

## Source correspondence

- `main.tex`: Proposition 3.1 and
  Proposition 3.2.

## Formalization Notes

- Proposition 3.2(1) states $\mathrm{diam}(Cl_2(\mathbb{Z}_n)) = \infty$
  whenever $k = 1$. For $n = 2$ ($k = 1, p_1 = 2, \alpha_1 = 1$), $\phi(2) = 1$, so
  $Cl_2(\mathbb{Z}_2)$ has only one vertex $(1, 1)$ and $\mathrm{ediam}(Cl_2(\mathbb{Z}_2)) = 0$.
  For all $n \ge 1$ with $k = 1$ and $n \neq 2$ (equivalently prime powers
  $n = p_1^{\alpha_1} \ge 3$), $\mathrm{ediam}(Cl_2(\mathbb{Z}_n)) = \top$.
-/

public section

namespace Papers.arxiv_2301_09433

open scoped CleanGraph

section SelfInverseUnitsInZMod

/-- For an odd prime $p$ and $a \ge 1$, $|U'(\mathbb{Z}_{p^a})| = 2$. -/
lemma card_selfInvUnits_odd_primePow {p a : ℕ} [NeZero (p ^ a)] (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : 1 ≤ a) :
    Fintype.card (SelfInvUnits (ZMod (p ^ a))) = 2 := by
  classical
  have hlt : 2 < p ^ a := by
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      omega
    calc
      2 < 3 := by norm_num
      _ ≤ p ^ 1 := by simp [hp3]
      _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
  have _ : Fact (1 < p ^ a) := ⟨by omega⟩
  have hiff : ∀ u : (ZMod (p ^ a))ˣ, u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
    intro u
    refine ⟨fun hu ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
    let x : ℕ := (u : ZMod (p ^ a)).val
    have hx_cast : (x : ZMod (p ^ a)) = (u : ZMod (p ^ a)) := ZMod.natCast_zmod_val _
    have hx_pos : 1 ≤ x := by
      by_contra hx0
      have hx0' : x = 0 := by omega
      have hu0 : (u : ZMod (p ^ a)) = 0 := by rw [← hx_cast, hx0', Nat.cast_zero]
      exact u.ne_zero hu0
    have hdvd_nat : p ^ a ∣ (x - 1) * (x + 1) := by
      have hdvd_int : ((p ^ a : ℕ) : ℤ) ∣ ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [hx_cast]
        have hu2 : (u : ZMod (p ^ a)) * (u : ZMod (p ^ a)) = 1 := by
          simpa [sq] using congrArg Units.val hu
        calc
          ((u : ZMod (p ^ a)) - 1) * ((u : ZMod (p ^ a)) + 1)
              = (u : ZMod (p ^ a)) * (u : ZMod (p ^ a)) - 1 := by ring
          _ = 1 - 1 := by rw [hu2]
          _ = 0 := sub_self 1
      have hcast_eq : (((x - 1) * (x + 1) : ℕ) : ℤ) = ((x : ℤ) - 1) * ((x : ℤ) + 1) := by
        rw [Nat.cast_mul, Nat.cast_sub hx_pos, Nat.cast_add, Nat.cast_one]
      exact Int.ofNat_dvd.mp (hcast_eq ▸ hdvd_int)
    have hcop : Nat.Coprime p (x + 1) ∨ Nat.Coprime p (x - 1) := by
      by_cases hp_sub : p ∣ x - 1
      · left
        refine hp.coprime_iff_not_dvd.mpr fun hp_add ↦ ?_
        have h2 : p ∣ (x + 1) - (x - 1) := Nat.dvd_sub hp_add hp_sub
        have hdiff : (x + 1) - (x - 1) = 2 := by omega
        rw [hdiff] at h2
        have hle := Nat.le_of_dvd (by norm_num) h2
        have := hp.two_le
        omega
      · right
        exact hp.coprime_iff_not_dvd.mpr hp_sub
    rcases hcop with hcop1 | hcop2
    · left
      have hpow_cop : Nat.Coprime (p ^ a) (x + 1) := hcop1.pow_left a
      have hdvd : p ^ a ∣ x - 1 := hpow_cop.dvd_of_dvd_mul_right hdvd_nat
      ext
      have hzero : (((x - 1 : ℕ) : ZMod (p ^ a))) = 0 :=
        (ZMod.natCast_eq_zero_iff (x - 1) (p ^ a)).mpr hdvd
      rw [Nat.cast_sub hx_pos, hx_cast, Nat.cast_one] at hzero
      exact sub_eq_zero.mp hzero
    · right
      have hpow_cop : Nat.Coprime (p ^ a) (x - 1) := hcop2.pow_left a
      have hdvd : p ^ a ∣ x + 1 := hpow_cop.dvd_of_dvd_mul_left hdvd_nat
      ext
      have hzero : (((x + 1 : ℕ) : ZMod (p ^ a))) = 0 :=
        (ZMod.natCast_eq_zero_iff (x + 1) (p ^ a)).mpr hdvd
      rw [Nat.cast_add, hx_cast, Nat.cast_one] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
  have hequiv : SelfInvUnits (ZMod (p ^ a)) ≃ Bool :=
    { toFun := fun u ↦ decide (u.1 = 1)
      invFun := fun b ↦ cond b ⟨1, one_pow 2⟩ ⟨-1, neg_one_sq⟩
      left_inv := fun u ↦ by
        rcases (hiff u.1).mp u.2 with h1 | hm1
        · ext; simp [h1]
        · ext
          have hne1 : (-1 : (ZMod (p ^ a))ˣ) ≠ 1 := by
            intro h
            have h2 : (2 : ZMod (p ^ a)) = 0 := by
              have hv := congrArg Units.val h
              simp only [Units.val_neg, Units.val_one] at hv
              calc
                (2 : ZMod (p ^ a)) = 1 - (-1) := by ring
                _ = 1 - 1 := by rw [hv]
                _ = 0 := sub_self 1
            have hdvd : p ^ a ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ a)).mp h2
            have := Nat.le_of_dvd (by norm_num) hdvd
            omega
          simp [hm1, hne1]
      right_inv := fun b ↦ by
        have hne1 : (-1 : (ZMod (p ^ a))ˣ) ≠ 1 := by
          intro h
          have h2 : (2 : ZMod (p ^ a)) = 0 := by
            have hv := congrArg Units.val h
            simp only [Units.val_neg, Units.val_one] at hv
            calc
              (2 : ZMod (p ^ a)) = 1 - (-1) := by ring
              _ = 1 - 1 := by rw [hv]
              _ = 0 := sub_self 1
          have hdvd : p ^ a ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ a)).mp h2
          have := Nat.le_of_dvd (by norm_num) hdvd
          omega
        cases b <;> simp [hne1] }
  rw [Fintype.card_congr hequiv, Fintype.card_bool]

/-- Cardinality of $U'(\mathbb{Z}_{2^m})$ is $1$ ($m \le 1$), $2$ ($m = 2$), or $4$ ($m \ge 3$). -/
lemma card_selfInvUnits_two_pow (m : ℕ) :
    Fintype.card (SelfInvUnits (ZMod (2 ^ m))) =
      if m ≤ 1 then 1 else if m = 2 then 2 else 4 := by
  classical
  rcases m with _ | _ | _ | k
  · simp only [zero_le, ↓reduceIte]
    have hsub1 : Subsingleton (ZMod (2 ^ 0)) := ZMod.subsingleton_iff.mpr (by decide)
    have _ : Subsingleton (SelfInvUnits (ZMod (2 ^ 0))) :=
      ⟨fun a b ↦ Subtype.ext (Units.ext (hsub1.elim _ _))⟩
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, one_pow 2⟩, fun u ↦ Subsingleton.elim _ _⟩
  · simp only [le_refl, ↓reduceIte]
    have hcard_u : Fintype.card (ZMod (2 ^ 1))ˣ = 1 := ZMod.card_units_eq_totient (2 ^ 1)
    have hsub_u : Subsingleton (ZMod (2 ^ 1))ˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have _ : Subsingleton (SelfInvUnits (ZMod (2 ^ 1))) :=
      ⟨fun a b ↦ Subtype.ext (hsub_u.elim _ _)⟩
    exact Fintype.card_eq_one_iff.mpr ⟨⟨1, one_pow 2⟩, fun u ↦ Subsingleton.elim _ _⟩
  · simp only [Nat.reduceLeDiff, ↓reduceIte]
    decide
  · have hge3 : ¬ (k + 3 ≤ 1) ∧ ¬ (k + 3 = 2) := by omega
    simp only [hge3.1, hge3.2, ↓reduceIte]
    let M : ℕ := 2 ^ (k + 3)
    let H : ℕ := 2 ^ (k + 2)
    have hM_eq : M = 2 * H := by
      dsimp [M, H]
      rw [pow_succ']
    have hH_ge4 : 4 ≤ H := by
      dsimp [H]
      calc
        4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have _ : NeZero M := ⟨pow_ne_zero _ (by norm_num)⟩
    have _ : Fact (1 < M) := ⟨by omega⟩
    let c : ZMod M := (H : ZMod M)
    have hc_sq : c * c = 0 := by
      dsimp [c]
      rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hM_eq]
      refine ⟨2 ^ (k + 1), ?_⟩
      dsimp [H]
      ring
    have h2c : (2 : ZMod M) * c = 0 := by
      dsimp [c]
      rw [← Nat.cast_ofNat, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, hM_eq]
    have h_sol_iff : ∀ u : (ZMod M)ˣ, u ^ 2 = 1 ↔
        (u : ZMod M) = 1 ∨ (u : ZMod M) = -1 ∨ (u : ZMod M) = c + 1 ∨ (u : ZMod M) = c - 1 := by
      intro u
      constructor
      · intro hu
        let x : ℕ := (u : ZMod M).val
        have hx_cast : (x : ZMod M) = (u : ZMod M) := ZMod.natCast_zmod_val _
        have hx_lt : x < M := ZMod.val_lt _
        have hx_pos : 1 ≤ x := by
          by_contra hx0
          have hx0' : x = 0 := by omega
          have hu0 : (u : ZMod M) = 0 := by rw [← hx_cast, hx0', Nat.cast_zero]
          exact u.ne_zero hu0
        have hu2 : (u : ZMod M) * (u : ZMod M) = 1 := by
          simpa [sq] using congrArg Units.val hu
        have hdvd_M : M ∣ (x + 1) * (x - 1) := by
          have hdvd_int : (M : ℤ) ∣ ((x : ℤ) + 1) * ((x : ℤ) - 1) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast
            rw [hx_cast]
            calc
              ((u : ZMod M) + 1) * ((u : ZMod M) - 1)
                  = (u : ZMod M) * (u : ZMod M) - 1 := by ring
              _ = 1 - 1 := by rw [hu2]
              _ = 0 := sub_self 1
          have hcast_eq : (((x + 1) * (x - 1) : ℕ) : ℤ) = ((x : ℤ) + 1) * ((x : ℤ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hx_pos, Nat.cast_one]
          exact Int.ofNat_dvd.mp (hcast_eq ▸ hdvd_int)
        have hx_odd : x % 2 = 1 := by
          by_contra heven
          have h2x : 2 ∣ x := Nat.dvd_of_mod_eq_zero (by omega)
          have h2M : 2 ∣ M := by rw [hM_eq]; exact dvd_mul_right 2 H
          have h2_prod : 2 ∣ (x + 1) * (x - 1) := dvd_trans h2M hdvd_M
          rcases Nat.Prime.dvd_mul Nat.prime_two |>.mp h2_prod with ⟨d, hd⟩ | ⟨d, hd⟩ <;> omega
        by_cases h4 : 4 ∣ x - 1
        · obtain ⟨m, hm⟩ := h4
          let y : ℕ := (x + 1) / 2
          have hy_eq : x + 1 = 2 * y := by omega
          have hy_odd : y % 2 = 1 := by omega
          have hcop : Nat.Coprime H y := by
            dsimp [H]
            refine Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
            rintro ⟨d, hd⟩
            omega
          have hH_dvd : H ∣ x - 1 := by
            have h2H_dvd : 2 * H ∣ 2 * ((x - 1) * y) := by
              have hprod : (x + 1) * (x - 1) = 2 * ((x - 1) * y) := by
                rw [hy_eq]
                ring
              rw [← hM_eq, ← hprod]
              exact hdvd_M
            have hH_dvd' : H ∣ (x - 1) * y := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2H_dvd
            exact hcop.dvd_of_dvd_mul_right hH_dvd'
          obtain ⟨q, hq⟩ := hH_dvd
          have hq_lt : q < 2 := by
            by_contra hge2
            have hle : 2 * H ≤ H * q := by
              calc
                2 * H = H * 2 := Nat.mul_comm 2 H
                _ ≤ H * q := Nat.mul_le_mul_left H (by omega)
            omega
          interval_cases q
          · left
            have hx1 : x = 1 := by omega
            rw [← hx_cast, hx1, Nat.cast_one]
          · right; right; left
            have hxH1 : x = H + 1 := by omega
            rw [← hx_cast, hxH1, Nat.cast_add, Nat.cast_one]
        · have hnot4 : ¬ 4 ∣ x - 1 := h4
          let y : ℕ := (x - 1) / 2
          have hy_eq : x - 1 = 2 * y := by omega
          have hy_odd : y % 2 = 1 := by
            by_contra heven
            have h4' : 4 ∣ x - 1 := ⟨y / 2, by omega⟩
            exact hnot4 h4'
          have hcop : Nat.Coprime H y := by
            dsimp [H]
            refine Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr ?_)
            rintro ⟨d, hd⟩
            omega
          have hH_dvd : H ∣ x + 1 := by
            have h2H_dvd : 2 * H ∣ 2 * ((x + 1) * y) := by
              have hprod : (x + 1) * (x - 1) = 2 * ((x + 1) * y) := by
                rw [hy_eq]
                ring
              rw [← hM_eq, ← hprod]
              exact hdvd_M
            have hH_dvd' : H ∣ (x + 1) * y := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2H_dvd
            exact hcop.dvd_of_dvd_mul_right hH_dvd'
          obtain ⟨q, hq⟩ := hH_dvd
          have hq_le : q ≤ 2 := by
            by_contra hgt2
            have hle : 3 * H ≤ H * q := by
              calc
                3 * H = H * 3 := Nat.mul_comm 3 H
                _ ≤ H * q := Nat.mul_le_mul_left H (by omega)
            omega
          interval_cases q
          · exfalso; omega
          · right; right; right
            have hxH : x + 1 = H := by omega
            have hcast : ((x + 1 : ℕ) : ZMod M) = c := by rw [hxH]
            push_cast at hcast
            rw [hx_cast] at hcast
            exact eq_sub_of_add_eq hcast
          · right; left
            have hx2H : x + 1 = M := by omega
            have hcast : ((x + 1 : ℕ) : ZMod M) = (M : ZMod M) := by rw [hx2H]
            rw [ZMod.natCast_self] at hcast
            push_cast at hcast
            rw [hx_cast] at hcast
            exact eq_neg_of_add_eq_zero_left hcast
      · rintro (hu | hu | hu | hu)
        · ext; simp [hu]
        · ext; simp [hu]
        · ext
          rw [sq, Units.val_mul, Units.val_one, hu]
          calc
            (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
            _ = 0 + 0 + 1 := by rw [hc_sq, h2c]
            _ = 1 := by ring
        · ext
          rw [sq, Units.val_mul, Units.val_one, hu]
          calc
            (c - 1) * (c - 1) = c * c - 2 * c + 1 := by ring
            _ = 0 - 0 + 1 := by rw [hc_sq, h2c]
            _ = 1 := by ring
    let s4 : Finset (ZMod M) := {1, -1, c + 1, c - 1}
    have hs4_card : s4.card = 4 := by
      have hcast_eq : ∀ a b : ℕ, a < M → b < M → (a : ZMod M) = (b : ZMod M) → a = b := by
        intro a b ha hb hab
        have hv := congrArg ZMod.val hab
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      have hm1_cast : (-1 : ZMod M) = ((M - 1 : ℕ) : ZMod M) := by
        refine (eq_neg_of_add_eq_zero_left ?_).symm
        have hM1 : (M - 1) + 1 = M := by omega
        calc
          ((M - 1 : ℕ) : ZMod M) + 1 = (((M - 1) + 1 : ℕ) : ZMod M) := by push_cast; rfl
          _ = (M : ZMod M) := by rw [hM1]
          _ = 0 := ZMod.natCast_self M
      have hcp1_cast : (c + 1 : ZMod M) = ((H + 1 : ℕ) : ZMod M) := by
        dsimp [c]; push_cast; rfl
      have hcm1_cast : (c - 1 : ZMod M) = ((H - 1 : ℕ) : ZMod M) := by
        refine (eq_sub_of_add_eq ?_).symm
        have hH1 : (H - 1) + 1 = H := by omega
        calc
          ((H - 1 : ℕ) : ZMod M) + 1 = (((H - 1) + 1 : ℕ) : ZMod M) := by push_cast; rfl
          _ = (H : ZMod M) := by rw [hH1]
      have hd1 : (1 : ZMod M) ∉ ({-1, c + 1, c - 1} : Finset (ZMod M)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_, ?_⟩
        · intro h
          rw [hm1_cast, ← Nat.cast_one] at h
          have := hcast_eq 1 (M - 1) (by omega) (by omega) h
          omega
        · intro h
          rw [hcp1_cast, ← Nat.cast_one] at h
          have := hcast_eq 1 (H + 1) (by omega) (by omega) h
          omega
        · intro h
          rw [hcm1_cast, ← Nat.cast_one] at h
          have := hcast_eq 1 (H - 1) (by omega) (by omega) h
          omega
      have hd2 : (-1 : ZMod M) ∉ ({c + 1, c - 1} : Finset (ZMod M)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨?_, ?_⟩
        · intro h
          rw [hm1_cast, hcp1_cast] at h
          have := hcast_eq (M - 1) (H + 1) (by omega) (by omega) h
          omega
        · intro h
          rw [hm1_cast, hcm1_cast] at h
          have := hcast_eq (M - 1) (H - 1) (by omega) (by omega) h
          omega
      have hd3 : (c + 1 : ZMod M) ≠ c - 1 := by
        intro h
        rw [hcp1_cast, hcm1_cast] at h
        have := hcast_eq (H + 1) (H - 1) (by omega) (by omega) h
        omega
      rw [Finset.card_insert_of_notMem hd1, Finset.card_insert_of_notMem hd2,
        Finset.card_pair hd3]
    have hequiv : SelfInvUnits (ZMod M) ≃ s4 :=
      { toFun := fun u ↦ ⟨(u.1 : ZMod M), by
          simp only [s4, Finset.mem_insert, Finset.mem_singleton]
          exact (h_sol_iff u.1).mp u.2⟩
        invFun := fun x ↦
          have hx : x.1 = 1 ∨ x.1 = -1 ∨ x.1 = c + 1 ∨ x.1 = c - 1 := by
            have hx' := x.2
            simp only [s4, Finset.mem_insert, Finset.mem_singleton] at hx'
            exact hx'
          have hu_unit : IsUnit x.1 := by
            rcases hx with h | h | h | h
            · rw [h]; exact isUnit_one
            · rw [h]; exact isUnit_one.neg
            · refine ⟨⟨c + 1, c + 1, ?_, ?_⟩, h.symm⟩ <;>
                calc (c + 1) * (c + 1) = c * c + 2 * c + 1 := by ring
                     _ = 1 := by rw [hc_sq, h2c]; ring
            · refine ⟨⟨c - 1, c - 1, ?_, ?_⟩, h.symm⟩ <;>
                calc (c - 1) * (c - 1) = c * c - 2 * c + 1 := by ring
                     _ = 1 := by rw [hc_sq, h2c]; ring
          ⟨hu_unit.unit, (h_sol_iff hu_unit.unit).mpr (by simpa using hx)⟩
        left_inv := fun u ↦ by ext; simp
        right_inv := fun x ↦ by ext; simp }
    rw [Fintype.card_congr hequiv, Fintype.card_coe, hs4_card]

/-- Equivalence between `SelfInvUnits` of a finite product of rings and the product of
`SelfInvUnits` of the factors. -/
def selfInvUnitsPiEquiv {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] :
    SelfInvUnits (∀ i, R i) ≃ ∀ i, SelfInvUnits (R i) where
  toFun u i :=
    ⟨⟨u.1.1 i, u.1.inv i, congrFun u.1.val_inv i, congrFun u.1.inv_val i⟩, by
      ext
      exact congrFun (congrArg Units.val u.2) i⟩
  invFun f :=
    ⟨⟨fun i ↦ (f i).1.1, fun i ↦ (f i).1.inv,
      funext fun i ↦ (f i).1.val_inv, funext fun i ↦ (f i).1.inv_val⟩, by
      ext i
      exact congrArg Units.val (f i).2⟩
  left_inv u := by ext i; rfl
  right_inv f := by ext i; rfl

/-- **Proposition 3.1 (, factorization form)**: for $n \neq 0$, let $m = v_2(n)$
and let $k$ be the number of distinct odd prime divisors of $n$. Then $|U'(\mathbb{Z}_n)|$ is
$2^k$ if $m \in \{0, 1\}$, $2^{k+1}$ if $m = 2$, and $2^{k+2}$ if $m \ge 3$. -/
theorem card_selfInvUnits_zmod (n : ℕ) [NeZero n] :
    Fintype.card (SelfInvUnits (ZMod n)) =
      (if n.factorization 2 ≤ 1 then 1 else if n.factorization 2 = 2 then 2 else 4) *
        2 ^ (n.primeFactors.erase 2).card := by
  have hn : n ≠ 0 := NeZero.ne n
  have _ : ∀ p : n.primeFactors, NeZero (p.1 ^ n.factorization p.1) := fun p ↦
    ⟨pow_ne_zero _ (Nat.prime_of_mem_primeFactors p.2).ne_zero⟩
  let φ := zmodEquivPiPrimeFactors hn
  have hequiv_ring : SelfInvUnits (ZMod n) ≃
      SelfInvUnits (∀ p : n.primeFactors, ZMod (p.1 ^ n.factorization p.1)) :=
    { toFun := fun u ↦ ⟨Units.mapEquiv φ.toMulEquiv u.1, by
        rw [← map_pow, u.2, map_one]⟩
      invFun := fun v ↦ ⟨(Units.mapEquiv φ.toMulEquiv).symm v.1, by
        rw [← map_pow, v.2, map_one]⟩
      left_inv := fun u ↦ by ext; simp
      right_inv := fun v ↦ by ext; simp }
  rw [Fintype.card_congr hequiv_ring, Fintype.card_congr (selfInvUnitsPiEquiv _), Fintype.card_pi]
  simp_rw [Fintype.card_eq_nat_card]
  have hcoe : (∏ p : n.primeFactors,
      Nat.card (SelfInvUnits (ZMod (p.1 ^ n.factorization p.1)))) =
      ∏ p ∈ n.primeFactors, Nat.card (SelfInvUnits (ZMod (p ^ n.factorization p))) :=
    Finset.prod_coe_sort n.primeFactors
      (fun p ↦ Nat.card (SelfInvUnits (ZMod (p ^ n.factorization p))))
  rw [hcoe]
  by_cases h2 : 2 ∈ n.primeFactors
  · have hsplit := Finset.mul_prod_erase n.primeFactors
      (fun p ↦ Nat.card (SelfInvUnits (ZMod (p ^ n.factorization p)))) h2
    rw [← hsplit, ← Fintype.card_eq_nat_card, card_selfInvUnits_two_pow]
    congr 1
    have hodd_prod : ∏ p ∈ n.primeFactors.erase 2,
        Nat.card (SelfInvUnits (ZMod (p ^ n.factorization p))) =
        ∏ _p ∈ n.primeFactors.erase 2, 2 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
      have hp_ne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
      have ha_pos :=
        Nat.Prime.factorization_pos_of_dvd hp_prime hn (Nat.dvd_of_mem_primeFactors hp_mem)
      have _ : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
      rw [← Fintype.card_eq_nat_card]
      exact card_selfInvUnits_odd_primePow hp_prime hp_ne2 ha_pos
    rw [hodd_prod, Finset.prod_const]
  · have hm0 : n.factorization 2 = 0 := Finsupp.notMem_support_iff.mp h2
    have herase : n.primeFactors.erase 2 = n.primeFactors := Finset.erase_eq_of_notMem h2
    rw [hm0, herase]
    simp only [zero_le, ↓reduceIte, one_mul]
    have hodd_prod : ∏ p ∈ n.primeFactors,
        Nat.card (SelfInvUnits (ZMod (p ^ n.factorization p))) =
        ∏ _p ∈ n.primeFactors, 2 := by
      refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hp_ne2 : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have ha_pos := Nat.Prime.factorization_pos_of_dvd hp_prime hn (Nat.dvd_of_mem_primeFactors hp)
      have _ : NeZero (p ^ n.factorization p) := ⟨pow_ne_zero _ hp_prime.ne_zero⟩
      rw [← Fintype.card_eq_nat_card]
      exact card_selfInvUnits_odd_primePow hp_prime hp_ne2 ha_pos
    rw [hodd_prod, Finset.prod_const]

private lemma prime_dvd_finsetProd {ι : Type*} {p : ℕ} (hp : p.Prime)
    (s : Finset ι) (f : ι → ℕ) (h : p ∣ ∏ i ∈ s, f i) :
    ∃ i ∈ s, p ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact False.elim (hp.not_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · obtain ⟨i, hi, hpi⟩ := ih hps
      exact ⟨i, Finset.mem_insert_of_mem hi, hpi⟩

/-- **Proposition 3.1 (, explicit prime-product form)**: for
$n = 2^m \prod_{i \in s} p_i^{\alpha_i}$ with $p_i$ distinct odd primes and $\alpha_i \ge 1$,
$|U'(\mathbb{Z}_n)|$ equals $2^{|s|}$ if $m \in \{0, 1\}$, $2^{|s|+1}$ if $m = 2$, and
$2^{|s|+2}$ if $m \ge 3$. -/
theorem card_selfInvUnits_zmod_primeProd {ι : Type*} (s : Finset ι) (m : ℕ)
    (p α : ι → ℕ) [NeZero (2 ^ m * ∏ i ∈ s, p i ^ α i)]
    (hp : ∀ i ∈ s, (p i).Prime) (hp2 : ∀ i ∈ s, p i ≠ 2)
    (hinj : Set.InjOn p s) (hα : ∀ i ∈ s, 1 ≤ α i) :
    Fintype.card (SelfInvUnits (ZMod (2 ^ m * ∏ i ∈ s, p i ^ α i))) =
      if m ≤ 1 then 2 ^ s.card else if m = 2 then 2 ^ (s.card + 1) else 2 ^ (s.card + 2) := by
  let P : ℕ := ∏ i ∈ s, p i ^ α i
  have hP_ne0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦
    pow_ne_zero _ (hp i hi).ne_zero
  have hn_ne0 : 2 ^ m * P ≠ 0 := mul_ne_zero (pow_ne_zero m (by norm_num)) hP_ne0
  have hnot2_P : ¬ 2 ∣ P := by
    intro h2
    obtain ⟨i, hi, h2i⟩ := prime_dvd_finsetProd Nat.prime_two s (fun i ↦ p i ^ α i) h2
    have h2p := Nat.prime_two.dvd_of_dvd_pow h2i
    exact hp2 i hi ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hp i hi)).mp h2p).symm
  have hm_val : (2 ^ m * P).factorization 2 = m := by
    rw [Nat.factorization_mul (pow_ne_zero m (by norm_num)) hP_ne0, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnot2_P, add_zero]
  have herase_eq : (2 ^ m * P).primeFactors.erase 2 = s.image p := by
    ext q
    simp only [Finset.mem_erase, Nat.mem_primeFactors, ne_eq, hn_ne0, not_false_eq_true,
      and_true, Finset.mem_image]
    constructor
    · rintro ⟨hq2, hq_prime, hq_dvd⟩
      rcases hq_prime.dvd_mul.mp hq_dvd with h2m | hP_dvd
      · have hq_dvd2 := hq_prime.dvd_of_dvd_pow h2m
        exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp hq_dvd2))
      · obtain ⟨i, hi, hqi⟩ := prime_dvd_finsetProd hq_prime s (fun i ↦ p i ^ α i) hP_dvd
        have hq_dvdp := hq_prime.dvd_of_dvd_pow hqi
        exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hq_prime (hp i hi)).mp hq_dvdp).symm⟩
    · rintro ⟨i, hi, rfl⟩
      refine ⟨hp2 i hi, hp i hi, dvd_mul_of_dvd_right ?_ _⟩
      exact dvd_trans (dvd_pow_self (p i) (by have := hα i hi; omega))
        (Finset.dvd_prod_of_mem _ hi)
  rw [card_selfInvUnits_zmod (2 ^ m * P), hm_val, herase_eq, Finset.card_image_of_injOn hinj]
  split_ifs <;> ring

end SelfInverseUnitsInZMod

section DiameterOfZModCleanGraph

/-- At $n = 2$ ($k = 1$), $V(Cl_2(\mathbb{Z}_2)) = \{(1, 1)\}$ has size $1$, so
$\mathrm{ediam}(Cl_2(\mathbb{Z}_2)) = 0$ and $\mathrm{diam}(Cl_2(\mathbb{Z}_2)) = 0$. -/
theorem ediam_nonzeroCleanGraph_zmod_two :
    (nonzeroCleanGraph (ZMod 2)).ediam = 0 ∧ (nonzeroCleanGraph (ZMod 2)).diam = 0 := by
  have hcard_u : Fintype.card (ZMod 2)ˣ = 1 := ZMod.card_units_eq_totient 2
  have hsub_u : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  have hsub : Subsingleton (NonzeroIdempotent (ZMod 2) × (ZMod 2)ˣ) := by
    refine ⟨fun x y ↦ ?_⟩
    rcases x with ⟨⟨e, _, he0⟩, u⟩
    rcases y with ⟨⟨f, _, hf0⟩, v⟩
    refine Prod.ext (Subtype.ext ?_) (hsub_u.elim u v)
    cases e with | mk ev hev =>
    cases f with | mk fv hfv =>
    interval_cases ev <;> interval_cases fv
    · rfl
    · exact False.elim (he0 rfl)
    · exact False.elim (hf0 rfl)
    · rfl
  have hed : (nonzeroCleanGraph (ZMod 2)).ediam = 0 :=
    SimpleGraph.ediam_eq_zero_of_subsingleton
  refine ⟨hed, ?_⟩
  rw [SimpleGraph.diam, hed]
  rfl

/-- **Proposition 3.2(1) (, prime power $n = p^\alpha \ge 3$)**: when $k = 1$
and $n = p^\alpha \neq 2$ ($p$ prime, $\alpha \ge 1$),
$\mathrm{ediam}(Cl_2(\mathbb{Z}_n)) = \top$. -/
theorem ediam_nonzeroCleanGraph_zmod_primePow {p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α)
    (hne2 : p ^ α ≠ 2) :
    (nonzeroCleanGraph (ZMod (p ^ α))).ediam = ⊤ := by
  have hne0 : p ^ α ≠ 0 := pow_ne_zero α hp.ne_zero
  have _ : NeZero (p ^ α) := ⟨hne0⟩
  have hgt2 : 2 < p ^ α := by
    have hge2 : 2 ≤ p ^ α := by
      calc
        2 ≤ p := hp.two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ α := Nat.pow_le_pow_right hp.pos hα
    omega
  have _ : Nontrivial (ZMod (p ^ α)) := ZMod.nontrivial_iff.mpr (by omega)
  have htot : 2 ≤ Nat.totient (p ^ α) := by
    obtain ⟨m, hm⟩ := Nat.totient_even hgt2
    have hpos := Nat.totient_pos.mpr (by omega : 0 < p ^ α)
    rw [hm] at hpos ⊢
    omega
  have _ : Nontrivial (ZMod (p ^ α))ˣ := by
    rw [← Fintype.one_lt_card_iff_nontrivial, ZMod.card_units_eq_totient]
    omega
  exact (nonzeroCleanGraph_not_connected_of_no_nontrivial_idempotent
    (fun e he ↦ (isIdempotentElem_zmod_primePow_iff hp hα e).mp he)).2

/-- **Proposition 3.2(1) (, $k = 1$, $n \neq 2$)**: whenever $n \neq 0$ has
$k = 1$ distinct prime divisor and $n \neq 2$, $\mathrm{ediam}(Cl_2(\mathbb{Z}_n)) = \top$. -/
theorem ediam_nonzeroCleanGraph_zmod_of_primeFactors_card_eq_one {n : ℕ} (hn : n ≠ 0)
    (hk : n.primeFactors.card = 1) (hne2 : n ≠ 2) :
    (nonzeroCleanGraph (ZMod n)).ediam = ⊤ := by
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hk
  have hp_mem : p ∈ n.primeFactors := hp_eq ▸ Finset.mem_singleton_self p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hα : 1 ≤ n.factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp hn (Nat.dvd_of_mem_primeFactors hp_mem)
  have hn_eq : n = p ^ n.factorization p := by
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n :=
      Nat.prod_factorization_pow_eq_self hn
    rw [hp_eq, Finset.prod_singleton] at hprod
    exact hprod.symm
  rw [hn_eq] at hne2 ⊢
  exact ediam_nonzeroCleanGraph_zmod_primePow hp hα hne2

/-- **Proposition 3.2(2) (, $k \ge 2$)**: whenever $n \neq 0$ has $k \ge 2$
distinct prime divisors, $\mathrm{ediam}(Cl_2(\mathbb{Z}_n)) = 3$ and
$\mathrm{diam}(Cl_2(\mathbb{Z}_n)) = 3$. -/
theorem ediam_nonzeroCleanGraph_zmod_of_two_le_primeFactors {n : ℕ} (hn : n ≠ 0)
    (hk : 2 ≤ n.primeFactors.card) :
    (nonzeroCleanGraph (ZMod n)).ediam = 3 ∧ (nonzeroCleanGraph (ZMod n)).diam = 3 := by
  have hex := exists_nontrivial_idempotent_zmod hn hk
  obtain ⟨hed_le, _, hconn⟩ := nonzeroCleanGraph_ediam_le_three_of_nontrivial_idempotent hex
  have hgt2 : 2 < n := by
    by_contra hle2
    interval_cases n
    · exact hn rfl
    · simp at hk
    · rw [Nat.Prime.primeFactors Nat.prime_two, Finset.card_singleton] at hk
      omega
  have _ : NeZero n := ⟨hn⟩
  have _ : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  have htot : 2 ≤ Nat.totient n := by
    obtain ⟨m, hm⟩ := Nat.totient_even hgt2
    have hpos := Nat.totient_pos.mpr (by omega : 0 < n)
    rw [hm] at hpos ⊢
    omega
  have hcard_u : 1 < Fintype.card (ZMod n)ˣ := by
    rw [ZMod.card_units_eq_totient]
    omega
  obtain ⟨u, hu1⟩ := Fintype.exists_ne_of_one_lt_card hcard_u (1 : (ZMod n)ˣ)
  let e₁ : NonzeroIdempotent (ZMod n) := ⟨1, IsIdempotentElem.one, one_ne_zero⟩
  have hd3 : (nonzeroCleanGraph (ZMod n)).edist (e₁, 1) (e₁, u) = 3 :=
    nonzeroCleanGraph_edist_eq_three hconn rfl rfl hu1.symm (by simpa using hu1)
  have hed_ge : (3 : ℕ∞) ≤ (nonzeroCleanGraph (ZMod n)).ediam :=
    hd3 ▸ SimpleGraph.edist_le_ediam
  have hed : (nonzeroCleanGraph (ZMod n)).ediam = 3 := le_antisymm hed_le hed_ge
  refine ⟨hed, ?_⟩
  rw [SimpleGraph.diam, hed]
  rfl

end DiameterOfZModCleanGraph

end Papers.arxiv_2301_09433
