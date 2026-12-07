module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yagub N. Aliyev, "On integer linear combinations of terms of rational cycles for the
generalized 3x+1 problem", arXiv:2307.11990v5, https://arxiv.org/abs/2307.11990 (published in
Notes on Number Theory and Discrete Mathematics 31(3), 658-666 (2025), DOI
10.7546/nntdm.2025.31.3.658-666). Original paper copyright (c) 2023 Yagub N. Aliyev, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General-Base $g$-adic Digits of Rational Numbers (`arXiv:2307.11990v5`, §5)

Elementary $g$-adic truncations and base-$g$ digits for rational numbers whose reduced denominator
is coprime to an arbitrary integer base $g > 1$ (prime or composite), supporting the Section 5
digit-agreement result without restricting the base $p$ to primes.

## Main declarations

All declarations in this module live in `namespace Papers.arxiv_2307_11990`:

- `baseAdicAppr`, `baseAdicDigit`:
  canonical base-$g$ truncation modulo $g^k$ and $d$-th digit for $r \in \mathbb{Q}$.
- `baseAdicAppr_mul_den`, `baseAdicDigit_eventually_eq_of_sub_intCast`:
  congruence characterization and eventual base-$g$ digit agreement for $x, y \in \mathbb{Q}$
  with $\gcd(g, x.\mathrm{den}) = \gcd(g, y.\mathrm{den}) = 1$, $x - y \in \mathbb{Z}$, and
  $y \notin \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2307_11990

/-- Canonical base-$g$ truncation modulo $g^k$ for $r \in \mathbb{Q}$ with
$\gcd(g, r.\mathrm{den}) = 1$. -/
@[expose] def baseAdicAppr (g : ℕ) (r : ℚ) (k : ℕ) : ℕ :=
  ((r.num : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹).val

/-- Definitional unfolding of `baseAdicAppr`. -/
theorem baseAdicAppr_def (g : ℕ) (r : ℚ) (k : ℕ) :
    baseAdicAppr g r k = ((r.num : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹).val :=
  rfl

/-- Canonical $d$-th base-$g$ $g$-adic digit of $r \in \mathbb{Q}$. -/
@[expose] def baseAdicDigit (g : ℕ) (r : ℚ) (d : ℕ) : ℕ :=
  (baseAdicAppr g r (d + 1) / g ^ d) % g

/-- Definitional unfolding of `baseAdicDigit`. -/
theorem baseAdicDigit_def (g : ℕ) (r : ℚ) (d : ℕ) :
    baseAdicDigit g r d = (baseAdicAppr g r (d + 1) / g ^ d) % g :=
  rfl

private lemma baseAdicAppr_lt {g : ℕ} (hg : 1 < g) (r : ℚ) (k : ℕ) :
    baseAdicAppr g r k < g ^ k := by
  have : NeZero (g ^ k) := ⟨(pow_pos (by omega : 0 < g) k).ne'⟩
  exact ZMod.val_lt _

/-- Congruence characterization of `baseAdicAppr`:
$r.\mathrm{den} \cdot \mathrm{baseAdicAppr}(g, r, k) \equiv r.\mathrm{num} \pmod{g^k}$. -/
theorem baseAdicAppr_mul_den {g : ℕ} (hg : 1 < g) {r : ℚ} (hr : Nat.Coprime g r.den) (k : ℕ) :
    (r.den : ZMod (g ^ k)) * (baseAdicAppr g r k : ZMod (g ^ k)) = (r.num : ZMod (g ^ k)) := by
  have : NeZero (g ^ k) := ⟨(pow_pos (by omega : 0 < g) k).ne'⟩
  have hinv := ZMod.coe_mul_inv_eq_one r.den (hr.symm.pow_right k)
  rw [baseAdicAppr_def, ZMod.natCast_zmod_val]
  calc (r.den : ZMod (g ^ k)) * ((r.num : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹)
      = (r.num : ZMod (g ^ k)) * ((r.den : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹) := by ring
    _ = (r.num : ZMod (g ^ k)) := by rw [hinv, mul_one]

private lemma baseAdicAppr_eq_of_lt {g : ℕ} (hg : 1 < g) {r : ℚ} (hr : Nat.Coprime g r.den)
    {k A : ℕ} (hA : A < g ^ k)
    (hcong : ((r.den : ℤ) * (A : ℤ) : ZMod (g ^ k)) = (r.num : ZMod (g ^ k))) :
    baseAdicAppr g r k = A := by
  have : NeZero (g ^ k) := ⟨(pow_pos (by omega : 0 < g) k).ne'⟩
  have hinv := ZMod.coe_mul_inv_eq_one r.den (hr.symm.pow_right k)
  have hmod : (r.num : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹ = (A : ZMod (g ^ k)) := by
    calc (r.num : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹
        = ((r.den : ZMod (g ^ k)) * (A : ZMod (g ^ k))) * (r.den : ZMod (g ^ k))⁻¹ := by
          simpa using congrArg (· * (r.den : ZMod (g ^ k))⁻¹) hcong.symm
      _ = (A : ZMod (g ^ k)) * ((r.den : ZMod (g ^ k)) * (r.den : ZMod (g ^ k))⁻¹) := by ring
      _ = (A : ZMod (g ^ k)) := by rw [hinv, mul_one]
  rw [baseAdicAppr_def, hmod, ZMod.val_natCast_of_lt hA]

private lemma baseAdicAppr_mod_le {g : ℕ} (hg : 1 < g) {r : ℚ} (hr : Nat.Coprime g r.den)
    {k m : ℕ} (hkm : k ≤ m) :
    baseAdicAppr g r m % g ^ k = baseAdicAppr g r k := by
  refine (baseAdicAppr_eq_of_lt hg hr (Nat.mod_lt _ (pow_pos (by omega) k)) ?_).symm
  have hdvd_m : ((g ^ m : ℕ) : ℤ) ∣ (r.den : ℤ) * (baseAdicAppr g r m : ℤ) - r.num := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.2 (baseAdicAppr_mul_den hg hr m)
  have hdvd : ((g ^ k : ℕ) : ℤ) ∣ (r.den : ℤ) * (baseAdicAppr g r m : ℤ) - r.num :=
    (Int.natCast_dvd_natCast.2 (Nat.pow_dvd_pow g hkm)).trans hdvd_m
  have hzero : (((r.den : ℤ) * (baseAdicAppr g r m : ℤ) - r.num : ℤ) : ZMod (g ^ k)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  have hmod : ((baseAdicAppr g r m % g ^ k : ℕ) : ZMod (g ^ k)) =
      (baseAdicAppr g r m : ZMod (g ^ k)) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact Nat.mod_modEq _ _
  push_cast at hzero
  rw [Int.cast_natCast, Int.cast_natCast, hmod]
  exact sub_eq_zero.1 hzero

private lemma baseAdicAppr_succ_eq {g : ℕ} (hg : 1 < g) {r : ℚ} (hr : Nat.Coprime g r.den)
    (k : ℕ) :
    baseAdicAppr g r (k + 1) = baseAdicAppr g r k + baseAdicDigit g r k * g ^ k := by
  have hlt : baseAdicAppr g r (k + 1) / g ^ k < g :=
    Nat.div_lt_of_lt_mul (by rw [← pow_succ]; exact baseAdicAppr_lt hg r (k + 1))
  rw [baseAdicDigit_def, Nat.mod_eq_of_lt hlt, ← baseAdicAppr_mod_le hg hr (Nat.le_succ k)]
  have hdiv := Nat.mod_add_div (baseAdicAppr g r (k + 1)) (g ^ k)
  rw [mul_comm] at hdiv
  exact hdiv.symm

private lemma not_eventually_baseAdicDigit_eq_sub_one {g : ℕ} (hg : 1 < g) {r : ℚ}
    (hr : Nat.Coprime g r.den) (hnot : ¬ ∃ m : ℤ, (m : ℚ) = r) :
    ¬ ∃ N : ℕ, ∀ k ≥ N, baseAdicDigit g r k = g - 1 := by
  rintro ⟨N, hN⟩
  have hsum : ∀ t : ℕ,
      baseAdicAppr g r (N + t) + g ^ N = baseAdicAppr g r N + g ^ (N + t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [← add_assoc, baseAdicAppr_succ_eq hg hr (N + t), hN (N + t) (by omega), pow_succ']
      obtain ⟨g', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g ≠ 0)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one] at ih ⊢
      linarith [ih]
  set D : ℤ := (r.den : ℤ) * ((baseAdicAppr g r N : ℤ) - (g ^ N : ℤ)) - r.num
  have hdvd : ((g ^ (N + (D.natAbs + 1)) : ℕ) : ℤ) ∣ D := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h1 := baseAdicAppr_mul_den hg hr (N + (D.natAbs + 1))
    have hsub := congrArg (Nat.cast : ℕ → ZMod (g ^ (N + (D.natAbs + 1)))) (hsum (D.natAbs + 1))
    simp only [Nat.cast_add, Nat.cast_pow] at hsub
    have hz : ((g : ZMod (g ^ (N + (D.natAbs + 1)))) ^ (N + (D.natAbs + 1))) = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    rw [hz, add_zero] at hsub
    have h2 : (baseAdicAppr g r N : ZMod (g ^ (N + (D.natAbs + 1)))) -
        (g : ZMod (g ^ (N + (D.natAbs + 1)))) ^ N =
        (baseAdicAppr g r (N + (D.natAbs + 1)) : ZMod (g ^ (N + (D.natAbs + 1)))) :=
      sub_eq_of_eq_add hsub.symm
    dsimp only [D]
    push_cast
    rw [h2]
    exact sub_eq_zero.2 h1
  have hlt : D.natAbs < g ^ (N + (D.natAbs + 1)) :=
    lt_of_lt_of_le (by omega) (Nat.lt_pow_self hg).le
  have hD0 : D = 0 := by
    by_contra hne
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hne) (Int.natCast_dvd.1 hdvd)
    omega
  refine hnot ⟨(baseAdicAppr g r N : ℤ) - (g ^ N : ℤ), ?_⟩
  have hmul : (((baseAdicAppr g r N : ℤ) - (g ^ N : ℤ) : ℤ) : ℚ) * (r.den : ℚ) = (r.num : ℚ) := by
    have hZ : ((baseAdicAppr g r N : ℤ) - (g ^ N : ℤ)) * (r.den : ℤ) = r.num := by
      linarith [sub_eq_zero.1 hD0]
    exact_mod_cast hZ
  have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
  conv_rhs => rw [← Rat.num_div_den r]
  exact (eq_div_iff hden0).2 hmul

private lemma baseAdicDigit_eventually_eq_of_sub_natCast {g : ℕ} (hg : 1 < g) {x y : ℚ}
    (hx : Nat.Coprime g x.den) (hy : Nat.Coprime g y.den) {m : ℕ}
    (hsub : x - y = (m : ℚ)) (hy_not : ¬ ∃ a : ℤ, (a : ℚ) = y) :
    ∃ N : ℕ, ∀ d ≥ N, baseAdicDigit g x d = baseAdicDigit g y d := by
  have hnot : ∀ N, ∃ k ≥ N, baseAdicDigit g y k ≠ g - 1 := by
    intro N
    by_contra h
    push Not at h
    exact not_eventually_baseAdicDigit_eq_sub_one hg hy hy_not ⟨N, h⟩
  obtain ⟨M, hMK, hMne⟩ := hnot (m + 1)
  have hdig_lt : baseAdicDigit g y M < g := Nat.mod_lt _ (by omega)
  have hm_lt : m < g ^ M := lt_of_lt_of_le (lt_trans (Nat.lt_succ_self m) (Nat.lt_pow_self hg))
    (Nat.pow_le_pow_right (by omega) hMK)
  have happr_lt : baseAdicAppr g y (M + 1) + m < g ^ (M + 1) := by
    rw [baseAdicAppr_succ_eq hg hy M, pow_succ']
    have h1 := baseAdicAppr_lt hg y M
    have h2 : baseAdicDigit g y M + 2 ≤ g := by omega
    nlinarith
  have happr_eq : ∀ k ≥ M + 1, baseAdicAppr g x k = baseAdicAppr g y k + m := by
    intro k hk
    have hmod := baseAdicAppr_mod_le hg hy hk
    have hdiv := Nat.div_add_mod (baseAdicAppr g y k) (g ^ (M + 1))
    set q0 := baseAdicAppr g y k / g ^ (M + 1)
    have hpow : g ^ k = g ^ (M + 1) * g ^ (k - (M + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hk]
    have hq0 : q0 < g ^ (k - (M + 1)) := by
      have hk_lt := baseAdicAppr_lt hg y k
      rw [hpow] at hk_lt
      nlinarith [pow_pos (by omega : 0 < g) (M + 1)]
    have hsum_lt : baseAdicAppr g y k + m < g ^ k := by
      rw [← hdiv, hmod, hpow]
      have : q0 + 1 ≤ g ^ (k - (M + 1)) := hq0
      nlinarith [pow_pos (by omega : 0 < g) (M + 1)]
    refine baseAdicAppr_eq_of_lt hg hx hsum_lt ?_
    have hratZ : (y.num + (m : ℤ) * (y.den : ℤ)) * (x.den : ℤ) = x.num * (y.den : ℤ) := by
      have hq : (x.num : ℚ) / (x.den : ℚ) - (y.num : ℚ) / (y.den : ℚ) = (m : ℚ) := by
        simpa [Rat.num_div_den] using hsub
      have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
      have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.den_nz
      exact_mod_cast (by field_simp at hq; linarith :
        ((y.num : ℚ) + (m : ℚ) * (y.den : ℚ)) * (x.den : ℚ) = (x.num : ℚ) * (y.den : ℚ))
    have hyinv := ZMod.coe_mul_inv_eq_one y.den (hy.symm.pow_right k)
    have hcong_y : (y.den : ZMod (g ^ k)) * (baseAdicAppr g y k : ZMod (g ^ k)) =
        (y.num : ZMod (g ^ k)) := by
      simpa using baseAdicAppr_mul_den hg hy k
    have hrat_zm : ((y.num : ZMod (g ^ k)) + (m : ZMod (g ^ k)) * (y.den : ZMod (g ^ k))) *
        (x.den : ZMod (g ^ k)) = (x.num : ZMod (g ^ k)) * (y.den : ZMod (g ^ k)) := by
      have h := congrArg (Int.cast : ℤ → ZMod (g ^ k)) hratZ
      push_cast at h
      exact h
    have hZMod :
        ((x.den : ℤ) * ((baseAdicAppr g y k + m : ℕ) : ℤ) : ZMod (g ^ k)) *
            (y.den : ZMod (g ^ k)) =
          (x.num : ZMod (g ^ k)) * (y.den : ZMod (g ^ k)) := by
      push_cast
      calc (x.den : ZMod (g ^ k)) * ((baseAdicAppr g y k : ZMod (g ^ k)) + m) *
              (y.den : ZMod (g ^ k))
          = ((y.den : ZMod (g ^ k)) * (baseAdicAppr g y k : ZMod (g ^ k)) +
              (m : ZMod (g ^ k)) * (y.den : ZMod (g ^ k))) * (x.den : ZMod (g ^ k)) := by ring
        _ = ((y.num : ZMod (g ^ k)) + (m : ZMod (g ^ k)) * (y.den : ZMod (g ^ k))) *
              (x.den : ZMod (g ^ k)) := by rw [hcong_y]
        _ = (x.num : ZMod (g ^ k)) * (y.den : ZMod (g ^ k)) := hrat_zm
    calc ((x.den : ℤ) * ((baseAdicAppr g y k + m : ℕ) : ℤ) : ZMod (g ^ k))
        = ((x.den : ℤ) * ((baseAdicAppr g y k + m : ℕ) : ℤ) : ZMod (g ^ k)) *
            ((y.den : ZMod (g ^ k)) * (y.den : ZMod (g ^ k))⁻¹) := by rw [hyinv, mul_one]
      _ = (((x.den : ℤ) * ((baseAdicAppr g y k + m : ℕ) : ℤ) : ZMod (g ^ k)) *
            (y.den : ZMod (g ^ k))) * (y.den : ZMod (g ^ k))⁻¹ := by ring
      _ = ((x.num : ZMod (g ^ k)) * (y.den : ZMod (g ^ k))) * (y.den : ZMod (g ^ k))⁻¹ := by
          rw [hZMod]
      _ = (x.num : ZMod (g ^ k)) := by rw [mul_assoc, hyinv, mul_one]
  refine ⟨M + 1, fun d hd ↦ ?_⟩
  have h1 := happr_eq (d + 1) (by omega)
  have h2 := happr_eq d hd
  have hlt_d : baseAdicAppr g y d + m < g ^ d := by
    have := baseAdicAppr_lt hg x d
    omega
  conv_lhs => rw [baseAdicDigit_def, h1, baseAdicAppr_succ_eq hg hy d]
  have hdiv_eq :
      (baseAdicAppr g y d + baseAdicDigit g y d * g ^ d + m) / g ^ d = baseAdicDigit g y d := by
    rw [show baseAdicAppr g y d + baseAdicDigit g y d * g ^ d + m =
        (baseAdicAppr g y d + m) + g ^ d * baseAdicDigit g y d by ring,
      Nat.add_mul_div_left _ _ (pow_pos (by omega) d), Nat.div_eq_of_lt hlt_d, zero_add]
  rw [hdiv_eq, Nat.mod_eq_of_lt (by rw [baseAdicDigit_def]; exact Nat.mod_lt _ (by omega))]

/-- If $x, y \in \mathbb{Q}$ have denominators coprime to $g > 1$, differ by an integer, and
$y \notin \mathbb{Z}$, then their canonical base-$g$ digits agree from some place value onward. -/
theorem baseAdicDigit_eventually_eq_of_sub_intCast {g : ℕ} (hg : 1 < g) {x y : ℚ}
    (hx : Nat.Coprime g x.den) (hy : Nat.Coprime g y.den) {z : ℤ}
    (hsub : x - y = (z : ℚ)) (hy_not : ¬ ∃ a : ℤ, (a : ℚ) = y) :
    ∃ N : ℕ, ∀ d ≥ N, baseAdicDigit g x d = baseAdicDigit g y d := by
  have hx_not : ¬ ∃ a : ℤ, (a : ℚ) = x := by
    rintro ⟨a, ha⟩
    exact hy_not ⟨a - z, by push_cast; linarith [ha, hsub]⟩
  rcases le_or_gt (0 : ℤ) z with hz0 | hz0
  · lift z to ℕ using hz0
    exact baseAdicDigit_eventually_eq_of_sub_natCast hg hx hy (by simpa using hsub) hy_not
  · have hneg : 0 ≤ -z := by omega
    lift -z to ℕ using hneg with m hm
    have hsub' : y - x = (m : ℚ) := by
      have : (m : ℚ) = -(z : ℚ) := by exact_mod_cast hm
      linarith [hsub]
    obtain ⟨N, hN⟩ := baseAdicDigit_eventually_eq_of_sub_natCast hg hy hx hsub' hx_not
    exact ⟨N, fun d hd ↦ (hN d hd).symm⟩

end Papers.arxiv_2307_11990
