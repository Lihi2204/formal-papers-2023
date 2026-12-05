module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.Basic

import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Automorphism Groups of Elliptic Curves over $\mathbb{Z}_{2^m}$ and $\mathbb{Z}_{3^m}$

Proves that every elliptic Weierstrass curve over $\mathbb{Z}_{2^m}$ or $\mathbb{Z}_{3^m}$
for $m \ge 2$ has automorphism group of order $2$, consisting precisely of `1` and
`negWeierstrassChange W = ⟨-1, 0, -W.a₁, -W.a₃⟩`.

## Main declarations

- `negWeierstrassChange`, `negWeierstrassChange_smul`, `negWeierstrassChange_ne_one`
- `mem_autGroup_u_pow_twelve`
- `aut_eq_one_of_zmod_two_pow`, `autGroup_zmod_two_pow`, `natCard_autGroup_zmod_two_pow`
- `autGroup_zmod_three_pow`, `natCard_autGroup_zmod_three_pow`

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`):
  - Supporting Open Problem  (`1864-1881`, Cases 3 and 4: $n = 2^m$ and $n = 3^m$,
    $m \ge 2$).
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section NegationAndOrder

variable {R : Type*} [CommRing R]

/-- The negation automorphism `⟨-1, 0, -W.a₁, -W.a₃⟩` of a Weierstrass curve `W`. -/
def negWeierstrassChange (W : WeierstrassCurve R) : VariableChange R := ⟨-1, 0, -W.a₁, -W.a₃⟩

/-- Definitional unfolding of `negWeierstrassChange`. -/
lemma negWeierstrassChange_def (W : WeierstrassCurve R) :
    negWeierstrassChange W = ⟨-1, 0, -W.a₁, -W.a₃⟩ := by rfl

/-- The `u`-coordinate of `negWeierstrassChange W` is `-1`. -/
@[simp] lemma negWeierstrassChange_u (W : WeierstrassCurve R) :
    (negWeierstrassChange W).u = -1 := by rfl

/-- The `r`-coordinate of `negWeierstrassChange W` is `0`. -/
@[simp] lemma negWeierstrassChange_r (W : WeierstrassCurve R) :
    (negWeierstrassChange W).r = 0 := by rfl

/-- The `s`-coordinate of `negWeierstrassChange W` is `-W.a₁`. -/
@[simp] lemma negWeierstrassChange_s (W : WeierstrassCurve R) :
    (negWeierstrassChange W).s = -W.a₁ := by rfl

/-- The `t`-coordinate of `negWeierstrassChange W` is `-W.a₃`. -/
@[simp] lemma negWeierstrassChange_t (W : WeierstrassCurve R) :
    (negWeierstrassChange W).t = -W.a₃ := by rfl

/-- `negWeierstrassChange W` fixes `W`. -/
theorem negWeierstrassChange_smul (W : WeierstrassCurve R) : negWeierstrassChange W • W = W := by
  ext <;> simp only [negWeierstrassChange_def, variableChange_def, inv_neg, inv_one,
    Units.val_neg, Units.val_one] <;> ring

/-- `negWeierstrassChange W` lies in `W.autGroup`. -/
lemma negWeierstrassChange_mem_autGroup (W : WeierstrassCurve R) :
    negWeierstrassChange W ∈ W.autGroup :=
  MulAction.mem_stabilizer_iff.mpr (negWeierstrassChange_smul W)

/-- `negWeierstrassChange W` is an involution. -/
lemma negWeierstrassChange_mul_self (W : WeierstrassCurve R) :
    negWeierstrassChange W * negWeierstrassChange W = 1 := by
  ext <;> simp [negWeierstrassChange_def, VariableChange.mul_def, VariableChange.one_def,
    Odd.neg_one_pow (by decide : Odd 3)]

private lemma eq_neg_of_mul_neg_eq_one {W : WeierstrassCurve R} {C : VariableChange R}
    (h : C * negWeierstrassChange W = 1) : C = negWeierstrassChange W := by
  rw [← mul_one C, ← negWeierstrassChange_mul_self W, ← mul_assoc, h, one_mul]

/-- When `(-1 : R) ≠ 1`, `negWeierstrassChange W ≠ 1`. -/
theorem negWeierstrassChange_ne_one (W : WeierstrassCurve R) (h : (-1 : R) ≠ 1) :
    negWeierstrassChange W ≠ 1 := fun heq =>
  h (by simpa [VariableChange.one_def] using congrArg (fun C : VariableChange R => (C.u : R)) heq)

/-- Any automorphism `C` of an elliptic Weierstrass curve `W` satisfies `C.u ^ 12 = 1`. -/
theorem mem_autGroup_u_pow_twelve {W : WeierstrassCurve R} [W.IsElliptic]
    {C : VariableChange R} (hC : C ∈ W.autGroup) : C.u ^ 12 = 1 := by
  have hΔ : (C • W).Δ = W.Δ := congrArg WeierstrassCurve.Δ (MulAction.mem_stabilizer_iff.mp hC)
  rw [variableChange_Δ] at hΔ
  have hinv : (C.u⁻¹ : Rˣ) ^ 12 = 1 := Units.ext (by
    simpa [Units.val_pow_eq_pow_val] using
      W.isUnit_Δ.mul_right_cancel (hΔ.trans (one_mul W.Δ).symm))
  simpa using congrArg (· ⁻¹) hinv

private lemma mul_inv_pow_eq_one (u : Rˣ) (k : ℕ) : (u : R) ^ k * (u⁻¹ : Rˣ) ^ k = 1 := by
  rw [← mul_pow]; simp

private lemma two_mul_s_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) : 2 * C.s = ((C.u : R) - 1) * W.a₁ := by
  have h := congrArg ((C.u : R) * ·) (congrArg WeierstrassCurve.a₁ hCE)
  rw [variableChange_a₁, ← mul_assoc, Units.mul_inv, one_mul] at h; linear_combination h

private lemma three_mul_r_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) : 3 * C.r = ((C.u : R) ^ 2 - 1) * W.a₂ + C.s * W.a₁ + C.s ^ 2 := by
  have h := congrArg ((C.u : R) ^ 2 * ·) (congrArg WeierstrassCurve.a₂ hCE)
  rw [variableChange_a₂, ← mul_assoc, mul_inv_pow_eq_one C.u 2, one_mul] at h; linear_combination h

private lemma two_mul_t_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) : 2 * C.t = ((C.u : R) ^ 3 - 1) * W.a₃ - C.r * W.a₁ := by
  have h := congrArg ((C.u : R) ^ 3 * ·) (congrArg WeierstrassCurve.a₃ hCE)
  rw [variableChange_a₃, ← mul_assoc, mul_inv_pow_eq_one C.u 3, one_mul] at h; linear_combination h

private lemma a₄_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R} (hCE : C • W = W) :
    ((C.u : R) ^ 4 - 1) * W.a₄ = 2 * C.r * W.a₂ - C.s * W.a₃ - (C.t + C.r * C.s) * W.a₁ +
      3 * C.r ^ 2 - 2 * C.s * C.t := by
  have h := congrArg ((C.u : R) ^ 4 * ·) (congrArg WeierstrassCurve.a₄ hCE)
  rw [variableChange_a₄, ← mul_assoc, mul_inv_pow_eq_one C.u 4, one_mul] at h; linear_combination -h

private lemma a₄_eq_of_smul_eq_of_pow_four {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) (hu4 : C.u ^ 4 = 1) : C.t * W.a₁ + C.s * W.a₃ =
      2 * C.r * W.a₂ - C.r * C.s * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t := by
  have hu : (C.u : R) ^ 4 = 1 := by simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu4
  have h4 := a₄_eq_of_smul_eq hCE; rw [hu, sub_self, zero_mul] at h4; linear_combination h4

private lemma a₆_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R} (hCE : C • W = W) :
    C.t * (W.a₃ + C.t) = (1 - (C.u : R) ^ 6) * W.a₆ + C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 -
      C.r * C.t * W.a₁ := by
  have h := congrArg ((C.u : R) ^ 6 * ·) (congrArg WeierstrassCurve.a₆ hCE)
  rw [variableChange_a₆, ← mul_assoc, mul_inv_pow_eq_one C.u 6, one_mul] at h; linear_combination -h

private lemma twelve_mul_r_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) : 12 * C.r = ((C.u : R) ^ 2 - 1) * W.b₂ := by
  have h := congrArg ((C.u : R) ^ 2 * ·) (congrArg WeierstrassCurve.b₂ hCE)
  rw [variableChange_b₂, ← mul_assoc, mul_inv_pow_eq_one C.u 2, one_mul] at h; linear_combination h

private lemma u_pow_four_mul_c₄_eq_of_smul_eq {W : WeierstrassCurve R} {C : VariableChange R}
    (hCE : C • W = W) : (C.u : R) ^ 4 * W.c₄ = W.c₄ := by
  have h := congrArg ((C.u : R) ^ 4 * ·) (congrArg WeierstrassCurve.c₄ hCE)
  rw [variableChange_c₄, ← mul_assoc, mul_inv_pow_eq_one C.u 4, one_mul] at h; exact h.symm

private lemma natCard_eq_two_of_autGroup_eq_pair (W : WeierstrassCurve R)
    (hneg : negWeierstrassChange W ≠ 1)
    (hall : ∀ C ∈ W.autGroup, C = 1 ∨ C = negWeierstrassChange W) :
    Nat.card W.autGroup = 2 := by
  classical
  have hbij : Nat.card W.autGroup = Nat.card Bool := Nat.card_congr
    { toFun := fun C => decide (C.1 = 1)
      invFun := fun b =>
        if b then 1 else ⟨negWeierstrassChange W, negWeierstrassChange_mem_autGroup W⟩
      left_inv := fun C => Subtype.ext (by
        by_cases h1 : C.1 = 1 <;> simp [h1, (fun h => ((hall C.1 C.2).resolve_left h).symm)])
      right_inv := fun b => by cases b <;> simp [hneg] }
  rw [hbij, Nat.card_eq_fintype_card, Fintype.card_bool]

end NegationAndOrder

section ZModPowHelpers

private lemma pow_eq_one_of_coprime {G : Type*} [Group G] (x : G) {a b : ℕ}
    (ha : x ^ a = 1) (hb : x ^ b = 1) (hcop : Nat.Coprime a b) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (hcop ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one ha) (orderOf_dvd_of_pow_eq_one hb)))

private lemma neZero_pow {p : ℕ} (hp : p ≠ 0) (m : ℕ) : NeZero (p ^ m) := ⟨pow_ne_zero m hp⟩

private lemma pow_dvd_mod_iff {p m k : ℕ} (n : ℕ) (hk : k ≤ m) :
    p ^ k ∣ n % p ^ m ↔ p ^ k ∣ n := by
  have hd := Nat.pow_dvd_pow p hk; have hmod := Nat.mod_add_div n (p ^ m)
  exact ⟨fun h => hmod ▸ dvd_add h (dvd_mul_of_dvd_left hd _),
    fun h => (Nat.dvd_add_left (dvd_mul_of_dvd_left hd _)).mp (hmod.symm ▸ h)⟩

private lemma pow_dvd_castHom_iff {p m k : ℕ} (hp : p ≠ 0) (a : ZMod (p ^ m)) (hk : k ≤ m) :
    p ^ k ∣ a.val ↔ ZMod.castHom (Nat.pow_dvd_pow p hk) (ZMod (p ^ k)) a = 0 := by
  have := neZero_pow hp m
  conv_rhs => rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]

private lemma castHom_prime_eq_zero_iff {p m : ℕ} (hp : p ≠ 0) (a : ZMod (p ^ m)) (hm : 1 ≤ m) :
    ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a = 0 ↔ p ∣ a.val := by
  have := neZero_pow hp m
  conv_lhs => rw [← ZMod.natCast_zmod_val a, map_natCast, ZMod.natCast_eq_zero_iff]

private lemma isUnit_zmod_prime_pow_iff {p m : ℕ} (hp : p.Prime) (a : ZMod (p ^ m)) (hm : 1 ≤ m) :
    IsUnit a ↔ ¬ p ∣ a.val := by
  have := neZero_pow hp.ne_zero m
  rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega),
    Nat.coprime_comm, hp.coprime_iff_not_dvd, ZMod.natCast_zmod_val]

private lemma isUnit_zmod_prime_pow_iff_castHom {p m : ℕ} (hp : p.Prime) (a : ZMod (p ^ m))
    (hm : 1 ≤ m) : IsUnit a ↔ ZMod.castHom (dvd_pow_self p (by omega)) (ZMod p) a ≠ 0 := by
  rw [isUnit_zmod_prime_pow_iff hp a hm, ne_eq, castHom_prime_eq_zero_iff hp.ne_zero a hm]

private lemma isUnit_of_coprime_pow {q p m : ℕ} (hp : p ≠ 0) (hqp : Nat.Coprime q p) :
    IsUnit ((q : ℕ) : ZMod (p ^ m)) := by
  have := neZero_pow hp m; rw [ZMod.isUnit_iff_coprime]; exact hqp.pow_right m

private lemma eq_zero_of_pow_dvd {p m : ℕ} (hp : p ≠ 0) {a : ZMod (p ^ m)}
    (ha : p ^ m ∣ a.val) : a = 0 := by
  have := neZero_pow hp m
  rw [← ZMod.val_eq_zero]; exact Nat.eq_zero_of_dvd_of_lt ha (ZMod.val_lt a)

private lemma val_sub_one_of_pos {n : ℕ} [NeZero n] {u : ZMod n} (hu : 1 ≤ u.val) :
    (u - 1).val = u.val - 1 := by
  conv_lhs => rw [← ZMod.natCast_zmod_val u]
  rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_sub hu,
    ZMod.val_natCast_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (ZMod.val_lt u))]

private lemma neg_one_ne_one_zmod {n : ℕ} (hn : 2 < n) : (-1 : ZMod n) ≠ 1 := fun h => by
  have hd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp
    (by simpa using (show (2 : ZMod n) = 0 by linear_combination -h))
  have := Nat.le_of_dvd Nat.two_pos hd; omega

private lemma u_mul_neg_val (n : ℕ) [Fact (1 < n)] (W : WeierstrassCurve (ZMod n))
    (C : VariableChange (ZMod n)) :
    ((C * negWeierstrassChange W).u : ZMod n).val = n - (C.u : ZMod n).val := by
  rw [show ((C * negWeierstrassChange W).u : ZMod n) = -(C.u : ZMod n) by
    simp [VariableChange.mul_def], ZMod.neg_val]; simp [C.u.isUnit.ne_zero]

end ZModPowHelpers

section ZModTwoPow

private lemma cast2_eq_zero {m k : ℕ} {a : ZMod (2 ^ m)} (ha : 2 ^ k ∣ a.val) (hk : k ≤ m) :
    ZMod.castHom (Nat.pow_dvd_pow 2 hk) (ZMod (2 ^ k)) a = 0 :=
  (pow_dvd_castHom_iff (by decide) a hk).mp ha

private lemma two_pow_dvd_mul_of_le {m k k₁ k₂ : ℕ} {a b : ZMod (2 ^ m)}
    (ha : 2 ^ k₁ ∣ a.val) (hb : 2 ^ k₂ ∣ b.val) (hkm : k ≤ m) (hk : k ≤ k₁ + k₂) :
    2 ^ k ∣ (a * b).val := by
  have := neZero_pow (by decide : 2 ≠ 0) m; rw [ZMod.val_mul, pow_dvd_mod_iff _ hkm]
  exact dvd_trans (Nat.pow_dvd_pow 2 hk) (by rw [pow_add]; exact mul_dvd_mul ha hb)

private lemma mul_eq_zero_of_pow_dvd {m k₁ k₂ : ℕ} {a b : ZMod (2 ^ m)}
    (ha : 2 ^ k₁ ∣ a.val) (hb : 2 ^ k₂ ∣ b.val) (hk : m ≤ k₁ + k₂) : a * b = 0 :=
  eq_zero_of_pow_dvd (by decide) (two_pow_dvd_mul_of_le ha hb le_rfl hk)

private lemma two_pow_dvd_two_mul_iff {m k : ℕ} (a : ZMod (2 ^ m)) (hk : k + 1 ≤ m) :
    2 ^ (k + 1) ∣ (2 * a).val ↔ 2 ^ k ∣ a.val := by
  have := neZero_pow (by decide : 2 ≠ 0) m
  rw [show (2 * a : ZMod (2 ^ m)) = ((2 * a.val : ℕ) : ZMod (2 ^ m)) by push_cast; simp,
    ZMod.val_natCast, pow_dvd_mod_iff _ hk, pow_succ', Nat.mul_dvd_mul_iff_left (by decide)]

private lemma isUnit_zmod_two_pow_iff {m : ℕ} (a : ZMod (2 ^ m)) (hm : 1 ≤ m) :
    IsUnit a ↔ a.val % 2 = 1 := by
  rw [isUnit_zmod_prime_pow_iff Nat.prime_two a hm, Nat.dvd_iff_mod_eq_zero]; omega

private lemma two_pow_dvd_isUnit_mul_iff {m k : ℕ} {u : ZMod (2 ^ m)} (hu : IsUnit u)
    (a : ZMod (2 ^ m)) (hk : k ≤ m) : 2 ^ k ∣ (u * a).val ↔ 2 ^ k ∣ a.val := by
  rw [pow_dvd_castHom_iff (by decide) _ hk, map_mul,
    (hu.map (ZMod.castHom (Nat.pow_dvd_pow 2 hk) (ZMod (2 ^ k)))).mul_right_eq_zero,
    pow_dvd_castHom_iff (by decide) _ hk]

private lemma two_pow_dvd_twelve_mul_iff {m k : ℕ} (h3 : IsUnit (3 : ZMod (2 ^ m)))
    (a : ZMod (2 ^ m)) (hk : k + 2 ≤ m) : 2 ^ (k + 2) ∣ (12 * a).val ↔ 2 ^ k ∣ a.val := by
  rw [show (12 * a : ZMod (2 ^ m)) = 2 * (2 * (3 * a)) by ring, two_pow_dvd_two_mul_iff _ hk,
    two_pow_dvd_two_mul_iff _ (by omega), two_pow_dvd_isUnit_mul_iff h3 _ (by omega)]

private lemma two_pow_dvd_mul_right {m k : ℕ} {a : ZMod (2 ^ m)} (ha : 2 ^ k ∣ a.val)
    (b : ZMod (2 ^ m)) (hk : k ≤ m) : 2 ^ k ∣ (a * b).val :=
  two_pow_dvd_mul_of_le (k₂ := 0) ha (one_dvd _) hk (by omega)

private lemma two_mul_eq_zero_of_dvd {m : ℕ} (hm : 1 ≤ m) {a : ZMod (2 ^ m)}
    (ha : 2 ^ (m - 1) ∣ a.val) : 2 * a = 0 := by
  have h := (two_pow_dvd_two_mul_iff a (by omega : m - 1 + 1 ≤ m)).mpr ha
  rw [Nat.sub_add_cancel hm] at h; exact eq_zero_of_pow_dvd (by decide) h

private lemma zmod_two_pow_a1_or_a3_odd {m : ℕ} (hm : 1 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) [W.IsElliptic] :
    W.a₁.val % 2 = 1 ∨ (2 ∣ W.a₁.val ∧ W.a₃.val % 2 = 1) := by
  let π : ZMod (2 ^ m) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
  have h13 := WeierstrassCurve.a₁_ne_zero_or_a₃_ne_zero_of_Δ_ne_zero_of_two_eq_zero
    (W.map π) (W.map π).isUnit_Δ.ne_zero (by decide)
  by_cases ha1 : 2 ∣ W.a₁.val
  · refine .inr ⟨ha1, ?_⟩
    have : ¬ 2 ∣ W.a₃.val := fun h => h13.elim
      (· ((castHom_prime_eq_zero_iff (by decide) W.a₁ hm).mpr ha1))
      (· ((castHom_prime_eq_zero_iff (by decide) W.a₃ hm).mpr h))
    omega
  · exact .inl (by omega)

private lemma zmod_two_pow_u_pow_four {m : ℕ} (hm : 1 ≤ m)
    {W : WeierstrassCurve (ZMod (2 ^ m))} [W.IsElliptic]
    {C : VariableChange (ZMod (2 ^ m))} (hC : C ∈ W.autGroup) : C.u ^ 4 = 1 := by
  have := neZero_pow (by decide : 2 ≠ 0) m
  have hcard : C.u ^ (2 ^ (m - 1)) = 1 := by
    have ht : Fintype.card (ZMod (2 ^ m))ˣ = 2 ^ (m - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_two (by omega)]; simp
    simpa [ht] using pow_card_eq_one (x := C.u)
  exact pow_eq_one_of_coprime (C.u ^ 4)
    (by simpa [← pow_mul] using mem_autGroup_u_pow_twelve hC)
    (by rw [← pow_mul, mul_comm, pow_mul, hcard, one_pow])
    ((by decide : Nat.Coprime 3 2).pow_right (m - 1))

private lemma two_pow_dvd_of_dvd_mul_two_odd {k a b : ℕ} (hb : b % 2 = 1)
    (hdvd : 2 ^ (k + 1) ∣ a * (2 * b)) : 2 ^ k ∣ a := by
  rw [pow_succ', show a * (2 * b) = 2 * (a * b) by ring] at hdvd
  exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)).pow_left
    k).dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by decide)).mp hdvd)

private lemma two_pow_sub_one_dvd_u_sub_one_of_sq {k n : ℕ} (hk : 1 ≤ k) (hn : n % 4 = 1)
    (hdvd : 2 ^ k ∣ n ^ 2 - 1) : 2 ^ (k - 1) ∣ n - 1 := by
  have hn1 : 1 ≤ n := by omega
  have hfac : n ^ 2 - 1 = (n - 1) * (2 * ((n + 1) / 2)) := by
    zify [hn1, Nat.one_le_pow 2 n hn1]
    rw [show (2 * ((n + 1) / 2) : ℤ) = (n : ℤ) + 1 by omega]; ring
  rw [← Nat.sub_add_cancel hk, hfac] at hdvd; exact two_pow_dvd_of_dvd_mul_two_odd (by omega) hdvd

private lemma two_pow_sub_two_dvd_u_sub_one {m : ℕ} (hm : 2 ≤ m) {u : (ZMod (2 ^ m))ˣ}
    (hu4 : u ^ 4 = 1) (humod : (u : ZMod (2 ^ m)).val % 4 = 1) :
    2 ^ (m - 2) ∣ ((u : ZMod (2 ^ m)).val - 1) := by
  have := neZero_pow (by decide : 2 ≠ 0) m; let n : ℕ := (u : ZMod (2 ^ m)).val
  have hn1 : 1 ≤ n := by omega
  have hdvd4 : 2 ^ m ∣ n ^ 4 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow 4 n hn1), Nat.cast_pow,
      ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu4]; simp
  have hmod2 : (n ^ 2 + 1) % 4 = 2 := by rw [sq, Nat.add_mod, Nat.mul_mod, humod]
  let q := (n ^ 2 + 1) / 2
  have hq : n ^ 2 + 1 = 2 * q ∧ q % 2 = 1 := by omega
  have hfac : n ^ 4 - 1 = (n ^ 2 - 1) * (2 * q) := by
    zify [hn1, Nat.one_le_pow 2 n hn1, Nat.one_le_pow 4 n hn1]
    rw [show (n : ℤ) ^ 4 - 1 = ((n : ℤ) ^ 2 - 1) * ((n : ℤ) ^ 2 + 1) by ring,
      show (n : ℤ) ^ 2 + 1 = 2 * (q : ℤ) from by exact_mod_cast hq.1]
  rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), hfac] at hdvd4
  simpa [show m - 1 - 1 = m - 2 by omega] using two_pow_sub_one_dvd_u_sub_one_of_sq (by omega)
    humod (two_pow_dvd_of_dvd_mul_two_odd hq.2 hdvd4)

private lemma aut_eq_one_of_zmod_two_pow_even_a1 {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) (ha1 : 2 ∣ W.a₁.val)
    (ha3 : W.a₃.val % 2 = 1) {C : VariableChange (ZMod (2 ^ m))} (hC : C ∈ W.autGroup)
    (hu4 : C.u ^ 4 = 1) (humod : (C.u : ZMod (2 ^ m)).val % 4 = 1) : C = 1 := by
  have := neZero_pow (by decide : 2 ≠ 0) m
  have hCE : C • W = W := MulAction.mem_stabilizer_iff.mp hC
  have ha1' : 2 ^ 1 ∣ W.a₁.val := by simpa using ha1
  have h3u : IsUnit (3 : ZMod (2 ^ m)) := isUnit_of_coprime_pow (by decide) (by decide)
  have hsub1 : ((C.u : ZMod (2 ^ m)) - 1).val = (C.u : ZMod (2 ^ m)).val - 1 :=
    val_sub_one_of_pos (by omega)
  let π₂ : ZMod (2 ^ m) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
  have hu3_unit : IsUnit (W.a₃ * ((C.u : ZMod (2 ^ m)) ^ 2 + C.u + 1)) := by
    rw [isUnit_zmod_prime_pow_iff_castHom Nat.prime_two _ (by omega)]
    have hZ2 : ∀ y : ZMod 2, y ≠ 0 → y = 1 := by decide
    have hpu := hZ2 _ ((isUnit_zmod_prime_pow_iff_castHom Nat.prime_two (C.u : ZMod (2 ^ m))
      (by omega)).mp C.u.isUnit)
    have hpa3 := hZ2 _ ((isUnit_zmod_prime_pow_iff_castHom Nat.prime_two W.a₃ (by omega)).mp
      ((isUnit_zmod_two_pow_iff W.a₃ (by omega)).mpr ha3))
    change π₂ _ ≠ 0; rw [map_mul, map_add, map_add, map_pow, map_one, hpa3, hpu]; decide
  have hu6_eq : 1 - (C.u : ZMod (2 ^ m)) ^ 6 = -((C.u : ZMod (2 ^ m)) - 1) * (C.u + 1) := by
    have hu4' : (C.u : ZMod (2 ^ m)) ^ 4 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu4
    linear_combination -((C.u : ZMod (2 ^ m)) ^ 2) * hu4'
  have hstep : ∀ k, 1 ≤ k → k ≤ m → 2 ^ k ∣ C.s.val ∧ 2 ^ k ∣ C.r.val ∧ 2 ^ k ∣ C.t.val ∧
      (k < m → 2 ^ (k + 1) ∣ ((C.u : ZMod (2 ^ m)) - 1).val) := by
    intro k hk1
    induction k, hk1 using Nat.le_induction with
    | base =>
      intro _
      have hu2 : 2 ^ 2 ∣ ((C.u : ZMod (2 ^ m)) - 1).val := by
        rw [hsub1, show (2 ^ 2 : ℕ) = 4 by decide, Nat.dvd_iff_mod_eq_zero]; omega
      have hs1 : 2 ^ 1 ∣ C.s.val := by
        rw [← two_pow_dvd_two_mul_iff C.s (by omega), two_mul_s_eq_of_smul_eq hCE]
        exact two_pow_dvd_mul_of_le hu2 ha1' (by omega) (by omega)
      have hr1 : 2 ^ 1 ∣ C.r.val := by
        rw [← two_pow_dvd_isUnit_mul_iff h3u C.r (by omega),
          pow_dvd_castHom_iff (by decide) _ (by omega), three_mul_r_eq_of_smul_eq hCE,
          show (C.u : ZMod (2 ^ m)) ^ 2 - 1 = (C.u - 1) * (C.u + 1) by ring]
        simp only [map_add, map_mul, map_pow,
          cast2_eq_zero (dvd_trans (by decide : 2 ^ 1 ∣ 2 ^ 2) hu2) (by omega : 1 ≤ m),
          cast2_eq_zero hs1 (by omega : 1 ≤ m), zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero]
      have ht1 : 2 ^ 1 ∣ C.t.val := by
        rw [← two_pow_dvd_two_mul_iff C.t (by omega), show (1 + 1 : ℕ) = 2 by decide,
          pow_dvd_castHom_iff (by decide) _ (by omega), two_mul_t_eq_of_smul_eq hCE,
          show (C.u : ZMod (2 ^ m)) ^ 3 - 1 = (C.u - 1) * (C.u ^ 2 + C.u + 1) by ring]
        simp only [map_sub, map_mul, cast2_eq_zero hu2 (by omega : 2 ≤ m),
          cast2_eq_zero (two_pow_dvd_mul_of_le (k := 2) hr1 ha1' (by omega) (by omega))
            (by omega : 2 ≤ m), zero_mul, sub_zero]
      exact ⟨hs1, hr1, ht1, fun _ => hu2⟩
    | succ k hk1 ih =>
      intro hkm; obtain ⟨ihs, ihr, iht, ihu⟩ := ih (by omega)
      let π := ZMod.castHom (Nat.pow_dvd_pow 2 hkm) (ZMod (2 ^ (k + 1)))
      have hu0 : π ((C.u : ZMod (2 ^ m)) - 1) = 0 := cast2_eq_zero (ihu (by omega)) hkm
      have hsk1 : 2 ^ (k + 1) ∣ C.s.val := by
        have ha3u : IsUnit W.a₃ := (isUnit_zmod_two_pow_iff W.a₃ (by omega)).mpr ha3
        have hr2 : 2 ^ (k + 1) ∣ (C.r ^ 2).val := by
          rw [sq]; exact two_pow_dvd_mul_of_le ihr ihr hkm (by omega)
        have hcs : π (C.s * W.a₃) = 0 := by
          rw [show C.s * W.a₃ = 2 * C.r * W.a₂ - C.r * C.s * W.a₁ + 3 * C.r ^ 2 -
            2 * C.s * C.t - C.t * W.a₁ by linear_combination a₄_eq_of_smul_eq_of_pow_four hCE hu4]
          simp only [π, map_sub, map_add, map_mul,
            cast2_eq_zero ((two_pow_dvd_two_mul_iff C.r hkm).mpr ihr) hkm,
            cast2_eq_zero ((two_pow_dvd_two_mul_iff C.s hkm).mpr ihs) hkm,
            cast2_eq_zero (two_pow_dvd_mul_of_le ihr ihs hkm (by omega)) hkm, cast2_eq_zero hr2 hkm,
            cast2_eq_zero (two_pow_dvd_mul_of_le iht ha1' hkm (by omega)) hkm,
            zero_mul, mul_zero, sub_zero, add_zero]
        rw [pow_dvd_castHom_iff (by decide) C.s hkm]
        exact (ha3u.map π).mul_left_eq_zero.mp (by rw [map_mul] at hcs; exact hcs)
      have hrk1 : 2 ^ (k + 1) ∣ C.r.val := by
        have h3r : π (3 * C.r) = 0 := by
          rw [three_mul_r_eq_of_smul_eq hCE,
            show (C.u : ZMod (2 ^ m)) ^ 2 - 1 = (C.u - 1) * (C.u + 1) by ring]
          simp only [π, map_add, map_mul, map_pow, hu0, cast2_eq_zero hsk1 hkm, zero_mul,
            zero_pow (by decide : 2 ≠ 0), add_zero]
        rw [pow_dvd_castHom_iff (by decide) C.r hkm]
        exact (h3u.map π).mul_right_eq_zero.mp (by rw [map_mul] at h3r; exact h3r)
      have htk1 : 2 ^ (k + 1) ∣ C.t.val := by
        have ha3t : IsUnit (W.a₃ + C.t) := by
          rw [isUnit_zmod_two_pow_iff _ (by omega), ZMod.val_add,
            Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))]
          have ht2 : 2 ∣ C.t.val := dvd_trans (Nat.pow_dvd_pow 2 hk1) iht; omega
        have hta : π (C.t * (W.a₃ + C.t)) = 0 := by
          rw [a₆_eq_of_smul_eq hCE, hu6_eq]
          simp only [π, map_sub, map_add, map_mul, map_pow, map_neg, hu0,
            cast2_eq_zero hrk1 hkm, zero_mul, neg_zero, zero_pow (by decide : 2 ≠ 0),
            zero_pow (by decide : 3 ≠ 0), sub_zero, add_zero]
        rw [pow_dvd_castHom_iff (by decide) C.t hkm]
        exact (ha3t.map π).mul_left_eq_zero.mp (by rw [map_mul] at hta; exact hta)
      refine ⟨hsk1, hrk1, htk1, fun hklt => ?_⟩
      rw [← two_pow_dvd_isUnit_mul_iff hu3_unit ((C.u : ZMod (2 ^ m)) - 1) (by omega),
        pow_dvd_castHom_iff (by decide) _ (by omega),
        show (W.a₃ * ((C.u : ZMod (2 ^ m)) ^ 2 + C.u + 1)) * ((C.u : ZMod (2 ^ m)) - 1) =
          2 * C.t + C.r * W.a₁ by linear_combination -(two_mul_t_eq_of_smul_eq hCE), map_add,
        cast2_eq_zero ((two_pow_dvd_two_mul_iff C.t (by omega)).mpr htk1) (by omega : k + 2 ≤ m),
        cast2_eq_zero (two_pow_dvd_mul_of_le hrk1 ha1' (by omega) (by omega))
          (by omega : k + 2 ≤ m), add_zero]
  obtain ⟨hs, hr, ht, _⟩ := hstep m (by omega) le_rfl
  obtain ⟨_, _, _, hu_dvd⟩ := hstep (m - 1) (by omega) (Nat.sub_le m 1)
  have hu1 : (C.u : ZMod (2 ^ m)) = 1 := sub_eq_zero.mp (eq_zero_of_pow_dvd (by decide) (by
    simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using hu_dvd (by omega)))
  exact VariableChange.ext (Units.ext hu1) (eq_zero_of_pow_dvd (by decide) hr)
    (eq_zero_of_pow_dvd (by decide) hs) (eq_zero_of_pow_dvd (by decide) ht)

private lemma false_of_odd_a1_of_dvd {m k : ℕ}
    {W : WeierstrassCurve (ZMod (2 ^ m))} {C : VariableChange (ZMod (2 ^ m))}
    (hCE : C • W = W) (hu4 : C.u ^ 4 = 1) (ha1 : IsUnit W.a₁)
    (hu : 2 ^ k ∣ ((C.u : ZMod (2 ^ m)) - 1).val) (hr : 2 ^ (k - 1) ∣ C.r.val)
    (hr_ndvd : ¬ 2 ^ k ∣ C.r.val) (hk2 : 2 ≤ k) (hkm : k ≤ m) : False := by
  have hs : 2 ^ (k - 1) ∣ C.s.val := by
    rw [← two_pow_dvd_two_mul_iff C.s (by omega : k - 1 + 1 ≤ m),
      Nat.sub_add_cancel (by omega : 1 ≤ k), two_mul_s_eq_of_smul_eq hCE]
    exact two_pow_dvd_mul_right hu _ hkm
  have hta1 : 2 ^ (k - 1) ∣ (C.t * W.a₁).val := by
    rw [pow_dvd_castHom_iff (by decide) _ (by omega : k - 1 ≤ m),
      show C.t * W.a₁ = 2 * C.r * W.a₂ - C.r * C.s * W.a₁ + 3 * C.r ^ 2 - 2 * C.s * C.t -
        C.s * W.a₃ by linear_combination a₄_eq_of_smul_eq_of_pow_four hCE hu4]
    simp only [map_sub, map_add, map_mul, map_pow, cast2_eq_zero hr (by omega : k - 1 ≤ m),
      cast2_eq_zero hs (by omega : k - 1 ≤ m), zero_mul, mul_zero,
      zero_pow (by decide : 2 ≠ 0), sub_zero, add_zero]
  have ht : 2 ^ (k - 1) ∣ C.t.val := by
    rwa [← two_pow_dvd_isUnit_mul_iff ha1 C.t (by omega), mul_comm W.a₁]
  have h2t : 2 ^ k ∣ (2 * C.t).val := by
    have h := (two_pow_dvd_two_mul_iff C.t (by omega : k - 1 + 1 ≤ m)).mpr ht
    rwa [Nat.sub_add_cancel (by omega)] at h
  apply hr_ndvd
  rw [← two_pow_dvd_isUnit_mul_iff ha1 C.r hkm, mul_comm W.a₁,
    show C.r * W.a₁ = ((C.u : ZMod (2 ^ m)) ^ 3 - 1) * W.a₃ - 2 * C.t by
      linear_combination two_mul_t_eq_of_smul_eq hCE,
    show (C.u : ZMod (2 ^ m)) ^ 3 - 1 = (C.u - 1) * (C.u ^ 2 + C.u + 1) by ring,
    pow_dvd_castHom_iff (by decide) _ hkm]
  simp only [map_sub, map_mul, cast2_eq_zero hu hkm, cast2_eq_zero h2t hkm, zero_mul, sub_zero]

private lemma aut_eq_one_of_zmod_two_pow_odd_a1 {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) (ha1 : W.a₁.val % 2 = 1)
    {C : VariableChange (ZMod (2 ^ m))} (hC : C ∈ W.autGroup)
    (hu4 : C.u ^ 4 = 1) (humod : (C.u : ZMod (2 ^ m)).val % 4 = 1) : C = 1 := by
  have := neZero_pow (by decide : 2 ≠ 0) m
  have hCE : C • W = W := MulAction.mem_stabilizer_iff.mp hC
  have ha1_unit : IsUnit W.a₁ := (isUnit_zmod_two_pow_iff W.a₁ (by omega)).mpr ha1
  have h3u : IsUnit (3 : ZMod (2 ^ m)) := isUnit_of_coprime_pow (by decide) (by decide)
  let π₂ : ZMod (2 ^ m) →+* ZMod 2 := ZMod.castHom (dvd_pow_self 2 (by omega)) (ZMod 2)
  have hb2_unit : IsUnit W.b₂ := by
    rw [isUnit_zmod_prime_pow_iff_castHom Nat.prime_two W.b₂ (by omega)]
    have hpa1 : π₂ W.a₁ = 1 := (by decide : ∀ y : ZMod 2, y ≠ 0 → y = 1) _
      ((isUnit_zmod_prime_pow_iff_castHom Nat.prime_two W.a₁ (by omega)).mp ha1_unit)
    have hp4 : π₂ 4 = 0 := by
      rw [show (4 : ZMod (2 ^ m)) = ((4 : ℕ) : ZMod (2 ^ m)) from rfl, map_natCast]; decide
    change π₂ W.b₂ ≠ 0; rw [WeierstrassCurve.b₂, map_add, map_pow, map_mul, hpa1, hp4]; simp
  by_cases hu1 : C.u = 1
  · have hu_val : (C.u : ZMod (2 ^ m)) = 1 := by simpa using congrArg Units.val hu1
    have h2s : 2 * C.s = 0 := by simpa [hu_val] using two_mul_s_eq_of_smul_eq hCE
    have hs_dvd : 2 ^ (m - 1) ∣ C.s.val := by
      rw [← two_pow_dvd_two_mul_iff C.s (by omega : m - 1 + 1 ≤ m),
        Nat.sub_add_cancel (by omega : 1 ≤ m), h2s]; simp
    have hs2 : C.s ^ 2 = 0 := by rw [sq]; exact mul_eq_zero_of_pow_dvd hs_dvd hs_dvd (by omega)
    have h3r : 3 * C.r = C.s * W.a₁ := by simpa [hu_val, hs2] using three_mul_r_eq_of_smul_eq hCE
    have hr_dvd : 2 ^ (m - 1) ∣ C.r.val := by
      rw [← two_pow_dvd_isUnit_mul_iff h3u C.r (by omega : m - 1 ≤ m), h3r]
      exact two_pow_dvd_mul_right hs_dvd _ (by omega)
    have hta1 : C.t * W.a₁ = -(C.s * W.a₃) := by
      have h2r := two_mul_eq_zero_of_dvd (by omega) hr_dvd
      have hrs := mul_eq_zero_of_pow_dvd hr_dvd hs_dvd (by omega)
      have hr2 : C.r ^ 2 = 0 := by rw [sq]; exact mul_eq_zero_of_pow_dvd hr_dvd hr_dvd (by omega)
      linear_combination a₄_eq_of_smul_eq_of_pow_four hCE hu4 + W.a₂ * h2r - W.a₁ * hrs +
        3 * hr2 - C.t * h2s
    have h2t : 2 * C.t = 0 := ha1_unit.mul_left_eq_zero.mp
      (by linear_combination 2 * hta1 - W.a₃ * h2s)
    have h2teq := two_mul_t_eq_of_smul_eq hCE; rw [hu_val, h2t] at h2teq
    have hr0 : C.r = 0 := ha1_unit.mul_left_eq_zero.mp (by linear_combination h2teq)
    have hs0 : C.s = 0 := ha1_unit.mul_left_eq_zero.mp (by linear_combination -h3r + 3 * hr0)
    rw [hs0, zero_mul, neg_zero] at hta1
    exact VariableChange.ext hu1 hr0 hs0 (ha1_unit.mul_left_eq_zero.mp hta1)
  · exfalso
    have hm3 : 3 ≤ m := by
      by_contra hm3; have hm2 : m = 2 := by omega
      have := ZMod.val_lt (C.u : ZMod (2 ^ m)); have h2m : 2 ^ m = 4 := by rw [hm2]; decide
      exact hu1 (Units.ext (by rw [← ZMod.natCast_zmod_val (C.u : ZMod (2 ^ m)),
        show (C.u : ZMod (2 ^ m)).val = 1 by omega]; simp))
    have hsub1 : ((C.u : ZMod (2 ^ m)) - 1).val = (C.u : ZMod (2 ^ m)).val - 1 :=
      val_sub_one_of_pos (by omega)
    have : Fact (1 < 2 ^ m) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
    have hu1_even : 2 ^ 1 ∣ ((C.u : ZMod (2 ^ m)) + 1).val := by
      rw [ZMod.val_add, ZMod.val_one (2 ^ m), pow_dvd_mod_iff _ (by omega : 1 ≤ m),
        pow_one, Nat.dvd_iff_mod_eq_zero]; omega
    by_cases hdiv : 2 ^ (m - 1) ∣ (C.u : ZMod (2 ^ m)).val - 1
    · have hu_dvd : 2 ^ (m - 1) ∣ ((C.u : ZMod (2 ^ m)) - 1).val := by rwa [hsub1]
      have hu2_eq : (C.u : ZMod (2 ^ m)) ^ 2 = 1 := sub_eq_zero.mp (eq_zero_of_pow_dvd (by decide)
        (by rw [show (C.u : ZMod (2 ^ m)) ^ 2 - 1 = (C.u - 1) * (C.u + 1) by ring]
            exact two_pow_dvd_mul_of_le hu_dvd hu1_even le_rfl (by omega)))
      have hs_dvd : 2 ^ (m - 2) ∣ C.s.val := by
        rw [← two_pow_dvd_two_mul_iff C.s (by omega : m - 2 + 1 ≤ m),
          show m - 2 + 1 = m - 1 by omega, two_mul_s_eq_of_smul_eq hCE]
        exact two_pow_dvd_mul_right hu_dvd _ (by omega)
      have h2s_ndvd : ¬ 2 ^ (m - 1) ∣ C.s.val := fun hs_m1 => hu1 (Units.ext (sub_eq_zero.mp
        (ha1_unit.mul_left_eq_zero.mp (by
          have h := two_mul_s_eq_of_smul_eq hCE
          rw [two_mul_eq_zero_of_dvd (by omega) hs_m1] at h; exact h.symm))))
      have hr_dvd : 2 ^ (m - 2) ∣ C.r.val := by
        rw [← two_pow_dvd_twelve_mul_iff h3u C.r (by omega), twelve_mul_r_eq_of_smul_eq hCE,
          hu2_eq, sub_self, zero_mul]; simp
      have hr_ndvd : ¬ 2 ^ (m - 1) ∣ C.r.val := fun hr_m1 => h2s_ndvd (by
        have h3r := three_mul_r_eq_of_smul_eq hCE
        rw [hu2_eq, sub_self, zero_mul, zero_add] at h3r
        have hs2 : 2 ^ (m - 1) ∣ (C.s ^ 2).val := by
          rw [sq]; exact two_pow_dvd_mul_of_le hs_dvd hs_dvd (by omega) (by omega)
        rw [← two_pow_dvd_isUnit_mul_iff ha1_unit C.s (by omega : m - 1 ≤ m), mul_comm W.a₁,
          show C.s * W.a₁ = 3 * C.r - C.s ^ 2 by linear_combination -h3r,
          pow_dvd_castHom_iff (by decide) _ (by omega : m - 1 ≤ m), map_sub, map_mul,
          cast2_eq_zero hr_m1 (by omega), cast2_eq_zero hs2 (by omega), mul_zero, sub_zero])
      exact false_of_odd_a1_of_dvd (k := m - 1) hCE hu4 ha1_unit hu_dvd hr_dvd hr_ndvd
        (by omega) (by omega)
    · have hu_sub_dvd : 2 ^ (m - 2) ∣ ((C.u : ZMod (2 ^ m)) - 1).val := by
        rw [hsub1]; exact two_pow_sub_two_dvd_u_sub_one hm hu4 humod
      have hm4 : 4 ≤ m := by
        by_contra hm4; have hm3' : m = 3 := by omega
        have h2m : 2 ^ (m - 1) = 4 := by rw [hm3']; decide
        exact hdiv (h2m ▸ Nat.dvd_of_mod_eq_zero (by omega))
      have hu2_dvd : 2 ^ (m - 1) ∣ ((C.u : ZMod (2 ^ m)) ^ 2 - 1).val := by
        rw [show (C.u : ZMod (2 ^ m)) ^ 2 - 1 = (C.u - 1) * (C.u + 1) by ring]
        exact two_pow_dvd_mul_of_le hu_sub_dvd hu1_even (by omega) (by omega)
      have hr_dvd : 2 ^ (m - 3) ∣ C.r.val := by
        rw [← two_pow_dvd_twelve_mul_iff h3u C.r (by omega), show m - 3 + 2 = m - 1 by omega,
          twelve_mul_r_eq_of_smul_eq hCE]
        exact two_pow_dvd_mul_right hu2_dvd _ (by omega)
      have hr_ndvd : ¬ 2 ^ (m - 2) ∣ C.r.val := fun hr_m2 => hdiv (by
        have h12r0 : 12 * C.r = 0 := eq_zero_of_pow_dvd (by decide) (by
          simpa [show m - 2 + 2 = m by omega] using
            (two_pow_dvd_twelve_mul_iff h3u C.r (by omega)).mpr hr_m2)
        have hu2b := twelve_mul_r_eq_of_smul_eq hCE; rw [h12r0] at hu2b
        have hdvd : 2 ^ m ∣ (C.u : ZMod (2 ^ m)).val ^ 2 - 1 := by
          refine (ZMod.natCast_eq_zero_iff _ _).mp ?_
          rw [Nat.cast_sub (Nat.one_le_pow 2 _ (by omega)), Nat.cast_pow, ZMod.natCast_zmod_val,
            Nat.cast_one]; exact (hb2_unit.mul_left_eq_zero.mp hu2b.symm)
        exact two_pow_sub_one_dvd_u_sub_one_of_sq (by omega) humod hdvd)
      exact false_of_odd_a1_of_dvd (k := m - 2) hCE hu4 ha1_unit hu_sub_dvd hr_dvd hr_ndvd
        (by omega) (by omega)

/-- Over `ZMod (2 ^ m)` (`2 ≤ m`), an automorphism `C ∈ W.autGroup` with
`(C.u : ZMod (2 ^ m)).val % 4 = 1` equals `1`. -/
theorem aut_eq_one_of_zmod_two_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) [W.IsElliptic]
    {C : VariableChange (ZMod (2 ^ m))} (hC : C ∈ W.autGroup)
    (hu : (C.u : ZMod (2 ^ m)).val % 4 = 1) : C = 1 := by
  have hu4 := zmod_two_pow_u_pow_four (by omega) hC
  rcases zmod_two_pow_a1_or_a3_odd (by omega) W with ha1 | ⟨ha1, ha3⟩
  · exact aut_eq_one_of_zmod_two_pow_odd_a1 hm W ha1 hC hu4 hu
  · exact aut_eq_one_of_zmod_two_pow_even_a1 hm W ha1 ha3 hC hu4 hu

/-- Over `ZMod (2 ^ m)` (`2 ≤ m`), every automorphism of an elliptic curve `W` is `1` or
`negWeierstrassChange W`. -/
theorem autGroup_zmod_two_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) [W.IsElliptic]
    {C : VariableChange (ZMod (2 ^ m))} (hC : C ∈ W.autGroup) :
    C = 1 ∨ C = negWeierstrassChange W := by
  have := neZero_pow (by decide : 2 ≠ 0) m
  have : Fact (1 < 2 ^ m) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  have hu_odd : (C.u : ZMod (2 ^ m)).val % 2 = 1 :=
    (isUnit_zmod_two_pow_iff (C.u : ZMod (2 ^ m)) (by omega)).mp C.u.isUnit
  rcases (by omega : (C.u : ZMod (2 ^ m)).val % 4 = 1 ∨
      (C.u : ZMod (2 ^ m)).val % 4 = 3) with hu1 | hu3
  · exact .inl (aut_eq_one_of_zmod_two_pow hm W hC hu1)
  · have hmod : ((C * negWeierstrassChange W).u : ZMod (2 ^ m)).val % 4 = 1 := by
      rw [u_mul_neg_val]; have h4 : 4 ∣ 2 ^ m := Nat.pow_dvd_pow 2 hm
      have := ZMod.val_lt (C.u : ZMod (2 ^ m)); omega
    exact .inr (eq_neg_of_mul_neg_eq_one (aut_eq_one_of_zmod_two_pow hm W
      (W.autGroup.mul_mem hC (negWeierstrassChange_mem_autGroup W)) hmod))

/-- Every elliptic Weierstrass curve over `ZMod (2 ^ m)` (`2 ≤ m`) has
`Nat.card W.autGroup = 2`. -/
theorem natCard_autGroup_zmod_two_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (2 ^ m))) [W.IsElliptic] : Nat.card W.autGroup = 2 := by
  have h2m : 2 < 2 ^ m := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
  exact natCard_eq_two_of_autGroup_eq_pair W
    (negWeierstrassChange_ne_one W (neg_one_ne_one_zmod h2m))
    fun _ hC => autGroup_zmod_two_pow hm W hC

end ZModTwoPow

section ZModThreePow

private lemma zmod_three_pow_u_pow_three {m : ℕ} (hm : 1 ≤ m)
    {W : WeierstrassCurve (ZMod (3 ^ m))} [W.IsElliptic]
    {C : VariableChange (ZMod (3 ^ m))} (hC : C ∈ W.autGroup)
    (humod : (C.u : ZMod (3 ^ m)).val % 3 = 1) : C.u ^ 3 = 1 := by
  have := neZero_pow (by decide : 3 ≠ 0) m
  have : Fact (1 < 3 ^ m) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  have hcard : C.u ^ (2 * 3 ^ (m - 1)) = 1 := by
    have ht : Fintype.card (ZMod (3 ^ m))ˣ = 2 * 3 ^ (m - 1) := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime_pow Nat.prime_three (by omega)]; ring
    simpa [ht] using pow_card_eq_one (x := C.u)
  have hu6 : C.u ^ 6 = 1 := pow_eq_one_of_coprime (C.u ^ 6)
    (by simpa [← pow_mul] using mem_autGroup_u_pow_twelve hC)
    (by rw [← pow_mul, show 6 * 3 ^ (m - 1) = (2 * 3 ^ (m - 1)) * 3 by ring, pow_mul, hcard,
      one_pow]) ((by decide : Nat.Coprime 2 3).pow_right (m - 1))
  have hu6' : ((C.u : ZMod (3 ^ m)) ^ 3 + 1) * ((C.u : ZMod (3 ^ m)) ^ 3 - 1) = 0 := by
    have hval : (C.u : ZMod (3 ^ m)) ^ 6 = 1 := by
      simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu6
    linear_combination hval
  have hu3_unit : IsUnit ((C.u : ZMod (3 ^ m)) ^ 3 + 1) := by
    let π₃ : ZMod (3 ^ m) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3)
    rw [isUnit_zmod_prime_pow_iff_castHom Nat.prime_three _ hm]
    have hpu : π₃ C.u = 1 := by
      conv_lhs => rw [← ZMod.natCast_zmod_val (C.u : ZMod (3 ^ m))]
      rw [map_natCast, ← Nat.div_add_mod (C.u : ZMod (3 ^ m)).val 3, humod, Nat.cast_add,
        Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add, Nat.cast_one]
    change π₃ _ ≠ 0; rw [map_add, map_pow, map_one, hpu]; decide
  exact Units.ext (sub_eq_zero.mp (hu3_unit.mul_right_eq_zero.mp hu6'))

private lemma three_pow_sub_one_dvd_u_sub_one {m : ℕ} (hm : 1 ≤ m) {u : (ZMod (3 ^ m))ˣ}
    (hu3 : u ^ 3 = 1) (humod : (u : ZMod (3 ^ m)).val % 3 = 1) :
    3 ^ (m - 1) ∣ ((u : ZMod (3 ^ m)).val - 1) := by
  have := neZero_pow (by decide : 3 ≠ 0) m; let n : ℕ := (u : ZMod (3 ^ m)).val
  have hn1 : 1 ≤ n := by omega
  have hdvd3 : 3 ^ m ∣ n ^ 3 - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow 3 n hn1), Nat.cast_pow,
      ZMod.natCast_zmod_val, ← Units.val_pow_eq_pow_val, hu3]; simp
  let k : ℕ := n / 3
  have hfac : n ^ 3 - 1 = 3 * ((n - 1) * (3 * k ^ 2 + 3 * k + 1)) := by
    zify [hn1, Nat.one_le_pow 3 n hn1]; rw [show (n : ℤ) = 3 * (k : ℤ) + 1 by omega]; ring
  rw [hfac, show 3 ^ m = 3 * 3 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel hm]] at hdvd3
  exact (((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)).pow_left
    (m - 1)).dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left (by decide)).mp hdvd3)

private lemma three_pow_sub_one_dvd_of_three_mul_eq_zero {m : ℕ} (hm : 2 ≤ m)
    {r : ZMod (3 ^ m)} (h3r : 3 * r = 0) : r ^ 2 = 0 ∧ 3 ^ (m - 1) ∣ r.val := by
  have := neZero_pow (by decide : 3 ≠ 0) m
  have h3m1 : 3 ^ (m - 1) ∣ r.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp (by
    rw [← pow_succ', Nat.sub_add_cancel (by omega), ← ZMod.natCast_eq_zero_iff]
    push_cast; simpa using h3r)
  have hsq : 3 ^ m ∣ 3 ^ (m - 1) * 3 ^ (m - 1) := by
    rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)
  refine ⟨?_, h3m1⟩
  rw [← ZMod.natCast_zmod_val r, sq, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  exact dvd_trans hsq (mul_dvd_mul h3m1 h3m1)

private lemma aut_eq_one_of_short_zmod_three_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (3 ^ m))) [W.IsElliptic] (ha1 : W.a₁ = 0) (ha3 : W.a₃ = 0)
    {C : VariableChange (ZMod (3 ^ m))} (hC : C ∈ W.autGroup)
    (humod : (C.u : ZMod (3 ^ m)).val % 3 = 1) : C = 1 := by
  have := neZero_pow (by decide : 3 ≠ 0) m
  have hCE : C • W = W := MulAction.mem_stabilizer_iff.mp hC
  have h2u : IsUnit (2 : ZMod (3 ^ m)) := isUnit_of_coprime_pow (by decide) (by decide)
  have hu3 := zmod_three_pow_u_pow_three (by omega) hC humod
  have hu3_val : (C.u : ZMod (3 ^ m)) ^ 3 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hu3
  have hs0 : C.s = 0 := h2u.mul_right_eq_zero.mp
    (by have h := two_mul_s_eq_of_smul_eq hCE; rwa [ha1, mul_zero] at h)
  have ht0 : C.t = 0 := h2u.mul_right_eq_zero.mp
    (by have h := two_mul_t_eq_of_smul_eq hCE; rwa [ha3, ha1, mul_zero, mul_zero, sub_zero] at h)
  have h3r : 3 * C.r = ((C.u : ZMod (3 ^ m)) ^ 2 - 1) * W.a₂ := by
    simpa [hs0] using three_mul_r_eq_of_smul_eq hCE
  have ha4_eq : ((C.u : ZMod (3 ^ m)) ^ 4 - 1) * W.a₄ = 2 * C.r * W.a₂ + 3 * C.r ^ 2 := by
    simpa [hs0, ht0] using a₄_eq_of_smul_eq hCE
  have ha6_eq : C.r * W.a₄ + C.r ^ 2 * W.a₂ + C.r ^ 3 = 0 := by
    have h := a₆_eq_of_smul_eq hCE
    have hu6 : (C.u : ZMod (3 ^ m)) ^ 6 = 1 := by
      rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, hu3_val]; simp
    rw [ht0, hu6] at h; simpa using h.symm
  have hu1_of_hu4 : C.u ^ 4 = 1 → C.u = 1 := fun hu4 => by
    simpa [hu3] using (show C.u ^ 3 * C.u = C.u ^ 4 by group).trans hu4
  let π : ZMod (3 ^ m) →+* ZMod 3 := ZMod.castHom (dvd_pow_self 3 (by omega)) (ZMod 3)
  by_cases ha2 : 3 ∣ W.a₂.val
  · have ha4_unit : IsUnit W.a₄ := by
      have ha2_0 : π W.a₂ = 0 := (castHom_prime_eq_zero_iff (by decide) W.a₂ (by omega)).mpr ha2
      have hΔ : (W.map π).Δ = -8 * (-π W.a₄) ^ 3 := by
        rw [Δ_of_char_three, b₂_of_char_three, b₄_of_char_three]
        simp [WeierstrassCurve.map, ha1, ha3, ha2_0]
      rw [isUnit_zmod_prime_pow_iff Nat.prime_three W.a₄ (by omega)]
      exact fun h3a4 => (W.map π).isUnit_Δ.ne_zero (by
        rw [hΔ, (castHom_prime_eq_zero_iff (by decide) W.a₄ (by omega)).mpr h3a4]; simp)
    have mul_a2_eq_zero : ∀ x : ZMod (3 ^ m), 3 ^ (m - 1) ∣ x.val → x * W.a₂ = 0 := fun x hx => by
      rw [← ZMod.natCast_zmod_val x, ← ZMod.natCast_zmod_val W.a₂, ← Nat.cast_mul,
        ZMod.natCast_eq_zero_iff]
      have h := mul_dvd_mul hx ha2; rwa [← pow_succ, Nat.sub_add_cancel (by omega)] at h
    have hu_sub_mul_a2 : ((C.u : ZMod (3 ^ m)) - 1) * W.a₂ = 0 := mul_a2_eq_zero _ (by
      rw [val_sub_one_of_pos (by omega)]
      exact three_pow_sub_one_dvd_u_sub_one (by omega) hu3 humod)
    have h3r0 : 3 * C.r = 0 := by
      rw [h3r, show (C.u : ZMod (3 ^ m)) ^ 2 - 1 = (C.u + 1) * (C.u - 1) by ring, mul_assoc,
        hu_sub_mul_a2, mul_zero]
    obtain ⟨hr2, hr_dvd⟩ := three_pow_sub_one_dvd_of_three_mul_eq_zero hm h3r0
    have hra2 : C.r * W.a₂ = 0 := mul_a2_eq_zero C.r hr_dvd
    rw [mul_assoc 2 C.r W.a₂, hra2, mul_zero, hr2, mul_zero, add_zero] at ha4_eq
    have hu1 : C.u = 1 := hu1_of_hu4 (Units.ext (by
      simpa [Units.val_pow_eq_pow_val] using sub_eq_zero.mp (ha4_unit.mul_left_eq_zero.mp ha4_eq)))
    have hra4 : C.r * W.a₄ = 0 := by linear_combination ha6_eq - C.r * hra2 - C.r * hr2
    exact VariableChange.ext hu1 (ha4_unit.mul_left_eq_zero.mp hra4) hs0 ht0
  · have ha2_unit : IsUnit W.a₂ :=
      (isUnit_zmod_prime_pow_iff Nat.prime_three W.a₂ (by omega)).mpr ha2
    have hc4_unit : IsUnit W.c₄ := by
      rw [isUnit_zmod_prime_pow_iff_castHom Nat.prime_three W.c₄ (by omega)]
      have hpc4 : π W.c₄ = (π W.a₂) ^ 2 := by
        rw [← map_c₄, c₄_of_char_three, b₂_of_char_three]; simp [WeierstrassCurve.map, ha1]
      change π W.c₄ ≠ 0; rw [hpc4]
      exact pow_ne_zero 2 (mt (castHom_prime_eq_zero_iff (by decide) W.a₂ (by omega)).mp ha2)
    have hu1 : C.u = 1 := hu1_of_hu4 (Units.ext (by
      have hc4 := u_pow_four_mul_c₄_eq_of_smul_eq hCE
      simpa [Units.val_pow_eq_pow_val] using
        hc4_unit.mul_right_cancel (hc4.trans (one_mul _).symm)))
    have hu_val : (C.u : ZMod (3 ^ m)) = 1 := by simpa using congrArg Units.val hu1
    obtain ⟨hr2, _⟩ := three_pow_sub_one_dvd_of_three_mul_eq_zero hm (by simpa [hu_val] using h3r)
    rw [hu_val, one_pow, sub_self, zero_mul, hr2, mul_zero, add_zero] at ha4_eq
    have hr0 : C.r = 0 := (h2u.mul ha2_unit).mul_right_eq_zero.mp (by linear_combination -ha4_eq)
    exact VariableChange.ext hu1 hr0 hs0 ht0

/-- Over `ZMod (3 ^ m)` (`2 ≤ m`), every automorphism of an elliptic curve `W` is `1` or
`negWeierstrassChange W`. -/
theorem autGroup_zmod_three_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (3 ^ m))) [W.IsElliptic]
    {C : VariableChange (ZMod (3 ^ m))} (hC : C ∈ W.autGroup) :
    C = 1 ∨ C = negWeierstrassChange W := by
  have := neZero_pow (by decide : 3 ≠ 0) m
  have : Fact (1 < 3 ^ m) := ⟨one_lt_pow₀ (by decide) (by omega)⟩
  have h2u : IsUnit (2 : ZMod (3 ^ m)) := isUnit_of_coprime_pow (by decide) (by decide)
  let inv2 : ZMod (3 ^ m) := (h2u.unit⁻¹ : (ZMod (3 ^ m))ˣ)
  let P : VariableChange (ZMod (3 ^ m)) := ⟨1, 0, -(W.a₁ * inv2), -(W.a₃ * inv2)⟩
  let W' : WeierstrassCurve (ZMod (3 ^ m)) := P • W
  have hW'a1 : W'.a₁ = 0 := by
    change (P • W).a₁ = 0; rw [variableChange_a₁]
    simp only [P, inv_one, Units.val_one, one_mul]; linear_combination -W.a₁ * h2u.mul_val_inv
  have hW'a3 : W'.a₃ = 0 := by
    change (P • W).a₃ = 0; rw [variableChange_a₃]
    simp only [P, inv_one, Units.val_one, one_pow, one_mul, zero_mul, add_zero]
    linear_combination -W.a₃ * h2u.mul_val_inv
  have hu_n3 : ¬ 3 ∣ (C.u : ZMod (3 ^ m)).val :=
    (isUnit_zmod_prime_pow_iff Nat.prime_three (C.u : ZMod (3 ^ m)) (by omega)).mp C.u.isUnit
  have conj_eq_one : ∀ D ∈ W.autGroup, (D.u : ZMod (3 ^ m)).val % 3 = 1 → D = 1 := fun D hD hDu =>
    have hD' : P * D * P⁻¹ ∈ W'.autGroup := by
      rw [MulAction.mem_stabilizer_iff] at hD ⊢; rw [mul_smul, mul_smul, inv_smul_smul, hD]
    have hD'u : ((P * D * P⁻¹).u : ZMod (3 ^ m)).val % 3 = 1 := by
      simpa [P, VariableChange.mul_def, VariableChange.inv_def] using hDu
    by calc D = P⁻¹ * (P * D * P⁻¹) * P := by group
      _ = 1 := by rw [aut_eq_one_of_short_zmod_three_pow hm W' hW'a1 hW'a3 hD' hD'u]; group
  rcases (by omega : (C.u : ZMod (3 ^ m)).val % 3 = 1 ∨
      (C.u : ZMod (3 ^ m)).val % 3 = 2) with hu1 | hu2
  · exact .inl (conj_eq_one C hC hu1)
  · have hmod : ((C * negWeierstrassChange W).u : ZMod (3 ^ m)).val % 3 = 1 := by
      rw [u_mul_neg_val]; have h3 : 3 ∣ 3 ^ m := dvd_pow_self 3 (by omega)
      have := ZMod.val_lt (C.u : ZMod (3 ^ m)); omega
    exact .inr (eq_neg_of_mul_neg_eq_one (conj_eq_one _
      (W.autGroup.mul_mem hC (negWeierstrassChange_mem_autGroup W)) hmod))

/-- Every elliptic Weierstrass curve over `ZMod (3 ^ m)` (`2 ≤ m`) has
`Nat.card W.autGroup = 2`. -/
theorem natCard_autGroup_zmod_three_pow {m : ℕ} (hm : 2 ≤ m)
    (W : WeierstrassCurve (ZMod (3 ^ m))) [W.IsElliptic] : Nat.card W.autGroup = 2 := by
  have h3m : 2 < 3 ^ m := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hm)
  exact natCard_eq_two_of_autGroup_eq_pair W
    (negWeierstrassChange_ne_one W (neg_one_ne_one_zmod h3m))
    fun _ hC => autGroup_zmod_three_pow hm W hC

end ZModThreePow

end Papers.arxiv_2310_11768
