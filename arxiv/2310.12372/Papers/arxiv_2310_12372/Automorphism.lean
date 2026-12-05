module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu, "On
   groups occurring as absolute centers of finite groups", arXiv:2310.12372,
   https://arxiv.org/abs/2310.12372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.GroupTheory.Automorphism.AbsoluteCenter
public import Papers.arxiv_2310_12372.ZMGroup
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.ZMod.Units
/-!
# Automorphisms, Outer Automorphisms, and Absolute Centers of ZM-Groups

This module formalizes Section 2 ("Automorphisms of ZM-groups") of Georgiana Fasolă and Marius
Tărnăuceanu, *On groups occurring as absolute centers of finite groups* (`arXiv:2310.12372v1`):

1. **Endomorphisms and automorphisms**: parametric endomorphisms `ZMGroup.endHom`, bundled
   automorphisms `ZMGroup.mkMulAut`, sharp classification `ZMGroup.existsUnique_mulAut_params`
   and order formula `ZMGroup.natCard_mulAut`, and the prime-divisor specialization
   `ZMGroup.natCard_mulAut_of_prime_dvd`.
2. **Outer automorphisms and completeness**: general divisibility and order formula for
   `MulAut.OutAut (ZMGroup m n r)`, its prime-divisor specialization, the unconditional
   completeness characterization `ZMGroup.isComplete_iff`, cyclic-number consequence, and concrete
   completeness witness `ZMGroup.isComplete_three_two_two`.
3. **Central and IA-automorphisms**: classification and cardinality formulas for
   `MulAut.centralAut (ZMGroup m n r)` and `MulAut.iaAut (ZMGroup m n r)`.
4. **Absolute center of `ZMGroup m n r`**: sharp general generator and cardinality formulas via
   `ZMGroup.absCenterStep`, together with the `d^2` specialization `ZMGroup.sqModStep` when
   `2 ∣ n → 2 ∣ mulOrderMod m r`.
5. **Concrete examples and sharpness witnesses**: exact computations on `ZMGroup 5 16 2`,
   `ZMGroup 5 48 2` (with direct-product splitting `C_3 × ZMGroup 5 16 2` and witnesses for the
   omitted coprimality hypothesis), and `ZMGroup 7 6 2` (witnessing the parity condition on `2`).

## Main declarations

- **Endomorphisms and automorphisms**: `ZMGroup.endHom`, `ZMGroup.endHom_def`, `ZMGroup.endHom_a`,
  `ZMGroup.endHom_b`, `ZMGroup.endHom_b_pow_mul_a_pow`, `ZMGroup.bijective_endHom`,
  `ZMGroup.mkMulAut`, `ZMGroup.mkMulAut_def`, `ZMGroup.mkMulAut_a`, `ZMGroup.mkMulAut_b`,
  `ZMGroup.mkMulAut_b_pow_mul_a_pow`, `ZMGroup.existsUnique_mulAut_params`,
  `ZMGroup.totient_mulOrderMod_dvd_totient`, `ZMGroup.natCard_filter_modEq_one_and_coprime`,
  `ZMGroup.natCard_mulAut`, `ZMGroup.coprime_of_modEq_one_of_prime_dvd`,
  `ZMGroup.existsUnique_mulAut_params_of_prime_dvd`, `ZMGroup.natCard_mulAut_of_prime_dvd`.
- **Outer automorphisms and completeness**: `ZMGroup.mulOrderMod_mul_totient_dvd`,
  `ZMGroup.natCard_outAut`, `ZMGroup.mulOrderMod_sq_dvd_totient_mul`,
  `ZMGroup.natCard_outAut_of_prime_dvd`, `ZMGroup.isComplete_iff`,
  `ZMGroup.coprime_totient_of_isComplete`, `ZMGroup.isComplete_three_two_two`.
- **Central and IA-automorphisms**: `ZMGroup.existsUnique_centralAut_param`,
  `ZMGroup.mkMulAut_mem_centralAut`, `ZMGroup.natCard_centralAut`,
  `ZMGroup.existsUnique_centralAut_param_of_prime_dvd`,
  `ZMGroup.natCard_centralAut_of_prime_dvd`, `ZMGroup.existsUnique_iaAut_params`,
  `ZMGroup.mkMulAut_mem_iaAut`, `ZMGroup.natCard_iaAut`.
- **Absolute center**: `ZMGroup.absCenterStep`, `ZMGroup.absCenterStep_def`,
  `ZMGroup.isLeast_absCenterStep`, `ZMGroup.sqModStep`, `ZMGroup.sqModStep_def`,
  `ZMGroup.isLeast_sqModStep`, `ZMGroup.b_pow_mul_mem_absoluteCenter_iff_forall`,
  `ZMGroup.b_pow_mul_mem_absoluteCenter_iff`, `ZMGroup.absoluteCenter_eq_zpowers_b_pow`,
  `ZMGroup.natCard_absoluteCenter`, `ZMGroup.natCard_absoluteCenter_eq_div_div`,
  `ZMGroup.isCyclic_absoluteCenter`, `ZMGroup.absCenterStep_eq_sqModStep_of_two_dvd`,
  `ZMGroup.absoluteCenter_eq_zpowers_b_pow_of_two_dvd`,
  `ZMGroup.natCard_absoluteCenter_of_two_dvd`,
  `ZMGroup.natCard_absoluteCenter_eq_div_div_of_two_dvd`.
- **Concrete examples and sharpness witnesses**: `ZMGroup.sqModStep_five_sixteen_two`,
  `ZMGroup.absoluteCenter_eq_center_five_sixteen_two`,
  `ZMGroup.nonempty_absoluteCenter_mulEquiv_five_sixteen_two`,
  `ZMGroup.isZGroup_five_fortyEight_two`, `ZMGroup.natCard_five_fortyEight_two`,
  `ZMGroup.mulOrderMod_five_two`, `ZMGroup.sqModStep_five_fortyEight_two`,
  `ZMGroup.nonempty_absoluteCenter_mulEquiv_five_fortyEight_two`,
  `ZMGroup.nonempty_center_mulEquiv_five_fortyEight_two`,
  `ZMGroup.absoluteCenter_lt_center_five_fortyEight_two`,
  `ZMGroup.nonempty_mulEquiv_prod_five_fortyEight_two`,
  `ZMGroup.not_bijective_endHom_five_fortyEight_two`,
  `ZMGroup.natCard_mulAut_five_fortyEight_two`, `ZMGroup.natCard_outAut_five_fortyEight_two`,
  `ZMGroup.natCard_centralAut_five_fortyEight_two`, `ZMGroup.isZGroup_seven_six_two`,
  `ZMGroup.mulOrderMod_seven_two`, `ZMGroup.sqModStep_seven_six_two`,
  `ZMGroup.absCenterStep_seven_six_two`, `ZMGroup.natCard_absoluteCenter_seven_six_two`,
  `ZMGroup.sqModStep_formula_seven_six_two`,
  `ZMGroup.absoluteCenter_ne_zpowers_sqModStep_seven_six_two`,
  `ZMGroup.natCard_absoluteCenter_ne_sqModStep_seven_six_two`.

## Source correspondence

- `main.tex` (`arXiv:2310.12372v1`, Section 2, lines 127–215):
  - Lines 131–147: `ZMGroup.endHom`, `ZMGroup.mkMulAut`, `ZMGroup.existsUnique_mulAut_params`,
    `ZMGroup.natCard_mulAut`, `ZMGroup.existsUnique_mulAut_params_of_prime_dvd`,
    `ZMGroup.natCard_mulAut_of_prime_dvd`.
  - Lines 151–159 + Footnote 1: `ZMGroup.natCard_outAut`, `ZMGroup.natCard_outAut_of_prime_dvd`,
    `ZMGroup.isComplete_iff`, `ZMGroup.coprime_totient_of_isComplete`,
    `ZMGroup.isComplete_three_two_two`.
  - Lines 163–181: `ZMGroup.existsUnique_centralAut_param`, `ZMGroup.natCard_centralAut`,
    `ZMGroup.existsUnique_centralAut_param_of_prime_dvd`, `ZMGroup.natCard_centralAut_of_prime_dvd`,
    `ZMGroup.existsUnique_iaAut_params`, `ZMGroup.natCard_iaAut`.
  - Lines 185–212: `ZMGroup.absCenterStep`, `ZMGroup.sqModStep`,
    `ZMGroup.absoluteCenter_eq_zpowers_b_pow`, `ZMGroup.natCard_absoluteCenter`,
    `ZMGroup.natCard_absoluteCenter_eq_div_div`,
    `ZMGroup.absoluteCenter_eq_zpowers_b_pow_of_two_dvd`,
    `ZMGroup.natCard_absoluteCenter_of_two_dvd`.
  - Line 214 + Footnote 2: `ZMGroup 5 16 2` and `ZMGroup 5 48 2` results.
-/

public section

namespace Papers.arxiv_2310_12372

namespace ZMGroup

/-! ### 1. Endomorphisms and Automorphisms -/

/-- Parametric endomorphism of `ZMGroup m n r` sending $a \mapsto a^{x_1}$ and
$b \mapsto b^y a^{x_2}$ when $\gcd(m, r - 1) = 1$, $r^n \equiv 1 \pmod m$, and
$r^y \equiv r \pmod m$. -/
@[expose] def endHom (m n r x₁ x₂ y : ℕ) (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1))
    (hrn : r ^ n ≡ 1 [MOD m]) (hry : r ^ y ≡ r [MOD m]) : ZMGroup m n r →* ZMGroup m n r :=
  lift m n r (a m n r ^ x₁) (b m n r ^ y * a m n r ^ x₂)
    (by rw [← pow_mul, mul_comm, pow_mul, a_pow_m, one_pow])
    (by
      rw [b_pow_mul_a_pow_pow hry, mul_comm y n, pow_mul, b_pow_n, one_pow, one_mul]
      exact (a_pow_eq_of_modEq (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_geomSum_of_pow_modEq_one hmr hrn) x₂))).trans (pow_zero _))
    (by
      have hc := map_pow (MulAut.conj (b m n r ^ y)⁻¹) (a m n r) x₁
      simp only [MulAut.conj_apply, inv_inv, b_pow_inv_mul_a_mul_b_pow, ← pow_mul] at hc
      have hcomm : (a m n r ^ x₂)⁻¹ * a m n r ^ (r ^ y * x₁) * a m n r ^ x₂ =
          a m n r ^ (r ^ y * x₁) := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_add]
        congr 1; omega
      calc (b m n r ^ y * a m n r ^ x₂)⁻¹ * a m n r ^ x₁ * (b m n r ^ y * a m n r ^ x₂)
          = (a m n r ^ x₂)⁻¹ * ((b m n r ^ y)⁻¹ * a m n r ^ x₁ * b m n r ^ y) *
              a m n r ^ x₂ := by group
        _ = a m n r ^ (r ^ y * x₁) := by rw [hc, hcomm]
        _ = a m n r ^ (r * x₁) := a_pow_eq_of_modEq (hry.mul_right x₁)
        _ = (a m n r ^ x₁) ^ r := by rw [← pow_mul, mul_comm])

/-- Unfolding formula for `ZMGroup.endHom`. -/
theorem endHom_def (m n r x₁ x₂ y : ℕ) (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1))
    (hrn : r ^ n ≡ 1 [MOD m]) (hry : r ^ y ≡ r [MOD m]) :
    endHom m n r x₁ x₂ y hmr hrn hry (a m n r) = a m n r ^ x₁ ∧
      endHom m n r x₁ x₂ y hmr hrn hry (b m n r) = b m n r ^ y * a m n r ^ x₂ :=
  ⟨lift_a _ _ _ _ _ _ _ _, lift_b _ _ _ _ _ _ _ _⟩

@[simp, grind =] theorem endHom_a (m n r x₁ x₂ y : ℕ)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hry : r ^ y ≡ r [MOD m]) :
    endHom m n r x₁ x₂ y hmr hrn hry (a m n r) = a m n r ^ x₁ :=
  lift_a _ _ _ _ _ _ _ _

@[simp, grind =] theorem endHom_b (m n r x₁ x₂ y : ℕ)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hry : r ^ y ≡ r [MOD m]) :
    endHom m n r x₁ x₂ y hmr hrn hry (b m n r) = b m n r ^ y * a m n r ^ x₂ :=
  lift_b _ _ _ _ _ _ _ _

@[grind =] theorem endHom_b_pow_mul_a_pow (m n r x₁ x₂ y : ℕ)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hry : r ^ y ≡ r [MOD m]) (u v : ℕ) :
    endHom m n r x₁ x₂ y hmr hrn hry (b m n r ^ u * a m n r ^ v) =
      b m n r ^ (y * u) * a m n r ^ (x₁ * v + x₂ * geomSum r u) := by
  rw [map_mul, map_pow, map_pow, endHom_b, endHom_a, b_pow_mul_a_pow_pow hry, mul_assoc, ← pow_mul,
    ← pow_add, add_comm]

/-- Bijectivity of `ZMGroup.endHom` when $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$,
$r^n \equiv 1 \pmod m$, $\gcd(x_1, m) = 1$, $y \equiv 1 \pmod{o_m(r)}$, and $\gcd(y, n) = 1$. -/
theorem bijective_endHom {m n r x₁ x₂ y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) :
    Function.Bijective (endHom m n r x₁ x₂ y hmr hrn
      ((pow_modEq_self_iff_modEq_one (coprime_of_pow_modEq_one hn hrn)).mpr hy_mod)) := by
  have : Finite (ZMGroup m n r) := finite hm hn hrn
  refine Finite.injective_iff_bijective.mp ?_
  rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro g hg
  rw [MonoidHom.mem_ker] at hg
  obtain ⟨⟨u, v⟩, ⟨hu, hv, rfl⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn g
  rw [endHom_b_pow_mul_a_pow] at hg
  have h1 : b m n r ^ (y * u) * a m n r ^ (x₁ * v + x₂ * geomSum r u) =
      b m n r ^ 0 * a m n r ^ 0 := by simpa using hg
  obtain ⟨hmu, hmv⟩ := (b_pow_mul_a_pow_eq_iff hn hrn).mp h1
  have hu_dvd : n ∣ u := hy_cop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmu)
  have hu0 : u = 0 := Nat.eq_zero_of_dvd_of_lt hu_dvd hu
  rw [hu0, geomSum_zero, mul_zero, add_zero] at hmv
  have hv_dvd : m ∣ v := hx₁.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mod_eq_zero hmv)
  have hv0 : v = 0 := Nat.eq_zero_of_dvd_of_lt hv_dvd hv
  rw [Subgroup.mem_bot, hu0, hv0, pow_zero, pow_zero, mul_one]

/-- Bundled automorphism of `ZMGroup m n r` sending $a \mapsto a^{x_1}$ and
$b \mapsto b^y a^{x_2}$ when $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$, $r^n \equiv 1 \pmod m$,
$\gcd(x_1, m) = 1$, $y \equiv 1 \pmod{o_m(r)}$, and $\gcd(y, n) = 1$. -/
@[expose] noncomputable def mkMulAut (m n r x₁ x₂ y : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) : MulAut (ZMGroup m n r) :=
  MulEquiv.ofBijective
    (endHom m n r x₁ x₂ y hmr hrn
      ((pow_modEq_self_iff_modEq_one (coprime_of_pow_modEq_one hn hrn)).mpr hy_mod))
    (bijective_endHom hm hn hmr hrn hx₁ hy_mod hy_cop)

/-- Unfolding formula for `ZMGroup.mkMulAut`. -/
theorem mkMulAut_def (m n r x₁ x₂ y : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) :
    mkMulAut m n r x₁ x₂ y hm hn hmr hrn hx₁ hy_mod hy_cop =
      MulEquiv.ofBijective
        (endHom m n r x₁ x₂ y hmr hrn
          ((pow_modEq_self_iff_modEq_one (coprime_of_pow_modEq_one hn hrn)).mpr hy_mod))
        (bijective_endHom hm hn hmr hrn hx₁ hy_mod hy_cop) := rfl

@[simp, grind =] theorem mkMulAut_a {m n r x₁ x₂ y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) :
    mkMulAut m n r x₁ x₂ y hm hn hmr hrn hx₁ hy_mod hy_cop (a m n r) = a m n r ^ x₁ :=
  endHom_a m n r x₁ x₂ y hmr hrn _

@[simp, grind =] theorem mkMulAut_b {m n r x₁ x₂ y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) :
    mkMulAut m n r x₁ x₂ y hm hn hmr hrn hx₁ hy_mod hy_cop (b m n r) =
      b m n r ^ y * a m n r ^ x₂ :=
  endHom_b m n r x₁ x₂ y hmr hrn _

@[grind =] theorem mkMulAut_b_pow_mul_a_pow {m n r x₁ x₂ y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) (u v : ℕ) :
    mkMulAut m n r x₁ x₂ y hm hn hmr hrn hx₁ hy_mod hy_cop (b m n r ^ u * a m n r ^ v) =
      b m n r ^ (y * u) * a m n r ^ (x₁ * v + x₂ * geomSum r u) :=
  endHom_b_pow_mul_a_pow m n r x₁ x₂ y hmr hrn _ u v

private lemma a_mem_zpowers_a_of_mulAut {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (α : MulAut (ZMGroup m n r)) : α (a m n r) ∈ Subgroup.zpowers (a m n r) := by
  have ha_comm : a m n r ∈ commutator (ZMGroup m n r) := by
    rw [commutator_eq_zpowers_a hn hmr hrn]; exact Subgroup.mem_zpowers _
  have himg : α (a m n r) ∈ (commutator (ZMGroup m n r)).map α.toMonoidHom :=
    ⟨a m n r, ha_comm, rfl⟩
  have hmap : (commutator (ZMGroup m n r)).map α.toMonoidHom = commutator (ZMGroup m n r) := by
    rw [_root_.commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.mpr α.surjective]
  rwa [hmap, commutator_eq_zpowers_a hn hmr hrn] at himg

private lemma exists_nat_pow_a_of_mulAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (α : MulAut (ZMGroup m n r)) : ∃ k < m, α (a m n r) = a m n r ^ k := by
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (a_mem_zpowers_a_of_mulAut hn hmr hrn α)
  let k : ℕ := (z % (m : ℤ)).toNat
  have hm_pos_int : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
  have hk_lt : k < m := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg (Int.emod_nonneg z hm_pos_int.ne')]
    exact Int.emod_lt_of_pos z hm_pos_int
  refine ⟨k, hk_lt, hz.symm.trans ?_⟩
  calc a m n r ^ z = a m n r ^ (z % (orderOf (a m n r) : ℤ)) := (zpow_mod_orderOf _ _).symm
    _ = a m n r ^ k := by
        rw [orderOf_a hm hn hrn, ← Int.toNat_of_nonneg (Int.emod_nonneg z hm_pos_int.ne'),
          zpow_natCast]

private lemma coprime_of_mul_modEq_one {a b m : ℕ} (h : a * b ≡ 1 [MOD m]) : a.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
  have hd_ab : a.gcd m ∣ a * b := dvd_mul_of_dvd_left (Nat.gcd_dvd_left a m) b
  exact ((h.of_dvd (Nat.gcd_dvd_right a m)).dvd_iff dvd_rfl).mp hd_ab

/-- **Classification of automorphisms of `ZMGroup m n r`**: under $m > 0$, $n > 0$,
$\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$, every `α : MulAut (ZMGroup m n r)` corresponds to
a unique triple `(x₁, x₂, y)` with `x₁ < m`, `x₂ < m`, `x₁.Coprime m`, `y < n`,
`y ≡ 1 [MOD mulOrderMod m r]`, and `y.Coprime n`. -/
theorem existsUnique_mulAut_params {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (α : MulAut (ZMGroup m n r)) :
    ∃! t : ℕ × ℕ × ℕ,
      t.1 < m ∧ t.2.1 < m ∧ t.1.Coprime m ∧ t.2.2 < n ∧
        t.2.2 ≡ 1 [MOD mulOrderMod m r] ∧ t.2.2.Coprime n ∧
        ∀ u v : ℕ, α (b m n r ^ u * a m n r ^ v) =
          b m n r ^ (t.2.2 * u) * a m n r ^ (t.1 * v + t.2.1 * geomSum r u) := by
  obtain ⟨x₁, hx₁_lt, hx₁_eq⟩ := exists_nat_pow_a_of_mulAut hm hn hmr hrn α
  obtain ⟨x₁', -, hx₁'_eq⟩ := exists_nat_pow_a_of_mulAut hm hn hmr hrn α.symm
  have hx₁_cop : x₁.Coprime m := by
    have ha_id : a m n r ^ (x₁ * x₁') = a m n r ^ 1 := by
      calc a m n r ^ (x₁ * x₁') = (a m n r ^ x₁) ^ x₁' := by rw [pow_mul]
        _ = (α (a m n r)) ^ x₁' := by rw [hx₁_eq]
        _ = α (a m n r ^ x₁') := (map_pow α _ _).symm
        _ = α (α.symm (a m n r)) := by rw [hx₁'_eq]
        _ = a m n r ^ 1 := by simp
    have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 0) (v₁ := x₁ * x₁') (u₂ := 0)
      (v₂ := 1)).mp (by simpa only [pow_zero, one_mul] using ha_id)).2
    exact coprime_of_mul_modEq_one hmod
  obtain ⟨⟨y, x₂⟩, ⟨hy_lt, hx₂_lt, hbyx₂⟩, -⟩ :=
    existsUnique_b_pow_mul_a_pow hm hn hrn (α (b m n r))
  have hry : r ^ y ≡ r [MOD m] := by
    have hrel : α (a m n r) * α (b m n r) = α (b m n r) * (α (a m n r)) ^ r := by
      rw [← map_mul, ← map_pow, ← map_mul]; congr 1
      calc a m n r * b m n r = b m n r * ((b m n r)⁻¹ * a m n r * b m n r) := by group
        _ = b m n r * a m n r ^ r := by rw [b_inv_mul_a_mul_b]
    rw [hx₁_eq, hbyx₂] at hrel
    have hlhs : a m n r ^ x₁ * (b m n r ^ y * a m n r ^ x₂) =
        b m n r ^ y * a m n r ^ (x₁ * r ^ y + x₂) := by
      simpa using b_pow_mul_a_pow_mul m n r 0 x₁ y x₂
    have hrhs : (b m n r ^ y * a m n r ^ x₂) * (a m n r ^ x₁) ^ r =
        b m n r ^ y * a m n r ^ (x₁ * r + x₂) := by
      rw [← pow_mul, mul_assoc, ← pow_add, add_comm x₂ (x₁ * r)]
    rw [hlhs, hrhs] at hrel
    have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn).mp hrel).2
    exact Nat.ModEq.cancel_left_of_coprime hx₁_cop.symm (Nat.ModEq.add_right_cancel' x₂ hmod)
  have hy_mod : y ≡ 1 [MOD mulOrderMod m r] :=
    (pow_modEq_self_iff_modEq_one (coprime_of_pow_modEq_one hn hrn)).mp hry
  have hα_eq : α.toMonoidHom = endHom m n r x₁ x₂ y hmr hrn hry :=
    hom_ext (by simpa [endHom_a] using hx₁_eq) (by simpa [endHom_b] using hbyx₂)
  have hy_cop : y.Coprime n := by
    obtain ⟨⟨u', v'⟩, ⟨-, -, hbuv⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn (α.symm (b m n r))
    have hb_eq : α (b m n r ^ u' * a m n r ^ v') = b m n r := by
      rw [← hbuv, α.apply_symm_apply]
    have hb_end : endHom m n r x₁ x₂ y hmr hrn hry (b m n r ^ u' * a m n r ^ v') = b m n r := by
      simpa [← hα_eq] using hb_eq
    rw [endHom_b_pow_mul_a_pow] at hb_end
    have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn (u₂ := 1) (v₂ := 0)).mp
      (by simpa using hb_end)).1
    exact coprime_of_mul_modEq_one hmod
  refine ⟨(x₁, x₂, y), ⟨hx₁_lt, hx₂_lt, hx₁_cop, hy_lt, hy_mod, hy_cop, fun u v ↦ ?_⟩, ?_⟩
  · change α.toMonoidHom (b m n r ^ u * a m n r ^ v) = _
    rw [hα_eq, endHom_b_pow_mul_a_pow]
  · rintro ⟨x₁', x₂', y'⟩ ⟨hx₁', hx₂', -, hy', -, -, hform⟩
    have ha' := hform 0 1
    simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at ha'
    rw [hx₁_eq] at ha'
    have hx₁_eq' : x₁' = x₁ := by
      have hm1 := ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 0) (v₁ := x₁) (u₂ := 0) (v₂ := x₁')).mp
        (by simpa only [pow_zero, one_mul] using ha')).2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁_lt, Nat.mod_eq_of_lt hx₁', eq_comm] at hm1
    have hb' := hform 1 0
    simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at hb'
    rw [hbyx₂] at hb'
    obtain ⟨hmy, hmx₂⟩ := (b_pow_mul_a_pow_eq_iff hn hrn).mp hb'
    have hy_eq' : y' = y := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hy', eq_comm] at hmy
    have hx₂_eq' : x₂' = x₂ := by
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₂_lt, Nat.mod_eq_of_lt hx₂', eq_comm] at hmx₂
    simp [hx₁_eq', hx₂_eq', hy_eq']

private lemma neZero_mulOrderMod_of_dvd {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    NeZero (mulOrderMod m r) :=
  ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (mulOrderMod_dvd_of_pow_modEq_one hrn) hn)⟩

private def unitsMapKerEquiv {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    {y : ℕ // y < n ∧ y ≡ 1 [MOD d] ∧ y.Coprime n} ≃ ↥((ZMod.unitsMap hdn).ker) where
  toFun y := ⟨ZMod.unitOfCoprime y.1 y.2.2.2, by
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero d := ⟨hd.ne'⟩
    rw [MonoidHom.mem_ker, Units.ext_iff, ZMod.unitsMap_val, Units.val_one]
    simp only [ZMod.coe_unitOfCoprime, ZMod.cast_natCast hdn, ← Nat.cast_one (R := ZMod d)]
    exact (ZMod.natCast_eq_natCast_iff y.1 1 d).mpr y.2.2.1⟩
  invFun u :=
    ⟨(u.1 : ZMod n).val,
      have : NeZero n := ⟨hn.ne'⟩
      ZMod.val_lt _,
      by
        have h1 : (((u.1 : ZMod n).val : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
          have : NeZero n := ⟨hn.ne'⟩
          have hu : ZMod.unitsMap hdn u.1 = 1 := MonoidHom.mem_ker.mp u.2
          have hv := congrArg Units.val hu
          rw [ZMod.unitsMap_val, Units.val_one, ← ZMod.natCast_zmod_val (u.1 : ZMod n),
            ZMod.cast_natCast hdn] at hv
          simpa using hv
        exact (ZMod.natCast_eq_natCast_iff _ 1 d).mp h1,
      have : NeZero n := ⟨hn.ne'⟩
      ZMod.val_coe_unit_coprime u.1⟩
  left_inv y := by
    have : NeZero n := ⟨hn.ne'⟩
    ext; simp [ZMod.val_natCast_of_lt y.2.1]
  right_inv u := by
    have : NeZero n := ⟨hn.ne'⟩
    ext; simp

private lemma natCard_unitsMap_ker_mul_totient {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    Nat.card {y : ℕ // y < n ∧ y ≡ 1 [MOD d] ∧ y.Coprime n} * d.totient = n.totient := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hsurj : Function.Surjective (ZMod.unitsMap hdn) := ZMod.unitsMap_surjective hdn
  have hlag := Subgroup.card_mul_index (ZMod.unitsMap hdn).ker
  rw [Subgroup.index_eq_card, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
      (ZMod.unitsMap hdn) hsurj).toEquiv] at hlag
  rw [Nat.card_congr (unitsMapKerEquiv hn hd hdn)]
  simpa [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient] using hlag

/-- Whenever $n > 0$ and $r^n \equiv 1 \pmod m$, $\varphi(o_m(r)) \mid \varphi(n)$. -/
theorem totient_mulOrderMod_dvd_totient {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    (mulOrderMod m r).totient ∣ n.totient := by
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd : 0 < mulOrderMod m r := Nat.pos_of_dvd_of_pos hdn hn
  exact ⟨_, (natCard_unitsMap_ker_mul_totient hn hd hdn).symm.trans (mul_comm _ _)⟩

/-- Number of integers `0 ≤ y < n` satisfying `y ≡ 1 [MOD mulOrderMod m r]` and `y.Coprime n`. -/
theorem natCard_filter_modEq_one_and_coprime {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card {y : ℕ // y < n ∧ y ≡ 1 [MOD mulOrderMod m r] ∧ y.Coprime n} =
      n.totient / (mulOrderMod m r).totient := by
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd : 0 < mulOrderMod m r := Nat.pos_of_dvd_of_pos hdn hn
  rw [← natCard_unitsMap_ker_mul_totient hn hd hdn,
    Nat.mul_div_cancel _ (Nat.totient_pos.mpr hd)]

private lemma natCard_lt_coprime (m : ℕ) :
    Nat.card {x₁ : ℕ // x₁ < m ∧ x₁.Coprime m} = m.totient := by
  rw [Nat.totient_eq_card_lt_and_coprime m]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2.1, x.2.2.symm⟩, fun x ↦ ⟨x.1, x.2.1, x.2.2.symm⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Sharp automorphism-group order formula
$|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) \frac{\varphi(n)}{\varphi(o_m(r))}$
under $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$. -/
theorem natCard_mulAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card (MulAut (ZMGroup m n r)) =
      m * m.totient * (n.totient / (mulOrderMod m r).totient) := by
  let P := {x₁ : ℕ // x₁ < m ∧ x₁.Coprime m} × Fin m ×
    {y : ℕ // y < n ∧ y ≡ 1 [MOD mulOrderMod m r] ∧ y.Coprime n}
  let toP : MulAut (ZMGroup m n r) → P := fun α ↦
    let h := existsUnique_mulAut_params hm hn hmr hrn α
    let ht := (Classical.choose_spec h).1
    (⟨_, ht.1, ht.2.2.1⟩, ⟨_, ht.2.1⟩, ⟨_, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1⟩)
  let fromP : P → MulAut (ZMGroup m n r) := fun p ↦
    mkMulAut m n r p.1.1 p.2.1.1 p.2.2.1 hm hn hmr hrn p.1.2.2 p.2.2.2.2.1 p.2.2.2.2.2
  have hleft : Function.LeftInverse fromP toP := fun α ↦ by
    have ht := (Classical.choose_spec (existsUnique_mulAut_params hm hn hmr hrn α)).1
    apply mulAut_ext
    · have h1 := ht.2.2.2.2.2.2 0 1
      simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at h1
      simpa [fromP, toP] using h1.symm
    · have h1 := ht.2.2.2.2.2.2 1 0
      simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at h1
      simpa [fromP, toP] using h1.symm
  have hright : Function.RightInverse fromP toP := fun p ↦ by
    let α := fromP p
    have hu := (Classical.choose_spec (existsUnique_mulAut_params hm hn hmr hrn α)).2
      (p.1.1, p.2.1.1, p.2.2.1) ⟨p.1.2.1, p.2.1.2, p.1.2.2, p.2.2.2.1, p.2.2.2.2.1,
        p.2.2.2.2.2, fun u v ↦ by simp [α, fromP, mkMulAut_b_pow_mul_a_pow]⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hu).symm)
      (Prod.ext (Fin.ext (congrArg (fun t ↦ t.2.1) hu).symm)
        (Subtype.ext (congrArg (fun t ↦ t.2.2) hu).symm))
  rw [Nat.card_congr ⟨toP, fromP, hleft, hright⟩, Nat.card_prod, Nat.card_prod,
    natCard_lt_coprime m, Nat.card_fin, natCard_filter_modEq_one_and_coprime hn hrn]
  ring

/-- If every prime divisor of $n$ divides $o_m(r)$, then any integer congruent to
$1 \pmod{o_m(r)}$ is coprime to $n$. -/
theorem coprime_of_modEq_one_of_prime_dvd {m n r y : ℕ}
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r)
    (hy : y ≡ 1 [MOD mulOrderMod m r]) : y.Coprime n := by
  refine Nat.coprime_of_dvd fun p hp hpy hpn ↦ ?_
  have hmod : y ≡ 1 [MOD p] := hy.of_dvd (hrad p hp hpn)
  have hpdvd1 : p ∣ 1 := by
    simpa [Nat.ModEq, Nat.mod_eq_zero_of_dvd hpy] using hmod.dvd_iff dvd_rfl |>.mp hpy
  exact hp.not_dvd_one hpdvd1

private lemma totient_div_totient_eq_div {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ d) : n.totient / d.totient = n / d := by
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hpf : d.primeFactors = n.primeFactors := by
    ext p; simp only [Nat.mem_primeFactors, ne_eq, hd.ne', hn.ne', not_false_eq_true, and_true]
    exact ⟨fun ⟨hp, hpd⟩ ↦ ⟨hp, hpd.trans hdn⟩, fun ⟨hp, hpn⟩ ↦ ⟨hp, hrad p hp hpn⟩⟩
  let P := ∏ p ∈ n.primeFactors, p
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hn_id := Nat.totient_mul_prod_primeFactors n
  have hd_id := Nat.totient_mul_prod_primeFactors d
  rw [hpf] at hd_id
  have hmul : n.totient * P = (d.totient * (n / d)) * P := by
    calc n.totient * P = n * ∏ p ∈ n.primeFactors, (p - 1) := hn_id
      _ = (d * (n / d)) * ∏ p ∈ n.primeFactors, (p - 1) := by rw [Nat.mul_div_cancel' hdn]
      _ = (d * ∏ p ∈ n.primeFactors, (p - 1)) * (n / d) := by ring
      _ = (d.totient * P) * (n / d) := by rw [← hd_id]
      _ = (d.totient * (n / d)) * P := by ring
  rw [Nat.mul_right_cancel hP_pos hmul, mul_comm, Nat.mul_div_cancel _ (Nat.totient_pos.mpr hd)]

/-- Radical specialization of `ZMGroup.existsUnique_mulAut_params`: when every prime divisor of $n$
divides $o_m(r)$, the condition $\gcd(y, n) = 1$ holds automatically. -/
theorem existsUnique_mulAut_params_of_prime_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r) (α : MulAut (ZMGroup m n r)) :
    ∃! t : ℕ × ℕ × ℕ,
      t.1 < m ∧ t.2.1 < m ∧ t.1.Coprime m ∧ t.2.2 < n ∧
        t.2.2 ≡ 1 [MOD mulOrderMod m r] ∧
        ∀ u v : ℕ, α (b m n r ^ u * a m n r ^ v) =
          b m n r ^ (t.2.2 * u) * a m n r ^ (t.1 * v + t.2.1 * geomSum r u) := by
  obtain ⟨t, ht, huniq⟩ := existsUnique_mulAut_params hm hn hmr hrn α
  refine ⟨t, ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.2⟩, ?_⟩
  rintro t' ⟨h1, h2, h3, h4, h5, h6⟩
  exact huniq t' ⟨h1, h2, h3, h4, h5, coprime_of_modEq_one_of_prime_dvd hrad h5, h6⟩

/-- Radical specialization of `ZMGroup.natCard_mulAut`: when every prime divisor of $n$ divides
$o_m(r)$, $|\mathrm{Aut}(\mathrm{ZM}(m, n, r))| = m \varphi(m) \frac{n}{o_m(r)}$. -/
theorem natCard_mulAut_of_prime_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r) :
    Nat.card (MulAut (ZMGroup m n r)) = m * m.totient * (n / mulOrderMod m r) := by
  rw [natCard_mulAut hm hn hmr hrn,
    totient_div_totient_eq_div hn (mulOrderMod_dvd_of_pow_modEq_one hrn) hrad]

/-! ### 2. Outer Automorphisms and Completeness -/

private lemma natCard_outAut_mul_mulOrderMod_mul_totient {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card (MulAut.OutAut (ZMGroup m n r)) * (mulOrderMod m r * (mulOrderMod m r).totient) =
      m.totient * n.totient := by
  let d := mulOrderMod m r
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAut.innerAut (ZMGroup m n r))
  change Nat.card (MulAut (ZMGroup m n r)) =
    Nat.card (MulAut.OutAut (ZMGroup m n r)) * Nat.card ↥(MulAut.innerAut (ZMGroup m n r)) at hlag
  rw [natCard_mulAut hm hn hmr hrn, natCard_innerAut hm hn hmr hrn] at hlag
  have hmul : m * (Nat.card (MulAut.OutAut (ZMGroup m n r)) * d) =
      m * (m.totient * (n.totient / d.totient)) := by
    calc m * (Nat.card (MulAut.OutAut (ZMGroup m n r)) * d)
        = Nat.card (MulAut.OutAut (ZMGroup m n r)) * (m * d) := by ring
      _ = m * m.totient * (n.totient / d.totient) := hlag.symm
      _ = m * (m.totient * (n.totient / d.totient)) := by ring
  have hcancel := Nat.mul_left_cancel hm hmul
  have h2 := congrArg (· * d.totient) hcancel
  have hdn : d ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd_tot : d.totient ∣ n.totient := totient_mulOrderMod_dvd_totient hn hrn
  calc Nat.card (MulAut.OutAut (ZMGroup m n r)) * (d * d.totient)
      = (Nat.card (MulAut.OutAut (ZMGroup m n r)) * d) * d.totient := by ring
    _ = (m.totient * (n.totient / d.totient)) * d.totient := h2
    _ = m.totient * ((n.totient / d.totient) * d.totient) := by ring
    _ = m.totient * n.totient := by rw [Nat.div_mul_cancel hd_tot]

/-- Under $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$,
$o_m(r) \varphi(o_m(r)) \mid \varphi(m) \varphi(n)$. -/
theorem mulOrderMod_mul_totient_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    mulOrderMod m r * (mulOrderMod m r).totient ∣ m.totient * n.totient :=
  ⟨_, (natCard_outAut_mul_mulOrderMod_mul_totient hm hn hmr hrn).symm.trans (mul_comm _ _)⟩

/-- Sharp outer-automorphism group order formula
$|\mathrm{Out}(\mathrm{ZM}(m, n, r))| = \frac{\varphi(m) \varphi(n)}{o_m(r) \varphi(o_m(r))}$
under $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$. -/
theorem natCard_outAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card (MulAut.OutAut (ZMGroup m n r)) =
      m.totient * n.totient / (mulOrderMod m r * (mulOrderMod m r).totient) := by
  have hd : 0 < mulOrderMod m r :=
    Nat.pos_of_dvd_of_pos (mulOrderMod_dvd_of_pow_modEq_one hrn) hn
  have hpos : 0 < mulOrderMod m r * (mulOrderMod m r).totient :=
    Nat.mul_pos hd (Nat.totient_pos.mpr hd)
  rw [← natCard_outAut_mul_mulOrderMod_mul_totient hm hn hmr hrn, Nat.mul_div_cancel _ hpos]

/-- When every prime divisor of $n$ divides $o_m(r)$, $o_m(r)^2 \mid \varphi(m) n$. -/
theorem mulOrderMod_sq_dvd_totient_mul {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r) :
    mulOrderMod m r ^ 2 ∣ m.totient * n := by
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd : 0 < mulOrderMod m r := Nat.pos_of_dvd_of_pos hdn hn
  have hd_tot_pos : 0 < (mulOrderMod m r).totient := Nat.totient_pos.mpr hd
  have h1 := mulOrderMod_mul_totient_dvd hm hn hmr hrn
  have htot : n.totient = (mulOrderMod m r).totient * (n / mulOrderMod m r) := by
    rw [← totient_div_totient_eq_div hn hdn hrad]
    exact (Nat.mul_div_cancel' (totient_mulOrderMod_dvd_totient hn hrn)).symm
  rw [htot] at h1
  have h2 : mulOrderMod m r * (mulOrderMod m r).totient ∣
      (m.totient * (n / mulOrderMod m r)) * (mulOrderMod m r).totient := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using h1
  have h3 : mulOrderMod m r ∣ m.totient * (n / mulOrderMod m r) :=
    (Nat.mul_dvd_mul_iff_right hd_tot_pos).mp h2
  calc mulOrderMod m r ^ 2 = mulOrderMod m r * mulOrderMod m r := sq _
    _ ∣ (m.totient * (n / mulOrderMod m r)) * mulOrderMod m r := Nat.mul_dvd_mul_right h3 _
    _ = m.totient * n := by rw [mul_assoc, Nat.div_mul_cancel hdn]

/-- Radical specialization of `ZMGroup.natCard_outAut`: when every prime divisor of $n$ divides
$o_m(r)$, $|\mathrm{Out}(\mathrm{ZM}(m, n, r))| = \frac{\varphi(m) n}{o_m(r)^2}$. -/
theorem natCard_outAut_of_prime_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r) :
    Nat.card (MulAut.OutAut (ZMGroup m n r)) = m.totient * n / mulOrderMod m r ^ 2 := by
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd : 0 < mulOrderMod m r := Nat.pos_of_dvd_of_pos hdn hn
  have hdt_pos : 0 < (mulOrderMod m r).totient := Nat.totient_pos.mpr hd
  rw [natCard_outAut hm hn hmr hrn]
  have htot : n.totient = (mulOrderMod m r).totient * (n / mulOrderMod m r) := by
    rw [← totient_div_totient_eq_div hn hdn hrad]
    exact (Nat.mul_div_cancel' (totient_mulOrderMod_dvd_totient hn hrn)).symm
  have hmul_eq : m.totient * n.totient = (m.totient * (n / mulOrderMod m r)) *
      (mulOrderMod m r).totient := by rw [htot]; ring
  rw [hmul_eq, Nat.mul_div_mul_right _ _ hdt_pos, ← Nat.mul_div_assoc _ hdn,
    Nat.div_div_eq_div_mul, sq]

/-- **Unconditional completeness criterion**: under $m > 0$, $n > 0$, $\gcd(m, r - 1) = 1$, and
$r^n \equiv 1 \pmod m$, `ZMGroup m n r` is complete if and only if $\varphi(m) = n$ and
$n = o_m(r)$. -/
theorem isComplete_iff {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Group.IsComplete (ZMGroup m n r) ↔ m.totient = n ∧ n = mulOrderMod m r := by
  have hfinite : Finite (ZMGroup m n r) := finite hm hn hrn
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  have hd : 0 < mulOrderMod m r := Nat.pos_of_dvd_of_pos hdn hn
  have : Finite (MulAut (ZMGroup m n r)) := Nat.finite_of_card_ne_zero <| by
    rw [natCard_mulAut hm hn hmr hrn]
    have hdiv_pos : 0 < n.totient / (mulOrderMod m r).totient :=
      Nat.div_pos (Nat.le_of_dvd (Nat.totient_pos.mpr hn)
        (totient_mulOrderMod_dvd_totient hn hrn)) (Nat.totient_pos.mpr hd)
    exact (Nat.mul_pos (Nat.mul_pos hm (Nat.totient_pos.mpr hm)) hdiv_pos).ne'
  rw [Group.isComplete_iff_center_eq_bot_and_subsingleton_outAut]
  constructor
  · rintro ⟨hcent, hsub⟩
    have hcent1 : Nat.card ↥(Subgroup.center (ZMGroup m n r)) = 1 := by
      rw [hcent, Subgroup.card_bot]
    rw [natCard_center hm hn hmr hrn] at hcent1
    have hnd : n = mulOrderMod m r := by
      rw [← Nat.mul_div_cancel' hdn, hcent1, mul_one]
    have hout1 : Nat.card (MulAut.OutAut (ZMGroup m n r)) = 1 :=
      Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
    have hmul := natCard_outAut_mul_mulOrderMod_mul_totient hm hn hmr hrn
    rw [hout1, one_mul, ← hnd] at hmul
    exact ⟨Nat.mul_right_cancel (Nat.totient_pos.mpr hn) hmul.symm, hnd⟩
  · rintro ⟨htot, hnd⟩
    have hcent : Subgroup.center (ZMGroup m n r) = ⊥ :=
      Subgroup.card_eq_one.mp (by rw [natCard_center hm hn hmr hrn, ← hnd, Nat.div_self hn])
    have hout1 : Nat.card (MulAut.OutAut (ZMGroup m n r)) = 1 := by
      have hmul := natCard_outAut_mul_mulOrderMod_mul_totient hm hn hmr hrn
      rw [← hnd, htot] at hmul
      exact Nat.mul_right_cancel (Nat.mul_pos hn (Nat.totient_pos.mpr hn))
        (hmul.trans (one_mul _).symm)
    exact ⟨hcent, (Nat.card_eq_one_iff_unique.mp hout1).1⟩

/-- If `ZMGroup m n r` is complete with $m > 0$, $n > 0$, $\gcd(m, n) = 1$, $\gcd(m, r - 1) = 1$,
and $r^n \equiv 1 \pmod m$, then $\gcd(m, \varphi(m)) = 1$ (i.e. $m$ is a cyclic number). -/
theorem coprime_totient_of_isComplete {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hcomp : Group.IsComplete (ZMGroup m n r)) : m.Coprime m.totient := by
  rw [(isComplete_iff hm hn hmr hrn).mp hcomp |>.1]
  exact hmn

private lemma mulOrderMod_eq_of_forall_lt {m r d : ℕ} (hd : 0 < d) (hd1 : r ^ d ≡ 1 [MOD m])
    (hlt : ∀ k, 0 < k → k < d → ¬ r ^ k ≡ 1 [MOD m]) : mulOrderMod m r = d := by
  rw [← mulOrderMod_dvd_iff_modEq_one] at hd1
  have hd_pos : 0 < mulOrderMod m r :=
    Nat.pos_of_ne_zero fun h0 ↦ hd.ne' (eq_zero_of_zero_dvd (h0 ▸ hd1))
  refine Nat.dvd_antisymm hd1 (Nat.dvd_of_mod_eq_zero ?_)
  by_contra hne
  have hlt' : mulOrderMod m r < d :=
    lt_of_le_of_ne (Nat.le_of_dvd hd hd1) fun heq ↦ hne (heq ▸ Nat.mod_self d)
  exact hlt (mulOrderMod m r) hd_pos hlt' (mulOrderMod_dvd_iff_modEq_one.mp dvd_rfl)

/-- Concrete complete ZM-group witness: `ZMGroup 3 2 2` ($S_3$) is complete. -/
theorem isComplete_three_two_two : Group.IsComplete (ZMGroup 3 2 2) := by
  have ho : mulOrderMod 3 2 = 2 :=
    mulOrderMod_eq_of_forall_lt (by decide) (by decide) fun k hk0 hk2 ↦ by interval_cases k; decide
  refine (isComplete_iff (by decide) (by decide) ⟨0, 1, by norm_num⟩ (by decide)).mpr ?_
  rw [ho]; decide

/-! ### 3. Central and IA-Automorphisms -/

private lemma coprime_one_mod (m : ℕ) : (1 % m).Coprime m := by
  by_cases hm1 : m ≤ 1
  · interval_cases m <;> decide
  · rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.coprime_one_left m

private lemma one_mod_modEq_mulOrderMod {m n r : ℕ} (hrn : r ^ n ≡ 1 [MOD m]) :
    1 % n ≡ 1 [MOD mulOrderMod m r] :=
  (Nat.mod_modEq 1 n).of_dvd (mulOrderMod_dvd_of_pow_modEq_one hrn)

/-- Classification of central automorphisms of `ZMGroup m n r` under $m > 0$, $n > 0$,
$\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$: each central automorphism sends
$b^u a^v \mapsto b^{y u} a^v$ for a unique $0 \le y < n$ with $y \equiv 1 \pmod{o_m(r)}$ and
$\gcd(y, n) = 1$. -/
theorem existsUnique_centralAut_param {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    {α : MulAut (ZMGroup m n r)} (hα : α ∈ MulAut.centralAut (ZMGroup m n r)) :
    ∃! y : ℕ, y < n ∧ y ≡ 1 [MOD mulOrderMod m r] ∧ y.Coprime n ∧
      ∀ u v : ℕ, α (b m n r ^ u * a m n r ^ v) = b m n r ^ (y * u) * a m n r ^ v := by
  obtain ⟨⟨x₁, x₂, y⟩, ⟨-, hx₂_lt, -, hy_lt, hy_mod, hy_cop, hform⟩, -⟩ :=
    existsUnique_mulAut_params hm hn hmr hrn α
  rw [MulAut.mem_centralAut_iff] at hα
  have ha_fix : α (a m n r) = a m n r := by
    have ha_cent : (a m n r)⁻¹ * α (a m n r) ∈ Subgroup.center (ZMGroup m n r) := hα (a m n r)
    have ha_le : Subgroup.center (ZMGroup m n r) ≤ Subgroup.zpowers (b m n r) := by
      rw [center_eq_zpowers_b_pow hm hn hmr hrn, Subgroup.zpowers_le]
      exact (Subgroup.zpowers (b m n r)).pow_mem (Subgroup.mem_zpowers _) _
    have ha_zpa : (a m n r)⁻¹ * α (a m n r) ∈ Subgroup.zpowers (a m n r) := by
      have ha1 := hform 0 1
      simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at ha1
      rw [ha1]
      exact (Subgroup.zpowers (a m n r)).mul_mem
        ((Subgroup.zpowers (a m n r)).inv_mem (Subgroup.mem_zpowers _))
        ((Subgroup.zpowers (a m n r)).pow_mem (Subgroup.mem_zpowers _) _)
    have hbot : (a m n r)⁻¹ * α (a m n r) ∈
        Subgroup.zpowers (a m n r) ⊓ Subgroup.zpowers (b m n r) := ⟨ha_zpa, ha_le ha_cent⟩
    rw [zpowers_a_inf_zpowers_b hn hrn, Subgroup.mem_bot, inv_mul_eq_one] at hbot
    exact hbot.symm
  have hx₁_mod : x₁ ≡ 1 [MOD m] := by
    have ha1 := hform 0 1
    simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at ha1
    rw [ha_fix] at ha1
    exact ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 0) (v₁ := 1) (u₂ := 0) (v₂ := x₁)).mp
      (by simpa only [pow_zero, one_mul, pow_one] using ha1)).2.symm
  have hx₂_zero : x₂ = 0 := by
    have hb_cent := hα (b m n r)
    have hb1 := hform 1 0
    simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at hb1
    have hbinv : (b m n r)⁻¹ = b m n r ^ (n - 1) := by
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_succ', Nat.sub_add_cancel hn, b_pow_n]
    rw [hb1, hbinv, ← mul_assoc, ← pow_add] at hb_cent
    exact ((mem_center_b_pow_mul_a_pow_iff hn hmr hrn hx₂_lt).mp hb_cent).2
  refine ⟨y, ⟨hy_lt, hy_mod, hy_cop, fun u v ↦ ?_⟩, ?_⟩
  · rw [hform u v, hx₂_zero, zero_mul, add_zero]
    congr 1; exact a_pow_eq_of_modEq (by simpa using hx₁_mod.mul_right v)
  · rintro y' ⟨hy'_lt, -, -, hform'⟩
    have hb' := hform' 1 0
    have hb0 := hform 1 0
    simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at hb' hb0
    rw [hb0, hx₂_zero, pow_zero, mul_one] at hb'
    have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := y) (v₁ := 0) (u₂ := y')
      (v₂ := 0)).mp (by simpa only [pow_zero, mul_one] using hb')).1
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hy_lt, Nat.mod_eq_of_lt hy'_lt, eq_comm] at hmod

/-- Any automorphism of `ZMGroup m n r` built from `(x₁, x₂, y) = (1 % m, 0, y)` is central. -/
theorem mkMulAut_mem_centralAut {m n r y : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hx₁ : (1 % m).Coprime m) (hy_mod : y ≡ 1 [MOD mulOrderMod m r]) (hy_cop : y.Coprime n) :
    mkMulAut m n r (1 % m) 0 y hm hn hmr hrn hx₁ hy_mod hy_cop ∈
      MulAut.centralAut (ZMGroup m n r) := by
  rw [MulAut.mem_centralAut_iff]; intro g
  obtain ⟨⟨u, v⟩, ⟨-, -, rfl⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn g
  rw [mkMulAut_b_pow_mul_a_pow, zero_mul, add_zero]
  have hav : a m n r ^ ((1 % m) * v) = a m n r ^ v :=
    a_pow_eq_of_modEq (by simpa using (Nat.mod_modEq 1 m).mul_right v)
  rw [hav]
  have hbu_inv : (b m n r ^ u)⁻¹ = b m n r ^ ((n - 1) * u) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_add]; nth_rw 1 [← one_mul u]
    rw [← add_mul, show 1 + (n - 1) = n by omega, pow_mul, b_pow_n, one_pow]
  have hd_dvd : mulOrderMod m r ∣ (n - 1 + y) * u := by
    apply dvd_mul_of_dvd_left
    have hsum : n - 1 + y ≡ n - 1 + 1 [MOD mulOrderMod m r] := hy_mod.add_left (n - 1)
    rw [Nat.sub_add_cancel hn] at hsum
    exact Nat.modEq_zero_iff_dvd.mp
      (hsum.trans (Nat.modEq_zero_iff_dvd.mpr (mulOrderMod_dvd_of_pow_modEq_one hrn)))
  have hbz : b m n r ^ ((n - 1 + y) * u) ∈ Subgroup.center (ZMGroup m n r) := by
    rw [center_eq_zpowers_b_pow hm hn hmr hrn]
    obtain ⟨k, hk⟩ := hd_dvd
    rw [hk, pow_mul]; exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) k
  have hcomm := (Subgroup.mem_center_iff.mp hbz (a m n r ^ v)).symm
  have hprod : (b m n r ^ u * a m n r ^ v)⁻¹ * (b m n r ^ (y * u) * a m n r ^ v) =
      b m n r ^ ((n - 1 + y) * u) := by
    calc (b m n r ^ u * a m n r ^ v)⁻¹ * (b m n r ^ (y * u) * a m n r ^ v)
        = (a m n r ^ v)⁻¹ * ((b m n r ^ u)⁻¹ * b m n r ^ (y * u)) * a m n r ^ v := by group
      _ = (a m n r ^ v)⁻¹ * (b m n r ^ ((n - 1 + y) * u) * a m n r ^ v) := by
            rw [hbu_inv, ← pow_add, ← add_mul, mul_assoc]
      _ = b m n r ^ ((n - 1 + y) * u) := by rw [hcomm]; group
  rwa [hprod]

/-- Sharp central-automorphism group order formula
$|\mathrm{Aut}_{\mathrm{C}}(\mathrm{ZM}(m, n, r))| = \frac{\varphi(n)}{\varphi(o_m(r))}$. -/
theorem natCard_centralAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(MulAut.centralAut (ZMGroup m n r)) = n.totient / (mulOrderMod m r).totient := by
  let Y := {y : ℕ // y < n ∧ y ≡ 1 [MOD mulOrderMod m r] ∧ y.Coprime n}
  let toY : ↥(MulAut.centralAut (ZMGroup m n r)) → Y := fun α ↦
    let h := existsUnique_centralAut_param hm hn hmr hrn α.2
    let hy := (Classical.choose_spec h).1
    ⟨Classical.choose h, hy.1, hy.2.1, hy.2.2.1⟩
  let fromY : Y → ↥(MulAut.centralAut (ZMGroup m n r)) := fun y ↦
    ⟨mkMulAut m n r (1 % m) 0 y.1 hm hn hmr hrn (coprime_one_mod m) y.2.2.1 y.2.2.2,
      mkMulAut_mem_centralAut hm hn hmr hrn (coprime_one_mod m) y.2.2.1 y.2.2.2⟩
  have hleft : Function.LeftInverse fromY toY := fun α ↦ by
    apply Subtype.ext; apply mulAut_ext
    · have h1 := (Classical.choose_spec
        (existsUnique_centralAut_param hm hn hmr hrn α.2)).1.2.2.2 0 1
      simp only [pow_zero, mul_zero, pow_one, one_mul] at h1
      simpa [fromY, toY] using (a_pow_eq_of_modEq (Nat.mod_modEq 1 m)).trans h1.symm
    · have h1 := (Classical.choose_spec
        (existsUnique_centralAut_param hm hn hmr hrn α.2)).1.2.2.2 1 0
      simp only [pow_one, pow_zero, mul_one] at h1
      simpa [fromY, toY] using h1.symm
  have hright : Function.RightInverse fromY toY := fun y ↦ by
    let α := fromY y
    have hu := (Classical.choose_spec (existsUnique_centralAut_param hm hn hmr hrn α.2)).2 y.1
      ⟨y.2.1, y.2.2.1, y.2.2.2, fun u v ↦ by
        simp only [α, fromY, mkMulAut_b_pow_mul_a_pow, zero_mul, add_zero]
        congr 1; exact a_pow_eq_of_modEq (by simpa using (Nat.mod_modEq 1 m).mul_right v)⟩
    exact Subtype.ext hu.symm
  rw [Nat.card_congr ⟨toY, fromY, hleft, hright⟩,
    natCard_filter_modEq_one_and_coprime hn hrn]

/-- Radical specialization of `ZMGroup.existsUnique_centralAut_param`. -/
theorem existsUnique_centralAut_param_of_prime_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r)
    {α : MulAut (ZMGroup m n r)} (hα : α ∈ MulAut.centralAut (ZMGroup m n r)) :
    ∃! y : ℕ, y < n ∧ y ≡ 1 [MOD mulOrderMod m r] ∧
      ∀ u v : ℕ, α (b m n r ^ u * a m n r ^ v) = b m n r ^ (y * u) * a m n r ^ v := by
  obtain ⟨y, hy, huniq⟩ := existsUnique_centralAut_param hm hn hmr hrn hα
  refine ⟨y, ⟨hy.1, hy.2.1, hy.2.2.2⟩, ?_⟩
  rintro y' ⟨h1, h2, h3⟩
  exact huniq y' ⟨h1, h2, coprime_of_modEq_one_of_prime_dvd hrad h2, h3⟩

/-- Radical specialization of `ZMGroup.natCard_centralAut`: when every prime divisor of $n$
divides $o_m(r)$, $|\mathrm{Aut}_{\mathrm{C}}(\mathrm{ZM}(m, n, r))| = \frac{n}{o_m(r)}$. -/
theorem natCard_centralAut_of_prime_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (hrad : ∀ p : ℕ, p.Prime → p ∣ n → p ∣ mulOrderMod m r) :
    Nat.card ↥(MulAut.centralAut (ZMGroup m n r)) = n / mulOrderMod m r := by
  rw [natCard_centralAut hm hn hmr hrn,
    totient_div_totient_eq_div hn (mulOrderMod_dvd_of_pow_modEq_one hrn) hrad]

/-- Unconditional classification of IA-automorphisms of `ZMGroup m n r` under $m > 0$, $n > 0$,
$\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$: each IA-automorphism sends
$b^u a^v \mapsto b^u a^{x_1 v + x_2 [u]_r}$ for a unique pair $(x_1, x_2)$ with $0 \le x_1, x_2 < m$
and $\gcd(x_1, m) = 1$. -/
theorem existsUnique_iaAut_params {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    {α : MulAut (ZMGroup m n r)} (hα : α ∈ MulAut.iaAut (ZMGroup m n r)) :
    ∃! p : ℕ × ℕ, p.1 < m ∧ p.2 < m ∧ p.1.Coprime m ∧
      ∀ u v : ℕ, α (b m n r ^ u * a m n r ^ v) =
        b m n r ^ u * a m n r ^ (p.1 * v + p.2 * geomSum r u) := by
  obtain ⟨⟨x₁, x₂, y⟩, ⟨hx₁_lt, hx₂_lt, hx₁_cop, -, -, -, hform⟩, -⟩ :=
    existsUnique_mulAut_params hm hn hmr hrn α
  rw [MulAut.mem_iaAut_iff] at hα
  have hy_mod : y ≡ 1 [MOD n] := by
    have hb_comm := hα (b m n r)
    rw [commutator_eq_zpowers_a hn hmr hrn] at hb_comm
    have hb1 := hform 1 0
    simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at hb1
    rw [hb1] at hb_comm
    have hbinv : (b m n r)⁻¹ * b m n r ^ y ∈ Subgroup.zpowers (a m n r) := by
      have ha_inv : (a m n r ^ x₂)⁻¹ ∈ Subgroup.zpowers (a m n r) :=
        (Subgroup.zpowers (a m n r)).inv_mem
          ((Subgroup.zpowers (a m n r)).pow_mem (Subgroup.mem_zpowers _) _)
      simpa [mul_assoc] using (Subgroup.zpowers (a m n r)).mul_mem hb_comm ha_inv
    have hb_zp : (b m n r)⁻¹ * b m n r ^ y ∈ Subgroup.zpowers (b m n r) :=
      (Subgroup.zpowers (b m n r)).mul_mem
        ((Subgroup.zpowers (b m n r)).inv_mem (Subgroup.mem_zpowers _))
        ((Subgroup.zpowers (b m n r)).pow_mem (Subgroup.mem_zpowers _) _)
    have hbot : (b m n r)⁻¹ * b m n r ^ y ∈
        Subgroup.zpowers (a m n r) ⊓ Subgroup.zpowers (b m n r) := ⟨hbinv, hb_zp⟩
    rw [zpowers_a_inf_zpowers_b hn hrn, Subgroup.mem_bot, inv_mul_eq_one] at hbot
    exact ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 1) (v₁ := 0) (u₂ := y) (v₂ := 0)).mp
      (by simpa only [pow_zero, mul_one, pow_one] using hbot)).1.symm
  refine ⟨(x₁, x₂), ⟨hx₁_lt, hx₂_lt, hx₁_cop, fun u v ↦ ?_⟩, ?_⟩
  · rw [hform u v]; congr 1; exact b_pow_eq_of_modEq (by simpa using hy_mod.mul_right u)
  · rintro ⟨x₁', x₂'⟩ ⟨hx₁', hx₂', -, hform'⟩
    have ha' := hform' 0 1
    have ha0 := hform 0 1
    simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at ha' ha0
    rw [ha0] at ha'
    have hx₁_eq : x₁' = x₁ := by
      have hm1 := ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 0) (v₁ := x₁) (u₂ := 0) (v₂ := x₁')).mp
        (by simpa only [pow_zero, one_mul] using ha')).2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₁_lt, Nat.mod_eq_of_lt hx₁', eq_comm] at hm1
    have hb' := hform' 1 0
    have hb0 := hform 1 0
    simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at hb' hb0
    rw [hb0, b_pow_eq_of_modEq hy_mod] at hb'
    have hx₂_eq : x₂' = x₂ := by
      have hm2 := ((b_pow_mul_a_pow_eq_iff hn hrn (u₁ := 1) (v₁ := x₂) (u₂ := 1) (v₂ := x₂')).mp
        (by simpa only [pow_one] using hb')).2
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hx₂_lt, Nat.mod_eq_of_lt hx₂', eq_comm] at hm2
    exact Prod.ext hx₁_eq hx₂_eq

/-- Any automorphism of `ZMGroup m n r` built from `(x₁, x₂, y) = (x₁, x₂, 1 % n)` is an
IA-automorphism. -/
theorem mkMulAut_mem_iaAut {m n r x₁ x₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hx₁ : x₁.Coprime m)
    (hy_mod : 1 % n ≡ 1 [MOD mulOrderMod m r]) (hy_cop : (1 % n).Coprime n) :
    mkMulAut m n r x₁ x₂ (1 % n) hm hn hmr hrn hx₁ hy_mod hy_cop ∈
      MulAut.iaAut (ZMGroup m n r) := by
  rw [MulAut.mem_iaAut_iff]; intro g
  obtain ⟨⟨u, v⟩, ⟨-, -, rfl⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn g
  rw [mkMulAut_b_pow_mul_a_pow,
    b_pow_eq_of_modEq (show 1 % n * u ≡ u [MOD n] by simpa using (Nat.mod_modEq 1 n).mul_right u),
    commutator_eq_zpowers_a hn hmr hrn]
  have heq : (b m n r ^ u * a m n r ^ v)⁻¹ *
      (b m n r ^ u * a m n r ^ (x₁ * v + x₂ * geomSum r u)) =
      (a m n r ^ v)⁻¹ * a m n r ^ (x₁ * v + x₂ * geomSum r u) := by group
  rw [heq]
  exact (Subgroup.zpowers (a m n r)).mul_mem
    ((Subgroup.zpowers (a m n r)).inv_mem ((Subgroup.zpowers (a m n r)).pow_mem
      (Subgroup.mem_zpowers _) _))
    ((Subgroup.zpowers (a m n r)).pow_mem (Subgroup.mem_zpowers _) _)

/-- Unconditional IA-automorphism group order formula
$|\mathrm{Aut}_{\mathrm{IA}}(\mathrm{ZM}(m, n, r))| = m \varphi(m)$. -/
theorem natCard_iaAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(MulAut.iaAut (ZMGroup m n r)) = m * m.totient := by
  let P := {x₁ : ℕ // x₁ < m ∧ x₁.Coprime m} × Fin m
  let toP : ↥(MulAut.iaAut (ZMGroup m n r)) → P := fun α ↦
    let h := existsUnique_iaAut_params hm hn hmr hrn α.2
    let hp := (Classical.choose_spec h).1
    (⟨(Classical.choose h).1, hp.1, hp.2.2.1⟩, ⟨(Classical.choose h).2, hp.2.1⟩)
  let fromP : P → ↥(MulAut.iaAut (ZMGroup m n r)) := fun p ↦
    ⟨mkMulAut m n r p.1.1 p.2.1 (1 % n) hm hn hmr hrn p.1.2.2
        (one_mod_modEq_mulOrderMod hrn) (coprime_one_mod n),
      mkMulAut_mem_iaAut hm hn hmr hrn p.1.2.2
        (one_mod_modEq_mulOrderMod hrn) (coprime_one_mod n)⟩
  have hleft : Function.LeftInverse fromP toP := fun α ↦ by
    apply Subtype.ext; apply mulAut_ext
    · have h1 := (Classical.choose_spec
        (existsUnique_iaAut_params hm hn hmr hrn α.2)).1.2.2.2 0 1
      simp only [pow_zero, one_mul, pow_one, geomSum_zero, mul_zero, add_zero, mul_one] at h1
      simpa [fromP, toP] using h1.symm
    · have h1 := (Classical.choose_spec
        (existsUnique_iaAut_params hm hn hmr hrn α.2)).1.2.2.2 1 0
      simp only [pow_one, pow_zero, mul_one, mul_zero, geomSum_one, zero_add] at h1
      simpa [fromP, toP, b_pow_eq_of_modEq (Nat.mod_modEq 1 n)] using h1.symm
  have hright : Function.RightInverse fromP toP := fun p ↦ by
    let α := fromP p
    have hu := (Classical.choose_spec (existsUnique_iaAut_params hm hn hmr hrn α.2)).2
      (p.1.1, p.2.1) ⟨p.1.2.1, p.2.2, p.1.2.2, fun u v ↦ by
        simp only [α, fromP, mkMulAut_b_pow_mul_a_pow]
        congr 1; exact b_pow_eq_of_modEq (by simpa using (Nat.mod_modEq 1 n).mul_right u)⟩
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hu).symm)
      (Fin.ext (congrArg Prod.snd hu).symm)
  rw [Nat.card_congr ⟨toP, fromP, hleft, hright⟩, Nat.card_prod, natCard_lt_coprime m,
    Nat.card_fin, mul_comm]

/-! ### 4. Absolute Center of `ZMGroup m n r` -/

/-- Minimal positive step $e = n / \gcd(n, \mathrm{lcm}(d^2, 2))$ generating the absolute center
$L(\mathrm{ZM}(m, n, r)) = \langle b^{d e} \rangle$ where $d = o_m(r)$. -/
@[expose] noncomputable def absCenterStep (m n r : ℕ) : ℕ :=
  n / n.gcd ((mulOrderMod m r ^ 2).lcm 2)

/-- Unfolding formula for `ZMGroup.absCenterStep`. -/
theorem absCenterStep_def (m n r : ℕ) :
    absCenterStep m n r = n / n.gcd ((mulOrderMod m r ^ 2).lcm 2) := rfl

/-- Minimal positive step $e_{\mathrm{sq}} = n / \gcd(n, d^2)$ where $d = o_m(r)$. -/
@[expose] noncomputable def sqModStep (m n r : ℕ) : ℕ :=
  n / n.gcd (mulOrderMod m r ^ 2)

/-- Unfolding formula for `ZMGroup.sqModStep`. -/
theorem sqModStep_def (m n r : ℕ) :
    sqModStep m n r = n / n.gcd (mulOrderMod m r ^ 2) := rfl

private lemma div_gcd_dvd_iff_dvd_mul {n M s : ℕ} (hn : 0 < n) :
    n / n.gcd M ∣ s ↔ M * s ≡ 0 [MOD n] := by
  let g := n.gcd M
  have hg : 0 < g := Nat.gcd_pos_of_pos_left M hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n M
  have hgM : g ∣ M := Nat.gcd_dvd_right n M
  have hcop : (n / g).Coprime (M / g) := Nat.coprime_div_gcd_div_gcd hg
  rw [Nat.modEq_zero_iff_dvd]
  calc n / g ∣ s ↔ n / g ∣ (M / g) * s := (hcop.dvd_mul_left).symm
    _ ↔ g * (n / g) ∣ g * ((M / g) * s) := (Nat.mul_dvd_mul_iff_left hg).symm
    _ ↔ n ∣ M * s := by rw [Nat.mul_div_cancel' hgn, ← mul_assoc, Nat.mul_div_cancel' hgM]

private lemma isLeast_div_gcd_mul_modEq_zero {n M : ℕ} (hn : 0 < n) :
    IsLeast {s : ℕ | 0 < s ∧ M * s ≡ 0 [MOD n]} (n / n.gcd M) := by
  have hpos : 0 < n / n.gcd M :=
    Nat.div_pos (Nat.gcd_le_left M hn) (Nat.gcd_pos_of_pos_left M hn)
  exact ⟨⟨hpos, (div_gcd_dvd_iff_dvd_mul hn).mp dvd_rfl⟩,
    fun _ hs ↦ Nat.le_of_dvd hs.1 ((div_gcd_dvd_iff_dvd_mul hn).mpr hs.2)⟩

/-- For $n > 0$, `ZMGroup.absCenterStep m n r` is the least positive integer $s$ with
$\mathrm{lcm}(o_m(r)^2, 2) \cdot s \equiv 0 \pmod n$. -/
theorem isLeast_absCenterStep {m n r : ℕ} (hn : 0 < n) :
    IsLeast {s : ℕ | 0 < s ∧ (mulOrderMod m r ^ 2).lcm 2 * s ≡ 0 [MOD n]}
      (absCenterStep m n r) := by
  rw [absCenterStep_def]; exact isLeast_div_gcd_mul_modEq_zero hn

/-- For $n > 0$, `ZMGroup.sqModStep m n r` is the least positive integer $s$ with
$o_m(r)^2 \cdot s \equiv 0 \pmod n$. -/
theorem isLeast_sqModStep {m n r : ℕ} (hn : 0 < n) :
    IsLeast {s : ℕ | 0 < s ∧ mulOrderMod m r ^ 2 * s ≡ 0 [MOD n]} (sqModStep m n r) := by
  rw [sqModStep_def]; exact isLeast_div_gcd_mul_modEq_zero hn

private lemma exists_lt_coprime_modEq_of_dvd {n m₁ y₀ : ℕ} (hn : 0 < n) (hm₁ : m₁ ∣ n)
    (hy₀ : y₀.Coprime m₁) : ∃ y < n, y.Coprime n ∧ y ≡ y₀ [MOD m₁] := by
  have hm₁_pos : 0 < m₁ := Nat.pos_of_dvd_of_pos hm₁ hn
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m₁ := ⟨hm₁_pos.ne'⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hm₁ (ZMod.unitOfCoprime y₀ hy₀)
  refine ⟨(u : ZMod n).val, ZMod.val_lt _, ZMod.val_coe_unit_coprime u, ?_⟩
  have hv := congrArg Units.val hu
  rw [ZMod.unitsMap_val, ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val (u : ZMod n),
    ZMod.cast_natCast hm₁] at hv
  exact (ZMod.natCast_eq_natCast_iff _ y₀ m₁).mp hv

private lemma isCoprime_natCast_pow_one_add_mul (p ν : ℕ) (k : ℤ) :
    IsCoprime ((p ^ ν : ℕ) : ℤ) (1 + (p : ℤ) * k) := by
  have hp : IsCoprime (p : ℤ) (1 + (p : ℤ) * k) := ⟨-k, 1, by ring⟩
  simpa only [Nat.cast_pow] using hp.pow_left

private lemma exists_lt_coprime_modEq_crt {n d m₀ a₀ : ℕ} (hn : 0 < n) (hm₀d : m₀.Coprime d)
    (hm₀dn : m₀ * d ∣ n) (ha₀ : a₀.Coprime m₀) :
    ∃ y < n, y.Coprime n ∧ y ≡ 1 [MOD d] ∧ y ≡ a₀ [MOD m₀] := by
  obtain ⟨y₀, hy₀m, hy₀d⟩ := Nat.chineseRemainder hm₀d a₀ 1
  have hy₀_cop : y₀.Coprime (m₀ * d) := Nat.Coprime.mul_right
    (by rw [Nat.coprime_iff_gcd_eq_one, hy₀m.gcd_eq]; exact ha₀.gcd_eq_one)
    (by rw [Nat.coprime_iff_gcd_eq_one, hy₀d.gcd_eq]; exact Nat.gcd_one_left d)
  obtain ⟨y, hy_lt, hy_cop, hy_mod⟩ := exists_lt_coprime_modEq_of_dvd hn hm₀dn hy₀_cop
  exact ⟨y, hy_lt, hy_cop, (hy_mod.of_dvd (dvd_mul_left d m₀)).trans hy₀d,
    (hy_mod.of_dvd (dvd_mul_right m₀ d)).trans hy₀m⟩

private lemma forall_modEq_one_coprime_dvd_iff_lcm_two_dvd {n d s : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hdn : d ∣ n) :
    (∀ y < n, y ≡ 1 [MOD d] → y.Coprime n → (n : ℤ) ∣ (d : ℤ) * (s : ℤ) * ((y : ℤ) - 1)) ↔
      n ∣ (d ^ 2).lcm 2 * s := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    let M := (d ^ 2).lcm 2 * s
    have hM : 0 < M := Nat.mul_pos (Nat.lcm_pos (pow_pos hd 2) (by decide)) hs
    rw [← Nat.factorization_le_iff_dvd hn.ne' hM.ne']
    intro p
    by_cases hν0 : n.factorization p = 0
    · simp [hν0]
    have hν : 0 < n.factorization p := Nat.pos_of_ne_zero hν0
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hν0)
    have hpν : p ^ n.factorization p ∣ n := Nat.ordProj_dvd n p
    rw [← hp.pow_dvd_iff_le_factorization hM.ne']
    by_cases hpd : p ∣ d
    · by_cases hpow : p ^ n.factorization p ∣ d
      · exact hpow.trans (dvd_trans (dvd_pow_self d two_ne_zero)
          ((Nat.dvd_lcm_left (d ^ 2) 2).trans (dvd_mul_right _ s)))
      · have hpdn : p * d ∣ n := by
          rw [← Nat.factorization_le_iff_dvd (mul_pos hp.pos hd).ne' hn.ne']
          intro q
          rw [Nat.factorization_mul hp.ne_zero hd.ne', Finsupp.coe_add, Pi.add_apply,
            hp.factorization]
          rcases eq_or_ne q p with rfl | hqp
          · simp only [Finsupp.single_apply, ↓reduceIte]
            have hlt : d.factorization q < n.factorization q := by
              by_contra hge
              exact hpow ((Nat.pow_dvd_pow q (by omega)).trans (Nat.ordProj_dvd d q))
            omega
          · simp only [Finsupp.single_apply, hqp.symm, ↓reduceIte, zero_add]
            exact (Nat.factorization_le_iff_dvd hd.ne' hn.ne').mpr hdn q
        have h1d_cop : (1 + d).Coprime (p * d) := Nat.coprime_of_dvd fun q hq hq1 hqpd ↦ by
          have hqd : q ∣ d := (hq.dvd_mul.mp hqpd).elim
            (fun hqp ↦ ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp) ▸ hpd) id
          exact hq.not_dvd_one (by simpa using (Nat.dvd_add_left hqd).mp hq1)
        obtain ⟨y, hy_lt, hy_cop, hy_mod⟩ := exists_lt_coprime_modEq_of_dvd hn hpdn h1d_cop
        have hy_d : y ≡ 1 [MOD d] :=
          (hy_mod.of_dvd (dvd_mul_left d p)).trans (by rw [add_comm, Nat.ModEq, Nat.add_mod_left])
        obtain ⟨k, hk⟩ : ((p * d : ℕ) : ℤ) ∣ (y : ℤ) - ((1 + d : ℕ) : ℤ) :=
          Int.modEq_iff_dvd.mp (by exact_mod_cast hy_mod.symm)
        have hdvd_pν :
            ((p ^ n.factorization p : ℕ) : ℤ) ∣ ((d ^ 2 * s : ℕ) : ℤ) * (1 + (p : ℤ) * k) := by
          have hy1 : (y : ℤ) - 1 = (d : ℤ) * (1 + (p : ℤ) * k) := by
            push_cast at hk; linear_combination hk
          have h1 := (Int.natCast_dvd_natCast.mpr hpν).trans (h y hy_lt hy_d hy_cop)
          rw [hy1] at h1
          simpa [Nat.cast_mul, Nat.cast_pow, sq, mul_assoc, mul_left_comm, mul_comm] using h1
        exact (Int.natCast_dvd_natCast.mp
          ((isCoprime_natCast_pow_one_add_mul p _ k).dvd_of_dvd_mul_right hdvd_pν)).trans
          (Nat.mul_dvd_mul_right (Nat.dvd_lcm_left (d ^ 2) 2) s)
    · by_cases hp2 : p = 2
      · subst hp2
        by_cases hν2 : n.factorization 2 < 2
        · rw [show n.factorization 2 = 1 by omega, pow_one]
          exact (Nat.dvd_lcm_right (d ^ 2) 2).trans (dvd_mul_right _ s)
        · have h4d : Nat.Coprime 4 d :=
            ((Nat.prime_two.coprime_iff_not_dvd.mpr hpd).pow_left 2 : Nat.Coprime (2 ^ 2) d)
          have h4dn : 4 * d ∣ n := h4d.mul_dvd_of_dvd_of_dvd
            ((Nat.pow_dvd_pow 2 (by omega : 2 ≤ n.factorization 2)).trans hpν) hdn
          obtain ⟨y, hy_lt, hy_cop, hy_d, hy_4⟩ :=
            exists_lt_coprime_modEq_crt (a₀ := 3) hn h4d h4dn (by decide)
          obtain ⟨k, hk⟩ : (4 : ℤ) ∣ (y : ℤ) - 3 :=
            Int.modEq_iff_dvd.mp (by exact_mod_cast hy_4.symm)
          have hds : ((2 ^ n.factorization 2 : ℕ) : ℤ) ∣
              ((2 * s : ℕ) : ℤ) * ((d : ℤ) * (1 + 2 * k)) := by
            have hy1 : (y : ℤ) - 1 = 2 * (1 + (2 : ℤ) * k) := by linear_combination hk
            have h1 := (Int.natCast_dvd_natCast.mpr hpν).trans (h y hy_lt hy_d hy_cop)
            rw [hy1] at h1
            simpa [Nat.cast_mul, mul_assoc, mul_left_comm, mul_comm] using h1
          have hcop_dk : IsCoprime ((2 ^ n.factorization 2 : ℕ) : ℤ) ((d : ℤ) * (1 + 2 * k)) :=
            (Nat.isCoprime_iff_coprime.mpr ((Nat.prime_two.coprime_iff_not_dvd.mpr hpd).pow_left
              _)).mul_right (isCoprime_natCast_pow_one_add_mul 2 _ k)
          exact (Int.natCast_dvd_natCast.mp (hcop_dk.dvd_of_dvd_mul_right hds)).trans
            (Nat.mul_dvd_mul_right (Nat.dvd_lcm_right (d ^ 2) 2) s)
      · have hp_cop_d : p.Coprime d := hp.coprime_iff_not_dvd.mpr hpd
        have hpdn : p * d ∣ n :=
          hp_cop_d.mul_dvd_of_dvd_of_dvd ((dvd_pow_self p hν.ne').trans hpν) hdn
        have hp2_cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr
          fun h ↦ hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
        obtain ⟨y, hy_lt, hy_cop, hy_d, hy_p⟩ :=
          exists_lt_coprime_modEq_crt (a₀ := 2) hn hp_cop_d hpdn hp2_cop
        obtain ⟨k, hk⟩ : (p : ℤ) ∣ (y : ℤ) - 2 :=
          Int.modEq_iff_dvd.mp (by exact_mod_cast hy_p.symm)
        have hdvd_s : ((p ^ n.factorization p : ℕ) : ℤ) ∣
            (s : ℤ) * ((d : ℤ) * (1 + (p : ℤ) * k)) := by
          have hy1 : (y : ℤ) - 1 = 1 + (p : ℤ) * k := by linear_combination hk
          have h1 := (Int.natCast_dvd_natCast.mpr hpν).trans (h y hy_lt hy_d hy_cop)
          rw [hy1] at h1
          simpa [mul_assoc, mul_left_comm, mul_comm] using h1
        have hcop_dk :
            IsCoprime ((p ^ n.factorization p : ℕ) : ℤ) ((d : ℤ) * (1 + (p : ℤ) * k)) :=
          (Nat.isCoprime_iff_coprime.mpr (hp_cop_d.pow_left _)).mul_right
            (isCoprime_natCast_pow_one_add_mul p _ k)
        exact (Int.natCast_dvd_natCast.mp (hcop_dk.dvd_of_dvd_mul_right hdvd_s)).trans
          (dvd_mul_left s ((d ^ 2).lcm 2))
  · intro hdvd y _ hy_mod hy_cop
    obtain ⟨k, hk⟩ : (d : ℤ) ∣ (y : ℤ) - 1 := Int.modEq_iff_dvd.mp (by exact_mod_cast hy_mod.symm)
    rw [show (d : ℤ) * (s : ℤ) * ((y : ℤ) - 1) = ((d ^ 2 * s : ℕ) : ℤ) * k by
      rw [hk]; push_cast; ring]
    by_cases h2d : 2 ∣ d
    · rw [Nat.lcm_eq_left (h2d.trans (dvd_pow_self d two_ne_zero))] at hdvd
      exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdvd) k
    · have hcop2 : (d ^ 2).Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_left 2
      rw [hcop2.lcm_eq_mul, mul_comm (d ^ 2) 2, mul_assoc] at hdvd
      by_cases h2n : 2 ∣ n
      · have hy2 : ¬ 2 ∣ y :=
          (Nat.prime_two.coprime_iff_not_dvd).mp (hy_cop.coprime_dvd_right h2n).symm
        obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp fun hev ↦ hy2 hev.two_dvd
        have h2y1 : (2 : ℤ) ∣ (d : ℤ) * k := by rw [← hk, ht]; exact ⟨t, by push_cast; ring⟩
        obtain ⟨k', rfl⟩ := (Nat.isCoprime_iff_coprime.mpr
          (Nat.prime_two.coprime_iff_not_dvd.mpr h2d)).dvd_of_dvd_mul_left h2y1
        calc (n : ℤ) ∣ ((2 * (d ^ 2 * s) : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
          _ ∣ ((2 * (d ^ 2 * s) : ℕ) : ℤ) * k' := dvd_mul_right _ _
          _ = ((d ^ 2 * s : ℕ) : ℤ) * (((2 : ℕ) : ℤ) * k') := by push_cast; ring
      · have hn2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (hn2.dvd_of_dvd_mul_left hdvd)) k

/-- Elementwise absolute-center criterion on central powers $b^{o_m(r) s}$ in terms of
units modulo $n$ congruent to $1 \pmod{o_m(r)}$. -/
theorem b_pow_mul_mem_absoluteCenter_iff_forall {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    b m n r ^ (mulOrderMod m r * s) ∈ Subgroup.absoluteCenter (ZMGroup m n r) ↔
      ∀ y < n, y ≡ 1 [MOD mulOrderMod m r] → y.Coprime n →
        (n : ℤ) ∣ (mulOrderMod m r : ℤ) * (s : ℤ) * ((y : ℤ) - 1) := by
  rw [Subgroup.mem_absoluteCenter_iff]
  constructor
  · intro h y hy_lt hy_mod hy_cop
    let α := mkMulAut m n r (1 % m) 0 y hm hn hmr hrn (coprime_one_mod m) hy_mod hy_cop
    have hα := h α
    have h1 : α (b m n r ^ (mulOrderMod m r * s) * a m n r ^ 0) =
        b m n r ^ (mulOrderMod m r * s) * a m n r ^ 0 := by
      simpa only [pow_zero, mul_one] using hα
    rw [show α = mkMulAut m n r (1 % m) 0 y hm hn hmr hrn (coprime_one_mod m) hy_mod hy_cop
        from rfl,
      mkMulAut_b_pow_mul_a_pow, mul_zero, zero_mul, add_zero] at h1
    have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn).mp h1).1
    have hzd :
        (n : ℤ) ∣ ((y * (mulOrderMod m r * s) : ℕ) : ℤ) - ((mulOrderMod m r * s : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp (by exact_mod_cast hmod.symm)
    have hid : ((y * (mulOrderMod m r * s) : ℕ) : ℤ) - ((mulOrderMod m r * s : ℕ) : ℤ) =
        (mulOrderMod m r : ℤ) * (s : ℤ) * ((y : ℤ) - 1) := by push_cast; ring
    rwa [hid] at hzd
  · intro h α
    obtain ⟨⟨x₁, x₂, y⟩, ⟨-, -, -, hy_lt, hy_mod, hy_cop, hform⟩, -⟩ :=
      existsUnique_mulAut_params hm hn hmr hrn α
    have h1 := hform (mulOrderMod m r * s) 0
    simp only [mul_zero, zero_add] at h1
    have hm_dvd : a m n r ^ (x₂ * geomSum r (mulOrderMod m r * s)) = 1 :=
      (a_pow_eq_of_modEq (Nat.modEq_zero_iff_dvd.mpr
        (dvd_mul_of_dvd_right (dvd_geomSum_mul_of_mulOrderMod_dvd hmr s) x₂))).trans (pow_zero _)
    have hmod_n : y * (mulOrderMod m r * s) ≡ mulOrderMod m r * s [MOD n] := by
      have hid : ((y * (mulOrderMod m r * s) : ℕ) : ℤ) - ((mulOrderMod m r * s : ℕ) : ℤ) =
          (mulOrderMod m r : ℤ) * (s : ℤ) * ((y : ℤ) - 1) := by push_cast; ring
      have hzd : (n : ℤ) ∣ ((y * (mulOrderMod m r * s) : ℕ) : ℤ) -
          ((mulOrderMod m r * s : ℕ) : ℤ) := by rw [hid]; exact h y hy_lt hy_mod hy_cop
      exact_mod_cast (Int.modEq_iff_dvd.mpr hzd).symm
    simpa only [pow_zero, mul_one, hm_dvd, b_pow_eq_of_modEq hmod_n] using h1

/-- Step-divisibility criterion: $b^{o_m(r) s} \in L(\mathrm{ZM}(m, n, r))$ if and only if
`ZMGroup.absCenterStep m n r ∣ s`. -/
theorem b_pow_mul_mem_absoluteCenter_iff {m n r s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    b m n r ^ (mulOrderMod m r * s) ∈ Subgroup.absoluteCenter (ZMGroup m n r) ↔
      absCenterStep m n r ∣ s := by
  have hd : 0 < mulOrderMod m r := mulOrderMod_pos hm (coprime_of_pow_modEq_one hn hrn)
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  rw [b_pow_mul_mem_absoluteCenter_iff_forall hm hn hmr hrn,
    forall_modEq_one_coprime_dvd_iff_lcm_two_dvd hn hd hdn, absCenterStep_def,
    div_gcd_dvd_iff_dvd_mul hn, Nat.modEq_zero_iff_dvd]

/-- Sharp general generator of the absolute center of `ZMGroup m n r`:
$L(\mathrm{ZM}(m, n, r)) = \langle b^{o_m(r) \cdot \mathrm{absCenterStep}(m, n, r)} \rangle$. -/
theorem absoluteCenter_eq_zpowers_b_pow {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Subgroup.absoluteCenter (ZMGroup m n r) =
      Subgroup.zpowers (b m n r ^ (mulOrderMod m r * absCenterStep m n r)) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr
    ((b_pow_mul_mem_absoluteCenter_iff hm hn hmr hrn).mpr dvd_rfl))
  have hg_cent : g ∈ Subgroup.zpowers (b m n r ^ mulOrderMod m r) := by
    rw [← center_eq_zpowers_b_pow hm hn hmr hrn]
    exact Subgroup.absoluteCenter_le_center _ hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_cent
  let s : ℕ := (k % (n : ℤ)).toNat
  have hn_pos_int : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hpow_eq : (b m n r ^ mulOrderMod m r) ^ k = b m n r ^ (mulOrderMod m r * s) := by
    have hbn : (b m n r ^ mulOrderMod m r) ^ n = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, b_pow_n, one_pow]
    have hk_mod : (b m n r ^ mulOrderMod m r) ^ k =
        (b m n r ^ mulOrderMod m r) ^ (k % (n : ℤ)) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k n]
      rw [zpow_add, zpow_mul, zpow_natCast, hbn, one_zpow, mul_one]
    rw [hk_mod, ← Int.toNat_of_nonneg (Int.emod_nonneg k hn_pos_int.ne'), zpow_natCast, pow_mul]
  rw [hpow_eq] at hg ⊢
  obtain ⟨q, hq⟩ := (b_pow_mul_mem_absoluteCenter_iff hm hn hmr hrn).mp hg
  rw [hq, ← mul_assoc, pow_mul (b m n r) (mulOrderMod m r * absCenterStep m n r) q]
  exact (Subgroup.zpowers (b m n r ^ (mulOrderMod m r * absCenterStep m n r))).pow_mem
    (Subgroup.mem_zpowers _) q

/-- Sharp general cardinality of the absolute center:
$|L(\mathrm{ZM}(m, n, r))| = \frac{n}{\gcd(o_m(r) \cdot \mathrm{absCenterStep}(m, n, r),\, n)}$. -/
theorem natCard_absoluteCenter {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup m n r)) =
      n / (mulOrderMod m r * absCenterStep m n r).gcd n := by
  have : Finite (ZMGroup m n r) := finite hm hn hrn
  rw [absoluteCenter_eq_zpowers_b_pow hm hn hmr hrn, Nat.card_zpowers, orderOf_pow,
    orderOf_b hn hrn, Nat.gcd_comm]

/-- Nested-quotient cardinality formula:
$|L(\mathrm{ZM}(m, n, r))| =
\frac{n / o_m(r)}{\gcd(\mathrm{absCenterStep}(m, n, r),\, n / o_m(r))}$. -/
theorem natCard_absoluteCenter_eq_div_div {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup m n r)) =
      (n / mulOrderMod m r) / (absCenterStep m n r).gcd (n / mulOrderMod m r) := by
  have hdn : mulOrderMod m r ∣ n := mulOrderMod_dvd_of_pow_modEq_one hrn
  rw [natCard_absoluteCenter hm hn hmr hrn]
  conv_lhs => rhs; rhs; rw [← Nat.mul_div_cancel' hdn]
  rw [Nat.gcd_mul_left, ← Nat.div_div_eq_div_mul]

/-- The absolute center of `ZMGroup m n r` is cyclic. -/
theorem isCyclic_absoluteCenter {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    IsCyclic ↥(Subgroup.absoluteCenter (ZMGroup m n r)) := by
  rw [absoluteCenter_eq_zpowers_b_pow hm hn hmr hrn]; infer_instance

/-- When $2 \mid n \to 2 \mid o_m(r)$, `ZMGroup.absCenterStep m n r` coincides with
`ZMGroup.sqModStep m n r`. -/
theorem absCenterStep_eq_sqModStep_of_two_dvd {m n r : ℕ} (h2 : 2 ∣ n → 2 ∣ mulOrderMod m r) :
    absCenterStep m n r = sqModStep m n r := by
  rw [absCenterStep_def, sqModStep_def]
  by_cases h2d : 2 ∣ mulOrderMod m r
  · rw [Nat.lcm_eq_left (h2d.trans (dvd_pow_self _ two_ne_zero))]
  · have h2n : ¬ 2 ∣ n := fun hn2 ↦ h2d (h2 hn2)
    have hcop2 : (mulOrderMod m r ^ 2).Coprime 2 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2d).symm.pow_left 2
    have hn2_cop : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2n).symm
    rw [hcop2.lcm_eq_mul, Nat.gcd_comm n _, hn2_cop.symm.gcd_mul_right_cancel, Nat.gcd_comm]

/-- Specialization of `ZMGroup.absoluteCenter_eq_zpowers_b_pow` when $2 \mid n \to 2 \mid o_m(r)$:
$L(\mathrm{ZM}(m, n, r)) = \langle b^{o_m(r) \cdot \mathrm{sqModStep}(m, n, r)} \rangle$. -/
theorem absoluteCenter_eq_zpowers_b_pow_of_two_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (h2 : 2 ∣ n → 2 ∣ mulOrderMod m r) :
    Subgroup.absoluteCenter (ZMGroup m n r) =
      Subgroup.zpowers (b m n r ^ (mulOrderMod m r * sqModStep m n r)) := by
  rw [absoluteCenter_eq_zpowers_b_pow hm hn hmr hrn, absCenterStep_eq_sqModStep_of_two_dvd h2]

/-- Specialization of `ZMGroup.natCard_absoluteCenter` when $2 \mid n \to 2 \mid o_m(r)$. -/
theorem natCard_absoluteCenter_of_two_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (h2 : 2 ∣ n → 2 ∣ mulOrderMod m r) :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup m n r)) =
      n / (mulOrderMod m r * sqModStep m n r).gcd n := by
  rw [natCard_absoluteCenter hm hn hmr hrn, absCenterStep_eq_sqModStep_of_two_dvd h2]

/-- Specialization of `ZMGroup.natCard_absoluteCenter_eq_div_div` when
$2 \mid n \to 2 \mid o_m(r)$. -/
theorem natCard_absoluteCenter_eq_div_div_of_two_dvd {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m])
    (h2 : 2 ∣ n → 2 ∣ mulOrderMod m r) :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup m n r)) =
      (n / mulOrderMod m r) / (sqModStep m n r).gcd (n / mulOrderMod m r) := by
  rw [natCard_absoluteCenter_eq_div_div hm hn hmr hrn, absCenterStep_eq_sqModStep_of_two_dvd h2]

/-! ### 5. Concrete Examples and Sharpness Witnesses -/

/-- For `ZMGroup 5 16 2`, $o_5(2) = 4$. -/
theorem mulOrderMod_five_two : mulOrderMod 5 2 = 4 :=
  mulOrderMod_eq_of_forall_lt (by decide) (by decide) fun k hk0 hk4 ↦ by interval_cases k <;> decide

/-- For `ZMGroup 5 16 2`, `ZMGroup.sqModStep 5 16 2 = 1`. -/
theorem sqModStep_five_sixteen_two : sqModStep 5 16 2 = 1 := by
  rw [sqModStep_def, mulOrderMod_five_two]; decide

/-- `Subgroup.absoluteCenter (ZMGroup 5 16 2) = Subgroup.center (ZMGroup 5 16 2)`. -/
theorem absoluteCenter_eq_center_five_sixteen_two :
    Subgroup.absoluteCenter (ZMGroup 5 16 2) = Subgroup.center (ZMGroup 5 16 2) := by
  have hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1) := ⟨0, 1, by norm_num⟩
  have hrn : 2 ^ 16 ≡ 1 [MOD 5] := by decide
  have h2 : 2 ∣ 16 → 2 ∣ mulOrderMod 5 2 := fun _ ↦ by rw [mulOrderMod_five_two]; decide
  rw [absoluteCenter_eq_zpowers_b_pow_of_two_dvd (by decide) (by decide) hmr hrn h2,
    center_eq_zpowers_b_pow (by decide) (by decide) hmr hrn, sqModStep_five_sixteen_two, mul_one]

/-- `Subgroup.absoluteCenter (ZMGroup 5 16 2)` is isomorphic to `Multiplicative (ZMod 4)`. -/
theorem nonempty_absoluteCenter_mulEquiv_five_sixteen_two :
    Nonempty (↥(Subgroup.absoluteCenter (ZMGroup 5 16 2)) ≃* Multiplicative (ZMod 4)) := by
  have hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1) := ⟨0, 1, by norm_num⟩
  have hrn : 2 ^ 16 ≡ 1 [MOD 5] := by decide
  have : IsCyclic ↥(Subgroup.absoluteCenter (ZMGroup 5 16 2)) :=
    isCyclic_absoluteCenter (by decide) (by decide) hmr hrn
  have hcard : Nat.card ↥(Subgroup.absoluteCenter (ZMGroup 5 16 2)) =
      Nat.card (Multiplicative (ZMod 4)) := by
    rw [absoluteCenter_eq_center_five_sixteen_two, natCard_center (by decide) (by decide) hmr hrn,
      mulOrderMod_five_two, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- `ZMGroup 5 48 2` satisfies all standing Z-group and ZM-triple assumptions. -/
theorem isZGroup_five_fortyEight_two : IsZGroup (ZMGroup 5 48 2) :=
  isZGroup (by decide) (by decide) (by decide) (by decide)

/-- $| \mathrm{ZM}(5, 48, 2) | = 240$. -/
theorem natCard_five_fortyEight_two : Nat.card (ZMGroup 5 48 2) = 240 :=
  natCard 5 48 2 (by decide) (by decide)

/-- For `ZMGroup 5 48 2`, `ZMGroup.sqModStep 5 48 2 = 3`. -/
theorem sqModStep_five_fortyEight_two : sqModStep 5 48 2 = 3 := by
  rw [sqModStep_def, mulOrderMod_five_two]; decide

/-- `Subgroup.absoluteCenter (ZMGroup 5 48 2)` is isomorphic to `Multiplicative (ZMod 4)`. -/
theorem nonempty_absoluteCenter_mulEquiv_five_fortyEight_two :
    Nonempty (↥(Subgroup.absoluteCenter (ZMGroup 5 48 2)) ≃* Multiplicative (ZMod 4)) := by
  have hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1) := ⟨0, 1, by norm_num⟩
  have hrn : 2 ^ 48 ≡ 1 [MOD 5] := by decide
  have h2 : 2 ∣ 48 → 2 ∣ mulOrderMod 5 2 := fun _ ↦ by rw [mulOrderMod_five_two]; decide
  have : IsCyclic ↥(Subgroup.absoluteCenter (ZMGroup 5 48 2)) :=
    isCyclic_absoluteCenter (by decide) (by decide) hmr hrn
  have hcard : Nat.card ↥(Subgroup.absoluteCenter (ZMGroup 5 48 2)) =
      Nat.card (Multiplicative (ZMod 4)) := by
    rw [natCard_absoluteCenter_of_two_dvd (by decide) (by decide) hmr hrn h2,
      mulOrderMod_five_two, sqModStep_five_fortyEight_two,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- `Subgroup.center (ZMGroup 5 48 2)` is isomorphic to `Multiplicative (ZMod 12)`. -/
theorem nonempty_center_mulEquiv_five_fortyEight_two :
    Nonempty (↥(Subgroup.center (ZMGroup 5 48 2)) ≃* Multiplicative (ZMod 12)) := by
  have hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1) := ⟨0, 1, by norm_num⟩
  have hrn : 2 ^ 48 ≡ 1 [MOD 5] := by decide
  have : IsCyclic ↥(Subgroup.center (ZMGroup 5 48 2)) := by
    rw [center_eq_zpowers_b_pow (by decide) (by decide) hmr hrn]; infer_instance
  have hcard : Nat.card ↥(Subgroup.center (ZMGroup 5 48 2)) =
      Nat.card (Multiplicative (ZMod 12)) := by
    rw [natCard_center (by decide) (by decide) hmr hrn, mulOrderMod_five_two,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- Strict inclusion `Subgroup.absoluteCenter (ZMGroup 5 48 2) < Subgroup.center (ZMGroup 5 48 2)`.
-/
theorem absoluteCenter_lt_center_five_fortyEight_two :
    Subgroup.absoluteCenter (ZMGroup 5 48 2) < Subgroup.center (ZMGroup 5 48 2) := by
  refine lt_of_le_of_ne (Subgroup.absoluteCenter_le_center _) fun heq ↦ ?_
  obtain ⟨eL⟩ := nonempty_absoluteCenter_mulEquiv_five_fortyEight_two
  obtain ⟨eZ⟩ := nonempty_center_mulEquiv_five_fortyEight_two
  have hL : Nat.card ↥(Subgroup.absoluteCenter (ZMGroup 5 48 2)) = 4 := by
    rw [Nat.card_congr eL.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hZ : Nat.card ↥(Subgroup.center (ZMGroup 5 48 2)) = 12 := by
    rw [Nat.card_congr eZ.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [heq, hZ] at hL; omega

/-- Direct-product decomposition `ZMGroup 5 48 2 ≃* Multiplicative (ZMod 3) × ZMGroup 5 16 2`. -/
theorem nonempty_mulEquiv_prod_five_fortyEight_two :
    Nonempty (ZMGroup 5 48 2 ≃* Multiplicative (ZMod 3) × ZMGroup 5 16 2) := by
  let φ : ZMGroup 5 48 2 →* Multiplicative (ZMod 3) × ZMGroup 5 16 2 :=
    lift 5 48 2 (1, a 5 16 2) (Multiplicative.ofAdd 1, b 5 16 2)
      (Prod.ext (one_pow 5) (a_pow_m 5 16 2))
      (Prod.ext (Multiplicative.toAdd.injective (by
          change ((48 : ℕ) • (1 : ZMod 3)) = 0; decide))
        (by change b 5 16 2 ^ (16 * 3) = 1; rw [pow_mul, b_pow_n, one_pow]))
      (Prod.ext (by simp) (b_inv_mul_a_mul_b 5 16 2))
  have hsurj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    rintro ⟨x, y⟩ -
    have hx_in : (x, (1 : ZMGroup 5 16 2)) ∈ φ.range := by
      have hgen : (Multiplicative.ofAdd (1 : ZMod 3), (1 : ZMGroup 5 16 2)) ∈ φ.range := by
        refine ⟨b 5 48 2 ^ 16, ?_⟩
        rw [map_pow, lift_b]
        exact Prod.ext (Multiplicative.toAdd.injective (by
            change ((16 : ℕ) • (1 : ZMod 3)) = 1; decide))
          (b_pow_n 5 16 2)
      simpa [← ofAdd_nsmul, ZMod.natCast_zmod_val] using φ.range.pow_mem hgen x.toAdd.val
    have hy_in : ((1 : Multiplicative (ZMod 3)), y) ∈ φ.range := by
      have h1 : (1, a 5 16 2) ∈ φ.range := ⟨a 5 48 2, lift_a _ _ _ _ _ _ _ _⟩
      have h2 : (1, b 5 16 2) ∈ φ.range := by
        refine ⟨b 5 48 2 ^ 33, ?_⟩
        rw [map_pow, lift_b]
        refine Prod.ext (Multiplicative.toAdd.injective (by
            change ((33 : ℕ) • (1 : ZMod 3)) = 0; decide)) ?_
        change b 5 16 2 ^ (16 * 2 + 1) = b 5 16 2
        rw [pow_add, pow_mul, b_pow_n, one_pow, one_mul, pow_one]
      have hsub : (⊤ : Subgroup (ZMGroup 5 16 2)) ≤
          φ.range.comap (MonoidHom.inr (Multiplicative (ZMod 3)) (ZMGroup 5 16 2)) := by
        rw [← closure_a_b, Subgroup.closure_le]; rintro z (rfl | rfl); exacts [h1, h2]
      exact hsub (Subgroup.mem_top y)
    simpa using φ.range.mul_mem hx_in hy_in
  have : Finite (ZMGroup 5 48 2) := finite (by decide) (by decide) (by decide : 2 ^ 48 ≡ 1 [MOD 5])
  have : Finite (ZMGroup 5 16 2) := finite (by decide) (by decide) (by decide : 2 ^ 16 ≡ 1 [MOD 5])
  have hcard : Nat.card (ZMGroup 5 48 2) =
      Nat.card (Multiplicative (ZMod 3) × ZMGroup 5 16 2) := by
    rw [natCard_five_fortyEight_two, Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_zmod, natCard 5 16 2 (by decide) (by decide)]
  classical
  let _ := Fintype.ofFinite (ZMGroup 5 48 2)
  let _ := Fintype.ofFinite (Multiplicative (ZMod 3) × ZMGroup 5 16 2)
  exact ⟨MulEquiv.ofBijective φ
    ((Fintype.bijective_iff_surjective_and_card φ).mpr
      ⟨hsurj, by simpa only [Nat.card_eq_fintype_card] using hcard⟩)⟩

/-- Sharpness witness for the omitted coprimality condition $\gcd(y, n) = 1$: on
`ZMGroup 5 48 2`, the triple $(x_1, x_2, y) = (1, 0, 9)$ satisfies all unguarded conditions
($1 < 5$, $0 < 5$, $\gcd(1, 5) = 1$, $9 < 48$, $9 \equiv 1 \pmod{o_5(2)}$), yet
`endHom 5 48 2 1 0 9` kills $b^{16} \ne 1$ and is not bijective. -/
theorem not_bijective_endHom_five_fortyEight_two :
    (1 < 5 ∧ 0 < 5 ∧ Nat.Coprime 1 5 ∧ 9 < 48 ∧ 9 ≡ 1 [MOD mulOrderMod 5 2]) ∧
      ∀ (hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1)) (hrn : 2 ^ 48 ≡ 1 [MOD 5])
        (hry : 2 ^ 9 ≡ 2 [MOD 5]),
        ¬ Function.Bijective (endHom 5 48 2 1 0 9 hmr hrn hry) ∧
          endHom 5 48 2 1 0 9 hmr hrn hry (b 5 48 2 ^ 16) = 1 ∧ b 5 48 2 ^ 16 ≠ 1 := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by rw [mulOrderMod_five_two]; decide⟩,
    fun hmr hrn hry ↦ ?_⟩
  have hb16_ne : b 5 48 2 ^ 16 ≠ 1 := fun h1 ↦ by
    have hmod := ((b_pow_mul_a_pow_eq_iff (by decide) hrn (u₁ := 16) (v₁ := 0) (u₂ := 0)
      (v₂ := 0)).mp (by simpa using h1)).1
    revert hmod; decide
  have hkill : endHom 5 48 2 1 0 9 hmr hrn hry (b 5 48 2 ^ 16) = 1 := by
    rw [map_pow, endHom_b, pow_zero, mul_one, ← pow_mul, show 9 * 16 = 48 * 3 by decide,
      pow_mul, b_pow_n, one_pow]
  exact ⟨fun hbij ↦ hb16_ne (hbij.1 (hkill.trans (map_one _).symm)), hkill, hb16_ne⟩

/-- On `ZMGroup 5 48 2`, $|\mathrm{Aut}| = 160 \ne 240$. -/
theorem natCard_mulAut_five_fortyEight_two :
    Nat.card (MulAut (ZMGroup 5 48 2)) = 160 ∧
      Nat.card (MulAut (ZMGroup 5 48 2)) ≠ 5 * Nat.totient 5 * (48 / mulOrderMod 5 2) := by
  have h1 : Nat.card (MulAut (ZMGroup 5 48 2)) = 160 := by
    rw [natCard_mulAut (by decide) (by decide) ⟨0, 1, by norm_num⟩ (by decide),
      mulOrderMod_five_two]; decide
  exact ⟨h1, by rw [h1, mulOrderMod_five_two]; decide⟩

/-- On `ZMGroup 5 48 2`, $|\mathrm{Out}| = 8 \ne 12$. -/
theorem natCard_outAut_five_fortyEight_two :
    Nat.card (MulAut.OutAut (ZMGroup 5 48 2)) = 8 ∧
      Nat.card (MulAut.OutAut (ZMGroup 5 48 2)) ≠ Nat.totient 5 * 48 / mulOrderMod 5 2 ^ 2 := by
  have h1 : Nat.card (MulAut.OutAut (ZMGroup 5 48 2)) = 8 := by
    rw [natCard_outAut (by decide) (by decide) ⟨0, 1, by norm_num⟩ (by decide),
      mulOrderMod_five_two]; decide
  exact ⟨h1, by rw [h1, mulOrderMod_five_two]; decide⟩

/-- On `ZMGroup 5 48 2`, $|\mathrm{Aut}_{\mathrm{C}}| = 8 \ne 12$. -/
theorem natCard_centralAut_five_fortyEight_two :
    Nat.card ↥(MulAut.centralAut (ZMGroup 5 48 2)) = 8 ∧
      Nat.card ↥(MulAut.centralAut (ZMGroup 5 48 2)) ≠ 48 / mulOrderMod 5 2 := by
  have h1 : Nat.card ↥(MulAut.centralAut (ZMGroup 5 48 2)) = 8 := by
    rw [natCard_centralAut (by decide) (by decide) ⟨0, 1, by norm_num⟩ (by decide),
      mulOrderMod_five_two]; decide
  exact ⟨h1, by rw [h1, mulOrderMod_five_two]; decide⟩

/-- `ZMGroup 7 6 2` satisfies all standing Z-group and ZM-triple assumptions. -/
theorem isZGroup_seven_six_two : IsZGroup (ZMGroup 7 6 2) :=
  isZGroup (by decide) (by decide) (by decide) (by decide)

/-- For `ZMGroup 7 6 2`, $o_7(2) = 3$. -/
theorem mulOrderMod_seven_two : mulOrderMod 7 2 = 3 :=
  mulOrderMod_eq_of_forall_lt (by decide) (by decide) fun k hk0 hk3 ↦ by interval_cases k <;> decide

/-- For `ZMGroup 7 6 2`, `ZMGroup.sqModStep 7 6 2 = 2`. -/
theorem sqModStep_seven_six_two : sqModStep 7 6 2 = 2 := by
  rw [sqModStep_def, mulOrderMod_seven_two]; decide

/-- For `ZMGroup 7 6 2`, `ZMGroup.absCenterStep 7 6 2 = 1`. -/
theorem absCenterStep_seven_six_two : absCenterStep 7 6 2 = 1 := by
  rw [absCenterStep_def, mulOrderMod_seven_two]; decide

/-- On `ZMGroup 7 6 2`, $|L(\mathrm{ZM}(7, 6, 2))| = 2$. -/
theorem natCard_absoluteCenter_seven_six_two :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup 7 6 2)) = 2 := by
  rw [natCard_absoluteCenter (by decide) (by decide) ⟨0, 1, by norm_num⟩ (by decide),
    mulOrderMod_seven_two, absCenterStep_seven_six_two]; decide

/-- On `ZMGroup 7 6 2`, the unguarded `sqModStep` cardinality expression evaluates to `1`. -/
theorem sqModStep_formula_seven_six_two :
    6 / (mulOrderMod 7 2 * sqModStep 7 6 2).gcd 6 = 1 := by
  rw [mulOrderMod_seven_two, sqModStep_seven_six_two]; decide

/-- On `ZMGroup 7 6 2`, the absolute center differs from
$\langle b^{o_7(2) \cdot e_{\mathrm{sq}}} \rangle$. -/
theorem absoluteCenter_ne_zpowers_sqModStep_seven_six_two :
    Subgroup.absoluteCenter (ZMGroup 7 6 2) ≠
      Subgroup.zpowers (b 7 6 2 ^ (mulOrderMod 7 2 * sqModStep 7 6 2)) := by
  intro heq
  have h1 := natCard_absoluteCenter_seven_six_two
  rw [heq, mulOrderMod_seven_two, sqModStep_seven_six_two, show 3 * 2 = 6 by decide, b_pow_n,
    Subgroup.zpowers_one_eq_bot, Subgroup.card_bot] at h1
  omega

/-- On `ZMGroup 7 6 2`, $|L(\mathrm{ZM}(7, 6, 2))| = 2 \ne 1$. -/
theorem natCard_absoluteCenter_ne_sqModStep_seven_six_two :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup 7 6 2)) ≠
      6 / (mulOrderMod 7 2 * sqModStep 7 6 2).gcd 6 := by
  rw [natCard_absoluteCenter_seven_six_two, sqModStep_formula_seven_six_two]; decide

end ZMGroup

end Papers.arxiv_2310_12372
