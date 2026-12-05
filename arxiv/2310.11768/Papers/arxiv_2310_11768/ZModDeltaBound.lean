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

public import Papers.arxiv_2310_11768.PrimePowerResidues
public import Papers.arxiv_2310_11768.ZModReduced
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Convert
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Discriminant-Zero Upper Bounds over $\mathbb{Z}_{p^m}$

This module formalizes Theorem  and the exact count $\Delta^0(p^m)$ of
reduced Weierstrass curves with vanishing discriminant over $\mathbb{Z}_{p^m}$ ($p > 3$ prime,
$m \ge 1$), together with both closed-form display expressions in `main-25July.tex:1223-1230`
and all six rows of Table  (`main-25July.tex:1259-1274`).

## Source correspondence (`main-25July.tex`, `arXiv:2310.11768v2`)

- Definitions (`1193`, `1201`): `deltaZeroCount`, `upperBoundReducedCurves`.
- Theorem  (`1195-1205`): `numReducedCurves_zmod_le_sub_deltaZeroCount`,
  `numReducedCurves_le_upperBoundReducedCurves`.
- Equation  (`1209-1216`): `deltaZeroCount_eq_card_cube_add_sq`.
- Display (`1223-1230`): `deltaZeroCount_prime_pow_v2_step1`, `deltaZeroCount_prime_pow_v2`,
  `deltaZeroCount_prime_pow`.
- Table  (`1259-1274`): `deltaZeroCount_five_pow_seven_eq`,
  `deltaZeroCount_seven_pow_seven_eq`, `nsredLB_v2_table`.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve Finset

section Definitions

/-- Number $\Delta^0(n)$ of reduced Weierstrass equations `y^2 = x^3 + a*x + b` over `ZMod n`
whose discriminant $\Delta = -16(4a^3 + 27b^2)$ equals `0`. -/
noncomputable def deltaZeroCount (n : ℕ) : ℕ :=
  Nat.card { p : ZMod n × ZMod n // (shortCurve p.1 p.2).Δ = 0 }

/-- Unfolding formula for `deltaZeroCount`. -/
theorem deltaZeroCount_def (n : ℕ) :
    deltaZeroCount n = Nat.card { p : ZMod n × ZMod n // (shortCurve p.1 p.2).Δ = 0 } := by
  rfl

/-- `Finset.filter` cardinality form of `deltaZeroCount n` when `NeZero n`. -/
theorem deltaZeroCount_eq_card_filter (n : ℕ) [NeZero n] :
    deltaZeroCount n = #{p : ZMod n × ZMod n | (shortCurve p.1 p.2).Δ = 0} := by
  classical
  rw [deltaZeroCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Upper bound $N''_r(\mathbb{Z}_{p^m}) = p^{2m} - \Delta^0(p^m)$ on $N_r(\mathbb{Z}_{p^m})$. -/
noncomputable def upperBoundReducedCurves (p m : ℕ) : ℕ :=
  p ^ (2 * m) - deltaZeroCount (p ^ m)

/-- Unfolding formula for `upperBoundReducedCurves`. -/
theorem upperBoundReducedCurves_def (p m : ℕ) :
    upperBoundReducedCurves p m = p ^ (2 * m) - deltaZeroCount (p ^ m) := by
  rfl

end Definitions

section UpperBound

/-- For every `n > 1`, `numReducedCurves (ZMod n) ≤ n ^ 2 - deltaZeroCount n`, since any unit
discriminant in a nontrivial ring is nonzero. -/
theorem numReducedCurves_zmod_le_sub_deltaZeroCount {n : ℕ} (hn : 1 < n) :
    numReducedCurves (ZMod n) ≤ n ^ 2 - deltaZeroCount n := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let e : { q : ZMod n × ZMod n // (shortCurve q.1 q.2).IsElliptic } ⊕
      { q : ZMod n × ZMod n // (shortCurve q.1 q.2).Δ = 0 } ↪ ZMod n × ZMod n :=
    { toFun := Sum.elim Subtype.val Subtype.val
      inj' := by
        rintro (⟨q₁, hq₁⟩ | ⟨q₁, hq₁⟩) (⟨q₂, hq₂⟩ | ⟨q₂, hq₂⟩) h
        · exact congrArg Sum.inl (Subtype.ext h)
        · change q₁ = q₂ at h
          exact absurd (h ▸ hq₂) ((WeierstrassCurve.isElliptic_iff _).mp hq₁).ne_zero
        · change q₁ = q₂ at h
          exact absurd (h.symm ▸ hq₁) ((WeierstrassCurve.isElliptic_iff _).mp hq₂).ne_zero
        · exact congrArg Sum.inr (Subtype.ext h) }
  have hle : numReducedCurves (ZMod n) + deltaZeroCount n ≤ n ^ 2 := by
    rw [numReducedCurves_eq_card_pairs, deltaZeroCount_def, ← Nat.card_sum]
    calc
      Nat.card ({ q : ZMod n × ZMod n // (shortCurve q.1 q.2).IsElliptic } ⊕
          { q : ZMod n × ZMod n // (shortCurve q.1 q.2).Δ = 0 })
        ≤ Nat.card (ZMod n × ZMod n) := Nat.card_le_card_of_injective e e.injective
      _ = n ^ 2 := by rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, sq]
  exact Nat.le_sub_of_add_le hle

/-- Discriminant-zero upper bound on reduced elliptic curves over `ZMod (p ^ m)`:
for every prime `p` and `1 ≤ m`, `numReducedCurves (ZMod (p ^ m)) ≤ upperBoundReducedCurves p m`. -/
theorem numReducedCurves_le_upperBoundReducedCurves {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    numReducedCurves (ZMod (p ^ m)) ≤ upperBoundReducedCurves p m := by
  have hlt : 1 < p ^ m := one_lt_pow₀ hp.one_lt (by omega)
  rw [upperBoundReducedCurves_def, show p ^ (2 * m) = (p ^ m) ^ 2 by rw [← pow_mul, mul_comm]]
  exact numReducedCurves_zmod_le_sub_deltaZeroCount hlt

end UpperBound

section CubeAddSqReduction

private lemma coprime_six_of_prime_gt_three' {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    Nat.Coprime p 6 :=
  (show (6 : ℕ) = 2 * 3 by rfl) ▸
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))).mul_right
      (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) hp3))

private lemma delta_shortCurve_eq {R : Type*} [CommRing R] (a b : R) :
    (shortCurve a b).Δ = -16 * (4 * a ^ 3 + 27 * b ^ 2) := by
  rw [Δ_of_isShortNF, shortCurve_a₄, shortCurve_a₆]

/-- Over `ZMod n` with `Nat.Coprime n 6`, `deltaZeroCount n` equals the number of pairs
`(s₁, s₂) ∈ ZMod n × ZMod n` solving `s₁ ^ 3 + s₂ ^ 2 = 0` via `(a, b) ↦ (3⁻¹ * a, 2⁻¹ * b)`. -/
theorem deltaZeroCount_eq_card_cube_add_sq {n : ℕ} (hn : Nat.Coprime n 6) :
    deltaZeroCount n = Nat.card { x : ZMod n × ZMod n // x.1 ^ 3 + x.2 ^ 2 = 0 } := by
  have h2u : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (hn.coprime_dvd_right (by decide)).symm
  have h3u : IsUnit (3 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 3 n).mpr (hn.coprime_dvd_right (by decide)).symm
  have h16u : IsUnit (-16 : ZMod n) := by
    rw [show (-16 : ZMod n) = -(2 ^ 4) by norm_num]
    exact (h2u.pow 4).neg
  let u2 := h2u.unit
  let u3 := h3u.unit
  have hu2 : (u2 : ZMod n) = 2 := IsUnit.unit_spec h2u
  have hu3 : (u3 : ZMod n) = 3 := IsUnit.unit_spec h3u
  have h108u : IsUnit (108 : ZMod n) := by
    rw [show (108 : ZMod n) = 2 ^ 2 * 3 ^ 3 by norm_num]
    exact (h2u.pow 2).mul (h3u.pow 3)
  let e : { q : ZMod n × ZMod n // (shortCurve q.1 q.2).Δ = 0 } ≃
      { x : ZMod n × ZMod n // x.1 ^ 3 + x.2 ^ 2 = 0 } :=
    { toFun := fun q => ⟨((u3⁻¹ : (ZMod n)ˣ) * q.1.1, (u2⁻¹ : (ZMod n)ˣ) * q.1.2), by
        have hq := q.2
        rw [delta_shortCurve_eq, h16u.mul_right_eq_zero] at hq
        rw [← h108u.mul_right_eq_zero]
        dsimp only
        calc
          108 * ((((u3⁻¹ : (ZMod n)ˣ) : ZMod n) * q.1.1) ^ 3 +
              (((u2⁻¹ : (ZMod n)ˣ) : ZMod n) * q.1.2) ^ 2)
            = 4 * ((u3 : ZMod n) * ((u3⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 3 * q.1.1 ^ 3 +
                27 * ((u2 : ZMod n) * ((u2⁻¹ : (ZMod n)ˣ) : ZMod n)) ^ 2 * q.1.2 ^ 2 := by
              rw [hu2, hu3]; ring
          _ = 4 * q.1.1 ^ 3 + 27 * q.1.2 ^ 2 := by simp
          _ = 0 := hq⟩
      invFun := fun x => ⟨(3 * x.1.1, 2 * x.1.2), by
        rw [delta_shortCurve_eq, h16u.mul_right_eq_zero]
        dsimp only
        calc
          4 * (3 * x.1.1) ^ 3 + 27 * (2 * x.1.2) ^ 2
            = 108 * (x.1.1 ^ 3 + x.1.2 ^ 2) := by ring
          _ = 0 := by rw [x.2, mul_zero]⟩
      left_inv := fun q => Subtype.ext (Prod.ext
        (by dsimp only; rw [← hu3, ← mul_assoc, Units.mul_inv, one_mul])
        (by dsimp only; rw [← hu2, ← mul_assoc, Units.mul_inv, one_mul]))
      right_inv := fun x => Subtype.ext (Prod.ext
        (by dsimp only; rw [← hu3, ← mul_assoc, Units.inv_mul, one_mul])
        (by dsimp only; rw [← hu2, ← mul_assoc, Units.inv_mul, one_mul])) }
  rw [deltaZeroCount_def, Nat.card_congr e]

end CubeAddSqReduction

section ExactFormula

private def unitCubeAddSqEquiv (R : Type*) [CommRing R] :
    { q : Rˣ × Rˣ // (q.1 : R) ^ 3 + (q.2 : R) ^ 2 = 0 } ≃ Rˣ where
  toFun q := -q.1.2 * q.1.1⁻¹
  invFun w := ⟨(-w ^ 2, w ^ 3), by simp; ring⟩
  left_inv q := by
    have hb : (q.1.2 : R) ^ 2 = -((q.1.1 : R) ^ 3) := eq_neg_of_add_eq_zero_right q.2
    refine Subtype.ext (Prod.ext (Units.ext ?_) (Units.ext ?_))
    · calc
        ((-(-q.1.2 * q.1.1⁻¹) ^ 2 : Rˣ) : R)
          = -(((q.1.2 : R) * ((q.1.1⁻¹ : Rˣ) : R)) ^ 2) := by simp
        _ = -(((q.1.2 : R) ^ 2) * ((q.1.1⁻¹ : Rˣ) : R) ^ 2) := by rw [mul_pow]
        _ = (q.1.1 : R) * ((q.1.1 : R) * ((q.1.1⁻¹ : Rˣ) : R)) ^ 2 := by rw [hb]; ring
        _ = (q.1.1 : R) := by simp
    · calc
        (((-q.1.2 * q.1.1⁻¹) ^ 3 : Rˣ) : R)
          = -(q.1.2 : R) * (q.1.2 : R) ^ 2 * ((q.1.1⁻¹ : Rˣ) : R) ^ 3 := by simp; ring
        _ = (q.1.2 : R) * ((q.1.1 : R) * ((q.1.1⁻¹ : Rˣ) : R)) ^ 3 := by rw [hb]; ring
        _ = (q.1.2 : R) := by simp
  right_inv w := Units.ext <| by
    have hmul : (-w ^ 2 : Rˣ) * -(w⁻¹ ^ 2) = 1 := Units.ext <| by
      rw [Units.val_mul, Units.val_neg, Units.val_neg, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, neg_mul_neg, ← mul_pow, Units.mul_inv, one_pow,
        Units.val_one]
    have hinv : (-w ^ 2 : Rˣ)⁻¹ = -(w⁻¹ ^ 2) := (inv_eq_of_mul_eq_one_right hmul).symm
    calc
      ((-w ^ 3 * (-w ^ 2)⁻¹ : Rˣ) : R)
        = -(w ^ 3 : Rˣ).val * ((-w ^ 2 : Rˣ)⁻¹ : Rˣ).val := by rw [Units.val_mul, Units.val_neg]
      _ = -(w ^ 3 : Rˣ).val * (-(w⁻¹ ^ 2 : Rˣ) : Rˣ).val := by rw [hinv]
      _ = (w : R) * ((w : R) * ((w⁻¹ : Rˣ) : R)) ^ 2 := by
          rw [Units.val_neg, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]; ring
      _ = (w : R) := by simp

private lemma pow_padicValNat_dvd' (p n : ℕ) : p ^ padicValNat p n ∣ n :=
  ⟨n.divMaxPow p, (Nat.divMaxPow_mul_pow_padicValNat p n).symm.trans (mul_comm _ _)⟩

private lemma padicValNat_lt_of_ne_zero' {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) : padicValNat p u.val < m := by
  have : Fact p.Prime := ⟨hp⟩
  exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt (Nat.le_of_dvd
    (Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)) (pow_padicValNat_dvd' p u.val))
    (ZMod.val_lt u))

private lemma padicValNat_neg_zmod {p m : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)} (hu : u ≠ 0) :
    padicValNat p (-u).val = padicValNat p u.val := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hnu : -u ≠ 0 := neg_ne_zero.mpr hu
  have hlt : padicValNat p u.val < m := padicValNat_lt_of_ne_zero' hp hu
  have hval_sum : u.val + (-u).val = p ^ m := by
    have h0 : (u + (-u)).val = 0 := by simp
    rw [ZMod.val_add] at h0
    have hlt2 : u.val + (-u).val < 2 * p ^ m := by
      have := ZMod.val_lt u; have := ZMod.val_lt (-u); omega
    have hpos1 : 0 < u.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero u).not.mpr hu)
    have hpos2 : 0 < (-u).val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero (-u)).not.mpr hnu)
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
    rcases k with _ | _ | k
    · omega
    · simpa using hk
    · have := Nat.mul_le_mul_left (p ^ m) (show 2 ≤ k + 1 + 1 by omega); omega
  have hdvd : ∀ v, v ≤ m → (p ^ v ∣ (-u).val ↔ p ^ v ∣ u.val) := fun v hvm => by
    have hpm : p ^ v ∣ p ^ m := Nat.pow_dvd_pow p hvm
    exact ⟨fun h => by rw [show u.val = p ^ m - (-u).val by omega]; exact Nat.dvd_sub hpm h,
      fun h => by rw [show (-u).val = p ^ m - u.val by omega]; exact Nat.dvd_sub hpm h⟩
  have h1 : p ^ padicValNat p u.val ∣ (-u).val :=
    (hdvd _ hlt.le).mpr (pow_padicValNat_dvd' p u.val)
  have h2 : ¬ p ^ (padicValNat p u.val + 1) ∣ (-u).val := fun h => by
    rw [hdvd _ hlt, Nat.padicValNat_def] at h
    exact pow_succ_multiplicity_not_dvd ((ZMod.val_eq_zero u).not.mpr hu) h
  rw [multiplicity_dvd_iff_le ((ZMod.val_eq_zero (-u)).not.mpr hnu), ← Nat.padicValNat_def] at h1 h2
  omega

private lemma padicValNat_pow_zmod {p m k : ℕ} (hp : p.Prime) (hk : 0 < k) {x : ZMod (p ^ m)}
    (hxk : x ^ k ≠ 0) : x ≠ 0 ∧ padicValNat p (x ^ k).val = k * padicValNat p x.val := by
  have : Fact p.Prime := ⟨hp⟩
  have hx0 : x ≠ 0 := fun h => hxk (by simp [h, zero_pow hk.ne'])
  have hlt : padicValNat p (x ^ k).val < m := padicValNat_lt_of_ne_zero' hp hxk
  have hmod : x.val ^ k ≡ (x ^ k).val [MOD p ^ (padicValNat p (x ^ k).val + 1)] := by
    refine Nat.ModEq.of_dvd (Nat.pow_dvd_pow p hlt) ?_
    rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp
  have h1 := ((hmod.of_dvd (Nat.pow_dvd_pow p (Nat.le_succ _))).dvd_iff (dvd_refl _)).mpr
    (pow_padicValNat_dvd' p (x ^ k).val)
  have h2 : ¬ p ^ (padicValNat p (x ^ k).val + 1) ∣ x.val ^ k := by
    rw [hmod.dvd_iff (dvd_refl _), Nat.padicValNat_def]
    exact pow_succ_multiplicity_not_dvd ((ZMod.val_eq_zero (x ^ k)).not.mpr hxk)
  rw [multiplicity_dvd_iff_le (pow_ne_zero k ((ZMod.val_eq_zero x).not.mpr hx0)),
    Nat.multiplicity_pow, ← Nat.padicValNat_def] at h1 h2
  exact ⟨hx0, by omega⟩

private lemma pow_ne_zero_of_mul_padicValNat_lt {p m k : ℕ} (hp : p.Prime)
    {x : ZMod (p ^ m)} (hx : x ≠ 0) (hlt : k * padicValNat p x.val < m) : x ^ k ≠ 0 := by
  intro h0
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have hx0 := (ZMod.val_eq_zero x).not.mpr hx
  have hdvd : p ^ m ∣ x.val ^ k := by
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ZMod.natCast_zmod_val]; exact h0
  rw [multiplicity_dvd_iff_le (pow_ne_zero k hx0), Nat.multiplicity_pow, ← Nat.padicValNat_def]
    at hdvd
  omega

private lemma isUnit_div_pow_padicValNat' {p m v : ℕ} (hp : p.Prime) {u : ZMod (p ^ m)}
    (hu : u ≠ 0) (hv : padicValNat p u.val = v) :
    IsUnit ((u.val / p ^ v : ℕ) : ZMod (p ^ (m - v))) := by
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ u.val / p ^ v := fun hd => pow_succ_multiplicity_not_dvd
    ((ZMod.val_eq_zero u).not.mpr hu) (Nat.padicValNat_def (p := p) (n := u.val) ▸ hv ▸
      ((pow_succ p v).symm ▸ (mul_dvd_mul_left _ hd).trans
        (by rw [Nat.mul_div_cancel' (hv ▸ pow_padicValNat_dvd' p u.val)])))
  exact (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _)

private lemma unit_lift_props' {p m v : ℕ} (hp : p.Prime) (hvm : v < m)
    (y : (ZMod (p ^ (m - v)))ˣ) :
    let u : ZMod (p ^ m) := ((p ^ v * (y : ZMod (p ^ (m - v))).val : ℕ) : ZMod (p ^ m))
    u ≠ 0 ∧ u.val = p ^ v * (y : ZMod (p ^ (m - v))).val ∧ padicValNat p u.val = v ∧
      u.val / p ^ v = (y : ZMod (p ^ (m - v))).val := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero (p ^ (m - v)) := ⟨pow_ne_zero (m - v) hp.ne_zero⟩
  have hcop : Nat.Coprime (y : ZMod (p ^ (m - v))).val (p ^ (m - v)) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hndvd : ¬ p ∣ (y : ZMod (p ^ (m - v))).val := fun h =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h (dvd_pow_self p (by omega)))
  have hpos : 0 < (y : ZMod (p ^ (m - v))).val :=
    Nat.pos_of_ne_zero fun h => hndvd (h ▸ dvd_zero p)
  have hlt : p ^ v * (y : ZMod (p ^ (m - v))).val < p ^ m :=
    lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (pow_pos hp.pos v))
      (by rw [← pow_add, Nat.add_sub_of_le hvm.le])
  have hval := ZMod.val_natCast_of_lt hlt
  have hdiv : ((p ^ v * (y : ZMod (p ^ (m - v))).val : ℕ) : ZMod (p ^ m)).val / p ^ v =
      (y : ZMod (p ^ (m - v))).val := by rw [hval, Nat.mul_div_right _ (pow_pos hp.pos v)]
  refine ⟨fun h0 => Nat.mul_ne_zero (pow_ne_zero v hp.ne_zero) hpos.ne'
    (by rw [← hval, h0, ZMod.val_zero]), hval, ?_, hdiv⟩
  rw [hval, Nat.padicValNat_def, multiplicity_base_pow_mul hp.one_lt hpos.ne' v,
    multiplicity_eq_zero_of_not_dvd hndvd, zero_add]

private noncomputable def unitValEquiv {p m v : ℕ} (hp : p.Prime) (hvm : v < m) :
    { z : ZMod (p ^ m) // z ≠ 0 ∧ padicValNat p z.val = v } ≃ (ZMod (p ^ (m - v)))ˣ where
  toFun z := (isUnit_div_pow_padicValNat' hp z.2.1 z.2.2).unit
  invFun y := ⟨((p ^ v * (y : ZMod (p ^ (m - v))).val : ℕ) : ZMod (p ^ m)),
    (unit_lift_props' hp hvm y).1, (unit_lift_props' hp hvm y).2.2.1⟩
  left_inv z := Subtype.ext <| by
    have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
    have : NeZero (p ^ (m - v)) := ⟨pow_ne_zero (m - v) hp.ne_zero⟩
    have hdvd : p ^ v ∣ z.1.val := by
      have h := pow_padicValNat_dvd' p z.1.val; rwa [z.2.2] at h
    have hlt : z.1.val / p ^ v < p ^ (m - v) := Nat.lt_of_mul_lt_mul_left <| by
      rw [Nat.mul_div_cancel' hdvd, ← pow_add, Nat.add_sub_of_le hvm.le]; exact ZMod.val_lt z.1
    dsimp only
    rw [IsUnit.unit_spec, ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdvd,
      ZMod.natCast_zmod_val]
  right_inv y := Units.ext <| by
    have : NeZero (p ^ (m - v)) := ⟨pow_ne_zero (m - v) hp.ne_zero⟩
    dsimp only
    rw [IsUnit.unit_spec, (unit_lift_props' hp hvm y).2.2.2, ZMod.natCast_zmod_val]

private noncomputable def monoidHomEquivProdKer {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : G ≃ H × f.ker where
  toFun g := (f g, ⟨g * (Classical.choose (hf (f g)))⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, Classical.choose_spec (hf (f g)), mul_inv_cancel]⟩)
  invFun p := p.2.1 * Classical.choose (hf p.1)
  left_inv _ := inv_mul_cancel_right _ _
  right_inv p := by
    have hfb : f (p.2.1 * Classical.choose (hf p.1)) = p.1 := by
      rw [map_mul, MonoidHom.mem_ker.mp p.2.2, one_mul, Classical.choose_spec (hf p.1)]
    exact Prod.ext hfb (Subtype.ext (by dsimp only; rw [hfb]; exact mul_inv_cancel_right _ _))

private def unitsCastHom {p a b : ℕ} (hab : a ≤ b) :
    (ZMod (p ^ b))ˣ →* (ZMod (p ^ a))ˣ :=
  Units.map (ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))).toMonoidHom

private lemma unitsCastHom_surjective {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a ≤ b) :
    Function.Surjective (unitsCastHom (p := p) hab) := fun y => by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  have hcop : Nat.Coprime (y : ZMod (p ^ a)).val (p ^ a) :=
    (ZMod.isUnit_iff_coprime _ _).mp (by simp)
  have hndvd : ¬ p ∣ (y : ZMod (p ^ a)).val := fun h =>
    hp.not_dvd_one (hcop ▸ Nat.dvd_gcd h (dvd_pow_self p (by omega)))
  have hunit : IsUnit ((y : ZMod (p ^ a)).val : ZMod (p ^ b)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr ((hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _)
  refine ⟨hunit.unit, Units.ext ?_⟩
  change ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))
    ((hunit.unit : (ZMod (p ^ b))ˣ) : ZMod (p ^ b)) = (y : ZMod (p ^ a))
  rw [IsUnit.unit_spec, map_natCast, ZMod.natCast_zmod_val]

private lemma natCard_ker_unitsCastHom {p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.card (unitsCastHom (p := p) hab).ker = p ^ (b - a) := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ b) := ⟨pow_ne_zero b hp.ne_zero⟩
  let f := unitsCastHom (p := p) hab
  have hsurj : Function.Surjective f := unitsCastHom_surjective hp ha hab
  have hcard := Nat.card_congr (monoidHomEquivProdKer f hsurj)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp (by omega : 0 < b),
    Nat.totient_prime_pow hp (by omega : 0 < a)] at hcard
  have hpos : 0 < p ^ (a - 1) * (p - 1) :=
    mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hsplit : p ^ (b - 1) * (p - 1) = (p ^ (a - 1) * (p - 1)) * p ^ (b - a) := by
    rw [mul_right_comm, ← pow_add, show a - 1 + (b - a) = b - 1 by omega]
  rw [hsplit] at hcard
  change Nat.card f.ker = p ^ (b - a)
  exact (Nat.mul_left_cancel hpos hcard).symm

private lemma natCard_hom_pair_cubeAddSq {R G₁ G₂ : Type*} [CommRing R] [Group G₁] [Group G₂]
    (f₁ : G₁ →* Rˣ) (f₂ : G₂ →* Rˣ)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nat.card { u : G₁ × G₂ // ((f₁ u.1 : Rˣ) : R) ^ 3 + ((f₂ u.2 : Rˣ) : R) ^ 2 = 0 } =
      Nat.card Rˣ * Nat.card f₁.ker * Nat.card f₂.ker := by
  let k₁ := monoidHomEquivProdKer f₁ hf₁
  let k₂ := monoidHomEquivProdKer f₂ hf₂
  let eKer :
      { u : G₁ × G₂ // ((f₁ u.1 : Rˣ) : R) ^ 3 + ((f₂ u.2 : Rˣ) : R) ^ 2 = 0 } ≃
      { q : Rˣ × Rˣ // (q.1 : R) ^ 3 + (q.2 : R) ^ 2 = 0 } × f₁.ker × f₂.ker :=
    { toFun := fun u => (⟨((k₁ u.1.1).1, (k₂ u.1.2).1), u.2⟩, (k₁ u.1.1).2, (k₂ u.1.2).2)
      invFun := fun w => ⟨(k₁.symm (w.1.1.1, w.2.1), k₂.symm (w.1.1.2, w.2.2)), by
        have h1 : f₁ (k₁.symm (w.1.1.1, w.2.1)) = w.1.1.1 :=
          congrArg Prod.fst (k₁.apply_symm_apply (w.1.1.1, w.2.1))
        have h2 : f₂ (k₂.symm (w.1.1.2, w.2.2)) = w.1.1.2 :=
          congrArg Prod.fst (k₂.apply_symm_apply (w.1.1.2, w.2.2))
        simpa [h1, h2] using w.1.2⟩
      left_inv := fun u => Subtype.ext (Prod.ext (k₁.symm_apply_apply _) (k₂.symm_apply_apply _))
      right_inv := fun w => by
        rcases w with ⟨⟨⟨q₁, q₂⟩, hq⟩, w₁, w₂⟩
        refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) (Prod.ext ?_ ?_) <;> dsimp only
        · exact congrArg Prod.fst (k₁.apply_symm_apply (q₁, w₁))
        · exact congrArg Prod.fst (k₂.apply_symm_apply (q₂, w₂))
        · exact congrArg Prod.snd (k₁.apply_symm_apply (q₁, w₁))
        · exact congrArg Prod.snd (k₂.apply_symm_apply (q₂, w₂)) }
  rw [Nat.card_congr eKer, Nat.card_prod, Nat.card_prod, Nat.card_congr (unitCubeAddSqEquiv R),
    ← mul_assoc]

private lemma cube_add_sq_lift_iff {p m i : ℕ} (hp : p.Prime) (h6i : 6 * i < m)
    (u₁ : (ZMod (p ^ (m - 2 * i)))ˣ) (u₂ : (ZMod (p ^ (m - 3 * i)))ˣ) :
    ((unitValEquiv hp (by omega : 2 * i < m)).symm u₁).1 ^ 3 +
        ((unitValEquiv hp (by omega : 3 * i < m)).symm u₂).1 ^ 2 = 0 ↔
      ((unitsCastHom (p := p) (by omega : m - 6 * i ≤ m - 2 * i) u₁ :
          ZMod (p ^ (m - 6 * i))) ^ 3 +
        (unitsCastHom (p := p) (by omega : m - 6 * i ≤ m - 3 * i) u₂ :
          ZMod (p ^ (m - 6 * i))) ^ 2 = 0) := by
  let a := m - 6 * i
  have h62 : a ≤ m - 2 * i := by omega
  have h63 : a ≤ m - 3 * i := by omega
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  have : NeZero (p ^ (m - 2 * i)) := ⟨pow_ne_zero (m - 2 * i) hp.ne_zero⟩
  have : NeZero (p ^ (m - 3 * i)) := ⟨pow_ne_zero (m - 3 * i) hp.ne_zero⟩
  have hmod : p ^ m = p ^ (6 * i) * p ^ a := by rw [← pow_add, Nat.add_sub_of_le h6i.le]
  have hlhs : ((unitValEquiv hp (by omega : 2 * i < m)).symm u₁).1 ^ 3 +
      ((unitValEquiv hp (by omega : 3 * i < m)).symm u₂).1 ^ 2 = 0 ↔
      p ^ m ∣ (p ^ (2 * i) * (u₁ : ZMod (p ^ (m - 2 * i))).val) ^ 3 +
        (p ^ (3 * i) * (u₂ : ZMod (p ^ (m - 3 * i))).val) ^ 2 := by
    change (((p ^ (2 * i) * (u₁ : ZMod (p ^ (m - 2 * i))).val : ℕ) : ZMod (p ^ m)) ^ 3 +
      ((p ^ (3 * i) * (u₂ : ZMod (p ^ (m - 3 * i))).val : ℕ) : ZMod (p ^ m)) ^ 2 = 0) ↔ _
    rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hrhs : ((unitsCastHom (p := p) h62 u₁ : ZMod (p ^ a)) ^ 3 +
      (unitsCastHom (p := p) h63 u₂ : ZMod (p ^ a)) ^ 2 = 0) ↔
      p ^ a ∣ (u₁ : ZMod (p ^ (m - 2 * i))).val ^ 3 +
        (u₂ : ZMod (p ^ (m - 3 * i))).val ^ 2 := by
    have hf1 : (unitsCastHom (p := p) h62 u₁ : ZMod (p ^ a)) =
        ((u₁ : ZMod (p ^ (m - 2 * i))).val : ZMod (p ^ a)) := by
      change ZMod.castHom (Nat.pow_dvd_pow p h62) (ZMod (p ^ a))
        (u₁ : ZMod (p ^ (m - 2 * i))) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (u₁ : ZMod (p ^ (m - 2 * i))), map_natCast]
    have hf2 : (unitsCastHom (p := p) h63 u₂ : ZMod (p ^ a)) =
        ((u₂ : ZMod (p ^ (m - 3 * i))).val : ZMod (p ^ a)) := by
      change ZMod.castHom (Nat.pow_dvd_pow p h63) (ZMod (p ^ a))
        (u₂ : ZMod (p ^ (m - 3 * i))) = _
      conv_lhs => rw [← ZMod.natCast_zmod_val (u₂ : ZMod (p ^ (m - 3 * i))), map_natCast]
    rw [hf1, hf2, ← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
  rw [hlhs, hrhs, hmod, show (p ^ (2 * i) * (u₁ : ZMod (p ^ (m - 2 * i))).val) ^ 3 +
      (p ^ (3 * i) * (u₂ : ZMod (p ^ (m - 3 * i))).val) ^ 2 =
      p ^ (6 * i) * ((u₁ : ZMod (p ^ (m - 2 * i))).val ^ 3 +
        (u₂ : ZMod (p ^ (m - 3 * i))).val ^ 2) by ring_nf]
  exact mul_dvd_mul_iff_left (pow_ne_zero (6 * i) hp.ne_zero)

private lemma natCard_cubeAddSq_slice {p m i : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (hi : i ≤ (m - 1) / 6) :
    Nat.card { x : ZMod (p ^ m) × ZMod (p ^ m) // x.1 ^ 3 + x.2 ^ 2 = 0 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
        padicValNat p x.1.val = 2 * i ∧ padicValNat p x.2.val = 3 * i } =
      p ^ (7 * i) * Nat.totient (p ^ (m - 6 * i)) := by
  have h6i : 6 * i < m := by
    have := Nat.mul_le_mul_left 6 hi; have := Nat.mul_div_le (m - 1) 6; omega
  have h2i : 2 * i < m := by omega
  have h3i : 3 * i < m := by omega
  have ha1 : 1 ≤ m - 6 * i := by omega
  have h62 : m - 6 * i ≤ m - 2 * i := by omega
  have h63 : m - 6 * i ≤ m - 3 * i := by omega
  let e1 := unitValEquiv hp h2i
  let e2 := unitValEquiv hp h3i
  let f1 := unitsCastHom (p := p) h62
  let f2 := unitsCastHom (p := p) h63
  let a := m - 6 * i
  have : NeZero (p ^ a) := ⟨pow_ne_zero a hp.ne_zero⟩
  let eSlice :
      { x : ZMod (p ^ m) × ZMod (p ^ m) // x.1 ^ 3 + x.2 ^ 2 = 0 ∧ x.1 ≠ 0 ∧ x.2 ≠ 0 ∧
        padicValNat p x.1.val = 2 * i ∧ padicValNat p x.2.val = 3 * i } ≃
      { x : { z : ZMod (p ^ m) // z ≠ 0 ∧ padicValNat p z.val = 2 * i } ×
          { z : ZMod (p ^ m) // z ≠ 0 ∧ padicValNat p z.val = 3 * i } //
        x.1.1 ^ 3 + x.2.1 ^ 2 = 0 } :=
    { toFun := fun x => ⟨(⟨x.1.1, x.2.2.1, x.2.2.2.2.1⟩, ⟨x.1.2, x.2.2.2.1, x.2.2.2.2.2⟩), x.2.1⟩
      invFun := fun x => ⟨(x.1.1.1, x.1.2.1), x.2, x.1.1.2.1, x.1.2.2.1, x.1.1.2.2, x.1.2.2.2⟩
      left_inv := fun _ => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun _ => Subtype.ext (Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)) }
  let eUnits :
      { x : { z : ZMod (p ^ m) // z ≠ 0 ∧ padicValNat p z.val = 2 * i } ×
          { z : ZMod (p ^ m) // z ≠ 0 ∧ padicValNat p z.val = 3 * i } //
        x.1.1 ^ 3 + x.2.1 ^ 2 = 0 } ≃
      { u : (ZMod (p ^ (m - 2 * i)))ˣ × (ZMod (p ^ (m - 3 * i)))ˣ //
        ((f1 u.1 : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) ^ 3 +
          ((f2 u.2 : (ZMod (p ^ a))ˣ) : ZMod (p ^ a)) ^ 2 = 0 } :=
    { toFun := fun x => ⟨(e1 x.1.1, e2 x.1.2), (cube_add_sq_lift_iff hp h6i _ _).mp <| by
        dsimp only [e1, e2]; simp only [Equiv.symm_apply_apply]; exact x.2⟩
      invFun := fun u =>
        ⟨(e1.symm u.1.1, e2.symm u.1.2), (cube_add_sq_lift_iff hp h6i _ _).mpr u.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext (e1.symm_apply_apply _) (e2.symm_apply_apply _))
      right_inv := fun u => Subtype.ext (Prod.ext (e1.apply_symm_apply _) (e2.apply_symm_apply _)) }
  rw [Nat.card_congr eSlice, Nat.card_congr eUnits,
    natCard_hom_pair_cubeAddSq f1 f2 (unitsCastHom_surjective hp ha1 h62)
      (unitsCastHom_surjective hp ha1 h63),
    Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    natCard_ker_unitsCastHom hp ha1 h62, natCard_ker_unitsCastHom hp ha1 h63,
    show m - 2 * i - a = 4 * i by omega, show m - 3 * i - a = 3 * i by omega,
    mul_assoc, ← pow_add, show 4 * i + 3 * i = 7 * i by omega, mul_comm]

/-- Exact formula for $\Delta^0(p^m)$ (`p` prime, `3 < p`, `1 ≤ m`):
`deltaZeroCount (p ^ m)` equals `(∑ i ∈ Icc 0 ((m - 1) / 6), p ^ (7 * i) * φ(p ^ (m - 6 * i)))`
plus `p ^ (m / 2 + 2 * m / 3)`. -/
theorem deltaZeroCount_prime_pow {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hm : 1 ≤ m) :
    deltaZeroCount (p ^ m) =
      (∑ i ∈ Finset.Icc 0 ((m - 1) / 6), p ^ (7 * i) * Nat.totient (p ^ (m - 6 * i))) +
        p ^ (m / 2 + 2 * m / 3) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [deltaZeroCount_eq_card_cube_add_sq ((coprime_six_of_prime_gt_three' hp hp3).pow_left m)]
  let Slice (i : ℕ) := { x : ZMod (p ^ m) × ZMod (p ^ m) // x.1 ^ 3 + x.2 ^ 2 = 0 ∧
    x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ padicValNat p x.1.val = 2 * i ∧ padicValNat p x.2.val = 3 * i }
  let f : (Σ i : Finset.Icc 0 ((m - 1) / 6), Slice i.1) ⊕
      (powerResidueSet 3 (p ^ m) 0 × powerResidueSet 2 (p ^ m) 0) →
      { x : ZMod (p ^ m) × ZMod (p ^ m) // x.1 ^ 3 + x.2 ^ 2 = 0 } :=
    Sum.elim
      (fun s => ⟨s.2.1, s.2.2.1⟩)
      (fun b => ⟨(b.1.1, b.2.1), by
        rw [mem_powerResidueSet.mp b.1.2, mem_powerResidueSet.mp b.2.2, add_zero]⟩)
  have hdisj : ∀ (i : Finset.Icc 0 ((m - 1) / 6)) (s : Slice i.1), s.1.1 ^ 3 ≠ 0 :=
    fun i s => by
      have h6i : 6 * i.1 < m := by
        have := Nat.mul_le_mul_left 6 (Finset.mem_Icc.mp i.2).2
        have := Nat.mul_div_le (m - 1) 6; omega
      exact pow_ne_zero_of_mul_padicValNat_lt hp s.2.2.1 (by rw [s.2.2.2.2.1]; omega)
  have hinj : Function.Injective f := by
    rintro (⟨i₁, s₁⟩ | b₁) (⟨i₂, s₂⟩ | b₂) h
    · have hval : s₁.1 = s₂.1 := congrArg Subtype.val h
      have hi : i₁ = i₂ := Subtype.ext <| by
        have hv1 := s₁.2.2.2.2.1; have hv2 := s₂.2.2.2.2.1; rw [hval] at hv1; omega
      subst hi; exact congrArg Sum.inl (Sigma.ext rfl (heq_of_eq (Subtype.ext hval)))
    · exact absurd (congrArg (fun z => z.1.1 ^ 3) h)
        (by simpa [f] using fun h0 => hdisj i₁ s₁ (h0.trans (mem_powerResidueSet.mp b₂.1.2)))
    · exact absurd (congrArg (fun z => z.1.1 ^ 3) h.symm)
        (by simpa [f] using fun h0 => hdisj i₂ s₂ (h0.trans (mem_powerResidueSet.mp b₁.1.2)))
    · have hval : (b₁.1.1, b₁.2.1) = (b₂.1.1, b₂.2.1) := congrArg Subtype.val h
      exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.fst hval))
        (Subtype.ext (congrArg Prod.snd hval)))
  have hsurj : Function.Surjective f := fun x => by
    by_cases h0 : x.1.1 ^ 3 = 0 ∧ x.1.2 ^ 2 = 0
    · exact ⟨Sum.inr (⟨x.1.1, mem_powerResidueSet.mpr h0.1⟩,
        ⟨x.1.2, mem_powerResidueSet.mpr h0.2⟩), rfl⟩
    · have h1n : x.1.1 ^ 3 ≠ 0 := fun h1 => h0 ⟨h1, by simpa [h1] using x.2⟩
      have h2n : x.1.2 ^ 2 ≠ 0 := fun h2 => h0 ⟨by simpa [h2] using x.2, h2⟩
      obtain ⟨hx1, hv1⟩ := padicValNat_pow_zmod hp (by decide : 0 < 3) h1n
      obtain ⟨hx2, hv2⟩ := padicValNat_pow_zmod hp (by decide : 0 < 2) h2n
      have heq_neg : x.1.2 ^ 2 = -(x.1.1 ^ 3) := eq_neg_of_add_eq_zero_right x.2
      have hval_eq : 3 * padicValNat p x.1.1.val = 2 * padicValNat p x.1.2.val := by
        rw [← hv1, ← hv2, heq_neg, padicValNat_neg_zmod hp h1n]
      have hlt1 : 3 * padicValNat p x.1.1.val < m := by
        rw [← hv1]; exact padicValNat_lt_of_ne_zero' hp h1n
      let i := padicValNat p x.1.1.val / 2
      have hi : i ∈ Finset.Icc 0 ((m - 1) / 6) :=
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)⟩
      have hv1' : padicValNat p x.1.1.val = 2 * i := by omega
      have hv2' : padicValNat p x.1.2.val = 3 * i := by omega
      exact ⟨Sum.inl ⟨⟨i, hi⟩, ⟨x.1, x.2, hx1, hx2, hv1', hv2'⟩⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_sum, Nat.card_sigma,
    Nat.card_prod, natCard_powerResidueSet_three_zero_prime_pow hp,
    natCard_powerResidueSet_two_zero_prime_pow hp, ← pow_add, add_comm (2 * m / 3) (m / 2)]
  congr 1
  trans ∑ i ∈ Finset.Icc 0 ((m - 1) / 6), Nat.card (Slice i)
  · convert Finset.sum_coe_sort (Finset.Icc 0 ((m - 1) / 6)) fun i => Nat.card (Slice i)
  · exact Finset.sum_congr rfl fun i hi => natCard_cubeAddSq_slice hp hm (Finset.mem_Icc.mp hi).2

private lemma sum_filter_even_Icc_eq {m : ℕ} (f : ℕ → ℕ) :
    ∑ i ∈ (Finset.Icc 0 ((m - 1) / 3)).filter Even, f i =
      ∑ j ∈ Finset.Icc 0 ((m - 1) / 6), f (2 * j) := by
  have heq : (Finset.Icc 0 ((m - 1) / 3)).filter Even =
      (Finset.Icc 0 ((m - 1) / 6)).image (2 * ·) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.zero_le, true_and]
    constructor
    · rintro ⟨hi, j, rfl⟩
      have h3 : 3 * (j + j) ≤ m - 1 := by
        have := Nat.mul_le_mul_left 3 hi
        have := Nat.mul_div_le (m - 1) 3
        omega
      exact ⟨j, (Nat.le_div_iff_mul_le (by decide : 0 < 6)).mpr (by omega), by omega⟩
    · rintro ⟨j, hj, rfl⟩
      have h6 : 6 * j ≤ m - 1 := by
        have := Nat.mul_le_mul_left 6 hj
        have := Nat.mul_div_le (m - 1) 6
        omega
      exact ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega), ⟨j, by omega⟩⟩
  rw [heq, Finset.sum_image]
  intro a _ b _ h
  dsimp only at h
  omega

private lemma two_dvd_sub_one_of_prime_gt_three {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    2 ∣ p - 1 := by
  rcases hp.eq_two_or_odd with rfl | hodd
  · omega
  · exact Nat.dvd_of_mod_eq_zero (by omega)

private lemma gcd_two_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    Nat.gcd 2 (Nat.totient (p ^ k)) = 2 := by
  rw [Nat.totient_prime_pow hp hk]
  exact Nat.gcd_eq_left (dvd_mul_of_dvd_right (two_dvd_sub_one_of_prime_gt_three hp hp3) _)

private lemma gcd_three_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    Nat.gcd 3 (Nat.totient (p ^ k)) = Nat.gcd 3 (p - 1) := by
  have hp3' : Nat.Coprime (p ^ (k - 1)) 3 :=
    ((coprime_six_of_prime_gt_three' hp hp3).coprime_dvd_right (by decide : 3 ∣ 6)).pow_left _
  rw [Nat.totient_prime_pow hp hk, Nat.gcd_comm, hp3'.gcd_mul_left_cancel, Nat.gcd_comm]

private lemma gcd_six_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p) (hk : 0 < k) :
    Nat.gcd 6 (Nat.totient (p ^ k)) = 2 * Nat.gcd 3 (p - 1) := by
  have hp6' : Nat.Coprime (p ^ (k - 1)) 6 :=
    (coprime_six_of_prime_gt_three' hp hp3).pow_left _
  obtain ⟨q, hq⟩ := two_dvd_sub_one_of_prime_gt_three hp hp3
  have h23 : Nat.Coprime 2 3 := by decide
  rw [Nat.totient_prime_pow hp hk, Nat.gcd_comm, hp6'.gcd_mul_left_cancel, Nat.gcd_comm, hq,
    show (6 : ℕ) = 2 * 3 by decide, Nat.gcd_mul_left,
    Nat.gcd_comm 3 (2 * q), h23.gcd_mul_left_cancel q, Nat.gcd_comm]

private lemma two_mul_gcd_three_dvd_totient_prime_pow {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : 0 < k) : 2 * Nat.gcd 3 (p - 1) ∣ Nat.totient (p ^ k) := by
  rw [← gcd_six_totient_prime_pow hp hp3 hk]
  exact Nat.gcd_dvd_right _ _

/-- Intermediate factored form for $\Delta^0(p^m)$ (`p` prime, `3 < p`, `1 ≤ m`) indexed by
even classes `i ≤ (m - 1) / 3`. -/
theorem deltaZeroCount_prime_pow_v2_step1 {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) :
    deltaZeroCount (p ^ m) =
      (∑ i ∈ (Finset.Icc 0 ((m - 1) / 3)).filter Even,
        Nat.totient (p ^ (m - 3 * i)) / (2 * Nat.gcd 3 (Nat.totient (p ^ (m - 3 * i)))) *
          (Nat.gcd 3 (Nat.totient (p ^ m)) * p ^ (2 * i)) *
          (Nat.gcd 2 (Nat.totient (p ^ m)) * p ^ (3 * i / 2))) +
        p ^ (m / 2 + 2 * m / 3) := by
  rw [deltaZeroCount_prime_pow hp hp3 hm, sum_filter_even_Icc_eq]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ (m - 1) / 6 := (Finset.mem_Icc.mp hj).2
  have h6j : 6 * j < m := by
    have := Nat.mul_le_mul_left 6 hj_le; have := Nat.mul_div_le (m - 1) 6; omega
  have ha : 0 < m - 3 * (2 * j) := by omega
  have ha' : 0 < m - 6 * j := by omega
  have hdvd := two_mul_gcd_three_dvd_totient_prime_pow hp hp3 ha'
  rw [gcd_three_totient_prime_pow hp hp3 ha, gcd_three_totient_prime_pow hp hp3 hm,
    gcd_two_totient_prime_pow hp hp3 hm, show m - 3 * (2 * j) = m - 6 * j by omega,
    show 2 * (2 * j) = 4 * j by omega, show 3 * (2 * j) / 2 = 3 * j by omega]
  calc
    p ^ (7 * j) * Nat.totient (p ^ (m - 6 * j))
      = Nat.totient (p ^ (m - 6 * j)) * (p ^ (4 * j) * p ^ (3 * j)) := by
          rw [← pow_add, show 4 * j + 3 * j = 7 * j by omega, mul_comm]
    _ = Nat.totient (p ^ (m - 6 * j)) / (2 * Nat.gcd 3 (p - 1)) * (2 * Nat.gcd 3 (p - 1)) *
          (p ^ (4 * j) * p ^ (3 * j)) := by
          rw [Nat.div_mul_cancel hdvd]
    _ = Nat.totient (p ^ (m - 6 * j)) / (2 * Nat.gcd 3 (p - 1)) *
          (Nat.gcd 3 (p - 1) * p ^ (4 * j)) * (2 * p ^ (3 * j)) := by ring

/-- Combined closed form for $\Delta^0(p^m)$ (`p` prime, `3 < p`, `1 ≤ m`) indexed by
even classes `i ≤ (m - 1) / 3`. -/
theorem deltaZeroCount_prime_pow_v2 {p m : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hm : 1 ≤ m) :
    deltaZeroCount (p ^ m) =
      (∑ i ∈ (Finset.Icc 0 ((m - 1) / 3)).filter Even,
        Nat.totient (p ^ (m - 3 * i)) / Nat.gcd 6 (Nat.totient (p ^ (m - 3 * i))) *
          (Nat.gcd 6 (Nat.totient (p ^ m)) * p ^ (7 * i / 2))) +
        p ^ (m / 2 + 2 * m / 3) := by
  rw [deltaZeroCount_prime_pow hp hp3 hm, sum_filter_even_Icc_eq]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj_le : j ≤ (m - 1) / 6 := (Finset.mem_Icc.mp hj).2
  have h6j : 6 * j < m := by
    have := Nat.mul_le_mul_left 6 hj_le; have := Nat.mul_div_le (m - 1) 6; omega
  have ha : 0 < m - 6 * j := by omega
  have ha' : 0 < m - 3 * (2 * j) := by omega
  have hdvd := two_mul_gcd_three_dvd_totient_prime_pow hp hp3 ha
  rw [gcd_six_totient_prime_pow hp hp3 ha', gcd_six_totient_prime_pow hp hp3 hm,
    show m - 3 * (2 * j) = m - 6 * j by omega, show 7 * (2 * j) / 2 = 7 * j by omega,
    ← mul_assoc, Nat.div_mul_cancel hdvd, mul_comm]

end ExactFormula

section Tables

private lemma deltaZeroCount_pow_seven {p k : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hk : p ^ 6 * (p - 1) + p ^ 7 * (p - 1) + p ^ 7 = k) :
    deltaZeroCount (p ^ 7) = k := by
  rw [deltaZeroCount_prime_pow hp hp3 (by decide), show (7 - 1) / 6 = 1 by decide,
    show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
    Nat.totient_prime_pow hp (by decide), Nat.totient_prime_pow hp (by decide)]
  simpa using hk

/-- Exact value $\Delta^0(7^7) = 6470695$. -/
theorem deltaZeroCount_seven_pow_seven_eq : deltaZeroCount (7 ^ 7) = 6470695 :=
  deltaZeroCount_pow_seven (by decide) (by decide) (by norm_num)

/-- Exact value $\Delta^0(5^7) = 453125$. -/
theorem deltaZeroCount_five_pow_seven_eq : deltaZeroCount (5 ^ 7) = 453125 :=
  deltaZeroCount_pow_seven (by decide) (by decide) (by norm_num)

private lemma table_entry_check_le_six (p m nr ub : ℕ) (hp : p.Prime) (hp3 : 3 < p) (hm1 : 1 ≤ m)
    (hm6 : m ≤ 6) (hnr : p ^ (2 * m - 1) * (p - 1) = nr)
    (hub : p ^ (2 * m) - (p ^ (m - 1) * (p - 1) + p ^ (m / 2 + 2 * m / 3)) = ub) :
    numReducedCurves (ZMod (p ^ m)) = nr ∧
      upperBoundReducedCurves p m = ub ∧
      numReducedCurves (ZMod (p ^ m)) ≤ upperBoundReducedCurves p m := by
  have hdz : deltaZeroCount (p ^ m) = p ^ (m - 1) * (p - 1) + p ^ (m / 2 + 2 * m / 3) := by
    rw [deltaZeroCount_prime_pow hp hp3 hm1, Nat.div_eq_of_lt (by omega : m - 1 < 6),
      Finset.Icc_self, Finset.sum_singleton, Nat.mul_zero, Nat.sub_zero, pow_zero, one_mul,
      Nat.totient_prime_pow hp hm1]
  have hnr_eq : numReducedCurves (ZMod (p ^ m)) = nr := by
    rw [numReducedCurves_zmod_prime_pow hp hp3 hm1,
      Nat.totient_prime_pow hp (by omega : 0 < 2 * m), hnr]
  have hub_eq : upperBoundReducedCurves p m = ub := by
    rw [upperBoundReducedCurves_def, hdz, hub]
  exact ⟨hnr_eq, hub_eq, numReducedCurves_le_upperBoundReducedCurves hp hm1⟩

private lemma table_entry_check_pow_seven (p dz nr ub : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (hdz : deltaZeroCount (p ^ 7) = dz) (hnr : p ^ 13 * (p - 1) = nr)
    (hub : p ^ 14 - dz = ub) :
    numReducedCurves (ZMod (p ^ 7)) = nr ∧
      upperBoundReducedCurves p 7 = ub ∧
      numReducedCurves (ZMod (p ^ 7)) ≤ upperBoundReducedCurves p 7 := by
  have hnr_eq : numReducedCurves (ZMod (p ^ 7)) = nr := by
    rw [numReducedCurves_zmod_prime_pow hp hp3 (by decide),
      Nat.totient_prime_pow hp (by decide), show 2 * 7 - 1 = 13 by decide, hnr]
  have hub_eq : upperBoundReducedCurves p 7 = ub := by
    rw [upperBoundReducedCurves_def, show 2 * 7 = 14 by decide, hdz, hub]
  exact ⟨hnr_eq, hub_eq, numReducedCurves_le_upperBoundReducedCurves hp (by decide)⟩

/-- Verification of all six `(p, m, N_r, N''_r)` rows of Table  (`5^5`,
`5^6`, `5^7`, `7^5`, `7^6`, `7^7`) together with the upper bound `N_r ≤ N''_r`. -/
theorem nsredLB_v2_table :
    ([(5, 5, 7812500, 9760000),
      (5, 6, 195312500, 244050000),
      (5, 7, 4882812500, 6103062500),
      (7, 5, 242121642, 282444036),
      (7, 6, 11863960458, 13840362816),
      (7, 7, 581334062442, 678216602154)] :
        List (ℕ × ℕ × ℕ × ℕ)).Forall fun t =>
      numReducedCurves (ZMod (t.1 ^ t.2.1)) = t.2.2.1 ∧
        upperBoundReducedCurves t.1 t.2.1 = t.2.2.2 ∧
        numReducedCurves (ZMod (t.1 ^ t.2.1)) ≤ upperBoundReducedCurves t.1 t.2.1 := by
  have h55 := table_entry_check_le_six 5 5 7812500 9760000 (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)
  have h56 := table_entry_check_le_six 5 6 195312500 244050000 (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)
  have h57 := table_entry_check_pow_seven 5 453125 4882812500 6103062500 (by decide) (by decide)
    deltaZeroCount_five_pow_seven_eq (by norm_num) (by norm_num)
  have h75 := table_entry_check_le_six 7 5 242121642 282444036 (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)
  have h76 := table_entry_check_le_six 7 6 11863960458 13840362816 (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  have h77 := table_entry_check_pow_seven 7 6470695 581334062442 678216602154 (by decide)
    (by decide) deltaZeroCount_seven_pow_seven_eq (by norm_num) (by norm_num)
  simp only [List.forall_cons]
  exact ⟨h55, h56, h57, h75, h76, h77, by simp⟩

end Tables

end Papers.arxiv_2310_11768
