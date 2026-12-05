module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huanyin Chen, Marjan Sheibani Abdolyousefi, "The sum of EP elements in a ring with involution",
arXiv:2306.09779 (v1), https://arxiv.org/abs/2306.09779. Original paper copyright (c) 2023
Huanyin Chen, Marjan Sheibani Abdolyousefi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/, legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
the original authors have not reviewed this adaptation (no endorsement implied). -/

public import PaperLib.RingTheory.CoreInverse.EP

import Mathlib.Tactic.NoncommRing

/-!
# Core-Inverse Characterizations, Cline's Formula, and Peirce Group-Inverse Lemmas

This module formalizes Section 1 (`Theorem 1.1`) and the first part of Section 2
(`Lemma 2.1`–`Lemma 2.2`) of Huanyin Chen and Marjan Sheibani Abdolyousefi, *The sum of EP
elements in a ring with involution* (`arXiv:2306.09779v1`,
`main.tex`), together with Cline's formula and scaled commutation
for group inverses.

## Main declarations

- **Core-inverse uniqueness and characterizations**:
  - `Papers.arxiv_2306_09779.coreInverse_eq_of_five_eqs`: uniqueness of the five-equation
    core-inverse witness.
  - `Papers.arxiv_2306_09779.isCoreInvertible_char_with_unique`: five-way equivalence correlated
    with `coreInverse a = x`.
- **Cline's formula and Peirce group-inverse lemmas**:
  - `Papers.arxiv_2306_09779.isDrazinInvertible_mul_swap`: Cline's formula
    `IsDrazinInvertible (u * v) → IsDrazinInvertible (v * u)` in any unital ring.
  - `Papers.arxiv_2306_09779.mul_one_sub_drazinInverse`: `(a * (1 - p)) * (a * (1 - p))^# =
    (a * a^#) * (1 - p)` when `p * a * (1 - p) = 0`.
  - `Papers.arxiv_2306_09779.isGroupInvertible_peirce_iff` and
    `Papers.arxiv_2306_09779.drazinInverse_peirce_eq`: group invertibility criterion and explicit
    group inverse of a block lower-triangular Peirce matrix relative to an idempotent `p`.
  - `Papers.arxiv_2306_09779.drazinInverse_smul_comm`: scaled commutation
    `a * b = l • (b * a)` implies `a^# * b = (↑hl.unit⁻¹ : K) • (b * a^#)`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.09779v1`):

- Section 1 (`Theorem 1.1`): `StarRing.isCoreInvertible_five_tfae` (from
  `PaperLib.RingTheory.CoreInverse.EP`), `Papers.arxiv_2306_09779.coreInverse_eq_of_five_eqs`,
  `Papers.arxiv_2306_09779.isCoreInvertible_char_with_unique`.
- Section 2:
  - `Lemma 2.1`: `Papers.arxiv_2306_09779.mul_one_sub_drazinInverse`.
  - `Lemma 2.2`: `Papers.arxiv_2306_09779.isGroupInvertible_peirce_iff`,
    `Papers.arxiv_2306_09779.drazinInverse_peirce_eq`.

## Formalization Notes

None for Sections 1–2.
-/

public section

namespace Papers.arxiv_2306_09779

open StarRing

section CoreChar

variable {R : Type*} [Ring R] [StarRing R]

/-- Any `x : R` satisfying the five core-inverse equations for `a` equals `coreInverse a`. -/
theorem coreInverse_eq_of_five_eqs {a x : R}
    (h1 : a * x * a = a) (h2 : x * a * x = x) (h3 : x * a ^ 2 = a)
    (h4 : a * x ^ 2 = x) (h5 : star (a * x) = a * x) :
    coreInverse a = x :=
  (isCoreInverseOf_iff.mpr ⟨h1, h2, h5, h3, h4⟩).eq_coreInverse.symm

/-- Five-way equivalence for core invertibility in a unital `StarRing`, paired with uniqueness of
the five-equation witness as `coreInverse a`. -/
theorem isCoreInvertible_char_with_unique (a : R) :
    List.TFAE
      [IsCoreInvertible a,
       ∃ x : R, a * x * a = a ∧ x * a * x = x ∧
         x * a ^ 2 = a ∧ a * x ^ 2 = x ∧ star (a * x) = a * x,
       ∃ p : R, IsStarProjection p ∧ p * a = 0 ∧ IsUnit (a + p),
       IsGroupInvertible a ∧
         Submodule.span R ({a} : Set R) = Submodule.span R ({star a * a} : Set R),
       IsGroupInvertible a ∧ IsOneThreeInvertible a] ∧
      ∀ x : R, a * x * a = a → x * a * x = x →
        x * a ^ 2 = a → a * x ^ 2 = x → star (a * x) = a * x → coreInverse a = x :=
  ⟨isCoreInvertible_five_tfae a, fun _ h1 h2 h3 h4 h5 ↦ coreInverse_eq_of_five_eqs h1 h2 h3 h4 h5⟩

end CoreChar

section RingHelpers

variable {R : Type*} [Ring R]

/-- Cline's formula in a unital ring: if `u * v` is Drazin invertible, then so is `v * u`. -/
theorem isDrazinInvertible_mul_swap {u v : R} (huv : IsDrazinInvertible (u * v)) :
    IsDrazinInvertible (v * u) := by
  rcases huv with ⟨x, k, hx⟩
  refine ⟨v * x ^ 2 * u, k + 1, isDrazinInverseOf_iff_pow_succ_mul.mpr ⟨?_, ?_, ?_⟩⟩
  · change (v * u) * (v * x ^ 2 * u) = (v * x ^ 2 * u) * (v * u)
    have hcomm : (u * v) * x = x * (u * v) := hx.commute.eq
    calc (v * u) * (v * x ^ 2 * u)
        = v * ((u * v) * x) * x * u := by simp only [sq, mul_assoc]
      _ = v * (x * (u * v)) * x * u := by rw [hcomm]
      _ = v * x * ((u * v) * x) * u := by simp only [mul_assoc]
      _ = v * x * (x * (u * v)) * u := by rw [hcomm]
      _ = (v * x ^ 2 * u) * (v * u) := by simp only [sq, mul_assoc]
  · have hcomm : (u * v) * x = x * (u * v) := hx.commute.eq
    have hxux : x * (u * v) * x = x := hx.mul_self
    have h1 : x ^ 2 * (u * v) = x := by
      calc x ^ 2 * (u * v) = x * (x * (u * v)) := by rw [sq, mul_assoc]
        _ = x * ((u * v) * x) := by rw [hcomm]
        _ = x := by rw [← mul_assoc, hxux]
    have h2 : (u * v) * x ^ 2 = x := by
      calc (u * v) * x ^ 2 = ((u * v) * x) * x := by rw [sq, ← mul_assoc]
        _ = x := by rw [hcomm, hxux]
    calc (v * x ^ 2 * u) * (v * u) * (v * x ^ 2 * u)
        = v * ((x ^ 2 * (u * v)) * ((u * v) * x ^ 2)) * u := by simp only [sq, mul_assoc]
      _ = v * (x * x) * u := by rw [h1, h2]
      _ = v * x ^ 2 * u := by rw [← sq]
  · have hpow_vu : ∀ n : ℕ, (v * u) ^ (n + 1) = v * (u * v) ^ n * u := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ (v * u) (n + 1), ih, pow_succ (u * v) n]
        simp only [mul_assoc]
    calc (v * u) ^ (k + 1 + 1) * (v * x ^ 2 * u)
        = v * ((u * v) ^ (k + 1 + 1) * x ^ 2) * u := by
          rw [hpow_vu (k + 1), pow_succ (u * v) (k + 1)]
          simp only [mul_assoc]
      _ = v * ((u * v) ^ (k + 1) * x) * u := by
          rw [sq, ← mul_assoc ((u * v) ^ (k + 1 + 1)) x x,
            hx.pow_succ_mul_eq_pow (Nat.le_succ k)]
      _ = v * ((u * v) ^ k * u) := by
          rw [hx.pow_succ_mul_eq_pow le_rfl, mul_assoc]
      _ = (v * u) ^ (k + 1) := by rw [hpow_vu k, mul_assoc]

/-- For any `p` and group-invertible `a` with `p * a * (1 - p) = 0`, if `a * (1 - p)` is group
invertible then `(a * (1 - p)) * (a * (1 - p))^# = (a * a^#) * (1 - p)`. -/
theorem mul_one_sub_drazinInverse {p a : R}
    (ha : IsGroupInvertible a) (hpa : p * a * (1 - p) = 0)
    (hap : IsGroupInvertible (a * (1 - p))) :
    (a * (1 - p)) * drazinInverse (a * (1 - p)) = (a * drazinInverse a) * (1 - p) := by
  rcases isGroupInvertible_iff.mp ha with ⟨g, hg⟩
  rcases isGroupInvertible_iff.mp hap with ⟨h, hh⟩
  have hg_eq : g = drazinInverse a := hg.eq_drazinInverse
  have hh_eq : h = drazinInverse (a * (1 - p)) := hh.eq_drazinInverse
  rw [← hg_eq, ← hh_eq]
  have h1p_a : (1 - p) * (a * (1 - p)) = a * (1 - p) := by
    calc (1 - p) * (a * (1 - p)) = a * (1 - p) - p * a * (1 - p) := by noncomm_ring
      _ = a * (1 - p) := by rw [hpa, sub_zero]
  have hcomm_g : a * g = g * a := hg.commute.eq
  have ha_g : g * a ^ 2 = a := by
    rw [sq, ← mul_assoc, ← hcomm_g]
    simpa only [pow_one] using hg.pow_mul_self
  have hkey : a * (1 - p) = (g * (1 - p)) * (a * (1 - p)) ^ 2 := by
    symm
    calc (g * (1 - p)) * (a * (1 - p)) ^ 2
        = g * ((1 - p) * (a * (1 - p))) * (a * (1 - p)) := by simp only [sq, mul_assoc]
      _ = g * (a * (1 - p)) * (a * (1 - p)) := by conv_lhs => rw [h1p_a]
      _ = g * a * ((1 - p) * (a * (1 - p))) := by simp only [mul_assoc]
      _ = (g * a ^ 2) * (1 - p) := by rw [h1p_a, sq]; simp only [mul_assoc]
      _ = a * (1 - p) := by rw [ha_g]
  have hsq_hh : (a * (1 - p)) ^ 2 * h = a * (1 - p) := by
    rw [sq, mul_assoc, hh.commute.eq, ← mul_assoc]
    simpa only [pow_one] using hh.pow_mul_self
  calc (a * (1 - p)) * h
      = (g * (1 - p)) * ((a * (1 - p)) ^ 2 * h) := by rw [← mul_assoc, ← hkey]
    _ = (g * (1 - p)) * (a * (1 - p)) := by rw [hsq_hh]
    _ = g * ((1 - p) * (a * (1 - p))) := mul_assoc _ _ _
    _ = (a * g) * (1 - p) := by rw [h1p_a, ← mul_assoc, hcomm_g]

private lemma corner_mul_eq_zero {e f u v : R} (hef : e * f = 0)
    (hu : u * e = u) (hv : f * v = v) : u * v = 0 := by
  calc u * v = (u * e) * (f * v) := by rw [hu, hv]
    _ = u * (e * f) * v := by simp only [mul_assoc]
    _ = 0 := by rw [hef, mul_zero, zero_mul]

private lemma peirce_diag_drazin_top {p a : R}
    (hpa : p * a = a) (hap : a * p = a) :
    Commute p a ∧ p * drazinInverse a = drazinInverse a ∧
      drazinInverse a * p = drazinInverse a := by
  have hcomm : Commute p a := hpa.trans hap.symm
  by_cases ha : IsDrazinInvertible a
  · have hcp : Commute (drazinInverse a) p := ha.commute_drazinInverse_of_commute hcomm.symm
    have hp_d : p * drazinInverse a = drazinInverse a := by
      calc p * drazinInverse a = p * (drazinInverse a * a * drazinInverse a) := by
            rw [drazinInverse_mul_self]
        _ = ((p * a) * drazinInverse a) * drazinInverse a := by
            rw [← (commute_drazinInverse a).eq]; simp only [mul_assoc]
        _ = drazinInverse a := by
            rw [hpa, (commute_drazinInverse a).eq, drazinInverse_mul_self]
    exact ⟨hcomm, hp_d, hcp.eq.trans hp_d⟩
  · rw [drazinInverse_eq_zero_of_not_isDrazinInvertible ha]
    exact ⟨hcomm, mul_zero p, zero_mul p⟩

private lemma peirce_lower_decomp {p x : R} (hpx : p * x * (1 - p) = 0) :
    x = p * x * p + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
  calc x = (p + (1 - p)) * x * (p + (1 - p)) := by
        rw [add_sub_cancel, one_mul, mul_one]
    _ = p * x * p + p * x * (1 - p) + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
        noncomm_ring
    _ = p * x * p + (1 - p) * x * p + (1 - p) * x * (1 - p) := by
        rw [hpx, add_zero]

private lemma peirce_witness_products {p x : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p))
    (hd : IsGroupInvertible ((1 - p) * x * (1 - p))) :
    let a := p * x * p
    let b := (1 - p) * x * p
    let d := (1 - p) * x * (1 - p)
    let ga := drazinInverse a
    let gd := drazinInverse d
    let ap := drazinSpectralIdempotent a
    let dp := drazinSpectralIdempotent d
    let w := ga + (gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga) + gd
    x * w = a * ga + dp * b * ga + gd * b * ap + d * gd ∧
      w * x = a * ga + dp * b * ga + gd * b * ap + d * gd ∧
      (1 - p) * (gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga) =
        gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga ∧
      (gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga) * p =
        gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga := by
  intro a b d ga gd ap dp w
  have hx_dec : x = a + b + d := peirce_lower_decomp hpx
  have hp1 : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : p * a = a := by simp only [a, ← mul_assoc, hp.eq]
  have hap : a * p = a := by simp only [a, mul_assoc, hp.eq]
  have h1pd : (1 - p) * d = d := by simp only [d, ← mul_assoc, hp1.eq]
  have hd1p : d * (1 - p) = d := by simp only [d, mul_assoc, hp1.eq]
  have h1pb : (1 - p) * b = b := by simp only [b, ← mul_assoc, hp1.eq]
  have hbp : b * p = b := by simp only [b, mul_assoc, hp.eq]
  have ha_comm := peirce_diag_drazin_top hpa hap
  have hga_p : ga * p = ga := ha_comm.2.2
  have hp_ga : p * ga = ga := ha_comm.2.1
  have hd_comm := peirce_diag_drazin_top h1pd hd1p
  have h1p_gd : (1 - p) * gd = gd := hd_comm.2.1
  have hgd_1p : gd * (1 - p) = gd := hd_comm.2.2
  have h1pp0 : (1 - p) * p = 0 := hp.one_sub_mul_self
  have hp1p0 : p * (1 - p) = 0 := hp.mul_one_sub_self
  have haga : a * ga = ga * a := (commute_drazinInverse a).eq
  have hdgd : d * gd = gd * d := (commute_drazinInverse d).eq
  have hdp_def : dp = 1 - d * gd := drazinSpectralIdempotent_def d
  have hap_def : ap = 1 - a * ga := drazinSpectralIdempotent_def a
  have h1p_dpb : (1 - p) * (dp * b) = dp * b := by
    calc (1 - p) * (dp * b) = (1 - p) * b - ((1 - p) * d) * (gd * b) := by
          rw [hdp_def]; noncomm_ring
      _ = b - d * (gd * b) := by rw [h1pb, h1pd]
      _ = dp * b := by rw [hdp_def]; noncomm_ring
  set z := gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga
  have hz_1p : (1 - p) * z = z := by
    calc (1 - p) * z
        = ((1 - p) * gd) * gd * b * ap + ((1 - p) * (dp * b)) * ga ^ 2 -
            ((1 - p) * gd) * b * ga := by dsimp only [z]; rw [sq]; noncomm_ring
      _ = z := by rw [h1p_gd, h1p_dpb]; simp only [z, sq]
  have hz_p : z * p = z := by
    have hbap : b * ap * p = b * ap := by
      calc b * ap * p = b * p - b * a * (ga * p) := by rw [hap_def]; noncomm_ring
        _ = b - b * a * ga := by rw [hbp, hga_p]
        _ = b * ap := by rw [hap_def]; noncomm_ring
    calc z * p
        = gd ^ 2 * (b * ap * p) + dp * b * ga * (ga * p) - gd * b * (ga * p) := by
          dsimp only [z]; rw [sq]; noncomm_ring
      _ = z := by rw [hbap, hga_p]; simp only [z, sq]; noncomm_ring
  rcases isGroupInvertible_iff.mp ha with ⟨ga', hga'⟩
  have hga_eq : ga' = ga := hga'.eq_drazinInverse
  have haga_a : a * ga * a = a := by
    rw [← hga_eq]; simpa only [pow_one] using hga'.pow_mul_self
  have hga2_a : ga ^ 2 * a = ga := by
    calc ga ^ 2 * a = ga * (ga * a) := by simp only [sq, mul_assoc]
      _ = ga * (a * ga) := by rw [haga]
      _ = ga := by rw [← mul_assoc, drazinInverse_mul_self a]
  rcases isGroupInvertible_iff.mp hd with ⟨gd', hgd'⟩
  have hgd_eq : gd' = gd := hgd'.eq_drazinInverse
  have hdgd_d : d * gd * d = d := by
    rw [← hgd_eq]; simpa only [pow_one] using hgd'.pow_mul_self
  have hdp_d : d * dp = 0 := by
    rw [hdp_def, mul_sub, mul_one, hdgd, ← mul_assoc, hdgd_d, sub_self]
  have hd_gd2 : d * gd ^ 2 = gd := by
    calc d * gd ^ 2 = (d * gd) * gd := by simp only [sq, mul_assoc]
      _ = (gd * d) * gd := by rw [hdgd]
      _ = gd := drazinInverse_mul_self d
  have hap_a : ap * a = 0 := by
    rw [hap_def, sub_mul, one_mul, haga_a, sub_self]
  have hza : z * a = dp * b * ga - gd * b * ga * a := by
    calc z * a
        = gd ^ 2 * b * (ap * a) + dp * b * (ga ^ 2 * a) - gd * b * ga * a := by
          dsimp only [z]; noncomm_ring
      _ = dp * b * ga - gd * b * ga * a := by rw [hap_a, mul_zero, zero_add, hga2_a]
  have hdz : d * z = gd * b * ap - d * gd * b * ga := by
    calc d * z
        = (d * gd ^ 2) * b * ap + (d * dp) * b * ga ^ 2 - d * gd * b * ga := by
          dsimp only [z]; noncomm_ring
      _ = gd * b * ap - d * gd * b * ga := by rw [hd_gd2, hdp_d, zero_mul, zero_mul, add_zero]
  have hxw : x * w = a * ga + dp * b * ga + gd * b * ap + d * gd := by
    have hmid : b * ga + d * z = dp * b * ga + gd * b * ap := by
      rw [hdz, hdp_def]; noncomm_ring
    calc x * w = (a + b + d) * (ga + z + gd) := by rw [hx_dec]
      _ = a * ga + a * z + a * gd + b * ga + b * z + b * gd +
            d * ga + d * z + d * gd := by noncomm_ring
      _ = a * ga + (b * ga + d * z) + d * gd := by
          rw [corner_mul_eq_zero hp1p0 hap hz_1p, corner_mul_eq_zero hp1p0 hap h1p_gd,
            corner_mul_eq_zero hp1p0 hbp hz_1p, corner_mul_eq_zero hp1p0 hbp h1p_gd,
            corner_mul_eq_zero h1pp0 hd1p hp_ga]
          abel
      _ = a * ga + dp * b * ga + gd * b * ap + d * gd := by rw [hmid]; abel
  have hwx : w * x = a * ga + dp * b * ga + gd * b * ap + d * gd := by
    have hmid : z * a + gd * b = dp * b * ga + gd * b * ap := by
      rw [hza, hap_def, haga]; noncomm_ring
    calc w * x = (ga + z + gd) * (a + b + d) := by rw [hx_dec]
      _ = ga * a + ga * b + ga * d + z * a + z * b + z * d +
            gd * a + gd * b + gd * d := by noncomm_ring
      _ = ga * a + (z * a + gd * b) + gd * d := by
          rw [corner_mul_eq_zero hp1p0 hga_p h1pb, corner_mul_eq_zero hp1p0 hga_p h1pd,
            corner_mul_eq_zero hp1p0 hz_p h1pb, corner_mul_eq_zero hp1p0 hz_p h1pd,
            corner_mul_eq_zero h1pp0 hgd_1p hpa]
          abel
      _ = a * ga + dp * b * ga + gd * b * ap + d * gd := by rw [hmid, haga, hdgd]; abel
  exact ⟨hxw, hwx, hz_1p, hz_p⟩

private lemma isDrazinInverseOf_peirce_witness {p x : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p))
    (hd : IsGroupInvertible ((1 - p) * x * (1 - p)))
    (hzero : drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
      drazinSpectralIdempotent (p * x * p) = 0) :
    IsDrazinInverseOf x
      (drazinInverse (p * x * p) +
        (drazinInverse ((1 - p) * x * (1 - p)) ^ 2 * ((1 - p) * x * p) *
            drazinSpectralIdempotent (p * x * p) +
          drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
            drazinInverse (p * x * p) ^ 2 -
          drazinInverse ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
            drazinInverse (p * x * p)) +
        drazinInverse ((1 - p) * x * (1 - p)))
      1 := by
  set a := p * x * p
  set b := (1 - p) * x * p
  set d := (1 - p) * x * (1 - p)
  set ga := drazinInverse a
  set gd := drazinInverse d
  set ap := drazinSpectralIdempotent a
  set dp := drazinSpectralIdempotent d
  set z := gd ^ 2 * b * ap + dp * b * ga ^ 2 - gd * b * ga
  set w := ga + z + gd
  obtain ⟨hxw_val, hwx_val, hz_1p, hz_p⟩ := peirce_witness_products hp hpx ha hd
  have hxw : x * w = a * ga + dp * b * ga + gd * b * ap + d * gd := hxw_val
  have hx_dec : x = a + b + d := peirce_lower_decomp hpx
  have hp1 : IsIdempotentElem (1 - p) := hp.one_sub
  have h1pd : (1 - p) * d = d := by simp only [d, ← mul_assoc, hp1.eq]
  have h1pb : (1 - p) * b = b := by simp only [b, ← mul_assoc, hp1.eq]
  have hbp : b * p = b := by simp only [b, mul_assoc, hp.eq]
  have hga_p : ga * p = ga := (peirce_diag_drazin_top (by simp only [a, ← mul_assoc, hp.eq])
    (by simp only [a, mul_assoc, hp.eq])).2.2
  have hd_comm := peirce_diag_drazin_top h1pd (by simp only [d, mul_assoc, hp1.eq])
  have h1p_gd : (1 - p) * gd = gd := hd_comm.2.1
  have hgd_1p : gd * (1 - p) = gd := hd_comm.2.2
  have h1pp0 : (1 - p) * p = 0 := hp.one_sub_mul_self
  have hp1p0 : p * (1 - p) = 0 := hp.mul_one_sub_self
  have haga : a * ga = ga * a := (commute_drazinInverse a).eq
  have hga_a_ga : ga * a * ga = ga := drazinInverse_mul_self a
  have hgd_d_gd : gd * d * gd = gd := drazinInverse_mul_self d
  have hdp_def : dp = 1 - d * gd := drazinSpectralIdempotent_def d
  have hap_def : ap = 1 - a * ga := drazinSpectralIdempotent_def a
  have h1p_dpb : (1 - p) * (dp * b) = dp * b := by
    calc (1 - p) * (dp * b) = (1 - p) * b - ((1 - p) * d) * (gd * b) := by
          rw [hdp_def]; noncomm_ring
      _ = b - d * (gd * b) := by rw [h1pb, h1pd]
      _ = dp * b := by rw [hdp_def]; noncomm_ring
  rcases isGroupInvertible_iff.mp ha with ⟨ga', hga'⟩
  have hga_eq : ga' = ga := hga'.eq_drazinInverse
  have haga_a : a * ga * a = a := by
    rw [← hga_eq]; simpa only [pow_one] using hga'.pow_mul_self
  have hap_a : ap * a = 0 := by rw [hap_def, sub_mul, one_mul, haga_a, sub_self]
  have hga2_a : ga ^ 2 * a = ga := by
    calc ga ^ 2 * a = ga * (ga * a) := by simp only [sq, mul_assoc]
      _ = ga * (a * ga) := by rw [haga]
      _ = ga := by rw [← mul_assoc, hga_a_ga]
  rcases isGroupInvertible_iff.mp hd with ⟨gd', hgd'⟩
  have hgd_eq : gd' = gd := hgd'.eq_drazinInverse
  have hdgd_d : d * gd * d = d := by
    rw [← hgd_eq]; simpa only [pow_one] using hgd'.pow_mul_self
  have hga_b : ga * b = 0 := corner_mul_eq_zero hp1p0 hga_p h1pb
  have hga_d : ga * d = 0 := corner_mul_eq_zero hp1p0 hga_p h1pd
  have hga_gd : ga * gd = 0 := corner_mul_eq_zero hp1p0 hga_p h1p_gd
  have hgd_a : gd * a = 0 := corner_mul_eq_zero h1pp0 hgd_1p
    (by simp only [a, ← mul_assoc, hp.eq])
  have hzd : z * d = 0 := corner_mul_eq_zero hp1p0 hz_p h1pd
  have hza : z * a = dp * b * ga - gd * b * ga * a := by
    calc z * a
        = gd ^ 2 * b * (ap * a) + dp * b * (ga ^ 2 * a) - gd * b * ga * a := by
          dsimp only [z]; noncomm_ring
      _ = dp * b * ga - gd * b * ga * a := by rw [hap_a, mul_zero, zero_add, hga2_a]
  have hwxw : w * x * w = w := by
    have h1 : ga * (x * w) = ga := by
      calc ga * (x * w) = ga * (a * ga) + ga * (dp * b) * ga + (ga * gd) * b * ap +
            (ga * d) * gd := by rw [hxw]; noncomm_ring
        _ = ga * a * ga := by
            rw [corner_mul_eq_zero hp1p0 hga_p h1p_dpb, hga_gd, hga_d]; noncomm_ring
        _ = ga := hga_a_ga
    have h2 : z * (x * w) = dp * b * ga ^ 2 - gd * b * ga := by
      calc z * (x * w)
          = z * (a * ga) + z * (dp * b) * ga + (z * gd) * b * ap + (z * d) * gd := by
            rw [hxw]; noncomm_ring
        _ = (z * a) * ga := by
            rw [corner_mul_eq_zero hp1p0 hz_p h1p_dpb,
              corner_mul_eq_zero hp1p0 hz_p h1p_gd, hzd]; noncomm_ring
        _ = (dp * b * ga - gd * b * ga * a) * ga := by rw [hza]
        _ = dp * b * ga ^ 2 - gd * b * (ga * a * ga) := by rw [sq]; noncomm_ring
        _ = dp * b * ga ^ 2 - gd * b * ga := by rw [hga_a_ga]
    have h3 : gd * (x * w) = gd ^ 2 * b * ap + gd := by
      have hgd_dpb : gd * (dp * b) = 0 := by
        rw [← mul_assoc, drazinInverse_mul_drazinSpectralIdempotent d, zero_mul]
      calc gd * (x * w)
          = (gd * a) * ga + gd * (dp * b) * ga + gd * gd * b * ap + (gd * d * gd) := by
            rw [hxw]; noncomm_ring
        _ = gd ^ 2 * b * ap + gd := by
            rw [hgd_a, hgd_dpb, hgd_d_gd]; simp only [sq]; noncomm_ring
    calc w * x * w = (ga + z + gd) * (x * w) := by rw [mul_assoc]
      _ = ga * (x * w) + z * (x * w) + gd * (x * w) := by rw [add_mul, add_mul]
      _ = w := by rw [h1, h2, h3]; simp only [w, z]; abel
  have hxwx : x * w * x = x := by
    have hbap_p : b * ap * p = b * ap := by
      calc b * ap * p = b * p - b * a * (ga * p) := by rw [hap_def]; noncomm_ring
        _ = b - b * a * ga := by rw [hbp, hga_p]
        _ = b * ap := by rw [hap_def]; noncomm_ring
    have h1 : a * ga * x = a := by
      rw [hx_dec, mul_add, mul_add, mul_assoc a ga b, hga_b, mul_zero,
        mul_assoc a ga d, hga_d, mul_zero, add_zero, add_zero, haga_a]
    have h2 : dp * b * ga * x = dp * b := by
      calc dp * b * ga * x
          = dp * b * ga * a + dp * b * (ga * b) + dp * b * (ga * d) := by
            rw [hx_dec]; noncomm_ring
        _ = dp * b * (1 - ap) := by rw [hga_b, hga_d, hap_def, haga]; noncomm_ring
        _ = dp * b := by rw [mul_sub, mul_one, hzero, sub_zero]
    have h3 : gd * b * ap * x = 0 := by
      calc gd * b * ap * x
          = gd * b * (ap * a) + gd * ((b * ap) * b) + gd * ((b * ap) * d) := by
            rw [hx_dec]; noncomm_ring
        _ = 0 := by
            rw [hap_a, corner_mul_eq_zero hp1p0 hbap_p h1pb,
              corner_mul_eq_zero hp1p0 hbap_p h1pd]; noncomm_ring
    have h4 : d * gd * x = d * gd * b + d := by
      calc d * gd * x = d * (gd * a) + d * gd * b + d * gd * d := by rw [hx_dec]; noncomm_ring
        _ = d * gd * b + d := by rw [hgd_a, hdgd_d]; noncomm_ring
    calc x * w * x = (a * ga * x + dp * b * ga * x + gd * b * ap * x + d * gd * x) := by
          rw [hxw_val, add_mul, add_mul, add_mul]
      _ = a + (dp + d * gd) * b + d := by rw [h1, h2, h3, h4, add_mul]; abel
      _ = x := by rw [hdp_def, sub_add_cancel, one_mul, ← hx_dec]
  exact ⟨hxw_val.trans hwx_val.symm, hwxw, by simpa only [pow_one] using hxwx⟩

private lemma peirce_groupInverse_upper_zero {p x y : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p))
    (hy : IsDrazinInverseOf x y 1) :
    p * y * (1 - p) = 0 := by
  set a := p * x * p
  set d := (1 - p) * x * (1 - p)
  have hp1 : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : p * a = a := by simp only [a, ← mul_assoc, hp.eq]
  have hap : a * p = a := by simp only [a, mul_assoc, hp.eq]
  have h1pd : (1 - p) * d = d := by simp only [d, ← mul_assoc, hp1.eq]
  have hpx_eq : p * x = a := by
    calc p * x = p * x * p + p * x * (1 - p) := by noncomm_ring
      _ = a := by rw [hpx, add_zero]
  have hx1p_eq : x * (1 - p) = d := by
    calc x * (1 - p) = p * x * (1 - p) + (1 - p) * x * (1 - p) := by noncomm_ring
      _ = d := by rw [hpx, zero_add]
  have hyx : y * x = x * y := hy.commute.symm.eq
  have hxyx : x * y * x = x := by simpa only [pow_one] using hy.pow_mul_self
  have hy_sq : x * y ^ 2 = y := by rw [sq, ← mul_assoc, ← hyx, hy.mul_self]
  have hap_inv : drazinInverse a * p = drazinInverse a := (peirce_diag_drazin_top hpa hap).2.2
  rcases isGroupInvertible_iff.mp ha with ⟨ga, hga⟩
  have hga_eq : ga = drazinInverse a := hga.eq_drazinInverse
  have haga : a * ga * a = a := by simpa only [pow_one] using hga.pow_mul_self
  have hg_comm : ga * a = a * ga := hga.commute.symm.eq
  have hpy_abs : (p - a * drazinInverse a) * y = 0 := by
    have hpa_zero : (p - a * drazinInverse a) * a = 0 := by
      rw [sub_mul, hpa, ← hga_eq, haga, sub_self]
    have hpp : (p - a * drazinInverse a) * p = p - a * drazinInverse a := by
      rw [sub_mul, hp.eq, mul_assoc, hap_inv]
    calc (p - a * drazinInverse a) * y
        = (p - a * drazinInverse a) * (x * y ^ 2) := by rw [hy_sq]
      _ = ((p - a * drazinInverse a) * p) * x * y ^ 2 := by rw [hpp]; simp only [mul_assoc]
      _ = ((p - a * drazinInverse a) * (p * x)) * y ^ 2 := by simp only [mul_assoc]
      _ = ((p - a * drazinInverse a) * a) * y ^ 2 := by rw [hpx_eq]
      _ = 0 := by rw [hpa_zero, zero_mul]
  set u := p * y * (1 - p)
  have hu_abs : a * ga * u = u := by
    have h : (p - a * drazinInverse a) * y * (1 - p) = 0 := by rw [hpy_abs, zero_mul]
    have h2 : u - a * drazinInverse a * u = 0 := by
      calc u - a * drazinInverse a * u
          = p * y * (1 - p) - a * (drazinInverse a * p) * y * (1 - p) := by
            dsimp only [u]; simp only [mul_assoc]
        _ = (p - a * drazinInverse a) * y * (1 - p) := by rw [hap_inv]; noncomm_ring
        _ = 0 := h
    rw [hga_eq]; exact (sub_eq_zero.mp h2).symm
  have hau : a * u = u * d := by
    calc a * u = (a * p) * (y * (1 - p)) := by dsimp only [u]; simp only [mul_assoc]
      _ = (p * x) * (y * (1 - p)) := by rw [hap, hpx_eq]
      _ = p * (x * y) * (1 - p) := by simp only [mul_assoc]
      _ = (p * y) * (x * (1 - p)) := by rw [← hyx]; simp only [mul_assoc]
      _ = (p * y) * ((1 - p) * d) := by rw [hx1p_eq, h1pd]
      _ = u * d := by dsimp only [u]; simp only [mul_assoc]
  have ha2u : a ^ 2 * u = 0 := by
    calc a ^ 2 * u = a * (u * d) := by rw [sq, mul_assoc, hau]
      _ = (a * p) * y * ((1 - p) * d) := by dsimp only [u]; simp only [mul_assoc]
      _ = (p * x) * y * ((1 - p) * d) := by rw [hap, hpx_eq]
      _ = p * (x * y * x) * (1 - p) := by rw [h1pd, ← hx1p_eq]; simp only [mul_assoc]
      _ = 0 := by rw [hxyx, hpx]
  calc u = a * ga * u := hu_abs.symm
    _ = ga * a * u := by rw [hg_comm]
    _ = (ga * a * ga) * a * u := by rw [hga.mul_self]
    _ = ga * (ga * a) * a * u := by rw [mul_assoc ga a ga, ← hg_comm]
    _ = ga ^ 2 * (a ^ 2 * u) := by simp only [sq, mul_assoc]
    _ = 0 := by rw [ha2u, mul_zero]

private lemma isGroupInvertible_peirce_mp {p x : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p))
    (hx : IsGroupInvertible x) :
    IsGroupInvertible ((1 - p) * x * (1 - p)) ∧
      drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
        drazinSpectralIdempotent (p * x * p) = 0 := by
  set a := p * x * p
  set b := (1 - p) * x * p
  set d := (1 - p) * x * (1 - p)
  have hp1 : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : p * a = a := by simp only [a, ← mul_assoc, hp.eq]
  have hap : a * p = a := by simp only [a, mul_assoc, hp.eq]
  have h1pd : (1 - p) * d = d := by simp only [d, ← mul_assoc, hp1.eq]
  have hd1p : d * (1 - p) = d := by simp only [d, mul_assoc, hp1.eq]
  have h1pb : (1 - p) * b = b := by simp only [b, ← mul_assoc, hp1.eq]
  have hbp : b * p = b := by simp only [b, mul_assoc, hp.eq]
  have h1pp0 : (1 - p) * p = 0 := hp.one_sub_mul_self
  have hp1p0 : p * (1 - p) = 0 := hp.mul_one_sub_self
  rcases isGroupInvertible_iff.mp hx with ⟨y, hy⟩
  have hyx : y * x = x * y := hy.commute.symm.eq
  have hxyx : x * y * x = x := by simpa only [pow_one] using hy.pow_mul_self
  have hyxy : y * x * y = y := hy.mul_self
  have hpx_eq : p * x = a := by
    calc p * x = p * x * p + p * x * (1 - p) := by noncomm_ring
      _ = a := by rw [hpx, add_zero]
  have hx1p_eq : x * (1 - p) = d := by
    calc x * (1 - p) = p * x * (1 - p) + (1 - p) * x * (1 - p) := by noncomm_ring
      _ = d := by rw [hpx, zero_add]
  have hu0 : p * y * (1 - p) = 0 := peirce_groupInverse_upper_zero hp hpx ha hy
  set y22 := (1 - p) * y * (1 - p)
  have hy22_1p_l : (1 - p) * y22 = y22 := by simp only [y22, ← mul_assoc, hp1.eq]
  have hy1p_diag : y22 = y * (1 - p) := by
    calc (1 - p) * y * (1 - p) = y * (1 - p) - p * y * (1 - p) := by noncomm_ring
      _ = y * (1 - p) := by rw [hu0, sub_zero]
  have hxy_1p : (1 - p) * (x * y) * (1 - p) = x * y * (1 - p) := by
    have hp_xy : p * (x * y) * (1 - p) = 0 := by
      calc p * (x * y) * (1 - p) = (p * x) * (y * (1 - p)) := by simp only [mul_assoc]
        _ = (a * p) * ((1 - p) * y22) := by rw [hpx_eq, hap, ← hy1p_diag, hy22_1p_l]
        _ = a * (p * (1 - p)) * y22 := by simp only [mul_assoc]
        _ = 0 := by rw [hp1p0, mul_zero, zero_mul]
    calc (1 - p) * (x * y) * (1 - p) = x * y * (1 - p) - p * (x * y) * (1 - p) := by noncomm_ring
      _ = x * y * (1 - p) := by rw [hp_xy, sub_zero]
  have hd_inv : IsDrazinInverseOf d y22 1 := by
    rw [isDrazinInverseOf_iff, pow_one]
    have hd_y : d * y22 = x * y * (1 - p) := by
      calc d * y22 = (x * (1 - p)) * y22 := by rw [hx1p_eq]
        _ = x * ((1 - p) * y22) := mul_assoc _ _ _
        _ = x * (y * (1 - p)) := by rw [hy22_1p_l, hy1p_diag]
        _ = x * y * (1 - p) := (mul_assoc _ _ _).symm
    have hy_d : y22 * d = x * y * (1 - p) := by
      calc y22 * d = ((1 - p) * y * ((1 - p) * d)) := by dsimp only [y22]; simp only [mul_assoc]
        _ = (1 - p) * y * (x * (1 - p)) := by rw [h1pd, ← hx1p_eq]
        _ = (1 - p) * (y * x) * (1 - p) := by simp only [mul_assoc]
        _ = x * y * (1 - p) := by rw [hyx, hxy_1p]
    refine ⟨hd_y.trans hy_d.symm, ?_, ?_⟩
    · calc y22 * d * y22
          = ((1 - p) * y * ((1 - p) * d)) * y22 := by dsimp only [y22]; simp only [mul_assoc]
        _ = (1 - p) * (y * x) * ((1 - p) * y22) := by rw [h1pd, ← hx1p_eq]; simp only [mul_assoc]
        _ = (1 - p) * (y * x * y) * (1 - p) := by
            rw [hy22_1p_l, hy1p_diag]; simp only [mul_assoc]
        _ = y22 := by rw [hyxy]
    · calc d * y22 * d = (x * y) * ((1 - p) * d) := by rw [hd_y, mul_assoc]
        _ = (x * y * x) * (1 - p) := by rw [h1pd, ← hx1p_eq]; simp only [mul_assoc]
        _ = d := by rw [hxyx, hx1p_eq]
  have hd_gp : IsGroupInvertible d := ⟨y22, hd_inv⟩
  have hy22_eq : y22 = drazinInverse d := hd_inv.eq_drazinInverse
  have hy_decomp : y = p * y * p + (1 - p) * y * p + y22 := peirce_lower_decomp hu0
  have h1p_x : (1 - p) * x = b + d := by
    calc (1 - p) * x = (1 - p) * x * p + (1 - p) * x * (1 - p) := by noncomm_ring
      _ = b + d := rfl
  have hx_p : x * p = a + b := by
    calc x * p = p * x * p + (1 - p) * x * p := by noncomm_ring
      _ = a + b := rfl
  have hcorner_eq : (b * (p * y * p) + d * ((1 - p) * y * p)) * a + d * y22 * b = b := by
    have hpyp_p : (p * y * p) * p = p * y * p := by simp only [mul_assoc, hp.eq]
    have h21pp_p : ((1 - p) * y * p) * p = (1 - p) * y * p := by simp only [mul_assoc, hp.eq]
    have hy22_a : y22 * a = 0 := corner_mul_eq_zero h1pp0
      (by simp only [y22, mul_assoc, hp1.eq]) (by simp only [a, ← mul_assoc, hp.eq])
    have hb_21p : b * ((1 - p) * y * p) = 0 := corner_mul_eq_zero hp1p0 hbp
      (by simp only [← mul_assoc, hp1.eq])
    have hb_y22 : b * y22 = 0 := corner_mul_eq_zero hp1p0 hbp hy22_1p_l
    have hd_pyp : d * (p * y * p) = 0 := corner_mul_eq_zero h1pp0 hd1p
      (by simp only [← mul_assoc, hp.eq])
    have hleft : (1 - p) * x * y =
        b * (p * y * p) + d * ((1 - p) * y * p) + d * y22 := by
      calc (1 - p) * x * y = (b + d) * (p * y * p + (1 - p) * y * p + y22) := by
            rw [h1p_x, ← hy_decomp]
        _ = b * (p * y * p) + b * ((1 - p) * y * p) + b * y22 +
              (d * (p * y * p) + d * ((1 - p) * y * p) + d * y22) := by noncomm_ring
        _ = b * (p * y * p) + d * ((1 - p) * y * p) + d * y22 := by
            rw [hb_21p, hb_y22, hd_pyp]; abel
    have hmid : (b * (p * y * p) + d * ((1 - p) * y * p) + d * y22) * (a + b) =
        (b * (p * y * p) + d * ((1 - p) * y * p)) * a + d * y22 * b := by
      calc (b * (p * y * p) + d * ((1 - p) * y * p) + d * y22) * (a + b)
          = (b * (p * y * p) + d * ((1 - p) * y * p)) * a +
              b * ((p * y * p) * b) + d * (((1 - p) * y * p) * b) +
              d * (y22 * a) + d * y22 * b := by noncomm_ring
        _ = (b * (p * y * p) + d * ((1 - p) * y * p)) * a + d * y22 * b := by
            rw [corner_mul_eq_zero hp1p0 hpyp_p h1pb, corner_mul_eq_zero hp1p0 h21pp_p h1pb,
              hy22_a]; noncomm_ring
    calc (b * (p * y * p) + d * ((1 - p) * y * p)) * a + d * y22 * b
        = ((1 - p) * x * y) * (x * p) := by rw [hleft, hx_p, hmid]
      _ = (1 - p) * (x * y * x) * p := by simp only [mul_assoc]
      _ = b := by rw [hxyx]
  have ha_ap : a * drazinSpectralIdempotent a = 0 := by
    rcases isGroupInvertible_iff.mp ha with ⟨ga, hga⟩
    have hada : a * drazinInverse a * a = a := by
      rw [← hga.eq_drazinInverse]; simpa only [pow_one] using hga.pow_mul_self
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
      ← mul_assoc, hada, sub_self]
  have h1 : drazinSpectralIdempotent d * b =
      (b * (p * y * p) + d * ((1 - p) * y * p)) * a := by
    rw [drazinSpectralIdempotent_def, sub_mul, one_mul, ← hy22_eq]
    exact sub_eq_of_eq_add hcorner_eq.symm
  exact ⟨hd_gp, by rw [h1, mul_assoc, ha_ap, mul_zero]⟩

/-- Group invertibility criterion for a block lower-triangular Peirce decomposition relative to an
idempotent `p`. -/
theorem isGroupInvertible_peirce_iff {p x : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p)) :
    IsGroupInvertible x ↔
      IsGroupInvertible ((1 - p) * x * (1 - p)) ∧
        drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
          drazinSpectralIdempotent (p * x * p) = 0 :=
  ⟨isGroupInvertible_peirce_mp hp hpx ha,
    fun ⟨hd, hzero⟩ ↦ ⟨_, isDrazinInverseOf_peirce_witness hp hpx ha hd hzero⟩⟩

/-- Explicit group inverse formula for a block lower-triangular Peirce decomposition relative to an
idempotent `p`. -/
theorem drazinInverse_peirce_eq {p x : R} (hp : IsIdempotentElem p)
    (hpx : p * x * (1 - p) = 0) (ha : IsGroupInvertible (p * x * p))
    (hd : IsGroupInvertible ((1 - p) * x * (1 - p)))
    (hzero : drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
      drazinSpectralIdempotent (p * x * p) = 0) :
    drazinInverse x =
      drazinInverse (p * x * p) +
        (drazinInverse ((1 - p) * x * (1 - p)) ^ 2 * ((1 - p) * x * p) *
            drazinSpectralIdempotent (p * x * p) +
          drazinSpectralIdempotent ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
            drazinInverse (p * x * p) ^ 2 -
          drazinInverse ((1 - p) * x * (1 - p)) * ((1 - p) * x * p) *
            drazinInverse (p * x * p)) +
        drazinInverse ((1 - p) * x * (1 - p)) :=
  (isDrazinInverseOf_peirce_witness hp hpx ha hd hzero).eq_drazinInverse.symm

/-- Scaled commutation for group-invertible elements: in any algebra over a commutative ring `K`,
if `a` is group invertible, `l` is a unit of `K`, and `a * b = l • (b * a)`, then
`drazinInverse a * b = (↑hl.unit⁻¹ : K) • (b * drazinInverse a)`. -/
theorem drazinInverse_smul_comm {K : Type*} [CommRing K] [Algebra K R]
    {a b : R} {l : K} (ha : IsGroupInvertible a) (hl : IsUnit l) (hab : a * b = l • (b * a)) :
    drazinInverse a * b = (↑hl.unit⁻¹ : K) • (b * drazinInverse a) := by
  rcases isGroupInvertible_iff.mp ha with ⟨g, hg⟩
  have hg_eq : g = drazinInverse a := hg.eq_drazinInverse
  rw [← hg_eq]
  have haga : a * g * a = a := by simpa only [pow_one] using hg.pow_mul_self
  have hcomm : a * g = g * a := hg.commute.eq
  have hba : b * a = (↑hl.unit⁻¹ : K) • (a * b) := by
    calc b * a = ((↑hl.unit⁻¹ : K) * (hl.unit : K)) • (b * a) := by rw [Units.inv_mul, one_smul]
      _ = (↑hl.unit⁻¹ : K) • (l • (b * a)) := by rw [mul_smul, hl.unit_spec]
      _ = (↑hl.unit⁻¹ : K) • (a * b) := by rw [hab]
  set p := a * g
  have h1p_a : (1 - p) * a = 0 := by rw [sub_mul, one_mul, haga, sub_self]
  have ha_1p : a * (1 - p) = 0 := by rw [mul_sub, mul_one, hcomm, ← mul_assoc, haga, sub_self]
  have h1p_bp : (1 - p) * b * p = 0 := by
    calc (1 - p) * b * p = (1 - p) * (b * a) * g := by simp only [p, mul_assoc]
      _ = (1 - p) * ((↑hl.unit⁻¹ : K) • (a * b)) * g := by rw [hba]
      _ = (↑hl.unit⁻¹ : K) • (((1 - p) * a) * b * g) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = 0 := by rw [h1p_a, zero_mul, zero_mul, smul_zero]
  have hp_b1p : p * b * (1 - p) = 0 := by
    calc p * b * (1 - p) = g * (a * b) * (1 - p) := by simp only [p, hcomm, mul_assoc]
      _ = g * (l • (b * a)) * (1 - p) := by rw [hab]
      _ = l • (g * b * (a * (1 - p))) := by
          simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = 0 := by rw [ha_1p, mul_zero, smul_zero]
  have hp_b : p * b = b * p := by
    have h1 : p * b - p * b * p = 0 := by
      calc p * b - p * b * p = p * b * (1 - p) := by noncomm_ring
        _ = 0 := hp_b1p
    have h2 : b * p - p * b * p = 0 := by
      calc b * p - p * b * p = (1 - p) * b * p := by noncomm_ring
        _ = 0 := h1p_bp
    exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
  have hpg : p * g = g := by rw [hcomm, hg.mul_self]
  have hgp : g * p = g := by dsimp only [p]; rw [← mul_assoc, hg.mul_self]
  have hmul : b * g = l • (g * b) := by
    calc b * g = b * (p * g) := by rw [hpg]
      _ = (p * b) * g := by rw [← mul_assoc, hp_b]
      _ = g * (a * b) * g := by simp only [p, hcomm, mul_assoc]
      _ = g * (l • (b * a)) * g := by rw [hab]
      _ = l • (g * b * p) := by
          dsimp only [p]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
      _ = l • (g * (p * b)) := by rw [mul_assoc, hp_b]
      _ = l • (g * b) := by rw [← mul_assoc, hgp]
  calc g * b = ((↑hl.unit⁻¹ : K) * (hl.unit : K)) • (g * b) := by rw [Units.inv_mul, one_smul]
    _ = (↑hl.unit⁻¹ : K) • ((hl.unit : K) • (g * b)) := mul_smul _ _ _
    _ = (↑hl.unit⁻¹ : K) • (l • (g * b)) := by rw [hl.unit_spec]
    _ = (↑hl.unit⁻¹ : K) • (b * g) := by rw [← hmul]

end RingHelpers

end Papers.arxiv_2306_09779
