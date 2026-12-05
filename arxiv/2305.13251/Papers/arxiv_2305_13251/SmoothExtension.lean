module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Francisco Javier
   Fernández, Fernando Adrián F. Tojo, Carlos Villanueva, "Necessary and sufficient conditions
   for distances on the real line", arXiv:2305.13251 (v1), https://arxiv.org/abs/2305.13251.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2305_13251.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Order.Filter.AtTopBot.Map
import Mathlib.Order.Hom.Set
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.OrderClosed
import Papers.arxiv_2305_13251.SufficientCriteria

/-!
# Smooth Extension of Sufficient Conditions for Distances on the Real Line

Formalization of Section 4.3 of `arXiv:2305.13251v1` (`DR.tex` lines 1698–1752), extending the
sufficient metric criteria `t_1`, `t_2`, and `t_4` via coordinate reparametrization by an
increasing differentiable bijection, using standard Lean axioms.

## Main declarations

- `isDistance_comp_iff`, `posDefOffDiag_comp_iff`, `isSymmetricDist_comp_iff`:
  Remark `obsini` (`DR.tex` lines 1701–1702) on coordinate reparametrization by a bijection.
- `contDiff_abs_rpow_of_lt`, `contDiff_abs_rpow_nat_ceil`, `contDiff_abs_oddPow_rpow_ceil`,
  `contDiff_abs_oddPow_rpow`, `ceil_oddPow_rpow_mono`, `exists_oddPow_rpow_contDiff`:
  Remark L1706 (`DR.tex` lines 1706–1707) on the `C^m` regularity of `|x|^q` and
  `|x^(2n+1)|^p`, monotonicity of the regularity order in `n`, and monotonicity,
  surjectivity, bijectivity, and differentiability of `x ↦ x^(2n+1)`.
- `crossPartial12_comp`, `crossPartialNonnegOn_comp_of_dense`: Lemma `lem1`
  (`DR.tex` lines 1711–1718) propagating H3' from a dense subset `ℝ² \ (Δ ∪ Λ)` to `ℝ² \ Δ`.
- `monotoneAwayFromDiag_comp`, `hasAsymptoticDiffBound_comp`, `hasEqualInfLimits_comp`:
  Lemma `lem2` (`DR.tex` lines 1722–1736) preserving H4A, H4B, and H4D under an increasing
  bijection.
- `isDistance_of_smooth_reparam`: Theorem `t_5` (`DR.tex` lines 1742–1752).
- `signedCbrt`, `cbrtDiffDist`, `isDistance_cbrtDiffDist`,
  `not_differentiableAt_cbrtDiffDist_zero_one`: non-vacuity witness for Theorem `t_5` that is
  not differentiable on `diagSetᶜ`.

## Source correspondence

- `DR.tex` lines 1701–1702: Remark `obsini`.
- `DR.tex` lines 1704–1709: Remark on odd-power reparametrizations and Remark at line 1706.
- `DR.tex` lines 1711–1718: Lemma `lem1`.
- `DR.tex` lines 1722–1736: Lemma `lem2`.
- `DR.tex` lines 1742–1752: Theorem `t_5`.

## Formalization Notes

None for the statements in Section 4.3. In Lemma `lem1` (`DR.tex` line 1711) and Theorem `t_5`
(`DR.tex` line 1742), writing `d ∈ C²(ℝ² \ (Δ ∪ Λ))` means `d` is `C²` in a neighborhood of
each point of `ℝ² \ (Δ ∪ Λ)` (`ContDiffAt ℝ 2 d p`), and the proof of `t_5` (`DR.tex` line
1751) remarks that `d ∘ (h × h)` is continuous globally even though continuity on `Δ` is not
assumed in `t_5` and is not needed by `t_1`, `t_2`, or `t_4`.
-/

public section

namespace Papers.arxiv_2305_13251

open Filter Set Topology

/-! ### Remark `obsini`: invariance under bijections (`DR.tex:1701–1702`) -/

/-- Remark `obsini` (`DR.tex` lines 1701–1702): for a bijection `h : ℝ → ℝ`, `d` is a distance
on `ℝ` if and only if `(x, y) ↦ d(h x, h y)` is a distance on `ℝ`. -/
theorem isDistance_comp_iff {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hh : Function.Bijective h) :
    IsDistance d ↔ IsDistance (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  rw [isDistance_iff, isDistance_iff]
  constructor
  · rintro ⟨hnonneg, hzero, hsymm, htri⟩
    refine ⟨fun x y ↦ hnonneg (h x) (h y), ?_, fun x y ↦ hsymm (h x) (h y),
      fun x y z ↦ htri (h x) (h y) (h z)⟩
    intro x y
    exact (hzero (h x) (h y)).trans hh.injective.eq_iff
  · rintro ⟨hnonneg, hzero, hsymm, htri⟩
    refine ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hh.surjective a
      obtain ⟨y, rfl⟩ := hh.surjective b
      exact hnonneg x y
    · obtain ⟨x, rfl⟩ := hh.surjective a
      obtain ⟨y, rfl⟩ := hh.surjective b
      exact (hzero x y).trans hh.injective.eq_iff.symm
    · obtain ⟨x, rfl⟩ := hh.surjective a
      obtain ⟨y, rfl⟩ := hh.surjective b
      exact hsymm x y
    · obtain ⟨x, rfl⟩ := hh.surjective a
      obtain ⟨y, rfl⟩ := hh.surjective b
      obtain ⟨z, rfl⟩ := hh.surjective c
      exact htri x y z

/-- Remark `obsini` (`DR.tex` lines 1701–1702): a bijection `h : ℝ → ℝ` preserves H1
(`PosDefOffDiag`). -/
theorem posDefOffDiag_comp_iff {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hh : Function.Bijective h) :
    PosDefOffDiag d ↔ PosDefOffDiag (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  rw [posDefOffDiag_iff, posDefOffDiag_iff]
  constructor
  · rintro ⟨hpos, hdiag⟩
    exact ⟨fun x y hne ↦ hpos (h x) (h y) (hh.injective.ne hne), fun x ↦ hdiag (h x)⟩
  · rintro ⟨hpos, hdiag⟩
    refine ⟨fun a b hne ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨x, rfl⟩ := hh.surjective a
      obtain ⟨y, rfl⟩ := hh.surjective b
      exact hpos x y (fun hxy ↦ hne (congrArg h hxy))
    · obtain ⟨x, rfl⟩ := hh.surjective a
      exact hdiag x

/-- Remark `obsini` (`DR.tex` lines 1701–1702): a bijection `h : ℝ → ℝ` preserves H2
(`IsSymmetricDist`). -/
theorem isSymmetricDist_comp_iff {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ} (hh : Function.Bijective h) :
    IsSymmetricDist d ↔ IsSymmetricDist (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  rw [isSymmetricDist_iff, isSymmetricDist_iff]
  constructor
  · intro hsymm x y
    exact hsymm (h x) (h y)
  · intro hsymm a b
    obtain ⟨x, rfl⟩ := hh.surjective a
    obtain ⟨y, rfl⟩ := hh.surjective b
    exact hsymm x y

/-! ### Regularity of `|x|^q` and odd-power reparametrizations (`DR.tex:1704–1709`) -/

private noncomputable def absRpow (q x : ℝ) : ℝ := |x| ^ q

private noncomputable def signedAbsRpow (q x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ q else -((-x) ^ q)

private theorem continuous_absRpow {q : ℝ} (hq : 0 < q) : Continuous (absRpow q) :=
  continuous_abs.rpow_const fun _ ↦ Or.inr hq.le

private theorem continuous_signedAbsRpow {q : ℝ} (hq : 0 < q) :
    Continuous (signedAbsRpow q) := by
  unfold signedAbsRpow
  refine Continuous.if_le ?_ ?_ continuous_const continuous_id fun x hx ↦ ?_
  · exact continuous_id.rpow_const fun _ ↦ Or.inr hq.le
  · exact (continuous_neg.rpow_const fun _ ↦ Or.inr hq.le).neg
  · subst hx
    simp [Real.zero_rpow hq.ne']

private theorem hasDerivAt_signedAbsRpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (signedAbsRpow q) (q * absRpow (q - 1) x) x := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy ↦ ?_)
    (continuous_signedAbsRpow (zero_lt_one.trans hq)).continuousAt
    (continuous_const.mul (continuous_absRpow (sub_pos.mpr hq))).continuousAt x
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : signedAbsRpow q =ᶠ[𝓝 y] fun t ↦ -((-t) ^ q) := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [signedAbsRpow, not_le.mpr ht]
    have hpow : HasDerivAt (fun t ↦ (-t) ^ q) (q * (-y) ^ (q - 1) * (-1)) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hlt.ne))).comp y (hasDerivAt_neg y)
    have hneg : HasDerivAt (fun t ↦ -((-t) ^ q)) (q * absRpow (q - 1) y) y := by
      convert hpow.neg using 1
      rw [absRpow, abs_of_neg hlt]
      ring
    exact hneg.congr_of_eventuallyEq hev
  · have hev : signedAbsRpow q =ᶠ[𝓝 y] fun t ↦ t ^ q := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [signedAbsRpow, ht.le]
    have hpos : HasDerivAt (fun t ↦ t ^ q) (q * absRpow (q - 1) y) y := by
      simpa [absRpow, abs_of_pos hgt] using Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    exact hpos.congr_of_eventuallyEq hev

private theorem hasDerivAt_absRpow {q : ℝ} (hq : 1 < q) (x : ℝ) :
    HasDerivAt (absRpow q) (q * signedAbsRpow (q - 1) x) x := by
  refine hasDerivAt_of_hasDerivAt_of_ne' (x := 0) (fun y hy ↦ ?_)
    (continuous_absRpow (zero_lt_one.trans hq)).continuousAt
    (continuous_const.mul (continuous_signedAbsRpow (sub_pos.mpr hq))).continuousAt x
  rcases lt_or_gt_of_ne hy with hlt | hgt
  · have hev : absRpow q =ᶠ[𝓝 y] fun t ↦ (-t) ^ q := by
      filter_upwards [Iio_mem_nhds hlt] with t ht
      simp [absRpow, abs_of_neg ht]
    have hpow : HasDerivAt (fun t ↦ (-t) ^ q) (q * (-y) ^ (q - 1) * (-1)) y :=
      (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.mpr hlt.ne))).comp y (hasDerivAt_neg y)
    have hneg : HasDerivAt (fun t ↦ (-t) ^ q) (q * signedAbsRpow (q - 1) y) y := by
      convert hpow using 1
      simp [signedAbsRpow, not_le.mpr hlt]
    exact hneg.congr_of_eventuallyEq hev
  · have hev : absRpow q =ᶠ[𝓝 y] fun t ↦ t ^ q := by
      filter_upwards [Ioi_mem_nhds hgt] with t ht
      simp [absRpow, abs_of_pos ht]
    have hpos : HasDerivAt (fun t ↦ t ^ q) (q * signedAbsRpow (q - 1) y) y := by
      simpa [signedAbsRpow, hgt.le] using Real.hasDerivAt_rpow_const (Or.inl hgt.ne')
    exact hpos.congr_of_eventuallyEq hev

private theorem contDiff_absRpow_and_signedAbsRpow (m : ℕ) :
    ∀ q : ℝ, (m : ℝ) < q → ContDiff ℝ m (absRpow q) ∧ ContDiff ℝ m (signedAbsRpow q) := by
  induction m with
  | zero =>
    intro q hq
    rw [Nat.cast_zero] at hq
    exact ⟨contDiff_zero.mpr (continuous_absRpow hq),
      contDiff_zero.mpr (continuous_signedAbsRpow hq)⟩
  | succ m ihm =>
    intro q hq
    have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hq_succ : (m : ℝ) + 1 < q := by simpa using hq
    have hq1 : 1 < q := by linarith
    have hqm : (m : ℝ) < q - 1 := by linarith
    obtain ⟨habs_m, hsigned_m⟩ := ihm (q - 1) hqm
    constructor
    · rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_absRpow hq1 x).differentiableAt, by simp, ?_⟩
      have hderiv : deriv (absRpow q) = fun x ↦ q * signedAbsRpow (q - 1) x :=
        funext fun x ↦ (hasDerivAt_absRpow hq1 x).deriv
      rw [hderiv]
      exact contDiff_const.mul hsigned_m
    · rw [Nat.cast_add_one, contDiff_succ_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_signedAbsRpow hq1 x).differentiableAt, by simp, ?_⟩
      have hderiv : deriv (signedAbsRpow q) = fun x ↦ q * absRpow (q - 1) x :=
        funext fun x ↦ (hasDerivAt_signedAbsRpow hq1 x).deriv
      rw [hderiv]
      exact contDiff_const.mul habs_m

/-- For every `m : ℕ` and `q : ℝ` with `(m : ℝ) < q`, the function `x ↦ |x| ^ q` is `C^m` on
`ℝ` (`DR.tex` lines 1706–1707). -/
theorem contDiff_abs_rpow_of_lt {m : ℕ} {q : ℝ} (hm : (m : ℝ) < q) :
    ContDiff ℝ m (fun x : ℝ ↦ |x| ^ q) :=
  (contDiff_absRpow_and_signedAbsRpow m q hm).1

private theorem abs_oddPow_rpow_eq (n : ℕ) (p x : ℝ) :
    |x ^ (2 * n + 1)| ^ p = |x| ^ (((2 * n + 1 : ℕ) : ℝ) * p) := by
  rw [abs_pow, Real.rpow_natCast_mul (abs_nonneg x)]

/-- Remark (`DR.tex` lines 1706–1707): for `p > 0` and any `m < (2n + 1)p`, the function
`x ↦ |x ^ (2n + 1)| ^ p` is `C^m` on `ℝ`. -/
theorem contDiff_abs_rpow_nat_ceil {p : ℝ} {n : ℕ} {m : ℕ} (_hp : 0 < p)
    (hm : (m : ℝ) < ((2 * n + 1 : ℕ) : ℝ) * p) :
    ContDiff ℝ m (fun x : ℝ ↦ |x ^ (2 * n + 1)| ^ p) := by
  simpa only [abs_oddPow_rpow_eq] using contDiff_abs_rpow_of_lt hm

/-- Remark (`DR.tex` lines 1706–1707): for `p > 0` and `n : ℕ`, the function
`x ↦ |x ^ (2n + 1)| ^ p` belongs to `C^m(ℝ)` for `m = ⌈(2n + 1)p⌉ - 1`. -/
theorem contDiff_abs_oddPow_rpow_ceil {p : ℝ} (hp : 0 < p) (n : ℕ) :
    ContDiff ℝ (Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) - 1)
      (fun x : ℝ ↦ |x ^ (2 * n + 1)| ^ p) := by
  have hpos : 0 < ((2 * n + 1 : ℕ) : ℝ) * p := by positivity
  have hceil_pos : 0 < Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) := Nat.ceil_pos.mpr hpos
  have hlt_ceil : Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) - 1 <
      Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) := Nat.sub_lt hceil_pos one_pos
  have hm : ((Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) - 1 : ℕ) : ℝ) <
      ((2 * n + 1 : ℕ) : ℝ) * p := Nat.lt_ceil.mp hlt_ceil
  exact contDiff_abs_rpow_nat_ceil hp hm

/-- Remark (`DR.tex` lines 1706–1707): whenever `(2n + 1)p > 2` with `p > 0`, the function
`x ↦ |x ^ (2n + 1)| ^ p` is `C²` on `ℝ`. -/
theorem contDiff_abs_oddPow_rpow {p : ℝ} {n : ℕ} (hp : 0 < p)
    (hnp : 2 < ((2 * n + 1 : ℕ) : ℝ) * p) :
    ContDiff ℝ 2 (fun x : ℝ ↦ |x ^ (2 * n + 1)| ^ p) :=
  contDiff_abs_rpow_nat_ceil hp (by simpa using hnp)

/-- Remark (`DR.tex` lines 1706–1707): for `p > 0`, the regularity order `⌈(2n + 1)p⌉ - 1`
is non-decreasing in `n`. -/
theorem ceil_oddPow_rpow_mono {p : ℝ} (hp : 0 < p) :
    Monotone (fun n : ℕ ↦ Nat.ceil (((2 * n + 1 : ℕ) : ℝ) * p) - 1) := by
  intro a b hab
  refine Nat.sub_le_sub_right (Nat.ceil_mono ?_) 1
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le

/-- Remark (`DR.tex` lines 1704–1707): for any `p > 0` and any `m : ℕ`, choosing `n`
sufficiently large makes `x ↦ |x ^ (2n + 1)| ^ p` of class `C^m` on `ℝ`. -/
theorem exists_oddPow_rpow_contDiff {p : ℝ} (hp : 0 < p) (m : ℕ) :
    ∃ n : ℕ, ContDiff ℝ m (fun x : ℝ ↦ |x ^ (2 * n + 1)| ^ p) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((m : ℝ) / p)
  refine ⟨n, contDiff_abs_rpow_nat_ceil hp ?_⟩
  have hm_lt : (m : ℝ) < (n : ℝ) * p := (div_lt_iff₀ hp).mp hn
  have hle : (n : ℝ) * p ≤ ((2 * n + 1 : ℕ) : ℝ) * p :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hp.le
  exact hm_lt.trans_le hle

/-- Every odd-power coordinate map `x ↦ x ^ (2n + 1)` on `ℝ` is strictly increasing. -/
theorem strictMono_odd_pow (n : ℕ) : StrictMono (fun x : ℝ ↦ x ^ (2 * n + 1)) :=
  (odd_two_mul_add_one n).strictMono_pow

/-- Every odd-power coordinate map `x ↦ x ^ (2n + 1)` on `ℝ` is surjective. -/
theorem surjective_odd_pow (n : ℕ) : Function.Surjective (fun x : ℝ ↦ x ^ (2 * n + 1)) := by
  intro y
  have hm : ((2 * n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rcases le_or_gt 0 y with hy | hy
  · refine ⟨y ^ ((2 * n + 1 : ℕ) : ℝ)⁻¹, ?_⟩
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy, inv_mul_cancel₀ hm, Real.rpow_one]
  · refine ⟨-((-y) ^ ((2 * n + 1 : ℕ) : ℝ)⁻¹), ?_⟩
    dsimp only
    rw [(odd_two_mul_add_one n).neg_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (neg_pos.mpr hy).le, inv_mul_cancel₀ hm, Real.rpow_one, neg_neg]

/-- Every odd-power coordinate map `x ↦ x ^ (2n + 1)` on `ℝ` is bijective. -/
theorem bijective_odd_pow (n : ℕ) : Function.Bijective (fun x : ℝ ↦ x ^ (2 * n + 1)) :=
  ⟨(strictMono_odd_pow n).injective, surjective_odd_pow n⟩

/-- Every odd-power coordinate map `x ↦ x ^ (2n + 1)` on `ℝ` is differentiable. -/
theorem differentiable_odd_pow (n : ℕ) : Differentiable ℝ (fun x : ℝ ↦ x ^ (2 * n + 1)) :=
  differentiable_pow (2 * n + 1)

/-! ### Lemma `lem1`: cross-partial nonnegativity (`DR.tex:1711–1718`) -/

/-- Chain rule for the cross partial derivative `∂₁₂(d ∘ (h × h))(x, y)` (`DR.tex` line 1717).
Only differentiability of `h` at `x` and `y` is needed when `d` is `C²` at `(h x, h y)`. -/
theorem crossPartial12_comp {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ} {x y : ℝ}
    (hd : ContDiffAt ℝ 2 d (h x, h y)) (hhx : DifferentiableAt ℝ h x)
    (hhy : DifferentiableAt ℝ h y) :
    crossPartial12 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) (x, y) =
      deriv h x * deriv h y * crossPartial12 d (h x, h y) := by
  have hev_cd : ∀ᶠ t in 𝓝 y, ContDiffAt ℝ 2 d (h x, h t) :=
    (continuousAt_const.prodMk hhy.continuousAt).eventually (hd.eventually (by decide))
  have hev_p1 : (fun t ↦ partial1 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) (x, t)) =ᶠ[𝓝 y]
      fun t ↦ deriv h x * partial1 d (h x, h t) := by
    filter_upwards [hev_cd] with t ht
    have hdiff_d : DifferentiableAt ℝ d (h x, h t) := ht.differentiableAt (by norm_num)
    have hslice : HasDerivAt (fun u : ℝ ↦ d (u, h t)) (partial1 d (h x, h t)) (h x) := by
      have hline : HasDerivAt (fun u : ℝ ↦ (u, h t)) (1, 0) (h x) :=
        (hasDerivAt_id (h x)).prodMk (hasDerivAt_const (h x) (h t))
      have hcomp := hdiff_d.hasFDerivAt.comp_hasDerivAt (h x) hline
      rwa [← partial1_eq_fderiv hdiff_d] at hcomp
    have hcomp : HasDerivAt (fun s : ℝ ↦ d (h s, h t))
        (partial1 d (h x, h t) * deriv h x) x :=
      hslice.comp x hhx.hasDerivAt
    rw [partial1_def, hcomp.deriv, mul_comm]
  have hp1_cd : ContDiffAt ℝ 1 (partial1 d) (h x, h y) := contDiffAt_one_partial1 hd
  have hp1_diff : DifferentiableAt ℝ (partial1 d) (h x, h y) :=
    hp1_cd.differentiableAt (by norm_num)
  have hline_y : HasDerivAt (fun t : ℝ ↦ (h x, h t)) (0, deriv h y) y :=
    (hasDerivAt_const y (h x)).prodMk hhy.hasDerivAt
  have hcomp_y : HasDerivAt (fun t : ℝ ↦ partial1 d (h x, h t))
      (fderiv ℝ (partial1 d) (h x, h y) (0, deriv h y)) y :=
    hp1_diff.hasFDerivAt.comp_hasDerivAt y hline_y
  have hval : fderiv ℝ (partial1 d) (h x, h y) (0, deriv h y) =
      deriv h y * crossPartial12 d (h x, h y) := by
    have hsmul : ((0 : ℝ), deriv h y) = deriv h y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hsmul, map_smul, smul_eq_mul, ← partial2_eq_fderiv hp1_diff, ← crossPartial12_def]
  have hmul : HasDerivAt (fun t ↦ deriv h x * partial1 d (h x, h t))
      (deriv h x * (deriv h y * crossPartial12 d (h x, h y))) y := by
    rw [← hval]
    exact hcomp_y.const_mul (deriv h x)
  rw [crossPartial12_def, partial2_def, hev_p1.deriv_eq, hmul.deriv, mul_assoc]

/-- Lemma `lem1` (`DR.tex` lines 1711–1718): if `d` is `C²` at every point of the dense subset
`diagSetᶜ \ Λ` with `∂₁₂ d ≥ 0` there, and `h : ℝ → ℝ` is an increasing differentiable
bijection such that `d ∘ (h × h)` is `C²` on `diagSetᶜ`, then `∂₁₂ (d ∘ (h × h)) ≥ 0` on
`diagSetᶜ`. -/
theorem crossPartialNonnegOn_comp_of_dense {d : ℝ × ℝ → ℝ} {Λ : Set (ℝ × ℝ)} {h : ℝ → ℝ}
    (hd_reg : ∀ p ∈ diagSetᶜ \ Λ, ContDiffAt ℝ 2 d p)
    (hdense : diagSetᶜ ⊆ closure (diagSetᶜ \ Λ))
    (hh_mono : StrictMono h) (hh_surj : Function.Surjective h)
    (hh_diff : Differentiable ℝ h)
    (hcomp_reg : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) diagSetᶜ)
    (hcross : CrossPartialNonnegOn d (diagSetᶜ \ Λ)) :
    CrossPartialNonnegOn (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) diagSetᶜ := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_mono hh_surj
  let φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := e.toHomeomorph.prodCongr e.toHomeomorph
  have hφ_apply : ∀ p : ℝ × ℝ, φ p = (h p.1, h p.2) := fun _ ↦ rfl
  let S : Set (ℝ × ℝ) := φ ⁻¹' (diagSetᶜ \ Λ)
  have hS_nonneg : ∀ p ∈ S, 0 ≤ crossPartial12 (fun q : ℝ × ℝ ↦ d (h q.1, h q.2)) p := by
    intro ⟨x, y⟩ hp
    have hp' : (h x, h y) ∈ diagSetᶜ \ Λ := hp
    rw [crossPartial12_comp (hd_reg (h x, h y) hp') (hh_diff x) (hh_diff y)]
    have hx_nonneg : 0 ≤ deriv h x := hh_mono.monotone.deriv_nonneg
    have hy_nonneg : 0 ≤ deriv h y := hh_mono.monotone.deriv_nonneg
    have hd_nonneg : 0 ≤ crossPartial12 d (h x, h y) :=
      (crossPartialNonnegOn_iff d (diagSetᶜ \ Λ)).mp hcross (h x, h y) hp'
    exact mul_nonneg (mul_nonneg hx_nonneg hy_nonneg) hd_nonneg
  have hdiag_pre : diagSetᶜ = φ ⁻¹' diagSetᶜ := by
    ext ⟨x, y⟩
    simp [hφ_apply, hh_mono.injective.eq_iff]
  have hclosure : diagSetᶜ ⊆ closure S := by
    intro p hp
    have hp' : φ p ∈ diagSetᶜ := by rwa [hdiag_pre] at hp
    have hp_clos : φ p ∈ closure (diagSetᶜ \ Λ) := hdense hp'
    rwa [← φ.preimage_closure]
  rw [crossPartialNonnegOn_iff]
  intro q hq
  have hq_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) q :=
    hcomp_reg.contDiffAt (isOpen_compl_diagSet.mem_nhds hq)
  have hcont : ContinuousAt (crossPartial12 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2))) q :=
    continuousAt_crossPartial12 hq_cd
  have hne : (𝓝[S] q).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hclosure hq)
  exact ge_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hS_nonneg)

/-! ### Lemma `lem2`: invariance of H4A, H4B, and H4D (`DR.tex:1722–1736`) -/

/-- Lemma `lem2`, part 1 (`DR.tex` lines 1722–1724): an increasing bijection `h : ℝ → ℝ`
preserves hypothesis H4A (`MonotoneAwayFromDiag`). -/
theorem monotoneAwayFromDiag_comp {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hh_mono : StrictMono h) (_hh_surj : Function.Surjective h)
    (hmono : MonotoneAwayFromDiag d) :
    MonotoneAwayFromDiag (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  rw [monotoneAwayFromDiag_iff] at hmono ⊢
  intro a
  obtain ⟨hanti, hmon⟩ := hmono (h a)
  refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
  · exact hanti (hh_mono hx) (hh_mono hy) (hh_mono.monotone hxy)
  · exact hmon (hh_mono hx) (hh_mono hy) (hh_mono.monotone hxy)

/-- Lemma `lem2`, part 2 (`DR.tex` lines 1722, 1725): an increasing bijection `h : ℝ → ℝ`
preserves hypothesis H4B (`HasAsymptoticDiffBound`). -/
theorem hasAsymptoticDiffBound_comp {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hh_mono : StrictMono h) (hh_surj : Function.Surjective h)
    (hbound : HasAsymptoticDiffBound d) :
    HasAsymptoticDiffBound (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_mono hh_surj
  rw [hasAsymptoticDiffBound_iff] at hbound ⊢
  intro a b hab
  obtain ⟨Lpos, Lneg, htop, hbot, hle⟩ := hbound (h a) (h b) (hh_mono hab)
  exact ⟨Lpos, Lneg, htop.comp e.tendsto_atTop, hbot.comp e.tendsto_atBot, hle⟩

/-- Lemma `lem2`, part 3 (`DR.tex` lines 1722, 1726): an increasing bijection `h : ℝ → ℝ`
preserves hypothesis H4D (`HasEqualInfLimits`). -/
theorem hasEqualInfLimits_comp {d : ℝ × ℝ → ℝ} {h : ℝ → ℝ}
    (hh_mono : StrictMono h) (hh_surj : Function.Surjective h)
    (hlim : HasEqualInfLimits d) :
    HasEqualInfLimits (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) := by
  let e : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective h hh_mono hh_surj
  rw [hasEqualInfLimits_iff] at hlim ⊢
  intro c
  obtain ⟨L, hbot, htop⟩ := hlim (h c)
  exact ⟨L, hbot.comp e.tendsto_atBot, htop.comp e.tendsto_atTop⟩

/-! ### Theorem `t_5`: smooth-reparametrization criterion (`DR.tex:1742–1752`) -/

/-- Theorem `t_5` (`DR.tex` lines 1742–1752): if `d` is `C²` with `∂₁₂ d ≥ 0` on a dense subset
`diagSetᶜ \ Λ` of `diagSetᶜ`, satisfies H1 (`PosDefOffDiag`), H2 (`IsSymmetricDist`), and at
least one of H4A, H4B, or H4D, and admits an increasing differentiable bijection `h : ℝ → ℝ`
such that `(x, y) ↦ d(h x, h y)` is `C²` on `diagSetᶜ`, then `d` is a distance on `ℝ`. -/
theorem isDistance_of_smooth_reparam {d : ℝ × ℝ → ℝ} {Λ : Set (ℝ × ℝ)} {h : ℝ → ℝ}
    (hd_reg : ∀ p ∈ diagSetᶜ \ Λ, ContDiffAt ℝ 2 d p)
    (hdense : diagSetᶜ ⊆ closure (diagSetᶜ \ Λ))
    (hh_mono : StrictMono h) (hh_surj : Function.Surjective h)
    (hh_diff : Differentiable ℝ h)
    (hcomp_reg : ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ d (h p.1, h p.2)) diagSetᶜ)
    (hpos : PosDefOffDiag d) (hsymm : IsSymmetricDist d)
    (hcross : CrossPartialNonnegOn d (diagSetᶜ \ Λ))
    (h4 : MonotoneAwayFromDiag d ∨ HasAsymptoticDiffBound d ∨ HasEqualInfLimits d) :
    IsDistance d := by
  have hh_bij : Function.Bijective h := ⟨hh_mono.injective, hh_surj⟩
  let d' : ℝ × ℝ → ℝ := fun p ↦ d (h p.1, h p.2)
  have hpos' : PosDefOffDiag d' := (posDefOffDiag_comp_iff hh_bij).mp hpos
  have hsymm' : IsSymmetricDist d' := (isSymmetricDist_comp_iff hh_bij).mp hsymm
  have hcross' : CrossPartialNonnegOn d' diagSetᶜ :=
    crossPartialNonnegOn_comp_of_dense hd_reg hdense hh_mono hh_surj hh_diff hcomp_reg hcross
  have hd' : IsDistance d' := by
    rcases h4 with h4a | h4b | h4d
    · exact isDistance_of_monotoneAwayFromDiag hcomp_reg hpos' hsymm' hcross'
        (monotoneAwayFromDiag_comp hh_mono hh_surj h4a)
    · exact isDistance_of_hasAsymptoticDiffBound hcomp_reg hpos' hsymm' hcross'
        (hasAsymptoticDiffBound_comp hh_mono hh_surj h4b)
    · exact isDistance_of_hasEqualInfLimits hcomp_reg hpos' hsymm' hcross'
        (hasEqualInfLimits_comp hh_mono hh_surj h4d)
  exact (isDistance_comp_iff hh_bij).mpr hd'

/-! ### Non-vacuity witness for Theorem `t_5`: `cbrtDiffDist` -/

/-- Signed cube root `x ↦ sgn(x) |x|^(1/3)` on `ℝ`. -/
noncomputable def signedCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

/-- Function-level unfolding lemma for `signedCbrt`. -/
theorem signedCbrt_def :
    signedCbrt = fun x : ℝ ↦ if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) := by
  rfl

/-- Evaluation formula for `signedCbrt`. -/
@[simp]
theorem signedCbrt_apply (x : ℝ) :
    signedCbrt x = if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) := by
  rfl

/-- Cube-root cancellation along `x ↦ x ^ 3`. -/
theorem signedCbrt_cube (x : ℝ) : signedCbrt (x ^ 3) = x := by
  rw [signedCbrt_apply]
  rcases le_or_gt 0 x with hx | hx
  · have hpow : 0 ≤ x ^ 3 := pow_nonneg hx 3
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpow h), ← Real.rpow_natCast, ← Real.rpow_mul hx]
    norm_num
  · have hneg : ¬ 0 ≤ x ^ 3 := not_le.mpr ((odd_two_mul_add_one 1).pow_neg_iff.mpr hx)
    have hx_neg : 0 ≤ -x := (neg_pos.mpr hx).le
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hneg), show -(x ^ 3) = (-x) ^ 3 by ring,
      ← Real.rpow_natCast, ← Real.rpow_mul hx_neg]
    norm_num

/-- `signedCbrt` is strictly increasing on `ℝ`. -/
theorem strictMono_signedCbrt : StrictMono signedCbrt := by
  intro x y hxy
  rw [signedCbrt_apply, signedCbrt_apply]
  rcases le_or_gt 0 x with hx | hx
  · have hy : 0 ≤ y := hx.trans hxy.le
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
    exact Real.rpow_lt_rpow hx hxy (by norm_num)
  · rcases le_or_gt 0 y with hy | hy
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hy h)]
      have h1 : 0 < (-x) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (neg_pos.mpr hx) _
      have h2 : 0 ≤ y ^ (1 / 3 : ℝ) := Real.rpow_nonneg hy _
      linarith
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hy))]
      have hlt : -y < -x := neg_lt_neg hxy
      have hrpow : (-y) ^ (1 / 3 : ℝ) < (-x) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (neg_pos.mpr hy).le hlt (by norm_num)
      linarith

private theorem contDiffAt_signedCbrt_of_ne {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 signedCbrt t := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · have hev : signedCbrt =ᶠ[𝓝 t] fun u ↦ -((-u) ^ (1 / 3 : ℝ)) := by
      filter_upwards [Iio_mem_nhds hlt] with u hu
      rw [signedCbrt_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hu))]
    have hpow : ContDiffAt ℝ 2 (fun u : ℝ ↦ (-u) ^ (1 / 3 : ℝ)) t :=
      (Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.mpr ht)).comp t contDiff_neg.contDiffAt
    exact hpow.neg.congr_of_eventuallyEq hev
  · have hev : signedCbrt =ᶠ[𝓝 t] fun u ↦ u ^ (1 / 3 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with u hu
      rw [signedCbrt_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hu.le h)]
    exact (Real.contDiffAt_rpow_const_of_ne ht).congr_of_eventuallyEq hev

/-- Non-vacuity witness for Theorem `t_5`: `d(x, y) = |signedCbrt y - signedCbrt x|`, which is
non-differentiable along `{x = 0} ∪ {y = 0}` off `Δ`, yet `C²` off `Δ` after reparametrizing by
`x ↦ x ^ 3`. -/
noncomputable def cbrtDiffDist (p : ℝ × ℝ) : ℝ :=
  |signedCbrt p.2 - signedCbrt p.1|

/-- Function-level unfolding lemma for `cbrtDiffDist`. -/
theorem cbrtDiffDist_def :
    cbrtDiffDist = fun p : ℝ × ℝ ↦ |signedCbrt p.2 - signedCbrt p.1| := by
  rfl

/-- Evaluation formula for `cbrtDiffDist`. -/
@[simp]
theorem cbrtDiffDist_apply (p : ℝ × ℝ) :
    cbrtDiffDist p = |signedCbrt p.2 - signedCbrt p.1| := by
  rfl

private theorem contDiffOn_cbrtDiffDist_comp :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ cbrtDiffDist (p.1 ^ (2 * 1 + 1), p.2 ^ (2 * 1 + 1)))
      diagSetᶜ := by
  have heq : (fun p : ℝ × ℝ ↦ cbrtDiffDist (p.1 ^ (2 * 1 + 1), p.2 ^ (2 * 1 + 1))) =
      fun p : ℝ × ℝ ↦ |p.2 - p.1| := by
    ext p
    have h3 : (2 * 1 + 1 : ℕ) = 3 := rfl
    rw [cbrtDiffDist_apply, h3, signedCbrt_cube, signedCbrt_cube]
  rw [heq]
  intro p hp
  rcases lt_or_gt_of_ne (mem_compl_diagSet.mp hp) with hlt | hgt
  · have hev : (fun q : ℝ × ℝ ↦ |q.2 - q.1|) =ᶠ[𝓝 p] fun q ↦ q.2 - q.1 := by
      filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with q hq
      exact abs_of_pos (sub_pos.mpr hq)
    exact ((contDiff_snd.sub contDiff_fst).contDiffAt.congr_of_eventuallyEq
      hev).contDiffWithinAt
  · have hev : (fun q : ℝ × ℝ ↦ |q.2 - q.1|) =ᶠ[𝓝 p] fun q ↦ q.1 - q.2 := by
      filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with q hq
      rw [abs_of_neg (sub_neg.mpr hq), neg_sub]
    exact ((contDiff_fst.sub contDiff_snd).contDiffAt.congr_of_eventuallyEq
      hev).contDiffWithinAt

/-- Non-vacuity witness for Theorem `t_5`: `cbrtDiffDist` is a distance on `ℝ`. -/
theorem isDistance_cbrtDiffDist : IsDistance cbrtDiffDist := by
  let Λ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 = 0 ∨ p.2 = 0}
  refine isDistance_of_smooth_reparam (Λ := Λ) (h := fun x : ℝ ↦ x ^ (2 * 1 + 1))
    ?_ ?_ (strictMono_odd_pow 1) (surjective_odd_pow 1) (differentiable_odd_pow 1)
    contDiffOn_cbrtDiffDist_comp ?_ ?_ ?_ (Or.inl ?_)
  · rintro ⟨x, y⟩ ⟨hdiag, hΛ⟩
    have hne : x ≠ y := mem_compl_diagSet.mp hdiag
    have hx0 : x ≠ 0 := fun hx ↦ hΛ (Or.inl hx)
    have hy0 : y ≠ 0 := fun hy ↦ hΛ (Or.inr hy)
    have hf : ContDiffAt ℝ 2 signedCbrt x := contDiffAt_signedCbrt_of_ne hx0
    have hg : ContDiffAt ℝ 2 signedCbrt y := contDiffAt_signedCbrt_of_ne hy0
    have hdiff : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ signedCbrt q.2 - signedCbrt q.1) (x, y) :=
      (hg.comp (x, y) contDiffAt_snd).sub (hf.comp (x, y) contDiffAt_fst)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hev : cbrtDiffDist =ᶠ[𝓝 (x, y)] fun q : ℝ × ℝ ↦ signedCbrt q.2 - signedCbrt q.1 := by
        filter_upwards [(isOpen_lt continuous_fst continuous_snd).mem_nhds hlt] with q hq
        rw [cbrtDiffDist_apply, abs_of_pos (sub_pos.mpr (strictMono_signedCbrt hq))]
      exact hdiff.congr_of_eventuallyEq hev
    · have hev : cbrtDiffDist =ᶠ[𝓝 (x, y)]
          fun q : ℝ × ℝ ↦ -(signedCbrt q.2 - signedCbrt q.1) := by
        filter_upwards [(isOpen_lt continuous_snd continuous_fst).mem_nhds hgt] with q hq
        rw [cbrtDiffDist_apply, abs_of_neg (sub_neg.mpr (strictMono_signedCbrt hq))]
      exact hdiff.neg.congr_of_eventuallyEq hev
  · rintro ⟨x, y⟩ hxy
    have hne : x ≠ y := mem_compl_diagSet.mp hxy
    let seq : ℕ → ℝ × ℝ := fun k ↦ (x + 1 / ((k : ℝ) + 1), y + 2 / ((k : ℝ) + 1))
    have hinv1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hinv2 : Tendsto (fun k : ℕ ↦ (2 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht1 : Tendsto (fun k : ℕ ↦ x + 1 / ((k : ℝ) + 1)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add hinv1
    have ht2 : Tendsto (fun k : ℕ ↦ y + 2 / ((k : ℝ) + 1)) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add hinv2
    have htend : Tendsto seq atTop (𝓝 (x, y)) := ht1.prodMk_nhds ht2
    have hev_diag : ∀ᶠ k in atTop, seq k ∈ diagSetᶜ := by
      have hsub : Tendsto (fun k : ℕ ↦ (seq k).1 - (seq k).2) atTop (𝓝 (x - y)) := ht1.sub ht2
      exact (hsub.eventually_ne (sub_ne_zero.mpr hne)).mono fun k hk ↦
        mem_compl_diagSet.mpr (sub_ne_zero.mp hk)
    have hev_x : ∀ᶠ k in atTop, (seq k).1 ≠ 0 := by
      by_cases hx : x = 0
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        simp only [seq, hx, zero_add]
        positivity
      · exact ht1.eventually_ne hx
    have hev_y : ∀ᶠ k in atTop, (seq k).2 ≠ 0 := by
      by_cases hy : y = 0
      · refine Filter.Eventually.of_forall fun k ↦ ?_
        simp only [seq, hy, zero_add]
        positivity
      · exact ht2.eventually_ne hy
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [hev_diag, hev_x, hev_y] with k hk_d hk_x hk_y
    refine ⟨hk_d, fun hmem ↦ ?_⟩
    rcases hmem with h1 | h2
    · exact hk_x h1
    · exact hk_y h2
  · rw [posDefOffDiag_iff]
    refine ⟨fun x y hne ↦ ?_, fun x ↦ by simp⟩
    rw [cbrtDiffDist_apply, abs_pos, sub_ne_zero]
    exact (strictMono_signedCbrt.injective.ne hne).symm
  · rw [isSymmetricDist_iff]
    intro x y
    rw [cbrtDiffDist_apply, cbrtDiffDist_apply, abs_sub_comm]
  · rw [crossPartialNonnegOn_iff]
    rintro ⟨x, y⟩ ⟨hdiag, hΛ⟩
    have hne : x ≠ y := mem_compl_diagSet.mp hdiag
    have hx0 : x ≠ 0 := fun hx ↦ hΛ (Or.inl hx)
    have hdiff_x : DifferentiableAt ℝ signedCbrt x :=
      (contDiffAt_signedCbrt_of_ne hx0).differentiableAt (by norm_num)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hp1 : (fun t ↦ partial1 cbrtDiffDist (x, t)) =ᶠ[𝓝 y] fun _ ↦ -deriv signedCbrt x := by
        filter_upwards [Ioi_mem_nhds hlt] with t ht
        have hs : (fun s ↦ cbrtDiffDist (s, t)) =ᶠ[𝓝 x] fun s ↦ signedCbrt t - signedCbrt s := by
          filter_upwards [Iio_mem_nhds ht] with s hs
          rw [cbrtDiffDist_apply, abs_of_pos (sub_pos.mpr (strictMono_signedCbrt hs))]
        rw [partial1_def, hs.deriv_eq, (hdiff_x.hasDerivAt.const_sub (signedCbrt t)).deriv]
      rw [crossPartial12_def, partial2_def, hp1.deriv_eq, deriv_const]
    · have hp1 : (fun t ↦ partial1 cbrtDiffDist (x, t)) =ᶠ[𝓝 y] fun _ ↦ deriv signedCbrt x := by
        filter_upwards [Iio_mem_nhds hgt] with t ht
        have hs : (fun s ↦ cbrtDiffDist (s, t)) =ᶠ[𝓝 x] fun s ↦ signedCbrt s - signedCbrt t := by
          filter_upwards [Ioi_mem_nhds ht] with s hs
          rw [cbrtDiffDist_apply, abs_of_neg (sub_neg.mpr (strictMono_signedCbrt hs)), neg_sub]
        rw [partial1_def, hs.deriv_eq, (hdiff_x.hasDerivAt.sub_const (signedCbrt t)).deriv]
      rw [crossPartial12_def, partial2_def, hp1.deriv_eq, deriv_const]
  · rw [monotoneAwayFromDiag_iff]
    intro a
    refine ⟨fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_⟩
    · have hxa : signedCbrt x ≤ signedCbrt a := (strictMono_signedCbrt hx).le
      have hya : signedCbrt y ≤ signedCbrt a := (strictMono_signedCbrt hy).le
      have hxy' : signedCbrt x ≤ signedCbrt y := strictMono_signedCbrt.monotone hxy
      dsimp only
      rw [cbrtDiffDist_apply, cbrtDiffDist_apply, abs_of_nonneg (sub_nonneg.mpr hya),
        abs_of_nonneg (sub_nonneg.mpr hxa)]
      linarith
    · have hax : signedCbrt a ≤ signedCbrt x := (strictMono_signedCbrt hx).le
      have hay : signedCbrt a ≤ signedCbrt y := (strictMono_signedCbrt hy).le
      have hxy' : signedCbrt x ≤ signedCbrt y := strictMono_signedCbrt.monotone hxy
      dsimp only
      rw [cbrtDiffDist_apply, cbrtDiffDist_apply, abs_of_nonpos (sub_nonpos.mpr hax),
        abs_of_nonpos (sub_nonpos.mpr hay)]
      linarith

/-- `cbrtDiffDist` is not differentiable at `(0, 1) ∈ diagSetᶜ`, witnessing that Theorem `t_5`
applies strictly beyond the `C²(diagSetᶜ)` scope of `t_1`–`t_4`. -/
theorem not_differentiableAt_cbrtDiffDist_zero_one :
    ¬ DifferentiableAt ℝ cbrtDiffDist (0, 1) := by
  intro hdiff
  have hline : DifferentiableAt ℝ (fun x : ℝ ↦ cbrtDiffDist (x, (1 : ℝ))) (0 : ℝ) :=
    DifferentiableAt.comp (g := cbrtDiffDist) (f := fun x : ℝ ↦ (x, (1 : ℝ))) 0 hdiff
      (differentiableAt_id.prodMk (differentiableAt_const (1 : ℝ)))
  have hev :
      (fun x : ℝ ↦ cbrtDiffDist (x, 1)) =ᶠ[𝓝 0] fun x : ℝ ↦ signedCbrt 1 - signedCbrt x := by
    filter_upwards [Iio_mem_nhds (zero_lt_one' ℝ)] with x hx
    rw [cbrtDiffDist_apply, abs_of_pos (sub_pos.mpr (strictMono_signedCbrt hx))]
  have hsub : DifferentiableAt ℝ (fun x : ℝ ↦ signedCbrt 1 - signedCbrt x) 0 :=
    hline.congr_of_eventuallyEq hev.symm
  have hsc : DifferentiableAt ℝ signedCbrt 0 := by
    have hneg :
        DifferentiableAt ℝ (fun x : ℝ ↦ -(signedCbrt 1 - signedCbrt x) + signedCbrt 1) 0 :=
      hsub.neg.add (differentiableAt_const _)
    convert hneg using 1
    ext x
    ring
  have hL : HasDerivAt signedCbrt (deriv signedCbrt 0) 0 := hsc.hasDerivAt
  let u : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹ ^ 3
  have hu_pos : ∀ k : ℕ, 0 < u k := fun k ↦ by positivity
  have hu_tend : Tendsto u atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Filter.Eventually.of_forall fun k ↦ (hu_pos k).ne'⟩
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [u] using hinv.pow 3
  have hslope : Tendsto (fun k : ℕ ↦ (u k)⁻¹ • (signedCbrt (u k) - signedCbrt 0)) atTop
      (𝓝 (deriv signedCbrt 0)) := by
    simpa only [Function.comp_def, zero_add] using hL.tendsto_slope_zero.comp hu_tend
  have hslope_eq : (fun k : ℕ ↦ (u k)⁻¹ • (signedCbrt (u k) - signedCbrt 0)) =
      fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2 := by
    ext k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h0 : signedCbrt 0 = 0 := by simp [signedCbrt_apply, Real.zero_rpow]
    have hcube : signedCbrt (u k) = ((k : ℝ) + 1)⁻¹ := signedCbrt_cube ((k : ℝ) + 1)⁻¹
    rw [hcube, h0, sub_zero, smul_eq_mul]
    simp only [u]
    field_simp
  rw [hslope_eq] at hslope
  have hlin : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have htop : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ ↦ ?_) hlin
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  exact not_tendsto_nhds_of_tendsto_atTop htop (deriv signedCbrt 0) hslope

end Papers.arxiv_2305_13251

end
