module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang,
"Tail bounds for Multivariate Random Tensor Means", arXiv:2308.06478 (v1),
https://arxiv.org/abs/2308.06478. Original paper copyright (c) 2023 Shih-Yu Chang,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated, verified, and formalized in Lean 4 (with statement repairs documented in
README.md#formalization-notes); no endorsement by the original author is implied.
See README.md.
-/

public import TauCeti.Analysis.Matrix.Rpow

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Kantorovich Constants and Reverse Loewner Power Inequalities

For positive definite Hermitian matrices over an `RCLike` scalar field `𝕜` (which canonically model
even-order complex tensors $\mathcal{A} \in \mathbb{C}^{I_1 \times \dots \times I_N \times I_1
\times \dots \times I_N}$ equipped with the order-$N$ Einstein product $\star_N$ by taking index
type `n = ∀ j : Fin N, Fin (I j)`), this module formalizes the generalized Kantorovich constants,
their algebraic and analytic properties, the scalar Mond–Pečarić secant-ratio bounds, the
congruence-conjugation reverse power inequalities (together with a concrete `2 × 2` counterexample
to the unscaled contraction statement), and the multivariate Mond–Pečarić matrix power inequality.

## Main declarations

- `kantorovichFunConst`, `kantorovichFunConst_def`,
  `kantorovichPowFunConst`, `kantorovichPowFunConst_def`,
  `kantorovichPowFunConst_eq`, `kantorovichConst`, `kantorovichConst_def`,
  `kantorovichConst_eq`, `kantorovichConst_one_right`, `kantorovichConst_self`,
  `kantorovichPowFunConst_self`, `kantorovichFunConst_rpow_self`.
- `one_lt_kantorovichConst`, `one_le_kantorovichConst`, `kantorovichConst_pos`,
  `kantorovichConst_comm`, `kantorovichConst_mul_left`, `kantorovichConst_inv_swap`,
  `kantorovichConst_two`, `kantorovichConst_two_lt_div`.
- `rpow_le_secant_of_mem_Icc`, `secant_mul_le_kantorovichConst`.
- `conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge`,
  `conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq`,
  `not_conj_rpow_le_kantorovichConst_of_sq_le_one_fin_two`.
- `sum_smul_rpow_le_kantorovichConst_smul_rpow_sum`,
  `exists_noncomm_mond_pecaric_witness_fin_two`.

## Source correspondence

Formalizes the first half of Section 7 ("Tail bounds for Multivariate Random Tensor Means Based on
Reverse Ando-Hiai Type Inequalities") of `arXiv:2308.06478v1`:

- Eq. (132): `kantorovichFunConst`,
  `kantorovichFunConst_def`.
- Eq. (133): `kantorovichPowFunConst`,
  `kantorovichPowFunConst_def`, `kantorovichPowFunConst_eq`.
- Eq. (134) and surrounding properties:
  `kantorovichConst`, `kantorovichConst_def`, `kantorovichConst_eq`,
  `kantorovichConst_one_right`, `kantorovichConst_self`, `kantorovichPowFunConst_self`,
  `kantorovichFunConst_rpow_self`, `one_lt_kantorovichConst`, `one_le_kantorovichConst`,
  `kantorovichConst_pos`, `kantorovichConst_comm`, `kantorovichConst_mul_left`,
  `kantorovichConst_inv_swap`, `kantorovichConst_two`,
  `kantorovichConst_two_lt_div`, `rpow_le_secant_of_mem_Icc`,
  `secant_mul_le_kantorovichConst`.
- Lemma 10 (Eq. 135):
  `conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq`,
  `conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge`,
  `not_conj_rpow_le_kantorovichConst_of_sq_le_one_fin_two`.
- Lemma 11 (Eq. 138):
  `sum_smul_rpow_le_kantorovichConst_smul_rpow_sum`,
  `exists_noncomm_mond_pecaric_witness_fin_two`.

## Formalization Notes

1. **Denominator capitalization in Eq. (132) (Section 7, `arXiv:2308.06478v1`)**:
   The denominator `p(mF(M) - Mf(m))` writes `F(M)` as a typographical slip for `f(M)` (as
   confirmed by Eqs. 133–134 immediately following). `kantorovichFunConst` uses `f M`.
2. **Continuous boundary extension at `p = 1` and `m = M`**:
   In Eq. (134), the raw ratio formula has a removable `0 / 0`
   indeterminacy at `p = 1` and at `M = m`; `kantorovichConst` sets the limiting value `1` on
   `p = 1 ∨ M = m`, matching the `p ≥ 1` and `m I ⪯ A_i ⪯ M I` hypotheses of Theorems 5 and 6.
3. **Contraction vs. expansion hypothesis in Lemma 10 (`arXiv:2308.06478v1`)**:
   Lemma 10 assumes `B ^ 2 ≤ 1` (`\mathcal{B}^2 \preceq \mathcal{I}`) and asserts
   `B * A ^ p * B ≤ K(M, m, p) • (B * A * B) ^ p` for `p > 1`. Because the left-hand side scales of
   degree `2` in `B` while the right-hand side scales of degree `2 * p > 2`, the unscaled inequality
   fails for contractions (`not_conj_rpow_le_kantorovichConst_of_sq_le_one_fin_two`): the
   secant intercept `b = (M * m ^ p - m * M ^ p) / (M - m)` is strictly negative, so bounding
   `b • B ^ 2 ≤ b • 1` requires the expansion condition `1 ≤ B ^ 2` (matching Hiai, Seo, and Wada,
   *Linear Algebra Appl.* 579 (2019), Lemma 5.1), formalized in
   `conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq`. For general positive
   definite `B` satisfying `β • 1 ≤ B ^ 2` (`0 < β`), the sharp constant acquires the factor
   `β ^ (-(p - 1))` (`conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge`).
-/

public section

open Matrix Set
open scoped BigOperators MatrixOrder ComplexOrder

namespace Papers.arxiv_2308_06478

/-! ### Generalized Kantorovich Constants and Scalar Mond–Pečarić Bounds -/

section KantorovichConstants

/-- Generalized Kantorovich constant $K(M, m, f, p)$ associated with an interval $[m, M]$, a real
function `f : ℝ → ℝ`, and an exponent `p : ℝ`:
$$K(M, m, f, p) = \frac{m f(M) - M f(m)}{(p - 1)(M - m)}
  \left(\frac{(p - 1)(f(M) - f(m))}{p (m f(M) - M f(m))}\right)^p.$$ -/
@[nolint defsWithUnderscore]
noncomputable def kantorovichFunConst (M m : ℝ) (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  ((m * f M - M * f m) / ((p - 1) * (M - m))) *
    (((p - 1) * (f M - f m)) / (p * (m * f M - M * f m))) ^ p

/-- Definitional expansion of `kantorovichFunConst`. -/
lemma kantorovichFunConst_def (M m : ℝ) (f : ℝ → ℝ) (p : ℝ) :
    kantorovichFunConst M m f p =
      ((m * f M - M * f m) / ((p - 1) * (M - m))) *
        (((p - 1) * (f M - f m)) / (p * (m * f M - M * f m))) ^ p := by
  rfl

/-- Two-exponent Kantorovich power constant $K(M, m, t^q, p)$ obtained by specializing
`kantorovichFunConst` to the power function `t ↦ t ^ q`. -/
@[nolint defsWithUnderscore]
noncomputable def kantorovichPowFunConst (M m q p : ℝ) : ℝ :=
  kantorovichFunConst M m (fun t : ℝ ↦ t ^ q) p

/-- Definitional expansion of `kantorovichPowFunConst`. -/
lemma kantorovichPowFunConst_def (M m q p : ℝ) :
    kantorovichPowFunConst M m q p = kantorovichFunConst M m (fun t : ℝ ↦ t ^ q) p := by
  rfl

/-- Explicit algebraic formula for the two-exponent Kantorovich power constant
`kantorovichPowFunConst`. -/
theorem kantorovichPowFunConst_eq (M m q p : ℝ) :
    kantorovichPowFunConst M m q p =
      ((m * M ^ q - M * m ^ q) / ((p - 1) * (M - m))) *
        (((p - 1) * (M ^ q - m ^ q)) / (p * (m * M ^ q - M * m ^ q))) ^ p := by
  rfl

/-- Classical power Kantorovich constant $K(M, m, p)$ associated with positive spectral bounds
$0 < m \le M$ and real exponent $p$: equal to
$$\frac{m M^p - M m^p}{(p - 1)(M - m)}
  \left(\frac{(p - 1)(M^p - m^p)}{p (m M^p - M m^p)}\right)^p$$
when $p \ne 1$ and $M \ne m$, and extended continuously by `1` at the removable singularities
$p = 1$ and $M = m$. -/
@[nolint defsWithUnderscore]
noncomputable def kantorovichConst (M m p : ℝ) : ℝ :=
  if p = 1 ∨ M = m then 1 else
    ((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) *
      (((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))) ^ p

/-- Definitional expansion of `kantorovichConst`. -/
lemma kantorovichConst_def (M m p : ℝ) :
    kantorovichConst M m p =
      if p = 1 ∨ M = m then 1 else
        ((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) *
          (((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))) ^ p := by
  rfl

/-- Explicit algebraic formula for `kantorovichConst M m p` away from `p = 1` and `M = m`. -/
theorem kantorovichConst_eq {M m p : ℝ} (hp : p ≠ 1) (hMm : M ≠ m) :
    kantorovichConst M m p =
      ((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) *
        (((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))) ^ p := by
  simp [kantorovichConst_def, hp, hMm]

/-- Boundary value of `kantorovichConst` at exponent `p = 1`. -/
@[simp, grind =]
theorem kantorovichConst_one_right (M m : ℝ) : kantorovichConst M m 1 = 1 := by
  simp [kantorovichConst_def]

/-- Boundary value of `kantorovichConst` on a degenerate spectral interval `m = M`. -/
@[simp, grind =]
theorem kantorovichConst_self (m p : ℝ) : kantorovichConst m m p = 1 := by
  simp [kantorovichConst_def]

/-- When `q = p ≠ 1` and `M ≠ m`, `kantorovichPowFunConst` reduces to `kantorovichConst`. -/
theorem kantorovichPowFunConst_self {M m p : ℝ} (hp : p ≠ 1) (hMm : M ≠ m) :
    kantorovichPowFunConst M m p p = kantorovichConst M m p := by
  rw [kantorovichPowFunConst_eq, kantorovichConst_eq hp hMm]

/-- Specializing `kantorovichFunConst` to `t ↦ t ^ p` (`p ≠ 1`, `M ≠ m`) yields
`kantorovichConst`. -/
theorem kantorovichFunConst_rpow_self {M m p : ℝ} (hp : p ≠ 1) (hMm : M ≠ m) :
    kantorovichFunConst M m (fun t : ℝ ↦ t ^ p) p = kantorovichConst M m p := by
  rw [kantorovichFunConst_def, kantorovichConst_eq hp hMm]

private lemma sub_rpow_pos {M m q : ℝ} (hm : 0 < m) (hMm : m < M) (hq : 0 < q) :
    0 < M ^ q - m ^ q :=
  sub_pos.mpr (Real.rpow_lt_rpow hm.le hMm hq)

private lemma mul_rpow_sub_mul_rpow_eq {M m : ℝ} (p : ℝ) (hm : 0 < m) (hM : 0 < M) :
    m * M ^ p - M * m ^ p = m * M * (M ^ (p - 1) - m ^ (p - 1)) := by
  have hMp : M ^ p = M * M ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hM, Real.rpow_one]
  have hmp : m ^ p = m * m ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring]
    rw [Real.rpow_add hm, Real.rpow_one]
  rw [hMp, hmp]; ring

private lemma mul_rpow_sub_mul_rpow_pos {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p) :
    0 < m * M ^ p - M * m ^ p := by
  have hM : 0 < M := hm.trans hMm
  rw [mul_rpow_sub_mul_rpow_eq p hm hM]
  exact mul_pos (mul_pos hm hM) (sub_rpow_pos hm hMm (sub_pos.mpr hp))

private lemma kantorovich_ratio_pos {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p) :
    0 < ((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hnum : 0 < M ^ p - m ^ p := sub_rpow_pos hm hMm hp0
  have hden : 0 < m * M ^ p - M * m ^ p := mul_rpow_sub_mul_rpow_pos hm hMm hp
  positivity

private lemma kantorovich_lead_pos {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p) :
    0 < (m * M ^ p - M * m ^ p) / ((p - 1) * (M - m)) :=
  div_pos (mul_rpow_sub_mul_rpow_pos hm hMm hp) (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hMm))

private lemma mul_sub_le_rpow {r p : ℝ} (hr : 0 ≤ r) (hp : 1 < p) :
    p * r - (p - 1) ≤ r ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := r - 1) (by linarith) hp.le
  rw [show 1 + (r - 1) = r by ring] at h
  linarith

private lemma mul_sub_lt_rpow {r p : ℝ} (hr : 0 ≤ r) (hr1 : r ≠ 1) (hp : 1 < p) :
    p * r - (p - 1) < r ^ p := by
  have h := one_add_mul_self_lt_rpow_one_add (s := r - 1) (by linarith) (sub_ne_zero.mpr hr1) hp
  rw [show 1 + (r - 1) = r by ring] at h
  linarith

/-- For `0 < m < M` and `1 < p`, the power Kantorovich constant satisfies
`1 < kantorovichConst M m p`. -/
theorem one_lt_kantorovichConst {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p) :
    1 < kantorovichConst M m p := by
  have hM : 0 < M := hm.trans hMm
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hden : 0 < m * M ^ p - M * m ^ p := mul_rpow_sub_mul_rpow_pos hm hMm hp
  set q0 : ℝ := ((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))
  have hq0 : 0 < q0 := kantorovich_ratio_pos hm hMm hp
  set r : ℝ := q0 * m
  have hr : 0 < r := mul_pos hq0 hm
  have hr_lt : r < 1 := by
    have hu1 : 1 < M / m := (one_lt_div hm).mpr hMm
    have hpow := mul_sub_lt_rpow (by positivity : 0 ≤ M / m) hu1.ne' hp
    rw [Real.div_rpow hM.le hm.le] at hpow
    have hmp : 0 < m ^ p := Real.rpow_pos_of_pos hm p
    have hmul := mul_lt_mul_of_pos_right hpow (mul_pos hm hmp)
    have hl : (p * (M / m) - (p - 1)) * (m * m ^ p) =
        p * M * m ^ p - (p - 1) * m * m ^ p := by
      field_simp [hm.ne']
    have hr' : M ^ p / m ^ p * (m * m ^ p) = m * M ^ p := by
      field_simp [hmp.ne']
    rw [hl, hr'] at hmul
    have hlt : (p - 1) * (M ^ p - m ^ p) * m < p * (m * M ^ p - M * m ^ p) := by linarith
    rw [show r = (p - 1) * (M ^ p - m ^ p) * m / (p * (m * M ^ p - M * m ^ p)) by
      dsimp only [r, q0]; ring]
    exact (div_lt_one (mul_pos hp0 hden)).mpr hlt
  set C : ℝ := (m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))
  have hC : 0 < C := kantorovich_lead_pos hm hMm hp
  have hstrict := mul_lt_mul_of_pos_left (mul_sub_lt_rpow hr.le hr_lt.ne hp) hC
  have hlhs : C * (p * r - (p - 1)) = m ^ p := by
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hMm_ne : M - m ≠ 0 := (sub_pos.mpr hMm).ne'
    dsimp only [C, r, q0]
    field_simp [hp1_ne, hMm_ne, hp0.ne', hden.ne']
    ring
  have hrhs : C * r ^ p = kantorovichConst M m p * m ^ p := by
    rw [show r ^ p = q0 ^ p * m ^ p from Real.mul_rpow hq0.le hm.le,
      kantorovichConst_eq hp.ne' hMm.ne']
    dsimp only [C, q0]; ring
  rw [hlhs, hrhs] at hstrict
  exact (lt_mul_iff_one_lt_left (Real.rpow_pos_of_pos hm p)).mp hstrict

/-- For `0 < m ≤ M` and `1 ≤ p`, `1 ≤ kantorovichConst M m p`. -/
theorem one_le_kantorovichConst {M m p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p) :
    1 ≤ kantorovichConst M m p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · simp
  · rcases eq_or_lt_of_le hmM with rfl | hmM_lt
    · simp
    · exact (one_lt_kantorovichConst hm hmM_lt hp_lt).le

/-- For `0 < m ≤ M` and `1 ≤ p`, `kantorovichConst M m p` is strictly positive. -/
theorem kantorovichConst_pos {M m p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p) :
    0 < kantorovichConst M m p :=
  zero_lt_one.trans_le (one_le_kantorovichConst hm hmM hp)

/-- Positive scalar homogeneity of `kantorovichConst` of degree zero: scaling both endpoints
`M` and `m` by `c > 0` leaves `kantorovichConst` invariant. -/
theorem kantorovichConst_mul_left {M m p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p)
    {c : ℝ} (hc : 0 < c) :
    kantorovichConst (c * M) (c * m) p = kantorovichConst M m p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · simp
  rcases eq_or_lt_of_le hmM with rfl | hMm
  · simp
  have hM : 0 < M := hm.trans hMm
  have hcM : (c * M) ^ p = c ^ p * M ^ p := Real.mul_rpow hc.le hM.le
  have hcm : (c * m) ^ p = c ^ p * m ^ p := Real.mul_rpow hc.le hm.le
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  set q0 : ℝ := ((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))
  have hq0 : 0 < q0 := kantorovich_ratio_pos hm hMm hp_lt
  have hfirst : (c * m * (c * M) ^ p - c * M * (c * m) ^ p) / ((p - 1) * (c * M - c * m)) =
      c ^ p * ((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) := by
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp_lt).ne'
    have hMm_ne : M - m ≠ 0 := (sub_pos.mpr hMm).ne'
    rw [hcM, hcm]
    field_simp [hc.ne', hp1_ne, hMm_ne]
  have hbase : ((p - 1) * ((c * M) ^ p - (c * m) ^ p)) /
      (p * (c * m * (c * M) ^ p - c * M * (c * m) ^ p)) = c⁻¹ * q0 := by
    have hp0_ne : p ≠ 0 := (zero_lt_one.trans hp_lt).ne'
    have hden_ne : m * M ^ p - M * m ^ p ≠ 0 := (mul_rpow_sub_mul_rpow_pos hm hMm hp_lt).ne'
    dsimp only [q0]
    rw [hcM, hcm]
    field_simp [hc.ne', hcp.ne', hp0_ne, hden_ne]
  rw [kantorovichConst_eq hp_lt.ne' (mul_lt_mul_of_pos_left hMm hc).ne',
    kantorovichConst_eq hp_lt.ne' hMm.ne', hfirst, hbase,
    Real.mul_rpow (inv_pos.mpr hc).le hq0.le, Real.inv_rpow hc.le]
  dsimp only [q0]
  field_simp [hcp.ne']

/-- Symmetry of `kantorovichConst` in its two endpoints `M` and `m`. -/
theorem kantorovichConst_comm (M m p : ℝ) :
    kantorovichConst m M p = kantorovichConst M m p := by
  by_cases hp : p = 1
  · subst hp; simp
  by_cases hMm : M = m
  · subst hMm; simp
  rw [kantorovichConst_eq hp (Ne.symm hMm), kantorovichConst_eq hp hMm]
  have h1 : (M * m ^ p - m * M ^ p) / ((p - 1) * (m - M)) =
      (m * M ^ p - M * m ^ p) / ((p - 1) * (M - m)) := by
    rw [show M * m ^ p - m * M ^ p = -(m * M ^ p - M * m ^ p) by ring,
      show (p - 1) * (m - M) = -((p - 1) * (M - m)) by ring, neg_div_neg_eq]
  have h2 : (p - 1) * (m ^ p - M ^ p) / (p * (M * m ^ p - m * M ^ p)) =
      (p - 1) * (M ^ p - m ^ p) / (p * (m * M ^ p - M * m ^ p)) := by
    rw [show (p - 1) * (m ^ p - M ^ p) = -((p - 1) * (M ^ p - m ^ p)) by ring,
      show p * (M * m ^ p - m * M ^ p) = -(p * (m * M ^ p - M * m ^ p)) by ring, neg_div_neg_eq]
  rw [h1, h2]

/-- Inversion-swap symmetry of `kantorovichConst`: replacing `(M, m)` by `(m⁻¹, M⁻¹)` leaves
`kantorovichConst` unchanged. -/
theorem kantorovichConst_inv_swap {M m p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p) :
    kantorovichConst m⁻¹ M⁻¹ p = kantorovichConst M m p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · simp
  rcases eq_or_lt_of_le hmM with rfl | hMm
  · simp
  have hM : 0 < M := hm.trans hMm
  have hMinv : 0 < M⁻¹ := inv_pos.mpr hM
  have hinv_lt : M⁻¹ < m⁻¹ := (inv_lt_inv₀ hM hm).mpr hMm
  rw [← kantorovichConst_mul_left hMinv hinv_lt.le hp (mul_pos hM hm)]
  congr 1 <;> field_simp [hm.ne', hM.ne']

/-- At `p = 2`, `kantorovichConst M m 2` simplifies to the classical Schweitzer–Kantorovich ratio
`(M + m) ^ 2 / (4 * M * m)` for all `0 < m ≤ M`. -/
theorem kantorovichConst_two {M m : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    kantorovichConst M m 2 = (M + m) ^ 2 / (4 * M * m) := by
  rcases eq_or_lt_of_le hmM with rfl | hMm
  · simp only [kantorovichConst_self]
    field_simp [hm.ne']; ring
  have hM : 0 < M := hm.trans hMm
  have hMm_pos : 0 < M - m := sub_pos.mpr hMm
  rw [kantorovichConst_eq (by norm_num) hMm.ne']
  norm_num [Real.rpow_two]
  have hden : m * M ^ 2 - M * m ^ 2 = M * m * (M - m) := by ring
  rw [hden]
  field_simp [hm.ne', hM.ne', hMm_pos.ne']
  ring

/-- At `p = 2`, the classical Kantorovich constant is strictly bounded above by the condition number
`M / m` whenever `0 < m < M`. -/
theorem kantorovichConst_two_lt_div {M m : ℝ} (hm : 0 < m) (hMm : m < M) :
    kantorovichConst M m 2 < M / m := by
  have hM : 0 < M := hm.trans hMm
  have hMm_pos : 0 < M - m := sub_pos.mpr hMm
  rw [kantorovichConst_two hm hMm.le]
  have hdiff : M / m - (M + m) ^ 2 / (4 * M * m) = (3 * M + m) * (M - m) / (4 * M * m) := by
    field_simp [hm.ne', hM.ne']; ring
  linarith [show 0 < (3 * M + m) * (M - m) / (4 * M * m) by positivity]

/-- Scalar secant upper bound for `t ↦ t ^ p` (`1 < p`) on `[m, M]`: every `t ∈ [m, M]` lies below
the chord connecting `(m, m ^ p)` and `(M, M ^ p)`. -/
theorem rpow_le_secant_of_mem_Icc {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p)
    {t : ℝ} (ht : t ∈ Set.Icc m M) :
    t ^ p ≤ ((M ^ p - m ^ p) / (M - m)) * t + (M * m ^ p - m * M ^ p) / (M - m) := by
  have hMm_pos : 0 < M - m := sub_pos.mpr hMm
  have hu : 0 ≤ (M - t) / (M - m) := div_nonneg (sub_nonneg.mpr ht.2) hMm_pos.le
  have hv : 0 ≤ (t - m) / (M - m) := div_nonneg (sub_nonneg.mpr ht.1) hMm_pos.le
  have huv : (M - t) / (M - m) + (t - m) / (M - m) = 1 := by
    field_simp [hMm_pos.ne']; ring
  have ht_eq : (M - t) / (M - m) * m + (t - m) / (M - m) * M = t := by
    field_simp [hMm_pos.ne']; ring
  have hconv := (convexOn_rpow hp.le).2 (show m ∈ Ici (0 : ℝ) from hm.le)
    (show M ∈ Ici (0 : ℝ) from (hm.trans hMm).le) hu hv huv
  simp only [smul_eq_mul, ht_eq] at hconv
  exact hconv.trans_eq (by field_simp [hMm_pos.ne']; ring)

/-- Scaled Mond–Pečarić secant-to-power envelope: for `0 < m < M`, `1 < p`, and any `s > 0`,
`β > 0`, `a * s + β * b ≤ β ^ (-(p - 1)) * kantorovichConst M m p * s ^ p`, where `a` and `b` are
the slope and intercept of the secant of `t ↦ t ^ p` across `[m, M]`. -/
theorem secant_mul_le_kantorovichConst {M m p : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p)
    {s β : ℝ} (hs : 0 < s) (hβ : 0 < β) :
    ((M ^ p - m ^ p) / (M - m)) * s + β * ((M * m ^ p - m * M ^ p) / (M - m)) ≤
      β ^ (-(p - 1)) * kantorovichConst M m p * s ^ p := by
  set q0 : ℝ := ((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))
  have hq0 : 0 < q0 := kantorovich_ratio_pos hm hMm hp
  set r : ℝ := q0 * (s / β)
  have hr : 0 < r := mul_pos hq0 (div_pos hs hβ)
  set C : ℝ := (m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))
  have hC : 0 < C := kantorovich_lead_pos hm hMm hp
  have hmul := mul_le_mul_of_nonneg_left (mul_sub_le_rpow hr.le hp) (mul_pos hβ hC).le
  have hlhs : β * C * (p * r - (p - 1)) =
      ((M ^ p - m ^ p) / (M - m)) * s + β * ((M * m ^ p - m * M ^ p) / (M - m)) := by
    have hMm_ne : M - m ≠ 0 := (sub_pos.mpr hMm).ne'
    have hp1_ne : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
    have hp0_ne : p ≠ 0 := (zero_lt_one.trans hp).ne'
    have hden_ne : m * M ^ p - M * m ^ p ≠ 0 := (mul_rpow_sub_mul_rpow_pos hm hMm hp).ne'
    dsimp only [C, r, q0]
    field_simp [hMm_ne, hp1_ne, hp0_ne, hden_ne, hβ.ne']
    ring
  have hrhs : β * C * r ^ p = β ^ (-(p - 1)) * kantorovichConst M m p * s ^ p := by
    have hrp : r ^ p = q0 ^ p * s ^ p * β ^ (-p) := by
      rw [Real.mul_rpow hq0.le (div_pos hs hβ).le, Real.div_rpow hs.le hβ.le,
        div_eq_mul_inv, ← Real.rpow_neg hβ.le, mul_assoc]
    have hβp : β * β ^ (-p) = β ^ (-(p - 1)) := by
      conv_lhs => enter [1]; rw [← Real.rpow_one β]
      rw [← Real.rpow_add hβ]
      congr 1; ring
    rw [hrp, kantorovichConst_eq hp.ne' hMm.ne']
    dsimp only [C, q0]
    calc β * ((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) *
          ((((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))) ^ p *
            s ^ p * β ^ (-p))
        = (β * β ^ (-p)) *
            (((m * M ^ p - M * m ^ p) / ((p - 1) * (M - m))) *
              (((p - 1) * (M ^ p - m ^ p)) / (p * (m * M ^ p - M * m ^ p))) ^ p) *
            s ^ p := by ring
      _ = _ := by rw [hβp]
  rwa [hlhs, hrhs] at hmul

end KantorovichConstants

/-! ### Reverse Loewner Power Inequalities under Congruence and Convex Combination -/

section MatrixInequalities

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma posDef_rpow_le_secant {A : Matrix n n 𝕜} (hA : A.PosDef) {M m p : ℝ}
    (hm : 0 < m) (hMm : m < M) (hp : 1 < p)
    (hAm : m • (1 : Matrix n n 𝕜) ≤ A) (hAM : A ≤ M • (1 : Matrix n n 𝕜)) :
    A ^ p ≤ ((M ^ p - m ^ p) / (M - m)) • A +
      ((M * m ^ p - m * M ^ p) / (M - m)) • (1 : Matrix n n 𝕜) := by
  set a : ℝ := (M ^ p - m ^ p) / (M - m)
  set b : ℝ := (M * m ^ p - m * M ^ p) / (M - m)
  have hlo := (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hA.isHermitian.isSelfAdjoint)).mp
    (by rwa [Algebra.algebraMap_eq_smul_one])
  have hhi := (le_algebraMap_iff_spectrum_le (R := ℝ) (ha := hA.isHermitian.isSelfAdjoint)).mp
    (by rwa [Algebra.algebraMap_eq_smul_one])
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hlhs : A ^ p = cfc (fun t : ℝ ↦ t ^ p) A := CFC.rpow_eq_cfc_real hA.posSemidef.nonneg
  have hrhs : a • A + b • (1 : Matrix n n 𝕜) = cfc (fun t : ℝ ↦ a * t + b) A := by
    conv_lhs => enter [1, 2]; rw [← cfc_id' ℝ A hA.isHermitian.isSelfAdjoint]
    rw [← cfc_const_mul a (fun t : ℝ ↦ t) A (hfin.continuousOn _),
      ← Algebra.algebraMap_eq_smul_one, ← cfc_const b A,
      ← cfc_add (f := fun t : ℝ ↦ a * t) (g := fun _ : ℝ ↦ b) (a := A)
        (hfin.continuousOn _) (hfin.continuousOn _)]
  rw [hlhs, hrhs]
  exact (cfc_le_iff _ _ A (hfin.continuousOn _) (hfin.continuousOn _)
    hA.isHermitian.isSelfAdjoint).mpr fun t ht ↦
      rpow_le_secant_of_mem_Icc hm hMm hp ⟨hlo t ht, hhi t ht⟩

private lemma secant_smul_le_kantorovichConst_rpow {S : Matrix n n 𝕜} (hS : S.PosDef)
    {M m p β : ℝ} (hm : 0 < m) (hMm : m < M) (hp : 1 < p) (hβ : 0 < β) :
    ((M ^ p - m ^ p) / (M - m)) • S +
        (β * ((M * m ^ p - m * M ^ p) / (M - m))) • (1 : Matrix n n 𝕜) ≤
      (β ^ (-(p - 1)) * kantorovichConst M m p) • S ^ p := by
  set a : ℝ := (M ^ p - m ^ p) / (M - m)
  set b : ℝ := (M * m ^ p - m * M ^ p) / (M - m)
  set Kβ : ℝ := β ^ (-(p - 1)) * kantorovichConst M m p
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  have hlhs : a • S + (β * b) • (1 : Matrix n n 𝕜) = cfc (fun s : ℝ ↦ a * s + β * b) S := by
    conv_lhs => enter [1, 2]; rw [← cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
    rw [← cfc_const_mul a (fun s : ℝ ↦ s) S (hfin.continuousOn _),
      ← Algebra.algebraMap_eq_smul_one, ← cfc_const (β * b) S,
      ← cfc_add (f := fun s : ℝ ↦ a * s) (g := fun _ : ℝ ↦ β * b) (a := S)
        (hfin.continuousOn _) (hfin.continuousOn _)]
  have hrhs : Kβ • S ^ p = cfc (fun s : ℝ ↦ Kβ * s ^ p) S := by
    rw [CFC.rpow_eq_cfc_real hS.posSemidef.nonneg,
      ← cfc_const_mul Kβ (fun s : ℝ ↦ s ^ p) S (hfin.continuousOn _)]
  rw [hlhs, hrhs]
  exact (cfc_le_iff _ _ S (hfin.continuousOn _) (hfin.continuousOn _)
    hS.isHermitian.isSelfAdjoint).mpr fun s hs ↦
      secant_mul_le_kantorovichConst hm hMm hp (hS.isStrictlyPositive.spectrum_pos hs) hβ

omit [DecidableEq n] in
private lemma posDef_herm_conj {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) :
    (B * A * B).PosDef := by
  classical
  have hBstar : IsUnit Bᴴ := by rw [hB.isHermitian.eq]; exact hB.isUnit
  have heq : B * A * B = (Bᴴ)ᴴ * A * Bᴴ := by rw [conjTranspose_conjTranspose, hB.isHermitian.eq]
  exact heq ▸ hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hBstar)

omit [DecidableEq n] in
private lemma conjugate_herm_le {X Y B : Matrix n n 𝕜} (hB : B.IsHermitian) (hXY : X ≤ Y) :
    B * X * B ≤ B * Y * B := by
  rw [Matrix.le_iff] at hXY ⊢
  have hsub : B * Y * B - B * X * B = B * (Y - X) * Bᴴ := by
    rw [hB.eq, Matrix.mul_sub, Matrix.sub_mul]
  rw [hsub]
  exact hXY.mul_mul_conjTranspose_same B

private lemma conj_secant_le {A B : Matrix n n 𝕜} (hB : B.IsHermitian) {p a b : ℝ}
    (hsec : A ^ p ≤ a • A + b • (1 : Matrix n n 𝕜)) :
    B * A ^ p * B ≤ a • (B * A * B) + b • B ^ 2 := by
  have hc := conjugate_herm_le hB hsec
  have hrhs_eq : B * (a • A + b • (1 : Matrix n n 𝕜)) * B = a • (B * A * B) + b • B ^ 2 := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← sq B]
  rwa [hrhs_eq] at hc

private lemma neg_smul_sq_le {B : Matrix n n 𝕜} {b β : ℝ} (hb_neg : b < 0)
    (hBβ : β • (1 : Matrix n n 𝕜) ≤ B ^ 2) :
    b • B ^ 2 ≤ (β * b) • (1 : Matrix n n 𝕜) := by
  rw [Matrix.le_iff] at hBβ ⊢
  have hsub : (β * b) • (1 : Matrix n n 𝕜) - b • B ^ 2 =
      (-b) • (B ^ 2 - β • (1 : Matrix n n 𝕜)) := by
    rw [neg_smul, smul_sub, smul_smul, mul_comm b β, neg_sub]
  rw [hsub]
  exact hBβ.smul (neg_nonneg.mpr hb_neg.le)

private lemma posDef_le_inv_rpow_smul_rpow_of_le {S : Matrix n n 𝕜} (hS : S.PosDef)
    {p β : ℝ} (hp : 1 ≤ p) (hβ : 0 < β) (hSβ : β • (1 : Matrix n n 𝕜) ≤ S) :
    S ≤ (β ^ (-(p - 1))) • S ^ p := by
  have hlo := (algebraMap_le_iff_le_spectrum (R := ℝ) (ha := hS.isHermitian.isSelfAdjoint)).mp
    (by rwa [Algebra.algebraMap_eq_smul_one])
  have hfin : (spectrum ℝ S).Finite := S.finite_real_spectrum
  have hlhs : S = cfc (fun t : ℝ ↦ t) S := (cfc_id' ℝ S hS.isHermitian.isSelfAdjoint).symm
  have hrhs : (β ^ (-(p - 1))) • S ^ p = cfc (fun t : ℝ ↦ β ^ (-(p - 1)) * t ^ p) S := by
    rw [CFC.rpow_eq_cfc_real hS.posSemidef.nonneg,
      ← cfc_const_mul _ (fun t : ℝ ↦ t ^ p) S (hfin.continuousOn _)]
  conv_lhs => rw [hlhs]
  rw [hrhs]
  refine (cfc_le_iff _ _ S (hfin.continuousOn _) (hfin.continuousOn _)
    hS.isHermitian.isSelfAdjoint).mpr fun t ht ↦ ?_
  have ht_pos : 0 < t := hβ.trans_le (hlo t ht)
  have hpow : β ^ (p - 1) ≤ t ^ (p - 1) :=
    Real.rpow_le_rpow hβ.le (hlo t ht) (sub_nonneg.mpr hp)
  have hmul : t ≤ β ^ (-(p - 1)) * (t * t ^ (p - 1)) := by
    rw [Real.rpow_neg hβ.le, inv_mul_eq_div, le_div_iff₀ (Real.rpow_pos_of_pos hβ (p - 1))]
    exact mul_le_mul_of_nonneg_left hpow ht_pos.le
  calc
    t ≤ β ^ (-(p - 1)) * (t * t ^ (p - 1)) := hmul
    _ = β ^ (-(p - 1)) * t ^ p := by
      congr 1; conv_rhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add ht_pos, Real.rpow_one]

/-- Reverse Loewner power inequality under congruence by a positive definite matrix `B` satisfying
`β • 1 ≤ B ^ 2` (`0 < β`): if `0 < m ≤ M`, `1 ≤ p`, and `m • 1 ≤ A ≤ M • 1`, then
`B * A ^ p * B ≤ (β ^ (-(p - 1)) * kantorovichConst M m p) • (B * A * B) ^ p`. -/
theorem conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) {M m p β : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p) (hβ : 0 < β)
    (hAm : m • (1 : Matrix n n 𝕜) ≤ A) (hAM : A ≤ M • (1 : Matrix n n 𝕜))
    (hBβ : β • (1 : Matrix n n 𝕜) ≤ B ^ 2) :
    B * A ^ p * B ≤ (β ^ (-(p - 1)) * kantorovichConst M m p) • (B * A * B) ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [sub_self, neg_zero, Real.rpow_zero, kantorovichConst_one_right, one_mul, one_smul,
      CFC.rpow_one _ hA.posSemidef.nonneg,
      CFC.rpow_one _ (posDef_herm_conj hA hB).posSemidef.nonneg]
  rcases eq_or_lt_of_le hmM with rfl | hMm
  · have hA_eq : A = m • (1 : Matrix n n 𝕜) := le_antisymm hAM hAm
    have hB_sq : (B ^ 2).PosDef := by
      rw [sq, show B * B = B * 1 * B by rw [Matrix.mul_one]]
      exact posDef_herm_conj PosDef.one hB
    have hstep := posDef_le_inv_rpow_smul_rpow_of_le hB_sq hp hβ hBβ
    have hm_le := smul_le_smul_of_nonneg_left hstep (Real.rpow_nonneg hm.le p)
    have hBAB : B * (m • (1 : Matrix n n 𝕜)) * B = m • B ^ 2 := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← sq B]
    have hAp : (m • (1 : Matrix n n 𝕜)) ^ p = m ^ p • (1 : Matrix n n 𝕜) := by
      rw [(PosDef.one : (1 : Matrix n n 𝕜).PosDef).smul_rpow hm p, CFC.one_rpow]
    rw [hA_eq, hAp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← sq B, hBAB,
      hB_sq.smul_rpow hm p, kantorovichConst_self, mul_one, smul_smul,
      mul_comm (β ^ (-(p - 1))) (m ^ p)]
    rw [smul_smul] at hm_le
    exact hm_le
  have hb_neg : (M * m ^ p - m * M ^ p) / (M - m) < 0 :=
    div_neg_of_neg_of_pos
      (sub_neg.mpr (sub_pos.mp (mul_rpow_sub_mul_rpow_pos hm hMm hp_lt))) (sub_pos.mpr hMm)
  have hconj := conj_secant_le hB.isHermitian (posDef_rpow_le_secant hA hm hMm hp_lt hAm hAM)
  have hbB := neg_smul_sq_le hb_neg hBβ
  exact (hconj.trans (add_le_add le_rfl hbB)).trans
    (secant_smul_le_kantorovichConst_rpow (posDef_herm_conj hA hB) hm hMm hp_lt hβ)

/-- Reverse Loewner power inequality under congruence by a positive definite expansion `B`
(`1 ≤ B ^ 2`): if `0 < m ≤ M`, `1 ≤ p`, and `m • 1 ≤ A ≤ M • 1`, then
`B * A ^ p * B ≤ kantorovichConst M m p • (B * A * B) ^ p`. -/
theorem conj_rpow_le_kantorovichConst_smul_rpow_of_one_le_sq
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef) {M m p : ℝ}
    (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p)
    (hAm : m • (1 : Matrix n n 𝕜) ≤ A) (hAM : A ≤ M • (1 : Matrix n n 𝕜))
    (hB1 : (1 : Matrix n n 𝕜) ≤ B ^ 2) :
    B * A ^ p * B ≤ kantorovichConst M m p • (B * A * B) ^ p := by
  have h := conj_rpow_le_inv_rpow_kantorovichConst_smul_rpow_of_sq_ge hA hB hm hmM hp zero_lt_one
    hAm hAM (by simpa only [one_smul] using hB1)
  simpa only [Real.one_rpow, one_mul] using h

/-- Mond–Pečarić reverse Jensen matrix inequality for real powers `p ≥ 1`: for any finite family
of positive definite matrices `A i` satisfying `m • 1 ≤ A i ≤ M • 1` (`0 < m ≤ M`) and probability
weights `ω i ≥ 0` with `∑ i, ω i = 1`,
`∑ i, ω i • (A i) ^ p ≤ kantorovichConst M m p • (∑ i, ω i • A i) ^ p`. -/
theorem sum_smul_rpow_le_kantorovichConst_smul_rpow_sum
    {ι : Type*} [Fintype ι] {A : ι → Matrix n n 𝕜} {ω : ι → ℝ} (hA : ∀ i, (A i).PosDef)
    {M m p : ℝ} (hm : 0 < m) (hmM : m ≤ M) (hp : 1 ≤ p)
    (hAm : ∀ i, m • (1 : Matrix n n 𝕜) ≤ A i) (hAM : ∀ i, A i ≤ M • (1 : Matrix n n 𝕜))
    (hω_nonneg : ∀ i, 0 ≤ ω i) (hω_sum : ∑ i, ω i = 1) :
    ∑ i, ω i • (A i) ^ p ≤ kantorovichConst M m p • (∑ i, ω i • A i) ^ p := by
  have hm_sum : m • (1 : Matrix n n 𝕜) ≤ ∑ i, ω i • A i := by
    calc m • (1 : Matrix n n 𝕜)
        = (∑ i, ω i) • (m • (1 : Matrix n n 𝕜)) := by rw [hω_sum, one_smul]
      _ = ∑ i, ω i • (m • (1 : Matrix n n 𝕜)) := Finset.sum_smul
      _ ≤ ∑ i, ω i • A i :=
          Finset.sum_le_sum fun i _ ↦ smul_le_smul_of_nonneg_left (hAm i) (hω_nonneg i)
  have hS : (∑ i, ω i • A i).PosDef := posDef_of_smul_one_le hm hm_sum
  rcases eq_or_lt_of_le hp with rfl | hp_lt
  · rw [kantorovichConst_one_right, one_smul, CFC.rpow_one _ hS.posSemidef.nonneg]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by
      rw [CFC.rpow_one _ (hA i).posSemidef.nonneg])
  rcases eq_or_lt_of_le hmM with rfl | hMm
  · have hA_eq : ∀ i, A i = m • (1 : Matrix n n 𝕜) := fun i ↦ le_antisymm (hAM i) (hAm i)
    have hsum_eq : ∑ i, ω i • A i = m • (1 : Matrix n n 𝕜) := by
      simp_rw [hA_eq, ← Finset.sum_smul, hω_sum, one_smul]
    have hmp : (m • (1 : Matrix n n 𝕜)) ^ p = m ^ p • (1 : Matrix n n 𝕜) := by
      rw [(PosDef.one : (1 : Matrix n n 𝕜).PosDef).smul_rpow hm p, CFC.one_rpow]
    rw [kantorovichConst_self, one_smul, hsum_eq, hmp]
    refine le_of_eq ?_
    simp_rw [hA_eq, hmp, ← Finset.sum_smul, hω_sum, one_smul]
  let a : ℝ := (M ^ p - m ^ p) / (M - m)
  let b : ℝ := (M * m ^ p - m * M ^ p) / (M - m)
  have hsum_sec : ∑ i, ω i • (A i) ^ p ≤
      a • (∑ i, ω i • A i) + b • (1 : Matrix n n 𝕜) := by
    calc ∑ i, ω i • (A i) ^ p
        ≤ ∑ i, ω i • (a • A i + b • (1 : Matrix n n 𝕜)) :=
          Finset.sum_le_sum fun i _ ↦
            smul_le_smul_of_nonneg_left
              (posDef_rpow_le_secant (hA i) hm hMm hp_lt (hAm i) (hAM i)) (hω_nonneg i)
      _ = ∑ i, a • (ω i • A i) + ∑ i, ω i • (b • (1 : Matrix n n 𝕜)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_add, smul_comm (ω i) a]
      _ = a • (∑ i, ω i • A i) + b • (1 : Matrix n n 𝕜) := by
          rw [← Finset.smul_sum, ← Finset.sum_smul, hω_sum, one_smul]
  have hstep2 : a • (∑ i, ω i • A i) + b • (1 : Matrix n n 𝕜) ≤
      kantorovichConst M m p • (∑ i, ω i • A i) ^ p := by
    simpa only [one_mul, Real.one_rpow] using
      secant_smul_le_kantorovichConst_rpow hS hm hMm hp_lt zero_lt_one
  exact hsum_sec.trans hstep2

end MatrixInequalities

/-! ### Concrete `Fin 2` Counterexample and Non-Commuting Witness -/

section FinTwoWitnesses

/-- Concrete `2 × 2` positive definite counterexample showing that the unscaled congruence bound
`B * A ^ p * B ≤ kantorovichConst M m p • (B * A * B) ^ p` does not hold under the contraction
hypothesis `B ^ 2 ≤ 1`: at `m = 1`, `M = 2`, `p = 2`, the matrices `A = diagonal ![1, 2]` and
`B = diagonal ![1 / 2, 1]` satisfy `(1 : ℝ) • 1 ≤ A ≤ (2 : ℝ) • 1` and `B ^ 2 ≤ 1`, while the
`(0, 0)` entry of `kantorovichConst 2 1 2 • (B * A * B) ^ 2 - B * A ^ 2 * B` is `-23 / 128 < 0`. -/
theorem not_conj_rpow_le_kantorovichConst_of_sq_le_one_fin_two :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      A.PosDef ∧ B.PosDef ∧
      (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A ∧
      A ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      B ^ 2 ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ¬ (B * A ^ (2 : ℝ) * B ≤ kantorovichConst 2 1 2 • (B * A * B) ^ (2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 : ℂ), 2]
  let B : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(1 / 2 : ℂ), 1]
  have hA : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := PosDef.diagonal fun i ↦ by
    fin_cases i <;> exact Complex.pos_iff.mpr ⟨by norm_num, by norm_num⟩
  have hAm : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A := by
    rw [Matrix.le_iff]
    have hdiag : A - (1 : ℝ) • 1 = diagonal ![(0 : ℂ), 1] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A]
      · simp [A]
      · simp [A]
      · simp [A]; norm_num
    exact hdiag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAM : A ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hdiag : (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = diagonal ![(1 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A, Complex.real_smul]; norm_num
      · simp [A]
      · simp [A]
      · simp [A, Complex.real_smul]
    exact hdiag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hB1 : B ^ 2 ≤ (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hdiag : (1 : Matrix (Fin 2) (Fin 2) ℂ) - B ^ 2 = diagonal ![(3 / 4 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [B, sq]; norm_num
      · simp [B, sq]
      · simp [B, sq]
      · simp [B, sq]
    exact hdiag ▸ PosSemidef.diagonal fun i ↦ by
      fin_cases i <;> exact Complex.nonneg_iff.mpr ⟨by norm_num, by norm_num⟩
  have hnot : ¬ (B * A ^ (2 : ℝ) * B ≤ kantorovichConst 2 1 2 • (B * A * B) ^ (2 : ℝ)) := by
    intro hle
    have hA2 : A ^ (2 : ℝ) = A ^ (2 : ℕ) := by
      simpa using CFC.rpow_natCast A 2 hA.posSemidef.nonneg
    have hBAB_psd : (B * A * B).PosSemidef :=
      (posDef_herm_conj hA hB).posSemidef
    have hBAB2 : (B * A * B) ^ (2 : ℝ) = (B * A * B) ^ (2 : ℕ) := by
      simpa using CFC.rpow_natCast (B * A * B) 2 hBAB_psd.nonneg
    have hK : kantorovichConst 2 1 2 = 9 / 8 := by
      rw [kantorovichConst_two (by norm_num) (by norm_num)]; norm_num
    rw [hA2, hBAB2, hK] at hle
    have hv := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![(1 : ℂ), 0]
    have hdiff00 :
        ((9 / 8 : ℝ) • (B * A * B) ^ (2 : ℕ) - B * A ^ (2 : ℕ) * B) 0 0 = (-23 / 128 : ℂ) := by
      simp [A, B, sq, Complex.real_smul]
      norm_num
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_one, star_zero, one_mul, zero_mul,
      mul_one, mul_zero, add_zero] at hv
    rw [hdiff00] at hv
    norm_num at hv
  exact ⟨A, B, hA, hB, hAm, hAM, hB1, hnot⟩

/-- Concrete non-commuting `2 × 2` positive definite complex witness for the Mond–Pečarić matrix
power inequality: `A 0 = [[2, 0], [0, 3]]` and `A 1 = [[2, i], [-i, 2]]` do not commute
(`A 0 * A 1 ≠ A 1 * A 0`), satisfy `(1 : ℝ) • 1 ≤ A i ≤ (3 : ℝ) • 1`, and obey
`∑ i, ω i • (A i) ^ p ≤ kantorovichConst 3 1 p • (∑ i, ω i • A i) ^ p` for `ω = ![1 / 2, 1 / 2]`
and every `p ≥ 1`. -/
theorem exists_noncomm_mond_pecaric_witness_fin_two :
    ∃ (A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (ω : Fin 2 → ℝ),
      (∀ i, (A i).PosDef) ∧
      A 0 * A 1 ≠ A 1 * A 0 ∧
      (∀ i, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i) ∧
      (∀ i, A i ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ i, 0 ≤ ω i) ∧
      (∑ i, ω i = 1) ∧
      ∀ {p : ℝ}, 1 ≤ p →
        ∑ i, ω i • (A i) ^ p ≤ kantorovichConst 3 1 p • (∑ i, ω i • A i) ^ p := by
  let A0 : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![(2 : ℂ), 3]
  let A1 : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(2 : ℂ), Complex.I], ![-Complex.I, 2]]
  let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![A0, A1]
  let ω : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hAm0 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A0 := by
    rw [Matrix.le_iff]
    have hdiag : A0 - (1 : ℝ) • 1 = diagonal ![(1 : ℂ), 2] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A0]; norm_num
      · simp [A0]
      · simp [A0]
      · simp [A0]; norm_num
    exact hdiag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAM0 : A0 ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hdiag : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A0 = diagonal ![(1 : ℂ), 0] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A0, Complex.real_smul]; norm_num
      · simp [A0]
      · simp [A0]
      · simp [A0, Complex.real_smul]
    exact hdiag ▸ PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hAm1 : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A1 := by
    rw [Matrix.le_iff]
    have hsub : A1 - (1 : ℝ) • 1 =
        Matrix.vecMulVec ![(1 : ℂ), -Complex.I] (star ![(1 : ℂ), -Complex.I]) := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A1, Matrix.vecMulVec_apply]; norm_num
      · simp [A1, Matrix.vecMulVec_apply]
      · simp [A1, Matrix.vecMulVec_apply]
      · simp [A1, Matrix.vecMulVec_apply]; norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hAM1 : A1 ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.le_iff]
    have hsub : (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A1 =
        Matrix.vecMulVec ![(1 : ℂ), Complex.I] (star ![(1 : ℂ), Complex.I]) := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A1, Matrix.vecMulVec_apply, Complex.real_smul]; norm_num
      · simp [A1, Matrix.vecMulVec_apply]
      · simp [A1, Matrix.vecMulVec_apply]
      · simp [A1, Matrix.vecMulVec_apply, Complex.real_smul]; norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hAm : ∀ i, (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ≤ A i := fun i ↦ by
    fin_cases i; exacts [hAm0, hAm1]
  have hAM : ∀ i, A i ≤ (3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun i ↦ by
    fin_cases i; exacts [hAM0, hAM1]
  have hA : ∀ i, (A i).PosDef := fun i ↦
    posDef_of_smul_one_le zero_lt_one (hAm i)
  have hne : A 0 * A 1 ≠ A 1 * A 0 := by
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ (M 0 1).im) heq
    simp [A, A0, A1, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hω_nonneg : ∀ i, 0 ≤ ω i := fun i ↦ by fin_cases i <;> norm_num [ω]
  have hω_sum : ∑ i, ω i = 1 := by simp [ω, Fin.sum_univ_two]; norm_num
  refine ⟨A, ω, hA, hne, hAm, hAM, hω_nonneg, hω_sum, fun {p} hp ↦
    sum_smul_rpow_le_kantorovichConst_smul_rpow_sum hA zero_lt_one (by norm_num) hp
      hAm hAM hω_nonneg hω_sum⟩

end FinTwoWitnesses

end Papers.arxiv_2308_06478
