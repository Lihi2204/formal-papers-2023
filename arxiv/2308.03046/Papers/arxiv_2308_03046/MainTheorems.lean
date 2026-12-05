module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sanjeev Kumar, Jitender Singh, "On a factorization result of Stefanescu--II", arXiv:2308.03046
(v1), https://arxiv.org/abs/2308.03046v1. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2308.03046/README.md. -/

public import Mathlib.RingTheory.Polynomial.Content
public import Papers.arxiv_2308_03046.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Data.Rat.NumDenDvd
import TauCeti.NumberTheory.NewtonPolygon.Irreducible

/-!
# Main Factorization Theorems over Discrete Valuation Domains

Formalization of all main factorization theorems, corollaries, observations, and remarks in
S. Kumar and J. Singh, *On a factorization result of \c{S}tef\u{a}nescu--II* (`arXiv:2308.03046v1`).

Let $(R, v)$ be a discrete valuation domain (`IsDiscreteValuationRing R` equipped with
`IsDiscreteValuationRing.dvrIntAddVal R`), and let $f = \sum_{i=0}^n a_i X^i \in R[X]$ satisfy
$a_0 a_n \neq 0$ and $n \ge 2$. Suppose there is an index $s \in \{0, \dots, n - 1\}$ such that
$m_i(f) < m_s(f)$ for all $i \in \{0, \dots, n - 1\}$ with $i \neq s$, and write
$d = \gcd(v(a_s) - v(a_n), n - s)$ and $u = n(n - s)(m_s(f) - m_0(f))$.

## Main declarations

- `Polynomial.theoremOne_of_addValuation`, `Polynomial.theoremOne`: Theorem 1 — if $d = u$ (when
  $s \neq 0$) or $d = 1$ (when $s = 0$), then $f$ is either irreducible in $R[X]$ or has a proper
  factor in $R[X]$ of degree zero or a multiple of $(n - s)/d$.
- `Polynomial.theoremTwo_of_addValuation`, `Polynomial.theoremTwo`: Theorem 2 — if $d$ is a
  proper divisor of $u \ge 2$ (when $s \neq 0$) or $d = 1$ (when $s = 0$), then $f$ is either
  irreducible, or has a proper factor of degree zero or a multiple of $(n - s)/d$, or factors as
  $f = f_1 f_2$ with $(n - s)/d \mid (\alpha_2 \deg f_1 - \alpha_1 \deg f_2)$ for some positive
  $\alpha_1 + \alpha_2 = u / d$.
- `Polynomial.stefanescuTheoremA`, `Polynomial.stefanescuTheoremB`: \c{S}tef\u{a}nescu's Theorems A
  and B obtained by specializing $d = 1$ and $s \neq 0$.
- `Polynomial.theoremOne_of_leadingCoeff_val_zero`: specialization of Theorem 1 when $v(a_n) = 0$,
  where non-unit constant factors cannot occur.
- `Polynomial.remark_d_eq_two`, `Polynomial.remark_d_eq_two_of_isPrimitive`: repaired Remark for
  $d = 2$ and $0 < s < n/2$, including the $m = 3$ exclusion argument and the primitivity guard
  excluding degree-zero non-unit constant factors.

## Source correspondence

- `Article-II-SKJS-2023v1.tex`, Theorem A (`\label{A}`, lines 66–75):
  `Polynomial.stefanescuTheoremA`.
- `Article-II-SKJS-2023v1.tex`, Theorem B (`\label{B}`, lines 80–89):
  `Polynomial.stefanescuTheoremB`.
- `Article-II-SKJS-2023v1.tex`, Theorem 1 (`\label{th1}`, lines 92–105): `Polynomial.theoremOne`.
- `Article-II-SKJS-2023v1.tex`, Theorem 2 (`\label{th2}`, lines 106–120): `Polynomial.theoremTwo`
  (stating `s < f.natDegree` to match condition (b) and the `s = 0` reduction in the proof).
- `Article-II-SKJS-2023v1.tex`, Observations (lines 121–123): reductions to Theorems A, B, and
  `Polynomial.theoremOne_of_leadingCoeff_val_zero`.
- `Article-II-SKJS-2023v1.tex`, Remark (line 125): `Polynomial.remark_d_eq_two` and
  `Polynomial.remark_d_eq_two_of_isPrimitive`.
-/

public section

open Polynomial

namespace Papers.arxiv_2308_03046

namespace Polynomial

section Helpers

private lemma val_eq_coe_of_ne_zero {R : Type*} [Ring R] {v : AddValuation R (WithTop ℤ)}
    (hv : ∀ x : R, v x = ⊤ → x = 0) {x : R} (hx : x ≠ 0) : ∃ z : ℤ, v x = z :=
  let ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp (mt (hv x) hx)
  ⟨z, hz.symm⟩

private lemma val_eq_coe_of_ne_top {R : Type*} [Ring R] {v : AddValuation R (WithTop ℤ)}
    {x : R} (hx : v x ≠ ⊤) : ∃ z : ℤ, v x = z :=
  let ⟨z, hz⟩ := WithTop.ne_top_iff_exists.mp hx
  ⟨z, hz.symm⟩

private lemma coeff_s_val_ne_top_of_strict_max {R : Type*} [Ring R]
    {v : AddValuation R (WithTop ℤ)} {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hv : ∀ x, v x = ⊤ → x = 0)
    {s : ℕ} (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s → newtonSlopeAt f v i < newtonSlopeAt f v s) :
    v (f.coeff s) ≠ ⊤ := by
  rcases eq_or_ne s 0 with rfl | hs0
  · exact mt (hv _) hf0
  · have hlt := hmax 0 (Nat.pos_of_ne_zero hs0 |>.trans hs) hs0.symm
    exact (lt_natDegree_and_coeff_ne_zero_of_newtonSlopeAt_ne_bot (ne_bot_of_gt hlt)).2

private structure FactorSlopeBalance (R : Type*) [Ring R]
    (v : AddValuation R (WithTop ℤ)) (f f₁ f₂ : R[X]) (s : ℕ) where
  v0 : ℤ
  vs : ℤ
  vn : ℤ
  v10 : ℤ
  v1n : ℤ
  v20 : ℤ
  v2n : ℤ
  hv0 : v (f.coeff 0) = v0
  hvs : v (f.coeff s) = vs
  hvn : v f.leadingCoeff = vn
  hv10 : v (f₁.coeff 0) = v10
  hv1n : v f₁.leadingCoeff = v1n
  hv20 : v (f₂.coeff 0) = v20
  hv2n : v f₂.leadingCoeff = v2n
  hv0_sum : v0 = v10 + v20
  hvn_sum : vn = v1n + v2n
  hd_pos : 0 < slopeGcd f v s
  q_cs : ℤ
  k : ℕ
  hq_cs_mul : (slopeGcd f v s : ℤ) * q_cs = vn - vs
  hk_mul : slopeGcd f v s * k = f.natDegree - s
  hk_eq : k = (f.natDegree - s) / slopeGcd f v s
  hcop : IsCoprime q_cs (k : ℤ)
  hbal₁ : 0 ≤ q_cs * f₁.natDegree - k * (v1n - v10)
  hbal₂ : 0 ≤ q_cs * f₂.natDegree - k * (v2n - v20)
  hbal_sum : (q_cs * f₁.natDegree - k * (v1n - v10)) +
      (q_cs * f₂.natDegree - k * (v2n - v20)) =
      q_cs * f.natDegree - k * (vn - v0)
  hgap_eq : newtonSlopeGap f v s =
      ((((slopeGcd f v s : ℤ) * (q_cs * f.natDegree - k * (vn - v0)) : ℤ) : ℚ) : WithBot ℚ)
  hidx₁ : newtonIndex f₁ v ≤ newtonSlopeAt f v s
  hidx₂ : newtonIndex f₂ v ≤ newtonSlopeAt f v s

private noncomputable def factor_slope_balance {R : Type*} [CommRing R] [IsDomain R]
    {v : AddValuation R (WithTop ℤ)} (hv : ∀ x : R, v x = ⊤ → x = 0)
    {f f₁ f₂ : R[X]} (hf : f = f₁ * f₂) (hf0 : f.coeff 0 ≠ 0) (hfdeg : 1 ≤ f.natDegree)
    (hf1 : 1 ≤ f₁.natDegree) (hf2 : 1 ≤ f₂.natDegree) {s : ℕ} (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s → newtonSlopeAt f v i < newtonSlopeAt f v s) :
    FactorSlopeBalance R v f f₁ f₂ s := by
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt hfdeg
  have hf1_ne : f₁ ≠ 0 := ne_zero_of_natDegree_gt hf1
  have hf2_ne : f₂ ≠ 0 := ne_zero_of_natDegree_gt hf2
  have hdeg_add : f.natDegree = f₁.natDegree + f₂.natDegree := by
    rw [hf, natDegree_mul hf1_ne hf2_ne]
  have hf10 : f₁.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hf, mul_coeff_zero, h, zero_mul])
  have hf20 : f₂.coeff 0 ≠ 0 := fun h ↦ hf0 (by rw [hf, mul_coeff_zero, h, mul_zero])
  have hv0_ex := val_eq_coe_of_ne_zero hv hf0
  let v0 : ℤ := hv0_ex.choose
  have hv0 : v (f.coeff 0) = v0 := hv0_ex.choose_spec
  have hvs_ex := val_eq_coe_of_ne_top (coeff_s_val_ne_top_of_strict_max hf0 hv hs hmax)
  let vs : ℤ := hvs_ex.choose
  have hvs : v (f.coeff s) = vs := hvs_ex.choose_spec
  have hvn_ex := val_eq_coe_of_ne_zero hv (leadingCoeff_ne_zero.mpr hf_ne)
  let vn : ℤ := hvn_ex.choose
  have hvn : v f.leadingCoeff = vn := hvn_ex.choose_spec
  have hv10_ex := val_eq_coe_of_ne_zero hv hf10
  let v10 : ℤ := hv10_ex.choose
  have hv10 : v (f₁.coeff 0) = v10 := hv10_ex.choose_spec
  have hv1n_ex := val_eq_coe_of_ne_zero hv (leadingCoeff_ne_zero.mpr hf1_ne)
  let v1n : ℤ := hv1n_ex.choose
  have hv1n : v f₁.leadingCoeff = v1n := hv1n_ex.choose_spec
  have hv20_ex := val_eq_coe_of_ne_zero hv hf20
  let v20 : ℤ := hv20_ex.choose
  have hv20 : v (f₂.coeff 0) = v20 := hv20_ex.choose_spec
  have hv2n_ex := val_eq_coe_of_ne_zero hv (leadingCoeff_ne_zero.mpr hf2_ne)
  let v2n : ℤ := hv2n_ex.choose
  have hv2n : v f₂.leadingCoeff = v2n := hv2n_ex.choose_spec
  have hv0_sum : v0 = v10 + v20 := by
    have h := congrArg v (show f.coeff 0 = f₁.coeff 0 * f₂.coeff 0 by rw [hf, mul_coeff_zero])
    rw [hv0, v.map_mul, hv10, hv20, ← WithTop.coe_add] at h
    exact WithTop.coe_eq_coe.mp h
  have hvn_sum : vn = v1n + v2n := by
    have h := congrArg v (show f.leadingCoeff = f₁.leadingCoeff * f₂.leadingCoeff by
      rw [hf, leadingCoeff_mul])
    rw [hvn, v.map_mul, hv1n, hv2n, ← WithTop.coe_add] at h
    exact WithTop.coe_eq_coe.mp h
  obtain ⟨hd_pos, hd_cs, hd_ns, hcop⟩ := slopeGcd_spec hs hvs hvn
  set d := slopeGcd f v s
  set q_cs := (vn - vs) / (d : ℤ)
  set k := (f.natDegree - s) / d
  have hq_cs_mul : (d : ℤ) * q_cs = vn - vs := Int.mul_ediv_cancel' hd_cs
  have hk_mul : d * k = f.natDegree - s := Nat.mul_div_cancel' hd_ns
  have hidx_eq : newtonIndex f v = newtonSlopeAt f v s := newtonIndex_eq_of_strict_max hs hmax
  have hidx_mul : newtonIndex f v = max (newtonIndex f₁ v) (newtonIndex f₂ v) := by
    rw [hf, newtonIndex_mul hv hf1 hf2]
  have hidx₁ : newtonIndex f₁ v ≤ newtonSlopeAt f v s := hidx_eq ▸ hidx_mul ▸ le_max_left _ _
  have hidx₂ : newtonIndex f₂ v ≤ newtonSlopeAt f v s := hidx_eq ▸ hidx_mul ▸ le_max_right _ _
  have hslope_le₁ : ((v1n - v10 : ℤ) : ℚ) / (f₁.natDegree : ℚ) ≤
      ((vn - vs : ℤ) : ℚ) / ((f.natDegree - s : ℕ) : ℚ) := by
    have hle := (newtonSlopeAt_le_newtonIndex f₁ v hf1).trans hidx₁
    rw [newtonSlopeAt_of_eq_coe hf1 hv1n hv10, newtonSlopeAt_of_eq_coe hs hvn hvs,
      Nat.sub_zero, WithBot.coe_le_coe] at hle
    exact hle
  have hslope_le₂ : ((v2n - v20 : ℤ) : ℚ) / (f₂.natDegree : ℚ) ≤
      ((vn - vs : ℤ) : ℚ) / ((f.natDegree - s : ℕ) : ℚ) := by
    have hle := (newtonSlopeAt_le_newtonIndex f₂ v hf2).trans hidx₂
    rw [newtonSlopeAt_of_eq_coe hf2 hv2n hv20, newtonSlopeAt_of_eq_coe hs hvn hvs,
      Nat.sub_zero, WithBot.coe_le_coe] at hle
    exact hle
  have hns_pos_q : (0 : ℚ) < ((f.natDegree - s : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hs)
  have h1_pos_q : (0 : ℚ) < (f₁.natDegree : ℚ) := Nat.cast_pos.mpr hf1
  have h2_pos_q : (0 : ℚ) < (f₂.natDegree : ℚ) := Nat.cast_pos.mpr hf2
  have hmul₁ : ((f.natDegree - s : ℕ) : ℤ) * (v1n - v10) ≤ (vn - vs) * f₁.natDegree := by
    rw [div_le_div_iff₀ h1_pos_q hns_pos_q] at hslope_le₁
    have hq : (((f.natDegree - s : ℕ) : ℤ) * (v1n - v10) : ℚ) ≤
        ((vn - vs) * (f₁.natDegree : ℤ) : ℚ) := by
      push_cast at hslope_le₁ ⊢
      nlinarith [hslope_le₁]
    exact_mod_cast hq
  have hmul₂ : ((f.natDegree - s : ℕ) : ℤ) * (v2n - v20) ≤ (vn - vs) * f₂.natDegree := by
    rw [div_le_div_iff₀ h2_pos_q hns_pos_q] at hslope_le₂
    have hq : (((f.natDegree - s : ℕ) : ℤ) * (v2n - v20) : ℚ) ≤
        ((vn - vs) * (f₂.natDegree : ℤ) : ℚ) := by
      push_cast at hslope_le₂ ⊢
      nlinarith [hslope_le₂]
    exact_mod_cast hq
  have hbal₁ : 0 ≤ q_cs * f₁.natDegree - k * (v1n - v10) := by
    have hd_z : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
    have hscaled : (d : ℤ) * (k * (v1n - v10)) ≤ (d : ℤ) * (q_cs * f₁.natDegree) := by
      have hk_z : (d : ℤ) * (k : ℤ) = ((f.natDegree - s : ℕ) : ℤ) := by exact_mod_cast hk_mul
      calc (d : ℤ) * (k * (v1n - v10))
          = ((d : ℤ) * k) * (v1n - v10) := by ring
        _ = ((f.natDegree - s : ℕ) : ℤ) * (v1n - v10) := by rw [hk_z]
        _ ≤ (vn - vs) * f₁.natDegree := hmul₁
        _ = ((d : ℤ) * q_cs) * f₁.natDegree := by rw [hq_cs_mul]
        _ = (d : ℤ) * (q_cs * f₁.natDegree) := by ring
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hscaled hd_z)
  have hbal₂ : 0 ≤ q_cs * f₂.natDegree - k * (v2n - v20) := by
    have hd_z : (0 : ℤ) < d := Int.natCast_pos.mpr hd_pos
    have hscaled : (d : ℤ) * (k * (v2n - v20)) ≤ (d : ℤ) * (q_cs * f₂.natDegree) := by
      have hk_z : (d : ℤ) * (k : ℤ) = ((f.natDegree - s : ℕ) : ℤ) := by exact_mod_cast hk_mul
      calc (d : ℤ) * (k * (v2n - v20))
          = ((d : ℤ) * k) * (v2n - v20) := by ring
        _ = ((f.natDegree - s : ℕ) : ℤ) * (v2n - v20) := by rw [hk_z]
        _ ≤ (vn - vs) * f₂.natDegree := hmul₂
        _ = ((d : ℤ) * q_cs) * f₂.natDegree := by rw [hq_cs_mul]
        _ = (d : ℤ) * (q_cs * f₂.natDegree) := by ring
    exact sub_nonneg.mpr (le_of_mul_le_mul_left hscaled hd_z)
  have hbal_sum : (q_cs * f₁.natDegree - k * (v1n - v10)) +
      (q_cs * f₂.natDegree - k * (v2n - v20)) =
      q_cs * f.natDegree - k * (vn - v0) := by
    have hdeg_z : (f.natDegree : ℤ) = (f₁.natDegree : ℤ) + (f₂.natDegree : ℤ) := by
      exact_mod_cast hdeg_add
    rw [hdeg_z, hv0_sum, hvn_sum]
    ring
  have hgap_eq : newtonSlopeGap f v s =
      ((((d : ℤ) * (q_cs * f.natDegree - k * (vn - v0)) : ℤ) : ℚ) : WithBot ℚ) := by
    rw [newtonSlopeGap_eq_coe_int hfdeg hs hv0 hvs hvn, WithBot.coe_eq_coe]
    have hk_z : (d : ℤ) * (k : ℤ) = ((f.natDegree - s : ℕ) : ℤ) := by exact_mod_cast hk_mul
    congr 1
    calc (f.natDegree : ℤ) * (vn - vs) - ((f.natDegree - s : ℕ) : ℤ) * (vn - v0)
        = (f.natDegree : ℤ) * ((d : ℤ) * q_cs) - ((d : ℤ) * k) * (vn - v0) := by
          rw [hq_cs_mul, hk_z]
      _ = (d : ℤ) * (q_cs * f.natDegree - k * (vn - v0)) := by ring
  exact
    { v0, vs, vn, v10, v1n, v20, v2n, hv0, hvs, hvn, hv10, hv1n, hv20, hv2n, hv0_sum, hvn_sum,
      hd_pos, q_cs, k, hq_cs_mul, hk_mul, hk_eq := rfl, hcop, hbal₁, hbal₂, hbal_sum,
      hgap_eq, hidx₁, hidx₂ }

end Helpers

section AddValuationTheorems

/-- Factorization criterion over an integral domain $R$ with an integer-valued additive valuation
$v$ taking $\top$ only at $0$: if $f \in R[X]$ has $\deg f \ge 2$ and $f(0) \neq 0$, some
$s < \deg f$ strictly maximizes $m_i(f)$ among $i < \deg f$, and
$d = \gcd(v(a_s) - v(a_n), n - s)$ satisfies $d = 1$ (if $s = 0$) or
$d = n(n - s)(m_s(f) - m_0(f))$ (if $s \neq 0$), then either $f$ is irreducible in $R[X]$ or
$f$ admits a proper non-unit factorization $f = f_1 f_2$ where $\deg f_1 = 0$ or
$(n - s)/d \mid \deg f_1$. -/
theorem theoremOne_of_addValuation {R : Type*} [CommRing R] [IsDomain R]
    {v : AddValuation R (WithTop ℤ)} (hv : ∀ x : R, v x = ⊤ → x = 0)
    {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ} (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s → newtonSlopeAt f v i < newtonSlopeAt f v s)
    (hcond : if s = 0 then slopeGcd f v 0 = 1 else
      newtonSlopeGap f v s = ((slopeGcd f v s : ℚ) : WithBot ℚ)) :
    Irreducible f ∨ ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      (f₁.natDegree = 0 ∨ (f.natDegree - s) / slopeGcd f v s ∣ f₁.natDegree) := by
  by_cases hirr : Irreducible f
  · exact .inl hirr
  right
  have hf_ne : f ≠ 0 := ne_zero_of_natDegree_gt (by omega : 0 < f.natDegree)
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨f₁, f₂, hf_eq, hnu1, hnu2⟩ := hirr hf_nu
  by_cases hdeg0₁ : f₁.natDegree = 0
  · exact ⟨f₁, f₂, hf_eq, hnu1, hnu2, .inl hdeg0₁⟩
  by_cases hdeg0₂ : f₂.natDegree = 0
  · exact ⟨f₂, f₁, hf_eq.trans (mul_comm f₁ f₂), hnu2, hnu1, .inl hdeg0₂⟩
  have hf1 : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero hdeg0₁
  have hf2 : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero hdeg0₂
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [↓reduceIte] at hcond
    obtain ⟨v0, hv0⟩ := val_eq_coe_of_ne_zero hv hf0
    obtain ⟨vn, hvn⟩ := val_eq_coe_of_ne_zero hv (leadingCoeff_ne_zero.mpr hf_ne)
    obtain ⟨q, hq0, hpure⟩ :=
      forall_mem_newtonSlopes_eq_of_newtonSlopeAt_zero_strict hv hf0 (by omega) hmax
    have hq_eq : q = ((vn - v0 : ℤ) : ℚ) / (f.natDegree : ℚ) := by
      have h0 := newtonSlopeAt_of_eq_coe (by omega : 0 < f.natDegree) hvn hv0
      rw [hq0, Nat.sub_zero, WithBot.coe_eq_coe] at h0
      exact h0
    have hcop_rat : (vn - v0).natAbs.Coprime f.natDegree := by
      have hg := hcond
      rw [slopeGcd_eq_of_eq_coe hv0 hvn] at hg
      simp only [Nat.cast_zero, sub_zero] at hg
      have hgcd_neg : Int.gcd (v0 - vn) (f.natDegree : ℤ) =
          Int.gcd (vn - v0) (f.natDegree : ℤ) := by
        calc Int.gcd (v0 - vn) (f.natDegree : ℤ)
            = Int.gcd (f.natDegree : ℤ) (v0 - vn) := Int.gcd_comm _ _
          _ = Int.gcd (f.natDegree : ℤ) (-(v0 - vn)) := (Int.gcd_neg).symm
          _ = Int.gcd (-(v0 - vn)) (f.natDegree : ℤ) := Int.gcd_comm _ _
          _ = Int.gcd (vn - v0) (f.natDegree : ℤ) := by ring_nf
      rw [hgcd_neg, Int.gcd_def, Int.natAbs_natCast] at hg
      exact hg
    have hden : q.den = f.natDegree := by
      rw [hq_eq]
      have hd := Rat.den_div_eq_of_coprime (a := vn - v0) (b := (f.natDegree : ℤ))
        (by exact_mod_cast (by omega : 0 < f.natDegree)) (by simpa using hcop_rat)
      exact_mod_cast hd
    have hdvd : q.den ∣ f₁.natDegree :=
      den_dvd_natDegree_of_dvd (fun _ hx ↦ AddValuation.toReal_exists_int v hv hx)
        hf0 hpure ⟨f₂, hf_eq⟩
    rw [hden] at hdvd
    have hle := Nat.le_of_dvd hf1 hdvd
    have hdeg_add : f.natDegree = f₁.natDegree + f₂.natDegree := by
      rw [hf_eq, natDegree_mul (ne_zero_of_natDegree_gt hf1) (ne_zero_of_natDegree_gt hf2)]
    omega
  · simp only [hs0, ↓reduceIte] at hcond
    let bal := factor_slope_balance hv hf_eq hf0 (by omega) hf1 hf2 hs hmax
    rw [bal.hgap_eq, WithBot.coe_eq_coe] at hcond
    have hq_int : (slopeGcd f v s : ℤ) * (bal.q_cs * f.natDegree - bal.k * (bal.vn - bal.v0)) =
        (slopeGcd f v s : ℤ) := by
      have hc :
          (((slopeGcd f v s : ℤ) *
            (bal.q_cs * f.natDegree - bal.k * (bal.vn - bal.v0)) : ℤ) : ℚ) =
          ((slopeGcd f v s : ℤ) : ℚ) := by
        simpa using hcond
      exact_mod_cast hc
    have hd_ne : (slopeGcd f v s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr bal.hd_pos.ne'
    have hsum_one : (bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10)) +
        (bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20)) = 1 := by
      rw [bal.hbal_sum]
      exact mul_left_cancel₀ hd_ne (hq_int.trans (mul_one _).symm)
    have h1_nn : 0 ≤ bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10) := bal.hbal₁
    have h2_nn : 0 ≤ bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20) := bal.hbal₂
    have hcases : bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10) = 0 ∨
        bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20) = 0 := by
      omega
    rcases hcases with h1 | h2
    · have hk1 : bal.k ∣ f₁.natDegree :=
        Int.natCast_dvd_natCast.mp
          (bal.hcop.symm.dvd_of_dvd_mul_left ⟨bal.v1n - bal.v10, by linarith⟩)
      exact ⟨f₁, f₂, hf_eq, hnu1, hnu2, .inr (bal.hk_eq ▸ hk1)⟩
    · have hk2 : bal.k ∣ f₂.natDegree :=
        Int.natCast_dvd_natCast.mp
          (bal.hcop.symm.dvd_of_dvd_mul_left ⟨bal.v2n - bal.v20, by linarith⟩)
      exact ⟨f₂, f₁, hf_eq.trans (mul_comm f₁ f₂), hnu2, hnu1, .inr (bal.hk_eq ▸ hk2)⟩

/-- Extended factorization criterion over an integral domain $R$ with an integer-valued additive
valuation $v$ taking $\top$ only at $0$: if $f \in R[X]$ has $\deg f \ge 2$ and $f(0) \neq 0$,
some $s < \deg f$ strictly maximizes $m_i(f)$ among $i < \deg f$, and
$d = \gcd(v(a_s) - v(a_n), n - s)$ satisfies $d = 1$ (if $s = 0$) or $d$ is a proper divisor of
$u = n(n - s)(m_s(f) - m_0(f)) \ge 2$ (if $s \neq 0$), then either $f$ is irreducible in $R[X]$,
or $f$ admits a proper non-unit factor of degree $0$ or a multiple of $(n - s)/d$, or $s \neq 0$
and $f = f_1 f_2$ with $1 \le \deg f_1, \deg f_2$ and
$(n - s)/d \mid (\alpha_2 \deg f_1 - \alpha_1 \deg f_2)$ for some positive integers
$\alpha_1, \alpha_2 < u/d$ summing to $u / d$. -/
theorem theoremTwo_of_addValuation {R : Type*} [CommRing R] [IsDomain R]
    {v : AddValuation R (WithTop ℤ)} (hv : ∀ x : R, v x = ⊤ → x = 0)
    {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ} (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s → newtonSlopeAt f v i < newtonSlopeAt f v s)
    (hcond : if s = 0 then slopeGcd f v 0 = 1 else
      ∃ u : ℕ, 2 ≤ u ∧ newtonSlopeGap f v s = (u : ℚ) ∧
        slopeGcd f v s ∣ u ∧ slopeGcd f v s < u) :
    Irreducible f ∨
      (∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
        (f₁.natDegree = 0 ∨ (f.natDegree - s) / slopeGcd f v s ∣ f₁.natDegree)) ∨
      (s ≠ 0 ∧ ∃ u : ℕ, newtonSlopeGap f v s = (u : ℚ) ∧
        ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        ∃ α₁ α₂ : ℕ, 1 ≤ α₁ ∧ α₁ < u / slopeGcd f v s ∧
          1 ≤ α₂ ∧ α₂ < u / slopeGcd f v s ∧ α₁ + α₂ = u / slopeGcd f v s ∧
          (((f.natDegree - s) / slopeGcd f v s : ℕ) : ℤ) ∣
            (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [↓reduceIte] at hcond
    rcases theoremOne_of_addValuation hv hf0 hfdeg hs hmax (by simpa using hcond) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  simp only [hs0, ↓reduceIte] at hcond
  obtain ⟨u, _, hgap_u, hd_dvd_u, hd_lt_u⟩ := hcond
  by_cases hirr : Irreducible f
  · exact .inl hirr
  have hf_nu : ¬ IsUnit f := fun hu ↦ by
    have h0 := natDegree_eq_zero_of_isUnit hu
    omega
  rw [irreducible_iff] at hirr
  push Not at hirr
  obtain ⟨f₁, f₂, hf_eq, hnu1, hnu2⟩ := hirr hf_nu
  by_cases hdeg0₁ : f₁.natDegree = 0
  · exact .inr (.inl ⟨f₁, f₂, hf_eq, hnu1, hnu2, .inl hdeg0₁⟩)
  by_cases hdeg0₂ : f₂.natDegree = 0
  · exact .inr (.inl ⟨f₂, f₁, hf_eq.trans (mul_comm f₁ f₂), hnu2, hnu1, .inl hdeg0₂⟩)
  have hf1 : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero hdeg0₁
  have hf2 : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero hdeg0₂
  let bal := factor_slope_balance hv hf_eq hf0 (by omega) hf1 hf2 hs hmax
  rw [bal.hgap_eq, WithBot.coe_eq_coe] at hgap_u
  set m := u / slopeGcd f v s
  have hm_mul : slopeGcd f v s * m = u := Nat.mul_div_cancel' hd_dvd_u
  have hm_ge2 : 2 ≤ m := by
    have h1 : slopeGcd f v s * 1 < slopeGcd f v s * m := by
      rw [mul_one, hm_mul]
      exact hd_lt_u
    have hm_gt1 : 1 < m := Nat.lt_of_mul_lt_mul_left h1
    omega
  have hd_ne : (slopeGcd f v s : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr bal.hd_pos.ne'
  have hsum_m : (bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10)) +
      (bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20)) = (m : ℤ) := by
    rw [bal.hbal_sum]
    have hq_u : ((slopeGcd f v s : ℤ) * (bal.q_cs * f.natDegree - bal.k * (bal.vn - bal.v0)) : ℤ) =
        (u : ℤ) := by
      exact_mod_cast hgap_u
    have hm_z : (slopeGcd f v s : ℤ) * (m : ℤ) = (u : ℤ) := by exact_mod_cast hm_mul
    exact mul_left_cancel₀ hd_ne (hq_u.trans hm_z.symm)
  by_cases hα₁_0 : bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10) = 0
  · have hk1 : bal.k ∣ f₁.natDegree :=
      Int.natCast_dvd_natCast.mp
        (bal.hcop.symm.dvd_of_dvd_mul_left ⟨bal.v1n - bal.v10, by linarith⟩)
    exact .inr (.inl ⟨f₁, f₂, hf_eq, hnu1, hnu2, .inr (bal.hk_eq ▸ hk1)⟩)
  by_cases hα₂_0 : bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20) = 0
  · have hk2 : bal.k ∣ f₂.natDegree :=
      Int.natCast_dvd_natCast.mp
        (bal.hcop.symm.dvd_of_dvd_mul_left ⟨bal.v2n - bal.v20, by linarith⟩)
    exact .inr (.inl ⟨f₂, f₁, hf_eq.trans (mul_comm f₁ f₂), hnu2, hnu1, .inr (bal.hk_eq ▸ hk2)⟩)
  obtain ⟨α₁, hα₁⟩ := Int.eq_ofNat_of_zero_le bal.hbal₁
  obtain ⟨α₂, hα₂⟩ := Int.eq_ofNat_of_zero_le bal.hbal₂
  have hα₁_pos : 1 ≤ α₁ := by omega
  have hα₂_pos : 1 ≤ α₂ := by omega
  have hα_sum : α₁ + α₂ = m := by omega
  have hα₁_lt : α₁ < m := by omega
  have hα₂_lt : α₂ < m := by omega
  have hid : bal.q_cs * ((α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) =
      (bal.k : ℤ) * ((α₂ : ℤ) * (bal.v1n - bal.v10) - (α₁ : ℤ) * (bal.v2n - bal.v20)) := by
    have h1 : (α₁ : ℤ) = bal.q_cs * f₁.natDegree - bal.k * (bal.v1n - bal.v10) := hα₁.symm
    have h2 : (α₂ : ℤ) = bal.q_cs * f₂.natDegree - bal.k * (bal.v2n - bal.v20) := hα₂.symm
    rw [h1, h2]
    ring
  have hdvd_comb : (bal.k : ℤ) ∣
      (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ) :=
    bal.hcop.symm.dvd_of_dvd_mul_left
      ⟨(α₂ : ℤ) * (bal.v1n - bal.v10) - (α₁ : ℤ) * (bal.v2n - bal.v20), hid⟩
  refine .inr (.inr ⟨hs0, u, ?_, f₁, f₂, hf_eq, hf1, hf2, α₁, α₂, hα₁_pos, hα₁_lt,
    hα₂_pos, hα₂_lt, hα_sum, bal.hk_eq ▸ hdvd_comb⟩)
  rw [bal.hgap_eq, WithBot.coe_eq_coe]
  exact hgap_u

end AddValuationTheorems

section DiscreteValuationRingTheorems

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]

/-- Factorization criterion over a discrete valuation ring $R$: if
$f = a_0 + a_1 X + \cdots + a_n X^n \in R[X]$ satisfies $a_0 \neq 0$ and $n \ge 2$, some
$s \in \{0, \dots, n - 1\}$ strictly maximizes $m_i(f)$ among $i < n$, and
$d = \gcd(v(a_s) - v(a_n), n - s)$ satisfies $d = n(n - s)(m_s(f) - m_0(f))$ if $s \neq 0$ and
$d = 1$ if $s = 0$, then either $f$ is irreducible in $R[X]$ or $f$ admits a proper non-unit
factor $f_1 \in R[X]$ whose degree is $0$ or a multiple of $(n - s)/d$. -/
theorem theoremOne {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ}
    (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s =
        ((slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s : ℚ) : WithBot ℚ)) :
    Irreducible f ∨ ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      (f₁.natDegree = 0 ∨
        (f.natDegree - s) / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∣
          f₁.natDegree) :=
  theoremOne_of_addValuation
    (fun _ hx ↦ IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx) hf0 hfdeg hs hmax hcond

/-- Extended factorization criterion over a discrete valuation ring $R$: if
$f = a_0 + a_1 X + \cdots + a_n X^n \in R[X]$ satisfies $a_0 \neq 0$ and $n \ge 2$, some
$s < n$ strictly maximizes $m_i(f)$ among $i < n$, and $d = \gcd(v(a_s) - v(a_n), n - s)$
satisfies $d = 1$ if $s = 0$, or $d$ is a proper divisor of
$u = n(n - s)(m_s(f) - m_0(f)) \ge 2$ if $s \neq 0$, then either $f$ is irreducible in $R[X]$,
or $f$ has a proper non-unit factor of degree $0$ or a multiple of $(n - s)/d$, or $s \neq 0$ and
$f = f_1 f_2$ with $1 \le \deg f_1, \deg f_2$ and $(n - s)/d$ dividing
$\alpha_2 \deg f_1 - \alpha_1 \deg f_2$ for some $\alpha_1, \alpha_2 \in \{1, \dots, (u/d) - 1\}$
with $\alpha_1 + \alpha_2 = u / d$. -/
theorem theoremTwo {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ}
    (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      ∃ u : ℕ, 2 ≤ u ∧ newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (u : ℚ) ∧
        slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∣ u ∧
        slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s < u) :
    Irreducible f ∨
      (∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
        (f₁.natDegree = 0 ∨
          (f.natDegree - s) / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∣
            f₁.natDegree)) ∨
      (s ≠ 0 ∧ ∃ u : ℕ, newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (u : ℚ) ∧
        ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        ∃ α₁ α₂ : ℕ,
          1 ≤ α₁ ∧ α₁ < u / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∧
          1 ≤ α₂ ∧ α₂ < u / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∧
          α₁ + α₂ = u / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∧
          (((f.natDegree - s) / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s : ℕ) : ℤ) ∣
            (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) :=
  theoremTwo_of_addValuation
    (fun _ hx ↦ IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx) hf0 hfdeg hs hmax hcond

/-- Coprime specialization ($d = 1$, $u = 1$) of `theoremOne` over a discrete valuation ring
$R$: if $f \in R[X]$ has $\deg f \ge 2$, $f(0) \neq 0$, strict maximum secant slope at
$s < \deg f$, $n(n - s)(m_s(f) - m_0(f)) = 1$, and $\gcd(v(a_s) - v(a_n), n - s) = 1$, then $f$
is either irreducible in $R[X]$ or admits a proper non-unit factor whose degree is a multiple of
$n - s$. -/
theorem stefanescuTheoremA {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ}
    (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hgap : newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (1 : ℚ))
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 1) :
    Irreducible f ∨ ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      f.natDegree - s ∣ f₁.natDegree := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have hne : newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) 0 ≠ ⊥ := by
      have h0 := hmax 1 (by omega) (by omega)
      exact ne_bot_of_gt h0
    rw [newtonSlopeGap_zero hne] at hgap
    have h01 : (0 : ℚ) = 1 := WithBot.coe_eq_coe.mp hgap
    norm_num at h01
  have hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s =
        ((slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s : ℚ) : WithBot ℚ) := by
    simp [hs0, hgap, hgcd]
  rcases theoremOne hf0 hfdeg hs hmax hcond with h | ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg⟩
  · exact .inl h
  · refine .inr ⟨f₁, f₂, hmul, hnu1, hnu2, ?_⟩
    rcases hdeg with h0 | hd
    · rw [h0]; exact dvd_zero _
    · rwa [hgcd, Nat.div_one] at hd

/-- Coprime specialization ($d = 1$, $u \ge 2$) of `theoremTwo` over a discrete valuation ring
$R$: if $f \in R[X]$ has $\deg f \ge 2$, $f(0) \neq 0$, strict maximum secant slope at
$s < \deg f$, $u = n(n - s)(m_s(f) - m_0(f)) \ge 2$, and $\gcd(v(a_s) - v(a_n), n - s) = 1$,
then $f$ is either irreducible, or admits a proper non-unit factor whose degree is a multiple of
$n - s$, or factors as $f = f_1 f_2$ with $1 \le \deg f_1, \deg f_2$ and
$n - s \mid (\alpha_2 \deg f_1 - \alpha_1 \deg f_2)$ for some
$\alpha_1, \alpha_2 \in \{1, \dots, u - 1\}$. -/
theorem stefanescuTheoremB {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ}
    (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    {u : ℕ} (hu : 2 ≤ u)
    (hgap : newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (u : ℚ))
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 1) :
    Irreducible f ∨
      (∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
        f.natDegree - s ∣ f₁.natDegree) ∨
      (∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
        ∃ α₁ α₂ : ℕ, 1 ≤ α₁ ∧ α₁ < u ∧ 1 ≤ α₂ ∧ α₂ < u ∧
          ((f.natDegree - s : ℕ) : ℤ) ∣
            (α₂ : ℤ) * (f₁.natDegree : ℤ) - (α₁ : ℤ) * (f₂.natDegree : ℤ)) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    have hne : newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) 0 ≠ ⊥ :=
      ne_bot_of_gt (hmax 1 (by omega) (by omega))
    rw [newtonSlopeGap_zero hne] at hgap
    have h0u : (0 : ℚ) = (u : ℚ) := WithBot.coe_eq_coe.mp hgap
    have hu0 : (u : ℚ) = 0 := h0u.symm
    have : u = 0 := by exact_mod_cast hu0
    omega
  have hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      ∃ u' : ℕ, 2 ≤ u' ∧ newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (u' : ℚ) ∧
        slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∣ u' ∧
        slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s < u' := by
    simp only [hs0, ↓reduceIte]
    exact ⟨u, hu, hgap, hgcd ▸ one_dvd u, hgcd ▸ (by omega)⟩
  rcases theoremTwo hf0 hfdeg hs hmax hcond with h | h | ⟨_, u', hgap', f₁, f₂, hmul, hf1, hf2,
      α₁, α₂, h1, h1u, h2, h2u, _, hdvd⟩
  · exact .inl h
  · obtain ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg⟩ := h
    refine .inr (.inl ⟨f₁, f₂, hmul, hnu1, hnu2, ?_⟩)
    rcases hdeg with h0 | hd
    · rw [h0]; exact dvd_zero _
    · rwa [hgcd, Nat.div_one] at hd
  · have hu_eq : u' = u := by
      have hq : ((u' : ℚ) : WithBot ℚ) = (u : ℚ) := hgap'.symm.trans hgap
      exact_mod_cast WithBot.coe_eq_coe.mp hq
    subst hu_eq
    rw [hgcd, Nat.div_one] at h1u h2u hdvd
    exact .inr (.inr ⟨f₁, f₂, hmul, hf1, hf2, α₁, α₂, h1, h1u, h2, h2u, hdvd⟩)

/-- When the leading coefficient of $f \in R[X]$ has valuation $0$ (hence is a unit in $R$), $f$
has no non-unit constant factors, so under the hypotheses of `theoremOne` every reducible
factorization yields non-constant factors with $(n - s)/d \mid \deg f_1$. -/
theorem theoremOne_of_leadingCoeff_val_zero {f : R[X]} (hf0 : f.coeff 0 ≠ 0)
    (hfdeg : 2 ≤ f.natDegree) (hlead : IsDiscreteValuationRing.dvrIntAddVal R f.leadingCoeff = 0)
    {s : ℕ} (hs : s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s =
        ((slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s : ℚ) : WithBot ℚ)) :
    Irreducible f ∨ ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ 1 ≤ f₁.natDegree ∧ 1 ≤ f₂.natDegree ∧
      (f.natDegree - s) / slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s ∣
        f₁.natDegree := by
  have hunit_lead : IsUnit f.leadingCoeff :=
    IsDiscreteValuationRing.dvrIntAddVal_eq_zero_iff.mp hlead
  rcases theoremOne hf0 hfdeg hs hmax hcond with h | ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg⟩
  · exact .inl h
  · have hlc : f₁.leadingCoeff * f₂.leadingCoeff = f.leadingCoeff := by
      rw [← leadingCoeff_mul, ← hmul]
    have hdeg1 : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hu1 : IsUnit f₁.leadingCoeff := isUnit_of_mul_isUnit_left (hlc.symm ▸ hunit_lead)
      rw [leadingCoeff, h0] at hu1
      exact hnu1 (by rw [eq_C_of_natDegree_eq_zero h0]; exact isUnit_C.mpr hu1)
    have hdeg2 : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero fun h0 ↦ by
      have hu2 : IsUnit f₂.leadingCoeff := isUnit_of_mul_isUnit_right (hlc.symm ▸ hunit_lead)
      rw [leadingCoeff, h0] at hu2
      exact hnu2 (by rw [eq_C_of_natDegree_eq_zero h0]; exact isUnit_C.mpr hu2)
    refine .inr ⟨f₁, f₂, hmul, hdeg1, hdeg2, ?_⟩
    rcases hdeg with h0 | hd
    · omega
    · exact hd

private lemma remark_d_eq_two_coeff_n2_val {f f₁ f₂ : R[X]} (hmul : f = f₁ * f₂)
    {s k : ℕ} (hs : s < f.natDegree)
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 2)
    (hk_two : 2 * k = f.natDegree - s) (hk_pos : 0 < k) (hm3 : f₁.natDegree = 3 * k)
    (hn2_lt_k : f₂.natDegree < k)
    (bal : FactorSlopeBalance R (IsDiscreteValuationRing.dvrIntAddVal R) f f₁ f₂ s)
    (hk_bal : bal.k = k) (hc10_eq : bal.v1n - bal.v10 = 3 * bal.q_cs) :
    IsDiscreteValuationRing.dvrIntAddVal R (f.coeff f₂.natDegree) =
      IsDiscreteValuationRing.dvrIntAddVal R (f₁.coeff 0 * f₂.leadingCoeff) := by
  let v := IsDiscreteValuationRing.dvrIntAddVal R
  have hv : ∀ x : R, v x = ⊤ → x = 0 := fun _ hx ↦
    IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx
  have hmem : ((0, f₂.natDegree) : ℕ × ℕ) ∈ Finset.antidiagonal f₂.natDegree :=
    Finset.mem_antidiagonal.mpr (zero_add f₂.natDegree)
  have hn2_eq : f.coeff f₂.natDegree =
      f₁.coeff 0 * f₂.leadingCoeff +
        ∑ x ∈ (Finset.antidiagonal f₂.natDegree).erase (0, f₂.natDegree),
          f₁.coeff x.1 * f₂.coeff x.2 := by
    rw [hmul, coeff_mul, leadingCoeff, ← Finset.add_sum_erase _ _ hmem]
  rw [hn2_eq]
  refine AddValuation.map_add_eq_of_lt_left v ?_
  have hmain_val : v (f₁.coeff 0 * f₂.leadingCoeff) =
      ((bal.v10 + bal.v2n : ℤ) : WithTop ℤ) := by
    rw [v.map_mul, bal.hv10, bal.hv2n, WithTop.coe_add]
  rw [hmain_val]
  refine AddValuation.map_lt_sum v WithTop.coe_ne_top fun x hx ↦ ?_
  obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
  have hx_sum : x.1 + x.2 = f₂.natDegree := Finset.mem_antidiagonal.mp hx_mem
  have hx1_pos : 0 < x.1 := by
    by_contra hx0
    have hx1z : x.1 = 0 := by omega
    exact hx_ne (Prod.ext hx1z (by omega))
  rcases eq_or_ne (f₁.coeff x.1) 0 with hx1_0 | hx1_ne0
  · rw [hx1_0, zero_mul, v.map_zero]; exact WithTop.coe_lt_top _
  rcases eq_or_ne (f₂.coeff x.2) 0 with hx2_0 | hx2_ne0
  · rw [hx2_0, mul_zero, v.map_zero]; exact WithTop.coe_lt_top _
  obtain ⟨vx1, hvx1⟩ := val_eq_coe_of_ne_zero hv hx1_ne0
  obtain ⟨vx2, hvx2⟩ := val_eq_coe_of_ne_zero hv hx2_ne0
  rw [v.map_mul, hvx1, hvx2, ← WithTop.coe_add, WithTop.coe_lt_coe]
  have hx1_lt_n1 : x.1 < f₁.natDegree := by omega
  have hx2_lt_n2 : x.2 < f₂.natDegree := by omega
  have hs1 : ((bal.v1n - vx1 : ℤ) : ℚ) / ((f₁.natDegree - x.1 : ℕ) : ℚ) ≤
      ((bal.vn - bal.vs : ℤ) : ℚ) / ((f.natDegree - s : ℕ) : ℚ) := by
    have hle := (newtonSlopeAt_le_newtonIndex f₁ v hx1_lt_n1).trans bal.hidx₁
    rw [newtonSlopeAt_of_eq_coe hx1_lt_n1 bal.hv1n hvx1,
      newtonSlopeAt_of_eq_coe hs bal.hvn bal.hvs, WithBot.coe_le_coe] at hle
    exact hle
  have hs2 : ((bal.v2n - vx2 : ℤ) : ℚ) / ((f₂.natDegree - x.2 : ℕ) : ℚ) ≤
      ((bal.vn - bal.vs : ℤ) : ℚ) / ((f.natDegree - s : ℕ) : ℚ) := by
    have hle := (newtonSlopeAt_le_newtonIndex f₂ v hx2_lt_n2).trans bal.hidx₂
    rw [newtonSlopeAt_of_eq_coe hx2_lt_n2 bal.hv2n hvx2,
      newtonSlopeAt_of_eq_coe hs bal.hvn bal.hvs, WithBot.coe_le_coe] at hle
    exact hle
  have hslope_rat : ((bal.vn - bal.vs : ℤ) : ℚ) / ((f.natDegree - s : ℕ) : ℚ) =
      (bal.q_cs : ℚ) / (k : ℚ) := by
    have hcs : ((bal.vn - bal.vs : ℤ) : ℚ) = 2 * (bal.q_cs : ℚ) := by
      have := bal.hq_cs_mul
      rw [hgcd] at this
      exact_mod_cast this.symm
    have hns : ((f.natDegree - s : ℕ) : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk_two.symm
    rw [hcs, hns]
    field_simp
  have hk_q : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr hk_pos
  have hsub1_q : (0 : ℚ) < ((f₁.natDegree - x.1 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hx1_lt_n1)
  have hsub2_q : (0 : ℚ) < ((f₂.natDegree - x.2 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt hx2_lt_n2)
  rw [hslope_rat, div_le_div_iff₀ hsub1_q hk_q] at hs1
  rw [hslope_rat, div_le_div_iff₀ hsub2_q hk_q] at hs2
  have hz1 : (k : ℤ) * (bal.v1n - vx1) ≤ bal.q_cs * ((f₁.natDegree - x.1 : ℕ) : ℤ) := by
    have hq1 : ((k : ℤ) * (bal.v1n - vx1) : ℚ) ≤
        (bal.q_cs * ((f₁.natDegree - x.1 : ℕ) : ℤ) : ℚ) := by
      push_cast at hs1 ⊢
      nlinarith [hs1]
    exact_mod_cast hq1
  have hz2 : (k : ℤ) * (bal.v2n - vx2) ≤ bal.q_cs * ((f₂.natDegree - x.2 : ℕ) : ℤ) := by
    have hq2 : ((k : ℤ) * (bal.v2n - vx2) : ℚ) ≤
        (bal.q_cs * ((f₂.natDegree - x.2 : ℕ) : ℤ) : ℚ) := by
      push_cast at hs2 ⊢
      nlinarith [hs2]
    exact_mod_cast hq2
  have hstrict1 : (k : ℤ) * bal.v10 + bal.q_cs * (x.1 : ℤ) < (k : ℤ) * vx1 := by
    have hn1_sub : ((f₁.natDegree - x.1 : ℕ) : ℤ) = 3 * (k : ℤ) - (x.1 : ℤ) := by omega
    rw [hn1_sub] at hz1
    have hle_vx1 : (k : ℤ) * bal.v10 + bal.q_cs * (x.1 : ℤ) ≤ (k : ℤ) * vx1 := by
      nlinarith [hc10_eq]
    refine lt_of_le_of_ne hle_vx1 fun heq ↦ ?_
    have hdvd_j : (k : ℤ) ∣ bal.q_cs * (x.1 : ℤ) := ⟨vx1 - bal.v10, by linarith⟩
    have hcop' : IsCoprime bal.q_cs (k : ℤ) := hk_bal ▸ bal.hcop
    have hdvd_x1 : k ∣ x.1 :=
      Int.natCast_dvd_natCast.mp (hcop'.symm.dvd_of_dvd_mul_left hdvd_j)
    have hle_x1 : k ≤ x.1 := Nat.le_of_dvd hx1_pos hdvd_x1
    omega
  have hge2 : (k : ℤ) * bal.v2n - bal.q_cs * (x.1 : ℤ) ≤ (k : ℤ) * vx2 := by
    have hn2_sub : ((f₂.natDegree - x.2 : ℕ) : ℤ) = (x.1 : ℤ) := by omega
    rw [hn2_sub] at hz2
    linarith
  have hscaled_lt : (k : ℤ) * (bal.v10 + bal.v2n) < (k : ℤ) * (vx1 + vx2) := by linarith
  exact lt_of_mul_lt_mul_left hscaled_lt (Int.natCast_nonneg k)

private lemma remark_d_eq_two_ne_three {f f₁ f₂ : R[X]} (hmul : f = f₁ * f₂)
    (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) (hf1 : 1 ≤ f₁.natDegree)
    (hf2 : 1 ≤ f₂.natDegree) (hdeg_add : f.natDegree = f₁.natDegree + f₂.natDegree) {s k : ℕ}
    (hs_half : 2 * s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 2)
    (hgap : newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (2 : ℚ))
    (hk_two : 2 * k = f.natDegree - s) (hk_pos : 0 < k) (hm3 : f₁.natDegree = 3 * k) : False := by
  let v := IsDiscreteValuationRing.dvrIntAddVal R
  have hs : s < f.natDegree := by omega
  have hv : ∀ x : R, v x = ⊤ → x = 0 := fun _ hx ↦
    IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx
  let bal := factor_slope_balance hv hmul hf0 (by omega) hf1 hf2 hs hmax
  have hk_bal : bal.k = k := by rw [bal.hk_eq, hgcd]; omega
  have hk_ge2 : 2 ≤ k := by omega
  have hn2_lt_k : f₂.natDegree < k := by omega
  have hn2_lt_s : f₂.natDegree < s := by omega
  have hn2_ne_s : f₂.natDegree ≠ s := by omega
  have hgap_int : (2 : ℤ) * (bal.q_cs * f.natDegree - k * (bal.vn - bal.v0)) = 2 := by
    have hg := hgap
    rw [bal.hgap_eq, WithBot.coe_eq_coe] at hg
    have hz : ((slopeGcd f v s : ℤ) *
        (bal.q_cs * f.natDegree - bal.k * (bal.vn - bal.v0)) : ℤ) = 2 := by
      exact_mod_cast hg
    rwa [hgcd, hk_bal] at hz
  have hbal_sum1 : (bal.q_cs * f₁.natDegree - k * (bal.v1n - bal.v10)) +
      (bal.q_cs * f₂.natDegree - k * (bal.v2n - bal.v20)) = 1 := by
    rw [← hk_bal, bal.hbal_sum, hk_bal]
    linarith
  have hbal1_mul : bal.q_cs * f₁.natDegree - k * (bal.v1n - bal.v10) =
      (k : ℤ) * (3 * bal.q_cs - (bal.v1n - bal.v10)) := by
    have hm' : (f₁.natDegree : ℤ) = 3 * (k : ℤ) := by exact_mod_cast hm3
    rw [hm']
    ring
  have hc10_eq : bal.v1n - bal.v10 = 3 * bal.q_cs := by
    have h1_nn : 0 ≤ bal.q_cs * f₁.natDegree - k * (bal.v1n - bal.v10) := hk_bal ▸ bal.hbal₁
    have h2_nn : 0 ≤ bal.q_cs * f₂.natDegree - k * (bal.v2n - bal.v20) := hk_bal ▸ bal.hbal₂
    rw [hbal1_mul] at h1_nn hbal_sum1
    have hle1 : (k : ℤ) * (3 * bal.q_cs - (bal.v1n - bal.v10)) ≤ 1 := by linarith
    nlinarith
  have hcoeff_n2 := remark_d_eq_two_coeff_n2_val hmul hs hgcd hk_two hk_pos hm3 hn2_lt_k bal
    hk_bal hc10_eq
  have hvn2_val : v (f.coeff f₂.natDegree) = ((bal.v10 + bal.v2n : ℤ) : WithTop ℤ) := by
    rw [hcoeff_n2, v.map_mul, bal.hv10, bal.hv2n, WithTop.coe_add]
  have hslope_n2_eq : newtonSlopeAt f v f₂.natDegree = newtonSlopeAt f v s := by
    rw [newtonSlopeAt_of_eq_coe (by omega : f₂.natDegree < f.natDegree) bal.hvn hvn2_val,
      newtonSlopeAt_of_eq_coe hs bal.hvn bal.hvs, WithBot.coe_eq_coe]
    have hnum_left : ((bal.vn - (bal.v10 + bal.v2n) : ℤ) : ℚ) = 3 * (bal.q_cs : ℚ) := by
      have : bal.vn - (bal.v10 + bal.v2n) = 3 * bal.q_cs := by linarith [bal.hvn_sum, hc10_eq]
      exact_mod_cast this
    have hden_left : ((f.natDegree - f₂.natDegree : ℕ) : ℚ) = 3 * (k : ℚ) := by
      have : f.natDegree - f₂.natDegree = 3 * k := by rw [hdeg_add, Nat.add_sub_cancel, hm3]
      exact_mod_cast this
    have hnum_right : ((bal.vn - bal.vs : ℤ) : ℚ) = 2 * (bal.q_cs : ℚ) := by
      have := bal.hq_cs_mul
      rw [hgcd] at this
      exact_mod_cast this.symm
    have hden_right : ((f.natDegree - s : ℕ) : ℚ) = 2 * (k : ℚ) := by exact_mod_cast hk_two.symm
    rw [hnum_left, hden_left, hnum_right, hden_right]
    field_simp
  exact (hmax f₂.natDegree (by omega) hn2_ne_s).ne hslope_n2_eq

/-- Under the hypotheses of `theoremOne` with $d = 2$ and $0 < s < n/2$, $f$ is either
irreducible in $R[X]$ or admits a proper non-unit factor $f_1 \in R[X]$ of degree $0$,
$(n - s)/2$, or $n - s$ (with the $m = 3$ multiple ruled out by the valuation estimate at degree
$n - 3(n - s)/2$). -/
theorem remark_d_eq_two {f : R[X]} (hf0 : f.coeff 0 ≠ 0) (hfdeg : 2 ≤ f.natDegree) {s : ℕ}
    (hs_pos : 0 < s) (hs_half : 2 * s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 2)
    (hgap : newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (2 : ℚ)) :
    Irreducible f ∨ ∃ f₁ f₂ : R[X], f = f₁ * f₂ ∧ ¬ IsUnit f₁ ∧ ¬ IsUnit f₂ ∧
      (f₁.natDegree = 0 ∨ f₁.natDegree = (f.natDegree - s) / 2 ∨
        f₁.natDegree = f.natDegree - s) := by
  have hs : s < f.natDegree := by omega
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hcond : if s = 0 then slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) 0 = 1 else
      newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s =
        ((slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s : ℚ) : WithBot ℚ) := by
    simp [hs0, hgap, hgcd]
  rcases theoremOne hf0 hfdeg hs hmax hcond with hirr | ⟨f₁, f₂, hmul, hnu1, hnu2, hdeg⟩
  · exact .inl hirr
  · rcases hdeg with h0 | hdvd
    · exact .inr ⟨f₁, f₂, hmul, hnu1, hnu2, .inl h0⟩
    by_cases h0₁ : f₁.natDegree = 0
    · exact .inr ⟨f₁, f₂, hmul, hnu1, hnu2, .inl h0₁⟩
    by_cases h0₂ : f₂.natDegree = 0
    · exact .inr ⟨f₂, f₁, hmul.trans (mul_comm f₁ f₂), hnu2, hnu1, .inl h0₂⟩
    have hf1 : 1 ≤ f₁.natDegree := Nat.pos_of_ne_zero h0₁
    have hf2 : 1 ≤ f₂.natDegree := Nat.pos_of_ne_zero h0₂
    have hf1_ne : f₁ ≠ 0 := ne_zero_of_natDegree_gt hf1
    have hf2_ne : f₂ ≠ 0 := ne_zero_of_natDegree_gt hf2
    have hdeg_add : f.natDegree = f₁.natDegree + f₂.natDegree := by
      rw [hmul, natDegree_mul hf1_ne hf2_ne]
    rw [hgcd] at hdvd
    set k := (f.natDegree - s) / 2
    have hk_two : 2 * k = f.natDegree - s := by
      let bal := factor_slope_balance
        (fun _ hx ↦ IsDiscreteValuationRing.dvrIntAddVal_eq_top_iff.mp hx)
        hmul hf0 (by omega) hf1 hf2 hs hmax
      simpa [hgcd, bal.hk_eq] using bal.hk_mul
    obtain ⟨m, hm⟩ := hdvd
    have hk_pos : 0 < k := by omega
    have hm_pos : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm'
      · simp at hm; omega
      · exact hm'
    have hm_lt4 : m < 4 := by
      by_contra hm4
      push Not at hm4
      have h1 : f.natDegree < 4 * k := by omega
      have h2 : 4 * k ≤ m * k := Nat.mul_le_mul_right k hm4
      rw [mul_comm] at hm
      omega
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · exact .inr ⟨f₁, f₂, hmul, hnu1, hnu2, .inr (.inl (by simpa using hm))⟩
    · exact .inr ⟨f₁, f₂, hmul, hnu1, hnu2, .inr (.inr (by rw [hm, mul_comm, hk_two]))⟩
    · exact (remark_d_eq_two_ne_three hmul hf0 hfdeg hf1 hf2 hdeg_add hs_half hmax hgcd hgap
        hk_two hk_pos (by rw [hm, mul_comm])).elim

/-- Primitive case of `remark_d_eq_two`: if in addition $f$ is primitive in $R[X]$, then with
$d = 2$ and $0 < s < n/2$, $f$ is either irreducible in $R[X]$ or admits a factor $f_1 \in R[X]$
of degree $(n - s)/2$ or $n - s$. -/
theorem remark_d_eq_two_of_isPrimitive {f : R[X]} (hfprim : f.IsPrimitive) (hf0 : f.coeff 0 ≠ 0)
    (hfdeg : 2 ≤ f.natDegree) {s : ℕ} (hs_pos : 0 < s) (hs_half : 2 * s < f.natDegree)
    (hmax : ∀ i < f.natDegree, i ≠ s →
      newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) i <
        newtonSlopeAt f (IsDiscreteValuationRing.dvrIntAddVal R) s)
    (hgcd : slopeGcd f (IsDiscreteValuationRing.dvrIntAddVal R) s = 2)
    (hgap : newtonSlopeGap f (IsDiscreteValuationRing.dvrIntAddVal R) s = (2 : ℚ)) :
    Irreducible f ∨ ∃ f₁ : R[X], f₁ ∣ f ∧
      (f₁.natDegree = (f.natDegree - s) / 2 ∨ f₁.natDegree = f.natDegree - s) := by
  rcases remark_d_eq_two hf0 hfdeg hs_pos hs_half hmax hgcd hgap with
      hirr | ⟨f₁, f₂, hmul, hnu1, _, hdeg⟩
  · exact .inl hirr
  · rcases hdeg with h0 | hdeg
    · exfalso
      have hf1_eq : f₁ = C (f₁.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hc : C (f₁.coeff 0) ∣ f := ⟨f₂, by conv_lhs => rw [hmul, hf1_eq]⟩
      have hu : IsUnit (f₁.coeff 0) := (isPrimitive_iff_isUnit_of_C_dvd.mp hfprim) _ hc
      exact hnu1 (hf1_eq ▸ isUnit_C.mpr hu)
    · exact .inr ⟨f₁, ⟨f₂, hmul⟩, hdeg⟩

end DiscreteValuationRingTheorems

end Polynomial

end Papers.arxiv_2308_03046
