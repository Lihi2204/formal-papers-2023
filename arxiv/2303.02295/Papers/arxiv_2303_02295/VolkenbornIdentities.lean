module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, Hye Kyung Kim,
   "Some identities on degenerate hyperbolic functions arising from $p$-adic integrals on
   $\mathbb{Z}_p$", arXiv:2303.02295, https://arxiv.org/abs/2303.02295v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_02295.DegenerateHyperbolic
public import Papers.arxiv_2303_02295.GeneratingNumbers

/-!
# Volkenborn Integrals of Degenerate Hyperbolic Functions and Degenerate Bernoulli Identities

Evaluates the Volkenborn integrals $\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x)$ and
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x)$ via the $p$-adic difference equations on
$\mathbb{Z}_p$, establishes their Taylor-series expansions in terms of fully degenerate Bernoulli
numbers $\beta_{n, \lambda}$, recalls the algebraic reflection identity
$-(n - 1)!(-\lambda)^{n-1} = \beta_{n, \lambda} - (-1)^n \beta_{n, -\lambda}$, and derives the
generating expansion of $\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$ in terms of
$\beta_{m, \lambda}$ and Cauchy numbers of the first kind $C_{n-m}$. All results are proved under
standard Lean axioms.

## Main declarations
- `Papers.arxiv_2303_02295.degBernoulli_zero_sub_neg_param`,
  `Papers.arxiv_2303_02295.degBernoulli_sub_neg_param`,
  `Papers.arxiv_2303_02295.degBernoulli_sub_neg_param_succ`: degenerate Bernoulli reflection
  identities.
- `Papers.arxiv_2303_02295.volkenborn_degCosh_shift_eq`,
  `Papers.arxiv_2303_02295.volkenborn_degSinh_shift_eq`: coupled Volkenborn shift system.
- `Papers.arxiv_2303_02295.volkenbornIntegral_degSinh`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degSinh_logForm`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degCosh`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degCosh_logForm`: closed-form Volkenborn
  integrals.
- `Papers.arxiv_2303_02295.theorem4_degCosh`, `Papers.arxiv_2303_02295.theorem4_degSinh`,
  `Papers.arxiv_2303_02295.theorem4_degCosh_logForm`,
  `Papers.arxiv_2303_02295.theorem4_degSinh_logForm`: normalized Volkenborn integral identities.
- `Papers.arxiv_2303_02295.volkenbornIntegral_degCosh_eq_tsum`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degSinh_eq_tsum`,
  `Papers.arxiv_2303_02295.volkenbornIntegral_degSinh_eq_tsum_succ`,
- `Papers.arxiv_2303_02295.neg_half_div_lam_mul_degLog_eq_tsum`,
  `Papers.arxiv_2303_02295.neg_half_div_lam_mul_degLog_eq_tsum_succ`,
  `Papers.arxiv_2303_02295.degLog_counterexample_of_norm_eq_one`,
  `Papers.arxiv_2303_02295.half_mul_degCoth_half_eq_tsum_mul_tsum`,
  `Papers.arxiv_2303_02295.half_mul_degCoth_half_eq_tsum`: $p$-adic integral Taylor series,
  `\eqref{eq29}` boundary counterexample on $\|\lambda a\|_3 = 1$, and Cauchy-product expansion of
  $\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$.

## Source correspondence
Formalizes Section 2 (`main.tex`, `arXiv:2303.02295v1`,
lines 289–408):
- Equations `\eqref{eq18}` and `\eqref{eq20}`: `volkenborn_degCosh_shift_eq`,
  `volkenborn_degSinh_shift_eq`.
- Equations `\eqref{eq21}` and `\eqref{eq23}`: `volkenbornIntegral_degSinh`,
  `volkenbornIntegral_degSinh_logForm`, `volkenbornIntegral_degCosh`,
  `volkenbornIntegral_degCosh_logForm`.
- Theorem 4 (`main.tex`, lines 332–340): `theorem4_degCosh`, `theorem4_degSinh`,
  `theorem4_degCosh_logForm`, `theorem4_degSinh_logForm`.
- Equation `\eqref{eq25}` (`main.tex`, lines 354–361): `volkenbornIntegral_degCosh_eq_tsum`,
  `half_mul_degCoth_half_eq_tsum_mul_tsum`, `half_mul_degCoth_half_eq_tsum`.
- Equations `\eqref{eq28}` and `\eqref{eq29}` (`main.tex`, lines 372–387):
  `volkenbornIntegral_degSinh_eq_tsum`, `volkenbornIntegral_degSinh_eq_tsum_succ`,
  `neg_half_div_lam_mul_degLog_eq_tsum`, `neg_half_div_lam_mul_degLog_eq_tsum_succ`, and boundary
  counterexample `degLog_counterexample_of_norm_eq_one`.
- Theorem 5 (`main.tex`, lines 393–407): `degBernoulli_sub_neg_param`,
  `degBernoulli_sub_neg_param_succ`, `degBernoulli_zero_sub_neg_param`,
  `half_mul_degCoth_half_eq_tsum`.

## Formalization notes
- `\eqref{eq29}` (`main.tex`, line 385) states $|\lambda a|_p \le 1$, whereas the $p$-adic logarithm
  series diverges on $|\lambda a|_p = 1$; `degLog_counterexample_of_norm_eq_one` refutes convergence
  at $\lambda = a = 1 \in \mathbb{C}_3$, and `neg_half_div_lam_mul_degLog_eq_tsum` establishes the
  sharp identity on $\|\lambda a\|_p < 1$.
-/

public section

open Filter Topology
open scoped Nat PowerSeries

namespace Papers.arxiv_2303_02295

/-! ### 1. Algebraic degenerate Bernoulli reflection identity -/

section AlgebraicReflection

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Zeroth-index cancellation in the degenerate Bernoulli reflection identity:
$\beta_{0, \lambda} - (-1)^0 \beta_{0, -\lambda} = 0$. -/
theorem degBernoulli_zero_sub_neg_param (lam : R) :
    degBernoulli lam 0 - (-1 : R) ^ 0 * degBernoulli (-lam) 0 = 0 :=
  PaperLib.Bernoulli.fullyDegBernoulli_sub_neg_param_zero lam

/-- Algebraic reflection identity for degenerate Bernoulli numbers: for $n \ge 1$,
$-(n - 1)!(-\lambda)^{n - 1} = \beta_{n, \lambda} - (-1)^n \beta_{n, -\lambda}$. -/
theorem degBernoulli_sub_neg_param (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    -((n - 1).factorial : R) * (-lam) ^ (n - 1) =
      degBernoulli lam n - (-1 : R) ^ n * degBernoulli (-lam) n :=
  PaperLib.Bernoulli.fullyDegBernoulli_sub_neg_param lam hn

/-- Shifted-index form of the degenerate Bernoulli reflection identity: for every $n$,
$-n!(-\lambda)^n = \beta_{n + 1, \lambda} - (-1)^{n + 1} \beta_{n + 1, -\lambda}$. -/
theorem degBernoulli_sub_neg_param_succ (lam : R) (n : ℕ) :
    -(n.factorial : R) * (-lam) ^ n =
      degBernoulli lam (n + 1) - (-1 : R) ^ (n + 1) * degBernoulli (-lam) (n + 1) := by
  simpa only [Nat.add_sub_cancel] using
    degBernoulli_sub_neg_param lam (by omega : 1 ≤ n + 1)

end AlgebraicReflection

/-! ### 2. Volkenborn integrals of $\cosh_\lambda(x : a)$ and $\sinh_\lambda(x : a)$ (Theorem 4) -/

section VolkenbornHyperbolic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [CharZero K]
  [IsUltrametricDist K] [hAlg : NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit hp [CharZero K] [IsUltrametricDist K] hAlg [CompleteSpace K] in
private lemma norm_one_le_of_one_le {lam : K} (hlam : 1 ≤ ‖lam‖) : ‖(1 : K)‖ ≤ ‖lam‖ := by
  rwa [norm_one]

omit hp [CharZero K] [IsUltrametricDist K] hAlg [CompleteSpace K] in
private lemma lam_ne_zero_of_one_le {lam : K} (hlam : 1 ≤ ‖lam‖) : lam ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le hlam).ne'

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_half_le_of_one_le (hp2 : p ≠ 2) {lam : K} (hlam : 1 ≤ ‖lam‖) :
    ‖(1 / 2 : K)‖ ≤ ‖lam‖ := by
  have h2 : ‖(2 : K)‖ = 1 := PadicInt.norm_two_eq_one_of_ne_two (p := p) (K := K) hp2
  rw [norm_div, norm_one, h2, div_one]; exact hlam

omit [CharZero K] [IsUltrametricDist K] in
private lemma degLog_eq_inv_mul_degLog_one {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    Padic.degLog lam a = (1 / lam) * Padic.degLog 1 (lam * a) := by
  have hlam_ne : lam ≠ 0 := lam_ne_zero_of_one_le hlam
  have hm := Padic.mul_degLog_eq_degLog_one (p := p) (ha.trans Padic.expRadius_lt_one)
  rw [← hm]; field_simp [hlam_ne]

omit [CharZero K] in
private lemma volkenbornIntegral_linear_comb (c₁ c₂ : K) {f₁ f₂ : ℤ_[p] → K}
    (h₁ : PadicInt.ContDiffOne f₁) (h₂ : PadicInt.ContDiffOne f₂) :
    PadicInt.volkenbornIntegral (fun x ↦ c₁ * f₁ x + c₂ * f₂ x) =
      c₁ * PadicInt.volkenbornIntegral f₁ + c₂ * PadicInt.volkenbornIntegral f₂ := by
  let m₁ : K →L[ℚ_[p]] K := ⟨LinearMap.mulLeft ℚ_[p] c₁, continuous_const.mul continuous_id⟩
  let m₂ : K →L[ℚ_[p]] K := ⟨LinearMap.mulLeft ℚ_[p] c₂, continuous_const.mul continuous_id⟩
  have h := PadicInt.volkenbornIntegral_add
    (h₁.volkenbornIntegrable.map m₁) (h₂.volkenbornIntegrable.map m₂)
  rw [← m₁.map_volkenbornIntegral h₁.volkenbornIntegrable,
    ← m₂.map_volkenbornIntegral h₂.volkenbornIntegrable] at h
  exact h

private lemma degCosh_one_sub_one (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    degCosh lam 1 a - 1 = 2 * degSinh lam (1 / 2 : K) a ^ 2 := by
  have hd := degCosh_two_mul_eq_one_add_two_mul_degSinh_sq (p := p)
    (norm_half_le_of_one_le hp2 hlam) ha
  rw [show (2 : K) * (1 / 2 : K) = 1 by ring] at hd
  linear_combination hd

/-- Coupled Volkenborn shift equation for $\cosh_\lambda(x : a)$:
$0 = (\cosh_\lambda(1 : a) - 1)\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) +
\sinh_\lambda(1 : a)\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x)$. -/
theorem volkenborn_degCosh_shift_eq {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (degCosh lam 1 a - 1) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) +
      degSinh lam 1 a * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) = 0 := by
  have hc := contDiffOne_degCosh (p := p) hlam ha
  have hs := contDiffOne_degSinh (p := p) hlam ha
  have hshift := hc.volkenbornIntegral_shift_sub
  rw [padicDeriv_degCosh_zero (p := p) hlam ha] at hshift
  have hadd_fun : (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) a) =
      fun x : ℤ_[p] ↦ degCosh lam 1 a * degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a +
        degSinh lam 1 a * degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a := by
    ext x
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ := by
      rw [norm_algebraMap']; exact x.norm_le_one.trans hlam
    rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_comm,
      degCosh_add (p := p) (norm_one_le_of_one_le hlam) hx ha]
  rw [hadd_fun, volkenbornIntegral_linear_comb _ _ hc hs] at hshift
  linear_combination hshift

/-- Coupled Volkenborn shift equation for $\sinh_\lambda(x : a)$:
$L_\lambda(a) = (\cosh_\lambda(1 : a) - 1)\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) +
\sinh_\lambda(1 : a)\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x)$. -/
theorem volkenborn_degSinh_shift_eq {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (degCosh lam 1 a - 1) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) +
      degSinh lam 1 a * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      Padic.degLog lam a := by
  have hc := contDiffOne_degCosh (p := p) hlam ha
  have hs := contDiffOne_degSinh (p := p) hlam ha
  have hshift := hs.volkenbornIntegral_shift_sub
  rw [padicDeriv_degSinh_zero (p := p) hlam ha] at hshift
  have hadd_fun : (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) a) =
      fun x : ℤ_[p] ↦ degCosh lam 1 a * degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a +
        degSinh lam 1 a * degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a := by
    ext x
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ := by
      rw [norm_algebraMap']; exact x.norm_le_one.trans hlam
    rw [PadicInt.coe_add, PadicInt.coe_one, map_add, map_one, add_comm,
      degSinh_add (p := p) (norm_one_le_of_one_le hlam) hx ha]
    ring
  rw [hadd_fun, volkenbornIntegral_linear_comb _ _ hs hc] at hshift
  linear_combination hshift

/-- Closed-form Volkenborn integral of $\sinh_\lambda(x : a)$:
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) = -\frac{1}{2} L_\lambda(a)$. -/
theorem volkenbornIntegral_degSinh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      -(1 / 2 : K) * Padic.degLog lam a := by
  by_cases ha0 : a = 0
  · subst ha0
    simp only [degSinh_zero_right, Padic.degLog_zero_right, mul_zero]
    exact PadicInt.volkenbornIntegral_const 0
  · have heq1 := volkenborn_degCosh_shift_eq (p := p) hlam ha
    have heq2 := volkenborn_degSinh_shift_eq (p := p) hlam ha
    have hpyth := degCosh_sq_sub_degSinh_sq (p := p) (norm_one_le_of_one_le hlam) ha
    have hcomb : -2 * (degCosh lam 1 a - 1) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
        (degCosh lam 1 a - 1) * Padic.degLog lam a := by
      linear_combination (degCosh lam 1 a - 1) * heq2 - degSinh lam 1 a * heq1 -
        PadicInt.volkenbornIntegral
          (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) * hpyth
    have hsinh_ne : degSinh lam (1 / 2 : K) a ≠ 0 :=
      degSinh_ne_zero (p := p) (by norm_num) ha0 (norm_half_le_of_one_le hp2 hlam) ha
    have hcosh_ne : degCosh lam 1 a - 1 ≠ 0 := by
      rw [degCosh_one_sub_one hp2 hlam ha]; exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hsinh_ne)
    have hcancel := mul_left_cancel₀ hcosh_ne (by linear_combination hcomb :
      (degCosh lam 1 a - 1) * (-2 * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a)) =
      (degCosh lam 1 a - 1) * Padic.degLog lam a)
    linear_combination -(1 / 2 : K) * hcancel

/-- Closed-form Volkenborn integral of $\sinh_\lambda(x : a)$ written explicitly in terms of
$\log(1 + \lambda a)$:
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) = -\frac{1}{2\lambda} \log(1 + \lambda a)$. -/
theorem volkenbornIntegral_degSinh_logForm (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      -(1 / (2 * lam)) * Padic.degLog 1 (lam * a) := by
  rw [volkenbornIntegral_degSinh hp2 hlam ha, degLog_eq_inv_mul_degLog_one (p := p) hlam ha]
  ring

/-- Closed-form Volkenborn integral of $\cosh_\lambda(x : a)$ for `a ≠ 0`:
$\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) =
\frac{1}{2} \coth_\lambda(\frac{1}{2} : a) L_\lambda(a)$. -/
theorem volkenbornIntegral_degCosh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖) (ha0 : a ≠ 0)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      (1 / 2 : K) * degCoth lam (1 / 2 : K) a * Padic.degLog lam a := by
  have heq1 := volkenborn_degCosh_shift_eq (p := p) hlam ha
  rw [volkenbornIntegral_degSinh hp2 hlam ha] at heq1
  have hhalf_s : degSinh lam 1 a = 2 * degSinh lam (1 / 2 : K) a * degCosh lam (1 / 2 : K) a := by
    have hd := degSinh_two_mul (p := p) (norm_half_le_of_one_le hp2 hlam) ha
    rwa [show (2 : K) * (1 / 2 : K) = 1 by ring] at hd
  have hsinh_ne : degSinh lam (1 / 2 : K) a ≠ 0 :=
    degSinh_ne_zero (p := p) (by norm_num) ha0 (norm_half_le_of_one_le hp2 hlam) ha
  rw [degCosh_one_sub_one hp2 hlam ha, hhalf_s] at heq1
  have hcancel : degSinh lam (1 / 2 : K) a *
      (2 * degSinh lam (1 / 2 : K) a * PadicInt.volkenbornIntegral
          (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) -
        degCosh lam (1 / 2 : K) a * Padic.degLog lam a) = 0 := by
    linear_combination heq1
  have hzero := (mul_eq_zero.mp hcancel).resolve_left hsinh_ne
  rw [degCoth_def]
  field_simp [hsinh_ne]
  linear_combination hzero

/-- Closed-form Volkenborn integral of $\cosh_\lambda(x : a)$ written explicitly in terms of
$\log(1 + \lambda a)$:
$\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) =
\frac{1}{2\lambda} \coth_\lambda(\frac{1}{2} : a) \log(1 + \lambda a)$. -/
theorem volkenbornIntegral_degCosh_logForm (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha0 : a ≠ 0) (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      (1 / (2 * lam)) * degCoth lam (1 / 2 : K) a * Padic.degLog 1 (lam * a) := by
  rw [volkenbornIntegral_degCosh hp2 hlam ha0 ha, degLog_eq_inv_mul_degLog_one (p := p) hlam ha]
  ring

/-- Volkenborn integral identity for $\cosh_\lambda(x : a)$ normalized by $a / L_\lambda(a)$:
for odd `p`, `1 ≤ ‖lam‖`, `a ≠ 0`, and `‖lam * a‖ < Padic.expRadius p`,
$\frac{a}{L_\lambda(a)}\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) =
\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$. -/
theorem theorem4_degCosh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖) (ha0 : a ≠ 0)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (a / Padic.degLog lam a) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      (a / 2) * degCoth lam (1 / 2 : K) a := by
  have hlog_ne : Padic.degLog lam a ≠ 0 := Padic.degLog_ne_zero ha0 ha
  rw [volkenbornIntegral_degCosh hp2 hlam ha0 ha]
  field_simp [hlog_ne]

/-- Volkenborn integral identity for $\sinh_\lambda(x : a)$ normalized by $a / L_\lambda(a)$:
for odd `p`, `1 ≤ ‖lam‖`, `a ≠ 0`, and `‖lam * a‖ < Padic.expRadius p`,
$\frac{a}{L_\lambda(a)}\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) = -\frac{a}{2}$. -/
theorem theorem4_degSinh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖) (ha0 : a ≠ 0)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (a / Padic.degLog lam a) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      -(a / 2) := by
  have hlog_ne : Padic.degLog lam a ≠ 0 := Padic.degLog_ne_zero ha0 ha
  rw [volkenbornIntegral_degSinh hp2 hlam ha]
  field_simp [hlog_ne]

/-- Explicit $\frac{\lambda a}{\log(1 + \lambda a)}$ form of the normalized Volkenborn integral
identity for $\cosh_\lambda(x : a)$:
$\frac{\lambda a}{\log(1 + \lambda a)}\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) =
\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$. -/
theorem theorem4_degCosh_logForm (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖) (ha0 : a ≠ 0)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    ((lam * a) / Padic.degLog 1 (lam * a)) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      (a / 2) * degCoth lam (1 / 2 : K) a := by
  have hm := Padic.mul_degLog_eq_degLog_one (p := p) (ha.trans Padic.expRadius_lt_one)
  rw [← hm, mul_div_mul_left a (Padic.degLog lam a) (lam_ne_zero_of_one_le hlam)]
  exact theorem4_degCosh hp2 hlam ha0 ha

/-- Explicit $\frac{\lambda a}{\log(1 + \lambda a)}$ form of the normalized Volkenborn integral
identity for $\sinh_\lambda(x : a)$:
$\frac{\lambda a}{\log(1 + \lambda a)}\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) =
-\frac{a}{2}$. -/
theorem theorem4_degSinh_logForm (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖) (ha0 : a ≠ 0)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    ((lam * a) / Padic.degLog 1 (lam * a)) * PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      -(a / 2) := by
  have hm := Padic.mul_degLog_eq_degLog_one (p := p) (ha.trans Padic.expRadius_lt_one)
  rw [← hm, mul_div_mul_left a (Padic.degLog lam a) (lam_ne_zero_of_one_le hlam)]
  exact theorem4_degSinh hp2 hlam ha0 ha

/-! ### 3. $p$-adic integral Taylor series and Cauchy-product expansion (Theorem 5) -/

private lemma summable_degBernoulli_term {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    Summable (fun n : ℕ ↦ degBernoulli lam n * (a ^ n / (n.factorial : K))) := by
  have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans_le hlam
  have ha_rad : ‖a‖ < Padic.expRadius p / ‖lam‖ :=
    (lt_div_iff₀ hlam_pos).mpr (by rwa [mul_comm, ← norm_mul])
  set r := (‖a‖ + Padic.expRadius p / ‖lam‖) / 2
  have ha_lt : ‖a‖ < r := by dsimp only [r]; linarith
  have hr : 0 < r := (norm_nonneg a).trans_lt ha_lt
  have hrlam_le : r * ‖lam‖ ≤ Padic.expRadius p :=
    ((lt_div_iff₀ hlam_pos).mp (by dsimp only [r]; linarith)).le
  have hb := (isBoundedPadic_degBernoulliSeries (p := p) hlam hr.le hrlam_le).summable ha_lt
  refine hb.congr fun n ↦ ?_
  rw [coeff_degBernoulliSeries, map_inv₀, map_natCast, div_eq_mul_inv]
  ring

omit [CharZero K] in
private lemma contDiffOne_degenerateExp_zero {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) := by
  have hconv : max 1 (max ‖(0 : K)‖ ‖lam‖) * ‖a‖ < Padic.expRadius p := by
    rwa [norm_zero, max_eq_right (norm_nonneg lam), max_eq_right hlam, ← norm_mul]
  simpa only [zero_add] using
    Padic.contDiffOne_degenerateExp_add (p := p) (lam := lam) (x := (0 : K)) (t := a) hconv

/-- Term-by-term Volkenborn integral of $\cosh_\lambda(x : a)$:
$\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu(x) =
\sum_{m=0}^\infty \frac{\beta_{m, \lambda} + (-1)^m \beta_{m, -\lambda}}{2} \frac{a^m}{m!}$. -/
theorem volkenbornIntegral_degCosh_eq_tsum {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      ∑' m : ℕ, ((degBernoulli lam m + (-1 : K) ^ m * degBernoulli (-lam) m) / 2) *
        (a ^ m / (m.factorial : K)) := by
  have hlam' : 1 ≤ ‖-lam‖ := by rwa [norm_neg]
  have ha' : ‖(-lam) * (-a)‖ < Padic.expRadius p := by simpa only [neg_mul_neg] using ha
  have hfun : (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      fun x : ℤ_[p] ↦ (2 : K)⁻¹ * Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a +
        (2 : K)⁻¹ * Padic.degenerateExp (-lam) (algebraMap ℚ_[p] K (x : ℚ_[p])) (-a) := by
    ext x; rw [degCosh_def, degenerateExp_neg_arg_eq_neg_param, div_eq_mul_inv]; ring
  rw [hfun, volkenbornIntegral_linear_comb _ _
      (contDiffOne_degenerateExp_zero (p := p) hlam ha)
      (contDiffOne_degenerateExp_zero (p := p) hlam' ha'),
    volkenbornIntegral_degenerateExp_eq_tsum hlam ha,
    volkenbornIntegral_degenerateExp_eq_tsum hlam' ha', ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_degBernoulli_term (p := p) hlam ha).mul_left _).tsum_add
      ((summable_degBernoulli_term (p := p) hlam' ha').mul_left _)]
  refine tsum_congr fun m ↦ ?_
  rw [show (-a) ^ m = (-1 : K) ^ m * a ^ m by rw [neg_eq_neg_one_mul, mul_pow], div_eq_mul_inv]
  ring

/-- Term-by-term Volkenborn integral of $\sinh_\lambda(x : a)$:
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) =
\sum_{n=0}^\infty \frac{\beta_{n, \lambda} - (-1)^n \beta_{n, -\lambda}}{2} \frac{a^n}{n!}$. -/
theorem volkenbornIntegral_degSinh_eq_tsum {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      ∑' n : ℕ, ((degBernoulli lam n - (-1 : K) ^ n * degBernoulli (-lam) n) / 2) *
        (a ^ n / (n.factorial : K)) := by
  have hlam' : 1 ≤ ‖-lam‖ := by rwa [norm_neg]
  have ha' : ‖(-lam) * (-a)‖ < Padic.expRadius p := by simpa only [neg_mul_neg] using ha
  have hfun : (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      fun x : ℤ_[p] ↦ (2 : K)⁻¹ * Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a +
        (-(2 : K)⁻¹) * Padic.degenerateExp (-lam) (algebraMap ℚ_[p] K (x : ℚ_[p])) (-a) := by
    ext x; rw [degSinh_def, degenerateExp_neg_arg_eq_neg_param, div_eq_mul_inv]; ring
  rw [hfun, volkenbornIntegral_linear_comb _ _
      (contDiffOne_degenerateExp_zero (p := p) hlam ha)
      (contDiffOne_degenerateExp_zero (p := p) hlam' ha'),
    volkenbornIntegral_degenerateExp_eq_tsum hlam ha,
    volkenbornIntegral_degenerateExp_eq_tsum hlam' ha', ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_degBernoulli_term (p := p) hlam ha).mul_left _).tsum_add
      ((summable_degBernoulli_term (p := p) hlam' ha').mul_left _)]
  refine tsum_congr fun n ↦ ?_
  rw [show (-a) ^ n = (-1 : K) ^ n * a ^ n by rw [neg_eq_neg_one_mul, mul_pow], div_eq_mul_inv]
  ring

/-- Shifted-index Volkenborn integral expansion of $\sinh_\lambda(x : a)$, dropping the vanishing
$n = 0$ term:
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu(x) =
\sum_{n=0}^\infty \frac{\beta_{n + 1, \lambda} - (-1)^{n + 1} \beta_{n + 1, -\lambda}}{2}
\frac{a^{n + 1}}{(n + 1)!}$. -/
theorem volkenbornIntegral_degSinh_eq_tsum_succ {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      ∑' n : ℕ, ((degBernoulli lam (n + 1) - (-1 : K) ^ (n + 1) * degBernoulli (-lam) (n + 1)) /
          2) *
        (a ^ (n + 1) / ((n + 1).factorial : K)) := by
  have hlam' : 1 ≤ ‖-lam‖ := by rwa [norm_neg]
  have ha' : ‖(-lam) * (-a)‖ < Padic.expRadius p := by simpa only [neg_mul_neg] using ha
  have hsum : Summable (fun n : ℕ ↦
      ((degBernoulli lam n - (-1 : K) ^ n * degBernoulli (-lam) n) / 2) *
        (a ^ n / (n.factorial : K))) := by
    have h1 := (summable_degBernoulli_term (p := p) hlam ha).sub
      (summable_degBernoulli_term (p := p) hlam' ha')
    refine (h1.mul_right (2 : K)⁻¹).congr fun n ↦ ?_
    rw [show (-a) ^ n = (-1 : K) ^ n * a ^ n by rw [neg_eq_neg_one_mul, mul_pow], div_eq_mul_inv]
    ring
  rw [volkenbornIntegral_degSinh_eq_tsum (p := p) hlam ha, hsum.tsum_eq_zero_add,
    degBernoulli_zero_sub_neg_param, zero_div, zero_mul, zero_add]

omit hp [IsUltrametricDist K] hAlg [CompleteSpace K] in
private lemma degLog_term_eq_factorial (lam a : K) (k : ℕ) :
    ((k.factorial : K) * (-1 : K) ^ k * lam ^ k) * (a ^ (k + 1) / ((k + 1).factorial : K)) =
      (-lam) ^ k * a ^ (k + 1) / ((k + 1 : ℕ) : K) := by
  have hk_ne : (k.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [Nat.factorial_succ, Nat.cast_mul, show (-lam) ^ k = (-1 : K) ^ k * lam ^ k by
    rw [neg_eq_neg_one_mul, mul_pow]]
  field_simp [hk_ne, hk1_ne]

include hp hAlg in
omit [IsUltrametricDist K] in
/-- Power-series expansion of $-\frac{1}{2\lambda}\log(1 + \lambda a)$ in exponential generating
form: for $\lambda \neq 0$ and $\|\lambda a\| < 1$,
$-\frac{1}{2\lambda}\log(1 + \lambda a) =
-\frac{1}{2}\sum_{n=1}^\infty (n - 1)!(-1)^{n - 1}\lambda^{n - 1}\frac{a^n}{n!}$. -/
theorem neg_half_div_lam_mul_degLog_eq_tsum {lam a : K} (hlam : lam ≠ 0) (ha : ‖lam * a‖ < 1) :
    -(1 / (2 * lam)) * Padic.degLog 1 (lam * a) =
      -(1 / 2 : K) * ∑' n : ℕ,
        (if n = 0 then 0 else ((n - 1).factorial : K) * (-1 : K) ^ (n - 1) * lam ^ (n - 1)) *
          (a ^ n / (n.factorial : K)) := by
  have hm := Padic.mul_degLog_eq_degLog_one (p := p) ha
  have hlhs : -(1 / (2 * lam)) * Padic.degLog 1 (lam * a) = -(1 / 2 : K) * Padic.degLog lam a := by
    rw [← hm]; field_simp [hlam]
  have hsum_succ : Summable (fun k : ℕ ↦
      (if k + 1 = 0 then 0
        else (((k + 1) - 1).factorial : K) * (-1 : K) ^ ((k + 1) - 1) * lam ^ ((k + 1) - 1)) *
        (a ^ (k + 1) / ((k + 1).factorial : K))) := by
    refine (Padic.summable_degLog_term (p := p) ha).congr fun k ↦ ?_
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    exact (degLog_term_eq_factorial lam a k).symm
  have hsum : Summable (fun n : ℕ ↦
      (if n = 0 then 0 else ((n - 1).factorial : K) * (-1 : K) ^ (n - 1) * lam ^ (n - 1)) *
        (a ^ n / (n.factorial : K))) :=
    (summable_nat_add_iff 1).mp hsum_succ
  rw [hlhs, hsum.tsum_eq_zero_add]
  simp only [↓reduceIte, zero_mul, zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false,
    Nat.add_sub_cancel]
  rw [Padic.degLog_def]
  congr 1
  exact tsum_congr fun k ↦ (degLog_term_eq_factorial lam a k).symm

include hp hAlg in
omit [IsUltrametricDist K] in
/-- Shifted-index power-series expansion of $-\frac{1}{2\lambda}\log(1 + \lambda a)$:
$-\frac{1}{2\lambda}\log(1 + \lambda a) =
-\frac{1}{2}\sum_{n=0}^\infty n!(-1)^n\lambda^n\frac{a^{n + 1}}{(n + 1)!}$. -/
theorem neg_half_div_lam_mul_degLog_eq_tsum_succ {lam a : K} (hlam : lam ≠ 0)
    (ha : ‖lam * a‖ < 1) :
    -(1 / (2 * lam)) * Padic.degLog 1 (lam * a) =
      -(1 / 2 : K) * ∑' n : ℕ,
        ((n.factorial : K) * (-1 : K) ^ n * lam ^ n) * (a ^ (n + 1) / ((n + 1).factorial : K)) := by
  have hm := Padic.mul_degLog_eq_degLog_one (p := p) ha
  have hlhs : -(1 / (2 * lam)) * Padic.degLog 1 (lam * a) = -(1 / 2 : K) * Padic.degLog lam a := by
    rw [← hm]; field_simp [hlam]
  rw [hlhs, Padic.degLog_def]
  congr 1
  exact tsum_congr fun k ↦ (degLog_term_eq_factorial lam a k).symm

private instance instFactPrimeThreeVolkenborn : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Boundary counterexample for `\eqref{eq29}` (`main.tex`, line 385): over $\mathbb{C}_3$, at
$\lambda = 1$ and $a = 1$ we have $\lambda \neq 0$ and $\|\lambda a\|_3 = 1 \le 1$, yet the
series $\sum_{n=1}^\infty (n - 1)!(-1)^{n-1}\lambda^{n-1} a^n / n!$ diverges because its
$(3^m)$-th term has $3$-adic norm $3^m \ge 1$. -/
theorem degLog_counterexample_of_norm_eq_one :
    let lam : ℂ_[3] := 1
    let a : ℂ_[3] := 1
    lam ≠ 0 ∧ ‖lam * a‖ = 1 ∧
      ¬ Summable (fun n : ℕ ↦
        (if n = 0 then (0 : ℂ_[3])
          else ((n - 1).factorial : ℂ_[3]) * (-1 : ℂ_[3]) ^ (n - 1) * lam ^ (n - 1)) *
          (a ^ n / (n.factorial : ℂ_[3]))) := by
  refine ⟨one_ne_zero, by simp, fun hsum ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦
      ‖(if n = 0 then (0 : ℂ_[3])
          else ((n - 1).factorial : ℂ_[3]) * (-1 : ℂ_[3]) ^ (n - 1) * (1 : ℂ_[3]) ^ (n - 1)) *
          ((1 : ℂ_[3]) ^ n / (n.factorial : ℂ_[3]))‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend 1 zero_lt_one
  have hle : N ≤ 3 ^ N := le_trans (Nat.le_of_lt (Nat.lt_pow_self (by decide : 1 < 3)))
    (Nat.pow_le_pow_right (by decide) (le_refl N))
  have h3pow_ne0 : 3 ^ N ≠ 0 := pow_ne_zero N (by decide)
  have hterm_eq : (if 3 ^ N = 0 then (0 : ℂ_[3])
      else (((3 ^ N - 1).factorial : ℂ_[3]) * (-1 : ℂ_[3]) ^ (3 ^ N - 1) *
        (1 : ℂ_[3]) ^ (3 ^ N - 1))) * ((1 : ℂ_[3]) ^ (3 ^ N) / ((3 ^ N).factorial : ℂ_[3])) =
      (-1 : ℂ_[3]) ^ (3 ^ N - 1) / ((3 ^ N : ℕ) : ℂ_[3]) := by
    simp only [h3pow_ne0, ↓reduceIte, one_pow, mul_one]
    have hfact_eq : (3 ^ N).factorial = 3 ^ N * (3 ^ N - 1).factorial :=
      (Nat.mul_factorial_pred h3pow_ne0).symm
    have hf1_ne : ((3 ^ N - 1).factorial : ℂ_[3]) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h3c_ne : ((3 ^ N : ℕ) : ℂ_[3]) ≠ 0 := Nat.cast_ne_zero.mpr h3pow_ne0
    rw [hfact_eq, Nat.cast_mul]
    field_simp [hf1_ne, h3c_ne]
  have h3_norm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  have hnorm_term : ‖(-1 : ℂ_[3]) ^ (3 ^ N - 1) / ((3 ^ N : ℕ) : ℂ_[3])‖ = (3 : ℝ) ^ N := by
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Nat.cast_pow,
      show ((3 : ℕ) : ℂ_[3]) = (3 : ℂ_[3]) by norm_num, norm_pow, h3_norm, inv_pow, inv_inv]
  have hlt1 := hN (3 ^ N) hle
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), hterm_eq, hnorm_term] at hlt1
  linarith [one_le_pow₀ (n := N) (by norm_num : (1 : ℝ) ≤ 3)]

/-- Product-of-series representation of $\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$:
$\frac{a}{2}\coth_\lambda(\frac{1}{2} : a) =
\left(\sum_{l=0}^\infty \lambda^l C_l \frac{a^l}{l!}\right)
\left(\sum_{m=0}^\infty \frac{\beta_{m, \lambda} + (-1)^m \beta_{m, -\lambda}}{2}
\frac{a^m}{m!}\right)$. -/
theorem half_mul_degCoth_half_eq_tsum_mul_tsum (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha0 : a ≠ 0) (ha : ‖lam * a‖ < Padic.expRadius p) :
    (a / 2) * degCoth lam (1 / 2 : K) a =
      (∑' l : ℕ, lam ^ l * algebraMap ℚ K (cauchyFirst l) * (a ^ l / (l.factorial : K))) *
      (∑' m : ℕ, ((degBernoulli lam m + (-1 : K) ^ m * degBernoulli (-lam) m) / 2) *
        (a ^ m / (m.factorial : K))) := by
  rw [← theorem4_degCosh_logForm hp2 hlam ha0 ha,
    volkenbornIntegral_degCosh_eq_tsum (p := p) hlam ha,
    ← tsum_cauchyFirst_div_factorial (p := p) (mul_ne_zero (lam_ne_zero_of_one_le hlam) ha0) ha]
  congr 1
  refine tsum_congr fun l ↦ ?_
  rw [mul_pow]; ring

/-- Cauchy-product power-series expansion of $\frac{a}{2}\coth_\lambda(\frac{1}{2} : a)$: for odd
`p`, `1 ≤ ‖lam‖`, `a ≠ 0`, and `‖lam * a‖ < Padic.expRadius p`,
$\frac{a}{2}\coth_\lambda(\frac{1}{2} : a) = \sum_{n=0}^\infty \left(\sum_{m=0}^n \binom{n}{m}
\frac{\beta_{m, \lambda} + (-1)^m \beta_{m, -\lambda}}{2} C_{n - m} \lambda^{n - m}\right)
\frac{a^n}{n!}$. -/
theorem half_mul_degCoth_half_eq_tsum (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha0 : a ≠ 0) (ha : ‖lam * a‖ < Padic.expRadius p) :
    (a / 2) * degCoth lam (1 / 2 : K) a = ∑' n : ℕ,
      (∑ m ∈ Finset.range (n + 1), (n.choose m : K) *
        ((degBernoulli lam m + (-1 : K) ^ m * degBernoulli (-lam) m) / 2) *
        algebraMap ℚ K (cauchyFirst (n - m)) * lam ^ (n - m)) *
      (a ^ n / (n.factorial : K)) := by
  have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans_le hlam
  have ha_rad : ‖a‖ < Padic.expRadius p / ‖lam‖ :=
    (lt_div_iff₀ hlam_pos).mpr (by rwa [mul_comm, ← norm_mul])
  set r := (‖a‖ + Padic.expRadius p / ‖lam‖) / 2
  have ha_lt : ‖a‖ < r := by dsimp only [r]; linarith
  have hr : 0 < r := (norm_nonneg a).trans_lt ha_lt
  have hrlam_lt : r * ‖lam‖ < Padic.expRadius p :=
    (lt_div_iff₀ hlam_pos).mp (by dsimp only [r]; linarith)
  have hb1 := isBoundedPadic_degBernoulliSeries (p := p) hlam hr.le hrlam_lt.le
  have hb2 := isBoundedPadic_degBernoulliSeries (p := p)
    (by rwa [norm_neg] : 1 ≤ ‖-lam‖) hr.le (by simpa only [norm_neg] using hrlam_lt.le)
  have hcauchy_eval : (lam * a) / Padic.degLog 1 (lam * a) =
      PowerSeries.ultrametricEval (PowerSeries.rescale lam (cauchyFirstSeries K)) a := by
    rw [← ultrametricEval_cauchyFirstSeries (t := lam * a)
      (mul_ne_zero (lam_ne_zero_of_one_le hlam) ha0) ha,
      PowerSeries.ultrametricEval_def, PowerSeries.ultrametricEval_def]
    refine tsum_congr fun n ↦ ?_
    rw [PowerSeries.coeff_rescale, mul_pow]; ring
  let evenBern : K⟦X⟧ := algebraMap ℚ K (1 / 2) •
    (degBernoulliSeries K lam + PowerSeries.rescale (-1 : K) (degBernoulliSeries K (-lam)))
  have heven_bdd : PowerSeries.IsBoundedPadic r evenBern := by
    refine (hb1.add hr.le ?_).smul hr.le _
    obtain ⟨C, hC0, hC⟩ := hb2
    exact ⟨C, hC0, fun n ↦ by
      simpa only [PowerSeries.coeff_rescale, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul] using hC n⟩
  have hcauchy_res_bdd : PowerSeries.IsBoundedPadic r
      (PowerSeries.rescale lam (cauchyFirstSeries K)) := by
    obtain ⟨C, hC0, hC⟩ := isBoundedPadic_cauchyFirstSeries (p := p) (K := K)
    refine ⟨C, hC0, fun n ↦ ?_⟩
    rw [PowerSeries.coeff_rescale, norm_mul, norm_pow, show ‖lam‖ ^ n * ‖PowerSeries.coeff n _‖ *
        r ^ n = ‖PowerSeries.coeff n _‖ * (‖lam‖ * r) ^ n by rw [mul_pow]; ring]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [hrlam_lt.le] : ‖lam‖ * r ≤ Padic.expRadius p) n) (norm_nonneg _)).trans (hC n)
  have h2_inv : algebraMap ℚ K (1 / 2 : ℚ) = (2 : K)⁻¹ := by
    simp only [one_div, map_inv₀, map_ofNat]
  have hvolk_cosh : PadicInt.volkenbornIntegral
      (fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a) =
      PowerSeries.ultrametricEval evenBern a := by
    rw [volkenbornIntegral_degCosh_eq_tsum (p := p) hlam ha, PowerSeries.ultrametricEval_def]
    refine tsum_congr fun k ↦ ?_
    simp only [evenBern, PowerSeries.coeff_smul, map_add, PowerSeries.coeff_rescale,
      coeff_degBernoulliSeries, smul_eq_mul, one_div, map_inv₀, map_natCast, map_ofNat]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  rw [← theorem4_degCosh_logForm hp2 hlam ha0 ha, hcauchy_eval, hvolk_cosh,
    ← PowerSeries.ultrametricEval_mul hcauchy_res_bdd heven_bdd ha_lt,
    PowerSeries.ultrametricEval_def]
  refine tsum_congr fun n ↦ ?_
  rw [PowerSeries.coeff_mul]
  have hantidiag : ∑ ij ∈ Finset.antidiagonal n,
      PowerSeries.coeff ij.1 (PowerSeries.rescale lam (cauchyFirstSeries K)) *
        PowerSeries.coeff ij.2 evenBern =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff (n - m) (PowerSeries.rescale lam (cauchyFirstSeries K)) *
          PowerSeries.coeff m evenBern := by
    refine (Finset.sum_nbij (fun m ↦ (n - m, m)) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
    · intro m hm
      rw [Finset.mem_antidiagonal]
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    · intro _ _ _ _ h; exact (Prod.mk.inj h).2
    · intro ij hij
      rw [Finset.mem_coe, Finset.mem_antidiagonal] at hij
      exact ⟨ij.2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by ext <;> dsimp; omega⟩
  rw [hantidiag, div_eq_mul_inv, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [evenBern, PowerSeries.coeff_rescale, PowerSeries.coeff_smul, map_add,
    coeff_cauchyFirstSeries, coeff_degBernoulliSeries, smul_eq_mul, h2_inv, map_div₀, map_inv₀,
    map_natCast]
  have hfact_ne : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm1 : ((n - m).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hm2 : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hchoose : (n.choose m : K) * (((n - m).factorial : K) * (m.factorial : K)) =
      (n.factorial : K) := by
    exact_mod_cast (by rw [mul_comm (n - m).factorial, ← mul_assoc,
      Nat.choose_mul_factorial_mul_factorial hmn] :
      n.choose m * ((n - m).factorial * m.factorial) = n.factorial)
  field_simp [hfact_ne, hm1, hm2]
  rw [← hchoose]
  ring

end VolkenbornHyperbolic

end Papers.arxiv_2303_02295
