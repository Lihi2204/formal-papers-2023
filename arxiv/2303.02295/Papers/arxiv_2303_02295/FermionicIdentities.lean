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

public import Mathlib.NumberTheory.Padics.Complex
public import Papers.arxiv_2303_02295.DegenerateHyperbolic
public import Papers.arxiv_2303_02295.GeneratingNumbers

/-!
# Fermionic $p$-adic Integrals of Degenerate Hyperbolic Functions and Degenerate Euler Identities

Evaluates the fermionic $p$-adic integrals $\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu_{-1}(x)$
and $\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu_{-1}(x)$ via the fermionic anti-difference
equation on $\mathbb{Z}_p$, derives the parity symmetry
$\mathcal{E}_{n, \lambda} = (-1)^{n-1} \mathcal{E}_{n, -\lambda}$ ($n \ge 1$) for degenerate
Euler numbers, and proves the Taylor series identity
$-\tanh_\lambda(\frac{1}{2} : a) = \sum_{n=1}^\infty \mathcal{E}_{n, \lambda} \frac{a^n}{n!}$.

## Main declarations
- `Papers.arxiv_2303_02295.fermionic_degCosh_shift_eq`,
  `Papers.arxiv_2303_02295.fermionic_degSinh_shift_eq`: coupled fermionic shift system.
- `Papers.arxiv_2303_02295.fermionicIntegral_degCosh`,
  `Papers.arxiv_2303_02295.fermionicIntegral_degSinh`,
  `Papers.arxiv_2303_02295.theorem6_fermionic_degSinh_degCosh`: closed-form fermionic $p$-adic
  integrals of $\cosh_\lambda$ and $\sinh_\lambda$.
- `Papers.arxiv_2303_02295.degEuler_add_neg_param_eq`,
  `Papers.arxiv_2303_02295.degEuler_eq_neg_param`: degenerate Euler reflection symmetry.
- `Papers.arxiv_2303_02295.fermionicIntegral_degSinh_eq_tsum`,
  `Papers.arxiv_2303_02295.fermionicIntegral_degCosh_eq_tsum`,
  `Papers.arxiv_2303_02295.neg_degTanh_half_eq_tsum`,
  `Papers.arxiv_2303_02295.neg_degTanh_half_eq_tsum_succ`: intermediate fermionic series and
  Taylor expansion of $-\tanh_\lambda(\frac{1}{2} : a)$ in terms of degenerate Euler numbers.
- `Papers.arxiv_2303_02295.exists_padicComplex_three_witness`: concrete non-vacuity witness on
  $\mathbb{C}_3$ jointly satisfying the hypotheses for the degenerate hyperbolic identities.

## Source correspondence
Formalizes Section 2 (`main.tex`, `arXiv:2303.02295v1`,
lines 411–505):
- Equations `\eqref{eq30}` and `\eqref{eq31}`: `fermionic_degCosh_shift_eq`,
  `fermionic_degSinh_shift_eq`.
- Equations `\eqref{eq32}` and `\eqref{eq34}`, and Theorem 6 (`main.tex`, lines 450–458):
  `fermionicIntegral_degCosh`, `fermionicIntegral_degSinh`, `theorem6_fermionic_degSinh_degCosh`.
- Equations `\eqref{eq37}`–`\eqref{eq41}` and Theorem 7 (`main.tex`, lines 461–504):
  `fermionicIntegral_degSinh_eq_tsum`, `fermionicIntegral_degCosh_eq_tsum`,
  `degEuler_add_neg_param_eq`, `degEuler_eq_neg_param`, `neg_degTanh_half_eq_tsum`,
  `neg_degTanh_half_eq_tsum_succ`.

## Formalization notes
None.
-/

public section

open Filter Topology
open scoped Nat PowerSeries

namespace Papers.arxiv_2303_02295

/-! ### 1. Algebraic degenerate Euler reflection symmetry -/

section AlgebraicEulerSymmetry

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Algebraic symmetry $\frac{1}{2}(\mathcal{E}_{n, \lambda} + (-1)^n \mathcal{E}_{n, -\lambda}) =
\delta_{n, 0}$ over any commutative $\mathbb{Q}$-algebra `R`. -/
theorem degEuler_add_neg_param_eq (lam : R) (n : ℕ) :
    algebraMap ℚ R (1 / 2) * (degEuler lam n + (-1 : R) ^ n * degEuler (-lam) n) =
      if n = 0 then 1 else 0 := by
  have hres_exp : PowerSeries.rescale (-1 : R) (PowerSeries.degExp (-lam) (1 : R)) =
      PowerSeries.degExp lam (-1 : R) := by
    ext m
    simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, Algebra.smul_def]
    have hneg : degenerateDescFactorial lam (-1 : R) m =
        (-1 : R) ^ m * degenerateDescFactorial (-lam) (1 : R) m := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, ih, pow_succ]
        ring
    rw [hneg]; ring
  have hinv : PowerSeries.degExp lam (1 : R) * PowerSeries.degExp lam (-1 : R) = 1 := by
    rw [← PowerSeries.degExp_add, add_neg_cancel, PowerSeries.degExp_zero_right]
  have h1 := degExp_add_one_mul_degEulerSeries lam
  have h2 := congrArg (PowerSeries.rescale (-1 : R)) (degExp_add_one_mul_degEulerSeries (-lam))
  rw [map_mul, map_add, map_one, map_ofNat, hres_exp] at h2
  have hm2 := congrArg (fun g ↦ PowerSeries.degExp lam (1 : R) * g) h2
  rw [← mul_assoc, mul_add, mul_one, hinv, add_comm] at hm2
  have hsum : (PowerSeries.degExp lam (1 : R) + 1) *
      (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam))) =
      (PowerSeries.degExp lam (1 : R) + 1) * 2 := by
    calc (PowerSeries.degExp lam (1 : R) + 1) *
          (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam)))
        = (PowerSeries.degExp lam (1 : R) + 1) * degEulerSeries R lam +
            (PowerSeries.degExp lam (1 : R) + 1) *
              PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam)) := by ring
      _ = 2 + PowerSeries.degExp lam (1 : R) * 2 := by rw [h1, hm2]
      _ = (PowerSeries.degExp lam (1 : R) + 1) * 2 := by ring
  have hm_eul : (2 : R⟦X⟧) *
      (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam))) =
      (2 : R⟦X⟧) * PowerSeries.C (2 : R) := by
    have hC2 : PowerSeries.C (2 : R) = (2 : R⟦X⟧) := map_ofNat PowerSeries.C 2
    calc (2 : R⟦X⟧) *
          (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam)))
        = ((PowerSeries.degExp lam (1 : R) + 1) * degEulerSeries R lam) *
            (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam))) := by
          rw [h1]
      _ = degEulerSeries R lam * ((PowerSeries.degExp lam (1 : R) + 1) *
            (degEulerSeries R lam + PowerSeries.rescale (-1 : R) (degEulerSeries R (-lam)))) := by
          ring
      _ = degEulerSeries R lam * ((PowerSeries.degExp lam (1 : R) + 1) * (2 : R⟦X⟧)) := by
          rw [hsum]
      _ = ((PowerSeries.degExp lam (1 : R) + 1) * degEulerSeries R lam) * (2 : R⟦X⟧) := by ring
      _ = (2 : R⟦X⟧) * PowerSeries.C (2 : R) := by rw [h1, hC2]
  have hc := congrArg (PowerSeries.coeff n) hm_eul
  simp only [PowerSeries.coeff_ofNat_mul, map_add, PowerSeries.coeff_rescale,
    coeff_degEulerSeries, PowerSeries.coeff_C] at hc
  have htwo_eq : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
  have hhalf : algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
    rw [htwo_eq, ← map_mul]; norm_num
  have hmul_fact := congrArg (fun z : R ↦
    algebraMap ℚ R (1 / 2) * (algebraMap ℚ R (1 / 2) * ((n.factorial : R) * z))) hc
  have hlhs : algebraMap ℚ R (1 / 2) * (algebraMap ℚ R (1 / 2) * ((n.factorial : R) *
      ((2 : R) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler lam n +
        (-1 : R) ^ n * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler (-lam) n))))) =
      algebraMap ℚ R (1 / 2) * (degEuler lam n + (-1 : R) ^ n * degEuler (-lam) n) := by
    have hstep1 : algebraMap ℚ R (1 / 2) * ((n.factorial : R) *
        ((2 : R) * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler lam n +
          (-1 : R) ^ n * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler (-lam) n)))) =
        (algebraMap ℚ R (1 / 2) * (2 : R)) *
          ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degEuler lam n +
            (-1 : R) ^ n * ((n.factorial : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
              degEuler (-lam) n)) := by ring
    rw [hstep1, hhalf, one_mul, ← map_natCast (algebraMap ℚ R) n.factorial, ← map_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one, one_mul,
      one_mul]
  rw [hlhs] at hmul_fact
  rw [hmul_fact]
  split_ifs with hn0
  · subst hn0
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul]
    calc algebraMap ℚ R (1 / 2) * (algebraMap ℚ R (1 / 2) * ((2 : R) * 2))
        = (algebraMap ℚ R (1 / 2) * (2 : R)) * (algebraMap ℚ R (1 / 2) * (2 : R)) := by ring
      _ = 1 := by rw [hhalf, one_mul]
  · simp

/-- Parity reflection symmetry for degenerate Euler numbers: for $n \ge 1$,
$\mathcal{E}_{n, \lambda} = (-1)^{n - 1} \mathcal{E}_{n, -\lambda}$. -/
theorem degEuler_eq_neg_param (lam : R) {n : ℕ} (hn : 1 ≤ n) :
    degEuler lam n = (-1 : R) ^ (n - 1) * degEuler (-lam) n := by
  have h := degEuler_add_neg_param_eq lam n
  simp only [show n ≠ 0 by omega, ↓reduceIte] at h
  have htwo_eq : (2 : R) = algebraMap ℚ R 2 := (map_ofNat (algebraMap ℚ R) 2).symm
  have hhalf : (2 : R) * algebraMap ℚ R (1 / 2 : ℚ) = 1 := by
    rw [htwo_eq, ← map_mul]; norm_num
  have h2 := congrArg (fun z : R ↦ (2 : R) * z) h
  rw [← mul_assoc, hhalf, one_mul, mul_zero] at h2
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ] at h2 ⊢
  linear_combination h2

end AlgebraicEulerSymmetry

/-! ### 2. Fermionic $p$-adic integrals of $\cosh_\lambda(x : a)$ and $\sinh_\lambda(x : a)$
(Theorem 6) -/

section FermionicHyperbolic

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [CharZero K]
  [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

omit hp [CharZero K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] in
private lemma norm_one_le_of_one_le' {lam : K} (hlam : 1 ≤ ‖lam‖) : ‖(1 : K)‖ ≤ ‖lam‖ := by
  rwa [norm_one]

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_half_le_of_one_le' (hp2 : p ≠ 2) {lam : K} (hlam : 1 ≤ ‖lam‖) :
    ‖(1 / 2 : K)‖ ≤ ‖lam‖ := by
  have h2 : ‖(2 : K)‖ = 1 := PadicInt.norm_two_eq_one_of_ne_two (p := p) (K := K) hp2
  rw [norm_div, norm_one, h2, div_one]; exact hlam

/-- Coupled fermionic shift equation for $\cosh_\lambda(x : a)$:
$2 = (\cosh_\lambda(1 : a) + 1)\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu_{-1}(x) +
\sinh_\lambda(1 : a)\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu_{-1}(x)$. -/
theorem fermionic_degCosh_shift_eq (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (degCosh lam 1 a + 1) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degCosh (p := p) hlam ha).continuous⟩ +
      degSinh lam 1 a * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degSinh (p := p) hlam ha).continuous⟩ = 2 := by
  let fC : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degCosh (p := p) hlam ha).continuous⟩
  let fS : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degSinh (p := p) hlam ha).continuous⟩
  have hshift := PadicInt.fermionicIntegral_shift_add (p := p) (K := K) hp2 fC
  have hcomp : fC.comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
      degCosh lam 1 a • fC + degSinh lam 1 a • fS := by
    ext x
    have hx_norm : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact x.norm_le_one
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ := hx_norm.trans hlam
    simp only [fC, fS, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, PadicInt.coe_add,
      PadicInt.coe_one, map_add, map_one]
    rw [add_comm, degCosh_add (p := p) (norm_one_le_of_one_le' hlam) hx ha]
  rw [hcomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hshift
  simp only [fC, ContinuousMap.coe_mk, PadicInt.coe_zero, map_zero,
    degCosh_zero_arg, mul_one] at hshift
  linear_combination hshift

/-- Coupled fermionic shift equation for $\sinh_\lambda(x : a)$:
$0 = (\cosh_\lambda(1 : a) + 1)\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu_{-1}(x) +
\sinh_\lambda(1 : a)\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu_{-1}(x)$. -/
theorem fermionic_degSinh_shift_eq (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (degCosh lam 1 a + 1) * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degSinh (p := p) hlam ha).continuous⟩ +
      degSinh lam 1 a * PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degCosh (p := p) hlam ha).continuous⟩ = 0 := by
  let fC : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degCosh (p := p) hlam ha).continuous⟩
  let fS : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degSinh (p := p) hlam ha).continuous⟩
  have hshift := PadicInt.fermionicIntegral_shift_add (p := p) (K := K) hp2 fS
  have hcomp : fS.comp ⟨fun x ↦ x + 1, by fun_prop⟩ =
      degCosh lam 1 a • fS + degSinh lam 1 a • fC := by
    ext x
    have hx_norm : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact x.norm_le_one
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ := hx_norm.trans hlam
    simp only [fC, fS, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, PadicInt.coe_add,
      PadicInt.coe_one, map_add, map_one]
    rw [add_comm, degSinh_add (p := p) (norm_one_le_of_one_le' hlam) hx ha]
    ring
  rw [hcomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at hshift
  simp only [fS, ContinuousMap.coe_mk, PadicInt.coe_zero, map_zero,
    degSinh_zero_arg, mul_zero] at hshift
  linear_combination hshift

/-- Closed-form fermionic $p$-adic integral of $\cosh_\lambda(x : a)$: for odd `p`,
`1 ≤ ‖lam‖`, and `‖lam * a‖ < Padic.expRadius p`,
$\int_{\mathbb{Z}_p} \cosh_\lambda(x : a)\,d\mu_{-1}(x) = 1$. -/
theorem fermionicIntegral_degCosh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degCosh (p := p) hlam ha).continuous⟩ = 1 := by
  let fC : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degCosh (p := p) hlam ha).continuous⟩
  have heq1 := fermionic_degCosh_shift_eq hp2 hlam ha
  have heq2 := fermionic_degSinh_shift_eq hp2 hlam ha
  have hpyth := degCosh_sq_sub_degSinh_sq (p := p) (norm_one_le_of_one_le' hlam) ha
  have hcomb : 2 * (degCosh lam 1 a + 1) * PadicInt.fermionicIntegral p hp2 (K := K) fC =
      2 * (degCosh lam 1 a + 1) := by
    linear_combination (degCosh lam 1 a + 1) * heq1 - degSinh lam 1 a * heq2 -
      PadicInt.fermionicIntegral p hp2 (K := K) fC * hpyth
  have hhalf_eq : degCosh lam 1 a + 1 = 2 * degCosh lam (1 / 2 : K) a ^ 2 := by
    have hd := degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one (p := p)
      (norm_half_le_of_one_le' hp2 hlam) ha
    rw [show (2 : K) * (1 / 2 : K) = 1 by ring] at hd
    linear_combination hd
  have hcosh_half_ne : degCosh lam (1 / 2 : K) a ≠ 0 :=
    degCosh_ne_zero hp2 (norm_half_le_of_one_le' hp2 hlam) ha
  have hne : 2 * (degCosh lam 1 a + 1) ≠ 0 := by
    rw [hhalf_eq]
    exact mul_ne_zero two_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hcosh_half_ne))
  exact mul_left_cancel₀ hne (hcomb.trans (mul_one _).symm)

/-- Closed-form fermionic $p$-adic integral of $\sinh_\lambda(x : a)$: for odd `p`,
`1 ≤ ‖lam‖`, and `‖lam * a‖ < Padic.expRadius p`,
$\int_{\mathbb{Z}_p} \sinh_\lambda(x : a)\,d\mu_{-1}(x) = -\tanh_\lambda(\frac{1}{2} : a)$. -/
theorem fermionicIntegral_degSinh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degSinh (p := p) hlam ha).continuous⟩ =
      -degTanh lam (1 / 2 : K) a := by
  let fS : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degSinh (p := p) hlam ha).continuous⟩
  have heq2 := fermionic_degSinh_shift_eq hp2 hlam ha
  have hc_int := fermionicIntegral_degCosh hp2 hlam ha
  rw [hc_int, mul_one] at heq2
  have hhalf_c : degCosh lam 1 a + 1 = 2 * degCosh lam (1 / 2 : K) a ^ 2 := by
    have hd := degCosh_two_mul_eq_two_mul_degCosh_sq_sub_one (p := p)
      (norm_half_le_of_one_le' hp2 hlam) ha
    rw [show (2 : K) * (1 / 2 : K) = 1 by ring] at hd
    linear_combination hd
  have hhalf_s : degSinh lam 1 a = 2 * degSinh lam (1 / 2 : K) a * degCosh lam (1 / 2 : K) a := by
    have hd := degSinh_two_mul (p := p) (norm_half_le_of_one_le' hp2 hlam) ha
    rwa [show (2 : K) * (1 / 2 : K) = 1 by ring] at hd
  have hcosh_half_ne : degCosh lam (1 / 2 : K) a ≠ 0 :=
    degCosh_ne_zero hp2 (norm_half_le_of_one_le' hp2 hlam) ha
  rw [hhalf_c, hhalf_s] at heq2
  have hcancel : (2 * degCosh lam (1 / 2 : K) a) *
      (degCosh lam (1 / 2 : K) a * PadicInt.fermionicIntegral p hp2 (K := K) fS +
        degSinh lam (1 / 2 : K) a) = 0 := by
    linear_combination heq2
  have hzero := (mul_eq_zero.mp hcancel).resolve_left (mul_ne_zero two_ne_zero hcosh_half_ne)
  rw [degTanh_def]
  field_simp [hcosh_half_ne]
  linear_combination hzero

/-- Combined fermionic $p$-adic integral identities for $\sinh_\lambda(x : a)$ and
$\cosh_\lambda(x : a)$: for odd `p`, `1 ≤ ‖lam‖`, and `‖lam * a‖ < Padic.expRadius p`. -/
theorem theorem6_fermionic_degSinh_degCosh (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degSinh (p := p) hlam ha).continuous⟩ =
      -degTanh lam (1 / 2 : K) a ∧
      PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
          (contDiffOne_degCosh (p := p) hlam ha).continuous⟩ = 1 :=
  ⟨fermionicIntegral_degSinh hp2 hlam ha, fermionicIntegral_degCosh hp2 hlam ha⟩

/-! ### 3. Intermediate fermionic series and Taylor series of $-\tanh_\lambda(\frac{1}{2} : a)$ -/

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
private noncomputable def degDescFactMap (lam : K) (k : ℕ) : C(ℤ_[p], K) :=
  ⟨fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k,
    by simpa only [zero_add] using Padic.continuous_degenerateDescFactorial_add (p := p) lam 0 k⟩

omit [CharZero K] [IsUltrametricDist K] [CompleteSpace K] in
private noncomputable def fermionicDegHyperbolicTerm (lam a s : K) (k : ℕ) : C(ℤ_[p], K) :=
  ((a ^ k / (k.factorial : K)) * (2 : K)⁻¹) •
    (degDescFactMap (p := p) lam k + (s * (-1 : K) ^ k) • degDescFactMap (p := p) (-lam) k)

omit [CharZero K] in
private lemma summable_fermionic_degHyperbolic_term (hp2 : p ≠ 2) {lam a s : K}
    (hlam : 1 ≤ ‖lam‖) (ha : ‖lam * a‖ < Padic.expRadius p) (hs : ‖s‖ ≤ 1) :
    Summable (fermionicDegHyperbolicTerm (p := p) lam a s) := by
  have hlam_pos : 0 < ‖lam‖ := zero_lt_one.trans_le hlam
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (div_nonneg (mul_nonneg (norm_nonneg lam) (norm_nonneg a))
      (Padic.expRadius_pos (p := p)).le)
      ((div_lt_one Padic.expRadius_pos).mpr (by rwa [← norm_mul]))) fun k ↦ ?_
  have h2 : ‖(2 : K)‖ = 1 := PadicInt.norm_two_eq_one_of_ne_two (p := p) (K := K) hp2
  have hnonneg : 0 ≤ (‖lam‖ * ‖a‖ / Padic.expRadius p) ^ k :=
    pow_nonneg (div_nonneg (mul_nonneg (norm_nonneg lam) (norm_nonneg a))
      (Padic.expRadius_pos (p := p)).le) k
  refine (ContinuousMap.norm_le _ hnonneg).mpr fun x ↦ ?_
  have hx_norm : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
    rw [norm_algebraMap']; exact x.norm_le_one
  have hg1 : ‖(degDescFactMap (p := p) lam k) x‖ ≤ ‖lam‖ ^ k :=
    (Padic.norm_degenerateDescFactorial_le lam _ k).trans
      (pow_le_pow_left₀ (by positivity) (max_le (hx_norm.trans hlam) le_rfl) k)
  have hg2 : ‖(degDescFactMap (p := p) (-lam) k) x‖ ≤ ‖lam‖ ^ k := by
    refine (Padic.norm_degenerateDescFactorial_le (-lam) _ k).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [norm_neg]; exact max_le (hx_norm.trans hlam) le_rfl
  have hcomb : ‖(degDescFactMap (p := p) lam k) x +
      (s * (-1 : K) ^ k) * (degDescFactMap (p := p) (-lam) k) x‖ ≤ ‖lam‖ ^ k := by
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg1 ?_)
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one]
    exact (mul_le_mul hs hg2 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [fermionicDegHyperbolicTerm, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    smul_eq_mul, norm_mul, norm_div, norm_pow, norm_inv, h2, inv_one, mul_one]
  calc ‖a‖ ^ k / ‖(k.factorial : K)‖ *
        ‖(degDescFactMap (p := p) lam k) x +
          (s * (-1 : K) ^ k) * (degDescFactMap (p := p) (-lam) k) x‖
      ≤ (‖a‖ ^ k / Padic.expRadius p ^ k) *
          (‖((k.factorial : K)⁻¹)‖ * Padic.expRadius p ^ k) * ‖lam‖ ^ k := by
        rw [div_eq_mul_inv (‖a‖ ^ k), ← norm_inv]
        refine (mul_le_mul_of_nonneg_left hcomb (by positivity)).trans_eq ?_
        field_simp [Padic.expRadius_pos.ne']
    _ ≤ (‖a‖ ^ k / Padic.expRadius p ^ k) * 1 * ‖lam‖ ^ k := by
        have hrk_nonneg : 0 ≤ ‖a‖ ^ k / Padic.expRadius p ^ k :=
          div_nonneg (pow_nonneg (norm_nonneg a) k) (pow_nonneg Padic.expRadius_pos.le k)
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one k) hrk_nonneg)
          (by positivity)
    _ = (‖lam‖ * ‖a‖ / Padic.expRadius p) ^ k := by rw [mul_one, div_pow, mul_pow]; ring

private lemma fermionicIntegral_fermionicDegHyperbolicTerm (hp2 : p ≠ 2) {lam a s : K}
    (hlam : 1 ≤ ‖lam‖) (n : ℕ) :
    PadicInt.fermionicIntegral p hp2 (K := K)
        (fermionicDegHyperbolicTerm (p := p) lam a s n) =
      ((degEuler lam n + s * (-1 : K) ^ n * degEuler (-lam) n) / 2) *
        (a ^ n / (n.factorial : K)) := by
  simp only [fermionicDegHyperbolicTerm, degDescFactMap, map_smul, map_add, smul_eq_mul]
  rw [fermionicIntegral_degenerateDescFactorial hp2 hlam n,
    fermionicIntegral_degenerateDescFactorial hp2 (by rwa [norm_neg] : 1 ≤ ‖-lam‖) n]
  ring

/-- Intermediate fermionic integral series for $\sinh_\lambda(x : a)$: for odd `p`, `1 ≤ ‖lam‖`,
and `‖lam * a‖ < Padic.expRadius p`,
$-\tanh_\lambda(\frac{1}{2} : a) =
\sum_{n=0}^\infty \frac{\mathcal{E}_{n, \lambda} - (-1)^n \mathcal{E}_{n, -\lambda}}{2}
\frac{a^n}{n!}$. -/
theorem fermionicIntegral_degSinh_eq_tsum (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    -degTanh lam (1 / 2 : K) a = ∑' n : ℕ,
      ((degEuler lam n - (-1 : K) ^ n * degEuler (-lam) n) / 2) *
        (a ^ n / (n.factorial : K)) := by
  let fS : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degSinh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degSinh (p := p) hlam ha).continuous⟩
  have hsumm := summable_fermionic_degHyperbolic_term (p := p) hp2 hlam ha
    (s := (-1 : K)) (by rw [norm_neg, norm_one])
  have hsum_eq : ∑' k : ℕ, fermionicDegHyperbolicTerm (p := p) lam a (-1 : K) k = fS := by
    ext x
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ :=
      (by rw [norm_algebraMap']; exact x.norm_le_one : _ ≤ (1 : ℝ)).trans hlam
    rw [← (ContinuousMap.hasSum_apply hsumm.hasSum x).tsum_eq]
    simp only [fS, fermionicDegHyperbolicTerm, degDescFactMap, ContinuousMap.smul_apply,
      ContinuousMap.add_apply, ContinuousMap.coe_mk, smul_eq_mul, degSinh_eq_tsum (p := p) hx ha]
    exact tsum_congr fun k ↦ by ring
  have hmap := (PadicInt.fermionicIntegral p hp2 (K := K)).hasSum hsumm.hasSum
  rw [hsum_eq] at hmap
  rw [← hmap.tsum_eq.trans (fermionicIntegral_degSinh hp2 hlam ha)]
  refine tsum_congr fun n ↦ ?_
  rw [fermionicIntegral_fermionicDegHyperbolicTerm (p := p) hp2 hlam n]
  ring

/-- Intermediate fermionic integral series for $\cosh_\lambda(x : a)$: for odd `p`, `1 ≤ ‖lam‖`,
and `‖lam * a‖ < Padic.expRadius p`,
$1 = \sum_{n=0}^\infty \frac{\mathcal{E}_{n, \lambda} + (-1)^n \mathcal{E}_{n, -\lambda}}{2}
\frac{a^n}{n!}$. -/
theorem fermionicIntegral_degCosh_eq_tsum (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    (1 : K) = ∑' n : ℕ,
      ((degEuler lam n + (-1 : K) ^ n * degEuler (-lam) n) / 2) *
        (a ^ n / (n.factorial : K)) := by
  let fC : C(ℤ_[p], K) := ⟨fun x : ℤ_[p] ↦ degCosh lam (algebraMap ℚ_[p] K (x : ℚ_[p])) a,
    (contDiffOne_degCosh (p := p) hlam ha).continuous⟩
  have hsumm := summable_fermionic_degHyperbolic_term (p := p) hp2 hlam ha
    (s := (1 : K)) (by rw [norm_one])
  have hsum_eq : ∑' k : ℕ, fermionicDegHyperbolicTerm (p := p) lam a (1 : K) k = fC := by
    ext x
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ ‖lam‖ :=
      (by rw [norm_algebraMap']; exact x.norm_le_one : _ ≤ (1 : ℝ)).trans hlam
    rw [← (ContinuousMap.hasSum_apply hsumm.hasSum x).tsum_eq]
    simp only [fC, fermionicDegHyperbolicTerm, degDescFactMap, ContinuousMap.smul_apply,
      ContinuousMap.add_apply, ContinuousMap.coe_mk, smul_eq_mul, degCosh_eq_tsum (p := p) hx ha]
    exact tsum_congr fun k ↦ by ring
  have hmap := (PadicInt.fermionicIntegral p hp2 (K := K)).hasSum hsumm.hasSum
  rw [hsum_eq] at hmap
  calc (1 : K)
      = ∑' n : ℕ, PadicInt.fermionicIntegral p hp2 (K := K)
          (fermionicDegHyperbolicTerm (p := p) lam a (1 : K) n) :=
        (hmap.tsum_eq.trans (fermionicIntegral_degCosh hp2 hlam ha)).symm
    _ = ∑' n : ℕ,
          ((degEuler lam n + (-1 : K) ^ n * degEuler (-lam) n) / 2) *
            (a ^ n / (n.factorial : K)) :=
        tsum_congr fun n ↦ by
          rw [fermionicIntegral_fermionicDegHyperbolicTerm (p := p) hp2 hlam n]; ring

/-- Taylor series expansion of $-\tanh_\lambda(\frac{1}{2} : a)$ in terms of degenerate Euler
numbers: for odd `p`, `1 ≤ ‖lam‖`, and `‖lam * a‖ < Padic.expRadius p`,
$-\tanh_\lambda(\frac{1}{2} : a) = \sum_{n=1}^\infty \mathcal{E}_{n, \lambda} \frac{a^n}{n!}$. -/
theorem neg_degTanh_half_eq_tsum (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    -degTanh lam (1 / 2 : K) a = ∑' n : ℕ,
      if n = 0 then 0 else degEuler lam n * (a ^ n / (n.factorial : K)) := by
  rw [fermionicIntegral_degSinh_eq_tsum hp2 hlam ha]
  refine tsum_congr fun n ↦ ?_
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [degEuler_eq_neg_param lam (Nat.succ_pos m), Nat.succ_eq_add_one, Nat.add_sub_cancel,
      pow_succ']
    ring

/-- Shifted-index Taylor series expansion of $-\tanh_\lambda(\frac{1}{2} : a)$:
$-\tanh_\lambda(\frac{1}{2} : a) = \sum_{n=0}^\infty \mathcal{E}_{n + 1, \lambda}
\frac{a^{n + 1}}{(n + 1)!}$. -/
theorem neg_degTanh_half_eq_tsum_succ (hp2 : p ≠ 2) {lam a : K} (hlam : 1 ≤ ‖lam‖)
    (ha : ‖lam * a‖ < Padic.expRadius p) :
    -degTanh lam (1 / 2 : K) a = ∑' n : ℕ,
      degEuler lam (n + 1) * (a ^ (n + 1) / ((n + 1).factorial : K)) := by
  have hsumm := summable_fermionic_degHyperbolic_term (p := p) hp2 hlam ha
    (s := (-1 : K)) (by rw [norm_neg, norm_one])
  have hs_int := ((PadicInt.fermionicIntegral p hp2 (K := K)).hasSum hsumm.hasSum).summable
  have hs : Summable (fun n : ℕ ↦
      if n = 0 then (0 : K) else degEuler lam n * (a ^ n / (n.factorial : K))) := by
    refine hs_int.congr fun n ↦ ?_
    rw [fermionicIntegral_fermionicDegHyperbolicTerm (p := p) hp2 hlam n]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [degEuler_eq_neg_param lam (Nat.succ_pos m), Nat.succ_eq_add_one, Nat.add_sub_cancel,
        pow_succ']
      ring
  rw [neg_degTanh_half_eq_tsum hp2 hlam ha, hs.tsum_eq_zero_add]
  simp

end FermionicHyperbolic

/-! ### 4. Intended-domain non-vacuity witness on $\mathbb{C}_3$ -/

section Witness

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Non-vacuity witness on $\mathbb{C}_3$: at `p = 3`, `lam = 1`, `a = 3`, `x = 1`, `y = 2`,
every convergence, nonvanishing, and integrability hypothesis for the degenerate hyperbolic
identities holds simultaneously, including nonvanishing of $\cosh_1(1 : 3)$, $\sinh_1(1 : 3)$,
$\cosh_1(\frac{1}{2} : 3)$, $\sinh_1(\frac{1}{2} : 3)$, and $\log_1(3)$. -/
theorem exists_padicComplex_three_witness :
    let lam : ℂ_[3] := 1
    let a : ℂ_[3] := 3
    let x : ℂ_[3] := 1
    let y : ℂ_[3] := 2
    (3 : ℕ) ≠ 2 ∧ 1 ≤ ‖lam‖ ∧ a ≠ 0 ∧ ‖lam * a‖ < Padic.expRadius 3 ∧
      ‖x‖ ≤ ‖lam‖ ∧ ‖y‖ ≤ ‖lam‖ ∧
      degCosh lam x a ≠ 0 ∧ degSinh lam x a ≠ 0 ∧
      degCosh lam (1 / 2 : ℂ_[3]) a ≠ 0 ∧ degSinh lam (1 / 2 : ℂ_[3]) a ≠ 0 ∧
      Padic.degLog lam a ≠ 0 := by
  dsimp only
  have h3_norm : ‖(3 : ℂ_[3])‖ = (3 : ℝ)⁻¹ := by
    simpa using (TauCeti.norm_natCast_eq_norm_padic (p := 3) (K := ℂ_[3]) 3).trans
      (by simpa using Padic.norm_p (p := 3))
  have ha_lt : ‖(1 : ℂ_[3]) * (3 : ℂ_[3])‖ < Padic.expRadius 3 := by
    rw [one_mul, h3_norm]; exact Padic.inv_lt_expRadius (by decide)
  have ha0 : (3 : ℂ_[3]) ≠ 0 := by norm_num
  have h2_norm : ‖(2 : ℂ_[3])‖ ≤ ‖(1 : ℂ_[3])‖ := by
    rw [norm_one]; exact IsUltrametricDist.norm_natCast_le_one ℂ_[3] 2
  have hhalf_norm : ‖(1 / 2 : ℂ_[3])‖ ≤ ‖(1 : ℂ_[3])‖ :=
    norm_half_le_of_one_le' (p := 3) (K := ℂ_[3]) (by decide) (by simp)
  refine ⟨by decide, by simp, ha0, ha_lt, by simp, h2_norm,
    degCosh_ne_zero (p := 3) (by decide) (by simp) ha_lt,
    degSinh_ne_zero (p := 3) one_ne_zero ha0 (by simp) ha_lt,
    degCosh_ne_zero (p := 3) (by decide) hhalf_norm ha_lt,
    degSinh_ne_zero (p := 3) (by norm_num) ha0 hhalf_norm ha_lt,
    Padic.degLog_ne_zero (p := 3) ha0 ha_lt⟩

end Witness

end Papers.arxiv_2303_02295
