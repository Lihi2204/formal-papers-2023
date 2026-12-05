module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kim Klinger-Logan, Ksenia Fedosova,
   "Shifted convolution sums motivated by string theory", arXiv:2307.03144,
   https://arxiv.org/abs/2307.03144, DOI: https://doi.org/10.1016/j.jnt.2024.01.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.ComplexHurwitz
public import PaperLib.NumberTheory.LSeries.GcdDirichlet
public import Papers.arxiv_2307_03144.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries

/-!
# Analytic and Diophantine Preliminaries (`arXiv:2307.03144`, Section 2)

This module formalizes Section 2 of Ksenia Fedosova and Kim Klinger-Logan, *"Shifted convolution
sums motivated by string theory"* (`arXiv:2307.03144`):

1. **Bilateral Hurwitz continuations and Lemma 2.1**: meromorphic continuations
   `bilateralHurwitz`, `bilateralHurwitzCos`, and `bilateralHurwitzLog` of
   $\sum_{m \in \mathbb{Z}} (m + a)^{-s}$ and $\sum_{m \in \mathbb{Z}} (m + u)^{-s} \log |m + u|$,
   Bernoulli reflection at non-positive integers, parity reflection and $\mathbb{Z}$-periodicity
   away from the pole $s = 1$, vanishing at $s \in -\mathbb{N}_0$, and exact analysis of the $s = 1$
   removable-singularity offset and simple-pole residue.
2. **GCD-twisted Dirichlet series (Lemma 2.2 & Corollary 2.3)**: exact evaluations, special values,
   and partial derivatives at $t_2 = 0$ via `PaperLib.NumberTheory.LSeries.GcdDirichlet`.
3. **Diophantine sum rewriting (Lemma 2.4)**: the canonical bijection `diophantinePairEquiv`
   between `DiophantinePair n c d` and nonzero coset parameters, summability equivalence, and
   exact subtraction of $\delta_{c \mid n} f(-n)$ and $\delta_{d \mid n} f(0)$.

## Main declarations

- `Papers.«arxiv-2307.03144».bilateralHurwitz`,
  `Papers.«arxiv-2307.03144».bilateralHurwitzCos`,
  `Papers.«arxiv-2307.03144».bilateralHurwitzLog`
- `Papers.«arxiv-2307.03144».complexHurwitzZeta_one_sub_of_nonpos`,
  `Papers.«arxiv-2307.03144».bilateralHurwitz_intCast_neg`,
  `Papers.«arxiv-2307.03144».limUnder_bilateralHurwitzCos_one_neg`,
  `Papers.«arxiv-2307.03144».bilateralHurwitzLog_intCast_neg`,
  `Papers.«arxiv-2307.03144».tendsto_sub_one_mul_bilateralHurwitzLog_half_nhdsNE_one`,
  `Papers.«arxiv-2307.03144».bilateralHurwitz_intCast_eq_zero_of_nonpos`
- `Papers.«arxiv-2307.03144».tsum_int_add_half_zpow_neg_two_mul_log_ne_printed_rhs`,
  `Papers.«arxiv-2307.03144».tsum_int_add_zpow_neg_two_mul_log_half_add_I_ne_neg_deriv`
- `Papers.«arxiv-2307.03144».tsum_pnat_log_gcd_div_cpow`,
  `Papers.«arxiv-2307.03144».tsum_pnat_gcd_cpow_div_cpow`,
  `Papers.«arxiv-2307.03144».deriv_gcdDirichletSeries_fst_at_zero`,
  `Papers.«arxiv-2307.03144».deriv_gcdDirichletSeries_snd_at_zero`
- `Papers.«arxiv-2307.03144».diophantinePairEquiv`,
  `Papers.«arxiv-2307.03144».diophantineSum_eq`,
  `Papers.«arxiv-2307.03144».diophantineSum_comp_cast_eq`

## Source correspondence

- `Draft3.tex` (`arXiv:2307.03144`), Section 2:
  - `\eqref{eq:regularization_of_infinite_sum}`, `\eqref{eq:regularization_of_infinite_sum2}`:
    `bilateralHurwitz`, `bilateralHurwitzCos`, `tsum_int_add_zpow_neg_eq_bilateralHurwitz`,
    `bilateralHurwitzLog`, `tsum_int_add_zpow_neg_mul_log_eq_bilateralHurwitzLog`.
  - Lemma 2.1 (`\label{lemma:Hurwitz_equality}`, `\eqref{ref:vanishing_for_bernoulli}`,
    `\eqref{eq:lemma2.2full_sum}`, `\eqref{eq:lemma2.2full_sum_log}`, `\eqref{eq:crazy_vanihsing}`):
    `complexHurwitzZeta_one_sub_of_nonpos`, `bilateralHurwitz_intCast_add_intCast`,
    `bilateralHurwitz_intCast_neg`, `limUnder_bilateralHurwitzCos_one_neg`,
    `bilateralHurwitzLog_intCast_neg`, `bilateralHurwitz_intCast_eq_zero_of_nonpos`,
    `bilateralHurwitzCos_intCast_eq_zero_of_nonpos`.
  - Lemma 2.2 (`\label{lemma:Lemma5.1inKLSR}`, `\eqref{dirichlet_series_with_loggcd}`,
    `\eqref{dirichlet_series_with_gcd}`, `\eqref{eq:evaluations_gcd_dirichlet}`):
    `tsum_pnat_log_gcd_div_cpow`, `tsum_pnat_gcd_cpow_div_cpow`,
    `gcdEulerProduct_mul_zeta_eq_zero_of_neg_even`, `gcdEulerProduct_mul_zeta_of_add_eq_zero`.
  - Corollary 2.3 (`\label{ref:lemma_about_Q=0}`, `\eqref{eq:derivative1ofdanylodirichlet}`,
    `\eqref{eq:derivative2ofdanylodirichlet}`): `deriv_gcdDirichletSeries_fst_at_zero`,
    `deriv_gcdDirichletSeries_snd_at_zero`.
  - Lemma 2.4 (`\label{lemma:rewriting_stuff_in_terms_of_Hurwitz_zeta}`, `\eqref{eq:tncd}`):
    `diophantinePairEquiv`, `summable_diophantinePair_iff`, `diophantineSum_eq`,
    `diophantineSum_eq_ite`, `diophantineSum_comp_cast_eq`, `diophantineSum_comp_cast_eq_ite`.
-/

public section

namespace Papers.arxiv_2307_03144

open Complex Real Set Filter Finset
open scoped Topology

private lemma inv_neg_one_zpow (P : ℤ) : ((-1 : ℂ) ^ P)⁻¹ = (-1 : ℂ) ^ P := by
  rw [← inv_zpow, inv_neg, inv_one]

private lemma exp_pi_mul_I_mul_intCast (P : ℤ) :
    Complex.exp ((Real.pi : ℂ) * Complex.I * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [mul_comm ((Real.pi : ℂ) * Complex.I) (P : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I]

private lemma cos_pi_mul_intCast (P : ℤ) :
    Complex.cos ((Real.pi : ℂ) * (P : ℂ)) = (-1 : ℂ) ^ P := by
  rw [Complex.cos, show (Real.pi : ℂ) * (P : ℂ) * Complex.I =
      (Real.pi : ℂ) * Complex.I * (P : ℂ) by ring,
    show -((Real.pi : ℂ) * (P : ℂ)) * Complex.I =
      (Real.pi : ℂ) * Complex.I * ((-P : ℤ) : ℂ) by push_cast; ring,
    exp_pi_mul_I_mul_intCast P, exp_pi_mul_I_mul_intCast (-P), zpow_neg, inv_neg_one_zpow]
  ring

private lemma neg_one_zpow_sq (s : ℤ) : ((-1 : ℂ) ^ s) ^ 2 = 1 := by
  rw [sq, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show s + s = 2 * s by ring, zpow_mul, zpow_two]
  norm_num

/-! ### 1. Bilateral Hurwitz Continuations and Lemma 2.1 -/

/-- Bilateral Hurwitz meromorphic continuation $\zeta(s, a) + e^{\pi i s} \zeta(s, 1 - a)$ of
$\sum_{m \in \mathbb{Z}} (m + a)^{-s}$. -/
noncomputable def bilateralHurwitz (s a : ℂ) : ℂ :=
  HurwitzZeta.complexHurwitzZeta s a +
    Complex.exp ((Real.pi : ℂ) * Complex.I * s) * HurwitzZeta.complexHurwitzZeta s (1 - a)

/-- Definitional unfolding of `bilateralHurwitz`. -/
theorem bilateralHurwitz_def (s a : ℂ) :
    bilateralHurwitz s a =
      HurwitzZeta.complexHurwitzZeta s a +
        Complex.exp ((Real.pi : ℂ) * Complex.I * s) *
          HurwitzZeta.complexHurwitzZeta s (1 - a) := by rfl

/-- Real-symmetric bilateral Hurwitz continuation $\zeta(s, a) + \cos(\pi s) \zeta(s, 1 - a)$,
whose removable-singularity limit at $s = 1$ has zero residue-derivative offset. -/
noncomputable def bilateralHurwitzCos (s a : ℂ) : ℂ :=
  HurwitzZeta.complexHurwitzZeta s a +
    Complex.cos ((Real.pi : ℂ) * s) * HurwitzZeta.complexHurwitzZeta s (1 - a)

/-- Definitional unfolding of `bilateralHurwitzCos`. -/
theorem bilateralHurwitzCos_def (s a : ℂ) :
    bilateralHurwitzCos s a =
      HurwitzZeta.complexHurwitzZeta s a +
        Complex.cos ((Real.pi : ℂ) * s) * HurwitzZeta.complexHurwitzZeta s (1 - a) := by rfl

/-- For `s ≥ 2` and `a : ℂ`, `∑' m : ℤ, ((m : ℂ) + a) ^ (-s) = bilateralHurwitz (s : ℂ) a`. -/
theorem tsum_int_add_zpow_neg_eq_bilateralHurwitz {s : ℤ} (hs : 2 ≤ s) (a : ℂ) :
    (∑' m : ℤ, ((m : ℂ) + a) ^ (-s)) = bilateralHurwitz (s : ℂ) a :=
  HurwitzZeta.tsum_int_add_zpow_neg_eq_complexHurwitzZeta hs a

/-- At every `s : ℤ`, `bilateralHurwitz (s : ℂ) a = bilateralHurwitzCos (s : ℂ) a`. -/
theorem bilateralHurwitz_intCast_eq_bilateralHurwitzCos (s : ℤ) (a : ℂ) :
    bilateralHurwitz (s : ℂ) a = bilateralHurwitzCos (s : ℂ) a := by
  rw [bilateralHurwitz_def, bilateralHurwitzCos_def, exp_pi_mul_I_mul_intCast, cos_pi_mul_intCast]

private lemma nat_add_ne_zero_of_int {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0) :
    (∀ n : ℕ, (n : ℂ) + a ≠ 0) ∧ (∀ n : ℕ, (n : ℂ) + (1 - a) ≠ 0) :=
  ⟨fun n ↦ by simpa using ha n, fun n h ↦ ha (-((n : ℤ) + 1)) (by push_cast; linear_combination -h)⟩

/-- Holomorphy of `w ↦ bilateralHurwitz w a` at `s ≠ 1` when `∀ m : ℤ, (m : ℂ) + a ≠ 0`. -/
theorem differentiableAt_bilateralHurwitz {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitz w a) s := by
  obtain ⟨ha1, ha2⟩ := nat_add_ne_zero_of_int ha
  have hfun : (fun w ↦ bilateralHurwitz w a) = fun w ↦
      HurwitzZeta.complexHurwitzZeta w a +
        Complex.exp ((Real.pi : ℂ) * Complex.I * w) *
          HurwitzZeta.complexHurwitzZeta w (1 - a) := funext fun w ↦ bilateralHurwitz_def w a
  rw [hfun]
  exact (HurwitzZeta.differentiableAt_complexHurwitzZeta ha1 hs).add
    (((differentiableAt_id.const_mul ((Real.pi : ℂ) * Complex.I)).cexp).mul
      (HurwitzZeta.differentiableAt_complexHurwitzZeta ha2 hs))

/-- Holomorphy of `w ↦ bilateralHurwitzCos w a` at `s ≠ 1` when `∀ m : ℤ, (m : ℂ) + a ≠ 0`. -/
theorem differentiableAt_bilateralHurwitzCos {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitzCos w a) s := by
  obtain ⟨ha1, ha2⟩ := nat_add_ne_zero_of_int ha
  have hfun : (fun w ↦ bilateralHurwitzCos w a) = fun w ↦
      HurwitzZeta.complexHurwitzZeta w a +
        Complex.cos ((Real.pi : ℂ) * w) *
          HurwitzZeta.complexHurwitzZeta w (1 - a) := funext fun w ↦ bilateralHurwitzCos_def w a
  rw [hfun]
  exact (HurwitzZeta.differentiableAt_complexHurwitzZeta ha1 hs).add
    (((differentiableAt_id.const_mul (Real.pi : ℂ)).ccos).mul
      (HurwitzZeta.differentiableAt_complexHurwitzZeta ha2 hs))

/-- Reflection of `HurwitzZeta.complexHurwitzZeta` at non-positive integers `s ≤ 0`. -/
theorem complexHurwitzZeta_one_sub_of_nonpos {s : ℤ} (hs : s ≤ 0) (a : ℂ) :
    HurwitzZeta.complexHurwitzZeta (s : ℂ) (1 - a) =
      (-1 : ℂ) ^ (s + 1) * HurwitzZeta.complexHurwitzZeta (s : ℂ) a :=
  HurwitzZeta.complexHurwitzZeta_intCast_one_sub hs a

private lemma bilateralHurwitz_intCast_add_one {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0) (s : ℤ) :
    bilateralHurwitz (s : ℂ) (a + 1) = bilateralHurwitz (s : ℂ) a := by
  obtain ⟨ha1, _⟩ := nat_add_ne_zero_of_int ha
  have hna : ∀ n : ℕ, (n : ℂ) + (-a) ≠ 0 :=
    fun n h ↦ ha (-(n : ℤ)) (by push_cast; linear_combination -h)
  have h1 := HurwitzZeta.complexHurwitzZeta_add_one ha1 (s : ℂ)
  have h2 : HurwitzZeta.complexHurwitzZeta (s : ℂ) (1 - a) =
      HurwitzZeta.complexHurwitzZeta (s : ℂ) (-a) - (-a) ^ (-(s : ℂ)) := by
    simpa [sub_eq_neg_add, add_comm] using HurwitzZeta.complexHurwitzZeta_add_one hna (s : ℂ)
  have hpow : (-a) ^ (-(s : ℂ)) = (-1 : ℂ) ^ s * a ^ (-(s : ℂ)) := by
    rw [show -(s : ℂ) = ((-s : ℤ) : ℂ) by push_cast; rfl, cpow_intCast, cpow_intCast,
      show -a = (-1 : ℂ) * a by ring, mul_zpow, zpow_neg (-1 : ℂ), inv_neg_one_zpow]
  rw [bilateralHurwitz_def, bilateralHurwitz_def, exp_pi_mul_I_mul_intCast, h1,
    show 1 - (a + 1) = -a by ring,
    show HurwitzZeta.complexHurwitzZeta (s : ℂ) (-a) =
      HurwitzZeta.complexHurwitzZeta (s : ℂ) (1 - a) + (-a) ^ (-(s : ℂ)) by linear_combination -h2,
    hpow]
  linear_combination (a ^ (-(s : ℂ))) * neg_one_zpow_sq s

/-- `ℤ`-periodicity and holomorphy of `bilateralHurwitz (s : ℂ)` in `a` for every integer `s ≠ 1`
and `a ∉ ℤ`. -/
theorem bilateralHurwitz_intCast_add_intCast {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {s : ℤ} (hs : s ≠ 1) (k : ℤ) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitz w a) (s : ℂ) ∧
      bilateralHurwitz (s : ℂ) (a + (k : ℂ)) = bilateralHurwitz (s : ℂ) a := by
  refine ⟨differentiableAt_bilateralHurwitz ha (by exact_mod_cast hs), ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hak : ∀ m : ℤ, (m : ℂ) + (a + ((k : ℤ) : ℂ)) ≠ 0 := fun m ↦ by
      rw [show (m : ℂ) + (a + ((k : ℤ) : ℂ)) = ((m + (k : ℤ) : ℤ) : ℂ) + a by push_cast; ring]
      exact ha (m + (k : ℤ))
    rw [Int.cast_add, Int.cast_one, ← add_assoc, bilateralHurwitz_intCast_add_one hak, ih]
  | pred k ih =>
    set k' : ℤ := -(k : ℤ) - 1
    have hak : ∀ m : ℤ, (m : ℂ) + (a + (k' : ℂ)) ≠ 0 := fun m ↦ by
      rw [show (m : ℂ) + (a + (k' : ℂ)) = ((m + k' : ℤ) : ℂ) + a by push_cast; ring]
      exact ha (m + k')
    have hstep := bilateralHurwitz_intCast_add_one hak s
    rw [show a + (k' : ℂ) + 1 = a + ((-(k : ℤ) : ℤ) : ℂ) by dsimp only [k']; push_cast; ring]
      at hstep
    exact hstep.symm.trans ih

/-- Parity reflection and holomorphy of `bilateralHurwitz` at integer exponents `s ≠ 1` when
`∀ m : ℤ, (m : ℂ) + a ≠ 0`. -/
theorem bilateralHurwitz_intCast_neg {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {s : ℤ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitz w a) (s : ℂ) ∧
      bilateralHurwitz (s : ℂ) (-a) = (-1 : ℂ) ^ s * bilateralHurwitz (s : ℂ) a := by
  refine ⟨differentiableAt_bilateralHurwitz ha (by exact_mod_cast hs), ?_⟩
  have hna : ∀ m : ℤ, (m : ℂ) + (-a) ≠ 0 :=
    fun m h ↦ ha (-m) (by push_cast; linear_combination -h)
  have hper := (bilateralHurwitz_intCast_add_intCast hna hs 1).2
  rw [Int.cast_one, show -a + 1 = 1 - a by ring] at hper
  rw [← hper, bilateralHurwitz_def, bilateralHurwitz_def, exp_pi_mul_I_mul_intCast, sub_sub_cancel,
    mul_add, ← mul_assoc, ← sq, neg_one_zpow_sq, one_mul, add_comm]

/-- Parity reflection and holomorphy of `bilateralHurwitzCos` at integer exponents `s ≠ 1` for
`a ∉ ℤ` (for the removable-singularity limit at `s = 1`, see
`limUnder_bilateralHurwitzCos_one_neg`). -/
theorem bilateralHurwitzCos_intCast_neg {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {s : ℤ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitzCos w a) (s : ℂ) ∧
      bilateralHurwitzCos (s : ℂ) (-a) = (-1 : ℂ) ^ s * bilateralHurwitzCos (s : ℂ) a := by
  refine ⟨differentiableAt_bilateralHurwitzCos ha (by exact_mod_cast hs), ?_⟩
  rw [← bilateralHurwitz_intCast_eq_bilateralHurwitzCos,
    ← bilateralHurwitz_intCast_eq_bilateralHurwitzCos, (bilateralHurwitz_intCast_neg ha hs).2]

private lemma tendsto_one_add_exp_div_sub_one :
    Tendsto (fun w : ℂ ↦ (1 + Complex.exp ((Real.pi : ℂ) * Complex.I * w)) / (w - 1))
      (𝓝[≠] 1) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.exp ((Real.pi : ℂ) * Complex.I * w))
      (-(Real.pi : ℂ) * Complex.I) 1 := by
    have h := ((hasDerivAt_id (1 : ℂ)).const_mul ((Real.pi : ℂ) * Complex.I)).cexp
    dsimp only [id] at h; rw [mul_one, Complex.exp_pi_mul_I] at h
    exact h.congr_deriv (by ring)
  refine hderiv.tendsto_slope.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  rw [slope_def_field, mul_one, Complex.exp_pi_mul_I]; ring

private lemma tendsto_one_add_cos_div_sub_one :
    Tendsto (fun w : ℂ ↦ (1 + Complex.cos ((Real.pi : ℂ) * w)) / (w - 1))
      (𝓝[≠] 1) (𝓝 0) := by
  have hderiv : HasDerivAt (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) 0 1 := by
    have h := ((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)).ccos
    dsimp only [id] at h; rw [mul_one, Complex.sin_pi] at h
    exact h.congr_deriv (by ring)
  refine hderiv.tendsto_slope.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  rw [slope_def_field, mul_one, Complex.cos_pi]; ring

private lemma half_not_neg_int : ∀ m : ℤ, (m : ℂ) + (1 / 2 : ℂ) ≠ 0 := by
  intro m h
  have hre : ((m : ℂ) + (1 / 2 : ℂ)).re = 0 := by rw [h, zero_re]
  simp only [add_re, intCast_re, one_div, inv_re, re_ofNat, normSq_ofNat, div_self_mul_self'] at hre
  have h2 : (2 * m + 1 : ℤ) = 0 := by
    exact_mod_cast (by norm_num at hre; linarith : (2 * (m : ℝ) + 1) = 0)
  omega

private lemma tendsto_weighted_bilateral_neg_add {a L : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0)
    {φ : ℂ → ℂ} (hφ_cont : Continuous φ) (hφ1 : φ 1 = -1)
    (hφ_slope : Tendsto (fun w ↦ (1 + φ w) / (w - 1)) (𝓝[≠] 1) (𝓝 L)) :
    Tendsto (fun w ↦
      (HurwitzZeta.complexHurwitzZeta w (-a) + φ w * HurwitzZeta.complexHurwitzZeta w (1 - (-a))) +
        (HurwitzZeta.complexHurwitzZeta w a + φ w * HurwitzZeta.complexHurwitzZeta w (1 - a)))
      (𝓝[≠] 1) (𝓝 (2 * L)) := by
  obtain ⟨ha1, ha2⟩ := nat_add_ne_zero_of_int ha
  have hna : ∀ n : ℕ, (n : ℂ) + (-a) ≠ 0 :=
    fun n h ↦ ha (-(n : ℤ)) (by push_cast; linear_combination -h)
  have ha0 : a ≠ 0 := by simpa using ha 0
  have hna0 : -a ≠ 0 := neg_ne_zero.mpr ha0
  have hp1 := hφ_slope.mul (HurwitzZeta.complexHurwitzZeta_residue_one ha1)
  have hp2 := hφ_slope.mul (HurwitzZeta.complexHurwitzZeta_residue_one ha2)
  have hp3 : Tendsto (fun w : ℂ ↦ (-a) ^ (-w) - φ w * a ^ (-w)) (𝓝[≠] 1) (𝓝 0) := by
    have hc1 : Continuous (fun w : ℂ ↦ (-a) ^ (-w)) := by
      simp_rw [cpow_def_of_ne_zero hna0]; exact (continuous_id'.neg.const_mul _).cexp
    have hc2 : Continuous (fun w : ℂ ↦ φ w * a ^ (-w)) := by
      simp_rw [cpow_def_of_ne_zero ha0]
      exact hφ_cont.mul ((continuous_id'.neg.const_mul _).cexp)
    have ht := (hc1.tendsto 1).sub (hc2.tendsto 1)
    rw [hφ1, cpow_neg_one, cpow_neg_one, inv_neg, show -(a⁻¹) - -1 * a⁻¹ = 0 by ring] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hsum := (hp1.add hp2).add hp3
  rw [show L * 1 + L * 1 + 0 = 2 * L by ring] at hsum
  refine hsum.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  have hz1 : HurwitzZeta.complexHurwitzZeta w (-a) =
      HurwitzZeta.complexHurwitzZeta w (1 - a) + (-a) ^ (-w) := by
    have h := HurwitzZeta.complexHurwitzZeta_add_one hna w
    rw [show -a + 1 = 1 - a by ring] at h; linear_combination -h
  have hz2 : HurwitzZeta.complexHurwitzZeta w (1 - (-a)) =
      HurwitzZeta.complexHurwitzZeta w a - a ^ (-w) := by
    simpa [sub_neg_eq_add, add_comm] using HurwitzZeta.complexHurwitzZeta_add_one ha1 w
  dsimp only; rw [hz1, hz2]; field_simp [hsub]; ring

/-- Punctured-neighborhood limit `lim_{w → 1, w ≠ 1} bilateralHurwitz w (1 / 2) = -π i`. -/
theorem tendsto_bilateralHurwitz_half_nhdsNE_one :
    Tendsto (fun w ↦ bilateralHurwitz w (1 / 2)) (𝓝[≠] 1) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  obtain ⟨ha1, _⟩ := nat_add_ne_zero_of_int half_not_neg_int
  have hlim := tendsto_one_add_exp_div_sub_one.mul (HurwitzZeta.complexHurwitzZeta_residue_one ha1)
  rw [mul_one] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  dsimp only; rw [bilateralHurwitz_def, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp [hsub]

/-- Counterexample witness at `s = 1`: `-π i ≠ (-1) ^ 1 * (-π i)`. -/
theorem neg_pi_mul_I_ne_neg_one_zpow_one_mul :
    -(Real.pi : ℂ) * Complex.I ≠ (-1 : ℂ) ^ (1 : ℤ) * (-(Real.pi : ℂ) * Complex.I) := by
  rw [zpow_one]; intro h
  rcases mul_eq_zero.mp (by linear_combination -h / 2 : (Real.pi : ℂ) * Complex.I = 0) with hpi | hI
  · exact Real.pi_ne_zero (Complex.ofReal_eq_zero.mp hpi)
  · exact Complex.I_ne_zero hI

/-- Universal removable-singularity offset at `s = 1` for `bilateralHurwitz`: for every `a ∉ ℤ`,
`bilateralHurwitz w (-a) + bilateralHurwitz w a → -2 π i ≠ 0` as `w → 1`. -/
theorem tendsto_bilateralHurwitz_neg_add_nhdsNE_one {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0) :
    Tendsto (fun w ↦ bilateralHurwitz w (-a) + bilateralHurwitz w a)
      (𝓝[≠] 1) (𝓝 (-2 * (Real.pi : ℂ) * Complex.I)) := by
  have h := tendsto_weighted_bilateral_neg_add ha
    ((continuous_id'.const_mul ((Real.pi : ℂ) * Complex.I)).cexp)
    (by rw [mul_one, Complex.exp_pi_mul_I]) tendsto_one_add_exp_div_sub_one
  simpa [bilateralHurwitz_def, mul_assoc] using h

/-- Punctured-neighborhood limit `lim_{w → 1, w ≠ 1} bilateralHurwitzCos w (1 / 2) = 0`. -/
theorem tendsto_bilateralHurwitzCos_half_nhdsNE_one :
    Tendsto (fun w ↦ bilateralHurwitzCos w (1 / 2)) (𝓝[≠] 1) (𝓝 0) := by
  obtain ⟨ha1, _⟩ := nat_add_ne_zero_of_int half_not_neg_int
  have hlim := tendsto_one_add_cos_div_sub_one.mul (HurwitzZeta.complexHurwitzZeta_residue_one ha1)
  rw [zero_mul] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hsub : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  dsimp only; rw [bilateralHurwitzCos_def, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num]
  field_simp [hsub]

/-- Existence of the removable-singularity limit of `bilateralHurwitzCos w a` as `w → 1` (`a ∉ ℤ`).
-/
theorem tendsto_limUnder_bilateralHurwitzCos_one {a : ℂ}
    (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0) :
    Tendsto (fun w ↦ bilateralHurwitzCos w a) (𝓝[≠] 1)
      (𝓝 (limUnder (𝓝[≠] 1) (fun w ↦ bilateralHurwitzCos w a))) := by
  obtain ⟨ha1, ha2⟩ := nat_add_ne_zero_of_int ha
  refine Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_isLittleO
    (eventually_nhdsWithin_iff.mpr
      (.of_forall fun w hw ↦ differentiableAt_bilateralHurwitzCos ha hw)) ?_
  rw [Asymptotics.isLittleO_iff_tendsto'
    (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw hinv ↦
      absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)))]
  have h1 := HurwitzZeta.complexHurwitzZeta_residue_one ha1
  have hcos : Tendsto (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) (𝓝[≠] 1) (𝓝 (-1)) := by
    have hc : Continuous (fun w : ℂ ↦ Complex.cos ((Real.pi : ℂ) * w)) :=
      Complex.continuous_cos.comp (continuous_id'.const_mul _)
    simpa [Complex.cos_pi] using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have h2 := hcos.mul (HurwitzZeta.complexHurwitzZeta_residue_one ha2)
  have h3 : Tendsto (fun w : ℂ ↦ (w - 1) * bilateralHurwitzCos 1 a) (𝓝[≠] 1) (𝓝 0) := by
    have hc : Continuous (fun w : ℂ ↦ (w - 1) * bilateralHurwitzCos 1 a) :=
      (continuous_id'.sub continuous_const).mul continuous_const
    simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
  have hsum := (h1.add h2).sub h3
  rw [show (1 : ℂ) + -1 * 1 - 0 = 0 by ring] at hsum
  refine hsum.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w _ ↦ ?_))
  simp only [bilateralHurwitzCos_def, div_inv_eq_mul]; ring

/-- Removable-singularity reflection at `s = 1` for `bilateralHurwitzCos` when `a ∉ ℤ`. -/
theorem limUnder_bilateralHurwitzCos_one_neg {a : ℂ} (ha : ∀ m : ℤ, (m : ℂ) + a ≠ 0) :
    limUnder (𝓝[≠] 1) (fun w ↦ bilateralHurwitzCos w (-a)) =
      (-1 : ℂ) ^ (1 : ℤ) * limUnder (𝓝[≠] 1) (fun w ↦ bilateralHurwitzCos w a) := by
  have hna_int : ∀ m : ℤ, (m : ℂ) + (-a) ≠ 0 :=
    fun m h ↦ ha (-m) (by push_cast; linear_combination -h)
  have hsum0 : Tendsto (fun w ↦ bilateralHurwitzCos w (-a) + bilateralHurwitzCos w a)
      (𝓝[≠] 1) (𝓝 0) := by
    simpa [bilateralHurwitzCos_def] using tendsto_weighted_bilateral_neg_add ha
      (φ := fun w ↦ Complex.cos ((Real.pi : ℂ) * w))
      (Complex.continuous_cos.comp (continuous_id'.const_mul (Real.pi : ℂ)))
      (by rw [mul_one, Complex.cos_pi]) tendsto_one_add_cos_div_sub_one
  have heq := tendsto_nhds_unique
    ((tendsto_limUnder_bilateralHurwitzCos_one hna_int).add
      (tendsto_limUnder_bilateralHurwitzCos_one ha)) hsum0
  rw [zpow_one]; linear_combination heq

/-- Vanishing of `bilateralHurwitz` at all non-positive integers `s ≤ 0` and all `a : ℂ`. -/
theorem bilateralHurwitz_intCast_eq_zero_of_nonpos {s : ℤ} (hs : s ≤ 0) (a : ℂ) :
    bilateralHurwitz (s : ℂ) a = 0 := by
  rw [bilateralHurwitz_def, exp_pi_mul_I_mul_intCast,
    HurwitzZeta.complexHurwitzZeta_intCast_one_sub hs a, ← mul_assoc,
    ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show s + (s + 1) = 2 * s + 1 by ring,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_two, zpow_one]
  norm_num

/-- Vanishing of `bilateralHurwitzCos` at all non-positive integers `s ≤ 0` and all `a : ℂ`. -/
theorem bilateralHurwitzCos_intCast_eq_zero_of_nonpos {s : ℤ} (hs : s ≤ 0) (a : ℂ) :
    bilateralHurwitzCos (s : ℂ) a = 0 := by
  rw [← bilateralHurwitz_intCast_eq_bilateralHurwitzCos,
    bilateralHurwitz_intCast_eq_zero_of_nonpos hs a]

/-! ### 2. Logarithmic Bilateral Continuation `bilateralHurwitzLog` -/

/-- Meromorphic continuation of $\sum_{m \in \mathbb{Z}} (m + u)^{-s} \log |m + u|$ for real shift
$u \in \mathbb{R}$, defined via `Int.fract u` as
$-(\partial_s \zeta(s, \{u\}) + e^{\pi i s} \partial_s \zeta(s, 1 - \{u\}))$. -/
noncomputable def bilateralHurwitzLog (s : ℂ) (u : ℝ) : ℂ :=
  -(deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w ((Int.fract u : ℝ) : ℂ)) s +
    Complex.exp ((Real.pi : ℂ) * Complex.I * s) *
      deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w ((1 - Int.fract u : ℝ) : ℂ)) s)

/-- Definitional unfolding of `bilateralHurwitzLog`. -/
theorem bilateralHurwitzLog_def (s : ℂ) (u : ℝ) :
    bilateralHurwitzLog s u =
      -(deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w ((Int.fract u : ℝ) : ℂ)) s +
        Complex.exp ((Real.pi : ℂ) * Complex.I * s) *
          deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w ((1 - Int.fract u : ℝ) : ℂ)) s) := by rfl

/-- On `u ∈ Set.Ioo 0 1`, `bilateralHurwitzLog s u` drops `Int.fract`. -/
theorem bilateralHurwitzLog_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo 0 1) (s : ℂ) :
    bilateralHurwitzLog s u =
      -(deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (u : ℂ)) s +
        Complex.exp ((Real.pi : ℂ) * Complex.I * s) *
          deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w ((1 - u : ℝ) : ℂ)) s) := by
  have hf : Int.fract u = u := Int.fract_eq_iff.mpr ⟨hu.1.le, hu.2, 0, by ring⟩
  rw [bilateralHurwitzLog_def, hf]

/-- `ℤ`-periodicity of `bilateralHurwitzLog` in the real shift `u`. -/
@[simp, grind =]
theorem bilateralHurwitzLog_add_intCast (s : ℂ) (u : ℝ) (k : ℤ) :
    bilateralHurwitzLog s (u + (k : ℝ)) = bilateralHurwitzLog s u := by
  rw [bilateralHurwitzLog_def, bilateralHurwitzLog_def, Int.fract_add_intCast]

private lemma fract_mem_Ioo_of_forall_add_ne_zero {u : ℝ} (hu : ∀ m : ℤ, (m : ℝ) + u ≠ 0) :
    Int.fract u ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (Int.fract_nonneg u) fun h0 ↦ ?_, Int.fract_lt_one u⟩
  have hsub : u - (⌊u⌋ : ℝ) = 0 := h0.symm
  exact hu (-⌊u⌋) (by push_cast; linarith)

/-- Holomorphy of `w ↦ bilateralHurwitzLog w u` at every `s ≠ 1` when `∀ m : ℤ, (m : ℝ) + u ≠ 0`.
-/
theorem differentiableAt_bilateralHurwitzLog {u : ℝ} (hu : ∀ m : ℤ, (m : ℝ) + u ≠ 0)
    {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitzLog w u) s := by
  obtain ⟨hf0, hf1⟩ := fract_mem_Ioo_of_forall_add_ne_zero hu
  have h_an : ∀ x : ℝ, 0 < x → DifferentiableAt ℂ
      (fun w ↦ deriv (fun z ↦ HurwitzZeta.complexHurwitzZeta z (x : ℂ)) w) s := fun x hx ↦ by
    have hd : DifferentiableOn ℂ (fun z ↦ HurwitzZeta.complexHurwitzZeta z (x : ℂ))
        ({1}ᶜ : Set ℂ) := fun z hz ↦
      (HurwitzZeta.differentiableAt_complexHurwitzZeta_of_re_pos
        (by simpa using hx) hz).differentiableWithinAt
    exact ((hd.analyticOnNhd isOpen_compl_singleton).deriv s hs).differentiableAt
  have hfun : (fun w ↦ bilateralHurwitzLog w u) = fun w ↦
      -(deriv (fun z ↦ HurwitzZeta.complexHurwitzZeta z ((Int.fract u : ℝ) : ℂ)) w +
        Complex.exp ((Real.pi : ℂ) * Complex.I * w) *
          deriv (fun z ↦ HurwitzZeta.complexHurwitzZeta z ((1 - Int.fract u : ℝ) : ℂ)) w) :=
    funext fun w ↦ bilateralHurwitzLog_def w u
  rw [hfun]
  exact DifferentiableAt.neg ((h_an (Int.fract u) hf0).add
    (((differentiableAt_id.const_mul ((Real.pi : ℂ) * Complex.I)).cexp).mul
      (h_an (1 - Int.fract u) (by linarith))))

/-- Exact evaluation of the bilateral logarithmic series for integer `s ≥ 2` and real `u ∉ ℤ`. -/
theorem tsum_int_add_zpow_neg_mul_log_eq_bilateralHurwitzLog {s : ℤ} (hs : 2 ≤ s) {u : ℝ}
    (hu : ∀ m : ℤ, (m : ℝ) + u ≠ 0) :
    (∑' m : ℤ, (((m : ℝ) + u : ℝ) : ℂ) ^ (-s) * (Real.log |(m : ℝ) + u| : ℂ)) =
      bilateralHurwitzLog (s : ℂ) u := by
  have hmem := fract_mem_Ioo_of_forall_add_ne_zero hu
  rw [← (Equiv.subRight ⌊u⌋).tsum_eq]
  have hcongr : (fun m : ℤ ↦
        ((((Equiv.subRight ⌊u⌋ m : ℤ) : ℝ) + u : ℝ) : ℂ) ^ (-s) *
          (Real.log |((Equiv.subRight ⌊u⌋ m : ℤ) : ℝ) + u| : ℂ)) =
      fun m : ℤ ↦
        (((m : ℝ) + Int.fract u : ℝ) : ℂ) ^ (-s) * (Real.log |(m : ℝ) + Int.fract u| : ℂ) := by
    ext m
    have heq : ((Equiv.subRight ⌊u⌋ m : ℤ) : ℝ) + u = (m : ℝ) + Int.fract u := by
      simp only [Equiv.subRight_apply, Int.fract, Int.cast_sub]; ring
    rw [heq]
  rw [hcongr, HurwitzZeta.tsum_int_add_zpow_neg_mul_log_eq_neg_deriv hs hmem,
    bilateralHurwitzLog_def]

/-- Parity reflection and holomorphy of `bilateralHurwitzLog` at integer exponents `s ≠ 1` for real
shifts `u ∉ ℤ` (`s = 1` is a simple pole; see
`tendsto_sub_one_mul_bilateralHurwitzLog_half_nhdsNE_one`). -/
theorem bilateralHurwitzLog_intCast_neg {u : ℝ} (hu : ∀ m : ℤ, (m : ℝ) + u ≠ 0)
    {s : ℤ} (hs : s ≠ 1) :
    DifferentiableAt ℂ (fun w ↦ bilateralHurwitzLog w u) (s : ℂ) ∧
      bilateralHurwitzLog (s : ℂ) (-u) = (-1 : ℂ) ^ s * bilateralHurwitzLog (s : ℂ) u := by
  refine ⟨differentiableAt_bilateralHurwitzLog hu (by exact_mod_cast hs), ?_⟩
  obtain ⟨hf0, hf1⟩ := fract_mem_Ioo_of_forall_add_ne_zero hu
  have hfn : Int.fract (-u) = 1 - Int.fract u := by
    refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith, -⌊u⌋ - 1, ?_⟩
    push_cast [Int.fract]; ring
  rw [bilateralHurwitzLog_def, bilateralHurwitzLog_def, hfn,
    show 1 - (1 - Int.fract u) = Int.fract u by ring, exp_pi_mul_I_mul_intCast,
    mul_neg, mul_add, ← mul_assoc, ← sq, neg_one_zpow_sq, one_mul, add_comm]

/-- Nonvanishing of the simple-pole residue `-π i` at `s = 1`. -/
theorem neg_pi_mul_I_ne_zero : -(Real.pi : ℂ) * Complex.I ≠ 0 := by
  intro h
  exact neg_pi_mul_I_ne_neg_one_zpow_one_mul (by rw [h, mul_zero])

/-- **Simple-pole residue witness at `s = 1, u = 1 / 2`** for Lemma 2.1 Eq. (2.5):
`(w - 1) * bilateralHurwitzLog w (1 / 2) → -π i ≠ 0` as `w → 1` (`w ≠ 1`). -/
theorem tendsto_sub_one_mul_bilateralHurwitzLog_half_nhdsNE_one :
    Tendsto (fun w : ℂ ↦ (w - 1) * bilateralHurwitzLog w (1 / 2))
      (𝓝[≠] 1) (𝓝 (-(Real.pi : ℂ) * Complex.I)) := by
  obtain ⟨ha1, _⟩ := nat_add_ne_zero_of_int half_not_neg_int
  let f : ℂ → ℂ := fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 / 2) - (w - 1)⁻¹
  have hf_diff : DifferentiableOn ℂ f (Set.univ \ {1}) := fun w hw ↦
    ((HurwitzZeta.differentiableAt_complexHurwitzZeta ha1 hw.2).sub
      ((differentiableAt_id.sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw.2))).differentiableWithinAt
  have hf_o : (fun z ↦ f z - f 1) =o[𝓝[≠] 1] fun z ↦ (z - 1)⁻¹ := by
    rw [Asymptotics.isLittleO_iff_tendsto'
      (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw hinv ↦
        absurd (inv_eq_zero.mp hinv) (sub_ne_zero.mpr hw)))]
    have h1 := (HurwitzZeta.complexHurwitzZeta_residue_one ha1).sub_const (1 : ℂ)
    have h2 : Tendsto (fun w : ℂ ↦ (w - 1) * f 1) (𝓝[≠] 1) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ (w - 1) * f 1) :=
        (continuous_id'.sub continuous_const).mul continuous_const
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hsub := h1.sub h2
    rw [sub_self, sub_zero] at hsub
    refine hsub.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
    have hw0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
    dsimp only [f]; rw [div_inv_eq_mul]; field_simp [hw0]
  let H : ℂ → ℂ := Function.update f 1 (limUnder (𝓝[≠] 1) f)
  have hH_diff : DifferentiableOn ℂ H Set.univ :=
    Complex.differentiableOn_update_limUnder_of_isLittleO Filter.univ_mem hf_diff hf_o
  have hH'_cont : ContinuousAt (deriv H) 1 :=
    ((hH_diff.analyticOnNhd isOpen_univ).deriv 1 trivial).continuousAt
  have hderiv_eq : ∀ w : ℂ, w ≠ 1 →
      deriv (fun z ↦ HurwitzZeta.complexHurwitzZeta z (1 / 2)) w =
        deriv H w - ((w - 1) ^ 2)⁻¹ := fun w hw ↦ by
    have hev : H =ᶠ[𝓝 w] f :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun z hz ↦ Function.update_of_ne hz _ _
    have hinv : HasDerivAt (fun z : ℂ ↦ (z - 1)⁻¹) (-((w - 1) ^ 2)⁻¹) w := by
      have h := ((hasDerivAt_id w).sub_const (1 : ℂ)).inv (sub_ne_zero.mpr hw)
      dsimp only [id] at h; exact h.congr_deriv (by ring)
    have hζ := (HurwitzZeta.differentiableAt_complexHurwitzZeta ha1 hw).hasDerivAt
    have hf' : deriv H w = deriv (fun z ↦ HurwitzZeta.complexHurwitzZeta z (1 / 2)) w -
        (-((w - 1) ^ 2)⁻¹) := by
      rw [hev.deriv_eq]; exact (hζ.sub hinv).deriv
    linear_combination -hf'
  have hterm2 : Tendsto (fun w : ℂ ↦
      (w - 1) * (1 + Complex.exp ((Real.pi : ℂ) * Complex.I * w)) * deriv H w)
      (𝓝[≠] 1) (𝓝 0) := by
    have h1 : Tendsto (fun w : ℂ ↦ w - 1) (𝓝[≠] 1) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ w - 1) := continuous_id'.sub continuous_const
      simpa using (hc.tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun w : ℂ ↦ 1 + Complex.exp ((Real.pi : ℂ) * Complex.I * w))
        (𝓝[≠] 1) (𝓝 0) := by
      have hc : Continuous (fun w : ℂ ↦ 1 + Complex.exp ((Real.pi : ℂ) * Complex.I * w)) :=
        continuous_const.add ((continuous_id'.const_mul _).cexp)
      simpa [Complex.exp_pi_mul_I] using (hc.tendsto (1 : ℂ)).mono_left nhdsWithin_le_nhds
    have h3 : Tendsto (deriv H) (𝓝[≠] 1) (𝓝 (deriv H 1)) :=
      hH'_cont.tendsto.mono_left nhdsWithin_le_nhds
    simpa using (h1.mul h2).mul h3
  have hlim := tendsto_one_add_exp_div_sub_one.sub hterm2
  rw [sub_zero] at hlim
  refine hlim.congr' (eventually_nhdsWithin_iff.mpr (.of_forall fun w hw ↦ ?_))
  have hw0 : w - 1 ≠ 0 := sub_ne_zero.mpr hw
  dsimp only
  rw [bilateralHurwitzLog_of_mem_Ioo ⟨by norm_num, by norm_num⟩,
    show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
    show ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, hderiv_eq w hw]
  field_simp [hw0]; ring

private lemma log_lt_sqrt_of_pos_prelim {x : ℝ} (hx : 0 < x) : Real.log x < Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsq : Real.log x = 2 * (Real.log (Real.sqrt x / 2) + Real.log 2) := by
    rw [Real.log_div hsx.ne' two_ne_zero, sub_add_cancel, ← Real.log_rpow hsx,
      Real.rpow_two, Real.sq_sqrt hx.le]
  linarith [Real.log_le_sub_one_of_pos (half_pos hsx), Real.log_two_lt_d9]

private lemma inv_add_half_mul_sqrt_le_two_mul_sub_prelim (m : ℕ) :
    1 / (((m + 1 : ℕ) : ℝ) + 1 / 2) / Real.sqrt (((m + 1 : ℕ) : ℝ) + 1 / 2) ≤
      2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) := by
  set k : ℝ := ((m + 1 : ℕ) : ℝ)
  have hk : 1 ≤ k := by dsimp only [k]; norm_cast; omega
  have hk_pos : 0 < k := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  have hkh_pos : 0 < k + 1 / 2 := by linarith
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hk_pos
  have hsk1 : 0 < Real.sqrt (k + 1) := Real.sqrt_pos.mpr hk1_pos
  have hskh : 0 < Real.sqrt (k + 1 / 2) := Real.sqrt_pos.mpr hkh_pos
  have hprod : Real.sqrt k * Real.sqrt (k + 1) ≤ k + 1 / 2 := by
    rw [← Real.sqrt_mul hk_pos.le, ← Real.sqrt_sq hkh_pos.le]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hsum : Real.sqrt k + Real.sqrt (k + 1) ≤ 2 * Real.sqrt (k + 1 / 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt k + Real.sqrt (k + 1)),
      ← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt (k + 1 / 2))]
    refine Real.sqrt_le_sqrt ?_
    have h1 : (Real.sqrt k + Real.sqrt (k + 1)) ^ 2 =
        2 * k + 1 + 2 * (Real.sqrt k * Real.sqrt (k + 1)) := by
      calc (Real.sqrt k + Real.sqrt (k + 1)) ^ 2
          = Real.sqrt k ^ 2 + Real.sqrt (k + 1) ^ 2 + 2 * (Real.sqrt k * Real.sqrt (k + 1)) := by
            ring
        _ = 2 * k + 1 + 2 * (Real.sqrt k * Real.sqrt (k + 1)) := by
            rw [Real.sq_sqrt hk_pos.le, Real.sq_sqrt hk1_pos.le]; ring
    have h2 : (2 * Real.sqrt (k + 1 / 2)) ^ 2 = 4 * (k + 1 / 2) := by
      rw [mul_pow, Real.sq_sqrt hkh_pos.le]; ring
    linarith
  have hden : Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt k + Real.sqrt (k + 1)) ≤
      2 * (k + 1 / 2) * Real.sqrt (k + 1 / 2) := by
    calc Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt k + Real.sqrt (k + 1))
        ≤ (k + 1 / 2) * (2 * Real.sqrt (k + 1 / 2)) :=
          mul_le_mul hprod hsum (by positivity) hkh_pos.le
      _ = 2 * (k + 1 / 2) * Real.sqrt (k + 1 / 2) := by ring
  have hcast2 : ((m + 2 : ℕ) : ℝ) = k + 1 := by dsimp only [k]; push_cast; ring
  rw [hcast2]
  have hrhs : 2 * (1 / Real.sqrt k - 1 / Real.sqrt (k + 1)) =
      2 / (Real.sqrt k * Real.sqrt (k + 1) * (Real.sqrt k + Real.sqrt (k + 1))) := by
    have hne1 : Real.sqrt k ≠ 0 := hsk.ne'
    have hne2 : Real.sqrt (k + 1) ≠ 0 := hsk1.ne'
    have hne3 : Real.sqrt k + Real.sqrt (k + 1) ≠ 0 := (add_pos hsk hsk1).ne'
    have hdiff : (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt k + Real.sqrt (k + 1)) = 1 := by
      calc (Real.sqrt (k + 1) - Real.sqrt k) * (Real.sqrt k + Real.sqrt (k + 1))
          = Real.sqrt (k + 1) ^ 2 - Real.sqrt k ^ 2 := by ring
        _ = 1 := by rw [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt hk_pos.le]; ring
    field_simp [hne1, hne2, hne3]; rw [hdiff]
  rw [hrhs, div_div]
  have hlhs : 1 / ((k + 1 / 2) * Real.sqrt (k + 1 / 2)) =
      2 / (2 * (k + 1 / 2) * Real.sqrt (k + 1 / 2)) := by field_simp [hkh_pos.ne', hskh.ne']
  rw [hlhs]; exact div_le_div_of_nonneg_left zero_le_two (by positivity) hden

private lemma hasSum_two_mul_inv_sqrt_sub_prelim :
    HasSum (fun m : ℕ ↦ 2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)))
      2 := by
  have htele : ∀ N : ℕ, (∑ m ∈ Finset.range N,
      2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ))) =
      2 * (1 - 1 / Real.sqrt ((N + 1 : ℕ) : ℝ)) := by
    intro N; induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih, show N + 1 + 1 = N + 2 by omega]; ring
  have htend_sqrt : Tendsto (fun N : ℕ ↦ 1 / Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ Real.sqrt ((N + 1 : ℕ) : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact (tendsto_inv_atTop_zero.comp h1).congr fun _ ↦ (one_div _).symm
  have htend : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N,
      2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)))
      atTop (𝓝 2) := by
    simp_rw [htele]
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub htend_sqrt).const_mul 2
  exact hasSum_iff_tendsto_nat_of_nonneg (fun m ↦ by
    refine mul_nonneg zero_le_two (sub_nonneg.mpr ?_)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast (by omega : m + 1 ≤ m + 2)))) 2 |>.mpr htend

private lemma summable_real_nat_add_half_zpow_neg_two_mul_log_prelim :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(n : ℝ) + 1 / 2|) := by
  have hsumC := HurwitzZeta.summable_int_add_zpow_neg_mul_log (by norm_num : (2 : ℤ) ≤ 2) (1 / 2)
  have hsum : Summable (fun m : ℤ ↦ ((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2|) := by
    refine (Complex.hasSum_re hsumC.hasSum).summable.congr fun m ↦ ?_
    have hcast : ((((m : ℝ) + 1 / 2 : ℝ) : ℂ) ^ (-2 : ℤ) * (Real.log |(m : ℝ) + 1 / 2| : ℂ)) =
        ((((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2| : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.ofReal_re]
  exact (hsum.comp_injective Nat.cast_injective).congr fun n ↦ by simp

private lemma tsum_real_int_add_half_zpow_neg_two_mul_log_neg_prelim :
    (∑' m : ℤ, ((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2|) < 0 := by
  have hpos := summable_real_nat_add_half_zpow_neg_two_mul_log_prelim
  have hnat_neg : (∑' n : ℕ, ((n : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(n : ℝ) + 1 / 2|) < 0 := by
    rw [hpos.tsum_eq_zero_add]
    have h0 : (((0 : ℕ) : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |((0 : ℕ) : ℝ) + 1 / 2| =
        -4 * Real.log 2 := by
      rw [Nat.cast_zero, zero_add, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), one_div,
        Real.log_inv, zpow_neg, zpow_ofNat]; norm_num
    have htail_sum : Summable (fun m : ℕ ↦
        (((m + 1 : ℕ) : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |((m + 1 : ℕ) : ℝ) + 1 / 2|) :=
      (summable_nat_add_iff 1).mpr hpos
    have htail_le : (∑' m : ℕ,
        (((m + 1 : ℕ) : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |((m + 1 : ℕ) : ℝ) + 1 / 2|) ≤ 2 := by
      refine le_trans (htail_sum.tsum_le_tsum (fun m ↦ ?_)
        hasSum_two_mul_inv_sqrt_sub_prelim.summable) hasSum_two_mul_inv_sqrt_sub_prelim.tsum_eq.le
      set x : ℝ := ((m + 1 : ℕ) : ℝ) + 1 / 2
      have hx : 0 < x := by dsimp only [x]; positivity
      have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      rw [abs_of_pos hx, zpow_neg, zpow_ofNat]
      have h1 : x ^ 2 = x * (Real.sqrt x * Real.sqrt x) := by rw [Real.mul_self_sqrt hx.le, sq]
      calc (x ^ 2)⁻¹ * Real.log x
          ≤ (x ^ 2)⁻¹ * Real.sqrt x :=
            mul_le_mul_of_nonneg_left (log_lt_sqrt_of_pos_prelim hx).le (by positivity)
        _ = 1 / x / Real.sqrt x := by rw [h1]; field_simp [hx.ne', hsx.ne']
        _ ≤ 2 * (1 / Real.sqrt ((m + 1 : ℕ) : ℝ) - 1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) :=
            inv_add_half_mul_sqrt_le_two_mul_sub_prelim m
    rw [h0]; linarith [Real.log_two_gt_d9]
  let f : ℤ → ℝ := fun m ↦ ((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2|
  change (∑' m : ℤ, f m) < 0
  set S : ℝ := ∑' n : ℕ, ((n : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(n : ℝ) + 1 / 2|
  have h1 : HasSum (fun n : ℕ ↦ f n) S :=
    hpos.hasSum.congr_fun fun n ↦ by dsimp only [f]; rw [Int.cast_natCast]
  have h2 : HasSum (fun n : ℕ ↦ f (-((n : ℤ) + 1))) S := by
    refine hpos.hasSum.congr_fun fun n ↦ ?_
    dsimp only [f]
    have hsub : (((-((n : ℤ) + 1) : ℤ) : ℝ) + 1 / 2) = -((n : ℝ) + 1 / 2) := by push_cast; ring
    have hz : (-((n : ℝ) + 1 / 2)) ^ (-2 : ℤ) = ((n : ℝ) + 1 / 2) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        neg_sq]
    rw [hsub, abs_neg, hz]
  rw [(HasSum.of_nat_of_neg_add_one h1 h2).tsum_eq, ← two_mul]
  exact mul_neg_of_pos_of_neg zero_lt_two hnat_neg

/-- Counterexample witness at `a = 1 / 2, s = 2` confirming the leading minus sign in
`bilateralHurwitzLog`. -/
theorem tsum_int_add_half_zpow_neg_two_mul_log_ne_printed_rhs :
    (∑' m : ℤ, (((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-2 : ℤ) *
        (Real.log |(m : ℝ) + 1 / 2| : ℂ)) ≠
      deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 / 2 : ℂ)) 2 +
        Complex.exp ((Real.pi : ℂ) * Complex.I * 2) *
          deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 - (1 / 2 : ℂ))) 2 := by
  have hid := HurwitzZeta.tsum_int_add_zpow_neg_mul_log_eq_neg_deriv (s := 2) (by norm_num)
    (a := 1 / 2) ⟨by norm_num, by norm_num⟩
  have hcast1 : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
  have hcast2 : ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = 1 - (1 / 2 : ℂ) := by norm_num
  have hcasts : ((2 : ℤ) : ℂ) = (2 : ℂ) := by norm_num
  rw [hcast1, hcast2, hcasts] at hid
  intro heq
  rw [heq] at hid
  set R : ℂ := deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 / 2 : ℂ)) 2 +
    Complex.exp ((Real.pi : ℂ) * Complex.I * 2) *
      deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 - (1 / 2 : ℂ))) 2
  have hR0 : R = 0 := by linear_combination hid / 2
  have hlhs0 : (∑' m : ℤ, (((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-2 : ℤ) *
      (Real.log |(m : ℝ) + 1 / 2| : ℂ)) = 0 := heq.trans hR0
  have hre0 : ((∑' m : ℤ, (((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-2 : ℤ) *
      (Real.log |(m : ℝ) + 1 / 2| : ℂ))).re = 0 := by rw [hlhs0, zero_re]
  have hsumC := HurwitzZeta.summable_int_add_zpow_neg_mul_log (by norm_num : (2 : ℤ) ≤ 2) (1 / 2)
  have hre_eq : ((∑' m : ℤ, (((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-2 : ℤ) *
      (Real.log |(m : ℝ) + 1 / 2| : ℂ))).re =
      ∑' m : ℤ, ((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2| := by
    rw [← (Complex.hasSum_re hsumC.hasSum).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    have hcast : ((((m : ℝ) + (1 / 2 : ℝ) : ℝ) : ℂ) ^ (-2 : ℤ) *
        (Real.log |(m : ℝ) + 1 / 2| : ℂ)) =
        ((((m : ℝ) + 1 / 2) ^ (-2 : ℤ) * Real.log |(m : ℝ) + 1 / 2| : ℝ) : ℂ) := by norm_cast
    rw [hcast, Complex.ofReal_re]
  linarith [tsum_real_int_add_half_zpow_neg_two_mul_log_neg_prelim]

/-- **Non-real shift counterexample for Eq. (2.2)** at `a = 1 / 2 + I` (`Re(a) = 1 / 2 ∈ (0, 1)`)
and `s = 2`: even after restoring the global minus sign, the complex-logarithm branch
`Complex.log (m + a) = Real.log ‖m + a‖ + I * arg (m + a)` produces a strictly positive real
discrepancy against `∑' m : ℤ, (m + a) ^ (-2) * Real.log ‖m + a‖`. -/
theorem tsum_int_add_zpow_neg_two_mul_log_half_add_I_ne_neg_deriv :
    (∑' m : ℤ, ((m : ℂ) + (1 / 2 + Complex.I)) ^ (-2 : ℤ) *
        (Real.log ‖(m : ℂ) + (1 / 2 + Complex.I)‖ : ℂ)) ≠
      -(deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 / 2 + Complex.I)) 2 +
        Complex.exp ((Real.pi : ℂ) * Complex.I * 2) *
          deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 - (1 / 2 + Complex.I))) 2) := by
  set a : ℂ := 1 / 2 + Complex.I
  have ha_ne : ∀ n : ℕ, (n : ℂ) + a ≠ 0 := fun n h ↦ by
    have him : ((n : ℂ) + a).im = 0 := by rw [h, zero_im]
    simp [a] at him
  have h1a_ne : ∀ n : ℕ, (n : ℂ) + (1 - a) ≠ 0 := fun n h ↦ by
    have him : ((n : ℂ) + (1 - a)).im = 0 := by rw [h, zero_im]
    simp [a] at him
  have h1 := HurwitzZeta.hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re ha_ne
    (s := 2) (by norm_num)
  have h2 := HurwitzZeta.hasSum_neg_deriv_complexHurwitzZeta_of_one_lt_re h1a_ne
    (s := 2) (by norm_num)
  have hexp2 : Complex.exp ((Real.pi : ℂ) * Complex.I * 2) = 1 := by
    simpa using exp_pi_mul_I_mul_intCast 2
  have h_arg_sum : ∀ b : ℂ, b.re = 1 / 2 →
      Summable (fun n : ℕ ↦ ((n : ℂ) + b) ^ (-2 : ℤ) * ((((n : ℂ) + b).arg : ℝ) * Complex.I)) := by
    intro b hb
    have hdom : Summable (fun n : ℕ ↦ Real.pi * (((n : ℝ) + 1 / 2) ^ 2)⁻¹) := by
      have hp : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      refine (((summable_nat_add_iff 1).mpr hp).mul_left (4 * Real.pi)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun n ↦ ?_
      have hsq : (((n + 1 : ℕ) : ℝ) / 2) ^ 2 ≤ ((n : ℝ) + 1 / 2) ^ 2 := by
        refine sq_le_sq' ?_ ?_ <;> push_cast <;> linarith [Nat.cast_nonneg (α := ℝ) n]
      have hinv : (((n : ℝ) + 1 / 2) ^ 2)⁻¹ ≤ 4 * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have h1 := inv_anti₀ (by positivity : (0 : ℝ) < (((n + 1 : ℕ) : ℝ) / 2) ^ 2) hsq
        rw [div_pow, inv_div] at h1
        exact h1.trans_eq (by ring)
      nlinarith [Real.pi_pos]
    refine Summable.of_norm_bounded hdom fun n ↦ ?_
    rw [norm_mul, norm_zpow, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      zpow_neg, zpow_ofNat, mul_comm]
    refine mul_le_mul (Complex.abs_arg_le_pi _) ?_ (by positivity) Real.pi_pos.le
    have hre_pos : (0 : ℝ) < (n : ℝ) + 1 / 2 := by positivity
    have hre_le : (n : ℝ) + 1 / 2 ≤ ‖(n : ℂ) + b‖ := by
      have h := Complex.re_le_norm ((n : ℂ) + b)
      simpa [hb] using h
    exact inv_anti₀ (sq_pos_of_pos hre_pos)
      (sq_le_sq' (by linarith [norm_nonneg ((n : ℂ) + b)]) hre_le)
  let g₁ : ℕ → ℂ := fun n ↦ ((n : ℂ) + a) ^ (-2 : ℤ) * ((((n : ℂ) + a).arg : ℝ) * Complex.I)
  let g₂ : ℕ → ℂ := fun n ↦
    ((n : ℂ) + (1 - a)) ^ (-2 : ℤ) * ((((n : ℂ) + (1 - a)).arg : ℝ) * Complex.I)
  have hg₁ : Summable g₁ := h_arg_sum a (by simp [a])
  have hg₂ : Summable g₂ := h_arg_sum (1 - a) (by simp [a]; norm_num)
  have hcpow2 : ∀ z : ℂ, z ^ (-(2 : ℂ)) = z ^ (-2 : ℤ) := fun z ↦ by
    rw [show -(2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, cpow_intCast]
  have hlog_split : ∀ z : ℂ, Complex.log z = (Real.log ‖z‖ : ℂ) + (z.arg : ℝ) * Complex.I :=
    fun z ↦ by rw [← Complex.re_add_im (Complex.log z), Complex.log_re, Complex.log_im]
  have hsplit₁ : HasSum (fun n : ℕ ↦ ((n : ℂ) + a) ^ (-2 : ℤ) * (Real.log ‖(n : ℂ) + a‖ : ℂ))
      (-deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w a) 2 - ∑' n : ℕ, g₁ n) := by
    refine (h1.sub hg₁.hasSum).congr_fun fun n ↦ ?_
    dsimp only [g₁]; rw [hcpow2, hlog_split]; ring
  have hsplit₂ : HasSum (fun n : ℕ ↦
      ((-((n : ℤ) + 1) : ℤ) + a : ℂ) ^ (-2 : ℤ) *
        (Real.log ‖((-((n : ℤ) + 1) : ℤ) + a : ℂ)‖ : ℂ))
      (-deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 - a)) 2 - ∑' n : ℕ, g₂ n) := by
    refine (h2.sub hg₂.hasSum).congr_fun fun n ↦ ?_
    dsimp only [g₂]
    have hneg : (((-((n : ℤ) + 1) : ℤ) : ℂ) + a) = -((n : ℂ) + (1 - a)) := by push_cast; ring
    have hz : (-((n : ℂ) + (1 - a))) ^ (-2 : ℤ) = ((n : ℂ) + (1 - a)) ^ (-2 : ℤ) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast,
        neg_sq]
    rw [hneg, norm_neg, hz, hcpow2, hlog_split]; ring
  have hlhs_eq : (∑' m : ℤ, ((m : ℂ) + a) ^ (-2 : ℤ) * (Real.log ‖(m : ℂ) + a‖ : ℂ)) =
      -(deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w a) 2 +
        Complex.exp ((Real.pi : ℂ) * Complex.I * 2) *
          deriv (fun w ↦ HurwitzZeta.complexHurwitzZeta w (1 - a)) 2) -
        ∑' n : ℕ, (g₁ n + g₂ n) := by
    rw [(HasSum.of_nat_of_neg_add_one
      (hsplit₁.congr_fun fun n ↦ by simp) hsplit₂).tsum_eq,
      hexp2, one_mul, hg₁.tsum_add hg₂]; ring
  have hre_term : ∀ n : ℕ, 0 < (g₁ n + g₂ n).re := fun n ↦ by
    set x : ℝ := (n : ℝ) + 1 / 2
    have hx : 0 < x := by dsimp only [x]; positivity
    have hz1 : (n : ℂ) + a = (x : ℂ) + Complex.I := by dsimp only [a, x]; push_cast; ring
    have hz2 : (n : ℂ) + (1 - a) = starRingEnd ℂ ((x : ℂ) + Complex.I) := by
      dsimp only [a, x]; simp only [map_add, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have him_pos : 0 < ((x : ℂ) + Complex.I).im := by simp
    have harg_ne_pi : ((x : ℂ) + Complex.I).arg ≠ Real.pi := fun h ↦ by
      have := (Complex.arg_eq_pi_iff.mp h).2; linarith
    have harg_pos : 0 < ((x : ℂ) + Complex.I).arg := by
      by_contra hle
      push Not at hle
      have hsin_nonpos : Real.sin ((x : ℂ) + Complex.I).arg ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg _).le
      have hsin_pos : 0 < Real.sin ((x : ℂ) + Complex.I).arg := by
        rw [Complex.sin_arg]
        exact div_pos him_pos (norm_pos_iff.mpr (hz1 ▸ ha_ne n))
      linarith
    have harg_conj : (starRingEnd ℂ ((x : ℂ) + Complex.I)).arg = -((x : ℂ) + Complex.I).arg := by
      rw [Complex.arg_conj, ite_eq_right harg_ne_pi]
    have hsq_im : (((x : ℂ) + Complex.I) ^ (-2 : ℤ)).im = -(2 * x) / ((x ^ 2 + 1) ^ 2) := by
      rw [show (-2 : ℤ) = -(2 : ℕ) from rfl, zpow_neg, zpow_natCast, Complex.inv_im]
      have hsq : ((x : ℂ) + Complex.I) ^ 2 =
          ((x ^ 2 - 1 : ℝ) : ℂ) + ((2 * x : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; simp [Complex.I_sq]; ring
      have hnsq : Complex.normSq (((x : ℂ) + Complex.I) ^ 2) = (x ^ 2 + 1) ^ 2 := by
        rw [map_pow, Complex.normSq_apply]; simp; ring
      rw [hnsq, hsq]
      simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero]
    have hpow_conj : (starRingEnd ℂ ((x : ℂ) + Complex.I)) ^ (-2 : ℤ) =
        starRingEnd ℂ (((x : ℂ) + Complex.I) ^ (-2 : ℤ)) := by
      rw [map_zpow₀]
    dsimp only [g₁, g₂]
    rw [hz1, hz2, harg_conj, hpow_conj, Complex.add_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, mul_zero, mul_one,
      zero_sub, sub_zero, add_zero]
    rw [hsq_im]
    have hsimp : -(-(2 * x) / (x ^ 2 + 1) ^ 2 * ((x : ℂ) + Complex.I).arg) +
        -(-(-(2 * x) / (x ^ 2 + 1) ^ 2) * -((x : ℂ) + Complex.I).arg) =
        4 * x * ((x : ℂ) + Complex.I).arg / (x ^ 2 + 1) ^ 2 := by ring
    rw [hsimp]; positivity
  have hsum_pos : 0 < (∑' n : ℕ, (g₁ n + g₂ n)).re := by
    have hre_sum : Summable (fun n : ℕ ↦ (g₁ n + g₂ n).re) :=
      (Complex.hasSum_re (hg₁.add hg₂).hasSum).summable
    rw [← (Complex.hasSum_re (hg₁.add hg₂).hasSum).tsum_eq]
    exact hre_sum.tsum_pos (fun n ↦ (hre_term n).le) 0 (hre_term 0)
  intro heq
  have hzero : (∑' n : ℕ, (g₁ n + g₂ n)) = 0 := by
    have h := hlhs_eq.symm.trans heq
    linear_combination -h
  rw [hzero, zero_re] at hsum_pos
  exact lt_irrefl 0 hsum_pos

/-! ### 3. GCD-Twisted Dirichlet Series (Lemma 2.2 & Corollary 2.3) -/

/-- Logarithmic GCD Dirichlet series identity for `0 < d` and `1 < s.re`. -/
theorem tsum_pnat_log_gcd_div_cpow {d : ℕ} (hd : 0 < d) {s : ℂ} (hs : 1 < s.re) :
    (∑' c : ℕ+, (Real.log (Nat.gcd (c : ℕ) d) : ℂ) / ((c : ℕ) : ℂ) ^ s) =
      riemannZeta s *
        ∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ (-s) :=
  LSeries.tsum_log_gcd_div_cpow hd.ne' hs

/-- Power-twisted GCD Dirichlet series identity for `0 < d` and `1 < (s + k).re`. -/
theorem tsum_pnat_gcd_cpow_div_cpow {d : ℕ} (hd : 0 < d) {s k : ℂ} (hsk : 1 < (s + k).re) :
    (∑' c : ℕ+, ((Nat.gcd (c : ℕ) d : ℕ) : ℂ) ^ k / ((c : ℕ) : ℂ) ^ (s + k)) =
      riemannZeta (s + k) * LSeries.gcdEulerProduct d s k :=
  LSeries.tsum_gcd_cpow_div_cpow hd.ne' hsk

/-- Vanishing of `riemannZeta (s + k) * gcdEulerProduct d s k` at `s + k = -2 * m` (`0 < m`). -/
theorem gcdEulerProduct_mul_zeta_eq_zero_of_neg_even {m : ℕ} (hm : 0 < m) (d : ℕ) {s k : ℂ}
    (hsk : s + k = -(2 * (m : ℂ))) :
    riemannZeta (s + k) * LSeries.gcdEulerProduct d s k = 0 :=
  LSeries.riemannZeta_mul_gcdEulerProduct_neg_two_mul_nat hm.ne' d hsk

/-- Evaluation `riemannZeta (s + k) * gcdEulerProduct d s k = -d ^ k / 2` along `s + k = 0`
(`0 < d`). -/
theorem gcdEulerProduct_mul_zeta_of_add_eq_zero {d : ℕ} (hd : 0 < d) {s k : ℂ}
    (hsk : s + k = 0) :
    riemannZeta (s + k) * LSeries.gcdEulerProduct d s k = -((d : ℂ) ^ k) / 2 :=
  LSeries.riemannZeta_mul_gcdEulerProduct_of_add_eq_zero hd.ne' hsk

/-- First partial derivative of `LSeries.gcdDirichletSeries d t₁ t₂` at `t₂ = 0` away from
`r₁ = -1`. -/
theorem deriv_gcdDirichletSeries_fst_at_zero (d : ℕ) {r₁ : ℂ} (hr₁ : r₁ ≠ -1) :
    deriv (fun t₁ ↦ LSeries.gcdDirichletSeries d t₁ 0) r₁ = -deriv riemannZeta (-r₁) :=
  LSeries.deriv_gcdDirichletSeries_left_zero d hr₁

/-- Second partial derivative of `LSeries.gcdDirichletSeries d r₁ t₂` at `t₂ = 0` (`0 < d`). -/
theorem deriv_gcdDirichletSeries_snd_at_zero {d : ℕ} (hd : 0 < d) (r₁ : ℂ) :
    deriv (fun t₂ ↦ LSeries.gcdDirichletSeries d r₁ t₂) 0 =
      riemannZeta (-r₁) *
        ∑ l ∈ d.divisors, (ArithmeticFunction.vonMangoldt l : ℂ) * (l : ℂ) ^ r₁ :=
  LSeries.deriv_gcdDirichletSeries_right_zero hd.ne' r₁

/-! ### 4. Diophantine Sum Rewriting (Lemma 2.4) -/

private lemma div_gcd_pos_of_ne_zero (c : ℕ) {d : ℕ} (hd : d ≠ 0) :
    0 < ((d / Nat.gcd c d : ℕ) : ℤ) :=
  Nat.cast_pos.mpr
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.gcd_dvd_right c d))
      (Nat.gcd_pos_of_pos_right c (Nat.pos_of_ne_zero hd)))

/-- Canonical bijection between `DiophantinePair n c d` and
`{m : ℤ // diophantineB n c d m ≠ 0 ∧ diophantineA n c d m ≠ 0}` for `d ≠ 0` and
`(Nat.gcd c d : ℤ) ∣ n`. -/
def diophantinePairEquiv {n : ℤ} {c d : ℕ} (hd : d ≠ 0) (hgcd : (Nat.gcd c d : ℤ) ∣ n) :
    DiophantinePair n c d ≃ {m : ℤ // diophantineB n c d m ≠ 0 ∧ diophantineA n c d m ≠ 0} where
  toFun p :=
    let L : ℤ := ((d / Nat.gcd c d : ℕ) : ℤ)
    let m : ℤ := (p.b - minBStar n c d) / L
    ⟨m, by
      obtain ⟨k, hk⟩ :=
        (mem_diophantineCoset_iff_exists_add_mul hd hgcd).mp p.b_mem_diophantineCoset
      have hm_eq : m = k := by
        dsimp only [m]
        rw [show p.b - minBStar n c d = k * L by linear_combination hk,
          Int.mul_ediv_cancel _ (div_gcd_pos_of_ne_zero c hd).ne']
      have hb_eq : diophantineB n c d m = p.b := by rw [diophantineB_def, hm_eq]; exact hk.symm
      have ha_eq : diophantineA n c d m = p.a := by
        have h1 := diophantineA_mul_sub_diophantineB_mul hd hgcd m
        rw [hb_eq] at h1
        exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hd) (by linear_combination h1 - p.eq_n)
      exact ⟨hb_eq ▸ p.b_ne_zero, ha_eq ▸ p.a_ne_zero⟩⟩
  invFun m :=
    ⟨diophantineA n c d m.1, diophantineB n c d m.1, m.2.2, m.2.1,
      diophantineA_mul_sub_diophantineB_mul hd hgcd m.1⟩
  left_inv p := by
    apply DiophantinePair.ext_b hd; dsimp only
    obtain ⟨k, hk⟩ :=
      (mem_diophantineCoset_iff_exists_add_mul hd hgcd).mp p.b_mem_diophantineCoset
    have hm_eq : (p.b - minBStar n c d) / ((d / Nat.gcd c d : ℕ) : ℤ) = k := by
      rw [show p.b - minBStar n c d = k * ((d / Nat.gcd c d : ℕ) : ℤ) by linear_combination hk,
        Int.mul_ediv_cancel _ (div_gcd_pos_of_ne_zero c hd).ne']
    rw [diophantineB_def, hm_eq]; exact hk.symm
  right_inv m := by
    ext; dsimp only
    rw [diophantineB_def, add_sub_cancel_left,
      Int.mul_ediv_cancel _ (div_gcd_pos_of_ne_zero c hd).ne']

private def badFinsetB (n : ℤ) (d : ℕ) : Finset ℤ := if (d : ℤ) ∣ n then {0} else ∅

private def badZeroAIndex (n : ℤ) (c d : ℕ) : ℤ :=
  (-(n / (c : ℤ)) - minBStar n c d) / ((d / Nat.gcd c d : ℕ) : ℤ)

private def badFinsetA (n : ℤ) (c d : ℕ) : Finset ℤ :=
  if (c : ℤ) ∣ n then {badZeroAIndex n c d} else ∅

private lemma mem_badFinsetB_iff {n : ℤ} {c d : ℕ} (hd : d ≠ 0) (hgcd : (Nat.gcd c d : ℤ) ∣ n)
    (m : ℤ) :
    m ∈ badFinsetB n d ↔ diophantineB n c d m = 0 := by
  rw [badFinsetB, diophantineB_eq_zero_iff hd hgcd]
  by_cases hdn : (d : ℤ) ∣ n <;> simp [hdn]

private lemma badZeroAIndex_spec {n : ℤ} {c d : ℕ} (hd : d ≠ 0) (hcn : (c : ℤ) ∣ n) :
    diophantineB n c d (badZeroAIndex n c d) * (c : ℤ) = -n ∧
      diophantineA n c d (badZeroAIndex n c d) = 0 := by
  have hgcd : (Nat.gcd c d : ℤ) ∣ n :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left c d)) hcn
  have hmem : -(n / (c : ℤ)) ∈ diophantineCoset n c d :=
    mem_diophantineCoset_iff.mpr
      ⟨0, by rw [zero_mul, zero_sub, neg_mul, neg_neg, Int.ediv_mul_cancel hcn]⟩
  obtain ⟨k, hk⟩ := (mem_diophantineCoset_iff_exists_add_mul hd hgcd).mp hmem
  have hidx : badZeroAIndex n c d = k := by
    rw [badZeroAIndex, show -(n / (c : ℤ)) - minBStar n c d = k * ((d / Nat.gcd c d : ℕ) : ℤ) by
      linear_combination hk, Int.mul_ediv_cancel _ (div_gcd_pos_of_ne_zero c hd).ne']
  have hb : diophantineB n c d (badZeroAIndex n c d) * (c : ℤ) = -n := by
    rw [hidx, diophantineB_def, ← hk, neg_mul, Int.ediv_mul_cancel hcn]
  exact ⟨hb, (diophantineA_eq_zero_iff hd hgcd _).mpr hb⟩

private lemma mem_badFinsetA_iff {n : ℤ} {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (m : ℤ) :
    m ∈ badFinsetA n c d ↔ diophantineA n c d m = 0 := by
  rw [badFinsetA]
  by_cases hcn : (c : ℤ) ∣ n
  · rw [ite_eq_left hcn, Finset.mem_singleton]
    obtain ⟨m₀, hm₀, huniq⟩ := existsUnique_diophantineA_eq_zero hc hd hcn
    rw [huniq _ (badZeroAIndex_spec hd hcn).2]
    exact ⟨fun h ↦ h ▸ hm₀, fun h ↦ huniq m h⟩
  · rw [ite_eq_right hcn]
    simp only [Finset.notMem_empty, false_iff]
    intro ha0
    rw [diophantineA_eq_zero_iff hd hgcd] at ha0
    exact hcn (dvd_neg.mp ⟨diophantineB n c d m, by linear_combination -ha0⟩)

/-- Summability equivalence between `DiophantinePair n c d` and the full integer series along
`m ↦ f (diophantineB n c d m * c)` when `c ≠ 0`, `d ≠ 0`, and `(Nat.gcd c d : ℤ) ∣ n`. -/
theorem summable_diophantinePair_iff {n : ℤ} {c d : ℕ} (hc : c ≠ 0) (hd : d ≠ 0)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) (f : ℤ → ℂ) :
    Summable (fun p : DiophantinePair n c d ↦ f (p.b * (c : ℤ))) ↔
      Summable (fun m : ℤ ↦
        f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ))) := by
  let g : ℤ → ℂ := fun m ↦ f (diophantineB n c d m * (c : ℤ))
  have hfg : (fun m : ℤ ↦
        f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ))) = g :=
    funext fun m ↦ by simp only [g, diophantineB_def]
  rw [hfg, (diophantinePairEquiv hd hgcd).symm.summable_iff.symm]
  let S : Finset ℤ := badFinsetB n d ∪ badFinsetA n c d
  have hcompl : {m : ℤ | diophantineB n c d m ≠ 0 ∧ diophantineA n c d m ≠ 0} = (S : Set ℤ)ᶜ := by
    ext m
    simp only [S, Set.mem_ofPred_eq, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
      mem_badFinsetB_iff hd hgcd, mem_badFinsetA_iff hc hd hgcd]
    tauto
  change Summable (fun m : {m : ℤ // m ∈ {m : ℤ | diophantineB n c d m ≠ 0 ∧
    diophantineA n c d m ≠ 0}} ↦ g m.1) ↔ Summable g
  rw [hcompl]
  exact ⟨fun h ↦ (Set.Finite.summable_compl_iff S.finite_toSet).mp h, fun h ↦ h.subtype _⟩

/-- Exact Diophantine sum decomposition (`\mathcal{T}_n(c, d)`): for `n ≠ 0`, `0 < c`, `0 < d`,
`(Nat.gcd c d : ℤ) ∣ n`, and summable coset series,
`diophantineSum n c d f` equals the full `ℤ`-series minus `dvdDelta c n * f (-n)` minus
`dvdDelta d n * f 0`. -/
theorem diophantineSum_eq {n : ℤ} (hn : n ≠ 0) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) {f : ℤ → ℂ}
    (hf : Summable (fun m : ℤ ↦
      f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ)))) :
    diophantineSum n c d f =
      (∑' m : ℤ, f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ))) -
        dvdDelta c n * f (-n) - dvdDelta d n * f 0 := by
  let g : ℤ → ℂ := fun m ↦ f (diophantineB n c d m * (c : ℤ))
  have hfg : (fun m : ℤ ↦
        f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ))) = g :=
    funext fun m ↦ by simp only [g, diophantineB_def]
  have hg : Summable g := hfg ▸ hf
  let S : Finset ℤ := badFinsetB n d ∪ badFinsetA n c d
  have hdisj : Disjoint (badFinsetB n d) (badFinsetA n c d) := by
    rw [Finset.disjoint_left]; intro m hmB hmA
    have hb0 := (mem_badFinsetB_iff hd.ne' hgcd m).mp hmB
    have ha0 := (mem_badFinsetA_iff hc.ne' hd.ne' hgcd m).mp hmA
    rw [diophantineA_eq_zero_iff hd.ne' hgcd, hb0, zero_mul] at ha0
    exact hn (neg_eq_zero.mp ha0.symm)
  have hsumB : ∑ m ∈ badFinsetB n d, g m = dvdDelta d n * f 0 := by
    rw [badFinsetB, dvdDelta_def]; split_ifs with hdn
    · rw [Finset.sum_singleton, one_mul]; dsimp only [g]
      rw [(diophantineB_eq_zero_iff hd.ne' hgcd 0).mpr ⟨hdn, rfl⟩, zero_mul]
    · simp
  have hsumA : ∑ m ∈ badFinsetA n c d, g m = dvdDelta c n * f (-n) := by
    rw [badFinsetA, dvdDelta_def]; split_ifs with hcn
    · rw [Finset.sum_singleton, one_mul]; dsimp only [g]
      rw [(badZeroAIndex_spec hd.ne' hcn).1]
    · simp
  let hbij : {m : ℤ // diophantineB n c d m ≠ 0 ∧ diophantineA n c d m ≠ 0} ≃
      ↑((S : Set ℤ)ᶜ) :=
    Equiv.subtypeEquivRight fun m ↦ by
      simp only [S, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_union,
        mem_badFinsetB_iff hd.ne' hgcd, mem_badFinsetA_iff hc.ne' hd.ne' hgcd]
      tauto
  have htsum_eq : diophantineSum n c d f = ∑' m : ↑((S : Set ℤ)ᶜ), g m.1 := by
    rw [diophantineSum_def, ← (diophantinePairEquiv hd.ne' hgcd).symm.tsum_eq, ← hbij.tsum_eq]
    exact tsum_congr fun _ ↦ rfl
  have hsplit := hg.sum_add_tsum_compl (s := S)
  rw [Finset.sum_union hdisj, hsumB, hsumA, ← htsum_eq, ← hfg] at hsplit
  linear_combination hsplit

/-- Unified `ite` form of `diophantineSum_eq` covering both `(Nat.gcd c d : ℤ) ∣ n` and
`¬ ((Nat.gcd c d : ℤ) ∣ n)`. -/
theorem diophantineSum_eq_ite {n : ℤ} (hn : n ≠ 0) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    {f : ℤ → ℂ}
    (hf : (Nat.gcd c d : ℤ) ∣ n →
      Summable (fun m : ℤ ↦
        f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ)))) :
    diophantineSum n c d f =
      if (Nat.gcd c d : ℤ) ∣ n then
        (∑' m : ℤ, f ((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ))) -
          dvdDelta c n * f (-n) - dvdDelta d n * f 0
      else 0 := by
  split_ifs with hgcd
  · exact diophantineSum_eq hn hc hd hgcd (hf hgcd)
  · exact diophantineSum_of_not_dvd hgcd f

/-- Real-profile form of `diophantineSum_eq` in terms of `shiftU n c d` and `scaleV c d` for
`g : ℝ → ℂ`. -/
theorem diophantineSum_comp_cast_eq {n : ℤ} (hn : n ≠ 0) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    (hgcd : (Nat.gcd c d : ℤ) ∣ n) {g : ℝ → ℂ}
    (hg : Summable (fun m : ℤ ↦ g (((m : ℝ) + shiftU n c d) * scaleV c d))) :
    diophantineSum n c d (fun k : ℤ ↦ g (k : ℝ)) =
      (∑' m : ℤ, g (((m : ℝ) + shiftU n c d) * scaleV c d)) -
        dvdDelta c n * g (-(n : ℝ)) - dvdDelta d n * g 0 := by
  have hcongr : (fun m : ℤ ↦
        g ((((minBStar n c d + m * ((d / Nat.gcd c d : ℕ) : ℤ)) * (c : ℤ) : ℤ) : ℝ))) =
      fun m : ℤ ↦ g (((m : ℝ) + shiftU n c d) * scaleV c d) :=
    funext fun m ↦ by rw [add_shiftU_mul_scaleV]
  rw [diophantineSum_eq hn hc hd hgcd (hcongr ▸ hg), hcongr, Int.cast_neg, Int.cast_zero]

/-- Unified `ite` real-profile form of `diophantineSum` in terms of `shiftU n c d` and
`scaleV c d`. -/
theorem diophantineSum_comp_cast_eq_ite {n : ℤ} (hn : n ≠ 0) {c d : ℕ} (hc : 0 < c) (hd : 0 < d)
    {g : ℝ → ℂ}
    (hg : (Nat.gcd c d : ℤ) ∣ n →
      Summable (fun m : ℤ ↦ g (((m : ℝ) + shiftU n c d) * scaleV c d))) :
    diophantineSum n c d (fun k : ℤ ↦ g (k : ℝ)) =
      if (Nat.gcd c d : ℤ) ∣ n then
        (∑' m : ℤ, g (((m : ℝ) + shiftU n c d) * scaleV c d)) -
          dvdDelta c n * g (-(n : ℝ)) - dvdDelta d n * g 0
      else 0 := by
  split_ifs with hgcd
  · exact diophantineSum_comp_cast_eq hn hc hd hgcd (hg hgcd)
  · exact diophantineSum_of_not_dvd hgcd (fun k : ℤ ↦ g (k : ℝ))

end Papers.arxiv_2307_03144
