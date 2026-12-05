module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Laneve, "Quantum Signal Processing,
   Phase Extraction, and Proportional Sampling", arXiv:2303.11077,
   https://arxiv.org/abs/2303.11077. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11077.Fourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jackson's Theorem on Uniform Convergence of Fourier Series

This module proves **Theorem 6** (`jackson_fourier_rate`,
`main.tex:446-453`, citing Jackson 1930, Corollary 3, p. 22) unconditionally under standard Lean
axioms: for every `p : ℕ`, there is an explicit constant `jacksonConst p > 0` depending only on
`p` such that every `2π`-periodic `C^p` function `f : ℝ → ℝ` with `K`-Lipschitz `p`-th derivative
satisfies `‖fourierPartialSum f d x - f x‖ ≤ K * (jacksonConst p * Real.log d / d ^ (p + 1))`
for all `d ≥ 2` and all `x : ℝ`.

The proof proceeds via:
1. Real trigonometric polynomials `IsRealTrigPoly d f` and term-by-term integration;
2. The squared Fejér (Jackson) kernel `fejerKernelReal m t ^ 2`, giving the base case `p = 0`;
3. Induction on `p` by approximating `deriv f`, subtracting its mean, integrating, and applying
   the `p = 0` bound;
4. Combining best trigonometric approximation with `lebesgue_constant_bound` from `Fourier.lean`.
-/

public section

namespace Papers.arxiv_2303_11077

open scoped Real
open MeasureTheory LaurentPolynomial

/-! ## Section 1: Real Trigonometric Polynomials -/

/-- A real function `f : ℝ → ℝ` is a real trigonometric polynomial of degree `≤ d` if
`(f x : ℂ) = ∑_{k=-d}^d c_k e^{i k x}` for some coefficients `c : ℤ → ℂ`. -/
@[expose] def IsRealTrigPoly (d : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c : ℤ → ℂ, ∀ x : ℝ,
    (f x : ℂ) = ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      c k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))

private lemma IsRealTrigPoly.continuous {d : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly d f) :
    Continuous f := by
  rcases hf with ⟨c, hc⟩
  have hre : f = fun x : ℝ ↦
      (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        c k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))).re := by
    ext x; rw [← hc x]; rfl
  rw [hre]
  fun_prop

private lemma IsRealTrigPoly.periodic {d : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly d f) :
    Function.Periodic f (2 * Real.pi) := by
  rcases hf with ⟨c, hc⟩
  intro x
  apply Complex.ofReal_injective
  rw [hc, hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hp := periodic_exp_int_I k x
  dsimp only at hp
  rw [hp]

private lemma IsRealTrigPoly.add {d : ℕ} {f g : ℝ → ℝ}
    (hf : IsRealTrigPoly d f) (hg : IsRealTrigPoly d g) :
    IsRealTrigPoly d (fun x ↦ f x + g x) := by
  rcases hf with ⟨cf, hcf⟩
  rcases hg with ⟨cg, hcg⟩
  refine ⟨fun k ↦ cf k + cg k, fun x ↦ ?_⟩
  simp only [Complex.ofReal_add, hcf x, hcg x, ← Finset.sum_add_distrib, add_mul]

private lemma IsRealTrigPoly.sub_const {d : ℕ} {f : ℝ → ℝ} (hf : IsRealTrigPoly d f) (a : ℝ) :
    IsRealTrigPoly d (fun x ↦ f x - a) := by
  rcases hf with ⟨cf, hcf⟩
  refine ⟨fun k ↦ if k = 0 then cf 0 - (a : ℂ) else cf k, fun x ↦ ?_⟩
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by simp
  simp only [Complex.ofReal_sub, hcf x]
  have hsum : ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
      (if k = 0 then cf 0 - (a : ℂ) else cf k) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) =
      (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        cf k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) - (a : ℂ) := by
    rw [← Finset.add_sum_erase _ _ h0, ← Finset.add_sum_erase _ _ h0]
    simp only [↓reduceIte, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
    have heq : ∑ k ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
        (if k = 0 then cf 0 - (a : ℂ) else cf k) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) =
        ∑ k ∈ (Finset.Icc (-(d : ℤ)) (d : ℤ)).erase 0,
          cf k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      simp [hne]
    rw [heq]; ring
  exact hsum.symm

private lemma IsRealTrigPoly.fourierPartialSum_eq {d : ℕ} {f : ℝ → ℝ}
    (hf : IsRealTrigPoly d f) (x : ℝ) :
    fourierPartialSum f d x = (f x : ℂ) := by
  rcases hf with ⟨c, hc⟩
  have hcoeff : ∀ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), realFourierCoeff f k = c k := by
    intro k hk
    rw [realFourierCoeff_eq_integral]
    have hcongr : ∀ t : ℝ,
        Complex.exp (-(k : ℂ) * Complex.I * (t : ℂ)) * (f t : ℂ) =
        ∑ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          c j * Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
      intro t
      rw [hc t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have he : ((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ) =
          (-(k : ℂ) * Complex.I * (t : ℂ)) + ((j : ℂ) * Complex.I * (t : ℂ)) := by
        push_cast; ring
      rw [he, Complex.exp_add]; ring
    rw [intervalIntegral.integral_congr fun t _ ↦ hcongr t, intervalIntegral_finset_sum]
    · have hterm : ∀ j ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          (∫ t in (-Real.pi)..Real.pi,
            c j * Complex.exp (((j - k : ℤ) : ℂ) * Complex.I * (t : ℂ))) =
          if j = k then c j * (2 * Real.pi : ℂ) else 0 := by
        intro j _
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        by_cases hjk : j = k
        · simp [hjk]
        · have hsub : j - k ≠ 0 := sub_ne_zero.mpr hjk
          simp [hjk, hsub]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp only [hk, ↓reduceIte]
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      push_cast at h2pi ⊢
      field_simp [h2pi]
    · intro j _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [fourierPartialSum_eq_sum, hc x]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hcoeff k hk]

private lemma IsRealTrigPoly.exists_antideriv {d : ℕ} {P : ℝ → ℝ}
    (hP : IsRealTrigPoly d P) (hint : ∫ t in (-Real.pi)..Real.pi, P t = 0) :
    ∃ R : ℝ → ℝ, IsRealTrigPoly d R ∧ ∀ x : ℝ, HasDerivAt R (P x) x := by
  rcases hP with ⟨c, hc⟩
  have hc0 : c 0 = 0 := by
    have h0 : (∫ t in (-Real.pi)..Real.pi, (P t : ℂ)) = 0 := by
      rw [intervalIntegral.integral_ofReal, hint, Complex.ofReal_zero]
    have hsum : (∫ t in (-Real.pi)..Real.pi, (P t : ℂ)) = c 0 * (2 * Real.pi : ℂ) := by
      rw [intervalIntegral.integral_congr fun t _ ↦ hc t, intervalIntegral_finset_sum]
      · have hterm : ∀ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            (∫ t in (-Real.pi)..Real.pi,
              c k * Complex.exp ((k : ℂ) * Complex.I * (t : ℂ))) =
            if k = 0 then c 0 * (2 * Real.pi : ℂ) else 0 := by
          intro k _
          rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
          split_ifs with hk
          · subst hk; rfl
          · simp
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        have h0mem : (0 : ℤ) ∈ Finset.Icc (-(d : ℤ)) (d : ℤ) := by simp
        simp [h0mem]
      · intro k _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [hsum] at h0
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact_mod_cast this.ne'
    exact (mul_eq_zero.mp h0).resolve_right h2pi
  let a : ℤ → ℂ := fun k ↦ if k = 0 then 0 else c k / ((k : ℂ) * Complex.I)
  let G : ℝ → ℂ := fun x ↦ ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
    a k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))
  let R : ℝ → ℝ := fun x ↦ (G x).re
  refine ⟨R, ?_, ?_⟩
  · refine ⟨fun k ↦ (a k + starRingEnd ℂ (a (-k))) / 2, fun x ↦ ?_⟩
    have hre : ((G x).re : ℂ) = (G x + starRingEnd ℂ (G x)) / 2 := by
      rw [Complex.add_conj]; push_cast; ring
    change ((G x).re : ℂ) = _
    rw [hre]
    have hconj : starRingEnd ℂ (G x) = ∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
        starRingEnd ℂ (a (-k)) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) := by
      simp only [G, map_sum, map_mul]
      refine Finset.sum_bij (fun k _ ↦ -k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ _ k₂ _ h; omega
      · intro k hk; refine ⟨-k, ?_, by omega⟩; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k _
        rw [neg_neg]
        congr 1
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_intCast]
        push_cast; ring
    rw [hconj, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · intro x
    have hG : HasDerivAt G (P x : ℂ) x := by
      have hsum : HasDerivAt G
          (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
            a k * ((k : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) x := by
        refine HasDerivAt.fun_sum fun k _ ↦ ?_
        have h1 : HasDerivAt (fun y : ℝ ↦ (k : ℂ) * Complex.I * (y : ℂ))
            ((k : ℂ) * Complex.I) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul ((k : ℂ) * Complex.I)
        have h2 : HasDerivAt (fun y : ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (y : ℂ)))
            (Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) * ((k : ℂ) * Complex.I)) x :=
          (Complex.hasDerivAt_exp _).comp x h1
        have h3 := h2.const_mul (a k)
        convert h3 using 1
        ring
      have heq : (∑ k ∈ Finset.Icc (-(d : ℤ)) (d : ℤ),
          a k * ((k : ℂ) * Complex.I) * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) =
          (P x : ℂ) := by
        rw [hc x]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = 0
        · subst hk; simp [a, hc0]
        · have hki : (k : ℂ) * Complex.I ≠ 0 :=
            mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
          simp [a, hk, div_mul_cancel₀ _ hki]
      rwa [heq] at hsum
    have hre_deriv : HasDerivAt (fun y : ℝ ↦ (G y).re) ((P x : ℂ)).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hG
    simpa [R] using hre_deriv

/-! ## Section 2: Squared Fejér (Jackson) Kernel and Base Case `p = 0` -/

/-- The real Fejér kernel `K_m(t) = m⁻¹ ‖∑_{j=0}^{m-1} e^{i j t}‖²` on `ℝ`. -/
noncomputable def fejerKernelReal (m : ℕ) (t : ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2

private lemma fejerKernelReal_nonneg (m : ℕ) (t : ℝ) : 0 ≤ fejerKernelReal m t := by
  unfold fejerKernelReal; positivity

private lemma continuous_fejerKernelReal (m : ℕ) : Continuous (fejerKernelReal m) := by
  unfold fejerKernelReal; fun_prop

private lemma periodic_fejerKernelReal (m : ℕ) :
    Function.Periodic (fejerKernelReal m) (2 * Real.pi) := by
  intro t
  unfold fejerKernelReal
  have hsum : ∑ j ∈ Finset.range m,
      Complex.exp ((j : ℂ) * Complex.I * ((t + 2 * Real.pi : ℝ) : ℂ)) =
      ∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hp := periodic_exp_int_I (j : ℤ) t
    dsimp only at hp
    simpa only [Int.cast_natCast] using hp
  rw [hsum]

private lemma fejerKernelReal_neg (m : ℕ) (t : ℝ) :
    fejerKernelReal m (-t) = fejerKernelReal m t := by
  unfold fejerKernelReal
  congr 2
  have hconj : ∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * ((-t : ℝ) : ℂ)) =
      starRingEnd ℂ (∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast; ring
  rw [hconj, RCLike.norm_conj]

private lemma fejerKernelReal_le_m {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    fejerKernelReal m t ≤ (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  unfold fejerKernelReal
  have hnorm : ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ≤ (m : ℝ) := by
    calc
      ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖
        ≤ ∑ j ∈ Finset.range m, ‖Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _j ∈ Finset.range m, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have he : (j : ℂ) * Complex.I * (t : ℂ) = (((j : ℝ) * t : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          rw [he, Complex.norm_exp_ofReal_mul_I]
      _ = m := by simp
  have hsq : ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2 ≤
      (m : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ)))]
  calc
    (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2
      ≤ (m : ℝ)⁻¹ * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m := by field_simp [hm_pos.ne']

private lemma fejerKernelReal_le_pi_sq_div {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < t) (htpi : t ≤ Real.pi) :
    fejerKernelReal m t ≤ Real.pi ^ 2 / ((m : ℝ) * t ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set z : ℂ := Complex.exp (Complex.I * (t : ℂ))
  have hsum_eq : ∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ)) =
      ∑ j ∈ Finset.range m, z ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  have hgeom : (∑ j ∈ Finset.range m, z ^ j) * (z - 1) = z ^ m - 1 := geom_sum_mul z m
  have hzm_le : ‖z ^ m - 1‖ ≤ 2 := by
    have hz : ‖z‖ = 1 := by
      have : Complex.I * (t : ℂ) = (t : ℂ) * Complex.I := mul_comm _ _
      rw [show z = Complex.exp ((t : ℂ) * Complex.I) by rw [← this],
        Complex.norm_exp_ofReal_mul_I]
    calc
      ‖z ^ m - 1‖ ≤ ‖z ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖z‖ ^ m + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [hz, one_pow]; norm_num
  have hz_sub_lb : 2 * t / Real.pi ≤ ‖z - 1‖ := by
    have hfact : z - 1 = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
        (2 * Complex.I * (Real.sin (t / 2) : ℂ)) := by
      have h1 : z = Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        change Complex.exp (Complex.I * (t : ℂ)) = _
        congr 1; push_cast; ring
      have hsin : (2 * Complex.I * (Real.sin (t / 2) : ℂ)) =
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) -
          Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) := by
        rw [Complex.ofReal_sin, Complex.sin]
        have e1 : (((t / 2 : ℝ) : ℂ) * Complex.I) = Complex.I * ((t / 2 : ℝ) : ℂ) := mul_comm _ _
        have e2 : -((t / 2 : ℝ) : ℂ) * Complex.I = -(Complex.I * ((t / 2 : ℝ) : ℂ)) := by ring
        rw [e1, e2]
        have hi : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
        field_simp [hi]
        have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
        linear_combination (Complex.exp (-(Complex.I * ((t / 2 : ℝ) : ℂ))) -
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) * hI2
      rw [hsin, mul_sub, ← h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hfact, norm_mul]
    have hn1 : ‖Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))‖ = 1 := by
      have : Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I := mul_comm _ _
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hn2 : ‖(2 : ℂ) * Complex.I * (Real.sin (t / 2) : ℂ)‖ = 2 * |Real.sin (t / 2)| := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hn1, one_mul, hn2]
    have hsin_lb : t / Real.pi ≤ Real.sin (t / 2) := by
      have h := Real.mul_le_sin (x := t / 2) (by linarith) (by linarith)
      have hc : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp [hpi_pos.ne']
      linarith
    have hsin_nn : 0 ≤ Real.sin (t / 2) := le_trans (by positivity) hsin_lb
    rw [abs_of_nonneg hsin_nn]
    have h2 : 2 * t / Real.pi = 2 * (t / Real.pi) := by ring
    linarith
  have hS_le : ‖∑ j ∈ Finset.range m, z ^ j‖ ≤ Real.pi / t := by
    have hmul : ‖∑ j ∈ Finset.range m, z ^ j‖ * (2 * t / Real.pi) ≤ 2 := by
      calc
        ‖∑ j ∈ Finset.range m, z ^ j‖ * (2 * t / Real.pi)
          ≤ ‖∑ j ∈ Finset.range m, z ^ j‖ * ‖z - 1‖ :=
            mul_le_mul_of_nonneg_left hz_sub_lb (norm_nonneg _)
        _ = ‖(∑ j ∈ Finset.range m, z ^ j) * (z - 1)‖ := (norm_mul _ _).symm
        _ = ‖z ^ m - 1‖ := by rw [hgeom]
        _ ≤ 2 := hzm_le
    rw [le_div_iff₀ ht0]
    have h2 := mul_le_mul_of_nonneg_right hmul hpi_pos.le
    have h3 : ‖∑ j ∈ Finset.range m, z ^ j‖ * (2 * t / Real.pi) * Real.pi =
        2 * (‖∑ j ∈ Finset.range m, z ^ j‖ * t) := by field_simp [hpi_pos.ne']
    linarith
  unfold fejerKernelReal
  rw [hsum_eq]
  have hsq : ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2 ≤ (Real.pi / t) ^ 2 := by
    nlinarith [norm_nonneg (∑ j ∈ Finset.range m, z ^ j)]
  calc
    (m : ℝ)⁻¹ * ‖∑ j ∈ Finset.range m, z ^ j‖ ^ 2
      ≤ (m : ℝ)⁻¹ * (Real.pi / t) ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = Real.pi ^ 2 / ((m : ℝ) * t ^ 2) := by ring

private lemma fejerKernelReal_sq_integral_lower {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / 96 ≤ (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, fejerKernelReal m t ^ 2 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  set b : ℝ := Real.pi / (3 * (m : ℝ))
  have hb_pos : 0 < b := by positivity
  have hb_le_pi : b ≤ Real.pi := by
    have h1 : (1 : ℝ) ≤ 3 * (m : ℝ) := by
      have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    exact div_le_self hpi_pos.le h1
  have hlb : ∀ t ∈ Set.Icc (0 : ℝ) b, (m : ℝ) ^ 2 / 16 ≤ fejerKernelReal m t ^ 2 := by
    intro t ht
    have hcos_lb : ∀ j ∈ Finset.range m, (1 / 2 : ℝ) ≤ Real.cos ((j : ℝ) * t) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hj_le : (j : ℝ) ≤ m := by exact_mod_cast hj.le
      have hjt_nn : 0 ≤ (j : ℝ) * t := mul_nonneg (Nat.cast_nonneg j) ht.1
      have hjt_le : (j : ℝ) * t ≤ Real.pi / 3 := by
        calc
          (j : ℝ) * t ≤ (m : ℝ) * b := mul_le_mul hj_le ht.2 ht.1 hm_pos.le
          _ = Real.pi / 3 := by
              change (m : ℝ) * (Real.pi / (3 * (m : ℝ))) = Real.pi / 3
              field_simp [hm_pos.ne']
      rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨hjt_nn, by linarith⟩ ⟨by linarith, by linarith⟩ hjt_le
    have hre_ge : (m : ℝ) / 2 ≤
        (∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))).re := by
      rw [Complex.re_sum]
      calc
        (m : ℝ) / 2 = ∑ _j ∈ Finset.range m, (1 / 2 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ ∑ j ∈ Finset.range m, Real.cos ((j : ℝ) * t) := Finset.sum_le_sum hcos_lb
        _ = ∑ j ∈ Finset.range m, (Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))).re := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have he : (j : ℂ) * Complex.I * (t : ℂ) = (((j : ℝ) * t : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [he, Complex.exp_ofReal_mul_I_re]
    have hnorm_ge : (m : ℝ) / 2 ≤
        ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ :=
      le_trans hre_ge (Complex.re_le_norm _)
    have hK_ge : (m : ℝ) / 4 ≤ fejerKernelReal m t := by
      unfold fejerKernelReal
      have hsq : ((m : ℝ) / 2) ^ 2 ≤
          ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2 := by
        nlinarith
      calc
        (m : ℝ) / 4 = (m : ℝ)⁻¹ * ((m : ℝ) / 2) ^ 2 := by field_simp [hm_pos.ne']; ring
        _ ≤ (m : ℝ)⁻¹ *
            ‖∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
    nlinarith
  have hcont_sq : Continuous (fun t ↦ fejerKernelReal m t ^ 2) :=
    (continuous_fejerKernelReal m).pow 2
  have hint_sub : ∫ t in (0 : ℝ)..b, fejerKernelReal m t ^ 2 ≤
      ∫ t in (-Real.pi)..Real.pi, fejerKernelReal m t ^ 2 := by
    have h1 : (∫ t in (-Real.pi)..(0 : ℝ), fejerKernelReal m t ^ 2) +
        (∫ t in (0 : ℝ)..b, fejerKernelReal m t ^ 2) +
        (∫ t in b..Real.pi, fejerKernelReal m t ^ 2) =
        ∫ t in (-Real.pi)..Real.pi, fejerKernelReal m t ^ 2 := by
      rw [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _),
        intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont_sq.intervalIntegrable _ _) (hcont_sq.intervalIntegrable _ _)]
    have hnn1 : 0 ≤ ∫ t in (-Real.pi)..(0 : ℝ), fejerKernelReal m t ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
    have hnn2 : 0 ≤ ∫ t in b..Real.pi, fejerKernelReal m t ^ 2 :=
      intervalIntegral.integral_nonneg hb_le_pi fun _ _ ↦ sq_nonneg _
    linarith
  have hint_lb : b * ((m : ℝ) ^ 2 / 16) ≤ ∫ t in (0 : ℝ)..b, fejerKernelReal m t ^ 2 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) hb_pos.le intervalIntegrable_const
      (hcont_sq.intervalIntegrable _ _) hlb
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  have hfinal : (m : ℝ) / 96 = (2 * Real.pi)⁻¹ * (b * ((m : ℝ) ^ 2 / 16)) := by
    change (m : ℝ) / 96 = (2 * Real.pi)⁻¹ * ((Real.pi / (3 * (m : ℝ))) * ((m : ℝ) ^ 2 / 16))
    field_simp [hpi_pos.ne', hm_pos.ne']
    ring
  rw [hfinal]
  exact mul_le_mul_of_nonneg_left (le_trans hint_lb hint_sub) (by positivity)

private lemma fejerKernelReal_sq_moment_upper {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2 ≤ 35 := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hinv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hinv_le_pi : (m : ℝ)⁻¹ ≤ Real.pi := by
    have h1 : (m : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hm_ge1
    linarith [Real.two_le_pi]
  have hcont_f : Continuous (fun t : ℝ ↦ |t| * fejerKernelReal m t ^ 2) :=
    continuous_abs.mul ((continuous_fejerKernelReal m).pow 2)
  have heven : ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2 =
      2 * ∫ t in (0 : ℝ)..Real.pi, t * fejerKernelReal m t ^ 2 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_f.intervalIntegrable (-Real.pi) 0) (hcont_f.intervalIntegrable 0 Real.pi)
    have hneg : ∫ t in (-Real.pi)..(0 : ℝ), |t| * fejerKernelReal m t ^ 2 =
        ∫ t in (0 : ℝ)..Real.pi, |t| * fejerKernelReal m t ^ 2 := by
      have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun t ↦ |t| * fejerKernelReal m t ^ 2)
      simp only [neg_zero, abs_neg, fejerKernelReal_neg] at hcomp
      exact hcomp.symm
    have hpos_eq : ∫ t in (0 : ℝ)..Real.pi, |t| * fejerKernelReal m t ^ 2 =
        ∫ t in (0 : ℝ)..Real.pi, t * fejerKernelReal m t ^ 2 := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hpi_pos.le] at ht
      rw [abs_of_nonneg ht.1]
    linarith
  have hcont_pos : Continuous (fun t : ℝ ↦ t * fejerKernelReal m t ^ 2) :=
    continuous_id.mul ((continuous_fejerKernelReal m).pow 2)
  have hsplit : ∫ t in (0 : ℝ)..Real.pi, t * fejerKernelReal m t ^ 2 =
      (∫ t in (0 : ℝ)..(m : ℝ)⁻¹, t * fejerKernelReal m t ^ 2) +
      (∫ t in (m : ℝ)⁻¹..Real.pi, t * fejerKernelReal m t ^ 2) :=
    (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_pos.intervalIntegrable _ _) (hcont_pos.intervalIntegrable _ _)).symm
  have hpiece1 : ∫ t in (0 : ℝ)..(m : ℝ)⁻¹, t * fejerKernelReal m t ^ 2 ≤ 1 := by
    have hle : ∫ t in (0 : ℝ)..(m : ℝ)⁻¹, t * fejerKernelReal m t ^ 2 ≤
        ∫ _t in (0 : ℝ)..(m : ℝ)⁻¹, (m : ℝ) := by
      refine intervalIntegral.integral_mono_on hinv_pos.le
        (hcont_pos.intervalIntegrable _ _) intervalIntegrable_const fun t ht ↦ ?_
      have hK := fejerKernelReal_le_m hm t
      have hK2 : fejerKernelReal m t ^ 2 ≤ (m : ℝ) ^ 2 := by
        nlinarith [fejerKernelReal_nonneg m t]
      calc
        t * fejerKernelReal m t ^ 2 ≤ (m : ℝ)⁻¹ * (m : ℝ) ^ 2 :=
          mul_le_mul ht.2 hK2 (sq_nonneg _) hinv_pos.le
        _ = m := by field_simp [hm_pos.ne']
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, inv_mul_cancel₀ hm_pos.ne'] at hle
    exact hle
  have hpiece2 : ∫ t in (m : ℝ)⁻¹..Real.pi, t * fejerKernelReal m t ^ 2 ≤ Real.pi ^ 4 / 2 := by
    let g : ℝ → ℝ := fun t ↦ (Real.pi ^ 4 / (m : ℝ) ^ 2) * (t ^ (-3 : ℤ))
    have hderiv : ∀ t ∈ Set.uIcc (m : ℝ)⁻¹ Real.pi,
        HasDerivAt (fun x : ℝ ↦ -(Real.pi ^ 4 / (2 * (m : ℝ) ^ 2)) * (x ^ (-2 : ℤ))) (g t) t := by
      intro t ht
      rw [Set.uIcc_of_le hinv_le_pi] at ht
      have ht_ne : t ≠ 0 := (lt_of_lt_of_le hinv_pos ht.1).ne'
      have hpow := hasDerivAt_zpow (-2 : ℤ) t (Or.inl ht_ne)
      have hmul := hpow.const_mul (-(Real.pi ^ 4 / (2 * (m : ℝ) ^ 2)))
      convert hmul using 1
      simp only [g, Int.cast_neg, Int.cast_ofNat]
      have : (-2 : ℤ) - 1 = -3 := by norm_num
      rw [this]
      ring
    have hcont_g : ContinuousOn g (Set.uIcc (m : ℝ)⁻¹ Real.pi) := by
      refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.zpow₀ continuousOn_id _ fun t ht ↦ Or.inl ?_
      rw [Set.uIcc_of_le hinv_le_pi] at ht
      exact (lt_of_lt_of_le hinv_pos ht.1).ne'
    have hle : ∫ t in (m : ℝ)⁻¹..Real.pi, t * fejerKernelReal m t ^ 2 ≤
        ∫ t in (m : ℝ)⁻¹..Real.pi, g t := by
      refine intervalIntegral.integral_mono_on hinv_le_pi
        (hcont_pos.intervalIntegrable _ _) hcont_g.intervalIntegrable fun t ht ↦ ?_
      have ht0 : 0 < t := lt_of_lt_of_le hinv_pos ht.1
      have hK := fejerKernelReal_le_pi_sq_div hm ht0 ht.2
      have hK2 : fejerKernelReal m t ^ 2 ≤ (Real.pi ^ 2 / ((m : ℝ) * t ^ 2)) ^ 2 := by
        nlinarith [fejerKernelReal_nonneg m t]
      calc
        t * fejerKernelReal m t ^ 2
          ≤ t * (Real.pi ^ 2 / ((m : ℝ) * t ^ 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hK2 ht0.le
        _ = g t := by
            simp only [g, zpow_neg, zpow_ofNat]
            field_simp [hm_pos.ne', ht0.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont_g.intervalIntegrable] at hle
    have hval : -(Real.pi ^ 4 / (2 * (m : ℝ) ^ 2)) * (Real.pi ^ (-2 : ℤ)) -
        -(Real.pi ^ 4 / (2 * (m : ℝ) ^ 2)) * (((m : ℝ)⁻¹) ^ (-2 : ℤ)) ≤ Real.pi ^ 4 / 2 := by
      simp only [zpow_neg, zpow_ofNat, inv_pow, inv_inv]
      have hterm1 : 0 ≤ Real.pi ^ 4 / (2 * (m : ℝ) ^ 2) * (Real.pi ^ 2)⁻¹ := by positivity
      have hterm2 : Real.pi ^ 4 / (2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 = Real.pi ^ 4 / 2 := by
        field_simp [hm_pos.ne']
      linarith
    exact le_trans hle hval
  rw [heven, hsplit]
  have hbound : (2 * Real.pi)⁻¹ * (2 * ((∫ t in (0 : ℝ)..(m : ℝ)⁻¹, t * fejerKernelReal m t ^ 2) +
      ∫ t in (m : ℝ)⁻¹..Real.pi, t * fejerKernelReal m t ^ 2)) ≤
      Real.pi⁻¹ + Real.pi ^ 3 / 2 := by
    calc
      (2 * Real.pi)⁻¹ * (2 * ((∫ t in (0 : ℝ)..(m : ℝ)⁻¹, t * fejerKernelReal m t ^ 2) +
          ∫ t in (m : ℝ)⁻¹..Real.pi, t * fejerKernelReal m t ^ 2))
        ≤ (2 * Real.pi)⁻¹ * (2 * (1 + Real.pi ^ 4 / 2)) := by gcongr
      _ = Real.pi⁻¹ + Real.pi ^ 3 / 2 := by field_simp [hpi_pos.ne']
  have hpi_inv : Real.pi⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
  have hpi_cube : Real.pi ^ 3 / 2 ≤ 32 := by
    have h4 : Real.pi < 4 := Real.pi_lt_four
    have hsq : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_pos]
    nlinarith [Real.pi_pos]
  linarith

private lemma isRealTrigPoly_conv_fejerSq {m : ℕ} (hm : 1 ≤ m) {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (hcont : Continuous f) (Z : ℝ) :
    IsRealTrigPoly (2 * (m - 1))
      (fun x ↦ Z * ∫ t in (-Real.pi)..Real.pi, f (x - t) * fejerKernelReal m t ^ 2) := by
  let R2 : Finset (ℕ × ℕ) := Finset.range m ×ˢ Finset.range m
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := R2 ×ˢ R2
  let freq : ((ℕ × ℕ) × (ℕ × ℕ)) → ℤ := fun q ↦
    (q.1.1 : ℤ) - (q.1.2 : ℤ) + (q.2.1 : ℤ) - (q.2.2 : ℤ)
  have hK_exp : ∀ t : ℝ, (fejerKernelReal m t ^ 2 : ℂ) =
      ∑ q ∈ S, ((m : ℂ) ^ 2)⁻¹ * Complex.exp ((freq q : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    have hK1 : (fejerKernelReal m t : ℂ) =
        ((m : ℂ)⁻¹) *
          ((∑ j ∈ Finset.range m, Complex.exp ((j : ℂ) * Complex.I * (t : ℂ))) *
           (∑ l ∈ Finset.range m, Complex.exp (-(l : ℂ) * Complex.I * (t : ℂ)))) := by
      unfold fejerKernelReal
      push_cast
      congr 1
      rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_eq_conj_mul_self, map_sum,
        mul_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      ring
    have hK2 : (fejerKernelReal m t : ℂ) =
        ∑ p ∈ R2,
          ((m : ℂ)⁻¹) * Complex.exp ((((p.1 : ℤ) - (p.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
      rw [hK1, Finset.sum_mul_sum, Finset.mul_sum]
      simp only [R2, Finset.sum_product, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← Complex.exp_add]
      congr 2; push_cast; ring
    have hsq : (fejerKernelReal m t ^ 2 : ℂ) =
        (fejerKernelReal m t : ℂ) * (fejerKernelReal m t : ℂ) := by ring
    rw [hsq, hK2, Finset.sum_mul_sum]
    simp only [S, Finset.sum_product]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hexp :
        Complex.exp ((((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) *
        Complex.exp ((((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) =
        Complex.exp ((freq (p₁, p₂) : ℂ) * Complex.I * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1; simp only [freq]; push_cast; ring
    calc
      ((m : ℂ)⁻¹ * Complex.exp ((((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))) *
        ((m : ℂ)⁻¹ * Complex.exp ((((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)))
        = ((m : ℂ)⁻¹ * (m : ℂ)⁻¹) *
          (Complex.exp ((((p₁.1 : ℤ) - (p₁.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ)) *
           Complex.exp ((((p₂.1 : ℤ) - (p₂.2 : ℤ) : ℤ) : ℂ) * Complex.I * (t : ℂ))) := by ring
      _ = ((m : ℂ) ^ 2)⁻¹ * Complex.exp ((freq (p₁, p₂) : ℂ) * Complex.I * (t : ℂ)) := by
          rw [hexp, ← mul_inv, sq]
  let mult : ℤ → ℂ := fun k ↦ ∑ q ∈ S, if freq q = k then ((m : ℂ) ^ 2)⁻¹ else 0
  let c : ℤ → ℂ := fun k ↦ (Z : ℂ) * mult k *
    ∫ u in (-Real.pi)..Real.pi, (f u : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))
  refine ⟨c, fun x ↦ ?_⟩
  have hfreq_mem : ∀ q ∈ S, freq q ∈ Finset.Icc (-(↑(2 * (m - 1)) : ℤ)) (↑(2 * (m - 1)) : ℤ) := by
    intro q hq
    simp only [S, R2, Finset.mem_product, Finset.mem_range] at hq
    simp only [Finset.mem_Icc, freq]
    omega
  have hcov : (∫ t in (-Real.pi)..Real.pi, f (x - t) * fejerKernelReal m t ^ 2) =
      ∫ u in (-Real.pi)..Real.pi, f u * fejerKernelReal m (x - u) ^ 2 := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t : ℝ ↦ f (x - t) * fejerKernelReal m t ^ 2) x (a := -Real.pi) (b := Real.pi)
    have h2 : ∫ u in (-Real.pi)..Real.pi, f u * fejerKernelReal m (x - u) ^ 2 =
        ∫ t in (x - Real.pi)..(x + Real.pi), f (x - t) * fejerKernelReal m t ^ 2 := by
      calc
        ∫ u in (-Real.pi)..Real.pi, f u * fejerKernelReal m (x - u) ^ 2
          = ∫ u in (-Real.pi)..Real.pi, f (x - (x - u)) * fejerKernelReal m (x - u) ^ 2 :=
              intervalIntegral.integral_congr fun u _ ↦ by ring_nf
        _ = ∫ t in (x - Real.pi)..(x - (-Real.pi)), f (x - t) * fejerKernelReal m t ^ 2 := hsub
        _ = _ := by rw [sub_neg_eq_add]
    rw [h2]
    have hper_g : Function.Periodic (fun t : ℝ ↦ f (x - t) * fejerKernelReal m t ^ 2)
        (2 * Real.pi) := by
      intro t
      dsimp only
      have hf' : f (x - (t + 2 * Real.pi)) = f (x - t) := by
        have heq : x - t = (x - (t + 2 * Real.pi)) + 2 * Real.pi := by ring
        rw [heq, hper]
      rw [hf', periodic_fejerKernelReal m t]
    have hp := hper_g.intervalIntegral_add_eq (x - Real.pi) (-Real.pi)
    have he1 : x - Real.pi + 2 * Real.pi = x + Real.pi := by ring
    have he2 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    rw [he1, he2] at hp
    exact hp.symm
  dsimp only
  rw [hcov, Complex.ofReal_mul, ← intervalIntegral.integral_ofReal]
  have hK_grouped : ∀ t : ℝ, (fejerKernelReal m t ^ 2 : ℂ) =
      ∑ k ∈ Finset.Icc (-(↑(2 * (m - 1)) : ℤ)) (↑(2 * (m - 1)) : ℤ),
        mult k * Complex.exp ((k : ℂ) * Complex.I * (t : ℂ)) := by
    intro t
    rw [hK_exp t]
    simp only [mult, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Finset.sum_ite_eq]
    simp only [hfreq_mem q hq, ↓reduceIte]
  have hint_eq : (∫ u in (-Real.pi)..Real.pi, ((f u * fejerKernelReal m (x - u) ^ 2 : ℝ) : ℂ)) =
      ∑ k ∈ Finset.Icc (-(↑(2 * (m - 1)) : ℤ)) (↑(2 * (m - 1)) : ℤ),
        mult k * (∫ u in (-Real.pi)..Real.pi,
          (f u : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))) *
        Complex.exp ((k : ℂ) * Complex.I * (x : ℂ)) := by
    have hcongr : ∀ u : ℝ, ((f u * fejerKernelReal m (x - u) ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ Finset.Icc (-(↑(2 * (m - 1)) : ℤ)) (↑(2 * (m - 1)) : ℤ),
          (mult k * Complex.exp ((k : ℂ) * Complex.I * (x : ℂ))) *
          ((f u : ℂ) * Complex.exp (-(k : ℂ) * Complex.I * (u : ℂ))) := by
      intro u
      rw [Complex.ofReal_mul, Complex.ofReal_pow, hK_grouped (x - u), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have he : (k : ℂ) * Complex.I * ((x - u : ℝ) : ℂ) =
          (k : ℂ) * Complex.I * (x : ℂ) + (-(k : ℂ) * Complex.I * (u : ℂ)) := by
        push_cast; ring
      rw [he, Complex.exp_add]; ring
    rw [intervalIntegral.integral_congr fun u _ ↦ hcongr u, intervalIntegral_finset_sum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]; ring
    · intro k _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hint_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by simp only [c]; ring

private lemma jackson_best_approx_zero {f : ℝ → ℝ} {K : NNReal}
    (hper : Function.Periodic f (2 * Real.pi)) (hlip : LipschitzWith K f)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ T : ℝ → ℝ, IsRealTrigPoly d T ∧ ∀ x : ℝ, |T x - f x| ≤ 6720 * (K : ℝ) / (d : ℝ) := by
  let m : ℕ := d / 2 + 1
  have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have h2m : 2 * (m - 1) ≤ d := by omega
  have hd_le_2m : (d : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (show d ≤ 2 * m by omega)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  set I : ℝ := ∫ t in (-Real.pi)..Real.pi, fejerKernelReal m t ^ 2
  have hI_lb := fejerKernelReal_sq_integral_lower hm
  have hI_pos : 0 < I := by
    have h1 : (0 : ℝ) < (2 * Real.pi)⁻¹ * I := lt_of_lt_of_le (by positivity) hI_lb
    have h2 : 0 < 2 * Real.pi := by positivity
    nlinarith [mul_inv_cancel₀ h2.ne']
  let T : ℝ → ℝ := fun x ↦ I⁻¹ * ∫ t in (-Real.pi)..Real.pi, f (x - t) * fejerKernelReal m t ^ 2
  have hT_poly : IsRealTrigPoly d T := by
    rcases isRealTrigPoly_conv_fejerSq hm hper hlip.continuous I⁻¹ with ⟨c, hc⟩
    refine ⟨fun k ↦ if k.natAbs ≤ 2 * (m - 1) then c k else 0, fun x ↦ ?_⟩
    rw [hc x]
    have hsub : Finset.Icc (-(↑(2 * (m - 1)) : ℤ)) (↑(2 * (m - 1)) : ℤ) ⊆
        Finset.Icc (-(d : ℤ)) (d : ℤ) := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_Icc] at hk
      have hle : k.natAbs ≤ 2 * (m - 1) := by omega
      simp [hle]
    · intro k _ hk
      simp only [Finset.mem_Icc] at hk
      have hgt : ¬ k.natAbs ≤ 2 * (m - 1) := by omega
      simp [hgt]
  refine ⟨T, hT_poly, fun x ↦ ?_⟩
  have hcont_K2 : Continuous (fun t ↦ fejerKernelReal m t ^ 2) :=
    (continuous_fejerKernelReal m).pow 2
  have hcont_fx : Continuous (fun t ↦ f (x - t) * fejerKernelReal m t ^ 2) :=
    (hlip.continuous.comp (continuous_const.sub continuous_id)).mul hcont_K2
  have hcont_c : Continuous (fun t ↦ f x * fejerKernelReal m t ^ 2) :=
    continuous_const.mul hcont_K2
  have hdiff : T x - f x =
      I⁻¹ * ∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernelReal m t ^ 2 := by
    have hf_eq : f x = I⁻¹ * ∫ t in (-Real.pi)..Real.pi, f x * fejerKernelReal m t ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      change f x = I⁻¹ * (f x * I)
      field_simp [hI_pos.ne']
    conv_lhs => rw [hf_eq]
    simp only [T, ← mul_sub]
    congr 1
    rw [← intervalIntegral.integral_sub (μ := volume)
      (hcont_fx.intervalIntegrable _ _) (hcont_c.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hI_pos)]
  have hint_abs : |∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernelReal m t ^ 2| ≤
      (K : ℝ) * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2 := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := Real.pi)
      (f := fun t ↦ (f (x - t) - f x) * fejerKernelReal m t ^ 2) (by linarith [Real.pi_pos])
    have hcont_abs : Continuous (fun t ↦ |(f (x - t) - f x) * fejerKernelReal m t ^ 2|) :=
      (((hlip.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const).mul
        hcont_K2).abs
    have hcont_rhs : Continuous (fun t ↦ (K : ℝ) * (|t| * fejerKernelReal m t ^ 2)) :=
      continuous_const.mul (continuous_abs.mul hcont_K2)
    have h2 : (∫ t in (-Real.pi)..Real.pi, |(f (x - t) - f x) * fejerKernelReal m t ^ 2|) ≤
        ∫ t in (-Real.pi)..Real.pi, (K : ℝ) * (|t| * fejerKernelReal m t ^ 2) := by
      refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        (hcont_abs.intervalIntegrable _ _) (hcont_rhs.intervalIntegrable _ _) fun t _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (fejerKernelReal m t))]
      have hlip_t : |f (x - t) - f x| ≤ (K : ℝ) * |t| := by
        have h := hlip.dist_le_mul (x - t) x
        rw [Real.dist_eq, Real.dist_eq] at h
        have hsub : (x - t) - x = -t := by ring
        rw [hsub, abs_neg] at h
        exact h
      calc
        |f (x - t) - f x| * fejerKernelReal m t ^ 2
          ≤ ((K : ℝ) * |t|) * fejerKernelReal m t ^ 2 :=
            mul_le_mul_of_nonneg_right hlip_t (sq_nonneg _)
        _ = (K : ℝ) * (|t| * fejerKernelReal m t ^ 2) := by ring
    rw [intervalIntegral.integral_const_mul] at h2
    exact le_trans h1 h2
  have hmom := fejerKernelReal_sq_moment_upper hm
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hratio : I⁻¹ * (∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2) ≤
      6720 / (d : ℝ) := by
    have hM_le : ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2 ≤
        35 * (2 * Real.pi) := by
      have := mul_le_mul_of_nonneg_left hmom h2pi_pos.le
      rwa [mul_inv_cancel_left₀ h2pi_pos.ne', mul_comm] at this
    have hI_ge : (m : ℝ) / 96 * (2 * Real.pi) ≤ I := by
      have := mul_le_mul_of_nonneg_left hI_lb h2pi_pos.le
      rw [mul_inv_cancel_left₀ h2pi_pos.ne'] at this
      linarith
    have hstep1 : I⁻¹ * (∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2) ≤
        3360 / (m : ℝ) := by
      rw [inv_mul_eq_div, div_le_div_iff₀ hI_pos hm_pos]
      nlinarith
    have hstep2 : 3360 / (m : ℝ) ≤ 6720 / (d : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hd_pos]
      linarith
    exact le_trans hstep1 hstep2
  calc
    I⁻¹ * |∫ t in (-Real.pi)..Real.pi, (f (x - t) - f x) * fejerKernelReal m t ^ 2|
      ≤ I⁻¹ * ((K : ℝ) * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2) :=
        mul_le_mul_of_nonneg_left hint_abs (inv_nonneg.mpr hI_pos.le)
    _ = (K : ℝ) * (I⁻¹ * ∫ t in (-Real.pi)..Real.pi, |t| * fejerKernelReal m t ^ 2) := by ring
    _ ≤ (K : ℝ) * (6720 / (d : ℝ)) := mul_le_mul_of_nonneg_left hratio K.coe_nonneg
    _ = 6720 * (K : ℝ) / (d : ℝ) := by ring

/-! ## Section 3: Induction on `p` and Theorem 6 (Jackson's Theorem) -/

private lemma jackson_best_approx (p : ℕ) :
    ∀ {f : ℝ → ℝ} {K : NNReal},
      Function.Periodic f (2 * Real.pi) →
      ContDiff ℝ p f →
      LipschitzWith K (iteratedDeriv p f) →
      ∀ {d : ℕ}, 1 ≤ d →
        ∃ T : ℝ → ℝ, IsRealTrigPoly d T ∧
          ∀ x : ℝ, |T x - f x| ≤ 6720 * (13440 : ℝ) ^ p * (K : ℝ) / (d : ℝ) ^ (p + 1) := by
  induction p with
  | zero =>
    intro f K hper _ hlip d hd
    simp only [iteratedDeriv_zero] at hlip
    simpa [pow_zero, pow_one, mul_one] using jackson_best_approx_zero hper hlip hd
  | succ p ih =>
    intro f K hper hcd hlip d hd
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hdiff_f : Differentiable ℝ f := hcd.differentiable (by simp)
    have hcd_deriv : ContDiff ℝ p (deriv f) := (contDiff_succ_iff_deriv.mp hcd).2.2
    have hper_deriv : Function.Periodic (deriv f) (2 * Real.pi) := by
      intro x
      have hcomp := (hdiff_f (x + 2 * Real.pi)).hasDerivAt.comp x
        ((hasDerivAt_id x).add_const (2 * Real.pi))
      have h1 : HasDerivAt (fun y : ℝ ↦ f (y + 2 * Real.pi)) (deriv f (x + 2 * Real.pi)) x := by
        simpa [Function.comp_def] using hcomp
      have h2 : (fun y : ℝ ↦ f (y + 2 * Real.pi)) = f := funext hper
      rw [h2] at h1
      exact h1.deriv.symm
    have hlip_deriv : LipschitzWith K (iteratedDeriv p (deriv f)) := by
      have heq : iteratedDeriv p (deriv f) = iteratedDeriv (p + 1) f :=
        (iteratedDeriv_succ' (n := p) (f := f)).symm
      rwa [heq]
    rcases ih hper_deriv hcd_deriv hlip_deriv hd with ⟨P, hP_poly, hP_err⟩
    set E : ℝ := 6720 * (13440 : ℝ) ^ p * (K : ℝ) / (d : ℝ) ^ (p + 1)
    have hE_nn : 0 ≤ E := by positivity
    let a₀ : ℝ := (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, P t
    have ha₀_le : |a₀| ≤ E := by
      have hint_f' : ∫ t in (-Real.pi)..Real.pi, deriv f t = 0 := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ ↦ (hdiff_f t).hasDerivAt) (hcd_deriv.continuous.intervalIntegrable _ _)]
        have h2pi : Real.pi = -Real.pi + 2 * Real.pi := by ring
        have hfeq : f Real.pi = f (-Real.pi) := by
          conv_lhs => rw [h2pi]
          exact hper (-Real.pi)
        rw [hfeq, sub_self]
      have hdiff_int : ∫ t in (-Real.pi)..Real.pi, P t =
          ∫ t in (-Real.pi)..Real.pi, (P t - deriv f t) := by
        rw [intervalIntegral.integral_sub (μ := volume) (hP_poly.continuous.intervalIntegrable _ _)
          (hcd_deriv.continuous.intervalIntegrable _ _), hint_f', sub_zero]
      have habs : |∫ t in (-Real.pi)..Real.pi, (P t - deriv f t)| ≤ 2 * Real.pi * E := by
        calc
          |∫ t in (-Real.pi)..Real.pi, (P t - deriv f t)|
            ≤ ∫ t in (-Real.pi)..Real.pi, |P t - deriv f t| :=
              intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
          _ ≤ ∫ _t in (-Real.pi)..Real.pi, E := by
              refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
                ((hP_poly.continuous.sub hcd_deriv.continuous).abs.intervalIntegrable _ _)
                intervalIntegrable_const fun t _ ↦ hP_err t
          _ = 2 * Real.pi * E := by
              rw [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]; ring
      simp only [a₀, hdiff_int, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      calc
        (2 * Real.pi)⁻¹ * |∫ t in (-Real.pi)..Real.pi, (P t - deriv f t)|
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * E) :=
            mul_le_mul_of_nonneg_left habs (by positivity)
        _ = E := by field_simp [h2pi_pos.ne']
    let P₀ : ℝ → ℝ := fun x ↦ P x - a₀
    have hP₀_poly : IsRealTrigPoly d P₀ := hP_poly.sub_const a₀
    have hP₀_int : ∫ t in (-Real.pi)..Real.pi, P₀ t = 0 := by
      rw [intervalIntegral.integral_sub (μ := volume) (hP_poly.continuous.intervalIntegrable _ _)
        intervalIntegrable_const, intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      simp only [a₀]
      have : Real.pi + Real.pi = 2 * Real.pi := by ring
      rw [this]
      field_simp [h2pi]
      ring
    rcases hP₀_poly.exists_antideriv hP₀_int with ⟨R, hR_poly, hR_deriv⟩
    let h : ℝ → ℝ := fun x ↦ f x - R x
    have hh_per : Function.Periodic h (2 * Real.pi) := fun x ↦ by
      simp only [h, hper x, hR_poly.periodic x]
    have hh_diff : Differentiable ℝ h := fun x ↦
      ((hdiff_f x).hasDerivAt.sub (hR_deriv x)).differentiableAt
    have hh_deriv_le : ∀ x : ℝ, ‖deriv h x‖₊ ≤ ⟨2 * E, by positivity⟩ := by
      intro x
      have hd_eq : deriv h x = deriv f x - P₀ x := ((hdiff_f x).hasDerivAt.sub (hR_deriv x)).deriv
      change |deriv h x| ≤ 2 * E
      rw [hd_eq]
      have hsub : deriv f x - P₀ x = -(P x - deriv f x) + a₀ := by simp only [P₀]; ring
      rw [hsub]
      calc
        |-(P x - deriv f x) + a₀| ≤ |-(P x - deriv f x)| + |a₀| := abs_add_le _ _
        _ = |P x - deriv f x| + |a₀| := by rw [abs_neg]
        _ ≤ E + E := add_le_add (hP_err x) ha₀_le
        _ = 2 * E := by ring
    have hh_lip : LipschitzWith ⟨2 * E, by positivity⟩ h :=
      lipschitzWith_of_nnNorm_deriv_le hh_diff hh_deriv_le
    rcases jackson_best_approx_zero hh_per hh_lip hd with ⟨Q, hQ_poly, hQ_err⟩
    refine ⟨fun x ↦ R x + Q x, hR_poly.add hQ_poly, fun x ↦ ?_⟩
    have heq : (R x + Q x) - f x = Q x - h x := by simp only [h]; ring
    rw [heq]
    calc
      |Q x - h x| ≤ 6720 * (2 * E) / (d : ℝ) := hQ_err x
      _ = 6720 * (13440 : ℝ) ^ (p + 1) * (K : ℝ) / (d : ℝ) ^ (p + 2) := by
          simp only [E, pow_succ]
          field_simp [hd_pos.ne']
          ring

/-- Explicit positive constant `A_p = 40320 * 13440 ^ p` depending only on `p` for
Jackson's Theorem (Theorem 6, `main.tex:446-453`). -/
def jacksonConst (p : ℕ) : ℝ :=
  40320 * (13440 : ℝ) ^ p

theorem jacksonConst_pos (p : ℕ) : 0 < jacksonConst p := by
  unfold jacksonConst; positivity

theorem one_le_jacksonConst (p : ℕ) : 1 ≤ jacksonConst p := by
  unfold jacksonConst
  have h1 : (1 : ℝ) ≤ (13440 : ℝ) ^ p := one_le_pow₀ (by norm_num)
  linarith

/-- **Theorem 6 (Jackson 1930, Corollary 3, p. 22)** (`\label{thm:jackson-rate}`,
`main.tex:446-453`):
for every `p : ℕ`, if `f : ℝ → ℝ` is `2π`-periodic, `C^p`, and its `p`-th derivative is
`K`-Lipschitz continuous, then for every degree `d ≥ 2` and every `x : ℝ`, the `d`-th Fourier
partial sum satisfies
`‖fourierPartialSum f d x - f x‖ ≤ K * (jacksonConst p * Real.log d / d ^ (p + 1))`. -/
theorem jackson_fourier_rate (p : ℕ) {f : ℝ → ℝ} {K : NNReal}
    (hper : Function.Periodic f (2 * Real.pi))
    (hcd : ContDiff ℝ p f)
    (hlip : LipschitzWith K (iteratedDeriv p f))
    {d : ℕ} (hd : 2 ≤ d) (x : ℝ) :
    ‖fourierPartialSum f d x - (f x : ℂ)‖ ≤
      (K : ℝ) * (jacksonConst p * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1)) := by
  have hd1 : 1 ≤ d := by omega
  rcases jackson_best_approx p hper hcd hlip hd1 with ⟨T, hT_poly, hT_err⟩
  set B : ℝ := 6720 * (13440 : ℝ) ^ p * (K : ℝ) / (d : ℝ) ^ (p + 1)
  have hB_nn : 0 ≤ B := by positivity
  have hdiff_per : Function.Periodic (fun t ↦ f t - T t) (2 * Real.pi) := fun t ↦ by
    simp [hper t, hT_poly.periodic t]
  have hdiff_cont : Continuous (fun t ↦ f t - T t) := hcd.continuous.sub hT_poly.continuous
  have hS_lin : fourierPartialSum f d x - (T x : ℂ) =
      fourierPartialSum (fun t ↦ f t - T t) d x := by
    rw [← hT_poly.fourierPartialSum_eq x, fourierPartialSum_eq_dirichlet_conv hper hcd.continuous,
      fourierPartialSum_eq_dirichlet_conv hT_poly.periodic hT_poly.continuous,
      fourierPartialSum_eq_dirichlet_conv hdiff_per hdiff_cont, ← Complex.ofReal_sub]
    congr 1
    rw [← mul_sub]
    congr 1
    have h1 : IntervalIntegrable (fun t ↦ f (x - t) * dirichletKernel d t) volume
        (-Real.pi) Real.pi :=
      ((hcd.continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_dirichletKernel d)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t ↦ T (x - t) * dirichletKernel d t) volume
        (-Real.pi) Real.pi :=
      ((hT_poly.continuous.comp (continuous_const.sub continuous_id)).mul
        (continuous_dirichletKernel d)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_sub (μ := volume) h1 h2]
    refine intervalIntegral.integral_congr fun t _ ↦ by ring
  have hdecomp : fourierPartialSum f d x - (f x : ℂ) =
      fourierPartialSum (fun t ↦ f t - T t) d x + ((T x - f x : ℝ) : ℂ) := by
    rw [← hS_lin]; push_cast; ring
  rw [hdecomp]
  have hS_norm : ‖fourierPartialSum (fun t ↦ f t - T t) d x‖ ≤
      ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t|) * B := by
    rw [fourierPartialSum_eq_dirichlet_conv hdiff_per hdiff_cont d x, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))]
    have h1 : |∫ t in (-Real.pi)..Real.pi, (f (x - t) - T (x - t)) * dirichletKernel d t| ≤
        (∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t|) * B := by
      calc
        |∫ t in (-Real.pi)..Real.pi, (f (x - t) - T (x - t)) * dirichletKernel d t|
          ≤ ∫ t in (-Real.pi)..Real.pi, |(f (x - t) - T (x - t)) * dirichletKernel d t| :=
            intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
        _ ≤ ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t| * B := by
            refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
              (((hdiff_cont.comp (continuous_const.sub continuous_id)).mul
                (continuous_dirichletKernel d)).abs.intervalIntegrable _ _)
              (((continuous_dirichletKernel d).abs.mul continuous_const).intervalIntegrable _ _)
              fun t _ ↦ ?_
            rw [abs_mul, abs_sub_comm, mul_comm]
            exact mul_le_mul_of_nonneg_left (hT_err (x - t)) (abs_nonneg _)
        _ = (∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t|) * B :=
            intervalIntegral.integral_mul_const B _
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hleb := lebesgue_constant_bound hd
  calc
    ‖fourierPartialSum (fun t ↦ f t - T t) d x + ((T x - f x : ℝ) : ℂ)‖
      ≤ ‖fourierPartialSum (fun t ↦ f t - T t) d x‖ + ‖((T x - f x : ℝ) : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ ((2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t|) * B + B := by
        have h2 : ‖((T x - f x : ℝ) : ℂ)‖ ≤ B := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact hT_err x
        linarith
    _ = (1 + (2 * Real.pi)⁻¹ * ∫ t in (-Real.pi)..Real.pi, |dirichletKernel d t|) * B := by ring
    _ ≤ (6 * Real.log (d : ℝ)) * B := mul_le_mul_of_nonneg_right hleb hB_nn
    _ = (K : ℝ) * (jacksonConst p * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1)) := by
        simp only [B, jacksonConst]; ring

/-- Equivalent form of Jackson's Theorem on `Circle` (`U(1)`) via `fourierLaurentPoly`. -/
theorem jackson_laurent_rate (p : ℕ) {f : ℝ → ℝ} {fbar : Circle → ℝ} {K : NNReal}
    (hper : Function.Periodic f (2 * Real.pi))
    (hcd : ContDiff ℝ p f)
    (hlip : LipschitzWith K (iteratedDeriv p f))
    (hfbar : ∀ x : ℝ, fbar (Circle.exp x) = f x)
    {d : ℕ} (hd : 2 ≤ d) (z : Circle) :
    ‖laurentEvalCircle (fourierLaurentPoly f d) z - (fbar z : ℂ)‖ ≤
      (K : ℝ) * (jacksonConst p * Real.log (d : ℝ) / (d : ℝ) ^ (p + 1)) := by
  have hz := circle_eq_exp_arg z
  have h1 : fbar z = f (Complex.arg (z : ℂ)) := by
    conv_lhs => rw [← hz]
    exact hfbar (Complex.arg (z : ℂ))
  have h2 : laurentEvalCircle (fourierLaurentPoly f d) z =
      fourierPartialSum f d (Complex.arg (z : ℂ)) := by
    conv_lhs => rw [← hz]
    exact laurentEvalCircle_fourierLaurentPoly_exp f d (Complex.arg (z : ℂ))
  rw [h1, h2]
  exact jackson_fourier_rate p hper hcd hlip hd (Complex.arg (z : ℂ))

end Papers.arxiv_2303_11077
