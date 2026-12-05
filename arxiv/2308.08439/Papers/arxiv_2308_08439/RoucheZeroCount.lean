module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.FourierRecovery
public import TauCeti.Analysis.Complex.Conformal.Rouche

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Rouché Zero-Counting and Uniform Perturbation Bounds for Two-Delay Dirac Operators

This module formalizes Rouché's zero-counting and simple-root theorems on open disks together
with uniform lower bounds for the unperturbed characteristic functions
$\Delta_{0,0}(\lambda) = \sin(\lambda \pi)$ and $\Delta_{0,1}(\lambda) = -\cos(\lambda \pi)$
and uniform Riemann–Lebesgue remainder bounds on horizontal strips and large spheres for
`arXiv:2308.08439v1` (under standard Lean axioms).

## Main declarations

* `rouche_zero_count_ball`: Rouché's zero-counting theorem on open disks `Metric.ball z₀ r`.
* `exists_unique_zero_ball_of_rouche`, `exists_unique_zero_ball_of_rouche'`: Rouché simple-root
  and zero uniqueness on open disks.
* `unperturbedCharFun`, `latticePoint`: the unperturbed characteristic functions and their
  simple lattice roots $n - j / 2$.
* `eventually_norm_charFun_sub_lt_strip`, `eventually_rouche_large_sphere`: uniform
  Riemann–Lebesgue bounds for $\Delta_j^m(\lambda) - \Delta_{0,j}(\lambda)$ on horizontal strips
  and large circles.

## Source correspondence

* Section 2 (`\label{th1}`, lines 288–301 of `DiracTwoDelays.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

/-! ### 1. Rouché Zero-Counting and Simple-Root Uniqueness on Disks -/

private lemma analyticOrderNatAt_eq_one_of_eq_zero_of_deriv_ne_zero {f : ℂ → ℂ} {w : ℂ}
    (hf : Differentiable ℂ f) (hw : f w = 0) (hd : deriv f w ≠ 0) :
    analyticOrderNatAt f w = 1 := by
  have ha : AnalyticAt ℂ f w := hf.analyticAt w
  have hderiv : analyticOrderAt (deriv f) w = 0 :=
    ha.deriv.analyticOrderAt_eq_zero.mpr hd
  have hord := ha.analyticOrderAt_deriv_add_one
  have hsub : (fun z ↦ f z - f w) = f := by ext z; simp [hw]
  rw [hsub, hderiv, zero_add] at hord
  simp [analyticOrderNatAt, hord]

private lemma deriv_ne_zero_of_analyticOrderNatAt_eq_one {f : ℂ → ℂ} {w : ℂ}
    (hf : Differentiable ℂ f) (hw : f w = 0) (h1 : analyticOrderNatAt f w = 1) :
    deriv f w ≠ 0 := by
  have ha : AnalyticAt ℂ f w := hf.analyticAt w
  have htop : analyticOrderAt f w ≠ ⊤ := by
    intro htop
    simp [analyticOrderNatAt, htop] at h1
  have hord_nat : analyticOrderAt f w = (1 : ℕ∞) := by
    have hcast := Nat.cast_analyticOrderNatAt (𝕜 := ℂ) (f := f) (z₀ := w) htop
    rw [h1] at hcast
    simpa using hcast.symm
  have hord := ha.analyticOrderAt_deriv_add_one
  have hsub : (fun z ↦ f z - f w) = f := by ext z; simp [hw]
  rw [hsub, hord_nat] at hord
  have hderiv : analyticOrderAt (deriv f) w = 0 := by
    cases h : analyticOrderAt (deriv f) w with
    | top => simp [h] at hord
    | coe n =>
      rw [h] at hord
      norm_cast at hord
      have hn : n = 0 := by omega
      simp [hn]
  exact ha.deriv.analyticOrderAt_eq_zero.mp hderiv

/-- Rouché's zero-counting theorem on a disk: if $f, g : \mathbb{C} \to \mathbb{C}$ are entire and
$\|g(z) - f(z)\| < \|f(z)\|$ on the sphere $\partial B(z_0, r)$ ($r > 0$), then the sum of zero
multiplicities `analyticOrderNatAt` of $g$ in $B(z_0, r)$ equals that of $f$. -/
theorem rouche_zero_count_ball {f g : ℂ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hr : 0 < r)
    (hrouche : ∀ z ∈ Metric.sphere z₀ r, ‖g z - f z‖ < ‖f z‖) :
    (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt g z) =
      ∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt f z := by
  have _ := hr.le
  have hfa : AnalyticOnNhd ℂ f (Metric.closedBall z₀ r) :=
    (hf.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r) :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  refine (TauCeti.rouche hfa hga fun z hz ↦ ?_).symm
  rw [norm_sub_rev]
  exact hrouche z hz

private lemma finsum_analyticOrderNatAt_eq_one_of_unique_simple_zero {f : ℂ → ℂ} {z₀ w₀ : ℂ} {r : ℝ}
    (hf : Differentiable ℂ f) (hw₀_mem : w₀ ∈ Metric.ball z₀ r)
    (hw₀_zero : f w₀ = 0) (hw₀_deriv : deriv f w₀ ≠ 0)
    (hw₀_uniq : ∀ w ∈ Metric.ball z₀ r, f w = 0 → w = w₀) :
    (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt f z) = 1 := by
  rw [finsum_eq_single _ w₀ (fun z hzne ↦ ?_)]
  · simp only [hw₀_mem, finsum_true]
    exact analyticOrderNatAt_eq_one_of_eq_zero_of_deriv_ne_zero hf hw₀_zero hw₀_deriv
  · by_cases hz : z ∈ Metric.ball z₀ r
    · have hfz : f z ≠ 0 := fun h0 ↦ hzne (hw₀_uniq z hz h0)
      have h0 : analyticOrderNatAt f z = 0 := by
        simp [analyticOrderNatAt, (hf.analyticAt z).analyticOrderAt_eq_zero.mpr hfz]
      simp [hz, h0]
    · simp [hz]

/-- Rouché's simple-root uniqueness on a disk: if $f, g : \mathbb{C} \to \mathbb{C}$ are entire,
$\|g(z) - f(z)\| < \|f(z)\|$ on $\partial B(z_0, r)$ ($r > 0$), and $f$ has a unique zero $w_0$ in
$B(z_0, r)$ which is simple ($f'(w_0) \ne 0$), then $g$ has a unique zero $w$ in $B(z_0, r)$ and
this zero is also simple ($g'(w) \ne 0$). -/
theorem exists_unique_zero_ball_of_rouche {f g : ℂ → ℂ} {z₀ w₀ : ℂ} {r : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hr : 0 < r)
    (hrouche : ∀ z ∈ Metric.sphere z₀ r, ‖g z - f z‖ < ‖f z‖)
    (hw₀_mem : w₀ ∈ Metric.ball z₀ r) (hw₀_zero : f w₀ = 0) (hw₀_deriv : deriv f w₀ ≠ 0)
    (hw₀_uniq : ∀ w ∈ Metric.ball z₀ r, f w = 0 → w = w₀) :
    ∃! w ∈ Metric.ball z₀ r, g w = 0 ∧ deriv g w ≠ 0 := by
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r) :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  let a : ℂ := z₀ + (r : ℂ)
  have ha_sph : a ∈ Metric.sphere z₀ r := by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
    simp [abs_of_pos hr]
  have ha_mem : a ∈ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall ha_sph
  have hga_ne : g a ≠ 0 := by
    intro h0
    have hlt := hrouche a ha_sph
    rw [h0, zero_sub, norm_neg] at hlt
    exact lt_irrefl _ hlt
  have hsum_f := finsum_analyticOrderNatAt_eq_one_of_unique_simple_zero
    hf hw₀_mem hw₀_zero hw₀_deriv hw₀_uniq
  have hsum_g : (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt g z) = 1 :=
    (rouche_zero_count_ball hf hg hr hrouche).trans hsum_f
  have hex_zero : ∃ w ∈ Metric.ball z₀ r, g w = 0 := by
    by_contra hno
    push Not at hno
    have hzero := (hga.finsum_analyticOrderNatAt_ball_eq_zero_iff ⟨a, ha_mem, hga_ne⟩).mpr hno
    omega
  obtain ⟨w, hw_mem, hw_zero⟩ := hex_zero
  have hord_pos : ∀ u ∈ Metric.ball z₀ r, g u = 0 → 1 ≤ analyticOrderNatAt g u := by
    intro u hu_mem hu_zero
    have htop : analyticOrderAt g u ≠ ⊤ :=
      hga.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r).isPreconnected
        ha_mem (Metric.ball_subset_closedBall hu_mem)
        (by simp [(hga a ha_mem).analyticOrderAt_eq_zero.2 hga_ne])
    have hne0 : analyticOrderAt g u ≠ 0 := by
      simp [(hga u (Metric.ball_subset_closedBall hu_mem)).analyticOrderAt_eq_zero, hu_zero]
    have hnat_ne0 : analyticOrderNatAt g u ≠ 0 := by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop, hne0]
    omega
  have hord_le : analyticOrderNatAt g w ≤ 1 := by
    rw [← hsum_g]
    exact hga.meromorphicOn.analyticOrderNatAt_le_finsum_ball hw_mem
  have hord_eq : analyticOrderNatAt g w = 1 := le_antisymm hord_le (hord_pos w hw_mem hw_zero)
  refine ⟨w, ⟨hw_mem, hw_zero, deriv_ne_zero_of_analyticOrderNatAt_eq_one hg hw_zero hord_eq⟩, ?_⟩
  rintro w' ⟨hw'_mem, hw'_zero, _⟩
  by_contra hw'_ne
  obtain ⟨S, hS_mem, hS_sum⟩ :=
    hga.exists_finset_finsum_analyticOrderNatAt_ball_eq_sum ha_mem hga_ne
  rw [hsum_g] at hS_sum
  have hw_in : w ∈ S := (hS_mem w).mpr ⟨hw_mem, hw_zero⟩
  have hw'_in : w' ∈ S := (hS_mem w').mpr ⟨hw'_mem, hw'_zero⟩
  have hpair_sub : ({w, w'} : Finset ℂ) ⊆ S := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hpair_le : ∑ u ∈ ({w, w'} : Finset ℂ), analyticOrderNatAt g u ≤
      ∑ u ∈ S, analyticOrderNatAt g u :=
    Finset.sum_le_sum_of_subset hpair_sub
  rw [Finset.sum_pair (Ne.symm hw'_ne), ← hS_sum] at hpair_le
  have h1 := hord_pos w hw_mem hw_zero
  have h2 := hord_pos w' hw'_mem hw'_zero
  omega

/-- Zero-uniqueness corollary of Rouché's theorem on a disk: under the hypotheses of
`exists_unique_zero_ball_of_rouche`, $g$ has a unique zero in $B(z_0, r)$. -/
theorem exists_unique_zero_ball_of_rouche' {f g : ℂ → ℂ} {z₀ w₀ : ℂ} {r : ℝ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (hr : 0 < r)
    (hrouche : ∀ z ∈ Metric.sphere z₀ r, ‖g z - f z‖ < ‖f z‖)
    (hw₀_mem : w₀ ∈ Metric.ball z₀ r) (hw₀_zero : f w₀ = 0) (hw₀_deriv : deriv f w₀ ≠ 0)
    (hw₀_uniq : ∀ w ∈ Metric.ball z₀ r, f w = 0 → w = w₀) :
    ∃! w ∈ Metric.ball z₀ r, g w = 0 := by
  obtain ⟨w, ⟨hw_mem, hw_zero, _⟩, huniq⟩ :=
    exists_unique_zero_ball_of_rouche hf hg hr hrouche hw₀_mem hw₀_zero hw₀_deriv hw₀_uniq
  have hsum_f := finsum_analyticOrderNatAt_eq_one_of_unique_simple_zero
    hf hw₀_mem hw₀_zero hw₀_deriv hw₀_uniq
  have hsum_g : (∑ᶠ z ∈ Metric.ball z₀ r, analyticOrderNatAt g z) = 1 :=
    (rouche_zero_count_ball hf hg hr hrouche).trans hsum_f
  have hga : AnalyticOnNhd ℂ g (Metric.closedBall z₀ r) :=
    (hg.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  refine ⟨w, ⟨hw_mem, hw_zero⟩, fun w' ⟨hw'_mem, hw'_zero⟩ ↦ ?_⟩
  have hle1 : analyticOrderNatAt g w' ≤ 1 := by
    rw [← hsum_g]
    exact hga.meromorphicOn.analyticOrderNatAt_le_finsum_ball hw'_mem
  have hge1 : 1 ≤ analyticOrderNatAt g w' := by
    let a : ℂ := z₀ + (r : ℂ)
    have ha_sph : a ∈ Metric.sphere z₀ r := by
      rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
      simp [abs_of_pos hr]
    have ha_mem : a ∈ Metric.closedBall z₀ r := Metric.sphere_subset_closedBall ha_sph
    have hga_ne : g a ≠ 0 := by
      intro h0
      have hlt := hrouche a ha_sph
      rw [h0, zero_sub, norm_neg] at hlt
      exact lt_irrefl _ hlt
    have htop : analyticOrderAt g w' ≠ ⊤ :=
      hga.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall z₀ r).isPreconnected
        ha_mem (Metric.ball_subset_closedBall hw'_mem)
        (by simp [(hga a ha_mem).analyticOrderAt_eq_zero.2 hga_ne])
    have hne0 : analyticOrderAt g w' ≠ 0 := by
      simp [(hga w' (Metric.ball_subset_closedBall hw'_mem)).analyticOrderAt_eq_zero, hw'_zero]
    have hnat_ne0 : analyticOrderNatAt g w' ≠ 0 := by
      simp [analyticOrderNatAt, ENat.toNat_eq_zero, htop, hne0]
    omega
  exact huniq w' ⟨hw'_mem, hw'_zero,
    deriv_ne_zero_of_analyticOrderNatAt_eq_one hg hw'_zero (le_antisymm hle1 hge1)⟩

/-! ### 2. Unperturbed Characteristic Function and Lower Bounds -/

/-- Unperturbed characteristic function $\Delta_{0,0}(\lambda) = \sin(\lambda \pi)$ for $j = 0$
and $\Delta_{0,1}(\lambda) = -\cos(\lambda \pi)$ for $j = 1$. -/
@[expose] def unperturbedCharFun (j : Fin 2) (lam : ℂ) : ℂ :=
  if j = 0 then Complex.sin (lam * Real.pi) else -Complex.cos (lam * Real.pi)

/-- Unperturbed eigenvalue lattice point $n - j / 2 \in \mathbb{C}$ for $n \in \mathbb{Z}$ and
$j \in \mathrm{Fin}\, 2$. -/
@[expose] def latticePoint (n : ℤ) (j : Fin 2) : ℂ :=
  (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ)

lemma latticePoint_def (n : ℤ) (j : Fin 2) :
    latticePoint n j = (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ) := rfl

lemma unperturbedCharFun_zero (lam : ℂ) :
    unperturbedCharFun 0 lam = Complex.sin (lam * Real.pi) := rfl

lemma unperturbedCharFun_one (lam : ℂ) :
    unperturbedCharFun 1 lam = -Complex.cos (lam * Real.pi) := rfl

lemma differentiable_unperturbedCharFun (j : Fin 2) :
    Differentiable ℂ (unperturbedCharFun j) := by
  fin_cases j
  · change Differentiable ℂ (fun lam ↦ Complex.sin (lam * Real.pi))
    exact Complex.differentiable_sin.comp (differentiable_id.mul_const _)
  · change Differentiable ℂ (fun lam ↦ -Complex.cos (lam * Real.pi))
    exact (Complex.differentiable_cos.comp (differentiable_id.mul_const _)).neg

private lemma complex_sin_int_mul_pi' (n : ℤ) :
    Complex.sin ((n : ℂ) * Real.pi) = 0 := by
  have harg : (n : ℂ) * (Real.pi : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]

private lemma complex_cos_int_mul_pi' (n : ℤ) :
    Complex.cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  have harg : (n : ℂ) * (Real.pi : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
  rw [harg, ← Complex.ofReal_cos, Real.cos_int_mul_pi]
  push_cast
  rfl

lemma unperturbedCharFun_latticePoint_add (n : ℤ) (j : Fin 2) (zeta : ℂ) :
    unperturbedCharFun j (latticePoint n j + zeta) =
      paritySign j * (-1 : ℂ) ^ n * Complex.sin (zeta * Real.pi) := by
  fin_cases j
  · change unperturbedCharFun 0 (latticePoint n 0 + zeta) =
      paritySign 0 * (-1 : ℂ) ^ n * Complex.sin (zeta * Real.pi)
    rw [unperturbedCharFun_zero, paritySign_zero, one_mul]
    have hlp : latticePoint n 0 = (n : ℂ) := by
      simp [latticePoint]
    rw [hlp, add_mul, Complex.sin_add, complex_sin_int_mul_pi', complex_cos_int_mul_pi']
    ring
  · change unperturbedCharFun 1 (latticePoint n 1 + zeta) =
      paritySign 1 * (-1 : ℂ) ^ n * Complex.sin (zeta * Real.pi)
    rw [unperturbedCharFun_one, paritySign_one]
    have hlp : latticePoint n 1 = (n : ℂ) - 1 / 2 := by
      simp [latticePoint]
    rw [hlp]
    have harg : (((n : ℂ) - 1 / 2) + zeta) * Real.pi =
        ((n : ℂ) * Real.pi + zeta * Real.pi) - (Real.pi : ℂ) / 2 := by ring
    rw [harg, Complex.cos_sub_pi_div_two, Complex.sin_add, complex_sin_int_mul_pi',
      complex_cos_int_mul_pi']
    ring

lemma deriv_unperturbedCharFun_latticePoint (n : ℤ) (j : Fin 2) :
    deriv (unperturbedCharFun j) (latticePoint n j) =
      paritySign j * (-1 : ℂ) ^ n * Real.pi := by
  have hfun : unperturbedCharFun j =
      fun lam ↦ paritySign j * (-1 : ℂ) ^ n *
        Complex.sin ((lam - latticePoint n j) * Real.pi) := by
    ext lam
    have heq := unperturbedCharFun_latticePoint_add n j (lam - latticePoint n j)
    rwa [add_sub_cancel] at heq
  rw [hfun]
  have hd : HasDerivAt
      (fun lam : ℂ ↦ paritySign j * (-1 : ℂ) ^ n *
        Complex.sin ((lam - latticePoint n j) * Real.pi))
      (paritySign j * (-1 : ℂ) ^ n *
        (Complex.cos ((latticePoint n j - latticePoint n j) * Real.pi) *
          ((1 : ℂ) * Real.pi)))
      (latticePoint n j) := by
    have h1 : HasDerivAt (fun lam : ℂ ↦ (lam - latticePoint n j) * Real.pi)
        ((1 : ℂ) * Real.pi) (latticePoint n j) :=
      ((hasDerivAt_id (latticePoint n j)).sub_const _).mul_const _
    exact ((Complex.hasDerivAt_sin _).comp (latticePoint n j) h1).const_mul _
  rw [hd.deriv]
  simp

lemma deriv_unperturbedCharFun_latticePoint_ne_zero (n : ℤ) (j : Fin 2) :
    deriv (unperturbedCharFun j) (latticePoint n j) ≠ 0 := by
  rw [deriv_unperturbedCharFun_latticePoint]
  have hp : paritySign j ≠ 0 := by fin_cases j <;> simp
  exact mul_ne_zero (mul_ne_zero hp (zpow_ne_zero n (by norm_num)))
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

lemma analyticOrderNatAt_unperturbedCharFun_latticePoint (n : ℤ) (j : Fin 2) :
    analyticOrderNatAt (unperturbedCharFun j) (latticePoint n j) = 1 :=
  analyticOrderNatAt_eq_one_of_eq_zero_of_deriv_ne_zero (differentiable_unperturbedCharFun j)
    (by
      have heq := unperturbedCharFun_latticePoint_add n j 0
      simp only [add_zero, zero_mul, Complex.sin_zero, mul_zero] at heq
      exact heq)
    (deriv_unperturbedCharFun_latticePoint_ne_zero n j)

private lemma complex_sin_ofReal_re (x : ℝ) : (Complex.sin (x : ℂ)).re = Real.sin x := by
  rw [← Complex.ofReal_sin, Complex.ofReal_re]
private lemma complex_sin_ofReal_im (x : ℝ) : (Complex.sin (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_sin, Complex.ofReal_im]
private lemma complex_cos_ofReal_re (x : ℝ) : (Complex.cos (x : ℂ)).re = Real.cos x := by
  rw [← Complex.ofReal_cos, Complex.ofReal_re]
private lemma complex_cos_ofReal_im (x : ℝ) : (Complex.cos (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_cos, Complex.ofReal_im]
private lemma complex_sinh_ofReal_re (x : ℝ) : (Complex.sinh (x : ℂ)).re = Real.sinh x := by
  rw [← Complex.ofReal_sinh, Complex.ofReal_re]
private lemma complex_sinh_ofReal_im (x : ℝ) : (Complex.sinh (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_sinh, Complex.ofReal_im]
private lemma complex_cosh_ofReal_re (x : ℝ) : (Complex.cosh (x : ℂ)).re = Real.cosh x := by
  rw [← Complex.ofReal_cosh, Complex.ofReal_re]
private lemma complex_cosh_ofReal_im (x : ℝ) : (Complex.cosh (x : ℂ)).im = 0 := by
  rw [← Complex.ofReal_cosh, Complex.ofReal_im]

private lemma norm_sq_sin_add_mul_I (x y : ℝ) :
    ‖Complex.sin ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.sin_add_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.mul_im,
    complex_sin_ofReal_re, complex_sin_ofReal_im, complex_cos_ofReal_re, complex_cos_ofReal_im,
    complex_sinh_ofReal_re, complex_sinh_ofReal_im, complex_cosh_ofReal_re, complex_cosh_ofReal_im,
    Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.cosh_sq_sub_sinh_sq y,
    sq_nonneg (Real.sin x), sq_nonneg (Real.sinh y)]

private lemma norm_sq_cos_add_mul_I (x y : ℝ) :
    ‖Complex.cos ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
  rw [Complex.cos_add_mul_I, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.mul_re, Complex.sub_im, Complex.mul_im,
    complex_sin_ofReal_re, complex_sin_ofReal_im, complex_cos_ofReal_re, complex_cos_ofReal_im,
    complex_sinh_ofReal_re, complex_sinh_ofReal_im, complex_cosh_ofReal_re, complex_cosh_ofReal_im,
    Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq x, Real.cosh_sq_sub_sinh_sq y,
    sq_nonneg (Real.cos x), sq_nonneg (Real.sinh y)]

private lemma abs_le_abs_sinh_mul_pi (y : ℝ) :
    |y| ≤ |Real.sinh (y * Real.pi)| := by
  have hpi := Real.pi_pos
  have hu : 0 ≤ |y| * Real.pi := mul_nonneg (abs_nonneg _) hpi.le
  have hle : (|y| * Real.pi) / 2 ≤ Real.sinh (|y| * Real.pi) := by
    have he1 : |y| * Real.pi + 1 ≤ Real.exp (|y| * Real.pi) := Real.add_one_le_exp _
    have he2 : Real.exp (-(|y| * Real.pi)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]
    linarith
  have habs_sinh : Real.sinh (|y| * Real.pi) = |Real.sinh (y * Real.pi)| := by
    rcases le_or_gt 0 y with hy | hy
    · have h0 : 0 ≤ Real.sinh (y * Real.pi) := by
        rw [Real.sinh_eq]
        have hexp := Real.exp_le_exp.mpr (by nlinarith : -(y * Real.pi) ≤ y * Real.pi)
        linarith
      rw [abs_of_nonneg hy, abs_of_nonneg h0]
    · have h0 : Real.sinh (y * Real.pi) ≤ 0 := by
        rw [Real.sinh_eq]
        have hexp := Real.exp_le_exp.mpr (by nlinarith : y * Real.pi ≤ -(y * Real.pi))
        linarith
      have hneg : -y * Real.pi = -(y * Real.pi) := by ring
      rw [abs_of_neg hy, abs_of_nonpos h0, hneg, Real.sinh_neg]
  rw [habs_sinh] at hle
  have hpi2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  nlinarith [abs_nonneg y]

lemma norm_le_norm_sin_mul_pi {zeta : ℂ} (hzeta : ‖zeta‖ ≤ 1 / 2) :
    ‖zeta‖ ≤ ‖Complex.sin (zeta * Real.pi)‖ := by
  have hpi := Real.pi_pos
  have hpi2_ge : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hx_abs : |zeta.re| ≤ 1 / 2 := (Complex.abs_re_le_norm zeta).trans hzeta
  have hsin_x : 2 * |zeta.re| ≤ |Real.sin (zeta.re * Real.pi)| := by
    have h0 : 0 ≤ |zeta.re| * Real.pi := mul_nonneg (abs_nonneg _) hpi.le
    have hpi2 : |zeta.re| * Real.pi ≤ Real.pi / 2 := by nlinarith
    have hj := Real.mul_le_sin h0 hpi2
    have hcancel : 2 / Real.pi * (|zeta.re| * Real.pi) = 2 * |zeta.re| := by
      field_simp [Real.pi_ne_zero]
    rw [hcancel] at hj
    have habs_sin : Real.sin (|zeta.re| * Real.pi) = |Real.sin (zeta.re * Real.pi)| := by
      rcases le_or_gt 0 zeta.re with hre | hre
      · have h1 : zeta.re ≤ 1 := by linarith [abs_le.mp hx_abs]
        have hpi_le : zeta.re * Real.pi ≤ Real.pi := by nlinarith
        rw [abs_of_nonneg hre, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg hre hpi.le) hpi_le)]
      · have h1 : -1 ≤ zeta.re := by linarith [abs_le.mp hx_abs]
        have hpi_ge : -Real.pi ≤ zeta.re * Real.pi := by nlinarith
        have hneg : -zeta.re * Real.pi = -(zeta.re * Real.pi) := by ring
        rw [abs_of_neg hre, abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
          (mul_nonpos_of_nonpos_of_nonneg hre.le hpi.le) hpi_ge), hneg, Real.sin_neg]
    rwa [habs_sin] at hj
  have hsinh_y := abs_le_abs_sinh_mul_pi zeta.im
  have harg : zeta * (Real.pi : ℂ) =
      ((zeta.re * Real.pi : ℝ) : ℂ) + ((zeta.im * Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have hnorm_sq : ‖Complex.sin (zeta * Real.pi)‖ ^ 2 =
      Real.sin (zeta.re * Real.pi) ^ 2 + Real.sinh (zeta.im * Real.pi) ^ 2 := by
    rw [harg, norm_sq_sin_add_mul_I]
  have hzeta_sq : ‖zeta‖ ^ 2 = zeta.re ^ 2 + zeta.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h1 : |zeta.re| ^ 2 ≤ Real.sin (zeta.re * Real.pi) ^ 2 := by
    rw [← sq_abs (Real.sin (zeta.re * Real.pi))]
    nlinarith [abs_nonneg zeta.re, abs_nonneg (Real.sin (zeta.re * Real.pi))]
  have h2 : |zeta.im| ^ 2 ≤ Real.sinh (zeta.im * Real.pi) ^ 2 := by
    rw [← sq_abs (Real.sinh (zeta.im * Real.pi))]
    nlinarith [abs_nonneg zeta.im, abs_nonneg (Real.sinh (zeta.im * Real.pi))]
  have h3 : ‖zeta‖ ^ 2 = |zeta.re| ^ 2 + |zeta.im| ^ 2 := by
    rw [hzeta_sq, sq_abs, sq_abs]
  have hsq_ineq : ‖zeta‖ ^ 2 ≤ ‖Complex.sin (zeta * Real.pi)‖ ^ 2 := by linarith
  nlinarith [norm_nonneg zeta, norm_nonneg (Complex.sin (zeta * Real.pi))]

lemma r_le_norm_unperturbedCharFun_sphere (n : ℤ) (j : Fin 2) {r : ℝ}
    (hr : r ≤ 1 / 2) {z : ℂ} (hz : z ∈ Metric.sphere (latticePoint n j) r) :
    r ≤ ‖unperturbedCharFun j z‖ := by
  have hdist : ‖z - latticePoint n j‖ = r := by simpa [dist_eq_norm] using hz
  have heq := unperturbedCharFun_latticePoint_add n j (z - latticePoint n j)
  rw [add_sub_cancel] at heq
  rw [heq, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one]
  have hp : ‖paritySign j‖ = 1 := by fin_cases j <;> simp
  rw [hp, one_mul, ← hdist]
  exact norm_le_norm_sin_mul_pi (hdist.le.trans hr)

lemma unperturbedCharFun_latticePoint_eq_zero (n : ℤ) (j : Fin 2) :
    unperturbedCharFun j (latticePoint n j) = 0 := by
  have heq := unperturbedCharFun_latticePoint_add n j 0
  simp only [add_zero, zero_mul, Complex.sin_zero, mul_zero] at heq
  exact heq

lemma unperturbedCharFun_unique_zero_ball (n : ℤ) (j : Fin 2) {r : ℝ}
    (hr : r ≤ 1 / 2) {w : ℂ} (hw_mem : w ∈ Metric.ball (latticePoint n j) r)
    (hw_zero : unperturbedCharFun j w = 0) :
    w = latticePoint n j := by
  by_contra hne
  have hpos : 0 < ‖w - latticePoint n j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hlt : ‖w - latticePoint n j‖ < r := by simpa [dist_eq_norm] using hw_mem
  have heq := unperturbedCharFun_latticePoint_add n j (w - latticePoint n j)
  rw [add_sub_cancel] at heq
  have hnorm : ‖paritySign j * (-1 : ℂ) ^ n *
      Complex.sin ((w - latticePoint n j) * Real.pi)‖ = 0 := by
    rw [← heq, hw_zero, norm_zero]
  rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, mul_one] at hnorm
  have hp : ‖paritySign j‖ = 1 := by fin_cases j <;> simp
  rw [hp, one_mul] at hnorm
  have hge := norm_le_norm_sin_mul_pi (hlt.le.trans hr)
  linarith

private lemma half_le_norm_unperturbedCharFun_large_sphere (j : Fin 2) {N : ℕ} (hN : 1 ≤ N)
    {z : ℂ} (hz : z ∈ Metric.sphere (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2)) :
    1 / 2 ≤ ‖unperturbedCharFun j z‖ := by
  have hpi := Real.pi_pos
  have hnorm_z : ‖z‖ = (N : ℝ) + (1 - (j : ℝ)) / 2 := by simpa using hz
  have hsq_z : z.re ^ 2 + z.im ^ 2 = ((N : ℝ) + (1 - (j : ℝ)) / 2) ^ 2 := by
    have hnsq := Complex.normSq_eq_norm_sq z
    rw [Complex.normSq_apply, hnorm_z] at hnsq
    linarith
  have harg : z * (Real.pi : ℂ) =
      ((z.re * Real.pi : ℝ) : ℂ) + ((z.im * Real.pi : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  by_cases hy : 1 / 2 < |z.im|
  · have hsinh : 1 / 2 ≤ |Real.sinh (z.im * Real.pi)| := by
      have := abs_le_abs_sinh_mul_pi z.im
      linarith
    have hsinh_sq : (1 / 2) ^ 2 ≤ Real.sinh (z.im * Real.pi) ^ 2 := by
      rw [← sq_abs (Real.sinh (z.im * Real.pi))]
      nlinarith [abs_nonneg (Real.sinh (z.im * Real.pi))]
    fin_cases j
    · change 1 / 2 ≤ ‖unperturbedCharFun 0 z‖
      rw [unperturbedCharFun_zero]
      have hnsq : (1 / 2) ^ 2 ≤ ‖Complex.sin (z * Real.pi)‖ ^ 2 := by
        rw [harg, norm_sq_sin_add_mul_I]
        linarith [sq_nonneg (Real.sin (z.re * Real.pi))]
      nlinarith [norm_nonneg (Complex.sin (z * Real.pi))]
    · change 1 / 2 ≤ ‖unperturbedCharFun 1 z‖
      rw [unperturbedCharFun_one, norm_neg]
      have hnsq : (1 / 2) ^ 2 ≤ ‖Complex.cos (z * Real.pi)‖ ^ 2 := by
        rw [harg, norm_sq_cos_add_mul_I]
        linarith [sq_nonneg (Real.cos (z.re * Real.pi))]
      nlinarith [norm_nonneg (Complex.cos (z * Real.pi))]
  · push Not at hy
    have hy_sq : z.im ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs z.im]
      nlinarith [abs_nonneg z.im]
    have hN_real : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    fin_cases j
    · change 1 / 2 ≤ ‖unperturbedCharFun 0 z‖
      rw [unperturbedCharFun_zero]
      have hsq0 : z.re ^ 2 + z.im ^ 2 = ((N : ℝ) + 1 / 2) ^ 2 := by
        simpa using hsq_z
      have hx_gt : (N : ℝ) + 1 / 4 < |z.re| := by
        have h1 : ((N : ℝ) + 1 / 4) ^ 2 < |z.re| ^ 2 := by
          rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg z.re]
      have hx_le : |z.re| ≤ (N : ℝ) + 1 / 2 := by
        have h1 : |z.re| ^ 2 ≤ ((N : ℝ) + 1 / 2) ^ 2 := by
          rw [sq_abs]; linarith [sq_nonneg z.im]
        nlinarith [abs_nonneg z.re]
      have hsin_x : 1 / 2 ≤ |Real.sin (z.re * Real.pi)| := by
        rcases le_or_gt 0 z.re with hre | hre
        · rw [abs_of_nonneg hre] at hx_gt hx_le
          have hshift : Real.sin (z.re * Real.pi) =
              (-1 : ℝ) ^ N * Real.sin ((z.re - N) * Real.pi) := by
            have harg' : z.re * Real.pi = (N : ℝ) * Real.pi + (z.re - N) * Real.pi := by ring
            rw [harg', Real.sin_add, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
            ring
          rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h0 : 0 ≤ (z.re - N) * Real.pi := by nlinarith
          have hpi2 : (z.re - N) * Real.pi ≤ Real.pi / 2 := by nlinarith
          have hj := Real.mul_le_sin h0 hpi2
          have hcancel : 2 / Real.pi * ((z.re - N) * Real.pi) = 2 * (z.re - N) := by
            field_simp [Real.pi_ne_zero]
          rw [hcancel] at hj
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
          linarith
        · rw [abs_of_neg hre] at hx_gt hx_le
          have hshift : Real.sin (z.re * Real.pi) =
              (-1 : ℝ) ^ N * Real.sin ((z.re + N) * Real.pi) := by
            have harg' : z.re * Real.pi = -((N : ℝ) * Real.pi) + (z.re + N) * Real.pi := by ring
            rw [harg', Real.sin_add, Real.sin_neg, Real.sin_nat_mul_pi, Real.cos_neg,
              Real.cos_nat_mul_pi]
            ring
          rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h0 : 0 ≤ (-(z.re + N)) * Real.pi := by nlinarith
          have hpi2 : (-(z.re + N)) * Real.pi ≤ Real.pi / 2 := by nlinarith
          have hj := Real.mul_le_sin h0 hpi2
          have hcancel : 2 / Real.pi * ((-(z.re + N)) * Real.pi) = 2 * (-(z.re + N)) := by
            field_simp [Real.pi_ne_zero]
          rw [hcancel] at hj
          have hneg_sin :
              Real.sin ((z.re + N) * Real.pi) = -Real.sin ((-(z.re + N)) * Real.pi) := by
            rw [neg_mul, Real.sin_neg, neg_neg]
          rw [hneg_sin, abs_neg,
            abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
          linarith
      have hnsq : (1 / 2) ^ 2 ≤ ‖Complex.sin (z * Real.pi)‖ ^ 2 := by
        rw [harg, norm_sq_sin_add_mul_I]
        rw [← sq_abs (Real.sin (z.re * Real.pi))]
        nlinarith [abs_nonneg (Real.sin (z.re * Real.pi)), sq_nonneg (Real.sinh (z.im * Real.pi))]
      nlinarith [norm_nonneg (Complex.sin (z * Real.pi))]
    · change 1 / 2 ≤ ‖unperturbedCharFun 1 z‖
      rw [unperturbedCharFun_one, norm_neg]
      have hsq1 : z.re ^ 2 + z.im ^ 2 = (N : ℝ) ^ 2 := by
        simpa using hsq_z
      have hx_gt : (N : ℝ) - 1 / 4 < |z.re| := by
        have h1 : ((N : ℝ) - 1 / 4) ^ 2 < |z.re| ^ 2 := by
          rw [sq_abs]; nlinarith
        nlinarith [abs_nonneg z.re]
      have hx_le : |z.re| ≤ (N : ℝ) := by
        have h1 : |z.re| ^ 2 ≤ (N : ℝ) ^ 2 := by
          rw [sq_abs]; nlinarith [sq_nonneg z.im]
        nlinarith [abs_nonneg z.re]
      have hcos_x : 1 / 2 ≤ |Real.cos (z.re * Real.pi)| := by
        rcases le_or_gt 0 z.re with hre | hre
        · rw [abs_of_nonneg hre] at hx_gt hx_le
          have hshift : Real.cos (z.re * Real.pi) =
              (-1 : ℝ) ^ N * Real.sin (Real.pi / 2 - (N - z.re) * Real.pi) := by
            have harg' : z.re * Real.pi = (N : ℝ) * Real.pi - (N - z.re) * Real.pi := by ring
            rw [harg', Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi,
              Real.sin_pi_div_two_sub]
            ring
          rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h0 : 0 ≤ Real.pi / 2 - (N - z.re) * Real.pi := by nlinarith
          have hpi2 : Real.pi / 2 - (N - z.re) * Real.pi ≤ Real.pi / 2 := by nlinarith
          have hj := Real.mul_le_sin h0 hpi2
          have hcancel : 2 / Real.pi * (Real.pi / 2 - (N - z.re) * Real.pi) =
              1 - 2 * (N - z.re) := by
            field_simp [Real.pi_ne_zero]
          rw [hcancel] at hj
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
          linarith
        · rw [abs_of_neg hre] at hx_gt hx_le
          have hshift : Real.cos (z.re * Real.pi) =
              (-1 : ℝ) ^ N * Real.sin (Real.pi / 2 - (N + z.re) * Real.pi) := by
            have harg' : z.re * Real.pi = -((N : ℝ) * Real.pi) + (N + z.re) * Real.pi := by ring
            rw [harg', Real.cos_add, Real.sin_neg, Real.sin_nat_mul_pi, Real.cos_neg,
              Real.cos_nat_mul_pi, Real.sin_pi_div_two_sub]
            ring
          rw [hshift, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h0 : 0 ≤ Real.pi / 2 - (N + z.re) * Real.pi := by nlinarith
          have hpi2 : Real.pi / 2 - (N + z.re) * Real.pi ≤ Real.pi / 2 := by nlinarith
          have hj := Real.mul_le_sin h0 hpi2
          have hcancel : 2 / Real.pi * (Real.pi / 2 - (N + z.re) * Real.pi) =
              1 - 2 * (N + z.re) := by
            field_simp [Real.pi_ne_zero]
          rw [hcancel] at hj
          rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith))]
          linarith
      have hnsq : (1 / 2) ^ 2 ≤ ‖Complex.cos (z * Real.pi)‖ ^ 2 := by
        rw [harg, norm_sq_cos_add_mul_I]
        rw [← sq_abs (Real.cos (z.re * Real.pi))]
        nlinarith [abs_nonneg (Real.cos (z.re * Real.pi)), sq_nonneg (Real.sinh (z.im * Real.pi))]
      nlinarith [norm_nonneg (Complex.cos (z * Real.pi))]

/-! ### 3. Uniform Riemann–Lebesgue Bounds on Disks and Strips -/

private lemma tendsto_mul_cocompact_real {c : ℝ} (hc : c ≠ 0) :
    Filter.Tendsto (fun t : ℝ ↦ c * t) (Filter.cocompact ℝ) (Filter.cocompact ℝ) := by
  rw [Filter.tendsto_iff_comap]
  intro s hs
  rw [Filter.mem_comap] at hs
  obtain ⟨u, hu_cocomp, hu_sub⟩ := hs
  rw [Filter.mem_cocompact] at hu_cocomp ⊢
  obtain ⟨K, hK_comp, hK_sub⟩ := hu_cocomp
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨Metric.closedBall (0 : ℝ) (R / |c|), isCompact_closedBall 0 _, fun t ht ↦ ?_⟩
  apply hu_sub
  apply hK_sub
  intro hctK
  have hctB := hR hctK
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_mul] at hctB
  rw [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero, not_le] at ht
  have habs : 0 < |c| := abs_pos.mpr hc
  nlinarith [(div_lt_iff₀ habs).mp ht]

private lemma tendsto_intervalIntegral_mul_exp_cocompact {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → ℂ} (hH : MeasureTheory.IntegrableOn H (Set.Icc a b)) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ x in a..b, H x * Complex.exp (2 * Complex.I * t * x))
      (Filter.cocompact ℝ) (nhds 0) := by
  let Hext : ℝ → ℂ := (Set.Ioc a b).indicator H
  have hHext_int : MeasureTheory.Integrable Hext MeasureTheory.volume := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact hH.mono_set Set.Ioc_subset_Icc_self
  have hrl := Real.tendsto_integral_exp_smul_cocompact Hext
  have hmap : Filter.Tendsto (fun t : ℝ ↦ (-Real.pi⁻¹) * t)
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    tendsto_mul_cocompact_real (neg_ne_zero.mpr (inv_ne_zero Real.pi_ne_zero))
  have hcomp := hrl.comp hmap
  have heq_fn : ((fun w : ℝ ↦ ∫ v : ℝ, Real.fourierChar (-(v * w)) • Hext v) ∘
      fun t : ℝ ↦ (-Real.pi⁻¹) * t) =
      fun t : ℝ ↦ ∫ x in a..b, H x * Complex.exp (2 * Complex.I * t * x) := by
    ext t
    dsimp only [Function.comp_apply]
    rw [intervalIntegral.integral_of_le hab,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Hext]
    by_cases hx : x ∈ Set.Ioc a b
    · simp only [Set.indicator_of_mem hx, Real.fourierChar_apply', Circle.smul_def, smul_eq_mul,
        Circle.coe_exp]
      rw [mul_comm]
      congr 1
      have harg : ((2 * Real.pi * -(x * ((-Real.pi⁻¹) * t)) : ℝ) : ℂ) * Complex.I =
          2 * Complex.I * (t : ℂ) * (x : ℂ) := by
        push_cast
        have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi_ne]
      rw [harg]
    · simp [hx]
  rwa [heq_fn] at hcomp

lemma tendsto_intervalIntegral_mul_cos_cocompact {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → ℂ} (hH : MeasureTheory.IntegrableOn H (Set.Icc a b)) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ x in a..b, H x * Complex.cos (2 * t * x))
      (Filter.cocompact ℝ) (nhds 0) := by
  have h1 := tendsto_intervalIntegral_mul_exp_cocompact hab hH
  have hneg : Filter.Tendsto (fun t : ℝ ↦ (-1 : ℝ) * t)
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    tendsto_mul_cocompact_real (by norm_num)
  have h2 := h1.comp hneg
  have hcomb := (h1.add h2).div_const (2 : ℂ)
  rw [add_zero, zero_div] at hcomb
  dsimp only [Function.comp_apply] at hcomb
  have hint (t : ℝ) : IntervalIntegrable (fun x : ℝ ↦ H x * Complex.exp (2 * Complex.I * t * x))
      MeasureTheory.volume a b := by
    have hb : MeasureTheory.IntegrableOn (fun x : ℝ ↦ H x * Complex.exp (2 * Complex.I * t * x))
        (Set.Icc a b) := by
      refine hH.norm.mono'
        (hH.aestronglyMeasurable.mul (by fun_prop)) ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      rw [norm_mul]
      have hexp : ‖Complex.exp (2 * Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
        have hre : (2 * Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp, mul_one]
    exact (hb.mono_set (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have heq : (fun t : ℝ ↦ ((∫ x in a..b, H x * Complex.exp (2 * Complex.I * t * x)) +
      ∫ x in a..b, H x * Complex.exp (2 * Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ) * x)) / 2) =
      fun t : ℝ ↦ ∫ x in a..b, H x * Complex.cos (2 * t * x) := by
    ext t
    rw [← intervalIntegral.integral_add (hint t) (hint ((-1 : ℝ) * t)),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.cos]
    push_cast
    have he1 : 2 * Complex.I * (t : ℂ) * (x : ℂ) = 2 * (t : ℂ) * (x : ℂ) * Complex.I := by ring
    have he2 : 2 * Complex.I * (-1 * (t : ℂ)) * (x : ℂ) =
        -(2 * (t : ℂ) * (x : ℂ)) * Complex.I := by ring
    rw [he1, he2]
    ring
  rwa [heq] at hcomb

lemma tendsto_intervalIntegral_mul_sin_cocompact {a b : ℝ} (hab : a ≤ b)
    {H : ℝ → ℂ} (hH : MeasureTheory.IntegrableOn H (Set.Icc a b)) :
    Filter.Tendsto (fun t : ℝ ↦ ∫ x in a..b, H x * Complex.sin (2 * t * x))
      (Filter.cocompact ℝ) (nhds 0) := by
  have h1 := tendsto_intervalIntegral_mul_exp_cocompact hab hH
  have hneg : Filter.Tendsto (fun t : ℝ ↦ (-1 : ℝ) * t)
      (Filter.cocompact ℝ) (Filter.cocompact ℝ) :=
    tendsto_mul_cocompact_real (by norm_num)
  have h2 := h1.comp hneg
  have hcomb := (h1.sub h2).div_const (2 * Complex.I)
  rw [sub_zero, zero_div] at hcomb
  dsimp only [Function.comp_apply] at hcomb
  have hint (t : ℝ) : IntervalIntegrable (fun x : ℝ ↦ H x * Complex.exp (2 * Complex.I * t * x))
      MeasureTheory.volume a b := by
    have hb : MeasureTheory.IntegrableOn (fun x : ℝ ↦ H x * Complex.exp (2 * Complex.I * t * x))
        (Set.Icc a b) := by
      refine hH.norm.mono'
        (hH.aestronglyMeasurable.mul (by fun_prop)) ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x _ ↦ ?_
      rw [norm_mul]
      have hexp : ‖Complex.exp (2 * Complex.I * (t : ℂ) * (x : ℂ))‖ = 1 := by
        have hre : (2 * Complex.I * (t : ℂ) * (x : ℂ)).re = 0 := by simp
        rw [Complex.norm_exp, hre, Real.exp_zero]
      rw [hexp, mul_one]
    exact (hb.mono_set (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have heq : (fun t : ℝ ↦
      ((∫ x in a..b, H x * Complex.exp (2 * Complex.I * t * x)) -
        ∫ x in a..b, H x * Complex.exp (2 * Complex.I * (((-1 : ℝ) * t : ℝ) : ℂ) * x)) /
        (2 * Complex.I)) =
      fun t : ℝ ↦ ∫ x in a..b, H x * Complex.sin (2 * t * x) := by
    ext t
    rw [← intervalIntegral.integral_sub (hint t) (hint ((-1 : ℝ) * t)),
      ← intervalIntegral.integral_div]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.sin]
    push_cast
    have he1 : 2 * Complex.I * (t : ℂ) * (x : ℂ) = 2 * (t : ℂ) * (x : ℂ) * Complex.I := by ring
    have he2 : 2 * Complex.I * (-1 * (t : ℂ)) * (x : ℂ) =
        -(2 * (t : ℂ) * (x : ℂ) * Complex.I) := by ring
    rw [he1, he2]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]
    ring
  rwa [heq] at hcomb

private def trigFn (isCos : Bool) (z : ℂ) : ℂ :=
  if isCos then Complex.cos z else Complex.sin z

private lemma trigFn_true (z : ℂ) : trigFn true z = Complex.cos z := rfl
private lemma trigFn_false (z : ℂ) : trigFn false z = Complex.sin z := rfl

private lemma norm_trigFn_le_exp_abs_im (c : Bool) (z : ℂ) :
    ‖trigFn c z‖ ≤ Real.exp |z.im| := by
  cases c
  · exact norm_sin_le_exp_abs_im z
  · exact norm_cos_le_exp_abs_im z

private lemma norm_trigFn_real_le_one (c : Bool) (x : ℝ) :
    ‖trigFn c (x : ℂ)‖ ≤ 1 := by
  cases c
  · rw [trigFn_false, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_sin_le_one x
  · rw [trigFn_true, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
    exact Real.abs_cos_le_one x

private lemma tendsto_uniform_closedBall_of_lipschitz {R L : ℝ} (hL : 0 ≤ L)
    {F : ℝ → ℂ → ℂ}
    (hpt : ∀ zeta ∈ Metric.closedBall (0 : ℂ) R, Filter.Tendsto (fun t ↦ F t zeta)
      (Filter.cocompact ℝ) (nhds 0))
    (hlip : ∀ t : ℝ, ∀ zeta₁ ∈ Metric.closedBall (0 : ℂ) R,
      ∀ zeta₂ ∈ Metric.closedBall (0 : ℂ) R, ‖F t zeta₁ - F t zeta₂‖ ≤ L * ‖zeta₁ - zeta₂‖) :
    ∀ ε > 0, ∀ᶠ t in Filter.cocompact ℝ,
      ∀ zeta ∈ Metric.closedBall (0 : ℂ) R, ‖F t zeta‖ < ε := by
  intro ε hε
  classical
  let δ : ℝ := ε / (2 * (L + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover
    (fun c : ℂ ↦ if c ∈ Metric.closedBall (0 : ℂ) R then Metric.ball c δ else ∅)
    (fun c ↦ by by_cases hc : c ∈ Metric.closedBall (0 : ℂ) R <;> simp [hc, Metric.isOpen_ball])
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨x, by simp [hx, Metric.mem_ball_self hδ]⟩)
  have hall_s : ∀ᶠ t in Filter.cocompact ℝ,
      ∀ c ∈ s, c ∈ Metric.closedBall (0 : ℂ) R → ‖F t c‖ < ε / 2 := by
    rw [Filter.eventually_all_finset s]
    intro c _
    by_cases hc_in : c ∈ Metric.closedBall (0 : ℂ) R
    · have h0 := Metric.tendsto_nhds.mp (hpt c hc_in) (ε / 2) (half_pos hε)
      filter_upwards [h0] with t ht _
      simpa [dist_eq_norm] using ht
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hc_in
  filter_upwards [hall_s] with t ht zeta hzeta
  obtain ⟨c, hc_mem, hzeta_if⟩ := Set.mem_iUnion₂.mp (hs_cov hzeta)
  have hc_in : c ∈ Metric.closedBall (0 : ℂ) R := by
    by_contra hc_not
    simp [hc_not] at hzeta_if
  have hzeta_ball : zeta ∈ Metric.ball c δ := by simpa [hc_in] using hzeta_if
  have hdist : ‖zeta - c‖ < δ := by simpa [dist_eq_norm] using hzeta_ball
  have hlip_le : ‖F t zeta - F t c‖ ≤ L * δ :=
    (hlip t zeta hzeta c hc_in).trans (mul_le_mul_of_nonneg_left hdist.le hL)
  have hLδ : L * δ < ε / 2 := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith
  calc ‖F t zeta‖ = ‖(F t zeta - F t c) + F t c‖ := by ring_nf
    _ ≤ ‖F t zeta - F t c‖ + ‖F t c‖ := norm_add_le _ _
    _ < L * δ + ε / 2 := add_lt_add_of_le_of_lt hlip_le (ht c hc_mem hc_in)
    _ < ε / 2 + ε / 2 := add_lt_add_left hLδ (ε / 2)
    _ = ε := add_halves ε

private lemma lipschitz_trigFn_mul (c : Bool) {R : ℝ} {w : ℂ}
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ Metric.closedBall (0 : ℂ) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : ℂ) R) :
    ‖trigFn c (z₁ * w) - trigFn c (z₂ * w)‖ ≤
      Real.exp (R * ‖w‖) * ‖w‖ * ‖z₁ - z₂‖ := by
  have hconv : Convex ℝ (Metric.closedBall (0 : ℂ) R) := convex_closedBall 0 R
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      HasDerivWithinAt (fun u : ℂ ↦ trigFn c (u * w))
        ((if c then -Complex.sin (z * w) else Complex.cos (z * w)) * w)
        (Metric.closedBall (0 : ℂ) R) z := by
    intro z _
    have h1 : HasDerivAt (fun u : ℂ ↦ u * w) w z := by
      simpa using (hasDerivAt_id z).mul_const w
    cases c
    · exact ((Complex.hasDerivAt_sin _).comp z h1).hasDerivWithinAt
    · exact ((Complex.hasDerivAt_cos _).comp z h1).hasDerivWithinAt
  have hbound : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖(if c then -Complex.sin (z * w) else Complex.cos (z * w)) * w‖ ≤
        Real.exp (R * ‖w‖) * ‖w‖ := by
    intro z hz
    have hz_norm : ‖z‖ ≤ R := by simpa using hz
    rw [norm_mul]
    gcongr
    have htrig_le : ‖if c then -Complex.sin (z * w) else Complex.cos (z * w)‖ ≤
        Real.exp |(z * w).im| := by
      cases c
      · exact norm_cos_le_exp_abs_im _
      · simp only [↓reduceIte, norm_neg]; exact norm_sin_le_exp_abs_im _
    refine htrig_le.trans (Real.exp_le_exp.mpr ?_)
    calc |(z * w).im| ≤ ‖z * w‖ := Complex.abs_im_le_norm _
      _ = ‖z‖ * ‖w‖ := norm_mul _ _
      _ ≤ R * ‖w‖ := by gcongr
  exact hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound hz₂ hz₁

private lemma tendsto_uniform_closedBall_trigFn (c₁ c₂ : Bool) {b R : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2) (hR : 0 ≤ R)
    {H : ℝ → ℂ} (hH : MeasureTheory.IntegrableOn H (Set.Icc b (Real.pi - b))) :
    ∀ ε > 0, ∀ᶠ t : ℝ in Filter.cocompact ℝ, ∀ zeta ∈ Metric.closedBall (0 : ℂ) R,
      ‖∫ x in b..(Real.pi - b),
        H x * trigFn c₁ (zeta * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖ < ε := by
  have hb_le : b ≤ Real.pi - b := by linarith
  let L : ℝ := (∫ x in b..(Real.pi - b), ‖H x‖) * (Real.exp (R * Real.pi) * Real.pi)
  have hL : 0 ≤ L := mul_nonneg (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le Real.pi_pos.le)
  refine tendsto_uniform_closedBall_of_lipschitz hL (fun zeta _ ↦ ?_)
    (fun t zeta₁ hz₁ zeta₂ hz₂ ↦ ?_)
  · have hHz : MeasureTheory.IntegrableOn
        (fun x ↦ H x * trigFn c₁ (zeta * (Real.pi - 2 * x))) (Set.Icc b (Real.pi - b)) := by
      have hcont : Continuous (fun x : ℝ ↦
          trigFn c₁ (zeta * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by
        cases c₁
        · simp only [trigFn_false]; fun_prop
        · simp only [trigFn_true]; fun_prop
      refine (hH.norm.mul_const (Real.exp (‖zeta‖ * Real.pi))).mono'
        (hH.aestronglyMeasurable.mul hcont.aestronglyMeasurable) ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [norm_mul]
      gcongr
      refine (norm_trigFn_le_exp_abs_im c₁ _).trans (Real.exp_le_exp.mpr ?_)
      have him : |(zeta * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |zeta.im| * |Real.pi - 2 * x| := by
        simp [Complex.mul_im, abs_mul]
      rw [him]
      have habs : |Real.pi - 2 * x| ≤ Real.pi := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      calc |zeta.im| * |Real.pi - 2 * x| ≤ ‖zeta‖ * |Real.pi - 2 * x| := by
            gcongr; exact Complex.abs_im_le_norm zeta
        _ ≤ ‖zeta‖ * Real.pi := by gcongr
    cases c₂
    · exact tendsto_intervalIntegral_mul_sin_cocompact hb_le hHz
    · exact tendsto_intervalIntegral_mul_cos_cocompact hb_le hHz
  · have hcont2 : Continuous (fun x : ℝ ↦ trigFn c₂ (2 * (t : ℂ) * (x : ℂ))) := by
      cases c₂
      · simp only [trigFn_false]; fun_prop
      · simp only [trigFn_true]; fun_prop
    have hint (z : ℂ) : IntervalIntegrable
        (fun x ↦ H x * trigFn c₁ (z * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)))
        MeasureTheory.volume b (Real.pi - b) := by
      have hcont1 : Continuous (fun x : ℝ ↦ trigFn c₁ (z * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by
        cases c₁
        · simp only [trigFn_false]; fun_prop
        · simp only [trigFn_true]; fun_prop
      have hb : MeasureTheory.IntegrableOn
          (fun x ↦ H x * trigFn c₁ (z * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)))
          (Set.Icc b (Real.pi - b)) := by
        refine (hH.norm.mul_const (Real.exp (‖z‖ * Real.pi))).mono'
          ((hH.aestronglyMeasurable.mul hcont1.aestronglyMeasurable).mul
            hcont2.aestronglyMeasurable) ?_
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        refine Filter.Eventually.of_forall fun x hx ↦ ?_
        rw [norm_mul, norm_mul]
        have ht2 : ‖trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖ ≤ 1 := by
          have harg2 : 2 * (t : ℂ) * (x : ℂ) = ((2 * t * x : ℝ) : ℂ) := by push_cast; ring
          rw [harg2]; exact norm_trigFn_real_le_one c₂ (2 * t * x)
        have ht1 : ‖trigFn c₁ (z * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤
            Real.exp (‖z‖ * Real.pi) := by
          refine (norm_trigFn_le_exp_abs_im c₁ _).trans (Real.exp_le_exp.mpr ?_)
          have him : |(z * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |z.im| * |Real.pi - 2 * x| := by
            simp [Complex.mul_im, abs_mul]
          rw [him]
          have habs : |Real.pi - 2 * x| ≤ Real.pi :=
            abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          calc |z.im| * |Real.pi - 2 * x| ≤ ‖z‖ * |Real.pi - 2 * x| := by
                gcongr; exact Complex.abs_im_le_norm z
            _ ≤ ‖z‖ * Real.pi := by gcongr
        calc ‖H x‖ * ‖trigFn c₁ (z * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ *
              ‖trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖
            ≤ ‖H x‖ * Real.exp (‖z‖ * Real.pi) * 1 := by gcongr
          _ = ‖H x‖ * Real.exp (‖z‖ * Real.pi) := mul_one _
      exact (hb.mono_set (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
    have hdom : MeasureTheory.IntegrableOn
        (fun x ↦ ‖H x‖ * (Real.exp (R * Real.pi) * Real.pi * ‖zeta₁ - zeta₂‖))
        (Set.Icc b (Real.pi - b)) := hH.norm.mul_const _
    rw [← intervalIntegral.integral_sub (hint zeta₁) (hint zeta₂)]
    calc ‖∫ x in b..(Real.pi - b),
          (H x * trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)) -
            H x * trigFn c₁ (zeta₂ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)))‖
        ≤ ∫ x in b..(Real.pi - b),
          ‖H x * trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)) -
            H x * trigFn c₁ (zeta₂ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_le
      _ ≤ ∫ x in b..(Real.pi - b),
          ‖H x‖ * (Real.exp (R * Real.pi) * Real.pi * ‖zeta₁ - zeta₂‖) := by
          refine intervalIntegral.integral_mono_on hb_le
            ((hint zeta₁).sub (hint zeta₂)).norm
            (hdom.mono_set (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
            fun x hx ↦ ?_
          have hfac :
              H x * trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)) -
              H x * trigFn c₁ (zeta₂ * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)) =
              H x * (trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) -
                trigFn c₁ (zeta₂ * (Real.pi - 2 * x))) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ)) := by
            ring
          rw [hfac, norm_mul, norm_mul]
          have ht2 : ‖trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖ ≤ 1 := by
            have harg2 : 2 * (t : ℂ) * (x : ℂ) = ((2 * t * x : ℝ) : ℂ) := by push_cast; ring
            rw [harg2]; exact norm_trigFn_real_le_one c₂ (2 * t * x)
          have hw_norm : ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ ≤ Real.pi := by
            rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
          have hlip_x := lipschitz_trigFn_mul c₁
            (w := (Real.pi : ℂ) - 2 * (x : ℂ)) hz₁ hz₂
          have hlip_le : ‖trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) -
              trigFn c₁ (zeta₂ * (Real.pi - 2 * x))‖ ≤
              Real.exp (R * Real.pi) * Real.pi * ‖zeta₁ - zeta₂‖ := by
            refine hlip_x.trans ?_
            gcongr
          calc ‖H x‖ * ‖trigFn c₁ (zeta₁ * (Real.pi - 2 * x)) -
                trigFn c₁ (zeta₂ * (Real.pi - 2 * x))‖ *
                ‖trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖
              ≤ ‖H x‖ * (Real.exp (R * Real.pi) * Real.pi * ‖zeta₁ - zeta₂‖) * 1 := by gcongr
            _ = ‖H x‖ * (Real.exp (R * Real.pi) * Real.pi * ‖zeta₁ - zeta₂‖) := mul_one _
      _ = L * ‖zeta₁ - zeta₂‖ := by
          rw [intervalIntegral.integral_mul_const]
          dsimp only [L]
          ring

private lemma trigFn_mul_sub_expand (isCos : Bool) (t : ℝ) (zeta : ℂ) (x : ℝ) :
    trigFn isCos (((t : ℂ) + zeta) * ((Real.pi : ℂ) - 2 * (x : ℂ))) =
      if isCos then
        (Complex.cos ((t * Real.pi : ℝ) : ℂ) * trigFn true (zeta * (Real.pi - 2 * x)) -
          Complex.sin ((t * Real.pi : ℝ) : ℂ) * trigFn false (zeta * (Real.pi - 2 * x))) *
          trigFn true (2 * (t : ℂ) * (x : ℂ)) +
        (Complex.sin ((t * Real.pi : ℝ) : ℂ) * trigFn true (zeta * (Real.pi - 2 * x)) +
          Complex.cos ((t * Real.pi : ℝ) : ℂ) * trigFn false (zeta * (Real.pi - 2 * x))) *
          trigFn false (2 * (t : ℂ) * (x : ℂ))
      else
        (Complex.sin ((t * Real.pi : ℝ) : ℂ) * trigFn true (zeta * (Real.pi - 2 * x)) +
          Complex.cos ((t * Real.pi : ℝ) : ℂ) * trigFn false (zeta * (Real.pi - 2 * x))) *
          trigFn true (2 * (t : ℂ) * (x : ℂ)) -
        (Complex.cos ((t * Real.pi : ℝ) : ℂ) * trigFn true (zeta * (Real.pi - 2 * x)) -
          Complex.sin ((t * Real.pi : ℝ) : ℂ) * trigFn false (zeta * (Real.pi - 2 * x))) *
          trigFn false (2 * (t : ℂ) * (x : ℂ)) := by
  have harg : ((t : ℂ) + zeta) * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
      (((t * Real.pi : ℝ) : ℂ) + zeta * ((Real.pi : ℂ) - 2 * (x : ℂ))) -
        2 * (t : ℂ) * (x : ℂ) := by
    push_cast; ring
  cases isCos
  · simp only [trigFn_false, trigFn_true, Bool.false_eq_true, ↓reduceIte]
    rw [harg, Complex.sin_sub, Complex.sin_add, Complex.cos_add]
  · simp only [trigFn_false, trigFn_true, ↓reduceIte]
    rw [harg, Complex.cos_sub, Complex.sin_add, Complex.cos_add]

private lemma norm_lincomb4_lt {a₁ a₂ a₃ a₄ z₁ z₂ z₃ z₄ : ℂ} {ε : ℝ}
    (ha₁ : ‖a₁‖ ≤ 1) (ha₂ : ‖a₂‖ ≤ 1) (ha₃ : ‖a₃‖ ≤ 1) (ha₄ : ‖a₄‖ ≤ 1)
    (hz₁ : ‖z₁‖ < ε / 4) (hz₂ : ‖z₂‖ < ε / 4) (hz₃ : ‖z₃‖ < ε / 4) (hz₄ : ‖z₄‖ < ε / 4) :
    ‖a₁ * z₁ + a₂ * z₂ + a₃ * z₃ + a₄ * z₄‖ < ε := by
  calc ‖a₁ * z₁ + a₂ * z₂ + a₃ * z₃ + a₄ * z₄‖
      ≤ ‖a₁ * z₁ + a₂ * z₂ + a₃ * z₃‖ + ‖a₄ * z₄‖ := norm_add_le _ _
    _ ≤ ‖a₁ * z₁ + a₂ * z₂‖ + ‖a₃ * z₃‖ + ‖a₄ * z₄‖ := by gcongr; exact norm_add_le _ _
    _ ≤ ‖a₁ * z₁‖ + ‖a₂ * z₂‖ + ‖a₃ * z₃‖ + ‖a₄ * z₄‖ := by gcongr; exact norm_add_le _ _
    _ = ‖a₁‖ * ‖z₁‖ + ‖a₂‖ * ‖z₂‖ + ‖a₃‖ * ‖z₃‖ + ‖a₄‖ * ‖z₄‖ := by simp only [norm_mul]
    _ ≤ 1 * ‖z₁‖ + 1 * ‖z₂‖ + 1 * ‖z₃‖ + 1 * ‖z₄‖ := by gcongr
    _ < ε / 4 + ε / 4 + ε / 4 + ε / 4 := by linarith
    _ = ε := by ring

private lemma tendsto_strip_integral_trigFn (isCos : Bool) {b Y ε : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2) (hY : 0 ≤ Y) (hε : 0 < ε)
    {H : ℝ → ℂ} (hH : MeasureTheory.IntegrableOn H (Set.Icc b (Real.pi - b))) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ z : ℂ, |z.im| ≤ Y → X ≤ |z.re| →
      ‖∫ x in b..(Real.pi - b), H x * trigFn isCos (z * (Real.pi - 2 * x))‖ < ε := by
  have hb_le : b ≤ Real.pi - b := by linarith
  have h_ev : ∀ c₁ c₂ : Bool, ∀ᶠ t : ℝ in Filter.cocompact ℝ,
      ∀ zeta ∈ Metric.closedBall (0 : ℂ) Y,
        ‖∫ x in b..(Real.pi - b),
          H x * trigFn c₁ (zeta * (Real.pi - 2 * x)) * trigFn c₂ (2 * (t : ℂ) * (x : ℂ))‖ <
          ε / 4 :=
    fun c₁ c₂ ↦ tendsto_uniform_closedBall_trigFn c₁ c₂ hb0 hbpi hY hH (ε / 4) (by linarith)
  have hall := ((h_ev true true).and ((h_ev false true).and
    ((h_ev true false).and (h_ev false false))))
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hall
  obtain ⟨K, hK_comp, hK⟩ := hall
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall 0
  refine ⟨max R 0 + 1, by linarith [le_max_right R 0], fun z hz_im hz_re ↦ ?_⟩
  have hnot_mem : z.re ∉ K := by
    intro hmem
    have h1 : dist z.re 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
    rw [Real.dist_eq, sub_zero] at h1
    have hR_le : R ≤ max R 0 := le_max_left R 0
    linarith
  obtain ⟨h11, h01, h10, h00⟩ := hK hnot_mem
  let zeta : ℂ := (z.im : ℂ) * Complex.I
  have hzeta_mem : zeta ∈ Metric.closedBall (0 : ℂ) Y := by
    rw [Metric.mem_closedBall, dist_zero_right]
    simpa [zeta] using hz_im
  have hz_eq : z = (z.re : ℂ) + zeta := by
    simp [zeta]
  have hint_prod (c₁ c₂ : Bool) : IntervalIntegrable
      (fun x ↦ H x * trigFn c₁ (zeta * (Real.pi - 2 * x)) *
        trigFn c₂ (2 * (z.re : ℂ) * (x : ℂ)))
      MeasureTheory.volume b (Real.pi - b) := by
    have hcont1 : Continuous (fun x : ℝ ↦ trigFn c₁ (zeta * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by
      cases c₁ <;> simp only [trigFn_false, trigFn_true] <;> fun_prop
    have hcont2 : Continuous (fun x : ℝ ↦ trigFn c₂ (2 * (z.re : ℂ) * (x : ℂ))) := by
      cases c₂ <;> simp only [trigFn_false, trigFn_true] <;> fun_prop
    have hb : MeasureTheory.IntegrableOn
        (fun x ↦ H x * trigFn c₁ (zeta * (Real.pi - 2 * x)) *
          trigFn c₂ (2 * (z.re : ℂ) * (x : ℂ))) (Set.Icc b (Real.pi - b)) := by
      refine (hH.norm.mul_const (Real.exp (‖zeta‖ * Real.pi))).mono'
        ((hH.aestronglyMeasurable.mul hcont1.aestronglyMeasurable).mul
          hcont2.aestronglyMeasurable) ?_
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [norm_mul, norm_mul]
      have ht2 : ‖trigFn c₂ (2 * (z.re : ℂ) * (x : ℂ))‖ ≤ 1 := by
        have harg2 : 2 * (z.re : ℂ) * (x : ℂ) = ((2 * z.re * x : ℝ) : ℂ) := by push_cast; ring
        rw [harg2]; exact norm_trigFn_real_le_one c₂ (2 * z.re * x)
      have ht1 : ‖trigFn c₁ (zeta * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤
          Real.exp (‖zeta‖ * Real.pi) := by
        refine (norm_trigFn_le_exp_abs_im c₁ _).trans (Real.exp_le_exp.mpr ?_)
        have him : |(zeta * ((Real.pi : ℂ) - 2 * (x : ℂ))).im| = |zeta.im| * |Real.pi - 2 * x| := by
          simp [Complex.mul_im, abs_mul]
        rw [him]
        have habs : |Real.pi - 2 * x| ≤ Real.pi :=
          abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
        calc |zeta.im| * |Real.pi - 2 * x| ≤ ‖zeta‖ * |Real.pi - 2 * x| := by
              gcongr; exact Complex.abs_im_le_norm zeta
          _ ≤ ‖zeta‖ * Real.pi := by gcongr
      calc ‖H x‖ * ‖trigFn c₁ (zeta * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ *
            ‖trigFn c₂ (2 * (z.re : ℂ) * (x : ℂ))‖
          ≤ ‖H x‖ * Real.exp (‖zeta‖ * Real.pi) * 1 := by gcongr
        _ = ‖H x‖ * Real.exp (‖zeta‖ * Real.pi) := mul_one _
    exact (hb.mono_set (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
  have hcos_le : ‖Complex.cos ((z.re * Real.pi : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_le : ‖Complex.sin ((z.re * Real.pi : ℝ) : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  let I11 := ∫ x in b..(Real.pi - b),
    H x * trigFn true (zeta * (Real.pi - 2 * x)) * trigFn true (2 * (z.re : ℂ) * (x : ℂ))
  let I01 := ∫ x in b..(Real.pi - b),
    H x * trigFn false (zeta * (Real.pi - 2 * x)) * trigFn true (2 * (z.re : ℂ) * (x : ℂ))
  let I10 := ∫ x in b..(Real.pi - b),
    H x * trigFn true (zeta * (Real.pi - 2 * x)) * trigFn false (2 * (z.re : ℂ) * (x : ℂ))
  let I00 := ∫ x in b..(Real.pi - b),
    H x * trigFn false (zeta * (Real.pi - 2 * x)) * trigFn false (2 * (z.re : ℂ) * (x : ℂ))
  cases isCos
  · have h_decomp : (∫ x in b..(Real.pi - b), H x * trigFn false (z * (Real.pi - 2 * x))) =
        Complex.sin ((z.re * Real.pi : ℝ) : ℂ) * I11 +
          Complex.cos ((z.re * Real.pi : ℝ) : ℂ) * I01 +
          (-Complex.cos ((z.re * Real.pi : ℝ) : ℂ)) * I10 +
          Complex.sin ((z.re * Real.pi : ℝ) : ℂ) * I00 := by
      simp only [I11, I01, I10, I00, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint_prod true true).const_mul _)
          ((hint_prod false true).const_mul _),
        ← intervalIntegral.integral_add
          (((hint_prod true true).const_mul _).add ((hint_prod false true).const_mul _))
          ((hint_prod true false).const_mul _),
        ← intervalIntegral.integral_add
          ((((hint_prod true true).const_mul _).add ((hint_prod false true).const_mul _)).add
            ((hint_prod true false).const_mul _))
          ((hint_prod false false).const_mul _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have heq_x : H x * trigFn false (z * ((Real.pi : ℂ) - 2 * (x : ℂ))) =
          H x * trigFn false (((z.re : ℂ) + zeta) * ((Real.pi : ℂ) - 2 * (x : ℂ))) := by
        rw [← hz_eq]
      rw [heq_x, trigFn_mul_sub_expand false]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
    rw [h_decomp]
    exact norm_lincomb4_lt hsin_le hcos_le (by simpa using hcos_le) hsin_le
      (h11 zeta hzeta_mem) (h01 zeta hzeta_mem) (h10 zeta hzeta_mem) (h00 zeta hzeta_mem)
  · have h_decomp : (∫ x in b..(Real.pi - b), H x * trigFn true (z * (Real.pi - 2 * x))) =
        Complex.cos ((z.re * Real.pi : ℝ) : ℂ) * I11 +
          (-Complex.sin ((z.re * Real.pi : ℝ) : ℂ)) * I01 +
          Complex.sin ((z.re * Real.pi : ℝ) : ℂ) * I10 +
          Complex.cos ((z.re * Real.pi : ℝ) : ℂ) * I00 := by
      simp only [I11, I01, I10, I00, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint_prod true true).const_mul _)
          ((hint_prod false true).const_mul _),
        ← intervalIntegral.integral_add
          (((hint_prod true true).const_mul _).add ((hint_prod false true).const_mul _))
          ((hint_prod true false).const_mul _),
        ← intervalIntegral.integral_add
          ((((hint_prod true true).const_mul _).add ((hint_prod false true).const_mul _)).add
            ((hint_prod true false).const_mul _))
          ((hint_prod false false).const_mul _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have heq_x : H x * trigFn true (z * ((Real.pi : ℂ) - 2 * (x : ℂ))) =
          H x * trigFn true (((z.re : ℂ) + zeta) * ((Real.pi : ℂ) - 2 * (x : ℂ))) := by
        rw [← hz_eq]
      rw [heq_x, trigFn_mul_sub_expand true]; simp only [↓reduceIte]; ring
    rw [h_decomp]
    exact norm_lincomb4_lt hcos_le (by simpa using hsin_le) hsin_le hcos_le
      (h11 zeta hzeta_mem) (h01 zeta hzeta_mem) (h10 zeta hzeta_mem) (h00 zeta hzeta_mem)

lemma eventually_norm_charFun_sub_lt_strip
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q)
    (m j : Fin 2) {Y ε : ℝ} (hY : 0 ≤ Y) (hε : 0 < ε) :
    ∃ X : ℝ, 0 ≤ X ∧ ∀ z : ℂ, |z.im| ≤ Y → X ≤ |z.re| →
      ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖ < ε := by
  have hpi := Real.pi_pos
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hK := (integrableOn_kernelK (by linarith) (by linarith) hP hQ m).mono_set hsub
  have hG := (integrableOn_kernelG (by linarith) (by linarith) hP hQ m).mono_set hsub
  obtain ⟨X1, hX1_0, hX1⟩ := tendsto_strip_integral_trigFn true
    (by linarith) (by linarith) hY (half_pos hε) hK
  obtain ⟨X2, hX2_0, hX2⟩ := tendsto_strip_integral_trigFn false
    (by linarith) (by linarith) hY (half_pos hε) hG
  obtain ⟨X3, hX3_0, hX3⟩ := tendsto_strip_integral_trigFn false
    (by linarith) (by linarith) hY (half_pos hε) hK
  obtain ⟨X4, hX4_0, hX4⟩ := tendsto_strip_integral_trigFn true
    (by linarith) (by linarith) hY (half_pos hε) hG
  refine ⟨max (max X1 X2) (max X3 X4),
    le_trans hX1_0 (le_trans (le_max_left _ _) (le_max_left _ _)), fun z hz_im hz_re ↦ ?_⟩
  have h1 : X1 ≤ |z.re| :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz_re
  have h2 : X2 ≤ |z.re| :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz_re
  have h3 : X3 ≤ |z.re| :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz_re
  have h4 : X4 ≤ |z.re| :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz_re
  fin_cases j
  · change ‖charFun P Q a₁ a₂ m 0 z - unperturbedCharFun 0 z‖ < ε
    rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ, charIntegral1_def,
      unperturbedCharFun_zero]
    have heq : Complex.sin (z * Real.pi) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ m x * Complex.cos (z * (Real.pi - 2 * x))) -
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ m x * Complex.sin (z * (Real.pi - 2 * x))) -
        Complex.sin (z * Real.pi) =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x))) -
        ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x)) := by
      simp only [trigFn_true, trigFn_false]; ring
    rw [heq]
    calc ‖(∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x))) -
          ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x))‖
        ≤ ‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x))‖ +
          ‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x))‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hX1 z hz_im h1) (hX2 z hz_im h2)
      _ = ε := add_halves ε
  · change ‖charFun P Q a₁ a₂ m 1 z - unperturbedCharFun 1 z‖ < ε
    rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ, charIntegral2_def,
      unperturbedCharFun_one]
    have heq : -Complex.cos (z * Real.pi) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ m x * Complex.sin (z * (Real.pi - 2 * x))) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ m x * Complex.cos (z * (Real.pi - 2 * x))) -
        (-Complex.cos (z * Real.pi)) =
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x))) +
        ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x)) := by
      simp only [trigFn_true, trigFn_false]; ring
    rw [heq]
    calc ‖(∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x))) +
          ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x))‖
        ≤ ‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * trigFn false (z * (Real.pi - 2 * x))‖ +
          ‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * trigFn true (z * (Real.pi - 2 * x))‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add (hX3 z hz_im h3) (hX4 z hz_im h4)
      _ = ε := add_halves ε

private lemma quarter_exp_abs_im_le_norm_unperturbed (j : Fin 2) {z : ℂ} (hy : 1 ≤ |z.im|) :
    (1 / 4) * Real.exp (|z.im| * Real.pi) ≤ ‖unperturbedCharFun j z‖ := by
  have hpi := Real.pi_pos
  have hy_pi : 1 ≤ |z.im| * Real.pi := by nlinarith [Real.two_le_pi]
  have hsinh : (1 / 4) * Real.exp (|z.im| * Real.pi) ≤ |Real.sinh (z.im * Real.pi)| := by
    have hsinh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sinh t := by
      intro t ht
      rw [Real.sinh_eq]
      have := Real.exp_le_exp.mpr (by linarith : -t ≤ t)
      linarith
    have habs : |Real.sinh (z.im * Real.pi)| = Real.sinh (|z.im| * Real.pi) := by
      rcases le_or_gt 0 z.im with hy0 | hy0
      · rw [abs_of_nonneg hy0, abs_of_nonneg (hsinh_nonneg _ (by positivity))]
      · rw [abs_of_neg hy0, neg_mul, Real.sinh_neg]
        exact abs_of_neg (by
          rw [Real.sinh_eq]
          have := Real.exp_lt_exp.mpr (by nlinarith : z.im * Real.pi < -(z.im * Real.pi))
          linarith)
    rw [habs, Real.sinh_eq]
    have hexp_neg : Real.exp (-(|z.im| * Real.pi)) ≤ (1 / 2) * Real.exp (|z.im| * Real.pi) := by
      have h1 : Real.exp (-(|z.im| * Real.pi)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have h2 : 2 ≤ Real.exp (|z.im| * Real.pi) :=
        le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) (Real.exp_le_exp.mpr hy_pi)
      linarith
    linarith
  have harg : z * Real.pi = (z.re * Real.pi : ℝ) + (z.im * Real.pi : ℝ) * Complex.I := by
    apply Complex.ext <;> simp
  fin_cases j
  · change (1 / 4) * Real.exp (|z.im| * Real.pi) ≤ ‖unperturbedCharFun 0 z‖
    rw [unperturbedCharFun_zero]
    have hnsq : (Real.sinh (z.im * Real.pi)) ^ 2 ≤ ‖Complex.sin (z * Real.pi)‖ ^ 2 := by
      rw [harg, norm_sq_sin_add_mul_I]
      linarith [sq_nonneg (Real.sin (z.re * Real.pi))]
    have habs_le : |Real.sinh (z.im * Real.pi)| ≤ ‖Complex.sin (z * Real.pi)‖ := by
      rw [← sq_abs] at hnsq
      nlinarith [abs_nonneg (Real.sinh (z.im * Real.pi)), norm_nonneg (Complex.sin (z * Real.pi))]
    exact hsinh.trans habs_le
  · change (1 / 4) * Real.exp (|z.im| * Real.pi) ≤ ‖unperturbedCharFun 1 z‖
    rw [unperturbedCharFun_one, norm_neg]
    have hnsq : (Real.sinh (z.im * Real.pi)) ^ 2 ≤ ‖Complex.cos (z * Real.pi)‖ ^ 2 := by
      rw [harg, norm_sq_cos_add_mul_I]
      linarith [sq_nonneg (Real.cos (z.re * Real.pi))]
    have habs_le : |Real.sinh (z.im * Real.pi)| ≤ ‖Complex.cos (z * Real.pi)‖ := by
      rw [← sq_abs] at hnsq
      nlinarith [abs_nonneg (Real.sinh (z.im * Real.pi)), norm_nonneg (Complex.cos (z * Real.pi))]
    exact hsinh.trans habs_le

lemma eventually_rouche_large_sphere
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2) :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ z ∈ Metric.sphere (0 : ℂ) ((N : ℝ) + (1 - (j : ℝ)) / 2),
        ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖ < ‖unperturbedCharFun j z‖ := by
  have hpi := Real.pi_pos
  have ha₁_pos : 0 < a₁ := by linarith
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hK := (integrableOn_kernelK (by linarith) (by linarith) hP hQ m).mono_set hsub
  have hG := (integrableOn_kernelG (by linarith) (by linarith) hP hQ m).mono_set hsub
  have hexp_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖ ≤
        C * Real.exp (|z.im| * (Real.pi - a₁)) := by
    fin_cases j
    · obtain ⟨C, hC0, hC⟩ := norm_charIntegral1_sub_sin_le (by linarith) (by linarith) hK hG
      refine ⟨C, hC0, fun z ↦ ?_⟩
      change ‖charFun P Q a₁ a₂ m 0 z - unperturbedCharFun 0 z‖ ≤ _
      rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ, unperturbedCharFun_zero]
      have harg : Real.pi - 2 * (a₁ / 2) = Real.pi - a₁ := by ring
      simpa [harg] using hC z
    · obtain ⟨C, hC0, hC⟩ := norm_charIntegral2_add_cos_le (by linarith) (by linarith) hK hG
      refine ⟨C, hC0, fun z ↦ ?_⟩
      change ‖charFun P Q a₁ a₂ m 1 z - unperturbedCharFun 1 z‖ ≤ _
      rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ, unperturbedCharFun_one, sub_neg_eq_add]
      have harg : Real.pi - 2 * (a₁ / 2) = Real.pi - a₁ := by ring
      simpa [harg] using hC z
  obtain ⟨C, hC0, hC⟩ := hexp_bound
  let Y : ℝ := max 1 (Real.log (4 * C + 1) / a₁)
  have hY1 : 1 ≤ Y := le_max_left _ _
  obtain ⟨X, hX0, hX⟩ := eventually_norm_charFun_sub_lt_strip
    ha₁ ha₁₂ ha₂pi hP hQ m j (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (X + Y + 2)
  rw [Filter.eventually_atTop]
  refine ⟨max N₀ 1, fun N hN z hz ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN_ge : X + Y + 2 ≤ (N : ℝ) := hN₀.trans (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
  by_cases hy : Y ≤ |z.im|
  · have h_unp := quarter_exp_abs_im_le_norm_unperturbed j (hY1.trans hy)
    have h_exp_a : 4 * C < Real.exp (|z.im| * a₁) := by
      have hlog : Real.log (4 * C + 1) ≤ |z.im| * a₁ := by
        have h1 : Real.log (4 * C + 1) ≤ Y * a₁ := (div_le_iff₀ ha₁_pos).mp (le_max_right _ _)
        have h2 : Y * a₁ ≤ |z.im| * a₁ := mul_le_mul_of_nonneg_right hy ha₁_pos.le
        linarith
      calc 4 * C < 4 * C + 1 := by linarith
        _ = Real.exp (Real.log (4 * C + 1)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp (|z.im| * a₁) := Real.exp_le_exp.mpr hlog
    have h_split : Real.exp (|z.im| * Real.pi) =
        Real.exp (|z.im| * a₁) * Real.exp (|z.im| * (Real.pi - a₁)) := by
      rw [← Real.exp_add]; ring_nf
    calc ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖
        ≤ C * Real.exp (|z.im| * (Real.pi - a₁)) := hC z
      _ < ((1 / 4) * Real.exp (|z.im| * a₁)) * Real.exp (|z.im| * (Real.pi - a₁)) := by
          gcongr; linarith
      _ = (1 / 4) * Real.exp (|z.im| * Real.pi) := by rw [h_split]; ring
      _ ≤ ‖unperturbedCharFun j z‖ := h_unp
  · push Not at hy
    have hz_norm : ‖z‖ = (N : ℝ) + (1 - (j : ℝ)) / 2 := by
      simpa [dist_zero_right] using hz
    have hj_le : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
    have hx_ge : X ≤ |z.re| := by
      have htri : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      linarith
    calc ‖charFun P Q a₁ a₂ m j z - unperturbedCharFun j z‖
        < 1 / 2 := hX z hy.le hx_ge
      _ ≤ ‖unperturbedCharFun j z‖ := half_le_norm_unperturbedCharFun_large_sphere j hN1 hz

end Papers.arxiv_2308_08439
