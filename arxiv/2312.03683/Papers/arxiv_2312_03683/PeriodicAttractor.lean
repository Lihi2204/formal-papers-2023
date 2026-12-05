module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Fotopoulos, Nikos I. Karachalios,
   Vassilis Koukouloyannis, Paris Kyriazopoulos, Kostas Vetas, "The discrete nonlinear
   Schr\"odinger equation with linear gain and nonlinear loss: the infinite lattice with nonzero
   boundary conditions and its finite dimensional approximations", arXiv:2312.03683 (v1),
   https://arxiv.org/abs/2312.03683. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03683.Defs
public import PaperLib.Dynamics.Semigroup.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Dynamics.OmegaLimit

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Dynamics.Semigroup.GlobalAttractor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Global Attractor for the Periodic DNLS Lattice

Formalization of Section 3, Theorem 3.1 Part 1 of
Fotopoulos–Karachalios–Koukouloyannis–Kyriazopoulos–Vetas (`arXiv:2312.03683v1`), establishing:

- `C¹`-regularity and discrete integration by parts for the periodic DNLS vector field;
- the power balance law, conservative power conservation (`γ = δ = 0`), and the Bernoulli
  differential inequality for the spatially averaged power `P_a[u]` and weighted `ℓ²_per`-norm;
- global forward existence, uniqueness, and continuity of the periodic DNLS semiflow
  `perDNLSFlow`;
- the asymptotic `limsup` bound on `P_a[u(t)]`, compact absorbing balls, ultimate dissipativity,
  asymptotic compactness, and existence and uniqueness of the compact global attractor in
  `PerSpace N`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2312_03683

open scoped BigOperators ComplexConjugate
open Filter Topology Set Metric PaperLib

/-! ### Smoothness and Discrete Integration by Parts -/

/-- The periodic DNLS vector field `perDNLSVF k γ δ` is continuously differentiable (`C¹`)
on `PerSpace N`. -/
theorem contDiff_perDNLSVF {N : ℕ} [NeZero N] (k γ δ : ℝ) :
    ContDiff ℝ 1 (perDNLSVF (N := N) k γ δ) := by
  have hproj : ∀ m : ZMod N, ContDiff ℝ 1 (fun u : PerSpace N ↦ u m) := fun m ↦
    ((EuclideanSpace.proj (𝕜 := ℂ) m).restrictScalars ℝ).contDiff
  have hcoord : ∀ n : ZMod N, ContDiff ℝ 1 (fun u : PerSpace N ↦ perDNLSVF k γ δ u n) := by
    intro n
    have hfun : (fun u : PerSpace N ↦ perDNLSVF k γ δ u n) =
        fun u ↦ Complex.I * ((k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))) +
          Complex.I * (u n * Complex.conjCLE (u n) * u n) +
          (γ : ℂ) * u n +
          (δ : ℂ) * (u n * Complex.conjCLE (u n) * u n) := by
      ext u
      simp only [perDNLSVF_apply, perLaplacian_apply, cubicNL_eq_mul_conj]
      rfl
    rw [hfun]
    have hc : ContDiff ℝ 1 (fun u : PerSpace N ↦ u n * Complex.conjCLE (u n) * u n) :=
      ((hproj n).mul (Complex.conjCLE.contDiff.comp (hproj n))).mul (hproj n)
    have hlap : ContDiff ℝ 1
        (fun u : PerSpace N ↦ (k : ℂ) * (u (n + 1) - 2 * u n + u (n - 1))) :=
      contDiff_const.mul (((hproj (n + 1)).sub (contDiff_const.mul (hproj n))).add
        (hproj (n - 1)))
    exact (((contDiff_const.mul hlap).add (contDiff_const.mul hc)).add
      (contDiff_const.mul (hproj n))).add (contDiff_const.mul hc)
  have hpi : ContDiff ℝ 1 (fun u : PerSpace N ↦ fun n : ZMod N ↦ perDNLSVF k γ δ u n) :=
    contDiff_pi.mpr hcoord
  have heq : perDNLSVF (N := N) k γ δ =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N ↦ ℂ)).symm ∘
        fun u : PerSpace N ↦ fun n : ZMod N ↦ perDNLSVF k γ δ u n := by
    ext u n
    rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ZMod N ↦ ℂ)).symm.contDiff.comp hpi

/-- Discrete integration by parts for the periodic Laplacian on `ZMod N`:
`∑ n, (Δ_d u)_n conj(u_n) = -k ∑ n, |u_{n+1} - u_n|²`. -/
theorem perLaplacian_inner_eq {N : ℕ} [NeZero N] (k : ℝ) (u : PerSpace N) :
    ∑ n : ZMod N, perLaplacian k u n * conj (u n) =
      -(k : ℂ) * ∑ n : ZMod N, ((‖u (n + 1) - u n‖ ^ 2 : ℝ) : ℂ) := by
  have hsplit : ∑ n : ZMod N, perLaplacian k u n * conj (u n) =
      (k : ℂ) * (∑ n : ZMod N, (u (n + 1) - u n) * conj (u n) -
        ∑ n : ZMod N, (u n - u (n - 1)) * conj (u n)) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [perLaplacian_apply]
    ring
  have hshift : ∑ n : ZMod N, (u n - u (n - 1)) * conj (u n) =
      ∑ n : ZMod N, (u (n + 1) - u n) * conj (u (n + 1)) := by
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)).symm _ _ fun n ↦ ?_
    simp [Equiv.addRight_symm_apply, sub_eq_add_neg]
  rw [hsplit, hshift, ← Finset.sum_sub_distrib, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hconj : ((‖u (n + 1) - u n‖ ^ 2 : ℝ) : ℂ) =
      (u (n + 1) - u n) * conj (u (n + 1) - u n) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hconj, map_sub]
  ring

/-- The discrete periodic Laplacian contributes zero to the real power balance:
`∑ n, Re(i (Δ_d u)_n conj(u_n)) = 0`. -/
theorem sum_re_I_mul_perLaplacian_mul_conj {N : ℕ} [NeZero N] (k : ℝ) (u : PerSpace N) :
    ∑ n : ZMod N, (Complex.I * perLaplacian k u n * conj (u n)).re = 0 := by
  have h1 : ∑ n : ZMod N, (Complex.I * perLaplacian k u n * conj (u n)).re =
      (Complex.I * ∑ n : ZMod N, perLaplacian k u n * conj (u n)).re := by
    rw [Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mul_assoc]
  rw [h1, perLaplacian_inner_eq]
  have hreal : -(k : ℂ) * ∑ n : ZMod N, ((‖u (n + 1) - u n‖ ^ 2 : ℝ) : ℂ) =
      ((-k * ∑ n : ZMod N, ‖u (n + 1) - u n‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hreal, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

/-! ### Power Balance Law and Conservation -/

private lemma hasDerivWithinAt_norm_sq_complex {z : ℝ → ℂ} {dz : ℂ} {I : Set ℝ} {t : ℝ}
    (hz : HasDerivWithinAt z dz I t) :
    HasDerivWithinAt (fun s ↦ ‖z s‖ ^ 2) (2 * (dz * conj (z t)).re) I t := by
  have hre : HasDerivWithinAt (fun s ↦ (z s).re) dz.re I t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have him : HasDerivWithinAt (fun s ↦ (z s).im) dz.im I t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hz
  have hsq : (fun s ↦ ‖z s‖ ^ 2) = fun s ↦ (z s).re ^ 2 + (z s).im ^ 2 := by
    ext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hsq]
  have hd := (hre.pow 2).add (him.pow 2)
  convert hd using 1
  simp only [Nat.cast_ofNat, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivWithinAt_sum_norm_sq {N : ℕ} [NeZero N] {k γ δ : ℝ}
    {u : ℝ → PerSpace N} {I : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (perDNLSVF k γ δ (u t)) I t) :
    HasDerivWithinAt (fun s ↦ ∑ n : ZMod N, ‖u s n‖ ^ 2)
      (2 * γ * ∑ n : ZMod N, ‖u t n‖ ^ 2 + 2 * δ * ∑ n : ZMod N, ‖u t n‖ ^ 4) I t := by
  have hterm : ∀ n : ZMod N,
      HasDerivWithinAt (fun s ↦ ‖u s n‖ ^ 2)
        (2 * (perDNLSVF k γ δ (u t) n * conj (u t n)).re) I t := by
    intro n
    have hcoord : HasDerivWithinAt (fun s ↦ u s n) (perDNLSVF k γ δ (u t) n) I t := by
      simpa [Function.comp_def] using
        ((EuclideanSpace.proj n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt t hu
    exact hasDerivWithinAt_norm_sq_complex hcoord
  have hsum : HasDerivWithinAt (fun s ↦ ∑ n : ZMod N, ‖u s n‖ ^ 2)
      (∑ n : ZMod N, 2 * (perDNLSVF k γ δ (u t) n * conj (u t n)).re) I t :=
    HasDerivWithinAt.fun_sum fun n _ ↦ hterm n
  convert hsum using 1
  have hpt : ∀ n : ZMod N,
      (perDNLSVF k γ δ (u t) n * conj (u t n)).re =
        (Complex.I * perLaplacian k (u t) n * conj (u t n)).re +
          γ * ‖u t n‖ ^ 2 + δ * ‖u t n‖ ^ 4 := by
    intro n
    have hmul : u t n * conj (u t n) = ((‖u t n‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcub : cubicNL (u t n) * conj (u t n) = ((‖u t n‖ ^ 4 : ℝ) : ℂ) := by
      rw [cubicNL_def, mul_assoc, hmul]
      push_cast
      ring
    simp only [perDNLSVF_apply, add_mul, Complex.add_re]
    have h1 : (Complex.I * cubicNL (u t n) * conj (u t n)).re = 0 := by
      rw [mul_assoc, hcub, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      ring
    have h2 : ((γ : ℂ) * u t n * conj (u t n)).re = γ * ‖u t n‖ ^ 2 := by
      rw [mul_assoc, hmul]
      norm_cast
    have h3 : ((δ : ℂ) * cubicNL (u t n) * conj (u t n)).re = δ * ‖u t n‖ ^ 4 := by
      rw [mul_assoc, hcub]
      norm_cast
    rw [h1, h2, h3]
    ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib,
    sum_re_I_mul_perLaplacian_mul_conj k (u t), zero_add, ← Finset.mul_sum]
  ring

/-- Power balance law for the `h`-weighted `ℓ²_per`-norm squared along a periodic DNLS solution. -/
theorem hasDerivWithinAt_perL2Norm_sq {N : ℕ} [NeZero N] {k γ δ h : ℝ} (hh : 0 ≤ h)
    {u : ℝ → PerSpace N} {I : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (perDNLSVF k γ δ (u t)) I t) :
    HasDerivWithinAt (fun s ↦ perL2Norm h (u s) ^ 2)
      (2 * γ * perL2Norm h (u t) ^ 2 + 2 * δ * h * ∑ n : ZMod N, ‖u t n‖ ^ 4) I t := by
  have hfun : (fun s ↦ perL2Norm h (u s) ^ 2) = fun s ↦ h * ∑ n : ZMod N, ‖u s n‖ ^ 2 := by
    ext s
    exact perL2Norm_sq hh (u s)
  rw [hfun]
  have hd := (hasDerivWithinAt_sum_norm_sq hu).const_mul h
  convert hd using 1
  rw [perL2Norm_sq hh (u t)]
  ring

/-- `HasDerivAt` form of the power balance law for `perL2Norm h (u s) ^ 2`. -/
theorem hasDerivAt_perL2Norm_sq {N : ℕ} [NeZero N] {k γ δ h : ℝ} (hh : 0 ≤ h)
    {u : ℝ → PerSpace N} {t : ℝ}
    (hu : HasDerivAt u (perDNLSVF k γ δ (u t)) t) :
    HasDerivAt (fun s ↦ perL2Norm h (u s) ^ 2)
      (2 * γ * perL2Norm h (u t) ^ 2 + 2 * δ * h * ∑ n : ZMod N, ‖u t n‖ ^ 4) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢
  exact hasDerivWithinAt_perL2Norm_sq hh hu

/-- Conservative DNLS power conservation: when `γ = 0` and `δ = 0`, `perL2Norm h (u t) ^ 2`
is constant along any solution on a convex time set `I` containing `0`. -/
theorem perL2Norm_sq_conserved {N : ℕ} [NeZero N] {k h : ℝ} (hh : 0 ≤ h)
    {u : ℝ → PerSpace N} {I : Set ℝ} (hI : Convex ℝ I) (h0 : (0 : ℝ) ∈ I)
    (hu : ∀ t ∈ I, HasDerivWithinAt u (perDNLSVF k 0 0 (u t)) I t) :
    ∀ t ∈ I, perL2Norm h (u t) ^ 2 = perL2Norm h (u 0) ^ 2 := by
  have hd : ∀ t ∈ I, HasDerivWithinAt (fun s ↦ perL2Norm h (u s) ^ 2) 0 I t := by
    intro t ht
    simpa using hasDerivWithinAt_perL2Norm_sq hh (hu t ht)
  intro t ht
  exact hI.is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hd s hs).hasFDerivWithinAt.differentiableWithinAt)
    (fun s hs ↦ by
      by_cases hacc : UniqueDiffWithinAt ℝ I s
      · rw [(hd s hs).hasFDerivWithinAt.fderivWithin hacc]
        simp
      · simp [fderivWithin_zero_of_not_uniqueDiffWithinAt hacc])
    ht h0

/-- Power balance law for the spatially averaged power `avgPower (u s)`. -/
theorem hasDerivWithinAt_avgPower {N : ℕ} [NeZero N] {k γ δ : ℝ}
    {u : ℝ → PerSpace N} {I : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u (perDNLSVF k γ δ (u t)) I t) :
    HasDerivWithinAt (fun s ↦ avgPower (u s))
      (2 * γ * avgPower (u t) + 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u t n‖ ^ 4) I t := by
  have hfun : (fun s ↦ avgPower (u s)) = fun s ↦ (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 2 := by
    ext s
    exact avgPower_def (u s)
  rw [hfun]
  have hd := (hasDerivWithinAt_sum_norm_sq hu).const_mul (1 / (N : ℝ))
  convert hd using 1
  rw [avgPower_def (u t)]
  ring

/-- `HasDerivAt` form of the power balance law for `avgPower (u s)`. -/
theorem hasDerivAt_avgPower {N : ℕ} [NeZero N] {k γ δ : ℝ}
    {u : ℝ → PerSpace N} {t : ℝ}
    (hu : HasDerivAt u (perDNLSVF k γ δ (u t)) t) :
    HasDerivAt (fun s ↦ avgPower (u s))
      (2 * γ * avgPower (u t) + 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u t n‖ ^ 4) t := by
  rw [← hasDerivWithinAt_univ] at hu ⊢
  exact hasDerivWithinAt_avgPower hu

/-! ### Cauchy–Schwarz and Bernoulli Differential Inequality -/

/-- Discrete Cauchy–Schwarz inequality on `ZMod N`:
`(∑ n, ‖u n‖²)² ≤ N ∑ n, ‖u n‖⁴`. -/
theorem sq_sum_norm_sq_le {N : ℕ} [NeZero N] (u : PerSpace N) :
    (∑ n : ZMod N, ‖u n‖ ^ 2) ^ 2 ≤ (N : ℝ) * ∑ n : ZMod N, ‖u n‖ ^ 4 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod N))
    (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖u n‖ ^ 2)
  simpa [ZMod.card, ← pow_mul, show (2 : ℕ) * 2 = 4 by rfl] using h

/-- Bernoulli differential inequality upper bound on the derivative of `avgPower`:
for `δ < 0`, `2 γ P_a[u] + (2 δ / N) ∑ ‖u_n‖⁴ ≤ 2 γ P_a[u] - 2 (-δ) P_a[u]²`. -/
theorem avgPower_deriv_le_bernoulli {N : ℕ} [NeZero N] {γ δ : ℝ} (hδ : δ < 0)
    (u : PerSpace N) :
    2 * γ * avgPower u + 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 4 ≤
      2 * γ * avgPower u - 2 * (-δ) * avgPower u ^ 2 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hcs := sq_sum_norm_sq_le u
  have hpow : avgPower u ^ 2 ≤ (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 4 := by
    rw [avgPower_def]
    have hdiv : ((1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 2) ^ 2 =
        (∑ n : ZMod N, ‖u n‖ ^ 2) ^ 2 / (N : ℝ) ^ 2 := by ring
    rw [hdiv, one_div, inv_mul_eq_div, div_le_div_iff₀ (sq_pos_of_pos hN) hN]
    nlinarith [hcs]
  have hneg : 2 * δ * ((1 / (N : ℝ)) * ∑ n : ZMod N, ‖u n‖ ^ 4) ≤ 2 * δ * avgPower u ^ 2 :=
    mul_le_mul_of_nonpos_left hpow (by linarith)
  linarith

private lemma avgPower_pos_iff_ne_zero {N : ℕ} [NeZero N] (u : PerSpace N) :
    0 < avgPower u ↔ u ≠ 0 := by
  rw [avgPower_eq_norm_sq_div]
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [div_pos_iff_of_pos_right hN, sq_pos_iff, norm_ne_zero_iff]

/-- Along any periodic DNLS solution on `[0, t]` with `δ < 0` and nonzero initial data `u 0 ≠ 0`,
the spatially averaged power remains strictly positive throughout `[0, t]`. -/
theorem avgPower_pos_on_Icc {N : ℕ} [NeZero N] {k γ δ : ℝ} (hδ : δ < 0)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hu0 : u 0 ≠ 0) :
    ∀ s ∈ Icc 0 t, 0 < avgPower (u s) := by
  have hcont : ContinuousOn (fun s ↦ ‖u s‖) (Icc 0 t) :=
    ContinuousOn.norm fun s hs ↦ (hu s hs).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set c : ℝ := 2 * γ + 2 * δ * M ^ 2
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * s) * avgPower (u s)
  have hg_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt g
        (Real.exp (-c * s) *
          (2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4 -
            2 * δ * M ^ 2 * avgPower (u s)))
        (Icc 0 t) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c))
        (Icc 0 t) s := by
      have := (((hasDerivAt_id s).const_mul (-c)).exp).hasDerivWithinAt (s := Icc 0 t)
      simpa [mul_comm] using this
    have hd := hexp.mul (hasDerivWithinAt_avgPower (hu s hs))
    convert hd using 1
    simp only [c]
    ring
  have hg_nonneg : ∀ s ∈ Icc 0 t,
      0 ≤ Real.exp (-c * s) *
        (2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4 -
          2 * δ * M ^ 2 * avgPower (u s)) := by
    intro s hs
    have hnorm : ‖u s‖ ≤ M := by
      have := hM s hs
      rwa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    have h4 : ∑ n : ZMod N, ‖u s n‖ ^ 4 ≤ M ^ 2 * ∑ n : ZMod N, ‖u s n‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      have hcoord : ‖u s n‖ ≤ M := (PiLp.norm_apply_le (u s) n).trans hnorm
      have hsq : ‖u s n‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (u s n)]) hcoord
      have hpow4 : ‖u s n‖ ^ 4 = ‖u s n‖ ^ 2 * ‖u s n‖ ^ 2 := by ring
      rw [hpow4]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have h4' : (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4 ≤ M ^ 2 * avgPower (u s) := by
      rw [avgPower_def]
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      linarith
    have hbrack : 0 ≤ 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4 -
        2 * δ * M ^ 2 * avgPower (u s) := by
      have := mul_le_mul_of_nonpos_left h4' (by linarith : 2 * δ ≤ 0)
      linarith
    exact mul_nonneg (Real.exp_pos _).le hbrack
  have hmono : MonotoneOn g (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ hg_nonneg s (interior_subset hs))
  intro s hs
  have hle : g 0 ≤ g s := hmono ⟨le_rfl, ht⟩ hs hs.1
  have hg0 : 0 < g 0 := by
    simp only [g, mul_zero, Real.exp_zero, one_mul]
    exact (avgPower_pos_iff_ne_zero (u 0)).mpr hu0
  have hgs : 0 < g s := lt_of_lt_of_le hg0 hle
  exact pos_of_mul_pos_right hgs (Real.exp_pos _).le

/-- Along any periodic DNLS solution on `[0, t]` with `δ < 0` and zero initial data `u 0 = 0`,
the spatially averaged power remains zero throughout `[0, t]`. -/
theorem avgPower_eq_zero_of_zero {N : ℕ} [NeZero N] {k γ δ : ℝ} (hδ : δ < 0)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hu0 : u 0 = 0) :
    avgPower (u t) = 0 := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-2 * γ * s) * avgPower (u s)
  have hg_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt g
        (Real.exp (-2 * γ * s) * (2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4))
        (Icc 0 t) s := by
    intro s hs
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (-2 * γ * r))
        (Real.exp (-2 * γ * s) * (-2 * γ)) (Icc 0 t) s := by
      have := (((hasDerivAt_id s).const_mul (-2 * γ)).exp).hasDerivWithinAt (s := Icc 0 t)
      simpa [mul_comm] using this
    have hd := hexp.mul (hasDerivWithinAt_avgPower (hu s hs))
    convert hd using 1
    ring
  have hanti : AntitoneOn g (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      (fun s hs ↦ (hg_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hg_deriv s (interior_subset hs)).mono interior_subset)
      (fun s _ ↦ by
        refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          (Finset.sum_nonneg fun _ _ ↦ by positivity))
  have hgt : g t ≤ g 0 := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : g 0 = 0 := by
    simp [g, hu0, avgPower_eq_norm_sq_div]
  have hle : avgPower (u t) ≤ 0 := by
    have : Real.exp (-2 * γ * t) * avgPower (u t) ≤ 0 := by simpa [g] using hgt.trans_eq hg0
    exact nonpos_of_mul_nonpos_right this (Real.exp_pos _)
  exact le_antisymm hle (avgPower_nonneg (u t))

/-- Bernoulli comparison estimate for the spatially averaged power along a periodic DNLS solution
with nonzero initial data `u 0 ≠ 0`. -/
theorem avgPower_le_bernoulli_bound {N : ℕ} [NeZero N] {k γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hu0 : u 0 ≠ 0) :
    avgPower (u t) ≤
      1 / ((avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t))) := by
  have hpos : ∀ s ∈ Icc 0 t, 0 < avgPower (u s) := avgPower_pos_on_Icc hδ ht hu hu0
  let φ : ℝ → ℝ := fun s ↦ (avgPower (u s))⁻¹
  let ψ : ℝ → ℝ := fun s ↦ Real.exp (2 * γ * s) * (φ s + δ / γ)
  have hψ_deriv : ∀ s ∈ Icc 0 t,
      HasDerivWithinAt ψ
        (Real.exp (2 * γ * s) *
          (2 * γ * (φ s + δ / γ) -
            (2 * γ * avgPower (u s) + 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4) /
              avgPower (u s) ^ 2))
        (Icc 0 t) s := by
    intro s hs
    have hP := hasDerivWithinAt_avgPower (hu s hs)
    have hφ : HasDerivWithinAt φ
        (-(2 * γ * avgPower (u s) + 2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4) /
          avgPower (u s) ^ 2)
        (Icc 0 t) s := hP.inv (hpos s hs).ne'
    have hexp : HasDerivWithinAt (fun r ↦ Real.exp (2 * γ * r))
        (Real.exp (2 * γ * s) * (2 * γ)) (Icc 0 t) s := by
      have := (((hasDerivAt_id s).const_mul (2 * γ)).exp).hasDerivWithinAt (s := Icc 0 t)
      simpa [mul_comm] using this
    have hd := hexp.mul (hφ.add_const (δ / γ))
    convert hd using 1
    ring
  have hψ_mono : MonotoneOn ψ (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s hs ↦ (hψ_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ by
        refine mul_nonneg (Real.exp_pos _).le ?_
        have hPs : 0 < avgPower (u s) := hpos s (interior_subset hs)
        have hbern := avgPower_deriv_le_bernoulli (γ := γ) hδ (u s)
        have hdiv : (2 * γ * avgPower (u s) +
            2 * δ * (1 / (N : ℝ)) * ∑ n : ZMod N, ‖u s n‖ ^ 4) / avgPower (u s) ^ 2 ≤
            (2 * γ * avgPower (u s) - 2 * (-δ) * avgPower (u s) ^ 2) / avgPower (u s) ^ 2 :=
          div_le_div_of_nonneg_right hbern (sq_nonneg _)
        have hsimp : (2 * γ * avgPower (u s) - 2 * (-δ) * avgPower (u s) ^ 2) /
            avgPower (u s) ^ 2 = 2 * γ * (φ s + δ / γ) := by
          have hPne : avgPower (u s) ≠ 0 := hPs.ne'
          have hγne : γ ≠ 0 := hγ.ne'
          simp only [φ]
          field_simp [hPne, hγne]
          ring
        linarith)
  have hψ_le : ψ 0 ≤ ψ t := hψ_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hφ_le : (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) +
      (-δ / γ) * (1 - Real.exp (-2 * γ * t)) ≤ (avgPower (u t))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_left hψ_le (Real.exp_pos (-2 * γ * t)).le
    have hexp_cancel : Real.exp (-2 * γ * t) * Real.exp (2 * γ * t) = 1 := by
      rw [← Real.exp_add]
      ring_nf
      exact Real.exp_zero
    have hmul' : Real.exp (-2 * γ * t) * (φ 0 + δ / γ) ≤ φ t + δ / γ := by
      dsimp only [ψ] at hmul
      rw [mul_zero, Real.exp_zero, one_mul, ← mul_assoc, hexp_cancel, one_mul] at hmul
      exact hmul
    simp only [φ] at hmul'
    rw [neg_div]
    linarith
  have hdenom_pos : 0 < (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) +
      (-δ / γ) * (1 - Real.exp (-2 * γ * t)) := by
    have h1 : 0 < (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) :=
      mul_pos (inv_pos.mpr (hpos 0 ⟨le_rfl, ht⟩)) (Real.exp_pos _)
    have h2 : 0 ≤ (-δ / γ) * (1 - Real.exp (-2 * γ * t)) := by
      have he : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_nonneg (div_nonneg (by linarith) hγ.le) (by linarith)
    linarith
  have hinv := inv_anti₀ hdenom_pos hφ_le
  rwa [inv_inv, ← one_div] at hinv

/-- Equivalent Bernoulli comparison bound for the `h`-weighted `ℓ²_per`-norm squared
along a periodic DNLS solution with nonzero initial data `u 0 ≠ 0`. -/
theorem perL2Norm_sq_le_bernoulli_bound {N : ℕ} [NeZero N] {k γ δ h : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hu0 : u 0 ≠ 0) :
    perL2Norm h (u t) ^ 2 ≤
      γ / (γ * Real.exp (-2 * γ * t) * (perL2Norm h (u 0) ^ 2)⁻¹ +
        (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * t))) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNh : (0 : ℝ) < (N : ℝ) * h := mul_pos hN hh
  have hbern := avgPower_le_bernoulli_bound hγ hδ ht hu hu0
  rw [perL2Norm_sq_eq_mul_avgPower hh.le (u t)]
  have hmul := mul_le_mul_of_nonneg_left hbern hNh.le
  refine hmul.trans_eq ?_
  have hP0 : avgPower (u 0) ≠ 0 := ((avgPower_pos_iff_ne_zero (u 0)).mpr hu0).ne'
  rw [perL2Norm_sq_eq_mul_avgPower hh.le (u 0)]
  have hγne : γ ≠ 0 := hγ.ne'
  have hNhne : (N : ℝ) * h ≠ 0 := hNh.ne'
  field_simp [hP0, hγne, hNhne]

/-- Uniform a priori bound on `avgPower` valid for every initial datum `u 0` (including `0`):
`avgPower (u t) ≤ max (avgPower (u 0)) (criticalAmp γ δ ^ 2)`. -/
theorem avgPower_le_max_criticalAmp_sq {N : ℕ} [NeZero N] {k γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s) :
    avgPower (u t) ≤ max (avgPower (u 0)) (criticalAmp γ δ ^ 2) := by
  by_cases hu0 : u 0 = 0
  · rw [avgPower_eq_zero_of_zero hδ ht hu hu0]
    exact le_max_of_le_right (sq_nonneg _)
  · have hbern := avgPower_le_bernoulli_bound hγ hδ ht hu hu0
    set M := max (avgPower (u 0)) (criticalAmp γ δ ^ 2)
    have hMpos : 0 < M := lt_of_lt_of_le (sq_pos_of_pos (criticalAmp_pos hγ hδ)) (le_max_right _ _)
    have hP0pos : 0 < avgPower (u 0) := (avgPower_pos_iff_ne_zero (u 0)).mpr hu0
    have h1 : M⁻¹ ≤ (avgPower (u 0))⁻¹ := inv_anti₀ hP0pos (le_max_left _ _)
    have h2 : M⁻¹ ≤ -δ / γ := by
      have hcrit : M⁻¹ ≤ (criticalAmp γ δ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos (criticalAmp_pos hγ hδ)) (le_max_right _ _)
      rw [criticalAmp_sq hγ hδ] at hcrit
      have heq : (-γ / δ)⁻¹ = -δ / γ := by
        have hδne : δ ≠ 0 := hδ.ne
        have hγne : γ ≠ 0 := hγ.ne'
        field_simp [hδne, hγne]
      rwa [heq] at hcrit
    have he_pos : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
    have he_le : Real.exp (-2 * γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdenom : M⁻¹ ≤ (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t)) := by
      have ha : M⁻¹ * Real.exp (-2 * γ * t) ≤ (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) :=
        mul_le_mul_of_nonneg_right h1 he_pos.le
      have hb : M⁻¹ * (1 - Real.exp (-2 * γ * t)) ≤ (-δ / γ) * (1 - Real.exp (-2 * γ * t)) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      linarith
    have hinv := inv_anti₀ (inv_pos.mpr hMpos) hdenom
    rw [inv_inv, ← one_div] at hinv
    exact hbern.trans hinv

/-- Strict subcritical invariance: if `avgPower (u 0) < criticalAmp γ δ ^ 2`, then
`avgPower (u t) < criticalAmp γ δ ^ 2` for every `t ≥ 0`. -/
theorem avgPower_lt_criticalAmp_sq_of_lt {N : ℕ} [NeZero N] {k γ δ : ℝ}
    (hγ : 0 < γ) (hδ : δ < 0)
    {u : ℝ → PerSpace N} {t : ℝ} (ht : 0 ≤ t)
    (hu : ∀ s ∈ Icc 0 t, HasDerivWithinAt u (perDNLSVF k γ δ (u s)) (Icc 0 t) s)
    (hlt : avgPower (u 0) < criticalAmp γ δ ^ 2) :
    avgPower (u t) < criticalAmp γ δ ^ 2 := by
  by_cases hu0 : u 0 = 0
  · rw [avgPower_eq_zero_of_zero hδ ht hu hu0]
    exact sq_pos_of_pos (criticalAmp_pos hγ hδ)
  · have hbern := avgPower_le_bernoulli_bound hγ hδ ht hu hu0
    have hP0pos : 0 < avgPower (u 0) := (avgPower_pos_iff_ne_zero (u 0)).mpr hu0
    have hcrit_inv : -δ / γ = (criticalAmp γ δ ^ 2)⁻¹ := by
      rw [criticalAmp_sq hγ hδ]
      have hδne : δ ≠ 0 := hδ.ne
      have hγne : γ ≠ 0 := hγ.ne'
      field_simp [hδne, hγne]
    have hstrict_inv : -δ / γ < (avgPower (u 0))⁻¹ := by
      rw [hcrit_inv]
      exact inv_strictAnti₀ hP0pos hlt
    have he_pos : 0 < Real.exp (-2 * γ * t) := Real.exp_pos _
    have hdenom_gt : -δ / γ < (avgPower (u 0))⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t)) := by
      have hmul := mul_lt_mul_of_pos_right hstrict_inv he_pos
      linarith
    have hpos_rhs : 0 < -δ / γ := div_pos (neg_pos.mpr hδ) hγ
    have hinv := inv_strictAnti₀ hpos_rhs hdenom_gt
    have hval : (-δ / γ)⁻¹ = criticalAmp γ δ ^ 2 := by rw [hcrit_inv, inv_inv]
    rw [hval, ← one_div] at hinv
    exact lt_of_le_of_lt hbern hinv

/-! ### Global Forward Existence, Uniqueness, and Continuous Semigroup -/

/-- Global forward existence and uniqueness of solutions to the periodic DNLS initial value
problem for `γ > 0` and `δ < 0`. -/
theorem existsUnique_globalForward_perDNLS {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (u₀ : PerSpace N) :
    ∃ u : ℝ → PerSpace N,
      u 0 = u₀ ∧
      (∀ t ∈ Ici (0 : ℝ), HasDerivAt u (perDNLSVF k γ δ (u t)) t) ∧
      ∀ v : ℝ → PerSpace N, v 0 = u₀ →
        (∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (perDNLSVF k γ δ (v t)) (Ici 0) t) →
        EqOn v u (Ici 0) := by
  let M : ℝ := max (avgPower u₀) (criticalAmp γ δ ^ 2)
  let R : ℝ := Real.sqrt ((N : ℝ) * M)
  have hM : 0 ≤ M := le_max_of_le_right (sq_nonneg _)
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have htrap : ∀ (T : ℝ) (v : ℝ → PerSpace N), 0 < T → v 0 = u₀ →
      (∀ t ∈ Ico 0 T, v t ∈ (univ : Set (PerSpace N)) ∧
        HasDerivWithinAt v (perDNLSVF k γ δ (v t)) (Ici 0) t) →
      ∀ t ∈ Ico 0 T, v t ∈ closedBall (0 : PerSpace N) R := by
    intro T v _ hv0 hv t ht
    have hIcc : ∀ s ∈ Icc 0 t, HasDerivWithinAt v (perDNLSVF k γ δ (v s)) (Icc 0 t) s := by
      intro s hs
      have hsIco : s ∈ Ico 0 T := ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      exact (hv s hsIco).2.mono fun r hr ↦ hr.1
    have hbound : avgPower (v t) ≤ M := by
      simpa [hv0, M] using avgPower_le_max_criticalAmp_sq hγ hδ ht.1 hIcc
    rw [mem_closedBall_zero_iff]
    have hsq : ‖v t‖ ^ 2 ≤ (N : ℝ) * M := by
      rw [avgPower_eq_norm_sq_div] at hbound
      exact (div_le_iff₀ hN).mp hbound |> fun h ↦ by linarith
    calc ‖v t‖ = Real.sqrt (‖v t‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((N : ℝ) * M) := Real.sqrt_le_sqrt hsq
  obtain ⟨u, hu0, hu_sol, hu_uniq⟩ :=
    ODE.existsUnique_globalForward_of_compactTrapping isOpen_univ
      (contDiff_perDNLSVF (N := N) k γ δ).contDiffOn (mem_univ u₀)
      (isCompact_closedBall 0 R) (subset_univ _) htrap
  refine ⟨u, hu0, fun t ht ↦ (hu_sol t ht).2.2, fun v hv0 hv ↦ ?_⟩
  exact hu_uniq v hv0 fun t ht ↦ ⟨mem_univ _, hv t ht⟩

/-- Forward semiflow `φ(t, u₀)` of the periodic DNLS lattice for `γ > 0` and `δ < 0`. -/
noncomputable def perDNLSFlow {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (t : ℝ) (u₀ : PerSpace N) : PerSpace N :=
  (existsUnique_globalForward_perDNLS k γ δ hγ hδ u₀).choose t

/-- Initial condition for the periodic DNLS semiflow: `φ(0, u₀) = u₀`. -/
@[simp]
theorem perDNLSFlow_zero {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (u₀ : PerSpace N) :
    perDNLSFlow k γ δ hγ hδ 0 u₀ = u₀ :=
  (existsUnique_globalForward_perDNLS k γ δ hγ hδ u₀).choose_spec.1

/-- Forward differentiability and ODE satisfaction for `perDNLSFlow`. -/
theorem perDNLSFlow_hasDerivAt {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (u₀ : PerSpace N) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ perDNLSFlow k γ δ hγ hδ s u₀)
      (perDNLSVF k γ δ (perDNLSFlow k γ δ hγ hδ t u₀)) t :=
  (existsUnique_globalForward_perDNLS k γ δ hγ hδ u₀).choose_spec.2.1 t ht

/-- Forward uniqueness: any solution on `[0, ∞)` with initial datum `u₀` coincides with
`perDNLSFlow` on `[0, ∞)`. -/
theorem perDNLSFlow_unique {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {u : ℝ → PerSpace N} {u₀ : PerSpace N}
    (hu0 : u 0 = u₀)
    (hu : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u (perDNLSVF k γ δ (u t)) (Ici 0) t) :
    EqOn u (fun t ↦ perDNLSFlow k γ δ hγ hδ t u₀) (Ici 0) :=
  (existsUnique_globalForward_perDNLS k γ δ hγ hδ u₀).choose_spec.2.2 u hu0 hu

/-- Semigroup property for the periodic DNLS semiflow:
`φ(t + s, u₀) = φ(t, φ(s, u₀))` for all `t, s ≥ 0`. -/
theorem perDNLSFlow_add {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s)
    (u₀ : PerSpace N) :
    perDNLSFlow k γ δ hγ hδ (t + s) u₀ =
      perDNLSFlow k γ δ hγ hδ t (perDNLSFlow k γ δ hγ hδ s u₀) := by
  let v : ℝ → PerSpace N := fun τ ↦ perDNLSFlow k γ δ hγ hδ (τ + s) u₀
  have hv0 : v 0 = perDNLSFlow k γ δ hγ hδ s u₀ := by simp [v]
  have hv : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt v (perDNLSVF k γ δ (v τ)) (Ici 0) τ := by
    intro τ hτ
    have hd := (perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ (add_nonneg hτ hs)).comp_add_const τ s
    exact hd.hasDerivWithinAt
  exact perDNLSFlow_unique k γ δ hγ hδ hv0 hv ht

private lemma perDNLSFlow_hasDerivWithinAt_Icc {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (t : ℝ) (u₀ : PerSpace N) :
    ∀ s ∈ Icc 0 t,
      HasDerivWithinAt (fun r ↦ perDNLSFlow k γ δ hγ hδ r u₀)
        (perDNLSVF k γ δ (perDNLSFlow k γ δ hγ hδ s u₀)) (Icc 0 t) s :=
  fun _ hs ↦ (perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ hs.1).hasDerivWithinAt

/-- Bernoulli comparison estimate specialized to `perDNLSFlow` for `u₀ ≠ 0`. -/
theorem avgPower_perDNLSFlow_le_bernoulli_bound {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : PerSpace N} (hu0 : u₀ ≠ 0) :
    avgPower (perDNLSFlow k γ δ hγ hδ t u₀) ≤
      1 / ((avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t))) := by
  simpa [perDNLSFlow_zero] using avgPower_le_bernoulli_bound hγ hδ ht
    (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀) (by simpa [perDNLSFlow_zero] using hu0)

/-- Equivalent weighted `ℓ²_per`-norm Bernoulli bound specialized to `perDNLSFlow`. -/
theorem perL2Norm_sq_perDNLSFlow_le_bernoulli_bound {N : ℕ} [NeZero N]
    (k γ δ h : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t)
    {u₀ : PerSpace N} (hu0 : u₀ ≠ 0) :
    perL2Norm h (perDNLSFlow k γ δ hγ hδ t u₀) ^ 2 ≤
      γ / (γ * Real.exp (-2 * γ * t) * (perL2Norm h u₀ ^ 2)⁻¹ +
        (-δ / ((N : ℝ) * h)) * (1 - Real.exp (-2 * γ * t))) := by
  simpa [perDNLSFlow_zero] using perL2Norm_sq_le_bernoulli_bound hγ hδ hh ht
    (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀) (by simpa [perDNLSFlow_zero] using hu0)

/-- Uniform `avgPower` bound along `perDNLSFlow` for every `u₀ : PerSpace N`. -/
theorem avgPower_perDNLSFlow_le_max {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {t : ℝ} (ht : 0 ≤ t) (u₀ : PerSpace N) :
    avgPower (perDNLSFlow k γ δ hγ hδ t u₀) ≤
      max (avgPower u₀) (criticalAmp γ δ ^ 2) := by
  simpa [perDNLSFlow_zero] using avgPower_le_max_criticalAmp_sq hγ hδ ht
    (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀)

/-- Strict subcritical invariance specialized to `perDNLSFlow`. -/
theorem avgPower_perDNLSFlow_lt_criticalAmp_sq_of_lt {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {t : ℝ} (ht : 0 ≤ t) {u₀ : PerSpace N}
    (hlt : avgPower u₀ < criticalAmp γ δ ^ 2) :
    avgPower (perDNLSFlow k γ δ hγ hδ t u₀) < criticalAmp γ δ ^ 2 := by
  simpa [perDNLSFlow_zero] using avgPower_lt_criticalAmp_sq_of_lt hγ hδ ht
    (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀) (by simpa [perDNLSFlow_zero] using hlt)

private lemma norm_cubicNL_sub_le {z w : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) (hw : ‖w‖ ≤ R) :
    ‖cubicNL z - cubicNL w‖ ≤ 3 * R ^ 2 * ‖z - w‖ := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  have hdiff : cubicNL z - cubicNL w =
      (((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * z + ((‖w‖ ^ 2 : ℝ) : ℂ) * (z - w) := by
    simp only [cubicNL_def]
    push_cast
    ring
  rw [hdiff]
  have hsq : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * R * ‖z - w‖ := by
    have hfac : ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ - ‖w‖) * (‖z‖ + ‖w‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have h1 : |‖z‖ - ‖w‖| ≤ ‖z - w‖ := abs_norm_sub_norm_le z w
    have h2 : ‖z‖ + ‖w‖ ≤ 2 * R := by linarith
    calc |‖z‖ - ‖w‖| * (‖z‖ + ‖w‖) ≤ ‖z - w‖ * (2 * R) :=
          mul_le_mul h1 h2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = 2 * R * ‖z - w‖ := by ring
  calc ‖(((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * z + ((‖w‖ ^ 2 : ℝ) : ℂ) * (z - w)‖
      ≤ ‖(((‖z‖ ^ 2 - ‖w‖ ^ 2 : ℝ) : ℂ)) * z‖ + ‖((‖w‖ ^ 2 : ℝ) : ℂ) * (z - w)‖ :=
        norm_add_le _ _
    _ = |‖z‖ ^ 2 - ‖w‖ ^ 2| * ‖z‖ + ‖w‖ ^ 2 * ‖z - w‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w‖)]
    _ ≤ (2 * R * ‖z - w‖) * R + R ^ 2 * ‖z - w‖ := by
        gcongr
    _ = 3 * R ^ 2 * ‖z - w‖ := by ring

private lemma lipschitzOnWith_perDNLSVF_closedBall {N : ℕ} [NeZero N]
    (k γ δ R : ℝ) :
    ∃ K : NNReal,
      LipschitzOnWith K (perDNLSVF (N := N) k γ δ) (closedBall (0 : PerSpace N) R) := by
  let C : ℝ := 4 * |k| + |γ| + (1 + |δ|) * (3 * R ^ 2)
  have hC : 0 ≤ C := by positivity
  let L : ℝ := Real.sqrt (N : ℝ) * C
  have hL : 0 ≤ L := mul_nonneg (Real.sqrt_nonneg _) hC
  refine ⟨NNReal.mk L hL, ?_⟩
  rw [lipschitzOnWith_iff_norm_sub_le]
  intro u hu v hv
  rw [NNReal.coe_mk]
  rw [mem_closedBall_zero_iff] at hu hv
  have hcoord : ∀ n : ZMod N,
      ‖perDNLSVF k γ δ u n - perDNLSVF k γ δ v n‖ ≤ C * ‖u - v‖ := by
    intro n
    have hdiff : perDNLSVF k γ δ u n - perDNLSVF k γ δ v n =
        Complex.I * ((k : ℂ) * ((u (n + 1) - v (n + 1)) - 2 * (u n - v n) +
          (u (n - 1) - v (n - 1)))) +
          (Complex.I + (δ : ℂ)) * (cubicNL (u n) - cubicNL (v n)) +
          (γ : ℂ) * (u n - v n) := by
      simp only [perDNLSVF_apply, perLaplacian_apply]
      ring
    rw [hdiff]
    have hdm : ∀ m : ZMod N, ‖u m - v m‖ ≤ ‖u - v‖ := fun m ↦ PiLp.norm_apply_le (u - v) m
    have hlap : ‖Complex.I * ((k : ℂ) * ((u (n + 1) - v (n + 1)) - 2 * (u n - v n) +
        (u (n - 1) - v (n - 1))))‖ ≤ 4 * |k| * ‖u - v‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have htri : ‖(u (n + 1) - v (n + 1)) - 2 * (u n - v n) + (u (n - 1) - v (n - 1))‖ ≤
          4 * ‖u - v‖ := by
        calc ‖(u (n + 1) - v (n + 1)) - 2 * (u n - v n) + (u (n - 1) - v (n - 1))‖
            ≤ ‖(u (n + 1) - v (n + 1)) - 2 * (u n - v n)‖ + ‖u (n - 1) - v (n - 1)‖ :=
              norm_add_le _ _
          _ ≤ ‖u (n + 1) - v (n + 1)‖ + ‖(2 : ℂ) * (u n - v n)‖ + ‖u (n - 1) - v (n - 1)‖ := by
              gcongr
              exact norm_sub_le _ _
          _ = ‖u (n + 1) - v (n + 1)‖ + 2 * ‖u n - v n‖ + ‖u (n - 1) - v (n - 1)‖ := by
              rw [norm_mul, Complex.norm_ofNat]
          _ ≤ ‖u - v‖ + 2 * ‖u - v‖ + ‖u - v‖ := by
              linarith [hdm (n + 1), hdm n, hdm (n - 1)]
          _ = 4 * ‖u - v‖ := by ring
      calc |k| * ‖(u (n + 1) - v (n + 1)) - 2 * (u n - v n) + (u (n - 1) - v (n - 1))‖
          ≤ |k| * (4 * ‖u - v‖) := mul_le_mul_of_nonneg_left htri (abs_nonneg k)
        _ = 4 * |k| * ‖u - v‖ := by ring
    have hcub : ‖(Complex.I + (δ : ℂ)) * (cubicNL (u n) - cubicNL (v n))‖ ≤
        (1 + |δ|) * (3 * R ^ 2) * ‖u - v‖ := by
      rw [norm_mul]
      have hIδ : ‖Complex.I + (δ : ℂ)‖ ≤ 1 + |δ| := by
        calc ‖Complex.I + (δ : ℂ)‖ ≤ ‖Complex.I‖ + ‖(δ : ℂ)‖ := norm_add_le _ _
          _ = 1 + |δ| := by rw [Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
      have hnl : ‖cubicNL (u n) - cubicNL (v n)‖ ≤ 3 * R ^ 2 * ‖u - v‖ :=
        (norm_cubicNL_sub_le ((PiLp.norm_apply_le u n).trans hu)
          ((PiLp.norm_apply_le v n).trans hv)).trans
          (mul_le_mul_of_nonneg_left (hdm n) (by positivity))
      calc ‖Complex.I + (δ : ℂ)‖ * ‖cubicNL (u n) - cubicNL (v n)‖
          ≤ (1 + |δ|) * (3 * R ^ 2 * ‖u - v‖) :=
            mul_le_mul hIδ hnl (norm_nonneg _) (by positivity)
        _ = (1 + |δ|) * (3 * R ^ 2) * ‖u - v‖ := by ring
    have hlin : ‖(γ : ℂ) * (u n - v n)‖ ≤ |γ| * ‖u - v‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hdm n) (abs_nonneg γ)
    calc ‖Complex.I * ((k : ℂ) * ((u (n + 1) - v (n + 1)) - 2 * (u n - v n) +
            (u (n - 1) - v (n - 1)))) +
            (Complex.I + (δ : ℂ)) * (cubicNL (u n) - cubicNL (v n)) +
            (γ : ℂ) * (u n - v n)‖
        ≤ ‖Complex.I * ((k : ℂ) * ((u (n + 1) - v (n + 1)) - 2 * (u n - v n) +
            (u (n - 1) - v (n - 1)))) +
            (Complex.I + (δ : ℂ)) * (cubicNL (u n) - cubicNL (v n))‖ +
            ‖(γ : ℂ) * (u n - v n)‖ := norm_add_le _ _
      _ ≤ ‖Complex.I * ((k : ℂ) * ((u (n + 1) - v (n + 1)) - 2 * (u n - v n) +
            (u (n - 1) - v (n - 1))))‖ +
            ‖(Complex.I + (δ : ℂ)) * (cubicNL (u n) - cubicNL (v n))‖ +
            ‖(γ : ℂ) * (u n - v n)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * |k| * ‖u - v‖ + (1 + |δ|) * (3 * R ^ 2) * ‖u - v‖ + |γ| * ‖u - v‖ := by linarith
      _ = C * ‖u - v‖ := by simp only [C]; ring
  have hsq : ‖perDNLSVF k γ δ u - perDNLSVF k γ δ v‖ ^ 2 ≤ (L * ‖u - v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ n : ZMod N, ‖(perDNLSVF k γ δ u - perDNLSVF k γ δ v) n‖ ^ 2
        ≤ ∑ _n : ZMod N, (C * ‖u - v‖) ^ 2 := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hnn : 0 ≤ C * ‖u - v‖ := mul_nonneg hC (norm_nonneg (u - v))
          exact sq_le_sq' (by linarith [norm_nonneg ((perDNLSVF k γ δ u - perDNLSVF k γ δ v) n)])
            (hcoord n)
      _ = (N : ℝ) * (C * ‖u - v‖) ^ 2 := by
          simp [ZMod.card]
      _ = (L * ‖u - v‖) ^ 2 := by
          simp only [L, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
          ring
  calc ‖perDNLSVF k γ δ u - perDNLSVF k γ δ v‖
      = Real.sqrt (‖perDNLSVF k γ δ u - perDNLSVF k γ δ v‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((L * ‖u - v‖) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = L * ‖u - v‖ := Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))

/-- Continuity of the periodic DNLS semiflow with respect to initial data for each `t ≥ 0`. -/
theorem continuous_perDNLSFlow {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (perDNLSFlow (N := N) k γ δ hγ hδ t) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let R₀ : ℝ := ‖u₀‖ + 1
  let R : ℝ := max R₀ (Real.sqrt (N : ℝ) * criticalAmp γ δ)
  have hR : 0 ≤ R := le_max_of_le_left (by positivity)
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨K, hK⟩ := lipschitzOnWith_perDNLSVF_closedBall (N := N) k γ δ R
  have hball_mem : ∀ v₀ ∈ ball u₀ 1, ∀ s ∈ Icc 0 t,
      perDNLSFlow k γ δ hγ hδ s v₀ ∈ closedBall (0 : PerSpace N) R := by
    intro v₀ hv₀ s hs
    have hv₀_norm : ‖v₀‖ ≤ R₀ := by
      have hdist : dist v₀ u₀ < 1 := mem_ball.mp hv₀
      calc ‖v₀‖ ≤ ‖u₀‖ + ‖v₀ - u₀‖ := norm_le_insert' v₀ u₀
        _ = ‖u₀‖ + dist v₀ u₀ := by rw [dist_eq_norm]
        _ ≤ ‖u₀‖ + 1 := by linarith
    have hP : avgPower (perDNLSFlow k γ δ hγ hδ s v₀) ≤ R ^ 2 / (N : ℝ) := by
      have hmax := avgPower_perDNLSFlow_le_max k γ δ hγ hδ hs.1 v₀
      refine hmax.trans (max_le ?_ ?_)
      · rw [avgPower_eq_norm_sq_div]
        gcongr
        exact hv₀_norm.trans (le_max_left _ _)
      · have hle : Real.sqrt (N : ℝ) * criticalAmp γ δ ≤ R := le_max_right _ _
        have hnn : 0 ≤ Real.sqrt (N : ℝ) * criticalAmp γ δ :=
          mul_nonneg (Real.sqrt_nonneg _) (criticalAmp_nonneg γ δ)
        have hsq : (N : ℝ) * criticalAmp γ δ ^ 2 ≤ R ^ 2 := by
          have : (Real.sqrt (N : ℝ) * criticalAmp γ δ) ^ 2 ≤ R ^ 2 :=
            sq_le_sq' (by linarith) hle
          rwa [mul_pow, Real.sq_sqrt hN.le] at this
        exact (le_div_iff₀ hN).mpr (by linarith)
    rw [mem_closedBall_zero_iff]
    rw [avgPower_eq_norm_sq_div] at hP
    have hsq : ‖perDNLSFlow k γ δ hγ hδ s v₀‖ ^ 2 ≤ R ^ 2 :=
      (div_le_div_iff_of_pos_right hN).mp hP
    calc ‖perDNLSFlow k γ δ hγ hδ s v₀‖
        = Real.sqrt (‖perDNLSFlow k γ δ hγ hδ s v₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsq
      _ = R := Real.sqrt_sq hR
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨min 1 (ε / (2 * Real.exp ((K : ℝ) * t))),
    lt_min one_pos (div_pos hε (by positivity)), ?_⟩
  intro v₀ hv₀
  have hv₀_ball : v₀ ∈ ball u₀ 1 := mem_ball.mpr (lt_of_lt_of_le hv₀ (min_le_left _ _))
  have hgron : dist (perDNLSFlow k γ δ hγ hδ t v₀) (perDNLSFlow k γ δ hγ hδ t u₀) ≤
      dist v₀ u₀ * Real.exp ((K : ℝ) * (t - 0)) :=
    dist_le_of_trajectories_ODE_of_mem
      (v := fun _ x ↦ perDNLSVF k γ δ x)
      (s := fun _ ↦ closedBall (0 : PerSpace N) R)
      (K := K) (a := 0) (b := t) (δ := dist v₀ u₀)
      (hv := fun _ _ ↦ hK)
      (hf := fun s hs ↦
        (perDNLSFlow_hasDerivAt k γ δ hγ hδ v₀ hs.1).continuousAt.continuousWithinAt)
      (hf' := fun s hs ↦ (perDNLSFlow_hasDerivAt k γ δ hγ hδ v₀ hs.1).hasDerivWithinAt)
      (hfs := fun s hs ↦ hball_mem v₀ hv₀_ball s ⟨hs.1, hs.2.le⟩)
      (hg := fun s hs ↦
        (perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ hs.1).continuousAt.continuousWithinAt)
      (hg' := fun s hs ↦ (perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ hs.1).hasDerivWithinAt)
      (hgs := fun s hs ↦ hball_mem u₀ (mem_ball_self one_pos) s ⟨hs.1, hs.2.le⟩)
      (ha := by simp [perDNLSFlow_zero])
      t ⟨ht, le_rfl⟩
  rw [sub_zero] at hgron
  have hv₀_eps : dist v₀ u₀ < ε / (2 * Real.exp ((K : ℝ) * t)) :=
    lt_of_lt_of_le hv₀ (min_le_right _ _)
  have hexp_pos : 0 < Real.exp ((K : ℝ) * t) := Real.exp_pos _
  have hmul : dist v₀ u₀ * Real.exp ((K : ℝ) * t) < ε / 2 := by
    have := mul_lt_mul_of_pos_right hv₀_eps hexp_pos
    have hcancel : ε / (2 * Real.exp ((K : ℝ) * t)) * Real.exp ((K : ℝ) * t) = ε / 2 := by
      field_simp [hexp_pos.ne']
    rwa [hcancel] at this
  linarith

/-- `perDNLSFlow k γ δ hγ hδ` defines a continuous semigroup on `PerSpace N`. -/
theorem isContinuousSemigroup_perDNLSFlow {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) :
    Dynamics.Semigroup.IsContinuousSemigroup (perDNLSFlow (N := N) k γ δ hγ hδ) := by
  rw [Dynamics.Semigroup.isContinuousSemigroup_iff]
  exact ⟨perDNLSFlow_zero k γ δ hγ hδ,
    fun _ _ ht hs u₀ ↦ perDNLSFlow_add k γ δ hγ hδ ht hs u₀,
    fun _ ht ↦ continuous_perDNLSFlow k γ δ hγ hδ ht⟩

/-! ### Asymptotic Power Estimate and Compact Global Attractor -/

/-- Asymptotic `limsup` estimate for the spatially averaged power:
`limsup_{t → ∞} P_a[φ(t, u₀)] ≤ A_*²`. -/
theorem limsup_avgPower_perDNLSFlow_le {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) (u₀ : PerSpace N) :
    Filter.limsup (fun t ↦ avgPower (perDNLSFlow k γ δ hγ hδ t u₀)) atTop ≤
      criticalAmp γ δ ^ 2 := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop
      (fun t ↦ avgPower (perDNLSFlow k γ δ hγ hδ t u₀)) :=
    isCoboundedUnder_le_of_le atTop (fun t ↦ avgPower_nonneg _)
  by_cases hu0 : u₀ = 0
  · refine Filter.limsup_le_of_le hcob ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [avgPower_eq_zero_of_zero hδ ht
      (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀) (by simpa [perDNLSFlow_zero] using hu0)]
    exact sq_nonneg _
  · let B : ℝ → ℝ := fun t ↦
      1 / ((avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t)))
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ (-2 * γ) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      exact Real.tendsto_exp_atBot.comp hlin
    have hdenom : Tendsto
        (fun t : ℝ ↦ (avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) +
          (-δ / γ) * (1 - Real.exp (-2 * γ * t)))
        atTop (𝓝 (-δ / γ)) := by
      have h1 : Tendsto (fun t : ℝ ↦ (avgPower u₀)⁻¹ * Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
        simpa using hexp.const_mul (avgPower u₀)⁻¹
      have h2 : Tendsto (fun t : ℝ ↦ (-δ / γ) * (1 - Real.exp (-2 * γ * t)))
          atTop (𝓝 (-δ / γ)) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (-δ / γ)
      simpa using h1.add h2
    have hne : -δ / γ ≠ 0 := (div_pos (neg_pos.mpr hδ) hγ).ne'
    have hB : Tendsto B atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div hdenom hne
      have hval : 1 / (-δ / γ) = criticalAmp γ δ ^ 2 := by
        rw [criticalAmp_sq hγ hδ]
        have hδne : δ ≠ 0 := hδ.ne
        have hγne : γ ≠ 0 := hγ.ne'
        field_simp [hδne, hγne]
      simpa [B, Pi.div_def, hval] using h1
    have hle : (fun t ↦ avgPower (perDNLSFlow k γ δ hγ hδ t u₀)) ≤ᶠ[atTop] B := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact avgPower_perDNLSFlow_le_bernoulli_bound k γ δ hγ hδ ht hu0
    calc Filter.limsup (fun t ↦ avgPower (perDNLSFlow k γ δ hγ hδ t u₀)) atTop
        ≤ Filter.limsup B atTop :=
          Filter.limsup_le_limsup hle hcob hB.isBoundedUnder_le
      _ = criticalAmp γ δ ^ 2 := hB.limsup_eq

/-- Power-level absorbing ball `ℬ_a(0, ρ) = { u ∈ PerSpace N | P_a[u] ≤ ρ² }`. -/
def absorbingBall {N : ℕ} [NeZero N] (ρ : ℝ) : Set (PerSpace N) :=
  { u : PerSpace N | avgPower u ≤ ρ ^ 2 }

@[simp]
lemma mem_absorbingBall_iff {N : ℕ} [NeZero N] (ρ : ℝ) (u : PerSpace N) :
    u ∈ absorbingBall ρ ↔ avgPower u ≤ ρ ^ 2 :=
  Iff.rfl

/-- For `0 ≤ ρ`, `absorbingBall ρ` coincides with the closed norm ball of radius `√N · ρ`. -/
lemma absorbingBall_eq_closedBall {N : ℕ} [NeZero N] {ρ : ℝ} (hρ : 0 ≤ ρ) :
    absorbingBall (N := N) ρ = closedBall (0 : PerSpace N) (Real.sqrt (N : ℝ) * ρ) := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  ext u
  rw [mem_absorbingBall_iff, mem_closedBall_zero_iff, avgPower_eq_norm_sq_div,
    div_le_iff₀ hN]
  have hrad : 0 ≤ Real.sqrt (N : ℝ) * ρ := mul_nonneg (Real.sqrt_nonneg _) hρ
  constructor
  · intro h
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ρ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN.le]
      linarith
    calc ‖u‖ = Real.sqrt (‖u‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((Real.sqrt (N : ℝ) * ρ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (N : ℝ) * ρ := Real.sqrt_sq hrad
  · intro h
    have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt (N : ℝ) * ρ) ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg u]) h
    rw [mul_pow, Real.sq_sqrt hN.le] at hsq
    linarith

/-- Every `absorbingBall ρ` is compact in the finite-dimensional space `PerSpace N`. -/
theorem isCompact_absorbingBall {N : ℕ} [NeZero N] (ρ : ℝ) :
    IsCompact (absorbingBall (N := N) ρ) := by
  have heq : absorbingBall (N := N) ρ = absorbingBall (N := N) |ρ| := by
    ext u
    simp [mem_absorbingBall_iff]
  rw [heq, absorbingBall_eq_closedBall (abs_nonneg ρ)]
  exact isCompact_closedBall 0 _

/-- Every `absorbingBall ρ` is bounded in `PerSpace N`. -/
theorem isBounded_absorbingBall {N : ℕ} [NeZero N] (ρ : ℝ) :
    Bornology.IsBounded (absorbingBall (N := N) ρ) :=
  (isCompact_absorbingBall ρ).isBounded

/-- For every `ρ > criticalAmp γ δ`, `absorbingBall ρ` is an absorbing set for `perDNLSFlow`. -/
theorem isAbsorbingSet_absorbingBall {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) {ρ : ℝ} (hρ : criticalAmp γ δ < ρ) :
    Dynamics.Semigroup.IsAbsorbingSet (perDNLSFlow (N := N) k γ δ hγ hδ) (absorbingBall ρ) := by
  rw [Dynamics.Semigroup.isAbsorbingSet_iff]
  have hcrit_pos : 0 < criticalAmp γ δ := criticalAmp_pos hγ hδ
  have hρ_sq : criticalAmp γ δ ^ 2 < ρ ^ 2 :=
    sq_lt_sq' (by linarith) hρ
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (-2 * γ) * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have hbound_tend : Tendsto
      (fun t : ℝ ↦ criticalAmp γ δ ^ 2 / (1 - Real.exp (-2 * γ * t)))
      atTop (𝓝 (criticalAmp γ δ ^ 2)) := by
    have hden : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * γ * t)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := criticalAmp γ δ ^ 2)).div hden one_ne_zero
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hbound_tend.eventually (gt_mem_nhds hρ_sq))
  let T₀ : ℝ := max T₁ 1
  have hT₀_pos : 0 < T₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  intro _B _hB
  refine ⟨T₀, hT₀_pos.le, fun t ht ↦ ?_⟩
  rintro _ ⟨u₀, _hu₀, rfl⟩
  rw [mem_absorbingBall_iff]
  have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht
  by_cases h0 : u₀ = 0
  · rw [avgPower_eq_zero_of_zero hδ ht_pos.le
      (perDNLSFlow_hasDerivWithinAt_Icc k γ δ hγ hδ t u₀) (by simpa [perDNLSFlow_zero] using h0)]
    exact sq_nonneg ρ
  · have hbern := avgPower_perDNLSFlow_le_bernoulli_bound k γ δ hγ hδ ht_pos.le h0
    have he_lt : Real.exp (-2 * γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have h1me_pos : 0 < 1 - Real.exp (-2 * γ * t) := by linarith
    have hpos_term : 0 < (-δ / γ) * (1 - Real.exp (-2 * γ * t)) :=
      mul_pos (div_pos (neg_pos.mpr hδ) hγ) h1me_pos
    have hP0_nonneg : 0 ≤ (avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) :=
      mul_nonneg (inv_nonneg.mpr (avgPower_nonneg u₀)) (Real.exp_pos _).le
    have hle_univ : 1 / ((avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) +
        (-δ / γ) * (1 - Real.exp (-2 * γ * t))) ≤
        criticalAmp γ δ ^ 2 / (1 - Real.exp (-2 * γ * t)) := by
      have h1 : 1 / ((avgPower u₀)⁻¹ * Real.exp (-2 * γ * t) +
          (-δ / γ) * (1 - Real.exp (-2 * γ * t))) ≤
          1 / ((-δ / γ) * (1 - Real.exp (-2 * γ * t))) :=
        one_div_le_one_div_of_le hpos_term (by linarith)
      refine h1.trans_eq ?_
      rw [criticalAmp_sq hγ hδ]
      have hδne : δ ≠ 0 := hδ.ne
      have hγne : γ ≠ 0 := hγ.ne'
      have h1mene : 1 - Real.exp (-2 * γ * t) ≠ 0 := h1me_pos.ne'
      field_simp [hδne, hγne, h1mene]
    exact (hbern.trans hle_univ).trans (hT₁ t (le_trans (le_max_left _ _) ht)).le

/-- The periodic DNLS semiflow is ultimately dissipative on `PerSpace N`. -/
theorem isUltimatelyDissipative_perDNLSFlow {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) :
    Dynamics.Semigroup.IsUltimatelyDissipative (perDNLSFlow (N := N) k γ δ hγ hδ) := by
  rw [Dynamics.Semigroup.isUltimatelyDissipative_iff]
  exact ⟨absorbingBall (criticalAmp γ δ + 1),
    isBounded_absorbingBall _,
    isAbsorbingSet_absorbingBall k γ δ hγ hδ (by linarith)⟩

/-- The periodic DNLS semiflow is asymptotically compact on `PerSpace N`. -/
theorem isAsymptoticallyCompact_perDNLSFlow {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) :
    Dynamics.Semigroup.HasCompactAttractingSet (perDNLSFlow (N := N) k γ δ hγ hδ) := by
  rw [Dynamics.Semigroup.hasCompactAttractingSet_iff]
  let K : Set (PerSpace N) := absorbingBall (criticalAmp γ δ + 1)
  have hK_comp : IsCompact K := isCompact_absorbingBall _
  have hK_abs := isAbsorbingSet_absorbingBall (N := N) k γ δ hγ hδ (ρ := criticalAmp γ δ + 1)
    (by linarith)
  refine ⟨K, hK_comp, fun D hD ↦ ?_⟩
  rw [Dynamics.Semigroup.uniformlyAttracts_iff]
  obtain ⟨t_D, _, ht_D⟩ := (Dynamics.Semigroup.isAbsorbingSet_iff.mp hK_abs) D hD
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop t_D] with t ht
  exact (hK_comp.isClosed.hausdorffESemidist_eq_zero_iff.mpr (ht_D ht)).symm

/-- For `γ > 0` and `δ < 0`, the periodic DNLS lattice generates a global forward `C¹`
continuous semigroup `perDNLSFlow` on `PerSpace N`; for every `ρ > criticalAmp γ δ`, the
omega-limit set of `absorbingBall ρ` is the unique compact global attractor of `perDNLSFlow`;
and every orbit satisfies the asymptotic averaged-power bound
`limsup_{t → ∞} P_a[φ(t, u₀)] ≤ A_*²`. -/
theorem theorem_3_1_part1_globalAttractor {N : ℕ} [NeZero N]
    (k γ δ : ℝ) (hγ : 0 < γ) (hδ : δ < 0) :
    Dynamics.Semigroup.IsContinuousSemigroup (perDNLSFlow (N := N) k γ δ hγ hδ) ∧
      (∀ u₀ : PerSpace N, ∀ t ≥ 0,
        HasDerivAt (fun s ↦ perDNLSFlow k γ δ hγ hδ s u₀)
          (perDNLSVF k γ δ (perDNLSFlow k γ δ hγ hδ t u₀)) t) ∧
      (∀ ρ > criticalAmp γ δ,
        Dynamics.Semigroup.IsCompactGlobalAttractor (perDNLSFlow (N := N) k γ δ hγ hδ)
          (omegaLimit atTop (perDNLSFlow (N := N) k γ δ hγ hδ) (absorbingBall ρ))) ∧
      (∀ A₁ A₂ : Set (PerSpace N),
        Dynamics.Semigroup.IsCompactGlobalAttractor (perDNLSFlow (N := N) k γ δ hγ hδ) A₁ →
        Dynamics.Semigroup.IsCompactGlobalAttractor (perDNLSFlow (N := N) k γ δ hγ hδ) A₂ →
        A₁ = A₂) ∧
      (∀ u₀ : PerSpace N,
        Filter.limsup (fun t ↦ avgPower (perDNLSFlow k γ δ hγ hδ t u₀)) atTop ≤
          criticalAmp γ δ ^ 2) := by
  have hS := isContinuousSemigroup_perDNLSFlow (N := N) k γ δ hγ hδ
  have hsmooth := Dynamics.Semigroup.isAsymptoticallySmooth_of_hasCompactAttractingSet
    (isAsymptoticallyCompact_perDNLSFlow (N := N) k γ δ hγ hδ)
  refine ⟨hS, fun u₀ t ht ↦ perDNLSFlow_hasDerivAt k γ δ hγ hδ u₀ ht, ?_, ?_, ?_⟩
  · intro ρ hρ
    exact Dynamics.Semigroup.isCompactGlobalAttractor_omegaLimit_of_isAsymptoticallySmooth
      hS (isBounded_absorbingBall ρ) (isAbsorbingSet_absorbingBall k γ δ hγ hδ hρ) hsmooth
  · intro A₁ A₂ hA₁ hA₂
    exact Dynamics.Semigroup.IsCompactGlobalAttractor.eq_of_isCompactGlobalAttractor hA₁ hA₂
  · exact limsup_avgPower_perDNLSFlow_le k γ δ hγ hδ

/-- Concrete non-vacuity check at `N = 2`, `k = 1`, `γ = 1`, `δ = -1`: there exists a nonempty
compact global attractor of the periodic DNLS semiflow. -/
theorem theorem_3_1_part1_nonvacuous :
    ∃ A : Set (PerSpace 2),
      Dynamics.Semigroup.IsCompactGlobalAttractor
        (perDNLSFlow (N := 2) 1 1 (-1) one_pos (by norm_num)) A ∧
      A.Nonempty := by
  have h := theorem_3_1_part1_globalAttractor (N := 2) 1 1 (-1) one_pos (by norm_num)
  let A := omegaLimit atTop (perDNLSFlow (N := 2) 1 1 (-1) one_pos (by norm_num))
    (absorbingBall (criticalAmp 1 (-1) + 1))
  have hA : Dynamics.Semigroup.IsCompactGlobalAttractor
      (perDNLSFlow (N := 2) 1 1 (-1) one_pos (by norm_num)) A :=
    h.2.2.1 (criticalAmp 1 (-1) + 1) (by linarith)
  refine ⟨A, hA, ?_⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  rw [hne] at hA
  exact Dynamics.Semigroup.not_isCompactGlobalAttractor_empty _ hA

end Papers.arxiv_2312_03683
