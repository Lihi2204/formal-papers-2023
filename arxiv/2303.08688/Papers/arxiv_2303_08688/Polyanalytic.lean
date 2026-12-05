module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Abkar, "Polyanalytic Besov spaces and
   approximation by dilatations", arXiv:2303.08688, https://arxiv.org/abs/2303.08688. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Equiv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Papers.arxiv_2303_08688.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Wirtinger Calculus, Polyanalytic Decomposition, and Polynomial Approximation

This module develops the Wirtinger derivative calculus for $q$-analytic functions on open
subsets of $\mathbb{C}$:
- Explicit formulas, linearity, product rules, and dilatation scaling laws
  $\partial_z f_r(z) = r (\partial_z f)(r z)$ and
  $\partial_{\bar{z}} f_r(z) = r (\partial_{\bar{z}} f)(r z)$.
- The polyanalytic representation theorem (eq. (1) of `arXiv:2303.08688`, Balk 1991):
  a function $f$ on an open set $\Omega \subseteq \mathbb{C}$ is $q$-analytic if and only if
  $f(z) = \sum_{k=0}^{q-1} \bar{z}^k h_k(z)$ with holomorphic components $h_k$ on $\Omega$.
- Uniform approximation on $\mathbb{D}$ of the dilatation $f_r$ ($0 < r < 1$) and its
  Wirtinger derivatives by $q$-analytic polynomials.
-/

public section

namespace Papers.arxiv_2303_08688

open Complex Filter Topology Metric

/-! ### Wirtinger calculus and scaling laws -/

/-- Explicit real-derivative formula for $\partial_z f$. -/
theorem delZ_eq (f : ℂ → ℂ) (z : ℂ) :
    delZ f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
  rw [delZ_def, TauCeti.wirtingerDeriv_apply]
  simp [smul_eq_mul]

/-- Explicit real-derivative formula for $\partial_{\bar{z}} f$. -/
theorem delBar_eq (f : ℂ → ℂ) (z : ℂ) :
    delBar f z = (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 + I * fderiv ℝ f z I) := by
  rw [delBar_def, TauCeti.conjWirtingerDeriv_apply]
  simp [smul_eq_mul]

theorem delZ_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delZ f z = delZ g z := by
  rw [delZ_def, delZ_def, h.wirtingerDeriv_eq]

theorem delBar_congr {f g : ℂ → ℂ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    delBar f z = delBar g z := by
  rw [delBar_def, delBar_def, h.conjWirtingerDeriv_eq]

theorem iteratedDelBar_congr {f g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (h : Set.EqOn f g Ω) : ∀ (n : ℕ) {z : ℂ}, z ∈ Ω →
      iteratedDelBar n f z = iteratedDelBar n g z
  | 0, _, hz => by simpa [iteratedDelBar_zero] using h hz
  | n + 1, z, hz => by
    simp only [iteratedDelBar_succ]
    apply delBar_congr
    filter_upwards [hΩ.mem_nhds hz] with w hw
    exact iteratedDelBar_congr hΩ h n hw

theorem delZ_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZ (f - g) z = delZ f z - delZ g z := by
  rw [delZ_def, delZ_def, delZ_def, TauCeti.wirtingerDeriv_sub hf hg]
  rfl

theorem delBar_sub {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delBar (f - g) z = delBar f z - delBar g z := by
  rw [delBar_def, delBar_def, delBar_def, TauCeti.conjWirtingerDeriv_sub hf hg]
  rfl

theorem delZ_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delZ (f + g) z = delZ f z + delZ g z := by
  rw [delZ_def, delZ_def, delZ_def, TauCeti.wirtingerDeriv_add hf hg]
  rfl

theorem delBar_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (hg : DifferentiableAt ℝ g z) :
    delBar (f + g) z = delBar f z + delBar g z := by
  rw [delBar_def, delBar_def, delBar_def, TauCeti.conjWirtingerDeriv_add hf hg]
  rfl

theorem delBar_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    delBar (fun w => c * f w) z = c * delBar f z := by
  have h : (fun w => c * f w) = c • f := rfl
  rw [delBar_def, delBar_def, h, TauCeti.conjWirtingerDeriv_const_smul]
  simp [smul_eq_mul]

/-- Scaling law $\partial_z f_r(z) = r (\partial_z f)(r z)$ (`main.tex:224`). -/
theorem delZ_dilatation (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    delZ (dilatation r f) z = (r : ℂ) * delZ f ((r : ℂ) * z) := by
  have hfn : dilatation r f = fun w => f (r • w) := by
    ext w
    simp [dilatation_apply, Complex.real_smul]
  rw [delZ_eq, delZ_eq, hfn, fderiv_comp_smul r]
  simp only [smul_apply, Complex.real_smul]
  ring

/-- Scaling law $\partial_{\bar{z}} f_r(z) = r (\partial_{\bar{z}} f)(r z)$ (`main.tex:224`). -/
theorem delBar_dilatation (r : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    delBar (dilatation r f) z = (r : ℂ) * delBar f ((r : ℂ) * z) := by
  have hfn : dilatation r f = fun w => f (r • w) := by
    ext w
    simp [dilatation_apply, Complex.real_smul]
  rw [delBar_eq, delBar_eq, hfn, fderiv_comp_smul r]
  simp only [smul_apply, Complex.real_smul]
  ring

/-- Iterated scaling law $(\partial_{\bar{z}})^n f_r(z) = r^n ((\partial_{\bar{z}})^n f)(r z)$. -/
theorem iteratedDelBar_dilatation (r : ℝ) (f : ℂ → ℂ) :
    ∀ (n : ℕ) (z : ℂ),
      iteratedDelBar n (dilatation r f) z = (r : ℂ) ^ n * iteratedDelBar n f ((r : ℂ) * z)
  | 0, z => by simp [dilatation_apply]
  | n + 1, z => by
    rw [iteratedDelBar_succ, iteratedDelBar_succ]
    have hfun : iteratedDelBar n (dilatation r f) =
        fun w => (r : ℂ) ^ n * dilatation r (iteratedDelBar n f) w := by
      ext w
      simpa [dilatation_apply] using iteratedDelBar_dilatation r f n w
    rw [hfun, delBar_const_mul, delBar_dilatation]
    ring

theorem delZ_conj (z : ℂ) : delZ (starRingEnd ℂ) z = 0 := by
  have hf : fderiv ℝ (starRingEnd ℂ) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [delZ_eq, hf]
  simp

theorem delBar_conj (z : ℂ) : delBar (starRingEnd ℂ) z = 1 := by
  have hf : fderiv ℝ (starRingEnd ℂ) z = Complex.conjCLE.toContinuousLinearMap :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.fderiv
  rw [delBar_eq, hf]
  simp
  ring_nf

theorem delZ_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delZ f z = deriv f z := by
  rw [delZ_def, hf.wirtingerDeriv_eq_fderiv, hf.hasDerivAt.hasFDerivAt.fderiv]
  simp

theorem delBar_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    delBar f z = 0 := by
  rw [delBar_def, hf.conjWirtingerDeriv_eq_zero]
  rfl

theorem delZ_conj_pow_mul {m : ℕ} {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    delZ (fun w => (starRingEnd ℂ w) ^ m * g w) z = (starRingEnd ℂ z) ^ m * deriv g z := by
  have hconj : DifferentiableAt ℝ (starRingEnd ℂ) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt
  have hpowZ : ∀ n : ℕ, delZ (fun w => (starRingEnd ℂ w) ^ n) z = 0 := by
    intro n
    induction n with
    | zero =>
      rw [delZ_eq]
      simp
    | succ k ih =>
      have hk : DifferentiableAt ℝ (fun w => (starRingEnd ℂ w) ^ k) z := hconj.pow k
      have hfn : (fun w => (starRingEnd ℂ w) ^ (k + 1)) =
          fun w => (starRingEnd ℂ w) ^ k * starRingEnd ℂ w := by
        ext w; ring
      rw [hfn, delZ_def]
      have hprod := TauCeti.wirtingerDeriv_smul_apply hk hconj 1
      simp only [smul_eq_mul] at hprod
      rw [hprod, ← delZ_def, ← delZ_def, delZ_conj, ih]
      ring
  have hpow : DifferentiableAt ℝ (fun w => (starRingEnd ℂ w) ^ m) z := hconj.pow m
  have hgR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  have hmul : delZ (fun w => (starRingEnd ℂ w) ^ m * g w) z =
      (starRingEnd ℂ z) ^ m * delZ g z + delZ (fun w => (starRingEnd ℂ w) ^ m) z * g z := by
    rw [delZ_def, delZ_def, delZ_def]
    simpa [smul_eq_mul] using TauCeti.wirtingerDeriv_smul_apply hpow hgR 1
  rw [hmul, hpowZ m, delZ_of_differentiableAt hg]
  ring

theorem delBar_conj_pow_mul {m : ℕ} {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z) :
    delBar (fun w => (starRingEnd ℂ w) ^ m * g w) z =
      (m : ℂ) * (starRingEnd ℂ z) ^ (m - 1) * g z := by
  have hconj : DifferentiableAt ℝ (starRingEnd ℂ) z :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt
  have hpow : DifferentiableAt ℝ (fun w => (starRingEnd ℂ w) ^ m) z := hconj.pow m
  have hgR : DifferentiableAt ℝ g z := hg.restrictScalars ℝ
  rw [delBar_def, TauCeti.conjWirtingerDeriv_fun_mul hpow hgR]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [hg.conjWirtingerDeriv_eq_zero]
  simp only [zero_apply, mul_zero, zero_add]
  rw [TauCeti.conjWirtingerDeriv_fun_pow hconj m]
  simp only [smul_apply, smul_eq_mul, ← delBar_def, delBar_conj]
  ring

/-! ### Continuity and smoothness of Wirtinger derivatives -/

private theorem contDiffOn_delZ_of_isOpen {f : ℂ → ℂ} {Ω : Set ℂ} {m n : WithTop ℕ∞}
    (hf : ContDiffOn ℝ n f Ω) (hΩ : IsOpen Ω) (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (delZ f) Ω := by
  have hfn : delZ f = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ f z 1 - I * fderiv ℝ f z I) := by
    ext z; exact delZ_eq f z
  rw [hfn]
  have hf' : ContDiffOn ℝ m (fderiv ℝ f) Ω := hf.fderiv_of_isOpen hΩ hmn
  have h1 : ContDiffOn ℝ m (fun z => fderiv ℝ f z 1) Ω :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp_contDiffOn hf'
  have hI : ContDiffOn ℝ m (fun z => fderiv ℝ f z I) Ω :=
    (ContinuousLinearMap.apply ℝ ℂ I).contDiff.comp_contDiffOn hf'
  exact contDiffOn_const.mul (h1.sub (contDiffOn_const.mul hI))

theorem contDiffOn_iteratedDelBar_of_isOpen {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∀ {k q : ℕ}, ContDiffOn ℝ (q : ℕ) f Ω → k ≤ q →
      ContDiffOn ℝ ((q - k : ℕ) : WithTop ℕ∞) (iteratedDelBar k f) Ω
  | 0, q, hf, _ => by simpa using hf
  | k + 1, q, hf, hkq => by
    have hk : k ≤ q := Nat.le_of_succ_le hkq
    have hprev := contDiffOn_iteratedDelBar_of_isOpen hΩ hf hk
    have hle : ((q - (k + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((q - k : ℕ) : WithTop ℕ∞) := by
      have hnat : q - (k + 1) + 1 = q - k := by omega
      exact_mod_cast hnat.le
    rw [iteratedDelBar_succ]
    have hfn : delBar (iteratedDelBar k f) =
        fun y => TauCeti.conjWirtingerDeriv (iteratedDelBar k f) y 1 :=
      funext fun y => delBar_def _ y
    rw [hfn]
    exact hprev.conjWirtingerDeriv_apply_of_isOpen hΩ hle 1

theorem IsPolyanalyticOn.contDiffOn {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : IsPolyanalyticOn q f Ω) : ContDiffOn ℝ q f Ω :=
  (isPolyanalyticOn_iff.mp hf).1

theorem IsPolyanalyticOn.iteratedDelBar_eq_zero {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : IsPolyanalyticOn q f Ω) {z : ℂ} (hz : z ∈ Ω) : iteratedDelBar q f z = 0 :=
  (isPolyanalyticOn_iff.mp hf).2 z hz

theorem IsPolyanalyticOn.continuousOn {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hf : IsPolyanalyticOn q f Ω) : ContinuousOn f Ω :=
  hf.contDiffOn.continuousOn

theorem IsPolyanalyticOn.continuousOn_delZ {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsPolyanalyticOn q f Ω) : ContinuousOn (delZ f) Ω := by
  cases q with
  | zero =>
    have h0 : Set.EqOn (delZ f) (fun _ => 0) Ω := fun z hz => by
      have heq : f =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        simpa [iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hw
      rw [delZ_congr heq, delZ_eq]
      simp
    exact continuousOn_const.congr h0
  | succ q =>
    have hle : (0 : WithTop ℕ∞) + 1 ≤ ((q + 1 : ℕ) : WithTop ℕ∞) := by
      have : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
      exact_mod_cast this
    exact (contDiffOn_delZ_of_isOpen hf.contDiffOn hΩ hle).continuousOn

theorem IsPolyanalyticOn.continuousOn_delBar {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsPolyanalyticOn q f Ω) : ContinuousOn (delBar f) Ω := by
  cases q with
  | zero =>
    have h0 : Set.EqOn (delBar f) (fun _ => 0) Ω := fun z hz => by
      have heq : f =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
        filter_upwards [hΩ.mem_nhds hz] with w hw
        simpa [iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hw
      rw [delBar_congr heq, delBar_eq]
      simp
    exact continuousOn_const.congr h0
  | succ q =>
    have hle : (0 : WithTop ℕ∞) + 1 ≤ ((q + 1 : ℕ) : WithTop ℕ∞) := by
      have : 1 ≤ q + 1 := Nat.succ_le_succ (Nat.zero_le q)
      exact_mod_cast this
    have hfn : delBar f = fun y => TauCeti.conjWirtingerDeriv f y 1 :=
      funext fun y => delBar_def f y
    rw [hfn]
    exact (hf.contDiffOn.conjWirtingerDeriv_apply_of_isOpen hΩ hle 1).continuousOn

theorem IsPolyanalyticOn.differentiableAt_real {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (hf : IsPolyanalyticOn q f Ω) {z : ℂ} (hz : z ∈ Ω) : DifferentiableAt ℝ f z := by
  cases q with
  | zero =>
    have heq : f =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      simpa [iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hw
    exact (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq heq
  | succ q =>
    have h1 : ContDiffOn ℝ 1 f Ω :=
      hf.contDiffOn.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q))
    exact (h1.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz)

theorem IsPolyanalyticOn.dilatation_disk {q : ℕ} {f : ℂ → ℂ} {r : ℝ}
    (hf : IsPolyanalyticOn q f unitDisk) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsPolyanalyticOn q (dilatation r f) unitDisk := by
  have hmaps : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) unitDisk unitDisk := fun z hz => by
    rw [mem_unitDisk_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
    calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)
      _ < 1 := by linarith
  have hfn : dilatation r f = f ∘ (fun z : ℂ => (r : ℂ) * z) :=
    funext fun _ => dilatation_apply _ _ _
  rw [isPolyanalyticOn_iff]
  refine ⟨hfn ▸ hf.contDiffOn.comp (contDiffOn_const.mul contDiffOn_id) hmaps, fun z hz => ?_⟩
  rw [iteratedDelBar_dilatation, hf.iteratedDelBar_eq_zero (hmaps hz), mul_zero]

theorem IsPolyanalyticOn.dilatation_uhp {q : ℕ} {f : ℂ → ℂ} {r : ℝ}
    (hf : IsPolyanalyticOn q f upperHalfPlane) (hr0 : 0 < r) :
    IsPolyanalyticOn q (dilatation r f) upperHalfPlane := by
  have hmaps : Set.MapsTo (fun z : ℂ => (r : ℂ) * z) upperHalfPlane upperHalfPlane := fun z hz => by
    rw [mem_upperHalfPlane_iff] at hz ⊢
    simpa [Complex.mul_im] using mul_pos hr0 hz
  have hfn : dilatation r f = f ∘ (fun z : ℂ => (r : ℂ) * z) :=
    funext fun _ => dilatation_apply _ _ _
  rw [isPolyanalyticOn_iff]
  refine ⟨hfn ▸ hf.contDiffOn.comp (contDiffOn_const.mul contDiffOn_id) hmaps, fun z hz => ?_⟩
  rw [iteratedDelBar_dilatation, hf.iteratedDelBar_eq_zero (hmaps hz), mul_zero]

/-! ### Polyanalytic representation theorem (eq. (1), Balk 1991) -/

private theorem iteratedDelBar_add_on {f g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∀ {n : ℕ}, ContDiffOn ℝ (n : ℕ) f Ω → ContDiffOn ℝ (n : ℕ) g Ω →
      ∀ {z : ℂ}, z ∈ Ω →
        iteratedDelBar n (f + g) z = iteratedDelBar n f z + iteratedDelBar n g z
  | 0, _, _, _, _ => by simp [iteratedDelBar_zero]
  | n + 1, hf, hg, z, hz => by
    simp only [iteratedDelBar_succ]
    have hfn : ContDiffOn ℝ (n : ℕ) f Ω := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hgn : ContDiffOn ℝ (n : ℕ) g Ω := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have heq : iteratedDelBar n (f + g) =ᶠ[𝓝 z]
        (iteratedDelBar n f + iteratedDelBar n g) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact iteratedDelBar_add_on hΩ hfn hgn hw
    rw [delBar_congr heq]
    have h1f : ContDiffOn ℝ (1 : ℕ) (iteratedDelBar n f) Ω := by
      simpa using contDiffOn_iteratedDelBar_of_isOpen hΩ hf (Nat.le_succ n)
    have h1g : ContDiffOn ℝ (1 : ℕ) (iteratedDelBar n g) Ω := by
      simpa using contDiffOn_iteratedDelBar_of_isOpen hΩ hg (Nat.le_succ n)
    exact delBar_add
      ((h1f.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz))
      ((h1g.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz))

private theorem iteratedDelBar_sub_on {f g : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    ∀ {n : ℕ}, ContDiffOn ℝ (n : ℕ) f Ω → ContDiffOn ℝ (n : ℕ) g Ω →
      ∀ {z : ℂ}, z ∈ Ω →
        iteratedDelBar n (f - g) z = iteratedDelBar n f z - iteratedDelBar n g z
  | 0, _, _, _, _ => by simp [iteratedDelBar_zero]
  | n + 1, hf, hg, z, hz => by
    simp only [iteratedDelBar_succ]
    have hfn : ContDiffOn ℝ (n : ℕ) f Ω := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hgn : ContDiffOn ℝ (n : ℕ) g Ω := hg.of_le (by exact_mod_cast Nat.le_succ n)
    have heq : iteratedDelBar n (f - g) =ᶠ[𝓝 z]
        (iteratedDelBar n f - iteratedDelBar n g) := by
      filter_upwards [hΩ.mem_nhds hz] with w hw
      exact iteratedDelBar_sub_on hΩ hfn hgn hw
    rw [delBar_congr heq]
    have h1f : ContDiffOn ℝ (1 : ℕ) (iteratedDelBar n f) Ω := by
      simpa using contDiffOn_iteratedDelBar_of_isOpen hΩ hf (Nat.le_succ n)
    have h1g : ContDiffOn ℝ (1 : ℕ) (iteratedDelBar n g) Ω := by
      simpa using contDiffOn_iteratedDelBar_of_isOpen hΩ hg (Nat.le_succ n)
    exact delBar_sub
      ((h1f.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz))
      ((h1g.differentiableOn one_ne_zero z hz).differentiableAt (hΩ.mem_nhds hz))

private theorem iteratedDelBar_finset_sum_on {ι : Type*} (s : Finset ι)
    {F : ι → ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) {n : ℕ}
    (hF : ∀ i ∈ s, ContDiffOn ℝ (n : ℕ) (F i) Ω) {z : ℂ} (hz : z ∈ Ω) :
    iteratedDelBar n (fun w => ∑ i ∈ s, F i w) z = ∑ i ∈ s, iteratedDelBar n (F i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ m : ℕ, ∀ w, iteratedDelBar m (fun _ => (0 : ℂ)) w = 0 := by
      intro m
      induction m with
      | zero => intro w; simp [iteratedDelBar_zero]
      | succ m ih =>
        intro w
        rw [iteratedDelBar_succ]
        have hfn : iteratedDelBar m (fun _ => (0 : ℂ)) = fun _ => 0 := funext ih
        rw [hfn, delBar_eq]
        simp
    simpa using h0 n z
  | @insert a s ha ih =>
    have hFa : ContDiffOn ℝ (n : ℕ) (F a) Ω := hF a (Finset.mem_insert_self a s)
    have hFs : ContDiffOn ℝ (n : ℕ) (fun w => ∑ i ∈ s, F i w) Ω :=
      ContDiffOn.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)
    have hfn : (fun w => ∑ i ∈ insert a s, F i w) = F a + fun w => ∑ i ∈ s, F i w := by
      ext w; exact Finset.sum_insert ha
    rw [hfn, iteratedDelBar_add_on hΩ hFa hFs hz,
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private theorem contDiffOn_real_of_differentiableOn {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n h Ω :=
  (((hh.analyticOnNhd hΩ).contDiffOn hΩ.uniqueDiffOn).restrict_scalars ℝ).of_le le_top

private theorem contDiffOn_conj_pow_mul {m : ℕ} {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (fun w => (starRingEnd ℂ w) ^ m * h w) Ω := by
  have hconj : ContDiffOn ℝ n (starRingEnd ℂ) Ω :=
    Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffOn
  exact (hconj.pow m).mul (contDiffOn_real_of_differentiableOn hΩ hh n)

private theorem iteratedDelBar_conj_pow_mul_eq_zero {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) :
    ∀ {n m : ℕ}, m < n → ∀ {z : ℂ}, z ∈ Ω →
      iteratedDelBar n (fun w => (starRingEnd ℂ w) ^ m * h w) z = 0
  | 0, _, hlt, _, _ => absurd hlt (Nat.not_lt_zero _)
  | n + 1, m, hlt, z, hz => by
    cases m with
    | zero =>
      have h1 : ∀ w ∈ Ω, delBar (fun u => (starRingEnd ℂ u) ^ 0 * h u) w = 0 := fun w hw => by
        have hdw : DifferentiableAt ℂ h w := (hh w hw).differentiableAt (hΩ.mem_nhds hw)
        simpa using delBar_conj_pow_mul (m := 0) hdw
      have hstep : ∀ k : ℕ, ∀ w ∈ Ω,
          iteratedDelBar (k + 1) (fun u => (starRingEnd ℂ u) ^ 0 * h u) w = 0 := by
        intro k
        induction k with
        | zero => intro w hw; simpa [iteratedDelBar_succ, iteratedDelBar_zero] using h1 w hw
        | succ k ihk =>
          intro w hw
          rw [iteratedDelBar_succ]
          have heq : iteratedDelBar (k + 1) (fun u => (starRingEnd ℂ u) ^ 0 * h u) =ᶠ[𝓝 w]
              fun _ => (0 : ℂ) := by
            filter_upwards [hΩ.mem_nhds hw] with u hu
            exact ihk u hu
          rw [delBar_congr heq, delBar_eq]
          simp
      exact hstep n z hz
    | succ m =>
      have hshift : ∀ k : ℕ, ∀ w ∈ Ω,
          iteratedDelBar (k + 1) (fun u => (starRingEnd ℂ u) ^ (m + 1) * h u) w =
            iteratedDelBar k (fun u => ((m + 1 : ℂ)) * ((starRingEnd ℂ u) ^ m * h u)) w := by
        intro k
        induction k with
        | zero =>
          intro w hw
          have hdw : DifferentiableAt ℂ h w := (hh w hw).differentiableAt (hΩ.mem_nhds hw)
          simpa [iteratedDelBar_succ, iteratedDelBar_zero, mul_assoc] using
            delBar_conj_pow_mul (m := m + 1) hdw
        | succ k ihk =>
          intro w hw
          simp only [iteratedDelBar_succ]
          apply delBar_congr
          filter_upwards [hΩ.mem_nhds hw] with u hu
          simpa [iteratedDelBar_succ] using ihk u hu
      rw [hshift n z hz]
      have hconst : ∀ k : ℕ, ∀ w ∈ Ω,
          iteratedDelBar k (fun u => ((m + 1 : ℂ)) * ((starRingEnd ℂ u) ^ m * h u)) w =
            ((m + 1 : ℂ)) * iteratedDelBar k (fun u => (starRingEnd ℂ u) ^ m * h u) w := by
        intro k
        induction k with
        | zero => intro _ _; simp [iteratedDelBar_zero]
        | succ k ihk =>
          intro w hw
          simp only [iteratedDelBar_succ]
          have heq : iteratedDelBar k (fun u => ((m + 1 : ℂ)) * ((starRingEnd ℂ u) ^ m * h u))
              =ᶠ[𝓝 w] fun u => ((m + 1 : ℂ)) *
                iteratedDelBar k (fun v => (starRingEnd ℂ v) ^ m * h v) u := by
            filter_upwards [hΩ.mem_nhds hw] with u hu
            exact ihk u hu
          rw [delBar_congr heq, delBar_const_mul]
      rw [hconst n z hz, iteratedDelBar_conj_pow_mul_eq_zero hΩ hh (Nat.lt_of_succ_lt_succ hlt) hz,
        mul_zero]

private theorem iteratedDelBar_conj_pow_mul_self {h : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hh : DifferentiableOn ℂ h Ω) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ Ω →
      iteratedDelBar n (fun w => (starRingEnd ℂ w) ^ n * h w) z = (n.factorial : ℂ) * h z
  | 0, z, _ => by simp [iteratedDelBar_zero]
  | n + 1, z, hz => by
    have hshift : ∀ k : ℕ, ∀ w ∈ Ω,
        iteratedDelBar (k + 1) (fun u => (starRingEnd ℂ u) ^ (n + 1) * h u) w =
          iteratedDelBar k (fun u => ((n + 1 : ℂ)) * ((starRingEnd ℂ u) ^ n * h u)) w := by
      intro k
      induction k with
      | zero =>
        intro w hw
        have hdw : DifferentiableAt ℂ h w := (hh w hw).differentiableAt (hΩ.mem_nhds hw)
        simpa [iteratedDelBar_succ, iteratedDelBar_zero, mul_assoc] using
          delBar_conj_pow_mul (m := n + 1) hdw
      | succ k ihk =>
        intro w hw
        simp only [iteratedDelBar_succ]
        apply delBar_congr
        filter_upwards [hΩ.mem_nhds hw] with u hu
        simpa [iteratedDelBar_succ] using ihk u hu
    have hconst : ∀ k : ℕ, ∀ w ∈ Ω,
        iteratedDelBar k (fun u => ((n + 1 : ℂ)) * ((starRingEnd ℂ u) ^ n * h u)) w =
          ((n + 1 : ℂ)) * iteratedDelBar k (fun u => (starRingEnd ℂ u) ^ n * h u) w := by
      intro k
      induction k with
      | zero => intro _ _; simp [iteratedDelBar_zero]
      | succ k ihk =>
        intro w hw
        simp only [iteratedDelBar_succ]
        have heq : iteratedDelBar k (fun u => ((n + 1 : ℂ)) * ((starRingEnd ℂ u) ^ n * h u))
            =ᶠ[𝓝 w] fun u => ((n + 1 : ℂ)) *
              iteratedDelBar k (fun v => (starRingEnd ℂ v) ^ n * h v) u := by
          filter_upwards [hΩ.mem_nhds hw] with u hu
          exact ihk u hu
        rw [delBar_congr heq, delBar_const_mul]
    rw [hshift n z hz, hconst n z hz, iteratedDelBar_conj_pow_mul_self hΩ hh n hz]
    simp [Nat.factorial_succ, mul_assoc]

/-- A function on an open set $\Omega \subseteq \mathbb{C}$ is $1$-analytic if and only if it is
holomorphic on $\Omega$ (`main.tex:185-186`). -/
theorem isPolyanalyticOn_one_iff {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) :
    IsPolyanalyticOn 1 f Ω ↔ DifferentiableOn ℂ f Ω := by
  constructor
  · intro hf z hz
    have hdiffR : DifferentiableAt ℝ f z := hf.differentiableAt_real hΩ hz
    have hbar : TauCeti.conjWirtingerDeriv f z 1 = 0 := by
      simpa [iteratedDelBar_succ, iteratedDelBar_zero, delBar_def] using
        hf.iteratedDelBar_eq_zero hz
    have hdiffC : DifferentiableAt ℂ f z :=
      (TauCeti.differentiableAt_iff_conjWirtingerDeriv_apply_one_eq_zero hdiffR).mpr hbar
    exact hdiffC.differentiableWithinAt
  · intro hf
    rw [isPolyanalyticOn_iff]
    refine ⟨contDiffOn_real_of_differentiableOn hΩ hf 1, fun z hz => ?_⟩
    simpa [iteratedDelBar_succ, iteratedDelBar_zero] using
      delBar_of_differentiableAt ((hf z hz).differentiableAt (hΩ.mem_nhds hz))

/-- Polyanalytic representation theorem (eq. (1) of `arXiv:2303.08688`, Balk 1991):
on an open set $\Omega \subseteq \mathbb{C}$, $f$ is $q$-analytic if and only if
$f(z) = \sum_{k=0}^{q-1} \bar{z}^k h_k(z)$ for holomorphic functions $h_0, \dots, h_{q-1}$
on $\Omega$. -/
theorem isPolyanalyticOn_iff_exists_holomorphic_sum {q : ℕ} {f : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) :
    IsPolyanalyticOn q f Ω ↔
      ∃ h : Fin q → (ℂ → ℂ),
        (∀ k, DifferentiableOn ℂ (h k) Ω) ∧
        ∀ z ∈ Ω, f z = ∑ k : Fin q, (starRingEnd ℂ z) ^ k.val * h k z := by
  constructor
  · intro hf
    induction q generalizing f with
    | zero =>
      refine ⟨Fin.elim0, fun k => k.elim0, fun z hz => ?_⟩
      simpa [iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hz
    | succ q ih =>
      set g : ℂ → ℂ := iteratedDelBar q f
      have hg1 : ContDiffOn ℝ (1 : ℕ) g Ω := by
        simpa using contDiffOn_iteratedDelBar_of_isOpen hΩ hf.contDiffOn (Nat.le_succ q)
      have hgPoly : IsPolyanalyticOn 1 g Ω :=
        isPolyanalyticOn_iff.mpr ⟨hg1, fun z hz => by
          simpa [iteratedDelBar_succ, iteratedDelBar_zero, g] using hf.iteratedDelBar_eq_zero hz⟩
      have hgHol : DifferentiableOn ℂ g Ω := (isPolyanalyticOn_one_iff hΩ).mp hgPoly
      set hq : ℂ → ℂ := fun z => ((q.factorial : ℂ)⁻¹) * g z
      have hqHol : DifferentiableOn ℂ hq Ω := (differentiableOn_const _).mul hgHol
      set f' : ℂ → ℂ := fun z => f z - (starRingEnd ℂ z) ^ q * hq z
      have htermCD : ContDiffOn ℝ (q : ℕ) (fun z => (starRingEnd ℂ z) ^ q * hq z) Ω :=
        contDiffOn_conj_pow_mul hΩ hqHol (q : ℕ)
      have hfCDq : ContDiffOn ℝ (q : ℕ) f Ω :=
        hf.contDiffOn.of_le (by exact_mod_cast Nat.le_succ q)
      have hf'Poly : IsPolyanalyticOn q f' Ω := by
        rw [isPolyanalyticOn_iff]
        refine ⟨hfCDq.sub htermCD, fun z hz => ?_⟩
        change iteratedDelBar q (f - fun w => (starRingEnd ℂ w) ^ q * hq w) z = 0
        rw [iteratedDelBar_sub_on hΩ hfCDq htermCD hz,
          iteratedDelBar_conj_pow_mul_self hΩ hqHol q hz]
        have hfac : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
        simp [hq, g, mul_inv_cancel_left₀ hfac]
      obtain ⟨h, hhHol, hhEq⟩ := ih hf'Poly
      refine ⟨Fin.snoc (α := fun _ => ℂ → ℂ) h hq, fun k => ?_, fun z hz => ?_⟩
      · refine Fin.lastCases ?_ ?_ k
        · simpa using hqHol
        · intro j; simpa using hhHol j
      · rw [Fin.sum_univ_castSucc]
        have hsum : ∑ i : Fin q, (starRingEnd ℂ z) ^ (i.castSucc : ℕ) *
            Fin.snoc (α := fun _ => ℂ → ℂ) h hq i.castSucc z = f' z := by
          rw [hhEq z hz]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp
        rw [hsum]
        simp [f']
  · rintro ⟨h, hhHol, hEq⟩
    set S : ℂ → ℂ := fun z => ∑ k : Fin q, (starRingEnd ℂ z) ^ k.val * h k z
    have hSCD : ContDiffOn ℝ (q : ℕ) S Ω :=
      ContDiffOn.sum fun k _ => contDiffOn_conj_pow_mul hΩ (hhHol k) (q : ℕ)
    have hfCD : ContDiffOn ℝ (q : ℕ) f Ω := hSCD.congr hEq
    rw [isPolyanalyticOn_iff]
    refine ⟨hfCD, fun z hz => ?_⟩
    rw [iteratedDelBar_congr hΩ hEq q hz]
    rw [iteratedDelBar_finset_sum_on Finset.univ hΩ
      (fun k _ => contDiffOn_conj_pow_mul hΩ (hhHol k) (q : ℕ)) hz]
    exact Finset.sum_eq_zero fun k _ =>
      iteratedDelBar_conj_pow_mul_eq_zero hΩ (hhHol k) k.isLt hz

/-- Every $q$-analytic polynomial is $q$-analytic on every open set
$\Omega \subseteq \mathbb{C}$. -/
theorem IsPolyanalyticPoly.isPolyanalyticOn {q : ℕ} {P : ℂ → ℂ} (hP : IsPolyanalyticPoly q P)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) : IsPolyanalyticOn q P Ω := by
  rw [isPolyanalyticOn_iff_exists_holomorphic_sum hΩ]
  obtain ⟨h, hh⟩ := isPolyanalyticPoly_iff.mp hP
  exact ⟨fun k z => (h k).eval z, fun k => (h k).differentiable.differentiableOn,
    fun z _ => hh z⟩

/-! ### Uniform polynomial approximation of dilatations $f_r$ on $\mathbb{D}$ -/

/-- Uniform approximation of a holomorphic function $h$ on $\mathbb{D}$ evaluated at $r z$
($0 < r < 1$) and its derivative by a complex polynomial on $\mathbb{D}$. -/
private theorem exists_poly_approx_holomorphic_dilatation {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h unitDisk) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Polynomial ℂ,
      P.eval 0 = h 0 ∧
      (∀ z ∈ unitDisk, ‖P.eval z - h ((r : ℂ) * z)‖ < ε) ∧
      (∀ z ∈ unitDisk,
        ‖(Polynomial.derivative P).eval z - (r : ℂ) * deriv h ((r : ℂ) * z)‖ < ε) := by
  set R : NNReal := ⟨(r + 1) / 2, by linarith⟩
  have hR_pos : (0 : NNReal) < R := by
    change (0 : ℝ) < (r + 1) / 2; linarith
  have hR_lt1 : (R : ℝ) < 1 := by
    change (r + 1) / 2 < 1; linarith
  have hr_ltR : r < (R : ℝ) := by
    change r < (r + 1) / 2; linarith
  have hcb_sub : closedBall (0 : ℂ) (R : ℝ) ⊆ unitDisk := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz
    rw [mem_unitDisk_iff]
    linarith
  have hps : HasFPowerSeriesOnBall h (cauchyPowerSeries h 0 R) 0 R :=
    (hh.mono hcb_sub).hasFPowerSeriesOnBall hR_pos
  set p := cauchyPowerSeries h 0 R
  set c : ℕ → ℂ := fun n => p n (fun _ => 1)
  set M : ℝ := max 0 ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
    ‖h (circleMap 0 (R : ℝ) θ)‖)
  have hM_nonneg : 0 ≤ M := le_max_left _ _
  have hc_le : ∀ n : ℕ, ‖c n‖ ≤ M * (R : ℝ)⁻¹ ^ n := fun n => by
    have h1 : ‖c n‖ ≤ ‖p n‖ * ∏ _i : Fin n, ‖(1 : ℂ)‖ := (p n).le_opNorm (fun _ => 1)
    simp only [norm_one, Finset.prod_const_one, mul_one] at h1
    have h2 : ‖p n‖ ≤ ((2 * Real.pi)⁻¹ * ∫ θ : ℝ in (0 : ℝ)..(2 * Real.pi),
        ‖h (circleMap 0 (R : ℝ) θ)‖) * |(R : ℝ)|⁻¹ ^ n := norm_cauchyPowerSeries_le h 0 R n
    have hRabs : |(R : ℝ)| = (R : ℝ) := abs_of_pos (by exact_mod_cast hR_pos)
    rw [hRabs] at h2
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg (inv_nonneg.mpr (by exact_mod_cast hR_pos.le)) n)))
  set q : ℝ := r / (R : ℝ)
  have hq0 : 0 ≤ q := div_nonneg hr0.le (by exact_mod_cast hR_pos.le)
  have hq1 : q < 1 := (div_lt_one (by exact_mod_cast hR_pos)).mpr hr_ltR
  have hsum0 : Summable (fun n : ℕ => ‖c n‖ * r ^ n) := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
      (fun n => ?_) ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
    have hmul : (R : ℝ)⁻¹ ^ n * r ^ n = q ^ n := by
      rw [← mul_pow, inv_mul_eq_div]
    calc ‖c n‖ * r ^ n ≤ (M * (R : ℝ)⁻¹ ^ n) * r ^ n :=
          mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg hr0.le n)
      _ = M * q ^ n := by rw [mul_assoc, hmul]
  have hsum1 : Summable (fun n : ℕ => (n : ℝ) * ‖c n‖ * r ^ n) := by
    have hgeom : Summable (fun n : ℕ => (n : ℝ) * q ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := q) (by rw [Real.norm_of_nonneg hq0]; exact hq1)
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (norm_nonneg _)) (pow_nonneg hr0.le n))
      (fun n => ?_) (hgeom.mul_left M)
    have hmul : (R : ℝ)⁻¹ ^ n * r ^ n = q ^ n := by
      rw [← mul_pow, inv_mul_eq_div]
    calc (n : ℝ) * ‖c n‖ * r ^ n ≤ (n : ℝ) * (M * (R : ℝ)⁻¹ ^ n) * r ^ n := by
          gcongr; exact hc_le n
      _ = M * ((n : ℝ) * q ^ n) := by rw [← hmul]; ring
  have htail0 : Tendsto (fun N : ℕ => ∑' n : ℕ, ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (∑' n : ℕ, ‖c n‖ * r ^ n) -
        ∑ n ∈ Finset.range (N + 1), ‖c n‖ * r ^ n) atTop (𝓝 ((∑' n : ℕ, ‖c n‖ * r ^ n) -
          ∑' n : ℕ, ‖c n‖ * r ^ n)) :=
      tendsto_const_nhds.sub (hsum0.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h1
    exact h1.congr fun N => by linarith [hsum0.sum_add_tsum_nat_add (N + 1)]
  have htail1 : Tendsto (fun N : ℕ => ∑' n : ℕ, ((n + (N + 1) : ℕ) : ℝ) *
      ‖c (n + (N + 1))‖ * r ^ (n + (N + 1))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => (∑' n : ℕ, (n : ℝ) * ‖c n‖ * r ^ n) -
        ∑ n ∈ Finset.range (N + 1), (n : ℝ) * ‖c n‖ * r ^ n) atTop
        (𝓝 ((∑' n : ℕ, (n : ℝ) * ‖c n‖ * r ^ n) - ∑' n : ℕ, (n : ℝ) * ‖c n‖ * r ^ n)) :=
      tendsto_const_nhds.sub (hsum1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rw [sub_self] at h1
    exact h1.congr fun N => by linarith [hsum1.sum_add_tsum_nat_add (N + 1)]
  have hev0 : ∀ᶠ N in atTop,
      ∑' n : ℕ, ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)) < ε :=
    htail0.eventually (gt_mem_nhds hε)
  have hev1 : ∀ᶠ N in atTop,
      ∑' n : ℕ, ((n + (N + 1) : ℕ) : ℝ) * ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)) < ε :=
    htail1.eventually (gt_mem_nhds hε)
  obtain ⟨N, hN0, hN1⟩ := (hev0.and hev1).exists
  set P : Polynomial ℂ :=
    ∑ n ∈ Finset.range (N + 1), Polynomial.C (c n * (r : ℂ) ^ n) * Polynomial.X ^ n
  have hEval_term : ∀ (z : ℂ), ∀ n : ℕ,
      (p n fun _ => (r : ℂ) * z) = c n * ((r : ℂ) * z) ^ n := fun z n => by
    have hsmul : (fun _ : Fin n => (r : ℂ) * z) =
        fun _ : Fin n => ((r : ℂ) * z) • (1 : ℂ) := by
      ext _; simp
    rw [hsmul, (p n).map_smul_univ, Finset.prod_const, Finset.card_fin, smul_eq_mul, mul_comm]
  have hHasSum : ∀ z ∈ unitDisk,
      HasSum (fun n : ℕ => c n * (r : ℂ) ^ n * z ^ n) (h ((r : ℂ) * z)) := fun z hz => by
    rw [mem_unitDisk_iff] at hz
    have hmem : (r : ℂ) * z ∈ Metric.eball (0 : ℂ) R := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, ← ENNReal.ofReal_coe_nnreal]
      refine (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hR_pos)).mpr ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr0.le
        _ < (R : ℝ) := by linarith
    have hs := hps.hasSum hmem
    simp only [zero_add] at hs
    refine hs.congr_fun fun n => ?_
    rw [hEval_term z n, mul_pow, mul_assoc]
  have hHasSum_deriv : ∀ z ∈ unitDisk,
      HasSum (fun n : ℕ => (n : ℂ) * c n * (r : ℂ) ^ n * z ^ (n - 1))
        ((r : ℂ) * deriv h ((r : ℂ) * z)) := fun z hz => by
    have hU : IsOpen unitDisk := isOpen_unitDisk
    have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ (fun w => c n * (r : ℂ) ^ n * w ^ n) unitDisk :=
      fun n => (differentiableOn_id.pow n).const_mul (c n * (r : ℂ) ^ n)
    have hF_le : ∀ (n : ℕ) (w : ℂ), w ∈ unitDisk →
        ‖c n * (r : ℂ) ^ n * w ^ n‖ ≤ ‖c n‖ * r ^ n := fun n w hw => by
      rw [mem_unitDisk_iff] at hw
      rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
        (pow_le_one₀ (norm_nonneg w) hw.le)
    have hderiv_sum := Complex.hasSum_deriv_of_summable_norm hsum0 hF_diff hU hF_le hz
    have htsum_eq : (fun w => ∑' n : ℕ, c n * (r : ℂ) ^ n * w ^ n) =ᶠ[𝓝 z]
        (fun w => h ((r : ℂ) * w)) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact (hHasSum w hw).tsum_eq
    have hdh : DifferentiableAt ℂ h ((r : ℂ) * z) := by
      rw [mem_unitDisk_iff] at hz
      have hmem : (r : ℂ) * z ∈ unitDisk := by
        rw [mem_unitDisk_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr0.le
          _ < 1 := by linarith
      exact (hh _ hmem).differentiableAt (isOpen_unitDisk.mem_nhds hmem)
    have hderiv_comp : deriv (fun w => h ((r : ℂ) * w)) z = (r : ℂ) * deriv h ((r : ℂ) * z) := by
      have h1 : HasDerivAt (fun w : ℂ => (r : ℂ) * w) (r : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (r : ℂ)
      have h2 := hdh.hasDerivAt.comp z h1
      change deriv (h ∘ fun w : ℂ => (r : ℂ) * w) z = _
      rw [h2.deriv, mul_comm]
    have hts_eq : deriv (fun w => ∑' n : ℕ, c n * (r : ℂ) ^ n * w ^ n) z =
        (r : ℂ) * deriv h ((r : ℂ) * z) := by
      rw [htsum_eq.deriv_eq, hderiv_comp]
    rw [hts_eq] at hderiv_sum
    refine hderiv_sum.congr_fun fun n => ?_
    have hd : HasDerivAt (fun w : ℂ => c n * (r : ℂ) ^ n * w ^ n)
        (c n * (r : ℂ) ^ n * ((n : ℂ) * z ^ (n - 1))) z :=
      (hasDerivAt_pow n z).const_mul (c n * (r : ℂ) ^ n)
    rw [hd.deriv]
    ring
  refine ⟨P, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have hP0 : P.eval 0 = c 0 := by
      change Polynomial.evalRingHom 0 P = c 0
      rw [map_sum]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        simp [zero_pow hb]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0
    have h0 : c 0 = h 0 := by
      have := hps.coeff_zero (fun _ => 1)
      simpa [c, p] using this
    rw [hP0, h0]
  · have hPeval : P.eval z = ∑ n ∈ Finset.range (N + 1), c n * (r : ℂ) ^ n * z ^ n := by
      change Polynomial.evalRingHom z P = _
      rw [map_sum]
      simp
    have hsumZ : Summable (fun n : ℕ => c n * (r : ℂ) ^ n * z ^ n) := (hHasSum z hz).summable
    have hdiff : h ((r : ℂ) * z) - P.eval z =
        ∑' n : ℕ, c (n + (N + 1)) * (r : ℂ) ^ (n + (N + 1)) * z ^ (n + (N + 1)) := by
      rw [hPeval, ← (hHasSum z hz).tsum_eq, ← hsumZ.sum_add_tsum_nat_add (N + 1)]
      ring
    rw [norm_sub_rev, hdiff]
    have hle : ‖∑' n : ℕ, c (n + (N + 1)) * (r : ℂ) ^ (n + (N + 1)) * z ^ (n + (N + 1))‖ ≤
        ∑' n : ℕ, ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)) := by
      have hsumm_shift : Summable (fun n : ℕ => ‖c (n + (N + 1))‖ * r ^ (n + (N + 1))) :=
        hsum0.comp_injective (add_left_injective (N + 1))
      have hbound0 : ∀ n : ℕ,
          ‖c (n + (N + 1)) * (r : ℂ) ^ (n + (N + 1)) * z ^ (n + (N + 1))‖ ≤
            ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)) := fun n => by
        have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
        rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
          (pow_le_one₀ (norm_nonneg z) hz'.le)
      have hsumm_norm := hsumm_shift.of_nonneg_of_le (fun _ => norm_nonneg _) hbound0
      exact (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_mono hsumm_shift hbound0)
    exact hle.trans_lt hN0
  · have hPderiv : (Polynomial.derivative P).eval z =
        ∑ n ∈ Finset.range (N + 1), (n : ℂ) * c n * (r : ℂ) ^ n * z ^ (n - 1) := by
      change Polynomial.evalRingHom z (Polynomial.derivative P) = _
      simp only [P, map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hsumZ : Summable (fun n : ℕ => (n : ℂ) * c n * (r : ℂ) ^ n * z ^ (n - 1)) :=
      (hHasSum_deriv z hz).summable
    have hdiff : (r : ℂ) * deriv h ((r : ℂ) * z) - (Polynomial.derivative P).eval z =
        ∑' n : ℕ, ((n + (N + 1) : ℕ) : ℂ) * c (n + (N + 1)) * (r : ℂ) ^ (n + (N + 1)) *
          z ^ (n + (N + 1) - 1) := by
      rw [hPderiv, ← (hHasSum_deriv z hz).tsum_eq, ← hsumZ.sum_add_tsum_nat_add (N + 1)]
      ring
    rw [norm_sub_rev, hdiff]
    have hsumm_shift : Summable (fun n : ℕ => ((n + (N + 1) : ℕ) : ℝ) *
        ‖c (n + (N + 1))‖ * r ^ (n + (N + 1))) :=
      hsum1.comp_injective (add_left_injective (N + 1))
    have hbound : ∀ n : ℕ,
        ‖((n + (N + 1) : ℕ) : ℂ) * c (n + (N + 1)) * (r : ℂ) ^ (n + (N + 1)) *
          z ^ (n + (N + 1) - 1)‖ ≤
        ((n + (N + 1) : ℕ) : ℝ) * ‖c (n + (N + 1))‖ * r ^ (n + (N + 1)) := fun n => by
      have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact mul_le_of_le_one_right
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) (pow_nonneg hr0.le _))
        (pow_le_one₀ (norm_nonneg z) hz'.le)
    have hsumm_norm := hsumm_shift.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
    have hle := (norm_tsum_le_tsum_norm hsumm_norm).trans (hsumm_norm.tsum_mono hsumm_shift hbound)
    exact hle.trans_lt hN1

/-- Uniform approximation of the dilatation $f_r$ ($0 < r < 1$) of a $q$-analytic function on
$\mathbb{D}$ by a $q$-analytic polynomial $P$ matching $f_r(0)$ and uniformly approximating
both $\partial_z f_r$ and $\partial_{\bar{z}} f_r$ on $\mathbb{D}$. -/
theorem exists_polyanalyticPoly_uniform_approx_dilatation {q : ℕ} {f : ℂ → ℂ}
    (hf : IsPolyanalyticOn q f unitDisk) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ → ℂ, IsPolyanalyticPoly q P ∧ P 0 = dilatation r f 0 ∧
      (∀ z ∈ unitDisk, ‖delZ P z - delZ (dilatation r f) z‖ < ε) ∧
      (∀ z ∈ unitDisk, ‖delBar P z - delBar (dilatation r f) z‖ < ε) := by
  cases q with
  | zero =>
    refine ⟨fun _ => 0, isPolyanalyticPoly_iff.mpr ⟨Fin.elim0, fun _ => rfl⟩, ?_,
      fun z hz => ?_, fun z hz => ?_⟩
    · have h0mem : (0 : ℂ) ∈ unitDisk := by simp [mem_unitDisk_iff]
      have hf0 : f 0 = 0 := by simpa [iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero h0mem
      simp [dilatation_apply, hf0]
    · have hfd : dilatation r f =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_unitDisk.mem_nhds hz] with w hw
        have hmem : (r : ℂ) * w ∈ unitDisk := by
          rw [mem_unitDisk_iff] at hw ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          calc r * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg w)
            _ < 1 := by linarith
        simpa [dilatation_apply, iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hmem
      rw [delZ_congr hfd, sub_self, norm_zero]
      exact hε
    · have hfd : dilatation r f =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_unitDisk.mem_nhds hz] with w hw
        have hmem : (r : ℂ) * w ∈ unitDisk := by
          rw [mem_unitDisk_iff] at hw ⊢
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          calc r * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg w)
            _ < 1 := by linarith
        simpa [dilatation_apply, iteratedDelBar_zero] using hf.iteratedDelBar_eq_zero hmem
      rw [delBar_congr hfd, sub_self, norm_zero]
      exact hε
  | succ q =>
    obtain ⟨h, hhHol, hhEq⟩ := (isPolyanalyticOn_iff_exists_holomorphic_sum isOpen_unitDisk).mp hf
    set δ : ℝ := ε / (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ))
    have hδ : 0 < δ := by positivity
    have hchoose : ∀ k : Fin (q + 1), ∃ Q : Polynomial ℂ,
        Q.eval 0 = h k 0 ∧
        (∀ z ∈ unitDisk, ‖Q.eval z - h k ((r : ℂ) * z)‖ < δ) ∧
        (∀ z ∈ unitDisk,
          ‖(Polynomial.derivative Q).eval z - (r : ℂ) * deriv (h k) ((r : ℂ) * z)‖ < δ) :=
      fun k => exists_poly_approx_holomorphic_dilatation (hhHol k) hr0 hr1 hδ
    choose Q hQ0 hQval hQder using hchoose
    set Rpoly : Fin (q + 1) → Polynomial ℂ := fun k => Polynomial.C ((r : ℂ) ^ k.val) * Q k
    set P : ℂ → ℂ := fun z => ∑ k : Fin (q + 1), (starRingEnd ℂ z) ^ k.val * (Rpoly k).eval z
    have hfr_eq : Set.EqOn (dilatation r f)
        (fun z => ∑ k : Fin (q + 1),
          (starRingEnd ℂ z) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * z))) unitDisk := by
      intro z hz
      have hmem : (r : ℂ) * z ∈ unitDisk := by
        rw [mem_unitDisk_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg z)
          _ < 1 := by linarith
      rw [dilatation_apply, hhEq _ hmem]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Complex.conj_ofReal, mul_pow]
      ring
    have hdelZ_sum : ∀ {F : Fin (q + 1) → ℂ → ℂ} {z : ℂ},
        (∀ k, DifferentiableAt ℝ (F k) z) →
        delZ (fun w => ∑ k : Fin (q + 1), F k w) z = ∑ k : Fin (q + 1), delZ (F k) z := by
      intro F z hF
      have haux : ∀ s : Finset (Fin (q + 1)),
          delZ (fun w => ∑ k ∈ s, F k w) z = ∑ k ∈ s, delZ (F k) z := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => rw [Finset.sum_empty, delZ_eq]; simp
        | @insert a s ha ih =>
          have hfn : (fun w => ∑ k ∈ insert a s, F k w) = F a + fun w => ∑ k ∈ s, F k w := by
            ext w; exact Finset.sum_insert ha
          have hsD : DifferentiableAt ℝ (fun w => ∑ k ∈ s, F k w) z :=
            DifferentiableAt.fun_sum fun k _ => hF k
          rw [hfn, delZ_add (hF a) hsD, ih, Finset.sum_insert ha]
      exact haux Finset.univ
    have hdelBar_sum : ∀ {F : Fin (q + 1) → ℂ → ℂ} {z : ℂ},
        (∀ k, DifferentiableAt ℝ (F k) z) →
        delBar (fun w => ∑ k : Fin (q + 1), F k w) z = ∑ k : Fin (q + 1), delBar (F k) z := by
      intro F z hF
      rw [delBar_def, TauCeti.conjWirtingerDeriv_fun_sum (fun k _ => hF k)]
      simp [delBar_def]
    refine ⟨P, isPolyanalyticPoly_iff.mpr ⟨Rpoly, fun _ => rfl⟩, ?_,
      fun z hz => ?_, fun z hz => ?_⟩
    · have h0mem : (0 : ℂ) ∈ unitDisk := by simp [mem_unitDisk_iff]
      rw [hfr_eq h0mem]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Rpoly, hQ0 k]
    · have hmem : (r : ℂ) * z ∈ unitDisk := by
        rw [mem_unitDisk_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg z)
          _ < 1 := by linarith
      have hfr_nhds : dilatation r f =ᶠ[𝓝 z]
          fun w => ∑ k : Fin (q + 1),
            (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w)) := by
        filter_upwards [isOpen_unitDisk.mem_nhds hz] with w hw
        exact hfr_eq hw
      rw [delZ_congr hfr_nhds]
      have hRP_diff : ∀ k : Fin (q + 1), DifferentiableAt ℂ (fun w => (Rpoly k).eval w) z :=
        fun k => (Rpoly k).differentiable.differentiableAt
      have hH_diff : ∀ k : Fin (q + 1),
          DifferentiableAt ℂ (fun w => (r : ℂ) ^ k.val * h k ((r : ℂ) * w)) z := fun k => by
        have hd1 : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z :=
          (differentiableAt_id).const_mul (r : ℂ)
        exact (((hhHol k _ hmem).differentiableAt
          (isOpen_unitDisk.mem_nhds hmem)).comp z hd1).const_mul _
      have hconjD : DifferentiableAt ℝ (starRingEnd ℂ) z :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt
      have hP_delZ : delZ P z = ∑ k : Fin (q + 1),
          delZ (fun w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w) z :=
        hdelZ_sum (F := fun k w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w)
          fun k => (hconjD.pow k.val).mul ((hRP_diff k).restrictScalars ℝ)
      have hH_delZ : delZ (fun w => ∑ k : Fin (q + 1),
          (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z =
          ∑ k : Fin (q + 1),
            delZ (fun w => (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z :=
        hdelZ_sum (F := fun k w =>
          (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w)))
          fun k => (hconjD.pow k.val).mul ((hH_diff k).restrictScalars ℝ)
      rw [hP_delZ, hH_delZ, ← Finset.sum_sub_distrib]
      have hstrict : ‖∑ k : Fin (q + 1),
          (delZ (fun w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w) z -
            delZ (fun w => (starRingEnd ℂ w) ^ k.val *
              ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z)‖ <
          ∑ _k : Fin (q + 1), δ := by
        refine (norm_sum_le _ _).trans_lt ?_
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
        rw [delZ_conj_pow_mul (hRP_diff k), delZ_conj_pow_mul (hH_diff k)]
        have hdR : deriv (fun w => (Rpoly k).eval w) z =
            (r : ℂ) ^ k.val * (Polynomial.derivative (Q k)).eval z := by
          have h1 : (fun w => (Rpoly k).eval w) = fun w => (r : ℂ) ^ k.val * (Q k).eval w := by
            ext w; simp [Rpoly]
          rw [h1, deriv_const_mul _ (Q k).differentiable.differentiableAt, Polynomial.deriv]
        have hdH : deriv (fun w => (r : ℂ) ^ k.val * h k ((r : ℂ) * w)) z =
            (r : ℂ) ^ k.val * ((r : ℂ) * deriv (h k) ((r : ℂ) * z)) := by
          have hdh := (hhHol k _ hmem).differentiableAt (isOpen_unitDisk.mem_nhds hmem)
          have h1 : HasDerivAt (fun w : ℂ => (r : ℂ) * w) (r : ℂ) z := by
            simpa using (hasDerivAt_id z).const_mul (r : ℂ)
          have h2 := (hdh.hasDerivAt.comp z h1).const_mul ((r : ℂ) ^ k.val)
          change deriv (fun y => (r : ℂ) ^ k.val * (h k ∘ fun w => (r : ℂ) * w) y) z = _
          rw [h2.deriv]; ring
        rw [hdR, hdH]
        have hfac : (starRingEnd ℂ z) ^ k.val * ((r : ℂ) ^ k.val *
              (Polynomial.derivative (Q k)).eval z) -
            (starRingEnd ℂ z) ^ k.val * ((r : ℂ) ^ k.val *
              ((r : ℂ) * deriv (h k) ((r : ℂ) * z))) =
            (starRingEnd ℂ z) ^ k.val * (r : ℂ) ^ k.val *
              ((Polynomial.derivative (Q k)).eval z -
                (r : ℂ) * deriv (h k) ((r : ℂ) * z)) := by ring
        rw [hfac, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj,
          Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
        have h1 : ‖z‖ ^ k.val * r ^ k.val ≤ 1 := by
          calc ‖z‖ ^ k.val * r ^ k.val ≤ 1 * 1 :=
                mul_le_mul (pow_le_one₀ (norm_nonneg z) hz'.le)
                  (pow_le_one₀ hr0.le hr1.le) (pow_nonneg hr0.le _) zero_le_one
            _ = 1 := one_mul 1
        calc ‖z‖ ^ k.val * r ^ k.val *
              ‖(Polynomial.derivative (Q k)).eval z - (r : ℂ) * deriv (h k) ((r : ℂ) * z)‖
            ≤ 1 * ‖(Polynomial.derivative (Q k)).eval z -
                (r : ℂ) * deriv (h k) ((r : ℂ) * z)‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ < δ := by rw [one_mul]; exact hQder k z hz
      refine hstrict.trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hge1 : (1 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le q)
      have hsimp : ((q + 1 : ℕ) : ℝ) * δ = ε / ((q + 1 : ℕ) : ℝ) := by
        dsimp [δ]; field_simp
      rw [hsimp]
      exact div_le_self hε.le hge1
    · have hmem : (r : ℂ) * z ∈ unitDisk := by
        rw [mem_unitDisk_iff] at hz ⊢
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        calc r * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hr1.le (norm_nonneg z)
          _ < 1 := by linarith
      have hfr_nhds : dilatation r f =ᶠ[𝓝 z]
          fun w => ∑ k : Fin (q + 1),
            (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w)) := by
        filter_upwards [isOpen_unitDisk.mem_nhds hz] with w hw
        exact hfr_eq hw
      rw [delBar_congr hfr_nhds]
      have hRP_diff : ∀ k : Fin (q + 1), DifferentiableAt ℂ (fun w => (Rpoly k).eval w) z :=
        fun k => (Rpoly k).differentiable.differentiableAt
      have hH_diff : ∀ k : Fin (q + 1),
          DifferentiableAt ℂ (fun w => (r : ℂ) ^ k.val * h k ((r : ℂ) * w)) z := fun k => by
        have hd1 : DifferentiableAt ℂ (fun w : ℂ => (r : ℂ) * w) z :=
          (differentiableAt_id).const_mul (r : ℂ)
        exact (((hhHol k _ hmem).differentiableAt
          (isOpen_unitDisk.mem_nhds hmem)).comp z hd1).const_mul _
      have hconjD : DifferentiableAt ℝ (starRingEnd ℂ) z :=
        Complex.conjCLE.toContinuousLinearMap.differentiableAt
      have hP_delBar : delBar P z = ∑ k : Fin (q + 1),
          delBar (fun w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w) z :=
        hdelBar_sum (F := fun k w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w)
          fun k => (hconjD.pow k.val).mul ((hRP_diff k).restrictScalars ℝ)
      have hH_delBar : delBar (fun w => ∑ k : Fin (q + 1),
          (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z =
          ∑ k : Fin (q + 1),
            delBar (fun w => (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z :=
        hdelBar_sum (F := fun k w =>
          (starRingEnd ℂ w) ^ k.val * ((r : ℂ) ^ k.val * h k ((r : ℂ) * w)))
          fun k => (hconjD.pow k.val).mul ((hH_diff k).restrictScalars ℝ)
      rw [hP_delBar, hH_delBar, ← Finset.sum_sub_distrib]
      have hstrict : ‖∑ k : Fin (q + 1),
          (delBar (fun w => (starRingEnd ℂ w) ^ k.val * (Rpoly k).eval w) z -
            delBar (fun w => (starRingEnd ℂ w) ^ k.val *
              ((r : ℂ) ^ k.val * h k ((r : ℂ) * w))) z)‖ <
          ∑ _k : Fin (q + 1), ((q + 1 : ℕ) : ℝ) * δ := by
        refine (norm_sum_le _ _).trans_lt ?_
        refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun k _ => ?_
        rw [delBar_conj_pow_mul (hRP_diff k), delBar_conj_pow_mul (hH_diff k)]
        have hfac : (k.val : ℂ) * (starRingEnd ℂ z) ^ (k.val - 1) * (Rpoly k).eval z -
            (k.val : ℂ) * (starRingEnd ℂ z) ^ (k.val - 1) *
              ((r : ℂ) ^ k.val * h k ((r : ℂ) * z)) =
            (k.val : ℂ) * (starRingEnd ℂ z) ^ (k.val - 1) * (r : ℂ) ^ k.val *
              ((Q k).eval z - h k ((r : ℂ) * z)) := by
          simp only [Rpoly, Polynomial.eval_mul, Polynomial.eval_C]
          ring
        rw [hfac, norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hr0.le]
        have hz' : ‖z‖ < 1 := mem_unitDisk_iff.mp hz
        have h1 : ‖z‖ ^ (k.val - 1) * r ^ k.val ≤ 1 := by
          calc ‖z‖ ^ (k.val - 1) * r ^ k.val ≤ 1 * 1 :=
                mul_le_mul (pow_le_one₀ (norm_nonneg z) hz'.le)
                  (pow_le_one₀ hr0.le hr1.le) (pow_nonneg hr0.le _) zero_le_one
            _ = 1 := one_mul 1
        have hk_le : (k.val : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt.le
        calc (k.val : ℝ) * ‖z‖ ^ (k.val - 1) * r ^ k.val * ‖(Q k).eval z - h k ((r : ℂ) * z)‖
            = (k.val : ℝ) * (‖z‖ ^ (k.val - 1) * r ^ k.val) *
                ‖(Q k).eval z - h k ((r : ℂ) * z)‖ := by ring
          _ ≤ ((q + 1 : ℕ) : ℝ) * 1 * ‖(Q k).eval z - h k ((r : ℂ) * z)‖ := by
              gcongr
          _ < ((q + 1 : ℕ) : ℝ) * δ := by
              rw [mul_one]
              exact mul_lt_mul_of_pos_left (hQval k z hz) (by positivity)
      refine hstrict.trans_le ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]
      have hpos : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
      exact le_rfl

end Papers.arxiv_2303_08688
