module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon J. A. Malham, "Coagulation,
   non-associative algebras and binary trees", arXiv:2307.00029 (v2),
   https://arxiv.org/abs/2307.00029. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Papers.arxiv_2307_00029.BanachCoagulation
public import TauCeti.Analysis.SpecialFunctions.BesselI

/-!
# Separable Fourier/DFT Decoupling and Multiplicative Bessel Solution

Formalizes Section 4 separable-kernel transforms and exact Bessel `I_1` multiplicative solution
with the Section 5(ii) gelation transition from Simon J. A. Malham, *"Coagulation,
non-associative algebras and binary trees"*, `arXiv:2307.00029v2`, under standard Lean axioms:
Bernstein & modified cosine decoupling (`coagtrees.tex:1320-1346`), complex Fourier Eq. (27)–(28)
under zero-extension, bilinear/additive kernels, and zero- vs. even/odd-extension counterexample
(`coagtrees.tex:1353-1386`, `1501-1505`), scaled `ZMod n → ℂ` DFT (`coagtrees.tex:1360-1401`),
and Bessel `I_1` positivity, `t → 0⁺` limit, mass transition (`1` vs. `1 / t < 1`), and
Smoluchowski PDE (`coagtrees.tex:961-963`, `1435-1441`, `1544-1550`). -/
@[expose] public section
namespace Papers.arxiv_2307_00029
open MeasureTheory Filter Topology
open scoped FourierTransform Real
/-! ### Section 4.1: Separable Bernstein and modified Bernstein cosine transforms -/
/-- Separable-kernel decoupling for the Bernstein transform on `(0, ∞)^2`. -/
theorem bernstein_separable_decoupling (k g f : ℝ → ℝ) (s : ℝ) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), transformedKernel bernsteinKernel s p.1 p.2 *
      (k p.1 * k p.2) * g p.1 * f p.2) = -(1 / 2 : ℝ) *
      generalTransform bernsteinKernel (fun x ↦ k x * g x) s *
      generalTransform bernsteinKernel (fun x ↦ k x * f x) s := by
  have hgt (φ : ℝ → ℝ) : generalTransform bernsteinKernel φ s =
      ∫ y in Set.Ioi (0 : ℝ), (1 - Real.exp (-s * y)) * φ y := rfl
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) (g := fun p : ℝ × ℝ ↦
      (-(1 / 2 : ℝ)) * (((1 - Real.exp (-s * p.1)) * (k p.1 * g p.1)) *
        ((1 - Real.exp (-s * p.2)) * (k p.2 * f p.2)))) fun ⟨y, z⟩ _ ↦ by
      rw [transformedKernel_bernsteinKernel]; ring, integral_const_mul,
    Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul
      (fun y ↦ (1 - Real.exp (-s * y)) * (k y * g y))
      (fun z ↦ (1 - Real.exp (-s * z)) * (k z * f z)) (Set.Ioi 0) (Set.Ioi 0), ← hgt, ← hgt]; ring
/-- Kernel `h(s, x) = 2 x cos(2 π s x)` of the modified Bernstein cosine transform. -/
noncomputable def modBernsteinCosKernel (s x : ℝ) : ℝ := 2 * x * Real.cos (2 * Real.pi * s * x)
/-- Pointwise formula for `modBernsteinCosKernel`. -/
@[simp] theorem modBernsteinCosKernel_apply (s x : ℝ) :
    modBernsteinCosKernel s x = 2 * x * Real.cos (2 * Real.pi * s * x) := rfl
/-- Exact four-term trigonometric decomposition of `transformedKernel modBernsteinCosKernel`. -/
theorem transformedKernel_modBernsteinCosKernel (s y z : ℝ) :
    transformedKernel modBernsteinCosKernel s y z =
      y * Real.cos (2 * Real.pi * s * y) * (Real.cos (2 * Real.pi * s * z) - 1) +
      (Real.cos (2 * Real.pi * s * y) - 1) * (z * Real.cos (2 * Real.pi * s * z)) -
      y * Real.sin (2 * Real.pi * s * y) * Real.sin (2 * Real.pi * s * z) -
      Real.sin (2 * Real.pi * s * y) * (z * Real.sin (2 * Real.pi * s * z)) := by
  have hdef : transformedKernel modBernsteinCosKernel s y z = (1 / 2 : ℝ) *
      (modBernsteinCosKernel s (y + z) - modBernsteinCosKernel s y -
        modBernsteinCosKernel s z) := rfl
  rw [hdef, modBernsteinCosKernel_apply, modBernsteinCosKernel_apply, modBernsteinCosKernel_apply,
    show 2 * Real.pi * s * (y + z) = 2 * Real.pi * s * y + 2 * Real.pi * s * z by ring,
    Real.cos_add]; ring
private theorem integrableOn_bdd_mul_real {φ ψ : ℝ → ℝ} {C : ℝ} (hφ : IntegrableOn φ (Set.Ioi 0))
    (hψ_cont : Continuous ψ) (hψ_bdd : ∀ x : ℝ, |ψ x| ≤ C) :
    IntegrableOn (fun x ↦ ψ x * φ x) (Set.Ioi 0) := by
  refine (hφ.norm.const_mul C).mono' (hψ_cont.aestronglyMeasurable.mul hφ.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
  rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψ_bdd x) (norm_nonneg _)
private theorem setIntegral_prod_add_Ioi {𝕜 : Type*} [RCLike 𝕜] (u₁ v₁ u₂ v₂ : ℝ → 𝕜)
    (hu₁ : IntegrableOn u₁ (Set.Ioi 0)) (hv₁ : IntegrableOn v₁ (Set.Ioi 0))
    (hu₂ : IntegrableOn u₂ (Set.Ioi 0)) (hv₂ : IntegrableOn v₂ (Set.Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ u₁ p.1 * v₁ p.2 + u₂ p.1 * v₂ p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), (u₁ p.1 * v₁ p.2 + u₂ p.1 * v₂ p.2)) =
      (∫ y in Set.Ioi 0, u₁ y) * (∫ z in Set.Ioi 0, v₁ z) +
        (∫ y in Set.Ioi 0, u₂ y) * (∫ z in Set.Ioi 0, v₂ z) := by
  have hp {u v : ℝ → 𝕜} (hu : IntegrableOn u (Set.Ioi 0)) (hv : IntegrableOn v (Set.Ioi 0)) :
      IntegrableOn (fun p : ℝ × ℝ ↦ u p.1 * v p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    have h := hu.integrable.mul_prod hv.integrable
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ] at h
  exact ⟨(hp hu₁ hv₁).integrable.add (hp hu₂ hv₂).integrable, by
    rw [integral_add (hp hu₁ hv₁).integrable (hp hu₂ hv₂).integrable]
    simp only [Measure.volume_eq_prod ℝ ℝ, setIntegral_prod_mul]⟩
/-- Four-term separable decoupling of the coagulation integral under `modBernsteinCosKernel`. -/
theorem modBernsteinCos_separable_decoupling (k g f : ℝ → ℝ) (s : ℝ)
    (hkg : IntegrableOn (fun x ↦ k x * g x) (Set.Ioi 0))
    (hxkg : IntegrableOn (fun x ↦ x * (k x * g x)) (Set.Ioi 0))
    (hkf : IntegrableOn (fun x ↦ k x * f x) (Set.Ioi 0))
    (hxkf : IntegrableOn (fun x ↦ x * (k x * f x)) (Set.Ioi 0)) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      transformedKernel modBernsteinCosKernel s p.1 p.2 * (k p.1 * k p.2) * g p.1 * f p.2) =
    (∫ y in Set.Ioi 0, y * Real.cos (2 * Real.pi * s * y) * (k y * g y)) *
      (∫ z in Set.Ioi 0, (Real.cos (2 * Real.pi * s * z) - 1) * (k z * f z)) +
    (∫ y in Set.Ioi 0, (Real.cos (2 * Real.pi * s * y) - 1) * (k y * g y)) *
      (∫ z in Set.Ioi 0, z * Real.cos (2 * Real.pi * s * z) * (k z * f z)) -
    (∫ y in Set.Ioi 0, y * Real.sin (2 * Real.pi * s * y) * (k y * g y)) *
      (∫ z in Set.Ioi 0, Real.sin (2 * Real.pi * s * z) * (k z * f z)) -
    (∫ y in Set.Ioi 0, Real.sin (2 * Real.pi * s * y) * (k y * g y)) *
      (∫ z in Set.Ioi 0, z * Real.sin (2 * Real.pi * s * z) * (k z * f z)) := by
  let θ (x : ℝ) : ℝ := 2 * Real.pi * s * x
  have hc1 (x : ℝ) : |Real.cos (θ x) - 1| ≤ 2 := abs_le.mpr
    ⟨by linarith [Real.neg_one_le_cos (θ x)], by linarith [Real.cos_le_one (θ x)]⟩
  have hcos : ∀ {φ : ℝ → ℝ}, IntegrableOn (fun x ↦ x * φ x) (Set.Ioi 0) →
      IntegrableOn (fun x ↦ x * Real.cos (θ x) * φ x) (Set.Ioi 0) := fun h ↦
    (integrableOn_bdd_mul_real h (by dsimp only [θ]; fun_prop)
      fun x ↦ Real.abs_cos_le_one (θ x)).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hsin : ∀ {φ : ℝ → ℝ}, IntegrableOn (fun x ↦ x * φ x) (Set.Ioi 0) →
      IntegrableOn (fun x ↦ x * Real.sin (θ x) * φ x) (Set.Ioi 0) := fun h ↦
    (integrableOn_bdd_mul_real h (by dsimp only [θ]; fun_prop)
      fun x ↦ Real.abs_sin_le_one (θ x)).congr_fun (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  obtain ⟨h12_i, h12_v⟩ := setIntegral_prod_add_Ioi _ _ _ _ (hcos hxkg)
    (integrableOn_bdd_mul_real hkf (by dsimp [θ]; fun_prop) hc1)
    (integrableOn_bdd_mul_real hkg (by dsimp [θ]; fun_prop) hc1) (hcos hxkf)
  obtain ⟨h34_i, h34_v⟩ := setIntegral_prod_add_Ioi _ _ _ _ (hsin hxkg)
    (integrableOn_bdd_mul_real hkf (by dsimp [θ]; fun_prop) fun x ↦ Real.abs_sin_le_one (θ x))
    (integrableOn_bdd_mul_real hkg (by dsimp [θ]; fun_prop) fun x ↦ Real.abs_sin_le_one (θ x))
    (hsin hxkf)
  refine (setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
    fun ⟨y, z⟩ _ ↦ ?_).trans ((integral_sub h12_i.integrable h34_i.integrable).trans
      (by rw [h12_v, h34_v]; ring))
  dsimp only [θ]; rw [transformedKernel_modBernsteinCosKernel]; ring
/-! ### Section 4.2: Complex Fourier transform, separable decoupling, and zero-extension -/
/-- Complex Fourier transform `∫_{ℝ} e^{2 π i s x} f(x) dx`, realized via Mathlib's `𝓕⁻`. -/
noncomputable def paperFourier (f : ℝ → ℂ) (s : ℝ) : ℂ := 𝓕⁻ f s
/-- Inverse Fourier transform `∫_{ℝ} e^{-2 π i s x} F(s) ds`, realized via Mathlib's `𝓕`. -/
noncomputable def paperFourierInv (F : ℝ → ℂ) (x : ℝ) : ℂ := 𝓕 F x
/-- Integral representation `paperFourier f s = ∫_{x ∈ ℝ} e^{2 π i s x} f(x) dx`. -/
theorem paperFourier_eq_integral (f : ℝ → ℂ) (s : ℝ) :
    paperFourier f s = ∫ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * s * x) * f x := by
  rw [paperFourier, Real.fourierInv_eq']; exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [RCLike.inner_apply, conj_trivial, smul_eq_mul]; congr 1; push_cast; ring_nf)
/-- Integral representation `paperFourierInv F x = ∫_{s ∈ ℝ} e^{-2 π i s x} F(s) ds`. -/
theorem paperFourierInv_eq_integral (F : ℝ → ℂ) (x : ℝ) :
    paperFourierInv F x = ∫ s : ℝ, Complex.exp (-2 * Real.pi * Complex.I * s * x) * F s := by
  rw [paperFourierInv, Real.fourier_real_eq_integral_exp_smul]; exact integral_congr_ae
    (ae_of_all _ fun s ↦ by dsimp only; rw [smul_eq_mul]; congr 1; push_cast; ring_nf)
/-- Complex linear Fourier kernel `h(s, x) = x e^{2 π i s x}`. -/
noncomputable def complexLinearKernel (s x : ℝ) : ℂ :=
  (x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s * x)
/-- Pointwise formula for `complexLinearKernel`. -/
@[simp] theorem complexLinearKernel_apply (s x : ℝ) :
    complexLinearKernel s x = (x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s * x) := rfl
/-- Symmetrized complex kernel `H(s, y, z) = (1 / 2) (h(s, y + z) - h(s, y) - h(s, z))`. -/
noncomputable def complexTransformedKernel (h : ℝ → ℝ → ℂ) (s y z : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (h s (y + z) - h s y - h s z)
/-- Pointwise formula for `complexTransformedKernel`. -/
@[simp] theorem complexTransformedKernel_apply (h : ℝ → ℝ → ℂ) (s y z : ℝ) :
    complexTransformedKernel h s y z = (1 / 2 : ℂ) * (h s (y + z) - h s y - h s z) := rfl
/-- Exact factorization of `complexTransformedKernel complexLinearKernel`. -/
theorem complexTransformedKernel_complexLinearKernel (s y z : ℝ) :
    complexTransformedKernel complexLinearKernel s y z = (1 / 2 : ℂ) *
      ((y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s * y) *
          (Complex.exp (2 * Real.pi * Complex.I * s * z) - 1) +
        (Complex.exp (2 * Real.pi * Complex.I * s * y) - 1) *
          ((z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * s * z))) := by
  rw [complexTransformedKernel_apply, complexLinearKernel_apply, complexLinearKernel_apply,
    complexLinearKernel_apply]; push_cast; rw [show 2 * (Real.pi : ℂ) * Complex.I * s * (y + z) =
      2 * (Real.pi : ℂ) * Complex.I * s * y + 2 * (Real.pi : ℂ) * Complex.I * s * z by ring,
    Complex.exp_add]; ring
/-- For `φ : ℝ → ℂ` vanishing on `(-∞, 0)`, `paperFourier φ s` reduces to `(0, ∞)`. -/
theorem paperFourier_of_neg_eq_zero {φ : ℝ → ℂ} (hφ : ∀ x < 0, φ x = 0) (s : ℝ) :
    paperFourier φ s =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), Complex.exp (2 * Real.pi * Complex.I * s * x) * φ x := by
  rw [paperFourier_eq_integral, ← integral_Ici_eq_integral_Ioi, ← integral_indicator
    measurableSet_Ici (f := fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s * x) * φ x)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only; by_cases hx : 0 ≤ x
  · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx)]
  · rw [Set.indicator_of_notMem (fun h ↦ hx (Set.mem_Ici.mp h)), hφ x (not_le.mp hx), mul_zero]
private theorem integrableOn_cexp_mul_Ioi {φ : ℝ → ℂ} (hφ : IntegrableOn φ (Set.Ioi 0)) (s : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s * x) * φ x) (Set.Ioi 0) :=
  hφ.norm.mono' (((by fun_prop : Continuous _).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
    <| by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
          rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * s * x =
            ((2 * Real.pi * s * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
private theorem paperFourier_sub_zero_of_neg_eq_zero {φ : ℝ → ℂ} (hφ_supp : ∀ x < 0, φ x = 0)
    (hφ_int : IntegrableOn φ (Set.Ioi 0)) (s : ℝ) : paperFourier φ s - paperFourier φ 0 =
      ∫ x : ℝ in Set.Ioi (0 : ℝ), (Complex.exp (2 * Real.pi * Complex.I * s * x) - 1) * φ x := by
  rw [paperFourier_of_neg_eq_zero hφ_supp s, paperFourier_of_neg_eq_zero hφ_supp 0,
    show (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ) * x) * φ x) = φ by
      ext x; simp, ← integral_sub (integrableOn_cexp_mul_Ioi hφ_int s) hφ_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
/-- Fourier product `(1/2)(𝓕(Φ₁)(s)(𝓕(Ψ₂)(s)-𝓕(Ψ₂)(0)) + (𝓕(Ψ₁)(s)-𝓕(Ψ₁)(0))𝓕(Φ₂)(s))`. -/
noncomputable def fourierProdFormula (Ψ₁ Φ₁ Ψ₂ Φ₂ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (paperFourier Φ₁ s * (paperFourier Ψ₂ s - paperFourier Ψ₂ 0) +
    (paperFourier Ψ₁ s - paperFourier Ψ₁ 0) * paperFourier Φ₂ s)
private theorem complexFourier_rankOne_decoupling (k₁ k₂ g f : ℝ → ℂ) (s : ℝ)
    (hg_supp : ∀ x < 0, g x = 0) (hf_supp : ∀ x < 0, f x = 0)
    (hkg : IntegrableOn (fun x : ℝ ↦ k₁ x * g x) (Set.Ioi 0))
    (hkf : IntegrableOn (fun x : ℝ ↦ k₂ x * f x) (Set.Ioi 0))
    (hxkg : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k₁ x * g x) (Set.Ioi 0))
    (hxkf : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k₂ x * f x) (Set.Ioi 0)) :
    IntegrableOn (fun p : ℝ × ℝ ↦ complexTransformedKernel complexLinearKernel s p.1 p.2 *
        (k₁ p.1 * k₂ p.2) * g p.1 * f p.2) (Set.Ioi 0 ×ˢ Set.Ioi 0) ∧
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), complexTransformedKernel complexLinearKernel s
        p.1 p.2 * (k₁ p.1 * k₂ p.2) * g p.1 * f p.2) =
      fourierProdFormula (fun x ↦ k₁ x * g x) (fun x ↦ (x : ℂ) * k₁ x * g x)
        (fun x ↦ k₂ x * f x) (fun x ↦ (x : ℂ) * k₂ x * f x) s := by
  let e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * s * x)
  have hV₁ : IntegrableOn (fun z : ℝ ↦ (e z - 1) * (k₂ z * f z)) (Set.Ioi 0) :=
    ((integrableOn_cexp_mul_Ioi hkf s).sub hkf).congr_fun
      (fun _ _ ↦ by dsimp only [e, Pi.sub_apply]; ring) measurableSet_Ioi
  have hU₂ : IntegrableOn (fun y : ℝ ↦ (e y - 1) * (k₁ y * g y)) (Set.Ioi 0) :=
    ((integrableOn_cexp_mul_Ioi hkg s).sub hkg).congr_fun
      (fun _ _ ↦ by dsimp only [e, Pi.sub_apply]; ring) measurableSet_Ioi
  obtain ⟨h12_i, h12_v⟩ := setIntegral_prod_add_Ioi _ _ _ _
    (integrableOn_cexp_mul_Ioi hxkg s) hV₁ hU₂ (integrableOn_cexp_mul_Ioi hxkf s)
  have hfun_eq : (fun p : ℝ × ℝ ↦ complexTransformedKernel complexLinearKernel s p.1 p.2 *
        (k₁ p.1 * k₂ p.2) * g p.1 * f p.2) = fun p : ℝ × ℝ ↦ (1 / 2 : ℂ) *
      ((e p.1 * ((p.1 : ℂ) * k₁ p.1 * g p.1)) * ((e p.2 - 1) * (k₂ p.2 * f p.2)) +
        ((e p.1 - 1) * (k₁ p.1 * g p.1)) * (e p.2 * ((p.2 : ℂ) * k₂ p.2 * f p.2))) := by
    ext ⟨y, z⟩; dsimp only [e]; rw [complexTransformedKernel_complexLinearKernel]; ring
  refine ⟨hfun_eq ▸ h12_i.const_mul (1 / 2 : ℂ), ?_⟩
  rw [hfun_eq, fourierProdFormula, integral_const_mul, h12_v]; dsimp only [e]
  rw [← paperFourier_of_neg_eq_zero (fun x hx ↦ by simp [hg_supp x hx]) s,
    ← paperFourier_of_neg_eq_zero (fun x hx ↦ by simp [hf_supp x hx]) s,
    ← paperFourier_sub_zero_of_neg_eq_zero (fun x hx ↦ by simp [hf_supp x hx]) hkf s,
    ← paperFourier_sub_zero_of_neg_eq_zero (fun x hx ↦ by simp [hg_supp x hx]) hkg s]
/-- Complex Fourier decoupling for `K(y, z) = k(y) k(z)` with zero-extended `g` and `f`. -/
theorem complexFourier_separable_decoupling (k g f : ℝ → ℂ) (s : ℝ)
    (hg_supp : ∀ x < 0, g x = 0) (hf_supp : ∀ x < 0, f x = 0)
    (hkg : IntegrableOn (fun x : ℝ ↦ k x * g x) (Set.Ioi 0))
    (hxkg : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k x * g x) (Set.Ioi 0))
    (hkf : IntegrableOn (fun x : ℝ ↦ k x * f x) (Set.Ioi 0))
    (hxkf : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k x * f x) (Set.Ioi 0)) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), complexTransformedKernel complexLinearKernel s
        p.1 p.2 * (k p.1 * k p.2) * g p.1 * f p.2) =
    (1 / 2 : ℂ) * (paperFourier (fun x : ℝ ↦ (x : ℂ) * k x * g x) s *
        (paperFourier (fun x : ℝ ↦ k x * f x) s - paperFourier (fun x : ℝ ↦ k x * f x) 0) +
      (paperFourier (fun x : ℝ ↦ k x * g x) s - paperFourier (fun x : ℝ ↦ k x * g x) 0) *
        paperFourier (fun x : ℝ ↦ (x : ℂ) * k x * f x) s) :=
  (complexFourier_rankOne_decoupling k k g f s hg_supp hf_supp hkg hkf hxkg hxkf).2
/-- Complex Fourier decoupling for `K(y, z) = ∑_{i, j < l} c_{i j} k_i y k_j z`. -/
theorem complexFourier_bilinearSum_decoupling (l : ℕ) (c : ℕ → ℕ → ℂ) (k : ℕ → ℝ → ℂ)
    (K : ℝ → ℝ → ℂ) (g f : ℝ → ℂ) (s : ℝ)
    (hK : ∀ y z : ℝ, K y z = ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, c i j * k i y * k j z)
    (hg_supp : ∀ x < 0, g x = 0) (hf_supp : ∀ x < 0, f x = 0)
    (hkg : ∀ i < l, IntegrableOn (fun x : ℝ ↦ k i x * g x) (Set.Ioi 0))
    (hxkg : ∀ i < l, IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k i x * g x) (Set.Ioi 0))
    (hkf : ∀ j < l, IntegrableOn (fun x : ℝ ↦ k j x * f x) (Set.Ioi 0))
    (hxkf : ∀ j < l, IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k j x * f x) (Set.Ioi 0)) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), complexTransformedKernel complexLinearKernel s
        p.1 p.2 * K p.1 p.2 * g p.1 * f p.2) =
      ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, c i j *
        fourierProdFormula (fun x ↦ k i x * g x) (fun x ↦ (x : ℂ) * k i x * g x)
          (fun x ↦ k j x * f x) (fun x ↦ (x : ℂ) * k j x * f x) s := by
  let term (i j : ℕ) (p : ℝ × ℝ) : ℂ := c i j *
    (complexTransformedKernel complexLinearKernel s p.1 p.2 * (k i p.1 * k j p.2) * g p.1 * f p.2)
  have hrk (i j : ℕ) (hi : i ∈ Finset.range l) (hj : j ∈ Finset.range l) :=
    complexFourier_rankOne_decoupling (k i) (k j) g f s hg_supp hf_supp
      (hkg i (Finset.mem_range.mp hi)) (hkf j (Finset.mem_range.mp hj))
      (hxkg i (Finset.mem_range.mp hi)) (hxkf j (Finset.mem_range.mp hj))
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi)
      (g := fun p ↦ ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, term i j p) fun ⟨y, z⟩ _ ↦ by
        rw [hK y z, Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by dsimp [term]; ring,
    integral_finsetSum _ fun i hi ↦ integrable_finsetSum _ fun j hj ↦
      (hrk i j hi hj).1.const_mul (c i j)]
  refine Finset.sum_congr rfl fun i hi ↦ (integral_finsetSum _ fun j hj ↦
    (hrk i j hi hj).1.const_mul (c i j)).trans (Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_const_mul, (hrk i j hi hj).2])
/-- Complex Fourier decoupling for an additive coagulation kernel `K(y, z) = k(y) + k(z)`. -/
theorem complexFourier_additive_decoupling (k g f : ℝ → ℂ) (s : ℝ)
    (hg_supp : ∀ x < 0, g x = 0) (hf_supp : ∀ x < 0, f x = 0)
    (hg : IntegrableOn g (Set.Ioi 0)) (hxg : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * g x) (Set.Ioi 0))
    (hkg : IntegrableOn (fun x : ℝ ↦ k x * g x) (Set.Ioi 0))
    (hxkg : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k x * g x) (Set.Ioi 0))
    (hf : IntegrableOn f (Set.Ioi 0)) (hxf : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * f x) (Set.Ioi 0))
    (hkf : IntegrableOn (fun x : ℝ ↦ k x * f x) (Set.Ioi 0))
    (hxkf : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * k x * f x) (Set.Ioi 0)) :
    (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), complexTransformedKernel complexLinearKernel s
        p.1 p.2 * (k p.1 + k p.2) * g p.1 * f p.2) =
      fourierProdFormula (fun x ↦ k x * g x) (fun x ↦ (x : ℂ) * k x * g x) f
        (fun x ↦ (x : ℂ) * f x) s + fourierProdFormula g (fun x ↦ (x : ℂ) * g x)
        (fun x ↦ k x * f x) (fun x ↦ (x : ℂ) * k x * f x) s := by
  have h1 := complexFourier_rankOne_decoupling k (fun _ ↦ 1) g f s hg_supp hf_supp hkg
    (by simpa using hf) hxkg (by simpa using hxf)
  have h2 := complexFourier_rankOne_decoupling (fun _ ↦ 1) k g f s hg_supp hf_supp
    (by simpa using hg) hkf (by simpa using hxg) hxkf
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) (g := fun p ↦
      complexTransformedKernel complexLinearKernel s p.1 p.2 * (k p.1 * 1) * g p.1 * f p.2 +
      complexTransformedKernel complexLinearKernel s p.1 p.2 * (1 * k p.2) * g p.1 * f p.2)
    fun ⟨_, _⟩ _ ↦ by dsimp only; ring, integral_add h1.1.integrable h2.1.integrable, h1.2, h2.2]
  simp only [one_mul, mul_one]
/-! ### Section 4.3: Zero-extension vs. even/odd extension counterexample -/
private theorem integral_pow_mul_exp_neg_mul_Ioi (n : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-(c * x))) (Set.Ioi 0) ∧
    (∫ x in Set.Ioi 0, x ^ n * Real.exp (-(c * x))) = (n.factorial : ℝ) / c ^ (n + 1) := by
  have hg := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hc
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by
    push_cast; rfl, Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div] at hg
  have hval : (∫ x in Set.Ioi 0, x ^ n * Real.exp (-(c * x))) = (n.factorial : ℝ) / c ^ (n + 1) :=
    (setIntegral_congr_fun measurableSet_Ioi fun x (_ : 0 < x) ↦ by
      rw [Real.rpow_natCast]).trans hg
  exact ⟨Integrable.of_integral_ne_zero (by rw [hval]; positivity), hval⟩
/-- Even extension `φ(|x|)` of a real-valued profile `φ : ℝ → ℝ` to a complex function on `ℝ`. -/
noncomputable def evenExt (φ : ℝ → ℝ) (x : ℝ) : ℂ := (φ |x| : ℂ)
/-- Odd extension `sign(x) φ(|x|)` (vanishing at `0`) of `φ : ℝ → ℝ` to a complex function. -/
noncomputable def oddExt (φ : ℝ → ℝ) (x : ℝ) : ℂ :=
  if 0 < x then (φ x : ℂ) else if x < 0 then -(φ (-x) : ℂ) else 0
private theorem conj_cexp_two_pi (s x : ℝ) :
    starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * s * x)) =
      Complex.exp (2 * Real.pi * Complex.I * s * ((-x : ℝ) : ℂ)) := by
  have hc2 : starRingEnd ℂ (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal (2 : ℝ)
  rw [← Complex.exp_conj]; apply congrArg Complex.exp
  simp only [map_mul, hc2, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
private theorem paperFourier_evenExt_im (φ : ℝ → ℝ) (s : ℝ) :
    (paperFourier (evenExt φ) s).im = 0 := Complex.conj_eq_iff_im.mp <| by
  rw [paperFourier_eq_integral, ← integral_conj]
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (integral_neg_eq_self
    (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * s * x) * evenExt φ x) volume)
  dsimp only [evenExt]; rw [map_mul, conj_cexp_two_pi, Complex.conj_ofReal, abs_neg]
private theorem paperFourier_oddExt_re (φ : ℝ → ℝ) (s : ℝ) :
    (paperFourier (oddExt φ) s).re = 0 := by
  have hconj : starRingEnd ℂ (paperFourier (oddExt φ) s) = -paperFourier (oddExt φ) s := by
    rw [paperFourier_eq_integral, ← integral_conj, ← integral_neg]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans (integral_neg_eq_self
      (fun x : ℝ ↦ -(Complex.exp (2 * Real.pi * Complex.I * s * x) * oddExt φ x)) volume)
    have hodd : starRingEnd ℂ (oddExt φ x) = -oddExt φ (-x) := by
      dsimp only [oddExt]; split_ifs <;> simp_all <;> linarith
    change starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * s * x) * oddExt φ x) =
      -(Complex.exp (2 * Real.pi * Complex.I * s * ((-x : ℝ) : ℂ)) * oddExt φ (-x))
    rw [map_mul, conj_cexp_two_pi, hodd]; ring
  replace hconj := congrArg Complex.re hconj
  simp only [Complex.conj_re, Complex.neg_re] at hconj; linarith
private theorem integrableOn_mul_cexp_Ioi {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) * Complex.exp (a * x)) (Set.Ioi 0) := by
  refine (integral_pow_mul_exp_neg_mul_Ioi 1 (by linarith : 0 < -a.re)).1.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.le, Complex.norm_exp,
    show (a * (x : ℂ)).re = -(-a.re * x) by simp, pow_one]
private theorem integral_mul_cexp_Ioi_neg_one_re {a : ℂ} (ha : a.re = -1) :
    (∫ x : ℝ in Set.Ioi 0, (x : ℂ) * Complex.exp (a * x)) = 1 / a ^ 2 := by
  have ha0 : a ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at ha; norm_num at ha
  let F (x : ℝ) : ℂ := ((a * (x : ℂ) - 1) / a ^ 2) * Complex.exp (a * x)
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F ((x : ℂ) * Complex.exp (a * x)) x := fun x _ ↦
    (by have hl : HasDerivAt (fun z : ℂ ↦ a * z) a (x : ℂ) := by
          simpa using (hasDerivAt_id (x : ℂ)).const_mul a
        exact (((hl.sub_const 1).div_const (a ^ 2)).mul hl.cexp).congr_deriv
          (by field_simp [ha0]; ring) :
      HasDerivAt (fun z : ℂ ↦ ((a * z - 1) / a ^ 2) * Complex.exp (a * z)) _ _).comp_ofReal
  have hlim_x : Tendsto (fun x : ℝ ↦ (x : ℂ) * Complex.exp (a * x)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).congr'
        (Filter.eventually_atTop.mpr ⟨0, fun x (hx : 0 ≤ x) ↦ by
          dsimp only; rw [pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx,
            Complex.norm_exp, show (a * (x : ℂ)).re = -x by simp [ha]]⟩)
  have hlim_F : Tendsto F atTop (𝓝 0) := by
    rw [show F = fun x : ℝ ↦ (1 / a) * ((x : ℂ) * Complex.exp (a * x)) -
        (1 / a ^ 2) * Complex.exp (a * x) from funext fun x ↦ by dsimp [F]; field_simp [ha0],
      show (0 : ℂ) = (1 / a) * 0 - (1 / a ^ 2) * 0 by simp]
    exact (hlim_x.const_mul _).sub ((tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Complex.norm_exp, ha] using Real.tendsto_exp_neg_atTop_nhds_zero)).const_mul _)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_mul_cexp_Ioi (by linarith : a.re < 0)) hlim_F]
  dsimp only [F]; rw [Complex.ofReal_zero, mul_zero, zero_sub, Complex.exp_zero]; ring
/-- Counterexample (`g = f = 1_{[0, ∞)} e^{-x}`, `k = 1`, `s = 1 / 4`) for parity extensions. -/
theorem complexFourier_extension_counterexample :
    let g₀ : ℝ → ℝ := fun x ↦ if 0 ≤ x then Real.exp (-x) else 0
    let g : ℝ → ℂ := fun x ↦ (g₀ x : ℂ); let xg₀ : ℝ → ℝ := fun x ↦ x * g₀ x
    let xg : ℝ → ℂ := fun x ↦ (x : ℂ) * g x; let s : ℝ := 1 / 4
    let J : ℂ := ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ),
      complexTransformedKernel complexLinearKernel s p.1 p.2 * (1 * 1) * g p.1 * g p.2
    J = fourierProdFormula g xg g xg s ∧ J.re ≠ 0 ∧ J.im ≠ 0 ∧
    fourierProdFormula (evenExt g₀) (evenExt xg₀) (evenExt g₀) (evenExt xg₀) s ≠ J ∧
    fourierProdFormula (oddExt g₀) (oddExt xg₀) (oddExt g₀) (oddExt xg₀) s ≠ J ∧
    fourierProdFormula (evenExt g₀) (oddExt xg₀) (evenExt g₀) (oddExt xg₀) s ≠ J := by
  intro g₀ g xg₀ xg s J
  have hg_supp (x : ℝ) (hx : x < 0) : g x = 0 := by
    simp [g, g₀, ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)]
  have hg_on {x : ℝ} (hx : 0 < x) : g x = Complex.exp (-(x : ℂ)) := by
    simp [g, g₀, ite_eq_left_iff.mpr fun h ↦ absurd hx.le h, Complex.ofReal_exp]
  have hg_int : IntegrableOn (fun x : ℝ ↦ (1 : ℂ) * g x) (Set.Ioi 0) :=
    (integrableOn_exp_mul_complex_Ioi (by norm_num : (-1 : ℂ).re < 0) 0).congr_fun
      (fun x hx ↦ by dsimp only; rw [one_mul, hg_on hx, neg_one_mul]) measurableSet_Ioi
  have hxg_int : IntegrableOn (fun x : ℝ ↦ (x : ℂ) * 1 * g x) (Set.Ioi 0) :=
    (integrableOn_mul_cexp_Ioi (by norm_num : (-1 : ℂ).re < 0)).congr_fun
      (fun x hx ↦ by dsimp only; rw [mul_one, hg_on hx, neg_one_mul]) measurableSet_Ioi
  have hJ_zero : J = fourierProdFormula g xg g xg s := by
    simpa [J, fourierProdFormula, xg] using complexFourier_separable_decoupling
      (fun _ ↦ 1) g g s hg_supp hg_supp hg_int hxg_int hg_int hxg_int
  have hFg (r : ℝ) : paperFourier g r = -1 / (-1 + 2 * Real.pi * Complex.I * r) := by
    let b : ℂ := -1 + 2 * Real.pi * Complex.I * r
    rw [paperFourier_of_neg_eq_zero hg_supp r, setIntegral_congr_fun measurableSet_Ioi
        (g := fun x : ℝ ↦ Complex.exp (b * x)) fun x hx ↦ by
          dsimp [b]; rw [hg_on hx, ← Complex.exp_add]; congr 1; ring,
      integral_exp_mul_complex_Ioi (by simp [b] : b.re < 0) 0, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]
  let ω : ℝ := Real.pi / 2; let a : ℂ := -1 + (ω : ℂ) * Complex.I
  have ha_re1 : a.re = -1 := by simp [a]
  have ha_ne : a ≠ 0 := fun h ↦ by rw [h] at ha_re1; norm_num at ha_re1
  have hFxg_s : paperFourier xg s = 1 / a ^ 2 := by
    rw [paperFourier_of_neg_eq_zero (fun x hx ↦ by dsimp [xg]; rw [hg_supp x hx, mul_zero]) s,
      setIntegral_congr_fun measurableSet_Ioi (g := fun x : ℝ ↦ (x : ℂ) * Complex.exp (a * x))
        fun x hx ↦ by dsimp only [xg, s, a, ω]; rw [hg_on hx, mul_comm (Complex.exp _) _,
          mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring,
      integral_mul_cexp_Ioi_neg_one_re ha_re1]
  have hJ_val : J = ((ω : ℂ) * Complex.I) / (1 - (ω : ℂ) * Complex.I) ^ 3 := by
    rw [hJ_zero, fourierProdFormula, hFg s, hFg 0, hFxg_s,
      show (-1 : ℂ) + 2 * Real.pi * Complex.I * (s : ℂ) = a by dsimp [s, a, ω]; push_cast; ring,
      show (-1 : ℂ) + 2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) = -1 by simp,
      show 1 - (ω : ℂ) * Complex.I = -a by dsimp [a]; ring]; field_simp [ha_ne]; ring
  have hω_bd : (3 : ℝ) / 2 < ω ∧ ω < 1.6 :=
    ⟨by dsimp [ω]; linarith [Real.pi_gt_three], by dsimp [ω]; linarith [Real.pi_lt_d2]⟩
  have hω2 : 2 < ω ^ 2 ∧ ω ^ 2 < 3 := ⟨by nlinarith [hω_bd.1], by nlinarith [hω_bd.2]⟩
  have h1_ne : (1 - (ω : ℂ) * Complex.I) ^ 3 ≠ 0 := pow_ne_zero 3 fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hDJ : (((1 + ω ^ 2) ^ 3 : ℝ) : ℂ) * J =
      ((ω ^ 2 * (ω ^ 2 - 3) : ℝ) : ℂ) + ((ω * (1 - 3 * ω ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [hJ_val, ← mul_div_assoc, div_eq_iff h1_ne]
    push_cast; apply Complex.ext <;> simp [pow_succ] <;> ring
  have hre_eq : (1 + ω ^ 2) ^ 3 * J.re = ω ^ 2 * (ω ^ 2 - 3) := by
    simpa [pow_succ] using congrArg Complex.re hDJ
  have him_eq : (1 + ω ^ 2) ^ 3 * J.im = ω * (1 - 3 * ω ^ 2) := by
    simpa [pow_succ] using congrArg Complex.im hDJ
  have hJ_re : J.re ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hre_eq; nlinarith
  have hJ_im : J.im ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at him_eq; nlinarith
  exact ⟨hJ_zero, hJ_re, hJ_im, fun h ↦ hJ_im (h ▸ by simp [fourierProdFormula,
      paperFourier_evenExt_im]), fun h ↦ hJ_im (h ▸ by simp [fourierProdFormula,
      paperFourier_oddExt_re]), fun h ↦ hJ_re (h ▸ by simp [fourierProdFormula,
      paperFourier_evenExt_im, paperFourier_oddExt_re])⟩
/-! ### Section 4.4: Scaled discrete Fourier transform and discrete separable product -/
/-- Scaled `n`-mode discrete Fourier transform `h ∑_{ν ∈ ZMod n} e^{2 π i ν k / n} u_ν`. -/
noncomputable def scaledDFT {n : ℕ} [NeZero n] (h : ℝ) (u : ZMod n → ℂ) (k : ZMod n) : ℂ :=
  (h : ℂ) * ZMod.dft u (-k)
/-- Scaled `n`-mode inverse DFT `(h n)⁻¹ ∑_{k ∈ ZMod n} e^{-2 π i ν k / n} v_k`. -/
noncomputable def scaledInvDFT {n : ℕ} [NeZero n] (h : ℝ) (v : ZMod n → ℂ) (ν : ZMod n) : ℂ :=
  (h : ℂ)⁻¹ * ZMod.dft.symm v (-ν)
/-- Explicit sum representation of `scaledDFT` in terms of `ZMod.stdAddChar`. -/
theorem scaledDFT_eq_sum {n : ℕ} [NeZero n] (h : ℝ) (u : ZMod n → ℂ) (k : ZMod n) :
    scaledDFT h u k = (h : ℂ) * ∑ ν : ZMod n, ZMod.stdAddChar (ν * k) * u ν := by
  rw [scaledDFT, ZMod.dft_apply]; congr 1; exact Finset.sum_congr rfl fun ν _ ↦ by simp [mul_neg]
/-- Zero-frequency evaluation `scaledDFT h u 0 = h ∑_{ν ∈ ZMod n} u_ν`. -/
@[simp] theorem scaledDFT_zero {n : ℕ} [NeZero n] (h : ℝ) (u : ZMod n → ℂ) :
    scaledDFT h u 0 = (h : ℂ) * ∑ ν : ZMod n, u ν := by
  rw [scaledDFT, neg_zero, ZMod.dft_apply_zero]
/-- Explicit sum representation of `scaledInvDFT` in terms of `ZMod.stdAddChar`. -/
theorem scaledInvDFT_eq_sum {n : ℕ} [NeZero n] (h : ℝ) (v : ZMod n → ℂ) (ν : ZMod n) :
    scaledInvDFT h v ν = (h : ℂ)⁻¹ * ((n : ℂ)⁻¹ * ∑ k, ZMod.stdAddChar (-(ν * k)) * v k) := by
  rw [scaledInvDFT, ZMod.invDFT_apply, smul_eq_mul]; congr 2
  exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_neg, mul_comm k ν, smul_eq_mul]
/-- Exact discrete Fourier inversion `scaledInvDFT h (scaledDFT h u) = u` for `h ≠ 0`. -/
theorem scaledInvDFT_scaledDFT {n : ℕ} [NeZero n] {h : ℝ} (hh : h ≠ 0) (u : ZMod n → ℂ) :
    scaledInvDFT h (scaledDFT h u) = u := by
  ext ν; have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  have hcomp : scaledDFT h u = (h : ℂ) • ZMod.dft (fun j ↦ u (-j)) := by
    ext k; rw [scaledDFT, Pi.smul_apply, smul_eq_mul, ZMod.dft_comp_neg]
  rw [scaledInvDFT, hcomp, map_smul, Pi.smul_apply, smul_eq_mul, ZMod.dft.symm_apply_apply,
    neg_neg, ← mul_assoc, inv_mul_cancel₀ hhC, one_mul]
/-- Right inverse identity `scaledDFT h (scaledInvDFT h v) = v` for `h ≠ 0`. -/
theorem scaledDFT_scaledInvDFT {n : ℕ} [NeZero n] {h : ℝ} (hh : h ≠ 0) (v : ZMod n → ℂ) :
    scaledDFT h (scaledInvDFT h v) = v := by
  ext k; have hhC : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  rw [scaledDFT, show scaledInvDFT h v = (h : ℂ)⁻¹ • fun ν ↦ ZMod.dft.symm v (-ν) from rfl,
    map_smul, Pi.smul_apply, smul_eq_mul, congrFun (ZMod.dft_comp_neg (ZMod.dft.symm v)) (-k),
    neg_neg, ZMod.dft.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ hhC, one_mul]
/-- Shifted equispaced nodal grid `x_ν = (ν.val + 1) h` on `(0, L]` avoiding `x = 0`. -/
def shiftedGridNode {n : ℕ} (h : ℝ) (ν : ZMod n) : ℝ := ((ν.val + 1 : ℕ) : ℝ) * h
/-- Discrete separable coagulation product operator in Fourier mode space on `ZMod n`. -/
noncomputable def discreteSeparableProd {n : ℕ} [NeZero n] (h : ℝ)
    (ℓ_d k_d g_d f_d : ZMod n → ℂ) (m : ZMod n) : ℂ :=
  (1 / 2 : ℂ) * (scaledDFT h (fun ν ↦ ℓ_d ν * k_d ν * g_d ν) m *
      (scaledDFT h (fun ν ↦ k_d ν * f_d ν) m - scaledDFT h (fun ν ↦ k_d ν * f_d ν) 0) +
    (scaledDFT h (fun ν ↦ k_d ν * g_d ν) m - scaledDFT h (fun ν ↦ k_d ν * g_d ν) 0) *
      scaledDFT h (fun ν ↦ ℓ_d ν * k_d ν * f_d ν) m)
/-- Symmetry and zero-mode vanishing (`m = 0`) of `discreteSeparableProd`. -/
theorem discreteSeparableProd_symm_and_zero {n : ℕ} [NeZero n] (h : ℝ)
    (ℓ_d k_d g_d f_d : ZMod n → ℂ) (m : ZMod n) :
    discreteSeparableProd h ℓ_d k_d g_d f_d m = discreteSeparableProd h ℓ_d k_d f_d g_d m ∧
      discreteSeparableProd h ℓ_d k_d g_d f_d 0 = 0 :=
  ⟨by dsimp only [discreteSeparableProd]; ring, by dsimp only [discreteSeparableProd]; ring⟩
/-! ### Section 4.5 & Section 5(ii): Exact Bessel `I_1` solution and gelation mass transition -/
/-- Singular exponential initial data `g_0(x) = e^{-x} / x` on `(0, ∞)`. -/
noncomputable def besselInitData (x : ℝ) : ℝ := Real.exp (-x) / x
/-- Multiplicative-kernel solution `g(x; t) = e^{-(1 + t) x} I_1(2 x √t) / (x^2 √t)`. -/
noncomputable def besselCoagSol (t x : ℝ) : ℝ :=
  Real.exp (-(1 + t) * x) * Real.besselI 1 (2 * x * √t) / (x ^ 2 * √t)
/-- Strict positivity `0 < besselCoagSol t x` for all `t > 0` and `x > 0`. -/
theorem besselCoagSol_pos {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 < besselCoagSol t x := by
  have hsq : 0 < √t := Real.sqrt_pos.mpr ht; rw [besselCoagSol]
  have := Real.besselI_pos (ν := 1) (x := 2 * x * √t) (by norm_num) (by positivity); positivity
/-- Exact convergent power-series expansion of `besselCoagSol t x` for `t > 0` and `x > 0`. -/
theorem hasSum_besselCoagSol {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : HasSum (fun j : ℕ ↦
    Real.exp (-(1 + t) * x) * (x ^ (2 * j) / x * t ^ j / ((j.factorial : ℝ) * (j + 1).factorial)))
      (besselCoagSol t x) := by
  have hsq : 0 < √t := Real.sqrt_pos.mpr ht
  have hb := (Real.hasSum_besselI_natCast 1 (2 * x * √t)).mul_left
    (Real.exp (-(1 + t) * x) / (x ^ 2 * √t))
  rw [show Real.exp (-(1 + t) * x) / (x ^ 2 * √t) * Real.besselI (1 : ℕ) (2 * x * √t) =
      besselCoagSol t x by rw [Nat.cast_one, besselCoagSol]; ring] at hb
  refine hb.congr_fun fun j ↦ ?_; rw [show (2 * x * √t / 2) ^ (2 * j + 1) =
    x ^ (2 * j) * x * t ^ j * √t by rw [show 2 * x * √t / 2 = x * √t by ring, pow_succ,
      mul_pow x √t (2 * j), pow_mul √t 2 j, Real.sq_sqrt ht.le]; ring]; field_simp
/-- Pointwise convergence `besselCoagSol t x → besselInitData x` as `t → 0⁺` for every `x > 0`. -/
theorem tendsto_besselCoagSol_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ besselCoagSol t x) (𝓝[>] 0) (𝓝 (besselInitData x)) := by
  have hu : Tendsto (fun t : ℝ ↦ 2 * x * √t) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((Real.continuous_sqrt.tendsto 0).const_mul (2 * x)).mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      have := Real.sqrt_pos.mpr ht; exact Set.mem_Ioi.mpr (by positivity)⟩
  have hb := (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero 1).comp hu
  rw [show (1 : ℝ) + 1 = (1 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial 1,
    Nat.factorial_one, Nat.cast_one, inv_one] at hb
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(1 + t) * x) / x) (𝓝[>] 0)
      (𝓝 (besselInitData x)) := by
    simpa [besselInitData] using ((by fun_prop : Continuous fun t : ℝ ↦
      Real.exp (-(1 + t) * x) / x).tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := hexp.mul hb; rw [mul_one] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ?_)
  have hsq : 0 < √t := Real.sqrt_pos.mpr ht; dsimp only [Function.comp_apply]
  rw [show 2 * x * √t / 2 = x * √t by ring, Real.rpow_neg_one, besselCoagSol]; field_simp
private theorem catalan_mul_factorial_mul_factorial (j : ℕ) :
    catalan j * j.factorial * (j + 1).factorial = (2 * j).factorial := by
  have h1 := succ_mul_catalan_eq_centralBinom j; rw [Nat.centralBinom_eq_two_mul_choose] at h1
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : j ≤ 2 * j)
  rw [show 2 * j - j = j by omega, ← h1] at h2
  exact (show catalan j * j.factorial * (j + 1).factorial = _ by
    rw [Nat.factorial_succ]; ring).trans h2
private theorem two_mul_factorial_eq_catalan (m : ℕ) :
    ((2 * m).factorial : ℝ) = (catalan m : ℝ) * m.factorial * (m + 1).factorial := by
  exact_mod_cast (catalan_mul_factorial_mul_factorial m).symm
private theorem catalan_succ_mul_factorial (k : ℕ) :
    catalan (k + 1) * (k.factorial * (k + 2).factorial) = 2 * (2 * k + 1).factorial := by
  have h := catalan_mul_factorial_mul_factorial (k + 1)
  rw [show 2 * (k + 1) = 2 * k + 2 from rfl, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
    at h; exact Nat.mul_left_cancel (Nat.add_one_pos k) (by linarith)
private theorem summable_prod_mul_of_nonneg {u v : ℕ → ℝ} (hu_nn : ∀ n, 0 ≤ u n)
    (hv_nn : ∀ n, 0 ≤ v n) (hu : Summable u) (hv : Summable v) :
    Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hu_nn p.1) (hv_nn p.2)).mpr
    ⟨fun i ↦ hv.mul_left (u i), (hu.mul_right (∑' j, v j)).congr fun _ ↦ tsum_mul_left.symm⟩
private theorem hasSum_catalan_div_one_add_sq {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    HasSum (fun j : ℕ ↦ (catalan j : ℝ) * (r / (1 + r) ^ 2) ^ j) (1 + r) := by
  let u : ℝ := r / (1 + r) ^ 2; have hu : 0 ≤ u := by dsimp [u]; positivity
  let a (j : ℕ) : ℝ := (catalan j : ℝ) * u ^ j
  have ha_nn (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have hrec (j : ℕ) : a (j + 1) = u * ∑ ij ∈ Finset.antidiagonal j, a ij.1 * a ij.2 := by
    dsimp only [a]; rw [catalan_succ', Nat.cast_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ⟨i₁, i₂⟩ hij ↦ by
      rw [← Finset.mem_antidiagonal.mp hij, pow_succ, pow_add, Nat.cast_mul]; ring
  have hsum_le (n : ℕ) : ∑ j ∈ Finset.range n, a j ≤ 1 + r := by
    induction n with
    | zero => simp; linarith
    | succ m ih =>
      let S := (Finset.range m).biUnion Finset.antidiagonal
      have hbi : (∑ j ∈ Finset.range m, ∑ ij ∈ Finset.antidiagonal j, a ij.1 * a ij.2) =
          ∑ ij ∈ S, a ij.1 * a ij.2 := (Finset.sum_biUnion fun _ _ _ _ hij ↦
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ hij ((Finset.mem_antidiagonal.mp h1).symm.trans
          (Finset.mem_antidiagonal.mp h2))).symm
      have hle : ∑ ij ∈ S, a ij.1 * a ij.2 ≤ (1 + r) ^ 2 :=
        ((Finset.sum_le_sum_of_subset_of_nonneg (fun ⟨i₁, i₂⟩ hp ↦ by
            obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hp
            simp only [Finset.mem_range, Finset.mem_antidiagonal, Finset.mem_product] at *
            exact ⟨by omega, by omega⟩) fun p _ _ ↦ mul_nonneg (ha_nn p.1) (ha_nn p.2)).trans_eq
          (by rw [sq, Finset.sum_mul_sum, ← Finset.sum_product'])).trans
          (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ ha_nn i) ih 2)
      rw [Finset.sum_range_succ', show a 0 = 1 by simp [a, catalan_zero],
        Finset.sum_congr rfl fun j _ ↦ hrec j, ← Finset.mul_sum, hbi]
      linarith [mul_le_mul_of_nonneg_left hle hu,
        show 1 + u * (1 + r) ^ 2 = 1 + r by dsimp only [u]; field_simp]
  have hsumm : Summable a := summable_of_sum_range_le ha_nn hsum_le
  let S_val : ℝ := ∑' j : ℕ, a j
  have hS_le : S_val ≤ 1 + r := Real.tsum_le_of_sum_range_le ha_nn hsum_le
  have hquad : S_val = 1 + u * S_val ^ 2 := hsumm.tsum_eq_zero_add.trans <| by
    rw [show a 0 = 1 by simp [a, catalan_zero], tsum_congr hrec, tsum_mul_left,
      ← hsumm.tsum_mul_tsum_eq_tsum_sum_antidiagonal hsumm
        (summable_prod_mul_of_nonneg ha_nn ha_nn hsumm hsumm), sq]
  have hfac : (S_val - (1 + r)) * (r * S_val - (1 + r)) = 0 := by
    have h := congrArg ((1 + r) ^ 2 * ·) hquad; dsimp only [u] at h; field_simp at h
    linear_combination -h
  have hS_eq : S_val = 1 + r := (mul_eq_zero.mp hfac).elim (fun _ ↦ by linarith) fun _ ↦ by
    have := mul_le_mul_of_nonneg_left hS_le hr₀; obtain rfl : r = 1 := (by nlinarith); linarith
  convert hsumm.hasSum using 1; exact hS_eq.symm
private theorem integral_mul_besselCoagSol_eq_catalan_tsum {t r : ℝ} (ht : 0 < t)
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hru : r / (1 + r) ^ 2 = t / (1 + t) ^ 2) :
    (∫ x in Set.Ioi 0, x * besselCoagSol t x) = (1 + t)⁻¹ * (1 + r) := by
  let F (j : ℕ) (x : ℝ) : ℝ := (t ^ j / ((j.factorial : ℝ) * (j + 1).factorial)) *
    (x ^ (2 * j) * Real.exp (-((1 + t) * x)))
  have hF_iv (j : ℕ) : IntegrableOn (F j) (Set.Ioi 0) ∧ (∫ x in Set.Ioi 0, F j x) =
      (1 + t)⁻¹ * ((catalan j : ℝ) * (r / (1 + r) ^ 2) ^ j) := by
    obtain ⟨hint, hval⟩ := integral_pow_mul_exp_neg_mul_Ioi (2 * j) (by linarith : 0 < 1 + t)
    refine ⟨hint.const_mul _, ?_⟩; dsimp only [F]; rw [integral_const_mul, hval, hru,
      two_mul_factorial_eq_catalan j, div_pow, ← pow_mul, pow_succ (1 + t) (2 * j)]; field_simp
  have hcat := (hasSum_catalan_div_one_add_sq hr₀ hr₁).mul_left (1 + t)⁻¹
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun j ↦ (hF_iv j).1.integrable) (hcat.summable.congr fun j ↦ ((setIntegral_congr_fun
      measurableSet_Ioi fun x (_ : 0 < x) ↦ by
        dsimp only [F]; exact Real.norm_of_nonneg (by positivity)).trans (hF_iv j).2).symm)
  have htsum_eq : Set.EqOn (fun x : ℝ ↦ ∑' j : ℕ, F j x) (fun x : ℝ ↦ x * besselCoagSol t x)
      (Set.Ioi 0) := fun x (hx : 0 < x) ↦ (tsum_congr fun j ↦ by
    dsimp only [F]; rw [show -((1 + t) * x) = -(1 + t) * x by ring]; field_simp).trans
      ((hasSum_besselCoagSol ht hx).mul_left x).tsum_eq
  rw [← setIntegral_congr_fun measurableSet_Ioi htsum_eq]
  exact hswap.unique (hcat.congr_fun fun j ↦ (hF_iv j).2)
/-- Pre-gelation and critical mass conservation: for `0 < t ≤ 1`, `∫_{x > 0} x g(x; t) dx = 1`. -/
theorem integral_mul_besselCoagSol_of_le_one {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    (∫ x in Set.Ioi 0, x * besselCoagSol t x) = 1 := by
  rw [integral_mul_besselCoagSol_eq_catalan_tsum ht₀ ht₀.le ht₁ rfl,
    inv_mul_cancel₀ (by linarith)]
/-- Post-gelation mass loss: for `1 < t`, `∫_{x > 0} x g(x; t) dx = 1 / t < 1`. -/
theorem integral_mul_besselCoagSol_of_one_lt {t : ℝ} (ht : 1 < t) :
    (∫ x in Set.Ioi 0, x * besselCoagSol t x) = 1 / t ∧
      (∫ x in Set.Ioi 0, x * besselCoagSol t x) < 1 := by
  have hval : (∫ x in Set.Ioi 0, x * besselCoagSol t x) = 1 / t := by
    rw [integral_mul_besselCoagSol_eq_catalan_tsum (by linarith) (by positivity)
      (div_le_one_of_le₀ ht.le (by linarith)) (by field_simp; ring)]; field_simp; ring
  exact ⟨hval, hval ▸ (div_lt_one (by linarith)).mpr ht⟩
/-! ### Section 4.6: Exact Smoluchowski PDE satisfaction for `K(x, y) = x y` -/
private theorem intervalIntegral_sub_pow_mul_pow (x : ℝ) (m n : ℕ) :
    (∫ y in (0 : ℝ)..x, (x - y) ^ m * y ^ n) =
      x ^ (m + n + 1) * (m.factorial : ℝ) * (n.factorial : ℝ) / ((m + n + 1).factorial : ℝ) := by
  have hv_all (p : ℕ) (y : ℝ) :
      HasDerivAt (fun y : ℝ ↦ -(x - y) ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) ((x - y) ^ p) y :=
    (((HasDerivAt.const_sub x (hasDerivAt_id' y)).pow (p + 1)).neg.div_const _).congr_deriv
      (by rw [Nat.add_sub_cancel]; field_simp)
  induction n generalizing m with
  | zero => rw [show (fun y : ℝ ↦ (x - y) ^ m * y ^ 0) = fun y ↦ (x - y) ^ m by ext y; simp,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hv_all m y)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x),
      sub_self, zero_pow (Nat.succ_ne_zero m), Nat.add_zero, Nat.factorial_zero, Nat.cast_one,
      mul_one, Nat.factorial_succ, Nat.cast_mul]; field_simp; ring
  | succ k ih =>
    let u (y : ℝ) : ℝ := y ^ (k + 1); let v (y : ℝ) : ℝ := -(x - y) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    have hu : ∀ y ∈ Set.uIcc (0 : ℝ) x, HasDerivAt u (((k + 1 : ℕ) : ℝ) * y ^ k) y :=
      fun y _ ↦ hasDerivAt_pow (k + 1) y
    rw [intervalIntegral.integral_congr (g := fun y ↦ u y * (x - y) ^ m)
        (fun y _ ↦ by dsimp only [u]; ring),
      intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun y _ ↦ hv_all m y)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x)
        ((by fun_prop : Continuous _).intervalIntegrable 0 x),
      show u x * v x - u 0 * v 0 = 0 by dsimp only [u, v]; rw [sub_self,
        zero_pow (Nat.succ_ne_zero m), zero_pow (Nat.succ_ne_zero k)]; ring,
      zero_sub, show (fun y : ℝ ↦ (((k + 1 : ℕ) : ℝ) * y ^ k) * v y) =
        fun y : ℝ ↦ (-(((k + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ))) * ((x - y) ^ (m + 1) * y ^ k) by
      ext y; dsimp only [v]; ring, intervalIntegral.integral_const_mul, ih (m + 1),
      show m + 1 + k + 1 = m + (k + 1) + 1 by omega, Nat.factorial_succ m, Nat.factorial_succ k]
    push_cast; field_simp
private noncomputable def besselCoeff (t : ℝ) (a : ℕ) : ℝ :=
  t ^ a / ((a.factorial : ℝ) * ((a + 1).factorial : ℝ))
private noncomputable def besselPsi (t z : ℝ) : ℝ := ∑' a : ℕ, besselCoeff t a * z ^ (2 * a)
/-- Multiplicative Smoluchowski gain identity for `besselCoagSol` (`t > 0`, `x > 0`). -/
theorem smoluchowskiGain_mul_besselCoagSol {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    smoluchowskiGain (fun u v ↦ u * v) (besselCoagSol t) x =
      Real.exp (-(1 + t) * x) * Real.besselI 2 (2 * x * √t) / (x * t) := by
  have hc_nn (a : ℕ) : 0 ≤ besselCoeff t a := by dsimp [besselCoeff]; positivity
  have hψ_pos {z : ℝ} (hz : 0 < z) : Summable (fun a : ℕ ↦ besselCoeff t a * z ^ (2 * a)) ∧
      z * besselCoagSol t z = Real.exp (-(1 + t) * z) * besselPsi t z := by
    have he := Real.exp_ne_zero (-(1 + t) * z)
    have h := ((hasSum_besselCoagSol ht hz).mul_left (z / Real.exp (-(1 + t) * z))).congr_fun
      (g := fun a ↦ besselCoeff t a * z ^ (2 * a)) fun a ↦ by dsimp only [besselCoeff]; field_simp
    exact ⟨h.summable, by rw [besselPsi, h.tsum_eq]; field_simp⟩
  let P (k : ℕ) (y : ℝ) : ℝ := ∑ ab ∈ Finset.antidiagonal k,
    (besselCoeff t ab.1 * besselCoeff t ab.2) * ((x - y) ^ (2 * ab.1) * y ^ (2 * ab.2))
  have hP_int (k : ℕ) : (∫ y in Set.Ioo 0 x, P k y) =
      2 * (x ^ (2 * k + 1) * t ^ k / ((k.factorial : ℝ) * ((k + 2).factorial : ℝ))) := by
    dsimp only [P]; rw [integral_finsetSum _ fun ab _ ↦ (((by fun_prop : Continuous fun y : ℝ ↦
        (besselCoeff t ab.1 * besselCoeff t ab.2) *
          ((x - y) ^ (2 * ab.1) * y ^ (2 * ab.2))).intervalIntegrable 0 x).1.mono_set
        Set.Ioo_subset_Ioc_self).integrable]
    have hterms : ∀ ab ∈ Finset.antidiagonal k,
        (∫ y in Set.Ioo 0 x, (besselCoeff t ab.1 * besselCoeff t ab.2) *
          ((x - y) ^ (2 * ab.1) * y ^ (2 * ab.2))) = (catalan ab.1 * catalan ab.2 : ℝ) *
            (t ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := fun ⟨a, b⟩ hab ↦ by
      rw [Finset.mem_antidiagonal] at hab; rw [← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_const_mul,
        intervalIntegral_sub_pow_mul_pow, show 2 * a + 2 * b + 1 = 2 * k + 1 by omega]
      dsimp only [besselCoeff]
      rw [two_mul_factorial_eq_catalan a, two_mul_factorial_eq_catalan b, ← hab, pow_add t a b]
      field_simp
    have hfk : (k.factorial : ℝ) * ((k + 2).factorial : ℝ) ≠ 0 := by positivity
    rw [Finset.sum_congr rfl hterms, ← Finset.sum_mul,
      show (∑ ab ∈ Finset.antidiagonal k, (catalan ab.1 * catalan ab.2 : ℝ)) =
        (catalan (k + 1) : ℝ) by exact_mod_cast (catalan_succ' k).symm,
      show (catalan (k + 1) : ℝ) =
        2 * ((2 * k + 1).factorial : ℝ) / ((k.factorial : ℝ) * ((k + 2).factorial : ℝ)) by
          rw [eq_div_iff hfk]; exact_mod_cast catalan_succ_mul_factorial k]; field_simp
  have hb2 : HasSum (fun k : ℕ ↦ 2 * (x ^ (2 * k + 1) * t ^ k /
      ((k.factorial : ℝ) * ((k + 2).factorial : ℝ))))
      (2 * (Real.besselI 2 (2 * x * √t) / (x * t))) := by
    have h0 := ((Real.hasSum_besselI_natCast 2 (2 * x * √t)).div_const (x * t)).mul_left 2
    rw [Nat.cast_ofNat] at h0; refine h0.congr_fun fun k ↦ ?_; congr 1
    rw [show 2 * x * √t / 2 = x * √t by ring, show 2 * k + 2 = 2 * (k + 1) from rfl,
      mul_pow x √t (2 * (k + 1)), pow_mul √t 2 (k + 1), Real.sq_sqrt ht.le, pow_succ t k,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, pow_succ x (2 * k + 1)]; field_simp
  have hswap := MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun k ↦ (((by dsimp only [P]; fun_prop : Continuous (P k)).intervalIntegrable 0 x).1.mono_set
      Set.Ioo_subset_Ioc_self).integrable)
    (hb2.summable.congr fun k ↦ ((setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ by
      have hxy : 0 ≤ x - y := (sub_pos.mpr hy.2).le; have hy0 : 0 ≤ y := hy.1.le
      exact Real.norm_of_nonneg (Finset.sum_nonneg fun ab _ ↦ mul_nonneg
        (mul_nonneg (hc_nn ab.1) (hc_nn ab.2)) (by positivity))).trans (hP_int k)).symm)
  have hgain_def : smoluchowskiGain (fun u v ↦ u * v) (besselCoagSol t) x = (1 / 2 : ℝ) *
      ∫ y in Set.Ioc 0 x, ((x - y) * y) * besselCoagSol t (x - y) * besselCoagSol t y := rfl
  have hpt : Set.EqOn (fun y : ℝ ↦ ((x - y) * y) * besselCoagSol t (x - y) * besselCoagSol t y)
      (fun y : ℝ ↦ Real.exp (-(1 + t) * x) * ∑' k : ℕ, P k y) (Set.Ioo 0 x) := fun y hy ↦ by
    have hy0 : 0 < y := hy.1; have hxy0 : 0 < x - y := sub_pos.mpr hy.2
    have hprod_pt : besselPsi t (x - y) * besselPsi t y = ∑' k : ℕ, P k y := by
      rw [besselPsi, besselPsi, (hψ_pos hxy0).1.tsum_mul_tsum_eq_tsum_sum_antidiagonal
        (hψ_pos hy0).1 (summable_prod_mul_of_nonneg
          (fun a ↦ mul_nonneg (hc_nn a) (Even.pow_nonneg (even_two_mul a) _))
          (fun b ↦ mul_nonneg (hc_nn b) (Even.pow_nonneg (even_two_mul b) _))
          (hψ_pos hxy0).1 (hψ_pos hy0).1)]
      exact tsum_congr fun k ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp only; rw [show ((x - y) * y) * besselCoagSol t (x - y) * besselCoagSol t y =
        ((x - y) * besselCoagSol t (x - y)) * (y * besselCoagSol t y) by ring,
      (hψ_pos hxy0).2, (hψ_pos hy0).2, mul_mul_mul_comm, ← Real.exp_add,
      show -(1 + t) * (x - y) + -(1 + t) * y = -(1 + t) * x by ring, hprod_pt]
  rw [hgain_def, integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo hpt,
    integral_const_mul, hswap.unique (hb2.congr_fun hP_int)]; ring
/-- Time derivative of `besselCoagSol s x` at every `t > 0` and `x > 0`. -/
theorem hasDerivAt_besselCoagSol {t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ besselCoagSol s x)
      (smoluchowskiGain (fun u v ↦ u * v) (besselCoagSol t) x - x * besselCoagSol t x) t := by
  have hsq : 0 < √t := Real.sqrt_pos.mpr ht
  have hb := (Real.hasDerivAt_rpow_neg_mul_besselI 1 (by positivity : 2 * x * √t ≠ 0)).comp t
    ((Real.hasDerivAt_sqrt ht.ne').const_mul (2 * x))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + s) * x) / x)
      (-Real.exp (-(1 + t) * x)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(1 + s) * x) (-x) t := by
      simpa using (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).neg.mul_const x)
    exact (hlin.exp.div_const x).congr_deriv (by field_simp)
  have hev : (fun s : ℝ ↦ (Real.exp (-(1 + s) * x) / x) *
        ((2 * x * √s / 2) ^ (-1 : ℝ) * Real.besselI 1 (2 * x * √s))) =ᶠ[𝓝 t]
      fun s : ℝ ↦ besselCoagSol s x := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s)
    have : 0 < √s := Real.sqrt_pos.mpr hs
    rw [show 2 * x * √s / 2 = x * √s by ring, Real.rpow_neg_one, besselCoagSol]; field_simp
  refine ((hexp.mul hb).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  dsimp only [Function.comp_apply]; rw [smoluchowskiGain_mul_besselCoagSol ht hx,
    show (1 : ℝ) + 1 = 2 by norm_num, show 2 * x * √t / 2 = x * √t by ring, Real.rpow_neg_one,
    besselCoagSol]; field_simp
  linear_combination Real.besselI 2 (x * √t * 2) * (Real.sq_sqrt ht.le).symm
private theorem smoluchowskiRHS_mul (g : ℝ → ℝ) (x : ℝ) : smoluchowskiRHS (fun u v ↦ u * v) g x =
    smoluchowskiGain (fun u v ↦ u * v) g x - x * g x * ∫ y in Set.Ioi 0, y * g y := by
  rw [show smoluchowskiRHS (fun u v ↦ u * v) g x = smoluchowskiGain (fun u v ↦ u * v) g x -
      g x * ∫ y in Set.Ioi 0, (x * y) * g y from rfl,
    show (fun y : ℝ ↦ (x * y) * g y) = fun y ↦ x * (y * g y) by ext y; ring, integral_const_mul]
  ring
/-- Exact classical Smoluchowski PDE satisfaction up to gelation (`x > 0`, `t ∈ (0, 1]`). -/
theorem hasDerivAt_besselCoagSol_smoluchowskiRHS {t x : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1)
    (hx : 0 < x) : HasDerivAt (fun s : ℝ ↦ besselCoagSol s x)
      (smoluchowskiRHS (fun u v ↦ u * v) (besselCoagSol t) x) t :=
  (hasDerivAt_besselCoagSol ht.1 hx).congr_deriv <| by
    rw [smoluchowskiRHS_mul, integral_mul_besselCoagSol_of_le_one ht.1 ht.2]; ring
/-- Post-gelation modified Smoluchowski equation (`t > 1`, `x > 0`, Flory gel-sink form). -/
theorem hasDerivAt_besselCoagSol_postGelation {t x : ℝ} (ht : 1 < t) (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ besselCoagSol s x) (smoluchowskiRHS (fun u v ↦ u * v)
      (besselCoagSol t) x - (1 - 1 / t) * x * besselCoagSol t x) t :=
  (hasDerivAt_besselCoagSol (by linarith) hx).congr_deriv <| by
    rw [smoluchowskiRHS_mul, (integral_mul_besselCoagSol_of_one_lt ht).1]; ring
end Papers.arxiv_2307_00029
