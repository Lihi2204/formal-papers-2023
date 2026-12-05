module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2310_06503.Defs
public import TauCeti.Analysis.SpecialFunctions.Artanh

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# First Separated Family for Generalized Sinh-Gordon Equations

Quartic ODE reduction, explicit `artanh` / `arctan` sufficiency constructions, and a
counterexample to the literal `κ` coefficient in `\label{G}` for the multiplicative separated
family `tanh(κ w / 2) = κ F(x) G(y)` of Polychrou (`arXiv:2310.06503v4`), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06503.first_family_ode_necessary`: necessity of the coupled quartic
  first-order ODEs for `F` and `G` on a connected open rectangle `I ×ˢ J`.
* `Papers.arxiv_2310_06503.first_family_artanh_sol`: explicit `w(x, y) = 2 artanh(F(x) G(y))`
  sufficiency when `κ = 1` and `|F(x) G(y)| < 1`.
* `Papers.arxiv_2310_06503.first_family_arctan_sol`: explicit `w(x, y) = 2 arctan(F(x) G(y))`
  sufficiency when `κ = i`.
* `Papers.arxiv_2310_06503.first_family_ode_sufficient`: unified existence theorem combining
  both branches for `κ ∈ {1, i}`.
* `Papers.arxiv_2310_06503.first_family_unrepaired_kappa_counterexample`: counterexample on
  `(0, ∞) ×ˢ (0, ∞)` showing that omitting the square on `κ` in the literal line 211 display
  `\label{G}` (`G'(y)^2 = κ δ^2 C G(y)^4 + δ^2 (B - 4 a) G(y)^2 + A`) admits no real constants
  `A, B, C` at `δ = 1, κ = i, a = 1`.

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`):
  * Lines 182–219, 566–631: first separated family ODEs and sufficiency, plus counterexample to
    the literal `κ` coefficient on line 211.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Analytic and Parameter Preliminaries (Internal) -/

private lemma ideriv2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma ideriv2_of_hd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f₁ : ℝ → E} {f₂ : E} {x₀ : ℝ}
    (h₁ : ∀ᶠ x in 𝓝 x₀, HasDerivAt f (f₁ x) x) (h₂ : HasDerivAt f₁ f₂ x₀) :
    iteratedDeriv 2 f x₀ = f₂ := by
  rw [ideriv2_eq]; exact (h₂.congr_of_eventuallyEq (h₁.mono fun _ hx ↦ hx.deriv)).deriv

private lemma hd_ccomp {f : ℂ → ℂ} {g : ℝ → ℂ} {f' g' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ f (g s)) (f' * g') t := by
  simpa [Function.comp_def, smul_eq_mul] using hf.complexToReal_fderiv.comp_hasDerivAt t hg

private lemma hd_cd {k : ℕ} {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt f (deriv f x) x :=
  ((hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by positivity)).hasDerivAt

private lemma cd_deriv {k : ℕ} {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f s) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (deriv f) s :=
  hf.deriv_of_isOpen hs (by exact_mod_cast le_rfl)

private lemma cd_ideriv2 {k : ℕ} {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f s) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (iteratedDeriv 2 f) s :=
  (cd_deriv hs (cd_deriv hs hf)).congr fun x _ ↦ ideriv2_eq f x

private lemma hd_d1 {k : ℕ} {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ((k + 2 : ℕ) : WithTop ℕ∞) f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  rw [ideriv2_eq]; exact hd_cd hs (cd_deriv hs hf) hx

private lemma c_one_sub_tanh_sq {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    1 - Complex.tanh z ^ 2 = 1 / Complex.cosh z ^ 2 := by
  rw [Complex.tanh_eq_sinh_div_cosh]; field_simp [hz]; exact Complex.cosh_sq_sub_sinh_sq z

private lemma c_hd_tanh {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    HasDerivAt Complex.tanh (1 - Complex.tanh z ^ 2) z := by
  have hval : 1 - Complex.tanh z ^ 2 =
      (Complex.cosh z * Complex.cosh z - Complex.sinh z * Complex.sinh z) / Complex.cosh z ^ 2 :=
    by rw [c_one_sub_tanh_sq hz]; field_simp [hz]; linear_combination -Complex.cosh_sq_sub_sinh_sq z
  rw [hval, show Complex.tanh = fun w ↦ Complex.sinh w / Complex.cosh w from
    funext Complex.tanh_eq_sinh_div_cosh]
  exact (Complex.hasDerivAt_sinh z).div (Complex.hasDerivAt_cosh z) hz

private lemma c_sinh_four {z : ℂ} (hz : Complex.cosh z ≠ 0) :
    Complex.sinh (4 * z) =
      4 * Complex.tanh z * (1 + Complex.tanh z ^ 2) / (1 - Complex.tanh z ^ 2) ^ 2 := by
  rw [show (4 : ℂ) * z = 2 * (2 * z) by ring, Complex.sinh_two_mul, Complex.sinh_two_mul,
    Complex.cosh_two_mul, c_one_sub_tanh_sq hz, Complex.tanh_eq_sinh_div_cosh]
  field_simp [hz]; ring

private lemma contDiffAt_artanh {n : WithTop ℕ∞} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ContDiffAt ℝ n Real.artanh x :=
  (contDiffAt_const.mul (((contDiffAt_const.add contDiffAt_id).div
    (contDiffAt_const.sub contDiffAt_id) (by dsimp; linarith [hx.2])).log
    (div_ne_zero (by dsimp; linarith [hx.1]) (by dsimp; linarith [hx.2])))).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      Real.artanh_eq_half_log (Ioo_subset_Icc_self hy))

private lemma eq_const_open {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y :=
  hs.is_const_of_deriv_eq_zero hsc (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hf z hz).deriv) hx hy

private lemma quartic_ode_of_ratio_deriv {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 3 f s) (hf0 : ∀ x ∈ s, f x ≠ 0) {x₀ : ℝ} (hx₀ : x₀ ∈ s)
    {α : ℝ} (hder : ∀ x ∈ s, deriv (fun z ↦ iteratedDeriv 2 f z / f z) x =
      4 * α * f x * deriv f x) :
    ∃ β γ : ℝ, (∀ x ∈ s, iteratedDeriv 2 f x / f x = 2 * α * f x ^ 2 + β) ∧
      (∀ x ∈ s, deriv f x ^ 2 = α * f x ^ 4 + β * f x ^ 2 + γ) := by
  set φ : ℝ → ℝ := fun z ↦ iteratedDeriv 2 f z / f z
  have hφ1 : ContDiffOn ℝ 1 φ s := (cd_ideriv2 (k := 1) hs hf).div (hf.of_le (by norm_num)) hf0
  set β : ℝ := φ x₀ - 2 * α * f x₀ ^ 2
  have hφ_eq : ∀ x ∈ s, φ x = 2 * α * f x ^ 2 + β := fun x hx ↦ by
    have hc := eq_const_open hs hsc (f := fun u ↦ φ u - 2 * α * f u ^ 2) (fun u hu ↦ by
      have hf2d : HasDerivAt (fun z ↦ f z ^ 2) (2 * f u * deriv f u) u := by
        convert (hd_cd (k := 2) hs hf hu).pow 2 using 1; ring
      convert (hd_cd (k := 0) hs hφ1 hu).sub (hf2d.const_mul (2 * α)) using 1
      linear_combination -(hder u hu)) hx hx₀
    dsimp only [β]; linarith
  set γ : ℝ := deriv f x₀ ^ 2 - (α * f x₀ ^ 4 + β * f x₀ ^ 2)
  refine ⟨β, γ, hφ_eq, fun x hx ↦ ?_⟩
  have hc := eq_const_open hs hsc (f := fun u ↦ deriv f u ^ 2 - (α * f u ^ 4 + β * f u ^ 2))
    (fun u hu ↦ by
      have hfd := hd_cd (k := 2) hs hf hu
      have h1 : HasDerivAt (fun z ↦ deriv f z ^ 2) (2 * deriv f u * iteratedDeriv 2 f u) u := by
        convert (hd_d1 (k := 1) hs hf hu).pow 2 using 1; ring
      have h2 : HasDerivAt (fun z ↦ α * f z ^ 4 + β * f z ^ 2)
          (4 * α * f u ^ 3 * deriv f u + 2 * β * f u * deriv f u) u := by
        convert ((hfd.pow 4).const_mul α).add ((hfd.pow 2).const_mul β) using 1; ring
      convert h1.sub h2 using 1; rw [(div_eq_iff (hf0 u hu)).mp (hφ_eq u hu)]; ring) hx hx₀
  dsimp only [γ]; linarith

/-! ### 2. First Separated Family (`tanh(κ w / 2) = κ F(x) G(y)`) -/

private lemma first_family_slice_d2 {s : Set ℝ} (hs : IsOpen s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {κ : ℂ} (hκ : IsUnitImag κ) {g u u₁ : ℝ → ℝ} {u₂ : ℝ}
    (hg : ∀ t ∈ s, DifferentiableAt ℝ g t) (hu₁ : ∀ t ∈ s, HasDerivAt u (u₁ t) t)
    (hu₂ : HasDerivAt u₁ u₂ t₀)
    (hansatz : ∀ t ∈ s, Complex.tanh (κ * ((g t : ℂ) / 2)) = κ * Complex.ofReal (u t))
    (hcosh : ∀ t ∈ s, Complex.cosh (κ * ((g t : ℂ) / 2)) ≠ 0) :
    1 - unitImagSign κ * u t₀ ^ 2 ≠ 0 ∧
    iteratedDeriv 2 g t₀ =
      2 * (u₂ * (1 - unitImagSign κ * u t₀ ^ 2) +
        2 * unitImagSign κ * u t₀ * u₁ t₀ ^ 2) /
        (1 - unitImagSign κ * u t₀ ^ 2) ^ 2 := by
  set σ := unitImagSign κ
  have hκ0 : κ ≠ 0 := hκ.ne_zero
  have hτ_sq : ∀ t ∈ s, (κ * Complex.ofReal (u t)) ^ 2 = Complex.ofReal (σ * u t ^ 2) :=
    fun t _ ↦ by
      rw [mul_pow, ← hκ.coe_unitImagSign]
      dsimp only [σ]
      push_cast
      ring
  have hden_ne : ∀ t ∈ s, 1 - σ * u t ^ 2 ≠ 0 := fun t ht h0 ↦ by
    have hc : (1 : ℂ) - Complex.tanh (κ * ((g t : ℂ) / 2)) ^ 2 = 0 := by
      rw [hansatz t ht, hτ_sq t ht]; exact_mod_cast h0
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (hcosh t ht))
      (c_one_sub_tanh_sq (hcosh t ht) ▸ hc)
  have hg₁ : ∀ t ∈ s, HasDerivAt g (2 * u₁ t / (1 - σ * u t ^ 2)) t := fun t ht ↦ by
    have hgd := (hg t ht).hasDerivAt
    have hzd : HasDerivAt (fun r : ℝ ↦ κ * ((g r : ℂ) / 2))
        (κ * (Complex.ofReal (deriv g t) / 2)) t := by
      simpa [div_eq_mul_inv, mul_assoc] using
        (hgd.ofReal_comp.mul_const ((2 : ℂ)⁻¹)).const_mul κ
    have hder := (hd_ccomp (c_hd_tanh (hcosh t ht)) hzd).unique
      ((((hu₁ t ht).ofReal_comp).const_mul κ).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hs.mem_nhds ht) hansatz))
    rw [hansatz t ht, hτ_sq t ht] at hder
    have hreal : (1 - σ * u t ^ 2) * (deriv g t / 2) = u₁ t := by
      apply Complex.ofReal_injective; apply mul_left_cancel₀ hκ0
      push_cast at hder ⊢; linear_combination hder
    exact (show deriv g t = 2 * u₁ t / (1 - σ * u t ^ 2) by
      rw [eq_div_iff (hden_ne t ht)]; linear_combination 2 * hreal) ▸ hgd
  refine ⟨hden_ne t₀ ht₀, ideriv2_of_hd (Filter.eventually_of_mem (hs.mem_nhds ht₀) hg₁) ?_⟩
  have hden : HasDerivAt (fun r ↦ 1 - σ * u r ^ 2) (-2 * σ * u t₀ * u₁ t₀) t₀ := by
    have hsq : HasDerivAt (fun r ↦ u r ^ 2) (2 * u t₀ * u₁ t₀) t₀ := by
      convert (hu₁ t₀ ht₀).pow 2 using 1; ring
    convert (hasDerivAt_const t₀ (1 : ℝ)).sub (hsq.const_mul σ) using 1; ring
  convert (hu₂.const_mul 2).div hden (hden_ne t₀ ht₀) using 1; ring

private lemma first_family_ansatz_pde_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {δ κ : ℂ} (hκ : IsUnitImag κ) {a : ℝ} {F G : ℝ → ℝ} {I J : Set ℝ}
    (hsub : Ω ⊆ I ×ˢ J) (hF : ContDiffOn ℝ 2 F I) (hG : ContDiffOn ℝ 2 G J)
    (hI : IsOpen I) (hJ : IsOpen J) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hansatz : ∀ p ∈ Ω,
      Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2))
    (hcosh : ∀ p ∈ Ω, Complex.cosh (κ * ((w p : ℂ) / 2)) ≠ 0) :
    IsGenSinhGordonSol Ω δ κ a w ↔
      ∀ p ∈ Ω,
        (iteratedDeriv 2 F p.1 * G p.2 - unitImagSign δ * F p.1 * iteratedDeriv 2 G p.2) *
            (1 - unitImagSign κ * (F p.1 * G p.2) ^ 2) +
          2 * unitImagSign κ * (F p.1 * G p.2) *
            ((deriv F p.1 * G p.2) ^ 2 - unitImagSign δ * (F p.1 * deriv G p.2) ^ 2) =
          4 * a * (F p.1 * G p.2) * (1 + unitImagSign κ * (F p.1 * G p.2) ^ 2) := by
  rw [isGenSinhGordonSol_iff]
  have hκ0 : κ ≠ 0 := hκ.ne_zero
  suffices hpt : ∀ p ∈ Ω,
      (Complex.ofReal (boxOp δ w p) =
        (2 * (a : ℂ) / κ) * Complex.sinh (2 * κ * (w p : ℂ))) ↔
      ((iteratedDeriv 2 F p.1 * G p.2 - unitImagSign δ * F p.1 * iteratedDeriv 2 G p.2) *
            (1 - unitImagSign κ * (F p.1 * G p.2) ^ 2) +
          2 * unitImagSign κ * (F p.1 * G p.2) *
            ((deriv F p.1 * G p.2) ^ 2 - unitImagSign δ * (F p.1 * deriv G p.2) ^ 2) =
          4 * a * (F p.1 * G p.2) * (1 + unitImagSign κ * (F p.1 * G p.2) ^ 2)) from
    ⟨fun h p hp ↦ (hpt p hp).mp (h.2 p hp), fun h ↦ ⟨hw, fun p hp ↦ (hpt p hp).mpr (h p hp)⟩⟩
  intro p hp
  have hx := first_family_slice_d2 (hΩ.preimage (continuous_id.prodMk continuous_const)) hp hκ
    (g := fun x ↦ w (x, p.2)) (u := fun x ↦ F x * G p.2) (u₁ := fun x ↦ deriv F x * G p.2)
    (fun x hx ↦ hw.differentiableAt_fst hΩ (by norm_num) hx)
    (fun x hx ↦ (hd_cd (k := 1) hI hF (hsub hx).1).mul_const (G p.2))
    ((hd_d1 (k := 0) hI hF (hsub hp).1).mul_const (G p.2))
    (fun x hx ↦ hansatz (x, p.2) hx) (fun x hx ↦ hcosh (x, p.2) hx)
  have hy := first_family_slice_d2 (hΩ.preimage (continuous_const.prodMk continuous_id)) hp hκ
    (g := fun y ↦ w (p.1, y)) (u := fun y ↦ F p.1 * G y) (u₁ := fun y ↦ F p.1 * deriv G y)
    (fun y hy ↦ hw.differentiableAt_snd hΩ (by norm_num) hy)
    (fun y hy ↦ (hd_cd (k := 1) hJ hG (hsub hy).2).const_mul (F p.1))
    ((hd_d1 (k := 0) hJ hG (hsub hp).2).const_mul (F p.1))
    (fun y hy ↦ hansatz (p.1, y) hy) (fun y hy ↦ hcosh (p.1, y) hy)
  set D := 1 - unitImagSign κ * (F p.1 * G p.2) ^ 2
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hx.1
  have hτ_sq : (κ * Complex.ofReal (F p.1 * G p.2)) ^ 2 =
      Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2) := by
    rw [mul_pow, ← hκ.coe_unitImagSign]; push_cast; ring
  have hlhs_eq :
      2 * (iteratedDeriv 2 F p.1 * G p.2 * D +
          2 * unitImagSign κ * (F p.1 * G p.2) * (deriv F p.1 * G p.2) ^ 2) / D ^ 2 -
        unitImagSign δ * (2 * (F p.1 * iteratedDeriv 2 G p.2 * D +
          2 * unitImagSign κ * (F p.1 * G p.2) * (F p.1 * deriv G p.2) ^ 2) / D ^ 2) =
      2 * ((iteratedDeriv 2 F p.1 * G p.2 - unitImagSign δ * F p.1 * iteratedDeriv 2 G p.2) * D +
          2 * unitImagSign κ * (F p.1 * G p.2) *
            ((deriv F p.1 * G p.2) ^ 2 - unitImagSign δ * (F p.1 * deriv G p.2) ^ 2)) / D ^ 2 := by
    ring
  have hrhs_eq :
      (2 * (a : ℂ) / κ) * (4 * (κ * Complex.ofReal (F p.1 * G p.2)) *
          (1 + Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2)) /
          (1 - Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2)) ^ 2) =
        Complex.ofReal (2 * (4 * a * (F p.1 * G p.2) *
          (1 + unitImagSign κ * (F p.1 * G p.2) ^ 2)) / D ^ 2) := by
    have hDc : (1 : ℂ) - Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2) =
        Complex.ofReal D := by
      dsimp only [D]; push_cast; ring
    rw [hDc]
    calc (2 * (a : ℂ) / κ) * (4 * (κ * Complex.ofReal (F p.1 * G p.2)) *
          (1 + Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2)) / Complex.ofReal D ^ 2)
        = (2 * (a : ℂ) * 4 * (κ / κ) * Complex.ofReal (F p.1 * G p.2) *
            (1 + Complex.ofReal (unitImagSign κ * (F p.1 * G p.2) ^ 2))) /
            Complex.ofReal D ^ 2 := by ring
      _ = Complex.ofReal (2 * (4 * a * (F p.1 * G p.2) *
            (1 + unitImagSign κ * (F p.1 * G p.2) ^ 2)) / D ^ 2) := by
          rw [div_self hκ0]; push_cast; ring
  rw [boxOp_apply, iteratedPartialFst_def, iteratedPartialSnd_def, hx.2, hy.2,
    show 2 * κ * (w p : ℂ) = 4 * (κ * ((w p : ℂ) / 2)) by ring,
    c_sinh_four (hcosh p hp), hansatz p hp, hτ_sq, hlhs_eq, hrhs_eq, Complex.ofReal_inj,
    div_left_inj₀ hD2, mul_right_inj' two_ne_zero]

/-- **Necessity of the separated quartic ODE system for the multiplicative ansatz**:
if `w` solves the generalized sinh-Gordon equation on a connected open rectangle `I ×ˢ J` and
satisfies `tanh(κ w(x, y) / 2) = κ F(x) G(y)` with `C^3` factors `F, G` that are nowhere zero
with nowhere-vanishing first derivatives on `I` and `J`, then there exist real constants
`A, B, C` such that `F'(x)^2 = A κ^2 δ^2 F(x)^4 + B F(x)^2 + C` on `I` and
`G'(y)^2 = κ^2 δ^2 C G(y)^4 + δ^2 (B - 4 a) G(y)^2 + A` on `J`. -/
theorem first_family_ode_necessary {I J : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIne : I.Nonempty) (hJ : IsOpen J) (hJc : IsPreconnected J) (hJne : J.Nonempty)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ) {a : ℝ} {F G : ℝ → ℝ}
    (hF : ContDiffOn ℝ 3 F I) (hG : ContDiffOn ℝ 3 G J)
    (hF0 : ∀ x ∈ I, F x ≠ 0 ∧ deriv F x ≠ 0) (hG0 : ∀ y ∈ J, G y ≠ 0 ∧ deriv G y ≠ 0)
    {w : ℝ × ℝ → ℝ} (hsol : IsGenSinhGordonSol (I ×ˢ J) δ κ a w)
    (hansatz : ∀ p ∈ I ×ˢ J,
      Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2)) :
    ∃ A B C : ℝ,
      (∀ x ∈ I, deriv F x ^ 2 =
        A * (unitImagSign κ * unitImagSign δ) * F x ^ 4 + B * F x ^ 2 + C) ∧
      (∀ y ∈ J, deriv G y ^ 2 =
        (unitImagSign κ * unitImagSign δ) * C * G y ^ 4 +
          unitImagSign δ * (B - 4 * a) * G y ^ 2 + A) := by
  set δ_s := unitImagSign δ
  set κ_s := unitImagSign κ
  have hδs0 : δ_s ≠ 0 := hδ.unitImagSign_ne_zero
  have hκs0 : κ_s ≠ 0 := hκ.unitImagSign_ne_zero
  have hcosh : ∀ p ∈ I ×ˢ J, Complex.cosh (κ * ((w p : ℂ) / 2)) ≠ 0 := fun p hp hc ↦ by
    have ht0 : Complex.tanh (κ * ((w p : ℂ) / 2)) = 0 := by
      rw [Complex.tanh_eq_sinh_div_cosh, hc, div_zero]
    rw [hansatz p hp] at ht0
    exact mul_ne_zero hκ.ne_zero
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (hF0 p.1 hp.1).1 (hG0 p.2 hp.2).1)) ht0
  have hpde := (first_family_ansatz_pde_iff (hI.prod hJ) hκ Subset.rfl
    (hF.of_le (by norm_num)) (hG.of_le (by norm_num)) hI hJ
    ((isGenSinhGordonSol_iff _ _ _ _ _).mp hsol).1 hansatz hcosh).mp hsol
  set H : ℝ → ℝ := fun y ↦ 1 / G y
  have hH3 : ContDiffOn ℝ 3 H J := contDiffOn_const.div hG fun y hy ↦ (hG0 y hy).1
  have hH_ne : ∀ y ∈ J, H y ≠ 0 := fun y hy ↦ one_div_ne_zero (hG0 y hy).1
  have hH_d1 : ∀ y ∈ J, HasDerivAt H (-deriv G y / G y ^ 2) y := fun y hy ↦ by
    convert (hasDerivAt_const y (1 : ℝ)).div (hd_cd (k := 2) hJ hG hy) (hG0 y hy).1 using 1; ring
  have hH'_ne : ∀ y ∈ J, deriv H y ≠ 0 := fun y hy ↦ by
    rw [(hH_d1 y hy).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (hG0 y hy).2) (pow_ne_zero 2 (hG0 y hy).1)
  have hH2_eq : ∀ y ∈ J,
      iteratedDeriv 2 H y = (2 * deriv G y ^ 2 - G y * iteratedDeriv 2 G y) / G y ^ 3 :=
    fun y hy ↦ ideriv2_of_hd (Filter.eventually_of_mem (hJ.mem_nhds hy) fun z hz ↦ hH_d1 z hz) (by
      have hsq : HasDerivAt (fun z ↦ G z ^ 2) (2 * G y * deriv G y) y := by
        convert (hd_cd (k := 2) hJ hG hy).pow 2 using 1; ring
      have hneg : HasDerivAt (fun z ↦ -deriv G z) (-iteratedDeriv 2 G y) y := by
        simpa using (hd_d1 (k := 1) hJ hG hy).const_mul (-1 : ℝ)
      convert hneg.div hsq (pow_ne_zero 2 (hG0 y hy).1) using 1
      have hGy0 := (hG0 y hy).1; field_simp [hGy0]; ring)
  set φ : ℝ → ℝ := fun x ↦ iteratedDeriv 2 F x / F x
  set ψ : ℝ → ℝ := fun y ↦ iteratedDeriv 2 H y / H y
  have hφ1 : ContDiffOn ℝ 1 φ I :=
    (cd_ideriv2 (k := 1) hI hF).div (hF.of_le (by norm_num)) fun x hx ↦ (hF0 x hx).1
  have hψ1 : ContDiffOn ℝ 1 ψ J :=
    (cd_ideriv2 (k := 1) hJ hH3).div (hH3.of_le (by norm_num)) hH_ne
  have hFandH : ∀ x ∈ I, ∀ y ∈ J,
      (φ x + δ_s * ψ y) * (H y ^ 2 - κ_s * F x ^ 2) +
        2 * κ_s * deriv F x ^ 2 - 2 * δ_s * deriv H y ^ 2 =
        4 * a * (κ_s * F x ^ 2 + H y ^ 2) := fun x hx y hy ↦ by
    have hxy := hpde (x, y) ⟨hx, hy⟩
    have hFx0 := (hF0 x hx).1
    have hGy0 := (hG0 y hy).1
    have hφ_eq : φ x * F x = iteratedDeriv 2 F x := div_mul_cancel₀ _ hFx0
    have hψ_eq : ψ y * G y ^ 2 = 2 * deriv G y ^ 2 - G y * iteratedDeriv 2 G y := by
      dsimp only [ψ, H]
      rw [hH2_eq y hy]
      field_simp [hGy0]
    have hHG : H y * G y = 1 := one_div_mul_cancel hGy0
    have hHdG : deriv H y * G y ^ 2 = -deriv G y := by
      rw [(hH_d1 y hy).deriv]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hGy0)
    apply mul_right_cancel₀ (mul_ne_zero hFx0 (pow_ne_zero 4 hGy0))
    calc ((φ x + δ_s * ψ y) * (H y ^ 2 - κ_s * F x ^ 2) +
            2 * κ_s * deriv F x ^ 2 - 2 * δ_s * deriv H y ^ 2) * (F x * G y ^ 4)
        = (φ x * F x * G y ^ 2 + δ_s * F x * (ψ y * G y ^ 2)) *
            ((H y * G y) ^ 2 - κ_s * (F x * G y) ^ 2) +
          2 * κ_s * F x * deriv F x ^ 2 * G y ^ 4 -
          2 * δ_s * F x * (deriv H y * G y ^ 2) ^ 2 := by ring
      _ = G y * ((iteratedDeriv 2 F x * G y - δ_s * F x * iteratedDeriv 2 G y) *
              (1 - κ_s * (F x * G y) ^ 2) +
            2 * κ_s * (F x * G y) *
              ((deriv F x * G y) ^ 2 - δ_s * (F x * deriv G y) ^ 2)) := by
          rw [hφ_eq, hψ_eq, hHG, hHdG]; ring
      _ = G y * (4 * a * (F x * G y) * (1 + κ_s * (F x * G y) ^ 2)) := by
          dsimp only [δ_s, κ_s]; rw [hxy]
      _ = 4 * a * (κ_s * F x ^ 2 + H y ^ 2) * (F x * G y ^ 4) := by
          have hHG2 : H y ^ 2 * G y ^ 4 = G y ^ 2 := by
            calc H y ^ 2 * G y ^ 4 = (H y * G y) ^ 2 * G y ^ 2 := by ring
              _ = G y ^ 2 := by rw [hHG, one_pow, one_mul]
          calc G y * (4 * a * (F x * G y) * (1 + κ_s * (F x * G y) ^ 2))
              = 4 * a * F x * (κ_s * F x ^ 2 * G y ^ 4 + G y ^ 2) := by ring
            _ = 4 * a * F x * (κ_s * F x ^ 2 * G y ^ 4 + H y ^ 2 * G y ^ 4) := by rw [hHG2]
            _ = 4 * a * (κ_s * F x ^ 2 + H y ^ 2) * (F x * G y ^ 4) := by ring
  have hsep : ∀ x ∈ I, ∀ y ∈ J,
      deriv φ x / (κ_s * δ_s * F x * deriv F x) = deriv ψ y / (H y * deriv H y) :=
    fun x hx y hy ↦ by
      set Px : ℝ → ℝ :=
        fun u ↦ κ_s * φ u * F u ^ 2 - 2 * κ_s * deriv F u ^ 2 + 4 * a * κ_s * F u ^ 2
      set Qy : ℝ → ℝ := fun v ↦ -δ_s * ψ v * H v ^ 2 + 2 * δ_s * deriv H v ^ 2 + 4 * a * H v ^ 2
      have hsplit : ∀ u ∈ I, ∀ v ∈ J,
          φ u * H v ^ 2 - κ_s * δ_s * F u ^ 2 * ψ v = Px u + Qy v := fun u hu v hv ↦ by
        have huv := hFandH u hu v hv
        dsimp only [Px, Qy]
        linear_combination huv
      have hPx_d : DifferentiableAt ℝ Px x :=
        ((((hd_cd (k := 0) hI hφ1 hx).differentiableAt.const_mul κ_s).mul
          ((hd_cd (k := 2) hI hF hx).differentiableAt.pow 2)).sub
          (((hd_d1 (k := 1) hI hF hx).differentiableAt.pow 2).const_mul (2 * κ_s))).add
          (((hd_cd (k := 2) hI hF hx).differentiableAt.pow 2).const_mul (4 * a * κ_s))
      have hdx : ∀ v ∈ J,
          deriv φ x * H v ^ 2 - κ_s * δ_s * (2 * F x * deriv F x) * ψ v = deriv Px x :=
        fun v hv ↦ by
          have hF2d : HasDerivAt (fun u ↦ F u ^ 2) (2 * F x * deriv F x) x := by
            convert (hd_cd (k := 2) hI hF hx).pow 2 using 1; ring
          have hlhs := ((hd_cd (k := 0) hI hφ1 hx).mul_const (H v ^ 2)).sub
            ((hF2d.const_mul (κ_s * δ_s)).mul_const (ψ v))
          have hrhs : HasDerivAt (fun u ↦ Px u + Qy v) (deriv Px x) x := by
            simpa using hPx_d.hasDerivAt.add_const (Qy v)
          exact hlhs.unique (hrhs.congr_of_eventuallyEq
            (Filter.eventually_of_mem (hI.mem_nhds hx) fun u hu ↦ hsplit u hu v hv))
      have hH2d : HasDerivAt (fun v ↦ H v ^ 2) (2 * H y * deriv H y) y := by
        convert (hd_cd (k := 2) hJ hH3 hy).pow 2 using 1; ring
      have hzero := ((hH2d.const_mul (deriv φ x)).sub
        ((hd_cd (k := 0) hJ hψ1 hy).const_mul (κ_s * δ_s * (2 * F x * deriv F x)))).unique
        ((hasDerivAt_const y (deriv Px x)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hJ.mem_nhds hy) fun v hv ↦ hdx v hv))
      rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hκs0 hδs0) (hF0 x hx).1)
        (hF0 x hx).2) (mul_ne_zero (hH_ne y hy) (hH'_ne y hy))]
      apply mul_left_cancel₀ two_ne_zero
      linear_combination hzero
  obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
  set A : ℝ := deriv ψ y₀ / (4 * H y₀ * deriv H y₀)
  have h4A : 4 * A = deriv ψ y₀ / (H y₀ * deriv H y₀) := by
    have h3 := hH_ne y₀ hy₀; have h4 := hH'_ne y₀ hy₀
    dsimp only [A]; field_simp [h3, h4]
  obtain ⟨B₁, C₁, hφ_int, hF_ode⟩ := quartic_ode_of_ratio_deriv hI hIc hF
    (fun x hx ↦ (hF0 x hx).1) hx₀ (α := A * (κ_s * δ_s)) (fun x hx ↦ by
      rw [show 4 * (A * (κ_s * δ_s)) * F x * deriv F x =
          (4 * A) * (κ_s * δ_s * F x * deriv F x) by ring, h4A, ← hsep x hx y₀ hy₀]
      exact (div_mul_cancel₀ _
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hκs0 hδs0) (hF0 x hx).1) (hF0 x hx).2)).symm)
  obtain ⟨B₂, C₂, hψ_int, hH_ode⟩ := quartic_ode_of_ratio_deriv hJ hJc hH3 hH_ne hy₀ (α := A)
    (fun y hy ↦ by
      rw [show 4 * A * H y * deriv H y = (4 * A) * (H y * deriv H y) by ring, h4A,
        (hsep x₀ hx₀ y₀ hy₀).symm.trans (hsep x₀ hx₀ y hy)]
      exact (div_mul_cancel₀ _ (mul_ne_zero (hH_ne y hy) (hH'_ne y hy))).symm)
  have hrel : ∀ x ∈ I,
      (B₁ - δ_s * B₂ - 4 * a) * (κ_s * F x ^ 2 + H y₀ ^ 2) + 2 * (κ_s * C₁ - δ_s * C₂) = 0 :=
    fun x hx ↦ by
      have h0 := hFandH x hx y₀ hy₀
      change (iteratedDeriv 2 F x / F x + δ_s * (iteratedDeriv 2 H y₀ / H y₀)) *
        (H y₀ ^ 2 - κ_s * F x ^ 2) + 2 * κ_s * deriv F x ^ 2 - 2 * δ_s * deriv H y₀ ^ 2 =
        4 * a * (κ_s * F x ^ 2 + H y₀ ^ 2) at h0
      rw [hφ_int x hx, hψ_int y₀ hy₀, hF_ode x hx, hH_ode y₀ hy₀] at h0
      rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
        simp only [δ_s, κ_s, hδ1, hκ1] at h0 ⊢ <;> linear_combination h0
  have hB_rel : B₁ - δ_s * B₂ - 4 * a = 0 := by
    have hF2d : HasDerivAt (fun x ↦ κ_s * F x ^ 2 + H y₀ ^ 2)
        (2 * κ_s * F x₀ * deriv F x₀) x₀ := by
      convert (((hd_cd (k := 2) hI hF hx₀).pow 2).const_mul κ_s).add_const (H y₀ ^ 2) using 1
      ring
    have hd : HasDerivAt
        (fun x ↦ (B₁ - δ_s * B₂ - 4 * a) * (κ_s * F x ^ 2 + H y₀ ^ 2) +
          2 * (κ_s * C₁ - δ_s * C₂))
        ((B₁ - δ_s * B₂ - 4 * a) * (2 * κ_s * F x₀ * deriv F x₀)) x₀ := by
      simpa using (hF2d.const_mul (B₁ - δ_s * B₂ - 4 * a)).add_const (2 * (κ_s * C₁ - δ_s * C₂))
    have hzero := hd.unique ((hasDerivAt_const x₀ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI.mem_nhds hx₀) hrel))
    exact (mul_eq_zero.mp hzero).resolve_right
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hκs0) (hF0 x₀ hx₀).1) (hF0 x₀ hx₀).2)
  have hB₂_eq : B₂ = δ_s * (B₁ - 4 * a) := by
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> simp only [δ_s, hδ1] at hB_rel ⊢ <;> linarith
  have hC₂_eq : C₂ = κ_s * δ_s * C₁ := by
    have h0 := hrel x₀ hx₀
    rw [hB_rel, zero_mul, zero_add] at h0
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
      simp only [δ_s, κ_s, hδ1, hκ1] at h0 ⊢ <;> linarith
  refine ⟨A, B₁, C₁, hF_ode, fun y hy ↦ ?_⟩
  have hHy := hH_ode y hy
  rw [(hH_d1 y hy).deriv, hB₂_eq, hC₂_eq] at hHy
  dsimp only [H] at hHy
  have hGy0 := (hG0 y hy).1
  field_simp [hGy0] at hHy
  dsimp only [δ_s, κ_s] at hHy
  linear_combination hHy

private lemma first_family_poly_id {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    {a A B C f f' f'' g g' g'' : ℝ}
    (hf' : f' ^ 2 = A * (unitImagSign κ * unitImagSign δ) * f ^ 4 + B * f ^ 2 + C)
    (hf'' : f'' = 2 * A * (unitImagSign κ * unitImagSign δ) * f ^ 3 + B * f)
    (hg' : g' ^ 2 = (unitImagSign κ * unitImagSign δ) * C * g ^ 4 +
      unitImagSign δ * (B - 4 * a) * g ^ 2 + A)
    (hg'' : g'' = 2 * (unitImagSign κ * unitImagSign δ) * C * g ^ 3 +
      unitImagSign δ * (B - 4 * a) * g) :
    (f'' * g - unitImagSign δ * f * g'') * (1 - unitImagSign κ * (f * g) ^ 2) +
      2 * unitImagSign κ * (f * g) *
        ((f' * g) ^ 2 - unitImagSign δ * (f * g') ^ 2) =
      4 * a * (f * g) * (1 + unitImagSign κ * (f * g) ^ 2) := by
  simp only [mul_pow, hf', hg', hf'', hg'']
  rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
    rw [hδ1, hκ1] <;> ring

/-- **Hyperbolic inverse-tangent sufficiency (`κ = 1`) for the first separated family**:
if `F` and `G` are `C^2` solutions of the coupled quartic ODEs on open sets `I, J ⊆ ℝ` with
`|F x * G y| < 1` on open `Ω ⊆ I ×ˢ J`, then `w(x, y) = 2 artanh(F(x) G(y))` satisfies both the
multiplicative ansatz and `IsGenSinhGordonSol Ω δ κ a w`. -/
theorem first_family_artanh_sol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ1 : κ = 1)
    {a A B C : ℝ} {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F I) (hG : ContDiffOn ℝ 2 G J)
    (hF' : ∀ x ∈ I, deriv F x ^ 2 =
      A * (unitImagSign κ * unitImagSign δ) * F x ^ 4 + B * F x ^ 2 + C)
    (hF'' : ∀ x ∈ I, iteratedDeriv 2 F x =
      2 * A * (unitImagSign κ * unitImagSign δ) * F x ^ 3 + B * F x)
    (hG' : ∀ y ∈ J, deriv G y ^ 2 =
      (unitImagSign κ * unitImagSign δ) * C * G y ^ 4 +
        unitImagSign δ * (B - 4 * a) * G y ^ 2 + A)
    (hG'' : ∀ y ∈ J, iteratedDeriv 2 G y =
      2 * (unitImagSign κ * unitImagSign δ) * C * G y ^ 3 +
        unitImagSign δ * (B - 4 * a) * G y)
    (hbound : ∀ p ∈ Ω, |F p.1 * G p.2| < 1) :
    let w : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.artanh (F p.1 * G p.2)
    (∀ p ∈ Ω,
      Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2)) ∧
    IsGenSinhGordonSol Ω δ κ a w := by
  intro w
  subst hκ1
  have hansatz : ∀ p ∈ Ω,
      Complex.tanh (1 * ((w p : ℂ) / 2)) = 1 * Complex.ofReal (F p.1 * G p.2) :=
    fun p hp ↦ by
      have hw : ((w p : ℂ) / 2) = Complex.ofReal (Real.artanh (F p.1 * G p.2)) := by
        dsimp only [w]; push_cast; ring
      rw [one_mul, one_mul, hw, ← Complex.ofReal_tanh,
        Real.tanh_artanh (abs_lt.mp (hbound p hp))]
  have hw2 : ContDiffOn ℝ 2 w Ω := fun p hp ↦
    (contDiffAt_const.mul ((contDiffAt_artanh (abs_lt.mp (hbound p hp))).comp p
      (((hF.contDiffAt (hI.mem_nhds (hsub hp).1)).comp p contDiffAt_fst).mul
        ((hG.contDiffAt (hJ.mem_nhds (hsub hp).2)).comp p contDiffAt_snd)))).contDiffWithinAt
  have hcosh : ∀ p ∈ Ω, Complex.cosh (1 * ((w p : ℂ) / 2)) ≠ 0 := fun p _ ↦ by
    rw [one_mul, show ((w p : ℂ) / 2) = Complex.ofReal (w p / 2) by push_cast; ring,
      ← Complex.ofReal_cosh]
    exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  exact ⟨hansatz, (first_family_ansatz_pde_iff hΩ isUnitImag_one hsub hF hG hI hJ hw2
    hansatz hcosh).mpr fun p hp ↦ first_family_poly_id hδ isUnitImag_one
      (hF' p.1 (hsub hp).1) (hF'' p.1 (hsub hp).1)
      (hG' p.2 (hsub hp).2) (hG'' p.2 (hsub hp).2)⟩

/-- **Inverse-tangent sufficiency (`κ = i`) for the first separated family**:
if `F` and `G` are `C^2` solutions of the coupled quartic ODEs on open sets `I, J ⊆ ℝ`, then on
every open `Ω ⊆ I ×ˢ J`, `w(x, y) = 2 arctan(F(x) G(y))` satisfies both the multiplicative ansatz
and `IsGenSinhGordonSol Ω δ κ a w`. -/
theorem first_family_arctan_sol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκI : κ = Complex.I)
    {a A B C : ℝ} {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F I) (hG : ContDiffOn ℝ 2 G J)
    (hF' : ∀ x ∈ I, deriv F x ^ 2 =
      A * (unitImagSign κ * unitImagSign δ) * F x ^ 4 + B * F x ^ 2 + C)
    (hF'' : ∀ x ∈ I, iteratedDeriv 2 F x =
      2 * A * (unitImagSign κ * unitImagSign δ) * F x ^ 3 + B * F x)
    (hG' : ∀ y ∈ J, deriv G y ^ 2 =
      (unitImagSign κ * unitImagSign δ) * C * G y ^ 4 +
        unitImagSign δ * (B - 4 * a) * G y ^ 2 + A)
    (hG'' : ∀ y ∈ J, iteratedDeriv 2 G y =
      2 * (unitImagSign κ * unitImagSign δ) * C * G y ^ 3 +
        unitImagSign δ * (B - 4 * a) * G y) :
    let w : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.arctan (F p.1 * G p.2)
    (∀ p ∈ Ω,
      Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2)) ∧
    IsGenSinhGordonSol Ω δ κ a w := by
  intro w
  subst hκI
  have hansatz : ∀ p ∈ Ω,
      Complex.tanh (Complex.I * ((w p : ℂ) / 2)) =
        Complex.I * Complex.ofReal (F p.1 * G p.2) := fun p _ ↦ by
    rw [show Complex.I * ((w p : ℂ) / 2) =
        Complex.ofReal (Real.arctan (F p.1 * G p.2)) * Complex.I by
          dsimp only [w]; push_cast; ring,
      Complex.tanh_mul_I, ← Complex.ofReal_tan, Real.tan_arctan, mul_comm]
  have hw2 : ContDiffOn ℝ 2 w Ω := fun p hp ↦
    (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp p
      (((hF.contDiffAt (hI.mem_nhds (hsub hp).1)).comp p contDiffAt_fst).mul
        ((hG.contDiffAt (hJ.mem_nhds (hsub hp).2)).comp p contDiffAt_snd)))).contDiffWithinAt
  have hcosh : ∀ p ∈ Ω, Complex.cosh (Complex.I * ((w p : ℂ) / 2)) ≠ 0 := fun p _ ↦ by
    rw [show Complex.I * ((w p : ℂ) / 2) =
        Complex.ofReal (Real.arctan (F p.1 * G p.2)) * Complex.I by
          dsimp only [w]; push_cast; ring,
      Complex.cosh_mul_I, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (Real.cos_arctan_pos _).ne'
  exact ⟨hansatz, (first_family_ansatz_pde_iff hΩ isUnitImag_I hsub hF hG hI hJ hw2
    hansatz hcosh).mpr fun p hp ↦ first_family_poly_id hδ isUnitImag_I
      (hF' p.1 (hsub hp).1) (hF'' p.1 (hsub hp).1)
      (hG' p.2 (hsub hp).2) (hG'' p.2 (hsub hp).2)⟩

/-- **Unified sufficiency of the separated quartic ODE system for the multiplicative ansatz**:
for any `C^2` solutions `F, G` of the coupled quartic ODEs on open `I, J ⊆ ℝ` and open `Ω ⊆ I ×ˢ J`
with `|F x * G y| < 1` when `κ = 1`, there exists a `C^2` field `w` solving both the ansatz and
`IsGenSinhGordonSol Ω δ κ a w`. -/
theorem first_family_ode_sufficient {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ)
    {a A B C : ℝ} {F G : ℝ → ℝ} (hF : ContDiffOn ℝ 2 F I) (hG : ContDiffOn ℝ 2 G J)
    (hF' : ∀ x ∈ I, deriv F x ^ 2 =
      A * (unitImagSign κ * unitImagSign δ) * F x ^ 4 + B * F x ^ 2 + C)
    (hF'' : ∀ x ∈ I, iteratedDeriv 2 F x =
      2 * A * (unitImagSign κ * unitImagSign δ) * F x ^ 3 + B * F x)
    (hG' : ∀ y ∈ J, deriv G y ^ 2 =
      (unitImagSign κ * unitImagSign δ) * C * G y ^ 4 +
        unitImagSign δ * (B - 4 * a) * G y ^ 2 + A)
    (hG'' : ∀ y ∈ J, iteratedDeriv 2 G y =
      2 * (unitImagSign κ * unitImagSign δ) * C * G y ^ 3 +
        unitImagSign δ * (B - 4 * a) * G y)
    (hbound : κ = 1 → ∀ p ∈ Ω, |F p.1 * G p.2| < 1) :
    ∃ w : ℝ × ℝ → ℝ,
      (∀ p ∈ Ω,
        Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2)) ∧
      IsGenSinhGordonSol Ω δ κ a w := by
  by_cases hκ1 : κ = 1
  · exact ⟨_, first_family_artanh_sol hI hJ hΩ hsub hδ hκ1 hF hG hF' hF'' hG' hG'' (hbound hκ1)⟩
  · rcases (isUnitImag_iff κ).mp hκ with rfl | hκI
    · exact absurd rfl hκ1
    · exact ⟨_, first_family_arctan_sol hI hJ hΩ hsub hδ hκI hF hG hF' hF'' hG' hG''⟩

/-- **Counterexample to the literal `κ` coefficient in `\label{G}`**:
at `δ = 1, κ = i, a = 1` on `(0, ∞) ×ˢ (0, ∞)`, `F(x) = sinh(√5 x) / √5`,
`G(y) = (cosh y)⁻¹`, and `w(x, y) = 2 arctan(F(x) G(y))` satisfy every hypothesis of
`first_family_ode_necessary` (including `C^3` regularity and everywhere nonvanishing `F, F', G, G'`)
as well as `IsGenSinhGordonSol ((0, ∞) ×ˢ (0, ∞)) 1 i 1 w`, yet there exist no real constants
`A, B, C` satisfying the literal line 211 equation
`G'(y)^2 = κ δ^2 C G(y)^4 + δ^2 (B - 4 a) G(y)^2 + A` (`Functionally_separation.tex:211`). -/
theorem first_family_unrepaired_kappa_counterexample :
    let I : Set ℝ := Ioi 0
    let J : Set ℝ := Ioi 0
    let δ : ℂ := 1
    let κ : ℂ := Complex.I
    let a : ℝ := 1
    let F : ℝ → ℝ := fun x ↦ Real.sinh (Real.sqrt 5 * x) / Real.sqrt 5
    let G : ℝ → ℝ := fun y ↦ (Real.cosh y)⁻¹
    let w : ℝ × ℝ → ℝ := fun p ↦ 2 * Real.arctan (F p.1 * G p.2)
    IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧
    IsOpen J ∧ IsPreconnected J ∧ J.Nonempty ∧
    IsUnitImag δ ∧ IsUnitImag κ ∧
    ContDiffOn ℝ 3 F I ∧ ContDiffOn ℝ 3 G J ∧
    (∀ x ∈ I, F x ≠ 0 ∧ deriv F x ≠ 0) ∧
    (∀ y ∈ J, G y ≠ 0 ∧ deriv G y ≠ 0) ∧
    IsGenSinhGordonSol (I ×ˢ J) δ κ a w ∧
    (∀ p ∈ I ×ˢ J,
      Complex.tanh (κ * ((w p : ℂ) / 2)) = κ * Complex.ofReal (F p.1 * G p.2)) ∧
    ¬ ∃ A B C : ℝ, ∀ y ∈ J,
      Complex.ofReal (deriv G y ^ 2) =
        κ * Complex.ofReal (unitImagSign δ * C * G y ^ 4) +
          Complex.ofReal (unitImagSign δ * (B - 4 * a) * G y ^ 2 + A) := by
  intro I J δ κ a F G w
  set k := Real.sqrt 5
  have hkpos : 0 < k := Real.sqrt_pos.mpr (by norm_num)
  have hk0 : k ≠ 0 := hkpos.ne'
  have hk2 : k ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hF_cd : ContDiffOn ℝ 3 F I :=
    ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const k).contDiffOn
  have hF_d1 : ∀ x : ℝ, HasDerivAt F (Real.cosh (k * x)) x := fun x ↦ by
    have h := ((Real.hasDerivAt_sinh (k * x)).comp x
      (by simpa using (hasDerivAt_id' x).const_mul k)).div_const k
    simpa [F, k, Function.comp_def, mul_div_cancel_right₀ _ hk0] using h
  have hF_d2 : ∀ x : ℝ, iteratedDeriv 2 F x = 5 * F x := fun x ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hF_d1) (by
      have h := (Real.hasDerivAt_cosh (k * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul k)
      have heq : Real.sinh (k * x) * k = 5 * F x := by
        dsimp only [F]
        change Real.sinh (k * x) * k = 5 * (Real.sinh (k * x) / k)
        rw [← hk2]; field_simp [hk0]
      simpa [Function.comp_def, heq] using h)
  have hF_ode1 : ∀ x : ℝ, deriv F x ^ 2 = 5 * F x ^ 2 + 1 := fun x ↦ by
    rw [(hF_d1 x).deriv]
    dsimp only [F]
    change Real.cosh (k * x) ^ 2 = 5 * (Real.sinh (k * x) / k) ^ 2 + 1
    have hc : Real.cosh (k * x) ^ 2 = 1 + Real.sinh (k * x) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (k * x)]
    rw [hc, ← hk2, div_pow]; field_simp [hk0]; ring
  have hF0 : ∀ x ∈ I, F x ≠ 0 ∧ deriv F x ≠ 0 := fun x hx ↦ by
    refine ⟨?_, ?_⟩
    · dsimp only [F]
      exact div_ne_zero (Real.sinh_pos_iff.mpr (mul_pos hkpos hx)).ne' hk0
    · rw [(hF_d1 x).deriv]
      exact (Real.cosh_pos _).ne'
  have hG_cd : ContDiffOn ℝ 3 G J :=
    (Real.contDiff_cosh.inv fun y ↦ (Real.cosh_pos y).ne').contDiffOn
  have hG_d1 : ∀ y : ℝ, HasDerivAt G (-Real.tanh y * (Real.cosh y)⁻¹) y := fun y ↦ by
    simpa [G] using Real.hasDerivAt_inv_cosh y
  have hG_ode1 : ∀ y : ℝ, deriv G y ^ 2 = G y ^ 2 - G y ^ 4 := fun y ↦ by
    rw [(hG_d1 y).deriv, Real.tanh_eq_sinh_div_cosh]
    dsimp only [G]
    have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
    have hsh2 : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := Real.sinh_sq y
    calc (-(Real.sinh y / Real.cosh y) * (Real.cosh y)⁻¹) ^ 2
        = Real.sinh y ^ 2 / Real.cosh y ^ 4 := by field_simp [hc0]
      _ = (Real.cosh y ^ 2 - 1) / Real.cosh y ^ 4 := by rw [hsh2]
      _ = (Real.cosh y)⁻¹ ^ 2 - (Real.cosh y)⁻¹ ^ 4 := by field_simp [hc0]
  have hG_d2 : ∀ y : ℝ, iteratedDeriv 2 G y = -2 * G y ^ 3 + G y := fun y ↦
    ideriv2_of_hd (Filter.Eventually.of_forall hG_d1) (by
      have hnt : HasDerivAt (fun z ↦ -Real.tanh z) (-(1 / Real.cosh y ^ 2)) y := by
        simpa using (Real.hasDerivAt_tanh y).const_mul (-1 : ℝ)
      convert hnt.mul (Real.hasDerivAt_inv_cosh y) using 1
      dsimp only [G]
      symm
      have hc0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
      have hsh2 : Real.sinh y ^ 2 = Real.cosh y ^ 2 - 1 := Real.sinh_sq y
      calc -(1 / Real.cosh y ^ 2) * (Real.cosh y)⁻¹ +
            -Real.tanh y * (-Real.tanh y * (Real.cosh y)⁻¹)
          = (-1 + Real.sinh y ^ 2) / Real.cosh y ^ 3 := by
            rw [Real.tanh_eq_sinh_div_cosh]; field_simp [hc0]
        _ = (-1 + (Real.cosh y ^ 2 - 1)) / Real.cosh y ^ 3 := by rw [hsh2]
        _ = -2 * (Real.cosh y)⁻¹ ^ 3 + (Real.cosh y)⁻¹ := by field_simp [hc0]; ring)
  have hG0 : ∀ y ∈ J, G y ≠ 0 ∧ deriv G y ≠ 0 := fun y hy ↦ by
    refine ⟨inv_ne_zero (Real.cosh_pos y).ne', ?_⟩
    rw [(hG_d1 y).deriv, Real.tanh_eq_sinh_div_cosh]
    exact mul_ne_zero
      (neg_ne_zero.mpr (div_ne_zero (Real.sinh_pos_iff.mpr hy).ne' (Real.cosh_pos y).ne'))
      (inv_ne_zero (Real.cosh_pos y).ne')
  have hsol_pair := first_family_arctan_sol isOpen_Ioi isOpen_Ioi (isOpen_Ioi.prod isOpen_Ioi)
    Subset.rfl isUnitImag_one rfl (a := 1) (A := 0) (B := 5) (C := 1)
    (hF_cd.of_le (by norm_num)) (hG_cd.of_le (by norm_num))
    (fun x _ ↦ by rw [hF_ode1 x, unitImagSign_I, unitImagSign_one]; ring)
    (fun x _ ↦ by rw [hF_d2 x, unitImagSign_I, unitImagSign_one]; ring)
    (fun y _ ↦ by rw [hG_ode1 y, unitImagSign_I, unitImagSign_one]; ring)
    (fun y _ ↦ by rw [hG_d2 y, unitImagSign_I, unitImagSign_one]; ring)
  refine ⟨isOpen_Ioi, isPreconnected_Ioi, nonempty_Ioi, isOpen_Ioi, isPreconnected_Ioi,
    nonempty_Ioi, isUnitImag_one, isUnitImag_I, hF_cd, hG_cd, hF0, hG0,
    hsol_pair.2, hsol_pair.1, ?_⟩
  rintro ⟨A, B, C, hG_bad⟩
  have hC : C = 0 := by
    have h := congrArg Complex.im (hG_bad 1 (show (0 : ℝ) < 1 by norm_num))
    dsimp only [δ, κ, a] at h
    rw [Complex.ofReal_im, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, unitImagSign_one,
      mul_zero, zero_add, one_mul, one_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right
      (pow_ne_zero 4 (hG0 1 (show (0 : ℝ) < 1 by norm_num)).1)
  have hre : ∀ y ∈ J, deriv G y ^ 2 = (B - 4) * G y ^ 2 + A := fun y hy ↦ by
    have h := congrArg Complex.re (hG_bad y hy)
    dsimp only [δ, κ, a] at h
    rw [hC, mul_zero, zero_mul, Complex.ofReal_zero, mul_zero, zero_add,
      Complex.ofReal_re, Complex.ofReal_re, unitImagSign_one, one_mul, mul_one] at h
    exact h
  have hc12 : Real.cosh 1 < Real.cosh 2 := Real.cosh_lt_cosh.mpr (by norm_num)
  have hc23 : Real.cosh 2 < Real.cosh 3 := Real.cosh_lt_cosh.mpr (by norm_num)
  have hGpos : ∀ y : ℝ, 0 < G y := fun y ↦ inv_pos.mpr (Real.cosh_pos y)
  have hGc : ∀ y : ℝ, G y * Real.cosh y = 1 := fun y ↦ inv_mul_cancel₀ (Real.cosh_pos y).ne'
  have hg12 : G 2 < G 1 := by
    have hdiff : G 1 - G 2 = G 1 * G 2 * (Real.cosh 2 - Real.cosh 1) := by
      linear_combination (G 2) * hGc 1 - (G 1) * hGc 2
    have hpos : 0 < G 1 * G 2 * (Real.cosh 2 - Real.cosh 1) :=
      mul_pos (mul_pos (hGpos 1) (hGpos 2)) (sub_pos.mpr hc12)
    linarith
  have hg23 : G 3 < G 2 := by
    have hdiff : G 2 - G 3 = G 2 * G 3 * (Real.cosh 3 - Real.cosh 2) := by
      linear_combination (G 3) * hGc 2 - (G 2) * hGc 3
    have hpos : 0 < G 2 * G 3 * (Real.cosh 3 - Real.cosh 2) :=
      mul_pos (mul_pos (hGpos 2) (hGpos 3)) (sub_pos.mpr hc23)
    linarith
  have hu12 : G 2 ^ 2 < G 1 ^ 2 := by
    have hsq : G 1 ^ 2 - G 2 ^ 2 = (G 1 - G 2) * (G 1 + G 2) := by ring
    have hpos : 0 < (G 1 - G 2) * (G 1 + G 2) :=
      mul_pos (sub_pos.mpr hg12) (add_pos (hGpos 1) (hGpos 2))
    linarith
  have hu23 : G 3 ^ 2 < G 2 ^ 2 := by
    have hsq : G 2 ^ 2 - G 3 ^ 2 = (G 2 - G 3) * (G 2 + G 3) := by ring
    have hpos : 0 < (G 2 - G 3) * (G 2 + G 3) :=
      mul_pos (sub_pos.mpr hg23) (add_pos (hGpos 2) (hGpos 3))
    linarith
  have hu13 : G 3 ^ 2 < G 1 ^ 2 := hu23.trans hu12
  have hpoly : ∀ y ∈ J, G y ^ 4 + (B - 5) * G y ^ 2 + A = 0 := fun y hy ↦ by
    linarith [hre y hy, hG_ode1 y]
  have h1 := hpoly 1 (show (0 : ℝ) < 1 by norm_num)
  have h2 := hpoly 2 (show (0 : ℝ) < 2 by norm_num)
  have h3 := hpoly 3 (show (0 : ℝ) < 3 by norm_num)
  have h12 : (G 1 ^ 2 - G 2 ^ 2) * (G 1 ^ 2 + G 2 ^ 2 + B - 5) = 0 := by
    linear_combination h1 - h2
  have h23 : (G 2 ^ 2 - G 3 ^ 2) * (G 2 ^ 2 + G 3 ^ 2 + B - 5) = 0 := by
    linear_combination h2 - h3
  have hsum12 : G 1 ^ 2 + G 2 ^ 2 + B - 5 = 0 :=
    (mul_eq_zero.mp h12).resolve_left (sub_ne_zero.mpr hu12.ne')
  have hsum23 : G 2 ^ 2 + G 3 ^ 2 + B - 5 = 0 :=
    (mul_eq_zero.mp h23).resolve_left (sub_ne_zero.mpr hu23.ne')
  linarith [hu13]

end Papers.arxiv_2310_06503
