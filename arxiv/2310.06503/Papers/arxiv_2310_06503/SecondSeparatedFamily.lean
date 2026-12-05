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

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2310_06503.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Second Separated Family for Generalized Sinh-Gordon Equations

PDE-to-ODE reduction, Remark reformulation, and explicit `arsinh ∘ tan` / `arcsin ∘ tanh`
sufficiency constructions for the additive-tangent separated family
`sinh(κ w) = tan(κ (A(x) + B(y)))` of Polychrou (`arXiv:2310.06503v4`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_06503.second_family_ansatz_pde_iff`: exact equivalence between
  `IsGenSinhGordonSol Ω δ κ a w` on the ansatz and the algebraic-differential compatibility
  identity for `A` and `B`.
* `Papers.arxiv_2310_06503.second_family_ode_necessary`: necessity of the coupled second-order
  ODEs for `A` and `B` (`A''^2 = -κ^2 A'^4 + c₁ A'^2 + c₂`,
  `B''^2 = -κ^2 B'^4 + δ^2 (c₁ - 8 a) B'^2 + c₃`, and `16 a^2 + κ^2 (c₃ - c₂) = 4 a c₁`).
* `Papers.arxiv_2310_06503.second_family_remark_deriv_odes`: Remark reformulation for the first
  derivatives `α = A'` and `β = B'`.
* `Papers.arxiv_2310_06503.second_family_arsinh_tan_sol`: explicit `w = arsinh(tan(A + B))`
  sufficiency when `κ = 1`.
* `Papers.arxiv_2310_06503.second_family_arcsin_tanh_sol`: explicit `w = arcsin(tanh(A + B))`
  sufficiency when `κ = i`.
* `Papers.arxiv_2310_06503.second_family_ode_sufficient`: unified existence theorem combining
  both branches.
* `Papers.arxiv_2310_06503.second_family_ode_necessary_nonvacuity`: unconditional
  joint-hypothesis witness instantiating all hypotheses of `second_family_ode_necessary` and
  `second_family_remark_deriv_odes` simultaneously with `B'' ≠ 0` and nonvanishing denominator.

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`):
  * Lines 223–266, 690–775 (`\label{2ndFam}` & Remark): second separated family ODEs and
    sufficiency.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Analytic Preliminaries (Internal) -/

private lemma ideriv2_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (x : ℝ) : iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma ideriv3_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 3 f x = deriv (iteratedDeriv 2 f) x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]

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

private lemma hd_d2 {s : Set ℝ} (hs : IsOpen s) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 3 f s) {x : ℝ} (hx : x ∈ s) :
    HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f x) x := by
  rw [ideriv3_eq]; exact hd_cd hs (cd_ideriv2 (k := 1) hs hf) hx

private lemma abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 := by
  have h1 := Real.one_sub_tanh_sq t; have hpos : (0 : ℝ) < 1 / Real.cosh t ^ 2 := by positivity
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma c_one_add_tan_sq {z : ℂ} (hz : Complex.cos z ≠ 0) :
    1 + Complex.tan z ^ 2 = 1 / Complex.cos z ^ 2 := by
  rw [Complex.tan_eq_sin_div_cos, div_pow, one_add_div (pow_ne_zero 2 hz), add_comm,
    Complex.sin_sq_add_cos_sq]

private lemma eq_const_open {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s)
    {f : ℝ → ℝ} (hf : ∀ x ∈ s, HasDerivAt f 0 x) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) :
    f x = f y :=
  hs.is_const_of_deriv_eq_zero hsc (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hf z hz).deriv) hx hy

/-! ### 2. Second Separated Family (`sinh(κ w) = tan(κ (A(x) + B(y)))`) -/

private lemma second_family_slice_d2 {s : Set ℝ} (hs : IsOpen s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {κ : ℂ} (hκ : IsUnitImag κ) {g u u₁ : ℝ → ℝ} {u₂ : ℝ}
    (hg : ∀ t ∈ s, DifferentiableAt ℝ g t) (hu₁ : ∀ t ∈ s, HasDerivAt u (u₁ t) t)
    (hu₂ : HasDerivAt u₁ u₂ t₀)
    (hansatz : ∀ t ∈ s, Complex.sinh (κ * (g t : ℂ)) = Complex.tan (κ * (u t : ℂ)))
    (hcos : ∀ t ∈ s, Complex.cos (κ * (u t : ℂ)) ≠ 0) :
    Complex.cosh (κ * (g t₀ : ℂ)) ≠ 0 ∧
    κ * Complex.ofReal (iteratedDeriv 2 g t₀) * Complex.cosh (κ * (g t₀ : ℂ)) =
      κ * (u₂ : ℂ) / Complex.cos (κ * (u t₀ : ℂ)) ^ 2 +
        κ ^ 2 * (u₁ t₀ : ℂ) ^ 2 * Complex.tan (κ * (u t₀ : ℂ)) /
          Complex.cos (κ * (u t₀ : ℂ)) ^ 2 := by
  have hκ0 : κ ≠ 0 := hκ.ne_zero
  have hch_sq : ∀ t ∈ s, Complex.cosh (κ * (g t : ℂ)) ^ 2 =
      1 / Complex.cos (κ * (u t : ℂ)) ^ 2 := fun t ht ↦ by
    rw [Complex.cosh_sq, hansatz t ht, add_comm, c_one_add_tan_sq (hcos t ht)]
  have hch_ne : ∀ t ∈ s, Complex.cosh (κ * (g t : ℂ)) ≠ 0 := fun t ht hc ↦ by
    have h0 := hch_sq t ht; rw [hc, zero_pow (by norm_num)] at h0
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (hcos t ht)) h0.symm
  have hg₁ : ∀ t ∈ s, Complex.ofReal (deriv g t) * Complex.cosh (κ * (g t : ℂ)) =
      (u₁ t : ℂ) / Complex.cos (κ * (u t : ℂ)) ^ 2 := fun t ht ↦ by
    have hder := (hd_ccomp (Complex.hasDerivAt_sinh (κ * (g t : ℂ)))
      ((hg t ht).hasDerivAt.ofReal_comp.const_mul κ)).unique
      ((hd_ccomp (Complex.hasDerivAt_tan (hcos t ht))
        ((hu₁ t ht).ofReal_comp.const_mul κ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hs.mem_nhds ht) hansatz))
    apply mul_left_cancel₀ hκ0; linear_combination hder
  refine ⟨hch_ne t₀ ht₀, ?_⟩
  set C₀ := Complex.cos (κ * (u t₀ : ℂ))
  set S₀ := Complex.sin (κ * (u t₀ : ℂ))
  set CH₀ := Complex.cosh (κ * (g t₀ : ℂ))
  set SH₀ := Complex.sinh (κ * (g t₀ : ℂ))
  have hc0 : C₀ ≠ 0 := hcos t₀ ht₀
  have hch0 : CH₀ ≠ 0 := hch_ne t₀ ht₀
  have hch_d : HasDerivAt (fun r : ℝ ↦ Complex.cosh (κ * (g r : ℂ)))
      (SH₀ * (κ * Complex.ofReal (deriv g t₀))) t₀ :=
    hd_ccomp (Complex.hasDerivAt_cosh _) ((hg t₀ ht₀).hasDerivAt.ofReal_comp.const_mul κ)
  have hcos2_d : HasDerivAt (fun r : ℝ ↦ Complex.cos (κ * (u r : ℂ)) ^ 2)
      (2 * C₀ * (-S₀ * (κ * (u₁ t₀ : ℂ)))) t₀ := by
    convert (hd_ccomp (Complex.hasDerivAt_cos _)
      ((hu₁ t₀ ht₀).ofReal_comp.const_mul κ)).pow 2 using 1
    ring
  have hrhs_d := hu₂.ofReal_comp.div hcos2_d (pow_ne_zero 2 hc0)
  have hg1_d := (hrhs_d.div hch_d hch0).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hs.mem_nhds ht₀) fun r hr ↦
      (eq_div_iff (hch_ne r hr)).mpr (hg₁ r hr))
  have hre_d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hg1_d
  have hre_eq : (Complex.reCLM ∘ fun r : ℝ ↦ Complex.ofReal (deriv g r)) = deriv g := by
    ext r; simp
  rw [hre_eq] at hre_d
  have hg2_eq := (hg1_d.unique hre_d.ofReal_comp).symm
  rw [ideriv2_eq, hre_d.deriv, hg2_eq]
  have hdg : Complex.ofReal (deriv g t₀) = (u₁ t₀ : ℂ) / (CH₀ * C₀ ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hch0 (pow_ne_zero 2 hc0))]
    have h1 := hg₁ t₀ ht₀
    change Complex.ofReal (deriv g t₀) * CH₀ = (u₁ t₀ : ℂ) / C₀ ^ 2 at h1
    rw [eq_div_iff (pow_ne_zero 2 hc0)] at h1
    linear_combination h1
  have hcsq : CH₀ ^ 2 * C₀ ^ 2 = 1 := by
    have h0 : CH₀ ^ 2 = 1 / C₀ ^ 2 := hch_sq t₀ ht₀
    rw [h0, one_div_mul_cancel (pow_ne_zero 2 hc0)]
  rw [hdg, show SH₀ = Complex.tan (κ * (u t₀ : ℂ)) from hansatz t₀ ht₀,
    Complex.tan_eq_sin_div_cos]
  simp only [Pi.div_apply]
  calc κ *
      ((((u₂ : ℂ) * C₀ ^ 2 - (u₁ t₀ : ℂ) * (2 * C₀ * (-S₀ * (κ * (u₁ t₀ : ℂ))))) /
        (C₀ ^ 2) ^ 2 * CH₀ -
        ((u₁ t₀ : ℂ) / C₀ ^ 2) * (S₀ / C₀ * (κ * ((u₁ t₀ : ℂ) / (CH₀ * C₀ ^ 2))))) /
      CH₀ ^ 2) * CH₀
      = κ * ((u₂ : ℂ) * C₀ + 2 * S₀ * κ * (u₁ t₀ : ℂ) ^ 2) / C₀ ^ 3 -
          κ ^ 2 * (u₁ t₀ : ℂ) ^ 2 * S₀ / (C₀ ^ 3 * (CH₀ ^ 2 * C₀ ^ 2)) := by
        field_simp [hch0, hc0]; ring
    _ = κ * (u₂ : ℂ) / C₀ ^ 2 + κ ^ 2 * (u₁ t₀ : ℂ) ^ 2 * (S₀ / C₀) / C₀ ^ 2 := by
        rw [hcsq, mul_one]; field_simp [hc0]; ring

/-- **Pointwise PDE equivalence for the additive-tangent ansatz**: on an open set `Ω ⊆ I ×ˢ J`,
a `C^2` function `w` satisfying `sinh(κ w(x, y)) = tan(κ (A(x) + B(y)))` with `C^2` factors
`A, B` and `cos(κ (A + B)) ≠ 0` solves `IsGenSinhGordonSol Ω δ κ a w` if and only if `A` and
`B` satisfy the algebraic-differential compatibility identity everywhere on `Ω`. -/
theorem second_family_ansatz_pde_iff {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {δ κ : ℂ} (hκ : IsUnitImag κ) {a : ℝ} {A B : ℝ → ℝ} {I J : Set ℝ}
    (hsub : Ω ⊆ I ×ˢ J) (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hI : IsOpen I) (hJ : IsOpen J) {w : ℝ × ℝ → ℝ} (hw : ContDiffOn ℝ 2 w Ω)
    (hansatz : ∀ p ∈ Ω,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)))
    (hcos : ∀ p ∈ Ω, Complex.cos (κ * Complex.ofReal (A p.1 + B p.2)) ≠ 0) :
    IsGenSinhGordonSol Ω δ κ a w ↔
      ∀ p ∈ Ω,
        Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) *
            Complex.ofReal (4 * a - unitImagSign κ * deriv A p.1 ^ 2 +
              unitImagSign δ * unitImagSign κ * deriv B p.2 ^ 2) =
          κ * Complex.ofReal (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) := by
  rw [isGenSinhGordonSol_iff]
  suffices hpt : ∀ p ∈ Ω,
      (Complex.ofReal (boxOp δ w p) =
        (2 * (a : ℂ) / κ) * Complex.sinh (2 * κ * (w p : ℂ))) ↔
      (Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) *
          Complex.ofReal (4 * a - unitImagSign κ * deriv A p.1 ^ 2 +
            unitImagSign δ * unitImagSign κ * deriv B p.2 ^ 2) =
        κ * Complex.ofReal (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2)) from
    ⟨fun h p hp ↦ (hpt p hp).mp (h.2 p hp), fun h ↦ ⟨hw, fun p hp ↦ (hpt p hp).mpr (h p hp)⟩⟩
  intro p hp
  have hx := second_family_slice_d2 (hΩ.preimage (continuous_id.prodMk continuous_const)) hp hκ
    (g := fun x ↦ w (x, p.2)) (u := fun x ↦ A x + B p.2) (u₁ := deriv A)
    (fun x hx ↦ hw.differentiableAt_fst hΩ (by norm_num) hx)
    (fun x hx ↦ (hd_cd (k := 1) hI hA (hsub hx).1).add_const (B p.2))
    (hd_d1 (k := 0) hI hA (hsub hp).1) (fun x hx ↦ hansatz (x, p.2) hx)
    (fun x hx ↦ hcos (x, p.2) hx)
  have hy := second_family_slice_d2 (hΩ.preimage (continuous_const.prodMk continuous_id)) hp hκ
    (g := fun y ↦ w (p.1, y)) (u := fun y ↦ A p.1 + B y) (u₁ := deriv B)
    (fun y hy ↦ hw.differentiableAt_snd hΩ (by norm_num) hy)
    (fun y hy ↦ (hd_cd (k := 1) hJ hB (hsub hy).2).const_add (A p.1))
    (hd_d1 (k := 0) hJ hB (hsub hp).2) (fun y hy ↦ hansatz (p.1, y) hy)
    (fun y hy ↦ hcos (p.1, y) hy)
  have hch2 : Complex.cosh (κ * (w p : ℂ)) ^ 2 =
      1 / Complex.cos (κ * Complex.ofReal (A p.1 + B p.2)) ^ 2 := by
    rw [Complex.cosh_sq, hansatz p hp, add_comm, c_one_add_tan_sq (hcos p hp)]
  rw [← mul_right_inj' hκ.ne_zero, ← mul_left_inj' hx.1,
    show 2 * κ * (w p : ℂ) = 2 * (κ * (w p : ℂ)) by ring, Complex.sinh_two_mul, hansatz p hp,
    boxOp_apply, Complex.ofReal_sub, Complex.ofReal_mul,
    show κ * (Complex.ofReal (iteratedPartialFst 2 w p) -
        Complex.ofReal (unitImagSign δ) * Complex.ofReal (iteratedPartialSnd 2 w p)) *
        Complex.cosh (κ * (w p : ℂ)) =
      κ * Complex.ofReal (iteratedPartialFst 2 w p) * Complex.cosh (κ * (w p : ℂ)) -
      Complex.ofReal (unitImagSign δ) * (κ * Complex.ofReal (iteratedPartialSnd 2 w p) *
        Complex.cosh (κ * (w p : ℂ))) by ring,
    show κ * ((2 * (a : ℂ) / κ) *
        (2 * Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) * Complex.cosh (κ * (w p : ℂ)))) *
        Complex.cosh (κ * (w p : ℂ)) =
      4 * (a : ℂ) * Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) *
        Complex.cosh (κ * (w p : ℂ)) ^ 2 by field_simp [hκ.ne_zero]; ring,
    hch2, iteratedPartialFst_def, iteratedPartialSnd_def, hx.2, hy.2,
    show ∀ u v : ℂ, u * (1 / v) = u / v from fun _ _ ↦ by ring,
    show ∀ u₁ u₂ v₁ v₂ c : ℂ,
      (u₁ / c + u₂ / c) - Complex.ofReal (unitImagSign δ) * (v₁ / c + v₂ / c) =
      (u₁ + u₂ - Complex.ofReal (unitImagSign δ) * (v₁ + v₂)) / c from fun _ _ _ _ _ ↦ by ring,
    div_left_inj₀ (pow_ne_zero 2 (hcos p hp)), ← hκ.coe_unitImagSign]
  push_cast
  exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩

/-- **Necessity of the separated second-order ODE system for the additive-tangent ansatz**:
if `w` solves the generalized sinh-Gordon equation on a connected open rectangle `I ×ˢ J` and
satisfies `sinh(κ w(x, y)) = tan(κ (A(x) + B(y)))` with `C^3` functions `A, B` having
nowhere-vanishing first derivative `A'` on `I`, nowhere-vanishing `B'` and `B''` on `J` (and
nonvanishing `cos` and denominator `4 a - κ^2 A'^2 + δ^2 κ^2 B'^2`), then there exist real
constants `c₁, c₂, c₃` satisfying `A''^2 = -κ^2 A'^4 + c₁ A'^2 + c₂` on `I`,
`B''^2 = -κ^2 B'^4 + δ^2 (c₁ - 8 a) B'^2 + c₃` on `J`, and
`16 a^2 + κ^2 (c₃ - c₂) = 4 a c₁`. -/
theorem second_family_ode_necessary {I J : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIne : I.Nonempty) (hJ : IsOpen J) (hJc : IsPreconnected J) (hJne : J.Nonempty)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ) {a : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ 3 A I) (hB : ContDiffOn ℝ 3 B J)
    (hA0 : ∀ x ∈ I, deriv A x ≠ 0)
    (hB0 : ∀ y ∈ J, deriv B y ≠ 0 ∧ iteratedDeriv 2 B y ≠ 0)
    (hcos : ∀ p ∈ I ×ˢ J, Complex.cos (κ * Complex.ofReal (A p.1 + B p.2)) ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J,
      4 * a - unitImagSign κ * deriv A p.1 ^ 2 +
        unitImagSign δ * unitImagSign κ * deriv B p.2 ^ 2 ≠ 0)
    {w : ℝ × ℝ → ℝ} (hsol : IsGenSinhGordonSol (I ×ˢ J) δ κ a w)
    (hansatz : ∀ p ∈ I ×ˢ J,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) :
    ∃ c₁ c₂ c₃ : ℝ,
      (∀ x ∈ I, iteratedDeriv 2 A x ^ 2 =
        -unitImagSign κ * deriv A x ^ 4 + c₁ * deriv A x ^ 2 + c₂) ∧
      (∀ y ∈ J, iteratedDeriv 2 B y ^ 2 =
        -unitImagSign κ * deriv B y ^ 4 + unitImagSign δ * (c₁ - 8 * a) * deriv B y ^ 2 + c₃) ∧
      16 * a ^ 2 + unitImagSign κ * (c₃ - c₂) = 4 * a * c₁ := by
  set δ_s := unitImagSign δ; set κ_s := unitImagSign κ
  set D : ℝ → ℝ → ℝ := fun x y ↦ 4 * a - κ_s * deriv A x ^ 2 + δ_s * κ_s * deriv B y ^ 2
  have htan_eq := (second_family_ansatz_pde_iff (hI.prod hJ) hκ Subset.rfl
    (hA.of_le (by norm_num)) (hB.of_le (by norm_num)) hI hJ
    ((isGenSinhGordonSol_iff _ _ _ _ _).mp hsol).1 hansatz hcos).mp hsol
  have hA'' : ∀ x ∈ I, ∀ y ∈ J,
      D x y ^ 2 + κ_s * iteratedDeriv 2 B y ^ 2 =
        (iteratedDeriv 3 A x / deriv A x) * D x y + κ_s * iteratedDeriv 2 A x ^ 2 := by
    intro x hx y hy
    have hD0 : D x y ≠ 0 := hden (x, y) ⟨hx, hy⟩
    have htan_val : ∀ u ∈ I, Complex.tan (κ * Complex.ofReal (A u + B y)) =
        κ * Complex.ofReal (iteratedDeriv 2 A u - δ_s * iteratedDeriv 2 B y) /
          Complex.ofReal (D u y) := fun u hu ↦
      (eq_div_iff (Complex.ofReal_ne_zero.mpr (hden (u, y) ⟨hu, hy⟩))).mpr
        (htan_eq (u, y) ⟨hu, hy⟩)
    have hDd : HasDerivAt (fun u ↦ D u y) (-2 * κ_s * deriv A x * iteratedDeriv 2 A x) x := by
      have hsq : HasDerivAt (fun u ↦ deriv A u ^ 2) (2 * deriv A x * iteratedDeriv 2 A x) x := by
        convert (hd_d1 (k := 1) hI hA hx).pow 2 using 1; ring
      convert ((hasDerivAt_const x (4 * a)).sub (hsq.const_mul κ_s)).add_const
        (δ_s * κ_s * deriv B y ^ 2) using 1; ring
    have hlhs := hd_ccomp (Complex.hasDerivAt_tan (hcos (x, y) ⟨hx, hy⟩))
      (((hd_cd (k := 2) hI hA hx).add_const (B y)).ofReal_comp.const_mul κ)
    have hnum_d : HasDerivAt
        (fun u : ℝ ↦ κ * Complex.ofReal (iteratedDeriv 2 A u - δ_s * iteratedDeriv 2 B y))
        (κ * Complex.ofReal (iteratedDeriv 3 A x)) x :=
      (((hd_d2 hI hA hx).sub_const (δ_s * iteratedDeriv 2 B y)).ofReal_comp).const_mul κ
    have hder := hlhs.unique
      ((hnum_d.div hDd.ofReal_comp (Complex.ofReal_ne_zero.mpr hD0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hI.mem_nhds hx) htan_val))
    rw [← c_one_add_tan_sq (hcos (x, y) ⟨hx, hy⟩), htan_val x hx] at hder
    have hmul_D2 := congr_arg (fun z ↦ z * Complex.ofReal (D x y) ^ 2) hder
    have hreal : (D x y ^ 2 + κ_s * (iteratedDeriv 2 A x - δ_s * iteratedDeriv 2 B y) ^ 2) *
          deriv A x = iteratedDeriv 3 A x * D x y -
          (iteratedDeriv 2 A x - δ_s * iteratedDeriv 2 B y) *
            (-2 * κ_s * deriv A x * iteratedDeriv 2 A x) := by
      apply Complex.ofReal_injective; apply mul_left_cancel₀ hκ.ne_zero
      have hDc0 : Complex.ofReal (D x y) ≠ 0 := Complex.ofReal_ne_zero.mpr hD0
      have hκ2 : κ ^ 2 = Complex.ofReal κ_s := hκ.coe_unitImagSign.symm
      rw [div_pow, mul_pow, hκ2] at hmul_D2
      field_simp [hDc0] at hmul_D2
      push_cast at hmul_D2 ⊢
      linear_combination hmul_D2
    have hAx1 := hA0 x hx
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
      simp only [δ_s, κ_s, hδ1, hκ1] at hreal ⊢ <;>
      field_simp [hAx1] <;> linear_combination hreal
  have hsep : ∀ x ∈ I, ∀ y ∈ J,
      iteratedDeriv 3 A x / deriv A x + 2 * κ_s * deriv A x ^ 2 =
        δ_s * (iteratedDeriv 3 B y / deriv B y) + 2 * δ_s * κ_s * deriv B y ^ 2 + 8 * a := by
    intro x hx y hy
    have hDy : HasDerivAt (fun v ↦ D x v)
        (2 * δ_s * κ_s * deriv B y * iteratedDeriv 2 B y) y := by
      have hsq : HasDerivAt (fun v ↦ deriv B v ^ 2) (2 * deriv B y * iteratedDeriv 2 B y) y := by
        convert (hd_d1 (k := 1) hJ hB hy).pow 2 using 1; ring
      convert (hasDerivAt_const y (4 * a - κ_s * deriv A x ^ 2)).add
        (hsq.const_mul (δ_s * κ_s)) using 1; ring
    have hlhs : HasDerivAt (fun v ↦ D x v ^ 2 + κ_s * iteratedDeriv 2 B v ^ 2)
        (2 * D x y * (2 * δ_s * κ_s * deriv B y * iteratedDeriv 2 B y) +
          κ_s * (2 * iteratedDeriv 2 B y * iteratedDeriv 3 B y)) y := by
      have h1 : HasDerivAt (fun v ↦ D x v ^ 2)
          (2 * D x y * (2 * δ_s * κ_s * deriv B y * iteratedDeriv 2 B y)) y := by
        convert hDy.pow 2 using 1; ring
      have h2 : HasDerivAt (fun v ↦ iteratedDeriv 2 B v ^ 2)
          (2 * iteratedDeriv 2 B y * iteratedDeriv 3 B y) y := by
        convert (hd_d2 hJ hB hy).pow 2 using 1; ring
      exact h1.add (h2.const_mul κ_s)
    have hrhs : HasDerivAt
        (fun v ↦ (iteratedDeriv 3 A x / deriv A x) * D x v + κ_s * iteratedDeriv 2 A x ^ 2)
        ((iteratedDeriv 3 A x / deriv A x) *
          (2 * δ_s * κ_s * deriv B y * iteratedDeriv 2 B y)) y :=
      (hDy.const_mul (iteratedDeriv 3 A x / deriv A x)).add_const (κ_s * iteratedDeriv 2 A x ^ 2)
    have hder := hlhs.unique (hrhs.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hJ.mem_nhds hy) fun v hv ↦ hA'' x hx v hv))
    have hAx1 := hA0 x hx; have hBy1 := (hB0 y hy).1; have hBy2 := (hB0 y hy).2
    have hder' : 2 * δ_s * κ_s * D x y * deriv B y + κ_s * iteratedDeriv 3 B y =
        (iteratedDeriv 3 A x / deriv A x) * (δ_s * κ_s * deriv B y) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hBy2); linear_combination hder
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
      simp only [D, δ_s, κ_s, hδ1, hκ1] at hder' ⊢ <;>
      field_simp [hAx1, hBy1] at hder' ⊢ <;>
      (first | linear_combination hder' | linear_combination -hder')
  obtain ⟨x₀, hx₀⟩ := hIne; obtain ⟨y₀, hy₀⟩ := hJne
  set c₁ : ℝ := iteratedDeriv 3 A x₀ / deriv A x₀ + 2 * κ_s * deriv A x₀ ^ 2
  have hA3 : ∀ x ∈ I, iteratedDeriv 3 A x = (c₁ - 2 * κ_s * deriv A x ^ 2) * deriv A x :=
    fun x hx ↦ by
      have h := (hsep x hx y₀ hy₀).trans (hsep x₀ hx₀ y₀ hy₀).symm
      have hAx1 := hA0 x hx; dsimp only [c₁]; field_simp [hAx1] at h ⊢; linear_combination h
  have hB3 : ∀ y ∈ J, iteratedDeriv 3 B y =
      (δ_s * (c₁ - 8 * a) - 2 * κ_s * deriv B y ^ 2) * deriv B y := fun y hy ↦ by
    have h := (hsep x₀ hx₀ y hy).symm
    have hAx0 := hA0 x₀ hx₀; have hBy1 := (hB0 y hy).1; dsimp only [c₁]
    rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;>
      simp only [δ_s, hδ1] at h ⊢ <;>
      field_simp [hAx0, hBy1] at h ⊢ <;>
      (first | linear_combination h | linear_combination -h)
  have h_int : ∀ {s : Set ℝ} (hs : IsOpen s) (hsc : IsPreconnected s) {f : ℝ → ℝ}
      (hf : ContDiffOn ℝ 3 f s) {z₀ : ℝ} (hz₀ : z₀ ∈ s) (μ : ℝ),
      (∀ z ∈ s, iteratedDeriv 3 f z = (μ - 2 * κ_s * deriv f z ^ 2) * deriv f z) →
      ∃ c : ℝ, ∀ z ∈ s,
        iteratedDeriv 2 f z ^ 2 = -κ_s * deriv f z ^ 4 + μ * deriv f z ^ 2 + c := by
    intro s hs hsc f hf z₀ hz₀ μ h3
    refine ⟨iteratedDeriv 2 f z₀ ^ 2 - (-κ_s * deriv f z₀ ^ 4 + μ * deriv f z₀ ^ 2),
      fun z hz ↦ ?_⟩
    have hc := eq_const_open hs hsc
      (f := fun u ↦ iteratedDeriv 2 f u ^ 2 - (-κ_s * deriv f u ^ 4 + μ * deriv f u ^ 2))
      (fun u hu ↦ by
        have h1 : HasDerivAt (fun t ↦ iteratedDeriv 2 f t ^ 2)
            (2 * iteratedDeriv 2 f u * iteratedDeriv 3 f u) u := by
          convert (hd_d2 hs hf hu).pow 2 using 1; ring
        have h2 : HasDerivAt (fun t ↦ -κ_s * deriv f t ^ 4 + μ * deriv f t ^ 2)
            (-κ_s * (4 * deriv f u ^ 3 * iteratedDeriv 2 f u) +
              μ * (2 * deriv f u * iteratedDeriv 2 f u)) u := by
          convert (((hd_d1 (k := 1) hs hf hu).pow 4).const_mul (-κ_s)).add
            (((hd_d1 (k := 1) hs hf hu).pow 2).const_mul μ) using 1
          ring
        convert h1.sub h2 using 1; rw [h3 u hu]; ring) hz hz₀
    linarith
  obtain ⟨c₂, hA_ode⟩ := h_int hI hIc hA hx₀ c₁ hA3
  obtain ⟨c₃, hB_ode⟩ := h_int hJ hJc hB hy₀ (δ_s * (c₁ - 8 * a)) hB3
  refine ⟨c₁, c₂, c₃, hA_ode, hB_ode, ?_⟩
  have h0 := hA'' x₀ hx₀ y₀ hy₀
  rw [hA3 x₀ hx₀, mul_div_cancel_right₀ _ (hA0 x₀ hx₀), hA_ode x₀ hx₀, hB_ode y₀ hy₀] at h0
  rcases hδ.unitImagSign_eq with hδ1 | hδ1 <;> rcases hκ.unitImagSign_eq with hκ1 | hκ1 <;>
    simp only [D, δ_s, κ_s, hδ1, hκ1] at h0 ⊢ <;> linear_combination h0

/-- **Remark reformulation for the first derivatives `α = A'` and `β = B'`**:
under the hypotheses of `second_family_ode_necessary`, `α = deriv A` and `β = deriv B` satisfy
the decoupled quartic first-order ODEs with `16 a^2 + κ^2 (c₃ - c₂) = 4 a c₁`. -/
theorem second_family_remark_deriv_odes {I J : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hIne : I.Nonempty) (hJ : IsOpen J) (hJc : IsPreconnected J) (hJne : J.Nonempty)
    {δ κ : ℂ} (hδ : IsUnitImag δ) (hκ : IsUnitImag κ) {a : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ 3 A I) (hB : ContDiffOn ℝ 3 B J)
    (hA0 : ∀ x ∈ I, deriv A x ≠ 0)
    (hB0 : ∀ y ∈ J, deriv B y ≠ 0 ∧ iteratedDeriv 2 B y ≠ 0)
    (hcos : ∀ p ∈ I ×ˢ J, Complex.cos (κ * Complex.ofReal (A p.1 + B p.2)) ≠ 0)
    (hden : ∀ p ∈ I ×ˢ J,
      4 * a - unitImagSign κ * deriv A p.1 ^ 2 +
        unitImagSign δ * unitImagSign κ * deriv B p.2 ^ 2 ≠ 0)
    {w : ℝ × ℝ → ℝ} (hsol : IsGenSinhGordonSol (I ×ˢ J) δ κ a w)
    (hansatz : ∀ p ∈ I ×ˢ J,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) :
    let α := deriv A; let β := deriv B
    ∃ c₁ c₂ c₃ : ℝ,
      (∀ x ∈ I, deriv α x ^ 2 = -unitImagSign κ * α x ^ 4 + c₁ * α x ^ 2 + c₂) ∧
      (∀ y ∈ J, deriv β y ^ 2 = -unitImagSign κ * β y ^ 4 +
        unitImagSign δ * (c₁ - 8 * a) * β y ^ 2 + c₃) ∧
      16 * a ^ 2 + unitImagSign κ * (c₃ - c₂) = 4 * a * c₁ := by
  obtain ⟨c₁, c₂, c₃, hA_ode, hB_ode, hrel⟩ := second_family_ode_necessary hI hIc hIne hJ hJc hJne
    hδ hκ hA hB hA0 hB0 hcos hden hsol hansatz
  exact ⟨c₁, c₂, c₃, fun x hx ↦ by simpa [ideriv2_eq] using hA_ode x hx,
    fun y hy ↦ by simpa [ideriv2_eq] using hB_ode y hy, hrel⟩

/-- **Inverse-hyperbolic-sine sufficiency (`κ = 1`) for the second separated family**:
if `A, B` are `C^2` on open `I, J ⊆ ℝ` with `cos(A + B) ≠ 0` and satisfy the branch compatibility
identity on open `Ω ⊆ I ×ˢ J`, then `w(x, y) = arsinh(tan(A(x) + B(y)))` solves both the ansatz
and `IsGenSinhGordonSol Ω δ κ a w`. -/
theorem second_family_arsinh_tan_sol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hκ1 : κ = 1) {a : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hcos : ∀ p ∈ Ω, Real.cos (A p.1 + B p.2) ≠ 0)
    (hcompat : ∀ p ∈ Ω,
      Real.tan (A p.1 + B p.2) *
          (4 * a - deriv A p.1 ^ 2 + unitImagSign δ * deriv B p.2 ^ 2) =
        iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) :
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.arsinh (Real.tan (A p.1 + B p.2))
    (∀ p ∈ Ω,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∧
    IsGenSinhGordonSol Ω δ κ a w := by
  intro w
  subst hκ1
  have hansatz : ∀ p ∈ Ω,
      Complex.sinh ((1 : ℂ) * (w p : ℂ)) =
        Complex.tan ((1 : ℂ) * Complex.ofReal (A p.1 + B p.2)) :=
    fun p _ ↦ by
      rw [one_mul, one_mul, ← Complex.ofReal_sinh, ← Complex.ofReal_tan]
      exact congr_arg Complex.ofReal (Real.sinh_arsinh _)
  have hcos_c : ∀ p ∈ Ω, Complex.cos ((1 : ℂ) * Complex.ofReal (A p.1 + B p.2)) ≠ 0 :=
    fun p hp ↦ by
      rw [one_mul, ← Complex.ofReal_cos]; exact Complex.ofReal_ne_zero.mpr (hcos p hp)
  have hw2 : ContDiffOn ℝ 2 w Ω := fun p hp ↦ by
    have hsum : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ A q.1 + B q.2) p :=
      ((hA.contDiffAt (hI.mem_nhds (hsub hp).1)).comp p contDiffAt_fst).add
        ((hB.contDiffAt (hJ.mem_nhds (hsub hp).2)).comp p contDiffAt_snd)
    have htan : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.tan (A q.1 + B q.2)) p := by
      rw [show (fun q : ℝ × ℝ ↦ Real.tan (A q.1 + B q.2)) =
        fun q ↦ Real.sin (A q.1 + B q.2) / Real.cos (A q.1 + B q.2) from
        funext fun q ↦ Real.tan_eq_sin_div_cos _]
      exact (Real.contDiff_sin.contDiffAt.comp p hsum).div
        (Real.contDiff_cos.contDiffAt.comp p hsum) (hcos p hp)
    exact (Real.contDiff_arsinh.contDiffAt.comp p htan).contDiffWithinAt
  refine ⟨hansatz, (second_family_ansatz_pde_iff hΩ isUnitImag_one hsub hA hB hI hJ hw2
    hansatz hcos_c).mpr fun p hp ↦ ?_⟩
  rw [one_mul, one_mul, unitImagSign_one, one_mul, mul_one, ← Complex.ofReal_tan,
    ← Complex.ofReal_mul]
  exact congr_arg Complex.ofReal (hcompat p hp)

/-- **Gudermannian inverse-sine sufficiency (`κ = i`) for the second separated family**:
if `A, B` are `C^2` on open `I, J ⊆ ℝ` and satisfy the branch compatibility identity on open
`Ω ⊆ I ×ˢ J`, then `w(x, y) = arcsin(tanh(A(x) + B(y)))` solves both the ansatz and
`IsGenSinhGordonSol Ω δ κ a w`. -/
theorem second_family_arcsin_tanh_sol {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hκI : κ = Complex.I) {a : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hcompat : ∀ p ∈ Ω,
      Real.tanh (A p.1 + B p.2) *
          (4 * a + deriv A p.1 ^ 2 - unitImagSign δ * deriv B p.2 ^ 2) =
        iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) :
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.arcsin (Real.tanh (A p.1 + B p.2))
    (∀ p ∈ Ω,
      Complex.sinh (κ * (w p : ℂ)) = Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∧
    IsGenSinhGordonSol Ω δ κ a w := by
  intro w
  subst hκI
  have hansatz : ∀ p ∈ Ω,
      Complex.sinh (Complex.I * (w p : ℂ)) =
        Complex.tan (Complex.I * Complex.ofReal (A p.1 + B p.2)) :=
    fun p _ ↦ by
      have hbd := abs_lt.mp (abs_tanh_lt_one (A p.1 + B p.2))
      rw [mul_comm Complex.I (w p : ℂ), mul_comm Complex.I (Complex.ofReal (A p.1 + B p.2)),
        Complex.sinh_mul_I, Complex.tan_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_tanh]
      dsimp only [w]
      rw [Real.sin_arcsin hbd.1.le hbd.2.le]
  have hcos_c : ∀ p ∈ Ω, Complex.cos (Complex.I * Complex.ofReal (A p.1 + B p.2)) ≠ 0 :=
    fun p _ ↦ by
      rw [mul_comm Complex.I, Complex.cos_mul_I, ← Complex.ofReal_cosh]
      exact Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hw2 : ContDiffOn ℝ 2 w Ω := fun p hp ↦ by
    have hbd := abs_lt.mp (abs_tanh_lt_one (A p.1 + B p.2))
    have hsum : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ A q.1 + B q.2) p :=
      ((hA.contDiffAt (hI.mem_nhds (hsub hp).1)).comp p contDiffAt_fst).add
        ((hB.contDiffAt (hJ.mem_nhds (hsub hp).2)).comp p contDiffAt_snd)
    have hth : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ Real.tanh (A q.1 + B q.2)) p :=
      (Real.contDiff_tanh (n := (2 : ℕ))).contDiffAt.comp p hsum
    exact ((Real.contDiffAt_arcsin (n := (2 : ℕ)) hbd.1.ne' hbd.2.ne).comp p
      hth).contDiffWithinAt
  refine ⟨hansatz, (second_family_ansatz_pde_iff hΩ isUnitImag_I hsub hA hB hI hJ hw2
    hansatz hcos_c).mpr fun p hp ↦ ?_⟩
  rw [mul_comm Complex.I, Complex.tan_mul_I, ← Complex.ofReal_tanh, unitImagSign_I]
  have h := congr_arg (fun r : ℝ ↦ Complex.ofReal r * Complex.I) (hcompat p hp)
  simp only [Complex.ofReal_mul] at h
  push_cast at h ⊢
  linear_combination h

/-- **Unified sufficiency for the second separated family**:
if `A, B` are `C^2` on open `I, J ⊆ ℝ` with `cos(κ (A + B)) ≠ 0` and satisfy the branch
compatibility identity on open `Ω ⊆ I ×ˢ J`, then there exists a `C^2` field `w` solving both
the ansatz and `IsGenSinhGordonSol Ω δ κ a w`. -/
theorem second_family_ode_sufficient {I J : Set ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hsub : Ω ⊆ I ×ˢ J)
    {δ κ : ℂ} (hκ : IsUnitImag κ) {a : ℝ} {A B : ℝ → ℝ}
    (hA : ContDiffOn ℝ 2 A I) (hB : ContDiffOn ℝ 2 B J)
    (hcos : ∀ p ∈ Ω, Complex.cos (κ * Complex.ofReal (A p.1 + B p.2)) ≠ 0)
    (hcompat : ∀ p ∈ Ω,
      Complex.tan (κ * Complex.ofReal (A p.1 + B p.2)) *
          Complex.ofReal (4 * a - unitImagSign κ * deriv A p.1 ^ 2 +
            unitImagSign δ * unitImagSign κ * deriv B p.2 ^ 2) =
        κ * Complex.ofReal (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2)) :
    ∃ w : ℝ × ℝ → ℝ,
      (∀ p ∈ Ω, Complex.sinh (κ * (w p : ℂ)) =
        Complex.tan (κ * Complex.ofReal (A p.1 + B p.2))) ∧
      IsGenSinhGordonSol Ω δ κ a w := by
  by_cases hκ1 : κ = 1
  · refine ⟨_, second_family_arsinh_tan_sol hI hJ hΩ hsub hκ1 hA hB
      (fun p hp ↦ by
        have hc := hcos p hp
        rw [hκ1, one_mul, ← Complex.ofReal_cos] at hc
        exact Complex.ofReal_ne_zero.mp hc)
      (fun p hp ↦ by
        have hc := hcompat p hp
        rw [hκ1, one_mul, one_mul, unitImagSign_one, one_mul, mul_one, ← Complex.ofReal_tan,
          ← Complex.ofReal_mul] at hc
        exact Complex.ofReal_injective hc)⟩
  · rcases (isUnitImag_iff κ).mp hκ with rfl | rfl
    · exact absurd rfl hκ1
    · refine ⟨_, second_family_arcsin_tanh_sol hI hJ hΩ hsub rfl hA hB fun p hp ↦ ?_⟩
      have hc := hcompat p hp
      rw [mul_comm Complex.I, Complex.tan_mul_I, ← Complex.ofReal_tanh, unitImagSign_I] at hc
      exact Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (show
        Complex.I * Complex.ofReal (Real.tanh (A p.1 + B p.2) *
          (4 * a + deriv A p.1 ^ 2 - unitImagSign δ * deriv B p.2 ^ 2)) =
        Complex.I * Complex.ofReal
          (iteratedDeriv 2 A p.1 - unitImagSign δ * iteratedDeriv 2 B p.2) by
          push_cast at hc ⊢; linear_combination hc))

private lemma deriv_arctan_sinh (s : ℝ) :
    deriv (fun t ↦ Real.arctan (Real.sinh t)) s = 1 / Real.cosh s := by
  have hch : 1 + Real.sinh s ^ 2 = Real.cosh s ^ 2 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq s
  have hd : HasDerivAt (fun t ↦ Real.arctan (Real.sinh t))
      (1 / (1 + Real.sinh s ^ 2) * Real.cosh s) s :=
    (Real.hasDerivAt_arctan (Real.sinh s)).comp s (Real.hasDerivAt_sinh s)
  rw [hd.deriv, hch]
  have hc0 : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  exact (eq_div_iff hc0).mpr (by
    rw [mul_assoc, ← sq, one_div_mul_cancel (pow_ne_zero 2 hc0)])

private lemma ideriv2_arctan_sinh (s : ℝ) :
    iteratedDeriv 2 (fun t ↦ Real.arctan (Real.sinh t)) s = -Real.sinh s / Real.cosh s ^ 2 := by
  rw [ideriv2_eq, show deriv (fun t ↦ Real.arctan (Real.sinh t)) = fun t ↦ 1 / Real.cosh t from
    funext deriv_arctan_sinh]
  have hd : HasDerivAt (fun t ↦ 1 / Real.cosh t)
      ((0 * Real.cosh s - 1 * Real.sinh s) / Real.cosh s ^ 2) s :=
    (hasDerivAt_const s (1 : ℝ)).fun_div (Real.hasDerivAt_cosh s) (Real.cosh_pos s).ne'
  rw [hd.deriv]
  ring

private lemma sinh_bounds_of_mem_Ioo {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (Real.arsinh (1 / 2))) :
    0 < Real.sinh t ∧ Real.sinh t < 1 / 2 ∧ Real.arctan (Real.sinh t) ∈ Ioo 0 (Real.pi / 4) := by
  have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht.1
  have hsh_lt : Real.sinh t < 1 / 2 := Real.sinh_arsinh (1 / 2) ▸ Real.sinh_strictMono ht.2
  have hsh_lt1 : Real.sinh t < 1 := by linarith
  refine ⟨hsh_pos, hsh_lt, Real.arctan_zero ▸ Real.arctan_strictMono hsh_pos,
    Real.arctan_one ▸ Real.arctan_strictMono hsh_lt1⟩

private lemma tan_arctan_sinh_add (x y : ℝ) :
    Real.tan (Real.arctan (Real.sinh x) + Real.arctan (Real.sinh y)) =
      (Real.sinh x + Real.sinh y) / (1 - Real.sinh x * Real.sinh y) := by
  rw [Real.tan_add' ⟨Real.cos_ne_zero_iff.mp (Real.cos_arctan_pos (Real.sinh x)).ne',
    Real.cos_ne_zero_iff.mp (Real.cos_arctan_pos (Real.sinh y)).ne'⟩,
    Real.tan_arctan, Real.tan_arctan]

private lemma denom_arctan_sinh_eq (x y : ℝ) :
    1 - (1 / Real.cosh x) ^ 2 - (1 / Real.cosh y) ^ 2 =
      (Real.sinh x ^ 2 * Real.sinh y ^ 2 - 1) / (Real.cosh x ^ 2 * Real.cosh y ^ 2) := by
  have hcx0 : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcy0 : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hcx2 : Real.cosh x ^ 2 = 1 + Real.sinh x ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  have hcy2 : Real.cosh y ^ 2 = 1 + Real.sinh y ^ 2 := by
    linear_combination Real.cosh_sq_sub_sinh_sq y
  refine (eq_div_iff (mul_ne_zero (pow_ne_zero 2 hcx0) (pow_ne_zero 2 hcy0))).mpr ?_
  calc (1 - (1 / Real.cosh x) ^ 2 - (1 / Real.cosh y) ^ 2) * (Real.cosh x ^ 2 * Real.cosh y ^ 2)
      = Real.cosh x ^ 2 * Real.cosh y ^ 2 -
          ((Real.cosh x)⁻¹ * Real.cosh x) ^ 2 * Real.cosh y ^ 2 -
          ((Real.cosh y)⁻¹ * Real.cosh y) ^ 2 * Real.cosh x ^ 2 := by
        rw [one_div, one_div]; ring
    _ = Real.cosh x ^ 2 * Real.cosh y ^ 2 - Real.cosh y ^ 2 - Real.cosh x ^ 2 := by
        rw [inv_mul_cancel₀ hcx0, inv_mul_cancel₀ hcy0, one_pow, one_mul, one_mul]
    _ = Real.sinh x ^ 2 * Real.sinh y ^ 2 - 1 := by rw [hcx2, hcy2]; ring

/-- Unconditional non-degenerate joint-hypothesis witness instantiating all hypotheses of
`second_family_ode_necessary` and `second_family_remark_deriv_odes` simultaneously on
`I = J = (0, arsinh (1 / 2))` with `δ = i`, `κ = 1`, `a = 1 / 4`, `A(x) = arctan (sinh x)`,
`B(y) = arctan (sinh y)`, and `w(x, y) = arsinh (tan (A(x) + B(y)))`. -/
theorem second_family_ode_necessary_nonvacuity :
    let I : Set ℝ := Ioo (0 : ℝ) (Real.arsinh (1 / 2))
    let J : Set ℝ := Ioo (0 : ℝ) (Real.arsinh (1 / 2))
    let A : ℝ → ℝ := fun x ↦ Real.arctan (Real.sinh x)
    let B : ℝ → ℝ := fun y ↦ Real.arctan (Real.sinh y)
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.arsinh (Real.tan (A p.1 + B p.2))
    IsOpen I ∧ IsPreconnected I ∧ I.Nonempty ∧
    IsOpen J ∧ IsPreconnected J ∧ J.Nonempty ∧
    IsUnitImag Complex.I ∧ IsUnitImag 1 ∧
    ContDiffOn ℝ 3 A I ∧ ContDiffOn ℝ 3 B J ∧
    (∀ x ∈ I, deriv A x ≠ 0) ∧
    (∀ y ∈ J, deriv B y ≠ 0 ∧ iteratedDeriv 2 B y ≠ 0) ∧
    (∀ p ∈ I ×ˢ J, Complex.cos ((1 : ℂ) * Complex.ofReal (A p.1 + B p.2)) ≠ 0) ∧
    (∀ p ∈ I ×ˢ J,
      4 * (1 / 4 : ℝ) - unitImagSign 1 * deriv A p.1 ^ 2 +
        unitImagSign Complex.I * unitImagSign 1 * deriv B p.2 ^ 2 ≠ 0) ∧
    (∀ p ∈ I ×ˢ J,
      Complex.sinh ((1 : ℂ) * (w p : ℂ)) =
        Complex.tan ((1 : ℂ) * Complex.ofReal (A p.1 + B p.2))) ∧
    IsGenSinhGordonSol (I ×ˢ J) Complex.I 1 (1 / 4) w := by
  intro I J A B w
  have hIne : I.Nonempty := ⟨Real.arsinh (1 / 4),
    Real.arsinh_zero ▸ Real.arsinh_strictMono (by norm_num : (0 : ℝ) < 1 / 4),
    Real.arsinh_strictMono (by norm_num : (1 / 4 : ℝ) < 1 / 2)⟩
  have hA_cd : ContDiff ℝ ⊤ A := Real.contDiff_arctan.comp Real.contDiff_sinh
  have hB_cd : ContDiff ℝ ⊤ B := Real.contDiff_arctan.comp Real.contDiff_sinh
  have hA3 : ContDiffOn ℝ 3 A I := hA_cd.contDiffOn.of_le le_top
  have hB3 : ContDiffOn ℝ 3 B J := hB_cd.contDiffOn.of_le le_top
  have hA2 : ContDiffOn ℝ 2 A I := hA_cd.contDiffOn.of_le le_top
  have hB2 : ContDiffOn ℝ 2 B J := hB_cd.contDiffOn.of_le le_top
  have hcos_real : ∀ p ∈ I ×ˢ J, Real.cos (A p.1 + B p.2) ≠ 0 := fun p hp ↦ by
    have h1 := (sinh_bounds_of_mem_Ioo hp.1).2.2
    have h2 := (sinh_bounds_of_mem_Ioo hp.2).2.2
    exact (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, h1.1, h2.1], by linarith [h1.2, h2.2]⟩).ne'
  have hcompat : ∀ p ∈ I ×ˢ J,
      Real.tan (A p.1 + B p.2) *
          (4 * (1 / 4 : ℝ) - deriv A p.1 ^ 2 + unitImagSign Complex.I * deriv B p.2 ^ 2) =
        iteratedDeriv 2 A p.1 - unitImagSign Complex.I * iteratedDeriv 2 B p.2 := by
    intro p hp
    have hx := sinh_bounds_of_mem_Ioo hp.1
    have hy := sinh_bounds_of_mem_Ioo hp.2
    have hcx0 : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
    have hcy0 : Real.cosh p.2 ≠ 0 := (Real.cosh_pos p.2).ne'
    have h1s : 1 - Real.sinh p.1 * Real.sinh p.2 ≠ 0 :=
      (by nlinarith [hx.1, hx.2.1, hy.1, hy.2.1] :
        0 < 1 - Real.sinh p.1 * Real.sinh p.2).ne'
    have hcx2 : Real.cosh p.1 ^ 2 = 1 + Real.sinh p.1 ^ 2 := by
      linear_combination Real.cosh_sq_sub_sinh_sq p.1
    have hcy2 : Real.cosh p.2 ^ 2 = 1 + Real.sinh p.2 ^ 2 := by
      linear_combination Real.cosh_sq_sub_sinh_sq p.2
    have hden_eq : 4 * (1 / 4 : ℝ) - (1 / Real.cosh p.1) ^ 2 +
        unitImagSign Complex.I * (1 / Real.cosh p.2) ^ 2 =
        (Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1) /
          (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2) := by
      rw [unitImagSign_I]
      linarith [denom_arctan_sinh_eq p.1 p.2]
    dsimp only [A, B]
    rw [deriv_arctan_sinh p.1, deriv_arctan_sinh p.2, ideriv2_arctan_sinh p.1,
      ideriv2_arctan_sinh p.2, tan_arctan_sinh_add p.1 p.2, hden_eq, unitImagSign_I]
    have hD0 : (1 - Real.sinh p.1 * Real.sinh p.2) *
        (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2) ≠ 0 :=
      mul_ne_zero h1s (mul_ne_zero (pow_ne_zero 2 hcx0) (pow_ne_zero 2 hcy0))
    apply mul_right_cancel₀ hD0
    have hlhs :
        (Real.sinh p.1 + Real.sinh p.2) / (1 - Real.sinh p.1 * Real.sinh p.2) *
            ((Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1) /
              (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2)) *
          ((1 - Real.sinh p.1 * Real.sinh p.2) * (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2)) =
        (Real.sinh p.1 + Real.sinh p.2) * (Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1) := by
      calc _ = ((Real.sinh p.1 + Real.sinh p.2) / (1 - Real.sinh p.1 * Real.sinh p.2) *
              (1 - Real.sinh p.1 * Real.sinh p.2)) *
            ((Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1) /
              (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2) *
              (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2)) := by ring
        _ = (Real.sinh p.1 + Real.sinh p.2) * (Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1) := by
          rw [div_mul_cancel₀ _ h1s,
            div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero 2 hcx0) (pow_ne_zero 2 hcy0))]
    have hrhs :
        (-Real.sinh p.1 / Real.cosh p.1 ^ 2 - -1 * (-Real.sinh p.2 / Real.cosh p.2 ^ 2)) *
          ((1 - Real.sinh p.1 * Real.sinh p.2) * (Real.cosh p.1 ^ 2 * Real.cosh p.2 ^ 2)) =
        (1 - Real.sinh p.1 * Real.sinh p.2) *
          (-Real.sinh p.1 * Real.cosh p.2 ^ 2 - Real.sinh p.2 * Real.cosh p.1 ^ 2) := by
      calc _ = (1 - Real.sinh p.1 * Real.sinh p.2) *
            ((-Real.sinh p.1 / Real.cosh p.1 ^ 2 * Real.cosh p.1 ^ 2) * Real.cosh p.2 ^ 2 +
              (-Real.sinh p.2 / Real.cosh p.2 ^ 2 * Real.cosh p.2 ^ 2) * Real.cosh p.1 ^ 2) := by
            ring
        _ = (1 - Real.sinh p.1 * Real.sinh p.2) *
            (-Real.sinh p.1 * Real.cosh p.2 ^ 2 - Real.sinh p.2 * Real.cosh p.1 ^ 2) := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 2 hcx0), div_mul_cancel₀ _ (pow_ne_zero 2 hcy0)]
          ring
    rw [hlhs, hrhs, hcx2, hcy2]
    ring
  have hsol_pair := second_family_arsinh_tan_sol (I := I) (J := J) (Ω := I ×ˢ J)
    isOpen_Ioo isOpen_Ioo (isOpen_Ioo.prod isOpen_Ioo) Subset.rfl (δ := Complex.I) (κ := 1) rfl
    (a := 1 / 4) hA2 hB2 hcos_real hcompat
  refine ⟨isOpen_Ioo, isPreconnected_Ioo, hIne, isOpen_Ioo, isPreconnected_Ioo, hIne,
    isUnitImag_I, isUnitImag_one, hA3, hB3, ?_, ?_, ?_, ?_, hsol_pair.1, hsol_pair.2⟩
  · intro x _
    dsimp only [A]
    rw [deriv_arctan_sinh x]
    exact one_div_ne_zero (Real.cosh_pos x).ne'
  · intro y hy
    dsimp only [B]
    rw [deriv_arctan_sinh y, ideriv2_arctan_sinh y]
    exact ⟨one_div_ne_zero (Real.cosh_pos y).ne',
      div_ne_zero (neg_ne_zero.mpr (Real.sinh_pos_iff.mpr hy.1).ne')
        (pow_ne_zero 2 (Real.cosh_pos y).ne')⟩
  · intro p hp
    rw [one_mul, ← Complex.ofReal_cos]
    exact Complex.ofReal_ne_zero.mpr (hcos_real p hp)
  · intro p hp
    have hx := sinh_bounds_of_mem_Ioo hp.1
    have hy := sinh_bounds_of_mem_Ioo hp.2
    have hcx0 : Real.cosh p.1 ≠ 0 := (Real.cosh_pos p.1).ne'
    have hcy0 : Real.cosh p.2 ≠ 0 := (Real.cosh_pos p.2).ne'
    dsimp only [A, B]
    rw [unitImagSign_one, unitImagSign_I, deriv_arctan_sinh p.1, deriv_arctan_sinh p.2,
      show 4 * (1 / 4 : ℝ) - 1 * (1 / Real.cosh p.1) ^ 2 +
          -1 * 1 * (1 / Real.cosh p.2) ^ 2 =
        1 - (1 / Real.cosh p.1) ^ 2 - (1 / Real.cosh p.2) ^ 2 by ring,
      denom_arctan_sinh_eq p.1 p.2]
    have hsx2 : Real.sinh p.1 ^ 2 < 1 / 4 := by nlinarith [hx.1, hx.2.1]
    have hsy2 : Real.sinh p.2 ^ 2 < 1 / 4 := by nlinarith [hy.1, hy.2.1]
    have hnum_lt : Real.sinh p.1 ^ 2 * Real.sinh p.2 ^ 2 - 1 < 0 := by
      nlinarith [sq_nonneg (Real.sinh p.2), hsx2, hsy2]
    exact div_ne_zero hnum_lt.ne (mul_ne_zero (pow_ne_zero 2 hcx0) (pow_ne_zero 2 hcy0))

end Papers.arxiv_2310_06503
