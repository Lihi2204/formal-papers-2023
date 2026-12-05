module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Hong, Baohui Hou, Liying Sun,
   Xiaojing Zhang, "Novel structure-preserving schemes for stochastic
   Klein--Gordon--Schr\"odinger equations with additive noise", arXiv:2305.05117,
   https://arxiv.org/abs/2305.05117. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.MeasureTheory.Measure.NNReal

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Probability.Process.TimeMeasure

/-!
# Continuous Properties of Stochastic Klein--Gordon--Schrödinger Equations with Additive Noise

Formalization of Section 1 (notations and spatial inner products/norms) and Section 2.1–2.2
(stochastic KGS formulations, averaged charge evolution law, and averaged energy evolution law)
of Jialin Hong, Baohui Hou, Liying Sun, and Xiaojing Zhang, *"Novel structure-preserving schemes for
stochastic Klein--Gordon--Schrödinger equations with additive noise"* (`arXiv:2305.05117v1`,
lines 123–272):

1. Spatial $L^2([a, b])$ and $H_0^1([a, b])$ inner products, norms, and Dirichlet IBP identities.
2. Continuous charge `contCharge` ($\|\varphi\|^2 = \|p\|^2 + \|q\|^2$) and energy `contEnergy`
   ($\mathbf{H}(\varphi, u, v) = 2\langle u, |\varphi|^2\rangle -
   (\|u\|^2 + 4\|v\|^2 + \|u\|_1^2 + 2\|\varphi\|_1^2)$).
3. Complex and real stochastic KGS formulations (`IsStochKGSComplexSol`, `IsStochKGSRealSol`)
   driven by three cross-orthogonal Brownian motions $(B_0, B_1, B_2)$, and their equivalence
   `isStochKGSComplexSol_iff_real`.
4. Averaged charge and averaged energy evolution laws (Lemmas 2.1 and 2.2:
   `avg_charge_evolution_cont`, `avg_charge_evolution_cont_complex`, `avg_energy_evolution_cont`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_05117

open MeasureTheory ProbabilityTheory Filter Set Finset intervalIntegral
open TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Spatial $L^2([a, b])$ and $H_0^1([a, b])$ Inner Products, Norms, and IBP -/

section SpatialInnerProducts
/-- Real $L^2([a, b])$ inner product $\langle f, g\rangle = \int_a^b f(x) g(x)\,dx$. -/
@[expose] def realL2Inner (a b : ℝ) (f g : ℝ → ℝ) : ℝ := ∫ x in a..b, f x * g x
/-- Definitional unfolding of `realL2Inner`. -/
theorem realL2Inner_def (a b : ℝ) (f g : ℝ → ℝ) :
    realL2Inner a b f g = ∫ x in a..b, f x * g x := rfl
/-- Squared real $L^2([a, b])$ norm $\|f\|^2 = \langle f, f\rangle$. -/
@[expose] def realL2NormSq (a b : ℝ) (f : ℝ → ℝ) : ℝ := realL2Inner a b f f
/-- Definitional unfolding of `realL2NormSq`. -/
theorem realL2NormSq_def (a b : ℝ) (f : ℝ → ℝ) : realL2NormSq a b f = realL2Inner a b f f := rfl
/-- Complex $L^2([a, b])$ real-part inner product
$\langle \phi, \psi\rangle = \mathrm{Re}\bigl(\int_a^b \phi(x)\overline{\psi(x)}\,dx\bigr)$. -/
@[expose] def complexL2Inner (a b : ℝ) (φ ψ : ℝ → ℂ) : ℝ :=
  ∫ x in a..b, (φ x * starRingEnd ℂ (ψ x)).re
/-- Definitional unfolding of `complexL2Inner`. -/
theorem complexL2Inner_def (a b : ℝ) (φ ψ : ℝ → ℂ) :
    complexL2Inner a b φ ψ = ∫ x in a..b, (φ x * starRingEnd ℂ (ψ x)).re := rfl
/-- Squared complex $L^2([a, b])$ norm $\|\phi\|^2 = \langle \phi, \phi\rangle$. -/
@[expose] def complexL2NormSq (a b : ℝ) (φ : ℝ → ℂ) : ℝ := complexL2Inner a b φ φ
/-- Definitional unfolding of `complexL2NormSq`. -/
theorem complexL2NormSq_def (a b : ℝ) (φ : ℝ → ℂ) :
    complexL2NormSq a b φ = complexL2Inner a b φ φ := rfl
/-- Squared $H_0^1([a, b])$ seminorm/norm $\|f\|_1^2 = \int_a^b f_x(x)^2\,dx$. -/
@[expose] def realH01NormSq (a b : ℝ) (f_x : ℝ → ℝ) : ℝ := ∫ x in a..b, f_x x ^ 2
/-- Definitional unfolding of `realH01NormSq`. -/
theorem realH01NormSq_def (a b : ℝ) (f_x : ℝ → ℝ) :
    realH01NormSq a b f_x = ∫ x in a..b, f_x x ^ 2 := rfl
/-- Squared $H_0^1([a, b])$ seminorm/norm $\|\phi\|_1^2 = \int_a^b |\phi_x(x)|^2\,dx$. -/
@[expose] def complexH01NormSq (a b : ℝ) (φ_x : ℝ → ℂ) : ℝ :=
  ∫ x in a..b, Complex.normSq (φ_x x)
/-- Definitional unfolding of `complexH01NormSq`. -/
theorem complexH01NormSq_def (a b : ℝ) (φ_x : ℝ → ℂ) :
    complexH01NormSq a b φ_x = ∫ x in a..b, Complex.normSq (φ_x x) := rfl
/-- Symmetry of the real $L^2([a, b])$ inner product. -/
theorem realL2Inner_comm (a b : ℝ) (f g : ℝ → ℝ) : realL2Inner a b f g = realL2Inner a b g f := by
  simp only [realL2Inner_def, mul_comm]
/-- `realL2NormSq` written directly as the interval integral of `f x ^ 2`. -/
theorem realL2NormSq_eq_integral_sq (a b : ℝ) (f : ℝ → ℝ) :
    realL2NormSq a b f = ∫ x in a..b, f x ^ 2 := by
  simp only [realL2NormSq_def, realL2Inner_def, sq]
/-- `realH01NormSq` equals `realL2NormSq` of the spatial derivative. -/
theorem realH01NormSq_eq_realL2NormSq (a b : ℝ) (f_x : ℝ → ℝ) :
    realH01NormSq a b f_x = realL2NormSq a b f_x := by
  rw [realH01NormSq_def, realL2NormSq_eq_integral_sq]
/-- Equivalence between `complexL2Inner` and the real part of the complex interval integral. -/
theorem complexL2Inner_eq_re_intervalIntegral {a b : ℝ} {φ ψ : ℝ → ℂ}
    (h : IntervalIntegrable (fun x ↦ φ x * starRingEnd ℂ (ψ x)) MeasureTheory.volume a b) :
    complexL2Inner a b φ ψ = (∫ x in a..b, φ x * starRingEnd ℂ (ψ x)).re := by
  rw [complexL2Inner_def, ← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm h]
  rfl
/-- Decomposition of `complexL2NormSq` into real and imaginary $L^2([a, b])$ norms squared. -/
theorem complexL2NormSq_eq_realL2NormSq_add {a b : ℝ} {φ : ℝ → ℂ}
    (hre : IntervalIntegrable (fun x ↦ (φ x).re ^ 2) MeasureTheory.volume a b)
    (him : IntervalIntegrable (fun x ↦ (φ x).im ^ 2) MeasureTheory.volume a b) :
    complexL2NormSq a b φ =
      realL2NormSq a b (fun x ↦ (φ x).re) + realL2NormSq a b (fun x ↦ (φ x).im) := by
  rw [complexL2NormSq_def, complexL2Inner_def, realL2NormSq_eq_integral_sq,
    realL2NormSq_eq_integral_sq, ← integral_add hre him]
  exact integral_congr fun x _ ↦ by simp [Complex.mul_conj, Complex.normSq_apply, sq]
/-- Decomposition of `complexH01NormSq` into real and imaginary $H_0^1([a, b])$ norms squared. -/
theorem complexH01NormSq_eq_realH01NormSq_add {a b : ℝ} {φ_x : ℝ → ℂ}
    (hre : IntervalIntegrable (fun x ↦ (φ_x x).re ^ 2) MeasureTheory.volume a b)
    (him : IntervalIntegrable (fun x ↦ (φ_x x).im ^ 2) MeasureTheory.volume a b) :
    complexH01NormSq a b φ_x =
      realH01NormSq a b (fun x ↦ (φ_x x).re) + realH01NormSq a b (fun x ↦ (φ_x x).im) := by
  rw [complexH01NormSq_def, realH01NormSq_def, realH01NormSq_def, ← integral_add hre him]
  exact integral_congr fun x _ ↦ by simp only [Complex.normSq_apply, sq]
/-- Integration by parts on $[a, b]$ when boundary products vanish:
$\langle f, g_x\rangle = -\langle f_x, g\rangle$. -/
theorem realL2Inner_deriv_right_eq_neg_left {a b : ℝ} {f f_x g g_x : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f_x x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g_x x) x)
    (hfx : IntervalIntegrable f_x MeasureTheory.volume a b)
    (hgx : IntervalIntegrable g_x MeasureTheory.volume a b)
    (hba : f a * g a = 0) (hbb : f b * g b = 0) :
    realL2Inner a b f g_x = -realL2Inner a b f_x g := by
  rw [realL2Inner_def, realL2Inner_def, integral_mul_deriv_eq_deriv_mul hf hg hfx hgx, hbb, hba,
    sub_self, zero_sub]
/-- Symmetry of the second spatial derivative under the $L^2([a, b])$ inner product when both
functions satisfy homogeneous Dirichlet boundary conditions $f(a)=f(b)=0$ and $g(a)=g(b)=0$. -/
theorem realL2Inner_second_deriv_symm {a b : ℝ} {f f_x f_xx g g_x g_xx : ℝ → ℝ}
    (hf : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f_x x) x)
    (hfx : ∀ x ∈ Set.uIcc a b, HasDerivAt f_x (f_xx x) x)
    (hg : ∀ x ∈ Set.uIcc a b, HasDerivAt g (g_x x) x)
    (hgx : ∀ x ∈ Set.uIcc a b, HasDerivAt g_x (g_xx x) x)
    (hfx_int : IntervalIntegrable f_x MeasureTheory.volume a b)
    (hfxx_int : IntervalIntegrable f_xx MeasureTheory.volume a b)
    (hgx_int : IntervalIntegrable g_x MeasureTheory.volume a b)
    (hgxx_int : IntervalIntegrable g_xx MeasureTheory.volume a b)
    (hfa : f a = 0) (hfb : f b = 0) (hga : g a = 0) (hgb : g b = 0) :
    realL2Inner a b f g_xx = realL2Inner a b f_xx g := by
  rw [realL2Inner_deriv_right_eq_neg_left hf hgx hfx_int hgxx_int (by simp [hfa]) (by simp [hfb]),
    realL2Inner_comm a b f_x g_x, realL2Inner_comm a b f_xx g,
    realL2Inner_deriv_right_eq_neg_left hg hfx hgx_int hfxx_int (by simp [hga]) (by simp [hgb])]
/-- Skew-cancellation of third spatial derivatives $\langle q_x, p_{xxx}\rangle -
\langle p_x, q_{xxx}\rangle = 0$ when $p_{xx}(a)=p_{xx}(b)=0$ and $q_{xx}(a)=q_{xx}(b)=0$. -/
theorem realL2Inner_third_deriv_sub_eq_zero {a b : ℝ} {p_x p_xx p_xxx q_x q_xx q_xxx : ℝ → ℝ}
    (hpx : ∀ x ∈ Set.uIcc a b, HasDerivAt p_x (p_xx x) x)
    (hpxx : ∀ x ∈ Set.uIcc a b, HasDerivAt p_xx (p_xxx x) x)
    (hqx : ∀ x ∈ Set.uIcc a b, HasDerivAt q_x (q_xx x) x)
    (hqxx : ∀ x ∈ Set.uIcc a b, HasDerivAt q_xx (q_xxx x) x)
    (hpxx_int : IntervalIntegrable p_xx MeasureTheory.volume a b)
    (hpxxx_int : IntervalIntegrable p_xxx MeasureTheory.volume a b)
    (hqxx_int : IntervalIntegrable q_xx MeasureTheory.volume a b)
    (hqxxx_int : IntervalIntegrable q_xxx MeasureTheory.volume a b)
    (hpxxa : p_xx a = 0) (hpxxb : p_xx b = 0) (hqxxa : q_xx a = 0) (hqxxb : q_xx b = 0) :
    realL2Inner a b q_x p_xxx - realL2Inner a b p_x q_xxx = 0 := by
  rw [realL2Inner_deriv_right_eq_neg_left hqx hpxx hqxx_int hpxxx_int
      (by simp [hpxxa]) (by simp [hpxxb]),
    realL2Inner_deriv_right_eq_neg_left hpx hqxx hpxx_int hqxxx_int
      (by simp [hqxxa]) (by simp [hqxxb]),
    realL2Inner_comm a b q_xx p_xx, sub_self]
/-- Integration-by-parts identity $\int_a^b u(q p_{xx} - p q_{xx})\,dx =
\int_a^b u_x(p q_x - q p_x)\,dx$ when $u(a)=u(b)=0$. -/
theorem realL2Inner_wronskian_deriv_eq {a b : ℝ} {u u_x p p_x p_xx q q_x q_xx : ℝ → ℝ}
    (hu : ∀ x ∈ Set.uIcc a b, HasDerivAt u (u_x x) x)
    (hp : ∀ x ∈ Set.uIcc a b, HasDerivAt p (p_x x) x)
    (hpx : ∀ x ∈ Set.uIcc a b, HasDerivAt p_x (p_xx x) x)
    (hq : ∀ x ∈ Set.uIcc a b, HasDerivAt q (q_x x) x)
    (hqx : ∀ x ∈ Set.uIcc a b, HasDerivAt q_x (q_xx x) x)
    (hux_int : IntervalIntegrable u_x MeasureTheory.volume a b)
    (hw_int : IntervalIntegrable (fun x ↦ q x * p_xx x - p x * q_xx x) MeasureTheory.volume a b)
    (hua : u a = 0) (hub : u b = 0) :
    realL2Inner a b u (fun x ↦ q x * p_xx x - p x * q_xx x) =
      realL2Inner a b u_x (fun x ↦ p x * q_x x - q x * p_x x) := by
  have hw_deriv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun y ↦ q y * p_x y - p y * q_x y) (q x * p_xx x - p x * q_xx x) x :=
    fun x hx ↦ by
      convert (hq x hx).mul (hpx x hx) |>.sub ((hp x hx).mul (hqx x hx)) using 1; ring
  rw [realL2Inner_deriv_right_eq_neg_left hu hw_deriv hux_int hw_int
      (by simp [hua]) (by simp [hub]),
    realL2Inner_def, realL2Inner_def, ← intervalIntegral.integral_neg]
  exact integral_congr fun x _ ↦ by ring
end SpatialInnerProducts

/-! ### 2. Continuous Charge and Energy -/

section ChargeAndEnergy
/-- Continuous charge $\|\varphi\|^2 = \|p\|^2 + \|q\|^2$ on $[a, b]$. -/
@[expose] def contCharge (a b : ℝ) (φ : ℝ → ℂ) : ℝ := complexL2NormSq a b φ
/-- Definitional unfolding of `contCharge`. -/
theorem contCharge_def (a b : ℝ) (φ : ℝ → ℂ) : contCharge a b φ = complexL2NormSq a b φ := rfl
/-- Expansion of `contCharge` into real and imaginary $L^2([a, b])$ norms squared. -/
theorem contCharge_eq_realL2NormSq_add {a b : ℝ} {φ : ℝ → ℂ}
    (hre : IntervalIntegrable (fun x ↦ (φ x).re ^ 2) MeasureTheory.volume a b)
    (him : IntervalIntegrable (fun x ↦ (φ x).im ^ 2) MeasureTheory.volume a b) :
    contCharge a b φ =
      realL2NormSq a b (fun x ↦ (φ x).re) + realL2NormSq a b (fun x ↦ (φ x).im) :=
  complexL2NormSq_eq_realL2NormSq_add hre him
/-- Continuous energy functional
$\mathbf{H}(\varphi, u, v) = 2\langle u, |\varphi|^2\rangle -
(\|u\|^2 + 4\|v\|^2 + \|u\|_1^2 + 2\|\varphi\|_1^2)$ on $[a, b]$. -/
@[expose] def contEnergy (a b : ℝ) (φ φ_x : ℝ → ℂ) (u u_x v : ℝ → ℝ) : ℝ :=
  2 * realL2Inner a b u (fun x ↦ Complex.normSq (φ x)) -
    (realL2NormSq a b u + 4 * realL2NormSq a b v +
      realH01NormSq a b u_x + 2 * complexH01NormSq a b φ_x)
/-- Definitional unfolding of `contEnergy`. -/
theorem contEnergy_def (a b : ℝ) (φ φ_x : ℝ → ℂ) (u u_x v : ℝ → ℝ) :
    contEnergy a b φ φ_x u u_x v =
      2 * realL2Inner a b u (fun x ↦ Complex.normSq (φ x)) -
        (realL2NormSq a b u + 4 * realL2NormSq a b v +
          realH01NormSq a b u_x + 2 * complexH01NormSq a b φ_x) := rfl
/-- Real-part expansion of `contEnergy` in terms of $p = \mathrm{Re}\varphi$ and
$q = \mathrm{Im}\varphi$. -/
theorem contEnergy_real_form {a b : ℝ} {φ φ_x : ℝ → ℂ} {u u_x v : ℝ → ℝ}
    (hpx : IntervalIntegrable (fun x ↦ (φ_x x).re ^ 2) MeasureTheory.volume a b)
    (hqx : IntervalIntegrable (fun x ↦ (φ_x x).im ^ 2) MeasureTheory.volume a b) :
    contEnergy a b φ φ_x u u_x v =
      2 * realL2Inner a b u (fun x ↦ (φ x).re ^ 2 + (φ x).im ^ 2) -
        (realL2NormSq a b u + 4 * realL2NormSq a b v + realH01NormSq a b u_x +
          2 * (realH01NormSq a b (fun x ↦ (φ_x x).re) +
            realH01NormSq a b (fun x ↦ (φ_x x).im))) := by
  rw [contEnergy_def, complexH01NormSq_eq_realH01NormSq_add hpx hqx]
  congr 2; rw [realL2Inner_def, realL2Inner_def]
  exact integral_congr fun x _ ↦ by simp only [Complex.normSq_apply, sq]
end ChargeAndEnergy

/-! ### 3. Complex and Real Stochastic KGS Systems and Their Equivalence -/

section StochKGSSystem
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
/-- Diffusion coefficient vector on `Fin 3` for $dq$: $-C_1 \eta_1(x)\,dB_0(t)$. -/
def skgsDiffQ (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 0 => fun _ _ ↦ -C₁ * η₁ x | _ => fun _ _ ↦ 0
@[simp] theorem skgsDiffQ_apply_zero (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffQ C₁ η₁ x 0 t ω = -C₁ * η₁ x := by unfold skgsDiffQ; rfl
@[simp] theorem skgsDiffQ_apply_one (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffQ C₁ η₁ x 1 t ω = 0 := by unfold skgsDiffQ; rfl
@[simp] theorem skgsDiffQ_apply_two (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffQ C₁ η₁ x 2 t ω = 0 := by unfold skgsDiffQ; rfl
/-- Diffusion coefficient vector on `Fin 3` for $dp$: $C_1 \eta_1(x)\,dB_1(t)$. -/
def skgsDiffP (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 1 => fun _ _ ↦ C₁ * η₁ x | _ => fun _ _ ↦ 0
@[simp] theorem skgsDiffP_apply_zero (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffP C₁ η₁ x 0 t ω = 0 := by unfold skgsDiffP; rfl
@[simp] theorem skgsDiffP_apply_one (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffP C₁ η₁ x 1 t ω = C₁ * η₁ x := by unfold skgsDiffP; rfl
@[simp] theorem skgsDiffP_apply_two (C₁ : ℝ) (η₁ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffP C₁ η₁ x 2 t ω = 0 := by unfold skgsDiffP; rfl
/-- Diffusion coefficient vector on `Fin 3` for $dv$: $\frac{1}{2} C_2 \eta_2(x)\,dB_2(t)$. -/
def skgsDiffV (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 2 => fun _ _ ↦ (1 / 2 : ℝ) * C₂ * η₂ x | _ => fun _ _ ↦ 0
@[simp] theorem skgsDiffV_apply_zero (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffV C₂ η₂ x 0 t ω = 0 := by unfold skgsDiffV; rfl
@[simp] theorem skgsDiffV_apply_one (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffV C₂ η₂ x 1 t ω = 0 := by unfold skgsDiffV; rfl
@[simp] theorem skgsDiffV_apply_two (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffV C₂ η₂ x 2 t ω = (1 / 2 : ℝ) * C₂ * η₂ x := by unfold skgsDiffV; rfl
/-- Diffusion coefficient vector on `Fin 3` for $du_t$: $C_2 \eta_2(x)\,dB_2(t)$. -/
def skgsDiffUT (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 2 => fun _ _ ↦ C₂ * η₂ x | _ => fun _ _ ↦ 0
@[simp] theorem skgsDiffUT_apply_zero (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffUT C₂ η₂ x 0 t ω = 0 := by unfold skgsDiffUT; rfl
@[simp] theorem skgsDiffUT_apply_one (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffUT C₂ η₂ x 1 t ω = 0 := by unfold skgsDiffUT; rfl
@[simp] theorem skgsDiffUT_apply_two (C₂ : ℝ) (η₂ : ℝ → ℝ) (x : ℝ) (t : ℝ≥0) (ω : Ω) :
    skgsDiffUT C₂ η₂ x 2 t ω = C₂ * η₂ x := by unfold skgsDiffUT; rfl
/-- Zero diffusion coefficient vector on `Fin 3` for $du$. -/
def skgsDiffU : Fin 3 → ℝ≥0 → Ω → ℝ := fun _ _ _ ↦ 0
@[simp] theorem skgsDiffU_apply (j : Fin 3) (t : ℝ≥0) (ω : Ω) :
    skgsDiffU j t ω = 0 := by unfold skgsDiffU; rfl
/-- Real-form stochastic Klein--Gordon--Schrödinger system with additive noise and homogeneous
Dirichlet boundary conditions on $[a, b]$. -/
@[expose] def IsStochKGSRealSol (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P)
    (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (p q p_xx q_xx u v u_xx : ℝ≥0 → Ω → ℝ → ℝ) (p₀ q₀ u₀ v₀ : Ω → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.uIcc a b,
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ q t ω x) (fun ω ↦ q₀ ω x)
      (fun t ω ↦ p_xx t ω x + u t ω x * p t ω x) (skgsDiffQ C₁ η₁ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ p t ω x) (fun ω ↦ p₀ ω x)
      (fun t ω ↦ -(q_xx t ω x + u t ω x * q t ω x)) (skgsDiffP C₁ η₁ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ v t ω x) (fun ω ↦ v₀ ω x)
      (fun t ω ↦ (1 / 2 : ℝ) * (u_xx t ω x - u t ω x + p t ω x ^ 2 + q t ω x ^ 2))
      (skgsDiffV C₂ η₂ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ u t ω x) (fun ω ↦ u₀ ω x)
      (fun t ω ↦ 2 * v t ω x) skgsDiffU) ∧
  (∀ t ω, p t ω a = 0 ∧ p t ω b = 0 ∧ q t ω a = 0 ∧ q t ω b = 0 ∧ u t ω a = 0 ∧ u t ω b = 0) ∧
  (η₁ a = 0 ∧ η₁ b = 0)
/-- Definitional unfolding of `IsStochKGSRealSol`. -/
theorem isStochKGSRealSol_def (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P)
    (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (p q p_xx q_xx u v u_xx : ℝ≥0 → Ω → ℝ → ℝ) (p₀ q₀ u₀ v₀ : Ω → ℝ → ℝ) :
    IsStochKGSRealSol ℱ B P hB a b C₁ C₂ η₁ η₂ p q p_xx q_xx u v u_xx p₀ q₀ u₀ v₀ =
      ((∀ x ∈ Set.uIcc a b,
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ q t ω x) (fun ω ↦ q₀ ω x)
          (fun t ω ↦ p_xx t ω x + u t ω x * p t ω x) (skgsDiffQ C₁ η₁ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ p t ω x) (fun ω ↦ p₀ ω x)
          (fun t ω ↦ -(q_xx t ω x + u t ω x * q t ω x)) (skgsDiffP C₁ η₁ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ v t ω x) (fun ω ↦ v₀ ω x)
          (fun t ω ↦ (1 / 2 : ℝ) * (u_xx t ω x - u t ω x + p t ω x ^ 2 + q t ω x ^ 2))
          (skgsDiffV C₂ η₂ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ u t ω x) (fun ω ↦ u₀ ω x)
          (fun t ω ↦ 2 * v t ω x) skgsDiffU) ∧
      (∀ t ω, p t ω a = 0 ∧ p t ω b = 0 ∧ q t ω a = 0 ∧ q t ω b = 0 ∧ u t ω a = 0 ∧ u t ω b = 0) ∧
      (η₁ a = 0 ∧ η₁ b = 0)) := rfl
/-- Complex-form stochastic Klein--Gordon--Schrödinger system with additive noise and homogeneous
Dirichlet boundary conditions on $[a, b]$. -/
@[expose] def IsStochKGSComplexSol (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P)
    (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ) (φ φ_xx : ℝ≥0 → Ω → ℝ → ℂ) (u u_t u_xx : ℝ≥0 → Ω → ℝ → ℝ)
    (φ₀ : Ω → ℝ → ℂ) (u₀ μ₀ : Ω → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.uIcc a b,
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).re) (fun ω ↦ (φ₀ ω x).re)
      (fun t ω ↦ (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).re)
      (skgsDiffP C₁ η₁ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).im) (fun ω ↦ (φ₀ ω x).im)
      (fun t ω ↦ (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).im)
      (skgsDiffQ C₁ η₁ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ u_t t ω x) (fun ω ↦ μ₀ ω x)
      (fun t ω ↦ u_xx t ω x - u t ω x + Complex.normSq (φ t ω x))
      (skgsDiffUT C₂ η₂ x) ∧
    IsMultiItoProcess ℱ B P hB (fun t ω ↦ u t ω x) (fun ω ↦ u₀ ω x)
      (fun t ω ↦ u_t t ω x) skgsDiffU) ∧
  (∀ t ω, φ t ω a = 0 ∧ φ t ω b = 0 ∧ u t ω a = 0 ∧ u t ω b = 0) ∧
  (η₁ a = 0 ∧ η₁ b = 0)
/-- Definitional unfolding of `IsStochKGSComplexSol`. -/
theorem isStochKGSComplexSol_def (ℱ : Filtration ℝ≥0 mΩ) (B : Fin 3 → ℝ≥0 → Ω → ℝ)
    (P : Measure Ω) (hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P)
    (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ) (φ φ_xx : ℝ≥0 → Ω → ℝ → ℂ) (u u_t u_xx : ℝ≥0 → Ω → ℝ → ℝ)
    (φ₀ : Ω → ℝ → ℂ) (u₀ μ₀ : Ω → ℝ → ℝ) :
    IsStochKGSComplexSol ℱ B P hB a b C₁ C₂ η₁ η₂ φ φ_xx u u_t u_xx φ₀ u₀ μ₀ =
      ((∀ x ∈ Set.uIcc a b,
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).re) (fun ω ↦ (φ₀ ω x).re)
          (fun t ω ↦ (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).re)
          (skgsDiffP C₁ η₁ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).im) (fun ω ↦ (φ₀ ω x).im)
          (fun t ω ↦ (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).im)
          (skgsDiffQ C₁ η₁ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ u_t t ω x) (fun ω ↦ μ₀ ω x)
          (fun t ω ↦ u_xx t ω x - u t ω x + Complex.normSq (φ t ω x))
          (skgsDiffUT C₂ η₂ x) ∧
        IsMultiItoProcess ℱ B P hB (fun t ω ↦ u t ω x) (fun ω ↦ u₀ ω x)
          (fun t ω ↦ u_t t ω x) skgsDiffU) ∧
      (∀ t ω, φ t ω a = 0 ∧ φ t ω b = 0 ∧ u t ω a = 0 ∧ u t ω b = 0) ∧
      (η₁ a = 0 ∧ η₁ b = 0)) := rfl

private lemma isMultiItoProcess_congr_eq {ι : Type*} [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    {X X' : ℝ≥0 → Ω → ℝ} {X₀ X₀' : Ω → ℝ} {a a' : ℝ≥0 → Ω → ℝ} {b b' : ι → ℝ≥0 → Ω → ℝ}
    (hX : X = X') (hX₀ : X₀ = X₀') (ha : a = a') (hb : b = b') :
    IsMultiItoProcess ℱ W P hW X X₀ a b = IsMultiItoProcess ℱ W P hW X' X₀' a' b' := by
  subst hX hX₀ ha hb; rfl

private lemma isMultiItoProcess_const_mul {ι : Type*} [Fintype ι]
    {ℱ : Filtration ℝ≥0 mΩ} {W : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hW : ∀ j : ι, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {X : ℝ≥0 → Ω → ℝ} {X₀ : Ω → ℝ} {a : ℝ≥0 → Ω → ℝ} {b : ι → ℝ≥0 → Ω → ℝ}
    (hX : IsMultiItoProcess ℱ W P hW X X₀ a b) (c : ℝ) :
    IsMultiItoProcess ℱ W P hW (fun t ω ↦ c * X t ω) (fun ω ↦ c * X₀ ω)
      (fun t ω ↦ c * a t ω) (fun j t ω ↦ c * b j t ω) := by
  rw [isMultiItoProcess_iff]
  refine ⟨hX.stronglyMeasurable_init.const_mul c, hX.memLp_init.const_mul c,
    hX.isStronglyPredictable_X.const_mul c,
    hX.ae_continuous_X.mono fun ω hω ↦ continuous_const.mul hω,
    fun t ↦ (hX.memLp_X t).const_mul c, hX.brownianIntegrable_drift.const_mul c,
    fun j ↦ (hX.brownianIntegrable_diff j).const_mul c, fun t ↦ ?_⟩
  have hito : ∀ᵐ ω ∂P, ∀ j : ι,
      (hW j).itoIntegral (fun s ω' ↦ c * b j s ω') t ω = c * (hW j).itoIntegral (b j) t ω :=
    ae_all_iff.mpr fun j ↦
      ((hW j).itoIntegral_const_mul_indist (hW_cont j)
        (hX.brownianIntegrable_diff j) c).ae_eq_eval t
  filter_upwards [hX.ae_eq t, hito] with ω hx hito_ω
  rw [hx, MeasureTheory.integral_const_mul]; simp_rw [hito_ω, ← Finset.mul_sum]; ring

/-- Equivalence between the complex stochastic KGS equation (`IsStochKGSComplexSol`) and the
real-form system (`IsStochKGSRealSol`) under $p = \mathrm{Re}\varphi$,
$q = \mathrm{Im}\varphi$, and $v = \frac{1}{2} u_t$. -/
theorem isStochKGSComplexSol_iff_real
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (a b C₁ C₂ : ℝ) (η₁ η₂ : ℝ → ℝ)
    (φ φ_xx : ℝ≥0 → Ω → ℝ → ℂ) (u u_t u_xx : ℝ≥0 → Ω → ℝ → ℝ)
    (φ₀ : Ω → ℝ → ℂ) (u₀ μ₀ : Ω → ℝ → ℝ) :
    IsStochKGSComplexSol ℱ B P hB a b C₁ C₂ η₁ η₂ φ φ_xx u u_t u_xx φ₀ u₀ μ₀ ↔
      IsStochKGSRealSol ℱ B P hB a b C₁ C₂ η₁ η₂
        (fun t ω x ↦ (φ t ω x).re) (fun t ω x ↦ (φ t ω x).im)
        (fun t ω x ↦ (φ_xx t ω x).re) (fun t ω x ↦ (φ_xx t ω x).im)
        u (fun t ω x ↦ (1 / 2 : ℝ) * u_t t ω x) u_xx
        (fun ω x ↦ (φ₀ ω x).re) (fun ω x ↦ (φ₀ ω x).im) u₀
        (fun ω x ↦ (1 / 2 : ℝ) * μ₀ ω x) := by
  have hre (t : ℝ≥0) (ω : Ω) (x : ℝ) :
      (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).re =
        -((φ_xx t ω x).im + u t ω x * (φ t ω x).im) := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have him (t : ℝ≥0) (ω : Ω) (x : ℝ) :
      (Complex.I * (φ_xx t ω x + φ t ω x * (u t ω x : ℂ))).im =
        (φ_xx t ω x).re + u t ω x * (φ t ω x).re := by
    simp [Complex.mul_re, Complex.mul_im]; ring
  have hdiff_half (x : ℝ) : (fun j t ω ↦ (1 / 2 : ℝ) * skgsDiffUT (Ω := Ω) C₂ η₂ x j t ω) =
      skgsDiffV (Ω := Ω) C₂ η₂ x := by
    ext j t ω; fin_cases j <;> simp [skgsDiffUT, skgsDiffV]; ring
  have hdiff_two (x : ℝ) : (fun j t ω ↦ (2 : ℝ) * skgsDiffV (Ω := Ω) C₂ η₂ x j t ω) =
      skgsDiffUT (Ω := Ω) C₂ η₂ x := by
    ext j t ω; fin_cases j <;> simp [skgsDiffUT, skgsDiffV]; ring
  simp only [isStochKGSComplexSol_def, isStochKGSRealSol_def, hre, him, Complex.ext_iff,
    Complex.zero_re, Complex.zero_im]
  refine ⟨fun ⟨hpde, hbc, hη⟩ ↦ ⟨fun x hx ↦ ?_, fun t ω ↦ ?_, hη⟩,
    fun ⟨hpde, hbc, hη⟩ ↦ ⟨fun x hx ↦ ?_, fun t ω ↦ ?_, hη⟩⟩
  · obtain ⟨hp, hq, hut, hu⟩ := hpde x hx; refine ⟨hq, hp, ?_, ?_⟩
    · have hh := isMultiItoProcess_const_mul hB_cont hut (1 / 2 : ℝ); rw [hdiff_half] at hh
      exact (isMultiItoProcess_congr_eq rfl rfl
        (by ext t ω; simp [Complex.normSq_apply, sq]; ring) rfl).mp hh
    · exact (isMultiItoProcess_congr_eq rfl rfl (by ext t ω; ring) rfl).mp hu
  · obtain ⟨hφa, hφb, hua, hub⟩ := hbc t ω; exact ⟨hφa.1, hφb.1, hφa.2, hφb.2, hua, hub⟩
  · obtain ⟨hq, hp, hv, hu⟩ := hpde x hx; refine ⟨hp, hq, ?_, ?_⟩
    · have ht := isMultiItoProcess_const_mul hB_cont hv (2 : ℝ); rw [hdiff_two] at ht
      exact (isMultiItoProcess_congr_eq (by ext t ω; ring) (by ext ω; ring)
        (by ext t ω; simp [Complex.normSq_apply, sq]; ring) rfl).mp ht
    · exact (isMultiItoProcess_congr_eq rfl rfl (by ext t ω; ring) rfl).mp hu
  · obtain ⟨hpa, hpb, hqa, hqb, hua, hub⟩ := hbc t ω; exact ⟨⟨hpa, hqa⟩, ⟨hpb, hqb⟩, hua, hub⟩
end StochKGSSystem

/-! ### 4. Averaged Charge and Energy Evolution Laws (Lemmas 2.1 and 2.2) -/

section EvolutionLaws
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma ioc_subset_uIcc_self (a b : ℝ) : Set.Ioc a b ⊆ Set.uIcc a b :=
  fun _ hx ↦ ⟨(min_le_left a b).trans hx.1.le, hx.2.trans (le_max_right a b)⟩
private lemma ioc_subset_uIcc_swap (a b : ℝ) : Set.Ioc b a ⊆ Set.uIcc a b :=
  fun _ hx ↦ ⟨(min_le_right a b).trans hx.1.le, hx.2.trans (le_max_left a b)⟩
private lemma integrableOn_uIcc_intervalIntegrable {a b : ℝ} {f : ℝ → ℝ}
    (hf : Integrable f (MeasureTheory.volume.restrict (Set.uIcc a b))) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  ⟨IntegrableOn.mono_set hf (ioc_subset_uIcc_self a b),
    IntegrableOn.mono_set hf (ioc_subset_uIcc_swap a b)⟩
private lemma intervalIntegral_integral_swap_measure {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SigmaFinite μ] {a b : ℝ} {f : ℝ → α → ℝ}
    (hf : Integrable (Function.uncurry f)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod μ)) :
    ∫ x in a..b, (∫ y, f x y ∂μ) = ∫ y, (∫ x in a..b, f x y) ∂μ := by
  have h1 := hf.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (ioc_subset_uIcc_self a b) le_rfl) le_rfl)
  have h2 := hf.mono_measure (Measure.prod_mono
    (Measure.restrict_mono (ioc_subset_uIcc_swap a b) le_rfl) le_rfl)
  simp only [intervalIntegral]
  rw [MeasureTheory.integral_integral_swap h1, MeasureTheory.integral_integral_swap h2]
  exact (MeasureTheory.integral_sub h1.integral_prod_right h2.integral_prod_right).symm
private lemma integrable_sq_of_memLp {X : Ω → ℝ} {P : Measure Ω} (h : MemLp X 2 P) :
    Integrable (fun ω ↦ X ω ^ 2) P := by simpa only [sq] using h.integrable_sq
private lemma continuousOn_of_hasDerivAt {a b : ℝ} {f f' : ℝ → ℝ}
    (h : ∀ x ∈ Set.uIcc a b, HasDerivAt f (f' x) x) : ContinuousOn f (Set.uIcc a b) :=
  fun x hx ↦ (h x hx).continuousAt.continuousWithinAt

/-- **Lemma 2.1 (Averaged charge evolution law, real form)**:
for a solution of \eqref{SKGS} on $[a, b]$ with homogeneous Dirichlet boundary conditions,
$\mathbb{E}[\|p(t)\|^2 + \|q(t)\|^2] =
\mathbb{E}[\|p_0\|^2 + \|q_0\|^2] + 2 C_1^2 \|\eta_1\|^2 t$. -/
theorem avg_charge_evolution_cont
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) {a b C₁ C₂ : ℝ} {η₁ η₂ : ℝ → ℝ}
    {p q p_x p_xx q_x q_xx u v u_xx : ℝ≥0 → Ω → ℝ → ℝ} {p₀ q₀ u₀ v₀ : Ω → ℝ → ℝ}
    (hsol : IsStochKGSRealSol ℱ B P hB a b C₁ C₂ η₁ η₂ p q p_xx q_xx u v u_xx p₀ q₀ u₀ v₀)
    (hp_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (p s ω) (p_x s ω x) x)
    (hpx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (p_x s ω) (p_xx s ω x) x)
    (hq_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (q s ω) (q_x s ω x) x)
    (hqx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (q_x s ω) (q_xx s ω x) x)
    (hpx_int : ∀ s ω, IntervalIntegrable (p_x s ω) MeasureTheory.volume a b)
    (hpxx_int : ∀ s ω, IntervalIntegrable (p_xx s ω) MeasureTheory.volume a b)
    (hqx_int : ∀ s ω, IntervalIntegrable (q_x s ω) MeasureTheory.volume a b)
    (hqxx_int : ∀ s ω, IntervalIntegrable (q_xx s ω) MeasureTheory.volume a b)
    (hη₁_int : IntervalIntegrable (fun x ↦ η₁ x ^ 2) MeasureTheory.volume a b) (t : ℝ≥0)
    (hp_sq_t : Integrable (fun z : ℝ × Ω ↦ p t z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hq_sq_t : Integrable (fun z : ℝ × Ω ↦ q t z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hp_sq_0 : Integrable (fun z : ℝ × Ω ↦ p₀ z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hq_sq_0 : Integrable (fun z : ℝ × Ω ↦ q₀ z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hdrift_prod : Integrable (fun z : ℝ × (ℝ≥0 × Ω) ↦
        2 * (q z.2.1 z.2.2 z.1 * p_xx z.2.1 z.2.2 z.1 -
          p z.2.1 z.2.2 z.1 * q_xx z.2.1 z.2.2 z.1) + 2 * C₁ ^ 2 * η₁ z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod ((timeMeasure t).prod P))) :
    ∫ ω, (realL2NormSq a b (p t ω) + realL2NormSq a b (q t ω)) ∂P =
      (∫ ω, (realL2NormSq a b (p₀ ω) + realL2NormSq a b (q₀ ω)) ∂P) +
        2 * C₁ ^ 2 * realL2NormSq a b η₁ * (t : ℝ) := by
  obtain ⟨hpde, hbc, _⟩ := hsol; let μ := (timeMeasure t).prod P
  have hpt_x : ∀ x ∈ Set.uIcc a b,
      (∫ ω, (p t ω x ^ 2 + q t ω x ^ 2) ∂P) - (∫ ω, (p₀ ω x ^ 2 + q₀ ω x ^ 2) ∂P) =
        ∫ r, (2 * (q r.1 r.2 x * p_xx r.1 r.2 x - p r.1 r.2 x * q_xx r.1 r.2 x) +
          2 * C₁ ^ 2 * η₁ x ^ 2) ∂μ := by
    intro x hx; obtain ⟨hq, hp, _, _⟩ := hpde x hx
    have hP2 := hp.integral_mul_sub_eq hB_cont hB_orth hp t
    have hQ2 := hq.integral_mul_sub_eq hB_cont hB_orth hq t
    rw [integral_add (integrable_sq_of_memLp (hp.memLp_X t))
      (integrable_sq_of_memLp (hq.memLp_X t)),
      integral_add (integrable_sq_of_memLp hp.memLp_init) (integrable_sq_of_memLp hq.memLp_init)]
    simp only [sq] at hP2 hQ2 ⊢
    rw [show (∫ ω, p t ω x * p t ω x ∂P) + (∫ ω, q t ω x * q t ω x ∂P) -
        ((∫ ω, p₀ ω x * p₀ ω x ∂P) + (∫ ω, q₀ ω x * q₀ ω x ∂P)) =
      ((∫ ω, p t ω x * p t ω x ∂P) - (∫ ω, p₀ ω x * p₀ ω x ∂P)) +
        ((∫ ω, q t ω x * q t ω x ∂P) - (∫ ω, q₀ ω x * q₀ ω x ∂P)) by ring, hP2, hQ2,
      ← integral_add (hp.integrable_ibp_integrand hB_cont hp t)
        (hq.integrable_ibp_integrand hB_cont hq t)]
    exact integral_congr_ae (.of_forall fun r ↦ by
      simp only [Fin.sum_univ_three, skgsDiffP, skgsDiffQ]; ring)
  have hsq_t : Integrable (fun z : ℝ × Ω ↦ p t z.2 z.1 ^ 2 + q t z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P) := hp_sq_t.add hq_sq_t
  have hsq_0 : Integrable (fun z : ℝ × Ω ↦ p₀ z.2 z.1 ^ 2 + q₀ z.2 z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P) := hp_sq_0.add hq_sq_0
  have hspatial_eq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hpt_x
  rw [intervalIntegral.integral_sub
      (integrableOn_uIcc_intervalIntegrable hsq_t.integral_prod_left)
      (integrableOn_uIcc_intervalIntegrable hsq_0.integral_prod_left),
    intervalIntegral_integral_swap_measure hsq_t, intervalIntegral_integral_swap_measure hsq_0,
    intervalIntegral_integral_swap_measure hdrift_prod] at hspatial_eq
  have hmerge {f g : Ω → ℝ → ℝ}
      (hf : Integrable (fun z : ℝ × Ω ↦ f z.2 z.1 ^ 2)
        ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
      (hg : Integrable (fun z : ℝ × Ω ↦ g z.2 z.1 ^ 2)
        ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P)) :
      (∫ ω, (∫ x in a..b, (f ω x ^ 2 + g ω x ^ 2)) ∂P) =
        ∫ ω, (realL2NormSq a b (f ω) + realL2NormSq a b (g ω)) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hf.prod_left_ae, hg.prod_left_ae] with ω hfω hgω
    rw [realL2NormSq_eq_integral_sq, realL2NormSq_eq_integral_sq, ← integral_add
      (integrableOn_uIcc_intervalIntegrable hfω) (integrableOn_uIcc_intervalIntegrable hgω)]
  have hrhs : (∫ r, (∫ x in a..b, (2 * (q r.1 r.2 x * p_xx r.1 r.2 x -
      p r.1 r.2 x * q_xx r.1 r.2 x) + 2 * C₁ ^ 2 * η₁ x ^ 2)) ∂μ) =
      2 * C₁ ^ 2 * realL2NormSq a b η₁ * (t : ℝ) := by
    have hibp (s : ℝ≥0) (ω : Ω) :
        (∫ x in a..b, (2 * (q s ω x * p_xx s ω x - p s ω x * q_xx s ω x) +
          2 * C₁ ^ 2 * η₁ x ^ 2)) = 2 * C₁ ^ 2 * realL2NormSq a b η₁ := by
      obtain ⟨hpa, hpb, hqa, hqb, _, _⟩ := hbc s ω
      have hsymm := realL2Inner_second_deriv_symm (hp_deriv s ω) (hpx_deriv s ω)
        (hq_deriv s ω) (hqx_deriv s ω) (hpx_int s ω) (hpxx_int s ω)
        (hqx_int s ω) (hqxx_int s ω) hpa hpb hqa hqb
      have hw1 := (hpxx_int s ω).continuousOn_mul (continuousOn_of_hasDerivAt (hq_deriv s ω))
      have hw2 := (hqxx_int s ω).continuousOn_mul (continuousOn_of_hasDerivAt (hp_deriv s ω))
      rw [intervalIntegral.integral_add ((hw1.sub hw2).const_mul 2)
          (hη₁_int.const_mul (2 * C₁ ^ 2)), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub hw1 hw2, ← realL2Inner_def, ← realL2Inner_def, hsymm,
        realL2Inner_comm a b (p_xx s ω) (q s ω), sub_self, mul_zero, zero_add,
        intervalIntegral.integral_const_mul, realL2NormSq_eq_integral_sq]
    have huniv : μ Set.univ = (t : ℝ≥0∞) := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
    simp_rw [hibp]; rw [MeasureTheory.integral_const, smul_eq_mul, Measure.real, huniv,
      ENNReal.coe_toReal, mul_comm]
  rw [hmerge hp_sq_t hq_sq_t, hmerge hp_sq_0 hq_sq_0] at hspatial_eq; linarith

/-- **Lemma 2.1 (Averaged charge evolution law, complex form)**:
$\mathbb{E}[\|\varphi(t)\|^2] = \mathbb{E}[\|\varphi_0\|^2] + 2 C_1^2 \|\eta_1\|^2 t$. -/
theorem avg_charge_evolution_cont_complex
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) {a b C₁ C₂ : ℝ} {η₁ η₂ : ℝ → ℝ}
    {φ φ_x φ_xx : ℝ≥0 → Ω → ℝ → ℂ} {u u_t u_xx : ℝ≥0 → Ω → ℝ → ℝ}
    {φ₀ : Ω → ℝ → ℂ} {u₀ μ₀ : Ω → ℝ → ℝ}
    (hsol : IsStochKGSComplexSol ℱ B P hB a b C₁ C₂ η₁ η₂ φ φ_xx u u_t u_xx φ₀ u₀ μ₀)
    (hp_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ s ω y).re) (φ_x s ω x).re x)
    (hpx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ_x s ω y).re) (φ_xx s ω x).re x)
    (hq_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ s ω y).im) (φ_x s ω x).im x)
    (hqx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ_x s ω y).im) (φ_xx s ω x).im x)
    (hpx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_x s ω x).re) MeasureTheory.volume a b)
    (hpxx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_xx s ω x).re) MeasureTheory.volume a b)
    (hqx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_x s ω x).im) MeasureTheory.volume a b)
    (hqxx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_xx s ω x).im) MeasureTheory.volume a b)
    (hη₁_int : IntervalIntegrable (fun x ↦ η₁ x ^ 2) MeasureTheory.volume a b) (t : ℝ≥0)
    (hp_sq_t : Integrable (fun z : ℝ × Ω ↦ (φ t z.2 z.1).re ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hq_sq_t : Integrable (fun z : ℝ × Ω ↦ (φ t z.2 z.1).im ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hp_sq_0 : Integrable (fun z : ℝ × Ω ↦ (φ₀ z.2 z.1).re ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hq_sq_0 : Integrable (fun z : ℝ × Ω ↦ (φ₀ z.2 z.1).im ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hdrift_prod : Integrable (fun z : ℝ × (ℝ≥0 × Ω) ↦
        2 * ((φ z.2.1 z.2.2 z.1).im * (φ_xx z.2.1 z.2.2 z.1).re -
          (φ z.2.1 z.2.2 z.1).re * (φ_xx z.2.1 z.2.2 z.1).im) + 2 * C₁ ^ 2 * η₁ z.1 ^ 2)
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod ((timeMeasure t).prod P))) :
    ∫ ω, contCharge a b (φ t ω) ∂P =
      (∫ ω, contCharge a b (φ₀ ω) ∂P) + 2 * C₁ ^ 2 * realL2NormSq a b η₁ * (t : ℝ) := by
  have hev := avg_charge_evolution_cont hB_cont hB_orth
    ((isStochKGSComplexSol_iff_real hB_cont a b C₁ C₂ η₁ η₂
      φ φ_xx u u_t u_xx φ₀ u₀ μ₀).mp hsol)
    hp_deriv hpx_deriv hq_deriv hqx_deriv hpx_int hpxx_int hqx_int hqxx_int
    hη₁_int t hp_sq_t hq_sq_t hp_sq_0 hq_sq_0 hdrift_prod
  have hch {ψ : Ω → ℝ → ℂ}
      (hre : Integrable (fun z : ℝ × Ω ↦ (ψ z.2 z.1).re ^ 2)
        ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
      (him : Integrable (fun z : ℝ × Ω ↦ (ψ z.2 z.1).im ^ 2)
        ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P)) :
      (fun ω ↦ contCharge a b (ψ ω)) =ᵐ[P] fun ω ↦
        realL2NormSq a b (fun x ↦ (ψ ω x).re) + realL2NormSq a b (fun x ↦ (ψ ω x).im) := by
    filter_upwards [hre.prod_left_ae, him.prod_left_ae] with ω hpω hqω
    exact contCharge_eq_realL2NormSq_add
      (integrableOn_uIcc_intervalIntegrable hpω) (integrableOn_uIcc_intervalIntegrable hqω)
  rw [integral_congr_ae (hch hp_sq_t hq_sq_t), integral_congr_ae (hch hp_sq_0 hq_sq_0)]; exact hev

/-- Diffusion coefficient vector on `Fin 3` for $dp_x$: $C_1 (\eta_1)_x(x)\,dB_1(t)$. -/
@[expose] def skgsDiffPx (C₁ : ℝ) (η₁_x : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 1 => fun _ _ ↦ C₁ * η₁_x x | _ => fun _ _ ↦ 0
/-- Diffusion coefficient vector on `Fin 3` for $dq_x$: $-C_1 (\eta_1)_x(x)\,dB_0(t)$. -/
@[expose] def skgsDiffQx (C₁ : ℝ) (η₁_x : ℝ → ℝ) (x : ℝ) : Fin 3 → ℝ≥0 → Ω → ℝ
  | 0 => fun _ _ ↦ -C₁ * η₁_x x | _ => fun _ _ ↦ 0
/-- Diffusion coefficient vector on `Fin 3` for $d(p^2)$: $2 p C_1 \eta_1(x)\,dB_1(t)$. -/
@[expose] def skgsDiffPSq (C₁ : ℝ) (η₁ : ℝ → ℝ) (p : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ) :
    Fin 3 → ℝ≥0 → Ω → ℝ
  | 1 => fun t ω ↦ 2 * p t ω x * C₁ * η₁ x | _ => fun _ _ ↦ 0
/-- Diffusion coefficient vector on `Fin 3` for $d(q^2)$: $-2 q C_1 \eta_1(x)\,dB_0(t)$. -/
@[expose] def skgsDiffQSq (C₁ : ℝ) (η₁ : ℝ → ℝ) (q : ℝ≥0 → Ω → ℝ → ℝ) (x : ℝ) :
    Fin 3 → ℝ≥0 → Ω → ℝ
  | 0 => fun t ω ↦ -2 * q t ω x * C₁ * η₁ x | _ => fun _ _ ↦ 0

private lemma contEnergy_eq_integral_pt {a b : ℝ} {φ φ_x : ℝ → ℂ} {u u_x v : ℝ → ℝ}
    (h1 : IntervalIntegrable (fun x ↦ u x * ((φ x).re ^ 2 + (φ x).im ^ 2))
      MeasureTheory.volume a b)
    (h2 : IntervalIntegrable (fun x ↦ u x ^ 2) MeasureTheory.volume a b)
    (h3 : IntervalIntegrable (fun x ↦ v x ^ 2) MeasureTheory.volume a b)
    (h4 : IntervalIntegrable (fun x ↦ u_x x ^ 2) MeasureTheory.volume a b)
    (h5 : IntervalIntegrable (fun x ↦ (φ_x x).re ^ 2) MeasureTheory.volume a b)
    (h6 : IntervalIntegrable (fun x ↦ (φ_x x).im ^ 2) MeasureTheory.volume a b) :
    (∫ x in a..b, (2 * (u x * ((φ x).re ^ 2 + (φ x).im ^ 2)) -
      (u x ^ 2 + 4 * v x ^ 2 + u_x x ^ 2 + 2 * ((φ_x x).re ^ 2 + (φ_x x).im ^ 2)))) =
    contEnergy a b φ φ_x u u_x v := by
  rw [contEnergy_real_form h5 h6]
  simp only [realL2Inner_def, realL2NormSq_eq_integral_sq, realH01NormSq_def]
  rw [intervalIntegral.integral_sub (h1.const_mul 2)
    ((((h2.add (h3.const_mul 4)).add h4).add ((h5.add h6).const_mul 2))),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add ((h2.add (h3.const_mul 4)).add h4) ((h5.add h6).const_mul 2),
    intervalIntegral.integral_add (h2.add (h3.const_mul 4)) h4,
    intervalIntegral.integral_add h2 (h3.const_mul 4), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add h5 h6]

private lemma integral_lin7 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f1 f2 f3 f4 f5 f6 f7 : α → ℝ}
    (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) (h3 : Integrable f3 μ) (h4 : Integrable f4 μ)
    (h5 : Integrable f5 μ) (h6 : Integrable f6 μ) (h7 : Integrable f7 μ) :
    ∫ r, (((((((2 : ℝ) • f1 + (2 : ℝ) • f2) - f3) - (4 : ℝ) • f4) - f5) -
        (2 : ℝ) • f6) - (2 : ℝ) • f7) r ∂μ =
      2 * (∫ r, f1 r ∂μ) + 2 * (∫ r, f2 r ∂μ) - (∫ r, f3 r ∂μ) - 4 * (∫ r, f4 r ∂μ) -
        (∫ r, f5 r ∂μ) - 2 * (∫ r, f6 r ∂μ) - 2 * (∫ r, f7 r ∂μ) := by
  have ha := h1.const_mul 2; have hb := h2.const_mul 2; have hd := h4.const_mul 4
  have hf := h6.const_mul 2; have hg := h7.const_mul 2
  have s1 := ha.add hb; have s2 := s1.sub h3; have s3 := s2.sub hd
  have s4 := s3.sub h5; have s5 := s4.sub hf
  have e1 := MeasureTheory.integral_sub s5 hg; have e2 := MeasureTheory.integral_sub s4 hf
  have e3 := MeasureTheory.integral_sub s3 h5; have e4 := MeasureTheory.integral_sub s2 hd
  have e5 := MeasureTheory.integral_sub s1 h3; have e6 := MeasureTheory.integral_add ha hb
  simp only [Pi.add_apply, Pi.sub_apply, MeasureTheory.integral_const_mul] at e1 e2 e3 e4 e5 e6
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

private lemma integral_energy_pt_eq {P : Measure Ω}
    (t_u t_p2 t_q2 t_u2 t_v2 t_ux2 t_px2 t_qx2 : Ω → ℝ)
    (ha : Integrable (fun ω ↦ t_u ω * t_p2 ω) P) (hb : Integrable (fun ω ↦ t_u ω * t_q2 ω) P)
    (hc : Integrable t_u2 P) (hd : Integrable t_v2 P) (he : Integrable t_ux2 P)
    (hf : Integrable t_px2 P) (hg : Integrable t_qx2 P) :
    ∫ ω, (2 * (t_u ω * (t_p2 ω + t_q2 ω)) -
        (t_u2 ω + 4 * t_v2 ω + t_ux2 ω + 2 * (t_px2 ω + t_qx2 ω))) ∂P =
      2 * (∫ ω, t_u ω * t_p2 ω ∂P) + 2 * (∫ ω, t_u ω * t_q2 ω ∂P) -
        (∫ ω, t_u2 ω ∂P) - 4 * (∫ ω, t_v2 ω ∂P) - (∫ ω, t_ux2 ω ∂P) -
        2 * (∫ ω, t_px2 ω ∂P) - 2 * (∫ ω, t_qx2 ω ∂P) := by
  rw [show (fun ω ↦ 2 * (t_u ω * (t_p2 ω + t_q2 ω)) -
      (t_u2 ω + 4 * t_v2 ω + t_ux2 ω + 2 * (t_px2 ω + t_qx2 ω))) =
      (((((((2 : ℝ) • (fun ω ↦ t_u ω * t_p2 ω) + (2 : ℝ) • (fun ω ↦ t_u ω * t_q2 ω)) - t_u2) -
        (4 : ℝ) • t_v2) - t_ux2) - (2 : ℝ) • t_px2) - (2 : ℝ) • t_qx2) by
      ext ω; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring]
  exact integral_lin7 ha hb hc hd he hf hg

private lemma energy_pt_diff_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ}
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB) {C₁ C₂ : ℝ} {η₁ η₁_x η₂ : ℝ → ℝ}
    {p q u v ux px qx vx pxx qxx uxx pxxx qxxx : ℝ≥0 → Ω → ℝ → ℝ}
    {p₀ q₀ u₀ v₀ ux₀ px₀ qx₀ : Ω → ℝ → ℝ} (x : ℝ) (t : ℝ≥0)
    (hp2 : IsMultiItoProcess ℱ B P hB (fun t ω ↦ p t ω x ^ 2) (fun ω ↦ p₀ ω x ^ 2)
      (fun t ω ↦ -2 * p t ω x * (qxx t ω x + u t ω x * q t ω x) + C₁ ^ 2 * η₁ x ^ 2)
      (skgsDiffPSq C₁ η₁ p x))
    (hq2 : IsMultiItoProcess ℱ B P hB (fun t ω ↦ q t ω x ^ 2) (fun ω ↦ q₀ ω x ^ 2)
      (fun t ω ↦ 2 * q t ω x * (pxx t ω x + u t ω x * p t ω x) + C₁ ^ 2 * η₁ x ^ 2)
      (skgsDiffQSq C₁ η₁ q x))
    (hu : IsMultiItoProcess ℱ B P hB (fun t ω ↦ u t ω x) (fun ω ↦ u₀ ω x)
      (fun t ω ↦ 2 * v t ω x) skgsDiffU)
    (hv : IsMultiItoProcess ℱ B P hB (fun t ω ↦ v t ω x) (fun ω ↦ v₀ ω x)
      (fun t ω ↦ (1 / 2 : ℝ) * (uxx t ω x - u t ω x + p t ω x ^ 2 + q t ω x ^ 2))
      (skgsDiffV C₂ η₂ x))
    (hux : IsMultiItoProcess ℱ B P hB (fun t ω ↦ ux t ω x) (fun ω ↦ ux₀ ω x)
      (fun t ω ↦ 2 * vx t ω x) skgsDiffU)
    (hpx : IsMultiItoProcess ℱ B P hB (fun t ω ↦ px t ω x) (fun ω ↦ px₀ ω x)
      (fun t ω ↦ -(qxxx t ω x + ux t ω x * q t ω x + u t ω x * qx t ω x))
      (skgsDiffPx C₁ η₁_x x))
    (hqx : IsMultiItoProcess ℱ B P hB (fun t ω ↦ qx t ω x) (fun ω ↦ qx₀ ω x)
      (fun t ω ↦ pxxx t ω x + ux t ω x * p t ω x + u t ω x * px t ω x)
      (skgsDiffQx C₁ η₁_x x)) :
    (∫ ω, (2 * (u t ω x * (p t ω x ^ 2 + q t ω x ^ 2)) -
        (u t ω x ^ 2 + 4 * v t ω x ^ 2 + ux t ω x ^ 2 +
          2 * (px t ω x ^ 2 + qx t ω x ^ 2))) ∂P) -
      (∫ ω, (2 * (u₀ ω x * (p₀ ω x ^ 2 + q₀ ω x ^ 2)) -
        (u₀ ω x ^ 2 + 4 * v₀ ω x ^ 2 + ux₀ ω x ^ 2 +
          2 * (px₀ ω x ^ 2 + qx₀ ω x ^ 2))) ∂P) =
      ∫ r : ℝ≥0 × Ω,
        (4 * (u r.1 r.2 x * (q r.1 r.2 x * pxx r.1 r.2 x - p r.1 r.2 x * qxx r.1 r.2 x) -
            ux r.1 r.2 x * (p r.1 r.2 x * qx r.1 r.2 x - q r.1 r.2 x * px r.1 r.2 x)) -
          4 * (ux r.1 r.2 x * vx r.1 r.2 x + v r.1 r.2 x * uxx r.1 r.2 x) -
          4 * (qx r.1 r.2 x * pxxx r.1 r.2 x - px r.1 r.2 x * qxxx r.1 r.2 x) -
          C₂ ^ 2 * η₂ x ^ 2 - 4 * C₁ ^ 2 * η₁_x x ^ 2 +
          4 * C₁ ^ 2 * (u r.1 r.2 x * η₁ x ^ 2)) ∂((timeMeasure t).prod P) := by
  have hEt := integral_energy_pt_eq (fun ω ↦ u t ω x) (fun ω ↦ p t ω x ^ 2) (fun ω ↦ q t ω x ^ 2)
    (fun ω ↦ u t ω x ^ 2) (fun ω ↦ v t ω x ^ 2) (fun ω ↦ ux t ω x ^ 2)
    (fun ω ↦ px t ω x ^ 2) (fun ω ↦ qx t ω x ^ 2)
    ((hu.memLp_X t).integrable_mul (hp2.memLp_X t))
    ((hu.memLp_X t).integrable_mul (hq2.memLp_X t))
    (hu.memLp_X t).integrable_sq (hv.memLp_X t).integrable_sq (hux.memLp_X t).integrable_sq
    (hpx.memLp_X t).integrable_sq (hqx.memLp_X t).integrable_sq
  have hE0 := integral_energy_pt_eq (fun ω ↦ u₀ ω x) (fun ω ↦ p₀ ω x ^ 2) (fun ω ↦ q₀ ω x ^ 2)
    (fun ω ↦ u₀ ω x ^ 2) (fun ω ↦ v₀ ω x ^ 2) (fun ω ↦ ux₀ ω x ^ 2)
    (fun ω ↦ px₀ ω x ^ 2) (fun ω ↦ qx₀ ω x ^ 2)
    (hu.memLp_init.integrable_mul hp2.memLp_init) (hu.memLp_init.integrable_mul hq2.memLp_init)
    hu.memLp_init.integrable_sq hv.memLp_init.integrable_sq hux.memLp_init.integrable_sq
    hpx.memLp_init.integrable_sq hqx.memLp_init.integrable_sq
  have hlin := integral_lin7
    (hu.integrable_ibp_integrand hB_cont hp2 t) (hu.integrable_ibp_integrand hB_cont hq2 t)
    (hu.integrable_ibp_integrand hB_cont hu t) (hv.integrable_ibp_integrand hB_cont hv t)
    (hux.integrable_ibp_integrand hB_cont hux t) (hpx.integrable_ibp_integrand hB_cont hpx t)
    (hqx.integrable_ibp_integrand hB_cont hqx t)
  rw [← hu.integral_mul_sub_eq hB_cont hB_orth hp2 t,
    ← hu.integral_mul_sub_eq hB_cont hB_orth hq2 t,
    ← hu.integral_mul_sub_eq hB_cont hB_orth hu t,
    ← hv.integral_mul_sub_eq hB_cont hB_orth hv t,
    ← hux.integral_mul_sub_eq hB_cont hB_orth hux t,
    ← hpx.integral_mul_sub_eq hB_cont hB_orth hpx t,
    ← hqx.integral_mul_sub_eq hB_cont hB_orth hqx t] at hlin
  rw [hEt, hE0, show 2 * (∫ ω, u t ω x * p t ω x ^ 2 ∂P) + 2 * (∫ ω, u t ω x * q t ω x ^ 2 ∂P) -
        (∫ ω, u t ω x ^ 2 ∂P) - 4 * (∫ ω, v t ω x ^ 2 ∂P) - (∫ ω, ux t ω x ^ 2 ∂P) -
        2 * (∫ ω, px t ω x ^ 2 ∂P) - 2 * (∫ ω, qx t ω x ^ 2 ∂P) -
      (2 * (∫ ω, u₀ ω x * p₀ ω x ^ 2 ∂P) + 2 * (∫ ω, u₀ ω x * q₀ ω x ^ 2 ∂P) -
        (∫ ω, u₀ ω x ^ 2 ∂P) - 4 * (∫ ω, v₀ ω x ^ 2 ∂P) - (∫ ω, ux₀ ω x ^ 2 ∂P) -
        2 * (∫ ω, px₀ ω x ^ 2 ∂P) - 2 * (∫ ω, qx₀ ω x ^ 2 ∂P)) =
      2 * ((∫ ω, u t ω x * p t ω x ^ 2 ∂P) - (∫ ω, u₀ ω x * p₀ ω x ^ 2 ∂P)) +
      2 * ((∫ ω, u t ω x * q t ω x ^ 2 ∂P) - (∫ ω, u₀ ω x * q₀ ω x ^ 2 ∂P)) -
      ((∫ ω, u t ω x * u t ω x ∂P) - (∫ ω, u₀ ω x * u₀ ω x ∂P)) -
      4 * ((∫ ω, v t ω x * v t ω x ∂P) - (∫ ω, v₀ ω x * v₀ ω x ∂P)) -
      ((∫ ω, ux t ω x * ux t ω x ∂P) - (∫ ω, ux₀ ω x * ux₀ ω x ∂P)) -
      2 * ((∫ ω, px t ω x * px t ω x ∂P) - (∫ ω, px₀ ω x * px₀ ω x ∂P)) -
      2 * ((∫ ω, qx t ω x * qx t ω x ∂P) - (∫ ω, qx₀ ω x * qx₀ ω x ∂P)) by
      simp only [sq]; ring, ← hlin]
  refine integral_congr_ae (.of_forall fun r ↦ ?_)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Fin.sum_univ_three,
    skgsDiffU, skgsDiffV, skgsDiffPx, skgsDiffQx, skgsDiffPSq, skgsDiffQSq]; ring

/-- **Lemma 2.2 (Averaged energy evolution law)**:
under the differentiated and quadratic Itô evolutions of \eqref{SKGS} on $[a, b]$ with
$v_0 = \frac{1}{2}\mu_0$,
$\mathbb{E}[\mathbf{H}(\varphi(t), u(t), v(t))] = \mathbb{E}[\mathbf{H}(\varphi_0, u_0, v_0)]
- C_2^2 \|\eta_2\|^2 t - 4 C_1^2 \|\eta_1\|_1^2 t +
4 C_1^2 \mathbb{E}[\int_0^t \langle u(s), \eta_1^2\rangle\,ds]$.

*Note on source notation*: line 219 of `SKGSAdd.tex` writes $\mathbf{H}(\varphi_0, u_0, \mu_0)$
for $\mathbf{H}(\varphi_0, u_0, v_0)$ with $v_0 = \frac{1}{2}\mu_0$ (defined in line 179),
and line 228 writes $\|\mu_0\|^2$ for $\|v_0\|^2$. -/
theorem avg_energy_evolution_cont
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin 3 → ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {hB : ∀ j : Fin 3, IsFilteredPreBrownianReal ℱ (B j) P}
    (hB_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    (hB_orth : IsCrossOrthogonalBrownian ℱ B P hB)
    {a b C₁ C₂ : ℝ} {η₁ η₁_x η₂ : ℝ → ℝ} {φ φ_x : ℝ≥0 → Ω → ℝ → ℂ}
    {p_xx p_xxx q_xx q_xxx u u_x u_xx v v_x : ℝ≥0 → Ω → ℝ → ℝ}
    {φ₀ φ_x₀ : Ω → ℝ → ℂ} {u₀ u_x₀ μ₀ : Ω → ℝ → ℝ}
    (hsol : IsStochKGSRealSol ℱ B P hB a b C₁ C₂ η₁ η₂
      (fun t ω x ↦ (φ t ω x).re) (fun t ω x ↦ (φ t ω x).im) p_xx q_xx u v u_xx
      (fun ω x ↦ (φ₀ ω x).re) (fun ω x ↦ (φ₀ ω x).im) u₀ (fun ω x ↦ (1 / 2 : ℝ) * μ₀ ω x))
    (hgrad_ito : ∀ x ∈ Set.uIcc a b,
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ u_x t ω x) (fun ω ↦ u_x₀ ω x)
        (fun t ω ↦ 2 * v_x t ω x) skgsDiffU ∧
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ_x t ω x).re) (fun ω ↦ (φ_x₀ ω x).re)
        (fun t ω ↦ -(q_xxx t ω x + u_x t ω x * (φ t ω x).im + u t ω x * (φ_x t ω x).im))
        (skgsDiffPx C₁ η₁_x x) ∧
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ_x t ω x).im) (fun ω ↦ (φ_x₀ ω x).im)
        (fun t ω ↦ p_xxx t ω x + u_x t ω x * (φ t ω x).re + u t ω x * (φ_x t ω x).re)
        (skgsDiffQx C₁ η₁_x x) ∧
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).re ^ 2) (fun ω ↦ (φ₀ ω x).re ^ 2)
        (fun t ω ↦ -2 * (φ t ω x).re * (q_xx t ω x + u t ω x * (φ t ω x).im) + C₁ ^ 2 * η₁ x ^ 2)
        (skgsDiffPSq C₁ η₁ (fun t ω y ↦ (φ t ω y).re) x) ∧
      IsMultiItoProcess ℱ B P hB (fun t ω ↦ (φ t ω x).im ^ 2) (fun ω ↦ (φ₀ ω x).im ^ 2)
        (fun t ω ↦ 2 * (φ t ω x).im * (p_xx t ω x + u t ω x * (φ t ω x).re) + C₁ ^ 2 * η₁ x ^ 2)
        (skgsDiffQSq C₁ η₁ (fun t ω y ↦ (φ t ω y).im) x))
    (hbc_extra : ∀ s ω, v s ω a = 0 ∧ v s ω b = 0 ∧
      p_xx s ω a = 0 ∧ p_xx s ω b = 0 ∧ q_xx s ω a = 0 ∧ q_xx s ω b = 0)
    (hu_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (u s ω) (u_x s ω x) x)
    (hux_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (u_x s ω) (u_xx s ω x) x)
    (hv_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (v s ω) (v_x s ω x) x)
    (hp_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ s ω y).re) (φ_x s ω x).re x)
    (hpx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ_x s ω y).re) (p_xx s ω x) x)
    (hpxx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (p_xx s ω) (p_xxx s ω x) x)
    (hq_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ s ω y).im) (φ_x s ω x).im x)
    (hqx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (fun y ↦ (φ_x s ω y).im) (q_xx s ω x) x)
    (hqxx_deriv : ∀ s ω, ∀ x ∈ Set.uIcc a b, HasDerivAt (q_xx s ω) (q_xxx s ω x) x)
    (hux_int : ∀ s ω, IntervalIntegrable (u_x s ω) MeasureTheory.volume a b)
    (huxx_int : ∀ s ω, IntervalIntegrable (u_xx s ω) MeasureTheory.volume a b)
    (hvx_int : ∀ s ω, IntervalIntegrable (v_x s ω) MeasureTheory.volume a b)
    (hpx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_x s ω x).re) MeasureTheory.volume a b)
    (hpxx_int : ∀ s ω, IntervalIntegrable (p_xx s ω) MeasureTheory.volume a b)
    (hpxxx_int : ∀ s ω, IntervalIntegrable (p_xxx s ω) MeasureTheory.volume a b)
    (hqx_int : ∀ s ω, IntervalIntegrable (fun x ↦ (φ_x s ω x).im) MeasureTheory.volume a b)
    (hqxx_int : ∀ s ω, IntervalIntegrable (q_xx s ω) MeasureTheory.volume a b)
    (hqxxx_int : ∀ s ω, IntervalIntegrable (q_xxx s ω) MeasureTheory.volume a b)
    (hη₁_int : IntervalIntegrable (fun x ↦ η₁ x ^ 2) MeasureTheory.volume a b)
    (hη₁x_int : IntervalIntegrable (fun x ↦ η₁_x x ^ 2) MeasureTheory.volume a b)
    (hη₂_int : IntervalIntegrable (fun x ↦ η₂ x ^ 2) MeasureTheory.volume a b) (t : ℝ≥0)
    (hen_t_prod : Integrable (fun z : ℝ × Ω ↦
        2 * (u t z.2 z.1 * ((φ t z.2 z.1).re ^ 2 + (φ t z.2 z.1).im ^ 2)) -
          (u t z.2 z.1 ^ 2 + 4 * v t z.2 z.1 ^ 2 + u_x t z.2 z.1 ^ 2 +
            2 * ((φ_x t z.2 z.1).re ^ 2 + (φ_x t z.2 z.1).im ^ 2)))
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hen_0_prod : Integrable (fun z : ℝ × Ω ↦
        2 * (u₀ z.2 z.1 * ((φ₀ z.2 z.1).re ^ 2 + (φ₀ z.2 z.1).im ^ 2)) -
          (u₀ z.2 z.1 ^ 2 + 4 * ((1 / 2 : ℝ) * μ₀ z.2 z.1) ^ 2 + u_x₀ z.2 z.1 ^ 2 +
            2 * ((φ_x₀ z.2 z.1).re ^ 2 + (φ_x₀ z.2 z.1).im ^ 2)))
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod P))
    (hpt_int : ∀ ω, IntervalIntegrable (fun x ↦ u t ω x * ((φ t ω x).re ^ 2 + (φ t ω x).im ^ 2))
        MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ u t ω x ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ v t ω x ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ u_x t ω x ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ (φ_x t ω x).re ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ (φ_x t ω x).im ^ 2) MeasureTheory.volume a b)
    (hp0_int : ∀ ω, IntervalIntegrable (fun x ↦ u₀ ω x * ((φ₀ ω x).re ^ 2 + (φ₀ ω x).im ^ 2))
        MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ u₀ ω x ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ ((1 / 2 : ℝ) * μ₀ ω x) ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ u_x₀ ω x ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ (φ_x₀ ω x).re ^ 2) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun x ↦ (φ_x₀ ω x).im ^ 2) MeasureTheory.volume a b)
    (hdrift_prod : Integrable (fun z : ℝ × (ℝ≥0 × Ω) ↦
        4 * (u z.2.1 z.2.2 z.1 * ((φ z.2.1 z.2.2 z.1).im * p_xx z.2.1 z.2.2 z.1 -
            (φ z.2.1 z.2.2 z.1).re * q_xx z.2.1 z.2.2 z.1) -
          u_x z.2.1 z.2.2 z.1 * ((φ z.2.1 z.2.2 z.1).re * (φ_x z.2.1 z.2.2 z.1).im -
            (φ z.2.1 z.2.2 z.1).im * (φ_x z.2.1 z.2.2 z.1).re)) -
        4 * (u_x z.2.1 z.2.2 z.1 * v_x z.2.1 z.2.2 z.1 +
          v z.2.1 z.2.2 z.1 * u_xx z.2.1 z.2.2 z.1) -
        4 * ((φ_x z.2.1 z.2.2 z.1).im * p_xxx z.2.1 z.2.2 z.1 -
          (φ_x z.2.1 z.2.2 z.1).re * q_xxx z.2.1 z.2.2 z.1) -
        C₂ ^ 2 * η₂ z.1 ^ 2 - 4 * C₁ ^ 2 * η₁_x z.1 ^ 2 +
        4 * C₁ ^ 2 * (u z.2.1 z.2.2 z.1 * η₁ z.1 ^ 2))
      ((MeasureTheory.volume.restrict (Set.uIcc a b)).prod ((timeMeasure t).prod P)))
    (huη_prod : Integrable (fun r : ℝ≥0 × Ω ↦ realL2Inner a b (u r.1 r.2) (fun x ↦ η₁ x ^ 2))
      ((timeMeasure t).prod P)) :
    let v₀ : Ω → ℝ → ℝ := fun ω x ↦ (1 / 2 : ℝ) * μ₀ ω x
    ∫ ω, contEnergy a b (φ t ω) (φ_x t ω) (u t ω) (u_x t ω) (v t ω) ∂P =
      (∫ ω, contEnergy a b (φ₀ ω) (φ_x₀ ω) (u₀ ω) (u_x₀ ω) (v₀ ω) ∂P) -
        C₂ ^ 2 * realL2NormSq a b η₂ * (t : ℝ) - 4 * C₁ ^ 2 * realH01NormSq a b η₁_x * (t : ℝ) +
        4 * C₁ ^ 2 * ∫ ω, (∫ s in Set.Ioc 0 t,
          realL2Inner a b (u s ω) (fun x ↦ η₁ x ^ 2) ∂nnvolume) ∂P := by
  intro v₀; obtain ⟨hpde, hbc, _⟩ := hsol; let μ := (timeMeasure t).prod P
  let p (s : ℝ≥0) (ω : Ω) (y : ℝ) := (φ s ω y).re; let q (s : ℝ≥0) (ω : Ω) (y : ℝ) := (φ s ω y).im
  let px (s : ℝ≥0) (ω : Ω) (y : ℝ) := (φ_x s ω y).re
  let qx (s : ℝ≥0) (ω : Ω) (y : ℝ) := (φ_x s ω y).im
  let p₀ (ω : Ω) (y : ℝ) := (φ₀ ω y).re; let q₀ (ω : Ω) (y : ℝ) := (φ₀ ω y).im
  let px₀ (ω : Ω) (y : ℝ) := (φ_x₀ ω y).re; let qx₀ (ω : Ω) (y : ℝ) := (φ_x₀ ω y).im
  let E_pt (s : ℝ≥0) (ω : Ω) (x : ℝ) := 2 * (u s ω x * (p s ω x ^ 2 + q s ω x ^ 2)) -
    (u s ω x ^ 2 + 4 * v s ω x ^ 2 + u_x s ω x ^ 2 + 2 * (px s ω x ^ 2 + qx s ω x ^ 2))
  let E_0 (ω : Ω) (x : ℝ) := 2 * (u₀ ω x * (p₀ ω x ^ 2 + q₀ ω x ^ 2)) -
    (u₀ ω x ^ 2 + 4 * v₀ ω x ^ 2 + u_x₀ ω x ^ 2 + 2 * (px₀ ω x ^ 2 + qx₀ ω x ^ 2))
  let D_pt (s : ℝ≥0) (ω : Ω) (x : ℝ) :=
    4 * (u s ω x * (q s ω x * p_xx s ω x - p s ω x * q_xx s ω x) -
      u_x s ω x * (p s ω x * qx s ω x - q s ω x * px s ω x)) -
    4 * (u_x s ω x * v_x s ω x + v s ω x * u_xx s ω x) -
    4 * (qx s ω x * p_xxx s ω x - px s ω x * q_xxx s ω x) -
    C₂ ^ 2 * η₂ x ^ 2 - 4 * C₁ ^ 2 * η₁_x x ^ 2 + 4 * C₁ ^ 2 * (u s ω x * η₁ x ^ 2)
  have hpt_x : ∀ x ∈ Set.uIcc a b,
      (∫ ω, E_pt t ω x ∂P) - (∫ ω, E_0 ω x ∂P) = ∫ r, D_pt r.1 r.2 x ∂μ := fun x hx ↦ by
    obtain ⟨_, _, hv, hu⟩ := hpde x hx; obtain ⟨hux, hpx, hqx, hp2, hq2⟩ := hgrad_ito x hx
    exact energy_pt_diff_eq hB_cont hB_orth x t hp2 hq2 hu hv hux hpx hqx
  have hspatial_eq := intervalIntegral.integral_congr (μ := MeasureTheory.volume) hpt_x
  rw [intervalIntegral.integral_sub
      (integrableOn_uIcc_intervalIntegrable hen_t_prod.integral_prod_left)
      (integrableOn_uIcc_intervalIntegrable hen_0_prod.integral_prod_left),
    intervalIntegral_integral_swap_measure hen_t_prod,
    intervalIntegral_integral_swap_measure hen_0_prod,
    intervalIntegral_integral_swap_measure hdrift_prod] at hspatial_eq
  have hlhs : (∫ ω, (∫ x in a..b, E_pt t ω x) ∂P) - (∫ ω, (∫ x in a..b, E_0 ω x) ∂P) =
      (∫ ω, contEnergy a b (φ t ω) (φ_x t ω) (u t ω) (u_x t ω) (v t ω) ∂P) -
      (∫ ω, contEnergy a b (φ₀ ω) (φ_x₀ ω) (u₀ ω) (u_x₀ ω) (v₀ ω) ∂P) := by
    congr 1 <;> (congr 1; ext ω)
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpt_int ω
      exact contEnergy_eq_integral_pt h1 h2 h3 h4 h5 h6
    · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp0_int ω
      exact contEnergy_eq_integral_pt h1 h2 h3 h4 h5 h6
  have hrhs : (∫ r, (∫ x in a..b, D_pt r.1 r.2 x) ∂μ) =
      -C₂ ^ 2 * realL2NormSq a b η₂ * (t : ℝ) - 4 * C₁ ^ 2 * realH01NormSq a b η₁_x * (t : ℝ) +
      4 * C₁ ^ 2 * ∫ ω, (∫ s in Set.Ioc 0 t,
        realL2Inner a b (u s ω) (fun x ↦ η₁ x ^ 2) ∂nnvolume) ∂P := by
    have hibp (s : ℝ≥0) (ω : Ω) : (∫ x in a..b, D_pt s ω x) =
        -C₂ ^ 2 * realL2NormSq a b η₂ - 4 * C₁ ^ 2 * realH01NormSq a b η₁_x +
          4 * C₁ ^ 2 * realL2Inner a b (u s ω) (fun x ↦ η₁ x ^ 2) := by
      obtain ⟨_, _, _, _, hua, hub⟩ := hbc s ω
      obtain ⟨hva, hvb, hpxxa, hpxxb, hqxxa, hqxxb⟩ := hbc_extra s ω
      have c_u := continuousOn_of_hasDerivAt (hu_deriv s ω)
      have c_ux := continuousOn_of_hasDerivAt (hux_deriv s ω)
      have c_v := continuousOn_of_hasDerivAt (hv_deriv s ω)
      have c_p := continuousOn_of_hasDerivAt (hp_deriv s ω)
      have c_px := continuousOn_of_hasDerivAt (hpx_deriv s ω)
      have c_q := continuousOn_of_hasDerivAt (hq_deriv s ω)
      have c_qx := continuousOn_of_hasDerivAt (hqx_deriv s ω)
      have hw := ((hpxx_int s ω).continuousOn_mul c_q).sub ((hqxx_int s ω).continuousOn_mul c_p)
      have hwr := (((hqx_int s ω).continuousOn_mul c_p).sub
        ((hpx_int s ω).continuousOn_mul c_q)).continuousOn_mul c_ux
      have j1a := hw.continuousOn_mul c_u; have j1b := hwr
      have j2a := (hvx_int s ω).continuousOn_mul c_ux
      have j2b := (huxx_int s ω).continuousOn_mul c_v
      have j3a := (hpxxx_int s ω).continuousOn_mul c_qx
      have j3b := (hqxxx_int s ω).continuousOn_mul c_px
      have i1 := (j1a.sub j1b).const_mul 4; have i2 := (j2a.add j2b).const_mul 4
      have i3 := (j3a.sub j3b).const_mul 4; have i4 := hη₂_int.const_mul (C₂ ^ 2)
      have i5 := hη₁x_int.const_mul (4 * C₁ ^ 2)
      have i6 := (hη₁_int.continuousOn_mul c_u).const_mul (4 * C₁ ^ 2)
      simp only [D_pt]
      rw [intervalIntegral.integral_add ((((i1.sub i2).sub i3).sub i4).sub i5) i6,
        intervalIntegral.integral_sub (((i1.sub i2).sub i3).sub i4) i5,
        intervalIntegral.integral_sub ((i1.sub i2).sub i3) i4,
        intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub j1a j1b, intervalIntegral.integral_add j2a j2b,
        intervalIntegral.integral_sub j3a j3b,
        ← realL2Inner_def, ← realL2Inner_def, ← realL2Inner_def, ← realL2Inner_def,
        ← realL2Inner_def, ← realL2Inner_def,
        realL2Inner_wronskian_deriv_eq (hu_deriv s ω) (hp_deriv s ω) (hpx_deriv s ω)
          (hq_deriv s ω) (hqx_deriv s ω) (hux_int s ω) hw hua hub,
        realL2Inner_deriv_right_eq_neg_left (hv_deriv s ω) (hux_deriv s ω) (hvx_int s ω)
          (huxx_int s ω) (by simp [hva]) (by simp [hvb]),
        realL2Inner_comm a b (v_x s ω) (u_x s ω),
        realL2Inner_third_deriv_sub_eq_zero (hpx_deriv s ω) (hpxx_deriv s ω) (hqx_deriv s ω)
          (hqxx_deriv s ω) (hpxx_int s ω) (hpxxx_int s ω) (hqxx_int s ω) (hqxxx_int s ω)
          hpxxa hpxxb hqxxa hqxxb,
        ← realL2NormSq_eq_integral_sq, ← realH01NormSq_def, ← realL2Inner_def]; ring
    have huniv : μ Set.univ = (t : ℝ≥0∞) := by
      rw [← Set.univ_prod_univ, Measure.prod_prod, timeMeasure_univ, measure_univ, mul_one]
    simp_rw [hibp]
    rw [integral_add (integrable_const _) (huη_prod.const_mul (4 * C₁ ^ 2)),
      MeasureTheory.integral_const, smul_eq_mul, Measure.real, huniv, ENNReal.coe_toReal,
      MeasureTheory.integral_const_mul, MeasureTheory.integral_prod
        (fun r : ℝ≥0 × Ω ↦ realL2Inner a b (u r.1 r.2) (fun x ↦ η₁ x ^ 2)) huη_prod,
      MeasureTheory.integral_integral_swap
        (f := fun s ω ↦ realL2Inner a b (u s ω) (fun x ↦ η₁ x ^ 2)) huη_prod,
      timeMeasure_eq_nnvolume_restrict]; ring
  linarith [hspatial_eq, hlhs, hrhs]
end EvolutionLaws

end Papers.arxiv_2305_05117
end
end
