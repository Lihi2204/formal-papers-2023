module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard Gustavson and Sarah Rosen,
   "A Reduction Algorithm for Volterra Integral Equations", arXiv:2301.08308 (v1),
   https://arxiv.org/abs/2301.08308. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2301_08308.Defs
public import PaperLib.RingTheory.RotaBaxter.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Units

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Volterra Integral Operators and Matching Twisted Rota–Baxter Identities

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
analytic and algebraic Volterra integral operator theory from Section 2 of Gustavson and Rosen,
*"A Reduction Algorithm for Volterra Integral Equations"* (`arXiv:2301.08308v1`):

1. **Volterra integral operators**: `volterraOp` ($P_K(f)(x) = \int_0^x K(x, t) f(t)\,dt$),
   standard integration `standardVolterraOp` ($I = P_1$), integration-by-parts
   `integral_mul_integral_eq`, and bundled weight-$0$ Rota–Baxter structure
   `standardVolterraRotaBaxter`.
2. **Non-Rota–Baxter counterexample**: `fstKernel` ($K(x, t) = x$) and
   `not_isRotaBaxterOperator_volterraOp_fstKernel`.
3. **Separable kernels and benchmarks**: `separableKernel`, `IsSeparableKernel`,
   `volterraOp_separableKernel`, positive benchmarks `expSubAddKernel` ($e^{-x+t}$) and
   `cosSndKernel` ($\cos t$), and negative benchmarks `sinSubKernel` ($\sin(x - t)$) and
   `expMulKernel` ($e^{xt}$) (`not_isSeparableKernel_sinSubKernel`,
   `not_isSeparableKernel_expMulKernel`).
4. **Unit twists and matching twisted Rota–Baxter identities**: `unitOfNeZero`,
   `separableTwist`, algebraic identities for `IsTwistedRotaBaxterOp` and
   `IsMatchingTwistedRotaBaxter`, Theorem 1 (`\label{theorem:MTRBA}`,
   `isMatchingTwistedRotaBaxter_volterraOp_separableKernel`,
   `isMatchingTwistedRotaBaxter_volterraOp_of_eq_mul`), and the unconditional witness
   `theorem1_matchingTwistedRotaBaxter_witness`.
-/

public section

namespace Papers.arxiv_2301_08308

open ContinuousMap MeasureTheory
open scoped Topology

/-! ### 1. Volterra integral operators on $C(\mathbb{R}, \mathbb{R})$ -/

section VolterraOp

/-- The Volterra integral operator $P_K : C(\mathbb{R}, \mathbb{R}) \to_{\mathbb{R}}
C(\mathbb{R}, \mathbb{R})$ associated with a continuous kernel
$K \in C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$, defined pointwise by
$P_K(f)(x) = \int_0^x K(x, t) f(t)\,dt$. -/
@[expose] noncomputable def volterraOp (K : C(ℝ × ℝ, ℝ)) : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) where
  toFun f :=
    ⟨fun x ↦ ∫ t in (0 : ℝ)..x, K (x, t) * f t,
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (K.continuous.mul (f.continuous.comp continuous_snd)) continuous_id⟩
  map_add' f g := by
    ext x
    simp only [ContinuousMap.add_apply, mul_add]
    exact intervalIntegral.integral_add
      (((K.continuous.comp (continuous_const.prodMk continuous_id)).mul
        f.continuous).intervalIntegrable 0 x)
      (((K.continuous.comp (continuous_const.prodMk continuous_id)).mul
        g.continuous).intervalIntegrable 0 x)
  map_smul' c f := by
    ext x
    simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hmul : (fun t : ℝ ↦ K (x, t) * (c * f t)) = fun t : ℝ ↦ c * (K (x, t) * f t) :=
      funext fun t ↦ mul_left_comm (K (x, t)) c (f t)
    rw [hmul, intervalIntegral.integral_const_mul]

/-- Function-level definitional equation for `volterraOp`. -/
theorem volterraOp_def (K : C(ℝ × ℝ, ℝ)) (f : C(ℝ, ℝ)) :
    ⇑(volterraOp K f) = fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, K (x, t) * f t := rfl

/-- Pointwise evaluation of `volterraOp` at $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem volterraOp_apply_apply (K : C(ℝ × ℝ, ℝ)) (f : C(ℝ, ℝ)) (x : ℝ) :
    volterraOp K f x = ∫ t in (0 : ℝ)..x, K (x, t) * f t := rfl

/-- Every Volterra integral operator anchored at $0$ vanishes at $x = 0$. -/
@[grind =]
theorem volterraOp_apply_zero (K : C(ℝ × ℝ, ℝ)) (f : C(ℝ, ℝ)) :
    volterraOp K f 0 = 0 := by
  simp only [volterraOp_apply_apply, intervalIntegral.integral_same]

/-- The Volterra integral operator with zero kernel is the zero linear map. -/
@[simp, grind =]
theorem volterraOp_zero : volterraOp 0 = 0 := by
  ext f x
  simp only [volterraOp_apply_apply, ContinuousMap.zero_apply, zero_mul,
    intervalIntegral.integral_zero, LinearMap.zero_apply]

end VolterraOp

/-! ### 2. Standard Volterra operator $I$ and integration-by-parts Rota–Baxter identity -/

section StandardVolterraOp

/-- The standard Volterra integration operator
$I = P_1 : C(\mathbb{R}, \mathbb{R}) \to_{\mathbb{R}} C(\mathbb{R}, \mathbb{R})$, sending
$f \in C(\mathbb{R}, \mathbb{R})$ to $x \mapsto \int_0^x f(t)\,dt$. -/
@[expose] noncomputable def standardVolterraOp : C(ℝ, ℝ) →ₗ[ℝ] C(ℝ, ℝ) :=
  volterraOp 1

/-- Definitional equation expressing `standardVolterraOp` as `volterraOp 1`. -/
theorem standardVolterraOp_def : standardVolterraOp = volterraOp 1 := rfl

/-- Pointwise evaluation of `standardVolterraOp` at $x \in \mathbb{R}$. -/
@[simp, grind =]
theorem standardVolterraOp_apply_apply (f : C(ℝ, ℝ)) (x : ℝ) :
    standardVolterraOp f x = ∫ t in (0 : ℝ)..x, f t := by
  simp only [standardVolterraOp_def, volterraOp_apply_apply, ContinuousMap.one_apply, one_mul]

/-- Integration-by-parts product formula for continuous functions
$f, g \in C(\mathbb{R}, \mathbb{R})$:
$\left(\int_0^x f(t)\,dt\right)\left(\int_0^x g(t)\,dt\right) =
\int_0^x f(t)\left(\int_0^t g(u)\,du\right)dt +
\int_0^x g(t)\left(\int_0^t f(u)\,du\right)dt$. -/
theorem integral_mul_integral_eq (f g : C(ℝ, ℝ)) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, f t) * (∫ t in (0 : ℝ)..x, g t) =
      (∫ t in (0 : ℝ)..x, f t * ∫ u in (0 : ℝ)..t, g u) +
        ∫ t in (0 : ℝ)..x, g t * ∫ u in (0 : ℝ)..t, f u := by
  let F : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, f u
  let G : ℝ → ℝ := fun t ↦ ∫ u in (0 : ℝ)..t, g u
  have hF_cont : Continuous F := (standardVolterraOp f).continuous.congr fun t ↦
    standardVolterraOp_apply_apply f t
  have hG_cont : Continuous G := (standardVolterraOp g).continuous.congr fun t ↦
    standardVolterraOp_apply_apply g t
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun u ↦ F u * G u) (f t * G t + g t * F t) t := by
    intro t _
    have hdF : HasDerivAt F (f t) t :=
      (intervalIntegral.integral_hasStrictDerivAt_right (f.continuous.intervalIntegrable 0 t)
        (f.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
        f.continuous.continuousAt).hasDerivAt
    have hdG : HasDerivAt G (g t) t :=
      (intervalIntegral.integral_hasStrictDerivAt_right (g.continuous.intervalIntegrable 0 t)
        (g.continuous.stronglyMeasurableAtFilter volume (𝓝 t))
        g.continuous.continuousAt).hasDerivAt
    simpa only [mul_comm (F t) (g t)] using hdF.fun_mul hdG
  have hint1 : IntervalIntegrable (fun t ↦ f t * G t) volume 0 x :=
    (f.continuous.mul hG_cont).intervalIntegrable 0 x
  have hint2 : IntervalIntegrable (fun t ↦ g t * F t) volume 0 x :=
    (g.continuous.mul hF_cont).intervalIntegrable 0 x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  simpa only [F, G, hF0, zero_mul, sub_zero] using hftc.symm

/-- Weight-$0$ Rota–Baxter multiplication identity for `standardVolterraOp`:
$I(f) I(g) = I(f \, I(g)) + I(g \, I(f))$ for all $f, g \in C(\mathbb{R}, \mathbb{R})$. -/
theorem standardVolterraOp_mul_eq (f g : C(ℝ, ℝ)) :
    standardVolterraOp f * standardVolterraOp g =
      standardVolterraOp (f * standardVolterraOp g) +
        standardVolterraOp (g * standardVolterraOp f) := by
  ext x
  simpa only [ContinuousMap.mul_apply, ContinuousMap.add_apply,
    standardVolterraOp_apply_apply] using integral_mul_integral_eq f g x

/-- The standard Volterra integral operator $I : C(\mathbb{R}, \mathbb{R}) \to_{\mathbb{R}}
C(\mathbb{R}, \mathbb{R})$ is a Rota–Baxter operator of weight $0$. -/
theorem isRotaBaxterOperator_standardVolterraOp :
    IsRotaBaxterOperator (0 : ℝ) standardVolterraOp := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro f g
  rw [standardVolterraOp_mul_eq, map_add, mul_comm (standardVolterraOp f) g, add_comm]

/-- The standard Volterra integral operator $I$ bundled as a weight-$0$ `RotaBaxterOperator` on
$C(\mathbb{R}, \mathbb{R})$. -/
noncomputable def standardVolterraRotaBaxter : RotaBaxterOperator (0 : ℝ) C(ℝ, ℝ) :=
  RotaBaxterOperator.ofIsRotaBaxterOperator standardVolterraOp
    isRotaBaxterOperator_standardVolterraOp

/-- Definitional equation for `standardVolterraRotaBaxter`. -/
theorem standardVolterraRotaBaxter_def :
    standardVolterraRotaBaxter =
      RotaBaxterOperator.ofIsRotaBaxterOperator standardVolterraOp
        isRotaBaxterOperator_standardVolterraOp := by rfl

/-- Pointwise application of `standardVolterraRotaBaxter`. -/
@[simp, grind =]
theorem standardVolterraRotaBaxter_apply (f : C(ℝ, ℝ)) :
    standardVolterraRotaBaxter f = standardVolterraOp f := by rfl

/-- Underlying linear map of `standardVolterraRotaBaxter`. -/
@[simp, grind =]
theorem toLinearMap_standardVolterraRotaBaxter :
    standardVolterraRotaBaxter.toLinearMap = standardVolterraOp := by rfl

end StandardVolterraOp

/-! ### 3. Non-Rota–Baxter counterexample for $K(x, t) = x$ -/

section Counterexample

/-- The first-coordinate projection kernel $K(x, t) = x$ in
$C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] def fstKernel : C(ℝ × ℝ, ℝ) :=
  ContinuousMap.fst

/-- Definitional equation for `fstKernel`. -/
theorem fstKernel_def : fstKernel = ContinuousMap.fst := rfl

/-- Pointwise evaluation of `fstKernel`. -/
@[simp, grind =]
theorem fstKernel_apply (p : ℝ × ℝ) : fstKernel p = p.1 := rfl

/-- For the kernel $K(x, t) = x$, evaluating $P_K(1)$ at $x \in \mathbb{R}$ gives $x^2$. -/
theorem volterraOp_fstKernel_one_apply (x : ℝ) :
    volterraOp fstKernel 1 x = x ^ 2 := by
  simp only [volterraOp_apply_apply, fstKernel_apply, ContinuousMap.one_apply, mul_one,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, sq]

/-- For $K(x, t) = x$, the product $(P_K(1) \cdot P_K(1))(x)$ equals $x^4$. -/
theorem volterraOp_fstKernel_one_mul_apply (x : ℝ) :
    (volterraOp fstKernel 1 * volterraOp fstKernel 1) x = x ^ 4 := by
  rw [ContinuousMap.mul_apply, volterraOp_fstKernel_one_apply]
  ring

/-- For $K(x, t) = x$, the Rota–Baxter sum
$P_K(1 \cdot P_K(1))(x) + P_K(P_K(1) \cdot 1)(x)$ equals $\frac{2}{3} x^4$. -/
theorem volterraOp_fstKernel_rotaBaxterSum_one_apply (x : ℝ) :
    (volterraOp fstKernel (1 * volterraOp fstKernel 1) +
        volterraOp fstKernel (volterraOp fstKernel 1 * 1)) x = (2 / 3 : ℝ) * x ^ 4 := by
  have hsingle : volterraOp fstKernel (volterraOp fstKernel 1) x = (1 / 3 : ℝ) * x ^ 4 := by
    rw [volterraOp_apply_apply]
    have hcongr : (fun t : ℝ ↦ fstKernel (x, t) * volterraOp fstKernel 1 t) =
        fun t : ℝ ↦ x * t ^ 2 :=
      funext fun t ↦ by rw [fstKernel_apply, volterraOp_fstKernel_one_apply]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]
    ring
  rw [one_mul, mul_one, ContinuousMap.add_apply, hsingle]
  ring

/-- The Volterra integral operator $P_K$ for $K(x, t) = x$ is not a weight-$0$ Rota–Baxter
operator on $C(\mathbb{R}, \mathbb{R})$. -/
theorem not_isRotaBaxterOperator_volterraOp_fstKernel :
    ¬ IsRotaBaxterOperator (0 : ℝ) (volterraOp fstKernel) := by
  rw [isRotaBaxterOperator_zero_weight_iff]
  intro hRB
  have h1 := DFunLike.congr_fun (hRB 1 1) 1
  rw [map_add, add_comm (volterraOp fstKernel (volterraOp fstKernel 1 * 1)),
    volterraOp_fstKernel_one_mul_apply, volterraOp_fstKernel_rotaBaxterSum_one_apply] at h1
  norm_num at h1

end Counterexample

/-! ### 4. Separable kernels and concrete kernel benchmarks -/

section SeparableKernels

/-- The separable kernel $(x, t) \mapsto k(x) h(t)$ in $C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$
formed from single-variable continuous functions $k, h \in C(\mathbb{R}, \mathbb{R})$. -/
@[expose] def separableKernel (k h : C(ℝ, ℝ)) : C(ℝ × ℝ, ℝ) :=
  k.comp ContinuousMap.fst * h.comp ContinuousMap.snd

/-- Definitional equation for `separableKernel`. -/
theorem separableKernel_def (k h : C(ℝ, ℝ)) :
    separableKernel k h = k.comp ContinuousMap.fst * h.comp ContinuousMap.snd := rfl

/-- Pointwise evaluation of `separableKernel`. -/
@[simp, grind =]
theorem separableKernel_apply (k h : C(ℝ, ℝ)) (p : ℝ × ℝ) :
    separableKernel k h p = k p.1 * h p.2 := rfl

/-- A kernel $K \in C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ is separable if it factors as
$K(x, t) = k(x) h(t)$ for some continuous functions $k, h \in C(\mathbb{R}, \mathbb{R})$. -/
def IsSeparableKernel (K : C(ℝ × ℝ, ℝ)) : Prop :=
  ∃ k h : C(ℝ, ℝ), K = separableKernel k h

/-- Definitional equation for `IsSeparableKernel`. -/
theorem isSeparableKernel_def (K : C(ℝ × ℝ, ℝ)) :
    IsSeparableKernel K = ∃ k h : C(ℝ, ℝ), K = separableKernel k h := by rfl

/-- Equivalence characterization for `IsSeparableKernel`. -/
@[simp, grind =]
theorem isSeparableKernel_iff (K : C(ℝ × ℝ, ℝ)) :
    IsSeparableKernel K ↔ ∃ k h : C(ℝ, ℝ), K = separableKernel k h := Iff.rfl

/-- Every kernel constructed via `separableKernel` satisfies `IsSeparableKernel`. -/
theorem isSeparableKernel_separableKernel (k h : C(ℝ, ℝ)) :
    IsSeparableKernel (separableKernel k h) :=
  (isSeparableKernel_iff _).mpr ⟨k, h, rfl⟩

/-- A continuous kernel $K \in C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ is separable if and
only if it factors pointwise as $K(x, t) = k(x) h(t)$ for two functions $k, h : \mathbb{R} \to
\mathbb{R}$. -/
theorem isSeparableKernel_iff_exists_fun (K : C(ℝ × ℝ, ℝ)) :
    IsSeparableKernel K ↔ ∃ k h : ℝ → ℝ, ∀ x t : ℝ, K (x, t) = k x * h t := by
  rw [isSeparableKernel_iff]
  refine ⟨fun ⟨k, h, hK⟩ ↦ ⟨k, h, fun x t ↦ DFunLike.congr_fun hK (x, t)⟩, ?_⟩
  rintro ⟨k, h, hK⟩
  by_cases hzero : ∀ x t : ℝ, K (x, t) = 0
  · refine ⟨0, 0, ?_⟩
    ext ⟨x, t⟩
    simp [hzero x t]
  · push Not at hzero
    obtain ⟨x₀, t₀, hne⟩ := hzero
    have hmul_ne : k x₀ * h t₀ ≠ 0 := by rwa [← hK x₀ t₀]
    have hk₀ : k x₀ ≠ 0 := left_ne_zero_of_mul hmul_ne
    have hh₀ : h t₀ ≠ 0 := right_ne_zero_of_mul hmul_ne
    let kC : C(ℝ, ℝ) :=
      ⟨fun x ↦ K (x, t₀) / h t₀,
        ((K.continuous.comp (continuous_id.prodMk continuous_const)).div_const (h t₀))⟩
    let hC : C(ℝ, ℝ) :=
      ⟨fun t ↦ K (x₀, t) / k x₀,
        ((K.continuous.comp (continuous_const.prodMk continuous_id)).div_const (k x₀))⟩
    refine ⟨kC, hC, ?_⟩
    ext ⟨x, t⟩
    simp only [separableKernel_apply, ContinuousMap.coe_mk, kC, hC, hK x t₀, hK x₀ t, hK x t]
    rw [mul_div_cancel_right₀ (k x) hh₀, mul_div_cancel_left₀ (h t) hk₀]

/-- Factorization of a separable Volterra integral operator in terms of pointwise multiplication
and `standardVolterraOp`: $P_{k \otimes h}(f) = k \cdot I(h f)$. -/
theorem volterraOp_separableKernel (k h f : C(ℝ, ℝ)) :
    volterraOp (separableKernel k h) f = k * standardVolterraOp (h * f) := by
  ext x
  simp only [volterraOp_apply_apply, separableKernel_apply, ContinuousMap.mul_apply,
    standardVolterraOp_apply_apply, mul_assoc]
  exact intervalIntegral.integral_const_mul (k x) (fun t ↦ h t * f t)

/-- The exponential difference kernel $K_1(x, t) = e^{-x + t}$ in
$C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def expSubAddKernel : C(ℝ × ℝ, ℝ) :=
  ⟨fun p ↦ Real.exp (-p.1 + p.2), by fun_prop⟩

/-- Function-level definitional equation for `expSubAddKernel`. -/
theorem expSubAddKernel_def :
    ⇑expSubAddKernel = fun p : ℝ × ℝ ↦ Real.exp (-p.1 + p.2) := rfl

/-- Pointwise evaluation of `expSubAddKernel`. -/
@[simp, grind =]
theorem expSubAddKernel_apply (p : ℝ × ℝ) :
    expSubAddKernel p = Real.exp (-p.1 + p.2) := rfl

/-- The kernel $K_1(x, t) = e^{-x + t} = e^{-x} e^t$ is separable. -/
theorem isSeparableKernel_expSubAddKernel : IsSeparableKernel expSubAddKernel := by
  rw [isSeparableKernel_iff]
  refine ⟨⟨fun x ↦ Real.exp (-x), by fun_prop⟩, ⟨Real.exp, Real.continuous_exp⟩, ?_⟩
  ext p
  exact Real.exp_add (-p.1) p.2

/-- The second-variable cosine kernel $K_2(x, t) = \cos t$ in
$C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def cosSndKernel : C(ℝ × ℝ, ℝ) :=
  ⟨fun p ↦ Real.cos p.2, by fun_prop⟩

/-- Function-level definitional equation for `cosSndKernel`. -/
theorem cosSndKernel_def : ⇑cosSndKernel = fun p : ℝ × ℝ ↦ Real.cos p.2 := rfl

/-- Pointwise evaluation of `cosSndKernel`. -/
@[simp, grind =]
theorem cosSndKernel_apply (p : ℝ × ℝ) : cosSndKernel p = Real.cos p.2 := rfl

/-- The kernel $K_2(x, t) = \cos t = 1 \cdot \cos t$ is separable. -/
theorem isSeparableKernel_cosSndKernel : IsSeparableKernel cosSndKernel := by
  rw [isSeparableKernel_iff]
  refine ⟨1, ⟨Real.cos, Real.continuous_cos⟩, ?_⟩
  ext p
  exact (one_mul (Real.cos p.2)).symm

/-- The sine difference kernel $K_3(x, t) = \sin(x - t)$ in
$C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def sinSubKernel : C(ℝ × ℝ, ℝ) :=
  ⟨fun p ↦ Real.sin (p.1 - p.2), by fun_prop⟩

/-- Function-level definitional equation for `sinSubKernel`. -/
theorem sinSubKernel_def : ⇑sinSubKernel = fun p : ℝ × ℝ ↦ Real.sin (p.1 - p.2) := rfl

/-- Pointwise evaluation of `sinSubKernel`. -/
@[simp, grind =]
theorem sinSubKernel_apply (p : ℝ × ℝ) : sinSubKernel p = Real.sin (p.1 - p.2) := rfl

/-- The kernel $K_3(x, t) = \sin(x - t)$ is not separable. -/
theorem not_isSeparableKernel_sinSubKernel : ¬ IsSeparableKernel sinSubKernel := by
  rw [isSeparableKernel_iff]
  rintro ⟨k, h, hK⟩
  have h00 : k 0 * h 0 = 0 := by
    have hpt := (DFunLike.congr_fun hK (0, 0)).symm
    simpa only [separableKernel_apply, sinSubKernel_apply, sub_self, Real.sin_zero] using hpt
  have h10 : k (Real.pi / 2) * h 0 = 1 := by
    have hpt := (DFunLike.congr_fun hK (Real.pi / 2, 0)).symm
    simpa only [separableKernel_apply, sinSubKernel_apply, sub_zero,
      Real.sin_pi_div_two] using hpt
  have h01 : k 0 * h (Real.pi / 2) = -1 := by
    have hpt := (DFunLike.congr_fun hK (0, Real.pi / 2)).symm
    simpa only [separableKernel_apply, sinSubKernel_apply, zero_sub, Real.sin_neg,
      Real.sin_pi_div_two] using hpt
  have hk0 : k 0 ≠ 0 := fun hk ↦ by
    rw [hk, zero_mul] at h01
    norm_num at h01
  have hh0 : h 0 ≠ 0 := fun hh ↦ by
    rw [hh, mul_zero] at h10
    norm_num at h10
  exact mul_ne_zero hk0 hh0 h00

/-- The exponential product kernel $K_4(x, t) = e^{x t}$ in
$C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def expMulKernel : C(ℝ × ℝ, ℝ) :=
  ⟨fun p ↦ Real.exp (p.1 * p.2), by fun_prop⟩

/-- Function-level definitional equation for `expMulKernel`. -/
theorem expMulKernel_def : ⇑expMulKernel = fun p : ℝ × ℝ ↦ Real.exp (p.1 * p.2) := rfl

/-- Pointwise evaluation of `expMulKernel`. -/
@[simp, grind =]
theorem expMulKernel_apply (p : ℝ × ℝ) : expMulKernel p = Real.exp (p.1 * p.2) := rfl

/-- The kernel $K_4(x, t) = e^{x t}$ is not separable. -/
theorem not_isSeparableKernel_expMulKernel : ¬ IsSeparableKernel expMulKernel := by
  rw [isSeparableKernel_iff]
  rintro ⟨k, h, hK⟩
  have h00 : Real.exp (0 * 0) = k 0 * h 0 := DFunLike.congr_fun hK (0, 0)
  have h11 : Real.exp (1 * 1) = k 1 * h 1 := DFunLike.congr_fun hK (1, 1)
  have h01 : Real.exp (0 * 1) = k 0 * h 1 := DFunLike.congr_fun hK (0, 1)
  have h10 : Real.exp (1 * 0) = k 1 * h 0 := DFunLike.congr_fun hK (1, 0)
  simp only [mul_zero, zero_mul, one_mul, Real.exp_zero] at h00 h11 h01 h10
  have hexp1 : Real.exp 1 = 1 := by
    calc Real.exp 1 = 1 * Real.exp 1 := (one_mul _).symm
      _ = (k 0 * h 0) * (k 1 * h 1) := by rw [← h00, ← h11]
      _ = (k 0 * h 1) * (k 1 * h 0) := by ring
      _ = 1 * 1 := by rw [← h01, ← h10]
      _ = 1 := mul_one 1
  exact (ne_of_gt (Real.one_lt_exp_iff.mpr zero_lt_one)) hexp1

end SeparableKernels

/-! ### 5. Units in $C(\mathbb{R}, \mathbb{R})$ and separable twists -/

section SeparableTwist

/-- Construct a unit in $C(\mathbb{R}, \mathbb{R})^\times$ from a nowhere-vanishing continuous
function $\tau \in C(\mathbb{R}, \mathbb{R})$, with explicit pointwise inverse
$x \mapsto (\tau(x))^{-1}$. -/
@[expose] noncomputable def unitOfNeZero (τ : C(ℝ, ℝ)) (hτ : ∀ x : ℝ, τ x ≠ 0) :
    C(ℝ, ℝ)ˣ where
  val := τ
  inv := ⟨fun x ↦ (τ x)⁻¹, τ.continuous.inv₀ hτ⟩
  val_inv := ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hτ x)
  inv_val := ContinuousMap.ext fun x ↦ inv_mul_cancel₀ (hτ x)

/-- Definitional equation for `unitOfNeZero`. -/
theorem unitOfNeZero_def (τ : C(ℝ, ℝ)) (hτ : ∀ x : ℝ, τ x ≠ 0) :
    unitOfNeZero τ hτ =
      ⟨τ, ⟨fun x ↦ (τ x)⁻¹, τ.continuous.inv₀ hτ⟩,
        ContinuousMap.ext fun x ↦ mul_inv_cancel₀ (hτ x),
        ContinuousMap.ext fun x ↦ inv_mul_cancel₀ (hτ x)⟩ := rfl

/-- Pointwise value of `unitOfNeZero`. -/
@[simp, grind =]
theorem coe_unitOfNeZero_apply (τ : C(ℝ, ℝ)) (hτ : ∀ x : ℝ, τ x ≠ 0) (x : ℝ) :
    ((unitOfNeZero τ hτ : C(ℝ, ℝ)) : ℝ → ℝ) x = τ x := rfl

/-- Pointwise inverse value of `unitOfNeZero`. -/
@[simp, grind =]
theorem coe_inv_unitOfNeZero_apply (τ : C(ℝ, ℝ)) (hτ : ∀ x : ℝ, τ x ≠ 0) (x : ℝ) :
    ((↑(unitOfNeZero τ hτ)⁻¹ : C(ℝ, ℝ)) : ℝ → ℝ) x = (τ x)⁻¹ := rfl

/-- The normalized twist unit $\tau(x) = \frac{k(x)}{k(0)} \in C(\mathbb{R}, \mathbb{R})^\times$
associated with a nowhere-vanishing continuous function $k \in C(\mathbb{R}, \mathbb{R})$. -/
@[expose] noncomputable def separableTwist (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) :
    C(ℝ, ℝ)ˣ :=
  unitOfNeZero ⟨fun x ↦ k x / k 0, k.continuous.div_const (k 0)⟩
    fun x ↦ div_ne_zero (hk x) (hk 0)

/-- Definitional equation for `separableTwist`. -/
theorem separableTwist_def (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) :
    separableTwist k hk =
      unitOfNeZero ⟨fun x ↦ k x / k 0, k.continuous.div_const (k 0)⟩
        fun x ↦ div_ne_zero (hk x) (hk 0) := rfl

/-- Pointwise value of `separableTwist`. -/
@[simp, grind =]
theorem coe_separableTwist_apply (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) (x : ℝ) :
    ((separableTwist k hk : C(ℝ, ℝ)) : ℝ → ℝ) x = k x / k 0 := rfl

/-- Pointwise inverse value of `separableTwist`. -/
@[simp, grind =]
theorem coe_inv_separableTwist_apply (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) (x : ℝ) :
    ((↑(separableTwist k hk)⁻¹ : C(ℝ, ℝ)) : ℝ → ℝ) x = k 0 / k x := by
  simp only [separableTwist_def, coe_inv_unitOfNeZero_apply, ContinuousMap.coe_mk, inv_div]

/-- Normalization of `separableTwist` at $x = 0$. -/
@[grind =]
theorem coe_separableTwist_zero (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) :
    ((separableTwist k hk : C(ℝ, ℝ)) : ℝ → ℝ) 0 = 1 :=
  div_self (hk 0)

end SeparableTwist

/-! ### 6. Twisted and matching twisted Rota–Baxter operators -/

section TwistedRotaBaxterAPI

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Module R A]

/-- Definitional equation for `IsTwistedRotaBaxterOp`. -/
theorem isTwistedRotaBaxterOp_def (τ : Aˣ) (P : A →ₗ[R] A) :
    IsTwistedRotaBaxterOp τ P =
      ∀ f g : A, P f * P g = ↑τ * P (↑τ⁻¹ * f * P g) + ↑τ * P (↑τ⁻¹ * P f * g) :=
  propext (isTwistedRotaBaxterOp_iff τ P)

/-- Elimination rule applying the twisted Rota–Baxter identity to $f, g \in A$. -/
theorem IsTwistedRotaBaxterOp.map_mul_map {τ : Aˣ} {P : A →ₗ[R] A}
    (hP : IsTwistedRotaBaxterOp τ P) (f g : A) :
    P f * P g = ↑τ * P (↑τ⁻¹ * f * P g) + ↑τ * P (↑τ⁻¹ * P f * g) :=
  (isTwistedRotaBaxterOp_iff τ P).mp hP f g

/-- With trivial unit twist $\tau = 1$, `IsTwistedRotaBaxterOp` is equivalent to being a
weight-$0$ Rota–Baxter operator. -/
theorem isTwistedRotaBaxterOp_one_iff (P : A →ₗ[R] A) :
    IsTwistedRotaBaxterOp 1 P ↔ IsRotaBaxterOperator (0 : R) P := by
  rw [isTwistedRotaBaxterOp_iff, isRotaBaxterOperator_zero_weight_iff]
  refine forall_congr' fun f ↦ forall_congr' fun g ↦ ?_
  simp only [Units.val_one, inv_one, one_mul, ← map_add, add_comm (f * P g) (P f * g)]

/-- Definitional equation for `IsMatchingTwistedRotaBaxter`. -/
theorem isMatchingTwistedRotaBaxter_def {Ω : Type*} (τ : Ω → Aˣ) (P : Ω → A →ₗ[R] A) :
    IsMatchingTwistedRotaBaxter τ P = ∀ (α β : Ω) (f g : A),
      P α f * P β g =
        ↑(τ α) * P β (↑(τ α)⁻¹ * P α f * g) + ↑(τ β) * P α (↑(τ β)⁻¹ * f * P β g) :=
  propext (isMatchingTwistedRotaBaxter_iff τ P)

/-- Elimination rule applying the matching twisted Rota–Baxter identity to indices $\alpha, \beta$
and elements $f, g \in A$. -/
theorem IsMatchingTwistedRotaBaxter.map_mul_map {Ω : Type*} {τ : Ω → Aˣ} {P : Ω → A →ₗ[R] A}
    (hP : IsMatchingTwistedRotaBaxter τ P) (α β : Ω) (f g : A) :
    P α f * P β g =
      ↑(τ α) * P β (↑(τ α)⁻¹ * P α f * g) + ↑(τ β) * P α (↑(τ β)⁻¹ * f * P β g) :=
  (isMatchingTwistedRotaBaxter_iff τ P).mp hP α β f g

/-- Every individual member $P_\omega$ of a matching twisted Rota–Baxter family is a twisted
Rota–Baxter operator with twist $\tau_\omega$. -/
theorem IsMatchingTwistedRotaBaxter.isTwistedRotaBaxterOp {Ω : Type*} {τ : Ω → Aˣ}
    {P : Ω → A →ₗ[R] A} (hP : IsMatchingTwistedRotaBaxter τ P) (ω : Ω) :
    IsTwistedRotaBaxterOp (τ ω) (P ω) :=
  (isTwistedRotaBaxterOp_iff (τ ω) (P ω)).mpr fun f g ↦
    (hP.map_mul_map ω ω f g).trans (add_comm _ _)

end Semiring

section CommSemiring

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Module R A]

/-- Over a commutative semiring $A$, the matching twisted Rota–Baxter identity rewrites in the
symmetric order
$P_\alpha(f) P_\beta(g) = \tau_\beta P_\alpha(\tau_\beta^{-1} f P_\beta(g)) +
\tau_\alpha P_\beta(\tau_\alpha^{-1} g P_\alpha(f))$. -/
theorem IsMatchingTwistedRotaBaxter.map_mul_map_comm {Ω : Type*} {τ : Ω → Aˣ}
    {P : Ω → A →ₗ[R] A} (hP : IsMatchingTwistedRotaBaxter τ P) (α β : Ω) (f g : A) :
    P α f * P β g =
      ↑(τ β) * P α (↑(τ β)⁻¹ * f * P β g) + ↑(τ α) * P β (↑(τ α)⁻¹ * g * P α f) := by
  rw [hP.map_mul_map, mul_right_comm _ (P α f) g, add_comm]

end CommSemiring

end TwistedRotaBaxterAPI

/-! ### 7. Matching twisted Rota–Baxter theorem for separable Volterra operators -/

section MatchingTwistedVolterra

private lemma inv_separableTwist_mul_eq_smul (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0)
    (u : C(ℝ, ℝ)) :
    (↑(separableTwist k hk)⁻¹ : C(ℝ, ℝ)) * (k * u) = k 0 • u := by
  ext x
  simp only [ContinuousMap.mul_apply, coe_inv_separableTwist_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ (k 0) (hk x)]

private lemma separableTwist_mul_smul (k : C(ℝ, ℝ)) (hk : ∀ x : ℝ, k x ≠ 0) (u : C(ℝ, ℝ)) :
    (↑(separableTwist k hk) : C(ℝ, ℝ)) * (k 0 • u) = k * u := by
  ext x
  simp only [ContinuousMap.mul_apply, coe_separableTwist_apply, ContinuousMap.smul_apply,
    smul_eq_mul]
  rw [← mul_assoc, div_mul_cancel₀ (k x) (hk 0)]

/-- Any family of separable Volterra integral operators with kernels
$K_\omega(x, t) = k_\omega(x) h_\omega(t)$, where each $k_\omega \in C(\mathbb{R}, \mathbb{R})$ is
nowhere vanishing, forms a matching twisted Rota–Baxter family on $C(\mathbb{R}, \mathbb{R})$ with
twists $\tau_\omega(x) = \frac{k_\omega(x)}{k_\omega(0)}$. -/
theorem isMatchingTwistedRotaBaxter_volterraOp_separableKernel {Ω : Type*}
    (k h : Ω → C(ℝ, ℝ)) (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) :
    IsMatchingTwistedRotaBaxter
      (fun ω ↦ separableTwist (k ω) (hk ω))
      (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) := by
  rw [isMatchingTwistedRotaBaxter_iff]
  intro α β f g
  have h1 : ↑(separableTwist (k α) (hk α))⁻¹ *
        volterraOp (separableKernel (k α) (h α)) f * g =
      k α 0 • (standardVolterraOp (h α * f) * g) := by
    rw [volterraOp_separableKernel,
      inv_separableTwist_mul_eq_smul (k α) (hk α), smul_mul_assoc]
  have h2 : ↑(separableTwist (k β) (hk β))⁻¹ * f *
        volterraOp (separableKernel (k β) (h β)) g =
      k β 0 • (f * standardVolterraOp (h β * g)) := by
    rw [volterraOp_separableKernel, mul_right_comm _ f _,
      inv_separableTwist_mul_eq_smul (k β) (hk β), smul_mul_assoc]
    congr 1
    exact mul_comm _ f
  rw [h1, h2, map_smul, map_smul,
    separableTwist_mul_smul (k α) (hk α), separableTwist_mul_smul (k β) (hk β),
    volterraOp_separableKernel (k α) (h α) f, volterraOp_separableKernel (k β) (h β) g,
    volterraOp_separableKernel (k β) (h β), volterraOp_separableKernel (k α) (h α)]
  have hI := standardVolterraOp_mul_eq (h α * f) (h β * g)
  have harg1 : h β * (standardVolterraOp (h α * f) * g) =
      h β * g * standardVolterraOp (h α * f) := by ring
  have harg2 : h α * (f * standardVolterraOp (h β * g)) =
      h α * f * standardVolterraOp (h β * g) := by ring
  rw [harg1, harg2]
  calc k α * standardVolterraOp (h α * f) * (k β * standardVolterraOp (h β * g))
      = k α * k β * (standardVolterraOp (h α * f) * standardVolterraOp (h β * g)) := by ring
    _ = k α * k β * (standardVolterraOp (h α * f * standardVolterraOp (h β * g)) +
          standardVolterraOp (h β * g * standardVolterraOp (h α * f))) := by rw [hI]
    _ = k α * (k β * standardVolterraOp (h β * g * standardVolterraOp (h α * f))) +
          k β * (k α * standardVolterraOp (h α * f * standardVolterraOp (h β * g))) := by ring

/-- Every separable Volterra integral operator with nowhere-vanishing first factor
$k \in C(\mathbb{R}, \mathbb{R})$ is a twisted Rota–Baxter operator with twist
$\tau(x) = \frac{k(x)}{k(0)}$. -/
theorem isTwistedRotaBaxterOp_volterraOp_separableKernel (k h : C(ℝ, ℝ))
    (hk : ∀ x : ℝ, k x ≠ 0) :
    IsTwistedRotaBaxterOp (separableTwist k hk) (volterraOp (separableKernel k h)) :=
  (isMatchingTwistedRotaBaxter_volterraOp_separableKernel
    (fun _ : Unit ↦ k) (fun _ : Unit ↦ h) (fun _ ↦ hk)).isTwistedRotaBaxterOp ()

/-- Symmetric product expansion for two separable Volterra integral operators applied to
$f, g \in C(\mathbb{R}, \mathbb{R})$:
$P_\alpha(f) P_\beta(g) = \tau_\beta P_\alpha(\tau_\beta^{-1} f P_\beta(g)) +
\tau_\alpha P_\beta(\tau_\alpha^{-1} g P_\alpha(f))$. -/
theorem volterraOp_separableKernel_mul_eq {Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (α β : Ω) (f g : C(ℝ, ℝ)) :
    volterraOp (separableKernel (k α) (h α)) f *
        volterraOp (separableKernel (k β) (h β)) g =
      ↑(separableTwist (k β) (hk β)) *
          volterraOp (separableKernel (k α) (h α))
            (↑(separableTwist (k β) (hk β))⁻¹ * f *
              volterraOp (separableKernel (k β) (h β)) g) +
        ↑(separableTwist (k α) (hk α)) *
          volterraOp (separableKernel (k β) (h β))
            (↑(separableTwist (k α) (hk α))⁻¹ * g *
              volterraOp (separableKernel (k α) (h α)) f) :=
  (isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk).map_mul_map_comm α β f g

/-- Pointwise Bochner interval-integral form of the matching twisted Rota–Baxter identity for
separable kernels $K_\omega(x, t) = k_\omega(x) h_\omega(t)$ with $k_\omega$ nowhere vanishing. -/
theorem volterraOp_separableKernel_mul_apply {Ω : Type*} (k h : Ω → C(ℝ, ℝ))
    (hk : ∀ (ω : Ω) (x : ℝ), k ω x ≠ 0) (α β : Ω) (f g : C(ℝ, ℝ)) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, k α x * h α t * f t) *
        (∫ t in (0 : ℝ)..x, k β x * h β t * g t) =
      (k β x / k β 0) *
          (∫ t in (0 : ℝ)..x, k α x * h α t *
            ((k β 0 / k β t) * f t * ∫ u in (0 : ℝ)..t, k β t * h β u * g u)) +
        (k α x / k α 0) *
          (∫ t in (0 : ℝ)..x, k β x * h β t *
            ((k α 0 / k α t) * g t * ∫ u in (0 : ℝ)..t, k α t * h α u * f u)) := by
  have h := DFunLike.congr_fun (volterraOp_separableKernel_mul_eq k h hk α β f g) x
  simpa only [ContinuousMap.mul_apply, ContinuousMap.add_apply, volterraOp_apply_apply,
    separableKernel_apply, coe_separableTwist_apply, coe_inv_separableTwist_apply] using h

/-- Unbundled matching twisted Rota–Baxter theorem for continuous kernels
$K_\omega \in C(\mathbb{R} \times \mathbb{R}, \mathbb{R})$ factoring pointwise as
$K_\omega(x, t) = k_\omega(x) h_\omega(t)$ with $k_\omega(x) \neq 0$ for all $x \in \mathbb{R}$ and
$x \mapsto \frac{k_\omega(x)}{k_\omega(0)}$ continuous: continuity of $k_\omega$ and $h_\omega$ is
deduced automatically from $k_\omega(x) = k_\omega(0) \cdot \frac{k_\omega(x)}{k_\omega(0)}$ and
$h_\omega(t) = \frac{K_\omega(0, t)}{k_\omega(0)}$. -/
theorem isMatchingTwistedRotaBaxter_volterraOp_of_eq_mul {Ω : Type*}
    (K : Ω → C(ℝ × ℝ, ℝ)) (k h : Ω → ℝ → ℝ)
    (hK : ∀ ω x t, K ω (x, t) = k ω x * h ω t)
    (hk : ∀ ω x, k ω x ≠ 0)
    (hτ : ∀ ω, Continuous fun x ↦ k ω x / k ω 0) :
    IsMatchingTwistedRotaBaxter
      (fun ω ↦ unitOfNeZero ⟨fun x ↦ k ω x / k ω 0, hτ ω⟩
        fun x ↦ div_ne_zero (hk ω x) (hk ω 0))
      (fun ω ↦ volterraOp (K ω)) := by
  have hk_cont : ∀ ω : Ω, Continuous (k ω) := fun ω ↦ by
    have heq : k ω = fun x ↦ k ω 0 * (k ω x / k ω 0) :=
      funext fun x ↦ (mul_div_cancel₀ (k ω x) (hk ω 0)).symm
    exact heq ▸ continuous_const.mul (hτ ω)
  have hh_cont : ∀ ω : Ω, Continuous (h ω) := fun ω ↦ by
    have heq : h ω = fun t ↦ K ω (0, t) / k ω 0 :=
      funext fun t ↦ by rw [hK ω 0 t, mul_div_cancel_left₀ (h ω t) (hk ω 0)]
    exact heq ▸
      ((K ω).continuous.comp (continuous_const.prodMk continuous_id)).div_const (k ω 0)
  let kC : Ω → C(ℝ, ℝ) := fun ω ↦ ⟨k ω, hk_cont ω⟩
  let hC : Ω → C(ℝ, ℝ) := fun ω ↦ ⟨h ω, hh_cont ω⟩
  have hK_eq : ∀ ω : Ω, K ω = separableKernel (kC ω) (hC ω) := fun ω ↦ by
    ext ⟨x, t⟩
    exact hK ω x t
  have hτ_eq : (fun ω ↦ unitOfNeZero ⟨fun x ↦ k ω x / k ω 0, hτ ω⟩
        fun x ↦ div_ne_zero (hk ω x) (hk ω 0)) =
      fun ω ↦ separableTwist (kC ω) (hk ω) := rfl
  have hP_eq : (fun ω ↦ volterraOp (K ω)) =
      fun ω ↦ volterraOp (separableKernel (kC ω) (hC ω)) :=
    funext fun ω ↦ by rw [hK_eq ω]
  rw [hτ_eq, hP_eq]
  exact isMatchingTwistedRotaBaxter_volterraOp_separableKernel kC hC hk

/-- Unconditional non-degenerate intended-domain witness for Theorem 1 (`theorem:MTRBA`) on
`Ω = Bool` with $K_{\mathrm{false}}(x, t) = e^{-x + t}$ and $K_{\mathrm{true}}(x, t) = \cos t$. -/
theorem theorem1_matchingTwistedRotaBaxter_witness :
    ∃ (k h : Bool → C(ℝ, ℝ)) (hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0),
      separableKernel (k false) (h false) = expSubAddKernel ∧
      separableKernel (k true) (h true) = cosSndKernel ∧
      IsMatchingTwistedRotaBaxter
        (fun ω ↦ separableTwist (k ω) (hk ω))
        (fun ω ↦ volterraOp (separableKernel (k ω) (h ω))) ∧
      k false ≠ k true ∧
      volterraOp (separableKernel (k false) (h false)) 1 ≠ 0 := by
  let k : Bool → C(ℝ, ℝ) := fun ω ↦
    if ω then 1 else ⟨fun x ↦ Real.exp (-x), by fun_prop⟩
  let h : Bool → C(ℝ, ℝ) := fun ω ↦
    if ω then ⟨Real.cos, Real.continuous_cos⟩ else ⟨Real.exp, Real.continuous_exp⟩
  have hk : ∀ (ω : Bool) (x : ℝ), k ω x ≠ 0 := by
    rintro (_ | _) x
    · simp only [k, Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk]
      exact Real.exp_ne_zero (-x)
    · simp only [k, ↓reduceIte, ContinuousMap.one_apply, ne_eq, one_ne_zero, not_false_eq_true]
  refine ⟨k, h, hk, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨x, t⟩
    simp only [k, h, Bool.false_eq_true, ↓reduceIte, separableKernel_apply,
      ContinuousMap.coe_mk, expSubAddKernel_apply, ← Real.exp_add]
  · ext ⟨x, t⟩
    simp only [k, h, ↓reduceIte, separableKernel_apply, ContinuousMap.one_apply,
      ContinuousMap.coe_mk, one_mul, cosSndKernel_apply]
  · exact isMatchingTwistedRotaBaxter_volterraOp_separableKernel k h hk
  · intro hkt
    have h1 := DFunLike.congr_fun hkt 1
    simp only [k, Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk,
      ContinuousMap.one_apply] at h1
    exact (Real.exp_lt_one_iff.mpr (by norm_num)).ne h1
  · intro hv0
    have hv1 := DFunLike.congr_fun hv0 1
    simp only [volterraOp_apply_apply, separableKernel_apply, k, h,
      Bool.false_eq_true, ↓reduceIte, ContinuousMap.coe_mk, ContinuousMap.one_apply,
      mul_one, ContinuousMap.zero_apply] at hv1
    rw [intervalIntegral.integral_const_mul, integral_exp, Real.exp_zero] at hv1
    have hpos : 0 < Real.exp (-1 : ℝ) * (Real.exp 1 - 1) :=
      mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
    exact hpos.ne' hv1

end MatchingTwistedVolterra

end Papers.arxiv_2301_08308
