module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaushik Mohanta, Jagmohan Tyagi, "Improved
   Hardy inequalities on Riemannian Manifolds", arXiv:2308.10303,
   https://arxiv.org/abs/2308.10303v1, DOI: https://doi.org/10.1080/17476933.2023.2247998.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10303.GreenAndVectorInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Order.Filter.ENNReal
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Theorems 1 and 2: Weighted and Improved Hardy Inequalities on Riemannian Manifolds

This module formalizes the two main theorems of Kaushik Mohanta and Jagmohan Tyagi, *Improved Hardy
inequalities on Riemannian Manifolds* (`arXiv:2308.10303v1`), under standard Lean axioms:

* **Theorem 1** (`\label{hardy1}`, `main.tex:162-174`, proof `main.tex:368-386`):
  `theorem1_hardy_inequality_cc1` for $u \in C_c^1(\Omega)$ and
  `theorem1_hardy_inequality_lintegral_of_approx` for $W_0^{1,p}(\Omega)$-type approximation limits
  via Fatou's lemma.
* **Theorem 2** (`\label{main}`, `main.tex:175-198`, proof `main.tex:389-488`):
  `theorem2_improved_hardy_cc1_of_two_le` ($p \ge 2$),
  `theorem2_improved_hardy_cc1_of_lt_two` ($1 < p < 2$),
  `theorem2_improved_hardy_cc1` (unified for all $1 < p < \infty$), and
  `theorem2_improved_hardy_lintegral_of_approx` (Fatou closure).

In the subquadratic case $1 < p < 2$, Theorem 2 uses the repaired `WeakSubquadraticWeight`
condition with prefactor $\frac{1}{p - 1 + \beta}$ matching `main.tex:219-220` and `main.tex:468`
(see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_10303

open Bundle FiberBundle Filter MeasureTheory Riemannian.Tensor Set TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Manifold Topology

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-! ### Local $C^1$ regularity, continuity, and integrability helpers -/

private theorem continuousAt_inner_mgradient_of_contMDiffAt {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (hg : ContMDiffAt I 𝓘(ℝ) 1 g x) :
    ContinuousAt (fun y ↦ inner ℝ (mgradient I f y) (mgradient I g y)) x := by
  have : IsManifold I (0 + 1) M := by rw [zero_add]; infer_instance
  have : IsContMDiffRiemannianBundle I 0 E (fun y : M ↦ TangentSpace I y) :=
    IsContinuousRiemannianBundle.toIsContMDiffZero
  have hmf : ContMDiffAt I I.tangent 0 (T% (mgradient I f)) x :=
    contMDiffAt_mgradient (n := 0) (by rwa [zero_add])
  have hdg : ContMDiffAt I.tangent 𝓘(ℝ) 0 (fun v : TangentBundle I M ↦ mvfderiv I g v.1 v.2)
      ⟨x, mgradient I f x⟩ :=
    hg.contMDiffAt_mvfderiv_apply (by norm_num : (0 : ℕ∞ω) + 1 ≤ 1)
  simpa only [Function.comp_def, inner_mgradient_right] using (hdg.comp x hmf).continuousAt

private theorem continuousAt_norm_mgradient_of_contMDiffAt {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) :
    ContinuousAt (fun y ↦ ‖mgradient I f y‖) x := by
  have hsq : ContinuousAt (fun y ↦ ‖mgradient I f y‖ ^ 2) x := by
    simpa only [real_inner_self_eq_norm_sq] using
      continuousAt_inner_mgradient_of_contMDiffAt hf hf
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

private theorem continuousAt_norm_rpow_mul_inner_mgradient {p : ℝ} (hp : 1 < p)
    {f g : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 1 f x) (hg : ContMDiffAt I 𝓘(ℝ) 1 g x) :
    ContinuousAt (fun y ↦ ‖mgradient I f y‖ ^ (p - 2) *
      inner ℝ (mgradient I f y) (mgradient I g y)) x := by
  by_cases h0 : ‖mgradient I f x‖ = 0
  · change Tendsto _ (𝓝 x) (𝓝 _)
    dsimp only
    rw [norm_eq_zero.mp h0, inner_zero_left, mul_zero]
    refine squeeze_zero_norm (fun y ↦ ?_) (by
      simpa only [Pi.mul_apply, h0, Real.zero_rpow (by linarith : p - 1 ≠ 0), mul_zero] using
        ((continuousAt_norm_mgradient_of_contMDiffAt hg).mul
          ((continuousAt_norm_mgradient_of_contMDiffAt hf).rpow_const
            (Or.inr (by linarith : 0 ≤ p - 1)))).tendsto)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    simp only [Pi.mul_apply]
    by_cases hy0 : ‖mgradient I f y‖ = 0
    · rw [norm_eq_zero.mp hy0, inner_zero_left, abs_zero, mul_zero, norm_zero,
        Real.zero_rpow (by linarith), mul_zero]
    · have hypos : 0 < ‖mgradient I f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hy0)
      have hcs := abs_real_inner_le_norm (mgradient I f y) (mgradient I g y)
      have hmul := mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hypos.le (p - 2))
      have hrp : ‖mgradient I f y‖ ^ (p - 2) * ‖mgradient I f y‖ =
          ‖mgradient I f y‖ ^ (p - 1) := by rw [← Real.rpow_add_one hy0]; congr 1; ring
      rw [← mul_assoc, hrp, mul_comm (‖mgradient I f y‖ ^ (p - 1))] at hmul
      exact hmul
  · exact ((continuousAt_norm_mgradient_of_contMDiffAt hf).rpow_const (Or.inl h0)).mul
      (continuousAt_inner_mgradient_of_contMDiffAt hf hg)

private theorem continuousAt_abs_rpow_mul_self {p : ℝ} (hp : 1 < p) {w : M → ℝ} {x : M}
    (hw : ContinuousAt w x) : ContinuousAt (fun y ↦ |w y| ^ (p - 2) * w y) x := by
  by_cases hw0 : w x = 0
  · change Tendsto _ (𝓝 x) (𝓝 _)
    dsimp only
    rw [hw0, mul_zero]
    refine squeeze_zero_norm (fun y ↦ ?_) (by
      simpa only [hw0, abs_zero, Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hw.abs.rpow_const (Or.inr (by linarith : 0 ≤ p - 1))).tendsto)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases hwy : |w y| = 0
    · rw [hwy, mul_zero, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_add_one hwy, show p - 2 + 1 = p - 1 by ring]
  · exact (hw.abs.rpow_const (Or.inl (abs_ne_zero.mpr hw0))).mul hw

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x] in
private theorem isCc1On_mul_rpow_of_pos {Ω : Set M} (hΩ : IsOpen Ω) {u ρ : M → ℝ}
    (hu : IsCc1On I Ω u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (r : ℝ) :
    IsCc1On I Ω (fun x ↦ u x * ρ x ^ r) := by
  have htsupp : tsupport (fun x ↦ u x * ρ x ^ r) ⊆ tsupport u := by
    refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport u)
    by_contra hnot
    exact hx (by dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot, zero_mul])
  refine (isCc1On_iff I Ω _).2 ⟨fun x ↦ ?_,
    hu.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) htsupp,
    htsupp.trans hu.tsupport_subset⟩
  by_cases hx : x ∈ Ω
  · exact (hu.contMDiff x).mul (contMDiffAt_rpow_of_pos (hρ.contMDiffAt (hΩ.mem_nhds hx))
      (hρ_pos x hx) r)
  · have hx' : x ∉ tsupport u := fun h ↦ hx (hu.tsupport_subset h)
    have hev : (fun y ↦ u y * ρ y ^ r) =ᶠ[𝓝 x] (0 : M → ℝ) :=
      Filter.eventually_of_mem ((isClosed_tsupport u).isOpen_compl.mem_nhds hx') fun y hy ↦ by
        simp [image_eq_zero_of_notMem_tsupport hy]
    exact contMDiffAt_const.congr_of_eventuallyEq hev

variable [LindelofSpace M] [MeasurableSpace M] [BorelSpace M]

private theorem integrableOn_weighted_grad_rpow {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ} (α : ℝ)
    (hp : 1 < p) {ρ u : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hu : IsCc1On I Ω u) :
    IntegrableOn (fun x ↦ ‖mgradient I u x‖ ^ p * ρ x ^ α) Ω (riemannianVolume I M) :=
  integrableOn_of_isCc1On_of_continuousAt hu
    (fun x hx ↦ ((continuousAt_norm_mgradient_of_contMDiffAt (hu.contMDiff x)).rpow_const
      (Or.inr (by linarith))).mul ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
        (Or.inl (hρ_pos x hx).ne')))
    (fun x hx ↦ by
      rw [mgradient_eq_zero_of_notMem_tsupport I hx, norm_zero, Real.zero_rpow (by linarith),
        zero_mul])

private theorem integrableOn_weighted_hardy_rhs {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ} (α : ℝ)
    (hp : 1 < p) {ρ u : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hu : IsCc1On I Ω u) :
    IntegrableOn (fun x ↦ (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α) Ω
      (riemannianVolume I M) :=
  integrableOn_of_isCc1On_of_continuousAt hu
    (fun x hx ↦ ((((hu.continuous.abs.continuousAt.rpow_const
      (Or.inr (by linarith))).mul ((continuousAt_norm_mgradient_of_contMDiffAt
        (hρ.contMDiffAt (hΩ.mem_nhds hx))).rpow_const (Or.inr (by linarith)))).div
      ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))
      (Real.rpow_pos_of_pos (hρ_pos x hx) p).ne').mul
      ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))))
    (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, Real.zero_rpow (by linarith), zero_mul,
        zero_div, zero_mul])

private theorem integrableOn_weighted_hardy_rhs_abs {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ} (α : ℝ)
    (hp : 1 < p) {ρ u : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hu : IsCc1On I Ω u) :
    IntegrableOn (fun x ↦ (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) Ω
      (riemannianVolume I M) :=
  (integrableOn_weighted_hardy_rhs hΩ α hp hρ hρ_pos hu).congr_fun
    (fun x hx ↦ by rw [abs_of_pos (hρ_pos x hx)]) hΩ.measurableSet

private theorem integrableOn_hardy_cross {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ} (α β : ℝ) (hp : 1 < p)
    {ρ u : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hu : IsCc1On I Ω u) :
    let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
    let X : (x : M) → TangentSpace I x := fun x ↦
      ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x
    let Y : (x : M) → TangentSpace I x := fun x ↦
      (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x
    IntegrableOn (fun x ↦ p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α) Ω
      (riemannianVolume I M) := by
  intro w X Y
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  refine integrableOn_of_isCc1On_of_continuousAt hw (fun x hx ↦ ?_) (fun x hx ↦ by
    simp [X, Y, image_eq_zero_of_notMem_tsupport hx, mgradient_eq_zero_of_notMem_tsupport I hx])
  have hρc := hρ.contMDiffAt (hΩ.mem_nhds hx)
  have hρx := hρ_pos x hx
  have hXw : (fun y ↦ p * ‖X y‖ ^ (p - 2) * inner ℝ (X y) (Y y) * ρ y ^ α) =
      fun y ↦ (p * |(p - 1 + β) / p| ^ (p - 2) * ((p - 1 + β) / p)) *
        (|w y| ^ (p - 2) * w y) *
        (|ρ y ^ (-(1 - β) / p)| ^ (p - 2) * ρ y ^ (-(1 - β) / p) *
          ρ y ^ ((p - 1 + β) / p) * ρ y ^ α) *
        (‖mgradient I ρ y‖ ^ (p - 2) * inner ℝ (mgradient I ρ y) (mgradient I w y)) :=
    funext fun y ↦ by
      simp only [X, Y, norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        abs_mul]
      rw [Real.mul_rpow (by positivity) (norm_nonneg _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      ring
  rw [hXw]
  have hρfac : ContinuousAt (fun y ↦ |ρ y ^ (-(1 - β) / p)| ^ (p - 2) * ρ y ^ (-(1 - β) / p) *
      ρ y ^ ((p - 1 + β) / p) * ρ y ^ α) x :=
    ((((hρc.continuousAt.rpow_const (Or.inl hρx.ne')).abs.rpow_const
      (Or.inl (abs_ne_zero.mpr (Real.rpow_pos_of_pos hρx _).ne'))).mul
      (hρc.continuousAt.rpow_const (Or.inl hρx.ne'))).mul
      (hρc.continuousAt.rpow_const (Or.inl hρx.ne'))).mul
      (hρc.continuousAt.rpow_const (Or.inl hρx.ne'))
  exact ((continuousAt_const.mul (continuousAt_abs_rpow_mul_self hp hw.continuous.continuousAt)).mul
    hρfac).mul (continuousAt_norm_rpow_mul_inner_mgradient hp hρc (hw.contMDiff x))

private theorem hardyConstantC_le_one {p : ℝ} (hp : 1 < p) : hardyConstantC p ≤ 1 := by
  rw [hardyConstantC_def]
  split_ifs with hlt
  · have h2 : (2 : ℝ) ^ (p - 3) ≤ 1 / 2 := by
      have h1 : (2 : ℝ) ^ (p - 3) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rwa [Real.rpow_neg_one, inv_eq_one_div] at h1
    have hmul : (2 : ℝ) ^ (p - 3) * p ≤ 1 := by nlinarith [Real.rpow_nonneg two_pos.le (p - 3)]
    have hmul2 : ((2 : ℝ) ^ (p - 3) * p) * (p - 1) ≤ 1 * 1 :=
      mul_le_mul hmul (by linarith) (by linarith) zero_le_one
    linarith
  · push Not at hlt
    have hpow : p ≤ (2 : ℝ) ^ (2 * p + 1) := by
      have hn : (⌈p⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈p⌉₊ := by
        exact_mod_cast (Nat.lt_two_pow_self (n := ⌈p⌉₊)).le
      have hceil : (⌈p⌉₊ : ℝ) ≤ 2 * p + 1 := by
        linarith [Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ p)]
      calc p ≤ (⌈p⌉₊ : ℝ) := Nat.le_ceil p
        _ ≤ (2 : ℝ) ^ (⌈p⌉₊ : ℝ) := by simpa only [Real.rpow_natCast] using hn
        _ ≤ (2 : ℝ) ^ (2 * p + 1) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
    rw [show (2 : ℝ) ^ (-2 * p - 1) = ((2 : ℝ) ^ (2 * p + 1))⁻¹ by
          rw [← Real.rpow_neg two_pos.le]; congr 1; ring,
        inv_mul_le_iff₀ (Real.rpow_pos_of_pos two_pos _), mul_one]
    exact hpow

private theorem add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 1 ≤ p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ (p - 1) * (a ^ p + b ^ p) := by
  have hconv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : (a + b) / 2 = 1 / 2 * a + 1 / 2 * b := by ring
  rw [← h1, Real.div_rpow (by linarith) (by norm_num)] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) p)
  rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos two_pos p).ne'] at hmul
  have h2 : (2 : ℝ) ^ p * (1 / 2 * a ^ p + 1 / 2 * b ^ p) = 2 ^ (p - 1) * (a ^ p + b ^ p) := by
    rw [Real.rpow_sub_one two_pos.ne' p]; ring
  linarith

/-! ### Shared decomposition and cross-term estimates for $w = u \rho^{(-p+1-\beta)/p}$ -/

omit [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x]
  [LindelofSpace M] [MeasurableSpace M] [BorelSpace M] in
private theorem mgradient_eq_decomp {Ω : Set M} (hΩ : IsOpen Ω) {p : ℝ} (β : ℝ) (hp : 1 < p)
    {u ρ : M → ℝ} (hu : IsCc1On I Ω u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) {x : M} (hx : x ∈ Ω) :
    let w : M → ℝ := fun y ↦ u y * ρ y ^ ((-p + 1 - β) / p)
    mgradient I u x =
      ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x +
        (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x := by
  intro w
  have hp0 : p ≠ 0 := by linarith
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  have hρx : 0 < ρ x := hρ_pos x hx
  have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x :=
    (hρ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
  have heq : u =ᶠ[𝓝 x] fun y ↦ w y * ρ y ^ ((p - 1 + β) / p) := by
    filter_upwards [hΩ.mem_nhds hx] with y hy
    simp only [w, mul_assoc, ← Real.rpow_add (hρ_pos y hy)]
    rw [show (-p + 1 - β) / p + (p - 1 + β) / p = 0 by ring, Real.rpow_zero, mul_one]
  have hgrad_eq : mgradient I u x = mgradient I (fun y ↦ w y * ρ y ^ ((p - 1 + β) / p)) x := by
    apply ext_inner_right ℝ; intro v
    rw [inner_mgradient, inner_mgradient, heq.mvfderiv_eq]
  rw [hgrad_eq, mgradient_mul_apply (hw.mdifferentiable x)
      (mdifferentiableAt_rpow_of_pos hρd hρx ((p - 1 + β) / p)),
    mgradient_rpow_of_pos hρd hρx ((p - 1 + β) / p), smul_smul]
  congr 1; congr 1
  rw [show (p - 1 + β) / p - 1 = -(1 - β) / p by field_simp; ring]
  ring

private theorem norm_hardyX_rpow_mul {p α β : ℝ} (hp : 1 < p) {ρx ux ngρ : ℝ}
    (hρx : 0 < ρx) (hngρ : 0 ≤ ngρ) :
    let wx := ux * ρx ^ ((-p + 1 - β) / p)
    (|(p - 1 + β) / p * wx * ρx ^ (-(1 - β) / p)| * ngρ) ^ p * ρx ^ α =
      hardyBestCoeff p β * (|ux| ^ p * ngρ ^ p / ρx ^ p) * ρx ^ α := by
  intro wx
  have hp0 : 0 < p := by linarith
  have h1 : |(p - 1 + β) / p * wx * ρx ^ (-(1 - β) / p)| =
      (|p - 1 + β| / p) * |ux| * ρx ^ (-1 : ℝ) := by
    simp only [wx, abs_mul, abs_div, abs_of_pos hp0, abs_of_pos (Real.rpow_pos_of_pos hρx _)]
    rw [mul_assoc, mul_assoc, mul_assoc, ← Real.rpow_add hρx,
      show (-p + 1 - β) / p + -(1 - β) / p = -1 by field_simp; ring]
  rw [h1, Real.mul_rpow (by positivity) hngρ, Real.mul_rpow (by positivity)
      (Real.rpow_nonneg hρx.le _), Real.mul_rpow (by positivity) (abs_nonneg _),
    ← Real.rpow_mul hρx.le, neg_one_mul, Real.rpow_neg hρx.le, hardyBestCoeff_def, div_eq_mul_inv]
  ring

private theorem hardy_cross_term_nonneg {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ} (hp : 1 < p)
    {u ρ : M → ℝ} (hu : IsCc1On I Ω u) (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω)
    (hρ_pos : ∀ x ∈ Ω, 0 < ρ x) (hsup : WeakSuperharmonicWeight I Ω p α β ρ) :
    let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
    let X : (x : M) → TangentSpace I x := fun x ↦
      ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x
    let Y : (x : M) → TangentSpace I x := fun x ↦
      (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x
    0 ≤ ∫ x in Ω, p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α
      ∂riemannianVolume I M := by
  intro w X Y
  by_cases hβ : p - 1 + β = 0
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ by simp [X, hβ]]
  have hp0 : 0 < p := by linarith
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  have hup : IsCc1On I Ω (fun x ↦ |u x| ^ p) := hu.abs_rpow hp
  set c : ℝ := (|p - 1 + β| / p) ^ (p - 2) * ((p - 1 + β) / p)
  have hc_pos : 0 < p * hardyBestCoeff p β := mul_pos hp0 (hardyBestCoeff_pos hp0 hβ)
  have hc_eq : c = (p * hardyBestCoeff p β) * (1 / (p - 1 + β)) := by
    have hpow : (|p - 1 + β| / p) ^ (p - 2) * (|p - 1 + β| / p) ^ (2 : ℝ) =
        (|p - 1 + β| / p) ^ p := by
      rw [← Real.rpow_add (div_pos (abs_pos.mpr hβ) hp0), sub_add_cancel]
    have hsq : (|p - 1 + β| / p) ^ (2 : ℝ) = ((p - 1 + β) / p) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow, div_pow, sq_abs]
    rw [hardyBestCoeff_def, ← hpow, hsq]
    simp only [c]; field_simp
  have hpt : ∀ x ∈ Ω,
      p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α =
        c * (inner ℝ (mgradient I (fun y ↦ |u y| ^ p) x) (pGradientField I p ρ x) *
            ρ x ^ (-p + 1 + α)) -
        (p * hardyBestCoeff p β) *
          ((‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * |u x| ^ p) := fun x hx ↦ by
    have hρx : 0 < ρ x := hρ_pos x hx
    have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x :=
      (hρ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hgrad_wp : mgradient I (fun y ↦ |w y| ^ p) x =
        (p * |w x| ^ (p - 2) * w x) • mgradient I w x :=
      mgradient_abs_rpow (hw.mdifferentiable x) hp
    have hwp_eq : (fun y ↦ |w y| ^ p) =ᶠ[𝓝 x] fun y ↦ ρ y ^ (-p + 1 - β) * |u y| ^ p := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp only [w, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (hρ_pos y hy) _),
        Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg (hρ_pos y hy).le _),
        ← Real.rpow_mul (hρ_pos y hy).le, div_mul_cancel₀ _ hp0.ne', mul_comm]
    have hgrad_wp2 : mgradient I (fun y ↦ |w y| ^ p) x =
        ρ x ^ (-p + 1 - β) • mgradient I (fun y ↦ |u y| ^ p) x +
        (|u x| ^ p * ((-p + 1 - β) * ρ x ^ (-p + 1 - β - 1))) • mgradient I ρ x := by
      have h1 : mgradient I (fun y ↦ |w y| ^ p) x =
          mgradient I (fun y ↦ ρ y ^ (-p + 1 - β) * |u y| ^ p) x := by
        apply ext_inner_right ℝ; intro v
        rw [inner_mgradient, inner_mgradient, hwp_eq.mvfderiv_eq]
      rw [h1, mgradient_mul_apply (mdifferentiableAt_rpow_of_pos hρd hρx (-p + 1 - β))
          (hup.mdifferentiable x), mgradient_rpow_of_pos hρd hρx (-p + 1 - β), smul_smul]
    have hLHS_step : p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α =
        c * inner ℝ (mgradient I (fun y ↦ |w y| ^ p) x) (pGradientField I p ρ x) *
          ρ x ^ (α + β) := by
      simp only [X, Y, norm_smul, Real.norm_eq_abs, real_inner_smul_left, real_inner_smul_right,
        hgrad_wp, pGradientField_apply]
      rw [Real.mul_rpow (abs_nonneg _) (norm_nonneg _), abs_mul, abs_mul, abs_div,
        abs_of_pos hp0, abs_of_pos (Real.rpow_pos_of_pos hρx _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hρx.le _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        ← Real.rpow_mul hρx.le]
      have hexp : ρ x ^ (-(1 - β) / p * (p - 2)) * ρ x ^ (-(1 - β) / p) *
          ρ x ^ ((p - 1 + β) / p) * ρ x ^ α = ρ x ^ (α + β) := by
        rw [← Real.rpow_add hρx, ← Real.rpow_add hρx, ← Real.rpow_add hρx]
        congr 1; field_simp; ring
      simp only [c, real_inner_comm (mgradient I w x) (mgradient I ρ x)]
      calc _ = (|p - 1 + β| / p) ^ (p - 2) * ((p - 1 + β) / p) *
              (p * |w x| ^ (p - 2) * w x * (‖mgradient I ρ x‖ ^ (p - 2) *
                inner ℝ (mgradient I w x) (mgradient I ρ x))) *
              (ρ x ^ (-(1 - β) / p * (p - 2)) * ρ x ^ (-(1 - β) / p) *
                ρ x ^ ((p - 1 + β) / p) * ρ x ^ α) := by ring
        _ = _ := by rw [hexp]; ring
    rw [hLHS_step, hgrad_wp2, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_pGradientField I hp ρ x]
    have hρ1 : ρ x ^ (-p + 1 - β) * ρ x ^ (α + β) = ρ x ^ (-p + 1 + α) := by
      rw [← Real.rpow_add hρx]; congr 1; ring
    have hρ2 : ρ x ^ (-p + 1 - β - 1) * ρ x ^ (α + β) = (ρ x ^ (p - α))⁻¹ := by
      rw [← Real.rpow_add hρx, ← Real.rpow_neg hρx.le]; congr 1; ring
    have hcb : c * (-p + 1 - β) = -(p * hardyBestCoeff p β) := by
      rw [hc_eq]; field_simp; ring
    rw [div_eq_mul_inv]
    calc c * (ρ x ^ (-p + 1 - β) * inner ℝ (mgradient I (fun y ↦ |u y| ^ p) x)
              (pGradientField I p ρ x) +
            |u x| ^ p * ((-p + 1 - β) * ρ x ^ (-p + 1 - β - 1)) * ‖mgradient I ρ x‖ ^ p) *
            ρ x ^ (α + β)
        = c * (inner ℝ (mgradient I (fun y ↦ |u y| ^ p) x) (pGradientField I p ρ x) *
            (ρ x ^ (-p + 1 - β) * ρ x ^ (α + β))) +
          (c * (-p + 1 - β)) * (‖mgradient I ρ x‖ ^ p *
            (ρ x ^ (-p + 1 - β - 1) * ρ x ^ (α + β)) * |u x| ^ p) := by ring
      _ = _ := by rw [hρ1, hρ2, hcb]; ring
  rw [setIntegral_congr_fun hΩ.measurableSet hpt]
  have hint1 : IntegrableOn (fun x ↦ c * (inner ℝ (mgradient I (fun y ↦ |u y| ^ p) x)
      (pGradientField I p ρ x) * ρ x ^ (-p + 1 + α))) Ω (riemannianVolume I M) := by
    refine integrableOn_of_isCc1On_of_continuousAt hup (fun x hx ↦ ?_) (fun x hx ↦ by
      rw [mgradient_eq_zero_of_notMem_tsupport I hx, inner_zero_left, zero_mul, mul_zero])
    have hρc := hρ.contMDiffAt (hΩ.mem_nhds hx)
    have heq : (fun y ↦ c * (inner ℝ (mgradient I (fun z ↦ |u z| ^ p) y)
          (pGradientField I p ρ y) * ρ y ^ (-p + 1 + α))) =
        fun y ↦ c * ((‖mgradient I ρ y‖ ^ (p - 2) *
          inner ℝ (mgradient I ρ y) (mgradient I (fun z ↦ |u z| ^ p) y)) * ρ y ^ (-p + 1 + α)) :=
      funext fun y ↦ by rw [pGradientField_apply, real_inner_smul_right, real_inner_comm]
    rw [heq]
    exact continuousAt_const.mul ((continuousAt_norm_rpow_mul_inner_mgradient hp hρc
      (hup.contMDiff x)).mul (hρc.continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne')))
  have hint2 : IntegrableOn (fun x ↦ (p * hardyBestCoeff p β) *
      ((‖mgradient I ρ x‖ ^ p / ρ x ^ (p - α)) * |u x| ^ p)) Ω (riemannianVolume I M) := by
    refine integrableOn_of_isCc1On_of_continuousAt hup (fun x hx ↦ ?_) (fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, mul_zero])
    have hρc := hρ.contMDiffAt (hΩ.mem_nhds hx)
    exact continuousAt_const.mul ((((continuousAt_norm_mgradient_of_contMDiffAt hρc).rpow_const
      (Or.inr (by linarith))).div (hρc.continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))
      (Real.rpow_pos_of_pos (hρ_pos x hx) _).ne').mul hup.continuous.continuousAt)
  rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul, hc_eq, mul_assoc]
  rw [weakSuperharmonicWeight_iff] at hsup
  have hweak := hsup (fun x ↦ |u x| ^ p) hup (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
  nlinarith

/-! ### Theorem 1 (`\label{hardy1}`, `main.tex:162-174`) -/

/-- **Theorem 1** (`\label{hardy1}`, `main.tex:162-174`): weighted Hardy inequality on an open
domain $\Omega$ in a Riemannian manifold $(M, g)$ for all $u \in C_c^1(\Omega)$. -/
theorem theorem1_hardy_inequality_cc1 {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ} (hp : 1 < p)
    {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    hardyBestCoeff p β *
      ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α
        ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
  let X : (x : M) → TangentSpace I x := fun x ↦
    ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x
  let Y : (x : M) → TangentSpace I x := fun x ↦
    (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x
  have hcross := hardy_cross_term_nonneg hΩ hp hu hρ hρ_pos hsup
  have hint_lhs := integrableOn_weighted_grad_rpow hΩ α hp hρ hρ_pos hu
  have hint_rhs := (integrableOn_weighted_hardy_rhs hΩ α hp hρ hρ_pos hu).const_mul
    (hardyBestCoeff p β)
  have hint_cross := integrableOn_hardy_cross hΩ α β hp hρ hρ_pos hu
  have hmono : ∫ x in Ω, p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α
        ∂riemannianVolume I M ≤
      ∫ x in Ω, (‖mgradient I u x‖ ^ p * ρ x ^ α -
        hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α))
        ∂riemannianVolume I M := by
    refine MeasureTheory.setIntegral_mono_on hint_cross (hint_lhs.sub hint_rhs)
      hΩ.measurableSet fun x hx ↦ ?_
    have hρx : 0 < ρ x := hρ_pos x hx
    have hdecomp := mgradient_eq_decomp hΩ β hp hu hρ hρ_pos hx
    have hvec := lemma7_p_estimate_general (I := I) hp x (X x) (Y x)
    have hnormX : ‖X x‖ ^ p * ρ x ^ α =
        hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α) := by
      simp only [X, norm_smul, Real.norm_eq_abs]
      rw [norm_hardyX_rpow_mul hp hρx (norm_nonneg _), mul_assoc]
    have hXY : X x + Y x = mgradient I u x := hdecomp.symm
    rw [hXY] at hvec
    have hmul := mul_le_mul_of_nonneg_right hvec (Real.rpow_nonneg hρx.le α)
    rw [sub_mul, hnormX] at hmul
    exact hmul
  rw [integral_sub hint_lhs hint_rhs, integral_const_mul] at hmono
  linarith

/-- **Theorem 1** (`\label{hardy1}`, `main.tex:169-173`): density closure from $C_c^1(\Omega)$ to
any limit function $u$ approximated by $u_n \in C_c^1(\Omega)$ via Fatou's lemma. -/
theorem theorem1_hardy_inequality_lintegral_of_approx {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) {ρ : M → ℝ} (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ) {u : M → ℝ} {L : ℝ≥0∞}
    (un : ℕ → M → ℝ) (hun : ∀ n, IsCc1On I Ω (un n))
    (hae : ∀ᵐ x ∂(riemannianVolume I M).restrict Ω, Tendsto (fun n ↦ un n x) atTop (𝓝 (u x)))
    (hgrad : Tendsto (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
      ∂riemannianVolume I M) atTop (𝓝 L)) :
    ENNReal.ofReal (hardyBestCoeff p β) *
      ∫⁻ x in Ω, ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α)
        ∂riemannianVolume I M ≤ L := by
  let μ := (riemannianVolume I M).restrict Ω
  let f : ℕ → M → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal ((|un n x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α)
  let fLim : M → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α)
  have hf_meas : ∀ n, AEMeasurable (f n) μ := fun n ↦
    (integrableOn_weighted_hardy_rhs hΩ α hp hρ hρ_pos
      (hun n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hliminf_eq : fLim =ᵐ[μ] fun x ↦ liminf (fun n ↦ f n x) atTop := by
    filter_upwards [hae] with x hx
    have hpow := hx.abs.rpow_const (Or.inr (by linarith : 0 ≤ p))
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hpow.mul_const _).div_const _).mul_const _)).liminf_eq.symm
  have hfatou : ∫⁻ x, fLim x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := by
    rw [lintegral_congr_ae hliminf_eq]
    exact MeasureTheory.lintegral_liminf_le' hf_meas
  have hbound : ∀ n, ENNReal.ofReal (hardyBestCoeff p β) * ∫⁻ x, f n x ∂μ ≤
      ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
        ∂riemannianVolume I M := fun n ↦ by
    have h1 := theorem1_hardy_inequality_cc1 hΩ hp hρ hρ_pos hsup (hun n)
    have hL_eq : ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
        ∂riemannianVolume I M =
        ENNReal.ofReal (∫ x in Ω, ‖mgradient I (un n) x‖ ^ p * ρ x ^ α ∂riemannianVolume I M) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_weighted_grad_rpow hΩ α hp hρ hρ_pos (hun n))
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (hρ_pos x hx).le α)))).symm
    have hR_eq : ∫⁻ x, f n x ∂μ =
        ENNReal.ofReal (∫ x in Ω, (|un n x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ α
          ∂riemannianVolume I M) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_weighted_hardy_rhs hΩ α hp hρ hρ_pos (hun n))
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
          mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
            (Real.rpow_nonneg (norm_nonneg _) p)) (Real.rpow_nonneg (hρ_pos x hx).le p))
            (Real.rpow_nonneg (hρ_pos x hx).le α)))).symm
    rw [hL_eq, hR_eq, ← ENNReal.ofReal_mul (hardyBestCoeff_nonneg (by linarith) β)]
    exact ENNReal.ofReal_le_ofReal h1
  calc ENNReal.ofReal (hardyBestCoeff p β) * ∫⁻ x, fLim x ∂μ
      ≤ ENNReal.ofReal (hardyBestCoeff p β) * liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop :=
        mul_le_mul_right hfatou _
    _ = liminf (fun n ↦ ENNReal.ofReal (hardyBestCoeff p β) * ∫⁻ x, f n x ∂μ) atTop :=
        (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
    _ ≤ liminf (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
          ∂riemannianVolume I M) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hbound)
    _ = L := hgrad.liminf_eq

/-! ### Shared remainder lower bound `\eqref{eq2}` (`main.tex:416-439`) for Theorem 2 -/

private theorem weighted_grad_rpow_ge_remainder {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
    ∫ x in Ω, (V x / hardyConstantC p) * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) ∂riemannianVolume I M := by
  intro w
  have hp0 : 0 < p := by linarith
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  have hup : IsCc1On I Ω (fun x ↦ |u x| ^ p) := hu.abs_rpow hp
  let ψ : M → ℝ := fun x ↦ w x * φ x ^ (-1 : ℝ)
  have hψ : IsCc1On I Ω ψ := isCc1On_mul_rpow_of_pos hΩ hw hφ hφ_pos (-1)
  have hψp : IsCc1On I Ω (fun x ↦ |ψ x| ^ p) := hψ.abs_rpow hp
  have hpt : ∀ x ∈ Ω,
      inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ |u y| ^ p) x) *
          φ x ^ (-p + 1) * ρ x ^ α -
        (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p)) -
        (p - 1 + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
          |u x| ^ p * φ x ^ (-p + 1) * ρ x ^ (-1 + α)) ≤
        ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) := fun x hx ↦ by
    have hρx : 0 < ρ x := hρ_pos x hx
    have hφx : 0 < φ x := hφ_pos x hx
    have hρd : MDifferentiableAt I 𝓘(ℝ) ρ x :=
      (hρ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hφd : MDifferentiableAt I 𝓘(ℝ) φ x :=
      (hφ.contMDiffAt (hΩ.mem_nhds hx)).mdifferentiableAt one_ne_zero
    have hw_eq : w =ᶠ[𝓝 x] fun y ↦ ψ y * φ y := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      simp only [ψ, mul_assoc, Real.rpow_neg_one, inv_mul_cancel₀ (hφ_pos y hy).ne', mul_one]
    have hgrad_w : mgradient I w x =
        ψ x • mgradient I φ x + φ x • mgradient I ψ x := by
      have h1 : mgradient I w x = mgradient I (fun y ↦ ψ y * φ y) x := by
        apply ext_inner_right ℝ; intro v
        rw [inner_mgradient, inner_mgradient, hw_eq.mvfderiv_eq]
      rw [h1, mgradient_mul_apply (hψ.mdifferentiable x) hφd]
    have hvec := lemma7_p_estimate_general (I := I) hp x
      (ψ x • mgradient I φ x) (φ x • mgradient I ψ x)
    rw [← hgrad_w] at hvec
    have hstep1 : (‖ψ x • mgradient I φ x‖ ^ p +
          p * ‖ψ x • mgradient I φ x‖ ^ (p - 2) *
            inner ℝ (ψ x • mgradient I φ x) (φ x • mgradient I ψ x)) *
          ρ x ^ (p - 1 + α + β) ≤
        ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hρx.le _)
    have hgrad_ψp : mgradient I (fun y ↦ |ψ y| ^ p) x =
        (p * |ψ x| ^ (p - 2) * ψ x) • mgradient I ψ x :=
      mgradient_abs_rpow (hψ.mdifferentiable x) hp
    have hφψp_eq : (fun y ↦ φ y * |ψ y| ^ p) =ᶠ[𝓝 x]
        fun y ↦ |u y| ^ p * (φ y ^ (-p + 1) * ρ y ^ (-p + 1 - β)) := by
      filter_upwards [hΩ.mem_nhds hx] with y hy
      have hρy := hρ_pos y hy
      have hφy := hφ_pos y hy
      have hψabs : |ψ y| ^ p = |u y| ^ p * ρ y ^ (-p + 1 - β) * φ y ^ (-p) := by
        simp only [ψ, w, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hρy _),
          abs_of_pos (Real.rpow_pos_of_pos hφy _)]
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hφy.le _),
          Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hρy.le _),
          ← Real.rpow_mul hρy.le, ← Real.rpow_mul hφy.le, div_mul_cancel₀ _ hp0.ne', neg_one_mul]
      have hφpow : φ y * φ y ^ (-p) = φ y ^ (-p + 1) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (φ y)]
        rw [← Real.rpow_add hφy, add_comm]
      rw [hψabs]
      calc φ y * (|u y| ^ p * ρ y ^ (-p + 1 - β) * φ y ^ (-p))
          = |u y| ^ p * ((φ y * φ y ^ (-p)) * ρ y ^ (-p + 1 - β)) := by ring
        _ = |u y| ^ p * (φ y ^ (-p + 1) * ρ y ^ (-p + 1 - β)) := by rw [hφpow]
    have hgrad_prod1 : mgradient I (fun y ↦ φ y * |ψ y| ^ p) x =
        φ x • mgradient I (fun y ↦ |ψ y| ^ p) x + |ψ x| ^ p • mgradient I φ x :=
      mgradient_mul_apply hφd (hψp.mdifferentiable x)
    have hgrad_prod2 : mgradient I (fun y ↦ φ y * |ψ y| ^ p) x =
        (φ x ^ (-p + 1) * ρ x ^ (-p + 1 - β)) • mgradient I (fun y ↦ |u y| ^ p) x +
        (|u x| ^ p * ((-p + 1) * φ x ^ (-p) * ρ x ^ (-p + 1 - β))) • mgradient I φ x +
        (|u x| ^ p * (φ x ^ (-p + 1) * ((-p + 1 - β) * ρ x ^ (-p - β)))) • mgradient I ρ x := by
      have h1 : mgradient I (fun y ↦ φ y * |ψ y| ^ p) x =
          mgradient I (fun y ↦ |u y| ^ p * (φ y ^ (-p + 1) * ρ y ^ (-p + 1 - β))) x := by
        apply ext_inner_right ℝ; intro v
        rw [inner_mgradient, inner_mgradient, hφψp_eq.mvfderiv_eq]
      have h2 : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ φ y ^ (-p + 1) * ρ y ^ (-p + 1 - β)) x :=
        (mdifferentiableAt_rpow_of_pos hφd hφx (-p + 1)).mul
          (mdifferentiableAt_rpow_of_pos hρd hρx (-p + 1 - β))
      rw [h1, mgradient_mul_apply (hup.mdifferentiable x) h2,
        mgradient_mul_apply (mdifferentiableAt_rpow_of_pos hφd hφx (-p + 1))
          (mdifferentiableAt_rpow_of_pos hρd hρx (-p + 1 - β)),
        mgradient_rpow_of_pos hφd hφx (-p + 1), mgradient_rpow_of_pos hρd hρx (-p + 1 - β),
        smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        show -p + 1 - 1 = -p by ring, show -p + 1 - β - 1 = -p - β by ring]
      module
    have hinner_eq :
        (‖ψ x • mgradient I φ x‖ ^ p +
          p * ‖ψ x • mgradient I φ x‖ ^ (p - 2) *
            inner ℝ (ψ x • mgradient I φ x) (φ x • mgradient I ψ x)) *
          ρ x ^ (p - 1 + α + β) =
        inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ φ y * |ψ y| ^ p) x) *
          ρ x ^ (p - 1 + α + β) := by
      conv_rhs =>
        rw [hgrad_prod1, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          inner_pGradientField_self I hp φ x, hgrad_ψp, real_inner_smul_right,
          pGradientField_apply, real_inner_smul_left]
      rw [norm_smul, Real.norm_eq_abs,
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
        Real.mul_rpow (abs_nonneg _) (norm_nonneg _),
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [hinner_eq, hgrad_prod2, inner_add_right, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      inner_pGradientField_self I hp φ x] at hstep1
    have hρ1 : ρ x ^ (-p + 1 - β) * ρ x ^ (p - 1 + α + β) = ρ x ^ α := by
      rw [← Real.rpow_add hρx]; congr 1; ring
    have hρ2 : ρ x ^ (-p - β) * ρ x ^ (p - 1 + α + β) = ρ x ^ (-1 + α) := by
      rw [← Real.rpow_add hρx]; congr 1; ring
    have heq_lhs :
        (φ x ^ (-p + 1) * ρ x ^ (-p + 1 - β) *
              inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ |u y| ^ p) x) +
            |u x| ^ p * ((-p + 1) * φ x ^ (-p) * ρ x ^ (-p + 1 - β)) * ‖mgradient I φ x‖ ^ p +
            |u x| ^ p * (φ x ^ (-p + 1) * ((-p + 1 - β) * ρ x ^ (-p - β))) *
              inner ℝ (pGradientField I p φ x) (mgradient I ρ x)) *
          ρ x ^ (p - 1 + α + β) =
        inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ |u y| ^ p) x) *
            φ x ^ (-p + 1) * ρ x ^ α -
          (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p)) -
          (p - 1 + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
            |u x| ^ p * φ x ^ (-p + 1) * ρ x ^ (-1 + α)) := by
      calc _ = inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ |u y| ^ p) x) *
                φ x ^ (-p + 1) * (ρ x ^ (-p + 1 - β) * ρ x ^ (p - 1 + α + β)) -
              (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p *
                (ρ x ^ (-p + 1 - β) * ρ x ^ (p - 1 + α + β)) * φ x ^ (-p)) -
              (p - 1 + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
                |u x| ^ p * φ x ^ (-p + 1) * (ρ x ^ (-p - β) * ρ x ^ (p - 1 + α + β))) := by ring
        _ = _ := by rw [hρ1, hρ2]
    linarith
  have hcont_pgrad : ∀ {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) 1 f Ω) {x : M} (hx : x ∈ Ω),
      ContinuousAt (fun y ↦ inner ℝ (pGradientField I p φ y) (mgradient I f y)) x := by
    intro f hf x hx
    have heq : (fun y ↦ inner ℝ (pGradientField I p φ y) (mgradient I f y)) =
        fun y ↦ ‖mgradient I φ y‖ ^ (p - 2) * inner ℝ (mgradient I φ y) (mgradient I f y) :=
      funext fun y ↦ by rw [pGradientField_apply, real_inner_smul_left]
    rw [heq]
    exact continuousAt_norm_rpow_mul_inner_mgradient hp (hφ.contMDiffAt (hΩ.mem_nhds hx))
      (hf.contMDiffAt (hΩ.mem_nhds hx))
  have hint1 : IntegrableOn (fun x ↦ inner ℝ (pGradientField I p φ x)
      (mgradient I (fun y ↦ |u y| ^ p) x) * φ x ^ (-p + 1) * ρ x ^ α) Ω (riemannianVolume I M) :=
    integrableOn_of_isCc1On_of_continuousAt hup
      (fun x hx ↦ ((hcont_pgrad hup.contMDiff.contMDiffOn hx).mul
        ((hφ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
          (Or.inl (hφ_pos x hx).ne'))).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by
        rw [mgradient_eq_zero_of_notMem_tsupport I hx, inner_zero_right, zero_mul, zero_mul])
  have hint2 : IntegrableOn (fun x ↦ (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p *
      ρ x ^ α * φ x ^ (-p))) Ω (riemannianVolume I M) :=
    integrableOn_of_isCc1On_of_continuousAt hup
      (fun x hx ↦ continuousAt_const.mul (((((continuousAt_norm_mgradient_of_contMDiffAt
        (hφ.contMDiffAt (hΩ.mem_nhds hx))).rpow_const (Or.inr (by linarith))).mul
        hup.continuous.continuousAt).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))).mul
        ((hφ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hφ_pos x hx).ne'))))
      (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, zero_mul, mul_zero])
  have hint3 : IntegrableOn (fun x ↦ (p - 1 + β) * (inner ℝ (pGradientField I p φ x)
      (mgradient I ρ x) * |u x| ^ p * φ x ^ (-p + 1) * ρ x ^ (-1 + α))) Ω (riemannianVolume I M) :=
    integrableOn_of_isCc1On_of_continuousAt hup
      (fun x hx ↦ continuousAt_const.mul ((((hcont_pgrad hρ hx).mul
        hup.continuous.continuousAt).mul
        ((hφ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hφ_pos x hx).ne'))).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne'))))
      (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, mul_zero, zero_mul, zero_mul, mul_zero])
  have hint12 : IntegrableOn (fun x ↦ inner ℝ (pGradientField I p φ x)
      (mgradient I (fun y ↦ |u y| ^ p) x) * φ x ^ (-p + 1) * ρ x ^ α -
      (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p))) Ω
      (riemannianVolume I M) := hint1.sub hint2
  have hintW := integrableOn_weighted_grad_rpow hΩ (p - 1 + α + β) hp hρ hρ_pos hw
  have hmono : ∫ x in Ω, (inner ℝ (pGradientField I p φ x) (mgradient I (fun y ↦ |u y| ^ p) x) *
          φ x ^ (-p + 1) * ρ x ^ α -
        (p - 1) * (‖mgradient I φ x‖ ^ p * |u x| ^ p * ρ x ^ α * φ x ^ (-p)) -
        (p - 1 + β) * (inner ℝ (pGradientField I p φ x) (mgradient I ρ x) *
          |u x| ^ p * φ x ^ (-p + 1) * ρ x ^ (-1 + α))) ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) ∂riemannianVolume I M :=
    MeasureTheory.setIntegral_mono_on (hint12.sub hint3) hintW hΩ.measurableSet hpt
  rw [integral_sub hint12 hint3, integral_sub hint1 hint2,
    integral_const_mul, integral_const_mul] at hmono
  rw [weakRemainderSubsolution_iff] at hode
  exact (hode (fun x ↦ |u x| ^ p) hup (fun x _ ↦ Real.rpow_nonneg (abs_nonneg _) p)).trans hmono

private theorem hardy_remainder_bound_of_scaled {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp1 : 1 < p) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M ≤
      hardyConstantC p *
        ∫ x in Ω, ‖mgradient I (fun y ↦ u y * ρ y ^ ((-p + 1 - β) / p)) x‖ ^ p *
          ρ x ^ (p - 1 + α + β) ∂riemannianVolume I M := by
  have hCpos : 0 < hardyConstantC p := hardyConstantC_pos hp1
  have hrem := weighted_grad_rpow_ge_remainder hΩ hp1 hρ hρ_pos hφ hφ_pos hode hu
  have hmul := mul_le_mul_of_nonneg_left hrem hCpos.le
  have hVeq : hardyConstantC p *
      ∫ x in Ω, (V x / hardyConstantC p) * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M =
      ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by field_simp [hCpos.ne']
  rwa [hVeq] at hmul

/-! ### Theorem 2 (`\label{main}`, `main.tex:175-198`): Superquadratic and Subquadratic Cases -/

/-- **Theorem 2, superquadratic case ($p \ge 2$)** (`\label{main}`, `main.tex:175-198, 400-440`). -/
theorem theorem2_improved_hardy_cc1_of_two_le {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 2 ≤ p) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    hardyBestCoeff p β *
        ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
          ∂riemannianVolume I M +
      ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  have hp1 : 1 < p := by linarith
  have hrem := hardy_remainder_bound_of_scaled hΩ hp1 hρ hρ_pos hφ hφ_pos hode hu
  have hcross := hardy_cross_term_nonneg hΩ hp1 hu hρ hρ_pos hsup
  let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
  let X : (x : M) → TangentSpace I x := fun x ↦
    ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x
  let Y : (x : M) → TangentSpace I x := fun x ↦ (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  have hint_lhs := integrableOn_weighted_grad_rpow hΩ α hp1 hρ hρ_pos hu
  have hint_rhs := (integrableOn_weighted_hardy_rhs_abs hΩ α hp1 hρ hρ_pos hu).const_mul
    (hardyBestCoeff p β)
  have hint_W := (integrableOn_weighted_grad_rpow hΩ (p - 1 + α + β) hp1 hρ hρ_pos hw).const_mul
    (hardyConstantC p)
  have hint_cross := integrableOn_hardy_cross hΩ α β hp1 hρ hρ_pos hu
  have hmono : ∫ x in Ω, (hardyConstantC p * (‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β)) +
        p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α) ∂riemannianVolume I M ≤
      ∫ x in Ω, (‖mgradient I u x‖ ^ p * ρ x ^ α -
        hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α))
        ∂riemannianVolume I M := by
    refine MeasureTheory.setIntegral_mono_on (hint_W.add hint_cross) (hint_lhs.sub hint_rhs)
      hΩ.measurableSet fun x hx ↦ ?_
    have hρx : 0 < ρ x := hρ_pos x hx
    have hdecomp := mgradient_eq_decomp hΩ β hp1 hu hρ hρ_pos hx
    have hvec := lemma7_p_estimate_of_two_le (I := I) hp x (X x) (Y x)
    have hnormX : ‖X x‖ ^ p * ρ x ^ α =
        hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) := by
      simp only [X, norm_smul, Real.norm_eq_abs, abs_of_pos hρx]
      rw [norm_hardyX_rpow_mul hp1 hρx (norm_nonneg _), mul_assoc]
    have hnormY : ‖Y x‖ ^ p * ρ x ^ α = ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) := by
      simp only [Y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρx _)]
      rw [Real.mul_rpow (Real.rpow_nonneg hρx.le _) (norm_nonneg _),
        ← Real.rpow_mul hρx.le, div_mul_cancel₀ _ (by linarith : p ≠ 0), mul_assoc,
        mul_comm (‖mgradient I w x‖ ^ p), ← mul_assoc, ← Real.rpow_add hρx,
        show p - 1 + β + α = p - 1 + α + β by ring, mul_comm]
    have hXY : X x + Y x = mgradient I u x := hdecomp.symm
    rw [hXY] at hvec
    have hmul := mul_le_mul_of_nonneg_right hvec (Real.rpow_nonneg hρx.le α)
    rw [add_mul, sub_mul, hnormX, mul_assoc, hnormY] at hmul
    exact hmul
  rw [integral_add hint_W hint_cross, integral_sub hint_lhs hint_rhs, integral_const_mul,
    integral_const_mul] at hmono
  linarith

/-- **Theorem 2, subquadratic case ($1 < p < 2$)** (`\label{main}`, `main.tex:175-198, 442-488`),
using the repaired `WeakSubquadraticWeight` condition (`main.tex:219-220, 468`). -/
theorem theorem2_improved_hardy_cc1_of_lt_two {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : WeakSubquadraticWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    hardyBestCoeff p β *
        ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
          ∂riemannianVolume I M +
      ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  have hp0 : 0 < p := by linarith
  have hrem := hardy_remainder_bound_of_scaled hΩ hp1 hρ hρ_pos hφ hφ_pos hode hu
  let w : M → ℝ := fun x ↦ u x * ρ x ^ ((-p + 1 - β) / p)
  let X : (x : M) → TangentSpace I x := fun x ↦
    ((p - 1 + β) / p * w x * ρ x ^ (-(1 - β) / p)) • mgradient I ρ x
  let Y : (x : M) → TangentSpace I x := fun x ↦ (ρ x ^ ((p - 1 + β) / p)) • mgradient I w x
  have hw : IsCc1On I Ω w := isCc1On_mul_rpow_of_pos hΩ hu hρ hρ_pos ((-p + 1 - β) / p)
  by_cases hβ : p - 1 + β = 0
  · have hw_eq : ∀ x ∈ Ω, w x = u x := fun x hx ↦ by
      simp only [w, show -p + 1 - β = -(p - 1 + β) by ring, hβ, neg_zero, zero_div,
        Real.rpow_zero, mul_one]
    have hgrad_eq : ∀ x ∈ Ω, mgradient I w x = mgradient I u x := fun x hx ↦ by
      have hev : w =ᶠ[𝓝 x] u := Filter.eventually_of_mem (hΩ.mem_nhds hx) hw_eq
      apply ext_inner_right ℝ; intro v
      rw [inner_mgradient, inner_mgradient, hev.mvfderiv_eq]
    have hW_eq : ∫ x in Ω, ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) ∂riemannianVolume I M =
        ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M :=
      setIntegral_congr_fun hΩ.measurableSet fun x hx ↦ by
        rw [hgrad_eq x hx, show p - 1 + α + β = α + (p - 1 + β) by ring, hβ, add_zero]
    have hW_nonneg : 0 ≤ ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M :=
      setIntegral_nonneg hΩ.measurableSet fun x hx ↦
        mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (hρ_pos x hx).le α)
    have hCle : hardyConstantC p ≤ 1 := hardyConstantC_le_one hp1
    have hcoeff0 : hardyBestCoeff p β = 0 := by
      rw [hardyBestCoeff_def, hβ, abs_zero, zero_div, Real.zero_rpow hp0.ne']
    rw [hcoeff0, zero_mul, zero_add]
    rw [hW_eq] at hrem
    nlinarith
  have hcross := hardy_cross_term_nonneg hΩ hp1 hu hρ hρ_pos hsup
  let D : M → ℝ := fun x ↦ |p - 1 + β| * |w x| * ρ x ^ (-1 : ℝ) * ‖mgradient I ρ x‖ +
    p * ‖mgradient I w x‖
  let A : M → ℝ := fun x ↦ ρ x ^ (p - 1 + α + β) * (‖mgradient I w x‖ ^ 2 / D x ^ (2 - p))
  let μ := (riemannianVolume I M).restrict Ω
  have hD_nonneg : ∀ x ∈ Ω, 0 ≤ D x := fun x hx ↦
    add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (Real.rpow_nonneg (hρ_pos x hx).le _)) (norm_nonneg _))
      (mul_nonneg hp0.le (norm_nonneg _))
  have hA_nonneg : ∀ x ∈ Ω, 0 ≤ A x := fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (hρ_pos x hx).le _)
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg (hD_nonneg x hx) _))
  have hA_le : ∀ x ∈ Ω, A x ≤ p ^ (p - 2) * (‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β)) :=
    fun x hx ↦ by
      have hρx := hρ_pos x hx
      by_cases hgw : ‖mgradient I w x‖ = 0
      · simp only [A, hgw, sq, mul_zero, zero_div, Real.zero_rpow hp0.ne', zero_mul, le_refl]
      · have hgwpos : 0 < ‖mgradient I w x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgw)
        have hDge : p * ‖mgradient I w x‖ ≤ D x := by
          simp only [D]
          have hterm0 : 0 ≤ |p - 1 + β| * |w x| * ρ x ^ (-1 : ℝ) * ‖mgradient I ρ x‖ :=
            mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (Real.rpow_nonneg hρx.le _)) (norm_nonneg _)
          linarith
        have hDpow : (p * ‖mgradient I w x‖) ^ (2 - p) ≤ D x ^ (2 - p) :=
          Real.rpow_le_rpow (by positivity) hDge (by linarith)
        have hdiv : ‖mgradient I w x‖ ^ 2 / D x ^ (2 - p) ≤
            ‖mgradient I w x‖ ^ 2 / (p * ‖mgradient I w x‖) ^ (2 - p) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (Real.rpow_pos_of_pos (by positivity) _) hDpow
        have hsimp : ‖mgradient I w x‖ ^ 2 / (p * ‖mgradient I w x‖) ^ (2 - p) =
            p ^ (p - 2) * ‖mgradient I w x‖ ^ p := by
          rw [Real.mul_rpow hp0.le hgwpos.le,
            show ‖mgradient I w x‖ ^ 2 = ‖mgradient I w x‖ ^ (2 : ℝ) by
              rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
            div_mul_eq_div_div, div_right_comm, ← Real.rpow_sub hgwpos,
            show (2 : ℝ) - (2 - p) = p by ring, div_eq_mul_inv, ← Real.rpow_neg hp0.le,
            show -(2 - p) = p - 2 by ring, mul_comm]
        rw [hsimp] at hdiv
        have hmul := mul_le_mul_of_nonneg_left hdiv (Real.rpow_nonneg hρx.le (p - 1 + α + β))
        simpa only [A, mul_left_comm, mul_comm] using hmul
  have hintW := integrableOn_weighted_grad_rpow hΩ (p - 1 + α + β) hp1 hρ hρ_pos hw
  have hintA : IntegrableOn A Ω (riemannianVolume I M) := by
    have hρm : ContinuousOn (fun x ↦ ρ x ^ (p - 1 + α + β)) Ω := fun x hx ↦
      ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
        (Or.inl (hρ_pos x hx).ne')).continuousWithinAt
    have hgmw : ContinuousOn (fun x ↦ ‖mgradient I w x‖) Ω := fun x hx ↦
      (continuousAt_norm_mgradient_of_contMDiffAt (hw.contMDiff x)).continuousWithinAt
    have hDm : ContinuousOn D Ω := fun x hx ↦
      ((((continuousAt_const.mul hw.continuous.abs.continuousAt).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
          (Or.inl (hρ_pos x hx).ne'))).mul
        (continuousAt_norm_mgradient_of_contMDiffAt (hρ.contMDiffAt (hΩ.mem_nhds hx)))).add
        (continuousAt_const.mul
          (continuousAt_norm_mgradient_of_contMDiffAt (hw.contMDiff x)))).continuousWithinAt
    have hmeasA : AEStronglyMeasurable A μ :=
      ((hρm.aestronglyMeasurable hΩ.measurableSet).aemeasurable.mul
        (((hgmw.pow 2).aestronglyMeasurable hΩ.measurableSet).aemeasurable.div
          ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 - p)).measurable.comp_aemeasurable
            (hDm.aestronglyMeasurable hΩ.measurableSet).aemeasurable))).aestronglyMeasurable
    refine (hintW.const_mul (p ^ (p - 2))).mono' hmeasA
      ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦ ?_))
    rw [Real.norm_of_nonneg (hA_nonneg x hx)]
    exact hA_le x hx
  have hint_lhs := integrableOn_weighted_grad_rpow hΩ α hp1 hρ hρ_pos hu
  have hint_rhs := (integrableOn_weighted_hardy_rhs_abs hΩ α hp1 hρ hρ_pos hu).const_mul
    (hardyBestCoeff p β)
  have hint_cross := integrableOn_hardy_cross hΩ α β hp1 hρ hρ_pos hu
  -- Step 1: Equation (eq4) (`main.tex:443-452`)
  have heq4 : (p ^ (3 - p) * (p - 1) / 2) * ∫ x in Ω, A x ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M -
        hardyBestCoeff p β *
          ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
            ∂riemannianVolume I M := by
    have hmono : ∫ x in Ω, ((p ^ (3 - p) * (p - 1) / 2) * A x +
          p * ‖X x‖ ^ (p - 2) * inner ℝ (X x) (Y x) * ρ x ^ α) ∂riemannianVolume I M ≤
        ∫ x in Ω, (‖mgradient I u x‖ ^ p * ρ x ^ α -
          hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α))
          ∂riemannianVolume I M := by
      refine MeasureTheory.setIntegral_mono_on
        ((hintA.const_mul (p ^ (3 - p) * (p - 1) / 2)).add hint_cross) (hint_lhs.sub hint_rhs)
        hΩ.measurableSet fun x hx ↦ ?_
      have hρx : 0 < ρ x := hρ_pos x hx
      have hdecomp := mgradient_eq_decomp hΩ β hp1 hu hρ hρ_pos hx
      have hvec := lemma7_p_estimate_of_le_two (I := I) hp1.le hp2.le x (X x) (Y x)
      have hnormX : ‖X x‖ ^ p * ρ x ^ α =
          hardyBestCoeff p β * ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) := by
        simp only [X, norm_smul, Real.norm_eq_abs, abs_of_pos hρx]
        rw [norm_hardyX_rpow_mul hp1 hρx (norm_nonneg _), mul_assoc]
      have hterm1 : (p * (p - 1) / 2) * (‖Y x‖ ^ 2 / (‖X x‖ + ‖Y x‖) ^ (2 - p)) * ρ x ^ α =
          (p ^ (3 - p) * (p - 1) / 2) * A x := by
        have hsum : ‖X x‖ + ‖Y x‖ = (ρ x ^ ((p - 1 + β) / p) / p) * D x := by
          simp only [X, Y, D, norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos hp0,
            abs_of_pos (Real.rpow_pos_of_pos hρx _)]
          have hρid : ρ x ^ ((p - 1 + β) / p) * ρ x ^ (-1 : ℝ) = ρ x ^ (-(1 - β) / p) := by
            rw [← Real.rpow_add hρx]; congr 1; field_simp; ring
          rw [mul_add]
          congr 1
          · calc |p - 1 + β| / p * |w x| * ρ x ^ (-(1 - β) / p) * ‖mgradient I ρ x‖
                = |p - 1 + β| / p * |w x| * (ρ x ^ ((p - 1 + β) / p) * ρ x ^ (-1 : ℝ)) *
                    ‖mgradient I ρ x‖ := by rw [hρid]
              _ = _ := by ring
          · field_simp [hp0.ne']
        have hYsq : ‖Y x‖ ^ 2 = ρ x ^ (2 * ((p - 1 + β) / p)) * ‖mgradient I w x‖ ^ 2 := by
          simp only [Y, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hρx _),
            mul_pow]
          rw [← Real.rpow_natCast (ρ x ^ _) 2, ← Real.rpow_mul hρx.le]
          simp only [Nat.cast_ofNat, mul_comm _ (2 : ℝ)]
        rw [hsum, hYsq, Real.mul_rpow (by positivity) (hD_nonneg x hx),
          Real.div_rpow (Real.rpow_nonneg hρx.le _) hp0.le, ← Real.rpow_mul hρx.le]
        have hρcomb : ρ x ^ (2 * ((p - 1 + β) / p)) / ρ x ^ ((p - 1 + β) / p * (2 - p)) *
            ρ x ^ α = ρ x ^ (p - 1 + α + β) := by
          rw [← Real.rpow_sub hρx, ← Real.rpow_add hρx]; congr 1; field_simp; ring
        have hpcomb2 : p * (p - 1) / 2 * p ^ (2 - p) = p ^ (3 - p) * (p - 1) / 2 := by
          have : p * p ^ (2 - p) = p ^ (3 - p) := by
            rw [← Real.rpow_one_add' hp0.le (by linarith : (1 : ℝ) + (2 - p) ≠ 0)]; congr 1; ring
          calc p * (p - 1) / 2 * p ^ (2 - p) = (p * p ^ (2 - p)) * (p - 1) / 2 := by ring
            _ = p ^ (3 - p) * (p - 1) / 2 := by rw [this]
        simp only [A]
        calc p * (p - 1) / 2 *
              (ρ x ^ (2 * ((p - 1 + β) / p)) * ‖mgradient I w x‖ ^ 2 /
                (ρ x ^ ((p - 1 + β) / p * (2 - p)) / p ^ (2 - p) * D x ^ (2 - p))) * ρ x ^ α
            = (p * (p - 1) / 2 * p ^ (2 - p)) *
              ((ρ x ^ (2 * ((p - 1 + β) / p)) / ρ x ^ ((p - 1 + β) / p * (2 - p)) * ρ x ^ α) *
                (‖mgradient I w x‖ ^ 2 / D x ^ (2 - p))) := by
                field_simp [(Real.rpow_pos_of_pos hp0 (2 - p)).ne',
                  (Real.rpow_pos_of_pos hρx ((p - 1 + β) / p * (2 - p))).ne']
          _ = _ := by rw [hpcomb2, hρcomb]
      have hXY : X x + Y x = mgradient I u x := hdecomp.symm
      rw [hXY] at hvec
      have hmul := mul_le_mul_of_nonneg_right hvec (Real.rpow_nonneg hρx.le α)
      rw [add_mul, sub_mul, hnormX, hterm1] at hmul
      exact hmul
    rw [integral_add (hintA.const_mul _) hint_cross, integral_sub hint_lhs hint_rhs,
      integral_const_mul, integral_const_mul] at hmono
    linarith
  -- Step 2: Equation (eq3) via Hölder's inequality and Theorem 1 on w (`main.tex:454-477`)
  set J : ℝ := ∫ x in Ω, ‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β) ∂riemannianVolume I M
  set K : ℝ := ∫ x in Ω, A x ∂riemannianVolume I M
  have hJ_nonneg : 0 ≤ J := setIntegral_nonneg hΩ.measurableSet fun x hx ↦
    mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p) (Real.rpow_nonneg (hρ_pos x hx).le _)
  have hK_nonneg : 0 ≤ K := setIntegral_nonneg hΩ.measurableSet hA_nonneg
  have hJK : hardyConstantC p * J ≤ (p ^ (3 - p) * (p - 1) / 2) * K := by
    by_cases hJ0 : J = 0
    · rw [hJ0, mul_zero]; exact mul_nonneg (by positivity) hK_nonneg
    have hJpos : 0 < J := lt_of_le_of_ne hJ_nonneg (Ne.symm hJ0)
    have hconj : Real.HolderConjugate (2 / p) (2 / (2 - p)) := by
      refine Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div hp0]; exact hp2, ?_⟩
      field_simp; ring
    have hD_int : IntegrableOn (fun x ↦ ρ x ^ (p - 1 + α + β) * D x ^ p) Ω
        (riemannianVolume I M) :=
      integrableOn_of_isCc1On_of_continuousAt hw
        (fun x hx ↦ ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
          (Or.inl (hρ_pos x hx).ne')).mul (((((continuousAt_const.mul
            hw.continuous.abs.continuousAt).mul
            ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
              (Or.inl (hρ_pos x hx).ne'))).mul
            (continuousAt_norm_mgradient_of_contMDiffAt (hρ.contMDiffAt (hΩ.mem_nhds hx)))).add
            (continuousAt_const.mul
              (continuousAt_norm_mgradient_of_contMDiffAt (hw.contMDiff x)))).rpow_const
            (Or.inr (by linarith))))
        (fun x hx ↦ by
          simp [D, image_eq_zero_of_notMem_tsupport hx, mgradient_eq_zero_of_notMem_tsupport I hx,
            Real.zero_rpow hp0.ne'])
    set M_D : ℝ := ∫ x in Ω, ρ x ^ (p - 1 + α + β) * D x ^ p ∂riemannianVolume I M
    have hMD_nonneg : 0 ≤ M_D := setIntegral_nonneg hΩ.measurableSet fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hρ_pos x hx).le _) (Real.rpow_nonneg (hD_nonneg x hx) p)
    have hholder : J ≤ K ^ (p / 2) * M_D ^ ((2 - p) / 2) := by
      let f_e : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (A x ^ (p / 2))
      let g_e : M → ℝ≥0∞ := fun x ↦
        ENNReal.ofReal ((ρ x ^ (p - 1 + α + β) * D x ^ p) ^ ((2 - p) / 2))
      have hfe : AEMeasurable f_e μ :=
        ((Real.continuous_rpow_const (by positivity : 0 ≤ p / 2)).measurable.comp_aemeasurable
          hintA.aestronglyMeasurable.aemeasurable).ennreal_ofReal
      have hge : AEMeasurable g_e μ :=
        ((Real.continuous_rpow_const (by linarith : 0 ≤ (2 - p) / 2)).measurable.comp_aemeasurable
          hD_int.aestronglyMeasurable.aemeasurable).ennreal_ofReal
      have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hconj hfe hge
      have hLHS : ∫⁻ x, (f_e * g_e) x ∂μ = ENNReal.ofReal J := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintW
          ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
            mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
              (Real.rpow_nonneg (hρ_pos x hx).le _)))]
        refine setLIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hρx := hρ_pos x hx
        simp only [Pi.mul_apply, f_e, g_e,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg (hA_nonneg x hx) _)]
        congr 1
        by_cases hgw : ‖mgradient I w x‖ = 0
        · simp only [A, hgw, sq, mul_zero, zero_div, Real.zero_rpow (by positivity : p / 2 ≠ 0),
            Real.zero_rpow hp0.ne', zero_mul]
        · have hgwpos : 0 < ‖mgradient I w x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hgw)
          have hDpos : 0 < D x := by
            have hterm0 : 0 ≤ |p - 1 + β| * |w x| * ρ x ^ (-1 : ℝ) * ‖mgradient I ρ x‖ :=
              mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                (Real.rpow_nonneg hρx.le _)) (norm_nonneg _)
            simp only [D]; nlinarith
          simp only [A]
          rw [Real.mul_rpow (Real.rpow_nonneg hρx.le _) (div_nonneg (sq_nonneg _)
                (Real.rpow_nonneg hDpos.le _)),
            Real.div_rpow (sq_nonneg _) (Real.rpow_nonneg hDpos.le _),
            Real.mul_rpow (Real.rpow_nonneg hρx.le _) (Real.rpow_nonneg hDpos.le _),
            ← Real.rpow_mul hρx.le, ← Real.rpow_mul hρx.le,
            ← Real.rpow_mul hDpos.le, ← Real.rpow_mul hDpos.le,
            show (‖mgradient I w x‖ ^ 2) ^ (p / 2) = ‖mgradient I w x‖ ^ p by
              rw [← Real.rpow_natCast ‖mgradient I w x‖ 2, ← Real.rpow_mul hgwpos.le]
              congr 1; ring]
          have hρsum : ρ x ^ ((p - 1 + α + β) * (p / 2)) *
              ρ x ^ ((p - 1 + α + β) * ((2 - p) / 2)) = ρ x ^ (p - 1 + α + β) := by
            rw [← Real.rpow_add hρx]; congr 1; ring
          have hDcancel : D x ^ (p * ((2 - p) / 2)) / D x ^ ((2 - p) * (p / 2)) = 1 := by
            rw [show p * ((2 - p) / 2) = (2 - p) * (p / 2) by ring,
              div_self (Real.rpow_pos_of_pos hDpos _).ne']
          calc ρ x ^ ((p - 1 + α + β) * (p / 2)) *
                (‖mgradient I w x‖ ^ p / D x ^ ((2 - p) * (p / 2))) *
                (ρ x ^ ((p - 1 + α + β) * ((2 - p) / 2)) * D x ^ (p * ((2 - p) / 2)))
              = ‖mgradient I w x‖ ^ p *
                (ρ x ^ ((p - 1 + α + β) * (p / 2)) * ρ x ^ ((p - 1 + α + β) * ((2 - p) / 2))) *
                (D x ^ (p * ((2 - p) / 2)) / D x ^ ((2 - p) * (p / 2))) := by ring
            _ = _ := by rw [hρsum, hDcancel, mul_one]
      have hR1 : (∫⁻ x, f_e x ^ (2 / p) ∂μ) ^ (1 / (2 / p)) = ENNReal.ofReal (K ^ (p / 2)) := by
        rw [one_div_div, ← ENNReal.ofReal_rpow_of_nonneg hK_nonneg (by positivity)]
        congr 1
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hintA
          ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall hA_nonneg))]
        refine setLIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        simp only [f_e, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hA_nonneg x hx) _)
          (by positivity : 0 ≤ 2 / p), ← Real.rpow_mul (hA_nonneg x hx),
          show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one]
      have hR2 : (∫⁻ x, g_e x ^ (2 / (2 - p)) ∂μ) ^ (1 / (2 / (2 - p))) =
          ENNReal.ofReal (M_D ^ ((2 - p) / 2)) := by
        rw [one_div_div, ← ENNReal.ofReal_rpow_of_nonneg hMD_nonneg (by linarith)]
        congr 1
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hD_int
          ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
            mul_nonneg (Real.rpow_nonneg (hρ_pos x hx).le _)
              (Real.rpow_nonneg (hD_nonneg x hx) p)))]
        refine setLIntegral_congr_fun hΩ.measurableSet fun x hx ↦ ?_
        have hnn : 0 ≤ ρ x ^ (p - 1 + α + β) * D x ^ p :=
          mul_nonneg (Real.rpow_nonneg (hρ_pos x hx).le _) (Real.rpow_nonneg (hD_nonneg x hx) p)
        simp only [g_e, ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hnn _)
            (by positivity : 0 ≤ 2 / (2 - p)), ← Real.rpow_mul hnn,
          show (2 - p) / 2 * (2 / (2 - p)) = 1 by field_simp [sub_ne_zero.mpr hp2.ne'],
          Real.rpow_one]
      rw [hLHS, hR1, hR2, ← ENNReal.ofReal_mul (Real.rpow_nonneg hK_nonneg _)] at hh
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg hK_nonneg _)
        (Real.rpow_nonneg hMD_nonneg _))).1 hh
    have hsup_shift : WeakSuperharmonicWeight I Ω p (p - 1 + α + β) β ρ :=
      (weakSubquadraticWeight_iff_weakSuperharmonicWeight hΩ.measurableSet hρ_pos).1 hsub
    have hhardy_w := theorem1_hardy_inequality_cc1 hΩ hp1 hρ hρ_pos hsup_shift hw
    have hhardy_w' : |p - 1 + β| ^ p *
        ∫ x in Ω, (|w x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ (p - 1 + α + β)
          ∂riemannianVolume I M ≤ p ^ p * J := by
      have h1 := mul_le_mul_of_nonneg_left hhardy_w (Real.rpow_nonneg hp0.le p)
      rw [hardyBestCoeff_def, Real.div_rpow (abs_nonneg _) hp0.le, ← mul_assoc,
        mul_div_cancel₀ _ (Real.rpow_pos_of_pos hp0 p).ne'] at h1
      exact h1
    have hint_w1 := (integrableOn_weighted_hardy_rhs hΩ (p - 1 + α + β) hp1 hρ hρ_pos hw).const_mul
      (2 ^ (p - 1) * |p - 1 + β| ^ p)
    have hint_w2 := hintW.const_mul (2 ^ (p - 1) * p ^ p)
    have hD_bound : M_D ≤ (2 * p) ^ p * J := by
      have hconv_int : M_D ≤ ∫ x in Ω,
          ((2 ^ (p - 1) * |p - 1 + β| ^ p) *
              ((|w x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) * ρ x ^ (p - 1 + α + β)) +
            (2 ^ (p - 1) * p ^ p) * (‖mgradient I w x‖ ^ p * ρ x ^ (p - 1 + α + β)))
          ∂riemannianVolume I M := by
        refine MeasureTheory.setIntegral_mono_on hD_int (hint_w1.add hint_w2)
          hΩ.measurableSet fun x hx ↦ ?_
        have hρx := hρ_pos x hx
        have hconv := add_rpow_le_two_rpow_mul hp1.le
          (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg (p - 1 + β)) (abs_nonneg (w x)))
            (Real.rpow_nonneg hρx.le (-1 : ℝ))) (norm_nonneg (mgradient I ρ x)))
          (mul_nonneg hp0.le (norm_nonneg (mgradient I w x)))
        have hmul := mul_le_mul_of_nonneg_left hconv (Real.rpow_nonneg hρx.le (p - 1 + α + β))
        have ht1 : (|p - 1 + β| * |w x| * ρ x ^ (-1 : ℝ) * ‖mgradient I ρ x‖) ^ p =
            |p - 1 + β| ^ p * (|w x| ^ p * ‖mgradient I ρ x‖ ^ p / ρ x ^ p) := by
          rw [Real.mul_rpow (by positivity) (norm_nonneg _),
            Real.mul_rpow (by positivity) (Real.rpow_nonneg hρx.le _),
            Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
            ← Real.rpow_mul hρx.le, neg_one_mul, Real.rpow_neg hρx.le, div_eq_mul_inv]
          ring
        have ht2 : (p * ‖mgradient I w x‖) ^ p = p ^ p * ‖mgradient I w x‖ ^ p :=
          Real.mul_rpow hp0.le (norm_nonneg _)
        simp only [D]
        rw [ht1, ht2] at hmul
        linarith
      rw [integral_add hint_w1 hint_w2, integral_const_mul, integral_const_mul] at hconv_int
      have h2p : (2 * p) ^ p = 2 ^ (p - 1) * p ^ p + 2 ^ (p - 1) * p ^ p := by
        rw [Real.mul_rpow two_pos.le hp0.le, Real.rpow_sub_one two_pos.ne' p]; ring
      have hmul1 := mul_le_mul_of_nonneg_left hhardy_w' (Real.rpow_nonneg two_pos.le (p - 1))
      rw [← mul_assoc, ← mul_assoc] at hmul1
      have hJeq' : 2 ^ (p - 1) * p ^ p * J + 2 ^ (p - 1) * p ^ p * J = (2 * p) ^ p * J := by
        rw [h2p]; ring
      linarith
    have hJ_le : J ≤ K ^ (p / 2) * (((2 * p) ^ p) ^ ((2 - p) / 2) * J ^ ((2 - p) / 2)) := by
      have h1 := hholder.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hMD_nonneg hD_bound (by linarith)) (Real.rpow_nonneg hK_nonneg _))
      rwa [Real.mul_rpow (by positivity) hJ_nonneg] at h1
    have hdivJ : J ^ (p / 2) ≤ K ^ (p / 2) * ((2 * p) ^ p) ^ ((2 - p) / 2) := by
      have hJeq : J ^ (p / 2) * J ^ ((2 - p) / 2) = J := by
        rw [← Real.rpow_add hJpos, show p / 2 + (2 - p) / 2 = 1 by ring, Real.rpow_one]
      have hposJ : 0 < J ^ ((2 - p) / 2) := Real.rpow_pos_of_pos hJpos _
      have hJ_le' : J ^ (p / 2) * J ^ ((2 - p) / 2) ≤
          K ^ (p / 2) * ((2 * p) ^ p) ^ ((2 - p) / 2) * J ^ ((2 - p) / 2) := by
        linarith [show K ^ (p / 2) * (((2 * p) ^ p) ^ ((2 - p) / 2) * J ^ ((2 - p) / 2)) =
          K ^ (p / 2) * ((2 * p) ^ p) ^ ((2 - p) / 2) * J ^ ((2 - p) / 2) by ring]
      exact le_of_mul_le_mul_right hJ_le' hposJ
    have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hJ_nonneg _) hdivJ
      (by positivity : 0 ≤ 2 / p)
    rw [← Real.rpow_mul hJ_nonneg, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg hK_nonneg _) (by positivity),
      ← Real.rpow_mul hK_nonneg, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      show p * ((2 - p) / 2 * (2 / p)) = 2 - p by field_simp] at hraise
    have hmulC := mul_le_mul_of_nonneg_left hraise (hardyConstantC_pos hp1).le
    have hconst : hardyConstantC p * (2 * p) ^ (2 - p) = p ^ (3 - p) * (p - 1) / 2 := by
      rw [hardyConstantC_of_lt_two hp2, Real.mul_rpow two_pos.le hp0.le]
      have h2e : (2 : ℝ) ^ (p - 3) * (2 : ℝ) ^ (2 - p) = 1 / 2 := by
        rw [← Real.rpow_add two_pos, show p - 3 + (2 - p) = -1 by ring,
          Real.rpow_neg_one, one_div]
      have hpe : p * p ^ (2 - p) = p ^ (3 - p) := by
        rw [← Real.rpow_one_add' hp0.le (by linarith : (1 : ℝ) + (2 - p) ≠ 0)]; congr 1; ring
      calc 2 ^ (p - 3) * p * (p - 1) * (2 ^ (2 - p) * p ^ (2 - p))
          = (2 ^ (p - 3) * 2 ^ (2 - p)) * (p * p ^ (2 - p)) * (p - 1) := by ring
        _ = (1 / 2) * p ^ (3 - p) * (p - 1) := by rw [h2e, hpe]
        _ = _ := by ring
    calc hardyConstantC p * J
        ≤ hardyConstantC p * (K * (2 * p) ^ (2 - p)) := hmulC
      _ = (hardyConstantC p * (2 * p) ^ (2 - p)) * K := by ring
      _ = (p ^ (3 - p) * (p - 1) / 2) * K := by rw [hconst]
  linarith

/-- **Theorem 2** (`\label{main}`, `main.tex:175-198`): unified improved weighted Hardy inequality
for all $1 < p < \infty$ and all $u \in C_c^1(\Omega)$. -/
theorem theorem2_improved_hardy_cc1 {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ} (hp : 1 < p)
    {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} (hu : IsCc1On I Ω u) :
    hardyBestCoeff p β *
        ∫ x in Ω, (|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α
          ∂riemannianVolume I M +
      ∫ x in Ω, V x * |u x| ^ p * ρ x ^ α ∂riemannianVolume I M ≤
      ∫ x in Ω, ‖mgradient I u x‖ ^ p * ρ x ^ α ∂riemannianVolume I M := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact theorem2_improved_hardy_cc1_of_two_le hΩ hp2 hρ hρ_pos hφ hφ_pos hsup hode hu
  · exact theorem2_improved_hardy_cc1_of_lt_two hΩ hp hp2 hρ hρ_pos hφ hφ_pos hsup (hsub hp2)
      hode hu

/-- **Theorem 2** (`\label{main}`, `main.tex:193-197`): density closure from $C_c^1(\Omega)$ to
any limit function $u$ approximated by $u_n \in C_c^1(\Omega)$ via Fatou's lemma for $V \ge 0$. -/
theorem theorem2_improved_hardy_lintegral_of_approx {Ω : Set M} (hΩ : IsOpen Ω) {p α β : ℝ}
    (hp : 1 < p) {ρ V φ : M → ℝ}
    (hρ : ContMDiffOn I 𝓘(ℝ) 1 ρ Ω) (hρ_pos : ∀ x ∈ Ω, 0 < ρ x)
    (hφ : ContMDiffOn I 𝓘(ℝ) 1 φ Ω) (hφ_pos : ∀ x ∈ Ω, 0 < φ x)
    (hV_nonneg : ∀ x ∈ Ω, 0 ≤ V x) (hV_cont : ∀ x ∈ Ω, ContinuousAt V x)
    (hsup : WeakSuperharmonicWeight I Ω p α β ρ)
    (hsub : p < 2 → WeakSubquadraticWeight I Ω p α β ρ)
    (hode : WeakRemainderSubsolution I Ω p α β ρ V φ) {u : M → ℝ} {L : ℝ≥0∞}
    (un : ℕ → M → ℝ) (hun : ∀ n, IsCc1On I Ω (un n))
    (hae : ∀ᵐ x ∂(riemannianVolume I M).restrict Ω, Tendsto (fun n ↦ un n x) atTop (𝓝 (u x)))
    (hgrad : Tendsto (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
      ∂riemannianVolume I M) atTop (𝓝 L)) :
    ENNReal.ofReal (hardyBestCoeff p β) *
        ∫⁻ x in Ω, ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α)
          ∂riemannianVolume I M +
      ∫⁻ x in Ω, ENNReal.ofReal (V x * |u x| ^ p * ρ x ^ α) ∂riemannianVolume I M ≤ L := by
  let μ := (riemannianVolume I M).restrict Ω
  let f : ℕ → M → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (hardyBestCoeff p β *
        ((|un n x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) +
      V x * |un n x| ^ p * ρ x ^ α)
  let fLim : M → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal (hardyBestCoeff p β *
        ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) +
      V x * |u x| ^ p * ρ x ^ α)
  have h1_nn (v : M → ℝ) (x : M) (hx : x ∈ Ω) :
      0 ≤ hardyBestCoeff p β * ((|v x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) :=
    mul_nonneg (hardyBestCoeff_nonneg (by linarith) β)
      (mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
        (Real.rpow_nonneg (norm_nonneg _) p)) (Real.rpow_nonneg (abs_nonneg _) p))
        (Real.rpow_nonneg (hρ_pos x hx).le α))
  have h2_nn (v : M → ℝ) (x : M) (hx : x ∈ Ω) : 0 ≤ V x * |v x| ^ p * ρ x ^ α :=
    mul_nonneg (mul_nonneg (hV_nonneg x hx) (Real.rpow_nonneg (abs_nonneg _) p))
      (Real.rpow_nonneg (hρ_pos x hx).le α)
  have hintV (n : ℕ) : IntegrableOn (fun x ↦ V x * |un n x| ^ p * ρ x ^ α) Ω
      (riemannianVolume I M) :=
    integrableOn_of_isCc1On_of_continuousAt (hun n)
      (fun x hx ↦ ((hV_cont x hx).mul ((hun n).continuous.abs.continuousAt.rpow_const
        (Or.inr (by linarith)))).mul
        ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const (Or.inl (hρ_pos x hx).ne')))
      (fun x hx ↦ by
        rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, Real.zero_rpow (by linarith),
          mul_zero, zero_mul])
  have hf_meas : ∀ n, AEMeasurable (f n) μ := fun n ↦ by
    have hint1 := (integrableOn_weighted_hardy_rhs_abs hΩ α hp hρ hρ_pos (hun n)).const_mul
      (hardyBestCoeff p β)
    exact (hint1.add (hintV n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hliminf_eq : fLim =ᵐ[μ] fun x ↦ liminf (fun n ↦ f n x) atTop := by
    filter_upwards [hae] with x hx
    have hpow := hx.abs.rpow_const (Or.inr (by linarith : 0 ≤ p))
    exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (((hpow.mul_const _).div_const _).mul_const _)).add
        ((tendsto_const_nhds.mul hpow).mul_const _))).liminf_eq.symm
  have hbound : ∀ n, ∫⁻ x, f n x ∂μ ≤
      ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
        ∂riemannianVolume I M := fun n ↦ by
    have hthm := theorem2_improved_hardy_cc1 hΩ hp hρ hρ_pos hφ hφ_pos hsup hsub hode (hun n)
    have hint1 := (integrableOn_weighted_hardy_rhs_abs hΩ α hp hρ hρ_pos (hun n)).const_mul
      (hardyBestCoeff p β)
    have hL_eq : ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
        ∂riemannianVolume I M =
        ENNReal.ofReal (∫ x in Ω, ‖mgradient I (un n) x‖ ^ p * ρ x ^ α ∂riemannianVolume I M) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_weighted_grad_rpow hΩ α hp hρ hρ_pos (hun n))
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
          mul_nonneg (Real.rpow_nonneg (norm_nonneg _) p)
            (Real.rpow_nonneg (hρ_pos x hx).le α)))).symm
    have hR_eq : ∫⁻ x, f n x ∂μ =
        ENNReal.ofReal (∫ x in Ω, (hardyBestCoeff p β *
            ((|un n x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) +
          V x * |un n x| ^ p * ρ x ^ α) ∂riemannianVolume I M) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hint1.add (hintV n))
        ((ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦
          add_nonneg (h1_nn (un n) x hx) (h2_nn (un n) x hx)))).symm
    rw [hL_eq, hR_eq, integral_add hint1 (hintV n), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal hthm
  have hsplit : ∫⁻ x, fLim x ∂μ =
      ENNReal.ofReal (hardyBestCoeff p β) *
        ∫⁻ x in Ω, ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α)
          ∂riemannianVolume I M +
      ∫⁻ x in Ω, ENNReal.ofReal (V x * |u x| ^ p * ρ x ^ α) ∂riemannianVolume I M := by
    have hcongr : fLim =ᵐ[μ] fun x ↦
        ENNReal.ofReal (hardyBestCoeff p β) *
          ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α) +
        ENNReal.ofReal (V x * |u x| ^ p * ρ x ^ α) := by
      filter_upwards [(ae_restrict_iff' hΩ.measurableSet).2 (Eventually.of_forall fun x hx ↦ hx)]
        with x hx
      simp only [fLim, ENNReal.ofReal_add (h1_nn u x hx) (h2_nn u x hx),
        ENNReal.ofReal_mul (hardyBestCoeff_nonneg (by linarith) β)]
    have hae_u : AEMeasurable u μ :=
      aemeasurable_of_tendsto_metrizable_ae atTop
        (fun n ↦ (hun n).continuous.aemeasurable) hae
    have hρm : AEMeasurable ρ μ :=
      (hρ.continuousOn.aestronglyMeasurable hΩ.measurableSet).aemeasurable
    have hρa_cont : ContinuousOn (fun x ↦ ρ x ^ α) Ω := fun x hx ↦
      ((hρ.contMDiffAt (hΩ.mem_nhds hx)).continuousAt.rpow_const
        (Or.inl (hρ_pos x hx).ne')).continuousWithinAt
    have hρa : AEMeasurable (fun x ↦ ρ x ^ α) μ :=
      (hρa_cont.aestronglyMeasurable hΩ.measurableSet).aemeasurable
    have hgmρ_cont : ContinuousOn (fun x ↦ ‖mgradient I ρ x‖) Ω := fun x hx ↦
      (continuousAt_norm_mgradient_of_contMDiffAt
        (hρ.contMDiffAt (hΩ.mem_nhds hx))).continuousWithinAt
    have hgmρ : AEMeasurable (fun x ↦ ‖mgradient I ρ x‖) μ :=
      (hgmρ_cont.aestronglyMeasurable hΩ.measurableSet).aemeasurable
    have hcp : Measurable (fun t : ℝ ↦ t ^ p) :=
      (Real.continuous_rpow_const (by linarith)).measurable
    have hbase : AEMeasurable
        (fun x ↦ ENNReal.ofReal ((|u x| ^ p * ‖mgradient I ρ x‖ ^ p / |ρ x| ^ p) * ρ x ^ α)) μ :=
      ((((hcp.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hae_u)).mul
        (hcp.comp_aemeasurable hgmρ)).div
        (hcp.comp_aemeasurable (continuous_abs.measurable.comp_aemeasurable hρm))).mul
        hρa).ennreal_ofReal
    rw [lintegral_congr_ae hcongr, lintegral_add_left' (hbase.const_mul _),
      lintegral_const_mul'' _ hbase]
  rw [← hsplit, lintegral_congr_ae hliminf_eq]
  calc ∫⁻ x, liminf (fun n ↦ f n x) atTop ∂μ
      ≤ liminf (fun n ↦ ∫⁻ x, f n x ∂μ) atTop := MeasureTheory.lintegral_liminf_le' hf_meas
    _ ≤ liminf (fun n ↦ ∫⁻ x in Ω, ENNReal.ofReal (‖mgradient I (un n) x‖ ^ p * ρ x ^ α)
          ∂riemannianVolume I M) atTop :=
        Filter.liminf_le_liminf (Eventually.of_forall hbound)
    _ = L := hgrad.liminf_eq

end MainTheorems

end Papers.arxiv_2308_10303
