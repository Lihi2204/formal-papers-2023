module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bohan Wang, Huishuai Zhang, Zhi-Ming Ma,
   Wei Chen, "Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed
   Assumptions", arXiv:2305.18471 (v1), https://arxiv.org/abs/2305.18471. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import Mathlib.Probability.Process.Filtration
public import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Core Definitions, Algorithms, and Assumptions for `arXiv:2305.18471v1`

This module formalizes the ambient vector operations, canonical historical-gradient filtration,
optimization algorithms (Algorithms 1–3: AdaGrad-Norm, AdaGrad, and Randomly-Reshuffled AdaGrad),
standing and numbered assumptions (Assumptions 1–6), auxiliary potential functions, and convergence
constants from Bohan Wang, Huishuai Zhang, Zhi-Ming Ma, and Wei Chen,
*"Convergence of AdaGrad for Non-convex Objectives: Simple Proofs and Relaxed Assumptions"*
(`arXiv:2305.18471v1`).
-/

public section

namespace Papers.arxiv_2305_18471

open MeasureTheory Filter
open scoped InnerProductSpace BigOperators Topology

/-! ## Coordinate Derivatives and Hadamard Vector Operations -/

/-- The `i`-th partial derivative `∂_i f(w)` of `f : EuclideanSpace ℝ (Fin d) → ℝ`, defined as
the `i`-th coordinate of the canonical Hilbert-space gradient `gradient f w`
(`Main_Results.tex:323–328`). -/
noncomputable def partialDeriv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (gradient f w).ofLp i

theorem partialDeriv_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    partialDeriv f i w = (gradient f w).ofLp i := by
  rfl

@[simp]
theorem partialDeriv_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d)
    (w : EuclideanSpace ℝ (Fin d)) :
    partialDeriv f i w = (gradient f w).ofLp i := by
  rfl

theorem sum_partialDeriv_sq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, (partialDeriv f i w) ^ 2) = ‖gradient f w‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  simp [Real.norm_eq_abs, sq_abs]

theorem partialDeriv_eq_fderiv_single {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hf : DifferentiableAt ℝ f w) (i : Fin d) :
    partialDeriv f i w = fderiv ℝ f w (EuclideanSpace.single i 1) := by
  have hgrad := hf.hasGradientAt.hasFDerivAt.fderiv
  rw [partialDeriv_def, hgrad, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
  simp

/-- Coordinatewise (Hadamard) product `u ⊙ v` on `EuclideanSpace ℝ (Fin d)`
(`Main_Results.tex:5`). -/
noncomputable def hadamardMul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i

theorem hadamardMul_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u v = WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i := by
  rfl

@[simp]
theorem hadamardMul_ofLp {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardMul u v).ofLp i = u.ofLp i * v.ofLp i := by
  rfl

theorem hadamardMul_comm {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u v = hadamardMul v u := by
  ext i; simp [mul_comm]

@[simp]
theorem hadamardMul_zero_left {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    hadamardMul 0 v = 0 := by
  ext i; simp

@[simp]
theorem hadamardMul_zero_right {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamardMul u 0 = 0 := by
  ext i; simp

theorem norm_hadamardMul_sq {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardMul u v‖ ^ 2 = ∑ i : Fin d, (u.ofLp i) ^ 2 * (v.ofLp i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, hadamardMul_ofLp, mul_pow]

/-- Coordinatewise square `u^{\odot 2} = u ⊙ u` on `EuclideanSpace ℝ (Fin d)`
(`Main_Results.tex:5`, `Intro.tex:36`). -/
noncomputable def hadamardSq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (u.ofLp i) ^ 2

theorem hadamardSq_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamardSq u = WithLp.toLp 2 fun i ↦ (u.ofLp i) ^ 2 := by
  rfl

@[simp]
theorem hadamardSq_ofLp {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardSq u).ofLp i = (u.ofLp i) ^ 2 := by
  rfl

theorem hadamardSq_eq_hadamardMul {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    hadamardSq u = hadamardMul u u := by
  ext i; simp [sq]

@[simp]
theorem hadamardSq_zero {d : ℕ} : hadamardSq (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext i; simp

/-- Coordinatewise inverse square root `1 / √ν` on `EuclideanSpace ℝ (Fin d)`
(`Intro.tex:37`, `Appendix.tex:74`). -/
noncomputable def hadamardInvSqrt {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ 1 / Real.sqrt (ν.ofLp i)

theorem hadamardInvSqrt_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) :
    hadamardInvSqrt ν = WithLp.toLp 2 fun i ↦ 1 / Real.sqrt (ν.ofLp i) := by
  rfl

@[simp]
theorem hadamardInvSqrt_ofLp {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardInvSqrt ν).ofLp i = 1 / Real.sqrt (ν.ofLp i) := by
  rfl

/-- Coordinatewise inverse fourth root `1 / ⁴√ν` on `EuclideanSpace ℝ (Fin d)`
(`Appendix.tex:187`). -/
noncomputable def hadamardInvFourthRoot {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ 1 / Real.sqrt (Real.sqrt (ν.ofLp i))

theorem hadamardInvFourthRoot_def {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) :
    hadamardInvFourthRoot ν = WithLp.toLp 2 fun i ↦ 1 / Real.sqrt (Real.sqrt (ν.ofLp i)) := by
  rfl

@[simp]
theorem hadamardInvFourthRoot_ofLp {d : ℕ} (ν : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (hadamardInvFourthRoot ν).ofLp i = 1 / Real.sqrt (Real.sqrt (ν.ofLp i)) := by
  rfl

theorem norm_hadamardInvFourthRoot_mul_sq {d : ℕ} (ν u : EuclideanSpace ℝ (Fin d)) :
    ‖hadamardMul (hadamardInvFourthRoot ν) u‖ ^ 2 =
      ∑ i : Fin d, (u.ofLp i) ^ 2 / Real.sqrt (ν.ofLp i) := by
  rw [norm_hadamardMul_sq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hadamardInvFourthRoot_ofLp, div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _),
    one_div_mul_eq_div]

/-! ## Historical-Gradient Filtration (`Intro.tex:62`, `Main_Results.tex:7–8`) -/

/-- Convention `g_0 = 0` and `g_t` for `t ≥ 1` (`Main_Results.tex:125, 193, 242`). -/
def stepGrad {Ω : Type*} {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => 0
  | t + 1 => g (t + 1)

@[simp]
theorem stepGrad_zero {Ω : Type*} {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    stepGrad g 0 = 0 := by
  rfl

@[simp]
theorem stepGrad_zero_apply {Ω : Type*} {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    stepGrad g 0 ω = 0 := by
  rfl

@[simp]
theorem stepGrad_succ {Ω : Type*} {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    stepGrad g (t + 1) = g (t + 1) := by
  rfl

theorem stepGrad_of_pos {Ω : Type*} {d : ℕ} (g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : 1 ≤ t) : stepGrad g t = g t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- The historical-gradient filtration `ℱ_t = σ(g_1, …, g_{t-1})` (`Intro.tex:62`,
`Main_Results.tex:7`), intersected with the ambient measurable space `mΩ` so `gradFiltration g`
is unconditionally a `MeasureTheory.Filtration ℕ mΩ` and equals `⨆ s ∈ Ico 1 t, comap (g s)`
whenever `g_1, …, g_{t-1}` are measurable. -/
noncomputable def gradFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Filtration ℕ mΩ where
  seq t := (⨆ s ∈ Finset.Ico 1 t, MeasurableSpace.comap (g s) inferInstance) ⊓ mΩ
  mono' _ _ hle := inf_le_inf_right mΩ <| biSup_mono fun _ hs ↦
    Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hs).1, (Finset.mem_Ico.mp hs).2.trans_le hle⟩
  le' _ := inf_le_right

theorem gradFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    gradFiltration g t =
      (⨆ s ∈ Finset.Ico 1 t, MeasurableSpace.comap (g s) inferInstance) ⊓ mΩ := by
  rfl

@[simp]
theorem gradFiltration_zero {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    gradFiltration g 0 = ⊥ := by
  simp [gradFiltration_def]

@[simp]
theorem gradFiltration_one {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    gradFiltration g 1 = ⊥ := by
  simp [gradFiltration_def]

theorem gradFiltration_eq_biSup_of_measurable {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {t : ℕ}
    (hg : ∀ s ∈ Finset.Ico 1 t, Measurable (g s)) :
    gradFiltration g t = ⨆ s ∈ Finset.Ico 1 t, MeasurableSpace.comap (g s) inferInstance := by
  rw [gradFiltration_def, inf_eq_left]
  exact iSup₂_le fun s hs ↦ (hg s hs).comap_le

theorem measurable_gradFiltration_of_lt {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ}
    {g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {s t : ℕ} (hs1 : 1 ≤ s) (hst : s < t)
    (hg : Measurable (g s)) :
    Measurable[gradFiltration g t] (g s) := by
  have hle : MeasurableSpace.comap (g s) inferInstance ≤ gradFiltration g t :=
    le_inf (le_iSup₂_of_le s (Finset.mem_Ico.mpr ⟨hs1, hst⟩) le_rfl) hg.comap_le
  exact fun _ hA ↦ hle _ ⟨_, hA, rfl⟩

/-! ## Algorithms 1, 2, and 3 (`Intro.tex:11–40`, `Main_Results.tex:350–366`) -/

/-- Scalar conditioner sequence `ν_t` of AdaGrad-Norm (Algorithm 1, `Intro.tex:11–23`,
`Main_Results.tex:62`): `ν_0 = ν₀` and `ν_t = ν_{t-1} + ‖g_t‖^2` for `t ≥ 1`. -/
noncomputable def adaGradNormCond {Ω : Type*} {d : ℕ} (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → ℝ
  | 0 => fun _ ↦ ν₀
  | t + 1 => fun ω ↦ adaGradNormCond ν₀ g t ω + ‖g (t + 1) ω‖ ^ 2

@[simp]
theorem adaGradNormCond_zero {Ω : Type*} {d : ℕ} (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradNormCond ν₀ g 0 ω = ν₀ := by
  rfl

@[simp]
theorem adaGradNormCond_succ {Ω : Type*} {d : ℕ} (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adaGradNormCond ν₀ g (t + 1) ω = adaGradNormCond ν₀ g t ω + ‖g (t + 1) ω‖ ^ 2 := by
  rfl

theorem adaGradNormCond_eq_sum {Ω : Type*} {d : ℕ} (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adaGradNormCond ν₀ g t ω = ν₀ + ∑ s ∈ Finset.Icc 1 t, ‖g s ω‖ ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [adaGradNormCond_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Iterate sequence `w_t` of AdaGrad-Norm (Algorithm 1, `Intro.tex:11–23`):
`w_0 = w_1 = w₁` and `w_{t+1} = w_t - (η / √ν_t) g_t` for `t ≥ 1`. -/
noncomputable def adaGradNormIter {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ w₁
  | 1 => fun _ ↦ w₁
  | t + 2 => fun ω ↦
      adaGradNormIter η w₁ ν₀ g (t + 1) ω -
        (η / Real.sqrt (adaGradNormCond ν₀ g (t + 1) ω)) • g (t + 1) ω

@[simp]
theorem adaGradNormIter_zero {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradNormIter η w₁ ν₀ g 0 ω = w₁ := by
  rfl

@[simp]
theorem adaGradNormIter_one {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradNormIter η w₁ ν₀ g 1 ω = w₁ := by
  rfl

theorem adaGradNormIter_succ_of_pos {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    adaGradNormIter η w₁ ν₀ g (t + 1) ω =
      adaGradNormIter η w₁ ν₀ g t ω -
        (η / Real.sqrt (adaGradNormCond ν₀ g t ω)) • g t ω := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

theorem adaGradNormIter_sub_prev {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    adaGradNormIter η w₁ ν₀ g t ω - adaGradNormIter η w₁ ν₀ g (t - 1) ω =
      -((η / Real.sqrt (adaGradNormCond ν₀ g (t - 1) ω)) • stepGrad g (t - 1) ω) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    simp [adaGradNormIter, sub_eq_add_neg]

/-- Vector conditioner sequence `ν_t` of coordinatewise AdaGrad (Algorithm 2, `Intro.tex:28–40`):
`ν_0 = ν₀` and `ν_t = ν_{t-1} + g_t^{\odot 2}` for `t ≥ 1`. -/
noncomputable def adaGradCond {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ ν₀
  | t + 1 => fun ω ↦ adaGradCond ν₀ g t ω + hadamardSq (g (t + 1) ω)

@[simp]
theorem adaGradCond_zero {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradCond ν₀ g 0 ω = ν₀ := by
  rfl

@[simp]
theorem adaGradCond_succ {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adaGradCond ν₀ g (t + 1) ω = adaGradCond ν₀ g t ω + hadamardSq (g (t + 1) ω) := by
  rfl

theorem adaGradCond_ofLp_zero {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) (l : Fin d) :
    (adaGradCond ν₀ g 0 ω).ofLp l = ν₀.ofLp l := by
  rfl

theorem adaGradCond_ofLp_succ {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (l : Fin d) :
    (adaGradCond ν₀ g (t + 1) ω).ofLp l =
      (adaGradCond ν₀ g t ω).ofLp l + ((g (t + 1) ω).ofLp l) ^ 2 := by
  rfl

theorem adaGradCond_ofLp_eq_sum {Ω : Type*} {d : ℕ} (ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) (l : Fin d) :
    (adaGradCond ν₀ g t ω).ofLp l =
      ν₀.ofLp l + ∑ s ∈ Finset.Icc 1 t, ((g s ω).ofLp l) ^ 2 := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [adaGradCond_ofLp_succ, ih, Finset.sum_Icc_succ_top (by omega), add_assoc]

/-- Iterate sequence `w_t` of coordinatewise AdaGrad (Algorithm 2, `Intro.tex:28–40`):
`w_0 = w_1 = w₁` and `w_{t+1} = w_t - η (1 / √ν_t) ⊙ g_t` for `t ≥ 1`. -/
noncomputable def adaGradIter {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0 => fun _ ↦ w₁
  | 1 => fun _ ↦ w₁
  | t + 2 => fun ω ↦
      adaGradIter η w₁ ν₀ g (t + 1) ω -
        η • hadamardMul (hadamardInvSqrt (adaGradCond ν₀ g (t + 1) ω)) (g (t + 1) ω)

@[simp]
theorem adaGradIter_zero {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradIter η w₁ ν₀ g 0 ω = w₁ := by
  rfl

@[simp]
theorem adaGradIter_one {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradIter η w₁ ν₀ g 1 ω = w₁ := by
  rfl

theorem adaGradIter_succ_of_pos {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    adaGradIter η w₁ ν₀ g (t + 1) ω =
      adaGradIter η w₁ ν₀ g t ω -
        η • hadamardMul (hadamardInvSqrt (adaGradCond ν₀ g t ω)) (g t ω) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

theorem adaGradIter_sub_prev {Ω : Type*} {d : ℕ} (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) (ω : Ω) :
    adaGradIter η w₁ ν₀ g t ω - adaGradIter η w₁ ν₀ g (t - 1) ω =
      -(η • hadamardMul (hadamardInvSqrt (adaGradCond ν₀ g (t - 1) ω))
        (stepGrad g (t - 1) ω)) := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
    simp [adaGradIter, sub_eq_add_neg]

/-! ### Deterministic Trajectories (for Exact-Gradient / Counterexample Analysis) -/

/-- Deterministic AdaGrad-Norm state `(w_t, ν_{t-1})` with exact gradients `g_t = ∇f(w_t)`. -/
noncomputable def detAdaGradNormState {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) :
    ℕ → EuclideanSpace ℝ (Fin d) × ℝ
  | 0 => (w₁, ν₀)
  | 1 => (w₁, ν₀)
  | t + 2 =>
      let prev := detAdaGradNormState f η w₁ ν₀ (t + 1)
      let gt := gradient f prev.1
      let νt := prev.2 + ‖gt‖ ^ 2
      (prev.1 - (η / Real.sqrt νt) • gt, νt)

/-- Deterministic AdaGrad-Norm iterate `w_t` (`Appendix.tex:677`). -/
noncomputable def detAdaGradNormIter {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdaGradNormState f η w₁ ν₀ t).1

/-- Deterministic AdaGrad-Norm conditioner `ν_t` (`Appendix.tex:639, 677`). -/
noncomputable def detAdaGradNormCond {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) (t : ℕ) : ℝ :=
  (detAdaGradNormState f η w₁ ν₀ (t + 1)).2

@[simp]
theorem detAdaGradNormIter_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) :
    detAdaGradNormIter f η w₁ ν₀ 0 = w₁ := by
  rfl

@[simp]
theorem detAdaGradNormIter_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) :
    detAdaGradNormIter f η w₁ ν₀ 1 = w₁ := by
  rfl

@[simp]
theorem detAdaGradNormCond_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) :
    detAdaGradNormCond f η w₁ ν₀ 0 = ν₀ := by
  rfl

theorem detAdaGradNormCond_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) (t : ℕ) :
    detAdaGradNormCond f η w₁ ν₀ (t + 1) =
      detAdaGradNormCond f η w₁ ν₀ t +
        ‖gradient f (detAdaGradNormIter f η w₁ ν₀ (t + 1))‖ ^ 2 := by
  rfl

theorem detAdaGradNormIter_succ_of_pos {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    detAdaGradNormIter f η w₁ ν₀ (t + 1) =
      detAdaGradNormIter f η w₁ ν₀ t -
        (η / Real.sqrt (detAdaGradNormCond f η w₁ ν₀ t)) •
          gradient f (detAdaGradNormIter f η w₁ ν₀ t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-- Deterministic coordinatewise AdaGrad state `(w_t, ν_{t-1})` with exact gradients `g_t = ∇f(w_t)`
(`Main_Results.tex:422–425`). -/
noncomputable def detAdaGradState {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (w₁, ν₀)
  | 1 => (w₁, ν₀)
  | t + 2 =>
      let prev := detAdaGradState f η w₁ ν₀ (t + 1)
      let gt := gradient f prev.1
      let νt := prev.2 + hadamardSq gt
      (prev.1 - η • hadamardMul (hadamardInvSqrt νt) gt, νt)

/-- Deterministic coordinatewise AdaGrad iterate `w_t` (`Main_Results.tex:422–425`). -/
noncomputable def detAdaGradIter {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdaGradState f η w₁ ν₀ t).1

/-- Deterministic coordinatewise AdaGrad conditioner `ν_t` (`Main_Results.tex:422–425`). -/
noncomputable def detAdaGradCond {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (detAdaGradState f η w₁ ν₀ (t + 1)).2

@[simp]
theorem detAdaGradIter_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) :
    detAdaGradIter f η w₁ ν₀ 0 = w₁ := by
  rfl

@[simp]
theorem detAdaGradIter_one {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) :
    detAdaGradIter f η w₁ ν₀ 1 = w₁ := by
  rfl

@[simp]
theorem detAdaGradCond_zero {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) :
    detAdaGradCond f η w₁ ν₀ 0 = ν₀ := by
  rfl

theorem detAdaGradCond_succ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    detAdaGradCond f η w₁ ν₀ (t + 1) =
      detAdaGradCond f η w₁ ν₀ t +
        hadamardSq (gradient f (detAdaGradIter f η w₁ ν₀ (t + 1))) := by
  rfl

theorem detAdaGradIter_succ_of_pos {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁ ν₀ : EuclideanSpace ℝ (Fin d)) {t : ℕ} (ht : 1 ≤ t) :
    detAdaGradIter f η w₁ ν₀ (t + 1) =
      detAdaGradIter f η w₁ ν₀ t -
        η • hadamardMul (hadamardInvSqrt (detAdaGradCond f η w₁ ν₀ t))
          (gradient f (detAdaGradIter f η w₁ ν₀ t)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  rfl

/-! ### Algorithm 3: Randomly-Reshuffled AdaGrad (`Main_Results.tex:350–366`) -/

/-- Finite-sum objective `f(w) = (1 / n) ∑_{i=1}^n f_i(w)` (`Main_Results.tex:354`). -/
noncomputable def rrObjective {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, f_comp i w

theorem rrObjective_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    rrObjective f_comp w = (1 / (n : ℝ)) * ∑ i : Fin n, f_comp i w := by
  rfl

@[simp]
theorem rrObjective_apply {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    rrObjective f_comp w = (1 / (n : ℝ)) * ∑ i : Fin n, f_comp i w := by
  rfl

/-- Flattened global state `(w, ν)` of Randomly-Reshuffled AdaGrad (Algorithm 3,
`Main_Results.tex:350–366`), where global step `s = (k - 1) * n + j` (`k ≥ 1`, `0 ≤ j < n`)
executes inner step `i = j + 1` of epoch `k` using epoch permutation `τ k : Equiv.Perm (Fin n)`. -/
noncomputable def rrGlobalState {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (w₁₁, ν₁₀)
  | s + 1 =>
      if hn : 0 < n then
        let prev := rrGlobalState f_comp η w₁₁ ν₁₀ τ s
        let k := s / n + 1
        let j : Fin n := ⟨s % n, Nat.mod_lt s hn⟩
        let gStep := gradient (f_comp (τ k j)) prev.1
        let νNext := prev.2 + hadamardSq gStep
        (prev.1 - η • hadamardMul (hadamardInvSqrt νNext) gStep, νNext)
      else
        (w₁₁, ν₁₀)

@[simp]
theorem rrGlobalState_zero {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) :
    rrGlobalState f_comp η w₁₁ ν₁₀ τ 0 = (w₁₁, ν₁₀) := by
  rfl

theorem rrGlobalState_succ_of_pos {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (hn : 0 < n) (s : ℕ) :
    rrGlobalState f_comp η w₁₁ ν₁₀ τ (s + 1) =
      let prev := rrGlobalState f_comp η w₁₁ ν₁₀ τ s
      let k := s / n + 1
      let j : Fin n := ⟨s % n, Nat.mod_lt s hn⟩
      let gStep := gradient (f_comp (τ k j)) prev.1
      let νNext := prev.2 + hadamardSq gStep
      (prev.1 - η • hadamardMul (hadamardInvSqrt νNext) gStep, νNext) := by
  simp [rrGlobalState, hn]

/-- Epoch-and-inner-step iterate `w_{k,i}` of Randomly-Reshuffled AdaGrad (`Main_Results.tex:354`,
`Appendix.tex:158`): for `k ≥ 1` and `1 ≤ i ≤ n + 1`, `rrIter ... k i` is `w_{k,i}`, with
`w_{k+1,1} = w_{k,n+1}` (`Main_Results.tex:363`) and `rrIter ... k 0 = rrIter ... k 1` matching
`Main_Results.tex:395`. -/
noncomputable def rrIter {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (rrGlobalState f_comp η w₁₁ ν₁₀ τ ((k - 1) * n + (i - 1))).1

theorem rrIter_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k i : ℕ) :
    rrIter f_comp η w₁₁ ν₁₀ τ k i =
      (rrGlobalState f_comp η w₁₁ ν₁₀ τ ((k - 1) * n + (i - 1))).1 := by
  rfl

/-- Epoch-and-inner-step conditioner `ν_{k,i}` of Randomly-Reshuffled AdaGrad
(`Main_Results.tex:354`, `Appendix.tex:152`): for `k ≥ 1` and `0 ≤ i ≤ n`, `rrCond ... k i` is
`ν_{k,i}`, with `ν_{k+1,0} = ν_{k,n}` (`Main_Results.tex:363`). -/
noncomputable def rrCond {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k i : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (rrGlobalState f_comp η w₁₁ ν₁₀ τ ((k - 1) * n + i)).2

theorem rrCond_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k i : ℕ) :
    rrCond f_comp η w₁₁ ν₁₀ τ k i =
      (rrGlobalState f_comp η w₁₁ ν₁₀ τ ((k - 1) * n + i)).2 := by
  rfl

/-- Inner-step gradient `g_{k,i} = ∇f_{τ_{k,i}}(w_{k,i})` (`Appendix.tex:152, 202`) for `k ≥ 1`
and `j : Fin n` (representing 1-indexed `i = j.1 + 1 ∈ {1, …, n}`). -/
noncomputable def rrGrad {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) : EuclideanSpace ℝ (Fin d) :=
  gradient (f_comp (τ k j)) (rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1))

theorem rrGrad_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) (j : Fin n) :
    rrGrad f_comp η w₁₁ ν₁₀ τ k j =
      gradient (f_comp (τ k j)) (rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)) := by
  rfl

@[simp]
theorem rrIter_one_one {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) :
    rrIter f_comp η w₁₁ ν₁₀ τ 1 1 = w₁₁ := by
  simp [rrIter]

@[simp]
theorem rrIter_zero_right {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) :
    rrIter f_comp η w₁₁ ν₁₀ τ k 0 = rrIter f_comp η w₁₁ ν₁₀ τ k 1 := by
  simp [rrIter]

@[simp]
theorem rrCond_one_zero {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n)) :
    rrCond f_comp η w₁₁ ν₁₀ τ 1 0 = ν₁₀ := by
  simp [rrCond]

theorem rrIter_epoch_wrap {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    rrIter f_comp η w₁₁ ν₁₀ τ (k + 1) 1 = rrIter f_comp η w₁₁ ν₁₀ τ k (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [rrIter, Nat.add_mul]

theorem rrCond_epoch_wrap {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    rrCond f_comp η w₁₁ ν₁₀ τ (k + 1) 0 = rrCond f_comp η w₁₁ ν₁₀ τ k n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp [rrCond, Nat.add_mul]

private theorem rr_div_mod_aux {n k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    ((k - 1) * n + j.1) / n + 1 = k ∧ ((k - 1) * n + j.1) % n = j.1 := by
  have hn : 0 < n := j.pos
  have heq : (k - 1) * n + j.1 = j.1 + (k - 1) * n := Nat.add_comm _ _
  constructor
  · rw [heq, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.2, zero_add]
    omega
  · rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.2]

theorem rrCond_step {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1) =
      rrCond f_comp η w₁₁ ν₁₀ τ k j.1 +
        hadamardSq (rrGrad f_comp η w₁₁ ν₁₀ τ k j) := by
  have hn : 0 < n := j.pos
  obtain ⟨hdiv, hmod⟩ := rr_div_mod_aux hk j
  have hidx : (k - 1) * n + (j.1 + 1) = ((k - 1) * n + j.1) + 1 := by omega
  rw [rrCond, hidx, rrGlobalState_succ_of_pos _ _ _ _ _ hn]
  dsimp only
  have hj : (⟨((k - 1) * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
  rw [hdiv, hj]
  rfl

theorem rrIter_step {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)) (τ : ℕ → Equiv.Perm (Fin n))
    {k : ℕ} (hk : 1 ≤ k) (j : Fin n) :
    rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 2) =
      rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1) -
        η • hadamardMul (hadamardInvSqrt (rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)))
          (rrGrad f_comp η w₁₁ ν₁₀ τ k j) := by
  have hn : 0 < n := j.pos
  obtain ⟨hdiv, hmod⟩ := rr_div_mod_aux hk j
  have hidx1 : (k - 1) * n + (j.1 + 2 - 1) = ((k - 1) * n + j.1) + 1 := by omega
  rw [rrIter, hidx1, rrGlobalState_succ_of_pos _ _ _ _ _ hn, rrCond_step _ _ _ _ _ hk j]
  dsimp only
  have hj : (⟨((k - 1) * n + j.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := Fin.ext hmod
  rw [hdiv, hj]
  rfl

/-! ## Standing Lower-Boundedness & Numbered Assumptions 1–6 -/

/-- Standing lower-boundedness assumption `∀ w, f^* ≤ f(w)` (`Main_Results.tex:10, 62`). -/
def IsLowerBoundedBy {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ w : EuclideanSpace ℝ (Fin d), fStar ≤ f w

theorem isLowerBoundedBy_def {d : ℕ} (fStar : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLowerBoundedBy fStar f = ∀ w : EuclideanSpace ℝ (Fin d), fStar ≤ f w := by
  rfl

@[simp]
theorem isLowerBoundedBy_iff {d : ℕ} {fStar : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLowerBoundedBy fStar f ↔ ∀ w : EuclideanSpace ℝ (Fin d), fStar ≤ f w := by
  rfl

theorem isLowerBoundedBy_ciInf {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hb : BddBelow (Set.range f)) : IsLowerBoundedBy (⨅ w, f w) f :=
  fun w ↦ ciInf_le hb w

/-- Adapted unbiased stochastic gradient condition `𝔼[g_t | ℱ_t] = ∇f(w_t)` (`Intro.tex:5`,
`Main_Results.tex:7, 93`), including measurability and integrability of `g_t` so `gradFiltration g`
and `MeasureTheory.condExp` are free of junk-value defaults. -/
def IsUnbiasedStochasticGrad {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t ≥ 1, Measurable (g t) ∧ Integrable (g t) μ ∧
    (μ[g t | gradFiltration g t] =ᵐ[μ] fun ω ↦ gradient f (w t ω))

theorem isUnbiasedStochasticGrad_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsUnbiasedStochasticGrad μ f w g =
      ∀ t ≥ 1, Measurable (g t) ∧ Integrable (g t) μ ∧
        (μ[g t | gradFiltration g t] =ᵐ[μ] fun ω ↦ gradient f (w t ω)) := by
  rfl

@[simp]
theorem isUnbiasedStochasticGrad_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsUnbiasedStochasticGrad μ f w g ↔
      ∀ t ≥ 1, Measurable (g t) ∧ Integrable (g t) μ ∧
        (μ[g t | gradFiltration g t] =ᵐ[μ] fun ω ↦ gradient f (w t ω)) := by
  rfl

/-- **Assumption 1** (`assum: smooth`, `Main_Results.tex:12–16`): `L`-smoothness of `f` on
`EuclideanSpace ℝ (Fin d)`, expressed on the canonical `TauCeti.HasLipschitzGrad` carrier. -/
def IsLSmooth {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  TauCeti.HasLipschitzGrad L f (gradient f)

theorem isLSmooth_def {d : ℕ} (L : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLSmooth L f = TauCeti.HasLipschitzGrad L f (gradient f) := by
  rfl

@[simp]
theorem isLSmooth_iff {d : ℕ} {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLSmooth L f ↔
      0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d),
          ‖gradient f w₁ - gradient f w₂‖ ≤ L * ‖w₁ - w₂‖ := by
  rw [IsLSmooth, TauCeti.hasLipschitzGrad_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  constructor
  · intro h x
    exact (h x).differentiableAt
  · intro h x
    exact (h x).hasGradientAt.hasFDerivAt

/-- **Assumption 2** (`assum: affine`, `Main_Results.tex:18–23` and Remark 2 `D_0 = 0`,
`Main_Results.tex:65–67`): affine noise variance `𝔼[‖g_t‖^2 | ℱ_t] ≤ D_0 + D_1 ‖∇f(w_t)‖^2`
with `0 ≤ D_0` and `0 < D_1`. -/
def IsAffineNoiseVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (D₀ D₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1,
    Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ ∧
      (μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ≤ᵐ[μ]
        fun ω ↦ D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2)

theorem isAffineNoiseVariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (D₀ D₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsAffineNoiseVariance μ D₀ D₁ f w g =
      (0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1,
        Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ ∧
          (μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ≤ᵐ[μ]
            fun ω ↦ D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2)) := by
  rfl

@[simp]
theorem isAffineNoiseVariance_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {D₀ D₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsAffineNoiseVariance μ D₀ D₁ f w g ↔
      0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1,
        Integrable (fun ω ↦ ‖g t ω‖ ^ 2) μ ∧
          (μ[fun ω ↦ ‖g t ω‖ ^ 2 | gradFiltration g t] ≤ᵐ[μ]
            fun ω ↦ D₀ + D₁ * ‖gradient f (w t ω)‖ ^ 2) := by
  rfl

/-- **Assumption 3** (`assum: coordinate_affine`, `Main_Results.tex:324–328`): coordinatewise
affine noise variance `𝔼[|g_{t,i}|^2 | ℱ_t] ≤ D_0 + D_1 (∂_i f(w_t))^2` for all `t ≥ 1` and
`i ∈ [d]`. -/
def IsCoordAffineNoiseVariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (D₀ D₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1, ∀ i : Fin d,
    Integrable (fun ω ↦ ((g t ω).ofLp i) ^ 2) μ ∧
      (μ[fun ω ↦ ((g t ω).ofLp i) ^ 2 | gradFiltration g t] ≤ᵐ[μ]
        fun ω ↦ D₀ + D₁ * (partialDeriv f i (w t ω)) ^ 2)

theorem isCoordAffineNoiseVariance_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (D₀ D₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) :
    IsCoordAffineNoiseVariance μ D₀ D₁ f w g =
      (0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1, ∀ i : Fin d,
        Integrable (fun ω ↦ ((g t ω).ofLp i) ^ 2) μ ∧
          (μ[fun ω ↦ ((g t ω).ofLp i) ^ 2 | gradFiltration g t] ≤ᵐ[μ]
            fun ω ↦ D₀ + D₁ * (partialDeriv f i (w t ω)) ^ 2)) := by
  rfl

@[simp]
theorem isCoordAffineNoiseVariance_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {D₀ D₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsCoordAffineNoiseVariance μ D₀ D₁ f w g ↔
      0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ t ≥ 1, ∀ i : Fin d,
        Integrable (fun ω ↦ ((g t ω).ofLp i) ^ 2) μ ∧
          (μ[fun ω ↦ ((g t ω).ofLp i) ^ 2 | gradFiltration g t] ≤ᵐ[μ]
            fun ω ↦ D₀ + D₁ * (partialDeriv f i (w t ω)) ^ 2) := by
  rfl

/-- **Assumption 4** (`assum: rr_affine`, `Main_Results.tex:377–381`): reformulated affine noise
variance along the iterates `w_{k,i}` of Randomly-Reshuffled AdaGrad:
`(1 / n) ∑_{j=1}^n ‖∇f_j(w_{k,i})‖^2 ≤ D_0 + D_1 ‖∇f(w_{k,i})‖^2`. -/
def IsRRAffineVariance {n d : ℕ} (D₀ D₁ : ℝ)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) : Prop :=
  0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ k ≥ 1, ∀ i ∈ Finset.Icc 1 n,
    (1 / (n : ℝ)) *
        (∑ j : Fin n, ‖gradient (f_comp j) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2) ≤
      D₀ + D₁ * ‖gradient (rrObjective f_comp) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2

theorem isRRAffineVariance_def {n d : ℕ} (D₀ D₁ : ℝ)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) :
    IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ τ =
      (0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ k ≥ 1, ∀ i ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) *
            (∑ j : Fin n, ‖gradient (f_comp j) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2) ≤
          D₀ + D₁ * ‖gradient (rrObjective f_comp) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2) := by
  rfl

@[simp]
theorem isRRAffineVariance_iff {n d : ℕ} {D₀ D₁ : ℝ}
    {f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {η : ℝ} {w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d)}
    {τ : ℕ → Equiv.Perm (Fin n)} :
    IsRRAffineVariance D₀ D₁ f_comp η w₁₁ ν₁₀ τ ↔
      0 ≤ D₀ ∧ 0 < D₁ ∧ ∀ k ≥ 1, ∀ i ∈ Finset.Icc 1 n,
        (1 / (n : ℝ)) *
            (∑ j : Fin n, ‖gradient (f_comp j) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2) ≤
          D₀ + D₁ * ‖gradient (rrObjective f_comp) (rrIter f_comp η w₁₁ ν₁₀ τ k i)‖ ^ 2 := by
  rfl

/-- **Assumption 5** (`assum: stochatic_smooth`, `Main_Results.tex:385–390`): componentwise
`L`-smoothness `∀ i ∈ [n], IsLSmooth L f_i`. -/
def IsStochasticLSmooth {n d : ℕ} (L : ℝ)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L ∧ ∀ i : Fin n, IsLSmooth L (f_comp i)

theorem isStochasticLSmooth_def {n d : ℕ} (L : ℝ)
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsStochasticLSmooth L f_comp = (0 ≤ L ∧ ∀ i : Fin n, IsLSmooth L (f_comp i)) := by
  rfl

@[simp]
theorem isStochasticLSmooth_iff {n d : ℕ} {L : ℝ}
    {f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStochasticLSmooth L f_comp ↔ 0 ≤ L ∧ ∀ i : Fin n, IsLSmooth L (f_comp i) := by
  rfl

/-- **Assumption 6** (`assum: non-smooth`, `Main_Results.tex:404–407` with repaired radius
`‖w₁ - w₂‖ ≤ 1 / L₁` matching Lemma 4 `Appendix.tex:451–457` and Zhang et al., 2020; see
`README.md#formalization-notes` Item 1 and `Errata.lean`): local `(L₀, L₁)`-smoothness. -/
def IsL0L1Smooth {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
    ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₁ →
      ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖

theorem isL0L1Smooth_def {d : ℕ} (L₀ L₁ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsL0L1Smooth L₀ L₁ f =
      (0 ≤ L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₁ →
          ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖) := by
  rfl

@[simp]
theorem isL0L1Smooth_iff {d : ℕ} {L₀ L₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsL0L1Smooth L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 < L₁ ∧ Differentiable ℝ f ∧
        ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), ‖w₁ - w₂‖ ≤ 1 / L₁ →
          ‖gradient f w₁ - gradient f w₂‖ ≤ (L₁ * ‖gradient f w₁‖ + L₀) * ‖w₁ - w₂‖ := by
  rfl

/-! ## Auxiliary Potentials, Convergence Metrics, and Theorem 1 Constants -/

/-- Auxiliary function `ξ(t) = ‖∇f(w_t)‖^2 / √ν_t` (`Main_Results.tex:119`). -/
noncomputable def adaGradNormAux {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
    Real.sqrt (adaGradNormCond ν₀ g t ω)

theorem adaGradNormAux_def {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adaGradNormAux f η w₁ ν₀ g t ω =
      ‖gradient f (adaGradNormIter η w₁ ν₀ g t ω)‖ ^ 2 /
        Real.sqrt (adaGradNormCond ν₀ g t ω) := by
  rfl

@[simp]
theorem adaGradNormAux_zero {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ)
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    adaGradNormAux f η w₁ ν₀ g 0 ω = ‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀ := by
  rfl

/-- Coordinate `l` of the AdaGrad auxiliary function `ξ̃_l(t) = (∂_l f(w_t))^2 / √ν_{t,l}`
(`Appendix.tex:103`). -/
noncomputable def adaGradCoordAuxCoord {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (l : Fin d) (t : ℕ) (ω : Ω) : ℝ :=
  (partialDeriv f l (adaGradIter η w₁ ν₀ g t ω)) ^ 2 /
    Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l)

theorem adaGradCoordAuxCoord_def {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (l : Fin d) (t : ℕ) (ω : Ω) :
    adaGradCoordAuxCoord f η w₁ ν₀ g l t ω =
      (partialDeriv f l (adaGradIter η w₁ ν₀ g t ω)) ^ 2 /
        Real.sqrt ((adaGradCond ν₀ g t ω).ofLp l) := by
  rfl

/-- Coordinatewise AdaGrad auxiliary function `ξ̃(t) = ∑_{l=1}^d (∂_l f(w_t))^2 / √ν_{t,l}`
(`Main_Results.tex:335`). -/
noncomputable def adaGradCoordAux {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  ∑ l : Fin d, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω

theorem adaGradCoordAux_def {Ω : Type*} {d : ℕ}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁ ν₀ : EuclideanSpace ℝ (Fin d))
    (g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    adaGradCoordAux f η w₁ ν₀ g t ω =
      ∑ l : Fin d, adaGradCoordAuxCoord f η w₁ ν₀ g l t ω := by
  rfl

/-- Randomly-reshuffled AdaGrad auxiliary potential
`ξ̄(k) = ∑_{j=1}^n ∑_{l=1}^d |∂_l f(w_{k,1})| |∂_l f_{τ_{k,j}}(w_{k,j})| / √ν_{k,j,l}`
(`Main_Results.tex:397`, `Appendix.tex:239`). -/
noncomputable def rrAux {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) : ℝ :=
  ∑ j : Fin n, ∑ l : Fin d,
    |partialDeriv (rrObjective f_comp) l (rrIter f_comp η w₁₁ ν₁₀ τ k 1)| *
      |partialDeriv (f_comp (τ k j)) l (rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1))| /
        Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l)

theorem rrAux_def {n d : ℕ}
    (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η : ℝ)
    (w₁₁ ν₁₀ : EuclideanSpace ℝ (Fin d))
    (τ : ℕ → Equiv.Perm (Fin n)) (k : ℕ) :
    rrAux f_comp η w₁₁ ν₁₀ τ k =
      ∑ j : Fin n, ∑ l : Fin d,
        |partialDeriv (rrObjective f_comp) l (rrIter f_comp η w₁₁ ν₁₀ τ k 1)| *
          |partialDeriv (f_comp (τ k j)) l (rrIter f_comp η w₁₁ ν₁₀ τ k (j.1 + 1))| /
            Real.sqrt ((rrCond f_comp η w₁₁ ν₁₀ τ k (j.1 + 1)).ofLp l) := by
  rfl

/-- Constant `C₁` in Theorem 1 (`Main_Results.tex:62–63`), where `w₀ = w₁`. -/
noncomputable def thm1ConstC1 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar L D₀ D₁ η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) : ℝ :=
  4 * (f w₁ - fStar + (η * D₁ / 2) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
    (2 * η * (L * η * D₁) ^ 2 + η * D₁ * (L * η) ^ 2 + (η / 2) * D₀) *
      (1 / Real.sqrt ν₀) - (L / 2) * η ^ 2 * Real.log ν₀) / η

theorem thm1ConstC1_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (fStar L D₀ D₁ η : ℝ) (w₁ : EuclideanSpace ℝ (Fin d)) (ν₀ : ℝ) :
    thm1ConstC1 f fStar L D₀ D₁ η w₁ ν₀ =
      4 * (f w₁ - fStar + (η * D₁ / 2) * (‖gradient f w₁‖ ^ 2 / Real.sqrt ν₀) +
        (2 * η * (L * η * D₁) ^ 2 + η * D₁ * (L * η) ^ 2 + (η / 2) * D₀) *
          (1 / Real.sqrt ν₀) - (L / 2) * η ^ 2 * Real.log ν₀) / η := by
  rfl

/-- Constant `C₂ := 2 L η` in Theorem 1 (`Main_Results.tex:63`). -/
def thm1ConstC2 (L η : ℝ) : ℝ :=
  2 * L * η

theorem thm1ConstC2_def (L η : ℝ) : thm1ConstC2 L η = 2 * L * η := by
  rfl

@[simp]
theorem thm1ConstC2_apply (L η : ℝ) : thm1ConstC2 L η = 2 * L * η := by
  rfl

/-- Constant `C₃ := 4 D₁ C₁ + 48 C₂ D₁ ln(4 C₂ D₁ + e) + 2 √ν₀` in Theorem 1
(`Main_Results.tex:63`). -/
noncomputable def thm1ConstC3 (C₁ C₂ D₁ ν₀ : ℝ) : ℝ :=
  4 * D₁ * C₁ + 48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) + 2 * Real.sqrt ν₀

theorem thm1ConstC3_def (C₁ C₂ D₁ ν₀ : ℝ) :
    thm1ConstC3 C₁ C₂ D₁ ν₀ =
      4 * D₁ * C₁ + 48 * C₂ * D₁ * Real.log (4 * C₂ * D₁ + Real.exp 1) + 2 * Real.sqrt ν₀ := by
  rfl

/-- Right-hand side high-probability convergence bound in Theorem 1 (`Main_Results.tex:60`). -/
noncomputable def thm1Bound (D₀ C₁ C₂ C₃ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.sqrt (2 * D₀) *
      (2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) + C₁) /
      (Real.sqrt (T : ℝ) * δ ^ 2) +
    C₃ * (C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) /
      ((T : ℝ) * δ ^ 2)

theorem thm1Bound_def (D₀ C₁ C₂ C₃ : ℝ) (T : ℕ) (δ : ℝ) :
    thm1Bound D₀ C₁ C₂ C₃ T δ =
      2 * Real.sqrt (2 * D₀) *
          (2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃) + C₁) /
          (Real.sqrt (T : ℝ) * δ ^ 2) +
        C₃ * (C₁ + 2 * C₂ * Real.log (2 * Real.sqrt (2 * D₀ * (T : ℝ)) + C₃)) /
          ((T : ℝ) * δ ^ 2) := by
  rfl

/-- Minimum squared gradient norm `min_{t ∈ [T]} ‖∇f(w_t)‖^2` over `t ∈ {1, …, T}`
(`Main_Results.tex:60, 333, 395, 416`), returning `0` when `T = 0` (theorems assume `1 ≤ T`). -/
noncomputable def minGradNormSq {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) : ℝ :=
  if hT : 1 ≤ T then
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ‖gradient f (w t)‖ ^ 2)
  else
    0

theorem minGradNormSq_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    minGradNormSq f w T =
      if hT : 1 ≤ T then
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT) (fun t ↦ ‖gradient f (w t)‖ ^ 2)
      else
        0 := by
  rfl

theorem minGradNormSq_le {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {t T : ℕ} (ht1 : 1 ≤ t) (htT : t ≤ T) :
    minGradNormSq f w T ≤ ‖gradient f (w t)‖ ^ 2 := by
  have hT : 1 ≤ T := ht1.trans htT
  simp only [minGradNormSq_def, hT, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨ht1, htT⟩)

theorem le_minGradNormSq_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℕ → EuclideanSpace ℝ (Fin d)} {T : ℕ} (hT : 1 ≤ T) {c : ℝ} :
    c ≤ minGradNormSq f w T ↔ ∀ t ∈ Finset.Icc 1 T, c ≤ ‖gradient f (w t)‖ ^ 2 := by
  simp only [minGradNormSq_def, hT, ↓reduceDIte, Finset.le_inf'_iff]

theorem minGradNormSq_nonneg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    0 ≤ minGradNormSq f w T := by
  by_cases hT : 1 ≤ T
  · rw [le_minGradNormSq_iff hT]
    intro t _
    exact sq_nonneg _
  · simp [minGradNormSq_def, hT]

theorem minGradNormSq_mul_le_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) {T : ℕ} (_hT : 1 ≤ T) :
    (T : ℝ) * minGradNormSq f w T ≤ ∑ t ∈ Finset.Icc 1 T, ‖gradient f (w t)‖ ^ 2 := by
  have hcard : ((Finset.Icc 1 T).card : ℝ) = (T : ℝ) := by
    simp [Nat.card_Icc]
  rw [← hcard, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun t ht ↦ ?_
  have ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  exact minGradNormSq_le f w ht1 htT

/-- Divergence of an optimization trajectory on `f` (`Main_Results.tex:422–425`,
`Appendix.tex:677`): `‖∇f(w_t)‖ → +∞` as `t → ∞` (which in particular prevents `∇f(w_t) → 0`
and forces `‖w_t‖ → +∞` when `∇f` is continuous). -/
def DivergesGradNorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Tendsto (fun t ↦ ‖gradient f (w t)‖) atTop atTop

theorem divergesGradNorm_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) :
    DivergesGradNorm f w = Tendsto (fun t ↦ ‖gradient f (w t)‖) atTop atTop := by
  rfl

@[simp]
theorem divergesGradNorm_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : ℕ → EuclideanSpace ℝ (Fin d)} :
    DivergesGradNorm f w ↔ Tendsto (fun t ↦ ‖gradient f (w t)‖) atTop atTop := by
  rfl

end Papers.arxiv_2305_18471
