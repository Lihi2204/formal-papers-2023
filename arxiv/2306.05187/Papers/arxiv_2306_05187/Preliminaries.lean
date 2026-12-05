module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Bai, Yujie Wang, Xiaogang Xiong,
   Mikhail Svinin, "Safe Adaptive Multi-Agent Coverage Control", arXiv:2306.05187,
   https://arxiv.org/abs/2306.05187. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.VoronoiTessellation
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Order.Monotone

/-!
# Preliminaries: Control Barrier Functions, FAT, and CVT

Formalization of the preliminaries for safe adaptive multi-agent coverage control under standard
Lean axioms:

1. **Zeroing Control Barrier Functions (CBFs)**: safe set `cbfSafeSet`, Lie derivatives
   `lieDerivF` and `lieDerivG`, the zeroing CBF condition `IsZeroingCBF`, the admissible control
   set `cbfControlSet`, and forward invariance with exponential barrier lower bound
   `cbf_forward_invariant`.
2. **Function Approximation Technique (FAT)**: the 1-indexed trigonometric Fourier basis
   `fourierBasis` on a time horizon `T`, periodicity, uniform unit bound, and the finite-series
   approximator `fatApprox` with norm bound `norm_fatApprox_le`.
3. **Centroidal Voronoi Tessellations (CVTs)**: domain-restricted Voronoi cells
   `domainVoronoiCell`, convexity, closedness, measurability, domain covering, cell mass
   `voronoiMass`, cell centroid `voronoiCentroid`, locational cost `locationalCost`, strict
   positivity of cell mass `voronoiMass_pos`, the parallel-axis cell cost decomposition
   `cellCost_eq_centroidCost_add`, and the CVT equilibrium condition `IsCVTConfig`.
-/

public section

open Filter MeasureTheory Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2306_05187

/-! ## Control Barrier Functions -/

section ControlBarrierFunctions

section SafeSet

variable {E : Type*}

/-- The safe set `{x | 0 ≤ h x}` associated with a barrier function `h : E → ℝ`. -/
def cbfSafeSet (h : E → ℝ) : Set E := {x | 0 ≤ h x}

/-- Definitional equality for `cbfSafeSet`. -/
theorem cbfSafeSet_def (h : E → ℝ) : cbfSafeSet h = {x | 0 ≤ h x} := by
  unfold cbfSafeSet; rfl

/-- Membership characterization for `cbfSafeSet`. -/
@[simp, grind =]
theorem mem_cbfSafeSet_iff {h : E → ℝ} {x : E} : x ∈ cbfSafeSet h ↔ 0 ≤ h x := by
  unfold cbfSafeSet; rfl

/-- If `h` is continuous, then `cbfSafeSet h` is closed. -/
theorem isClosed_cbfSafeSet [TopologicalSpace E] {h : E → ℝ} (hh : Continuous h) :
    IsClosed (cbfSafeSet h) :=
  isClosed_Ici.preimage hh

end SafeSet

section LieDerivatives

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lie derivative `L_f h(x) = Dh(x)(f(x))` of `h` along the drift vector field `f`. -/
noncomputable def lieDerivF (f : E → E) (h : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ h x (f x)

/-- Definitional equality for `lieDerivF`. -/
theorem lieDerivF_def (f : E → E) (h : E → ℝ) (x : E) :
    lieDerivF f h x = fderiv ℝ h x (f x) := by
  unfold lieDerivF; rfl

/-- Evaluation lemma for `lieDerivF`. -/
@[simp, grind =]
theorem lieDerivF_apply (f : E → E) (h : E → ℝ) (x : E) :
    lieDerivF f h x = fderiv ℝ h x (f x) := by
  unfold lieDerivF; rfl

/-- Lie derivative `L_g h(x) u = Dh(x)(g(x, u))` of `h` along the input vector field `g`. -/
noncomputable def lieDerivG (g : E → V → E) (h : E → ℝ) (x : E) (u : V) : ℝ :=
  fderiv ℝ h x (g x u)

/-- Definitional equality for `lieDerivG`. -/
theorem lieDerivG_def (g : E → V → E) (h : E → ℝ) (x : E) (u : V) :
    lieDerivG g h x u = fderiv ℝ h x (g x u) := by
  unfold lieDerivG; rfl

/-- Evaluation lemma for `lieDerivG`. -/
@[simp, grind =]
theorem lieDerivG_apply (g : E → V → E) (h : E → ℝ) (x : E) (u : V) :
    lieDerivG g h x u = fderiv ℝ h x (g x u) := by
  unfold lieDerivG; rfl

/-- Linearity of the Fréchet derivative combines `lieDerivF` and `lieDerivG` along
`f x + g x u`. -/
theorem lieDerivF_add_lieDerivG (f : E → E) (g : E → V → E) (h : E → ℝ) (x : E) (u : V) :
    lieDerivF f h x + lieDerivG g h x u = fderiv ℝ h x (f x + g x u) := by
  simp only [lieDerivF_apply, lieDerivG_apply, map_add]

/-- Zeroing control barrier function condition: there exists a decay rate `γ > 0` such that at
every state `x` some admissible input `u ∈ U` satisfies
`0 ≤ L_f h(x) + L_g h(x) u + γ * h(x)`. -/
def IsZeroingCBF (f : E → E) (g : E → V → E) (h : E → ℝ) (U : Set V) : Prop :=
  ∃ γ > (0 : ℝ), ∀ x, ∃ u ∈ U, 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x

/-- Definitional equality for `IsZeroingCBF`. -/
theorem isZeroingCBF_def (f : E → E) (g : E → V → E) (h : E → ℝ) (U : Set V) :
    IsZeroingCBF f g h U =
      (∃ γ > (0 : ℝ), ∀ x, ∃ u ∈ U, 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x) := by
  unfold IsZeroingCBF; rfl

/-- Unfolding equivalence for `IsZeroingCBF`. -/
@[simp, grind =]
theorem isZeroingCBF_iff {f : E → E} {g : E → V → E} {h : E → ℝ} {U : Set V} :
    IsZeroingCBF f g h U ↔
      ∃ γ > (0 : ℝ), ∀ x, ∃ u ∈ U, 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x := by
  unfold IsZeroingCBF; rfl

/-- Set of admissible control inputs `K_bf(x)` at state `x` enforcing the zeroing CBF inequality
with rate `γ`. -/
def cbfControlSet (f : E → E) (g : E → V → E) (h : E → ℝ) (γ : ℝ) (U : Set V) (x : E) : Set V :=
  {u ∈ U | 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x}

/-- Definitional equality for `cbfControlSet`. -/
theorem cbfControlSet_def (f : E → E) (g : E → V → E) (h : E → ℝ) (γ : ℝ) (U : Set V) (x : E) :
    cbfControlSet f g h γ U x =
      {u ∈ U | 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x} := by
  unfold cbfControlSet; rfl

/-- Membership characterization for `cbfControlSet`. -/
@[simp, grind =]
theorem mem_cbfControlSet_iff {f : E → E} {g : E → V → E} {h : E → ℝ} {γ : ℝ} {U : Set V}
    {x : E} {u : V} :
    u ∈ cbfControlSet f g h γ U x ↔
      u ∈ U ∧ 0 ≤ lieDerivF f h x + lieDerivG g h x u + γ * h x := by
  unfold cbfControlSet; rfl

/-- `IsZeroingCBF` holds if and only if `cbfControlSet` is nonempty at every state for some
`γ > 0`. -/
theorem isZeroingCBF_iff_nonempty_cbfControlSet {f : E → E} {g : E → V → E} {h : E → ℝ}
    {U : Set V} :
    IsZeroingCBF f g h U ↔ ∃ γ > (0 : ℝ), ∀ x, (cbfControlSet f g h γ U x).Nonempty := by
  unfold IsZeroingCBF cbfControlSet; rfl

private lemma exp_barrier_le {φ φ' : ℝ → ℝ} {c : ℝ}
    (hderiv : ∀ s ≥ (0 : ℝ), HasDerivAt φ (φ' s) s)
    (hbound : ∀ s ≥ (0 : ℝ), φ' s ≤ c * φ s) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ φ 0 * Real.exp (c * t) := by
  let ψ : ℝ → ℝ := fun s ↦ φ s * Real.exp (-c * s)
  have hψ_deriv : ∀ s ≥ (0 : ℝ),
      HasDerivAt ψ (φ' s * Real.exp (-c * s) + φ s * (Real.exp (-c * s) * (-c))) s := by
    intro s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (-c * r)) (Real.exp (-c * s) * (-c)) s := by
      have hlin : HasDerivAt (fun r ↦ -c * r) (-c) s := by
        simpa using (hasDerivAt_id s).const_mul (-c)
      exact hlin.exp
    exact (hderiv s hs).mul hexp
  have hψ_cont : ContinuousOn ψ (Icc 0 t) :=
    fun s hs ↦ (hψ_deriv s hs.1).continuousAt.continuousWithinAt
  have hanti : AntitoneOn ψ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_cont ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hψ_deriv s hs.1.le).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hψ_deriv s hs.1.le).deriv]
      have hb := hbound s hs.1.le
      have hexp_pos : 0 ≤ Real.exp (-c * s) := (Real.exp_pos _).le
      nlinarith
  have hle : ψ t ≤ ψ 0 := hanti (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hψ0 : ψ 0 = φ 0 := by simp [ψ]
  have hψt : φ t = ψ t * Real.exp (c * t) := by
    dsimp only [ψ]
    rw [mul_assoc, ← Real.exp_add]
    simp
  rw [hψt]
  rw [hψ0] at hle
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- Exponential barrier lower bound along any trajectory `x` driven by controls in
`cbfControlSet`: `h (x 0) * exp (-γ * t) ≤ h (x t)` for all `t ≥ 0`. -/
theorem cbf_exp_lower_bound {f : E → E} {g : E → V → E} {h : E → ℝ} {γ : ℝ} {U : Set V}
    {x : ℝ → E} {u : ℝ → V} (hh : ∀ z, DifferentiableAt ℝ h z)
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (f (x t) + g (x t) (u t)) t)
    (hu : ∀ t ≥ (0 : ℝ), u t ∈ cbfControlSet f g h γ U (x t))
    {t : ℝ} (ht : 0 ≤ t) :
    h (x 0) * Real.exp (-γ * t) ≤ h (x t) := by
  have hd : ∀ s ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ h (x r)) (fderiv ℝ h (x s) (f (x s) + g (x s) (u s))) s := fun s hs ↦
    (hh (x s)).hasFDerivAt.comp_hasDerivAt s (hx s hs)
  have hd_neg : ∀ s ≥ (0 : ℝ),
      HasDerivAt (fun r ↦ -h (x r))
        (-fderiv ℝ h (x s) (f (x s) + g (x s) (u s))) s := fun s hs ↦
    (hd s hs).neg
  have hbound : ∀ s ≥ (0 : ℝ),
      -fderiv ℝ h (x s) (f (x s) + g (x s) (u s)) ≤ -γ * (-h (x s)) := by
    intro s hs
    have hlie := (mem_cbfControlSet_iff.mp (hu s hs)).2
    rw [lieDerivF_add_lieDerivG] at hlie
    linarith
  have hdec := exp_barrier_le hd_neg hbound ht
  linarith

/-- **Forward invariance of the CBF safe set**: if `x 0 ∈ cbfSafeSet h` and `u t ∈ cbfControlSet`
for all `t ≥ 0`, then `x t ∈ cbfSafeSet h` and `h (x 0) * exp (-γ * t) ≤ h (x t)` for all
`t ≥ 0`. -/
theorem cbf_forward_invariant {f : E → E} {g : E → V → E} {h : E → ℝ} {γ : ℝ} {U : Set V}
    {x : ℝ → E} {u : ℝ → V} (hh : ∀ z, DifferentiableAt ℝ h z)
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (f (x t) + g (x t) (u t)) t)
    (hu : ∀ t ≥ (0 : ℝ), u t ∈ cbfControlSet f g h γ U (x t))
    (hx0 : x 0 ∈ cbfSafeSet h) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ cbfSafeSet h ∧ h (x 0) * Real.exp (-γ * t) ≤ h (x t) := by
  have hlow := cbf_exp_lower_bound hh hx hu ht
  refine ⟨?_, hlow⟩
  rw [mem_cbfSafeSet_iff] at hx0 ⊢
  exact (mul_nonneg hx0 (Real.exp_pos _).le).trans hlow

/-- When `0 < γ`, any initial safety violation `max (-h (x t)) 0` decays exponentially to `0` as
`t → +∞`. -/
theorem cbf_violation_tendsto_zero {f : E → E} {g : E → V → E} {h : E → ℝ} {γ : ℝ} {U : Set V}
    {x : ℝ → E} {u : ℝ → V} (hγ : 0 < γ) (hh : ∀ z, DifferentiableAt ℝ h z)
    (hx : ∀ t ≥ (0 : ℝ), HasDerivAt x (f (x t) + g (x t) (u t)) t)
    (hu : ∀ t ≥ (0 : ℝ), u t ∈ cbfControlSet f g h γ U (x t)) :
    Tendsto (fun t ↦ max (-h (x t)) 0) atTop (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ max (-h (x 0)) 0 * Real.exp (-γ * t)) atTop (𝓝 0) := by
    have hneg : Tendsto (fun t : ℝ ↦ -γ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) tendsto_id
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (max (-h (x 0)) 0)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ le_max_right _ _) ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hlow := cbf_exp_lower_bound hh hx hu ht
  refine max_le ?_ (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
  have h1 : -h (x t) ≤ -h (x 0) * Real.exp (-γ * t) := by linarith
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

end LieDerivatives

end ControlBarrierFunctions

/-! ## Function Approximation Technique (FAT) -/

section FunctionApproximationTechnique

private lemma cos_add_nat_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.cos (x + (k : ℝ) * (2 * Real.pi)) = Real.cos x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    push_cast
    have harg :
        x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, ih, Real.cos_add_two_pi]

private lemma sin_add_nat_mul_two_pi (k : ℕ) (x : ℝ) :
    Real.sin (x + (k : ℝ) * (2 * Real.pi)) = Real.sin x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    push_cast
    have harg :
        x + ((k : ℝ) + 1) * (2 * Real.pi) = (x + 2 * Real.pi) + (k : ℝ) * (2 * Real.pi) := by
      ring
    rw [harg, ih, Real.sin_add_two_pi]

/-- 1-indexed trigonometric Fourier basis function `ψ_j(t)` on period `T`:
`ψ_1(t) = 1`, `ψ_{2l}(t) = cos(2πlt / T)`, `ψ_{2l+1}(t) = sin(2πlt / T)` for `l ≥ 1`, and
`ψ_0(t) = 0`. -/
noncomputable def fourierBasis (T : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if j = 0 then 0
  else if j = 1 then 1
  else if Even j then Real.cos (2 * Real.pi * (j / 2 : ℕ) * t / T)
  else Real.sin (2 * Real.pi * (j / 2 : ℕ) * t / T)

/-- Definitional equality for `fourierBasis`. -/
theorem fourierBasis_def (T : ℝ) (j : ℕ) (t : ℝ) :
    fourierBasis T j t =
      if j = 0 then 0
      else if j = 1 then 1
      else if Even j then Real.cos (2 * Real.pi * (j / 2 : ℕ) * t / T)
      else Real.sin (2 * Real.pi * (j / 2 : ℕ) * t / T) := by
  unfold fourierBasis; rfl

/-- Evaluation of `fourierBasis` at index `0`. -/
@[simp, grind =]
theorem fourierBasis_zero (T t : ℝ) : fourierBasis T 0 t = 0 := by
  simp [fourierBasis_def]

/-- Evaluation of `fourierBasis` at index `1` (constant mode). -/
@[simp, grind =]
theorem fourierBasis_one (T t : ℝ) : fourierBasis T 1 t = 1 := by
  simp [fourierBasis_def]

/-- Evaluation of `fourierBasis` at even positive index `2 * l` (`0 < l`). -/
@[simp]
theorem fourierBasis_two_mul (T : ℝ) {l : ℕ} (hl : 0 < l) (t : ℝ) :
    fourierBasis T (2 * l) t = Real.cos (2 * Real.pi * (l : ℝ) * t / T) := by
  have hev : Even (2 * l) := even_two_mul l
  simp [fourierBasis_def, hl.ne', hev]

/-- Evaluation of `fourierBasis` at odd index `2 * l + 1` (`0 < l`). -/
@[simp]
theorem fourierBasis_two_mul_add_one (T : ℝ) {l : ℕ} (hl : 0 < l) (t : ℝ) :
    fourierBasis T (2 * l + 1) t = Real.sin (2 * Real.pi * (l : ℝ) * t / T) := by
  have hodd : ¬ Even (2 * l + 1) := by simp
  have hdiv : (2 * l + 1) / 2 = l := by omega
  simp [fourierBasis_def, hl.ne', hodd, hdiv]

/-- Every Fourier basis function `fourierBasis T j` is continuous in time. -/
theorem continuous_fourierBasis (T : ℝ) (j : ℕ) : Continuous (fourierBasis T j) := by
  have heq : fourierBasis T j = fun t ↦
      if j = 0 then 0
      else if j = 1 then 1
      else if Even j then Real.cos (2 * Real.pi * (j / 2 : ℕ) * t / T)
      else Real.sin (2 * Real.pi * (j / 2 : ℕ) * t / T) := by
    ext t; exact fourierBasis_def T j t
  rw [heq]
  split_ifs
  · exact continuous_const
  · exact continuous_const
  · fun_prop
  · fun_prop

/-- Every Fourier basis function is uniformly bounded in magnitude by `1`. -/
theorem abs_fourierBasis_le_one (T : ℝ) (j : ℕ) (t : ℝ) : |fourierBasis T j t| ≤ 1 := by
  rw [fourierBasis_def]
  split_ifs
  · norm_num
  · norm_num
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sin_le_one _

/-- For `T ≠ 0`, every Fourier basis function is `T`-periodic. -/
theorem fourierBasis_periodic {T : ℝ} (hT : T ≠ 0) (j : ℕ) (t : ℝ) :
    fourierBasis T j (t + T) = fourierBasis T j t := by
  have harg : 2 * Real.pi * (j / 2 : ℕ) * (t + T) / T =
      2 * Real.pi * (j / 2 : ℕ) * t / T + (j / 2 : ℕ) * (2 * Real.pi) := by
    field_simp
  rw [fourierBasis_def, fourierBasis_def]
  split_ifs
  · rfl
  · rfl
  · rw [harg, cos_add_nat_mul_two_pi]
  · rw [harg, sin_add_nat_mul_two_pi]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite Fourier series FAT approximant `∑_{j=1}^N ψ_j(t) d_j` parameterized by weights
`d : Fin N → E`. -/
noncomputable def fatApprox {N : ℕ} (T : ℝ) (d : Fin N → E) (t : ℝ) : E :=
  ∑ j : Fin N, fourierBasis T (j.1 + 1) t • d j

/-- Definitional equality for `fatApprox`. -/
theorem fatApprox_def {N : ℕ} (T : ℝ) (d : Fin N → E) (t : ℝ) :
    fatApprox T d t = ∑ j : Fin N, fourierBasis T (j.1 + 1) t • d j := by
  unfold fatApprox; rfl

/-- Evaluation lemma for `fatApprox`. -/
@[simp, grind =]
theorem fatApprox_apply {N : ℕ} (T : ℝ) (d : Fin N → E) (t : ℝ) :
    fatApprox T d t = ∑ j : Fin N, fourierBasis T (j.1 + 1) t • d j := by
  unfold fatApprox; rfl

/-- The FAT approximant `fatApprox T d` is continuous in time. -/
theorem continuous_fatApprox {N : ℕ} (T : ℝ) (d : Fin N → E) : Continuous (fatApprox T d) := by
  have heq : fatApprox T d = fun t ↦ ∑ j : Fin N, fourierBasis T (j.1 + 1) t • d j := by
    ext t; exact fatApprox_apply T d t
  rw [heq]
  have hterm : ∀ j : Fin N, Continuous (fun t ↦ fourierBasis T (j.1 + 1) t • d j) := fun j ↦
    (continuous_fourierBasis T (j.1 + 1)).smul continuous_const
  fun_prop

/-- For `T ≠ 0`, `fatApprox T d` is `T`-periodic. -/
theorem fatApprox_periodic {N : ℕ} {T : ℝ} (hT : T ≠ 0) (d : Fin N → E) (t : ℝ) :
    fatApprox T d (t + T) = fatApprox T d t := by
  simp only [fatApprox_apply, fourierBasis_periodic hT]

/-- Pointwise norm bound `‖fatApprox T d t‖ ≤ ∑ j, ‖d j‖` following from `|ψ_j(t)| ≤ 1`. -/
theorem norm_fatApprox_le {N : ℕ} (T : ℝ) (d : Fin N → E) (t : ℝ) :
    ‖fatApprox T d t‖ ≤ ∑ j : Fin N, ‖d j‖ := by
  calc ‖fatApprox T d t‖
      = ‖∑ j : Fin N, fourierBasis T (j.1 + 1) t • d j‖ := by rw [fatApprox_apply]
    _ ≤ ∑ j : Fin N, ‖fourierBasis T (j.1 + 1) t • d j‖ := norm_sum_le _ _
    _ = ∑ j : Fin N, |fourierBasis T (j.1 + 1) t| * ‖d j‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin N, 1 * ‖d j‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (abs_fourierBasis_le_one T (j.1 + 1) t) (norm_nonneg _)
    _ = ∑ j : Fin N, ‖d j‖ := by simp only [one_mul]

end FunctionApproximationTechnique

/-! ## Centroidal Voronoi Tessellation (CVT) -/

section CentroidalVoronoiTessellation

section DomainCells

variable {E : Type*} [PseudoMetricSpace E]

/-- Domain-restricted Voronoi cell `V_i(p) = D ∩ voronoiCell (range p) (p i)` of agent `i`. -/
def domainVoronoiCell {n : ℕ} (D : Set E) (p : Fin n → E) (i : Fin n) : Set E :=
  D ∩ Metric.voronoiCell (Set.range p) (p i)

/-- Definitional equality for `domainVoronoiCell`. -/
theorem domainVoronoiCell_def {n : ℕ} (D : Set E) (p : Fin n → E) (i : Fin n) :
    domainVoronoiCell D p i = D ∩ Metric.voronoiCell (Set.range p) (p i) := by
  unfold domainVoronoiCell; rfl

/-- Membership characterization for `domainVoronoiCell`. -/
@[simp, grind =]
theorem mem_domainVoronoiCell_iff {n : ℕ} {D : Set E} {p : Fin n → E} {i : Fin n} {q : E} :
    q ∈ domainVoronoiCell D p i ↔ q ∈ D ∧ ∀ j : Fin n, dist q (p i) ≤ dist q (p j) := by
  simp [domainVoronoiCell_def, Metric.mem_voronoiCell_iff]

/-- If `D` is closed, then every `domainVoronoiCell D p i` is closed. -/
theorem isClosed_domainVoronoiCell {n : ℕ} {D : Set E} (hD : IsClosed D) (p : Fin n → E)
    (i : Fin n) : IsClosed (domainVoronoiCell D p i) :=
  hD.inter (Metric.isClosed_voronoiCell (Set.range p) (p i))

/-- If `D` is measurable in a Borel pseudometric space, then every `domainVoronoiCell D p i` is
measurable. -/
theorem measurableSet_domainVoronoiCell [MeasurableSpace E] [BorelSpace E] {n : ℕ} {D : Set E}
    (hD : MeasurableSet D) (p : Fin n → E) (i : Fin n) :
    MeasurableSet (domainVoronoiCell D p i) :=
  hD.inter (Metric.isClosed_voronoiCell (Set.range p) (p i)).measurableSet

/-- For any positive number of agents `0 < n`, the domain Voronoi cells cover `D`. -/
theorem iUnion_domainVoronoiCell_eq {n : ℕ} (hn : 0 < n) (D : Set E) (p : Fin n → E) :
    (⋃ i : Fin n, domainVoronoiCell D p i) = D := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hcov : (⋃ x ∈ Set.range p, Metric.voronoiCell (Set.range p) x) = Set.univ :=
    Metric.iUnion_voronoiCell_of_finite (Set.finite_range p) ⟨p i₀, Set.mem_range_self i₀⟩
  have hcov' : (⋃ i : Fin n, Metric.voronoiCell (Set.range p) (p i)) = Set.univ := by
    simpa only [Set.biUnion_range] using hcov
  calc (⋃ i : Fin n, domainVoronoiCell D p i)
      = ⋃ i : Fin n, (D ∩ Metric.voronoiCell (Set.range p) (p i)) := by
          simp only [domainVoronoiCell_def]
    _ = D ∩ ⋃ i : Fin n, Metric.voronoiCell (Set.range p) (p i) := (Set.inter_iUnion _ _).symm
    _ = D ∩ Set.univ := by rw [hcov']
    _ = D := Set.inter_univ D

end DomainCells

section NormedCells

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Norm-based membership characterization for `domainVoronoiCell` over distinct indices `i ≠ j`. -/
theorem mem_domainVoronoiCell_iff_norm_ne {n : ℕ} {D : Set E} {p : Fin n → E} {i : Fin n} {q : E} :
    q ∈ domainVoronoiCell D p i ↔ q ∈ D ∧ ∀ j : Fin n, i ≠ j → ‖q - p i‖ ≤ ‖q - p j‖ := by
  rw [mem_domainVoronoiCell_iff]
  simp only [dist_eq_norm]
  refine and_congr_right fun _ ↦ ⟨fun h j _ ↦ h j, fun h j ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · exact h j hij

end NormedCells

section InnerProductCells

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `D` is convex, then every `domainVoronoiCell D p i` is convex. -/
theorem convex_domainVoronoiCell {n : ℕ} {D : Set E} (hD : Convex ℝ D) (p : Fin n → E)
    (i : Fin n) : Convex ℝ (domainVoronoiCell D p i) :=
  hD.inter (Metric.convex_voronoiCell (Set.range p) (p i))

end InnerProductCells

section MassAndCost

variable {E : Type*} [SeminormedAddCommGroup E] [MeasureSpace E]

/-- Mass `m_i = ∫_{V_i} φ(q) dq` of the `i`-th Voronoi cell with respect to density `φ`. -/
noncomputable def voronoiMass {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) : ℝ :=
  ∫ q in domainVoronoiCell D p i, φ q

/-- Definitional equality for `voronoiMass`. -/
theorem voronoiMass_def {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) :
    voronoiMass D φ p i = ∫ q in domainVoronoiCell D p i, φ q := by
  unfold voronoiMass; rfl

/-- Evaluation lemma for `voronoiMass`. -/
@[simp, grind =]
theorem voronoiMass_apply {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) :
    voronoiMass D φ p i = ∫ q in domainVoronoiCell D p i, φ q := by
  unfold voronoiMass; rfl

/-- Multi-agent coverage locational cost `H(p) = ∑_{i=1}^n ∫_{V_i} ‖q - p_i‖^2 φ(q) dq`. -/
noncomputable def locationalCost {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) : ℝ :=
  ∑ i : Fin n, ∫ q in domainVoronoiCell D p i, ‖q - p i‖ ^ 2 * φ q

/-- Definitional equality for `locationalCost`. -/
theorem locationalCost_def {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) :
    locationalCost D φ p =
      ∑ i : Fin n, ∫ q in domainVoronoiCell D p i, ‖q - p i‖ ^ 2 * φ q := by
  unfold locationalCost; rfl

/-- Evaluation lemma for `locationalCost`. -/
@[simp, grind =]
theorem locationalCost_apply {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) :
    locationalCost D φ p =
      ∑ i : Fin n, ∫ q in domainVoronoiCell D p i, ‖q - p i‖ ^ 2 * φ q := by
  unfold locationalCost; rfl

/-- Positivity of the Voronoi cell mass `m_i > 0` when `D` is measurable, `V_i` has positive
volume, `φ` is integrable on `V_i`, and `φ > 0` on `V_i`. -/
theorem voronoiMass_pos [BorelSpace E] {n : ℕ} {D : Set E} {φ : E → ℝ} {p : Fin n → E}
    {i : Fin n} (hD : MeasurableSet D)
    (hV_pos : 0 < MeasureTheory.volume (domainVoronoiCell D p i))
    (hφ_int : IntegrableOn φ (domainVoronoiCell D p i))
    (hφ_pos : ∀ q ∈ domainVoronoiCell D p i, 0 < φ q) :
    0 < voronoiMass D φ p i := by
  let V := domainVoronoiCell D p i
  have hV_meas : MeasurableSet V := measurableSet_domainVoronoiCell hD p i
  have hnonneg : 0 ≤ᵐ[MeasureTheory.volume.restrict V] φ := by
    filter_upwards [ae_restrict_mem hV_meas] with q hq
    exact (hφ_pos q hq).le
  have hsupp : Function.support φ ∩ V = V := by
    ext q
    simp only [Set.mem_inter_iff, Function.mem_support, and_iff_right_iff_imp]
    intro hq
    exact (hφ_pos q hq).ne'
  rw [voronoiMass_apply, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hφ_int, hsupp]
  exact hV_pos

end MassAndCost

section CentroidAndCVT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]

/-- Center of mass `c_i = m_i⁻¹ • ∫_{V_i} φ(q) q dq` of the `i`-th Voronoi cell. -/
noncomputable def voronoiCentroid {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) : E :=
  (voronoiMass D φ p i)⁻¹ • ∫ q in domainVoronoiCell D p i, φ q • q

/-- Definitional equality for `voronoiCentroid`. -/
theorem voronoiCentroid_def {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) :
    voronoiCentroid D φ p i =
      (voronoiMass D φ p i)⁻¹ • ∫ q in domainVoronoiCell D p i, φ q • q := by
  unfold voronoiCentroid; rfl

/-- Evaluation lemma for `voronoiCentroid`. -/
@[simp, grind =]
theorem voronoiCentroid_apply {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) (i : Fin n) :
    voronoiCentroid D φ p i =
      (voronoiMass D φ p i)⁻¹ • ∫ q in domainVoronoiCell D p i, φ q • q := by
  unfold voronoiCentroid; rfl

/-- Centroidal Voronoi Tessellation (CVT) equilibrium condition `p_i = c_i` for all agents `i`. -/
def IsCVTConfig {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) : Prop :=
  ∀ i : Fin n, p i = voronoiCentroid D φ p i

/-- Definitional equality for `IsCVTConfig`. -/
theorem isCVTConfig_def {n : ℕ} (D : Set E) (φ : E → ℝ) (p : Fin n → E) :
    IsCVTConfig D φ p = (∀ i : Fin n, p i = voronoiCentroid D φ p i) := by
  unfold IsCVTConfig; rfl

/-- Unfolding equivalence for `IsCVTConfig`. -/
@[simp, grind =]
theorem isCVTConfig_iff {n : ℕ} {D : Set E} {φ : E → ℝ} {p : Fin n → E} :
    IsCVTConfig D φ p ↔ ∀ i : Fin n, p i = voronoiCentroid D φ p i := by
  unfold IsCVTConfig; rfl

/-- **Parallel-axis / centroid variance identity** on a Voronoi cell `V_i`:
`∫_{V_i} ‖q - p_i‖^2 φ(q) dq = ∫_{V_i} ‖q - c_i‖^2 φ(q) dq + m_i ‖p_i - c_i‖^2`. -/
theorem cellCost_eq_centroidCost_add [BorelSpace E] [CompleteSpace E] {n : ℕ} {D : Set E}
    {φ : E → ℝ} {p : Fin n → E} {i : Fin n} (hD : MeasurableSet D)
    (hφ : IntegrableOn φ (domainVoronoiCell D p i))
    (hφq : IntegrableOn (fun q ↦ φ q • q) (domainVoronoiCell D p i))
    (hφnorm : IntegrableOn
      (fun q ↦ ‖q - voronoiCentroid D φ p i‖ ^ 2 * φ q) (domainVoronoiCell D p i))
    (hm : voronoiMass D φ p i ≠ 0) :
    (∫ q in domainVoronoiCell D p i, ‖q - p i‖ ^ 2 * φ q) =
      (∫ q in domainVoronoiCell D p i, ‖q - voronoiCentroid D φ p i‖ ^ 2 * φ q) +
        voronoiMass D φ p i * ‖p i - voronoiCentroid D φ p i‖ ^ 2 := by
  let V := domainVoronoiCell D p i
  let c := voronoiCentroid D φ p i
  let v := c - p i
  have hV_meas : MeasurableSet V := measurableSet_domainVoronoiCell hD p i
  have h_ptwise : ∀ q : E,
      ‖q - p i‖ ^ 2 * φ q =
        ‖q - c‖ ^ 2 * φ q + (2 * ⟪φ q • (q - c), v⟫ + ‖p i - c‖ ^ 2 * φ q) := by
    intro q
    have hsub : q - p i = (q - c) + v := by simp only [v]; abel
    have hnorm : ‖q - p i‖ ^ 2 = ‖q - c‖ ^ 2 + 2 * ⟪q - c, v⟫ + ‖v‖ ^ 2 := by
      rw [hsub, norm_add_sq_real]
    have hv_norm : ‖v‖ = ‖p i - c‖ := norm_sub_rev c (p i)
    rw [hnorm, hv_norm, inner_smul_left]
    simp only [RCLike.conj_to_real]
    ring
  have h_diff_int : IntegrableOn (fun q ↦ φ q • (q - c)) V := by
    have h_eq : (fun q ↦ φ q • (q - c)) = fun q ↦ φ q • q - φ q • c := by
      ext q; exact smul_sub (φ q) q c
    rw [h_eq]
    exact hφq.sub (hφ.smul_const c)
  have h_cross_int : IntegrableOn (fun q ↦ 2 * ⟪φ q • (q - c), v⟫) V := by
    have h_inner_eq : (fun q ↦ ⟪φ q • (q - c), v⟫) = fun q ↦ innerSL ℝ v (φ q • (q - c)) := by
      ext q; rw [innerSL_apply_apply, real_inner_comm]
    have h1 : IntegrableOn (fun q ↦ ⟪φ q • (q - c), v⟫) V := by
      rw [h_inner_eq]
      exact (innerSL ℝ v).integrable_comp h_diff_int
    exact h1.const_mul 2
  have h_const_int : IntegrableOn (fun q ↦ ‖p i - c‖ ^ 2 * φ q) V :=
    hφ.const_mul (‖p i - c‖ ^ 2)
  have h_diff_zero : (∫ q in V, φ q • (q - c)) = 0 := by
    have h_eq : (fun q ↦ φ q • (q - c)) = fun q ↦ φ q • q - φ q • c := by
      ext q; exact smul_sub (φ q) q c
    rw [h_eq, integral_sub hφq (hφ.smul_const c), integral_smul_const]
    have hc_mul : voronoiMass D φ p i • c = ∫ q in V, φ q • q := by
      dsimp only [c]
      rw [voronoiCentroid_apply, smul_smul, mul_inv_cancel₀ hm, one_smul]
    rw [← voronoiMass_apply, hc_mul, sub_self]
  have h_cross_zero : (∫ q in V, 2 * ⟪φ q • (q - c), v⟫) = 0 := by
    rw [integral_const_mul]
    have h_inner_eq : (fun q ↦ ⟪φ q • (q - c), v⟫) = fun q ↦ innerSL ℝ v (φ q • (q - c)) := by
      ext q; rw [innerSL_apply_apply, real_inner_comm]
    rw [h_inner_eq, (innerSL ℝ v).integral_comp_comm h_diff_int, h_diff_zero, map_zero, mul_zero]
  have h_const_val : (∫ q in V, ‖p i - c‖ ^ 2 * φ q) =
      voronoiMass D φ p i * ‖p i - c‖ ^ 2 := by
    rw [integral_const_mul, ← voronoiMass_apply, mul_comm]
  calc (∫ q in V, ‖q - p i‖ ^ 2 * φ q)
      = ∫ q in V, (‖q - c‖ ^ 2 * φ q + (2 * ⟪φ q • (q - c), v⟫ + ‖p i - c‖ ^ 2 * φ q)) := by
          refine setIntegral_congr_fun hV_meas fun q _ ↦ h_ptwise q
    _ = (∫ q in V, ‖q - c‖ ^ 2 * φ q) +
          ∫ q in V, (2 * ⟪φ q • (q - c), v⟫ + ‖p i - c‖ ^ 2 * φ q) :=
          integral_add hφnorm (Integrable.add h_cross_int h_const_int)
    _ = (∫ q in V, ‖q - c‖ ^ 2 * φ q) +
          ((∫ q in V, 2 * ⟪φ q • (q - c), v⟫) + ∫ q in V, ‖p i - c‖ ^ 2 * φ q) := by
          rw [integral_add h_cross_int h_const_int]
    _ = (∫ q in V, ‖q - c‖ ^ 2 * φ q) + (0 + voronoiMass D φ p i * ‖p i - c‖ ^ 2) := by
          rw [h_cross_zero, h_const_val]
    _ = (∫ q in V, ‖q - c‖ ^ 2 * φ q) + voronoiMass D φ p i * ‖p i - c‖ ^ 2 := by
          rw [zero_add]

/-- At a CVT configuration (`IsCVTConfig D φ p`), the parallel-axis excess term vanishes and
`locationalCost D φ p` equals the sum of cell centroid variances. -/
theorem locationalCost_eq_centroidCost_of_isCVTConfig {n : ℕ} {D : Set E} {φ : E → ℝ}
    {p : Fin n → E} (hcvt : IsCVTConfig D φ p) :
    locationalCost D φ p =
      ∑ i : Fin n, ∫ q in domainVoronoiCell D p i, ‖q - voronoiCentroid D φ p i‖ ^ 2 * φ q := by
  rw [locationalCost_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcvt i]

end CentroidAndCVT

end CentroidalVoronoiTessellation

end Papers.arxiv_2306_05187

end
