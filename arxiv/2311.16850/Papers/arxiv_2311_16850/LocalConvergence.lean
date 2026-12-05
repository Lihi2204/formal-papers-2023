module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Boris S. Mordukhovich, Dat
   Ba Tran, "General Derivative-Free Optimization Methods under Global and Local Lipschitz
   Continuity of Gradients", arXiv:2311.16850, https://arxiv.org/abs/2311.16850v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_16850/README.md.
-/

public import Mathlib.Topology.Order.LocalExtr
public import Papers.arxiv_2311_16850.DFC
public import Papers.arxiv_2311_16850.DFB

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Section 6: Local Convergence of General Derivative-Free Methods to Nonisolated Local Minimizers

Formalization of Section 6 ("Local Convergence of General Derivative-Free Methods to Nonisolated
Local Minimizers", lines 835–1037) of *General Derivative-Free Optimization Methods under Global and
Local Lipschitz Continuity of Gradients* (`arXiv:2311.16850v1`) under standard Lean axioms, using
`EuclideanSpace ℝ (Fin n)` and Hilbert gradients `∇ f x`:

1. **Algorithm 3 (GDF)**: `GDFParams` (requiring only `ContDiff ℝ 1 f`, not global or everywhere
   local Lipschitz continuity of `∇ f`), `GDFState`, `gdfNextState`, `gdfStateSeq`, `GDFRun`, and
   `gdfRun` reusing `dfbStepIndex`.
2. **Local convergence and KL rates**: `gdf_local_convergence`
   (local ball invariance, convergence `x k → xTilde`, and local optimality `IsLocalMin f xTilde`
   with `f xTilde = f xBar` when `¬ Summable p.τ`) and `gdf_local_rates_of_kl_exponent` (R-linear
   and polynomial rates for `x k`, `∇ f (x k)`, and `f (x k)` when `τ k` is bounded away from `0`
   and `HasKLExponentAt f xBar M q`).
3. **Local convergence of DFC**: `dfc_local_convergence` and
   `dfc_local_rates_of_kl_exponent` for globally `C^{1,1}_L` objectives by embedding `DFCRun` into
   `GDFRun`.
4. **Local convergence of DFB**: `dfb_local_convergence` and `dfb_local_rates_of_kl_exponent` for
   `C^{1,1}` objectives by embedding `DFBRun` into `GDFRun` and obtaining the stepsize lower bound
   from `DFBRun.eventually_C_and_tMin_eq`.
5. **Sharpness counterexample (Example 2)**: `example2Obj` (`x ↦ ‖x‖ ^ 2` on `Fin 1`) with
   `centralFiniteDiff`, constructing for every `ξ, T, C, δ₀ > 0`, `θ ∈ (0, 1)`, `μ > 2` a `GDFRun`
   with `τ k ∈ (0, T)`, `Summable τ`, and `x k → (ξ / 4) • e₀` (`∇ f ((ξ / 4) • e₀) ≠ 0`),
   confirming the necessity of `¬ Summable τ`.

## Main declarations

- `GDFParams`, `GDFState`, `gdfNextState`, `gdfStateSeq`, `GDFRun`, `gdfRun`.
- `gdf_local_convergence`, `gdf_local_rates_of_kl_exponent`.
- `dfc_local_convergence`, `dfc_local_rates_of_kl_exponent`.
- `dfb_local_convergence`, `dfb_local_rates_of_kl_exponent`.
- `example2Obj`, `example2Obj_isC11With`, `example2Obj_isLocalMin_zero`,
  `example2Obj_hasKLExponentAt_zero`, `centralFiniteDiff_example2Obj_eq_gradient`,
  `example2_stepsize_counterexample`.

## Source correspondence

Read against `main.tex` Section 6 (`\label{sec:6}`, lines 835–1037):

- Algorithm `\hlabel{GDF general}` (lines 841–856): `GDFParams`, `GDFState`, `gdfNextState`,
  `gdfStateSeq`, `GDFRun`, `gdfRun`.
- Theorem `\label{GDF local theorem}` (lines 858–984): `gdf_local_convergence`,
  `gdf_local_rates_of_kl_exponent`.
- Corollary `\label{corollary 1}` (lines 989–1001): `dfc_local_convergence`,
  `dfc_local_rates_of_kl_exponent`.
- Corollary (lines 1002–1011): `dfb_local_convergence`, `dfb_local_rates_of_kl_exponent`.
- Example 2 (lines 1014–1037): `example2Obj`, `example2Obj_isC11With`,
  `example2Obj_isLocalMin_zero`, `example2Obj_hasKLExponentAt_zero`,
  `centralFiniteDiff_example2Obj_eq_gradient`, `example2_stepsize_counterexample`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Algorithm 3: General Derivative-Free (GDF) method -/

section GDFAlgorithm

/-- Parameters and objective specification for Algorithm GDF. Only `ContDiff ℝ 1 f` is
assumed globally, without requiring `IsC11 f` everywhere. -/
structure GDFParams (n : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Proof that `f` is `C¹`-smooth. -/
  hf : ContDiff ℝ 1 f
  /-- Gradient approximation oracle `G : ℝ^n × (0, ∞) → ℝ^n`. -/
  G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Proof that `G` is a local gradient approximation of `f`. -/
  hG : IsLocalGradApprox f G
  /-- Initial iterate `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Initial sampling radius `δ₀ > 0`. -/
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  /-- Sequence of positive threshold parameters `C k > 0`. -/
  C : ℕ → ℝ
  hC_pos : ∀ k, 0 < C k
  /-- Scale shrinking factor `θ ∈ (0, 1)`. -/
  θ : ℝ
  hθ : θ ∈ Set.Ioo 0 1
  /-- Relative error factor `μ > 2`. -/
  μ : ℝ
  hμ : 2 < μ
  /-- Sequence of positive manually controlled sampling radii `ν k > 0`. -/
  ν : ℕ → ℝ
  hν_pos : ∀ k, 0 < ν k
  /-- Sequence of nonnegative stepsizes `τ k ≥ 0`. -/
  τ : ℕ → ℝ
  hτ_nn : ∀ k, 0 ≤ τ k

/-- Step state of Algorithm GDF at iteration `k`: `(x k, δ k)`. -/
structure GDFState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current sampling radius `δ_k`. -/
  δ : ℝ

/-- Constructive next state for Algorithm GDF from state `s` at iteration `k`. -/
noncomputable def gdfNextState {n : ℕ} (p : GDFParams n) (k : ℕ) (s : GDFState n) :
    GDFState n :=
  let i := dfbStepIndex p.G s.x s.δ (p.C k) p.μ p.θ (p.ν k)
  let δNext := p.θ ^ i * s.δ
  let g := p.G s.x (min δNext (p.ν k))
  ⟨s.x - p.τ k • g, δNext⟩

/-- Constructive state sequence for Algorithm GDF. -/
noncomputable def gdfStateSeq {n : ℕ} (p : GDFParams n) : ℕ → GDFState n
  | 0 => ⟨p.x₀, p.δ₀⟩
  | k + 1 => gdfNextState p k (gdfStateSeq p k)

/-- Trajectory generated by Algorithm GDF. -/
structure GDFRun {n : ℕ} (p : GDFParams n) where
  /-- Sequence of iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of sampling radii `δ_k`. -/
  δ : ℕ → ℝ
  /-- Sequence of accepted gradient approximations `g_k`. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of Step-1 acceptance exponents `i_k`. -/
  idx : ℕ → ℕ
  hx₀ : x 0 = p.x₀
  hδ₀ : δ 0 = p.δ₀
  hδ_pos : ∀ k, 0 < δ k
  hδ_succ : ∀ k, δ (k + 1) = p.θ ^ (idx k) * δ k
  hg_eq : ∀ k, g k = p.G (x k) (min (δ (k + 1)) (p.ν k))
  hidx_spec : ∀ k, ∇ p.f (x k) ≠ 0 → p.μ * p.C k * δ (k + 1) < ‖g k‖
  hidx_min : ∀ k, ∇ p.f (x k) ≠ 0 → ∀ j < idx k,
    ‖p.G (x k) (min (p.θ ^ j * δ k) (p.ν k))‖ ≤ p.μ * p.C k * p.θ ^ j * δ k
  hx_succ : ∀ k, x (k + 1) = x k - p.τ k • g k

/-- Positivity of the sampling radius sequence `δ_k` in `gdfStateSeq`. -/
lemma gdfStateSeq_δ_pos {n : ℕ} (p : GDFParams n) (k : ℕ) :
    0 < (gdfStateSeq p k).δ := by
  induction k with
  | zero => exact p.hδ₀
  | succ k ih => exact mul_pos (pow_pos p.hθ.1 _) ih

/-- Construct the canonical `GDFRun p` directly from `p : GDFParams n`. -/
noncomputable def gdfRun {n : ℕ} (p : GDFParams n) : GDFRun p where
  x k := (gdfStateSeq p k).x
  δ k := (gdfStateSeq p k).δ
  idx k := dfbStepIndex p.G (gdfStateSeq p k).x (gdfStateSeq p k).δ (p.C k) p.μ p.θ (p.ν k)
  g k :=
    let s := gdfStateSeq p k
    p.G s.x (min (p.θ ^ dfbStepIndex p.G s.x s.δ (p.C k) p.μ p.θ (p.ν k) * s.δ) (p.ν k))
  hx₀ := rfl
  hδ₀ := rfl
  hδ_pos := gdfStateSeq_δ_pos p
  hδ_succ _ := rfl
  hg_eq _ := rfl
  hidx_spec k hgrad := by
    have hsp := dfbStepIndex_spec (C := p.C k) (μ := p.μ) p.hG hgrad
      (gdfStateSeq_δ_pos p k) p.hθ (p.hν_pos k)
    dsimp only [gdfStateSeq, gdfNextState]
    calc p.μ * p.C k *
          (p.θ ^ dfbStepIndex p.G (gdfStateSeq p k).x (gdfStateSeq p k).δ
              (p.C k) p.μ p.θ (p.ν k) * (gdfStateSeq p k).δ)
        = p.μ * p.C k *
          p.θ ^ dfbStepIndex p.G (gdfStateSeq p k).x (gdfStateSeq p k).δ
              (p.C k) p.μ p.θ (p.ν k) * (gdfStateSeq p k).δ := by ring
      _ < _ := hsp
  hidx_min k hgrad j hj :=
    dfbStepIndex_minimal (C := p.C k) (μ := p.μ) p.hG hgrad (gdfStateSeq_δ_pos p k)
      p.hθ (p.hν_pos k) hj
  hx_succ _ := rfl

end GDFAlgorithm

/-! ### 2. Local convergence and KL rates for Algorithm 3 -/

section GDFLocalConvergence

private lemma gradient_eq_zero_of_isLocalMin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hmin : IsLocalMin f x) : ∇ f x = 0 := by
  rw [gradient, hmin.fderiv_eq_zero, map_zero]

private lemma gdf_local_ball_core {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ η : ℝ}
    {U₀ : Set (EuclideanSpace ℝ (Fin n))} {ψ : ℝ → ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) (hmin : IsLocalMin f xBar)
    (hη : 0 < η) (hU₀_open : IsOpen U₀) (hxBar_U₀ : xBar ∈ U₀)
    (hψ_mono : MonotoneOn ψ (Set.Ioo 0 η)) (hψ_pos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t)
    (hψ_int : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η) MeasureTheory.volume)
    (hkl : ∀ x ∈ U₀, f xBar < f x → f x < f xBar + η → ψ (f x - f xBar) ≤ ‖∇ f x‖)
    (hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L > 0, ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ∃ ρ > 0, ∃ L > 0, ∃ ξ > 0, ∃ T > 0, ∃ C > 0,
      Metric.ball xBar (2 * ρ) ⊆ U₀ ∧
      (∀ z ∈ Metric.ball xBar (2 * ρ), f xBar ≤ f z) ∧
      (∀ u ∈ Metric.ball xBar (2 * ρ), ∀ v ∈ Metric.ball xBar (2 * ρ),
        ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) ∧
      ∀ (p : GDFParams n) (run : GDFRun p),
        p.f = f → p.G = G → p.θ = θ → p.μ = μ →
        p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ →
        (∀ k, p.τ k ∈ Set.Icc 0 T) → (∀ k, C ≤ p.C k) →
        (∀ k, ∇ f (run.x k) ≠ 0) →
        (∀ k, run.x k ∈ Metric.ball xBar ρ) ∧
        (∀ k, (1 / 2 : ℝ) * p.τ k * ‖run.g k‖ ^ 2 ≤ f (run.x k) - f (run.x (k + 1))) ∧
        (∀ k, ‖∇ f (run.x k)‖ ≤ 2 * ‖run.g k‖) ∧
        ∃ xTilde ∈ Metric.closedBall xBar ρ,
          Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
          (¬ Summable p.τ → ∇ f xTilde = 0 ∧ IsLocalMin f xTilde ∧ f xTilde = f xBar) := by
  obtain ⟨U_lip, hU_lip, L, hL, hLip⟩ := hlocLip
  have hV_min : ∀ᶠ z in 𝓝 xBar, f xBar ≤ f z := hmin
  have hV_eta : ∀ᶠ z in 𝓝 xBar, f z < f xBar + η :=
    hf.continuous.continuousAt (Iio_mem_nhds (lt_add_of_pos_right (f xBar) hη))
  have hV_all : {z | f xBar ≤ f z} ∩ {z | f z < f xBar + η} ∩ U_lip ∩ U₀ ∈ 𝓝 xBar :=
    ((hV_min.and hV_eta).and hU_lip).and (hU₀_open.mem_nhds hxBar_U₀)
  obtain ⟨r, hr, hr_ball⟩ := Metric.mem_nhds_iff.mp hV_all
  let ρ : ℝ := r / 3
  have hρ : 0 < ρ := by positivity
  have h2ρ_sub : Metric.ball xBar (2 * ρ) ⊆ Metric.ball xBar r :=
    Metric.ball_subset_ball (by dsimp [ρ]; linarith)
  have h2ρ_U₀ : Metric.ball xBar (2 * ρ) ⊆ U₀ := fun z hz ↦ (hr_ball (h2ρ_sub hz)).2
  have h2ρ_min : ∀ z ∈ Metric.ball xBar (2 * ρ), f xBar ≤ f z :=
    fun z hz ↦ (hr_ball (h2ρ_sub hz)).1.1.1
  have h2ρ_eta : ∀ z ∈ Metric.ball xBar (2 * ρ), f z < f xBar + η :=
    fun z hz ↦ (hr_ball (h2ρ_sub hz)).1.1.2
  have h2ρ_lip : ∀ u ∈ Metric.ball xBar (2 * ρ), ∀ v ∈ Metric.ball xBar (2 * ρ),
      ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖ :=
    fun u hu v hv ↦ hLip u (hr_ball (h2ρ_sub hu)).1.2 v (hr_ball (h2ρ_sub hv)).1.2
  let T : ℝ := min (1 / (3 * L)) ((μ - 2) / (μ * L))
  have hT : 0 < T := lt_min (by positivity) (div_pos (by linarith) (mul_pos (by linarith) hL))
  let φ : ℝ → ℝ := desingularizingIntegral ψ
  have hφ_lim : Filter.Tendsto (fun x ↦ ‖x - xBar‖ + 4 * φ (f x - f xBar)) (𝓝 xBar) (𝓝 0) := by
    have h1 : Filter.Tendsto (fun x ↦ ‖x - xBar‖) (𝓝 xBar) (𝓝 0) := by
      simpa [sub_self] using (continuous_sub_right xBar).norm.tendsto xBar
    have h2 : Filter.Tendsto (fun x ↦ 4 * φ (f x - f xBar)) (𝓝 xBar) (𝓝 0) := by
      have hf0 : Filter.Tendsto (fun x ↦ f x - f xBar) (𝓝 xBar) (𝓝 0) := by
        simpa only [sub_self] using
          (hf.continuous.tendsto xBar).sub (tendsto_const_nhds (x := f xBar))
      have hφ0 := (desingularizingIntegral_tendsto_zero hη hψ_int).comp hf0
      simpa only [Function.comp_def, mul_zero] using hφ0.const_mul 4
    simpa only [add_zero] using h1.add h2
  obtain ⟨ξ₀, hξ₀, hξ₀_ball⟩ := Metric.mem_nhds_iff.mp (hφ_lim (Iio_mem_nhds hρ))
  let ξ : ℝ := min ξ₀ (ρ / 2)
  have hξ : 0 < ξ := lt_min hξ₀ (half_pos hρ)
  have hξ_le_ρ : ξ ≤ ρ := (min_le_right _ _).trans (half_le_self hρ.le)
  have hξ_φ : ∀ x ∈ Metric.ball xBar ξ, ‖x - xBar‖ + 4 * φ (f x - f xBar) < ρ := fun x hx ↦
    hξ₀_ball (Metric.ball_subset_ball (min_le_left _ _) hx)
  obtain ⟨C, hC, hC_approx⟩ := hG (Metric.ball xBar ρ) Metric.isBounded_ball Δ hΔ
  refine ⟨ρ, hρ, L, hL, ξ, hξ, T, hT, C, hC, h2ρ_U₀, h2ρ_min, h2ρ_lip, ?_⟩
  intro p run hpf hpG hpθ hpμ hx₀ hδ₀ hτ hC_ge hgrad
  have hgrad_xBar : ∇ f xBar = 0 := gradient_eq_zero_of_isLocalMin hmin
  have hdiff_f : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hstrict_of_ball : ∀ y ∈ Metric.ball xBar (2 * ρ), ∇ f y ≠ 0 → f xBar < f y := by
    intro y hy hne
    refine lt_of_le_of_ne (h2ρ_min y hy) ?_
    intro hfy
    apply hne
    refine gradient_eq_zero_of_isLocalMin ?_
    exact Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
      hfy.symm ▸ h2ρ_min z hz
  have hδ_le_Δ : ∀ k, run.δ k ≤ Δ := fun k ↦ by
    have hδ_le0 : ∀ m, run.δ m ≤ p.δ₀ := fun m ↦ by
      induction m with
      | zero => rw [run.hδ₀]
      | succ m ih =>
        rw [run.hδ_succ m]
        have hθp : p.θ ^ run.idx m ≤ 1 := pow_le_one₀ (hpθ ▸ hθ.1.le) (hpθ ▸ hθ.2.le)
        exact (mul_le_of_le_one_left (run.hδ_pos m).le hθp).trans ih
    exact (hδ_le0 k).trans hδ₀.2
  have hstep_bounds : ∀ k, run.x k ∈ Metric.ball xBar ρ →
      ‖run.g k - ∇ f (run.x k)‖ ≤ μ⁻¹ * ‖run.g k‖ ∧
      ‖∇ f (run.x k)‖ ≤ 2 * ‖run.g k‖ ∧
      ‖run.g k‖ ≤ 2 * ‖∇ f (run.x k)‖ := by
    intro k hxk
    have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (p.hν_pos k)
    have hmin_le : min (run.δ (k + 1)) (p.ν k) ≤ Δ := (min_le_left _ _).trans (hδ_le_Δ _)
    have hspec := run.hidx_spec k (hpf ▸ hgrad k)
    rw [hpμ] at hspec
    have hμ_pos : 0 < μ := by linarith
    have herr : ‖run.g k - ∇ f (run.x k)‖ ≤ μ⁻¹ * ‖run.g k‖ := by
      calc ‖run.g k - ∇ f (run.x k)‖
          = ‖G (run.x k) (min (run.δ (k + 1)) (p.ν k)) - ∇ f (run.x k)‖ := by
            rw [run.hg_eq k, hpG]
        _ ≤ C * min (run.δ (k + 1)) (p.ν k) := hC_approx (run.x k) hxk _ ⟨hmin_pos, hmin_le⟩
        _ ≤ C * run.δ (k + 1) := mul_le_mul_of_nonneg_left (min_le_left _ _) hC.le
        _ ≤ p.C k * run.δ (k + 1) := mul_le_mul_of_nonneg_right (hC_ge k) (run.hδ_pos _).le
        _ ≤ μ⁻¹ * ‖run.g k‖ := by
            rw [inv_mul_eq_div, le_div_iff₀ hμ_pos, mul_comm, ← mul_assoc]
            exact hspec.le
    have htri1 : ‖∇ f (run.x k)‖ ≤ 2 * ‖run.g k‖ := by
      have htri : ‖∇ f (run.x k)‖ ≤ ‖run.g k‖ + ‖run.g k - ∇ f (run.x k)‖ := by
        simpa [sub_sub_cancel] using norm_sub_le (run.g k) (run.g k - ∇ f (run.x k))
      have hμ_half : μ⁻¹ ≤ (1 : ℝ) := inv_le_one_of_one_le₀ (by linarith)
      linarith [mul_le_mul_of_nonneg_right hμ_half (norm_nonneg (run.g k))]
    have htri2 : ‖run.g k‖ ≤ 2 * ‖∇ f (run.x k)‖ := by
      have htri : ‖run.g k‖ ≤ ‖∇ f (run.x k)‖ + ‖run.g k - ∇ f (run.x k)‖ := by
        simpa [add_sub_cancel] using norm_add_le (∇ f (run.x k)) (run.g k - ∇ f (run.x k))
      have hμ_half : μ⁻¹ ≤ (1 / 2 : ℝ) := by
        rw [inv_eq_one_div, one_div_le_one_div hμ_pos two_pos]
        exact hμ.le
      nlinarith [norm_nonneg (run.g k)]
    exact ⟨herr, htri1, htri2⟩
  have hdescent_step : ∀ k, run.x k ∈ Metric.ball xBar ρ →
      run.x (k + 1) ∈ Metric.ball xBar (2 * ρ) →
      (1 / 2 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖run.g k‖ ≤ f (run.x k) - f (run.x (k + 1)) ∧
      (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖∇ f (run.x k)‖ ≤
        f (run.x k) - f (run.x (k + 1)) := by
    intro k hxk hxk1
    obtain ⟨herr, hgrad_le, _⟩ := hstep_bounds k hxk
    have hxk_2 : run.x k ∈ Metric.ball xBar (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) hxk
    have hseg : segment ℝ (run.x k) (run.x (k + 1)) ⊆ Metric.ball xBar (2 * ρ) :=
      (convex_ball xBar (2 * ρ)).segment_subset hxk_2 hxk1
    have hquad := sub_le_inner_gradient_add_half_mul_norm_sq hL
      (fun z _ ↦ hdiff_f z) (fun u hu v hv ↦ h2ρ_lip u (hseg hu) v (hseg hv))
    have hdiff_x : run.x (k + 1) - run.x k = (-p.τ k) • run.g k := by
      rw [run.hx_succ k, sub_sub_cancel_left, neg_smul]
    rw [hdiff_x, inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg (p.hτ_nn k)] at hquad
    have hsplit_inner : -⟪∇ f (run.x k), run.g k⟫_ℝ ≤
        μ⁻¹ * ‖run.g k‖ ^ 2 - ‖run.g k‖ ^ 2 := by
      have hid : -⟪∇ f (run.x k), run.g k⟫_ℝ =
          ⟪run.g k - ∇ f (run.x k), run.g k⟫_ℝ - ‖run.g k‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
      have hcs : ⟪run.g k - ∇ f (run.x k), run.g k⟫_ℝ ≤ μ⁻¹ * ‖run.g k‖ ^ 2 := by
        calc ⟪run.g k - ∇ f (run.x k), run.g k⟫_ℝ
            ≤ ‖run.g k - ∇ f (run.x k)‖ * ‖run.g k‖ := real_inner_le_norm _ _
          _ ≤ (μ⁻¹ * ‖run.g k‖) * ‖run.g k‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
          _ = μ⁻¹ * ‖run.g k‖ ^ 2 := by ring
      linarith
    have hLτ : μ⁻¹ + (L / 2) * p.τ k - 1 ≤ -(1 / 2 : ℝ) := by
      have hτ_le : p.τ k ≤ (μ - 2) / (μ * L) := (hτ k).2.trans (min_le_right _ _)
      have hmul : L * p.τ k ≤ (μ - 2) / μ := by
        have h1 := mul_le_mul_of_nonneg_left hτ_le hL.le
        have heq : L * ((μ - 2) / (μ * L)) = (μ - 2) / μ := by field_simp [hL.ne']
        linarith
      have hμ_ne : μ ≠ 0 := by linarith
      have hid : (μ - 2) / μ = 1 - 2 * μ⁻¹ := by field_simp [hμ_ne]
      linarith
    have hτ_nn := p.hτ_nn k
    have h1 : (-p.τ k) * ⟪∇ f (run.x k), run.g k⟫_ℝ ≤
        p.τ k * (μ⁻¹ * ‖run.g k‖ ^ 2 - ‖run.g k‖ ^ 2) := by
      rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left hsplit_inner hτ_nn
    have hnorm_dx : ‖run.x (k + 1) - run.x k‖ = p.τ k * ‖run.g k‖ := by
      rw [hdiff_x, norm_smul, norm_neg, Real.norm_of_nonneg hτ_nn]
    have hhalf : (1 / 2 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖run.g k‖ ≤
        f (run.x k) - f (run.x (k + 1)) := by
      rw [hnorm_dx]
      have halg : p.τ k * (μ⁻¹ * ‖run.g k‖ ^ 2 - ‖run.g k‖ ^ 2) +
          (L / 2) * (p.τ k * ‖run.g k‖) ^ 2 =
          (p.τ k * ‖run.g k‖ * ‖run.g k‖) * (μ⁻¹ + (L / 2) * p.τ k - 1) := by ring
      have hprod : (p.τ k * ‖run.g k‖ * ‖run.g k‖) * (μ⁻¹ + (L / 2) * p.τ k - 1) ≤
          (p.τ k * ‖run.g k‖ * ‖run.g k‖) * (-(1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hLτ
          (mul_nonneg (mul_nonneg hτ_nn (norm_nonneg _)) (norm_nonneg _))
      linarith
    have hquarter : (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖∇ f (run.x k)‖ ≤
        (1 / 2 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖run.g k‖ := by
      have h0 : 0 ≤ (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ := by positivity
      calc (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖∇ f (run.x k)‖
          ≤ (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * (2 * ‖run.g k‖) :=
            mul_le_mul_of_nonneg_left hgrad_le h0
        _ = (1 / 2 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖run.g k‖ := by ring
    exact ⟨hhalf, hquarter.trans hhalf⟩
  have hphi_of_ball : ∀ k, run.x k ∈ Metric.ball xBar ρ →
      run.x (k + 1) ∈ Metric.ball xBar (2 * ρ) →
      ‖run.x (k + 1) - run.x k‖ ≤
        4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) := by
    intro k hxk_ρ hxk1_2ρ
    have hxk_2ρ : run.x k ∈ Metric.ball xBar (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) hxk_ρ
    have hdesc := (hdescent_step k hxk_ρ hxk1_2ρ).2
    have hfk_gt : f xBar < f (run.x k) := hstrict_of_ball _ hxk_2ρ (hgrad k)
    have hfk1_gt : f xBar < f (run.x (k + 1)) := hstrict_of_ball _ hxk1_2ρ (hgrad (k + 1))
    have hfk_eta : f (run.x k) < f xBar + η := h2ρ_eta _ hxk_2ρ
    have hkl_k : ψ (f (run.x k) - f xBar) ≤ ‖∇ f (run.x k)‖ :=
      hkl (run.x k) (h2ρ_U₀ hxk_2ρ) hfk_gt hfk_eta
    have hψ_k_pos : 0 < ψ (f (run.x k) - f xBar) :=
      hψ_pos _ ⟨sub_pos.mpr hfk_gt, sub_lt_iff_lt_add'.mpr hfk_eta⟩
    have hfk1_le : f (run.x (k + 1)) ≤ f (run.x k) := by
      have h0 : 0 ≤ (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖∇ f (run.x k)‖ := by positivity
      linarith
    have hdiv_le : ‖run.x (k + 1) - run.x k‖ ≤
        4 * (f (run.x k) - f xBar - (f (run.x (k + 1)) - f xBar)) /
          ψ (f (run.x k) - f xBar) := by
      have h1 : (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ψ (f (run.x k) - f xBar) ≤
          f (run.x k) - f (run.x (k + 1)) := by
        calc (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ψ (f (run.x k) - f xBar)
            ≤ (1 / 4 : ℝ) * ‖run.x (k + 1) - run.x k‖ * ‖∇ f (run.x k)‖ :=
              mul_le_mul_of_nonneg_left hkl_k (by positivity)
          _ ≤ f (run.x k) - f (run.x (k + 1)) := hdesc
      rw [le_div_iff₀ hψ_k_pos]; linarith
    have hphi_sub := div_psi_le_desingularizingIntegral_sub hψ_mono hψ_pos hψ_int
      (sub_nonneg.mpr hfk1_gt.le) (sub_le_sub_right hfk1_le _)
      (sub_lt_iff_lt_add'.mpr hfk_eta) (sub_pos.mpr hfk_gt)
    calc ‖run.x (k + 1) - run.x k‖
        ≤ 4 * ((f (run.x k) - f xBar - (f (run.x (k + 1)) - f xBar)) /
            ψ (f (run.x k) - f xBar)) := by simpa only [mul_div_assoc] using hdiv_le
      _ ≤ 4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) :=
          mul_le_mul_of_nonneg_left hphi_sub (by norm_num)
  have hclaim1_prefix : ∀ K : ℕ, ∀ k ≤ K, run.x k ∈ Metric.ball xBar ρ := by
    intro K
    induction K with
    | zero =>
      intro k hk
      obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
      rw [run.hx₀]
      exact Metric.ball_subset_ball hξ_le_ρ hx₀
    | succ K ih =>
      intro k hk
      rcases Nat.le_succ_iff.mp hk with hkK | rfl
      · exact ih k hkK
      have hxK : run.x K ∈ Metric.ball xBar ρ := ih K le_rfl
      obtain ⟨_, _, h2g⟩ := hstep_bounds K hxK
      have hgrad_K : ‖∇ f (run.x K)‖ ≤ L * ρ := by
        have hlipK := h2ρ_lip (run.x K) (Metric.ball_subset_ball (by linarith) hxK) xBar
          (Metric.mem_ball_self (by linarith))
        rw [hgrad_xBar, sub_zero, ← dist_eq_norm] at hlipK
        exact hlipK.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hxK).le hL.le)
      have hstep_K : ‖run.x (K + 1) - run.x K‖ < ρ := by
        have hdx : ‖run.x (K + 1) - run.x K‖ = p.τ K * ‖run.g K‖ := by
          rw [run.hx_succ K, sub_sub_cancel_left, norm_neg, norm_smul,
            Real.norm_of_nonneg (p.hτ_nn K)]
        have hT_le : T ≤ 1 / (3 * L) := min_le_left _ _
        have h2TL : 2 * T * L ≤ 2 / 3 := by
          have h1 := mul_le_mul_of_nonneg_left hT_le (by positivity : (0 : ℝ) ≤ 2 * L)
          have h2 : 2 * L * (1 / (3 * L)) = 2 / 3 := by field_simp [hL.ne']
          linarith
        calc ‖run.x (K + 1) - run.x K‖ = p.τ K * ‖run.g K‖ := hdx
          _ ≤ T * (2 * ‖∇ f (run.x K)‖) :=
              mul_le_mul (hτ K).2 h2g (norm_nonneg _) hT.le
          _ ≤ T * (2 * (L * ρ)) := mul_le_mul_of_nonneg_left (by linarith) hT.le
          _ = (2 * T * L) * ρ := by ring
          _ ≤ (2 / 3 : ℝ) * ρ := mul_le_mul_of_nonneg_right h2TL hρ.le
          _ < ρ := by linarith
      have hxK1_2ρ : run.x (K + 1) ∈ Metric.ball xBar (2 * ρ) := by
        rw [Metric.mem_ball]
        calc dist (run.x (K + 1)) xBar
            ≤ dist (run.x (K + 1)) (run.x K) + dist (run.x K) xBar := dist_triangle _ _ _
          _ = ‖run.x (K + 1) - run.x K‖ + dist (run.x K) xBar := by rw [dist_eq_norm]
          _ < ρ + ρ := add_lt_add hstep_K (Metric.mem_ball.mp hxK)
          _ = 2 * ρ := by ring
      have hphi_step : ∀ k ≤ K, ‖run.x (k + 1) - run.x k‖ ≤
          4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) := fun k hk_le ↦ by
        refine hphi_of_ball k (ih k hk_le) ?_
        rcases eq_or_lt_of_le hk_le with rfl | hk_lt
        · exact hxK1_2ρ
        · exact Metric.ball_subset_ball (by linarith) (ih (k + 1) hk_lt)
      have hsum_le : ∑ k ∈ Finset.range (K + 1), ‖run.x (k + 1) - run.x k‖ ≤
          4 * φ (f (run.x 0) - f xBar) := by
        have h1 : ∑ k ∈ Finset.range (K + 1), ‖run.x (k + 1) - run.x k‖ ≤
            ∑ k ∈ Finset.range (K + 1),
              4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) :=
          Finset.sum_le_sum fun k hk ↦ hphi_step k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        have h2 : ∑ k ∈ Finset.range (K + 1),
              4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) =
            4 * (φ (f (run.x 0) - f xBar) - φ (f (run.x (K + 1)) - f xBar)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ φ (f (run.x k) - f xBar)) (K + 1)]
        have hφ_nn : 0 ≤ φ (f (run.x (K + 1)) - f xBar) :=
          desingularizingIntegral_nonneg hψ_pos
            (sub_le_iff_le_add'.mpr (h2ρ_eta _ hxK1_2ρ).le)
        linarith
      have htele : run.x (K + 1) - run.x 0 =
          ∑ k ∈ Finset.range (K + 1), (run.x (k + 1) - run.x k) := by
        have hs := (Finset.sum_range_sub (fun k ↦ run.x k) (K + 1)).symm
        simpa only using hs
      have hnorm_sum : ‖run.x (K + 1) - run.x 0‖ ≤ 4 * φ (f (run.x 0) - f xBar) :=
        (htele ▸ norm_sum_le _ _).trans hsum_le
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖run.x (K + 1) - xBar‖
          ≤ ‖run.x (K + 1) - run.x 0‖ + ‖run.x 0 - xBar‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (run.x (K + 1) - run.x 0)
              (run.x 0 - xBar)
        _ ≤ 4 * φ (f (run.x 0) - f xBar) + ‖run.x 0 - xBar‖ := add_le_add hnorm_sum le_rfl
        _ = ‖p.x₀ - xBar‖ + 4 * φ (f p.x₀ - f xBar) := by rw [run.hx₀]; ring
        _ < ρ := hξ_φ p.x₀ hx₀
  have hball_all : ∀ k, run.x k ∈ Metric.ball xBar ρ := fun k ↦ hclaim1_prefix k k le_rfl
  have hdec_all : ∀ k, (1 / 2 : ℝ) * p.τ k * ‖run.g k‖ ^ 2 ≤ f (run.x k) - f (run.x (k + 1)) :=
    fun k ↦ by
    have hxk1 : run.x (k + 1) ∈ Metric.ball xBar (2 * ρ) :=
      Metric.ball_subset_ball (by linarith) (hball_all (k + 1))
    have h1 := (hdescent_step k (hball_all k) hxk1).1
    have hnorm_dx : ‖run.x (k + 1) - run.x k‖ = p.τ k * ‖run.g k‖ := by
      rw [run.hx_succ k, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (p.hτ_nn k)]
    rw [hnorm_dx] at h1
    linarith
  have hgrad_all : ∀ k, ‖∇ f (run.x k)‖ ≤ 2 * ‖run.g k‖ :=
    fun k ↦ (hstep_bounds k (hball_all k)).2.1
  have hsum_dx : Summable (fun k ↦ dist (run.x k) (run.x (k + 1))) := by
    refine summable_of_sum_range_le (c := 4 * φ (f (run.x 0) - f xBar))
      (fun _ ↦ dist_nonneg) fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, dist (run.x k) (run.x (k + 1))
        = ∑ k ∈ Finset.range K, ‖run.x (k + 1) - run.x k‖ := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [dist_comm, dist_eq_norm]
      _ ≤ ∑ k ∈ Finset.range K,
            4 * (φ (f (run.x k) - f xBar) - φ (f (run.x (k + 1)) - f xBar)) :=
          Finset.sum_le_sum fun k _ ↦
            hphi_of_ball k (hball_all k) (Metric.ball_subset_ball (by linarith) (hball_all (k + 1)))
      _ = 4 * (φ (f (run.x 0) - f xBar) - φ (f (run.x K) - f xBar)) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ φ (f (run.x k) - f xBar)) K]
      _ ≤ 4 * φ (f (run.x 0) - f xBar) := by
          have hφ_nn : 0 ≤ φ (f (run.x K) - f xBar) :=
            desingularizingIntegral_nonneg hψ_pos
              (sub_le_iff_le_add'.mpr (h2ρ_eta _ (Metric.ball_subset_ball (by linarith)
                (hball_all K))).le)
          linarith
  obtain ⟨xTilde, hxTilde_lim⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum_dx)
  have hxTilde_cb : xTilde ∈ Metric.closedBall xBar ρ :=
    Metric.isClosed_closedBall.mem_of_tendsto hxTilde_lim
      (Eventually.of_forall fun k ↦ Metric.ball_subset_closedBall (hball_all k))
  refine ⟨hball_all, hdec_all, hgrad_all, xTilde, hxTilde_cb, hxTilde_lim, fun hnsum ↦ ?_⟩
  have hsum_τg2 : Summable (fun k ↦ p.τ k * ‖run.g k‖ ^ 2) := by
    refine summable_of_sum_range_le (c := 2 * (f (run.x 0) - f xBar))
      (fun k ↦ mul_nonneg (p.hτ_nn k) (sq_nonneg _)) fun K ↦ ?_
    have htele : ∑ k ∈ Finset.range K, p.τ k * ‖run.g k‖ ^ 2 ≤
        2 * (f (run.x 0) - f (run.x K)) := by
      have hsum_le : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) * p.τ k * ‖run.g k‖ ^ 2 ≤
          ∑ k ∈ Finset.range K, (f (run.x k) - f (run.x (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hdec_all k
      rw [Finset.sum_range_sub' (fun k ↦ f (run.x k)) K] at hsum_le
      have hfactor : ∑ k ∈ Finset.range K, (1 / 2 : ℝ) * p.τ k * ‖run.g k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k ∈ Finset.range K, p.τ k * ‖run.g k‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
      linarith
    have hfK_ge : f xBar ≤ f (run.x K) :=
      h2ρ_min _ (Metric.ball_subset_ball (by linarith) (hball_all K))
    linarith
  have hgrad_xTilde : ∇ f xTilde = 0 := by
    by_contra hne
    have hcont_grad : Continuous (∇ f) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
        (hf.continuous_fderiv one_ne_zero)
    have hnorm_lim : Filter.Tendsto (fun k ↦ ‖∇ f (run.x k)‖) Filter.atTop (𝓝 ‖∇ f xTilde‖) :=
      (hcont_grad.norm.tendsto xTilde).comp hxTilde_lim
    have hpos : 0 < ‖∇ f xTilde‖ := norm_pos_iff.mpr hne
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hnorm_lim (Ici_mem_nhds (half_lt_self hpos)))
    let r₀ : ℝ := ‖∇ f xTilde‖ / 4
    have hr₀ : 0 < r₀ := by positivity
    have hsum_tail : Summable (fun k ↦ p.τ (k + N)) := by
      refine ((hsum_τg2.comp_injective (add_left_injective N)).div_const (r₀ ^ 2)).of_nonneg_of_le
        (fun k ↦ p.hτ_nn (k + N)) fun k ↦ ?_
      have hg_ge : r₀ ≤ ‖run.g (k + N)‖ := by
        have h1 : ‖∇ f xTilde‖ / 2 ≤ ‖∇ f (run.x (k + N))‖ := hN (k + N) (Nat.le_add_left N k)
        have h2 := hgrad_all (k + N)
        dsimp [r₀]; linarith
      rw [le_div_iff₀ (sq_pos_of_pos hr₀)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀.le hg_ge 2) (p.hτ_nn (k + N))
    exact hnsum ((summable_nat_add_iff N).mp hsum_tail)
  have hxTilde_2ρ : xTilde ∈ Metric.ball xBar (2 * ρ) :=
    Metric.closedBall_subset_ball (by linarith) hxTilde_cb
  have hf_eq : f xTilde = f xBar := by
    by_contra hne
    have hgt : f xBar < f xTilde := lt_of_le_of_ne (h2ρ_min _ hxTilde_2ρ) (Ne.symm hne)
    have hlt : f xTilde < f xBar + η := h2ρ_eta _ hxTilde_2ρ
    have hkl_tilde : ψ (f xTilde - f xBar) ≤ ‖∇ f xTilde‖ :=
      hkl xTilde (h2ρ_U₀ hxTilde_2ρ) hgt hlt
    have hψ_pos_tilde : 0 < ψ (f xTilde - f xBar) :=
      hψ_pos _ ⟨sub_pos.mpr hgt, sub_lt_iff_lt_add'.mpr hlt⟩
    rw [hgrad_xTilde, norm_zero] at hkl_tilde
    linarith
  have hmin_tilde : IsLocalMin f xTilde :=
    Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hxTilde_2ρ) fun z hz ↦
      hf_eq.symm ▸ h2ρ_min z hz
  exact ⟨hgrad_xTilde, hmin_tilde, hf_eq⟩

/-- **Local convergence of Algorithm GDF**: if `f` is `C¹` with locally Lipschitz gradient
around a local minimizer `xBar` satisfying `HasKLPropertyAt f xBar`, then for small enough
`ξ, T > 0` and large enough `C > 0`, every GDF trajectory starting in `ball xBar ξ` with
`δ₀ ∈ (0, Δ]`, `τ k ∈ [0, T]`, `C k ≥ C`, and `∇ f (x k) ≠ 0` converges to some `xTilde`. If
moreover `∑ τ k = ∞`, then `xTilde` is a local minimizer of `f` with `f xTilde = f xBar`. -/
theorem gdf_local_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) (hmin : IsLocalMin f xBar)
    (hKL : HasKLPropertyAt f xBar)
    (hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L > 0, ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ∃ ξ > 0, ∃ T > 0, ∃ C > 0, ∀ (p : GDFParams n) (run : GDFRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ →
      (∀ k, p.τ k ∈ Set.Icc 0 T) → (∀ k, C ≤ p.C k) →
      (∀ k, ∇ f (run.x k) ≠ 0) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        (¬ Summable p.τ → IsLocalMin f xTilde ∧ f xTilde = f xBar) := by
  obtain ⟨η, hη, U₀, hU₀_open, _, hxBar_U₀, ψ, hψ_mono, hψ_pos, hψ_int, hkl⟩ :=
    hKL.exists_isOpen_isBounded
  obtain ⟨ρ, _, L, _, ξ, hξ, T, hT, C, hC, _, _, _, hcore⟩ :=
    gdf_local_ball_core hf hG hΔ hθ hμ hmin hη hU₀_open hxBar_U₀ hψ_mono hψ_pos hψ_int hkl
      hlocLip
  refine ⟨ξ, hξ, T, hT, C, hC, fun p run hpf hpG hpθ hpμ hx₀ hδ₀ hτ hC_ge hgrad ↦ ?_⟩
  obtain ⟨_, _, _, xTilde, _, hlim, hstat⟩ :=
    hcore p run hpf hpG hpθ hpμ hx₀ hδ₀ hτ hC_ge hgrad
  exact ⟨xTilde, hlim, fun hnsum ↦ let h := hstat hnsum; ⟨h.2.1, h.2.2⟩⟩

/-- **Local KL convergence rates for Algorithm GDF**: under the hypotheses of
`gdf_local_convergence` strengthened to `HasKLExponentAt f xBar M q`, if additionally
`τ k` is bounded away from `0` eventually, then `x k → xTilde`, `IsLocalMin f xTilde`,
`f xTilde = f xBar`, and the iterates, gradients, and function values satisfy R-linear
(`q ∈ (0, 1 / 2]`) or polynomial (`q ∈ (1 / 2, 1)`) convergence rates. -/
theorem gdf_local_rates_of_kl_exponent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 1 f) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ M q : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) (hmin : IsLocalMin f xBar)
    (hKL : HasKLExponentAt f xBar M q)
    (hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L > 0, ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    ∃ ξ > 0, ∃ T > 0, ∃ C > 0, ∀ (p : GDFParams n) (run : GDFRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ →
      (∀ k, p.τ k ∈ Set.Icc 0 T) → (∀ k, C ≤ p.C k) →
      (∀ k, ∇ f (run.x k) ≠ 0) →
      (∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ p.τ k) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        IsLocalMin f xTilde ∧ f xTilde = f xBar ∧
        (q ∈ Set.Ioc 0 (1 / 2) →
          Optimization.ConvergesRLinearlyTo run.x xTilde ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ f (run.x k)) 0 ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ f (run.x k)) (f xBar)) ∧
        (q ∈ Set.Ioo (1 / 2) 1 →
          (fun k : ℕ ↦ ‖run.x k - xTilde‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ ‖∇ f (run.x k)‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ f (run.x k) - f xBar) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  have hM : 0 < M := hKL.1
  have hq : q ∈ Set.Ioo 0 1 := hKL.2.1
  obtain ⟨η, hη, U₀, hU₀_open, _, hxBar_U₀, hkl_exp⟩ := hKL.exists_isOpen_isBounded
  let ψ : ℝ → ℝ := fun t ↦ M * t ^ q
  have hψ_mono : MonotoneOn ψ (Set.Ioo 0 η) := fun a ha b _ hab ↦
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha.1.le hab hq.1.le) hM.le
  have hψ_pos : ∀ t ∈ Set.Ioo 0 η, 0 < ψ t := fun t ht ↦
    mul_pos hM (Real.rpow_pos_of_pos ht.1 q)
  have hψ_int : MeasureTheory.IntegrableOn (fun t ↦ 1 / ψ t) (Set.Ioo 0 η)
      MeasureTheory.volume := by
    have h_rpow : MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ (-q)) (Set.Ioo 0 η) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hη).mpr (by linarith [hq.2])
    refine MeasureTheory.IntegrableOn.congr_fun (h_rpow.const_mul M⁻¹) (fun t ht ↦ ?_)
      measurableSet_Ioo
    simp only [ψ, one_div, mul_inv_rev, mul_comm, Real.rpow_neg ht.1.le]
  obtain ⟨ρ, hρ, L, hL, ξ, hξ, T, hT, C, hC, h2ρ_U₀, h2ρ_min, h2ρ_lip, hcore⟩ :=
    gdf_local_ball_core hf hG hΔ hθ hμ hmin hη hU₀_open hxBar_U₀ hψ_mono hψ_pos hψ_int hkl_exp
      hlocLip
  refine ⟨ξ, hξ, T, hT, C, hC, fun p run hpf hpG hpθ hpμ hx₀ hδ₀ hτ hC_ge hgrad hτ_low ↦ ?_⟩
  obtain ⟨hball_all, hdec_all, hgrad_all, xTilde, hxTilde_cb, hxTilde_lim, hstat⟩ :=
    hcore p run hpf hpG hpθ hpμ hx₀ hδ₀ hτ hC_ge hgrad
  obtain ⟨τBar, hτBar, hτ_ev⟩ := hτ_low
  have hnsum : ¬ Summable p.τ := by
    intro hsum
    have hlt : ∀ᶠ k in Filter.atTop, p.τ k < τBar := hsum.tendsto_atTop_zero (Iio_mem_nhds hτBar)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlt.and hτ_ev)
    linarith [(hK K le_rfl).1, (hK K le_rfl).2]
  obtain ⟨hgrad_tilde, hmin_tilde, hf_eq⟩ := hstat hnsum
  have hxTilde_U₀ : xTilde ∈ U₀ :=
    h2ρ_U₀ (Metric.closedBall_subset_ball (by linarith) hxTilde_cb)
  have hKL_tilde : HasKLExponentAt f xTilde M q :=
    HasKLExponentAt.of_mem_eq hM hq hη hU₀_open hxTilde_U₀ hf_eq hkl_exp
  have hstep : ∀ k, run.x (k + 1) = run.x k + p.τ k • (-run.g k) := fun k ↦ by
    rw [run.hx_succ k, smul_neg, sub_eq_add_neg]
  have hne : ∀ᶠ k in Filter.atTop, run.x (k + 1) ≠ run.x k := by
    filter_upwards [hτ_ev] with k hk heq
    rw [run.hx_succ k, sub_eq_self, smul_eq_zero] at heq
    rcases heq with hτ0 | hg0
    · linarith
    · have hspec := run.hidx_spec k (hpf ▸ hgrad k)
      rw [hg0, norm_zero] at hspec
      have hpos : 0 < p.μ * p.C k * run.δ (k + 1) :=
        mul_pos (mul_pos (by linarith) (p.hC_pos k)) (run.hδ_pos _)
      linarith
  have hdec_neg : ∀ᶠ k in Filter.atTop,
      (1 / 2 : ℝ) * p.τ k * ‖-run.g k‖ ^ 2 ≤ f (run.x k) - f (run.x (k + 1)) :=
    Eventually.of_forall fun k ↦ by rw [norm_neg]; exact hdec_all k
  have hgrad_neg : ∀ᶠ k in Filter.atTop, ‖∇ f (run.x k)‖ ≤ 2 * ‖-run.g k‖ :=
    Eventually.of_forall fun k ↦ by rw [norm_neg]; exact hgrad_all k
  have hrate := convergence_rate_of_kl_exponent hf p.hτ_nn hstep hne two_pos (by norm_num)
    hdec_neg hgrad_neg ⟨τBar, hτBar, hτ_ev⟩ hxTilde_lim.mapClusterPt hKL_tilde
  have hdiff_f : Differentiable ℝ f := hf.differentiable one_ne_zero
  have htilde_sub : Metric.ball xTilde ρ ⊆ Metric.ball xBar (2 * ρ) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz ⊢
    calc dist z xBar ≤ dist z xTilde + dist xTilde xBar := dist_triangle _ _ _
      _ < ρ + ρ := add_lt_add_of_lt_of_le hz (Metric.mem_closedBall.mp hxTilde_cb)
      _ = 2 * ρ := by ring
  have hge_tilde : ∀ᶠ k in Filter.atTop, f xTilde ≤ f (run.x k) :=
    Eventually.of_forall fun k ↦
      hf_eq.symm ▸ h2ρ_min _ (Metric.ball_subset_ball (by linarith) (hball_all k))
  have htr := rates_of_lipschitz_gradient_at_stationary hL hρ (fun z _ ↦ hdiff_f z)
    (fun u hu v hv ↦ h2ρ_lip u (htilde_sub hu) v (htilde_sub hv))
    hgrad_tilde hxTilde_lim hge_tilde hrate.2.1 hrate.2.2
  rw [hf_eq] at htr
  exact ⟨xTilde, hxTilde_lim, hmin_tilde, hf_eq, htr.1, htr.2⟩

end GDFLocalConvergence

/-! ### 3. Local convergence of Algorithm DFC -/

section DFCLocalConvergence

private noncomputable def dfcTau {n : ℕ} {p : DFCParams n} (run : DFCRun p) (k : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  if p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
      p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
  then p.κ / run.Cseq k else 0

private lemma dfcTau_nonneg {n : ℕ} {p : DFCParams n} (run : DFCRun p) (k : ℕ) :
    0 ≤ dfcTau run k := by
  dsimp [dfcTau]
  split_ifs
  · exact div_nonneg p.hκ.le (run.hC_pos k).le
  · exact le_rfl

private lemma dfcC_ge_C₀ {n : ℕ} {p : DFCParams n} (run : DFCRun p) (k : ℕ) :
    p.C₀ ≤ run.Cseq k := by
  induction k with
  | zero => rw [run.hC₀]
  | succ k ih => exact ih.trans (run.C_mono k)

private lemma dfcRun_to_gdfRun {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) :
    ∃ (pGDF : GDFParams n) (gRun : GDFRun pGDF),
      pGDF.f = p.f ∧ pGDF.G = p.G ∧ pGDF.θ = p.θ ∧ pGDF.μ = p.μ ∧
      pGDF.x₀ = p.x₀ ∧ pGDF.δ₀ = p.δ₀ ∧
      (∀ k, pGDF.C k = run.Cseq k) ∧ (∀ k, pGDF.τ k = dfcTau run k) ∧
      (∀ k, gRun.x k = run.x k) ∧
      (∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ pGDF.τ k) ∧
      ¬ Summable pGDF.τ := by
  let pGDF : GDFParams n :=
    { f := p.f
      hf := p.hf.1
      G := p.G
      hG := p.hG.isLocalGradApprox
      x₀ := p.x₀
      δ₀ := p.δ₀
      hδ₀ := p.hδ₀
      C := run.Cseq
      hC_pos := run.hC_pos
      θ := p.θ
      hθ := p.hθ
      μ := p.μ
      hμ := p.hμ
      ν := fun _ ↦ p.δ₀ + 1
      hν_pos := fun _ ↦ by linarith [p.hδ₀]
      τ := dfcTau run
      hτ_nn := dfcTau_nonneg run }
  have hδ_le : ∀ k, run.δ k ≤ p.δ₀ := fun k ↦ by
    induction k with
    | zero => rw [run.hδ₀]
    | succ k ih =>
      rw [run.hδ_succ k]
      exact (mul_le_of_le_one_left (run.hδ_pos k).le
        (pow_le_one₀ p.hθ.1.le p.hθ.2.le)).trans ih
  let gRun : GDFRun pGDF :=
    { x := run.x
      δ := run.δ
      g := run.g
      idx := run.idx
      hx₀ := run.hx₀
      hδ₀ := run.hδ₀
      hδ_pos := run.hδ_pos
      hδ_succ := run.hδ_succ
      hg_eq := fun k ↦ by
        dsimp only [pGDF]
        rw [run.hg_eq k, min_eq_left (by linarith [hδ_le (k + 1)])]
      hidx_spec := fun k hk ↦ run.hidx_spec k hk
      hidx_min := fun k hk j hj ↦ by
        dsimp only [pGDF]
        have hle : p.θ ^ j * run.δ k ≤ p.δ₀ + 1 := by
          have h1 : p.θ ^ j * run.δ k ≤ 1 * run.δ k :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ p.hθ.1.le p.hθ.2.le) (run.hδ_pos k).le
          linarith [hδ_le k]
        rw [min_eq_left hle]
        exact run.hidx_min k hk j hj
      hx_succ := fun k ↦ by
        dsimp only [pGDF, dfcTau]
        split_ifs with hs
        · exact (run.hupdate k).1 hs |>.1
        · rw [(run.hupdate k).2 hs |>.1, zero_smul, sub_zero] }
  obtain ⟨N, hN⟩ := run.eventually_C_eq hgrad
  have hτ_ev : ∀ᶠ k in Filter.atTop, p.κ / run.Cseq N ≤ pGDF.τ k := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    dsimp only [pGDF, dfcTau]
    split_ifs with hs
    · rw [hN k hk]
    · exfalso
      have hbad := (run.hupdate k).2 hs |>.2
      rw [hN (k + 1) (by omega), hN k hk] at hbad
      have hCN : 0 < run.Cseq N := run.hC_pos N
      nlinarith [p.hr]
  have hτBar : 0 < p.κ / run.Cseq N := div_pos p.hκ (run.hC_pos N)
  have hnsum : ¬ Summable pGDF.τ := by
    intro hsum
    have hlt : ∀ᶠ k in Filter.atTop, pGDF.τ k < p.κ / run.Cseq N :=
      hsum.tendsto_atTop_zero (Iio_mem_nhds hτBar)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlt.and hτ_ev)
    linarith [(hK K le_rfl).1, (hK K le_rfl).2]
  exact ⟨pGDF, gRun, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl,
    ⟨p.κ / run.Cseq N, hτBar, hτ_ev⟩, hnsum⟩

/-- **Local convergence of Algorithm DFC**: if `f` is `C^{1,1}_L`, `xBar` is a local minimizer
satisfying `HasKLPropertyAt f xBar`, and `G` is a global gradient approximation, then for small
enough `ξ > 0` and large enough `C > 0`, every DFC trajectory starting in `ball xBar ξ` with
`δ₀ ∈ (0, Δ]`, `C₀ ≥ C`, and `∇ f (x k) ≠ 0` converges to a local minimizer `xTilde` with
`f xTilde = f xBar`. -/
theorem dfc_local_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ κ : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) (hκ : 0 < κ)
    (hmin : IsLocalMin f xBar) (hKL : HasKLPropertyAt f xBar) :
    ∃ ξ > 0, ∃ C > 0, ∀ (p : DFCParams n) (run : DFCRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ → p.κ = κ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ → C ≤ p.C₀ →
      (∀ k, ∇ f (run.x k) ≠ 0) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        IsLocalMin f xTilde ∧ f xTilde = f xBar := by
  have hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L' > 0,
      ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L' * ‖u - v‖ :=
    ⟨Set.univ, Filter.univ_mem, L, hf.2.1, fun u _ v _ ↦ hf.2.2 u v⟩
  obtain ⟨ξ, hξ, T, hT, C₀, hC₀, hconv⟩ :=
    gdf_local_convergence hf.1 hG.isLocalGradApprox hΔ hθ hμ hmin hKL hlocLip
  let C : ℝ := max C₀ (κ / T)
  have hC : 0 < C := lt_of_lt_of_le (div_pos hκ hT) (le_max_right _ _)
  refine ⟨ξ, hξ, C, hC, fun p run hpf hpG hpθ hpμ hpκ hx₀ hδ₀ hC_ge hgrad ↦ ?_⟩
  obtain ⟨pGDF, gRun, hf_eq, hG_eq, hθ_eq, hμ_eq, hx₀_eq, hδ₀_eq, hC_eq, hτ_eq, hx_eq, _,
    hnsum⟩ := dfcRun_to_gdfRun run (hpf ▸ hgrad)
  have hC_k : ∀ k, C₀ ≤ pGDF.C k := fun k ↦ by
    rw [hC_eq k]
    exact (le_max_left C₀ (κ / T)).trans (hC_ge.trans (dfcC_ge_C₀ run k))
  have hτ_k : ∀ k, pGDF.τ k ∈ Set.Icc 0 T := fun k ↦ by
    rw [hτ_eq k]
    refine ⟨dfcTau_nonneg run k, ?_⟩
    dsimp [dfcTau]
    split_ifs
    · have hCk_ge : κ / T ≤ run.Cseq k :=
        (le_max_right C₀ (κ / T)).trans (hC_ge.trans (dfcC_ge_C₀ run k))
      rw [div_le_iff₀ (run.hC_pos k)]
      have h1 := mul_le_mul_of_nonneg_left hCk_ge hT.le
      have h2 : T * (κ / T) = κ := mul_div_cancel₀ κ hT.ne'
      linarith [hpκ]
    · exact hT.le
  obtain ⟨xTilde, hxTilde_lim, hmin_imp⟩ := hconv pGDF gRun (hf_eq.trans hpf) (hG_eq.trans hpG)
    (hθ_eq.trans hpθ) (hμ_eq.trans hpμ) (hx₀_eq ▸ hx₀) (hδ₀_eq ▸ hδ₀) hτ_k hC_k
    (fun k ↦ by rw [hx_eq k]; exact hgrad k)
  obtain ⟨hmin_tilde, hf_tilde⟩ := hmin_imp hnsum
  have hfun_x : gRun.x = run.x := funext hx_eq
  rw [hfun_x] at hxTilde_lim
  exact ⟨xTilde, hxTilde_lim, hmin_tilde, hf_tilde⟩

/-- **Local KL convergence rates for Algorithm DFC**: under the hypotheses of
`dfc_local_convergence` strengthened to `HasKLExponentAt f xBar M q`, the iterates, gradients,
and function values satisfy R-linear (`q ∈ (0, 1 / 2]`) or polynomial (`q ∈ (1 / 2, 1)`)
convergence rates. -/
theorem dfc_local_rates_of_kl_exponent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf : IsC11With f L) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ κ M q : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) (hκ : 0 < κ)
    (hmin : IsLocalMin f xBar) (hKL : HasKLExponentAt f xBar M q) :
    ∃ ξ > 0, ∃ C > 0, ∀ (p : DFCParams n) (run : DFCRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ → p.κ = κ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ → C ≤ p.C₀ →
      (∀ k, ∇ f (run.x k) ≠ 0) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        IsLocalMin f xTilde ∧ f xTilde = f xBar ∧
        (q ∈ Set.Ioc 0 (1 / 2) →
          Optimization.ConvergesRLinearlyTo run.x xTilde ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ f (run.x k)) 0 ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ f (run.x k)) (f xBar)) ∧
        (q ∈ Set.Ioo (1 / 2) 1 →
          (fun k : ℕ ↦ ‖run.x k - xTilde‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ ‖∇ f (run.x k)‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ f (run.x k) - f xBar) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  have hlocLip : ∃ U ∈ 𝓝 xBar, ∃ L' > 0,
      ∀ u ∈ U, ∀ v ∈ U, ‖∇ f u - ∇ f v‖ ≤ L' * ‖u - v‖ :=
    ⟨Set.univ, Filter.univ_mem, L, hf.2.1, fun u _ v _ ↦ hf.2.2 u v⟩
  obtain ⟨ξ, hξ, T, hT, C₀, hC₀, hrate⟩ :=
    gdf_local_rates_of_kl_exponent hf.1 hG.isLocalGradApprox hΔ hθ hμ hmin hKL hlocLip
  let C : ℝ := max C₀ (κ / T)
  have hC : 0 < C := lt_of_lt_of_le (div_pos hκ hT) (le_max_right _ _)
  refine ⟨ξ, hξ, C, hC, fun p run hpf hpG hpθ hpμ hpκ hx₀ hδ₀ hC_ge hgrad ↦ ?_⟩
  obtain ⟨pGDF, gRun, hf_eq, hG_eq, hθ_eq, hμ_eq, hx₀_eq, hδ₀_eq, hC_eq, hτ_eq, hx_eq,
    hτ_low, _⟩ := dfcRun_to_gdfRun run (hpf ▸ hgrad)
  have hC_k : ∀ k, C₀ ≤ pGDF.C k := fun k ↦ by
    rw [hC_eq k]
    exact (le_max_left C₀ (κ / T)).trans (hC_ge.trans (dfcC_ge_C₀ run k))
  have hτ_k : ∀ k, pGDF.τ k ∈ Set.Icc 0 T := fun k ↦ by
    rw [hτ_eq k]
    refine ⟨dfcTau_nonneg run k, ?_⟩
    dsimp [dfcTau]
    split_ifs
    · have hCk_ge : κ / T ≤ run.Cseq k :=
        (le_max_right C₀ (κ / T)).trans (hC_ge.trans (dfcC_ge_C₀ run k))
      rw [div_le_iff₀ (run.hC_pos k)]
      have h1 := mul_le_mul_of_nonneg_left hCk_ge hT.le
      have h2 : T * (κ / T) = κ := mul_div_cancel₀ κ hT.ne'
      linarith [hpκ]
    · exact hT.le
  obtain ⟨xTilde, hxTilde_lim, hmin_tilde, hf_tilde, hlin, hpoly⟩ :=
    hrate pGDF gRun (hf_eq.trans hpf) (hG_eq.trans hpG) (hθ_eq.trans hpθ) (hμ_eq.trans hpμ)
      (hx₀_eq ▸ hx₀) (hδ₀_eq ▸ hδ₀) hτ_k hC_k (fun k ↦ by rw [hx_eq k]; exact hgrad k) hτ_low
  have hfun_x : gRun.x = run.x := funext hx_eq
  rw [hfun_x] at hxTilde_lim hlin hpoly
  exact ⟨xTilde, hxTilde_lim, hmin_tilde, hf_tilde, hlin, hpoly⟩

end DFCLocalConvergence

/-! ### 4. Local convergence of Algorithm DFB -/

section DFBLocalConvergence

private lemma dfbTau_mem_Icc {n : ℕ} {p : DFBParams n} (run : DFBRun p) (k : ℕ) :
    run.τ k ∈ Set.Icc 0 p.τBar := by
  by_cases ht : run.tMin k ≤ run.t k
  · rw [(run.hupdate k).1 ht |>.1, run.ht_eq k]
    exact ⟨mul_nonneg p.hτBar.le (pow_nonneg p.hγ.1.le _),
      mul_le_of_le_one_right p.hτBar.le (pow_le_one₀ p.hγ.1.le p.hγ.2.le)⟩
  · push Not at ht
    rw [(run.hupdate k).2 ht |>.1]
    exact ⟨le_rfl, p.hτBar.le⟩

private lemma dfbC_ge_C₀ {n : ℕ} {p : DFBParams n} (run : DFBRun p) (k : ℕ) :
    p.C₀ ≤ run.Cseq k := by
  induction k with
  | zero => rw [run.hC₀]
  | succ k ih => exact ih.trans (run.C_mono_tMin_anti k).1

private lemma dfbRun_to_gdfRun {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hν_pos : ∀ k, 0 < p.ν k) :
    ∃ (pGDF : GDFParams n) (gRun : GDFRun pGDF),
      pGDF.f = p.f ∧ pGDF.G = p.G ∧ pGDF.θ = p.θ ∧ pGDF.μ = p.μ ∧
      pGDF.x₀ = p.x₀ ∧ pGDF.δ₀ = p.δ₀ ∧
      (∀ k, pGDF.C k = run.Cseq k) ∧ (∀ k, pGDF.τ k = run.τ k) ∧
      (∀ k, gRun.x k = run.x k) := by
  let pGDF : GDFParams n :=
    { f := p.f
      hf := p.hf.1
      G := p.G
      hG := p.hG
      x₀ := p.x₀
      δ₀ := p.δ₀
      hδ₀ := p.hδ₀
      C := run.Cseq
      hC_pos := run.hC_pos
      θ := p.θ
      hθ := p.hθ
      μ := p.μ
      hμ := p.hμ
      ν := p.ν
      hν_pos := hν_pos
      τ := run.τ
      hτ_nn := fun k ↦ (dfbTau_mem_Icc run k).1 }
  let gRun : GDFRun pGDF :=
    { x := run.x
      δ := run.δ
      g := run.g
      idx := run.idx
      hx₀ := run.hx₀
      hδ₀ := run.hδ₀
      hδ_pos := run.hδ_pos
      hδ_succ := run.hδ_succ
      hg_eq := run.hg_eq
      hidx_spec := fun k hgrad ↦ run.hidx_spec k hgrad (hν_pos k)
      hidx_min := fun k hgrad ↦ run.hidx_min k hgrad (hν_pos k)
      hx_succ := run.hx_succ }
  exact ⟨pGDF, gRun, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma dfbRun_tau_low_of_tendsto {n : ℕ} {p : DFBParams n} (run : DFBRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) (hν_pos : ∀ k, 0 < p.ν k)
    {xTilde : EuclideanSpace ℝ (Fin n)} (hlim : Filter.Tendsto run.x Filter.atTop (𝓝 xTilde)) :
    (∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ run.τ k) ∧ ¬ Summable run.τ := by
  have hbdd : Bornology.IsBounded (Set.range run.x) := hlim.cauchySeq.isBounded_range
  obtain ⟨N, hN⟩ := run.eventually_C_and_tMin_eq hgrad hν_pos hbdd
  have hτ_ev : ∀ᶠ k in Filter.atTop, run.tMin N ≤ run.τ k := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hrec := hN k hk
    have hge : run.tMin k ≤ run.t k := by
      by_contra hlt; push Not at hlt
      have h0 := (run.hupdate k).2 hlt |>.1
      linarith [hrec.2.2]
    rw [(run.hupdate k).1 hge |>.1, ← hrec.2.1]
    exact hge
  have htMinN_pos : 0 < run.tMin N := run.htMin_pos N
  have hnsum : ¬ Summable run.τ := by
    intro hsum
    have hlt : ∀ᶠ k in Filter.atTop, run.τ k < run.tMin N :=
      hsum.tendsto_atTop_zero (Iio_mem_nhds htMinN_pos)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hlt.and hτ_ev)
    linarith [(hK K le_rfl).1, (hK K le_rfl).2]
  exact ⟨⟨run.tMin N, htMinN_pos, hτ_ev⟩, hnsum⟩

/-- **Local convergence of Algorithm DFB**: if `f` is `C^{1,1}` and `xBar` is a local minimizer
satisfying `HasKLPropertyAt f xBar`, then for small enough `ξ, T > 0` and large enough `C > 0`,
every DFB trajectory starting in `ball xBar ξ` with `δ₀ ∈ (0, Δ]`, `τBar ∈ (0, T]`, `C₀ ≥ C`,
`ν k > 0`, and `∇ f (x k) ≠ 0` converges to a local minimizer `xTilde` with
`f xTilde = f xBar`. -/
theorem dfb_local_convergence {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ)
    (hmin : IsLocalMin f xBar) (hKL : HasKLPropertyAt f xBar) :
    ∃ ξ > 0, ∃ T > 0, ∃ C > 0, ∀ (p : DFBParams n) (run : DFBRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ →
      p.τBar ∈ Set.Ioc 0 T → C ≤ p.C₀ →
      (∀ k, 0 < p.ν k) → (∀ k, ∇ f (run.x k) ≠ 0) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        IsLocalMin f xTilde ∧ f xTilde = f xBar := by
  have hlocLip := (isC11_iff_locally_lipschitz_gradient.mp hf).2 xBar
  obtain ⟨ξ, hξ, T, hT, C, hC, hconv⟩ :=
    gdf_local_convergence hf.1 hG hΔ hθ hμ hmin hKL hlocLip
  refine ⟨ξ, hξ, T, hT, C, hC, fun p run hpf hpG hpθ hpμ hx₀ hδ₀ hτBar hC₀ hν_pos hgrad ↦ ?_⟩
  obtain ⟨pGDF, gRun, hf_eq, hG_eq, hθ_eq, hμ_eq, hx₀_eq, hδ₀_eq, hC_eq, hτ_eq, hx_eq⟩ :=
    dfbRun_to_gdfRun run hν_pos
  have hτ_k : ∀ k, pGDF.τ k ∈ Set.Icc 0 T := fun k ↦ by
    rw [hτ_eq k]
    have hm := dfbTau_mem_Icc run k
    exact ⟨hm.1, hm.2.trans hτBar.2⟩
  have hC_k : ∀ k, C ≤ pGDF.C k := fun k ↦ by
    rw [hC_eq k]
    exact hC₀.trans (dfbC_ge_C₀ run k)
  obtain ⟨xTilde, hxTilde_lim, hmin_imp⟩ := hconv pGDF gRun (hf_eq.trans hpf) (hG_eq.trans hpG)
    (hθ_eq.trans hpθ) (hμ_eq.trans hpμ) (hx₀_eq ▸ hx₀) (hδ₀_eq ▸ hδ₀) hτ_k hC_k
    (fun k ↦ by rw [hx_eq k]; exact hgrad k)
  have hfun_x : gRun.x = run.x := funext hx_eq
  have hlim : Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) := hfun_x ▸ hxTilde_lim
  obtain ⟨_, hnsum_tau⟩ := dfbRun_tau_low_of_tendsto run (hpf ▸ hgrad) hν_pos hlim
  have hnsum : ¬ Summable pGDF.τ := by simpa only [funext hτ_eq] using hnsum_tau
  obtain ⟨hmin_tilde, hf_tilde⟩ := hmin_imp hnsum
  exact ⟨xTilde, hlim, hmin_tilde, hf_tilde⟩

/-- **Local KL convergence rates for Algorithm DFB**: under the hypotheses of
`dfb_local_convergence` strengthened to `HasKLExponentAt f xBar M q`, the iterates, gradients,
and function values satisfy R-linear (`q ∈ (0, 1 / 2]`) or polynomial (`q ∈ (1 / 2, 1)`)
convergence rates. -/
theorem dfb_local_rates_of_kl_exponent {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsC11 f) {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsLocalGradApprox f G) {xBar : EuclideanSpace ℝ (Fin n)} {Δ θ μ M q : ℝ}
    (hΔ : 0 < Δ) (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ)
    (hmin : IsLocalMin f xBar) (hKL : HasKLExponentAt f xBar M q) :
    ∃ ξ > 0, ∃ T > 0, ∃ C > 0, ∀ (p : DFBParams n) (run : DFBRun p),
      p.f = f → p.G = G → p.θ = θ → p.μ = μ →
      p.x₀ ∈ Metric.ball xBar ξ → p.δ₀ ∈ Set.Ioc 0 Δ →
      p.τBar ∈ Set.Ioc 0 T → C ≤ p.C₀ →
      (∀ k, 0 < p.ν k) → (∀ k, ∇ f (run.x k) ≠ 0) →
      ∃ xTilde, Filter.Tendsto run.x Filter.atTop (𝓝 xTilde) ∧
        IsLocalMin f xTilde ∧ f xTilde = f xBar ∧
        (q ∈ Set.Ioc 0 (1 / 2) →
          Optimization.ConvergesRLinearlyTo run.x xTilde ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ f (run.x k)) 0 ∧
          Optimization.ConvergesRLinearlyTo (fun k ↦ f (run.x k)) (f xBar)) ∧
        (q ∈ Set.Ioo (1 / 2) 1 →
          (fun k : ℕ ↦ ‖run.x k - xTilde‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ ‖∇ f (run.x k)‖) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
          (fun k : ℕ ↦ f (run.x k) - f xBar) =O[Filter.atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  have hlocLip := (isC11_iff_locally_lipschitz_gradient.mp hf).2 xBar
  obtain ⟨ξ₁, hξ₁, T₁, hT₁, C₁, hC₁, hconv⟩ :=
    gdf_local_convergence hf.1 hG hΔ hθ hμ hmin hKL.hasKLPropertyAt hlocLip
  obtain ⟨ξ₂, hξ₂, T₂, hT₂, C₂, hC₂, hrate⟩ :=
    gdf_local_rates_of_kl_exponent hf.1 hG hΔ hθ hμ hmin hKL hlocLip
  refine ⟨min ξ₁ ξ₂, lt_min hξ₁ hξ₂, min T₁ T₂, lt_min hT₁ hT₂, max C₁ C₂,
    lt_of_lt_of_le hC₁ (le_max_left _ _),
    fun p run hpf hpG hpθ hpμ hx₀ hδ₀ hτBar hC₀ hν_pos hgrad ↦ ?_⟩
  obtain ⟨pGDF, gRun, hf_eq, hG_eq, hθ_eq, hμ_eq, hx₀_eq, hδ₀_eq, hC_eq, hτ_eq, hx_eq⟩ :=
    dfbRun_to_gdfRun run hν_pos
  have hx₀₁ : pGDF.x₀ ∈ Metric.ball xBar ξ₁ :=
    hx₀_eq ▸ Metric.ball_subset_ball (min_le_left _ _) hx₀
  have hx₀₂ : pGDF.x₀ ∈ Metric.ball xBar ξ₂ :=
    hx₀_eq ▸ Metric.ball_subset_ball (min_le_right _ _) hx₀
  have hτ_k₁ : ∀ k, pGDF.τ k ∈ Set.Icc 0 T₁ := fun k ↦ by
    rw [hτ_eq k]
    have hm := dfbTau_mem_Icc run k
    exact ⟨hm.1, hm.2.trans (hτBar.2.trans (min_le_left _ _))⟩
  have hτ_k₂ : ∀ k, pGDF.τ k ∈ Set.Icc 0 T₂ := fun k ↦ by
    rw [hτ_eq k]
    have hm := dfbTau_mem_Icc run k
    exact ⟨hm.1, hm.2.trans (hτBar.2.trans (min_le_right _ _))⟩
  have hC_k₁ : ∀ k, C₁ ≤ pGDF.C k := fun k ↦ by
    rw [hC_eq k]
    exact (le_max_left C₁ C₂).trans (hC₀.trans (dfbC_ge_C₀ run k))
  have hC_k₂ : ∀ k, C₂ ≤ pGDF.C k := fun k ↦ by
    rw [hC_eq k]
    exact (le_max_right C₁ C₂).trans (hC₀.trans (dfbC_ge_C₀ run k))
  obtain ⟨xLim, hxLim_lim, _⟩ := hconv pGDF gRun (hf_eq.trans hpf) (hG_eq.trans hpG)
    (hθ_eq.trans hpθ) (hμ_eq.trans hpμ) hx₀₁ (hδ₀_eq ▸ hδ₀) hτ_k₁ hC_k₁
    (fun k ↦ by rw [hx_eq k]; exact hgrad k)
  have hfun_x : gRun.x = run.x := funext hx_eq
  have hlim : Filter.Tendsto run.x Filter.atTop (𝓝 xLim) := hfun_x ▸ hxLim_lim
  obtain ⟨hτ_low_tau, _⟩ := dfbRun_tau_low_of_tendsto run (hpf ▸ hgrad) hν_pos hlim
  have hτ_low : ∃ τBar > 0, ∀ᶠ k in Filter.atTop, τBar ≤ pGDF.τ k := by
    rcases hτ_low_tau with ⟨τBar, hτBar_pos, hτ_ev⟩
    exact ⟨τBar, hτBar_pos, by simpa only [funext hτ_eq] using hτ_ev⟩
  obtain ⟨xTilde, hxTilde_lim, hmin_tilde, hf_tilde, hlin, hpoly⟩ :=
    hrate pGDF gRun (hf_eq.trans hpf) (hG_eq.trans hpG) (hθ_eq.trans hpθ) (hμ_eq.trans hpμ)
      hx₀₂ (hδ₀_eq ▸ hδ₀) hτ_k₂ hC_k₂ (fun k ↦ by rw [hx_eq k]; exact hgrad k) hτ_low
  rw [hfun_x] at hxTilde_lim hlin hpoly
  exact ⟨xTilde, hxTilde_lim, hmin_tilde, hf_tilde, hlin, hpoly⟩

end DFBLocalConvergence

/-! ### 5. Sharpness counterexample: necessity of `¬ Summable τ` (Example 2) -/

section Example2

/-- Univariate quadratic objective `x ↦ ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def example2Obj (x : EuclideanSpace ℝ (Fin 1)) : ℝ := ‖x‖ ^ 2

/-- Definitional equality unfolding `example2Obj`. -/
lemma example2Obj_def (x : EuclideanSpace ℝ (Fin 1)) : example2Obj x = ‖x‖ ^ 2 := rfl

private lemma example2Obj_gradient (x : EuclideanSpace ℝ (Fin 1)) :
    ∇ example2Obj x = (2 : ℝ) • x := by
  have h1 : HasFDerivAt example2Obj ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hdu : (2 : ℕ) • innerSL ℝ x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) ((2 : ℝ) • x) := by
    ext v
    simp only [two_smul, add_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left]
  rw [hdu] at h1
  exact ((hasFDerivAt_iff_hasGradientAt.mp h1).gradient).trans
    (LinearIsometryEquiv.symm_apply_apply _ _)

/-- `example2Obj` belongs to `IsC11With · 2`. -/
theorem example2Obj_isC11With : IsC11With example2Obj 2 := by
  refine ⟨contDiff_norm_sq ℝ, by norm_num, fun x y ↦ ?_⟩
  rw [example2Obj_gradient, example2Obj_gradient, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)]

/-- `0` is a local (indeed global) minimizer of `example2Obj`. -/
theorem example2Obj_isLocalMin_zero : IsLocalMin example2Obj 0 :=
  Filter.Eventually.of_forall fun z ↦ by simp [example2Obj]

/-- `example2Obj` satisfies `HasKLExponentAt` at `0` with constants `M = 2` and `q = 1 / 2`. -/
theorem example2Obj_hasKLExponentAt_zero : HasKLExponentAt example2Obj 0 2 (1 / 2) := by
  refine ⟨by norm_num, ⟨by norm_num, by norm_num⟩, 1, zero_lt_one, Set.univ, Filter.univ_mem,
    fun x _ _ _ ↦ ?_⟩
  rw [example2Obj_gradient, norm_smul, Real.norm_of_nonneg (by norm_num)]
  simp only [example2Obj, norm_zero, zero_pow two_ne_zero, sub_zero]
  rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg x)]

private lemma norm_sq_fin1 (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ ^ 2 = (y 0) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  simp [sq]

/-- Central finite differences recover `∇ example2Obj x` exactly for every `x` and `δ > 0`. -/
theorem centralFiniteDiff_example2Obj_eq_gradient (x : EuclideanSpace ℝ (Fin 1))
    {δ : ℝ} (hδ : 0 < δ) :
    centralFiniteDiff example2Obj x δ = ∇ example2Obj x := by
  ext i
  obtain rfl : i = 0 := Fin.eq_zero i
  rw [centralFiniteDiff_apply, example2Obj_gradient]
  simp only [example2Obj, PiLp.smul_apply, smul_eq_mul]
  rw [norm_sq_fin1, norm_sq_fin1, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_eq_same, mul_one]
  field_simp [hδ.ne']
  ring

private noncomputable def example2Seq (ξ T : ℝ) : ℕ → ℝ
  | 0 => ξ / 2
  | k + 1 =>
    let x := example2Seq ξ T k
    let τ := min (T / 2) (1 / 4 - (ξ / 2) / (8 * x))
    (1 - 2 * τ) * x

private noncomputable def example2Tau (ξ T : ℝ) (k : ℕ) : ℝ :=
  min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k))

private lemma example2Seq_gt_and_tau_mem {ξ T : ℝ} (hξ : 0 < ξ) (hT : 0 < T) (k : ℕ) :
    ξ / 4 < example2Seq ξ T k ∧ example2Tau ξ T k ∈ Set.Ioo 0 T ∧
      example2Seq ξ T (k + 1) < example2Seq ξ T k := by
  have hgt : ∀ m, ξ / 4 < example2Seq ξ T m := fun m ↦ by
    induction m with
    | zero => dsimp [example2Seq]; linarith
    | succ m ih =>
      dsimp only [example2Seq]
      have hm_pos : 0 < example2Seq ξ T m := by linarith
      have hτ_le : min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m)) ≤
          1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m) := min_le_right _ _
      have h2τ : 2 * min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m)) ≤
          1 / 2 - (ξ / 2) / (4 * example2Seq ξ T m) := by
        calc 2 * min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m))
            ≤ 2 * (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m)) := by linarith
          _ = 1 / 2 - (ξ / 2) / (4 * example2Seq ξ T m) := by ring
      have h12 : (1 / 2 : ℝ) + (ξ / 2) / (4 * example2Seq ξ T m) ≤
          1 - 2 * min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m)) := by linarith
      have hmul : ((1 / 2 : ℝ) + (ξ / 2) / (4 * example2Seq ξ T m)) * example2Seq ξ T m ≤
          (1 - 2 * min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T m))) *
            example2Seq ξ T m :=
        mul_le_mul_of_nonneg_right h12 hm_pos.le
      have heq : ((1 / 2 : ℝ) + (ξ / 2) / (4 * example2Seq ξ T m)) * example2Seq ξ T m =
          example2Seq ξ T m / 2 + ξ / 8 := by
        field_simp [hm_pos.ne']; ring
      linarith
  have hxk : ξ / 4 < example2Seq ξ T k := hgt k
  have hxk_pos : 0 < example2Seq ξ T k := by linarith
  have hfrac_lt : (ξ / 2) / (8 * example2Seq ξ T k) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hτ_pos : 0 < example2Tau ξ T k :=
    lt_min (half_pos hT) (sub_pos.mpr hfrac_lt)
  have hτ_lt : example2Tau ξ T k < T := (min_le_left _ _).trans_lt (half_lt_self hT)
  have hdec : example2Seq ξ T (k + 1) < example2Seq ξ T k := by
    dsimp only [example2Seq, example2Tau] at hτ_pos ⊢
    nlinarith
  exact ⟨hxk, ⟨hτ_pos, hτ_lt⟩, hdec⟩

private lemma norm_single_fin1 :
    ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]; simp

/-- **Sharpness of `¬ Summable τ`**: on `example2Obj` (`x ↦ ‖x‖ ^ 2`) with
`centralFiniteDiff`, for every `ξ, T, C, δ₀ > 0`, `θ ∈ (0, 1)`, and `μ > 2`, there exists a
GDF instance starting in `ball 0 ξ` with `p.τ k ∈ (0, T)` and `p.C k = C` such that `Summable p.τ`
and `run.x k → (ξ / 4) • single 0 1`, a nonstationary limit. -/
theorem example2_stepsize_counterexample {ξ T C δ₀ θ μ : ℝ}
    (hξ : 0 < ξ) (hT : 0 < T) (hC : 0 < C) (hδ₀ : 0 < δ₀)
    (hθ : θ ∈ Set.Ioo 0 1) (hμ : 2 < μ) :
    ∃ p : GDFParams 1,
      p.f = example2Obj ∧
      p.G = centralFiniteDiff example2Obj ∧
      p.x₀ ∈ Metric.ball 0 ξ ∧
      p.δ₀ = δ₀ ∧
      (∀ k, p.C k = C) ∧
      p.θ = θ ∧
      p.μ = μ ∧
      (∀ k, p.τ k ∈ Set.Ioo 0 T) ∧
      (∀ k, 0 < p.ν k) ∧
      (∀ k, ∇ example2Obj ((gdfRun p).x k) ≠ 0) ∧
      Summable p.τ ∧
      Filter.Tendsto (gdfRun p).x Filter.atTop
        (𝓝 ((ξ / 4) • EuclideanSpace.single 0 (1 : ℝ))) ∧
      ∇ example2Obj ((ξ / 4) • EuclideanSpace.single 0 (1 : ℝ)) ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have h1 := norm_single_fin1
    rw [show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = e₀ from rfl, h0, norm_zero] at h1
    norm_num at h1
  let p : GDFParams 1 :=
    { f := example2Obj
      hf := example2Obj_isC11With.1
      G := centralFiniteDiff example2Obj
      hG := (isGlobalGradApprox_centralFiniteDiff example2Obj_isC11With).isLocalGradApprox
      x₀ := (ξ / 2) • e₀
      δ₀ := δ₀
      hδ₀ := hδ₀
      C := fun _ ↦ C
      hC_pos := fun _ ↦ hC
      θ := θ
      hθ := hθ
      μ := μ
      hμ := hμ
      ν := fun _ ↦ 1
      hν_pos := fun _ ↦ zero_lt_one
      τ := example2Tau ξ T
      hτ_nn := fun k ↦ (example2Seq_gt_and_tau_mem hξ hT k).2.1.1.le }
  let run := gdfRun p
  have hrun_x : ∀ k, run.x k = example2Seq ξ T k • e₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [run.hx_succ k, run.hg_eq k]
      have hmin_pos : 0 < min (run.δ (k + 1)) (p.ν k) := lt_min (run.hδ_pos _) (p.hν_pos k)
      change run.x k - p.τ k • centralFiniteDiff example2Obj (run.x k)
          (min (run.δ (k + 1)) (p.ν k)) = example2Seq ξ T (k + 1) • e₀
      rw [centralFiniteDiff_example2Obj_eq_gradient (run.x k) hmin_pos,
        example2Obj_gradient, ih, smul_smul, smul_smul, ← sub_smul]
      dsimp only [p, example2Seq, example2Tau]
      congr 1
      ring
  have hsum_τ : Summable p.τ := by
    refine summable_of_sum_range_le (c := 1 / 2)
      (fun k ↦ (example2Seq_gt_and_tau_mem hξ hT k).2.1.1.le) fun K ↦ ?_
    have hstep_τ : ∀ k, (ξ / 2) * p.τ k ≤ example2Seq ξ T k - example2Seq ξ T (k + 1) := by
      intro k
      have hgt := (example2Seq_gt_and_tau_mem hξ hT k).1
      have hτ_nn := (example2Seq_gt_and_tau_mem hξ hT k).2.1.1.le
      have hsub : example2Seq ξ T k - example2Seq ξ T (k + 1) =
          2 * p.τ k * example2Seq ξ T k := by
        change example2Seq ξ T k - (1 - 2 * example2Tau ξ T k) * example2Seq ξ T k =
          2 * example2Tau ξ T k * example2Seq ξ T k
        ring
      rw [hsub]
      nlinarith
    have htele : (ξ / 2) * ∑ k ∈ Finset.range K, p.τ k ≤
        example2Seq ξ T 0 - example2Seq ξ T K := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range K, (ξ / 2) * p.τ k
          ≤ ∑ k ∈ Finset.range K, (example2Seq ξ T k - example2Seq ξ T (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ hstep_τ k
        _ = example2Seq ξ T 0 - example2Seq ξ T K :=
            Finset.sum_range_sub' (example2Seq ξ T) K
    have hK_gt := (example2Seq_gt_and_tau_mem hξ hT K).1
    have h0_eq : example2Seq ξ T 0 = ξ / 2 := rfl
    nlinarith
  have hanti_u : Antitone (example2Seq ξ T) := antitone_nat_of_succ_le fun k ↦
    (example2Seq_gt_and_tau_mem hξ hT k).2.2.le
  have hbdd_u : BddBelow (Set.range (example2Seq ξ T)) :=
    ⟨ξ / 4, fun _ ⟨k, hk⟩ ↦ hk ▸ (example2Seq_gt_and_tau_mem hξ hT k).1.le⟩
  let uBar : ℝ := ⨅ k, example2Seq ξ T k
  have hu_lim : Filter.Tendsto (example2Seq ξ T) Filter.atTop (𝓝 uBar) :=
    tendsto_atTop_ciInf hanti_u hbdd_u
  have huBar_ge : ξ / 4 ≤ uBar := le_ciInf fun k ↦ (example2Seq_gt_and_tau_mem hξ hT k).1.le
  have huBar_pos : 0 < uBar := by linarith
  have hτ_eq_ev : ∀ᶠ k in Filter.atTop,
      p.τ k = 1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k) := by
    have hlt := hsum_τ.tendsto_atTop_zero (Iio_mem_nhds (half_pos hT))
    filter_upwards [hlt] with k hk
    change min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k)) < T / 2 at hk
    change min (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k)) =
      1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k)
    rcases min_cases (T / 2) (1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · linarith
    · exact hmin
  have hlim_rhs : Filter.Tendsto (fun k ↦ 1 / 4 - (ξ / 2) / (8 * example2Seq ξ T k))
      Filter.atTop (𝓝 (1 / 4 - (ξ / 2) / (8 * uBar))) :=
    tendsto_const_nhds.sub
      (tendsto_const_nhds.div ((tendsto_const_nhds (x := (8 : ℝ))).mul hu_lim) (by linarith))
  have hlim_zero : 0 = 1 / 4 - (ξ / 2) / (8 * uBar) :=
    tendsto_nhds_unique (hsum_τ.tendsto_atTop_zero.congr' hτ_eq_ev) hlim_rhs
  have huBar_eq : uBar = ξ / 4 := by
    have h1 : (ξ / 2) / (8 * uBar) = 1 / 4 := by linarith
    rw [div_eq_iff (by linarith)] at h1
    linarith
  have hx_lim : Filter.Tendsto run.x Filter.atTop (𝓝 ((ξ / 4) • e₀)) := by
    have h1 : Filter.Tendsto (fun k ↦ example2Seq ξ T k • e₀) Filter.atTop (𝓝 ((ξ / 4) • e₀)) :=
      (huBar_eq ▸ hu_lim).smul tendsto_const_nhds
    have hfun : (fun k ↦ example2Seq ξ T k • e₀) = run.x := funext fun k ↦ (hrun_x k).symm
    exact hfun ▸ h1
  refine ⟨p, rfl, rfl, ?_, rfl, fun _ ↦ rfl, rfl, rfl,
    fun k ↦ (example2Seq_gt_and_tau_mem hξ hT k).2.1, fun _ ↦ zero_lt_one, ?_, hsum_τ,
    hx_lim, ?_⟩
  · change (ξ / 2) • e₀ ∈ Metric.ball 0 ξ
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_single_fin1, mul_one]
    linarith
  · intro k
    rw [example2Obj_gradient, hrun_x k, smul_smul, smul_ne_zero_iff]
    have hgt := (example2Seq_gt_and_tau_mem hξ hT k).1
    exact ⟨by linarith, he₀_ne⟩
  · rw [example2Obj_gradient, smul_smul, smul_ne_zero_iff]
    exact ⟨by linarith, he₀_ne⟩

end Example2

end Papers.arxiv_2311_16850
