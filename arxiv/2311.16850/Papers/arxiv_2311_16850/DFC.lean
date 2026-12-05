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

public import Papers.arxiv_2311_16850.Approximations

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 4: General Derivative-Free Method with Constant Stepsize (DFC)

Formalization of Section 4 ("General Derivative-Free Methods for C^{1,1}_L Functions", lines
400–550) of *General Derivative-Free Optimization Methods under Global and Local Lipschitz
Continuity of Gradients* (`arXiv:2311.16850`) under standard Lean axioms, using
`EuclideanSpace ℝ (Fin n)` and Hilbert gradients `∇ f x`:

1. **DFC parameters and algorithm specification**: `DFCParams` bundling objective `f` in
   `IsC11With f L`, global gradient approximation `G` in `IsGlobalGradApprox f G`, initial iterate
   `x₀`, initial sampling radius `δ₀ > 0`, initial Lipschitz proxy `C₀ > 0`, reduction factor
   `θ ∈ (0, 1)`, and scaling parameters `μ > 2`, `r > 1`, `κ > 0`. Existence and minimality of the
   approximate-gradient index `i_k` via `dfcStepIndex` when `∇ f (x k) ≠ 0`, yielding the
   computable trajectory constructor `dfcRun` and bundle `DFCRun`.
2. **Finite termination of the `C_k` updates**: proof that `C_k` stabilizes in finite steps,
   `∃ N, ∀ k ≥ N, Cseq k = Cseq N`, whenever `∇ f (x k) ≠ 0` for all `k`.
3. **Global convergence and Łojasiewicz rates for DFC**: dichotomy `Tendsto (f ∘ x) atTop atBot`
   or `∇ f (x k) → 0`, global convergence `x k → xBar` under `HasKLPropertyAt f xBar`, and
   R-linear (`q ∈ (0, 1/2]`) or polynomial `O(k ^ (-((1 - q) / (2 * q - 1))))` (`q ∈ (1/2, 1)`)
   rates for `x k`, `∇ f (x k)`, and `f (x k)` under `HasKLExponentAt f xBar M q`.
4. **Non-vacuous benchmark instantiation**: explicit construction of a valid `DFCParams` and
   `DFCRun` on `z ↦ (1 / 2) * ‖z‖ ^ 2` with `forwardFiniteDiff` and `centralFiniteDiff`,
   assuming `∇ f (x k) ≠ 0` along iterates.

## Main declarations

- `DFCParams`, `DFCState`, `DFCRun`, `dfcStepIndex`, `dfcStepIndex_spec`,
  `dfcStepIndex_minimal`, `dfcNextState`, `dfcRun`.
- `angle_condition_of_norm_sub_le`, `DFCRun.inner_g_gradient_pos`: angle condition
  `0 < ⟪g_k, ∇ f (x_k)⟫_ℝ` when `C_g ≤ C_k`.
- `DFCRun.eventually_C_eq`: finite stabilization of `C_k`.
- `DFCRun.tendsto_gradient_zero_or_atBot`: `f (x k) → -∞` or `∇ f (x k) → 0`.
- `DFCRun.tendsto_of_kl`: convergence `x k → xBar` under KL.
- `DFCRun.rates_of_kl_exponent`: linear and polynomial KL convergence rates for `x k`, `∇ f (x k)`,
  and `f (x k)`.
- `halfNormSq_dfcParams_forward`, `halfNormSq_dfcRun_forward`: non-vacuous benchmark instantiation.

## Source correspondence

Read against `main.tex` (lines 400–550):

- Algorithm `\hlabel{GDF}` (lines 404–420): `DFCParams`, `dfcStepIndex`, `dfcNextState`, `dfcRun`,
  `DFCRun`.
- Remark (i) (lines 424–438): `exists_dfcStepIndex`, `dfcStepIndex_spec`, `dfcStepIndex_minimal`.
- Remark (ii) (lines 439–443): `angle_condition_of_norm_sub_le`, `DFCRun.inner_g_gradient_pos`.
- Proposition `\label{claim 1 sec 5}` (lines 462–492): `DFCRun.eventually_C_eq`.
- Theorem `\label{convergence GDF}` (lines 495–550): `DFCRun.tendsto_gradient_zero_or_atBot`,
  `DFCRun.tendsto_of_kl`, `DFCRun.rates_of_kl_exponent`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2311_16850

/-! ### 1. Algorithm DFC parameters, index selection, and trajectory structure -/

section DFCAlgorithm

/-- Parameters and objective specification for Algorithm DFC. -/
structure DFCParams (n : ℕ) where
  /-- Objective function `f : ℝ^n → ℝ`. -/
  f : EuclideanSpace ℝ (Fin n) → ℝ
  /-- Global gradient Lipschitz constant `L > 0`. -/
  L : ℝ
  /-- Proof that `f` belongs to `C^{1,1}_L`. -/
  hf : IsC11With f L
  /-- Gradient approximation oracle `G : ℝ^n × (0, ∞) → ℝ^n`. -/
  G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)
  /-- Proof that `G` is a global gradient approximation of `f`. -/
  hG : IsGlobalGradApprox f G
  /-- Initial iterate `x₀`. -/
  x₀ : EuclideanSpace ℝ (Fin n)
  /-- Initial finite-difference / approximation scale `δ₀ > 0`. -/
  δ₀ : ℝ
  hδ₀ : 0 < δ₀
  /-- Initial curvature estimate `C₀ > 0`. -/
  C₀ : ℝ
  hC₀ : 0 < C₀
  /-- Scale shrinking factor `θ ∈ (0, 1)`. -/
  θ : ℝ
  hθ : θ ∈ Set.Ioo 0 1
  /-- Relative error factor `μ > 2`. -/
  μ : ℝ
  hμ : 2 < μ
  /-- Curvature growth factor `r > 1`. -/
  r : ℝ
  hr : 1 < r
  /-- Stepsize multiplier `κ > 0`. -/
  κ : ℝ
  hκ : 0 < κ

/-- Existence of a nonnegative integer `i` with `μ * C * θ^i * δ < ‖G x (θ^i * δ)‖` whenever
`∇ f x ≠ 0`, `G` is a global gradient approximation of `∇ f`, `δ > 0`, and `θ ∈ (0, 1)`. -/
theorem exists_dfcStepIndex {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1) :
    ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (θ ^ i * δ)‖ := by
  by_contra hnone
  push Not at hnone
  rcases hG with ⟨C_g, hC_g, hbound⟩
  have hθ_pow_tendsto : Filter.Tendsto (fun i : ℕ ↦ θ ^ i) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ.1.le hθ.2
  have hnorm_G_tendsto : Filter.Tendsto (fun i : ℕ ↦ ‖G x (θ ^ i * δ)‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hnone ?_
    simpa [mul_zero, zero_mul] using ((tendsto_const_nhds (x := μ * C)).mul hθ_pow_tendsto).mul
      (tendsto_const_nhds (x := δ))
  have hdiff_tendsto :
      Filter.Tendsto (fun i : ℕ ↦ ‖G x (θ ^ i * δ) - ∇ f x‖) Filter.atTop (𝓝 0) := by
    refine squeeze_zero (g := fun i : ℕ ↦ C_g * (θ ^ i * δ)) (fun _ ↦ norm_nonneg _)
      (fun i ↦ hbound x (θ ^ i * δ) (mul_pos (pow_pos hθ.1 i) hδ)) ?_
    simpa [mul_zero] using (tendsto_const_nhds (x := C_g)).mul (hθ_pow_tendsto.mul
      (tendsto_const_nhds (x := δ)))
  have hgrad_le : ∀ i : ℕ, ‖∇ f x‖ ≤ ‖G x (θ ^ i * δ) - ∇ f x‖ + ‖G x (θ ^ i * δ)‖ := fun i ↦ by
    calc ‖∇ f x‖ = ‖G x (θ ^ i * δ) - (G x (θ ^ i * δ) - ∇ f x)‖ := by simp
      _ ≤ ‖G x (θ ^ i * δ)‖ + ‖G x (θ ^ i * δ) - ∇ f x‖ := norm_sub_le _ _
      _ = ‖G x (θ ^ i * δ) - ∇ f x‖ + ‖G x (θ ^ i * δ)‖ := add_comm _ _
  have hlim_sum : Filter.Tendsto
      (fun i : ℕ ↦ ‖G x (θ ^ i * δ) - ∇ f x‖ + ‖G x (θ ^ i * δ)‖) Filter.atTop (𝓝 0) := by
    simpa only [add_zero] using hdiff_tendsto.add hnorm_G_tendsto
  have hnorm_zero : ‖∇ f x‖ ≤ 0 :=
    ge_of_tendsto hlim_sum (Eventually.of_forall hgrad_le)
  exact hgrad (norm_eq_zero.mp (le_antisymm hnorm_zero (norm_nonneg _)))

/-- Smallest nonnegative integer `i` satisfying `μ * C * θ^i * δ < ‖G x (θ^i * δ)‖`, returning `0`
if no such integer exists (which cannot happen when `∇ f x ≠ 0`). -/
noncomputable def dfcStepIndex {n : ℕ}
    (G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (δ C μ θ : ℝ) : ℕ :=
  let _ := Classical.propDecidable
  if h : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (θ ^ i * δ)‖ then Nat.find h else 0

/-- Specification of `dfcStepIndex`: whenever `∇ f x ≠ 0`, `δ > 0`, and `θ ∈ (0, 1)`,
`i = dfcStepIndex G x δ C μ θ` satisfies `μ * C * θ^i * δ < ‖G x (θ^i * δ)‖`. -/
lemma dfcStepIndex_spec {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1) :
    μ * C * θ ^ (dfcStepIndex G x δ C μ θ) * δ <
      ‖G x (θ ^ (dfcStepIndex G x δ C μ θ) * δ)‖ := by
  classical
  have hex : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (θ ^ i * δ)‖ :=
    exists_dfcStepIndex hG hgrad hδ hθ
  rw [dfcStepIndex]
  split_ifs
  exact Nat.find_spec hex

/-- Minimality of `dfcStepIndex`: whenever `∇ f x ≠ 0`, `δ > 0`, and `θ ∈ (0, 1)`, every
`j < dfcStepIndex G x δ C μ θ` violates the acceptance threshold. -/
lemma dfcStepIndex_minimal {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hG : IsGlobalGradApprox f G) {x : EuclideanSpace ℝ (Fin n)} (hgrad : ∇ f x ≠ 0)
    {δ C μ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Ioo 0 1)
    {j : ℕ} (hj : j < dfcStepIndex G x δ C μ θ) :
    ‖G x (θ ^ j * δ)‖ ≤ μ * C * θ ^ j * δ := by
  classical
  have hex : ∃ i : ℕ, μ * C * θ ^ i * δ < ‖G x (θ ^ i * δ)‖ :=
    exists_dfcStepIndex hG hgrad hδ hθ
  rw [dfcStepIndex] at hj
  split_ifs at hj
  exact not_lt.mp (Nat.find_min hex hj)

/-- Step state of Algorithm DFC at iteration `k`: `(x k, δ k, C k)`. -/
structure DFCState (n : ℕ) where
  /-- Current iterate `x_k`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Current finite-difference scale `δ_k`. -/
  δ : ℝ
  /-- Current curvature estimate `C_k`. -/
  C : ℝ

/-- Constructive next state for Algorithm DFC from state `(x, δ, C)`. -/
noncomputable def dfcNextState {n : ℕ} (p : DFCParams n) (s : DFCState n) : DFCState n :=
  let i := dfcStepIndex p.G s.x s.δ s.C p.μ p.θ
  let δNext := p.θ ^ i * s.δ
  let g := p.G s.x δNext
  let xCand := s.x - (p.κ / s.C) • g
  let suff := p.f xCand ≤ p.f s.x - (p.κ * (p.μ - 2)) / (2 * s.C * p.μ) * ‖g‖ ^ 2
  let _ := Classical.propDecidable
  if suff then ⟨xCand, δNext, s.C⟩ else ⟨s.x, δNext, p.r * s.C⟩

/-- Constructive sequence of states generated by Algorithm DFC. -/
noncomputable def dfcStateSeq {n : ℕ} (p : DFCParams n) : ℕ → DFCState n
  | 0 => ⟨p.x₀, p.δ₀, p.C₀⟩
  | k + 1 => dfcNextState p (dfcStateSeq p k)

/-- Trajectory generated by Algorithm DFC.
Note: `x k`, `δ k`, `Cseq k` correspond to `x^{k+1}`, `δ_{k+1}`, `C_{k+1}` in 1-based indexing
(so `k = 0` is the initial state `x₁, δ₁, C₁`). -/
structure DFCRun {n : ℕ} (p : DFCParams n) where
  /-- Sequence of iterates `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of gradient-approximation scales `δ_k`. -/
  δ : ℕ → ℝ
  /-- Sequence of adaptive curvature estimates `C_k`. -/
  Cseq : ℕ → ℝ
  /-- Sequence of accepted gradient approximations `g_k`. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Sequence of Step-1 acceptance exponents `i_k`. -/
  idx : ℕ → ℕ
  hx₀ : x 0 = p.x₀
  hδ₀ : δ 0 = p.δ₀
  hC₀ : Cseq 0 = p.C₀
  hδ_pos : ∀ k, 0 < δ k
  hC_pos : ∀ k, 0 < Cseq k
  hδ_succ : ∀ k, δ (k + 1) = p.θ ^ (idx k) * δ k
  hg_eq : ∀ k, g k = p.G (x k) (δ (k + 1))
  hidx_spec : ∀ k, ∇ p.f (x k) ≠ 0 → p.μ * Cseq k * δ (k + 1) < ‖g k‖
  hidx_min : ∀ k, ∇ p.f (x k) ≠ 0 → ∀ j < idx k,
    ‖p.G (x k) (p.θ ^ j * δ k)‖ ≤ p.μ * Cseq k * p.θ ^ j * δ k
  hupdate : ∀ k,
    let xCand := x k - (p.κ / Cseq k) • g k
    let rhs := p.f (x k) - (p.κ * (p.μ - 2)) / (2 * Cseq k * p.μ) * ‖g k‖ ^ 2
    (p.f xCand ≤ rhs → x (k + 1) = xCand ∧ Cseq (k + 1) = Cseq k) ∧
    (¬ p.f xCand ≤ rhs → x (k + 1) = x k ∧ Cseq (k + 1) = p.r * Cseq k)

lemma dfcStateSeq_pos {n : ℕ} (p : DFCParams n) (k : ℕ) :
    0 < (dfcStateSeq p k).δ ∧ 0 < (dfcStateSeq p k).C := by
  induction k with
  | zero => exact ⟨p.hδ₀, p.hC₀⟩
  | succ k ih =>
    dsimp [dfcStateSeq, dfcNextState]
    split_ifs
    · exact ⟨mul_pos (pow_pos p.hθ.1 _) ih.1, ih.2⟩
    · exact ⟨mul_pos (pow_pos p.hθ.1 _) ih.1, mul_pos (by linarith [p.hr]) ih.2⟩

/-- Construct the canonical `DFCRun p` directly from `p : DFCParams n`. -/
noncomputable def dfcRun {n : ℕ} (p : DFCParams n) : DFCRun p where
  x k := (dfcStateSeq p k).x
  δ k := (dfcStateSeq p k).δ
  Cseq k := (dfcStateSeq p k).C
  idx k := dfcStepIndex p.G (dfcStateSeq p k).x (dfcStateSeq p k).δ (dfcStateSeq p k).C p.μ p.θ
  g k :=
    let s := dfcStateSeq p k
    p.G s.x (p.θ ^ (dfcStepIndex p.G s.x s.δ s.C p.μ p.θ) * s.δ)
  hx₀ := rfl
  hδ₀ := rfl
  hC₀ := rfl
  hδ_pos k := (dfcStateSeq_pos p k).1
  hC_pos k := (dfcStateSeq_pos p k).2
  hδ_succ k := by
    dsimp [dfcStateSeq, dfcNextState]
    split_ifs <;> rfl
  hg_eq k := by
    dsimp [dfcStateSeq, dfcNextState]
    split_ifs <;> rfl
  hidx_spec k hgrad := by
    have hsp := dfcStepIndex_spec (C := (dfcStateSeq p k).C) (μ := p.μ)
      p.hG hgrad (dfcStateSeq_pos p k).1 p.hθ
    have hδ_eq : (dfcStateSeq p (k + 1)).δ =
        p.θ ^ dfcStepIndex p.G (dfcStateSeq p k).x (dfcStateSeq p k).δ (dfcStateSeq p k).C p.μ p.θ *
          (dfcStateSeq p k).δ := by
      dsimp [dfcStateSeq, dfcNextState]; split_ifs <;> rfl
    dsimp only
    rw [hδ_eq]
    calc p.μ * (dfcStateSeq p k).C *
          (p.θ ^ dfcStepIndex p.G (dfcStateSeq p k).x (dfcStateSeq p k).δ
              (dfcStateSeq p k).C p.μ p.θ * (dfcStateSeq p k).δ)
        = p.μ * (dfcStateSeq p k).C *
          p.θ ^ dfcStepIndex p.G (dfcStateSeq p k).x (dfcStateSeq p k).δ
              (dfcStateSeq p k).C p.μ p.θ * (dfcStateSeq p k).δ := by ring
      _ < _ := hsp
  hidx_min k hgrad j hj := by
    exact dfcStepIndex_minimal p.hG hgrad (dfcStateSeq_pos p k).1 p.hθ hj
  hupdate k := by
    dsimp [dfcStateSeq, dfcNextState]
    split_ifs with h
    · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun hnot ↦ absurd h hnot⟩
    · exact ⟨fun hle ↦ absurd hle h, fun _ ↦ ⟨rfl, rfl⟩⟩

/-- **Angle condition**: if `μ > 2`, `g ≠ 0`, and `‖g - grad‖ ≤ μ⁻¹ * ‖g‖`, then
`0 < ⟪g, grad⟫_ℝ`. -/
theorem angle_condition_of_norm_sub_le {n : ℕ} {g grad : EuclideanSpace ℝ (Fin n)} {μ : ℝ}
    (hμ : 2 < μ) (hg : g ≠ 0) (herr : ‖g - grad‖ ≤ μ⁻¹ * ‖g‖) : 0 < ⟪g, grad⟫_ℝ := by
  have hinv_lt : μ⁻¹ < 1 := inv_lt_one_iff₀.mpr (.inr (by linarith))
  have hsplit : ⟪g, grad⟫_ℝ = ‖g‖ ^ 2 - ⟪g, g - grad⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
  have hcs : ⟪g, g - grad⟫_ℝ ≤ μ⁻¹ * ‖g‖ ^ 2 := by
    calc ⟪g, g - grad⟫_ℝ ≤ ‖g‖ * ‖g - grad‖ := real_inner_le_norm g (g - grad)
      _ ≤ ‖g‖ * (μ⁻¹ * ‖g‖) := mul_le_mul_of_nonneg_left herr (norm_nonneg g)
      _ = μ⁻¹ * ‖g‖ ^ 2 := by ring
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  have hpos : 0 < (1 - μ⁻¹) * ‖g‖ ^ 2 := mul_pos (sub_pos.mpr hinv_lt) hg_pos
  linarith

/-- **DFC angle condition**: along `run : DFCRun p`, if `∇ p.f (run.x k) ≠ 0`,
`C_g ≤ run.Cseq k`, and
`‖p.G (run.x k) (run.δ (k + 1)) - ∇ p.f (run.x k)‖ ≤ C_g * run.δ (k + 1)`, then
`0 < ⟪run.g k, ∇ p.f (run.x k)⟫_ℝ`. -/
theorem DFCRun.inner_g_gradient_pos {n : ℕ} {p : DFCParams n} (run : DFCRun p) {k : ℕ}
    {C_g : ℝ} (hgrad : ∇ p.f (run.x k) ≠ 0) (hCg : C_g ≤ run.Cseq k)
    (hbound : ‖p.G (run.x k) (run.δ (k + 1)) - ∇ p.f (run.x k)‖ ≤ C_g * run.δ (k + 1)) :
    0 < ⟪run.g k, ∇ p.f (run.x k)⟫_ℝ := by
  have hspec := run.hidx_spec k hgrad
  have hμ_pos : 0 < p.μ := by linarith [p.hμ]
  have hnorm_pos : 0 < ‖run.g k‖ :=
    (mul_pos (mul_pos hμ_pos (run.hC_pos k)) (run.hδ_pos (k + 1))).trans hspec
  have hg_ne : run.g k ≠ 0 := norm_pos_iff.mp hnorm_pos
  have herr : ‖run.g k - ∇ p.f (run.x k)‖ ≤ p.μ⁻¹ * ‖run.g k‖ := by
    calc ‖run.g k - ∇ p.f (run.x k)‖
        = ‖p.G (run.x k) (run.δ (k + 1)) - ∇ p.f (run.x k)‖ := by rw [run.hg_eq k]
      _ ≤ C_g * run.δ (k + 1) := hbound
      _ ≤ run.Cseq k * run.δ (k + 1) :=
          mul_le_mul_of_nonneg_right hCg (run.hδ_pos (k + 1)).le
      _ ≤ p.μ⁻¹ * ‖run.g k‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hμ_pos, mul_comm]
          linarith [hspec]
  exact angle_condition_of_norm_sub_le p.hμ hg_ne herr

end DFCAlgorithm

/-! ### 2. Finite termination of `C_k` updates and global convergence of DFC -/

section DFCConvergence

/-- Monotonicity of `Cseq k` in `DFCRun`. -/
lemma DFCRun.C_mono {n : ℕ} {p : DFCParams n} (run : DFCRun p) (k : ℕ) :
    run.Cseq k ≤ run.Cseq (k + 1) := by
  by_cases h :
      p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
        p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
  · rw [(run.hupdate k).1 h |>.2]
  · rw [(run.hupdate k).2 h |>.2]
    have hCpos := run.hC_pos k
    nlinarith [p.hr]

/-- **Finite termination of the `C_k` updates**: if `∇ f (x k) ≠ 0`
for all `k`, then there exists `N` such that `Cseq k = Cseq N` for all `k ≥ N`. -/
theorem DFCRun.eventually_C_eq {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) :
    ∃ N : ℕ, ∀ k ≥ N, run.Cseq k = run.Cseq N := by
  classical
  rcases p.hG with ⟨C_g, hC_g, hbound⟩
  by_contra hnot
  push Not at hnot
  have hstep_inf : ∀ M : ℕ, ∃ k ≥ M, run.Cseq (k + 1) = p.r * run.Cseq k := by
    intro M
    by_contra hall
    push Not at hall
    have hconst : ∀ k ≥ M, run.Cseq k = run.Cseq M := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction m with
      | zero => simp
      | succ m ih =>
        by_cases hs :
            p.f (run.x (M + m) - (p.κ / run.Cseq (M + m)) • run.g (M + m)) ≤
              p.f (run.x (M + m)) -
                (p.κ * (p.μ - 2)) / (2 * run.Cseq (M + m) * p.μ) * ‖run.g (M + m)‖ ^ 2
        · rw [← Nat.add_assoc, (run.hupdate (M + m)).1 hs |>.2, ih (Nat.le_add_right M m)]
        · exact absurd ((run.hupdate (M + m)).2 hs |>.2) (hall (M + m) (Nat.le_add_right M m))
    obtain ⟨k, hk, hne⟩ := hnot M
    exact hne (hconst k hk)
  have hC_unbounded : ∀ B : ℝ, ∃ K : ℕ, B < run.Cseq K ∧
      run.Cseq (K + 1) = p.r * run.Cseq K := by
    intro B
    have hr_gt1 : 1 < p.r := p.hr
    have htend : Filter.Tendsto (fun m : ℕ ↦ p.C₀ * p.r ^ m) Filter.atTop Filter.atTop := by
      have hpow : Filter.Tendsto (fun m : ℕ ↦ p.r ^ m) Filter.atTop Filter.atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hr_gt1
      exact Filter.Tendsto.const_mul_atTop p.hC₀ hpow
    obtain ⟨m, hm⟩ := eventually_atTop.mp ((Filter.tendsto_atTop.mp htend) (max (B + 1) 1))
    have hcount : ∀ t : ℕ, ∃ k : ℕ, p.C₀ * p.r ^ t ≤ run.Cseq k := by
      intro t
      induction t with
      | zero => exact ⟨0, by rw [pow_zero, mul_one, run.hC₀]⟩
      | succ t ih =>
        obtain ⟨k₀, hk₀⟩ := ih
        obtain ⟨k, hk_ge, hmul⟩ := hstep_inf k₀
        refine ⟨k + 1, ?_⟩
        have hle : run.Cseq k₀ ≤ run.Cseq k := by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk_ge
          clear hmul hk₀ hm hnot hstep_inf
          induction d with
          | zero => simp
          | succ d ihd =>
            exact (ihd (Nat.le_add_right k₀ d)).trans
              (by rw [← Nat.add_assoc]; exact run.C_mono (k₀ + d))
        calc p.C₀ * p.r ^ (t + 1) = p.r * (p.C₀ * p.r ^ t) := by rw [pow_succ]; ring
          _ ≤ p.r * run.Cseq k₀ := mul_le_mul_of_nonneg_left hk₀ (by linarith)
          _ ≤ p.r * run.Cseq k := mul_le_mul_of_nonneg_left hle (by linarith)
          _ = run.Cseq (k + 1) := hmul.symm
    obtain ⟨k₁, hk₁⟩ := hcount m
    have hB_lt1 : B < run.Cseq k₁ := by
      have h1 : B + 1 ≤ max (B + 1) 1 := le_max_left _ _
      linarith [hm m le_rfl]
    obtain ⟨K, hK_ge, hK_eq⟩ := hstep_inf k₁
    have hK_le : run.Cseq k₁ ≤ run.Cseq K := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK_ge
      clear hK_eq hB_lt1 hk₁ hm hnot hstep_inf hcount
      induction d with
      | zero => simp
      | succ d ihd =>
        exact (ihd (Nat.le_add_right k₁ d)).trans
          (by rw [← Nat.add_assoc]; exact run.C_mono (k₁ + d))
    exact ⟨K, hB_lt1.trans_le hK_le, hK_eq⟩
  obtain ⟨K, hK_gt, hK_eq⟩ := hC_unbounded (max C_g (p.L * p.κ))
  have hK_C : C_g < run.Cseq K := (le_max_left _ _).trans_lt hK_gt
  have hK_LK : p.L * p.κ < run.Cseq K := (le_max_right _ _).trans_lt hK_gt
  have hCK_pos : 0 < run.Cseq K := run.hC_pos K
  have hμ_pos : 0 < p.μ := by linarith [p.hμ]
  have hnot_suff :
      ¬ (p.f (run.x K - (p.κ / run.Cseq K) • run.g K) ≤
        p.f (run.x K) - (p.κ * (p.μ - 2)) / (2 * run.Cseq K * p.μ) * ‖run.g K‖ ^ 2) := by
    intro hs
    have heq := (run.hupdate K).1 hs |>.2
    rw [heq] at hK_eq
    have hne : run.Cseq K ≠ p.r * run.Cseq K := by nlinarith [p.hr, hCK_pos]
    exact hne hK_eq
  have hspec := run.hidx_spec K (hgrad K)
  have herr : ‖run.g K - ∇ p.f (run.x K)‖ ≤ p.μ⁻¹ * ‖run.g K‖ := by
    calc ‖run.g K - ∇ p.f (run.x K)‖
        = ‖p.G (run.x K) (run.δ (K + 1)) - ∇ p.f (run.x K)‖ := by rw [run.hg_eq K]
      _ ≤ C_g * run.δ (K + 1) := hbound (run.x K) (run.δ (K + 1)) (run.hδ_pos (K + 1))
      _ ≤ run.Cseq K * run.δ (K + 1) := mul_le_mul_of_nonneg_right hK_C.le (run.hδ_pos _).le
      _ ≤ p.μ⁻¹ * ‖run.g K‖ := by
          rw [inv_mul_eq_div, le_div_iff₀ hμ_pos, mul_comm]
          linarith [hspec]
  have hinner : (1 - p.μ⁻¹) * ‖run.g K‖ ^ 2 ≤ ⟪∇ p.f (run.x K), run.g K⟫_ℝ := by
    have hsplit : ⟪∇ p.f (run.x K), run.g K⟫_ℝ =
        ⟪∇ p.f (run.x K) - run.g K, run.g K⟫_ℝ + ‖run.g K‖ ^ 2 := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    have hcs : - (‖run.g K - ∇ p.f (run.x K)‖ * ‖run.g K‖) ≤
        ⟪∇ p.f (run.x K) - run.g K, run.g K⟫_ℝ := by
      have h := abs_real_inner_le_norm (∇ p.f (run.x K) - run.g K) (run.g K)
      rw [norm_sub_rev] at h
      linarith [(abs_le.mp h).1]
    have hmul : ‖run.g K - ∇ p.f (run.x K)‖ * ‖run.g K‖ ≤ p.μ⁻¹ * ‖run.g K‖ ^ 2 := by
      calc ‖run.g K - ∇ p.f (run.x K)‖ * ‖run.g K‖
          ≤ (p.μ⁻¹ * ‖run.g K‖) * ‖run.g K‖ := mul_le_mul_of_nonneg_right herr (norm_nonneg _)
        _ = p.μ⁻¹ * ‖run.g K‖ ^ 2 := by ring
    linarith
  have hquad := p.hf.sub_le_inner_gradient_add_half_mul_norm_sq (run.x K)
    (run.x K - (p.κ / run.Cseq K) • run.g K)
  have hdiff_x : (run.x K - (p.κ / run.Cseq K) • run.g K) - run.x K =
      (-(p.κ / run.Cseq K)) • run.g K := by
    rw [neg_smul]; abel
  rw [hdiff_x, inner_smul_right, norm_smul, norm_neg,
    Real.norm_of_nonneg (div_nonneg p.hκ.le hCK_pos.le)] at hquad
  have hLK_bound : p.L * (p.κ / run.Cseq K) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hCK_pos]; exact hK_LK.le
  have hsuff : p.f (run.x K - (p.κ / run.Cseq K) • run.g K) ≤
      p.f (run.x K) - (p.κ * (p.μ - 2)) / (2 * run.Cseq K * p.μ) * ‖run.g K‖ ^ 2 := by
    have h1 : -(p.κ / run.Cseq K) * ⟪∇ p.f (run.x K), run.g K⟫_ℝ ≤
        -(p.κ / run.Cseq K) * ((1 - p.μ⁻¹) * ‖run.g K‖ ^ 2) := by
      have hnonneg : 0 ≤ p.κ / run.Cseq K := div_nonneg p.hκ.le hCK_pos.le
      nlinarith
    have h2 : p.L / 2 * (p.κ / run.Cseq K * ‖run.g K‖) ^ 2 ≤
        p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2 := by
      have hnn : 0 ≤ p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2 :=
        mul_nonneg (div_nonneg p.hκ.le (mul_pos two_pos hCK_pos).le) (sq_nonneg _)
      calc p.L / 2 * (p.κ / run.Cseq K * ‖run.g K‖) ^ 2
          = (p.L * (p.κ / run.Cseq K)) * (p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2) := by ring
        _ ≤ 1 * (p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hLK_bound hnn
        _ = p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2 := one_mul _
    have halg : -(p.κ / run.Cseq K) * ((1 - p.μ⁻¹) * ‖run.g K‖ ^ 2) +
        p.κ / (2 * run.Cseq K) * ‖run.g K‖ ^ 2 =
        -((p.κ * (p.μ - 2)) / (2 * run.Cseq K * p.μ) * ‖run.g K‖ ^ 2) := by
      field_simp [hCK_pos.ne', hμ_pos.ne']
      ring
    linarith
  exact hnot_suff hsuff

/-- **DFC Global Convergence Theorem, part (i)**:
assuming `∇ f (x k) ≠ 0` for all `k`, either `f (x k) → -∞` or `∇ f (x k) → 0`. -/
theorem DFCRun.tendsto_gradient_zero_or_atBot {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) :
    Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop Filter.atBot ∨
      Filter.Tendsto (fun k ↦ ∇ p.f (run.x k)) Filter.atTop (𝓝 0) := by
  by_cases hbot : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop Filter.atBot
  · exact Or.inl hbot
  · right
    rcases p.hG with ⟨C_g, hC_g, hbound⟩
    obtain ⟨N, hN⟩ := run.eventually_C_eq hgrad
    let σ : ℝ := (p.κ * (p.μ - 2)) / (2 * run.Cseq N * p.μ)
    have hCN_pos : 0 < run.Cseq N := run.hC_pos N
    have hμ_pos : 0 < p.μ := by linarith [p.hμ]
    have hσ_pos : 0 < σ := by
      dsimp [σ]
      exact div_pos (mul_pos p.hκ (by linarith [p.hμ])) (mul_pos (mul_pos two_pos hCN_pos) hμ_pos)
    have hstep_dec : ∀ k ≥ N,
        run.x (k + 1) = run.x k - (p.κ / run.Cseq N) • run.g k ∧
        σ * ‖run.g k‖ ^ 2 ≤ p.f (run.x k) - p.f (run.x (k + 1)) := by
      intro k hk
      have hCk : run.Cseq k = run.Cseq N := hN k hk
      have hCk1 : run.Cseq (k + 1) = run.Cseq N := hN (k + 1) (by omega)
      by_cases hs :
          p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
            p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
      · have hu := (run.hupdate k).1 hs
        rw [hu.1, hCk]
        refine ⟨rfl, ?_⟩
        dsimp [σ]
        rw [← hCk]
        linarith
      · exfalso
        have hu := (run.hupdate k).2 hs |>.2
        rw [hCk, hCk1] at hu
        nlinarith [p.hr, hCN_pos]
    have hanti_tail : ∀ j k : ℕ, N ≤ j → j ≤ k → p.f (run.x k) ≤ p.f (run.x j) := by
      intro j k hj hjk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hjk
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep := (hstep_dec (j + m) (hj.trans (Nat.le_add_right j m))).2
        have h0 : 0 ≤ σ * ‖run.g (j + m)‖ ^ 2 := mul_nonneg hσ_pos.le (sq_nonneg _)
        calc p.f (run.x (j + (m + 1))) = p.f (run.x (j + m + 1)) := by rw [Nat.add_assoc]
          _ ≤ p.f (run.x (j + m)) := by linarith
          _ ≤ p.f (run.x j) := ih (Nat.le_add_right j m)
    have hbdd_below : ∃ B : ℝ, ∀ k ≥ N, B ≤ p.f (run.x k) := by
      by_contra hnot_bdd
      push Not at hnot_bdd
      apply hbot
      rw [Filter.tendsto_atTop_atBot]
      intro b
      obtain ⟨k₀, hk₀_ge, hk₀_lt⟩ := hnot_bdd b
      refine ⟨k₀, fun k hk ↦ (hanti_tail k₀ k hk₀_ge hk).trans hk₀_lt.le⟩
    obtain ⟨B, hB⟩ := hbdd_below
    have hg_sq_sum : Summable (fun k : ℕ ↦ ‖run.g (k + N)‖ ^ 2) := by
      refine summable_of_sum_range_le (c := (p.f (run.x N) - B) / σ)
        (fun _ ↦ sq_nonneg _) fun m ↦ ?_
      have htele : ∑ j ∈ Finset.range m, σ * ‖run.g (j + N)‖ ^ 2 ≤
          p.f (run.x N) - p.f (run.x (m + N)) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ]
          have hstep := (hstep_dec (m + N) (Nat.le_add_left N m)).2
          have h1 : p.f (run.x (m + 1 + N)) ≤ p.f (run.x (m + N)) - σ * ‖run.g (m + N)‖ ^ 2 := by
            have heq : m + 1 + N = m + N + 1 := by omega
            rw [heq]; linarith
          linarith
      have hsum_le : σ * ∑ j ∈ Finset.range m, ‖run.g (j + N)‖ ^ 2 ≤ p.f (run.x N) - B := by
        rw [Finset.mul_sum]
        exact htele.trans (sub_le_sub_left (hB (m + N) (Nat.le_add_left N m)) _)
      rwa [le_div_iff₀ hσ_pos, mul_comm]
    have hg_tendsto : Filter.Tendsto run.g Filter.atTop (𝓝 0) := by
      have hsq_lim : Filter.Tendsto (fun k ↦ ‖run.g (k + N)‖ ^ 2) Filter.atTop (𝓝 0) :=
        hg_sq_sum.tendsto_atTop_zero
      have hnorm_lim : Filter.Tendsto (fun k ↦ ‖run.g (k + N)‖) Filter.atTop (𝓝 0) := by
        have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
        have hfun : ((fun t : ℝ ↦ Real.sqrt t) ∘ fun k ↦ ‖run.g (k + N)‖ ^ 2) =
            (fun k ↦ ‖run.g (k + N)‖) := by
          ext k; simp [Real.sqrt_sq (norm_nonneg _)]
        simpa only [hfun, Real.sqrt_zero] using hsqrt
      have hshift : Filter.Tendsto (fun k ↦ ‖run.g k‖) Filter.atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat N).mp (by simpa [Nat.add_comm] using hnorm_lim)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hshift
    have hδ_tendsto : Filter.Tendsto (fun k ↦ run.δ (k + 1)) Filter.atTop (𝓝 0) := by
      have hbound_ev : ∀ᶠ k in Filter.atTop,
          run.δ (k + 1) ≤ (p.μ * run.Cseq N)⁻¹ * ‖run.g k‖ := by
        filter_upwards [eventually_ge_atTop N] with k hk
        have hspec := run.hidx_spec k (hgrad k)
        rw [hN k hk] at hspec
        have hpos_den : 0 < p.μ * run.Cseq N := mul_pos hμ_pos hCN_pos
        rw [inv_mul_eq_div, le_div_iff₀ hpos_den, mul_comm]
        exact hspec.le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
        (Eventually.of_forall fun k ↦ (run.hδ_pos (k + 1)).le) hbound_ev
      simpa [mul_zero] using (tendsto_const_nhds (x := (p.μ * run.Cseq N)⁻¹)).mul
        (tendsto_zero_iff_norm_tendsto_zero.mp hg_tendsto)
    have herr_lim : Filter.Tendsto (fun k ↦ ‖run.g k - ∇ p.f (run.x k)‖)
        Filter.atTop (𝓝 0) := by
      refine squeeze_zero (g := fun k ↦ C_g * run.δ (k + 1)) (fun _ ↦ norm_nonneg _)
        (fun k ↦ ?_) ?_
      · rw [run.hg_eq k]
        exact hbound (run.x k) (run.δ (k + 1)) (run.hδ_pos (k + 1))
      · simpa [mul_zero] using (tendsto_const_nhds (x := C_g)).mul hδ_tendsto
    have hnorm_grad_le : ∀ k : ℕ, ‖∇ p.f (run.x k)‖ ≤
        ‖run.g k - ∇ p.f (run.x k)‖ + ‖run.g k‖ := fun k ↦ by
      calc ‖∇ p.f (run.x k)‖ = ‖run.g k - (run.g k - ∇ p.f (run.x k))‖ := by simp
        _ ≤ ‖run.g k‖ + ‖run.g k - ∇ p.f (run.x k)‖ := norm_sub_le _ _
        _ = ‖run.g k - ∇ p.f (run.x k)‖ + ‖run.g k‖ := add_comm _ _
    have hgrad_norm_lim : Filter.Tendsto (fun k ↦ ‖∇ p.f (run.x k)‖) Filter.atTop (𝓝 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_grad_le ?_
      simpa only [add_zero] using herr_lim.add (tendsto_zero_iff_norm_tendsto_zero.mp hg_tendsto)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hgrad_norm_lim

private lemma dfcRun_linesearch_data {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) :
    ∃ N : ℕ,
      let C_N := run.Cseq N
      let τ : ℕ → ℝ := fun k ↦ if k < N then 0 else p.κ / C_N
      let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
      let α : ℝ := 1 + (Classical.choose p.hG) / (p.μ * C_N)
      let β : ℝ := (p.μ - 2) / (2 * p.μ)
      0 < α ∧ 0 < β ∧ 0 < C_N ∧
      (∀ k, 0 ≤ τ k) ∧
      (∀ k ≥ N, run.x (k + 1) = run.x k + τ k • d k) ∧
      (∀ k ≥ N, β * τ k * ‖d k‖ ^ 2 ≤ p.f (run.x k) - p.f (run.x (k + 1))) ∧
      (∀ k ≥ N, ‖∇ p.f (run.x k)‖ ≤ α * ‖d k‖) ∧
      (∀ k ≥ N, p.κ / C_N ≤ τ k) ∧
      (∀ k ≥ N, run.x (k + 1) ≠ run.x k) := by
  classical
  let C_g := Classical.choose p.hG
  have hCg_spec : 0 < C_g ∧ ∀ x, ∀ δ > 0, ‖p.G x δ - ∇ p.f x‖ ≤ C_g * δ :=
    Classical.choose_spec p.hG
  obtain ⟨N, hN⟩ := run.eventually_C_eq hgrad
  refine ⟨N, ?_⟩
  have hCN_pos : 0 < run.Cseq N := run.hC_pos N
  have hμ_pos : 0 < p.μ := by linarith [p.hμ]
  have hμ2_pos : 0 < p.μ - 2 := by linarith [p.hμ]
  have hα_pos : 0 < 1 + C_g / (p.μ * run.Cseq N) :=
    add_pos zero_lt_one (div_pos hCg_spec.1 (mul_pos hμ_pos hCN_pos))
  have hβ_pos : 0 < (p.μ - 2) / (2 * p.μ) := div_pos hμ2_pos (mul_pos two_pos hμ_pos)
  refine ⟨hα_pos, hβ_pos, hCN_pos, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    · exact le_rfl
    · exact div_nonneg p.hκ.le hCN_pos.le
  · intro k hk
    have hnot : ¬ (k < N) := not_lt.mpr hk
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    have hCk : run.Cseq k = run.Cseq N := hN k hk
    have hCk1 : run.Cseq (k + 1) = run.Cseq N := hN (k + 1) (by omega)
    by_cases hs :
        p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
          p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
    · rw [(run.hupdate k).1 hs |>.1, hCk, smul_neg, sub_eq_add_neg]
    · exfalso
      have hbad := (run.hupdate k).2 hs |>.2
      rw [hCk, hCk1] at hbad
      nlinarith [p.hr, hCN_pos]
  · intro k hk
    have hnot : ¬ (k < N) := not_lt.mpr hk
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), norm_neg]
    have hCk : run.Cseq k = run.Cseq N := hN k hk
    have hCk1 : run.Cseq (k + 1) = run.Cseq N := hN (k + 1) (by omega)
    by_cases hs :
        p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
          p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
    · have hx := (run.hupdate k).1 hs |>.1
      have hsub : p.κ * (p.μ - 2) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2 ≤
          p.f (run.x k) - p.f (run.x (k + 1)) := by
        rw [hx]; linarith
      have halg : (p.μ - 2) / (2 * p.μ) * (p.κ / run.Cseq N) * ‖run.g k‖ ^ 2 =
          p.κ * (p.μ - 2) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2 := by
        rw [hCk]; ring
      linarith
    · exfalso
      have hbad := (run.hupdate k).2 hs |>.2
      rw [hCk, hCk1] at hbad
      nlinarith [p.hr, hCN_pos]
  · intro k hk
    dsimp only
    rw [norm_neg]
    have hspec := run.hidx_spec k (hgrad k)
    rw [hN k hk] at hspec
    have herr : ‖run.g k - ∇ p.f (run.x k)‖ ≤ C_g * run.δ (k + 1) := by
      rw [run.hg_eq k]
      exact hCg_spec.2 (run.x k) (run.δ (k + 1)) (run.hδ_pos (k + 1))
    have hδ_le : run.δ (k + 1) ≤ ‖run.g k‖ / (p.μ * run.Cseq N) := by
      rw [le_div_iff₀ (mul_pos hμ_pos hCN_pos), mul_comm]
      exact hspec.le
    calc ‖∇ p.f (run.x k)‖ = ‖run.g k - (run.g k - ∇ p.f (run.x k))‖ := by simp
      _ ≤ ‖run.g k‖ + ‖run.g k - ∇ p.f (run.x k)‖ := norm_sub_le _ _
      _ ≤ ‖run.g k‖ + C_g * run.δ (k + 1) := add_le_add le_rfl herr
      _ ≤ ‖run.g k‖ + C_g * (‖run.g k‖ / (p.μ * run.Cseq N)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hδ_le hCg_spec.1.le)
      _ = (1 + C_g / (p.μ * run.Cseq N)) * ‖run.g k‖ := by ring
  · intro k hk
    dsimp only
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hk))]
  · intro k hk heq
    have hstep : run.x (k + 1) = run.x k + (p.κ / run.Cseq N) • (-run.g k) := by
      have hCk : run.Cseq k = run.Cseq N := hN k hk
      have hCk1 : run.Cseq (k + 1) = run.Cseq N := hN (k + 1) (by omega)
      by_cases hs :
          p.f (run.x k - (p.κ / run.Cseq k) • run.g k) ≤
            p.f (run.x k) - (p.κ * (p.μ - 2)) / (2 * run.Cseq k * p.μ) * ‖run.g k‖ ^ 2
      · rw [(run.hupdate k).1 hs |>.1, hCk, smul_neg, sub_eq_add_neg]
      · exfalso
        have hbad := (run.hupdate k).2 hs |>.2
        rw [hCk, hCk1] at hbad
        nlinarith [p.hr, hCN_pos]
    rw [hstep, add_eq_left, smul_eq_zero] at heq
    rcases heq with hτ0 | hg0
    · exact absurd hτ0 (div_pos p.hκ hCN_pos).ne'
    · have hg_zero : run.g k = 0 := neg_eq_zero.mp hg0
      have hspec := run.hidx_spec k (hgrad k)
      rw [hg_zero, norm_zero] at hspec
      have hpos : 0 < p.μ * run.Cseq k * run.δ (k + 1) :=
        mul_pos (mul_pos hμ_pos (run.hC_pos k)) (run.hδ_pos (k + 1))
      linarith

/-- **DFC Global Convergence Theorem, part (ii)**:
assuming `∇ f (x k) ≠ 0` for all `k` and `xBar` is a cluster point of `x` at which `f` satisfies
the KL property (`HasKLPropertyAt f xBar`), the sequence `x k` converges to `xBar`. -/
theorem DFCRun.tendsto_of_kl {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) {xBar : EuclideanSpace ℝ (Fin n)}
    (hacc : MapClusterPt xBar Filter.atTop run.x) (hKL : HasKLPropertyAt p.f xBar) :
    Filter.Tendsto run.x Filter.atTop (𝓝 xBar) := by
  obtain ⟨N, hα, hβ, hCN, hτ_nn, hstep, hdec, hgrad_b, hτ_low, _⟩ :=
    dfcRun_linesearch_data run hgrad
  let C_N := run.Cseq N
  let τ : ℕ → ℝ := fun k ↦ if k < N then 0 else p.κ / C_N
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
  let α : ℝ := 1 + (Classical.choose p.hG) / (p.μ * C_N)
  let β : ℝ := (p.μ - 2) / (2 * p.μ)
  let xTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ run.x (m + N)
  let τTail : ℕ → ℝ := fun m ↦ τ (m + N)
  let dTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ d (m + N)
  have hstep_tail : ∀ m, xTail (m + 1) = xTail m + τTail m • dTail m := fun m ↦ by
    simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
      hstep (m + N) (Nat.le_add_left N m)
  have hdec_tail : ∀ᶠ m in Filter.atTop,
      β * τTail m * ‖dTail m‖ ^ 2 ≤ p.f (xTail m) - p.f (xTail (m + 1)) :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
        hdec (m + N) (Nat.le_add_left N m)
  have hgrad_tail : ∀ᶠ m in Filter.atTop, ‖∇ p.f (xTail m)‖ ≤ α * ‖dTail m‖ :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, dTail] using hgrad_b (m + N) (Nat.le_add_left N m)
  have hτ_tail_low : ∃ τBar > 0, ∀ᶠ m in Filter.atTop, τBar ≤ τTail m :=
    ⟨p.κ / C_N, div_pos p.hκ hCN, Filter.Eventually.of_forall fun m ↦
      hτ_low (m + N) (Nat.le_add_left N m)⟩
  have hdesc := descent_conditions_of_linesearch hα hβ (fun m ↦ hτ_nn (m + N)) hstep_tail
    hdec_tail hgrad_tail hτ_tail_low
  have hacc_tail : MapClusterPt xBar Filter.atTop xTail := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hfreq : ∃ᶠ k in Filter.atTop, run.x k ∈ s := hacc.frequently hs
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro M
    obtain ⟨k, hk_ge, hk_mem⟩ := hfreq (M + N)
    refine ⟨k - N, by omega, ?_⟩
    simpa [xTail, Nat.sub_add_cancel (by omega : N ≤ k)] using hk_mem
  have hlim_tail : Filter.Tendsto xTail Filter.atTop (𝓝 xBar) :=
    tendsto_of_kl_descent p.hf.1 (div_pos hβ hα) hdesc.1 hdesc.2 hacc_tail hKL
  exact (tendsto_add_atTop_iff_nat N).mp hlim_tail

/-- **DFC Global Convergence Theorem, part (iii)**:
assuming `∇ f (x k) ≠ 0` for all `k` and `xBar` is a cluster point of `x` at which `f` satisfies
the KL property with exponent `q ∈ (0, 1)` (`HasKLExponentAt f xBar M q`), the iterates `x k`,
gradients `∇ f (x k)`, and function values `f (x k)` achieve R-linear convergence when
`q ∈ (0, 1/2]` and polynomial rates `O(k ^ (-((1 - q) / (2 * q - 1))))` /
`O(k ^ (-((2 - 2 * q) / (2 * q - 1))))` when `q ∈ (1/2, 1)`. -/
theorem DFCRun.rates_of_kl_exponent {n : ℕ} {p : DFCParams n} (run : DFCRun p)
    (hgrad : ∀ k, ∇ p.f (run.x k) ≠ 0) {xBar : EuclideanSpace ℝ (Fin n)} {M q : ℝ}
    (hacc : MapClusterPt xBar Filter.atTop run.x) (hKL : HasKLExponentAt p.f xBar M q) :
    Filter.Tendsto run.x Filter.atTop (𝓝 xBar) ∧
      (q ∈ Set.Ioc 0 (1 / 2) →
        Optimization.ConvergesRLinearlyTo run.x xBar ∧
        Optimization.ConvergesRLinearlyTo (fun k ↦ ∇ p.f (run.x k)) 0 ∧
        Optimization.ConvergesRLinearlyTo (fun k ↦ p.f (run.x k)) (p.f xBar)) ∧
      (q ∈ Set.Ioo (1 / 2) 1 →
        (fun k : ℕ ↦ ‖run.x k - xBar‖) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
        (fun k : ℕ ↦ ‖∇ p.f (run.x k)‖) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) ∧
        (fun k : ℕ ↦ p.f (run.x k) - p.f xBar) =O[Filter.atTop]
          (fun k : ℕ ↦ (k : ℝ) ^ (-((2 - 2 * q) / (2 * q - 1))))) := by
  obtain ⟨N, hα, hβ, hCN, hτ_nn, hstep, hdec, hgrad_b, hτ_low, hne⟩ :=
    dfcRun_linesearch_data run hgrad
  let C_N := run.Cseq N
  let τ : ℕ → ℝ := fun k ↦ if k < N then 0 else p.κ / C_N
  let d : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ -run.g k
  let α : ℝ := 1 + (Classical.choose p.hG) / (p.μ * C_N)
  let β : ℝ := (p.μ - 2) / (2 * p.μ)
  let xTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ run.x (m + N)
  let τTail : ℕ → ℝ := fun m ↦ τ (m + N)
  let dTail : ℕ → EuclideanSpace ℝ (Fin n) := fun m ↦ d (m + N)
  have hstep_tail : ∀ m, xTail (m + 1) = xTail m + τTail m • dTail m := fun m ↦ by
    simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
      hstep (m + N) (Nat.le_add_left N m)
  have hne_tail : ∀ᶠ m in Filter.atTop, xTail (m + 1) ≠ xTail m :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, Nat.add_assoc, Nat.add_comm 1 N] using hne (m + N) (Nat.le_add_left N m)
  have hdec_tail : ∀ᶠ m in Filter.atTop,
      β * τTail m * ‖dTail m‖ ^ 2 ≤ p.f (xTail m) - p.f (xTail (m + 1)) :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, τTail, dTail, Nat.add_assoc, Nat.add_comm 1 N] using
        hdec (m + N) (Nat.le_add_left N m)
  have hgrad_tail : ∀ᶠ m in Filter.atTop, ‖∇ p.f (xTail m)‖ ≤ α * ‖dTail m‖ :=
    Filter.Eventually.of_forall fun m ↦ by
      simpa only [xTail, dTail] using hgrad_b (m + N) (Nat.le_add_left N m)
  have hτ_tail_low : ∃ τBar > 0, ∀ᶠ m in Filter.atTop, τBar ≤ τTail m :=
    ⟨p.κ / C_N, div_pos p.hκ hCN, Filter.Eventually.of_forall fun m ↦
      hτ_low (m + N) (Nat.le_add_left N m)⟩
  have hacc_tail : MapClusterPt xBar Filter.atTop xTail := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    have hfreq : ∃ᶠ k in Filter.atTop, run.x k ∈ s := hacc.frequently hs
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro m₀
    obtain ⟨k, hk_ge, hk_mem⟩ := hfreq (m₀ + N)
    refine ⟨k - N, by omega, ?_⟩
    simpa [xTail, Nat.sub_add_cancel (by omega : N ≤ k)] using hk_mem
  have hrate_tail := convergence_rate_of_kl_exponent p.hf.1 (fun m ↦ hτ_nn (m + N))
    hstep_tail hne_tail hα hβ hdec_tail hgrad_tail hτ_tail_low hacc_tail hKL
  have hx : Filter.Tendsto run.x Filter.atTop (𝓝 xBar) :=
    (tendsto_add_atTop_iff_nat N).mp hrate_tail.1
  have hgrad_stat : ∇ p.f xBar = 0 := by
    rcases run.tendsto_gradient_zero_or_atBot hgrad with hbot | hgrad0
    · exfalso
      have hf_lim : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop (𝓝 (p.f xBar)) :=
        (p.hf.1.continuous.tendsto xBar).comp hx
      exact not_tendsto_nhds_of_tendsto_atBot hbot (p.f xBar) hf_lim
    · have hcont_grad : Continuous (fun z ↦ ∇ p.f z) := p.hf.continuous_gradient
      have hgrad_lim : Filter.Tendsto (fun k ↦ ∇ p.f (run.x k)) Filter.atTop (𝓝 (∇ p.f xBar)) :=
        (hcont_grad.tendsto xBar).comp hx
      exact tendsto_nhds_unique hgrad_lim hgrad0
  have hanti : ∀ k ≥ N, p.f (run.x (k + 1)) ≤ p.f (run.x k) := fun k hk ↦ by
    have hd := hdec k hk
    have h0 : 0 ≤ β * τ k * ‖d k‖ ^ 2 := mul_nonneg (mul_nonneg hβ.le (hτ_nn k)) (sq_nonneg _)
    linarith
  have hf_lim : Filter.Tendsto (fun k ↦ p.f (run.x k)) Filter.atTop (𝓝 (p.f xBar)) :=
    (p.hf.1.continuous.tendsto xBar).comp hx
  have hf_ge : ∀ᶠ k in Filter.atTop, p.f xBar ≤ p.f (run.x k) := by
    refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hanti_from : ∀ m : ℕ, p.f (run.x (k + m)) ≤ p.f (run.x k) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        calc p.f (run.x (k + (m + 1))) = p.f (run.x (k + m + 1)) := by rw [Nat.add_assoc]
          _ ≤ p.f (run.x (k + m)) := hanti (k + m) (hk.trans (Nat.le_add_right k m))
          _ ≤ p.f (run.x k) := ih
    have hle : ∀ᶠ m in Filter.atTop, p.f (run.x m) ≤ p.f (run.x k) :=
      eventually_atTop.mpr ⟨k, fun m hm ↦ by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm; exact hanti_from j⟩
    exact le_of_tendsto hf_lim hle
  have hlin_shift : q ∈ Set.Ioc 0 (1 / 2) → Optimization.ConvergesRLinearlyTo run.x xBar := by
    intro hq
    rcases hrate_tail.2.1 hq with ⟨μ, hμ, C, hC, m₀, hm₀⟩
    have hCpos : 0 < C * μ ^ (- (N : ℤ)) := mul_pos hC (zpow_pos hμ.1 _)
    refine ⟨μ, hμ, C * μ ^ (- (N : ℤ)), hCpos, m₀ + N, fun k hk ↦ ?_⟩
    have hm := hm₀ (k - N) (by omega)
    dsimp [xTail] at hm
    rw [Nat.sub_add_cancel (by omega : N ≤ k)] at hm
    have hpow : μ ^ (k - N) = μ ^ (-(N : ℤ)) * μ ^ k := by
      have hk_ge : N ≤ k := by omega
      rw [← zpow_natCast μ (k - N), ← zpow_natCast μ k, ← zpow_add₀ hμ.1.ne']
      congr 1; omega
    calc dist (run.x k) xBar ≤ C * μ ^ (k - N) := hm
      _ = (C * μ ^ (-(N : ℤ))) * μ ^ k := by rw [hpow]; ring
  have hpoly_shift : q ∈ Set.Ioo (1 / 2) 1 →
      (fun k : ℕ ↦ ‖run.x k - xBar‖) =O[Filter.atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-((1 - q) / (2 * q - 1)))) := by
    intro hq
    have hO := hrate_tail.2.2 hq
    rw [Asymptotics.isBigO_iff] at hO ⊢
    rcases hO with ⟨c, hc⟩
    rw [eventually_atTop] at hc
    rcases hc with ⟨m₀, hm₀⟩
    let pExp : ℝ := (1 - q) / (2 * q - 1)
    have hpExp : 0 < pExp := div_pos (sub_pos.mpr hq.2) (by linarith [hq.1])
    refine ⟨max c 0 * 2 ^ pExp, eventually_atTop.mpr ⟨max (m₀ + N) (2 * N + 1), fun k hk ↦ ?_⟩⟩
    have hm_ge : m₀ ≤ k - N := by omega
    have hk_half : (k : ℝ) / 2 ≤ ((k - N : ℕ) : ℝ) := by
      have hk_ge2N : 2 * N ≤ k := by omega
      have hcast : ((k - N : ℕ) : ℝ) = (k : ℝ) - N := Nat.cast_sub (by omega)
      have hk_real : (2 * N : ℝ) ≤ k := by exact_mod_cast hk_ge2N
      linarith
    have hm_pos : 0 < ((k - N : ℕ) : ℝ) := by
      have : 0 < k - N := by omega
      exact Nat.cast_pos.mpr this
    have hk_pos : (0 : ℝ) < k := by
      have : 0 < k := by omega
      exact Nat.cast_pos.mpr this
    have hbd := hm₀ (k - N) hm_ge
    dsimp [xTail] at hbd
    rw [Nat.sub_add_cancel (by omega : N ≤ k)] at hbd
    change |‖run.x k - xBar‖| ≤ c * |((k - N : ℕ) : ℝ) ^ (-pExp)| at hbd
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg hm_pos.le _)] at hbd
    have hrpow_le : ((k - N : ℕ) : ℝ) ^ (-pExp) ≤ 2 ^ pExp * (k : ℝ) ^ (-pExp) := by
      rw [Real.rpow_neg hm_pos.le, Real.rpow_neg hk_pos.le]
      have h1 : ((k : ℝ) / 2) ^ pExp ≤ ((k - N : ℕ) : ℝ) ^ pExp :=
        Real.rpow_le_rpow (by positivity) hk_half hpExp.le
      have h2 : (((k - N : ℕ) : ℝ) ^ pExp)⁻¹ ≤ (((k : ℝ) / 2) ^ pExp)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos (by positivity) pExp) h1
      have h3 : ((k : ℝ) / 2) ^ pExp = (k : ℝ) ^ pExp / 2 ^ pExp :=
        Real.div_rpow hk_pos.le zero_le_two pExp
      rw [h3, inv_div] at h2
      linarith [show (2 : ℝ) ^ pExp / (k : ℝ) ^ pExp = 2 ^ pExp * ((k : ℝ) ^ pExp)⁻¹ by ring]
    change |‖run.x k - xBar‖| ≤ max c 0 * 2 ^ pExp * |(k : ℝ) ^ (-pExp)|
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (Real.rpow_nonneg hk_pos.le _)]
    calc ‖run.x k - xBar‖ ≤ c * ((k - N : ℕ) : ℝ) ^ (-pExp) := hbd
      _ ≤ max c 0 * ((k - N : ℕ) : ℝ) ^ (-pExp) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
      _ ≤ max c 0 * (2 ^ pExp * (k : ℝ) ^ (-pExp)) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_max_right _ _)
      _ = (max c 0 * 2 ^ pExp) * (k : ℝ) ^ (-pExp) := by ring
  have htr := rates_of_lipschitz_gradient_at_stationary p.hf.2.1 zero_lt_one
    (fun z _ ↦ p.hf.differentiable z) (fun u _ v _ ↦ p.hf.2.2 u v)
    hgrad_stat hx hf_ge hlin_shift hpoly_shift
  exact ⟨hx, htr.1, htr.2⟩

end DFCConvergence

/-! ### 3. Non-vacuous benchmark instantiation -/

section DFCBenchmark

/-- Valid `DFCParams` configuration on `z ↦ (1 / 2) * ‖z‖ ^ 2` using `forwardFiniteDiff`
from a nonzero initial vector `x₀`. -/
noncomputable def halfNormSq_dfcParams_forward {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    DFCParams n where
  f := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  L := 1
  hf := halfNormSq_isC11With n
  G := forwardFiniteDiff (fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)
  hG := isGlobalGradApprox_forwardFiniteDiff (halfNormSq_isC11With n)
  x₀ := x₀
  δ₀ := 1
  hδ₀ := zero_lt_one
  C₀ := 1
  hC₀ := zero_lt_one
  θ := 1 / 2
  hθ := ⟨by norm_num, by norm_num⟩
  μ := 3
  hμ := by norm_num
  r := 2
  hr := by norm_num
  κ := 1
  hκ := zero_lt_one

/-- Canonical `DFCRun` for `halfNormSq_dfcParams_forward`. -/
noncomputable def halfNormSq_dfcRun_forward {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) :
    DFCRun (halfNormSq_dfcParams_forward x₀) :=
  dfcRun (halfNormSq_dfcParams_forward x₀)

end DFCBenchmark

end Papers.arxiv_2311_16850

