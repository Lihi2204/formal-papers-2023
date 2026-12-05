module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandra Smirnova, Xiaojing Ye, "On
   Optimal Control at the Onset of a New Viral Outbreak", arXiv:2311.05738,
   https://arxiv.org/abs/2311.05738. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MaximumPrinciple.Necessity
public import Papers.arxiv_2311_05738.NeuralODENetwork

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Neural ODE Bolza Adjoint Gradient, Gradient Descent, and Counterexample

This module formalizes under standard Lean axioms the repaired Bolza Neural ODE augmented
adjoint system proving $\nabla_\theta \ell(\theta) = \mathbf{a}(0)$, the gradient descent update
with strict local objective decrease, and the literal augmented adjoint system together with an
explicit non-degenerate counterexample on the $471$-parameter network from Alexandra Smirnova and
Xiaojing Ye, *On Optimal Control at the Onset of a New Viral Outbreak* (`arXiv:2311.05738`).

## Main declarations

* `Papers.arxiv_2311_05738.sirTerminalLoss`,
  `Papers.arxiv_2311_05738.nodeStateAdjointWithTerminal`,
  `Papers.arxiv_2311_05738.nodeStateAdjoint`, `Papers.arxiv_2311_05738.bolzaNodeParamAdjoint`,
  `Papers.arxiv_2311_05738.hasFDerivAt_nodeForwardTraj_terminal`,
  `Papers.arxiv_2311_05738.hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero`,
  `Papers.arxiv_2311_05738.gradient_nodeLoss_eq_bolzaNodeParamAdjoint_zero`,
  `Papers.arxiv_2311_05738.nodeGradStep`,
  `Papers.arxiv_2311_05738.exists_pos_step_nodeLoss_strict_decrease`: repaired Bolza Neural ODE
  adjoints, exact gradient identity $\nabla_\theta \ell(\theta) = \mathbf{a}(0)$, and strict
  first-order descent of gradient updates.
* `Papers.arxiv_2311_05738.literalNodeParamAdjoint`,
  `Papers.arxiv_2311_05738.bolzaNodeParamAdjoint_sub_literalNodeParamAdjoint`,
  `Papers.arxiv_2311_05738.literalNodeParamAdjoint_ne_gradient_nodeLoss`: literal Mayer-only
  parameter adjoint and explicit counterexample on `dnnControl` under both terminal costate signs.

## Source correspondence

* Source file: `control_revised.tex` (`arXiv:2311.05738`,
  Section 4, lines 242–273).
* Augmented adjoint ODE Eq. (4.2) (, lines 242–247, 271) and Algorithm 1
  (, lines 249–269): `nodeStateAdjoint`, `bolzaNodeParamAdjoint`,
  `gradient_nodeLoss_eq_bolzaNodeParamAdjoint_zero`, `gradient_dnnNodeLoss`, `nodeGradStep`,
  `nodeGradIter`, `exists_pos_step_nodeLoss_strict_decrease`, `literalNodeParamAdjoint`.

## Formalization Notes

* In `control_revised.tex` (Section 4, Eq. (4.2), , lines 243–247), the
  backward system omits the running-penalty term
  $-\lambda c'(u_\theta(t))\,\nabla_\theta u_\theta(t)$
  of the Bolza objective $\ell(\theta) = S(0) - S_\theta(T) + \lambda \int_0^T c(u_\theta(t))\,dt$
  and prints $(\mathbf{p}(T), \mathbf{x}(T)) = (-\nabla h(\mathbf{x}(T)), \mathbf{0})$ (with
  $\mathbf{x}(T)$ a typographical slip for $\mathbf{a}(T)$ and opposite terminal costate sign to
  Section 3). Theorem `literalNodeParamAdjoint_ne_gradient_nodeLoss` proves on `dnnControl` at
  $\beta = 3/10$, $\gamma = 1/10$, $T = 1$, $\lambda = 10$, $\mathbf{x}_0 = [4/5, 1/5, 0]^\top$,
  $c = c_3$, $\theta^* = \theta^*(1/2)$ that `literalNodeParamAdjoint` disagrees with
  $\nabla_\theta \ell(\theta^*)$ under both $\mathbf{p}(T) = \mp\nabla h(\mathbf{x}_{\theta^*}(T))$.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2311_05738

private noncomputable def paramProjCLM (k : Fin dnnParamDim) :
    EuclideanSpace ℝ (Fin dnnParamDim) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) k


/-! ### Section 3: Repaired Bolza Neural ODE Augmented Adjoint and Exact Loss Gradient -/

section BolzaAdjointAndGradient

private noncomputable def sirCoordCLM (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private lemma abs_coord_le_one_of_mem_probSimplex {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ probSimplex) (i : Fin 3) : |x i| ≤ 1 :=
  abs_le.mpr ⟨by linarith [coord_nonneg_of_mem_probSimplex hx i],
    coord_le_one_of_mem_probSimplex hx i⟩

/-- Terminal cumulative-incidence loss $h(\mathbf{x}) := S(0) - S$. -/
@[expose] noncomputable def sirTerminalLoss (x₀ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  x₀ 0 - x 0

theorem sirTerminalLoss_def (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    sirTerminalLoss x₀ x = x₀ 0 - x 0 := by rfl

@[simp, grind =]
theorem sirTerminalLoss_apply (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    sirTerminalLoss x₀ x = x₀ 0 - x 0 := by rfl

/-- Exact Euclidean gradient $\nabla h(\mathbf{x}) = [-1, 0, 0]^\top$ of `sirTerminalLoss x₀`. -/
theorem hasGradientAt_sirTerminalLoss (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt (sirTerminalLoss x₀) (sirVec (-1) 0 0) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_const (x₀ 0) x).sub (sirCoordCLM 0).hasFDerivAt).congr_fderiv ?_
  ext v; simp [sirCoordCLM, InnerProductSpace.toDual_apply_apply, inner_euclideanThree]

@[simp, grind =]
theorem gradient_sirTerminalLoss (x₀ x : EuclideanSpace ℝ (Fin 3)) :
    gradient (sirTerminalLoss x₀) x = sirVec (-1) 0 0 :=
  (hasGradientAt_sirTerminalLoss x₀ x).gradient

private lemma continuousOn_sirStateJacobian_comp {β γ T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 3)} {u : ℝ → ℝ}
    (hx : ContinuousOn x (Icc 0 T)) (hu : ContinuousOn u (Icc 0 T)) :
    ContinuousOn (fun s ↦ sirStateJacobian β γ (x s) (u s)) (Icc 0 T) := by
  let L00 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (sirCoordCLM 0).smulRight (sirVec 1 0 0)
  let L01 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (sirCoordCLM 1).smulRight (sirVec 1 0 0)
  let L10 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (sirCoordCLM 0).smulRight (sirVec 0 1 0)
  let L11 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (sirCoordCLM 1).smulRight (sirVec 0 1 0)
  let L21 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (sirCoordCLM 1).smulRight (sirVec 0 0 1)
  have hx0 : ContinuousOn (fun s ↦ x s 0) (Icc 0 T) :=
    (sirCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 : ContinuousOn (fun s ↦ x s 1) (Icc 0 T) :=
    (sirCoordCLM 1).continuous.comp_continuousOn hx
  have h1u : ContinuousOn (fun s ↦ 1 - u s) (Icc 0 T) := continuousOn_const.sub hu
  have hc00 : ContinuousOn (fun s ↦ -β * (1 - u s) * x s 1) (Icc 0 T) :=
    (continuousOn_const.mul h1u).mul hx1
  have hc01 : ContinuousOn (fun s ↦ -β * (1 - u s) * x s 0) (Icc 0 T) :=
    (continuousOn_const.mul h1u).mul hx0
  have hc10 : ContinuousOn (fun s ↦ β * (1 - u s) * x s 1) (Icc 0 T) :=
    (continuousOn_const.mul h1u).mul hx1
  have hc11 : ContinuousOn (fun s ↦ β * (1 - u s) * x s 0 - γ) (Icc 0 T) :=
    ((continuousOn_const.mul h1u).mul hx0).sub continuousOn_const
  have hsum : ContinuousOn (fun s ↦
      (-β * (1 - u s) * x s 1) • L00 + (-β * (1 - u s) * x s 0) • L01 +
        ((β * (1 - u s) * x s 1) • L10 + (β * (1 - u s) * x s 0 - γ) • L11) +
        γ • L21) (Icc 0 T) :=
    (((hc00.smul continuousOn_const).add (hc01.smul continuousOn_const)).add
      ((hc10.smul continuousOn_const).add (hc11.smul continuousOn_const))).add continuousOn_const
  refine hsum.congr fun s _ ↦ ?_
  ext dx i; fin_cases i <;> simp [L00, L01, L10, L11, L21, sirCoordCLM] <;> ring

variable {m : ℕ} {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
  {uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin m)}

private lemma continuousOn_nodeJacobian (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ContinuousOn
      (fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s))
      (Icc 0 T) :=
  continuousOn_sirStateJacobian_comp (continuousOn_nodeForwardTraj hT hγ hx₀ hu) hu

private lemma continuousOn_nodeControlDeriv (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ContinuousOn (fun s ↦ sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) (Icc 0 T) := by
  have hx := continuousOn_nodeForwardTraj (β := β) hT hγ hx₀ hu
  have hx0 := (sirCoordCLM 0).continuous.comp_continuousOn hx
  have hx1 := (sirCoordCLM 1).continuous.comp_continuousOn hx
  rw [show (fun s ↦ sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) =
      fun s ↦ sirVec (β * nodeForwardTraj β γ T x₀ uParam θ s 0 *
          nodeForwardTraj β γ T x₀ uParam θ s 1)
        (-β * nodeForwardTraj β γ T x₀ uParam θ s 0 *
          nodeForwardTraj β γ T x₀ uParam θ s 1) 0 from rfl, continuousOn_sirVec_iff]
  exact ⟨(continuousOn_const.mul hx0).mul hx1, (continuousOn_const.mul hx0).mul hx1,
    continuousOn_const⟩

private lemma hasDerivWithinAt_integral_Icc_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {G : ℝ → E} {t : ℝ} (hT : 0 ≤ T)
    (hG : ContinuousOn G (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun r ↦ ∫ s in r..T, G s) (-G t) (Icc 0 T) t := by
  let v : ℝ → E → E := fun s _ ↦ G s
  have hv : ContinuousOn (uncurry v) (Icc 0 T ×ˢ univ) :=
    hG.comp continuousOn_fst fun _ hp ↦ hp.1
  have h0r : HasDerivWithinAt (fun r ↦ ∫ s in 0..r, G s) (G t) (Icc 0 T) t :=
    (ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hv (continuousOn_const (c := (0 : E)))
      (fun _ _ ↦ mem_univ _) 0 ht).congr
      (fun r _ ↦ by simp [ODE.picard_apply, v]) (by simp [ODE.picard_apply, v])
  have heq : EqOn (fun r ↦ ∫ s in r..T, G s)
      (fun r ↦ (∫ s in 0..T, G s) + -∫ s in 0..r, G s) (Icc 0 T) := fun r hr ↦ by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((hG.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
      ((hG.mono (Icc_subset_Icc_left hr.1)).intervalIntegrable_of_Icc (μ := volume) hr.2)
    dsimp only; rw [← sub_eq_add_neg]; exact eq_sub_of_add_eq' hsplit
  exact (h0r.neg.const_add (∫ s in 0..T, G s)).congr heq (heq ht)

/-- Backward state costate trajectory $\mathbf{p} : \mathbb{R} \to \mathbb{R}^3$ on $[0, T]$
solving $\dot{\mathbf{p}}(t) = -\partial_{\mathbf{x}} f(\mathbf{x}_\theta(t), u_\theta(t))^\top
\mathbf{p}(t)$ with prescribed terminal costate $\mathbf{p}(T) = p_T$. -/
noncomputable def nodeStateAdjointWithTerminal (p_T : EuclideanSpace ℝ (Fin 3))
    (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin 3) := by
  classical
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  exact if h : 0 ≤ T ∧ ContinuousOn A (Icc 0 T) then
    (ODE.isCaratheodoryLipschitzOn_neg_adjoint (g := 0) h.1
      (h.2.aestronglyMeasurable measurableSet_Icc)
      h.2.norm.integrableOn_Icc (integrableOn_zero (μ := volume))).backwardSol p_T
  else fun _ ↦ p_T

@[simp, grind =]
theorem nodeStateAdjointWithTerminal_terminal (p_T : EuclideanSpace ℝ (Fin 3))
    (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ T = p_T := by
  classical
  dsimp only [nodeStateAdjointWithTerminal]; split_ifs with h
  · exact ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal _ p_T
  · rfl

theorem continuousOn_nodeStateAdjointWithTerminal (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ContinuousOn (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ) (Icc 0 T) := by
  classical
  have hA := continuousOn_nodeJacobian (β := β) hT hγ hx₀ hu
  dsimp only [nodeStateAdjointWithTerminal]; split_ifs with h
  · exact ODE.IsCaratheodoryLipschitzOn.continuousOn_backwardSol _ p_T
  · exact False.elim (h ⟨hT, hA⟩)

theorem nodeStateAdjointWithTerminal_eq_add_integral (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t =
      p_T + ∫ s in t..T,
        (sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)).adjoint
          (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s) := by
  classical
  have hA := continuousOn_nodeJacobian (β := β) hT hγ hx₀ hu
  let hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint (g := 0) hT
    (hA.aestronglyMeasurable measurableSet_Icc)
    hA.norm.integrableOn_Icc (integrableOn_zero (μ := volume))
  have heq : nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ = hf.backwardSol p_T := by
    dsimp only [nodeStateAdjointWithTerminal]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hT, hA⟩)
  intro t ht
  rw [heq, hf.backwardSol_eq_sub_intervalIntegral p_T t ht]
  simp only [Pi.zero_apply, sub_zero, intervalIntegral.integral_neg, sub_neg_eq_add]

theorem hasDerivWithinAt_nodeStateAdjointWithTerminal (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ)
      (-(sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ t) (uParam θ t)).adjoint
        (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t)) (Icc 0 T) t := by
  intro t ht
  let p := nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  have hG : ContinuousOn (fun s ↦ (A s).adjoint (p s)) (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (continuousOn_nodeJacobian hT hγ hx₀ hu)).clm_apply
      (continuousOn_nodeStateAdjointWithTerminal p_T hT hγ hx₀ hu)
  have heq : EqOn p (fun r ↦ p_T + ∫ s in r..T, (A s).adjoint (p s)) (Icc 0 T) :=
    nodeStateAdjointWithTerminal_eq_add_integral p_T hT hγ hx₀ hu
  exact ((hasDerivWithinAt_integral_Icc_left hT hG ht).const_add p_T).congr heq (heq ht)

theorem nodeStateAdjointWithTerminal_neg (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    EqOn (nodeStateAdjointWithTerminal (-p_T) β γ T x₀ uParam θ)
      (fun t ↦ -nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t) (Icc 0 T) := by
  classical
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  have hA : ContinuousOn A (Icc 0 T) := continuousOn_nodeJacobian hT hγ hx₀ hu
  let hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint (g := 0) hT
    (hA.aestronglyMeasurable measurableSet_Icc)
    hA.norm.integrableOn_Icc (integrableOn_zero (μ := volume))
  have heq_neg : nodeStateAdjointWithTerminal (-p_T) β γ T x₀ uParam θ = hf.backwardSol (-p_T) := by
    dsimp only [nodeStateAdjointWithTerminal]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hT, hA⟩)
  rw [heq_neg]
  refine (hf.eqOn_backwardSol_of_eq_sub_intervalIntegral
    (continuousOn_nodeStateAdjointWithTerminal p_T hT hγ hx₀ hu).neg fun t ht ↦ ?_).symm
  change -nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t =
    -p_T - ∫ s in t..T,
      (-(A s).adjoint (-nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s) - 0)
  rw [nodeStateAdjointWithTerminal_eq_add_integral p_T hT hγ hx₀ hu t ht, neg_add_rev]
  have hcongr : (∫ s in t..T,
      (-(A s).adjoint (-nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s) -
        (0 : EuclideanSpace ℝ (Fin 3)))) =
      ∫ s in t..T, (A s).adjoint (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s) :=
    intervalIntegral.integral_congr fun s _ ↦ by simp
  rw [hcongr]; abel

/-- Canonical Bolza state costate $\mathbf{p}_\theta : \mathbb{R} \to \mathbb{R}^3$ on $[0, T]$
with terminal value $\mathbf{p}_\theta(T) = \nabla h(\mathbf{x}_\theta(T)) = [-1, 0, 0]^\top$. -/
noncomputable def nodeStateAdjoint (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin 3) :=
  nodeStateAdjointWithTerminal (sirVec (-1) 0 0) β γ T x₀ uParam θ

theorem nodeStateAdjoint_def (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeStateAdjoint β γ T x₀ uParam θ =
      nodeStateAdjointWithTerminal (sirVec (-1) 0 0) β γ T x₀ uParam θ := by rfl

@[simp, grind =]
theorem nodeStateAdjoint_terminal (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeStateAdjoint β γ T x₀ uParam θ T = sirVec (-1) 0 0 :=
  nodeStateAdjointWithTerminal_terminal (sirVec (-1) 0 0) β γ T x₀ uParam θ

theorem continuousOn_nodeStateAdjoint (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ContinuousOn (nodeStateAdjoint β γ T x₀ uParam θ) (Icc 0 T) :=
  continuousOn_nodeStateAdjointWithTerminal (sirVec (-1) 0 0) hT hγ hx₀ hu

theorem hasDerivWithinAt_nodeStateAdjoint (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (nodeStateAdjoint β γ T x₀ uParam θ)
      (-(sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ t) (uParam θ t)).adjoint
        (nodeStateAdjoint β γ T x₀ uParam θ t)) (Icc 0 T) t :=
  hasDerivWithinAt_nodeStateAdjointWithTerminal (sirVec (-1) 0 0) hT hγ hx₀ hu

/-- Repaired Bolza parameter adjoint trajectory $\mathbf{a}_\theta : \mathbb{R} \to \mathbb{R}^m$
solving $\dot{\mathbf{a}}_\theta(t) = -(\lambda c'(u_\theta(t)) + \langle \mathbf{p}_\theta(t),
\partial_u f(\mathbf{x}_\theta(t), u_\theta(t)) \rangle)\,\nabla_\theta u_\theta(t)$ with
$\mathbf{a}_\theta(T) = \mathbf{0}$. -/
noncomputable def bolzaNodeParamAdjoint (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∫ s in t..T,
    (lam * deriv c (uParam θ s) +
      inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
        (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s))) •
      gradient (fun θ' ↦ uParam θ' s) θ

theorem bolzaNodeParamAdjoint_def (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ t =
      ∫ s in t..T,
        (lam * deriv c (uParam θ s) +
          inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
            (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s))) •
          gradient (fun θ' ↦ uParam θ' s) θ := by rfl

@[simp, grind =]
theorem bolzaNodeParamAdjoint_terminal (β γ lam T : ℝ) (c : ℝ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 3)) (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) :
    bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ T = 0 := by
  simp [bolzaNodeParamAdjoint]

private noncomputable def uParamPartialFDeriv
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ)
    (θ : EuclideanSpace ℝ (Fin m)) (s : ℝ) : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
  (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2) (θ, s)).comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)

private lemma hasFDerivAt_uParam_param
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (θ : EuclideanSpace ℝ (Fin m)) (s : ℝ) :
    HasFDerivAt (fun θ' ↦ uParam θ' s) (uParamPartialFDeriv uParam θ s) θ := by
  have hpair : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin m) ↦ (θ', s))
      (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ) θ := by
    simpa [ContinuousLinearMap.inl] using (hasFDerivAt_id θ).prodMk (hasFDerivAt_const s θ)
  exact ((huParam.differentiable one_ne_zero (θ, s)).hasFDerivAt).comp θ hpair

private lemma continuous_uParamPartialFDeriv
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2)) :
    Continuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParamPartialFDeriv uParam q.1 q.2) := by
  let preInl := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin m))
    (EuclideanSpace ℝ (Fin m) × ℝ) ℝ).flip
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin m)) ℝ)
  exact preInl.continuous.comp (huParam.continuous_fderiv one_ne_zero)

private lemma continuousOn_paramGradient_slice
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (θ : EuclideanSpace ℝ (Fin m)) :
    ContinuousOn (fun s ↦ gradient (fun θ' ↦ uParam θ' s) θ) (Icc 0 T) := by
  have hf : Continuous (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦
      fderiv ℝ (fun θ' ↦ uParam θ' q.2) q.1) :=
    (continuous_uParamPartialFDeriv huParam).congr fun q ↦
      (hasFDerivAt_uParam_param huParam q.1 q.2).fderiv.symm
  have hg := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).symm.continuous.comp hf
  exact (hg.comp (continuous_const.prodMk continuous_id)).continuousOn

theorem hasDerivWithinAt_bolzaNodeParamAdjoint (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ)
      (-((lam * deriv c (uParam θ t) +
          inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ t)
            (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ t))) •
          gradient (fun θ' ↦ uParam θ' t) θ)) (Icc 0 T) t := by
  intro t ht
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hdc : ContinuousOn (fun s ↦ deriv c (uParam θ s)) (Icc 0 T) :=
    (hc.continuousOn_deriv_of_isOpen hOpen le_rfl).comp hu fun s hs ↦
      (mem_admissibleParamSet_iff.mp hθ s hs).1
  have hp := continuousOn_nodeStateAdjoint (β := β) hT hγ hx₀ hu
  have hB := continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu
  exact hasDerivWithinAt_integral_Icc_left hT
    (((continuousOn_const.mul hdc).add (hp.inner (𝕜 := ℝ) hB)).smul
      (continuousOn_paramGradient_slice huParam θ)) ht

private lemma norm_sirField_taylor_remainder_le (β γ : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ probSimplex) (hy : y ∈ probSimplex) (u u' : ℝ) :
    ‖sirField β γ y u' - sirField β γ x u - sirJointFDeriv β γ x u (y - x, u' - u)‖ ≤
      2 * |β| * (|1 - u| * ‖y - x‖ ^ 2 + 2 * |u' - u| * ‖y - x‖) := by
  let Q : ℝ := (1 - u) * (y 0 - x 0) * (y 1 - x 1) -
    (u' - u) * (y 1 * (y 0 - x 0) + x 0 * (y 1 - x 1))
  have hrem : sirField β γ y u' - sirField β γ x u - sirJointFDeriv β γ x u (y - x, u' - u) =
      sirVec (-β * Q) (β * Q) 0 := by
    ext i; fin_cases i <;> simp [Q] <;> ring
  have hd0 : |y 0 - x 0| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
  have hd1 : |y 1 - x 1| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1
  have h1 : |(1 - u) * (y 0 - x 0) * (y 1 - x 1)| ≤ |1 - u| * ‖y - x‖ ^ 2 := by
    rw [abs_mul, abs_mul, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hd0 hd1 (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have h2 : |y 1 * (y 0 - x 0) + x 0 * (y 1 - x 1)| ≤ 2 * ‖y - x‖ := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul (abs_coord_le_one_of_mem_probSimplex hy 1) hd0 (abs_nonneg _) zero_le_one,
      mul_le_mul (abs_coord_le_one_of_mem_probSimplex hx 0) hd1 (abs_nonneg _) zero_le_one]
  have hQ : |Q| ≤ |1 - u| * ‖y - x‖ ^ 2 + 2 * |u' - u| * ‖y - x‖ := by
    refine (abs_sub _ _).trans (add_le_add h1 ?_)
    rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (u' - u))]
  rw [hrem]; refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  rw [abs_mul, abs_neg, abs_mul, abs_zero, add_zero]
  linarith [mul_le_mul_of_nonneg_left hQ (abs_nonneg β)]

private lemma norm_sirField_sub_le_of_probSimplex (β γ : ℝ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ probSimplex) (hy : y ∈ probSimplex) (u u' : ℝ) :
    ‖sirField β γ y u' - sirField β γ x u‖ ≤
      (4 * |β| * |1 - u| + 2 * |γ|) * ‖y - x‖ + 2 * |β| * |u' - u| := by
  have hd0 : |y 0 - x 0| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 0
  have hd1 : |y 1 - x 1| ≤ ‖y - x‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) 1
  have hprod : |y 0 * y 1 - x 0 * x 1| ≤ 2 * ‖y - x‖ := by
    rw [show y 0 * y 1 - x 0 * x 1 = (y 0 - x 0) * y 1 + x 0 * (y 1 - x 1) by ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul hd0 (abs_coord_le_one_of_mem_probSimplex hy 1) (abs_nonneg _)
        (norm_nonneg _),
      mul_le_mul (abs_coord_le_one_of_mem_probSimplex hx 0) hd1 (abs_nonneg _) zero_le_one]
  have hy01 : |y 0 * y 1| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_coord_le_one_of_mem_probSimplex hy 0)
      (abs_coord_le_one_of_mem_probSimplex hy 1) (abs_nonneg _) zero_le_one
  let D₀ : ℝ := (1 - u') * y 0 * y 1 - (1 - u) * x 0 * x 1
  have hD : |D₀| ≤ 2 * |1 - u| * ‖y - x‖ + |u' - u| := by
    rw [show D₀ = (1 - u) * (y 0 * y 1 - x 0 * x 1) - (u' - u) * (y 0 * y 1) by dsimp [D₀]; ring]
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    linarith [mul_le_mul_of_nonneg_left hprod (abs_nonneg (1 - u)),
      mul_le_mul_of_nonneg_left hy01 (abs_nonneg (u' - u))]
  have hvec : sirField β γ y u' - sirField β γ x u =
      sirVec (-β * D₀) (β * D₀ - γ * (y 1 - x 1)) (γ * (y 1 - x 1)) := by
    ext i; fin_cases i <;> simp [D₀] <;> ring
  rw [hvec]; refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  have h2 : |β * D₀ - γ * (y 1 - x 1)| ≤
      |β| * (2 * |1 - u| * ‖y - x‖ + |u' - u|) + |γ| * ‖y - x‖ := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hD (abs_nonneg β))
      (mul_le_mul_of_nonneg_left hd1 (abs_nonneg γ))
  rw [abs_mul, abs_neg, abs_mul]
  linarith [mul_le_mul_of_nonneg_left hD (abs_nonneg β),
    mul_le_mul_of_nonneg_left hd1 (abs_nonneg γ)]

private lemma norm_sirControlDeriv_le_of_probSimplex (β : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ probSimplex) : ‖sirControlDeriv β x‖ ≤ 2 * |β| := by
  have hx01 : |x 0 * x 1| ≤ 1 := by
    rw [abs_mul]
    simpa using mul_le_mul (abs_coord_le_one_of_mem_probSimplex hx 0)
      (abs_coord_le_one_of_mem_probSimplex hx 1) (abs_nonneg _) zero_le_one
  rw [sirControlDeriv_def]; refine (norm_sirVec_le_add_abs _ _ _).trans ?_
  have hb : |β * x 0 * x 1| ≤ |β| := by
    rw [mul_assoc, abs_mul]; simpa using mul_le_mul_of_nonneg_left hx01 (abs_nonneg β)
  have hnb : |-β * x 0 * x 1| ≤ |β| := by
    rw [show -β * x 0 * x 1 = -(β * x 0 * x 1) by ring, abs_neg]; exact hb
  rw [abs_zero, add_zero]; linarith

private lemma norm_le_of_eq_integral_linear_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {z : ℝ → E} {d : ℝ → ℝ → E} {K M : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hM : 0 ≤ M) (hz_cont : ContinuousOn z (Icc 0 T))
    (hd_eq : ∀ r ∈ Icc 0 T, z r = ∫ s in 0..r, d r s)
    (hd_le : ∀ r ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ‖d r s‖ ≤ K * ‖z s‖ + M) :
    ∀ t ∈ Icc 0 T, ‖z t‖ ≤ T * M * Real.exp (T * K) := by
  have hgr_in : ∀ r ∈ Icc 0 T, ‖z r‖ ≤ T * M + ∫ s in 0..r, K * ‖z s‖ := by
    intro r hr
    have hkz_i : IntervalIntegrable (fun s ↦ K * ‖z s‖) volume 0 r :=
      ((continuousOn_const.mul hz_cont.norm).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1
    rw [hd_eq r hr]
    calc ‖∫ s in 0..r, d r s‖
      _ ≤ ∫ s in 0..r, (K * ‖z s‖ + M) :=
          intervalIntegral.norm_integral_le_of_norm_le hr.1
            (Eventually.of_forall fun s hs ↦ hd_le r hr s ⟨hs.1.le, hs.2.trans hr.2⟩)
            (hkz_i.add intervalIntegrable_const)
      _ = (∫ s in 0..r, K * ‖z s‖) + r * M := by
          rw [intervalIntegral.integral_add hkz_i intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      _ ≤ T * M + ∫ s in 0..r, K * ‖z s‖ := by linarith [mul_le_mul_of_nonneg_right hr.2 hM]
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hz_cont.norm
    continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ hK) hgr_in t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hgr
  exact hgr.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht.2 hK)) (mul_nonneg hT hM))

/-- Forward linearized variational state trajectory $\mathbf{y}_v : \mathbb{R} \to \mathbb{R}^3$
on $[0, T]$ along parameter tangent $v \in \mathbb{R}^m$. -/
noncomputable def nodeStateVariation (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ v : EuclideanSpace ℝ (Fin m)) :
    ℝ → EuclideanSpace ℝ (Fin 3) := by
  classical
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  let g := fun s ↦ inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) v •
    sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)
  exact if h : 0 ≤ T ∧ ContinuousOn A (Icc 0 T) ∧ ContinuousOn g (Icc 0 T) then
    (ODE.isCaratheodoryLipschitzOn_linear h.1 (h.2.1.aestronglyMeasurable measurableSet_Icc)
      h.2.1.norm.integrableOn_Icc h.2.2.integrableOn_Icc).forwardSol 0
  else fun _ ↦ 0

private lemma nodeStateVariation_spec
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex) (θ v : EuclideanSpace ℝ (Fin m)) :
    let y := nodeStateVariation β γ T x₀ uParam θ v
    let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
    let g := fun s ↦ inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) v •
      sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)
    y 0 = 0 ∧ ContinuousOn y (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, y t = ∫ s in 0..t, (A s (y s) + g s)) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt y (A t (y t) + g t) t) ∧
      (∀ z : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn z (Icc 0 T) →
        (∀ t ∈ Icc 0 T, z t = ∫ s in 0..t, (A s (z s) + g s)) → EqOn z y (Icc 0 T)) := by
  classical
  intro y A g
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hA : ContinuousOn A (Icc 0 T) := continuousOn_nodeJacobian hT hγ hx₀ hu
  have hg : ContinuousOn g (Icc 0 T) :=
    ((continuousOn_paramGradient_slice huParam θ).inner (𝕜 := ℝ)
      (continuousOn_const (c := v))).smul (continuousOn_nodeControlDeriv hT hγ hx₀ hu)
  let hf := ODE.isCaratheodoryLipschitzOn_linear hT (hA.aestronglyMeasurable measurableSet_Icc)
    hA.norm.integrableOn_Icc hg.integrableOn_Icc
  have hy_eq : y = hf.forwardSol 0 := by
    dsimp only [y, nodeStateVariation]; split_ifs with h
    · rfl
    · exact False.elim (h ⟨hT, hA, hg⟩)
  have hy_cont : ContinuousOn y (Icc 0 T) := hy_eq ▸ hf.continuousOn_forwardSol 0
  have hy_int : ∀ t ∈ Icc 0 T, y t = ∫ s in 0..t, (A s (y s) + g s) := fun t ht ↦ by
    simpa only [hy_eq, zero_add] using hf.forwardSol_eq_add_intervalIntegral 0 t ht
  refine ⟨by simpa only [hy_eq] using hf.forwardSol_initial 0, hy_cont, hy_int, fun t ht ↦ ?_,
    fun z hz hz_int ↦ hy_eq ▸ hf.eqOn_forwardSol_of_eq_add_intervalIntegral hz fun t ht ↦ by
      simpa only [zero_add] using hz_int t ht⟩
  have hAg : ContinuousOn (fun s ↦ A s (y s) + g s) (Icc 0 T) := (hA.clm_apply hy_cont).add hg
  let w : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s _ ↦ A s (y s) + g s
  have hw : ContinuousOn (uncurry w) (Icc 0 T ×ˢ univ) :=
    hAg.comp continuousOn_fst fun _ hp ↦ hp.1
  exact ((ODE.hasDerivWithinAt_picard_Icc ⟨le_rfl, hT⟩ hw
    (continuousOn_const (c := (0 : EuclideanSpace ℝ (Fin 3)))) (fun _ _ ↦ mem_univ _) 0
    (Ioo_subset_Icc_self ht)).congr
    (fun r hr ↦ by simpa only [ODE.picard_apply, w, zero_add] using hy_int r hr)
    (by simpa only [ODE.picard_apply, w, zero_add] using hy_int t (Ioo_subset_Icc_self ht))
    ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- Continuous linear Fréchet derivative operator $v \mapsto \mathbf{y}_v(T)$ of the terminal state
map $\theta' \mapsto \mathbf{x}_{\theta'}(T)$ at $\theta$. -/
noncomputable def nodeTerminalStateFDeriv (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if h : 0 ≤ T ∧ 0 ≤ γ ∧ x₀ ∈ probSimplex ∧
      ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2) then
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ nodeStateVariation β γ T x₀ uParam θ v T
        map_add' := fun v₁ v₂ ↦ by
          obtain ⟨hT, hγ, hx₀, huP⟩ := h
          have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
            (huP.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
          have hA := continuousOn_nodeJacobian (β := β) hT hγ hx₀ hu
          have hg (v : EuclideanSpace ℝ (Fin m)) :=
            ((continuousOn_paramGradient_slice (T := T) huP θ).inner (𝕜 := ℝ)
              (continuousOn_const (c := v))).smul
              (continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu)
          obtain ⟨-, hy1_c, hy1_i, -, -⟩ := nodeStateVariation_spec huP hT hγ hx₀ θ v₁
          obtain ⟨-, hy2_c, hy2_i, -, -⟩ := nodeStateVariation_spec huP hT hγ hx₀ θ v₂
          obtain ⟨-, -, -, -, huniq⟩ := nodeStateVariation_spec huP hT hγ hx₀ θ (v₁ + v₂)
          refine (huniq _ (hy1_c.add hy2_c) (fun t ht ↦ ?_) (right_mem_Icc.mpr hT)).symm
          have hi1 : IntervalIntegrable (fun s ↦
              sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
                (nodeStateVariation β γ T x₀ uParam θ v₁ s) +
              inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) v₁ •
                sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) volume 0 t :=
            (((hA.clm_apply hy1_c).add (hg v₁)).mono
              (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
          have hi2 : IntervalIntegrable (fun s ↦
              sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
                (nodeStateVariation β γ T x₀ uParam θ v₂ s) +
              inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) v₂ •
                sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) volume 0 t :=
            (((hA.clm_apply hy2_c).add (hg v₂)).mono
              (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
          change nodeStateVariation β γ T x₀ uParam θ v₁ t +
            nodeStateVariation β γ T x₀ uParam θ v₂ t = _
          rw [hy1_i t ht, hy2_i t ht, ← intervalIntegral.integral_add hi1 hi2]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            change _ = sirStateJacobian β γ _ _ (_ + _) + _
            simp only [map_add, inner_add_right, add_smul]; abel
        map_smul' := fun r v ↦ by
          obtain ⟨hT, hγ, hx₀, huP⟩ := h
          obtain ⟨-, hy_c, hy_i, -, -⟩ := nodeStateVariation_spec huP hT hγ hx₀ θ v
          obtain ⟨-, -, -, -, huniq⟩ := nodeStateVariation_spec huP hT hγ hx₀ θ (r • v)
          refine (huniq _ ((continuousOn_const (c := r)).smul hy_c) (fun t ht ↦ ?_)
            (right_mem_Icc.mpr hT)).symm
          change r • nodeStateVariation β γ T x₀ uParam θ v t = _
          rw [hy_i t ht, ← intervalIntegral.integral_smul]
          exact intervalIntegral.integral_congr fun s _ ↦ by
            change r • _ = sirStateJacobian β γ _ _ (r • _) + _
            simp only [map_smul, inner_smul_right, smul_add, mul_smul] }
  else 0

theorem nodeTerminalStateFDeriv_apply (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (θ v : EuclideanSpace ℝ (Fin m)) :
    nodeTerminalStateFDeriv β γ T x₀ uParam θ v = nodeStateVariation β γ T x₀ uParam θ v T := by
  classical
  dsimp only [nodeTerminalStateFDeriv]; split_ifs with h
  · rfl
  · exact False.elim (h ⟨hT, hγ, hx₀, huParam⟩)

private lemma inner_terminal_nodeStateVariation_eq_integral (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (θ v : EuclideanSpace ℝ (Fin m)) :
    inner ℝ p_T (nodeStateVariation β γ T x₀ uParam θ v T) =
      inner ℝ (∫ s in 0..T,
        inner ℝ (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ) v := by
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  let B : ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun s ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))
      (gradient (fun θ' ↦ uParam θ' s) θ)).smulRight
      (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s))
  let p := nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ
  have hA : ContinuousOn A (Icc 0 T) := continuousOn_nodeJacobian hT hγ hx₀ hu
  have hp_cont : ContinuousOn p (Icc 0 T) :=
    continuousOn_nodeStateAdjointWithTerminal p_T hT hγ hx₀ hu
  have hG : ContinuousOn (fun s ↦ (A s).adjoint (p s)) (Icc 0 T) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn hA).clm_apply hp_cont
  let G_ext : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦
    (A (Set.projIcc 0 T hT s)).adjoint (p (Set.projIcc 0 T hT s))
  have hG_ext : Continuous G_ext :=
    hG.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun s ↦
      (Set.projIcc 0 T hT s).2
  let p_ext : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ p_T + ∫ s in t..T, G_ext s
  have hp_ext_eq : EqOn p_ext p (Icc 0 T) := fun t ht ↦ by
    change p_T + ∫ s in t..T, G_ext s = nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t
    rw [nodeStateAdjointWithTerminal_eq_add_integral p_T hT hγ hx₀ hu t ht]; congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_mem : s ∈ Icc 0 T := ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩
    simp [G_ext, A, p, Set.projIcc_of_mem hT hs_mem]
  have hp_ext_deriv : ∀ t ∈ Icc 0 T, HasDerivAt p_ext (-((A t).adjoint (p_ext t)) - 0) t := by
    intro t ht
    have hTr := intervalIntegral.integral_hasDerivAt_right (hG_ext.intervalIntegrable T t)
      (hG_ext.stronglyMeasurableAtFilter volume (𝓝 t)) hG_ext.continuousAt
    have hd : HasDerivAt p_ext (-G_ext t) t :=
      (hTr.neg.const_add p_T).congr_of_eventuallyEq
        (Eventually.of_forall fun r ↦ by dsimp [p_ext]; rw [intervalIntegral.integral_symm T r])
    exact (show -G_ext t = -((A t).adjoint (p_ext t)) - 0 by
      simp [G_ext, Set.projIcc_of_mem hT ht, hp_ext_eq ht]) ▸ hd
  obtain ⟨hy0, hy_cont, -, hy_dIoo, -⟩ := nodeStateVariation_spec huParam hT hγ hx₀ θ v
  have hcd := continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu
  have hgrad := continuousOn_paramGradient_slice (T := T) huParam θ
  have hB_cont : ContinuousOn (fun s ↦ B s v) (Icc 0 T) :=
    ((hgrad.inner (𝕜 := ℝ) (continuousOn_const (c := v))).smul hcd).congr fun s _ ↦ by simp [B]
  have hadj := Dynamics.adjoint_variational_identity (H := EuclideanSpace ℝ (Fin 3))
    (U := EuclideanSpace ℝ (Fin m)) (a := 0) (b := T) (g_x := 0) (p := p_ext)
    (y := nodeStateVariation β γ T x₀ uParam θ v) (g_f := p_T) (δu := fun _ ↦ v) (F_y := ∅)
    hT hA (continuousOn_const (c := 0)) hp_ext_deriv (by simp [p_ext]) hy0 hy_cont
    (hB_cont.intervalIntegrable_of_Icc (μ := volume) hT)
    (fun t ht ↦ by simpa [B] using hy_dIoo t ht.1)
  simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, zero_add] at hadj
  rw [hadj]
  let L_v : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap).flip v
  have hint_vec : IntervalIntegrable (fun s ↦
      inner ℝ (p s) (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
        gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    ((hp_cont.inner (𝕜 := ℝ) hcd).smul hgrad).intervalIntegrable_of_Icc (μ := volume) hT
  have hcomm := L_v.intervalIntegral_comp_comm hint_vec
  have hrhs : inner ℝ (∫ s in 0..T,
        inner ℝ (p s) (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ) v =
      L_v (∫ s in 0..T,
        inner ℝ (p s) (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ) := rfl
  rw [show nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ = p from rfl, hrhs, ← hcomm]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hs_mem : s ∈ Icc 0 T := uIcc_of_le hT ▸ hs
  have hl : L_v (inner ℝ (p s) (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
      gradient (fun θ' ↦ uParam θ' s) θ) =
      inner ℝ (inner ℝ (p s) (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
        gradient (fun θ' ↦ uParam θ' s) θ) v := rfl
  rw [hl, hp_ext_eq hs_mem]
  simp only [B, ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  ring

/-- **Fréchet differentiability of the terminal state map**
$\theta' \mapsto \mathbf{x}_{\theta'}(T)$ at $\theta$ with derivative
`nodeTerminalStateFDeriv β γ T x₀ uParam θ` ($v \mapsto \mathbf{y}_v(T)$). -/
theorem hasFDerivAt_nodeForwardTraj_terminal (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2)) :
    HasFDerivAt (fun θ' ↦ nodeForwardTraj β γ T x₀ uParam θ' T)
      (nodeTerminalStateFDeriv β γ T x₀ uParam θ) θ := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun c₀ hc₀ ↦ ?_
  have hdθ_cont := continuous_uParamPartialFDeriv huParam
  have hu_θ : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have h1u_cont : ContinuousOn (fun s ↦ 1 - uParam θ s) (Icc 0 T) :=
    (continuousOn_const (c := (1 : ℝ))).sub hu_θ
  obtain ⟨M_u, hM_u⟩ := isCompact_Icc.exists_bound_of_continuousOn h1u_cont
  let K₁ : ℝ := max M_u 0
  have hK₁_nn : 0 ≤ K₁ := le_max_right M_u 0
  have h1u_le : ∀ s ∈ Icc 0 T, |1 - uParam θ s| ≤ K₁ := fun s hs ↦ by
    simpa only [Real.norm_eq_abs] using (hM_u s hs).trans (le_max_left M_u 0)
  obtain ⟨M_du, hM_du⟩ := ((isCompact_closedBall θ 1).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hdθ_cont.continuousOn
  let L_u : ℝ := max M_du 0 + 1
  have hLu_nn : 0 ≤ L_u := by positivity
  let L_f : ℝ := 4 * |β| * K₁ + 2 * |γ|
  have hLf_nn : 0 ≤ L_f := by positivity
  let A := fun s ↦ sirStateJacobian β γ (nodeForwardTraj β γ T x₀ uParam θ s) (uParam θ s)
  have hA_cont : ContinuousOn A (Icc 0 T) := continuousOn_nodeJacobian hT hγ hx₀ hu_θ
  obtain ⟨M_A, hM_A⟩ := isCompact_Icc.exists_bound_of_continuousOn hA_cont
  let K_A : ℝ := max M_A 0
  have hKA_nn : 0 ≤ K_A := le_max_right M_A 0
  have hA_le : ∀ s ∈ Icc 0 T, ‖A s‖ ≤ K_A := fun s hs ↦ (hM_A s hs).trans (le_max_left M_A 0)
  let C_x : ℝ := 2 * |β| * L_u * T * Real.exp (T * L_f)
  let C_quad : ℝ := 2 * |β| * (K₁ * C_x ^ 2 + 2 * L_u * C_x)
  let E_A : ℝ := Real.exp (T * K_A)
  have hEA_pos : 0 < E_A := Real.exp_pos _
  let ε₁ : ℝ := c₀ / (2 * (T * (2 * |β|) * E_A + 1))
  have hε₁_pos : 0 < ε₁ := by positivity
  let Ω_ε : Set (EuclideanSpace ℝ (Fin m) × ℝ) :=
    (fun q ↦ ‖uParamPartialFDeriv uParam q.1 q.2 - uParamPartialFDeriv uParam θ q.2‖) ⁻¹' Iio ε₁
  have hΩ_open : IsOpen Ω_ε := isOpen_Iio.preimage
    ((hdθ_cont.sub (hdθ_cont.comp (continuous_const.prodMk continuous_snd))).norm)
  obtain ⟨U₁, V₁, hU₁_open, -, hθU₁, hTV₁, hU₁V₁⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_Icc (a := (0 : ℝ)) (b := T)) hΩ_open (by
      rintro ⟨θ', s⟩ ⟨hθ', _⟩
      have hθ_eq : θ' = θ := mem_singleton_iff.mp hθ'
      change ‖uParamPartialFDeriv uParam θ' s - uParamPartialFDeriv uParam θ s‖ < ε₁
      rw [hθ_eq, sub_self, norm_zero]; exact hε₁_pos)
  obtain ⟨r₁, hr₁, hr₁U⟩ := Metric.isOpen_iff.mp hU₁_open θ (hθU₁ (mem_singleton θ))
  let δ : ℝ := min (min r₁ 1) (c₀ / (2 * (T * C_quad * E_A + 1)))
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin m)) hδ_pos] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_r1 : ‖h‖ < r₁ := hh.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hh_le1 : ‖h‖ ≤ 1 := hh.le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hh_quad : ‖h‖ ≤ c₀ / (2 * (T * C_quad * E_A + 1)) := hh.le.trans (min_le_right _ _)
  have hdu_rem : ∀ s ∈ Icc 0 T,
      |uParam (θ + h) s - uParam θ s - uParamPartialFDeriv uParam θ s h| ≤ ε₁ * ‖h‖ := by
    intro s hs
    have hu_d : ∀ θ' ∈ ball θ r₁,
        HasFDerivWithinAt (fun θ'' ↦ uParam θ'' s) (uParamPartialFDeriv uParam θ' s)
          (ball θ r₁) θ' := fun θ' _ ↦
      (hasFDerivAt_uParam_param huParam θ' s).hasFDerivWithinAt
    have hu_b : ∀ θ' ∈ ball θ r₁,
        ‖uParamPartialFDeriv uParam θ' s - uParamPartialFDeriv uParam θ s‖ ≤ ε₁ := by
      intro θ' hθ'
      have hmem : (θ', s) ∈ Ω_ε := hU₁V₁ (mk_mem_prod (hr₁U hθ') (hTV₁ hs))
      simp only [Ω_ε, Set.mem_preimage, Set.mem_Iio] at hmem
      exact le_of_lt hmem
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' hu_d hu_b (convex_ball θ r₁)
      (mem_ball_self hr₁) (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh_r1)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hdu_lip : ∀ s ∈ Icc 0 T, |uParam (θ + h) s - uParam θ s| ≤ L_u * ‖h‖ := by
    intro s hs
    have hu_d : ∀ θ' ∈ closedBall θ 1,
        HasFDerivWithinAt (fun θ'' ↦ uParam θ'' s) (uParamPartialFDeriv uParam θ' s)
          (closedBall θ 1) θ' := fun θ' _ ↦
      (hasFDerivAt_uParam_param huParam θ' s).hasFDerivWithinAt
    have hu_b : ∀ θ' ∈ closedBall θ 1, ‖uParamPartialFDeriv uParam θ' s‖ ≤ L_u := fun θ' hθ' ↦
      (hM_du (θ', s) (mk_mem_prod hθ' hs)).trans
        ((le_max_left M_du 0).trans (by dsimp [L_u]; linarith))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hu_d hu_b
      (convex_closedBall θ 1) (mem_closedBall_self zero_le_one)
      (by rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]; exact hh_le1)
    rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt
    exact hmvt
  have hu_θh : ContinuousOn (uParam (θ + h)) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let x₁ := nodeForwardTraj β γ T x₀ uParam (θ + h)
  let x₀_traj := nodeForwardTraj β γ T x₀ uParam θ
  have hx₁_mem := nodeForwardTraj_mem_probSimplex (β := β) hT hγ hx₀ hu_θh
  have hx₀_mem := nodeForwardTraj_mem_probSimplex (β := β) hT hγ hx₀ hu_θ
  have hx₁_cont := continuousOn_nodeForwardTraj (β := β) hT hγ hx₀ hu_θh
  have hx₀_cont := continuousOn_nodeForwardTraj (β := β) hT hγ hx₀ hu_θ
  have hx₁_int := (isCaratheodorySIRSolution_sirTraj (β := β) (γ := γ) hT hγ hx₀
    hu_θh.integrableOn_Icc).eq_add_intervalIntegral hT hu_θh.integrableOn_Icc
  have hx₀_int := (isCaratheodorySIRSolution_sirTraj (β := β) (γ := γ) hT hγ hx₀
    hu_θ.integrableOn_Icc).eq_add_intervalIntegral hT hu_θ.integrableOn_Icc
  have hf1_cont : ContinuousOn (fun s ↦ sirField β γ (x₁ s) (uParam (θ + h) s)) (Icc 0 T) :=
    (continuous_sirField β γ).comp_continuousOn (hx₁_cont.prodMk hu_θh)
  have hf0_cont : ContinuousOn (fun s ↦ sirField β γ (x₀_traj s) (uParam θ s)) (Icc 0 T) :=
    (continuous_sirField β γ).comp_continuousOn (hx₀_cont.prodMk hu_θ)
  have hx_sub_eq : ∀ r ∈ Icc 0 T, x₁ r - x₀_traj r =
      ∫ s in 0..r, (sirField β γ (x₁ s) (uParam (θ + h) s) -
        sirField β γ (x₀_traj s) (uParam θ s)) := fun r hr ↦ by
    dsimp only [x₁, x₀_traj]
    rw [nodeForwardTraj_def, nodeForwardTraj_def, hx₁_int r hr, hx₀_int r hr,
      add_sub_add_left_eq_sub, ← nodeForwardTraj_def, ← nodeForwardTraj_def]
    symm
    exact intervalIntegral.integral_sub
      ((hf1_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
      ((hf0_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
  have hx_lip : ∀ t ∈ Icc 0 T, ‖x₁ t - x₀_traj t‖ ≤ C_x * ‖h‖ := fun t ht ↦ by
    have hb := norm_le_of_eq_integral_linear_bound hT hLf_nn (by positivity)
      (hx₁_cont.sub hx₀_cont) hx_sub_eq (fun _ _ s hs ↦
        (norm_sirField_sub_le_of_probSimplex β γ (hx₀_mem s hs) (hx₁_mem s hs) _ _).trans
          (add_le_add (mul_le_mul_of_nonneg_right (by
            dsimp [L_f]; linarith [mul_le_mul_of_nonneg_left (h1u_le s hs)
              (by positivity : (0 : ℝ) ≤ 4 * |β|)]) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hdu_lip s hs) (by positivity)))) t ht
    exact hb.trans (le_of_eq (by dsimp [C_x]; ring))
  let y_h := nodeStateVariation β γ T x₀ uParam θ h
  obtain ⟨-, hy_cont, hy_int, -, -⟩ := nodeStateVariation_spec huParam hT hγ hx₀ θ h
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ x₁ t - x₀_traj t - y_h t
  have hy_rhs_cont : ContinuousOn (fun s ↦ A s (y_h s) +
      inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) h • sirControlDeriv β (x₀_traj s)) (Icc 0 T) :=
    (hA_cont.clm_apply hy_cont).add
      (((continuousOn_paramGradient_slice huParam θ).inner (𝕜 := ℝ)
        (continuousOn_const (c := h))).smul (continuousOn_nodeControlDeriv hT hγ hx₀ hu_θ))
  have hw_eq : ∀ r ∈ Icc 0 T, w r = ∫ s in 0..r,
      (sirField β γ (x₁ s) (uParam (θ + h) s) - sirField β γ (x₀_traj s) (uParam θ s) -
        (A s (y_h s) + inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) h •
          sirControlDeriv β (x₀_traj s))) := fun r hr ↦ by
    dsimp only [w, y_h]
    rw [hx_sub_eq r hr, hy_int r hr]
    symm
    exact intervalIntegral.integral_sub
      (((hf1_cont.sub hf0_cont).mono
        (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
      ((hy_rhs_cont.mono (Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc (μ := volume) hr.1)
  have hwT := norm_le_of_eq_integral_linear_bound (M := C_quad * ‖h‖ ^ 2 + 2 * |β| * ε₁ * ‖h‖)
    hT hKA_nn (by positivity) ((hx₁_cont.sub hx₀_cont).sub hy_cont) hw_eq
    (fun _ _ s hs ↦ by
      let rem₁ := sirField β γ (x₁ s) (uParam (θ + h) s) - sirField β γ (x₀_traj s) (uParam θ s) -
        sirJointFDeriv β γ (x₀_traj s) (uParam θ s)
          (x₁ s - x₀_traj s, uParam (θ + h) s - uParam θ s)
      let rem₂ := (uParam (θ + h) s - uParam θ s - uParamPartialFDeriv uParam θ s h) •
        sirControlDeriv β (x₀_traj s)
      have hsplit : sirField β γ (x₁ s) (uParam (θ + h) s) -
          sirField β γ (x₀_traj s) (uParam θ s) -
          (A s (y_h s) + inner ℝ (gradient (fun θ' ↦ uParam θ' s) θ) h •
            sirControlDeriv β (x₀_traj s)) = A s (w s) + rem₁ + rem₂ := by
        rw [inner_gradient_left, (hasFDerivAt_uParam_param huParam θ s).fderiv]
        simp only [w, A, rem₁, rem₂, sirJointFDeriv_apply, map_sub, sub_smul]; abel
      have hAw : ‖A s (w s)‖ ≤ K_A * ‖w s‖ :=
        ((A s).le_opNorm (w s)).trans (mul_le_mul_of_nonneg_right (hA_le s hs) (norm_nonneg _))
      have hrem₁ : ‖rem₁‖ ≤ C_quad * ‖h‖ ^ 2 := by
        have htay := norm_sirField_taylor_remainder_le β γ (hx₀_mem s hs) (hx₁_mem s hs)
          (uParam θ s) (uParam (θ + h) s)
        have hxs := hx_lip s hs
        have hsq : |1 - uParam θ s| * ‖x₁ s - x₀_traj s‖ ^ 2 ≤ K₁ * (C_x * ‖h‖) ^ 2 :=
          mul_le_mul (h1u_le s hs) (pow_le_pow_left₀ (norm_nonneg _) hxs 2) (sq_nonneg _) hK₁_nn
        have hpr : 2 * |uParam (θ + h) s - uParam θ s| * ‖x₁ s - x₀_traj s‖ ≤
            2 * (L_u * ‖h‖) * (C_x * ‖h‖) :=
          mul_le_mul (by linarith [hdu_lip s hs]) hxs (norm_nonneg _) (by positivity)
        exact htay.trans ((mul_le_mul_of_nonneg_left (add_le_add hsq hpr) (by positivity)).trans_eq
          (by dsimp [C_quad]; ring))
      have hrem₂ : ‖rem₂‖ ≤ 2 * |β| * ε₁ * ‖h‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (hdu_rem s hs) (norm_sirControlDeriv_le_of_probSimplex β (hx₀_mem s hs))
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      rw [hsplit]
      change ‖A s (w s) + rem₁ + rem₂‖ ≤ K_A * ‖w s‖ + (C_quad * ‖h‖ ^ 2 + 2 * |β| * ε₁ * ‖h‖)
      linarith [norm_add_le (A s (w s) + rem₁) rem₂, norm_add_le (A s (w s)) rem₁,
        hAw, hrem₁, hrem₂]) T ⟨hT, le_rfl⟩
  rw [nodeTerminalStateFDeriv_apply hT hγ hx₀ huParam θ h]
  change ‖w T‖ ≤ c₀ * ‖h‖
  have h1 : T * C_quad * E_A * ‖h‖ ≤ c₀ / 2 := by
    have hden : 0 < T * C_quad * E_A + 1 := by positivity
    have hmul : (T * C_quad * E_A + 1) * ‖h‖ ≤ c₀ / 2 :=
      (mul_le_mul_of_nonneg_left hh_quad hden.le).trans_eq (by field_simp [hden.ne'])
    nlinarith [norm_nonneg h]
  have h2 : T * (2 * |β|) * E_A * ε₁ ≤ c₀ / 2 := by
    have hden : 0 < T * (2 * |β|) * E_A + 1 := by positivity
    have heq : (T * (2 * |β|) * E_A + 1) * ε₁ = c₀ / 2 := by dsimp [ε₁]; field_simp [hden.ne']
    nlinarith [hε₁_pos]
  exact (hwT.trans_eq (by dsimp [E_A]; ring)).trans
    ((mul_le_mul_of_nonneg_right (add_le_add h1 h2) (norm_nonneg h)).trans_eq (by ring))

/-- Exact parameter gradient of the terminal incidence term
$\theta' \mapsto S(0) - S_{\theta'}(T)$ paired with `nodeStateAdjoint`. -/
theorem hasGradientAt_nodeTerminalLoss (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2)) :
    HasGradientAt (fun θ' ↦ x₀ 0 - nodeForwardTraj β γ T x₀ uParam θ' T 0)
      (∫ s in 0..T,
        inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_sirTerminalLoss x₀
    (nodeForwardTraj β γ T x₀ uParam θ T)).hasFDerivAt.comp θ
    (hasFDerivAt_nodeForwardTraj_terminal hT hγ hx₀ huParam)).congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
    nodeTerminalStateFDeriv_apply hT hγ hx₀ huParam θ v]
  exact inner_terminal_nodeStateVariation_eq_integral (sirVec (-1) 0 0) hT hγ hx₀ huParam θ v

/-- Exact parameter gradient of $\theta' \mapsto \lambda \int_0^T c(u_{\theta'}(s))\,ds$ on
`admissibleParamSet uParam D T`. -/
theorem hasGradientAt_nodeRunningCost (hT : 0 ≤ T) (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    HasGradientAt (fun θ' ↦ lam * ∫ s in 0..T, c (uParam θ' s))
      (∫ s in 0..T, (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) θ := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_admissibleParamSet hOpen huParam.continuous).mem_nhds hθ)
  let F : EuclideanSpace ℝ (Fin m) → ℝ → ℝ := fun θ' s ↦ c (uParam θ' s)
  let F' : EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun θ' s ↦ deriv c (uParam θ' s) • uParamPartialFDeriv uParam θ' s
  have hdc_on : ContinuousOn (deriv c) D := hc.continuousOn_deriv_of_isOpen hOpen le_rfl
  have hF'_cont : ContinuousOn (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ ‖F' q.1 q.2‖)
      (closedBall θ r ×ˢ Icc 0 T) :=
    ((hdc_on.comp huParam.continuous.continuousOn
      (fun (q : EuclideanSpace ℝ (Fin m) × ℝ) (hq : q ∈ closedBall θ r ×ˢ Icc 0 T) ↦
        (mem_admissibleParamSet_iff.mp (hr_sub hq.1) q.2 hq.2).1)).smul
      (continuous_uParamPartialFDeriv huParam).continuousOn).norm
  obtain ⟨B, hB⟩ := ((isCompact_closedBall θ r).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := T))).exists_bound_of_continuousOn hF'_cont
  have hball_nhds : ball θ r ∈ 𝓝 θ := ball_mem_nhds θ hr_pos
  have hF_cont_ball : ∀ θ' ∈ ball θ r, ContinuousOn (F θ') (Icc 0 T) := fun θ' hθ' ↦
    hc.continuousOn.comp
      ((huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      fun s hs ↦ (mem_admissibleParamSet_iff.mp (hr_sub (ball_subset_closedBall hθ')) s hs).1
  have hF_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (F θ') (volume.restrict (Set.uIoc 0 T)) := by
    filter_upwards [hball_nhds] with θ' hθ'; rw [Set.uIoc_of_le hT]
    exact ((hF_cont_ball θ' hθ').mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hF'0_cont : ContinuousOn (F' θ) (Icc 0 T) :=
    (hdc_on.comp ((huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      fun s hs ↦ (mem_admissibleParamSet_iff.mp hθ s hs).1).smul
      (((continuous_uParamPartialFDeriv huParam).comp
        (continuous_const.prodMk continuous_id)).continuousOn)
  have hF'_meas : AEStronglyMeasurable (F' θ) (volume.restrict (Set.uIoc 0 T)) := by
    rw [Set.uIoc_of_le hT]
    exact (hF'0_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have h_bound : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 T), ∀ θ' ∈ ball θ r, ‖F' θ' s‖ ≤ B := by
    rw [Set.uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs θ' hθ'
    simpa [Real.norm_eq_abs, abs_norm] using
      hB (θ', s) (mk_mem_prod (ball_subset_closedBall hθ') (Ioc_subset_Icc_self hs))
  have h_diff : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 T),
      ∀ θ' ∈ ball θ r, HasFDerivAt (F · s) (F' θ' s) θ' := by
    rw [Set.uIoc_of_le hT]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs θ' hθ'
    have hu_mem :=
      (mem_admissibleParamSet_iff.mp (hr_sub (ball_subset_closedBall hθ')) s
        (Ioc_subset_Icc_self hs)).1
    exact ((hc.contDiffAt (hOpen.mem_nhds hu_mem)).differentiableAt
      one_ne_zero).hasDerivAt.comp_hasFDerivAt θ' (hasFDerivAt_uParam_param huParam θ' s)
  have hint_fd := (hasFDerivAt_integral_of_dominated_of_fderiv_le'' hball_nhds hF_meas
    ((hF_cont_ball θ (mem_ball_self hr_pos)).intervalIntegrable_of_Icc (μ := volume) hT)
    hF'_meas h_bound intervalIntegrable_const h_diff).const_mul lam
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hint_fd.congr_fderiv ?_
  have hdc0 : ContinuousOn (fun s ↦ deriv c (uParam θ s)) (Icc 0 T) :=
    hdc_on.comp ((huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn)
      fun s hs ↦ (mem_admissibleParamSet_iff.mp hθ s hs).1
  have hint_g : IntervalIntegrable
      (fun s ↦ (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    ((continuousOn_const.mul hdc0).smul
      (continuousOn_paramGradient_slice huParam θ)).intervalIntegrable_of_Icc (μ := volume) hT
  ext v
  let L_v : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m))).toContinuousLinearMap).flip v
  have hcomm := L_v.intervalIntegral_comp_comm hint_g
  have hv_comm := ((ContinuousLinearMap.apply ℝ ℝ v).intervalIntegral_comp_comm
    (hF'0_cont.intervalIntegrable_of_Icc (μ := volume) hT)).symm
  change lam * ((ContinuousLinearMap.apply ℝ ℝ v) (∫ s in 0..T, F' θ s)) = L_v (∫ s in 0..T, _)
  rw [← hcomm, hv_comm, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hl : L_v ((lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) =
      inner ℝ ((lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) v := rfl
  rw [hl]
  simp only [ContinuousLinearMap.apply_apply, F', smul_apply, smul_eq_mul, inner_smul_left,
    RCLike.conj_to_real, inner_gradient_left, (hasFDerivAt_uParam_param huParam θ s).fderiv]
  ring

/-- **Repaired Bolza Neural ODE Adjoint Gradient Theorem (`HasGradientAt` form)**: at every
admissible parameter $\theta \in \mathrm{admissibleParamSet}(u, D, T)$, the reduced SIR objective
$\ell(\theta) = J(\mathbf{x}_\theta, u_\theta)$ has Euclidean gradient $\mathbf{a}_\theta(0)$. -/
theorem hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    HasGradientAt (nodeLoss β γ lam T c x₀ uParam)
      (bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0) θ := by
  have hterm := hasGradientAt_nodeTerminalLoss (β := β) (γ := γ) hT hγ hx₀ huParam (θ := θ)
  have hrun := hasGradientAt_nodeRunningCost (lam := lam) hT hOpen hc huParam hθ
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hp := continuousOn_nodeStateAdjoint (β := β) hT hγ hx₀ hu
  have hcd := continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu
  have hgrad := continuousOn_paramGradient_slice (T := T) huParam θ
  have hdc : ContinuousOn (fun s ↦ deriv c (uParam θ s)) (Icc 0 T) :=
    (hc.continuousOn_deriv_of_isOpen hOpen le_rfl).comp hu fun s hs ↦
      (mem_admissibleParamSet_iff.mp hθ s hs).1
  have hi1 : IntervalIntegrable (fun s ↦
      inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
        (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
        gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    ((hp.inner (𝕜 := ℝ) hcd).smul hgrad).intervalIntegrable_of_Icc (μ := volume) hT
  have hi2 : IntervalIntegrable (fun s ↦
      (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    (((continuousOn_const (c := lam)).mul hdc).smul
      hgrad).intervalIntegrable_of_Icc (μ := volume) hT
  have hsum_grad : (∫ s in 0..T,
        inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ) +
      (∫ s in 0..T, (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) =
      bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0 := by
    rw [← intervalIntegral.integral_add hi1 hi2, bolzaNodeParamAdjoint_def]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [add_comm, add_smul]
  rw [← hsum_grad, hasGradientAt_iff_hasFDerivAt, map_add]
  exact (hterm.hasFDerivAt.add hrun.hasFDerivAt).congr_of_eventuallyEq
    (Eventually.of_forall fun θ' ↦ nodeLoss_apply β γ lam T c x₀ uParam θ')

/-- **Repaired Bolza Neural ODE Adjoint Gradient Identity**:
$\nabla_\theta \ell(\theta) = \mathbf{a}_\theta(0)$. -/
theorem gradient_nodeLoss_eq_bolzaNodeParamAdjoint_zero
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    gradient (nodeLoss β γ lam T c x₀ uParam) θ =
      bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0 :=
  (hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero hT hγ hx₀ hOpen hc huParam hθ).gradient

/-- Specialization of `hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero` to `dnnControl`. -/
theorem hasGradientAt_dnnNodeLoss {θ : EuclideanSpace ℝ (Fin dnnParamDim)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (hθ : θ ∈ admissibleParamSet dnnControl D T) :
    HasGradientAt (nodeLoss β γ lam T c x₀ dnnControl)
      (bolzaNodeParamAdjoint β γ lam T c x₀ dnnControl θ 0) θ :=
  hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero hT hγ hx₀ hOpen hc contDiff_dnnControl_one
    hθ

/-- Specialization of `gradient_nodeLoss_eq_bolzaNodeParamAdjoint_zero` to `dnnControl`. -/
theorem gradient_dnnNodeLoss {θ : EuclideanSpace ℝ (Fin dnnParamDim)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (hθ : θ ∈ admissibleParamSet dnnControl D T) :
    gradient (nodeLoss β γ lam T c x₀ dnnControl) θ =
      bolzaNodeParamAdjoint β γ lam T c x₀ dnnControl θ 0 :=
  (hasGradientAt_dnnNodeLoss hT hγ hx₀ hOpen hc hθ).gradient

/-- Single Neural ODE gradient descent update
$\theta \leftarrow \theta - \mu\,\mathbf{a}_\theta(0)$. -/
noncomputable def nodeGradStep (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  θ - μ • bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0

theorem nodeGradStep_def (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (μ : ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    nodeGradStep β γ lam T c x₀ uParam μ θ =
      θ - μ • bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0 := by rfl

/-- $K$-iteration Neural ODE gradient descent sequence starting from $\theta_0$. -/
noncomputable def nodeGradIter (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (μ : ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  (nodeGradStep β γ lam T c x₀ uParam μ)^[K] θ₀

@[simp, grind =]
theorem nodeGradIter_zero (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (μ : ℝ) (θ₀ : EuclideanSpace ℝ (Fin m)) :
    nodeGradIter β γ lam T c x₀ uParam μ 0 θ₀ = θ₀ := by rfl

@[simp, grind =]
theorem nodeGradIter_succ (β γ lam T : ℝ) (c : ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (μ : ℝ) (K : ℕ) (θ₀ : EuclideanSpace ℝ (Fin m)) :
    nodeGradIter β γ lam T c x₀ uParam μ (K + 1) θ₀ =
      nodeGradStep β γ lam T c x₀ uParam μ (nodeGradIter β γ lam T c x₀ uParam μ K θ₀) :=
  Function.iterate_succ_apply' (nodeGradStep β γ lam T c x₀ uParam μ) K θ₀

/-- **Strict first-order descent of the Neural ODE gradient update**: whenever
$\mathbf{a}_\theta(0) \ne \mathbf{0}$, small positive step sizes $\mu \in (0, \mu_0)$ preserve
admissibility and strictly decrease `nodeLoss`. -/
theorem exists_pos_step_nodeLoss_strict_decrease
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T)
    (hne : bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0 ≠ 0) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀,
      nodeGradStep β γ lam T c x₀ uParam μ θ ∈ admissibleParamSet uParam D T ∧
      nodeLoss β γ lam T c x₀ uParam (nodeGradStep β γ lam T c x₀ uParam μ θ) <
        nodeLoss β γ lam T c x₀ uParam θ := by
  let g := bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0
  have hgnorm_sq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hgrad :=
    hasGradientAt_nodeLoss_eq_bolzaNodeParamAdjoint_zero (β := β) (lam := lam)
      hT hγ hx₀ hOpen hc huParam hθ
  let φ : ℝ → EuclideanSpace ℝ (Fin m) := fun μ ↦ nodeGradStep β γ lam T c x₀ uParam μ θ
  have hφ_cont : Continuous φ := continuous_const.sub (continuous_id.smul continuous_const)
  have hφ0 : φ 0 = θ := by simp [φ, nodeGradStep]
  have hadm_nhds : φ ⁻¹' admissibleParamSet uParam D T ∈ 𝓝 (0 : ℝ) :=
    hφ_cont.continuousAt.preimage_mem_nhds
      (hφ0.symm ▸ (isOpen_admissibleParamSet hOpen huParam.continuous).mem_nhds hθ)
  have hφ_deriv : HasDerivAt φ (-g) 0 := by
    simpa only [one_smul] using
      (((hasDerivAt_id (0 : ℝ)).smul_const g).neg.const_add θ).congr_of_eventuallyEq
        (Eventually.of_forall fun μ ↦ by simp [φ, nodeGradStep, g, sub_eq_add_neg])
  have hgrad0 : HasFDerivAt (nodeLoss β γ lam T c x₀ uParam)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m)) g) (φ 0) :=
    hφ0.symm ▸ hgrad.hasFDerivAt
  have hcomp : HasDerivAt (fun μ ↦ nodeLoss β γ lam T c x₀ uParam (φ μ)) (-(‖g‖ ^ 2)) 0 :=
    (hgrad0.comp_hasDerivAt 0 hφ_deriv).congr_deriv
      (by simp [InnerProductSpace.toDual_apply_apply])
  have hlo := (hasDerivAt_iff_isLittleO.mp hcomp).bound (half_pos hgnorm_sq)
  obtain ⟨μ₀, hμ₀_pos, hμ₀⟩ := Metric.mem_nhds_iff.mp (Filter.Eventually.and hadm_nhds hlo)
  refine ⟨μ₀, hμ₀_pos, fun μ hμ ↦ ?_⟩
  obtain ⟨hadm_μ, hbd_μ⟩ := hμ₀ (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hμ.1]; exact hμ.2)
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hμ.1, hφ0] at hbd_μ
  exact ⟨hadm_μ, by nlinarith [(le_abs_self _).trans hbd_μ, hμ.1, hgnorm_sq]⟩

theorem exists_pos_step_dnnNodeLoss_strict_decrease {θ : EuclideanSpace ℝ (Fin dnnParamDim)}
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (hθ : θ ∈ admissibleParamSet dnnControl D T)
    (hne : bolzaNodeParamAdjoint β γ lam T c x₀ dnnControl θ 0 ≠ 0) :
    ∃ μ₀ > 0, ∀ μ ∈ Ioo 0 μ₀,
      nodeGradStep β γ lam T c x₀ dnnControl μ θ ∈ admissibleParamSet dnnControl D T ∧
      nodeLoss β γ lam T c x₀ dnnControl (nodeGradStep β γ lam T c x₀ dnnControl μ θ) <
        nodeLoss β γ lam T c x₀ dnnControl θ :=
  exists_pos_step_nodeLoss_strict_decrease hT hγ hx₀ hOpen hc contDiff_dnnControl_one hθ hne

end BolzaAdjointAndGradient

/-! ### Section 4: Literal Mayer-Only Adjoint and Explicit Counterexample on `dnnControl` -/

section LiteralAdjointAndCounterexample

variable {m : ℕ} {β γ lam T : ℝ} {c : ℝ → ℝ} {D : Set ℝ} {x₀ : EuclideanSpace ℝ (Fin 3)}
  {uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ} {θ : EuclideanSpace ℝ (Fin m)}

/-- Literal Mayer-only parameter adjoint $\mathbf{a}_{\mathrm{lit}} : \mathbb{R} \to \mathbb{R}^m$
solving $\dot{\mathbf{a}}_{\mathrm{lit}}(t) =
-\langle \mathbf{p}(t), \partial_u f(\mathbf{x}_\theta(t), u_\theta(t)) \rangle\,
\nabla_\theta u_\theta(t)$ with $\mathbf{a}_{\mathrm{lit}}(T) = \mathbf{0}$ and terminal state
costate $\mathbf{p}(T) = p_T$. -/
noncomputable def literalNodeParamAdjoint (p_T : EuclideanSpace ℝ (Fin 3))
    (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  ∫ s in t..T,
    inner ℝ (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s)
      (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
      gradient (fun θ' ↦ uParam θ' s) θ

theorem literalNodeParamAdjoint_def (p_T : EuclideanSpace ℝ (Fin 3))
    (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    literalNodeParamAdjoint p_T β γ T x₀ uParam θ t =
      ∫ s in t..T,
        inner ℝ (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ := by rfl

@[simp, grind =]
theorem literalNodeParamAdjoint_terminal (p_T : EuclideanSpace ℝ (Fin 3))
    (β γ T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 3))
    (uParam : EuclideanSpace ℝ (Fin m) → ℝ → ℝ) (θ : EuclideanSpace ℝ (Fin m)) :
    literalNodeParamAdjoint p_T β γ T x₀ uParam θ T = 0 := by
  simp [literalNodeParamAdjoint]

theorem hasDerivWithinAt_literalNodeParamAdjoint (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2)) :
    ∀ t ∈ Icc 0 T, HasDerivWithinAt (literalNodeParamAdjoint p_T β γ T x₀ uParam θ)
      (-(inner ℝ (nodeStateAdjointWithTerminal p_T β γ T x₀ uParam θ t)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ t)) •
          gradient (fun θ' ↦ uParam θ' t) θ)) (Icc 0 T) t := by
  intro t ht
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  exact hasDerivWithinAt_integral_Icc_left hT
    (((continuousOn_nodeStateAdjointWithTerminal p_T hT hγ hx₀ hu).inner (𝕜 := ℝ)
      (continuousOn_nodeControlDeriv hT hγ hx₀ hu)).smul
      (continuousOn_paramGradient_slice huParam θ)) ht

theorem literalNodeParamAdjoint_neg (p_T : EuclideanSpace ℝ (Fin 3))
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hu : ContinuousOn (uParam θ) (Icc 0 T)) :
    EqOn (literalNodeParamAdjoint (-p_T) β γ T x₀ uParam θ)
      (fun t ↦ -literalNodeParamAdjoint p_T β γ T x₀ uParam θ t) (Icc 0 T) := fun t ht ↦ by
  have hneg := nodeStateAdjointWithTerminal_neg p_T (β := β) hT hγ hx₀ hu
  change (∫ s in t..T, _) = -∫ s in t..T, _
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [hneg ⟨ht.1.trans (uIcc_of_le ht.2 ▸ hs).1, (uIcc_of_le ht.2 ▸ hs).2⟩, inner_neg_left,
    neg_smul]

/-- Exact missing running-cost integral separating `bolzaNodeParamAdjoint` from
`literalNodeParamAdjoint` at $p_T = \nabla h(\mathbf{x}_\theta(T)) = [-1, 0, 0]^\top$. -/
theorem bolzaNodeParamAdjoint_sub_literalNodeParamAdjoint
    (hT : 0 ≤ T) (hγ : 0 ≤ γ) (hx₀ : x₀ ∈ probSimplex)
    (hOpen : IsOpen D) (hc : ContDiffOn ℝ 1 c D)
    (huParam : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin m) × ℝ ↦ uParam q.1 q.2))
    (hθ : θ ∈ admissibleParamSet uParam D T) :
    bolzaNodeParamAdjoint β γ lam T c x₀ uParam θ 0 -
        literalNodeParamAdjoint (sirVec (-1) 0 0) β γ T x₀ uParam θ 0 =
      ∫ s in 0..T, (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ := by
  have hu : ContinuousOn (uParam θ) (Icc 0 T) :=
    (huParam.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hp := continuousOn_nodeStateAdjoint (β := β) hT hγ hx₀ hu
  have hcd := continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu
  have hgrad := continuousOn_paramGradient_slice (T := T) huParam θ
  have hdc : ContinuousOn (fun s ↦ deriv c (uParam θ s)) (Icc 0 T) :=
    (hc.continuousOn_deriv_of_isOpen hOpen le_rfl).comp hu fun s hs ↦
      (mem_admissibleParamSet_iff.mp hθ s hs).1
  have hi1 : IntervalIntegrable (fun s ↦
      (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    (((continuousOn_const (c := lam)).mul hdc).smul
      hgrad).intervalIntegrable_of_Icc (μ := volume) hT
  have hi2 : IntervalIntegrable (fun s ↦
      inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
        (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
        gradient (fun θ' ↦ uParam θ' s) θ) volume 0 T :=
    ((hp.inner (𝕜 := ℝ) hcd).smul hgrad).intervalIntegrable_of_Icc (μ := volume) hT
  rw [bolzaNodeParamAdjoint_def, literalNodeParamAdjoint_def, ← nodeStateAdjoint_def]
  have hadd : (∫ s in 0..T,
      (lam * deriv c (uParam θ s) + inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
        (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s))) •
        gradient (fun θ' ↦ uParam θ' s) θ) =
      (∫ s in 0..T, (lam * deriv c (uParam θ s)) • gradient (fun θ' ↦ uParam θ' s) θ) +
        ∫ s in 0..T, inner ℝ (nodeStateAdjoint β γ T x₀ uParam θ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ uParam θ s)) •
          gradient (fun θ' ↦ uParam θ' s) θ := by
    symm
    rw [← intervalIntegral.integral_add hi1 hi2]
    exact intervalIntegral.integral_congr fun s _ ↦ (add_smul _ _ _).symm
  rw [hadd, add_sub_cancel_right]

private lemma abs_mayer_bias_integral_le_three :
    let x₀ := sirVec (4 / 5) (1 / 5) 0
    let θ₀ := constBiasDNNParam (1 / 2)
    |∫ s in (0 : ℝ)..1,
        inner ℝ (nodeStateAdjoint (3 / 10) (1 / 10) 1 x₀ dnnControl θ₀ s)
          (sirControlDeriv (3 / 10)
            (nodeForwardTraj (3 / 10) (1 / 10) 1 x₀ dnnControl θ₀ s))| ≤ 3 := by
  intro x₀ θ₀
  have hx₀ : x₀ ∈ probSimplex :=
    ⟨by simp [x₀]; norm_num, by simp [x₀], by simp [x₀], by simp [x₀]; norm_num⟩
  have hT : (0 : ℝ) ≤ 1 := zero_le_one
  have hγ : (0 : ℝ) ≤ 1 / 10 := by norm_num
  have hu : ContinuousOn (dnnControl θ₀) (Icc 0 1) :=
    (contDiff_dnnControl.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  let p := nodeStateAdjoint (3 / 10) (1 / 10) 1 x₀ dnnControl θ₀
  let x := nodeForwardTraj (3 / 10) (1 / 10) 1 x₀ dnnControl θ₀
  have hp_cont : ContinuousOn p (Icc 0 1) := continuousOn_nodeStateAdjoint hT hγ hx₀ hu
  have hx_mem := nodeForwardTraj_mem_probSimplex (β := 3 / 10) hT hγ hx₀ hu
  let A := fun s ↦ sirStateJacobian (3 / 10) (1 / 10) (x s) (dnnControl θ₀ s)
  have hAdj_le : ∀ s ∈ Icc 0 1, ‖(A s).adjoint (p s)‖ ≤ 1 * ‖p s‖ := by
    intro s hs
    have hxs := hx_mem s hs
    have hp_i (i : Fin 3) : |p s i| ≤ ‖p s‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (p s) i
    have hp10 : |p s 1 - p s 0| ≤ 2 * ‖p s‖ := (abs_sub _ _).trans (by linarith [hp_i 1, hp_i 0])
    have hterm (j : Fin 3) :
        |-(3 / 10 : ℝ) * (p s 1 - p s 0) * (1 - 1 / 2) * x s j| ≤ (3 / 10) * ‖p s‖ := by
      rw [show -(3 / 10 : ℝ) * (p s 1 - p s 0) * (1 - 1 / 2) * x s j =
          -(3 / 20 : ℝ) * ((p s 1 - p s 0) * x s j) by ring, abs_mul, abs_mul,
        show |-(3 / 20 : ℝ)| = 3 / 20 by norm_num]
      have hpx : |p s 1 - p s 0| * |x s j| ≤ 2 * ‖p s‖ :=
        (mul_le_mul hp10 (abs_coord_le_one_of_mem_probSimplex hxs j)
          (abs_nonneg _) (by positivity)).trans_eq (by ring)
      linarith
    rw [show (A s).adjoint (p s) = -(-(A s).adjoint (p s)) from (neg_neg _).symm, norm_neg]
    dsimp only [A]
    rw [dnnControl_constBiasDNNParam, neg_adjoint_sirStateJacobian_apply]
    refine (norm_sirVec_le_add_abs _ _ _).trans ?_
    have hb : |(1 / 10 : ℝ) * p s 1 - (1 / 10) * p s 2| ≤ (2 / 10) * ‖p s‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, show |(1 / 10 : ℝ)| = 1 / 10 by norm_num]
      linarith [hp_i 1, hp_i 2]
    have h1 : |-(3 / 10 : ℝ) * (p s 1 - p s 0) * (1 - 1 / 2) * x s 0 +
        (1 / 10) * p s 1 - (1 / 10) * p s 2| ≤ (1 / 2) * ‖p s‖ := by
      rw [show -(3 / 10 : ℝ) * (p s 1 - p s 0) * (1 - 1 / 2) * x s 0 +
          (1 / 10) * p s 1 - (1 / 10) * p s 2 =
          (-(3 / 10 : ℝ) * (p s 1 - p s 0) * (1 - 1 / 2) * x s 0) +
            ((1 / 10) * p s 1 - (1 / 10) * p s 2) by ring]
      exact (abs_add_le _ _).trans (by linarith [hterm 0])
    rw [abs_zero, add_zero]; linarith [hterm 1, norm_nonneg (p s)]
  have hp_gr : ∀ t ∈ Icc 0 1, ‖p t‖ ≤ 1 + ∫ s in t..1, 1 * ‖p s‖ := by
    intro t ht
    have hp_eq := nodeStateAdjointWithTerminal_eq_add_integral (β := 3 / 10)
      (sirVec (-1) 0 0) hT hγ hx₀ hu t ht
    change ‖nodeStateAdjointWithTerminal (sirVec (-1) 0 0) _ _ _ _ _ _ t‖ ≤ _
    rw [hp_eq]
    have hpt_norm : ‖sirVec (-1) 0 0‖ ≤ 1 := (norm_sirVec_le_add_abs (-1) 0 0).trans (by norm_num)
    have hkp_i : IntervalIntegrable (fun s ↦ 1 * ‖p s‖) volume t 1 :=
      ((continuousOn_const.mul hp_cont.norm).mono
        (Icc_subset_Icc_left ht.1)).intervalIntegrable_of_Icc (μ := volume) ht.2
    exact (norm_add_le _ _).trans (add_le_add hpt_norm
      (intervalIntegral.norm_integral_le_of_norm_le ht.2
        (Eventually.of_forall fun s hs ↦ hAdj_le s ⟨ht.1.trans hs.1.le, hs.2⟩) hkp_i))
  have hp_le3 : ∀ s ∈ Icc 0 1, ‖p s‖ ≤ 3 := fun s hs ↦ by
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right hp_cont.norm
      continuousOn_const.integrableOn_Icc (Eventually.of_forall fun _ ↦ zero_le_one) hp_gr s hs
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, one_mul] at hgr
    have hexp1 : Real.exp (1 - s) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hs.1])
    linarith [Real.exp_one_lt_d9]
  have hint_le : ‖∫ s in (0 : ℝ)..1, inner ℝ (p s) (sirControlDeriv (3 / 10) (x s))‖ ≤
      ∫ s in (0 : ℝ)..1, (3 : ℝ) := by
    refine intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall fun s hs ↦ ?_) intervalIntegrable_const
    have hs1 : s ∈ Icc 0 1 := ⟨hs.1.le, hs.2⟩
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hp_le3 s hs1) (norm_sirControlDeriv_le_of_probSimplex (3 / 10) (hx_mem s hs1))
        (norm_nonneg _) (by norm_num)).trans (by norm_num))
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.norm_eq_abs] at hint_le
  exact hint_le

/-- **Explicit non-degenerate counterexample on the $471$-parameter network `dnnControl`**: at the
supercritical epidemic parameters $\beta = 3/10$, $\gamma = 1/10$ ($\mathfrak{R}_0 = 3$), $T = 1$,
$\lambda = 10$, initial state $\mathbf{x}_0 = [4/5, 1/5, 0]^\top \in \Delta^2$
($\mathfrak{R}_0 S(0) = 12/5 > 1$), barrier cost $c_3$ on $D = (-\infty, 1)$, and admissible
constant-bias network parameter $\theta^* = \theta^*(1/2) \in \mathbb{R}^{471}$, all standing
hypotheses of the paper hold, yet `literalNodeParamAdjoint` fails to equal the true loss gradient
$\nabla_\theta \ell(\theta^*)$ under **both** terminal costate sign conventions
$\mathbf{p}(T) = -\nabla h(\mathbf{x}_{\theta^*}(T)) = [1, 0, 0]^\top$ and
$\mathbf{p}(T) = +\nabla h(\mathbf{x}_{\theta^*}(T)) = [-1, 0, 0]^\top$. -/
theorem literalNodeParamAdjoint_ne_gradient_nodeLoss :
    let β : ℝ := 3 / 10
    let γ : ℝ := 1 / 10
    let lam : ℝ := 10
    let T : ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 3) := sirVec (4 / 5) (1 / 5) 0
    let θ₀ : EuclideanSpace ℝ (Fin dnnParamDim) := constBiasDNNParam (1 / 2)
    let x_T := nodeForwardTraj β γ T x₀ dnnControl θ₀ T
    0 < β ∧ 0 < γ ∧ 0 < lam ∧ 0 < T ∧
      x₀ ∈ probSimplex ∧ 0 < x₀ 0 ∧ 0 < x₀ 1 ∧ 1 < basicReprodNum β γ * x₀ 0 ∧
      IsBarrierCost costC3 (Iio (1 : ℝ)) ∧
      θ₀ ∈ admissibleParamSet dnnControl (Iio (1 : ℝ)) T ∧
      IsClassicalAdmissibleControl T (dnnControl θ₀) ∧
      literalNodeParamAdjoint (-gradient (sirTerminalLoss x₀) x_T)
          β γ T x₀ dnnControl θ₀ 0 ≠
        gradient (nodeLoss β γ lam T costC3 x₀ dnnControl) θ₀ ∧
      literalNodeParamAdjoint (gradient (sirTerminalLoss x₀) x_T)
          β γ T x₀ dnnControl θ₀ 0 ≠
        gradient (nodeLoss β γ lam T costC3 x₀ dnnControl) θ₀ := by
  intro β γ lam T x₀ θ₀ x_T
  have hx₀ : x₀ ∈ probSimplex :=
    ⟨by simp [x₀]; norm_num, by simp [x₀], by simp [x₀], by simp [x₀]; norm_num⟩
  have hθ₀ : θ₀ ∈ admissibleParamSet dnnControl (Iio (1 : ℝ)) T :=
    constBiasDNNParam_mem_admissibleParamSet (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num)
  have hT : 0 ≤ T := by norm_num [T]
  have hγ : 0 ≤ γ := by norm_num [γ]
  have hc1 : ContDiffOn ℝ 1 costC3 (Iio (1 : ℝ)) := contDiffOn_costC3.of_le one_le_two
  have hgrad_eq := gradient_dnnNodeLoss (β := β) (γ := γ) (lam := lam) (T := T) hT hγ hx₀
    isOpen_Iio hc1 hθ₀
  have hsub := bolzaNodeParamAdjoint_sub_literalNodeParamAdjoint (β := β) (γ := γ) (lam := lam)
    (T := T) hT hγ hx₀ isOpen_Iio hc1 contDiff_dnnControl_one hθ₀
  have hdc_half : deriv costC3 (1 / 2) = 1 := by
    rw [deriv_costC3 (by norm_num : (1 / 2 : ℝ) < 1)]; norm_num
  have hrun_coord : (∫ s in (0 : ℝ)..T,
      (lam * deriv costC3 (dnnControl θ₀ s)) • gradient (fun θ' ↦ dnnControl θ' s) θ₀)
      dnnOutputBiasIdx = 10 := by
    have hconst : (fun s : ℝ ↦ (lam * deriv costC3 (dnnControl θ₀ s)) •
        gradient (fun θ' ↦ dnnControl θ' s) θ₀) =
        fun _ ↦ (10 : ℝ) • EuclideanSpace.single dnnOutputBiasIdx (1 : ℝ) := by
      ext s k
      rw [dnnControl_constBiasDNNParam, hdc_half, gradient_dnnControl_constBiasDNNParam]
      dsimp [lam]; norm_num
    rw [hconst, intervalIntegral.integral_const, sub_zero]
    simp [T, PiLp.smul_apply]
  let I_mayer : ℝ := ∫ s in (0 : ℝ)..T,
    inner ℝ (nodeStateAdjoint β γ T x₀ dnnControl θ₀ s)
      (sirControlDeriv β (nodeForwardTraj β γ T x₀ dnnControl θ₀ s))
  have hI_abs : |I_mayer| ≤ 3 := abs_mayer_bias_integral_le_three
  have hlit_pos_coord :
      (literalNodeParamAdjoint (sirVec (-1) 0 0) β γ T x₀ dnnControl θ₀ 0) dnnOutputBiasIdx =
        I_mayer := by
    have hu : ContinuousOn (dnnControl θ₀) (Icc 0 T) :=
      (contDiff_dnnControl.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hp := continuousOn_nodeStateAdjoint (β := β) hT hγ hx₀ hu
    have hcd := continuousOn_nodeControlDeriv (β := β) hT hγ hx₀ hu
    have hint : IntervalIntegrable (fun s ↦
        inner ℝ (nodeStateAdjoint β γ T x₀ dnnControl θ₀ s)
          (sirControlDeriv β (nodeForwardTraj β γ T x₀ dnnControl θ₀ s)) •
          gradient (fun θ' ↦ dnnControl θ' s) θ₀) volume 0 T :=
      ((hp.inner (𝕜 := ℝ) hcd).smul
        (continuousOn_paramGradient_slice contDiff_dnnControl_one θ₀)).intervalIntegrable_of_Icc
        (μ := volume) hT
    have hcomm := ((paramProjCLM dnnOutputBiasIdx).intervalIntegral_comp_comm hint).symm
    rw [literalNodeParamAdjoint_def, ← nodeStateAdjoint_def]
    change paramProjCLM dnnOutputBiasIdx (∫ s in 0..T, _) = I_mayer
    rw [hcomm]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [gradient_dnnControl_constBiasDNNParam]
    simp [paramProjCLM]
  have hbolza_coord :
      (bolzaNodeParamAdjoint β γ lam T costC3 x₀ dnnControl θ₀ 0) dnnOutputBiasIdx =
        I_mayer + 10 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin dnnParamDim) ↦ v dnnOutputBiasIdx) hsub
    simp only [PiLp.sub_apply, hlit_pos_coord, hrun_coord] at h
    linarith
  have hne_pos : literalNodeParamAdjoint (gradient (sirTerminalLoss x₀) x_T)
      β γ T x₀ dnnControl θ₀ 0 ≠ gradient (nodeLoss β γ lam T costC3 x₀ dnnControl) θ₀ := by
    rw [gradient_sirTerminalLoss, hgrad_eq]
    intro heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin dnnParamDim) ↦ v dnnOutputBiasIdx) heq
    rw [hlit_pos_coord, hbolza_coord] at hc
    linarith
  have hne_neg : literalNodeParamAdjoint (-gradient (sirTerminalLoss x₀) x_T)
      β γ T x₀ dnnControl θ₀ 0 ≠ gradient (nodeLoss β γ lam T costC3 x₀ dnnControl) θ₀ := by
    rw [gradient_sirTerminalLoss, hgrad_eq]
    have hu : ContinuousOn (dnnControl θ₀) (Icc 0 T) :=
      (contDiff_dnnControl.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hneg0 := literalNodeParamAdjoint_neg (sirVec (-1) 0 0) (β := β) hT hγ hx₀ hu
      ⟨le_rfl, hT⟩
    intro heq
    rw [hneg0] at heq
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin dnnParamDim) ↦ v dnnOutputBiasIdx) heq
    simp only [PiLp.neg_apply, hlit_pos_coord, hbolza_coord] at hc
    linarith [(abs_le.mp hI_abs).1]
  refine ⟨by norm_num [β], by norm_num [γ], by norm_num [lam], by norm_num [T], hx₀,
    by simp [x₀], by simp [x₀], by simp [basicReprodNum_def, β, γ, x₀]; norm_num,
    isBarrierCost_costC3, hθ₀,
    isClassicalAdmissibleControl_dnnControl_constBiasDNNParam T (by norm_num) (by norm_num),
    hne_neg, hne_pos⟩

end LiteralAdjointAndCounterexample

end Papers.arxiv_2311_05738
end
