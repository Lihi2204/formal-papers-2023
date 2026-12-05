module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guido Carnevale, Nicola Bastianello,
   Giuseppe Notarstefano, Ruggero Carli, "ADMM-Tracking Gradient for Distributed Optimization
   over Asynchronous and Unreliable Networks", arXiv:2309.14142 (v1),
   https://arxiv.org/abs/2309.14142, DOI: https://doi.org/10.1109/TAC.2025.3539454. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_14142.Defs
public import Papers.arxiv_2309_14142.SingularPerturbation
public import Papers.arxiv_2309_14142.AdmmSpectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Singular Perturbation and Averaging Analysis of R-ATG

This module formalizes the singularly perturbed reformulation, boundary-layer averaging analysis
(via the `Ψ_av⁻¹`-weighted quotient quadratic Lyapunov operator), averaged reduced-system
Lyapunov analysis, and global exponential convergence of Algorithm 2 (R-ATG) under essentially
cyclic network imperfections and uniform agent/link averages.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

public section
noncomputable section

/-! ### 1. Singularly Perturbed Reformulation of R-ATG -/

/-- Slow vector field of the singularly perturbed R-ATG dynamics in shifted coordinates. -/
def ratgSlowField {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ ρ : ℝ) (lam : ℕ → Fin N → Bool) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (zPerp : admmOrthSub G n ρ) (t : ℕ) : StateSpace N n :=
  let x := xTilde + consensusVec N xStar
  agentActOp (lam t) (scaleOp G ρ (x + incXAdjOp G (basisM G ρ zPerp)) - x) -
    δ • agentActOp (lam t) (scaleOp G ρ (stackGrad g x + incGAdjOp G (basisM G ρ zPerp)))

/-- Definitional unfolding of `ratgSlowField`. -/
lemma ratgSlowField_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ ρ : ℝ) (lam : ℕ → Fin N → Bool) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (zPerp : admmOrthSub G n ρ) (t : ℕ) :
    ratgSlowField G g δ ρ lam xStar xTilde zPerp t =
      let x := xTilde + consensusVec N xStar
      agentActOp (lam t) (scaleOp G ρ (x + incXAdjOp G (basisM G ρ zPerp)) - x) -
        δ • agentActOp (lam t) (scaleOp G ρ (stackGrad g x + incGAdjOp G (basisM G ρ zPerp))) := by
  rfl

/-- Fast map of the singularly perturbed R-ATG dynamics on the orthogonal dual subspace. -/
def ratgFastMap {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n))
    (zPerp : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ) : admmOrthSub G n ρ :=
  let x := xTilde + consensusVec N xStar
  let psi : Arc G → Bool := fun e ↦ lam t e.1.1 && beta t e
  zPerp - α • projM G ρ (linkActOp G psi (admmOp G ρ (basisM G ρ zPerp) -
    (2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x)))))

/-- Definitional unfolding of `ratgFastMap`. -/
lemma ratgFastMap_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n))
    (zPerp : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ) :
    ratgFastMap G g α ρ lam beta xStar zPerp xTilde t =
      let x := xTilde + consensusVec N xStar
      let psi : Arc G → Bool := fun e ↦ lam t e.1.1 && beta t e
      zPerp - α • projM G ρ (linkActOp G psi (admmOp G ρ (basisM G ρ zPerp) -
        (2 * ρ) • swapOp G (incOp G (dualScaleOp G ρ (stackPair g x))))) := by
  rfl

/-- Linear boundary-layer operator `Mᵀ Ψ K M` on the orthogonal dual subspace. -/
def ratgBlOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (psi : Arc G → Bool) : admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ :=
  (projM G ρ).toLinearMap.comp
    ((linkActOp G psi).comp ((admmOp G ρ).comp (basisM G ρ).toLinearMap))

/-- Definitional unfolding of `ratgBlOp`. -/
lemma ratgBlOp_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (psi : Arc G → Bool) :
    ratgBlOp (n := n) G ρ psi =
      (projM G ρ).toLinearMap.comp
        ((linkActOp G psi).comp ((admmOp G ρ).comp (basisM G ρ).toLinearMap)) := by
  rfl

/-- Pointwise evaluation of `ratgBlOp`. -/
@[simp]
lemma ratgBlOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (psi : Arc G → Bool) (w : admmOrthSub G n ρ) :
    ratgBlOp G ρ psi w = projM G ρ (linkActOp G psi (admmOp G ρ (basisM G ρ w))) := by
  rfl

/-- Exact trajectory equivalence between R-ATG and its singularly perturbed form. -/
theorem ratgTraj_eq_spTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n))
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    (ratgTraj G g γ δ α ρ lam beta x₀ z₀ t).1 - consensusVec N xStar =
      (spTraj (ratgSlowField G g δ ρ lam xStar)
        (ratgFastMap G g α ρ lam beta xStar)
        γ 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t).1 ∧
    projM G ρ (ratgTraj G g γ δ α ρ lam beta x₀ z₀ t).2 =
      (spTraj (ratgSlowField G g δ ρ lam xStar)
        (ratgFastMap G g α ρ lam beta xStar)
        γ 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t).2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨ih1, ih2⟩
    set s := ratgTraj G g γ δ α ρ lam beta x₀ z₀ t
    set sp := spTraj (ratgSlowField G g δ ρ lam xStar)
      (ratgFastMap G g α ρ lam beta xStar)
      γ 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t
    have hx_eq : sp.1 + consensusVec N xStar = s.1 := by rw [← ih1, sub_add_cancel]
    have hstep : ratgTraj G g γ δ α ρ lam beta x₀ z₀ (t + 1) =
        ratgAggStep G g γ δ α ρ (lam t) (beta t) s := by
      rw [ratgTraj_succ, ratgLocalStep_eq_ratgAggStep]
    rw [hstep, spTraj_succ, Nat.zero_add]; dsimp only
    constructor
    · rw [ratgAggStep_fst, ratgSlowField_def]; dsimp only
      rw [hx_eq, ← ih2, ← incXAdjOp_eq_incXAdjOp_projM G hρ s.2,
        ← incGAdjOp_eq_incGAdjOp_projM G hρ s.2, ← ih1, smul_sub, smul_smul]; abel
    · rw [ratgAggStep_snd, ratgFastMap_def]; dsimp only
      rw [hx_eq, ← ih2, map_sub, map_smul, ← admmOp_eq_admmOp_projM G ρ s.2]

/-- Equilibrium invariance of `ratgFastMap` at the dual manifold `zPerpEq`. -/
lemma ratgFastMap_zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α ρ : ℝ} (hρ : 0 < ρ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n)) (xTilde : StateSpace N n) (t : ℕ) :
    ratgFastMap G g α ρ lam beta xStar (zPerpEq G g ρ xStar xTilde) xTilde t =
      zPerpEq G g ρ xStar xTilde := by
  rw [ratgFastMap_def]; dsimp only
  rw [eq_equilibrium_ralgo G g hρ xStar xTilde, sub_self, map_zero, map_zero, smul_zero, sub_zero]

/-- Exact linear boundary-layer dynamics of `ratgFastMap` around `zPerpEq`. -/
lemma ratgFastMap_bl_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α ρ : ℝ} (hρ : 0 < ρ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n))
    (z : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ) :
    ratgFastMap G g α ρ lam beta xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
        zPerpEq G g ρ xStar xTilde =
      z - α • ratgBlOp G ρ (fun e ↦ lam t e.1.1 && beta t e) z := by
  rw [ratgFastMap_def, ratgBlOp_apply]; dsimp only
  rw [map_add, map_add, eq_equilibrium_ralgo G g hρ xStar xTilde, add_sub_cancel_right]; abel

/-- Reduced-system evaluation of `ratgSlowField` on the dual equilibrium manifold. -/
lemma ratgSlowField_at_zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {δ ρ : ℝ} (hG : G.Connected) (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (t : ℕ) :
    ratgSlowField G g δ ρ lam xStar xTilde (zPerpEq G g ρ xStar xTilde) t =
      agentActOp (lam t)
        (-disagreeVec xTilde -
          δ • consensusVec N (avgVec (stackGrad g (xTilde + consensusVec N xStar)))) := by
  obtain ⟨i₀⟩ := hG.nonempty
  have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
  rcases eq_results_equilibrium G g hG hρ xStar xTilde with ⟨hx_eq, hg_eq⟩
  rw [ratgSlowField_def]; dsimp only
  rw [hx_eq, hg_eq, ← map_smul, ← map_sub]
  congr 1
  rw [avgVec_add, avgVec_consensusVec, consensusVec_add, disagreeVec_def]; abel

/-- Equilibrium vanishing of the reduced R-ATG slow field at the origin. -/
lemma ratgSlowField_zero_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {δ ρ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (t : ℕ) :
    ratgSlowField G g δ ρ lam xStar 0 (zPerpEq G g ρ xStar 0) t = 0 := by
  rw [ratgSlowField_at_zPerpEq G g hG hρ lam xStar 0 t, disagreeVec_zero, neg_zero, zero_add]
  have hgrad : avgVec (stackGrad g (consensusVec N xStar)) = 0 := by
    rw [avgVec_def]
    have hsum : ∑ i : Fin N, stackGrad g (consensusVec N xStar) i = aggGrad g xStar := by
      rw [aggGrad_def]; exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum, hsetup.aggGrad_eq_zero_of_isMinOn hxStar, smul_zero]
  rw [hgrad, consensusVec_zero, smul_zero, sub_zero, map_zero]

/-! ### 2. Operator Nonexpansiveness and Uniform Lipschitz Bounds -/

private lemma norm_weighted_state_le {N n : ℕ} {w : Fin N → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (x : StateSpace N n) :
    ‖WithLp.toLp 2 (fun i : Fin N ↦ w i • x i)‖ ≤ ‖x‖ := by
  have hsq : ‖WithLp.toLp 2 (fun i : Fin N ↦ w i • x i)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change ‖w i • x i‖ ^ 2 ≤ ‖x i‖ ^ 2
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hwsq : w i ^ 2 ≤ 1 := by nlinarith [(hw i).1, (hw i).2]
    nlinarith [sq_nonneg ‖x i‖]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun i : Fin N ↦ w i • x i)), norm_nonneg x]

private lemma norm_agentActOp_le {N n : ℕ} (lam : Fin N → Bool) (x : StateSpace N n) :
    ‖agentActOp lam x‖ ≤ ‖x‖ := by
  have heq : agentActOp lam x = WithLp.toLp 2 (fun i : Fin N ↦ boolInd (lam i) • x i) := by
    apply PiLp.ext; intro i; simp
  rw [heq]
  exact norm_weighted_state_le (fun i ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩) x

/-- Arc-wise diagonal scaling operator on `DualSpace G n`. -/
private def diagArcOp {N n : ℕ} (G : SimpleGraph (Fin N)) (w : Arc G → ℝ) :
    DualSpace G n →ₗ[ℝ] DualSpace G n where
  toFun z := WithLp.toLp 2 (fun e ↦ w e • z e)
  map_add' z₁ z₂ := by apply PiLp.ext; intro e; exact smul_add (w e) (z₁ e) (z₂ e)
  map_smul' c z := by apply PiLp.ext; intro e; exact smul_comm (w e) c (z e)

@[simp]
private lemma diagArcOp_apply {N n : ℕ} (G : SimpleGraph (Fin N)) (w : Arc G → ℝ)
    (z : DualSpace G n) (e : Arc G) :
    diagArcOp G w z e = w e • z e := by
  rfl

private lemma diagArcOp_symm {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w : Arc G → ℝ) (u v : DualSpace G n) :
    ⟪diagArcOp G w u, v⟫ = ⟪u, diagArcOp G w v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [diagArcOp_apply, diagArcOp_apply, real_inner_smul_left, real_inner_smul_right]

private lemma norm_diagArcOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {w : Arc G → ℝ} (hw : ∀ e, 0 ≤ w e ∧ w e ≤ 1) (z : DualSpace G n) :
    ‖diagArcOp G w z‖ ≤ ‖z‖ := by
  have hsq : ‖diagArcOp G w z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [diagArcOp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hwsq : w e ^ 2 ≤ 1 := by nlinarith [(hw e).1, (hw e).2]
    nlinarith [sq_nonneg ‖z e‖]
  nlinarith [norm_nonneg (diagArcOp G w z), norm_nonneg z]

private lemma linkActOp_eq_diagArcOp {N n : ℕ} (G : SimpleGraph (Fin N))
    (psi : Arc G → Bool) (z : DualSpace G n) :
    linkActOp G psi z = diagArcOp G (fun e ↦ boolInd (psi e)) z := by
  apply PiLp.ext; intro e; simp

private lemma norm_linkActOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (psi : Arc G → Bool) (z : DualSpace G n) :
    ‖linkActOp G psi z‖ ≤ ‖z‖ := by
  rw [linkActOp_eq_diagArcOp]
  exact norm_diagArcOp_le G (fun e ↦ ⟨boolInd_nonneg _, boolInd_le_one _⟩) z

private lemma norm_projM_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (z : DualSpace G n) :
    ‖projM G ρ z‖ ≤ ‖z‖ := by
  have hsq := norm_sq_eq_projB_add_projM G ρ z
  nlinarith [norm_nonneg (projM G ρ z), norm_nonneg z, sq_nonneg ‖projB G ρ z‖]

private lemma inner_projM_right {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (ρ : ℝ) (w : admmOrthSub G n ρ) (z : DualSpace G n) :
    ⟪w, projM G ρ z⟫ = ⟪basisM G ρ w, z⟫ := by
  conv_rhs => rw [← basisB_projB_add_basisM_projM G ρ z]
  rw [inner_add_right, real_inner_comm (basisB G ρ _) (basisM G ρ w),
    inner_basisB_basisM, zero_add, (basisM G ρ).inner_map_map]

/-- Uniform-in-time Lipschitz bound for `ratgSlowField`. -/
lemma exists_lipschitz_ratgSlowField {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (δ : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (lam : ℕ → Fin N → Bool) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Lf > 0, ∀ (x₁ x₂ : StateSpace N n) (z₁ z₂ : admmOrthSub G n ρ) (t : ℕ),
      ‖ratgSlowField G g δ ρ lam xStar x₁ z₁ t - ratgSlowField G g δ ρ lam xStar x₂ z₂ t‖ ≤
        Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  set Lf : ℝ := max (2 + |δ| * (L : ℝ)) ((1 + |δ|) * √(N : ℝ)) + 1
  refine ⟨Lf, by positivity, fun x₁ x₂ z₁ z₂ t ↦ ?_⟩
  set y₁ := x₁ + consensusVec N xStar
  set y₂ := x₂ + consensusVec N xStar
  have hy_sub : y₁ - y₂ = x₁ - x₂ := by simp only [y₁, y₂]; abel
  have hdiff :
      ratgSlowField G g δ ρ lam xStar x₁ z₁ t - ratgSlowField G g δ ρ lam xStar x₂ z₂ t =
        agentActOp (lam t)
          (scaleOp G ρ ((x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂))) - (x₁ - x₂)) -
        δ • agentActOp (lam t)
          (scaleOp G ρ ((stackGrad g y₁ - stackGrad g y₂) +
            incGAdjOp G (basisM G ρ (z₁ - z₂)))) := by
    rw [ratgSlowField_def, ratgSlowField_def]; dsimp only
    rw [show x₁ + consensusVec N xStar = y₁ from rfl,
      show x₂ + consensusVec N xStar = y₂ from rfl, ← hy_sub]
    simp only [map_sub, map_add]; module
  rw [hdiff]
  have h1 : ‖agentActOp (lam t)
      (scaleOp G ρ ((x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂))) - (x₁ - x₂))‖ ≤
      2 * ‖x₁ - x₂‖ + √(N : ℝ) * ‖z₁ - z₂‖ := by
    calc
      _ ≤ ‖scaleOp G ρ ((x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂))) - (x₁ - x₂)‖ :=
            norm_agentActOp_le _ _
      _ ≤ ‖scaleOp G ρ ((x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂)))‖ + ‖x₁ - x₂‖ :=
            norm_sub_le _ _
      _ ≤ ‖(x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂))‖ + ‖x₁ - x₂‖ := by
            gcongr; exact norm_scaleOp_le G (le_of_lt hρ) _
      _ ≤ (‖x₁ - x₂‖ + ‖incXAdjOp G (basisM G ρ (z₁ - z₂))‖) + ‖x₁ - x₂‖ := by
            gcongr; exact norm_add_le _ _
      _ ≤ (‖x₁ - x₂‖ + √(N : ℝ) * ‖z₁ - z₂‖) + ‖x₁ - x₂‖ := by
            gcongr
            exact le_trans (norm_incXAdjOp_le G _) <|
              (basisM G ρ).norm_map (z₁ - z₂) ▸ norm_incAdjOp_le G _
      _ = 2 * ‖x₁ - x₂‖ + √(N : ℝ) * ‖z₁ - z₂‖ := by ring
  have h2 : ‖δ • agentActOp (lam t)
      (scaleOp G ρ ((stackGrad g y₁ - stackGrad g y₂) +
        incGAdjOp G (basisM G ρ (z₁ - z₂))))‖ ≤
      |δ| * ((L : ℝ) * ‖x₁ - x₂‖ + √(N : ℝ) * ‖z₁ - z₂‖) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg δ)
    calc
      _ ≤ ‖scaleOp G ρ ((stackGrad g y₁ - stackGrad g y₂) +
            incGAdjOp G (basisM G ρ (z₁ - z₂)))‖ := norm_agentActOp_le _ _
      _ ≤ ‖(stackGrad g y₁ - stackGrad g y₂) + incGAdjOp G (basisM G ρ (z₁ - z₂))‖ :=
            norm_scaleOp_le G (le_of_lt hρ) _
      _ ≤ ‖stackGrad g y₁ - stackGrad g y₂‖ + ‖incGAdjOp G (basisM G ρ (z₁ - z₂))‖ :=
            norm_add_le _ _
      _ ≤ (L : ℝ) * ‖x₁ - x₂‖ + √(N : ℝ) * ‖z₁ - z₂‖ := by
            gcongr
            · simpa [dist_eq_norm, hy_sub] using (lipschitzWith_stackGrad hg).dist_le_mul y₁ y₂
            · exact le_trans (norm_incGAdjOp_le G _) <|
                (basisM G ρ).norm_map (z₁ - z₂) ▸ norm_incAdjOp_le G _
  have htri := norm_sub_le
    (agentActOp (lam t)
      (scaleOp G ρ ((x₁ - x₂) + incXAdjOp G (basisM G ρ (z₁ - z₂))) - (x₁ - x₂)))
    (δ • agentActOp (lam t)
      (scaleOp G ρ ((stackGrad g y₁ - stackGrad g y₂) + incGAdjOp G (basisM G ρ (z₁ - z₂)))))
  have hcx : 2 + |δ| * (L : ℝ) ≤ Lf := by
    dsimp only [Lf]; linarith [le_max_left (2 + |δ| * (L : ℝ)) ((1 + |δ|) * √(N : ℝ))]
  have hcz : (1 + |δ|) * √(N : ℝ) ≤ Lf := by
    dsimp only [Lf]; linarith [le_max_right (2 + |δ| * (L : ℝ)) ((1 + |δ|) * √(N : ℝ))]
  nlinarith [htri, h1, h2, hcx, hcz, norm_nonneg (x₁ - x₂), norm_nonneg (z₁ - z₂)]

/-- Uniform-in-time Lipschitz bound for `ratgFastMap` in its dual argument. -/
lemma exists_lipschitz_ratgFastMap {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (lam : ℕ → Fin N → Bool) (beta : ℕ → Arc G → Bool)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Lg > 0, ∀ (z₁ z₂ : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ),
      ‖ratgFastMap G g α ρ lam beta xStar z₁ xTilde t -
          ratgFastMap G g α ρ lam beta xStar z₂ xTilde t‖ ≤
        Lg * ‖z₁ - z₂‖ := by
  rcases exists_norm_admmOp_le (n := n) G ρ with ⟨CK, hCK, hCK_bd⟩
  refine ⟨1 + |α| * CK, by positivity, fun z₁ z₂ xTilde t ↦ ?_⟩
  set psi : Arc G → Bool := fun e ↦ lam t e.1.1 && beta t e
  have hdiff :
      ratgFastMap G g α ρ lam beta xStar z₁ xTilde t -
          ratgFastMap G g α ρ lam beta xStar z₂ xTilde t =
        (z₁ - z₂) - α • ratgBlOp G ρ psi (z₁ - z₂) := by
    rw [ratgFastMap_def, ratgFastMap_def, ratgBlOp_apply]; dsimp only [psi]
    simp only [map_sub, smul_sub]; abel
  rw [hdiff]
  have hbl : ‖ratgBlOp G ρ psi (z₁ - z₂)‖ ≤ CK * ‖z₁ - z₂‖ := by
    rw [ratgBlOp_apply]
    exact le_trans (norm_projM_le G ρ _) <| le_trans (norm_linkActOp_le G psi _) <|
      (basisM G ρ).norm_map (z₁ - z₂) ▸ hCK_bd _
  calc
    ‖(z₁ - z₂) - α • ratgBlOp G ρ psi (z₁ - z₂)‖
        ≤ ‖z₁ - z₂‖ + ‖α • ratgBlOp G ρ psi (z₁ - z₂)‖ := norm_sub_le _ _
    _ = ‖z₁ - z₂‖ + |α| * ‖ratgBlOp G ρ psi (z₁ - z₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖z₁ - z₂‖ + |α| * (CK * ‖z₁ - z₂‖) := by gcongr
    _ = (1 + |α| * CK) * ‖z₁ - z₂‖ := by ring

/-! ### 3. Boundary-Layer Averaging Analysis (Lemma 5, Sharp Repair) -/

/-- Single-arc coordinate projection on `DualSpace G n`. -/
private def arcCoordOp {N n : ℕ} (G : SimpleGraph (Fin N)) (e : Arc G) :
    DualSpace G n →ₗ[ℝ] DualSpace G n where
  toFun z := WithLp.toLp 2 (fun e' ↦ if e' = e then z e else 0)
  map_add' z₁ z₂ := by apply PiLp.ext; intro e'; by_cases h : e' = e <;> simp [h]
  map_smul' c z := by apply PiLp.ext; intro e'; by_cases h : e' = e <;> simp [h]

private lemma diagArcOp_eq_sum_arcCoordOp {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (w : Arc G → ℝ) (z : DualSpace G n) :
    diagArcOp G w z = ∑ e : Arc G, w e • arcCoordOp G e z := by
  apply PiLp.ext; intro e'
  rw [diagArcOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, arcCoordOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single e']
  · simp
  · intro e _ hne; simp [hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ e')).elim

private lemma norm_arcCoordOp_le {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (e : Arc G) (z : DualSpace G n) :
    ‖arcCoordOp G e z‖ ≤ ‖z‖ := by
  have hsq : ‖arcCoordOp G e z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun e' _ ↦ ?_
    simp only [arcCoordOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · subst h; exact le_rfl
    · simp
  nlinarith [norm_nonneg (arcCoordOp G e z), norm_nonneg z]

/-- Existence of the `Ψ_av⁻¹`-quotient quadratic Lyapunov operator `S_bl` on `admmOrthSub G n ρ`. -/
private lemma exists_bl_lyap_op {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} {Tmax : ℕ} {psiAv : Arc G → ℝ}
    (hρ : 0 < ρ) (hTmax : 1 ≤ Tmax)
    (hpsiAv_bd : ∀ e : Arc G, (Tmax : ℝ)⁻¹ ≤ psiAv e ∧ psiAv e ≤ 1) :
    ∃ (Sbl : admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ) (β₃ LS : ℝ),
      0 < β₃ ∧ 0 < LS ∧
      (∀ w₁ w₂, ⟪w₁, Sbl w₂⟫ = ⟪Sbl w₁, w₂⟫) ∧
      (∀ w, ‖Sbl w‖ ≤ LS * ‖w‖) ∧
      (∀ w, (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (1 / 2) * ⟪w, Sbl w⟫ ∧
        (1 / 2) * ⟪w, Sbl w⟫ ≤ ((Tmax : ℝ) / 2) * ‖w‖ ^ 2) ∧
      (∀ w, ⟪Sbl w, -projM G ρ (diagArcOp G psiAv (admmOp G ρ (basisM G ρ w)))⟫ ≤
        -β₃ * ‖w‖ ^ 2) := by
  have hTmax_pos : (0 : ℝ) < (Tmax : ℝ) := Nat.cast_pos.2 (by omega)
  have hpsiAv_pos : ∀ e : Arc G, 0 < psiAv e := fun e ↦
    lt_of_lt_of_le (inv_pos.2 hTmax_pos) (hpsiAv_bd e).1
  have hinv_ge_one : ∀ e : Arc G, 1 ≤ (psiAv e)⁻¹ := fun e ↦
    (one_le_inv₀ (hpsiAv_pos e)).2 (hpsiAv_bd e).2
  have hinv_le_Tmax : ∀ e : Arc G, (psiAv e)⁻¹ ≤ (Tmax : ℝ) := fun e ↦ by
    have hmul : 1 ≤ (Tmax : ℝ) * psiAv e := by
      have := mul_le_mul_of_nonneg_left (hpsiAv_bd e).1 (le_of_lt hTmax_pos)
      rwa [mul_inv_cancel₀ (ne_of_gt hTmax_pos)] at this
    exact (inv_le_iff_one_le_mul₀ (hpsiAv_pos e)).2 hmul
  let psiAvOp : DualSpace G n →ₗ[ℝ] DualSpace G n := diagArcOp G psiAv
  let invPsiOp : DualSpace G n →ₗ[ℝ] DualSpace G n := diagArcOp G (fun e ↦ (psiAv e)⁻¹)
  let dHalf : DualSpace G n ≃ₗ[ℝ] DualSpace G n :=
    LinearEquiv.ofLinearMap
      (diagArcOp G (fun e ↦ (Real.sqrt (psiAv e))⁻¹))
      (diagArcOp G (fun e ↦ Real.sqrt (psiAv e)))
      (by
        ext z e
        simp only [LinearMap.comp_apply, LinearMap.id_apply, diagArcOp_apply, smul_smul]
        rw [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hpsiAv_pos e))), one_smul])
      (by
        ext z e
        simp only [LinearMap.comp_apply, LinearMap.id_apply, diagArcOp_apply, smul_smul]
        rw [mul_inv_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (hpsiAv_pos e))), one_smul])
  have hdHalf_symm : ∀ u v : DualSpace G n, ⟪dHalf u, v⟫ = ⟪u, dHalf v⟫ :=
    diagArcOp_symm G (fun e ↦ (Real.sqrt (psiAv e))⁻¹)
  have hdHalf_comp : ∀ z : DualSpace G n, dHalf (dHalf z) = invPsiOp z := fun z ↦ by
    apply PiLp.ext; intro e
    change (Real.sqrt (psiAv e))⁻¹ • (Real.sqrt (psiAv e))⁻¹ • z e = (psiAv e)⁻¹ • z e
    rw [smul_smul, ← mul_inv, Real.mul_self_sqrt (le_of_lt (hpsiAv_pos e))]
  have hpsi_inv : ∀ z : DualSpace G n, psiAvOp (invPsiOp z) = z := fun z ↦ by
    apply PiLp.ext; intro e
    simp only [psiAvOp, invPsiOp, diagArcOp_apply, smul_smul,
      mul_inv_cancel₀ (ne_of_gt (hpsiAv_pos e)), one_smul]
  let Ktilde : Submodule ℝ (DualSpace G n) := (admmKerSub G n ρ).map dHalf.toLinearMap
  let liftZ : admmOrthSub G n ρ →ₗ[ℝ] DualSpace G n :=
    dHalf.symm.toLinearMap.comp
      (Ktildeᗮ.subtype.comp
        (Ktildeᗮ.orthogonalProjectionOnto.toLinearMap.comp
          (dHalf.toLinearMap.comp (basisM G ρ).toLinearMap)))
  have hdecomp_Ktilde : ∀ v : DualSpace G n,
      (Ktilde.orthogonalProjectionOnto v : DualSpace G n) +
        (Ktildeᗮ.orthogonalProjectionOnto v : DualSpace G n) = v := fun v ↦ by
    rw [Submodule.orthogonalProjectionOnto_orthogonal]
    simp [Submodule.coe_orthogonalProjectionOnto_apply]
  have hlift_diff_mem : ∀ w : admmOrthSub G n ρ,
      liftZ w - basisM G ρ w ∈ admmKerSub G n ρ := fun w ↦ by
    set v := dHalf (basisM G ρ w)
    have hmap : dHalf (liftZ w - basisM G ρ w) =
        -((Ktilde.orthogonalProjectionOnto v : DualSpace G n)) := by
      rw [map_sub, show dHalf (liftZ w) = (Ktildeᗮ.orthogonalProjectionOnto v : DualSpace G n) from
        dHalf.apply_symm_apply _]
      apply eq_neg_of_add_eq_zero_right
      rw [← add_sub_assoc, hdecomp_Ktilde v, sub_self]
    have hmem_Kt : dHalf (liftZ w - basisM G ρ w) ∈ Ktilde := by
      rw [hmap]; exact Ktilde.neg_mem (Ktilde.orthogonalProjectionOnto v).2
    rcases hmem_Kt with ⟨b, hb, hbe⟩
    exact dHalf.injective hbe ▸ hb
  have hlift_admm : ∀ w : admmOrthSub G n ρ,
      admmOp G ρ (liftZ w) = admmOp G ρ (basisM G ρ w) := fun w ↦ by
    have h0 : admmOp G ρ (liftZ w - basisM G ρ w) = 0 := hlift_diff_mem w
    rwa [map_sub, sub_eq_zero] at h0
  have hlift_projM : ∀ w : admmOrthSub G n ρ, projM G ρ (liftZ w) = w := fun w ↦ by
    have h0 : projM G ρ (liftZ w - basisM G ρ w) = 0 := by
      simpa [basisB_apply] using projM_basisB G ρ ⟨liftZ w - basisM G ρ w, hlift_diff_mem w⟩
    rwa [map_sub, projM_basisM, sub_eq_zero] at h0
  have hinv_orth : ∀ w : admmOrthSub G n ρ,
      invPsiOp (liftZ w) ∈ admmOrthSub G n ρ := fun w b hb ↦ by
    rw [← hdHalf_comp, ← hdHalf_symm]
    have hdl : dHalf (liftZ w) ∈ Ktildeᗮ :=
      (dHalf.apply_symm_apply _).symm ▸ (Ktildeᗮ.orthogonalProjectionOnto (dHalf (basisM G ρ w))).2
    exact hdl (dHalf b) ⟨b, hb, rfl⟩
  let Sbl : admmOrthSub G n ρ →ₗ[ℝ] admmOrthSub G n ρ :=
    (projM G ρ).toLinearMap.comp (invPsiOp.comp liftZ)
  have hbasisM_Sbl : ∀ w : admmOrthSub G n ρ, basisM G ρ (Sbl w) = invPsiOp (liftZ w) := fun w ↦ by
    have h := congrArg (basisM G ρ) (projM_basisM G ρ ⟨invPsiOp (liftZ w), hinv_orth w⟩)
    simpa [Sbl, basisM_apply] using h
  have hSbl_inner : ∀ w₁ w₂ : admmOrthSub G n ρ,
      ⟪w₁, Sbl w₂⟫ = ⟪liftZ w₁, invPsiOp (liftZ w₂)⟫ := fun w₁ w₂ ↦ by
    rw [← (basisM G ρ).inner_map_map, hbasisM_Sbl]
    rw [show basisM G ρ w₁ = liftZ w₁ - (liftZ w₁ - basisM G ρ w₁) by abel,
      inner_sub_left, hinv_orth w₂ (liftZ w₁ - basisM G ρ w₁) (hlift_diff_mem w₁), sub_zero]
  have hSbl_symm : ∀ w₁ w₂ : admmOrthSub G n ρ, ⟪w₁, Sbl w₂⟫ = ⟪Sbl w₁, w₂⟫ := fun w₁ w₂ ↦ by
    rw [hSbl_inner, real_inner_comm]
    have hsym : ⟪invPsiOp (liftZ w₂), liftZ w₁⟫ = ⟪liftZ w₂, invPsiOp (liftZ w₁)⟫ :=
      diagArcOp_symm G (fun e ↦ (psiAv e)⁻¹) (liftZ w₂) (liftZ w₁)
    rw [hsym, ← hSbl_inner, real_inner_comm]
  have hSbl_bounds : ∀ w : admmOrthSub G n ρ,
      (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ (1 / 2) * ⟪w, Sbl w⟫ ∧
        (1 / 2) * ⟪w, Sbl w⟫ ≤ ((Tmax : ℝ) / 2) * ‖w‖ ^ 2 := fun w ↦ by
    constructor
    · have hsum : ‖liftZ w‖ ^ 2 ≤ ⟪w, Sbl w⟫ := by
        rw [hSbl_inner, PiLp.inner_apply, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        simp only [invPsiOp, diagArcOp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
        nlinarith [hinv_ge_one e, sq_nonneg ‖liftZ w e‖]
      have hproj := norm_sq_eq_projB_add_projM G ρ (liftZ w)
      rw [hlift_projM w] at hproj
      nlinarith [sq_nonneg ‖projB G ρ (liftZ w)‖]
    · have heq_norm : ⟪w, Sbl w⟫ = ‖dHalf (liftZ w)‖ ^ 2 := by
        rw [hSbl_inner, ← hdHalf_comp, ← hdHalf_symm, real_inner_self_eq_norm_sq]
      set v := dHalf (basisM G ρ w)
      have hproj_le : ‖dHalf (liftZ w)‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [show dHalf (liftZ w) = (Ktildeᗮ.orthogonalProjectionOnto v : DualSpace G n) from
          dHalf.apply_symm_apply _]
        have horth : ⟪(Ktilde.orthogonalProjectionOnto v : DualSpace G n),
            (Ktildeᗮ.orthogonalProjectionOnto v : DualSpace G n)⟫ = 0 :=
          (Ktildeᗮ.orthogonalProjectionOnto v).2 _ (Ktilde.orthogonalProjectionOnto v).2
        have hpyth : ‖v‖ ^ 2 = ‖(Ktilde.orthogonalProjectionOnto v : DualSpace G n)‖ ^ 2 +
            ‖(Ktildeᗮ.orthogonalProjectionOnto v : DualSpace G n)‖ ^ 2 := by
          conv_lhs => rw [← hdecomp_Ktilde v]
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
        nlinarith [sq_nonneg ‖(Ktilde.orthogonalProjectionOnto v : DualSpace G n)‖]
      have hd_le : ‖v‖ ^ 2 ≤ (Tmax : ℝ) * ‖w‖ ^ 2 := by
        rw [← (basisM G ρ).norm_map, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        refine Finset.sum_le_sum fun e _ ↦ ?_
        change ‖(Real.sqrt (psiAv e))⁻¹ • (basisM G ρ w) e‖ ^ 2 ≤
          (Tmax : ℝ) * ‖(basisM G ρ w) e‖ ^ 2
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
          Real.sq_sqrt (le_of_lt (hpsiAv_pos e))]
        exact mul_le_mul_of_nonneg_right (hinv_le_Tmax e) (sq_nonneg _)
      linarith
  rcases exists_opF_lower_bound (n := n) G hρ with ⟨cF, hcF, hcF_bd⟩
  have hSbl_dec : ∀ w : admmOrthSub G n ρ,
      ⟪Sbl w, -projM G ρ (psiAvOp (admmOp G ρ (basisM G ρ w)))⟫ ≤ -(cF ^ 2 / 2) * ‖w‖ ^ 2 := by
    intro w
    have h1 : ⟪Sbl w, -projM G ρ (psiAvOp (admmOp G ρ (basisM G ρ w)))⟫ =
        -⟪liftZ w, admmOp G ρ (liftZ w)⟫ := by
      rw [inner_neg_right, inner_projM_right, hbasisM_Sbl, hlift_admm,
        ← diagArcOp_symm G psiAv, hpsi_inv]
    have h2 : (1 / 2 : ℝ) * ‖admmOp G ρ (liftZ w)‖ ^ 2 ≤ ⟪liftZ w, admmOp G ρ (liftZ w)⟫ := by
      rw [inner_admmOp_eq]
      have hnn : 0 ≤ 2 * ρ *
          ∑ i : Fin N, (agentWeight G ρ i) ^ 2 * ‖incAdjOp G (liftZ w) i‖ ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ by positivity)
      linarith
    have h3 : ‖admmOp G ρ (liftZ w)‖ = ‖opF G ρ w‖ := by
      rw [hlift_admm, ← basisM_opF G hρ, (basisM G ρ).norm_map]
    have h4 : (cF * ‖w‖) ^ 2 ≤ ‖opF G ρ w‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) (hcF_bd w) 2
    rw [h3] at h2
    rw [h1]
    nlinarith
  let SblC := Sbl.toContinuousLinearMap
  have hSbl_norm : ∀ w, ‖Sbl w‖ ≤ (‖SblC‖ + 1) * ‖w‖ := fun w ↦
    le_trans (SblC.le_opNorm w) (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg w))
  exact ⟨Sbl, cF ^ 2 / 2, ‖SblC‖ + 1, by positivity, by positivity,
    hSbl_symm, hSbl_norm, hSbl_bounds, hSbl_dec⟩

/-- Polymorphic combination of `uniform_cesaro_lip_of_finite_sum` and
`discrete_averaging_quadratic` over an abstract inner-product space `E`. -/
private lemma discrete_averaging_finite_sum {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s : ι → ℕ → ℝ} {s_av : ι → ℝ} {φ : ι → E → E}
    {r : E → ℕ → E} {r_av : E → E} {Lr : ℝ}
    (hr_eq : ∀ x t, r x t = ∑ j : ι, s j t • φ j x)
    (hrav_eq : ∀ x, r_av x = ∑ j : ι, s_av j • φ j x)
    (hr_zero : ∀ t, r 0 t = 0) (hrav_zero : r_av 0 = 0)
    (hLr : 0 < Lr)
    (havg : ∀ j : ι, HasUniformTimeAvg (s j) (s_av j))
    (hφ_lip : ∀ j x₁ x₂, ‖φ j x₁ - φ j x₂‖ ≤ Lr * ‖x₁ - x₂‖)
    (hr_lip : ∀ x₁ x₂ t, ‖r x₁ t - r x₂ t‖ ≤ Lr * ‖x₁ - x₂‖)
    (hrav_lip : ∀ x₁ x₂, ‖r_av x₁ - r_av x₂‖ ≤ Lr * ‖x₁ - x₂‖)
    {S : E →ₗ[ℝ] E} {β₁ β₂ β₃ LS : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβ₃ : 0 < β₃) (hLS : 0 < LS)
    (hS_symm : ∀ x y, ⟪x, S y⟫ = ⟪S x, y⟫)
    (hS_norm : ∀ x, ‖S x‖ ≤ LS * ‖x‖)
    (hS_bounds : ∀ x, β₁ * ‖x‖ ^ 2 ≤ (1 / 2) * ⟪x, S x⟫ ∧ (1 / 2) * ⟪x, S x⟫ ≤ β₂ * ‖x‖ ^ 2)
    (hS_dec : ∀ x, ⟪S x, r_av x⟫ ≤ -β₃ * ‖x‖ ^ 2) :
    ∃ γbar₁ > 0, ∃ W : ℝ → E → ℕ → ℝ, ∃ c₁ c₂ c₃ c₄ : ℝ,
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t, c₁ * ‖x‖ ^ 2 ≤ W γ x t ∧ W γ x t ≤ c₂ * ‖x‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x t,
        W γ (x + γ • r x t) (t + 1) - W γ x t ≤ -c₃ * γ * ‖x‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo 0 γbar₁, ∀ x₁ x₂ t,
        |W γ x₁ t - W γ x₂ t| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) := by
  have hcesaro : ∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ, ∀ x₁ x₂ : E,
      ‖((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T),
        ((r x₁ τ - r_av x₁) - (r x₂ τ - r_av x₂)))‖ ≤ ε * ‖x₁ - x₂‖ := by
    intro ε hε
    rcases uniform_cesaro_lip_of_finite_sum (le_of_lt hLr) havg hφ_lip ε hε with
      ⟨T₀, hT₀, hbound⟩
    refine ⟨T₀, hT₀, fun T hT t x₁ x₂ ↦ ?_⟩
    simpa only [← hr_eq, ← hrav_eq] using hbound T hT t x₁ x₂
  exact discrete_averaging_quadratic hr_zero hrav_zero hLr hr_lip hrav_lip hcesaro
    hβ₁ hβ₂ hβ₃ hLS hS_symm hS_norm hS_bounds hS_dec

/-- Core boundary-layer averaging construction via the `Ψ_av⁻¹`-quotient quadratic Lyapunov
operator, yielding both the Lyapunov function family and uniform GES. -/
private lemma lemma_bl_ralgo_core {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    (hρ : 0 < ρ) (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ (U : admmOrthSub G n ρ → ℕ → ℝ) (b₁ b₂ b₃ b₄ : ℝ),
        0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2) ∧
        (∀ z t,
          U (z - α • ratgBlOp G ρ (fun e ↦ lam t e.1.1 && beta t e) z) (t + 1) - U z t ≤
            -b₃ * ‖z‖ ^ 2) ∧
        (∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖)) := by
  have himp' := himp; rw [hasNetworkImperfections_def] at himp'
  rcases himp'.1 with ⟨Tmax, hcyc⟩
  rw [isEssentiallyCyclic_def] at hcyc
  have hTmax : 1 ≤ Tmax := hcyc.1
  have hTmax_pos : (0 : ℝ) < (Tmax : ℝ) := Nat.cast_pos.2 (by omega)
  have hlink' := hlink; rw [hasUniformLinkAverages_def] at hlink'
  choose psiAv hpsiAv_avg using hlink'
  have hpsiAv_bd : ∀ e : Arc G, (Tmax : ℝ)⁻¹ ≤ psiAv e ∧ psiAv e ≤ 1 := fun e ↦
    hasUniformTimeAvg_bounds_of_cyclic hTmax (fun t ↦ (hcyc.2 t).2 e) (hpsiAv_avg e)
  have hpsiAv_pos : ∀ e : Arc G, 0 < psiAv e := fun e ↦
    lt_of_lt_of_le (inv_pos.2 hTmax_pos) (hpsiAv_bd e).1
  rcases exists_bl_lyap_op (n := n) G hρ hTmax hpsiAv_bd with
    ⟨Sbl, β₃, LS, hβ₃, hLS, hSbl_symm, hSbl_norm, hSbl_bounds, hSbl_dec⟩
  rcases exists_norm_admmOp_le (n := n) G ρ with ⟨CK, hCK, hCK_bd⟩
  let rBl : admmOrthSub G n ρ → ℕ → admmOrthSub G n ρ :=
    fun w t ↦ -ratgBlOp G ρ (fun e ↦ lam t e.1.1 && beta t e) w
  let rAv : admmOrthSub G n ρ → admmOrthSub G n ρ :=
    fun w ↦ -projM G ρ (diagArcOp G psiAv (admmOp G ρ (basisM G ρ w)))
  let φBl : Arc G → admmOrthSub G n ρ → admmOrthSub G n ρ :=
    fun e w ↦ -projM G ρ (arcCoordOp G e (admmOp G ρ (basisM G ρ w)))
  have hrBl_sum : ∀ w t,
      rBl w t = ∑ e : Arc G, boolInd (lam t e.1.1 && beta t e) • φBl e w := fun w t ↦ by
    dsimp only [rBl, φBl]
    rw [ratgBlOp_apply, linkActOp_eq_diagArcOp, diagArcOp_eq_sum_arcCoordOp, map_sum,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_neg]
  have hrAv_sum : ∀ w, rAv w = ∑ e : Arc G, psiAv e • φBl e w := fun w ↦ by
    dsimp only [rAv, φBl]
    rw [diagArcOp_eq_sum_arcCoordOp G psiAv, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ by rw [map_smul, smul_neg]
  have hφ_lip : ∀ e w₁ w₂, ‖φBl e w₁ - φBl e w₂‖ ≤ CK * ‖w₁ - w₂‖ := fun e w₁ w₂ ↦ by
    rw [show φBl e w₁ - φBl e w₂ =
      -projM G ρ (arcCoordOp G e (admmOp G ρ (basisM G ρ (w₁ - w₂)))) by
        dsimp only [φBl]; simp only [map_sub]; abel, norm_neg]
    exact le_trans (norm_projM_le G ρ _) <| le_trans (norm_arcCoordOp_le G e _) <|
      (basisM G ρ).norm_map (w₁ - w₂) ▸ hCK_bd _
  have hrBl_zero : ∀ t, rBl 0 t = 0 := fun t ↦ by
    dsimp only [rBl]; rw [map_zero, neg_zero]
  have hrAv_zero : rAv 0 = 0 := by
    dsimp only [rAv]; rw [map_zero, map_zero, map_zero, map_zero, neg_zero]
  have hrBl_lip : ∀ w₁ w₂ t, ‖rBl w₁ t - rBl w₂ t‖ ≤ CK * ‖w₁ - w₂‖ := fun w₁ w₂ t ↦ by
    have hsub : rBl w₁ t - rBl w₂ t =
        -ratgBlOp G ρ (fun e ↦ lam t e.1.1 && beta t e) (w₁ - w₂) := by
      dsimp only [rBl]; rw [map_sub]; abel
    rw [hsub, norm_neg, ratgBlOp_apply]
    exact le_trans (norm_projM_le G ρ _) <| le_trans (norm_linkActOp_le G _ _) <|
      (basisM G ρ).norm_map (w₁ - w₂) ▸ hCK_bd _
  have hrAv_lip : ∀ w₁ w₂, ‖rAv w₁ - rAv w₂‖ ≤ CK * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    have hsub : rAv w₁ - rAv w₂ =
        -projM G ρ (diagArcOp G psiAv (admmOp G ρ (basisM G ρ (w₁ - w₂)))) := by
      dsimp only [rAv]; rw [map_sub, map_sub, map_sub, map_sub]; abel
    rw [hsub, norm_neg]
    exact le_trans (norm_projM_le G ρ _) <|
      le_trans (norm_diagArcOp_le G (fun e ↦ ⟨le_of_lt (hpsiAv_pos e), (hpsiAv_bd e).2⟩) _) <|
        (basisM G ρ).norm_map (w₁ - w₂) ▸ hCK_bd _
  rcases discrete_averaging_finite_sum
    hrBl_sum hrAv_sum hrBl_zero hrAv_zero hCK hpsiAv_avg hφ_lip hrBl_lip hrAv_lip
    (by positivity) (by positivity) hβ₃ hLS
    hSbl_symm hSbl_norm hSbl_bounds hSbl_dec with
    ⟨αbar₁, hαbar₁, Wbl, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hW_bd, hW_dec, hW_lip⟩
  set αbar : ℝ := min αbar₁ (1 / 2)
  refine ⟨αbar, ⟨lt_min hαbar₁ (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
    fun α hα ↦ ?_⟩
  have hα₁ : α ∈ Set.Ioo 0 αbar₁ := ⟨hα.1, lt_of_lt_of_le hα.2 (min_le_left _ _)⟩
  refine ⟨Wbl α, c₁, c₂, c₃ * α, c₄, hc₁, hc₂, mul_pos hc₃ hα.1, hc₄,
    hW_bd α hα₁, fun z t ↦ ?_, hW_lip α hα₁⟩
  have hstep : z - α • ratgBlOp G ρ (fun e ↦ lam t e.1.1 && beta t e) z = z + α • rBl z t := by
    dsimp only [rBl]; rw [smul_neg, sub_eq_add_neg]
  rw [hstep]
  have hd := hW_dec α hα₁ z t
  linarith

/-- Boundary-layer quadratic Lyapunov function for R-ATG under uniform link averages. -/
theorem lemma_bl_ralgo {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {ρ : ℝ} {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    (xStar : EuclideanSpace ℝ (Fin n))
    (hρ : 0 < ρ) (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ (U : admmOrthSub G n ρ → ℕ → ℝ) (b₁ b₂ b₃ b₄ : ℝ),
        0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
        (∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2) ∧
        (∀ z xTilde t,
          U (ratgFastMap G g α ρ lam beta xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
              zPerpEq G g ρ xStar xTilde) (t + 1) - U z t ≤
            -b₃ * ‖z‖ ^ 2) ∧
        (∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖)) := by
  rcases lemma_bl_ralgo_core (n := n) G hρ himp hlink with ⟨αbar, hαbar, hmain⟩
  refine ⟨αbar, hαbar, fun α hα ↦ ?_⟩
  rcases hmain α hα with ⟨U, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hU_bd, hU_dec, hU_lip⟩
  refine ⟨U, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hU_bd, fun z xTilde t ↦ ?_, hU_lip⟩
  rw [ratgFastMap_bl_eq G g hρ lam beta xStar z xTilde t]
  exact hU_dec z t

/-- Uniform global exponential stability of the R-ATG boundary-layer dynamics. -/
theorem lemma_bl_ralgo_ges {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {ρ : ℝ} {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    (hρ : 0 < ρ) (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ κ₁ > 0, ∃ κ₂ > 0, ∀ t₀ (z₀ : admmOrthSub G n ρ) k,
        let psi : ℕ → Arc G → Bool := fun t e ↦ lam t e.1.1 && beta t e
        ‖tvFlow (fun z t ↦ z - α • ratgBlOp G ρ (psi t) z) t₀ z₀ k‖ ≤
          κ₁ * ‖z₀‖ * Real.exp (-κ₂ * (k : ℝ)) := by
  rcases lemma_bl_ralgo_core (n := n) G hρ himp hlink with ⟨αbar, hαbar, hmain⟩
  refine ⟨αbar, hαbar, fun α hα ↦ ?_⟩
  rcases hmain α hα with ⟨U, b₁, b₂, b₃, _, hb₁, hb₂, hb₃, _, hU_bd, hU_dec, _⟩
  set θ : ℝ := min (b₃ / b₂) (1 / 2)
  have hθ₀ : 0 < θ := lt_min (div_pos hb₃ hb₂) (by norm_num)
  have h1θ : 0 < 1 - θ := by linarith [min_le_right (b₃ / b₂) (1 / 2)]
  set κ₁ : ℝ := Real.sqrt (b₂ / b₁)
  set κ₂ : ℝ := -(1 / 2) * Real.log (1 - θ)
  have hκ₂ : 0 < κ₂ := by
    have hlog := Real.log_neg h1θ (by linarith); dsimp only [κ₂]; linarith
  refine ⟨κ₁, Real.sqrt_pos.2 (div_pos hb₂ hb₁), κ₂, hκ₂, fun t₀ z₀ k ↦ ?_⟩
  let psi : ℕ → Arc G → Bool := fun t e ↦ lam t e.1.1 && beta t e
  let F : admmOrthSub G n ρ → ℕ → admmOrthSub G n ρ :=
    fun z t ↦ z - α • ratgBlOp G ρ (psi t) z
  let traj : ℕ → admmOrthSub G n ρ := tvFlow F t₀ z₀
  have hstep : ∀ m, U (traj (m + 1)) (t₀ + (m + 1)) ≤ (1 - θ) * U (traj m) (t₀ + m) := fun m ↦ by
    have hdec : U (traj (m + 1)) (t₀ + m + 1) - U (traj m) (t₀ + m) ≤ -b₃ * ‖traj m‖ ^ 2 := by
      dsimp only [traj, F, psi]; rw [tvFlow_succ]; exact hU_dec (tvFlow F t₀ z₀ m) (t₀ + m)
    have hθU : θ * U (traj m) (t₀ + m) ≤ b₃ * ‖traj m‖ ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left (hU_bd (traj m) (t₀ + m)).2 (le_of_lt hθ₀)) <| by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_div_iff₀ hb₂).1 (min_le_left _ _)) (sq_nonneg _)
    rw [← Nat.add_assoc]; linarith
  have hiter : ∀ m, U (traj m) (t₀ + m) ≤ (1 - θ) ^ m * U z₀ t₀ := fun m ↦ by
    induction m with
    | zero => simp [traj]
    | succ m ih =>
      calc
        U (traj (m + 1)) (t₀ + (m + 1)) ≤ (1 - θ) * ((1 - θ) ^ m * U z₀ t₀) :=
          le_trans (hstep m) (mul_le_mul_of_nonneg_left ih (le_of_lt h1θ))
        _ = (1 - θ) ^ (m + 1) * U z₀ t₀ := by rw [pow_succ']; ring
  have hpow : (1 - θ) ^ k = (Real.exp (-κ₂ * (k : ℝ))) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_log h1θ, ← Real.exp_nat_mul]
    congr 1; dsimp only [κ₂]; ring
  have h1 : b₁ * ‖traj k‖ ^ 2 ≤ (Real.exp (-κ₂ * (k : ℝ))) ^ 2 * (b₂ * ‖z₀‖ ^ 2) := by
    rw [← hpow]
    exact le_trans (hU_bd (traj k) (t₀ + k)).1 <| le_trans (hiter k) <|
      mul_le_mul_of_nonneg_left (hU_bd z₀ t₀).2 (pow_nonneg (le_of_lt h1θ) k)
  have hdiv : ‖traj k‖ ^ 2 ≤ ((Real.exp (-κ₂ * (k : ℝ))) ^ 2 * (b₂ * ‖z₀‖ ^ 2)) / b₁ :=
    (le_div_iff₀ hb₁).2 (by linarith)
  have halg : (κ₁ * ‖z₀‖ * Real.exp (-κ₂ * (k : ℝ))) ^ 2 =
      ((Real.exp (-κ₂ * (k : ℝ))) ^ 2 * (b₂ * ‖z₀‖ ^ 2)) / b₁ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt (div_pos hb₂ hb₁))]; ring
  have hrhs_nn : 0 ≤ κ₁ * ‖z₀‖ * Real.exp (-κ₂ * (k : ℝ)) := by positivity
  nlinarith [hdiv, halg, norm_nonneg (traj k), hrhs_nn]

/-! ### 4. Averaged Reduced-System Lyapunov Analysis (Lemma 6) -/

/-- Averaged reduced-system vector field for R-ATG weighted by agent activation averages. -/
def ratgReducedAvgField {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (lamAv : Fin N → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) : StateSpace N n :=
  WithLp.toLp 2 fun i ↦
    lamAv i • (avgVec xTilde - xTilde i - δ • avgVec (stackGrad g (xTilde + consensusVec N xStar)))

/-- Definitional unfolding of `ratgReducedAvgField`. -/
lemma ratgReducedAvgField_def {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (lamAv : Fin N → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) :
    ratgReducedAvgField g δ lamAv xStar xTilde =
      WithLp.toLp 2 fun i ↦
        lamAv i • (avgVec xTilde - xTilde i -
          δ • avgVec (stackGrad g (xTilde + consensusVec N xStar))) := by
  rfl

/-- Pointwise evaluation of `ratgReducedAvgField`. -/
@[simp]
lemma ratgReducedAvgField_apply {N n : ℕ}
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) (lamAv : Fin N → ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (i : Fin N) :
    ratgReducedAvgField g δ lamAv xStar xTilde i =
      lamAv i • (avgVec xTilde - xTilde i -
        δ • avgVec (stackGrad g (xTilde + consensusVec N xStar))) := by
  rfl

/-- Diagonal weighted quadratic Lyapunov operator `x_i ↦ (λ_{av,i})⁻¹ x_i` on `StateSpace N n`. -/
def ratgAvgLyapOp {N n : ℕ} (lamAv : Fin N → ℝ) : StateSpace N n →ₗ[ℝ] StateSpace N n where
  toFun x := WithLp.toLp 2 fun i ↦ (lamAv i)⁻¹ • x i
  map_add' x y := by apply PiLp.ext; intro i; exact smul_add (lamAv i)⁻¹ (x i) (y i)
  map_smul' c x := by apply PiLp.ext; intro i; exact smul_comm (lamAv i)⁻¹ c (x i)

/-- Pointwise evaluation of `ratgAvgLyapOp`. -/
@[simp]
lemma ratgAvgLyapOp_apply {N n : ℕ} (lamAv : Fin N → ℝ) (x : StateSpace N n) (i : Fin N) :
    ratgAvgLyapOp lamAv x i = (lamAv i)⁻¹ • x i := by
  rfl

/-- Symmetry of the weighted quadratic Lyapunov operator `ratgAvgLyapOp`. -/
lemma ratgAvgLyapOp_symm {N n : ℕ} (lamAv : Fin N → ℝ) (x y : StateSpace N n) :
    ⟪x, ratgAvgLyapOp lamAv y⟫ = ⟪ratgAvgLyapOp lamAv x, y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ratgAvgLyapOp_apply, ratgAvgLyapOp_apply, real_inner_smul_left, real_inner_smul_right]

private lemma sum_norm_le_sqrt_mul_norm {N n : ℕ} (x : StateSpace N n) :
    ∑ i : Fin N, ‖x i‖ ≤ √(N : ℝ) * ‖x‖ := by
  let ones : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ))
  let norms : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun i : Fin N ↦ ‖x i‖)
  have hinner : ⟪ones, norms⟫ = ∑ i : Fin N, ‖x i‖ := by simp [PiLp.inner_apply, ones, norms]
  have hones : ‖ones‖ = √(N : ℝ) := by
    have hsq : ‖ones‖ ^ 2 = (√(N : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Real.sq_sqrt (Nat.cast_nonneg N)]; simp [ones]
    nlinarith [norm_nonneg ones, Real.sqrt_nonneg (N : ℝ)]
  have hnorms : ‖norms‖ = ‖x‖ := by
    have hsq : ‖norms‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [norms]
    nlinarith [norm_nonneg norms, norm_nonneg x]
  rw [← hinner, ← hones, ← hnorms]
  exact real_inner_le_norm ones norms

/-- Averaged reduced-system quadratic Lyapunov function for R-ATG. -/
theorem lemma_rs_ralgo {N n : ℕ} (G : SimpleGraph (Fin N))
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {δ : ℝ} {lamAv : Fin N → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar)
    (hlam_pos : ∀ i, 0 < lamAv i)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 4 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ (β₁ β₂ β₃ β₄ : ℝ),
      0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧ 0 < β₄ ∧
      (∀ xTilde : StateSpace N n,
        β₁ * ‖xTilde‖ ^ 2 ≤ (1 / 2) * ⟪xTilde, ratgAvgLyapOp lamAv xTilde⟫ ∧
          (1 / 2) * ⟪xTilde, ratgAvgLyapOp lamAv xTilde⟫ ≤ β₂ * ‖xTilde‖ ^ 2) ∧
      (∀ xTilde : StateSpace N n,
        ⟪ratgAvgLyapOp lamAv xTilde, ratgReducedAvgField g δ lamAv xStar xTilde⟫ ≤
          -β₃ * ‖xTilde‖ ^ 2) ∧
      (∀ xTilde : StateSpace N n, ‖ratgAvgLyapOp lamAv xTilde‖ ≤ β₄ * ‖xTilde‖) := by
  obtain ⟨i₀⟩ := hG.nonempty
  have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Fin.pos i₀)
  have hsetup' := hsetup; rw [isProblemSetup_def] at hsetup'
  rcases hsetup' with ⟨hμ, hL, _, _, hlip⟩
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  set lMin : ℝ := Finset.univ.inf' huniv_ne (fun i : Fin N ↦ (lamAv i)⁻¹)
  set lMax : ℝ := Finset.univ.sup' huniv_ne (fun i : Fin N ↦ (lamAv i)⁻¹)
  have hlMin_pos : 0 < lMin := (Finset.lt_inf'_iff huniv_ne).2 fun i _ ↦ inv_pos.2 (hlam_pos i)
  have hlMax_pos : 0 < lMax := lt_of_lt_of_le (inv_pos.2 (hlam_pos i₀))
    (Finset.le_sup' (fun i : Fin N ↦ (lamAv i)⁻¹) (Finset.mem_univ i₀))
  have hl_bounds : ∀ i : Fin N, lMin ≤ (lamAv i)⁻¹ ∧ (lamAv i)⁻¹ ≤ lMax := fun i ↦
    ⟨Finset.inf'_le (fun j : Fin N ↦ (lamAv j)⁻¹) (Finset.mem_univ i),
      Finset.le_sup' (fun j : Fin N ↦ (lamAv j)⁻¹) (Finset.mem_univ i)⟩
  set r : ℝ := δ * (N : ℝ) * (L : ℝ) ^ 2 / (4 * μ)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]
    linarith [(lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * (L : ℝ) ^ 2)).1 hδ₁]
  set c : ℝ := (1 - r) / 2
  have hc_pos : 0 < c := by dsimp only [c]; linarith
  have h1c_pos : 0 < 1 - c := by dsimp only [c]; linarith
  have hcoeff_a_pos : 0 < δ * μ * (1 - r) / (1 + r) := by
    have : 0 < 1 - r := by linarith
    have : 0 < 1 + r := by linarith
    positivity
  set β₃ : ℝ := min c ((δ * μ * (1 - r) / (1 + r)) / (N : ℝ))
  refine ⟨lMin / 2, lMax / 2, β₃, lMax, by positivity, by positivity,
    lt_min hc_pos (div_pos hcoeff_a_pos hN_pos), hlMax_pos, ?_, ?_, ?_⟩
  · intro xTilde
    have hinner : ⟪xTilde, ratgAvgLyapOp lamAv xTilde⟫ =
        ∑ i : Fin N, (lamAv i)⁻¹ * ‖xTilde i‖ ^ 2 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [ratgAvgLyapOp_apply, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hinner, PiLp.norm_sq_eq_of_L2]
    constructor
    · have hle : lMin * ∑ i : Fin N, ‖xTilde i‖ ^ 2 ≤
          ∑ i : Fin N, (lamAv i)⁻¹ * ‖xTilde i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl_bounds i).1 (sq_nonneg _)
      linarith
    · have hle : ∑ i : Fin N, (lamAv i)⁻¹ * ‖xTilde i‖ ^ 2 ≤
          lMax * ∑ i : Fin N, ‖xTilde i‖ ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hl_bounds i).2 (sq_nonneg _)
      linarith
  · intro xTilde
    set μAv := avgVec xTilde
    set xPerp := disagreeVec xTilde
    set x := xTilde + consensusVec N xStar
    have hinner_eq :
        ⟪ratgAvgLyapOp lamAv xTilde, ratgReducedAvgField g δ lamAv xStar xTilde⟫ =
          -‖xPerp‖ ^ 2 - δ * ⟪μAv, ∑ i : Fin N, g i (xTilde i + xStar)⟫ := by
      have hterm :
          ⟪ratgAvgLyapOp lamAv xTilde, ratgReducedAvgField g δ lamAv xStar xTilde⟫ =
            ∑ i : Fin N, ⟪xTilde i, -xPerp i - δ • avgVec (stackGrad g x)⟫ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ratgAvgLyapOp_apply, ratgReducedAvgField_apply, real_inner_smul_left,
          real_inner_smul_right, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt (hlam_pos i)), one_mul]
        congr 1; simp only [xPerp, disagreeVec_apply]; abel
      have hsplit : ∑ i : Fin N, ⟪xTilde i, -xPerp i - δ • avgVec (stackGrad g x)⟫ =
          -⟪xTilde, xPerp⟫ - δ * ⟪∑ i : Fin N, xTilde i, avgVec (stackGrad g x)⟫ := by
        have h1 : ∀ i : Fin N,
            ⟪xTilde i, -xPerp i - δ • avgVec (stackGrad g x)⟫ =
              -⟪xTilde i, xPerp i⟫ - δ * ⟪xTilde i, avgVec (stackGrad g x)⟫ := fun i ↦ by
          rw [inner_sub_right, inner_neg_right, real_inner_smul_right]
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
          ← sum_inner, PiLp.inner_apply]
      have hterm1 : ⟪xTilde, xPerp⟫ = ‖xPerp‖ ^ 2 := by
        conv_lhs => rw [show xTilde = consensusVec N μAv + xPerp by
          simp [xPerp, disagreeVec_def, μAv]]
        rw [inner_add_left, inner_consensusVec_disagreeVec, zero_add, real_inner_self_eq_norm_sq]
      have hterm2 : ⟪∑ i : Fin N, xTilde i, avgVec (stackGrad g x)⟫ =
          ⟪μAv, ∑ i : Fin N, g i (xTilde i + xStar)⟫ := by
        have hsum_x : ∑ i : Fin N, xTilde i = (N : ℝ) • μAv := by
          rw [show μAv = (N : ℝ)⁻¹ • ∑ i : Fin N, xTilde i from avgVec_def xTilde,
            smul_smul, mul_inv_cancel₀ (ne_of_gt hN_pos), one_smul]
        have hgrad : avgVec (stackGrad g x) =
            (N : ℝ)⁻¹ • ∑ i : Fin N, g i (xTilde i + xStar) := by
          rw [avgVec_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [x]
        rw [hsum_x, hgrad, real_inner_smul_left, real_inner_smul_right,
          ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hN_pos), one_mul]
      rw [hterm, hsplit, hterm1, hterm2]
    have hgrad_split :
        ∑ i : Fin N, g i (xTilde i + xStar) =
          aggGrad g (μAv + xStar) +
            ∑ i : Fin N, (g i (xTilde i + xStar) - g i (μAv + xStar)) := by
      rw [aggGrad_def, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by abel
    have hmono : μ * ‖μAv‖ ^ 2 ≤ ⟪μAv, aggGrad g (μAv + xStar)⟫ := by
      have hm := hsetup.strong_monotone xStar (μAv + xStar)
      rwa [add_sub_cancel_right, hsetup.aggGrad_eq_zero_of_isMinOn hxStar, sub_zero,
        real_inner_comm] at hm
    have hlip_err :
        ‖∑ i : Fin N, (g i (xTilde i + xStar) - g i (μAv + xStar))‖ ≤
          (L : ℝ) * √(N : ℝ) * ‖xPerp‖ := by
      calc
        _ ≤ ∑ i : Fin N, ‖g i (xTilde i + xStar) - g i (μAv + xStar)‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin N, (L : ℝ) * ‖xPerp i‖ := Finset.sum_le_sum fun i _ ↦ by
              have hsub : (xTilde i + xStar) - (μAv + xStar) = xPerp i := by
                simp only [xPerp, disagreeVec_apply, μAv]; abel
              simpa [dist_eq_norm, hsub] using (hlip i).dist_le_mul (xTilde i + xStar) (μAv + xStar)
        _ = (L : ℝ) * ∑ i : Fin N, ‖xPerp i‖ := (Finset.mul_sum _ _ _).symm
        _ ≤ (L : ℝ) * (√(N : ℝ) * ‖xPerp‖) :=
            mul_le_mul_of_nonneg_left (sum_norm_le_sqrt_mul_norm xPerp) (le_of_lt hL)
        _ = (L : ℝ) * √(N : ℝ) * ‖xPerp‖ := by ring
    have hcross :
        -⟪μAv, ∑ i : Fin N, (g i (xTilde i + xStar) - g i (μAv + xStar))⟫ ≤
          (L : ℝ) * √(N : ℝ) * ‖μAv‖ * ‖xPerp‖ := by
      have h1 := le_trans (neg_le_abs _) (abs_real_inner_le_norm μAv
        (∑ i : Fin N, (g i (xTilde i + xStar) - g i (μAv + xStar))))
      have h2 := mul_le_mul_of_nonneg_left hlip_err (norm_nonneg μAv)
      linarith
    have hquad_step :
        ⟪ratgAvgLyapOp lamAv xTilde, ratgReducedAvgField g δ lamAv xStar xTilde⟫ ≤
          -‖xPerp‖ ^ 2 - δ * μ * ‖μAv‖ ^ 2 +
            (δ * (L : ℝ) * √(N : ℝ)) * ‖μAv‖ * ‖xPerp‖ := by
      rw [hinner_eq, hgrad_split, inner_add_right]
      nlinarith [hmono, hcross, hδ₀]
    set K : ℝ := δ * (L : ℝ) * √(N : ℝ)
    have hK_sq : K ^ 2 = 4 * δ * μ * r := by
      dsimp only [K, r]; rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hN_pos)]
      field_simp [ne_of_gt hμ]
    have hcs_quad :
        K * ‖μAv‖ * ‖xPerp‖ ≤ (1 - c) * ‖xPerp‖ ^ 2 + (K ^ 2 / (4 * (1 - c))) * ‖μAv‖ ^ 2 := by
      have hsq_nn : 0 ≤ (2 * (1 - c) * ‖xPerp‖ - K * ‖μAv‖) ^ 2 := sq_nonneg _
      have halg : 4 * (1 - c) *
          ((1 - c) * ‖xPerp‖ ^ 2 + (K ^ 2 / (4 * (1 - c))) * ‖μAv‖ ^ 2 - K * ‖μAv‖ * ‖xPerp‖) =
          (2 * (1 - c) * ‖xPerp‖ - K * ‖μAv‖) ^ 2 := by
        field_simp [ne_of_gt h1c_pos]; ring
      nlinarith [h1c_pos, hsq_nn, halg]
    have hcoeff_eq : δ * μ - K ^ 2 / (4 * (1 - c)) = δ * μ * (1 - r) / (1 + r) := by
      rw [hK_sq, show 1 - c = (1 + r) / 2 by dsimp only [c]; ring]
      have h1r : 1 + r ≠ 0 := by linarith
      field_simp [h1r]; ring
    have hβ₃_c : β₃ ≤ c := min_le_left _ _
    have hβ₃_a : β₃ * (N : ℝ) ≤ δ * μ * (1 - r) / (1 + r) :=
      (le_div_iff₀ hN_pos).1 (min_le_right _ _)
    have hpyth := norm_sq_eq_consensus_add_disagree xTilde
    nlinarith [hquad_step, hcs_quad, hcoeff_eq, hβ₃_c, hβ₃_a, hpyth,
      sq_nonneg ‖μAv‖, sq_nonneg ‖xPerp‖]
  · intro xTilde
    have hsq : ‖ratgAvgLyapOp lamAv xTilde‖ ^ 2 ≤ (lMax * ‖xTilde‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [ratgAvgLyapOp_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h0 : 0 ≤ (lamAv i)⁻¹ := inv_nonneg.2 (le_of_lt (hlam_pos i))
      have hsq1 : ((lamAv i)⁻¹) ^ 2 ≤ lMax ^ 2 := by nlinarith [(hl_bounds i).2]
      nlinarith [sq_nonneg ‖xTilde i‖]
    nlinarith [norm_nonneg (ratgAvgLyapOp lamAv xTilde),
      mul_nonneg (le_of_lt hlMax_pos) (norm_nonneg xTilde)]

/-! ### 5. Global Exponential Stability of Singularly Perturbed R-ATG and Theorem 3 -/

/-- Single-agent coordinate projection on `StateSpace N n`. -/
private def agentCoordOp {N n : ℕ} (i : Fin N) : StateSpace N n →ₗ[ℝ] StateSpace N n where
  toFun x := WithLp.toLp 2 (fun j ↦ if j = i then x i else 0)
  map_add' x y := by apply PiLp.ext; intro j; by_cases h : j = i <;> simp [h]
  map_smul' c x := by apply PiLp.ext; intro j; by_cases h : j = i <;> simp [h]

private lemma norm_agentCoordOp_le {N n : ℕ} (i : Fin N) (x : StateSpace N n) :
    ‖agentCoordOp i x‖ ≤ ‖x‖ := by
  have hsq : ‖agentCoordOp i x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [agentCoordOp, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with h
    · subst h; exact le_rfl
    · simp
  nlinarith [norm_nonneg (agentCoordOp i x), norm_nonneg x]

private lemma weighted_state_eq_sum_agentCoordOp {N n : ℕ} (w : Fin N → ℝ) (x : StateSpace N n) :
    WithLp.toLp 2 (fun i : Fin N ↦ w i • x i) = ∑ i : Fin N, w i • agentCoordOp i x := by
  apply PiLp.ext; intro j
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, agentCoordOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hne; simp [hne.symm]
  · intro hmem; exact (hmem (Finset.mem_univ j)).elim

/-- Uniform-in-`t₀` global exponential stability of the singularly perturbed R-ATG dynamics. -/
theorem ratg_sp_ges {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {δ ρ : ℝ}
    {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar)
    (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta)
    (hρ : 0 < ρ) (hδ₀ : 0 < δ) (hδ₁ : δ < 4 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ γbar > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar,
        ∃ κ₁ > 0, ∃ κ₂ > 0, ∀ t₀ (x₀ : StateSpace N n) (z₀ : admmOrthSub G n ρ) k,
          let s := spTraj (ratgSlowField G g δ ρ lam xStar)
            (ratgFastMap G g α ρ lam beta xStar) γ t₀ x₀ z₀ k
          Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zPerpEq G g ρ xStar s.1‖ ^ 2) ≤
            κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zPerpEq G g ρ xStar x₀‖ ^ 2) *
              Real.exp (-κ₂ * (k : ℝ)) := by
  obtain ⟨i₀⟩ := hG.nonempty
  have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
  have hsetup' := hsetup; rw [isProblemSetup_def] at hsetup'
  rcases hsetup' with ⟨_, hL, _, _, hlip⟩
  have himp' := himp; rw [hasNetworkImperfections_def] at himp'
  rcases himp' with ⟨⟨Tmax, hcyc⟩, hlam_ex⟩
  rw [isEssentiallyCyclic_def] at hcyc
  have hTmax_pos : (0 : ℝ) < (Tmax : ℝ) := Nat.cast_pos.2 (by have := hcyc.1; omega)
  choose lamAv hlam_avg using hlam_ex
  have hlam_bd : ∀ i : Fin N, (Tmax : ℝ)⁻¹ ≤ lamAv i ∧ lamAv i ≤ 1 := fun i ↦
    hasUniformTimeAvg_bounds_of_cyclic hcyc.1 (fun t ↦ (hcyc.2 t).1 i) (hlam_avg i)
  have hlam_pos : ∀ i : Fin N, 0 < lamAv i := fun i ↦
    lt_of_lt_of_le (inv_pos.2 hTmax_pos) (hlam_bd i).1
  rcases lemma_rs_ralgo G hG hsetup hxStar hlam_pos hδ₀ hδ₁ with
    ⟨β₁, β₂, β₃, β₄, hβ₁, hβ₂, hβ₃, hβ₄, hS_bd, hS_dec, hS_norm⟩
  let baseRed : StateSpace N n → StateSpace N n := fun xTilde ↦
    -disagreeVec xTilde -
      δ • consensusVec N (avgVec (stackGrad g (xTilde + consensusVec N xStar)))
  let rRed : StateSpace N n → ℕ → StateSpace N n := fun xTilde t ↦
    ratgSlowField G g δ ρ lam xStar xTilde (zPerpEq G g ρ xStar xTilde) t
  let rAv : StateSpace N n → StateSpace N n := ratgReducedAvgField g δ lamAv xStar
  set Lr : ℝ := 1 + δ * (L : ℝ)
  have hLr : 0 < Lr := by positivity
  have hbase_lip : ∀ x₁ x₂ : StateSpace N n, ‖baseRed x₁ - baseRed x₂‖ ≤ Lr * ‖x₁ - x₂‖ := by
    intro x₁ x₂
    have hdis_sub : disagreeVec x₁ - disagreeVec x₂ = disagreeVec (x₁ - x₂) := by
      apply PiLp.ext; intro i
      simp only [PiLp.sub_apply, disagreeVec_apply, avgVec_def]
      rw [sub_sub_sub_comm, ← smul_sub, ← Finset.sum_sub_distrib]
    have hgrad_sub :
        consensusVec N (avgVec (stackGrad g (x₁ + consensusVec N xStar))) -
          consensusVec N (avgVec (stackGrad g (x₂ + consensusVec N xStar))) =
        consensusVec N (avgVec (stackGrad g (x₁ + consensusVec N xStar) -
          stackGrad g (x₂ + consensusVec N xStar))) := by
      apply PiLp.ext; intro i
      simp only [PiLp.sub_apply, consensusVec_apply, avgVec_def]
      rw [← smul_sub, ← Finset.sum_sub_distrib]
    have hdiff : baseRed x₁ - baseRed x₂ =
        -disagreeVec (x₁ - x₂) -
          δ • consensusVec N (avgVec (stackGrad g (x₁ + consensusVec N xStar) -
            stackGrad g (x₂ + consensusVec N xStar))) := by
      dsimp only [baseRed]; rw [← hdis_sub, ← hgrad_sub, smul_sub]; abel
    have hdis_le : ∀ y : StateSpace N n, ‖disagreeVec y‖ ≤ ‖y‖ := fun y ↦ by
      have := norm_sq_eq_consensus_add_disagree y
      nlinarith [norm_nonneg (disagreeVec y), norm_nonneg y, sq_nonneg ‖avgVec y‖]
    have hcon_le : ∀ y : StateSpace N n, ‖consensusVec N (avgVec y)‖ ≤ ‖y‖ := fun y ↦ by
      have h1 := norm_sq_eq_consensus_add_disagree y
      have h2 := norm_sq_consensusVec (N := N) (avgVec y)
      nlinarith [norm_nonneg (consensusVec N (avgVec y)), norm_nonneg y,
        sq_nonneg ‖disagreeVec y‖]
    rw [hdiff]
    calc
      _ ≤ ‖-disagreeVec (x₁ - x₂)‖ +
            ‖δ • consensusVec N (avgVec (stackGrad g (x₁ + consensusVec N xStar) -
              stackGrad g (x₂ + consensusVec N xStar)))‖ := norm_sub_le _ _
      _ = ‖disagreeVec (x₁ - x₂)‖ +
            δ * ‖consensusVec N (avgVec (stackGrad g (x₁ + consensusVec N xStar) -
              stackGrad g (x₂ + consensusVec N xStar)))‖ := by
          rw [norm_neg, norm_smul, Real.norm_of_nonneg (le_of_lt hδ₀)]
      _ ≤ ‖x₁ - x₂‖ + δ * ‖stackGrad g (x₁ + consensusVec N xStar) -
            stackGrad g (x₂ + consensusVec N xStar)‖ := by gcongr; exacts [hdis_le _, hcon_le _]
      _ ≤ ‖x₁ - x₂‖ + δ * ((L : ℝ) * ‖x₁ - x₂‖) := by
          gcongr
          simpa [dist_eq_norm, show (x₁ + consensusVec N xStar) - (x₂ + consensusVec N xStar) =
            x₁ - x₂ by abel] using (lipschitzWith_stackGrad hlip).dist_le_mul
              (x₁ + consensusVec N xStar) (x₂ + consensusVec N xStar)
      _ = Lr * ‖x₁ - x₂‖ := by dsimp only [Lr]; ring
  have hrRed_eq : ∀ xTilde t, rRed xTilde t =
      ∑ i : Fin N, boolInd (lam t i) • agentCoordOp i (baseRed xTilde) := fun xTilde t ↦ by
    dsimp only [rRed]
    rw [ratgSlowField_at_zPerpEq G g hG hρ lam xStar xTilde t]
    have heq : agentActOp (lam t) (baseRed xTilde) =
        WithLp.toLp 2 (fun i : Fin N ↦ boolInd (lam t i) • baseRed xTilde i) := by
      apply PiLp.ext; intro i; simp
    rw [heq]; exact weighted_state_eq_sum_agentCoordOp (fun i ↦ boolInd (lam t i)) (baseRed xTilde)
  have hrAv_eq : ∀ xTilde, rAv xTilde =
      ∑ i : Fin N, lamAv i • agentCoordOp i (baseRed xTilde) := fun xTilde ↦ by
    have hrew : rAv xTilde = WithLp.toLp 2 (fun i : Fin N ↦ lamAv i • baseRed xTilde i) := by
      apply PiLp.ext; intro i
      simp only [rAv, baseRed, ratgReducedAvgField_apply, PiLp.sub_apply, PiLp.neg_apply,
        PiLp.smul_apply, disagreeVec_apply, consensusVec_apply]
      congr 1; abel
    rw [hrew]; exact weighted_state_eq_sum_agentCoordOp lamAv (baseRed xTilde)
  have hφ_rs_lip : ∀ i x₁ x₂,
      ‖agentCoordOp i (baseRed x₁) - agentCoordOp i (baseRed x₂)‖ ≤ Lr * ‖x₁ - x₂‖ :=
    fun i x₁ x₂ ↦ by rw [← map_sub]; exact le_trans (norm_agentCoordOp_le i _) (hbase_lip x₁ x₂)
  have havg_rs : ∀ ε > 0, ∃ T₀ : ℕ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, ∀ t : ℕ, ∀ x₁ x₂ : StateSpace N n,
      ‖((T : ℝ)⁻¹) • (∑ τ ∈ Finset.Icc (t + 1) (t + T),
        ((rRed x₁ τ - rAv x₁) - (rRed x₂ τ - rAv x₂)))‖ ≤ ε * ‖x₁ - x₂‖ := by
    simpa only [← hrRed_eq, ← hrAv_eq] using
      uniform_cesaro_lip_of_finite_sum (le_of_lt hLr) hlam_avg hφ_rs_lip
  have hrRed_lip : ∀ x₁ x₂ t, ‖rRed x₁ t - rRed x₂ t‖ ≤ Lr * ‖x₁ - x₂‖ := fun x₁ x₂ t ↦ by
    dsimp only [rRed]
    rw [ratgSlowField_at_zPerpEq G g hG hρ lam xStar x₁ t,
      ratgSlowField_at_zPerpEq G g hG hρ lam xStar x₂ t, ← map_sub]
    exact le_trans (norm_agentActOp_le (lam t) _) (hbase_lip x₁ x₂)
  have hrAv_lip : ∀ x₁ x₂, ‖rAv x₁ - rAv x₂‖ ≤ Lr * ‖x₁ - x₂‖ := fun x₁ x₂ ↦ by
    have hrew : rAv x₁ - rAv x₂ =
        WithLp.toLp 2 (fun i : Fin N ↦ lamAv i • (baseRed x₁ - baseRed x₂) i) := by
      apply PiLp.ext; intro i
      simp only [rAv, baseRed, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply,
        ratgReducedAvgField_apply, disagreeVec_apply, consensusVec_apply, ← smul_sub]
      congr 1; abel
    rw [hrew]
    exact le_trans (norm_weighted_state_le (fun i ↦ ⟨le_of_lt (hlam_pos i), (hlam_bd i).2⟩) _)
      (hbase_lip x₁ x₂)
  have hrAv_zero : rAv 0 = 0 := by
    apply PiLp.ext; intro i
    rw [ratgReducedAvgField_apply, avgVec_zero, PiLp.zero_apply, sub_zero, zero_add]
    have hgrad : avgVec (stackGrad g (consensusVec N xStar)) = 0 := by
      rw [avgVec_def]
      have hsum : ∑ j : Fin N, stackGrad g (consensusVec N xStar) j = aggGrad g xStar := by
        rw [aggGrad_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hsum, hsetup.aggGrad_eq_zero_of_isMinOn hxStar, smul_zero]
    rw [hgrad, smul_zero, sub_zero, smul_zero]
  rcases discrete_averaging_quadratic
    (hr_zero := fun t ↦ ratgSlowField_zero_eq G hG hsetup hxStar hρ lam t)
    (hrav_zero := hrAv_zero)
    (hLr := hLr) (hr_lip := hrRed_lip) (hrav_lip := hrAv_lip) (havg := havg_rs)
    (S := ratgAvgLyapOp lamAv) (β₁ := β₁) (β₂ := β₂) (β₃ := β₃) (LS := β₄)
    hβ₁ hβ₂ hβ₃ hβ₄ (ratgAvgLyapOp_symm lamAv) hS_norm hS_bd hS_dec with
    ⟨γbar₁, hγbar₁, W, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hW_bd, hW_dec, hW_lip⟩
  rcases exists_lipschitz_ratgSlowField G hlip δ hρ lam xStar with ⟨Lf, hLf, hf_lip⟩
  rcases exists_lipschitz_zPerpEq G hlip hρ xStar with ⟨Leq, hLeq, hzeq_lip⟩
  rcases lemma_bl_ralgo G g xStar hρ himp hlink with ⟨αbar, hαbar, hbl⟩
  refine ⟨αbar, hαbar, fun α hα ↦ ?_⟩
  rcases hbl α hα with ⟨U, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hU_bd, hU_dec, hU_lip⟩
  rcases exists_lipschitz_ratgFastMap G g α ρ lam beta xStar with ⟨Lg, hLg, hg_lip⟩
  rcases theorem_generic_family
    hLf hLg hLeq hγbar₁ hf_lip hg_lip hzeq_lip
    (fun t ↦ ratgSlowField_zero_eq G hG hsetup hxStar hρ lam t)
    (fun xTilde t ↦ ratgFastMap_zPerpEq G g hρ lam beta xStar xTilde t)
    hb₁ hb₂ hb₃ hb₄ hU_bd hU_dec hU_lip
    hc₁ hc₂ hc₃ hc₄ hW_bd hW_dec hW_lip with ⟨γbar, hγbar, hsp⟩
  exact ⟨γbar, hγbar.1, hsp⟩

/-- Global exponential convergence of R-ATG (sharp repair under uniform link averages). -/
theorem theorem_ratg_convergence {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {δ ρ : ℝ}
    {lam : ℕ → Fin N → Bool} {beta : ℕ → Arc G → Bool}
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar)
    (himp : HasNetworkImperfections G lam beta)
    (hlink : HasUniformLinkAverages G lam beta)
    (hρ : 0 < ρ) (hδ₀ : 0 < δ) (hδ₁ : δ < 4 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ αbar ∈ Set.Ioo (0 : ℝ) 1, ∀ α ∈ Set.Ioo (0 : ℝ) αbar,
      ∃ γbar > 0, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar,
        ∃ κ₁ > 0, ∃ κ₂ > 0,
          ∀ (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) (i : Fin N),
            ‖(ratgTraj G g γ δ α ρ lam beta x₀ z₀ t).1 i - xStar‖ ≤
              κ₁ * Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
                ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2) *
                Real.exp (-κ₂ * (t : ℝ)) := by
  rcases ratg_sp_ges G hG hsetup hxStar himp hlink hρ hδ₀ hδ₁ with ⟨αbar, hαbar, hα_all⟩
  refine ⟨αbar, hαbar, fun α hα ↦ ?_⟩
  rcases hα_all α hα with ⟨γbar, hγbar, hγ_all⟩
  refine ⟨γbar, hγbar, fun γ hγ ↦ ?_⟩
  rcases hγ_all γ hγ with ⟨κ₁, hκ₁, κ₂, hκ₂, hges⟩
  refine ⟨κ₁, hκ₁, κ₂, hκ₂, fun x₀ z₀ t i ↦ ?_⟩
  have heq := (ratgTraj_eq_spTraj G g γ δ α hρ lam beta xStar x₀ z₀ t).1
  set s := spTraj (ratgSlowField G g δ ρ lam xStar)
    (ratgFastMap G g α ρ lam beta xStar) γ 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t
  have hcoord : (ratgTraj G g γ δ α ρ lam beta x₀ z₀ t).1 i - xStar = s.1 i := by
    have h := congrArg (fun v : StateSpace N n ↦ v i) heq
    simpa [PiLp.sub_apply, consensusVec_apply] using h
  calc
    ‖(ratgTraj G g γ δ α ρ lam beta x₀ z₀ t).1 i - xStar‖
        = ‖s.1 i‖ := by rw [hcoord]
    _ ≤ ‖s.1‖ := PiLp.norm_apply_le s.1 i
    _ = Real.sqrt (‖s.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg s.1)).symm
    _ ≤ Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zPerpEq G g ρ xStar s.1‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ κ₁ * Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
          ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2) *
          Real.exp (-κ₂ * (t : ℝ)) :=
        hges 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t

end
end
end Papers.arxiv_2309_14142
