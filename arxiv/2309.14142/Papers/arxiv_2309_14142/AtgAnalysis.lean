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

/-!
# Section IV Convergence Analysis of ATG (`arXiv:2309.14142v1`)

This module formalizes Section IV of `arXiv:2309.14142v1` under standard Lean axioms:

1. Singularly perturbed reformulation of Algorithm 1 (ATG) via the slow vector field
   `atgSlowField` and fast map `atgFastMap`, invariance of `projB` (`atg_projB_invariant`),
   exact trajectory correspondence (`atgTraj_eq_spTraj`), equilibrium identities
   (`atgFastMap_zPerpEq`, `atgSlowField_at_zPerpEq`, `atgSlowField_zero_eq`), and uniform
   Lipschitz continuity (`exists_lipschitz_atgSlowField`, `exists_lipschitz_atgFastMap`).
2. Lemma 3 (`lemma_bl_algo`): quadratic Lyapunov function for the ATG boundary layer.
3. Lemma 4 (`lemma_rs_algo`): quadratic consensus/disagreement Lyapunov function for the ATG
   reduced system, uniform over step sizes `γ ∈ (0, 1)`.
4. Uniform-in-initial-time global exponential stability of the ATG singularly perturbed system
   (`atg_sp_ges`) and Theorem 2 (`theorem_atg_convergence`, sharp step-size repair).
-/

namespace Papers.arxiv_2309_14142

open scoped BigOperators RealInnerProductSpace NNReal

public section
noncomputable section

/-! ### 1. Singularly Perturbed Reformulation of ATG -/

/-- Slow vector field `f(x̃, z_⊥, t)` of the singularly perturbed ATG system (`eq:sp_system`). -/
def atgSlowField {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (zPerp : admmOrthSub G n ρ) (_t : ℕ) : StateSpace N n :=
  let x := xTilde + consensusVec N xStar
  (scaleOp G ρ (x + incXAdjOp G (basisM G ρ zPerp)) - x) -
    δ • scaleOp G ρ (stackGrad g x + incGAdjOp G (basisM G ρ zPerp))

lemma atgSlowField_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (zPerp : admmOrthSub G n ρ) (t : ℕ) :
    atgSlowField G g δ ρ xStar xTilde zPerp t =
      (scaleOp G ρ ((xTilde + consensusVec N xStar) + incXAdjOp G (basisM G ρ zPerp)) -
        (xTilde + consensusVec N xStar)) -
        δ • scaleOp G ρ (stackGrad g (xTilde + consensusVec N xStar) +
          incGAdjOp G (basisM G ρ zPerp)) := by rfl

/-- Fast map `g(z_⊥, x̃, t)` of the singularly perturbed ATG system (`eq:sp_system`). -/
def atgFastMap {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (zPerp : admmOrthSub G n ρ) (xTilde : StateSpace N n) (_t : ℕ) : admmOrthSub G n ρ :=
  let x := xTilde + consensusVec N xStar
  zPerp - α • opF G ρ zPerp +
    (2 * α * ρ) • projM G ρ (swapOp G (incOp G (dualScaleOp G ρ (stackPair g x))))

lemma atgFastMap_def {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (zPerp : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ) :
    atgFastMap G g α ρ xStar zPerp xTilde t =
      zPerp - α • opF G ρ zPerp +
        (2 * α * ρ) • projM G ρ
          (swapOp G (incOp G (dualScaleOp G ρ
            (stackPair g (xTilde + consensusVec N xStar))))) := by rfl

/-- Invariance of the `ker(K)` dual projection along ATG (`eq:algo_transformed_bz`). -/
theorem atg_projB_invariant {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    projB G ρ (atgTraj G g γ δ α ρ x₀ z₀ t).2 = projB G ρ z₀ := by
  induction t with
  | zero => rw [atgTraj_zero]
  | succ t ih =>
    rw [atgTraj_succ, atgLocalStep_eq_atgAggStep, atgAggStep_snd, map_add, map_sub, map_smul,
      map_smul, lemma_results_B_K G hρ, lemma_results_B_P_A G hρ, smul_zero, smul_zero,
      sub_zero, add_zero, ih]

/-- Exact correspondence between the shifted ATG trajectory `(x^t - 1 x⋆, Mᵀ z^t)` and the
singularly perturbed trajectory `spTraj` (`eq:sp_system`). -/
theorem atgTraj_eq_spTraj {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (γ δ α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (xStar : EuclideanSpace ℝ (Fin n))
    (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) :
    (atgTraj G g γ δ α ρ x₀ z₀ t).1 - consensusVec N xStar =
      (spTraj (atgSlowField G g δ ρ xStar) (atgFastMap G g α ρ xStar) γ 0
        (x₀ - consensusVec N xStar) (projM G ρ z₀) t).1 ∧
    projM G ρ (atgTraj G g γ δ α ρ x₀ z₀ t).2 =
      (spTraj (atgSlowField G g δ ρ xStar) (atgFastMap G g α ρ xStar) γ 0
        (x₀ - consensusVec N xStar) (projM G ρ z₀) t).2 := by
  induction t with
  | zero =>
    rw [atgTraj_zero, spTraj_zero]
    exact ⟨rfl, rfl⟩
  | succ t ih =>
    rcases ih with ⟨ih1, ih2⟩
    set st := atgTraj G g γ δ α ρ x₀ z₀ t
    set sp := spTraj (atgSlowField G g δ ρ xStar) (atgFastMap G g α ρ xStar) γ 0
      (x₀ - consensusVec N xStar) (projM G ρ z₀) t
    have hx : sp.1 + consensusVec N xStar = st.1 := by
      rw [← ih1]
      abel
    constructor
    · rw [atgTraj_succ, atgLocalStep_eq_atgAggStep, atgAggStep_fst, spTraj_succ]
      dsimp only
      rw [atgSlowField_def, hx, ← ih2, ← incXAdjOp_eq_incXAdjOp_projM G hρ st.2,
        ← incGAdjOp_eq_incGAdjOp_projM G hρ st.2, ← ih1]
      simp only [smul_sub, ← mul_smul]
      abel
    · rw [atgTraj_succ, atgLocalStep_eq_atgAggStep, atgAggStep_snd, spTraj_succ]
      dsimp only
      rw [atgFastMap_def, hx, ← ih2, map_add, map_sub, map_smul, map_smul, opF_apply,
        ← admmOp_eq_admmOp_projM G ρ st.2]

/-- Equilibrium fixed-point identity for `atgFastMap` at `zPerpEq`. -/
lemma atgFastMap_zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (t : ℕ) :
    atgFastMap G g α ρ xStar (zPerpEq G g ρ xStar xTilde) xTilde t =
      zPerpEq G g ρ xStar xTilde := by
  rw [atgFastMap_def]
  set v := projM G ρ
    (swapOp G (incOp G (dualScaleOp G ρ (stackPair g (xTilde + consensusVec N xStar)))))
  have hop : opF G ρ (zPerpEq G g ρ xStar xTilde) = (2 * ρ) • v := by
    rw [zPerpEq_def, map_smul, opF_opFInv G hρ]
  rw [hop, smul_smul, show α * (2 * ρ) = 2 * α * ρ by ring, sub_add_cancel]

/-- Reduced-system vector field identity (`eq:rs_algo`): substituting `zPerpEq` into
`atgSlowField` yields `-disagreeVec xTilde - δ • consensusVec N (avgVec (stackGrad g x))`. -/
lemma atgSlowField_at_zPerpEq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) {ρ : ℝ} (hG : G.Connected) (hρ : 0 < ρ) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) (t : ℕ) :
    atgSlowField G g δ ρ xStar xTilde (zPerpEq G g ρ xStar xTilde) t =
      -disagreeVec xTilde -
        δ • consensusVec N (avgVec (stackGrad g (xTilde + consensusVec N xStar))) := by
  obtain ⟨i₀⟩ := hG.nonempty
  have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
  rcases eq_results_equilibrium G g hG hρ xStar xTilde with ⟨h1, h2⟩
  rw [atgSlowField_def, h1, h2, avgVec_add, avgVec_consensusVec, consensusVec_add,
    disagreeVec_def]
  abel

/-- Origin equilibrium of the reduced ATG slow vector field (`f(0, z_⊥^{eq}(0), t) = 0`). -/
lemma atgSlowField_zero_eq {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {xStar : EuclideanSpace ℝ (Fin n)} (δ : ℝ) {ρ : ℝ}
    (hG : G.Connected) (hρ : 0 < ρ) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (t : ℕ) :
    atgSlowField G g δ ρ xStar 0 (zPerpEq G g ρ xStar 0) t = 0 := by
  rw [atgSlowField_at_zPerpEq G g δ hG hρ xStar 0 t, disagreeVec_zero, zero_add]
  have havg : avgVec (stackGrad g (consensusVec N xStar)) = 0 := by
    rw [avgVec_def]
    have hsum : ∑ i : Fin N, stackGrad g (consensusVec N xStar) i = aggGrad g xStar := by
      rw [aggGrad_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [stackGrad_apply, consensusVec_apply]
    rw [hsum, hsetup.aggGrad_eq_zero_of_isMinOn hxStar, smul_zero]
  rw [havg, consensusVec_zero, smul_zero, neg_zero, sub_zero]

/-- Lipschitz bound for `stackPair g` under componentwise `L`-Lipschitz gradients. -/
private lemma norm_stackPair_sub_le {N n : ℕ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (y₁ y₂ : StateSpace N n) :
    ‖stackPair g y₁ - stackPair g y₂‖ ≤ (1 + (L : ℝ)) * ‖y₁ - y₂‖ := by
  have hsq : ‖stackPair g y₁ - stackPair g y₂‖ ^ 2 ≤ ((1 + (L : ℝ)) * ‖y₁ - y₂‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hprod : ‖(stackPair g y₁ - stackPair g y₂) i‖ ^ 2 =
        ‖y₁ i - y₂ i‖ ^ 2 + ‖g i (y₁ i) - g i (y₂ i)‖ ^ 2 := by
      simpa [PiLp.sub_apply, stackPair_apply, WithLp.ofLp_sub] using
        (WithLp.prod_norm_sq_eq_of_L2 (x := (stackPair g y₁ - stackPair g y₂) i))
    have hlip : ‖g i (y₁ i) - g i (y₂ i)‖ ≤ (L : ℝ) * ‖y₁ i - y₂ i‖ := by
      simpa [dist_eq_norm] using (hg i).dist_le_mul (y₁ i) (y₂ i)
    have hlip_sq : ‖g i (y₁ i) - g i (y₂ i)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖y₁ i - y₂ i‖ ^ 2 := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [hprod, PiLp.sub_apply]
    have hL : 0 ≤ (L : ℝ) := NNReal.coe_nonneg L
    nlinarith [sq_nonneg ‖y₁ i - y₂ i‖]
  have hnonneg : 0 ≤ (1 + (L : ℝ)) * ‖y₁ - y₂‖ := by positivity
  nlinarith [norm_nonneg (stackPair g y₁ - stackPair g y₂)]

/-- Uniform Lipschitz continuity of `atgSlowField` in `(x̃, z_⊥)`. -/
theorem exists_lipschitz_atgSlowField {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (δ ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Lf > 0, ∀ x₁ x₂ z₁ z₂ t,
      ‖atgSlowField G g δ ρ xStar x₁ z₁ t - atgSlowField G g δ ρ xStar x₂ z₂ t‖ ≤
        Lf * (‖x₁ - x₂‖ + ‖z₁ - z₂‖) := by
  rcases exists_norm_scaleOp_le (n := n) G ρ with ⟨CH, hCH, hH⟩
  rcases exists_norm_incXAdjOp_le (n := n) G with ⟨CX, hCX, hX⟩
  rcases exists_norm_incGAdjOp_le (n := n) G with ⟨CG, hCG, hG⟩
  set Lf : ℝ := max (CH + 1 + |δ| * CH * (L : ℝ)) (CH * CX + |δ| * CH * CG)
  have hLf : 0 < Lf := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Lf, hLf, fun x₁ x₂ z₁ z₂ t ↦ ?_⟩
  set y₁ := x₁ + consensusVec N xStar
  set y₂ := x₂ + consensusVec N xStar
  have hy : y₁ - y₂ = x₁ - x₂ := by simp only [y₁, y₂]; abel
  have hdiff :
      atgSlowField G g δ ρ xStar x₁ z₁ t - atgSlowField G g δ ρ xStar x₂ z₂ t =
        (scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)) +
          scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂))) -
          δ • scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂) -
          δ • scaleOp G ρ (incGAdjOp G (basisM G ρ (z₁ - z₂))) := by
    simp only [atgSlowField_def, y₁, y₂, map_add, map_sub, smul_add, smul_sub]
    abel
  have h1 : ‖scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)‖ ≤ (CH + 1) * ‖x₁ - x₂‖ := by
    calc ‖scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)‖
        ≤ ‖scaleOp G ρ (y₁ - y₂)‖ + ‖y₁ - y₂‖ := norm_sub_le _ _
      _ ≤ CH * ‖y₁ - y₂‖ + ‖y₁ - y₂‖ := by gcongr; exact hH _
      _ = (CH + 1) * ‖x₁ - x₂‖ := by rw [hy]; ring
  have h2 : ‖scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂)))‖ ≤ CH * CX * ‖z₁ - z₂‖ := by
    calc ‖scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂)))‖
        ≤ CH * ‖incXAdjOp G (basisM G ρ (z₁ - z₂))‖ := hH _
      _ ≤ CH * (CX * ‖basisM G ρ (z₁ - z₂)‖) := by gcongr; exact hX _
      _ = CH * CX * ‖z₁ - z₂‖ := by rw [(basisM G ρ).norm_map, mul_assoc]
  have h3 : ‖δ • scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂)‖ ≤
      |δ| * CH * (L : ℝ) * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    have hgrad : ‖stackGrad g y₁ - stackGrad g y₂‖ ≤ (L : ℝ) * ‖y₁ - y₂‖ := by
      simpa [dist_eq_norm] using (lipschitzWith_stackGrad hg).dist_le_mul y₁ y₂
    calc |δ| * ‖scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂)‖
        ≤ |δ| * (CH * ‖stackGrad g y₁ - stackGrad g y₂‖) := by gcongr; exact hH _
      _ ≤ |δ| * (CH * ((L : ℝ) * ‖y₁ - y₂‖)) := by gcongr
      _ = |δ| * CH * (L : ℝ) * ‖x₁ - x₂‖ := by rw [hy]; ring
  have h4 : ‖δ • scaleOp G ρ (incGAdjOp G (basisM G ρ (z₁ - z₂)))‖ ≤
      |δ| * CH * CG * ‖z₁ - z₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |δ| * ‖scaleOp G ρ (incGAdjOp G (basisM G ρ (z₁ - z₂)))‖
        ≤ |δ| * (CH * ‖incGAdjOp G (basisM G ρ (z₁ - z₂))‖) := by gcongr; exact hH _
      _ ≤ |δ| * (CH * (CG * ‖basisM G ρ (z₁ - z₂)‖)) := by gcongr; exact hG _
      _ = |δ| * CH * CG * ‖z₁ - z₂‖ := by rw [(basisM G ρ).norm_map]; ring
  have htri :
      ‖atgSlowField G g δ ρ xStar x₁ z₁ t - atgSlowField G g δ ρ xStar x₂ z₂ t‖ ≤
        ‖scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)‖ +
          ‖scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂)))‖ +
          ‖δ • scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂)‖ +
          ‖δ • scaleOp G ρ (incGAdjOp G (basisM G ρ (z₁ - z₂)))‖ := by
    rw [hdiff]
    have ha := norm_sub_le
      ((scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)) + scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂))) -
        δ • scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂))
      (δ • scaleOp G ρ (incGAdjOp G (basisM G ρ (z₁ - z₂))))
    have hb := norm_sub_le
      ((scaleOp G ρ (y₁ - y₂) - (y₁ - y₂)) + scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂))))
      (δ • scaleOp G ρ (stackGrad g y₁ - stackGrad g y₂))
    have hc := norm_add_le
      (scaleOp G ρ (y₁ - y₂) - (y₁ - y₂))
      (scaleOp G ρ (incXAdjOp G (basisM G ρ (z₁ - z₂))))
    linarith
  have hmx : (CH + 1 + |δ| * CH * (L : ℝ)) * ‖x₁ - x₂‖ ≤ Lf * ‖x₁ - x₂‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hmz : (CH * CX + |δ| * CH * CG) * ‖z₁ - z₂‖ ≤ Lf * ‖z₁ - z₂‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  linarith

/-- Difference of `atgFastMap` at a common slow state `xTilde`. -/
lemma atgFastMap_sub_same_x {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (z₁ z₂ : admmOrthSub G n ρ) (xTilde : StateSpace N n) (t : ℕ) :
    atgFastMap G g α ρ xStar z₁ xTilde t - atgFastMap G g α ρ xStar z₂ xTilde t =
      (z₁ - z₂) - α • opF G ρ (z₁ - z₂) := by
  rw [atgFastMap_def, atgFastMap_def, map_sub, smul_sub]
  abel

/-- Uniform Lipschitz continuity of `atgFastMap` in `(z_⊥, x̃)`. -/
theorem exists_lipschitz_atgFastMap {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (α ρ : ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ Lg > 0, ∀ z₁ z₂ x₁ x₂ t,
      ‖atgFastMap G g α ρ xStar z₁ x₁ t - atgFastMap G g α ρ xStar z₂ x₂ t‖ ≤
        Lg * (‖z₁ - z₂‖ + ‖x₁ - x₂‖) := by
  rcases exists_norm_opF_le (n := n) G ρ with ⟨CF, hCF, hF⟩
  rcases exists_norm_dualScaleOp_le (n := n) G ρ with ⟨CH, hCH, hH⟩
  rcases exists_norm_incOp_le (n := n) G with ⟨CA, hCA, hA⟩
  set CP : ℝ := ‖projM (n := n) G ρ‖
  set Lg : ℝ := max (1 + |α| * CF) (|2 * α * ρ| * CP * CA * CH * (1 + (L : ℝ)))
  have hLg : 0 < Lg := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨Lg, hLg, fun z₁ z₂ x₁ x₂ t ↦ ?_⟩
  set y₁ := x₁ + consensusVec N xStar
  set y₂ := x₂ + consensusVec N xStar
  have hy : y₁ - y₂ = x₁ - x₂ := by simp only [y₁, y₂]; abel
  have hdiff :
      atgFastMap G g α ρ xStar z₁ x₁ t - atgFastMap G g α ρ xStar z₂ x₂ t =
        ((z₁ - z₂) - α • opF G ρ (z₁ - z₂)) +
          (2 * α * ρ) • projM G ρ
            (swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂)))) := by
    simp only [atgFastMap_def, y₁, y₂, map_sub, smul_sub]
    abel
  have h1 : ‖(z₁ - z₂) - α • opF G ρ (z₁ - z₂)‖ ≤ (1 + |α| * CF) * ‖z₁ - z₂‖ := by
    calc ‖(z₁ - z₂) - α • opF G ρ (z₁ - z₂)‖
        ≤ ‖z₁ - z₂‖ + ‖α • opF G ρ (z₁ - z₂)‖ := norm_sub_le _ _
      _ = ‖z₁ - z₂‖ + |α| * ‖opF G ρ (z₁ - z₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖z₁ - z₂‖ + |α| * (CF * ‖z₁ - z₂‖) := by gcongr; exact hF _
      _ = (1 + |α| * CF) * ‖z₁ - z₂‖ := by ring
  have h2 :
      ‖(2 * α * ρ) • projM G ρ
          (swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))))‖ ≤
        |2 * α * ρ| * CP * CA * CH * (1 + (L : ℝ)) * ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |2 * α * ρ| *
            ‖projM G ρ
              (swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))))‖
        ≤ |2 * α * ρ| *
            (CP * ‖swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂)))‖) := by
          gcongr
          exact (projM G ρ).le_opNorm _
      _ = |2 * α * ρ| *
            (CP * ‖incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))‖) := by
          rw [norm_swapOp]
      _ ≤ |2 * α * ρ| *
            (CP * (CA * ‖dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂)‖)) := by
          gcongr
          exact hA _
      _ ≤ |2 * α * ρ| *
            (CP * (CA * (CH * ‖stackPair g y₁ - stackPair g y₂‖))) := by
          gcongr
          exact hH _
      _ ≤ |2 * α * ρ| *
            (CP * (CA * (CH * ((1 + (L : ℝ)) * ‖y₁ - y₂‖)))) := by
          gcongr
          exact norm_stackPair_sub_le hg y₁ y₂
      _ = |2 * α * ρ| * CP * CA * CH * (1 + (L : ℝ)) * ‖x₁ - x₂‖ := by rw [hy]; ring
  have htri :
      ‖atgFastMap G g α ρ xStar z₁ x₁ t - atgFastMap G g α ρ xStar z₂ x₂ t‖ ≤
        ‖(z₁ - z₂) - α • opF G ρ (z₁ - z₂)‖ +
          ‖(2 * α * ρ) • projM G ρ
            (swapOp G (incOp G (dualScaleOp G ρ (stackPair g y₁ - stackPair g y₂))))‖ := by
    rw [hdiff]
    exact norm_add_le _ _
  have hmz : (1 + |α| * CF) * ‖z₁ - z₂‖ ≤ Lg * ‖z₁ - z₂‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hmx : (|2 * α * ρ| * CP * CA * CH * (1 + (L : ℝ))) * ‖x₁ - x₂‖ ≤ Lg * ‖x₁ - x₂‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  linarith

/-! ### 2. Lemma 3 (`lemma:bl_algo`): Boundary Layer Lyapunov Function for ATG -/

/-- Lemma 3 (`lemma:bl_algo`): quadratic Lyapunov function for the ATG boundary layer
`z̃_⊥(t + 1) = (I - α F) z̃_⊥(t)` for `ρ > 0` and `α ∈ (0, 1)`. -/
theorem lemma_bl_algo {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {α ρ : ℝ} (hρ : 0 < ρ) (hα₀ : 0 < α) (hα₁ : α < 1)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    ∃ (U : admmOrthSub G n ρ → ℕ → ℝ) (b₁ b₂ b₃ b₄ : ℝ),
      0 < b₁ ∧ 0 < b₂ ∧ 0 < b₃ ∧ 0 < b₄ ∧
      (∀ z t, b₁ * ‖z‖ ^ 2 ≤ U z t ∧ U z t ≤ b₂ * ‖z‖ ^ 2) ∧
      (∀ z xTilde t,
        U (atgFastMap G g α ρ xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
          zPerpEq G g ρ xStar xTilde) (t + 1) - U z t ≤ -b₃ * ‖z‖ ^ 2) ∧
      (∀ z₁ z₂ t, |U z₁ t - U z₂ t| ≤ b₄ * ‖z₁ - z₂‖ * (‖z₁‖ + ‖z₂‖)) := by
  rcases exists_contraction_id_sub_smul_opF (n := n) G hρ hα₀ hα₁ with ⟨r, ⟨hr₀, hr₁⟩, hcontr⟩
  have hb₃ : 0 < 1 - r ^ 2 := by nlinarith
  refine ⟨fun z _ ↦ ‖z‖ ^ 2, 1, 1, 1 - r ^ 2, 1,
    zero_lt_one, zero_lt_one, hb₃, zero_lt_one, ?_, ?_, ?_⟩
  · intro z _
    rw [one_mul]
    exact ⟨le_rfl, le_rfl⟩
  · intro z xTilde t
    have hstep :
        atgFastMap G g α ρ xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
            zPerpEq G g ρ xStar xTilde =
          z - α • opF G ρ z := by
      calc atgFastMap G g α ρ xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
              zPerpEq G g ρ xStar xTilde
          = atgFastMap G g α ρ xStar (z + zPerpEq G g ρ xStar xTilde) xTilde t -
              atgFastMap G g α ρ xStar (zPerpEq G g ρ xStar xTilde) xTilde t := by
            rw [atgFastMap_zPerpEq G g α hρ xStar xTilde t]
        _ = (z + zPerpEq G g ρ xStar xTilde - zPerpEq G g ρ xStar xTilde) -
              α • opF G ρ (z + zPerpEq G g ρ xStar xTilde - zPerpEq G g ρ xStar xTilde) :=
            atgFastMap_sub_same_x G g α ρ xStar _ _ xTilde t
        _ = z - α • opF G ρ z := by rw [add_sub_cancel_right]
    rw [hstep]
    have hsq : ‖z - α • opF G ρ z‖ ^ 2 ≤ r ^ 2 * ‖z‖ ^ 2 := by
      have h := pow_le_pow_left₀ (norm_nonneg _) (hcontr z) 2
      rwa [mul_pow] at h
    linarith only [hsq]
  · intro z₁ z₂ _
    rw [one_mul,
      show ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 = (‖z₁‖ - ‖z₂‖) * (‖z₁‖ + ‖z₂‖) by ring,
      abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg z₁) (norm_nonneg z₂))]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z₁ z₂)
      (add_nonneg (norm_nonneg z₁) (norm_nonneg z₂))

/-! ### 3. Lemma 4 (`lemma:rs_algo`): Reduced System Lyapunov Function for ATG -/

private lemma consensusVec_sub (N : ℕ) {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    consensusVec N (u - v) = consensusVec N u - consensusVec N v := by
  apply PiLp.ext; intro i; simp [consensusVec_apply]

private lemma avgVec_sub {N n : ℕ} (x y : StateSpace N n) :
    avgVec (x - y) = avgVec x - avgVec y := by
  rw [sub_eq_add_neg, avgVec_add, ← neg_one_smul ℝ y, avgVec_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma disagreeVec_add {N n : ℕ} (x y : StateSpace N n) :
    disagreeVec (x + y) = disagreeVec x + disagreeVec y := by
  rw [disagreeVec_def, disagreeVec_def, disagreeVec_def, avgVec_add, consensusVec_add]
  abel

private lemma disagreeVec_sub {N n : ℕ} (x y : StateSpace N n) :
    disagreeVec (x - y) = disagreeVec x - disagreeVec y := by
  rw [disagreeVec_def, disagreeVec_def, disagreeVec_def, avgVec_sub, consensusVec_sub]
  abel

private lemma disagreeVec_smul {N n : ℕ} (c : ℝ) (x : StateSpace N n) :
    disagreeVec (c • x) = c • disagreeVec x := by
  rw [disagreeVec_def, disagreeVec_def, avgVec_smul, consensusVec_smul, smul_sub]

private lemma disagreeVec_consensusVec {N n : ℕ} [NeZero N] (v : EuclideanSpace ℝ (Fin n)) :
    disagreeVec (consensusVec N v) = 0 := by
  rw [disagreeVec_def, avgVec_consensusVec, sub_self]

private lemma disagreeVec_disagreeVec {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    disagreeVec (disagreeVec x) = disagreeVec x := by
  rw [disagreeVec_def, avgVec_disagreeVec, consensusVec_zero, sub_zero]

private lemma norm_avgVec_le {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    ‖avgVec x‖ ≤ ‖x‖ := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsq : ‖avgVec x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_consensus_add_disagree x]
    nlinarith [sq_nonneg ‖avgVec x‖, sq_nonneg ‖disagreeVec x‖]
  nlinarith [norm_nonneg (avgVec x), norm_nonneg x]

private lemma norm_disagreeVec_le {N n : ℕ} [NeZero N] (x : StateSpace N n) :
    ‖disagreeVec x‖ ≤ ‖x‖ := by
  have hsq : ‖disagreeVec x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_consensus_add_disagree x]
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith [sq_nonneg ‖avgVec x‖]
  nlinarith [norm_nonneg (disagreeVec x), norm_nonneg x]

/-- Gradient-disagreement error bound (`eq:bound_delta_G`):
`‖avgVec (stackGrad g (1 (x̄ + x⋆))) - avgVec (stackGrad g (x̃ + 1 x⋆))‖ ≤ (L / √N) ‖x̃_⊥‖`. -/
private lemma norm_grad_avg_error_le {N n : ℕ} [NeZero N]
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {L : ℝ≥0}
    (hg : ∀ i, LipschitzWith L (g i)) (xStar : EuclideanSpace ℝ (Fin n))
    (xTilde : StateSpace N n) :
    ‖avgVec (stackGrad g (consensusVec N (avgVec xTilde + xStar))) -
        avgVec (stackGrad g (xTilde + consensusVec N xStar))‖ ≤
      ((L : ℝ) / √(N : ℝ)) * ‖disagreeVec xTilde‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  have hcs : (∑ i : Fin N, ‖disagreeVec xTilde i‖) ≤ √(N : ℝ) * ‖disagreeVec xTilde‖ := by
    have hsq : (∑ i : Fin N, ‖disagreeVec xTilde i‖) ^ 2 ≤
        (√(N : ℝ) * ‖disagreeVec xTilde‖) ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖disagreeVec xTilde i‖)
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at h1
      rw [mul_pow, Real.sq_sqrt (le_of_lt hNpos), PiLp.norm_sq_eq_of_L2]
      exact h1
    have hsum_nn : 0 ≤ ∑ i : Fin N, ‖disagreeVec xTilde i‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hrhs_nn : 0 ≤ √(N : ℝ) * ‖disagreeVec xTilde‖ := by positivity
    nlinarith
  have hrew :
      avgVec (stackGrad g (consensusVec N (avgVec xTilde + xStar))) -
          avgVec (stackGrad g (xTilde + consensusVec N xStar)) =
        (N : ℝ)⁻¹ •
          ∑ i : Fin N, (g i (avgVec xTilde + xStar) - g i (xTilde i + xStar)) := by
    rw [← avgVec_sub, avgVec_def]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [stackGrad_apply, consensusVec_apply]
  rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hNpos))]
  have hsum_le :
      ‖∑ i : Fin N, (g i (avgVec xTilde + xStar) - g i (xTilde i + xStar))‖ ≤
        (L : ℝ) * (√(N : ℝ) * ‖disagreeVec xTilde‖) := by
    calc ‖∑ i : Fin N, (g i (avgVec xTilde + xStar) - g i (xTilde i + xStar))‖
        ≤ ∑ i : Fin N, ‖g i (avgVec xTilde + xStar) - g i (xTilde i + xStar)‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin N, (L : ℝ) * ‖disagreeVec xTilde i‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hlip := (hg i).dist_le_mul (avgVec xTilde + xStar) (xTilde i + xStar)
          rw [dist_eq_norm, dist_eq_norm, show (avgVec xTilde + xStar) - (xTilde i + xStar) =
            -(disagreeVec xTilde i) by simp only [disagreeVec_apply]; abel, norm_neg] at hlip
          exact hlip
      _ = (L : ℝ) * ∑ i : Fin N, ‖disagreeVec xTilde i‖ := (Finset.mul_sum ..).symm
      _ ≤ (L : ℝ) * (√(N : ℝ) * ‖disagreeVec xTilde‖) := by gcongr
  calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (g i (avgVec xTilde + xStar) - g i (xTilde i + xStar))‖
      ≤ (N : ℝ)⁻¹ * ((L : ℝ) * (√(N : ℝ) * ‖disagreeVec xTilde‖)) := by gcongr
    _ = ((L : ℝ) / √(N : ℝ)) * ‖disagreeVec xTilde‖ := by
        field_simp [ne_of_gt hNpos, ne_of_gt hsqrt_pos]
        rw [Real.sq_sqrt (le_of_lt hNpos)]
        ring

/-- Lemma 4 (`lemma:rs_algo`): quadratic consensus/disagreement Lyapunov function `W` for the
ATG reduced system, valid uniformly for all `γ ∈ (0, 1)` when `0 < δ < 2 μ / (N L^2)`. -/
theorem lemma_rs_algo {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {xStar : EuclideanSpace ℝ (Fin n)} {δ ρ : ℝ}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (hρ : 0 < ρ)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 2 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ (W : StateSpace N n → ℝ) (c₁ c₂ c₃ c₄ : ℝ),
      0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      (∀ xTilde, c₁ * ‖xTilde‖ ^ 2 ≤ W xTilde ∧ W xTilde ≤ c₂ * ‖xTilde‖ ^ 2) ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ xTilde t,
        W (xTilde + γ • atgSlowField G g δ ρ xStar xTilde (zPerpEq G g ρ xStar xTilde) t) -
          W xTilde ≤ -c₃ * γ * ‖xTilde‖ ^ 2) ∧
      (∀ x₁ x₂, |W x₁ - W x₂| ≤ c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) := by
  obtain ⟨i₀⟩ := hG.nonempty
  have : NeZero N := ⟨(Fin.pos i₀).ne'⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (Fin.pos i₀)
  have hsetup' := hsetup
  rw [isProblemSetup_def] at hsetup'
  rcases hsetup' with ⟨hμ, hL, _, _, hg_lip⟩
  have hsqrt_pos : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNpos
  set Cg : ℝ := (L : ℝ) / √(N : ℝ)
  have hCg_pos : 0 < Cg := div_pos hL hsqrt_pos
  have ha_inner : 0 < μ / (N : ℝ) - δ * (L : ℝ) ^ 2 / 2 := by
    have hmul := (lt_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) * (L : ℝ) ^ 2)).1 hδ₁
    have hdiv : δ * (L : ℝ) ^ 2 / 2 < μ / (N : ℝ) := by
      rw [div_lt_div_iff₀ two_pos hNpos]
      linarith
    linarith
  set a : ℝ := δ * (μ / (N : ℝ) - δ * (L : ℝ) ^ 2 / 2)
  have ha : 0 < a := mul_pos hδ₀ ha_inner
  set b : ℝ := δ * Cg * (1 + δ * (L : ℝ))
  have hb : 0 < b := by positivity
  set m : ℝ := 1 + δ ^ 2 * Cg ^ 2 + b ^ 2 / a
  have hm : 0 < m := by positivity
  let W : StateSpace N n → ℝ := fun xTilde ↦
    (1 / 2) * ‖avgVec xTilde‖ ^ 2 + (m / 2) * ‖disagreeVec xTilde‖ ^ 2
  set c₁ : ℝ := min (1 / (2 * (N : ℝ))) (m / 2)
  set c₂ : ℝ := max (1 / (2 * (N : ℝ))) (m / 2)
  set c₃ : ℝ := min (a / (2 * (N : ℝ))) (1 / 2)
  set c₄ : ℝ := (1 + m) / 2
  have hc₁ : 0 < c₁ := lt_min (by positivity) (by positivity)
  have hc₂ : 0 < c₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hc₃ : 0 < c₃ := lt_min (by positivity) (by positivity)
  have hc₄ : 0 < c₄ := by positivity
  refine ⟨W, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, ?_, ?_, ?_⟩
  · intro xTilde
    have hpyth := norm_sq_eq_consensus_add_disagree xTilde
    have hW_rw : W xTilde =
        (1 / (2 * (N : ℝ))) * ((N : ℝ) * ‖avgVec xTilde‖ ^ 2) +
          (m / 2) * ‖disagreeVec xTilde‖ ^ 2 := by
      dsimp only [W]
      field_simp [ne_of_gt hNpos]
    constructor
    · rw [hpyth, hW_rw, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
    · rw [hpyth, hW_rw, mul_add]
      exact add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  · intro γ ⟨hγ₀, hγ₁⟩ xTilde t
    have hγle : γ ≤ 1 := le_of_lt hγ₁
    have hγsq : γ ^ 2 ≤ γ := by nlinarith
    set xNext := xTilde + γ • atgSlowField G g δ ρ xStar xTilde (zPerpEq G g ρ xStar xTilde) t
    set u := avgVec xTilde
    set w := disagreeVec xTilde
    set x := xTilde + consensusVec N xStar
    set vGrad := avgVec (stackGrad g (consensusVec N (u + xStar)))
    set gTilde := vGrad - avgVec (stackGrad g x)
    have hfield : atgSlowField G g δ ρ xStar xTilde (zPerpEq G g ρ xStar xTilde) t =
        -w - δ • consensusVec N (avgVec (stackGrad g x)) :=
      atgSlowField_at_zPerpEq G g δ hG hρ xStar xTilde t
    have hdis_next : disagreeVec xNext = (1 - γ) • w := by
      simp only [xNext, hfield, disagreeVec_add, disagreeVec_smul, disagreeVec_sub,
        disagreeVec_consensusVec, smul_zero, sub_zero]
      rw [show disagreeVec (-w) = -w by
        rw [← neg_one_smul ℝ w, disagreeVec_smul, disagreeVec_disagreeVec, neg_one_smul],
        sub_smul, one_smul, smul_neg, ← sub_eq_add_neg]
    have hΔperp : (m / 2) * (‖disagreeVec xNext‖ ^ 2 - ‖w‖ ^ 2) ≤ -(m / 2) * γ * ‖w‖ ^ 2 := by
      rw [hdis_next, norm_smul, Real.norm_of_nonneg (by linarith only [hγ₁] : 0 ≤ 1 - γ), mul_pow]
      have hcoef : (1 - γ) ^ 2 - 1 ≤ -γ := by nlinarith only [hγ₀, hγ₁]
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖w‖)) (by positivity : 0 ≤ m / 2)
      linarith only [hmul]
    have havg_next : avgVec xNext = u + (-(γ * δ) • vGrad + (γ * δ) • gTilde) := by
      have hsub : avgVec (stackGrad g x) = vGrad - gTilde := by simp only [gTilde]; abel
      simp only [xNext, hfield, avgVec_add, avgVec_smul, avgVec_sub, avgVec_consensusVec]
      rw [show avgVec (-w) = 0 by
        rw [← neg_one_smul ℝ w, avgVec_smul, avgVec_disagreeVec, smul_zero],
        zero_sub, hsub, smul_neg, smul_smul, smul_sub, neg_smul]
      dsimp only [u]
      abel
    have hvGrad_eq : vGrad = (N : ℝ)⁻¹ • aggGrad g (u + xStar) := by
      simp only [vGrad, avgVec_def, aggGrad_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [stackGrad_apply, consensusVec_apply]
    have hvGrad_mono : (μ / (N : ℝ)) * ‖u‖ ^ 2 ≤ ⟪u, vGrad⟫ := by
      rw [hvGrad_eq, real_inner_smul_right]
      have hsm := hsetup.strong_monotone xStar (u + xStar)
      rw [hsetup.aggGrad_eq_zero_of_isMinOn hxStar, sub_zero, add_sub_cancel_right,
        real_inner_comm] at hsm
      calc (μ / (N : ℝ)) * ‖u‖ ^ 2 = (N : ℝ)⁻¹ * (μ * ‖u‖ ^ 2) := by ring
        _ ≤ (N : ℝ)⁻¹ * ⟪u, aggGrad g (u + xStar)⟫ := by gcongr
    have hvGrad_norm : ‖vGrad‖ ≤ (L : ℝ) * ‖u‖ := by
      rw [hvGrad_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (le_of_lt hNpos))]
      have hlip := hsetup.norm_aggGrad_sub_le xStar (u + xStar)
      rw [hsetup.aggGrad_eq_zero_of_isMinOn hxStar, sub_zero, add_sub_cancel_right] at hlip
      calc (N : ℝ)⁻¹ * ‖aggGrad g (u + xStar)‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (L : ℝ) * ‖u‖) := by gcongr
        _ = (L : ℝ) * ‖u‖ := by field_simp [ne_of_gt hNpos]
    have hgTilde_norm : ‖gTilde‖ ≤ Cg * ‖w‖ := norm_grad_avg_error_le hg_lip xStar xTilde
    have hΔu_exp :
        (1 / 2) * (‖avgVec xNext‖ ^ 2 - ‖u‖ ^ 2) =
          -(γ * δ) * ⟪u, vGrad⟫ + (γ * δ) * ⟪u, gTilde⟫ +
            (1 / 2) * (γ * δ) ^ 2 * (‖vGrad‖ ^ 2 - 2 * ⟪vGrad, gTilde⟫ + ‖gTilde‖ ^ 2) := by
      rw [havg_next, norm_add_sq_real]
      have hinner : ⟪u, -(γ * δ) • vGrad + (γ * δ) • gTilde⟫ =
          -(γ * δ) * ⟪u, vGrad⟫ + (γ * δ) * ⟪u, gTilde⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hnorm : ‖-(γ * δ) • vGrad + (γ * δ) • gTilde‖ ^ 2 =
          (γ * δ) ^ 2 * (‖vGrad‖ ^ 2 - 2 * ⟪vGrad, gTilde⟫ + ‖gTilde‖ ^ 2) := by
        rw [show -(γ * δ) • vGrad + (γ * δ) • gTilde = (γ * δ) • (gTilde - vGrad) by
            rw [neg_smul, add_comm, ← sub_eq_add_neg, ← smul_sub],
          norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ γ * δ), mul_pow,
          norm_sub_sq_real, real_inner_comm]
        ring
      rw [hinner, hnorm]
      ring
    have ht1 : -(γ * δ) * ⟪u, vGrad⟫ ≤ -(γ * δ * (μ / (N : ℝ))) * ‖u‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left hvGrad_mono (by positivity : 0 ≤ γ * δ)
      linarith only [h]
    have ht2 : (γ * δ) * ⟪u, gTilde⟫ ≤ γ * δ * Cg * ‖u‖ * ‖w‖ := by
      calc (γ * δ) * ⟪u, gTilde⟫
          ≤ (γ * δ) * (‖u‖ * ‖gTilde‖) := by gcongr; exact real_inner_le_norm _ _
        _ ≤ (γ * δ) * (‖u‖ * (Cg * ‖w‖)) := by gcongr
        _ = γ * δ * Cg * ‖u‖ * ‖w‖ := by ring
    have ht3 : (1 / 2) * (γ * δ) ^ 2 * ‖vGrad‖ ^ 2 ≤
        (1 / 2) * γ * δ ^ 2 * (L : ℝ) ^ 2 * ‖u‖ ^ 2 := by
      have hvsq : ‖vGrad‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖u‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hvGrad_norm 2
      calc (1 / 2) * (γ * δ) ^ 2 * ‖vGrad‖ ^ 2
          ≤ (1 / 2) * (γ * δ) ^ 2 * ((L : ℝ) ^ 2 * ‖u‖ ^ 2) := by gcongr
        _ = γ ^ 2 * ((1 / 2) * δ ^ 2 * (L : ℝ) ^ 2 * ‖u‖ ^ 2) := by ring
        _ ≤ γ * ((1 / 2) * δ ^ 2 * (L : ℝ) ^ 2 * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hγsq (by positivity)
        _ = (1 / 2) * γ * δ ^ 2 * (L : ℝ) ^ 2 * ‖u‖ ^ 2 := by ring
    have ht4 : -(γ * δ) ^ 2 * ⟪vGrad, gTilde⟫ ≤
        γ * δ ^ 2 * (L : ℝ) * Cg * ‖u‖ * ‖w‖ := by
      have hneg : -⟪vGrad, gTilde⟫ ≤ ‖vGrad‖ * ‖gTilde‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-vGrad) gTilde
      calc -(γ * δ) ^ 2 * ⟪vGrad, gTilde⟫
          = (γ * δ) ^ 2 * (-⟪vGrad, gTilde⟫) := by ring
        _ ≤ (γ * δ) ^ 2 * (‖vGrad‖ * ‖gTilde‖) := by gcongr
        _ ≤ (γ * δ) ^ 2 * (((L : ℝ) * ‖u‖) * (Cg * ‖w‖)) := by gcongr
        _ = γ ^ 2 * (δ ^ 2 * (L : ℝ) * Cg * ‖u‖ * ‖w‖) := by ring
        _ ≤ γ * (δ ^ 2 * (L : ℝ) * Cg * ‖u‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_right hγsq (by positivity)
        _ = γ * δ ^ 2 * (L : ℝ) * Cg * ‖u‖ * ‖w‖ := by ring
    have ht5 : (1 / 2) * (γ * δ) ^ 2 * ‖gTilde‖ ^ 2 ≤
        (1 / 2) * γ * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2 := by
      have hgsq : ‖gTilde‖ ^ 2 ≤ Cg ^ 2 * ‖w‖ ^ 2 := by
        simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hgTilde_norm 2
      calc (1 / 2) * (γ * δ) ^ 2 * ‖gTilde‖ ^ 2
          ≤ (1 / 2) * (γ * δ) ^ 2 * (Cg ^ 2 * ‖w‖ ^ 2) := by gcongr
        _ = γ ^ 2 * ((1 / 2) * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2) := by ring
        _ ≤ γ * ((1 / 2) * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hγsq (by positivity)
        _ = (1 / 2) * γ * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2 := by ring
    have hΔu : (1 / 2) * (‖avgVec xNext‖ ^ 2 - ‖u‖ ^ 2) ≤
        -γ * a * ‖u‖ ^ 2 + γ * b * ‖u‖ * ‖w‖ + (1 / 2) * γ * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2 := by
      have hcomb :
          -(γ * δ * (μ / (N : ℝ))) * ‖u‖ ^ 2 + (1 / 2) * γ * δ ^ 2 * (L : ℝ) ^ 2 * ‖u‖ ^ 2 =
            -γ * a * ‖u‖ ^ 2 := by
        simp only [a]; ring
      have hcross_eq :
          γ * δ * Cg * ‖u‖ * ‖w‖ + γ * δ ^ 2 * (L : ℝ) * Cg * ‖u‖ * ‖w‖ =
            γ * b * ‖u‖ * ‖w‖ := by
        simp only [b]; ring
      linarith only [hΔu_exp, ht1, ht2, ht3, ht4, ht5, hcomb, hcross_eq]
    have hyoung : b * ‖u‖ * ‖w‖ ≤ (a / 2) * ‖u‖ ^ 2 + (b ^ 2 / (2 * a)) * ‖w‖ ^ 2 := by
      have hsq : 0 ≤ (a * ‖u‖ - b * ‖w‖) ^ 2 := sq_nonneg _
      have hid : 2 * a * ((a / 2) * ‖u‖ ^ 2 + (b ^ 2 / (2 * a)) * ‖w‖ ^ 2 - b * ‖u‖ * ‖w‖) =
          (a * ‖u‖ - b * ‖w‖) ^ 2 := by
        field_simp [ne_of_gt ha]
        ring
      have hnonneg : 0 ≤ (a / 2) * ‖u‖ ^ 2 + (b ^ 2 / (2 * a)) * ‖w‖ ^ 2 - b * ‖u‖ * ‖w‖ :=
        nonneg_of_mul_nonneg_right (by linarith only [hsq, hid]) (by positivity : 0 < 2 * a)
      linarith only [hnonneg]
    have hyoung_γ : γ * b * ‖u‖ * ‖w‖ ≤
        γ * ((a / 2) * ‖u‖ ^ 2 + (b ^ 2 / (2 * a)) * ‖w‖ ^ 2) := by
      have h := mul_le_mul_of_nonneg_left hyoung (le_of_lt hγ₀)
      linarith only [h]
    have hm_id : m / 2 - (1 / 2) * δ ^ 2 * Cg ^ 2 - b ^ 2 / (2 * a) = 1 / 2 := by
      have hne : a ≠ 0 := ne_of_gt ha
      dsimp only [m]
      field_simp [hne]
      ring
    have hΔW : W xNext - W xTilde ≤ -γ * ((a / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖w‖ ^ 2) := by
      have hsplit : W xNext - W xTilde =
          (1 / 2) * (‖avgVec xNext‖ ^ 2 - ‖u‖ ^ 2) +
            (m / 2) * (‖disagreeVec xNext‖ ^ 2 - ‖w‖ ^ 2) := by
        dsimp only [W, u, w]; ring
      rw [hsplit]
      have hcancel :
          (-γ * a * ‖u‖ ^ 2 + γ * ((a / 2) * ‖u‖ ^ 2 + (b ^ 2 / (2 * a)) * ‖w‖ ^ 2) +
            (1 / 2) * γ * δ ^ 2 * Cg ^ 2 * ‖w‖ ^ 2) + (-(m / 2) * γ * ‖w‖ ^ 2) =
          -γ * ((a / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖w‖ ^ 2) := by
        linear_combination -γ * ‖w‖ ^ 2 * hm_id
      linarith only [hΔu, hΔperp, hyoung_γ, hcancel]
    have hquad : c₃ * ‖xTilde‖ ^ 2 ≤ (a / 2) * ‖u‖ ^ 2 + (1 / 2) * ‖w‖ ^ 2 := by
      rw [norm_sq_eq_consensus_add_disagree xTilde, mul_add]
      have h1 : c₃ * ((N : ℝ) * ‖u‖ ^ 2) ≤ (a / 2) * ‖u‖ ^ 2 := by
        calc c₃ * ((N : ℝ) * ‖u‖ ^ 2)
            ≤ (a / (2 * (N : ℝ))) * ((N : ℝ) * ‖u‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = (a / 2) * ‖u‖ ^ 2 := by field_simp [ne_of_gt hNpos]
      have h2 : c₃ * ‖w‖ ^ 2 ≤ (1 / 2) * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      exact add_le_add h1 h2
    have hquad_γ := mul_le_mul_of_nonneg_left hquad (le_of_lt hγ₀)
    linarith only [hΔW, hquad_γ]
  · intro x₁ x₂
    have hdiff : W x₁ - W x₂ =
        (1 / 2) * (‖avgVec x₁‖ ^ 2 - ‖avgVec x₂‖ ^ 2) +
          (m / 2) * (‖disagreeVec x₁‖ ^ 2 - ‖disagreeVec x₂‖ ^ 2) := by
      dsimp only [W]; ring
    have havg_bd : |‖avgVec x₁‖ ^ 2 - ‖avgVec x₂‖ ^ 2| ≤ ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by
      rw [show ‖avgVec x₁‖ ^ 2 - ‖avgVec x₂‖ ^ 2 =
          (‖avgVec x₁‖ - ‖avgVec x₂‖) * (‖avgVec x₁‖ + ‖avgVec x₂‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsub : |‖avgVec x₁‖ - ‖avgVec x₂‖| ≤ ‖x₁ - x₂‖ := by
        calc |‖avgVec x₁‖ - ‖avgVec x₂‖|
            ≤ ‖avgVec x₁ - avgVec x₂‖ := abs_norm_sub_norm_le _ _
          _ = ‖avgVec (x₁ - x₂)‖ := by rw [avgVec_sub]
          _ ≤ ‖x₁ - x₂‖ := norm_avgVec_le _
      have hsum : ‖avgVec x₁‖ + ‖avgVec x₂‖ ≤ ‖x₁‖ + ‖x₂‖ :=
        add_le_add (norm_avgVec_le x₁) (norm_avgVec_le x₂)
      exact mul_le_mul hsub hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    have hdis_bd : |‖disagreeVec x₁‖ ^ 2 - ‖disagreeVec x₂‖ ^ 2| ≤
        ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by
      rw [show ‖disagreeVec x₁‖ ^ 2 - ‖disagreeVec x₂‖ ^ 2 =
          (‖disagreeVec x₁‖ - ‖disagreeVec x₂‖) * (‖disagreeVec x₁‖ + ‖disagreeVec x₂‖) by ring,
        abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hsub : |‖disagreeVec x₁‖ - ‖disagreeVec x₂‖| ≤ ‖x₁ - x₂‖ := by
        calc |‖disagreeVec x₁‖ - ‖disagreeVec x₂‖|
            ≤ ‖disagreeVec x₁ - disagreeVec x₂‖ := abs_norm_sub_norm_le _ _
          _ = ‖disagreeVec (x₁ - x₂)‖ := by rw [disagreeVec_sub]
          _ ≤ ‖x₁ - x₂‖ := norm_disagreeVec_le _
      have hsum : ‖disagreeVec x₁‖ + ‖disagreeVec x₂‖ ≤ ‖x₁‖ + ‖x₂‖ :=
        add_le_add (norm_disagreeVec_le x₁) (norm_disagreeVec_le x₂)
      exact mul_le_mul hsub hsum (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    calc |W x₁ - W x₂|
        ≤ |(1 / 2) * (‖avgVec x₁‖ ^ 2 - ‖avgVec x₂‖ ^ 2)| +
            |(m / 2) * (‖disagreeVec x₁‖ ^ 2 - ‖disagreeVec x₂‖ ^ 2)| := by
          rw [hdiff]; exact abs_add_le _ _
      _ = (1 / 2) * |‖avgVec x₁‖ ^ 2 - ‖avgVec x₂‖ ^ 2| +
            (m / 2) * |‖disagreeVec x₁‖ ^ 2 - ‖disagreeVec x₂‖ ^ 2| := by
          rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2),
            abs_of_pos (by positivity : 0 < m / 2)]
      _ ≤ (1 / 2) * (‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) +
            (m / 2) * (‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖)) := by gcongr
      _ = c₄ * ‖x₁ - x₂‖ * (‖x₁‖ + ‖x₂‖) := by simp only [c₄]; ring

/-! ### 4. Uniform-in-`t₀` GES and Theorem 2 (`th:convergence`) -/

/-- Uniform-in-`t₀` global exponential stability of the ATG singularly perturbed system. -/
theorem atg_sp_ges {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {xStar : EuclideanSpace ℝ (Fin n)} {δ α ρ : ℝ}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (hρ : 0 < ρ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 2 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ γbar ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ t₀ x₀ z₀ k,
        let s := spTraj (atgSlowField G g δ ρ xStar) (atgFastMap G g α ρ xStar) γ t₀ x₀ z₀ k
        Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zPerpEq G g ρ xStar s.1‖ ^ 2) ≤
          κ₁ * Real.sqrt (‖x₀‖ ^ 2 + ‖z₀ - zPerpEq G g ρ xStar x₀‖ ^ 2) *
            Real.exp (-κ₂ * (k : ℝ)) := by
  have hsetup' := hsetup
  rw [isProblemSetup_def] at hsetup'
  rcases hsetup' with ⟨_, _, _, _, hg_lip⟩
  rcases exists_lipschitz_atgSlowField G hg_lip δ ρ xStar with ⟨Lf, hLf, hf_lip⟩
  rcases exists_lipschitz_atgFastMap G hg_lip α ρ xStar with ⟨Lg, hLg, hg_full_lip⟩
  rcases exists_lipschitz_zPerpEq G hg_lip hρ xStar with ⟨Leq, hLeq, hzeq_lip⟩
  rcases lemma_bl_algo G g hρ hα₀ hα₁ xStar with
    ⟨U, b₁, b₂, b₃, b₄, hb₁, hb₂, hb₃, hb₄, hU_bd, hU_dec, hU_lip⟩
  rcases lemma_rs_algo G hG hsetup hxStar hρ hδ₀ hδ₁ with
    ⟨W, c₁, c₂, c₃, c₄, hc₁, hc₂, hc₃, hc₄, hW_bd, hW_dec, hW_lip⟩
  exact theorem_generic_family (W := fun _ x _ ↦ W x)
    hLf hLg hLeq zero_lt_one hf_lip
    (fun z₁ z₂ x t ↦ by
      have h := hg_full_lip z₁ z₂ x x t
      rwa [sub_self, norm_zero, add_zero] at h)
    hzeq_lip
    (fun t ↦ atgSlowField_zero_eq G δ hG hρ hsetup hxStar t)
    (fun x t ↦ atgFastMap_zPerpEq G g α hρ xStar x t)
    hb₁ hb₂ hb₃ hb₄ hU_bd hU_dec hU_lip
    hc₁ hc₂ hc₃ hc₄ (fun _ _ x _ ↦ hW_bd x) hW_dec (fun _ _ x₁ x₂ _ ↦ hW_lip x₁ x₂)

/-- Theorem 2 (`th:convergence`, sharp step-size repair): global exponential convergence of
Algorithm 1 (ATG) to the unique minimizer `x⋆` for `0 < δ < 2 μ / (N L^2)` and
`γ ∈ (0, γbar)`. -/
theorem theorem_atg_convergence {N n : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : Fin N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : ℝ} {L : ℝ≥0} {xStar : EuclideanSpace ℝ (Fin n)} {δ α ρ : ℝ}
    (hG : G.Connected) (hsetup : IsProblemSetup f g μ L)
    (hxStar : IsMinOn (aggObj f) Set.univ xStar) (hρ : 0 < ρ)
    (hα₀ : 0 < α) (hα₁ : α < 1) (hδ₀ : 0 < δ)
    (hδ₁ : δ < 2 * μ / ((N : ℝ) * (L : ℝ) ^ 2)) :
    ∃ γbar ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) γbar, ∃ κ₁ > 0, ∃ κ₂ > 0,
      ∀ (x₀ : StateSpace N n) (z₀ : DualSpace G n) (t : ℕ) (i : Fin N),
        ‖(atgTraj G g γ δ α ρ x₀ z₀ t).1 i - xStar‖ ≤
          κ₁ * Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
            ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2) *
            Real.exp (-κ₂ * (t : ℝ)) := by
  rcases atg_sp_ges G hG hsetup hxStar hρ hα₀ hα₁ hδ₀ hδ₁ with ⟨γbar, hγbar, hges⟩
  refine ⟨γbar, hγbar, fun γ hγ ↦ ?_⟩
  rcases hges γ hγ with ⟨κ₁, hκ₁, κ₂, hκ₂, hbound⟩
  refine ⟨κ₁, hκ₁, κ₂, hκ₂, fun x₀ z₀ t i ↦ ?_⟩
  set s := spTraj (atgSlowField G g δ ρ xStar) (atgFastMap G g α ρ xStar) γ 0
    (x₀ - consensusVec N xStar) (projM G ρ z₀) t
  have hcorr := (atgTraj_eq_spTraj G g γ δ α hρ xStar x₀ z₀ t).1
  have hi_le : ‖(atgTraj G g γ δ α ρ x₀ z₀ t).1 i - xStar‖ ≤ ‖s.1‖ := by
    have hcomp : (atgTraj G g γ δ α ρ x₀ z₀ t).1 i - xStar = s.1 i := by
      rw [← hcorr]
      simp [consensusVec_apply]
    rw [hcomp]
    exact PiLp.norm_apply_le s.1 i
  calc ‖(atgTraj G g γ δ α ρ x₀ z₀ t).1 i - xStar‖
      ≤ ‖s.1‖ := hi_le
    _ = Real.sqrt (‖s.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖s.1‖ ^ 2 + ‖s.2 - zPerpEq G g ρ xStar s.1‖ ^ 2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ κ₁ * Real.sqrt (‖x₀ - consensusVec N xStar‖ ^ 2 +
          ‖projM G ρ z₀ - zPerpEq G g ρ xStar (x₀ - consensusVec N xStar)‖ ^ 2) *
          Real.exp (-κ₂ * (t : ℝ)) :=
        hbound 0 (x₀ - consensusVec N xStar) (projM G ρ z₀) t

end
end
end Papers.arxiv_2309_14142
