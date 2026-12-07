module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2311_12652.Smoothness
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Product Probability Space and Algorithm 2 Iterates (FedDRO)

Constructs the local stochastic compositional gradient and momentum-based embedding estimators,
Lyapunov potential function, canonical iterated product probability spaces (`Measure.pi`,
`Measure.prod`), prefix projections, recursive Algorithm 2 (`FedDRO`) iterates, one-step
synchronization/local-SGD recursion identities, and client-drift unrolling from Section 4.2 and
Appendix F of arXiv:2311.12652v1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12652.localStochGrad`, `expectedLocalGrad`, `localEmbeddingUpdate`,
  `potentialFn`: stochastic compositional gradient estimator, conditional local gradient, hybrid
  momentum embedding update, and Lyapunov potential functional.
* `Papers.arxiv_2311_12652.FedDROBatchHSpace`, `FedDROBatchGSpace`, `FedDROStepSpace`,
  `FedDROHistSpace`, `fedDROBatchHMeasure`, `fedDROBatchGMeasure`, `fedDROStepMeasure`,
  `fedDROHistMeasure`, `fedDROHistPrefix`: canonical minibatch, single-step, and horizon-$t$
  iterated product probability spaces and prefix projections.
* `Papers.arxiv_2311_12652.FedDROIterates`, `fedDROIterates`, `fedDROX`, `fedDROY`,
  `fedDROBarX`, `fedDROBarY`, `fedDROGradPhiStoch`, `fedDROGradPhiCond`, `fedDROPotVal`,
  `fedDRODrift_unroll`: recursive Algorithm 2 iterates, one-step displacement identities, and
  client-drift unrolling from the latest synchronization round.

## Source correspondence

* Sec. 4.2, Alg. 2, Eqs. (7)–(8): `localStochGrad`, `localEmbeddingUpdate`,
  `FedDROBatchHSpace`, `FedDROBatchGSpace`, `FedDROStepSpace`, `FedDROHistSpace`,
  `fedDROStepMeasure`, `fedDROHistMeasure`, `fedDROHistPrefix`, `FedDROIterates`, `fedDROIterates`,
  `fedDROX`, `fedDROY`, `fedDROBarX`, `fedDROBarY`, `fedDROGradPhiStoch`.
* App. F, Eqs. (16), (19)–(21): `expectedLocalGrad`, `potentialFn`, `fedDROGradPhiCond`,
  `fedDROPotVal`, `sum_norm_fedDROX_succ_sub_sq_eq_sync`, `sum_norm_fedDROX_succ_sub_sq_le_sync`,
  `sum_norm_fedDROX_succ_sub_sq_eq_not_sync`, `fedDRODrift_unroll`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient

namespace Papers.arxiv_2311_12652

universe u₁ u₂

local notation:max "ℝ^" n:max => EuclideanSpace ℝ (Fin n)

/-! ## Section 1: Estimators and Lyapunov Potential Function -/

section Estimators
variable {d d_g b_h b_g : ℕ}
/-- Local stochastic compositional gradient estimator $\nabla \Phi_k(x_k^t; \bar{\xi}_k^t)$. -/
@[expose] noncomputable def localStochGrad (batchGradH : Fin b_h → ℝ^d)
    (batchAdjJacG : Fin b_g → (ℝ^d_g →L[ℝ] ℝ^d)) (gradFY : ℝ^d_g) : ℝ^d :=
  clientAverage batchGradH + clientAverage (fun j ↦ batchAdjJacG j gradFY)
/-- Unfolding lemma for `localStochGrad`. -/
theorem localStochGrad_def (batchGradH : Fin b_h → ℝ^d)
    (batchAdjJacG : Fin b_g → (ℝ^d_g →L[ℝ] ℝ^d)) (gradFY : ℝ^d_g) :
    localStochGrad batchGradH batchAdjJacG gradFY =
      clientAverage batchGradH + clientAverage (fun j ↦ batchAdjJacG j gradFY) := by rfl
/-- Conditional local gradient $\nabla h_k(x_k^t) + (\mathrm{D}g_k)^\dagger \nabla f(\bar{y}^t)$. -/
noncomputable def expectedLocalGrad (h_k : ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g_k : ℝ^d → ℝ^d_g)
    (x_k : ℝ^d) (barY : ℝ^d_g) : ℝ^d :=
  gradient h_k x_k + adjointJacobian g_k x_k (gradient f barY)
/-- Unfolding lemma for `expectedLocalGrad`. -/
theorem expectedLocalGrad_def (h_k : ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g_k : ℝ^d → ℝ^d_g) (x_k : ℝ^d)
    (barY : ℝ^d_g) : expectedLocalGrad h_k f g_k x_k barY =
      gradient h_k x_k + adjointJacobian g_k x_k (gradient f barY) := by rfl
/-- Momentum-based hybrid SARAH/SGD local embedding estimator (Eq. 7). -/
noncomputable def localEmbeddingUpdate (β : ℝ) (yPrev : ℝ^d_g)
    (batchGPrev batchGCurr : Fin b_g → ℝ^d_g) : ℝ^d_g :=
  (1 - β) • (yPrev - clientAverage batchGPrev) + clientAverage batchGCurr
/-- Unfolding lemma for `localEmbeddingUpdate`. -/
theorem localEmbeddingUpdate_def (β : ℝ) (yPrev : ℝ^d_g) (batchGPrev batchGCurr : Fin b_g → ℝ^d_g) :
    localEmbeddingUpdate β yPrev batchGPrev batchGCurr =
      (1 - β) • (yPrev - clientAverage batchGPrev) + clientAverage batchGCurr := by rfl
/-- Exact algebraic decomposition of `localEmbeddingUpdate` minus `gCurr`. -/
theorem localEmbeddingUpdate_sub_eq (β : ℝ) (yPrev gPrev gCurr : ℝ^d_g)
    (batchGPrev batchGCurr : Fin b_g → ℝ^d_g) :
    localEmbeddingUpdate β yPrev batchGPrev batchGCurr - gCurr = (1 - β) • (yPrev - gPrev) +
      ((1 - β) • ((gPrev - gCurr) - (clientAverage batchGPrev - clientAverage batchGCurr)) +
        β • (clientAverage batchGCurr - gCurr)) := by
  rw [localEmbeddingUpdate_def]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
/-- Lyapunov potential $V^t = \mathbb{E}[\Phi(\bar{x}^t)] + \mathbb{E}\|\bar{y}^t - g(x^t)\|^2$. -/
noncomputable def potentialFn {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (μ : Measure Ω)
    (h : Fin K → ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g : Fin K → ℝ^d → ℝ^d_g) (x : Ω → Fin K → ℝ^d)
    (barY : Ω → ℝ^d_g) : ℝ :=
  (∫ ω, fedCompositeObj h f g (clientAverage (x ω)) ∂μ) +
    (∫ ω, ‖barY ω - clientAverage (fun k ↦ g k (x ω k))‖ ^ 2 ∂μ)
/-- Unfolding lemma for `potentialFn`. -/
theorem potentialFn_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (μ : Measure Ω)
    (h : Fin K → ℝ^d → ℝ) (f : ℝ^d_g → ℝ) (g : Fin K → ℝ^d → ℝ^d_g) (x : Ω → Fin K → ℝ^d)
    (barY : Ω → ℝ^d_g) :
    potentialFn μ h f g x barY = (∫ ω, fedCompositeObj h f g (clientAverage (x ω)) ∂μ) +
      (∫ ω, ‖barY ω - clientAverage (fun k ↦ g k (x ω k))‖ ^ 2 ∂μ) := by rfl
end Estimators

/-! ## Section 2: Canonical Iterated Product Probability Space for Algorithm 2 -/

/-- Sample space for one round of client minibatches of size $b_h$ for $\nabla h_k$. -/
abbrev FedDROBatchHSpace (K b_h : ℕ) (Ω_h : Type*) : Type _ := Fin K → Fin b_h → Ω_h
/-- Sample space for one round of client minibatches of size $b_g$ for $g_k$ and adjoints. -/
abbrev FedDROBatchGSpace (K b_g : ℕ) (Ω_g : Type*) : Type _ := Fin K → Fin b_g → Ω_g
/-- Single-step sample space `((ξ_h, ζ_grad), ζ_emb)` for round `t → t + 1` of Algorithm 2. -/
abbrev FedDROStepSpace (K b_h b_g : ℕ) (Ω_h Ω_g : Type*) : Type _ :=
  (FedDROBatchHSpace K b_h Ω_h × FedDROBatchGSpace K b_g Ω_g) × FedDROBatchGSpace K b_g Ω_g
/-- Recursive history sample space up to iteration $t$ for Algorithm 2. -/
abbrev FedDROHistSpace (K b_h b_g : ℕ) (Ω_h : Type u₁) (Ω_g : Type u₂) :
    ℕ → Type (max u₁ u₂)
  | 0 => PUnit.{max u₁ u₂ + 1}
  | t + 1 => FedDROHistSpace K b_h b_g Ω_h Ω_g t × FedDROStepSpace K b_h b_g Ω_h Ω_g
/-- Canonical product measurable space on `FedDROHistSpace`. -/
@[expose, instance_reducible]
def instMeasurableSpaceFedDROHistSpace {K b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] :
    ∀ t : ℕ, MeasurableSpace (FedDROHistSpace K b_h b_g Ω_h Ω_g t)
  | 0 => inferInstanceAs (MeasurableSpace PUnit.{max u₁ u₂ + 1})
  | t + 1 => @Prod.instMeasurableSpace _ _ (instMeasurableSpaceFedDROHistSpace t) inferInstance
attribute [scoped instance] instMeasurableSpaceFedDROHistSpace

section ProductSpace
variable {K : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
  (b_h b_g : ℕ) (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
/-- Product probability measure on `FedDROBatchHSpace` across clients and minibatch indices. -/
noncomputable def fedDROBatchHMeasure : Measure (FedDROBatchHSpace K b_h Ω_h) :=
  Measure.pi fun k ↦ Measure.pi fun _ : Fin b_h ↦ μ_h k
/-- Unfolding lemma for `fedDROBatchHMeasure`. -/
theorem fedDROBatchHMeasure_def :
    fedDROBatchHMeasure b_h μ_h = Measure.pi fun k ↦ Measure.pi fun _ : Fin b_h ↦ μ_h k := by rfl
/-- Product probability measure on `FedDROBatchGSpace` across clients and minibatch indices. -/
noncomputable def fedDROBatchGMeasure : Measure (FedDROBatchGSpace K b_g Ω_g) :=
  Measure.pi fun k ↦ Measure.pi fun _ : Fin b_g ↦ μ_g k
/-- Unfolding lemma for `fedDROBatchGMeasure`. -/
theorem fedDROBatchGMeasure_def :
    fedDROBatchGMeasure b_g μ_g = Measure.pi fun k ↦ Measure.pi fun _ : Fin b_g ↦ μ_g k := by rfl
/-- Single-step product measure on `FedDROStepSpace`. -/
@[expose] noncomputable def fedDROStepMeasure : Measure (FedDROStepSpace K b_h b_g Ω_h Ω_g) :=
  ((fedDROBatchHMeasure b_h μ_h).prod (fedDROBatchGMeasure b_g μ_g)).prod
    (fedDROBatchGMeasure b_g μ_g)
/-- Unfolding lemma for `fedDROStepMeasure`. -/
theorem fedDROStepMeasure_def : fedDROStepMeasure b_h b_g μ_h μ_g =
    ((fedDROBatchHMeasure b_h μ_h).prod (fedDROBatchGMeasure b_g μ_g)).prod
      (fedDROBatchGMeasure b_g μ_g) := by rfl
/-- Recursive product probability measure on `FedDROHistSpace` up to iteration $t$. -/
@[expose] noncomputable def fedDROHistMeasure :
    ∀ t : ℕ, Measure (FedDROHistSpace K b_h b_g Ω_h Ω_g t)
  | 0 => Measure.dirac PUnit.unit
  | t + 1 => (fedDROHistMeasure t).prod (fedDROStepMeasure b_h b_g μ_h μ_g)
/-- Unfolding lemma for `fedDROHistMeasure` at $t = 0$. -/
@[simp] theorem fedDROHistMeasure_zero :
    fedDROHistMeasure b_h b_g μ_h μ_g 0 = Measure.dirac PUnit.unit := by rfl
/-- Unfolding lemma for `fedDROHistMeasure` at $t + 1$. -/
@[simp] theorem fedDROHistMeasure_succ (t : ℕ) : fedDROHistMeasure b_h b_g μ_h μ_g (t + 1) =
    (fedDROHistMeasure b_h b_g μ_h μ_g t).prod (fedDROStepMeasure b_h b_g μ_h μ_g) := by rfl
/-- `fedDROBatchHMeasure` is a probability measure whenever each `μ_h k` is. -/
theorem isProbabilityMeasure_fedDROBatchHMeasure [∀ k, IsProbabilityMeasure (μ_h k)] :
    IsProbabilityMeasure (fedDROBatchHMeasure b_h μ_h) := by
  rw [fedDROBatchHMeasure_def]; infer_instance
/-- `fedDROBatchGMeasure` is a probability measure whenever each `μ_g k` is. -/
theorem isProbabilityMeasure_fedDROBatchGMeasure [∀ k, IsProbabilityMeasure (μ_g k)] :
    IsProbabilityMeasure (fedDROBatchGMeasure b_g μ_g) := by
  rw [fedDROBatchGMeasure_def]; infer_instance
/-- `fedDROStepMeasure` is a probability measure whenever each `μ_h k` and `μ_g k` is. -/
theorem isProbabilityMeasure_fedDROStepMeasure [∀ k, IsProbabilityMeasure (μ_h k)]
    [∀ k, IsProbabilityMeasure (μ_g k)] :
    IsProbabilityMeasure (fedDROStepMeasure b_h b_g μ_h μ_g) := by
  have := isProbabilityMeasure_fedDROBatchHMeasure b_h μ_h
  have := isProbabilityMeasure_fedDROBatchGMeasure b_g μ_g
  rw [fedDROStepMeasure_def]; infer_instance
/-- `fedDROHistMeasure` is a probability measure at every iteration $t$. -/
theorem isProbabilityMeasure_fedDROHistMeasure [∀ k, IsProbabilityMeasure (μ_h k)]
    [∀ k, IsProbabilityMeasure (μ_g k)] :
    ∀ t, IsProbabilityMeasure (fedDROHistMeasure b_h b_g μ_h μ_g t)
  | 0 => by rw [fedDROHistMeasure_zero]; infer_instance
  | t + 1 => by
    have := isProbabilityMeasure_fedDROHistMeasure t
    have := isProbabilityMeasure_fedDROStepMeasure b_h b_g μ_h μ_g
    rw [fedDROHistMeasure_succ]; infer_instance
end ProductSpace
attribute [local instance] isProbabilityMeasure_fedDROBatchHMeasure
  isProbabilityMeasure_fedDROBatchGMeasure isProbabilityMeasure_fedDROStepMeasure
  isProbabilityMeasure_fedDROHistMeasure
section HistPrefix
variable {K b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
/-- Canonical projection from horizon-$T$ history space to horizon-$t$ prefix space ($t \le T$). -/
def fedDROHistPrefix : ∀ {t T : ℕ}, t ≤ T → H_ T → H_ t
  | 0, 0, _ => id
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | t, T + 1, h => if hEq : t = T + 1 then hEq ▸ id
    else fun ω ↦ fedDROHistPrefix (Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)) ω.1
/-- `fedDROHistPrefix` at $t = T$ is the identity map. -/
@[simp] theorem fedDROHistPrefix_refl (t : ℕ) (ω : H_ t) : fedDROHistPrefix (le_refl t) ω = ω := by
  cases t <;> simp [fedDROHistPrefix]
/-- Stepping `fedDROHistPrefix` from $T + 1$ to $t \le T$ factors through `Prod.fst`. -/
@[simp] theorem fedDROHistPrefix_succ {t T : ℕ} (h : t ≤ T) (ω : H_ (T + 1)) :
    fedDROHistPrefix (Nat.le_succ_of_le h) ω = fedDROHistPrefix h ω.1 := by
  simp [fedDROHistPrefix, Nat.ne_of_lt (Nat.lt_succ_of_le h)]
/-- Every prefix projection `fedDROHistPrefix` is measurable. -/
theorem measurable_fedDROHistPrefix [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] :
    ∀ {t T : ℕ} (h : t ≤ T),
      Measurable (fedDROHistPrefix (K := K) (b_h := b_h) (b_g := b_g) (Ω_h := Ω_h) (Ω_g := Ω_g) h)
  | _, 0, h => by obtain rfl := Nat.eq_zero_of_le_zero h; exact measurable_id
  | t, T + 1, h => by
    by_cases hEq : t = T + 1
    · subst hEq; simpa [fedDROHistPrefix] using measurable_id
    · have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
      convert (measurable_fedDROHistPrefix hlt).comp measurable_fst using 1
      ext ω; exact fedDROHistPrefix_succ hlt ω
section HistPrefixMeasure
variable {E : Type*} [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] [NormedAddCommGroup E]
  (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
  [∀ k, IsProbabilityMeasure (μ_h k)] [∀ k, IsProbabilityMeasure (μ_g k)]
/-- Pulling back an integrable function along `fedDROHistPrefix` preserves integrability. -/
theorem integrable_comp_fedDROHistPrefix : ∀ {t T : ℕ} (h : t ≤ T) {φ : H_ t → E},
    Integrable φ (fedDROHistMeasure b_h b_g μ_h μ_g t) →
    Integrable (fun ω ↦ φ (fedDROHistPrefix h ω)) (fedDROHistMeasure b_h b_g μ_h μ_g T)
  | _, 0, h, _, hφ => by obtain rfl := Nat.eq_zero_of_le_zero h; simpa only [fedDROHistPrefix_refl]
  | t, T + 1, h, φ, hφ => by
    by_cases hEq : t = T + 1
    · subst hEq; simpa only [fedDROHistPrefix_refl] using hφ
    · have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
      rw [show (fun ω ↦ φ (fedDROHistPrefix h ω)) = fun ω ↦ φ (fedDROHistPrefix hlt ω.1)
        from funext fun ω ↦ by rw [fedDROHistPrefix_succ hlt], fedDROHistMeasure_succ]
      exact (integrable_comp_fedDROHistPrefix hlt hφ).comp_fst _
/-- Integrating a pullback along `fedDROHistPrefix` leaves the expectation unchanged. -/
theorem integral_comp_fedDROHistPrefix [NormedSpace ℝ E] : ∀ {t T : ℕ} (h : t ≤ T) {φ : H_ t → E},
    Integrable φ (fedDROHistMeasure b_h b_g μ_h μ_g t) →
    (∫ ω, φ (fedDROHistPrefix h ω) ∂(fedDROHistMeasure b_h b_g μ_h μ_g T)) =
      ∫ ω₀, φ ω₀ ∂(fedDROHistMeasure b_h b_g μ_h μ_g t)
  | _, 0, h, _, _ => by obtain rfl := Nat.eq_zero_of_le_zero h; simp
  | t, T + 1, h, φ, hφ => by
    by_cases hEq : t = T + 1
    · subst hEq; simp
    · have hlt := Nat.le_of_lt_succ (lt_of_le_of_ne h hEq)
      rw [show (fun ω ↦ φ (fedDROHistPrefix h ω)) = fun ω ↦ φ (fedDROHistPrefix hlt ω.1)
        from funext fun ω ↦ by rw [fedDROHistPrefix_succ hlt], fedDROHistMeasure_succ,
        integral_fun_fst (μ := fedDROHistMeasure b_h b_g μ_h μ_g T)
          (ν := fedDROStepMeasure b_h b_g μ_h μ_g) (fun ω₀ ↦ φ (fedDROHistPrefix hlt ω₀)),
        probReal_univ, one_smul]
      exact integral_comp_fedDROHistPrefix hlt hφ
end HistPrefixMeasure
end HistPrefix

/-! ## Section 3: Recursive Algorithm 2 Iterates and Structural Identities -/

/-- Client model parameters `x` and local inner-embedding estimates `y` across all $K$ clients. -/
@[ext] structure FedDROIterates (K d d_g : ℕ) where
  /-- Client model parameters $x_k^t \in \mathbb{R}^d$. -/
  x : Fin K → ℝ^d
  /-- Client local embedding estimates $y_k^t \in \mathbb{R}^{d_g}$. -/
  y : Fin K → ℝ^d_g

section FedDRODefs
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} (f : ℝ^d_g → ℝ)
  (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d) (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g)
  (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)) (η β : ℕ → ℝ) (I : ℕ)
  (x₀ : ℝ^d) (y₀ : ℝ^d_g)
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
/-- Recursive iterates $(x^t, y^t)$ of Algorithm 2 (`FedDRO`) on `FedDROHistSpace`. -/
@[expose] noncomputable def fedDROIterates : ∀ t : ℕ, H_ t → FedDROIterates K d d_g
  | 0, _ => ⟨fun _ ↦ x₀, fun _ ↦ y₀⟩
  | t + 1, (ω_hist, ((ξ_h, ζ_grad), ζ_emb)) =>
    let st := fedDROIterates t ω_hist
    let gGrad : Fin K → ℝ^d := fun k ↦ localStochGrad (fun i ↦ gradHStoch k (st.x k) (ξ_h k i))
      (fun j ↦ adjJacGStoch k (st.x k) (ζ_grad k j)) (gradient f (clientAverage st.y))
    let xRaw : Fin K → ℝ^d := fun k ↦ st.x k - η t • gGrad k
    let xNext : Fin K → ℝ^d := if (t + 1) % I = 0 then fun _ ↦ clientAverage xRaw else xRaw
    let yNext : Fin K → ℝ^d_g := fun k ↦ localEmbeddingUpdate (β (t + 1)) (st.y k)
      (fun j ↦ gStoch k (st.x k) (ζ_emb k j)) (fun j ↦ gStoch k (xNext k) (ζ_emb k j))
    ⟨xNext, yNext⟩
local notation "IT_" => fedDROIterates f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
/-- Client model parameters $x^t$ generated by Algorithm 2. -/
@[expose] noncomputable def fedDROX (t : ℕ) (ω : H_ t) : Fin K → ℝ^d := (IT_ t ω).x
/-- Client embedding estimates $y^t$ generated by Algorithm 2. -/
@[expose] noncomputable def fedDROY (t : ℕ) (ω : H_ t) : Fin K → ℝ^d_g := (IT_ t ω).y
/-- Client-averaged model parameter $\bar{x}^t = \frac{1}{K}\sum_k x_k^t$ of Algorithm 2. -/
@[expose] noncomputable def fedDROBarX (t : ℕ) (ω : H_ t) : ℝ^d :=
  clientAverage (fedDROX f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)
/-- Client-averaged inner embedding $\bar{y}^t = \frac{1}{K}\sum_k y_k^t$ of Algorithm 2. -/
@[expose] noncomputable def fedDROBarY (t : ℕ) (ω : H_ t) : ℝ^d_g :=
  clientAverage (fedDROY f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω)
/-- Local stochastic compositional gradient $k \mapsto \nabla \Phi_k(x_k^t; \bar{\xi}_k^t)$. -/
@[expose] noncomputable def fedDROGradPhiStoch (t : ℕ) (ω' : H_ (t + 1)) : Fin K → ℝ^d := fun k ↦
  localStochGrad (fun i ↦ gradHStoch k ((IT_ t ω'.1).x k) (ω'.2.1.1 k i))
    (fun j ↦ adjJacGStoch k ((IT_ t ω'.1).x k) (ω'.2.1.2 k j))
    (gradient f (clientAverage (IT_ t ω'.1).y))
/-- Conditional expected local gradient at round $t$ given history $\mathcal{F}^t$. -/
noncomputable def fedDROGradPhiCond (h : Fin K → ℝ^d → ℝ) (g : Fin K → ℝ^d → ℝ^d_g)
    (t : ℕ) (ω : H_ t) : Fin K → ℝ^d :=
  fun k ↦ expectedLocalGrad (h k) f (g k) ((IT_ t ω).x k) (clientAverage (IT_ t ω).y)
end FedDRODefs

/-- Lyapunov potential value $V^t$ of Algorithm 2 evaluated on `fedDROHistMeasure`. -/
noncomputable def fedDROPotVal {K d d_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂}
    [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] (b_h b_g : ℕ) (f : ℝ^d_g → ℝ)
    (gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d) (gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g)
    (adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)) (η β : ℕ → ℝ) (I : ℕ)
    (x₀ : ℝ^d) (y₀ : ℝ^d_g) (μ_h : Fin K → Measure Ω_h) (μ_g : Fin K → Measure Ω_g)
    (h : Fin K → ℝ^d → ℝ) (g : Fin K → ℝ^d → ℝ^d_g) (t : ℕ) : ℝ :=
  potentialFn (fedDROHistMeasure b_h b_g μ_h μ_g t) h f g
    (fedDROX f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t)
    (fedDROBarY f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t)

section FedDROProcess
variable {K d d_g b_h b_g : ℕ} {Ω_h : Type u₁} {Ω_g : Type u₂} {f : ℝ^d_g → ℝ}
  {gradHStoch : Fin K → ℝ^d → Ω_h → ℝ^d} {gStoch : Fin K → ℝ^d → Ω_g → ℝ^d_g}
  {adjJacGStoch : Fin K → ℝ^d → Ω_g → (ℝ^d_g →L[ℝ] ℝ^d)} {η β : ℕ → ℝ} {I : ℕ}
  {x₀ : ℝ^d} {y₀ : ℝ^d_g}
local notation "H_" => FedDROHistSpace K b_h b_g Ω_h Ω_g
local notation "X_" =>
  fedDROX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "Y_" =>
  fedDROY (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bX_" =>
  fedDROBarX (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "bY_" =>
  fedDROBarY (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
local notation "gS_" =>
  fedDROGradPhiStoch (b_h := b_h) (b_g := b_g) f gradHStoch gStoch adjJacGStoch η β I x₀ y₀
/-- Unfolding lemma for `fedDROX`. -/
theorem fedDROX_def (t : ℕ) (ω : H_ t) :
    X_ t ω = (fedDROIterates f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω).x := by rfl
/-- Unfolding lemma for `fedDROY`. -/
theorem fedDROY_def (t : ℕ) (ω : H_ t) :
    Y_ t ω = (fedDROIterates f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ t ω).y := by rfl
/-- Unfolding lemma for `fedDROBarX`. -/
theorem fedDROBarX_def (t : ℕ) (ω : H_ t) : bX_ t ω = clientAverage (X_ t ω) := by rfl
/-- Unfolding lemma for `fedDROBarY`. -/
theorem fedDROBarY_def (t : ℕ) (ω : H_ t) : bY_ t ω = clientAverage (Y_ t ω) := by rfl
/-- Unfolding lemma for `fedDROGradPhiStoch`. -/
theorem fedDROGradPhiStoch_def (t : ℕ) (ω' : H_ (t + 1)) (k : Fin K) :
    gS_ t ω' k = localStochGrad (fun i ↦ gradHStoch k (X_ t ω'.1 k) (ω'.2.1.1 k i))
      (fun j ↦ adjJacGStoch k (X_ t ω'.1 k) (ω'.2.1.2 k j)) (gradient f (bY_ t ω'.1)) := by rfl
/-- Unfolding lemma for `fedDROGradPhiCond`. -/
theorem fedDROGradPhiCond_def {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g}
    (t : ℕ) (ω : H_ t) (k : Fin K) :
    fedDROGradPhiCond f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ h g t ω k =
      expectedLocalGrad (h k) f (g k) (X_ t ω k) (bY_ t ω) := by rfl
/-- Unfolding lemma for `fedDROPotVal`. -/
theorem fedDROPotVal_def [MeasurableSpace Ω_h] [MeasurableSpace Ω_g]
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g} (t : ℕ) :
    fedDROPotVal b_h b_g f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g t =
      potentialFn (fedDROHistMeasure b_h b_g μ_h μ_g t) h f g (X_ t) (bY_ t) := by rfl
/-- Initial client parameter equals $x_0$. -/
@[simp] theorem fedDROX_zero (ω : H_ 0) (k : Fin K) : X_ 0 ω k = x₀ := by rfl
/-- Initial client embedding estimate equals $y_0$. -/
@[simp] theorem fedDROY_zero (ω : H_ 0) (k : Fin K) : Y_ 0 ω k = y₀ := by rfl
/-- Initial averaged model parameter equals $x_0$ for $K > 0$. -/
@[simp] theorem fedDROBarX_zero (hK : 0 < K) (ω : H_ 0) : bX_ 0 ω = x₀ := clientAverage_const hK x₀
/-- Initial averaged embedding estimate equals $y_0$ for $K > 0$. -/
@[simp] theorem fedDROBarY_zero (hK : 0 < K) (ω : H_ 0) : bY_ 0 ω = y₀ := clientAverage_const hK y₀
/-- Initial potential value $V^0 = \Phi(x_0) + \|y_0 - g(x_0)\|^2$ for $K > 0$. -/
@[simp] theorem fedDROPotVal_zero [MeasurableSpace Ω_h] [MeasurableSpace Ω_g] (hK : 0 < K)
    {μ_h : Fin K → Measure Ω_h} {μ_g : Fin K → Measure Ω_g}
    {h : Fin K → ℝ^d → ℝ} {g : Fin K → ℝ^d → ℝ^d_g} :
    fedDROPotVal b_h b_g f gradHStoch gStoch adjJacGStoch η β I x₀ y₀ μ_h μ_g h g 0 =
      fedCompositeObj h f g x₀ + ‖y₀ - globalInnerObj g x₀‖ ^ 2 := by
  rw [fedDROPotVal_def, potentialFn_def, fedDROHistMeasure_zero]
  simp [fedDROBarY_zero hK, globalInnerObj_def, fedDROX_zero,
    show ∀ ω : H_ 0, clientAverage (X_ 0 ω) = x₀ from fun _ ↦ clientAverage_const hK x₀]
/-- One-step recursion for the client embedding estimate `fedDROY`. -/
theorem fedDROY_succ (t : ℕ) (ω' : H_ (t + 1)) (k : Fin K) :
    Y_ (t + 1) ω' k = localEmbeddingUpdate (β (t + 1)) (Y_ t ω'.1 k)
      (fun j ↦ gStoch k (X_ t ω'.1 k) (ω'.2.2 k j))
      (fun j ↦ gStoch k (X_ (t + 1) ω' k) (ω'.2.2 k j)) := by rcases ω' with ⟨_, ⟨⟨_, _⟩, _⟩⟩; rfl
/-- One-step recursion for the client-averaged parameter $\bar{x}^{t+1}$ for $K > 0$. -/
theorem fedDROBarX_succ (hK : 0 < K) (t : ℕ) (ω' : H_ (t + 1)) :
    bX_ (t + 1) ω' = bX_ t ω'.1 - η t • clientAverage (gS_ t ω') := by
  rcases ω' with ⟨ω_hist, ⟨⟨ξ_h, ζ_grad⟩, ζ_emb⟩⟩
  have hraw : clientAverage (fun k ↦ X_ t ω_hist k - η t • gS_ t (ω_hist, ((ξ_h, ζ_grad), ζ_emb)) k)
      = bX_ t ω_hist - η t • clientAverage (gS_ t (ω_hist, ((ξ_h, ζ_grad), ζ_emb))) := by
    rw [clientAverage_sub, clientAverage_smul]; rfl
  change clientAverage (if (t + 1) % I = 0 then fun _ ↦ clientAverage _ else _) = _
  split_ifs; · rw [clientAverage_const hK]; exact hraw
  · exact hraw
/-- On a non-synchronization step `(t + 1) % I ≠ 0`, each client updates locally by SGD. -/
theorem fedDROX_succ_not_sync (t : ℕ) (hns : (t + 1) % I ≠ 0) (ω' : H_ (t + 1)) (k : Fin K) :
    X_ (t + 1) ω' k = X_ t ω'.1 k - η t • gS_ t ω' k := by
  rcases ω' with ⟨_, ⟨⟨_, _⟩, _⟩⟩
  change (if (t + 1) % I = 0 then fun _ ↦ clientAverage _ else _) k = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns]; rfl
/-- On a synchronization step `(t + 1) % I = 0`, every client parameter equals $\bar{x}^{t+1}$. -/
theorem fedDROX_succ_sync (hK : 0 < K) (t : ℕ) (hsync : (t + 1) % I = 0) (ω' : H_ (t + 1))
    (k : Fin K) : X_ (t + 1) ω' k = bX_ (t + 1) ω' := by
  rcases ω' with ⟨_, ⟨⟨_, _⟩, _⟩⟩
  change (if (t + 1) % I = 0 then fun _ ↦ clientAverage _ else _) k =
    clientAverage (if (t + 1) % I = 0 then fun _ ↦ clientAverage _ else _)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hsync h, clientAverage_const hK]
/-- Exact sum of squared one-step parameter displacements on a synchronization step. -/
theorem sum_norm_fedDROX_succ_sub_sq_eq_sync (hK : 0 < K) (t : ℕ) (hsync : (t + 1) % I = 0)
    (ω' : H_ (t + 1)) : ∑ k : Fin K, ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 =
      (K : ℝ) * ‖bX_ (t + 1) ω' - bX_ t ω'.1‖ ^ 2 + ∑ k, ‖X_ t ω'.1 k - bX_ t ω'.1‖ ^ 2 := by
  have hx : ∀ k, X_ (t + 1) ω' k = clientAverage (X_ t ω'.1) - η t • clientAverage (gS_ t ω') :=
    fun k ↦ by rw [fedDROX_succ_sync hK t hsync, fedDROBarX_succ hK]; rfl
  have hbar : bX_ (t + 1) ω' - bX_ t ω'.1 = -(η t • clientAverage (gS_ t ω')) := by
    rw [fedDROBarX_succ hK]; abel
  simp_rw [hx, hbar, norm_neg]
  exact sum_norm_clientAverage_sub_step_sq_eq hK (X_ t ω'.1) (η t • clientAverage (gS_ t ω'))
/-- Upper bound on the sum of squared one-step parameter displacements on a sync step. -/
theorem sum_norm_fedDROX_succ_sub_sq_le_sync (hK : 0 < K) (t : ℕ) (hsync : (t + 1) % I = 0)
    (ω' : H_ (t + 1)) : ∑ k : Fin K, ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 ≤
      (η t) ^ 2 * (∑ k : Fin K, ‖gS_ t ω' k‖ ^ 2) + ∑ k, ‖X_ t ω'.1 k - bX_ t ω'.1‖ ^ 2 := by
  rw [sum_norm_fedDROX_succ_sub_sq_eq_sync hK t hsync, fedDROBarX_succ hK, sub_sub_cancel_left,
    norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have h1 : (K : ℝ) * ((η t) ^ 2 * ‖clientAverage (gS_ t ω')‖ ^ 2) ≤
      (η t) ^ 2 * ∑ k : Fin K, ‖gS_ t ω' k‖ ^ 2 := calc
    _ ≤ (K : ℝ) * ((η t) ^ 2 * ((K : ℝ)⁻¹ * ∑ k : Fin K, ‖gS_ t ω' k‖ ^ 2)) := by
        gcongr; exact norm_clientAverage_sq_le (gS_ t ω')
    _ = _ := by field_simp [(Nat.cast_pos.mpr hK).ne']
  linarith
/-- Exact sum of squared one-step parameter displacements on a non-synchronization step. -/
theorem sum_norm_fedDROX_succ_sub_sq_eq_not_sync (t : ℕ) (hns : (t + 1) % I ≠ 0)
    (ω' : H_ (t + 1)) : ∑ k : Fin K, ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 =
      (η t) ^ 2 * ∑ k : Fin K, ‖gS_ t ω' k‖ ^ 2 := by
  simp_rw [show ∀ k, ‖X_ (t + 1) ω' k - X_ t ω'.1 k‖ ^ 2 = (η t) ^ 2 * ‖gS_ t ω' k‖ ^ 2 from
    fun k ↦ by rw [fedDROX_succ_not_sync t hns, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs], ← Finset.mul_sum]
/-- Drift-unrolling identity from the last synchronization point $t_s = \lfloor t / I \rfloor I$. -/
theorem fedDRODrift_unroll (hK : 0 < K) (hI : 0 < I) : ∀ (t : ℕ) (ω : H_ t) (k : Fin K),
    X_ t ω k - bX_ t ω = - ∑ ℓ ∈ (Finset.Ico ((t / I) * I) t).attach,
      η ℓ.1 • (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω) k -
        clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω)))
  | 0, _, _ => by
    rw [fedDROX_zero, fedDROBarX_zero hK, sub_self,
      show (Finset.Ico ((0 / I) * I) 0).attach = ∅ by simp, Finset.sum_empty, neg_zero]
  | t + 1, ω', k => by
    by_cases hsync : (t + 1) % I = 0
    · rw [fedDROX_succ_sync hK t hsync, sub_self,
        show (Finset.Ico (((t + 1) / I) * I) (t + 1)).attach = ∅ by
          rw [Finset.attach_eq_empty_iff, show ((t + 1) / I) * I = t + 1 by
            have := Nat.div_add_mod (t + 1) I; rw [hsync, add_zero, mul_comm] at this; exact this,
            Finset.Ico_self], Finset.sum_empty, neg_zero]
    · have hdiv_eq : (t + 1) / I = t / I := by
        have hdm := Nat.div_add_mod t I
        have hlt : t % I + 1 < I := lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.mod_lt t hI)) fun hEq ↦
          hsync (by rw [show t + 1 = I * (t / I + 1) by linarith, Nat.mul_mod_right])
        rw [show t + 1 = I * (t / I) + (t % I + 1) by omega, Nat.mul_add_div hI,
          Nat.div_eq_of_lt hlt, add_zero]
      have ih := fedDRODrift_unroll hK hI t ω'.1 k
      rw [fedDROX_succ_not_sync t hsync, fedDROBarX_succ hK]
      set ts := (t / I) * I; have hts_le : ts ≤ t := Nat.div_mul_le_self t I
      let gT (ℓ : ℕ) (hℓ : ℓ + 1 ≤ t + 1) : ℝ^d :=
        η ℓ • (gS_ ℓ (fedDROHistPrefix hℓ ω') k - clientAverage (gS_ ℓ (fedDROHistPrefix hℓ ω')))
      have hIco : Finset.Ico (((t + 1) / I) * I) (t + 1) = insert t (Finset.Ico ts t) := by
        rw [hdiv_eq]; ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hsum_eq : ∑ ℓ ∈ (Finset.Ico (((t + 1) / I) * I) (t + 1)).attach,
            gT ℓ.1 (Finset.mem_Ico.mp ℓ.2).2 = (∑ ℓ ∈ (Finset.Ico ts t).attach,
            η ℓ.1 • (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω'.1) k -
              clientAverage (gS_ ℓ.1 (fedDROHistPrefix (Finset.mem_Ico.mp ℓ.2).2 ω'.1)))) +
          η t • (gS_ t ω' k - clientAverage (gS_ t ω')) := by
        rw [show ∑ ℓ ∈ (Finset.Ico (((t + 1) / I) * I) (t + 1)).attach,
              gT ℓ.1 (Finset.mem_Ico.mp ℓ.2).2 = ∑ m ∈ Finset.Ico (((t + 1) / I) * I) (t + 1),
              if hm : m + 1 ≤ t + 1 then gT m hm else 0 by
            rw [← Finset.sum_attach (s := Finset.Ico (((t + 1) / I) * I) (t + 1))]
            exact Finset.sum_congr rfl fun ℓ _ ↦ by
              split_ifs with hm; · rfl
              · exact absurd (Finset.mem_Ico.mp ℓ.2).2 hm,
          hIco, Finset.sum_insert (by simp [Finset.mem_Ico]), add_comm]
        congr 1
        · rw [← Finset.sum_attach (s := Finset.Ico ts t)]
          refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
          have hℓt : ℓ.1 + 1 ≤ t := (Finset.mem_Ico.mp ℓ.2).2
          split_ifs with hm; · dsimp [gT]; rw [fedDROHistPrefix_succ hℓt]
          · exact absurd (Nat.le_succ_of_le hℓt) hm
        · split_ifs with hm; · dsimp [gT]; rw [fedDROHistPrefix_refl]
          · exact absurd (le_refl _) hm
      change (_ - _) - (_ - _) = -∑ ℓ ∈ (Finset.Ico (((t + 1) / I) * I) (t + 1)).attach,
        gT ℓ.1 (Finset.mem_Ico.mp ℓ.2).2
      rw [hsum_eq, smul_sub]
      calc (_ - _) - (_ - _) = (X_ t ω'.1 k - bX_ t ω'.1) -
              (η t • gS_ t ω' k - η t • clientAverage (gS_ t ω')) := by abel
        _ = _ := by rw [ih]; abel

end FedDROProcess
end Papers.arxiv_2311_12652
