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

public import Papers.arxiv_2311_12652.VanillaFedAvg
public import Papers.arxiv_2311_12652.PotentialDescent

/-!
# Convergence of Modified FedAvg for Federated Compositional Optimization

This module formalizes the modified FedAvg algorithm (Algorithm 1 modified so that
$y_k^t = \bar{y}^t$ is shared at every iteration $t \in \{0, \ldots, T - 1\}$ with $h(x) = 0$),
establishes an exact deterministic bridge to the `fedDROIterates` process at momentum parameter
$\beta^t = 1$ and minibatch sizes $b_h = b_g = 1$ on Dirac product spaces, and proves finite-$T$
and asymptotic convergence to stationarity for $1 \le I \le \mathcal{O}(T^{1/4})$ and fixed
$I \ge 1$ (Section 4.1, Theorem 4.2 and Appendix E, Theorem E.1 of arXiv:2311.12652v1) under
standard Lean axioms, instantiating the result on the two-client counterexample of Appendix D.

## Main declarations

* `Papers.arxiv_2311_12652.modifiedFedAvgStep`, `modifiedFedAvgIter`,
  `modifiedFedAvgIter_y_eq`: one-step transition, multi-step trajectory, and per-iteration
  embedding synchronization invariant.
* `Papers.arxiv_2311_12652.fedDROX_eq_modifiedFedAvgIter_x`,
  `fedDROBarY_eq_modifiedFedAvgIter_barY`, `fedDROTrackingErr_eq_zero`: exact reduction of
  `fedDROIterates` ($\beta = 1$, $b_h = b_g = 1$, Dirac measures) to `modifiedFedAvgIter` with
  identically zero tracking error.
* `Papers.arxiv_2311_12652.modifiedFedAvg_stationarity_bound`: explicit finite-$T$
  trajectory-averaged squared gradient bound under constant step size.
* `Papers.arxiv_2311_12652.modifiedFedAvg_convergence`,
  `modifiedFedAvg_convergence_fixed_I`, `modifiedFedAvg_converges_on_counterexample`: Theorem 4.2
  and Theorem E.1 convergence results for $1 \le I \le C_I T^{1/4}$ and fixed $I \ge 1$, together
  with convergence on the Appendix D two-client instance.

## Source correspondence

* Section 4.1, Theorem 4.2 & Appendix E, Theorem E.1: `modifiedFedAvgStep`, `modifiedFedAvgIter`,
  `modifiedFedAvg_stationarity_bound`, `modifiedFedAvg_convergence`,
  `modifiedFedAvg_convergence_fixed_I`, `modifiedFedAvg_converges_on_counterexample`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

/-! ## Section 1: Modified FedAvg Step, Trajectory, and Synchronization Invariant -/

/-- Single iteration of Modified FedAvg ($h(x) = 0$), where local parameters $x_k$ are
synchronized every $I$ iterations while the inner embeddings $y_k^{t+1} = \bar{y}^{t+1}$ are
shared and synchronized across all clients at every iteration. -/
noncomputable def modifiedFedAvgStep {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    VanillaFedAvgIterates K d d_g :=
  let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
  let xSync := if (t + 1) % I = 0 then fun _ ↦ clientAverage xNext else xNext
  ⟨xSync, fun _ ↦ clientAverage (fun k ↦ g k (xSync k))⟩

/-- Unfolding lemma for `modifiedFedAvgStep`. -/
theorem modifiedFedAvgStep_def {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    modifiedFedAvgStep f g I η t s =
      let xNext := fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)
      let xSync := if (t + 1) % I = 0 then fun _ ↦ clientAverage xNext else xNext
      ⟨xSync, fun _ ↦ clientAverage (fun k ↦ g k (xSync k))⟩ := by rfl

private lemma clientAverage_const_eq {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin K → E) : clientAverage (fun _ : Fin K ↦ clientAverage v) = clientAverage v := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [clientAverage_def]
  · exact clientAverage_const hK (clientAverage v)

/-- Parameter coordinate formula for a single Modified FedAvg step. -/
@[simp]
theorem modifiedFedAvgStep_x {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    (modifiedFedAvgStep f g I η t s).x =
      if (t + 1) % I = 0 then
        fun _ ↦ clientAverage (fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k))
      else fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k) := by
  rw [modifiedFedAvgStep_def]

/-- Inner-embedding coordinate formula for a single Modified FedAvg step. -/
@[simp]
theorem modifiedFedAvgStep_y {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    (modifiedFedAvgStep f g I η t s).y =
      fun _ ↦ clientAverage (fun k ↦
        g k ((if (t + 1) % I = 0 then
          fun _ ↦ clientAverage (fun m ↦ s.x m - η • detLocalGrad f (g m) (s.x m) (s.y m))
        else fun m ↦ s.x m - η • detLocalGrad f (g m) (s.x m) (s.y m)) k)) := by
  rw [modifiedFedAvgStep_def]

/-- Server-aggregated inner embedding formula for a single Modified FedAvg step. -/
@[simp]
theorem modifiedFedAvgStep_barY {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    (modifiedFedAvgStep f g I η t s).barY =
      clientAverage (fun k ↦
        g k ((if (t + 1) % I = 0 then
          fun _ ↦ clientAverage (fun m ↦ s.x m - η • detLocalGrad f (g m) (s.x m) (s.y m))
        else fun m ↦ s.x m - η • detLocalGrad f (g m) (s.x m) (s.y m)) k)) := by
  rw [VanillaFedAvgIterates.barY_def, modifiedFedAvgStep_y, clientAverage_const_eq]

/-- Expresses `(modifiedFedAvgStep ...).y k` directly in terms of `(modifiedFedAvgStep ...).x`. -/
theorem modifiedFedAvgStep_y_eq {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) (k : Fin K) :
    (modifiedFedAvgStep f g I η t s).y k =
      clientAverage (fun m ↦ g m ((modifiedFedAvgStep f g I η t s).x m)) := by
  rw [modifiedFedAvgStep_def]

/-- Server-averaged parameter update identity for a single Modified FedAvg step when $K > 0$. -/
theorem barX_modifiedFedAvgStep {K d d_g : ℕ} (hK : 0 < K)
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℝ) (t : ℕ) (s : VanillaFedAvgIterates K d d_g) :
    (modifiedFedAvgStep f g I η t s).barX =
      clientAverage (fun k ↦ s.x k - η • detLocalGrad f (g k) (s.x k) (s.y k)) := by
  rw [VanillaFedAvgIterates.barX_def, modifiedFedAvgStep_x]
  split_ifs
  · exact clientAverage_const hK _
  · rfl

/-- Multi-step trajectory of Modified FedAvg starting from initial state `s₀`. -/
noncomputable def modifiedFedAvgIter {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) :
    ℕ → VanillaFedAvgIterates K d d_g
  | 0 => s₀
  | t + 1 => modifiedFedAvgStep f g I (η t) t (modifiedFedAvgIter f g I η s₀ t)

/-- Base case $t = 0$ of `modifiedFedAvgIter`. -/
@[simp]
theorem modifiedFedAvgIter_zero {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) :
    modifiedFedAvgIter f g I η s₀ 0 = s₀ := by rfl

/-- Recursive step $t + 1$ of `modifiedFedAvgIter`. -/
@[simp]
theorem modifiedFedAvgIter_succ {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (s₀ : VanillaFedAvgIterates K d d_g) (t : ℕ) :
    modifiedFedAvgIter f g I η s₀ (t + 1) =
      modifiedFedAvgStep f g I (η t) t (modifiedFedAvgIter f g I η s₀ t) := by rfl

/-- Synchronization invariant for Modified FedAvg: at every iteration $t \in \mathbb{N}$ starting
from `vanillaFedAvgInit x₀ (globalInnerObj g x₀)`, every client's embedding $y_k^t$ and the
server average $\bar{y}^t$ both equal $\frac{1}{K}\sum_{m=1}^K g_m(x_m^t)$. -/
theorem modifiedFedAvgIter_y_eq {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    let s := modifiedFedAvgIter f g I η (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t
    (∀ k : Fin K, s.y k = clientAverage (fun m ↦ g m (s.x m))) ∧
      s.barY = clientAverage (fun m ↦ g m (s.x m)) := by
  intro s
  cases t with
  | zero =>
    have hy : ∀ k : Fin K, s.y k = clientAverage (fun m ↦ g m (s.x m)) := fun k ↦ by
      dsimp only [s]
      rw [modifiedFedAvgIter_zero, vanillaFedAvgInit_y, vanillaFedAvgInit_x, globalInnerObj_def]
    refine ⟨hy, ?_⟩
    rw [VanillaFedAvgIterates.barY_def]
    dsimp only [s]
    rw [modifiedFedAvgIter_zero, vanillaFedAvgInit_y, vanillaFedAvgInit_x, globalInnerObj_def,
      clientAverage_const_eq]
  | succ t =>
    refine ⟨fun k ↦ ?_, ?_⟩
    · dsimp only [s]
      rw [modifiedFedAvgIter_succ, modifiedFedAvgStep_y_eq]
    · dsimp only [s]
      rw [modifiedFedAvgIter_succ, modifiedFedAvgStep_barY]
      simp only [modifiedFedAvgStep_x]

/-! ## Section 2: Exact Bridge to `fedDROIterates` (`β = 1`, `b_h = b_g = 1`) -/

private lemma modifiedFedAvg_fedDRO_bridge {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ (t : ℕ) (ω : FedDROHistSpace K 1 1 Unit Unit t),
      let gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d) :=
        fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x
      let gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d_g) :=
        fun k x _ ↦ g k x
      let adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit →
          (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
        fun k x _ ↦ adjointJacobian (g k) x
      let s₀ := vanillaFedAvgInit x₀ (globalInnerObj g x₀)
      fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω = (modifiedFedAvgIter f g I η s₀ t).x ∧
        fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω = (modifiedFedAvgIter f g I η s₀ t).barY
  | 0, ω => by
    intro gradHStoch gStoch adjJacGStoch s₀
    constructor
    · ext k i
      rw [fedDROX_zero, modifiedFedAvgIter_zero, vanillaFedAvgInit_x]
    · rw [fedDROBarY_def, VanillaFedAvgIterates.barY_def]
      exact congrArg clientAverage (funext fun k ↦ by
        rw [fedDROY_zero, modifiedFedAvgIter_zero, vanillaFedAvgInit_y])
  | t + 1, ω' => by
    intro gradHStoch gStoch adjJacGStoch s₀
    obtain ⟨ihX, ihBarY⟩ := modifiedFedAvg_fedDRO_bridge f g I η x₀ t ω'.1
    have hGradEq : ∀ k : Fin K,
        fedDROGradPhiStoch (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η (fun _ ↦ 1) I
            x₀ (globalInnerObj g x₀) t ω' k =
          detLocalGrad f (g k) ((modifiedFedAvgIter f g I η s₀ t).x k)
            ((modifiedFedAvgIter f g I η s₀ t).y k) := fun k ↦ by
      rw [fedDROGradPhiStoch_def, localStochGrad_def, detLocalGrad_def]
      have hz : clientAverage (fun _ : Fin 1 ↦
          gradHStoch k (fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
            (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω'.1 k) (ω'.2.1.1 k 0)) = 0 := by
        dsimp only [gradHStoch]
        simp [clientAverage_const Nat.zero_lt_one]
      have hAdj : clientAverage (fun j : Fin 1 ↦
          adjJacGStoch k (fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
            (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω'.1 k) (ω'.2.1.2 k j)
            (gradient f (fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
              (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω'.1))) =
          adjointJacobian (g k)
            (fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
              (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω'.1 k)
            (gradient f (fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η
              (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω'.1)) := by
        dsimp only [adjJacGStoch]
        exact clientAverage_const Nat.zero_lt_one _
      have hy_eq : (modifiedFedAvgIter f g I η s₀ t).y k =
          (modifiedFedAvgIter f g I η s₀ t).barY := by
        have hInv := modifiedFedAvgIter_y_eq f g I η x₀ t
        exact (hInv.1 k).trans hInv.2.symm
      rw [show (fun i : Fin 1 ↦ gradHStoch k _ (ω'.2.1.1 k i)) = fun _ ↦
        gradHStoch k _ (ω'.2.1.1 k 0) from funext fun i ↦ by rw [Fin.eq_zero i],
        hz, zero_add, hAdj, ihX, ihBarY, hy_eq]
    have hxEq : fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η (fun _ ↦ 1) I
          x₀ (globalInnerObj g x₀) (t + 1) ω' =
        (modifiedFedAvgIter f g I η s₀ (t + 1)).x := by
      rcases Nat.eq_zero_or_pos K with rfl | hK
      · exact funext fun k ↦ Fin.elim0 k
      · by_cases hsync : (t + 1) % I = 0
        · ext k i
          rw [fedDROX_succ_sync hK t hsync, fedDROBarX_succ hK, fedDROBarX_def,
            modifiedFedAvgIter_succ, modifiedFedAvgStep_x, ihX, ← clientAverage_smul,
            ← clientAverage_sub]
          split_ifs
          simp_rw [hGradEq]
          rfl
        · ext k i
          rw [fedDROX_succ_not_sync t hsync, modifiedFedAvgIter_succ, modifiedFedAvgStep_x,
            ihX, hGradEq]
          split_ifs
          rfl
    refine ⟨hxEq, ?_⟩
    rw [fedDROBarY_def, VanillaFedAvgIterates.barY_def]
    have hyStep : fedDROY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch η (fun _ ↦ 1) I
          x₀ (globalInnerObj g x₀) (t + 1) ω' =
        fun k ↦ g k ((modifiedFedAvgIter f g I η s₀ (t + 1)).x k) := by
      ext k i
      rw [fedDROY_succ, localEmbeddingUpdate_def, sub_self, zero_smul, zero_add]
      dsimp only [gStoch]
      rw [clientAverage_const Nat.zero_lt_one, hxEq]
    rw [hyStep, modifiedFedAvgIter_succ, modifiedFedAvgStep_y, clientAverage_const_eq]
    simp_rw [modifiedFedAvgStep_x]

/-- Exact equality of client iterates `fedDROX` ($\beta = 1$, $b_h = b_g = 1$) and
`modifiedFedAvgIter`'s `x` field across all histories $\omega$. -/
theorem fedDROX_eq_modifiedFedAvgIter_x {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : FedDROHistSpace K 1 1 Unit Unit t) :
    fedDROX (b_h := 1) (b_g := 1) f
        (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
        (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
        (globalInnerObj g x₀) t ω =
      (modifiedFedAvgIter f g I η (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).x :=
  (modifiedFedAvg_fedDRO_bridge f g I η x₀ t ω).1

/-- Exact equality of averaged embeddings `fedDROBarY` ($\beta = 1$, $b_h = b_g = 1$) and
`modifiedFedAvgIter`'s `barY` across all histories $\omega$. -/
theorem fedDROBarY_eq_modifiedFedAvgIter_barY {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : FedDROHistSpace K 1 1 Unit Unit t) :
    fedDROBarY (b_h := 1) (b_g := 1) f
        (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
        (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
        (globalInnerObj g x₀) t ω =
      (modifiedFedAvgIter f g I η (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barY :=
  (modifiedFedAvg_fedDRO_bridge f g I η x₀ t ω).2

/-- Exact equality of averaged parameters `fedDROBarX` ($\beta = 1$, $b_h = b_g = 1$) and
`modifiedFedAvgIter`'s `barX` across all histories $\omega$. -/
theorem fedDROBarX_eq_modifiedFedAvgIter_barX {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (t : ℕ) (ω : FedDROHistSpace K 1 1 Unit Unit t) :
    fedDROBarX (b_h := 1) (b_g := 1) f
        (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
        (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
        (globalInnerObj g x₀) t ω =
      (modifiedFedAvgIter f g I η (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX := by
  rw [fedDROBarX_def, fedDROX_eq_modifiedFedAvgIter_x, VanillaFedAvgIterates.barX_def]

/-- Under the Dirac embedding into `fedDROIterates` ($\beta = 1$, $b_h = b_g = 1$), the
expected tracking error vanishes identically at every iteration $t$. -/
theorem fedDROTrackingErr_eq_zero {K d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (I : ℕ) (η : ℕ → ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∫ ω : FedDROHistSpace K 1 1 Unit Unit t,
      ‖fedDROBarY (b_h := 1) (b_g := 1) f
          (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
          (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω -
        clientAverage (fun k ↦ g k (fedDROX (b_h := 1) (b_g := 1) f
          (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
          (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω k))‖ ^ 2
      ∂(fedDROHistMeasure 1 1 (fun _ : Fin K ↦ Measure.dirac ())
        (fun _ : Fin K ↦ Measure.dirac ()) t) = 0 := by
  have hInv := (modifiedFedAvgIter_y_eq f g I η x₀ t).2
  have hZero : ∀ ω : FedDROHistSpace K 1 1 Unit Unit t,
      ‖fedDROBarY (b_h := 1) (b_g := 1) f
          (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
          (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω -
        clientAverage (fun k ↦ g k (fedDROX (b_h := 1) (b_g := 1) f
          (fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x)
          (fun k x _ ↦ g k x) (fun k x _ ↦ adjointJacobian (g k) x) η (fun _ ↦ 1) I x₀
          (globalInnerObj g x₀) t ω k))‖ ^ 2 = 0 := fun ω ↦ by
    rw [fedDROBarY_eq_modifiedFedAvgIter_barY, fedDROX_eq_modifiedFedAvgIter_x, hInv, sub_self,
      norm_zero, zero_pow (by decide)]
  simp_rw [hZero]
  simp

/-! ## Section 3: Finite-Horizon Stationarity Bound -/

private lemma modifiedFedAvg_stationarity_bound_sigma {K d d_g : ℕ} (hK : 0 < K)
    {I T : ℕ} (hI : 0 < I) (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g Δ_h Δ_g Φ_low η₀ σ : ℝ}
    (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump (fun _ _ ↦ 0) g Δ_h Δ_g)
    (hBdd : ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hη_pos : 0 < η₀)
    (hη_smooth : η₀ ≤ 1 / (2 * phiSmoothConst L_h B_f L_g B_g L_f))
    (hη_drift : η₀ ≤ 1 / (3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2)))
    (hσ : 0 < σ) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
        ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
          (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX)‖ ^ 2 ≤
      2 * (fedCompositeObj (fun _ _ ↦ 0) f g x₀ - Φ_low) / (η₀ * (T : ℝ)) +
      2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
        (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) *
        (15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2) +
      σ ^ 2 * (4 * η₀ * phiSmoothConst L_h B_f L_g B_g L_f * (1 + B_f ^ 2) / (K : ℝ) +
        2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
          (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (5 + 5 * B_f ^ 2)) := by
  let μD : Fin K → Measure Unit := fun _ ↦ Measure.dirac ()
  let hZ : Fin K → EuclideanSpace ℝ (Fin d) → ℝ := fun _ _ ↦ 0
  let gradHStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d) :=
    fun _ x _ ↦ gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (0 : ℝ)) x
  let gStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit → EuclideanSpace ℝ (Fin d_g) :=
    fun k x _ ↦ g k x
  let adjJacGStoch : Fin K → EuclideanSpace ℝ (Fin d) → Unit →
      (EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun k x _ ↦ adjointJacobian (g k) x
  let s₀ := vanillaFedAvgInit (K := K) x₀ (globalInnerObj g x₀)
  let Φ := fedCompositeObj hZ f g
  let L_Φ := phiSmoothConst L_h B_f L_g B_g L_f
  let A_drift := L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2
  let bX : ℕ → EuclideanSpace ℝ (Fin d) := fun t ↦
    (modifiedFedAvgIter f g I (fun _ ↦ η₀) s₀ t).barX
  let D_t : ℕ → ℝ := fun t ↦ (K : ℝ)⁻¹ * ∑ k : Fin K,
    ∫ ω, ‖fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch (fun _ ↦ η₀)
      (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω k -
      fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch (fun _ ↦ η₀)
        (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω‖ ^ 2
      ∂(fedDROHistMeasure 1 1 μD μD t)
  have hSLip := hLip.toStochLipAssump_dirac
  have hVar := hLip.boundedVarAssump_dirac hσ hσ
  have hLΦ_pos : 0 < L_Φ := (isLipschitzSmoothScalar_fedCompositeObj hK hLip).2.1
  have hη_quad : 0 ≤ η₀ / 2 - η₀ ^ 2 * L_Φ := by
    have h1 : η₀ * (2 * L_Φ) ≤ 1 := (le_div_iff₀ (by positivity)).mp hη_smooth
    nlinarith
  have hIntBarX : ∀ (m : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ),
      (∫ ω, ψ (fedDROBarX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
        (fun _ ↦ η₀) (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) m ω)
        ∂(fedDROHistMeasure 1 1 μD μD m)) = ψ (bX m) := fun m ψ ↦ by
    have hProb := isProbabilityMeasure_fedDROHistMeasure 1 1 μD μD m
    dsimp only [gradHStoch, gStoch, adjJacGStoch]
    simp_rw [fedDROBarX_eq_modifiedFedAvgIter_barX]
    rw [integral_const, probReal_univ, one_smul]
  have hStep : ∀ t : ℕ, Φ (bX (t + 1)) - Φ (bX t) ≤
      -(η₀ / 2) * ‖gradient Φ (bX t)‖ ^ 2 + η₀ * A_drift * D_t t +
      (2 * η₀ ^ 2 * L_Φ * σ ^ 2 / ((K : ℝ) * ((1 : ℕ) : ℝ)) +
        2 * η₀ ^ 2 * L_Φ * B_f ^ 2 * σ ^ 2 / ((K : ℝ) * ((1 : ℕ) : ℝ))) := fun t ↦ by
    have hDesc := descent_phi_repaired (b_h := 1) (b_g := 1) (η := fun _ ↦ η₀) (β := fun _ ↦ 1)
      (I := I) (x₀ := x₀) (y₀ := globalInnerObj g x₀) hSLip hVar hK Nat.zero_lt_one
      Nat.zero_lt_one t hη_pos.le
    have hCAvg_nn : 0 ≤ ∫ ω, ‖clientAverage (fedDROGradPhiCond (b_h := 1) (b_g := 1) f
        gradHStoch gStoch adjJacGStoch (fun _ ↦ η₀) (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) hZ g
        t ω)‖ ^ 2 ∂(fedDROHistMeasure 1 1 μD μD t) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hYErr : ∫ ω, ‖fedDROBarY (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
          (fun _ ↦ η₀) (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω -
        clientAverage (fun k ↦ g k (fedDROX (b_h := 1) (b_g := 1) f gradHStoch gStoch adjJacGStoch
          (fun _ ↦ η₀) (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) t ω k))‖ ^ 2
        ∂(fedDROHistMeasure 1 1 μD μD t) = 0 :=
      fedDROTrackingErr_eq_zero f g I (fun _ ↦ η₀) x₀ t
    rw [hIntBarX t Φ, hIntBarX (t + 1) Φ, hIntBarX t (fun x ↦ ‖gradient Φ x‖ ^ 2), hYErr] at hDesc
    have hQuad_nonpos : (η₀ / 2 - η₀ ^ 2 * L_Φ) *
        ∫ ω, ‖clientAverage (fedDROGradPhiCond (b_h := 1) (b_g := 1) f gradHStoch gStoch
          adjJacGStoch (fun _ ↦ η₀) (fun _ ↦ 1) I x₀ (globalInnerObj g x₀) hZ g t ω)‖ ^ 2
          ∂(fedDROHistMeasure 1 1 μD μD t) ≥ 0 := mul_nonneg hη_quad hCAvg_nn
    dsimp only [D_t, Φ, L_Φ, A_drift] at hDesc ⊢
    linarith
  have hTele : Φ (bX T) - Φ (bX 0) ≤
      -(η₀ / 2) * ∑ t ∈ Finset.range T, ‖gradient Φ (bX t)‖ ^ 2 +
      η₀ * A_drift * ∑ t ∈ Finset.range T, D_t t +
      (T : ℝ) * (2 * η₀ ^ 2 * L_Φ * σ ^ 2 / (K : ℝ) +
        2 * η₀ ^ 2 * L_Φ * B_f ^ 2 * σ ^ 2 / (K : ℝ)) := by
    have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.range T) ↦ hStep t
    have hdiff : ∀ m : ℕ, ∑ t ∈ Finset.range m, (Φ (bX (t + 1)) - Φ (bX t)) =
        Φ (bX m) - Φ (bX 0) := fun m ↦ by
      induction m with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hdiff T, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    simpa only [Nat.cast_one, mul_one] using hsum
  have hDrift := sum_drift_bound (b_h := 1) (b_g := 1) (η := fun _ ↦ η₀) (β := fun _ ↦ 1)
    (I := I) (x₀ := x₀) (y₀ := globalInnerObj g x₀) hSLip hVar hHet hK Nat.zero_lt_one
    Nat.zero_lt_one hI (fun _ ↦ rfl) hη_pos.le hη_drift T
  simp only [Nat.cast_one, div_one] at hDrift
  have hbX0 : bX 0 = x₀ := by
    dsimp only [bX, s₀]; rw [modifiedFedAvgIter_zero, barX_vanillaFedAvgInit hK]
  have hPhiLow : Φ_low ≤ Φ (bX T) := hBdd (bX T)
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hDriftMul := mul_le_mul_of_nonneg_left hDrift (by positivity : 0 ≤ η₀ * A_drift)
  have hCombined : (η₀ / 2) * ∑ t ∈ Finset.range T, ‖gradient Φ (bX t)‖ ^ 2 ≤
      (Φ x₀ - Φ_low) + η₀ * A_drift * (η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
        (5 * σ ^ 2 + 5 * B_f ^ 2 * σ ^ 2 + 15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2) * (T : ℝ)) +
      (T : ℝ) * (2 * η₀ ^ 2 * L_Φ * σ ^ 2 / (K : ℝ) +
        2 * η₀ ^ 2 * L_Φ * B_f ^ 2 * σ ^ 2 / (K : ℝ)) := by
    rw [hbX0] at hTele; linarith
  have hDiv := div_le_div_of_nonneg_right hCombined (by positivity : 0 ≤ (η₀ / 2) * (T : ℝ))
  rw [show ((η₀ / 2) * ∑ t ∈ Finset.range T, ‖gradient Φ (bX t)‖ ^ 2) / ((η₀ / 2) * (T : ℝ)) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖gradient Φ (bX t)‖ ^ 2 by
      field_simp [hη_pos.ne', hT_pos.ne'],
    show ((Φ x₀ - Φ_low) + η₀ * A_drift * (η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
          (5 * σ ^ 2 + 5 * B_f ^ 2 * σ ^ 2 + 15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2) * (T : ℝ)) +
        (T : ℝ) * (2 * η₀ ^ 2 * L_Φ * σ ^ 2 / (K : ℝ) +
          2 * η₀ ^ 2 * L_Φ * B_f ^ 2 * σ ^ 2 / (K : ℝ))) / ((η₀ / 2) * (T : ℝ)) =
      2 * (Φ x₀ - Φ_low) / (η₀ * (T : ℝ)) +
      2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 * A_drift * (15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2) +
      σ ^ 2 * (4 * η₀ * L_Φ * (1 + B_f ^ 2) / (K : ℝ) +
        2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 * A_drift * (5 + 5 * B_f ^ 2)) by
      field_simp [hη_pos.ne', hT_pos.ne', hK_pos.ne']; ring] at hDiv
  exact hDiv

/-- Finite-horizon stationarity bound for Modified FedAvg under constant step size
$0 < \eta_0 \le \min(1 / (2 L_\Phi), 1 / (3 I \sqrt{24 L_h^2 + 24 B_f^2 L_g^2}))$,
obtained by bridging to `fedDROIterates` ($\beta = 1$, $b_h = b_g = 1$) and combining
`descent_phi_repaired` with `sum_drift_bound`. -/
theorem modifiedFedAvg_stationarity_bound {K d d_g : ℕ} (hK : 0 < K)
    {I T : ℕ} (hI : 0 < I) (hT : 0 < T)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g Δ_h Δ_g Φ_low η₀ : ℝ}
    (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump (fun _ _ ↦ 0) g Δ_h Δ_g)
    (hBdd : ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (x₀ : EuclideanSpace ℝ (Fin d)) (hη_pos : 0 < η₀)
    (hη_le : η₀ ≤ min (1 / (2 * phiSmoothConst L_h B_f L_g B_g L_f))
      (1 / (3 * (I : ℝ) * Real.sqrt (24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2)))) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
        ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
          (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX)‖ ^ 2 ≤
      2 * (fedCompositeObj (fun _ _ ↦ 0) f g x₀ - Φ_low) / (η₀ * (T : ℝ)) +
      2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
        (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) *
        (15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2) := by
  let C_extra := 4 * η₀ * phiSmoothConst L_h B_f L_g B_g L_f * (1 + B_f ^ 2) / (K : ℝ) +
    2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 *
      (L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2) * (5 + 5 * B_f ^ 2)
  have hL_Φ_nn : 0 ≤ phiSmoothConst L_h B_f L_g B_g L_f :=
    (isLipschitzSmoothScalar_fedCompositeObj hK hLip).2.1.le
  have hC_nn : 0 ≤ C_extra := by dsimp only [C_extra]; positivity
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let σ := Real.sqrt (δ / (C_extra + 1))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = δ / (C_extra + 1) := Real.sq_sqrt (by positivity)
  have hbd := modifiedFedAvg_stationarity_bound_sigma hK hI hT hLip hHet hBdd x₀ hη_pos
    (hη_le.trans (min_le_left _ _)) (hη_le.trans (min_le_right _ _)) hσ_pos
  have hC_le : σ ^ 2 * C_extra ≤ δ := by
    rw [hσ_sq, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-! ## Section 4: Convergence of Modified FedAvg (Theorem 4.2 / Theorem E.1) -/

/-- Theorem 4.2 & Theorem E.1 (Modified FedAvg: Convergence for CO): under `LipAssump` and
`BoundedHeteroAssump` with $h = 0$ and $\Phi$ bounded below, for any $K > 0$, any local update
schedule $1 \le I \le C_I T^{1/4}$, and step size $\eta^t = \sqrt{K / T}$, the trajectory of
Modified FedAvg achieves arbitrarily small trajectory-averaged and minimum squared gradient norm
for all sufficiently large $T$. -/
theorem modifiedFedAvg_convergence {K d d_g : ℕ} (hK : 0 < K)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g Δ_h Δ_g : ℝ}
    (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump (fun _ _ ↦ 0) g Δ_h Δ_g)
    (hBdd : ∃ Φ_low : ℝ, ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (x₀ : EuclideanSpace ℝ (Fin d)) {C_I : ℝ} (hC_I : 0 < C_I) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 0 < T₀ ∧
      ∀ T ≥ T₀, ∀ I : ℕ, 1 ≤ I → (I : ℝ) ≤ C_I * (T : ℝ) ^ (1 / 4 : ℝ) →
        let η : ℕ → ℝ := fun _ ↦ Real.sqrt ((K : ℝ) / (T : ℝ))
        let s₀ := vanillaFedAvgInit x₀ (globalInnerObj g x₀)
        (∀ t, 0 < η t) ∧
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
            ((modifiedFedAvgIter f g I η s₀ t).barX)‖ ^ 2 ≤ ε ∧
        ∃ t < T,
          ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
            ((modifiedFedAvgIter f g I η s₀ t).barX)‖ ^ 2 ≤ ε := by
  intro ε hε
  rcases hBdd with ⟨Φ_low, hΦ_low⟩
  let Φ := fedCompositeObj (fun _ _ ↦ (0 : ℝ)) f g
  let L_Φ := phiSmoothConst L_h B_f L_g B_g L_f
  let M := 24 * L_h ^ 2 + 24 * B_f ^ 2 * L_g ^ 2
  let A_drift := L_h ^ 2 + 2 * B_f ^ 2 * L_g ^ 2 + 4 * B_g ^ 4 * L_f ^ 2
  let H_het := 15 * Δ_h ^ 2 + 15 * B_f ^ 2 * Δ_g ^ 2
  have hL_Φ_pos : 0 < L_Φ := (isLipschitzSmoothScalar_fedCompositeObj hK hLip).2.1
  have hLh_pos : 0 < L_h := (hLip.smooth_h ⟨0, hK⟩).2.1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hA_nn : 0 ≤ A_drift := by dsimp only [A_drift]; positivity
  have hH_nn : 0 ≤ H_het := by dsimp only [H_het]; positivity
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hPhi_diff_nn : 0 ≤ Φ x₀ - Φ_low := sub_nonneg.mpr (hΦ_low x₀)
  let R₁ := 4 * L_Φ ^ 2 * (K : ℝ)
  let R₂ := (9 * M * (K : ℝ)) ^ 2 * C_I ^ 4
  let R₃ := (4 * (Φ x₀ - Φ_low)) ^ 2 / (ε ^ 2 * (K : ℝ))
  let R₄ := (4 * (K : ℝ) * A_drift * H_het) ^ 2 * C_I ^ 4 / ε ^ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max R₁ R₂) (max R₃ R₄))
  refine ⟨max N 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1), fun T hT I hI hI_bd ↦ ?_⟩
  have hT_pos_nat : 0 < T := lt_of_lt_of_le (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)) hT
  have hI_pos_nat : 0 < I := lt_of_lt_of_le Nat.zero_lt_one hI
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos_nat
  have hI_pos : (0 : ℝ) < I := Nat.cast_pos.mpr hI_pos_nat
  have hT_gt : max (max R₁ R₂) (max R₃ R₄) < (T : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr ((le_max_left N 1).trans hT))
  have hR₁ : R₁ ≤ (T : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hT_gt.le
  have hR₂ : R₂ ≤ (T : ℝ) := ((le_max_right _ _).trans (le_max_left _ _)).trans hT_gt.le
  have hR₃ : R₃ ≤ (T : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hT_gt.le
  have hR₄ : R₄ ≤ (T : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hT_gt.le
  have hI_pow4 : (I : ℝ) ^ 4 ≤ C_I ^ 4 * (T : ℝ) := by
    have hdiv : (I : ℝ) / C_I ≤ (T : ℝ) ^ (1 / 4 : ℝ) := (div_le_iff₀' hC_I).mpr hI_bd
    have h1 : ((I : ℝ) / C_I) ^ 4 ≤ ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (div_nonneg hI_pos.le hC_I.le) hdiv 4
    have h2 : ((T : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = (T : ℝ) := by
      rw [← Real.rpow_natCast ((T : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul hT_pos.le]; norm_num
    rw [div_pow, h2, div_le_iff₀ (pow_pos hC_I 4)] at h1
    linarith
  let η₀ := Real.sqrt ((K : ℝ) / (T : ℝ))
  have hη₀_pos : 0 < η₀ := Real.sqrt_pos.mpr (div_pos hK_pos hT_pos)
  have hη₀_sq : η₀ ^ 2 = (K : ℝ) / (T : ℝ) := Real.sq_sqrt (div_nonneg hK_pos.le hT_pos.le)
  have hη_smooth : η₀ ≤ 1 / (2 * L_Φ) := by
    have hsq : η₀ ^ 2 ≤ (1 / (2 * L_Φ)) ^ 2 := by
      rw [hη₀_sq, one_div, inv_pow, ← one_div, div_le_div_iff₀ hT_pos (by positivity), one_mul]
      dsimp only [R₁] at hR₁; linarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
  have hη_drift : η₀ ≤ 1 / (3 * (I : ℝ) * Real.sqrt M) := by
    have h9 : 9 * M * (K : ℝ) * (I : ℝ) ^ 2 ≤ (T : ℝ) := by
      have hsq : (9 * M * (K : ℝ) * (I : ℝ) ^ 2) ^ 2 ≤ (T : ℝ) ^ 2 := by
        calc
          (9 * M * (K : ℝ) * (I : ℝ) ^ 2) ^ 2
            = (9 * M * (K : ℝ)) ^ 2 * (I : ℝ) ^ 4 := by ring
          _ ≤ (9 * M * (K : ℝ)) ^ 2 * (C_I ^ 4 * (T : ℝ)) :=
              mul_le_mul_of_nonneg_left hI_pow4 (sq_nonneg _)
          _ = R₂ * (T : ℝ) := by dsimp only [R₂]; ring
          _ ≤ (T : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_right hR₂ hT_pos.le
          _ = (T : ℝ) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by decide) hT_pos.le hsq
    have hsq : η₀ ^ 2 ≤ (1 / (3 * (I : ℝ) * Real.sqrt M)) ^ 2 := by
      have hden_pos : 0 < (3 * (I : ℝ) * Real.sqrt M) ^ 2 := by positivity
      rw [hη₀_sq, one_div, inv_pow, ← one_div, div_le_div_iff₀ hT_pos hden_pos, one_mul,
        mul_pow, mul_pow, Real.sq_sqrt hM_pos.le]
      linarith
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
  have hBd := modifiedFedAvg_stationarity_bound hK hI_pos_nat hT_pos_nat hLip hHet hΦ_low x₀
    hη₀_pos (le_min hη_smooth hη_drift)
  have hTerm1 : 2 * (Φ x₀ - Φ_low) / (η₀ * (T : ℝ)) ≤ ε / 2 := by
    have hsq : (4 * (Φ x₀ - Φ_low)) ^ 2 ≤ (ε * (η₀ * (T : ℝ))) ^ 2 := by
      have h1 : (4 * (Φ x₀ - Φ_low)) ^ 2 ≤ ε ^ 2 * (K : ℝ) * (T : ℝ) := by
        have h3 := (div_le_iff₀ (by positivity : 0 < ε ^ 2 * (K : ℝ))).mp hR₃
        linarith
      calc
        (4 * (Φ x₀ - Φ_low)) ^ 2 ≤ ε ^ 2 * (K : ℝ) * (T : ℝ) := h1
        _ = ε ^ 2 * (((K : ℝ) / (T : ℝ)) * (T : ℝ) ^ 2) := by field_simp [hT_pos.ne']
        _ = (ε * (η₀ * (T : ℝ))) ^ 2 := by rw [← hη₀_sq]; ring
    have h4 : 4 * (Φ x₀ - Φ_low) ≤ ε * (η₀ * (T : ℝ)) :=
      le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hTerm2 : 2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 * A_drift * H_het ≤ ε / 2 := by
    have hI_sub_le : ((I : ℝ) - 1) ^ 2 ≤ (I : ℝ) ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (Nat.one_le_cast.mpr hI)) (by linarith) 2
    have h4 : 4 * (K : ℝ) * A_drift * H_het * (I : ℝ) ^ 2 ≤ ε * (T : ℝ) := by
      have hsq : (4 * (K : ℝ) * A_drift * H_het * (I : ℝ) ^ 2) ^ 2 ≤ (ε * (T : ℝ)) ^ 2 := by
        have h4' : (4 * (K : ℝ) * A_drift * H_het) ^ 2 * C_I ^ 4 ≤ ε ^ 2 * (T : ℝ) := by
          have := (div_le_iff₀ (sq_pos_of_pos hε)).mp hR₄; linarith
        calc
          (4 * (K : ℝ) * A_drift * H_het * (I : ℝ) ^ 2) ^ 2
            = (4 * (K : ℝ) * A_drift * H_het) ^ 2 * (I : ℝ) ^ 4 := by ring
          _ ≤ (4 * (K : ℝ) * A_drift * H_het) ^ 2 * (C_I ^ 4 * (T : ℝ)) :=
              mul_le_mul_of_nonneg_left hI_pow4 (sq_nonneg _)
          _ = ((4 * (K : ℝ) * A_drift * H_het) ^ 2 * C_I ^ 4) * (T : ℝ) := by ring
          _ ≤ (ε ^ 2 * (T : ℝ)) * (T : ℝ) := mul_le_mul_of_nonneg_right h4' hT_pos.le
          _ = (ε * (T : ℝ)) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
    calc
      2 * η₀ ^ 2 * ((I : ℝ) - 1) ^ 2 * A_drift * H_het
        ≤ 2 * η₀ ^ 2 * (I : ℝ) ^ 2 * A_drift * H_het := by gcongr
      _ = (4 * (K : ℝ) * A_drift * H_het * (I : ℝ) ^ 2) / (2 * (T : ℝ)) := by
          rw [hη₀_sq]; ring
      _ ≤ (ε * (T : ℝ)) / (2 * (T : ℝ)) := div_le_div_of_nonneg_right h4 (by positivity)
      _ = ε / 2 := by field_simp [hT_pos.ne']
  have hAvg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
      ‖gradient Φ ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
        (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX)‖ ^ 2 ≤ ε :=
    hBd.trans (by linarith)
  refine ⟨fun _ ↦ hη₀_pos, hAvg, ?_⟩
  obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image (Finset.range T)
    (fun r ↦ ‖gradient Φ ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
      (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) r).barX)‖ ^ 2)
    (Finset.nonempty_range_iff.mpr hT_pos_nat.ne')
  have hsum_ge : (T : ℝ) * ‖gradient Φ ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
      (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX)‖ ^ 2 ≤
      ∑ r ∈ Finset.range T, ‖gradient Φ ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
        (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) r).barX)‖ ^ 2 := by
    have hs := Finset.sum_le_sum (s := Finset.range T) fun r hr ↦ hmin r hr
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hs
  have hle_eps : ‖gradient Φ ((modifiedFedAvgIter f g I (fun _ ↦ η₀)
      (vanillaFedAvgInit x₀ (globalInnerObj g x₀)) t).barX)‖ ^ 2 ≤ ε := by
    have hm := mul_le_mul_of_nonneg_left hAvg hT_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at hm
    exact (mul_le_mul_iff_right₀ hT_pos).mp (hsum_ge.trans hm)
  exact ⟨t, Finset.mem_range.mp ht, hle_eps⟩

/-- Convergence of Modified FedAvg for any fixed local update period $I \ge 1$ as $T \to \infty$
under constant step size $\eta^t = \sqrt{K / T}$. -/
theorem modifiedFedAvg_convergence_fixed_I {K d d_g : ℕ} (hK : 0 < K)
    {I : ℕ} (hI : 1 ≤ I)
    {f : EuclideanSpace ℝ (Fin d_g) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)}
    {L_f L_h L_g B_f B_g Δ_h Δ_g : ℝ}
    (hLip : LipAssump (fun _ _ ↦ 0) f g L_f L_h L_g B_f B_g)
    (hHet : BoundedHeteroAssump (fun _ _ ↦ 0) g Δ_h Δ_g)
    (hBdd : ∃ Φ_low : ℝ, ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) f g x)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt ((K : ℝ) / (T : ℝ))
      let s₀ := vanillaFedAvgInit x₀ (globalInnerObj g x₀)
      (∀ t, 0 < η t) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
          ((modifiedFedAvgIter f g I η s₀ t).barX)‖ ^ 2 ≤ ε ∧
      ∃ t < T,
        ‖gradient (fedCompositeObj (fun _ _ ↦ 0) f g)
          ((modifiedFedAvgIter f g I η s₀ t).barX)‖ ^ 2 ≤ ε := by
  intro ε hε
  have hI_pos : (0 : ℝ) < I := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hI)
  obtain ⟨T₀, _, hConv⟩ := modifiedFedAvg_convergence hK hLip hHet hBdd x₀ hI_pos ε hε
  refine ⟨max T₀ 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right T₀ 1), fun T hT ↦ ?_⟩
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.mpr ((le_max_right T₀ 1).trans hT)
  have hI_bd : (I : ℝ) ≤ (I : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) :=
    le_mul_of_one_le_right hI_pos.le (Real.one_le_rpow hT_ge1 (by norm_num))
  exact hConv T ((le_max_left T₀ 1).trans hT) I hI hI_bd

/-- Instantiation on the two-client counterexample `(counterexampleF, counterexampleG)` of
Appendix D: whereas Vanilla FedAvg fails to converge for all $I > 1$ and $0 < \eta < 1 / 22$
(`vanillaFedAvg_nonconvergence`), Modified FedAvg converges to arbitrary accuracy
$\varepsilon > 0$ from any initialization $x_0$ with step size $\eta^t = \sqrt{2 / T} < 1 / 22$.
-/
theorem modifiedFedAvg_converges_on_counterexample {I : ℕ} (hI : 1 ≤ I)
    (x₀ : EuclideanSpace ℝ (Fin 1)) (ε : ℝ) (hε : 0 < ε) :
    ∃ T₀ : ℕ, 0 < T₀ ∧ ∀ T ≥ T₀,
      let η : ℕ → ℝ := fun _ ↦ Real.sqrt ((2 : ℝ) / (T : ℝ))
      let s₀ := vanillaFedAvgInit x₀ (globalInnerObj counterexampleG x₀)
      (∀ t, 0 < η t ∧ η t < 1 / 22) ∧
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ‖gradient (fedCompositeObj (fun _ _ ↦ 0) counterexampleF counterexampleG)
          ((modifiedFedAvgIter counterexampleF counterexampleG I η s₀ t).barX)‖ ^ 2 ≤ ε ∧
      ∃ t < T,
        ‖gradient (fedCompositeObj (fun _ _ ↦ 0) counterexampleF counterexampleG)
          ((modifiedFedAvgIter counterexampleF counterexampleG I η s₀ t).barX)‖ ^ 2 ≤ ε := by
  have hBdd : ∃ Φ_low : ℝ,
      ∀ x, Φ_low ≤ fedCompositeObj (fun _ _ ↦ 0) counterexampleF counterexampleG x :=
    ⟨fedCompositeObj counterexampleH counterexampleF counterexampleG 0,
      fun x ↦ (fedCompositeObj_counterexample_min x).1⟩
  obtain ⟨T₀, _, hConv⟩ := modifiedFedAvg_convergence_fixed_I Nat.zero_lt_two hI
    lipAssump_counterexample boundedHeteroAssump_counterexample hBdd x₀ ε hε
  refine ⟨max T₀ 969, lt_of_lt_of_le (by decide : 0 < 969) (le_max_right T₀ 969), fun T hT ↦ ?_⟩
  obtain ⟨hη_pos, hAvg, hMin⟩ := hConv T ((le_max_left T₀ 969).trans hT)
  have hT_ge : (969 : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr ((le_max_right T₀ 969).trans hT)
  have hη_lt : ∀ _ : ℕ, Real.sqrt ((2 : ℝ) / (T : ℝ)) < 1 / 22 := fun _ ↦ by
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by linarith)]
    linarith
  exact ⟨fun t ↦ ⟨hη_pos t, hη_lt t⟩, hAvg, hMin⟩

end Papers.arxiv_2311_12652
