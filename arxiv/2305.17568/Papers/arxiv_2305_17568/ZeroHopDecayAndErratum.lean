module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donghao Ying, Yunkai Zhang, Yuhao Ding,
   Alec Koppel, Javad Lavaei, "Scalable Primal-Dual Actor-Critic Method for Safe Multi-Agent RL
   with General Utilities", arXiv:2305.17568 (v1), https://arxiv.org/abs/2305.17568. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_17568/README.md.
-/

public import Papers.arxiv_2305_17568.TruncatedPolicyGradient

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Analysis.SpecialFunctions.Sigmoid
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Hop Shadow-Q Spatial Correlation Decay and the $\kappa \ge 1$ Erratum Counterexample

Formalization of the unconditional $0$-hop shadow-Q spatial correlation decay theorem (via
finite maximal coupling and hybrid coordinate oscillation, yielding Lemma 3.5 for $\kappa = 0$)
and the explicit $3$-agent $\kappa = 1$ decoupled-transition counterexample refuting Lemma 3.5
for $\kappa \ge 1$ under Assumptions 3.1 and 3.2 alone, for
Donghao Ying, Yunkai Zhang, Yuhao Ding, Alec Koppel, and Javad Lavaei, *Scalable Primal-Dual
Actor-Critic Method for Safe Multi-Agent RL with General Utilities* (`arXiv:2305.17568v1`).

## Main declarations

* `Papers.arxiv_2305_17568.hasShadowQDecay_zero_localReward_of_transitionDecay`: unconditional
  $0$-hop spatial correlation decay for any bounded local reward under `HasTransitionDecay` and
  $0$-hop policies.
* `Papers.arxiv_2305_17568.hasShadowQDecay_zero_of_transitionDecay`: specialization to shadow
  Q-functions `HasShadowQDecay mdp 0 π j u qErr`.
* `Papers.arxiv_2305_17568.norm_truncatedPolicyGrad_sub_le_zero`: repaired $0$-hop Lemma 3.5
  policy-gradient truncation error bound without an external decay hypothesis.
* `Papers.arxiv_2305_17568.lemma_truncated_grad_kappa_one_erratum_counterexample`: explicit
  $3$-agent binary CMDP on `lineGraph 3` with decoupled transitions (`M_{ij} = 0` for `i ≠ j`)
  satisfying Assumptions 3.1 and 3.2 for $\kappa = 1$ while violating the claimed Lemma 3.5
  bound at $\theta = 0$.

## Source correspondence

Corresponds to `arXiv:2305.17568v1`:
- Section 3.2 and Appendix B.2
  (`app/appendix2.tex` lines 291-301): the $\kappa = 0$ case holds unconditionally under
  Assumptions 3.1 and 3.2.

## Formalization Notes

- In `file/3_algorithm.tex` and `app/appendix2.tex` (lines
  291-301), Lemma 3.5 claims that Assumptions 3.1 and 3.2 alone imply exponential decay of
  shadow Q-functions and the truncation bound for all $\kappa \ge 0$.
  `lemma_truncated_grad_kappa_one_erratum_counterexample` refutes this claim for $\kappa = 1$
  on `lineGraph 3` with decoupled transitions ($M_{ij} = 0$ for $i \ne j$).
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2305_17568

section ZeroHopDecay

private def pmfCoupling {X : Type*} [Fintype X] [DecidableEq X] (p q : PMF X) : X × X → ℝ :=
  fun xy ↦
    let d : ℝ := 1 - ∑ x : X, min (p x).toReal (q x).toReal
    let px : ℝ := (p xy.1).toReal - min (p xy.1).toReal (q xy.1).toReal
    let qy : ℝ := (q xy.2).toReal - min (p xy.2).toReal (q xy.2).toReal
    (if xy.1 = xy.2 then min (p xy.1).toReal (q xy.1).toReal else 0) +
      if d = 0 then 0 else px * qy / d

private theorem pmfCoupling_nonneg {X : Type*} [Fintype X] [DecidableEq X]
    (p q : PMF X) (xy : X × X) : 0 ≤ pmfCoupling p q xy := by
  dsimp only [pmfCoupling]
  have hd : 0 ≤ 1 - ∑ x : X, min (p x).toReal (q x).toReal := by
    rw [← PMF.sum_toReal_eq_one p, ← Finset.sum_sub_distrib]
    exact Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (min_le_left _ _)
  have hpx : 0 ≤ (p xy.1).toReal - min (p xy.1).toReal (q xy.1).toReal :=
    sub_nonneg.mpr (min_le_left _ _)
  have hqy : 0 ≤ (q xy.2).toReal - min (p xy.2).toReal (q xy.2).toReal :=
    sub_nonneg.mpr (min_le_right _ _)
  refine add_nonneg ?_ ?_ <;> split_ifs <;> positivity

private theorem sum_pmfCoupling_snd {X : Type*} [Fintype X] [DecidableEq X]
    (p q : PMF X) (x : X) :
    ∑ y : X, pmfCoupling p q (x, y) = (p x).toReal := by
  dsimp only [pmfCoupling]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ x,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ x) h]
  set d : ℝ := 1 - ∑ x' : X, min (p x').toReal (q x').toReal
  have hpx_sum : ∑ x' : X, ((p x').toReal - min (p x').toReal (q x').toReal) = d := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  have hqy_sum : ∑ y : X, ((q y).toReal - min (p y).toReal (q y).toReal) = d := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  by_cases hd : d = 0
  · have hzero : (p x).toReal - min (p x).toReal (q x).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        sub_nonneg.mpr (min_le_left _ _)).mp (hpx_sum.trans hd) x (Finset.mem_univ x)
    simp only [hd, ↓reduceIte, Finset.sum_const_zero, add_zero]
    linarith
  · simp only [hd, ↓reduceIte, ← Finset.sum_div, ← Finset.mul_sum, hqy_sum,
      mul_div_cancel_right₀ _ hd]
    ring

private theorem sum_pmfCoupling_fst {X : Type*} [Fintype X] [DecidableEq X]
    (p q : PMF X) (y : X) :
    ∑ x : X, pmfCoupling p q (x, y) = (q y).toReal := by
  dsimp only [pmfCoupling]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ y,
    ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ y) h]
  set d : ℝ := 1 - ∑ x' : X, min (p x').toReal (q x').toReal
  have hpx_sum : ∑ x' : X, ((p x').toReal - min (p x').toReal (q x').toReal) = d := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  have hqy_sum : ∑ x' : X, ((q x').toReal - min (p x').toReal (q x').toReal) = d := by
    rw [Finset.sum_sub_distrib, PMF.sum_toReal_eq_one]
  by_cases hd : d = 0
  · have hzero : (q y).toReal - min (p y).toReal (q y).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x' _ ↦
        sub_nonneg.mpr (min_le_right _ _)).mp (hqy_sum.trans hd) y (Finset.mem_univ y)
    simp only [hd, ↓reduceIte, Finset.sum_const_zero, add_zero]
    linarith
  · simp only [hd, ↓reduceIte, ← Finset.sum_div, ← Finset.sum_mul, hpx_sum, mul_comm d,
      mul_div_cancel_right₀ _ hd]
    ring

private theorem sum_offDiag_pmfCoupling_le {X : Type*} [Fintype X] [DecidableEq X]
    (p q : PMF X) :
    ∑ xy : X × X, (if xy.1 = xy.2 then 0 else pmfCoupling p q xy) ≤
      (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
  have hall : ∑ xy : X × X, pmfCoupling p q xy = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [sum_pmfCoupling_snd, PMF.sum_toReal_eq_one]
  have hsplit : ∑ xy : X × X, pmfCoupling p q xy =
      (∑ xy : X × X, if xy.1 = xy.2 then pmfCoupling p q xy else 0) +
        ∑ xy : X × X, if xy.1 = xy.2 then 0 else pmfCoupling p q xy := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun xy _ ↦ by split_ifs <;> ring
  have hdiag : (∑ xy : X × X, if xy.1 = xy.2 then pmfCoupling p q xy else 0) =
      ∑ x : X, pmfCoupling p q (x, x) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_ite_eq Finset.univ x, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ x) h]
  have hmin : ∑ x : X, min (p x).toReal (q x).toReal ≤ ∑ x : X, pmfCoupling p q (x, x) := by
    refine Finset.sum_le_sum fun x _ ↦ ?_
    dsimp only [pmfCoupling]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine le_add_of_nonneg_right ?_
    have hd : 0 ≤ 1 - ∑ x' : X, min (p x').toReal (q x').toReal := by
      rw [← PMF.sum_toReal_eq_one p, ← Finset.sum_sub_distrib]
      exact Finset.sum_nonneg fun _ _ ↦ sub_nonneg.mpr (min_le_left _ _)
    have hpx : 0 ≤ (p x).toReal - min (p x).toReal (q x).toReal :=
      sub_nonneg.mpr (min_le_left _ _)
    have hqx : 0 ≤ (q x).toReal - min (p x).toReal (q x).toReal :=
      sub_nonneg.mpr (min_le_right _ _)
    split_ifs <;> positivity
  have hmin_eq : ∑ x : X, min (p x).toReal (q x).toReal =
      1 - (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
    have hpt : ∀ x : X, min (p x).toReal (q x).toReal =
        ((p x).toReal + (q x).toReal - |(p x).toReal - (q x).toReal|) / 2 := fun x ↦ by
      rcases le_total (p x).toReal (q x).toReal with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    simp_rw [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      PMF.sum_toReal_eq_one]
    ring
  linarith

private def stateActionCoupling {X B : Type*} [Fintype X] [DecidableEq X] [DecidableEq B]
    (p q : PMF X) (π₀ : X → PMF B) : (X × B) × (X × B) → ℝ :=
  fun pp' ↦
    if pp'.1.1 = pp'.2.1 then
      if pp'.1.2 = pp'.2.2 then pmfCoupling p q (pp'.1.1, pp'.1.1) * (π₀ pp'.1.1 pp'.1.2).toReal
      else 0
    else
      pmfCoupling p q (pp'.1.1, pp'.2.1) * (π₀ pp'.1.1 pp'.1.2).toReal *
        (π₀ pp'.2.1 pp'.2.2).toReal

private theorem stateActionCoupling_nonneg {X B : Type*} [Fintype X] [DecidableEq X]
    [DecidableEq B] (p q : PMF X) (π₀ : X → PMF B)
    (pp' : (X × B) × (X × B)) : 0 ≤ stateActionCoupling p q π₀ pp' := by
  dsimp only [stateActionCoupling]
  split_ifs
  · exact mul_nonneg (pmfCoupling_nonneg p q _) ENNReal.toReal_nonneg
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (pmfCoupling_nonneg p q _) ENNReal.toReal_nonneg)
      ENNReal.toReal_nonneg

private theorem sum_stateActionCoupling_snd {X B : Type*} [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq B] (p q : PMF X) (π₀ : X → PMF B) (xb : X × B) :
    ∑ xb' : X × B, stateActionCoupling p q π₀ (xb, xb') =
      (p xb.1).toReal * (π₀ xb.1 xb.2).toReal := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x' : X, (∑ b' : B, stateActionCoupling p q π₀ (xb, (x', b'))) =
      pmfCoupling p q (xb.1, x') * (π₀ xb.1 xb.2).toReal := fun x' ↦ by
    dsimp only [stateActionCoupling]
    by_cases hx : xb.1 = x'
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_ite_eq Finset.univ xb.2,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ xb.2) h]
    · simp only [hx, ↓reduceIte, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, sum_pmfCoupling_snd]

private theorem sum_stateActionCoupling_fst {X B : Type*} [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq B] (p q : PMF X) (π₀ : X → PMF B) (xb' : X × B) :
    ∑ xb : X × B, stateActionCoupling p q π₀ (xb, xb') =
      (q xb'.1).toReal * (π₀ xb'.1 xb'.2).toReal := by
  rw [Fintype.sum_prod_type]
  have hinner : ∀ x : X, (∑ b : B, stateActionCoupling p q π₀ ((x, b), xb')) =
      pmfCoupling p q (x, xb'.1) * (π₀ xb'.1 xb'.2).toReal := fun x ↦ by
    dsimp only [stateActionCoupling]
    by_cases hx : x = xb'.1
    · subst hx
      simp only [↓reduceIte]
      rw [Finset.sum_ite_eq' Finset.univ xb'.2,
        ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ xb'.2) h]
    · simp only [hx, ↓reduceIte]
      have hmul : ∀ b : B,
          pmfCoupling p q (x, xb'.1) * (π₀ x b).toReal * (π₀ xb'.1 xb'.2).toReal =
            (pmfCoupling p q (x, xb'.1) * (π₀ xb'.1 xb'.2).toReal) * (π₀ x b).toReal :=
        fun b ↦ by ring
      simp_rw [hmul, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [hinner, ← Finset.sum_mul, sum_pmfCoupling_fst]

private theorem sum_stateActionCoupling_all {X B : Type*} [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq B] (p q : PMF X) (π₀ : X → PMF B) :
    ∑ pp' : (X × B) × (X × B), stateActionCoupling p q π₀ pp' = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [sum_stateActionCoupling_snd]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

private theorem sum_offDiag_stateActionCoupling_le {X B : Type*} [Fintype X] [Fintype B]
    [DecidableEq X] [DecidableEq B] (p q : PMF X) (π₀ : X → PMF B) :
    ∑ pp' : (X × B) × (X × B),
        (if pp'.1 = pp'.2 then 0 else stateActionCoupling p q π₀ pp') ≤
      (1 / 2 : ℝ) * ∑ x : X, |(p x).toReal - (q x).toReal| := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  have hswap : ∀ x : X,
      (∑ b : B, ∑ x' : X, ∑ b' : B,
          if (x, b) = (x', b') then 0 else stateActionCoupling p q π₀ ((x, b), (x', b'))) =
        ∑ x' : X, ∑ b : B, ∑ b' : B,
          if (x, b) = (x', b') then 0 else stateActionCoupling p q π₀ ((x, b), (x', b')) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  have hinner : ∀ x x' : X,
      (∑ b : B, ∑ b' : B,
          if (x, b) = (x', b') then 0 else stateActionCoupling p q π₀ ((x, b), (x', b'))) =
        if x = x' then 0 else pmfCoupling p q (x, x') := fun x x' ↦ by
    dsimp only [stateActionCoupling]
    by_cases hx : x = x'
    · subst hx
      simp only [↓reduceIte]
      refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
      by_cases hb : b = b' <;> simp [hb]
    · simp only [hx, ↓reduceIte, Prod.mk.injEq, false_and]
      have hsub : ∀ b : B, (∑ b' : B, pmfCoupling p q (x, x') * (π₀ x b).toReal *
            (π₀ x' b').toReal) = pmfCoupling p q (x, x') * (π₀ x b).toReal := fun b ↦ by
        simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
      simp_rw [hsub, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]
  simp_rw [hinner]
  rw [← Fintype.sum_prod_type
    (f := fun xy : X × X ↦ if xy.1 = xy.2 then 0 else pmfCoupling p q xy)]
  exact sum_offDiag_pmfCoupling_le p q

private theorem isKHopPolicy_zero_eq_update {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] {mdp : MultiAgentCMDP n S A}
    {π : FactorizedPolicy S A} (hkhop : IsKHopPolicy mdp 0 π) (m : Fin n)
    (s₀ s : GlobalState S) :
    π m s = π m (Function.update s₀ m (s m)) := by
  rw [isKHopPolicy_def] at hkhop
  refine hkhop m s (Function.update s₀ m (s m)) ?_
  ext ⟨k, hk⟩
  have hkm : k = m := by
    rw [kHopNeighbors_zero, Finset.mem_singleton] at hk
    exact hk
  subst hkm
  simp only [projState_apply, Function.update_self]

private def saPairEquiv {n : ℕ} {S A : Fin n → Type*} :
    ((GlobalState S × GlobalAction A) × (GlobalState S × GlobalAction A)) ≃
      (∀ m : Fin n, (S m × A m) × (S m × A m)) where
  toFun p m := ((p.1.1 m, p.1.2 m), (p.2.1 m, p.2.2 m))
  invFun f :=
    ((fun m ↦ (f m).1.1, fun m ↦ (f m).1.2), (fun m ↦ (f m).2.1, fun m ↦ (f m).2.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def saVecEquiv {n : ℕ} {S A : Fin n → Type*} :
    (GlobalState S × GlobalAction A) ≃ (∀ m : Fin n, S m × A m) where
  toFun p m := (p.1 m, p.2 m)
  invFun f := (fun m ↦ (f m).1, fun m ↦ (f m).2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem prod_stateActionCoupling_sum_snd {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    (mdp : MultiAgentCMDP n S A) {π : FactorizedPolicy S A} (hkhop : IsKHopPolicy mdp 0 π)
    (s₀ s s' : GlobalState S) (a a' : GlobalAction A) (sa₁ : GlobalState S × GlobalAction A) :
    ∑ sa₁' : GlobalState S × GlobalAction A,
        (∏ m : Fin n, stateActionCoupling (mdp.localTransition m s a)
          (mdp.localTransition m s' a') (fun x ↦ π m (Function.update s₀ m x))
          ((sa₁.1 m, sa₁.2 m), (sa₁'.1 m, sa₁'.2 m))) =
      (mdp.globalTransition s a sa₁.1).toReal * (globalPolicy π sa₁.1 sa₁.2).toReal := by
  let w : ∀ m : Fin n, (S m × A m) × (S m × A m) → ℝ := fun m ↦
    stateActionCoupling (mdp.localTransition m s a) (mdp.localTransition m s' a')
      (fun x ↦ π m (Function.update s₀ m x))
  change (∑ sa₁' : GlobalState S × GlobalAction A,
    ∏ m : Fin n, w m ((sa₁.1 m, sa₁.2 m), saVecEquiv sa₁' m)) = _
  rw [Fintype.sum_equiv saVecEquiv _
    (fun f : ∀ m : Fin n, S m × A m ↦ ∏ m : Fin n, w m ((sa₁.1 m, sa₁.2 m), f m))
    (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun m : Fin n ↦ fun xm : S m × A m ↦ w m ((sa₁.1 m, sa₁.2 m), xm))]
  have hterm : ∀ m : Fin n, (∑ xm : S m × A m, w m ((sa₁.1 m, sa₁.2 m), xm)) =
      (mdp.localTransition m s a (sa₁.1 m)).toReal * (π m sa₁.1 (sa₁.2 m)).toReal := fun m ↦ by
    rw [sum_stateActionCoupling_snd, isKHopPolicy_zero_eq_update hkhop m s₀ sa₁.1]
  simp_rw [hterm, Finset.prod_mul_distrib, MultiAgentCMDP.globalTransition_apply,
    globalPolicy_apply, ENNReal.toReal_prod]

private theorem prod_stateActionCoupling_sum_fst {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    (mdp : MultiAgentCMDP n S A) {π : FactorizedPolicy S A} (hkhop : IsKHopPolicy mdp 0 π)
    (s₀ s s' : GlobalState S) (a a' : GlobalAction A) (sa₁' : GlobalState S × GlobalAction A) :
    ∑ sa₁ : GlobalState S × GlobalAction A,
        (∏ m : Fin n, stateActionCoupling (mdp.localTransition m s a)
          (mdp.localTransition m s' a') (fun x ↦ π m (Function.update s₀ m x))
          ((sa₁.1 m, sa₁.2 m), (sa₁'.1 m, sa₁'.2 m))) =
      (mdp.globalTransition s' a' sa₁'.1).toReal * (globalPolicy π sa₁'.1 sa₁'.2).toReal := by
  let w : ∀ m : Fin n, (S m × A m) × (S m × A m) → ℝ := fun m ↦
    stateActionCoupling (mdp.localTransition m s a) (mdp.localTransition m s' a')
      (fun x ↦ π m (Function.update s₀ m x))
  change (∑ sa₁ : GlobalState S × GlobalAction A,
    ∏ m : Fin n, w m (saVecEquiv sa₁ m, (sa₁'.1 m, sa₁'.2 m))) = _
  rw [Fintype.sum_equiv saVecEquiv _
    (fun f : ∀ m : Fin n, S m × A m ↦ ∏ m : Fin n, w m (f m, (sa₁'.1 m, sa₁'.2 m)))
    (fun _ ↦ rfl),
    ← Fintype.prod_sum (fun m : Fin n ↦ fun xm : S m × A m ↦ w m (xm, (sa₁'.1 m, sa₁'.2 m)))]
  have hterm : ∀ m : Fin n, (∑ xm : S m × A m, w m (xm, (sa₁'.1 m, sa₁'.2 m))) =
      (mdp.localTransition m s' a' (sa₁'.1 m)).toReal * (π m sa₁'.1 (sa₁'.2 m)).toReal :=
    fun m ↦ by
      rw [sum_stateActionCoupling_fst, isKHopPolicy_zero_eq_update hkhop m s₀ sa₁'.1]
  simp_rw [hterm, Finset.prod_mul_distrib, MultiAgentCMDP.globalTransition_apply,
    globalPolicy_apply, ENNReal.toReal_prod]

private theorem prod_stateActionCoupling_coord_le {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    (mdp : MultiAgentCMDP n S A) (π : FactorizedPolicy S A) (s₀ s s' : GlobalState S)
    (a a' : GlobalAction A) (m : Fin n) {c : ℝ} (hc : 0 ≤ c) :
    ∑ sa₁ : GlobalState S × GlobalAction A, ∑ sa₁' : GlobalState S × GlobalAction A,
        (∏ k : Fin n, stateActionCoupling (mdp.localTransition k s a)
          (mdp.localTransition k s' a') (fun x ↦ π k (Function.update s₀ k x))
          ((sa₁.1 k, sa₁.2 k), (sa₁'.1 k, sa₁'.2 k))) *
          (if sa₁.1 m = sa₁'.1 m ∧ sa₁.2 m = sa₁'.2 m then 0 else c) ≤
      ((1 / 2 : ℝ) * ∑ x : S m, |(mdp.localTransition m s a x).toReal -
        (mdp.localTransition m s' a' x).toReal|) * c := by
  let w : ∀ k : Fin n, (S k × A k) × (S k × A k) → ℝ := fun k ↦
    stateActionCoupling (mdp.localTransition k s a) (mdp.localTransition k s' a')
      (fun x ↦ π k (Function.update s₀ k x))
  let g : ∀ k : Fin n, (S k × A k) × (S k × A k) → ℝ := fun k pp' ↦
    if k = m then (if pp'.1 = pp'.2 then 0 else w k pp' * c) else w k pp'
  have hrew : ∀ p : (GlobalState S × GlobalAction A) × (GlobalState S × GlobalAction A),
      (∏ k : Fin n, w k ((p.1.1 k, p.1.2 k), (p.2.1 k, p.2.2 k))) *
          (if p.1.1 m = p.2.1 m ∧ p.1.2 m = p.2.2 m then 0 else c) =
        ∏ k : Fin n, g k (saPairEquiv p k) := fun p ↦ by
    rw [← Finset.mul_prod_erase Finset.univ
        (fun k ↦ w k ((p.1.1 k, p.1.2 k), (p.2.1 k, p.2.2 k))) (Finset.mem_univ m),
      ← Finset.mul_prod_erase Finset.univ (fun k ↦ g k (saPairEquiv p k)) (Finset.mem_univ m)]
    have hrest :
        (∏ k ∈ Finset.univ.erase m, w k ((p.1.1 k, p.1.2 k), (p.2.1 k, p.2.2 k))) =
          ∏ k ∈ Finset.univ.erase m, g k (saPairEquiv p k) := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
      simp only [g, hkm, ↓reduceIte, saPairEquiv, Equiv.coe_fn_mk]
    rw [hrest]
    by_cases hm : p.1.1 m = p.2.1 m ∧ p.1.2 m = p.2.2 m
    · have hpm : (p.1.1 m, p.1.2 m) = (p.2.1 m, p.2.2 m) := Prod.ext hm.1 hm.2
      simp [g, hm, saPairEquiv]
    · have hpm : (p.1.1 m, p.1.2 m) ≠ (p.2.1 m, p.2.2 m) := fun h ↦
        hm ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
      simp only [g, ↓reduceIte, saPairEquiv, Equiv.coe_fn_mk, hpm, hm]
      ring
  rw [← Fintype.sum_prod_type (f := fun p : (GlobalState S × GlobalAction A) ×
      (GlobalState S × GlobalAction A) ↦
    (∏ k : Fin n, w k ((p.1.1 k, p.1.2 k), (p.2.1 k, p.2.2 k))) *
      (if p.1.1 m = p.2.1 m ∧ p.1.2 m = p.2.2 m then 0 else c))]
  simp_rw [hrew]
  rw [Fintype.sum_equiv saPairEquiv _ (fun q ↦ ∏ k : Fin n, g k (q k)) (fun _ ↦ rfl),
    ← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun k ↦ ∑ pp' : (S k × A k) × (S k × A k), g k pp')
      (Finset.mem_univ m)]
  have hprod_one :
      ∏ k ∈ Finset.univ.erase m, (∑ pp' : (S k × A k) × (S k × A k), g k pp') = 1 := by
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hkm : k ≠ m := (Finset.mem_erase.mp hk).1
    simp_rw [show ∀ pp', g k pp' = w k pp' from
      fun pp' ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hkm]
    exact sum_stateActionCoupling_all _ _ _
  rw [hprod_one, mul_one]
  have hm_eq : (∑ pp' : (S m × A m) × (S m × A m), g m pp') =
      (∑ pp' : (S m × A m) × (S m × A m), if pp'.1 = pp'.2 then 0 else w m pp') * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun pp' _ ↦ ?_
    simp only [g, ↓reduceIte]
    split_ifs <;> ring
  rw [hm_eq]
  exact mul_le_mul_of_nonneg_right (sum_offDiag_stateActionCoupling_le _ _ _) hc

private def coordOsc {n : ℕ} {S A : Fin n → Type*}
    (Q : GlobalState S → GlobalAction A → ℝ) (l : Fin n) : ℝ :=
  sSup { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
    (∀ k, k ≠ l → s k = s' k) ∧ (∀ k, k ≠ l → a k = a' k) ∧ v = |Q s a - Q s' a'| }

private theorem bddAbove_coordOsc {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : GlobalState S → GlobalAction A → ℝ) (l : Fin n) :
    BddAbove { v : ℝ | ∃ (s s' : GlobalState S) (a a' : GlobalAction A),
      (∀ k, k ≠ l → s k = s' k) ∧ (∀ k, k ≠ l → a k = a' k) ∧ v = |Q s a - Q s' a'| } := by
  classical
  have : Fintype (GlobalState S) := Fintype.ofFinite _
  have : Fintype (GlobalAction A) := Fintype.ofFinite _
  let sAll : Finset ℝ := Finset.univ.image
    (fun p : (GlobalState S × GlobalAction A) × (GlobalState S × GlobalAction A) ↦
      |Q p.1.1 p.1.2 - Q p.2.1 p.2.2|)
  refine sAll.bddAbove.mono ?_
  rintro _ ⟨s, s', a, a', _, _, rfl⟩
  exact Finset.mem_image.mpr ⟨((s, a), (s', a')), Finset.mem_univ _, rfl⟩

private theorem coordOsc_nonneg {n : ℕ} {S A : Fin n → Type*}
    (Q : GlobalState S → GlobalAction A → ℝ) (l : Fin n) :
    0 ≤ coordOsc Q l := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨_, _, _, _, _, _, rfl⟩
  exact abs_nonneg _

private theorem abs_sub_le_coordOsc_of_agree_except {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)]
    (Q : GlobalState S → GlobalAction A → ℝ) (l : Fin n) {s s' : GlobalState S}
    {a a' : GlobalAction A} (hs : ∀ k, k ≠ l → s k = s' k) (ha : ∀ k, k ≠ l → a k = a' k) :
    |Q s a - Q s' a'| ≤ coordOsc Q l :=
  le_csSup (bddAbove_coordOsc Q l) ⟨s, s', a, a', hs, ha, rfl⟩

private theorem abs_sub_le_sum_coordOsc {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Finite (S i)] [∀ i, Finite (A i)] [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (A i)]
    (Q : GlobalState S → GlobalAction A → ℝ) (s₁ s₂ : GlobalState S) (a₁ a₂ : GlobalAction A) :
    |Q s₁ a₁ - Q s₂ a₂| ≤
      ∑ m : Fin n, if s₁ m = s₂ m ∧ a₁ m = a₂ m then 0 else coordOsc Q m := by
  let hs : ℕ → GlobalState S := fun k i ↦ if (i : ℕ) < k then s₁ i else s₂ i
  let ha : ℕ → GlobalAction A := fun k i ↦ if (i : ℕ) < k then a₁ i else a₂ i
  have hs0 : hs 0 = s₂ := by ext i; simp [hs]
  have ha0 : ha 0 = a₂ := by ext i; simp [ha]
  have hsn : hs n = s₁ := by ext i; simp [hs, i.isLt]
  have han : ha n = a₁ := by ext i; simp [ha, i.isLt]
  have htel : Q s₁ a₁ - Q s₂ a₂ =
      ∑ k ∈ Finset.range n, (Q (hs (k + 1)) (ha (k + 1)) - Q (hs k) (ha k)) := by
    rw [Finset.sum_range_sub (fun k ↦ Q (hs k) (ha k)) n, hsn, han, hs0, ha0]
  have hrhs : (∑ m : Fin n, if s₁ m = s₂ m ∧ a₁ m = a₂ m then 0 else coordOsc Q m) =
      ∑ k ∈ Finset.range n, if hk : k < n then
        (if s₁ ⟨k, hk⟩ = s₂ ⟨k, hk⟩ ∧ a₁ ⟨k, hk⟩ = a₂ ⟨k, hk⟩ then 0 else coordOsc Q ⟨k, hk⟩)
      else 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp [m.isLt]
  rw [htel, hrhs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
  have hk_lt : k < n := Finset.mem_range.mp hk
  let m : Fin n := ⟨k, hk_lt⟩
  have hdite : (if hk' : k < n then
      (if s₁ ⟨k, hk'⟩ = s₂ ⟨k, hk'⟩ ∧ a₁ ⟨k, hk'⟩ = a₂ ⟨k, hk'⟩ then 0 else coordOsc Q ⟨k, hk'⟩)
      else 0) =
      if s₁ m = s₂ m ∧ a₁ m = a₂ m then 0 else coordOsc Q m := by
    split_ifs <;> rfl
  rw [hdite]
  have hagree_s : ∀ i : Fin n, i ≠ m → hs (k + 1) i = hs k i := fun i him ↦ by
    have hik : (i : ℕ) ≠ k := fun h ↦ him (Fin.ext h)
    have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
    simp only [hs, hiff]
  have hagree_a : ∀ i : Fin n, i ≠ m → ha (k + 1) i = ha k i := fun i him ↦ by
    have hik : (i : ℕ) ≠ k := fun h ↦ him (Fin.ext h)
    have hiff : (i : ℕ) < k + 1 ↔ (i : ℕ) < k := by omega
    simp only [ha, hiff]
  split_ifs with hsame
  · have hseq : hs (k + 1) = hs k := by
      ext i
      by_cases him : i = m
      · subst him; simp [hs, m, hsame.1]
      · exact hagree_s i him
    have haeq : ha (k + 1) = ha k := by
      ext i
      by_cases him : i = m
      · subst him; simp [ha, m, hsame.2]
      · exact hagree_a i him
    rw [hseq, haeq, sub_self, abs_zero]
  · exact abs_sub_le_coordOsc_of_agree_except Q m hagree_s hagree_a

/-- Unconditional $0$-hop spatial correlation decay for any bounded local reward under
`HasTransitionDecay` and $0$-hop policies: if $(s, a)$ and $(s', a')$ agree at agent $j$,
then $|Q^\pi(\tilde{r}_j; s, a) - Q^\pi(\tilde{r}_j; s', a')| \le
\frac{2 \gamma \chi M_r}{2 - \gamma \chi}$. -/
theorem hasShadowQDecay_zero_localReward_of_transitionDecay {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    {ω χ : ℝ} (hdec : HasTransitionDecay mdp ω χ) (π : FactorizedPolicy S A)
    (hkhop : IsKHopPolicy mdp 0 π) (j : Fin n) (r : S j × A j → ℝ) {M_r : ℝ}
    (hr : ∀ p, |r p| ≤ M_r) (s s' : GlobalState S) (a a' : GlobalAction A)
    (hs : projState (kHopNeighbors mdp.graph 0 j) s =
      projState (kHopNeighbors mdp.graph 0 j) s')
    (ha : projAction (kHopNeighbors mdp.graph 0 j) a =
      projAction (kHopNeighbors mdp.graph 0 j) a') :
    |localRewardQValue mdp π j r s a - localRewardQValue mdp π j r s' a'| ≤
      2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ) := by
  classical
  rw [hasTransitionDecay_def] at hdec
  rcases hdec with ⟨_, hχ₀, hγ_chi, _, _⟩
  have hdec' : HasTransitionDecay mdp ω χ := by
    rw [hasTransitionDecay_def]; exact ⟨‹_›, hχ₀, hγ_chi, ‹_›, ‹_›⟩
  let Q : GlobalState S → GlobalAction A → ℝ := localRewardQValue mdp π j r
  let δ : Fin n → ℝ := coordOsc Q
  obtain ⟨s₀, _⟩ := mdp.initDist.support_nonempty
  have hstep_le : ∀ l : Fin n,
      δ l ≤ (if l = j then 2 * M_r else 0) +
        (mdp.discount / 2) * ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m := fun l ↦ by
    refine csSup_le ⟨0, s, s, a, a, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩ ?_
    rintro _ ⟨u, u', b, b', hu, hb, rfl⟩
    have hbell : ∀ x y, Q x y = r (x j, y j) + mdp.discount *
        ∑ x₁ : GlobalState S, ∑ y₁ : GlobalAction A,
          (mdp.globalTransition x y x₁).toReal * (globalPolicy π x₁ y₁).toReal * Q x₁ y₁ :=
      fun x y ↦ by
        simp only [Q, localRewardQValue_def]
        simpa only [liftLocalReward_apply] using
          ProbabilityTheory.randPolicyQValue_bellman_eq mdp.globalTransition
            (liftLocalReward j r) mdp.discount_nonneg mdp.discount_lt_one (globalPolicy π) x y
    let W : GlobalState S × GlobalAction A → GlobalState S × GlobalAction A → ℝ :=
      fun xy₁ xy₁' ↦ ∏ m : Fin n, stateActionCoupling (mdp.localTransition m u b)
        (mdp.localTransition m u' b') (fun x ↦ π m (Function.update s₀ m x))
        ((xy₁.1 m, xy₁.2 m), (xy₁'.1 m, xy₁'.2 m))
    have hW_nonneg : ∀ xy₁ xy₁', 0 ≤ W xy₁ xy₁' := fun xy₁ xy₁' ↦
      Finset.prod_nonneg fun m _ ↦ stateActionCoupling_nonneg _ _ _ _
    have hsum_diff :
        (∑ x₁ : GlobalState S, ∑ y₁ : GlobalAction A,
            (mdp.globalTransition u b x₁).toReal * (globalPolicy π x₁ y₁).toReal * Q x₁ y₁) -
          (∑ x₁' : GlobalState S, ∑ y₁' : GlobalAction A,
            (mdp.globalTransition u' b' x₁').toReal * (globalPolicy π x₁' y₁').toReal *
              Q x₁' y₁') =
        ∑ xy₁ : GlobalState S × GlobalAction A, ∑ xy₁' : GlobalState S × GlobalAction A,
          W xy₁ xy₁' * (Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2) := by
      have hl : (∑ x₁ : GlobalState S, ∑ y₁ : GlobalAction A,
            (mdp.globalTransition u b x₁).toReal * (globalPolicy π x₁ y₁).toReal * Q x₁ y₁) =
          ∑ xy₁ : GlobalState S × GlobalAction A,
            (∑ xy₁' : GlobalState S × GlobalAction A, W xy₁ xy₁') * Q xy₁.1 xy₁.2 := by
        rw [← Fintype.sum_prod_type (f := fun xy₁ : GlobalState S × GlobalAction A ↦
          (mdp.globalTransition u b xy₁.1).toReal * (globalPolicy π xy₁.1 xy₁.2).toReal *
            Q xy₁.1 xy₁.2)]
        refine Finset.sum_congr rfl fun xy₁ _ ↦ ?_
        rw [prod_stateActionCoupling_sum_snd mdp hkhop s₀ u u' b b' xy₁]
      have hrl : (∑ x₁' : GlobalState S, ∑ y₁' : GlobalAction A,
            (mdp.globalTransition u' b' x₁').toReal * (globalPolicy π x₁' y₁').toReal *
              Q x₁' y₁') =
          ∑ xy₁' : GlobalState S × GlobalAction A,
            (∑ xy₁ : GlobalState S × GlobalAction A, W xy₁ xy₁') * Q xy₁'.1 xy₁'.2 := by
        rw [← Fintype.sum_prod_type (f := fun xy₁' : GlobalState S × GlobalAction A ↦
          (mdp.globalTransition u' b' xy₁'.1).toReal *
            (globalPolicy π xy₁'.1 xy₁'.2).toReal * Q xy₁'.1 xy₁'.2)]
        refine Finset.sum_congr rfl fun xy₁' _ ↦ ?_
        rw [prod_stateActionCoupling_sum_fst mdp hkhop s₀ u u' b b' xy₁']
      rw [hl, hrl]
      simp_rw [Finset.sum_mul, mul_sub, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_comm]
    have hqdiff : |Q u b - Q u' b'| ≤ |r (u j, b j) - r (u' j, b' j)| +
        mdp.discount * ∑ xy₁ : GlobalState S × GlobalAction A,
          ∑ xy₁' : GlobalState S × GlobalAction A,
            W xy₁ xy₁' * |Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2| := by
      rw [hbell u b, hbell u' b']
      have hre : (r (u j, b j) + mdp.discount * ∑ x₁, ∑ y₁,
            (mdp.globalTransition u b x₁).toReal * (globalPolicy π x₁ y₁).toReal * Q x₁ y₁) -
          (r (u' j, b' j) + mdp.discount * ∑ x₁', ∑ y₁',
            (mdp.globalTransition u' b' x₁').toReal * (globalPolicy π x₁' y₁').toReal *
              Q x₁' y₁') =
          (r (u j, b j) - r (u' j, b' j)) + mdp.discount *
            ∑ xy₁ : GlobalState S × GlobalAction A, ∑ xy₁' : GlobalState S × GlobalAction A,
              W xy₁ xy₁' * (Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2) := by
        rw [← hsum_diff]; ring
      rw [hre]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_nonneg mdp.discount_nonneg]
      refine mul_le_mul_of_nonneg_left ?_ mdp.discount_nonneg
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xy₁ _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun xy₁' _ ↦ ?_)
      rw [abs_mul, abs_of_nonneg (hW_nonneg xy₁ xy₁')]
    have hr_le : |r (u j, b j) - r (u' j, b' j)| ≤ if l = j then 2 * M_r else 0 := by
      split_ifs with hlj
      · refine (abs_sub _ _).trans ?_
        linarith [hr (u j, b j), hr (u' j, b' j)]
      · have hjne : j ≠ l := Ne.symm hlj
        rw [hu j hjne, hb j hjne, sub_self, abs_zero]
    have htel_sum :
        (∑ xy₁ : GlobalState S × GlobalAction A, ∑ xy₁' : GlobalState S × GlobalAction A,
            W xy₁ xy₁' * |Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2|) ≤
          (1 / 2 : ℝ) * ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m := by
      calc
        ∑ xy₁, ∑ xy₁', W xy₁ xy₁' * |Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2|
            ≤ ∑ xy₁ : GlobalState S × GlobalAction A, ∑ xy₁' : GlobalState S × GlobalAction A,
                W xy₁ xy₁' * ∑ m : Fin n,
                  if xy₁.1 m = xy₁'.1 m ∧ xy₁.2 m = xy₁'.2 m then 0 else δ m := by
              refine Finset.sum_le_sum fun xy₁ _ ↦ Finset.sum_le_sum fun xy₁' _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (abs_sub_le_sum_coordOsc Q _ _ _ _)
                (hW_nonneg xy₁ xy₁')
        _ = ∑ xy₁ : GlobalState S × GlobalAction A, ∑ m : Fin n,
              ∑ xy₁' : GlobalState S × GlobalAction A,
                W xy₁ xy₁' * (if xy₁.1 m = xy₁'.1 m ∧ xy₁.2 m = xy₁'.2 m then 0 else δ m) := by
              simp_rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ m : Fin n, ∑ xy₁ : GlobalState S × GlobalAction A,
              ∑ xy₁' : GlobalState S × GlobalAction A,
                W xy₁ xy₁' * (if xy₁.1 m = xy₁'.1 m ∧ xy₁.2 m = xy₁'.2 m then 0 else δ m) :=
              Finset.sum_comm
        _ ≤ ∑ m : Fin n, ((1 / 2 : ℝ) * ∑ x : S m, |(mdp.localTransition m u b x).toReal -
              (mdp.localTransition m u' b' x).toReal|) * δ m := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              exact prod_stateActionCoupling_coord_le mdp π s₀ u u' b b' m (coordOsc_nonneg Q m)
        _ ≤ ∑ m : Fin n, ((1 / 2 : ℝ) * transitionInfluenceEntry mdp m l) * δ m := by
              refine Finset.sum_le_sum fun m _ ↦ ?_
              refine mul_le_mul_of_nonneg_right ?_ (coordOsc_nonneg Q m)
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              exact sum_abs_localTransition_sub_le_entry mdp m l hu hb
        _ = (1 / 2 : ℝ) * ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc
      |Q u b - Q u' b'|
          ≤ |r (u j, b j) - r (u' j, b' j)| +
              mdp.discount * ∑ xy₁, ∑ xy₁', W xy₁ xy₁' * |Q xy₁.1 xy₁.2 - Q xy₁'.1 xy₁'.2| :=
            hqdiff
      _ ≤ (if l = j then 2 * M_r else 0) +
            mdp.discount * ((1 / 2 : ℝ) * ∑ m, transitionInfluenceEntry mdp m l * δ m) :=
          add_le_add hr_le (mul_le_mul_of_nonneg_left htel_sum mdp.discount_nonneg)
      _ = (if l = j then 2 * M_r else 0) +
            (mdp.discount / 2) * ∑ m, transitionInfluenceEntry mdp m l * δ m := by ring
  have hsum_all : ∑ l : Fin n, δ l ≤ 4 * M_r / (2 - mdp.discount * χ) := by
    have h1 : ∑ l : Fin n, δ l ≤
        2 * M_r + (mdp.discount / 2) * ∑ l : Fin n, ∑ m : Fin n,
          transitionInfluenceEntry mdp m l * δ m := by
      calc
        ∑ l : Fin n, δ l
            ≤ ∑ l : Fin n, ((if l = j then 2 * M_r else 0) +
                (mdp.discount / 2) * ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m) :=
              Finset.sum_le_sum fun l _ ↦ hstep_le l
        _ = 2 * M_r + (mdp.discount / 2) * ∑ l : Fin n, ∑ m : Fin n,
              transitionInfluenceEntry mdp m l * δ m := by
            rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j (fun _ ↦ 2 * M_r),
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ j) h, ← Finset.mul_sum]
    have h2 : (∑ l : Fin n, ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m) ≤
        χ * ∑ m : Fin n, δ m := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_transitionInfluenceEntry_le_of_decay hdec' m)
        (coordOsc_nonneg Q m)
    have h3 : ∑ l : Fin n, δ l ≤ 2 * M_r + (mdp.discount * χ / 2) * ∑ m : Fin n, δ m := by
      have hmul := mul_le_mul_of_nonneg_left h2
        (div_nonneg mdp.discount_nonneg (by norm_num : (0 : ℝ) ≤ 2))
      linarith
    have hden : 0 < 2 - mdp.discount * χ := sub_pos.mpr hγ_chi
    rw [le_div_iff₀ hden]
    linarith
  have hsum_erase : ∑ l ∈ Finset.univ.erase j, δ l ≤
      2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ) := by
    have h1 : ∑ l ∈ Finset.univ.erase j, δ l ≤
        (mdp.discount / 2) * ∑ l ∈ Finset.univ.erase j, ∑ m : Fin n,
          transitionInfluenceEntry mdp m l * δ m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simpa [hlj] using hstep_le l
    have h2 : (∑ l ∈ Finset.univ.erase j, ∑ m : Fin n, transitionInfluenceEntry mdp m l * δ m) ≤
        χ * ∑ m : Fin n, δ m := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_le_sum fun m _ ↦ ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (coordOsc_nonneg Q m)
      have hsub : Finset.univ.erase j ⊆ (Finset.univ : Finset (Fin n)) := Finset.erase_subset _ _
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun l _ _ ↦ transitionInfluenceEntry_nonneg mdp m l)).trans
        (sum_transitionInfluenceEntry_le_of_decay hdec' m)
    have hdisc_half : 0 ≤ mdp.discount / 2 := div_nonneg mdp.discount_nonneg (by norm_num)
    have hdisc_chi : 0 ≤ mdp.discount * χ / 2 :=
      div_nonneg (mul_nonneg mdp.discount_nonneg hχ₀) (by norm_num)
    calc
      ∑ l ∈ Finset.univ.erase j, δ l
          ≤ (mdp.discount / 2) * (χ * ∑ m : Fin n, δ m) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 hdisc_half)
      _ = (mdp.discount * χ / 2) * ∑ m : Fin n, δ m := by ring
      _ ≤ (mdp.discount * χ / 2) * (4 * M_r / (2 - mdp.discount * χ)) :=
            mul_le_mul_of_nonneg_left hsum_all hdisc_chi
      _ = 2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ) := by ring
  have hj_mem : j ∈ kHopNeighbors mdp.graph 0 j := self_mem_kHopNeighbors mdp.graph 0 j
  have hsj : s j = s' j := by
    have h := congr_fun hs ⟨j, hj_mem⟩
    simpa [projState_apply] using h
  have haj : a j = a' j := by
    have h := congr_fun ha ⟨j, hj_mem⟩
    simpa [projAction_apply] using h
  calc
    |Q s a - Q s' a'|
        ≤ ∑ m : Fin n, if s m = s' m ∧ a m = a' m then 0 else δ m :=
          abs_sub_le_sum_coordOsc Q s s' a a'
    _ = ∑ m ∈ Finset.univ.erase j, if s m = s' m ∧ a m = a' m then 0 else δ m := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
            ite_eq_left_iff.mpr fun h ↦ absurd ⟨hsj, haj⟩ h, zero_add]
    _ ≤ ∑ m ∈ Finset.univ.erase j, δ m := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          split_ifs
          · exact coordOsc_nonneg Q m
          · exact le_rfl
    _ ≤ 2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ) := hsum_erase

/-- Unconditional $0$-hop shadow-Q spatial correlation decay under `HasTransitionDecay` and
$0$-hop policies: `HasShadowQDecay mdp 0 π j u (2 * γ * χ * M_r / (2 - γ * χ))`. -/
theorem hasShadowQDecay_zero_of_transitionDecay {n : ℕ} {S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)] (mdp : MultiAgentCMDP n S A)
    {ω χ : ℝ} (hdec : HasTransitionDecay mdp ω χ) (π : FactorizedPolicy S A)
    (hkhop : IsKHopPolicy mdp 0 π) (j : Fin n) (u : (S j × A j → ℝ) → ℝ) {M_r : ℝ}
    (hr : ∀ p, |shadowReward j u mdp π p| ≤ M_r) :
    HasShadowQDecay mdp 0 π j u (2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)) := by
  rw [hasShadowQDecay_def]
  intro s s' a a' hs ha
  simp only [shadowQValue_def]
  exact hasShadowQDecay_zero_localReward_of_transitionDecay mdp hdec π hkhop j
    (shadowReward j u mdp π) hr s s' a a' hs ha

/-- **Repaired $0$-hop Lemma 3.5**:
when `HasTransitionDecay` holds and `evalParamPolicy π θ` is a $0$-hop policy, the $0$-hop
truncated policy gradient error bound holds unconditionally without an extra shadow-Q decay
hypothesis. -/
theorem norm_truncatedPolicyGrad_sub_le_zero {n : ℕ} {Θ S A : Fin n → Type*}
    [∀ i, Fintype (S i)] [∀ i, Fintype (A i)]
    [∀ i, NormedAddCommGroup (Θ i)] [∀ i, InnerProductSpace ℝ (Θ i)]
    [∀ i, CompleteSpace (Θ i)]
    (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
    (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
    (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n)
    {ω χ M_r M_π μMax : ℝ} (hμMax : 0 ≤ μMax)
    (hdec : HasTransitionDecay mdp ω χ)
    (hkhop : IsKHopPolicy mdp 0 (evalParamPolicy π θ))
    (hpos : ∀ j s aj, 0 < (π j (θ j) s aj).toReal)
    (hdiff : ∀ j s aj, DifferentiableAt ℝ (fun θj' ↦ (π j θj' s aj).toReal) (θ j))
    (hf_diff : ∀ j : Fin n, DifferentiableAt ℝ (prob.f j)
      (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hg_diff : ∀ j : Fin n, DifferentiableAt ℝ (prob.g j)
      (fun p ↦ localOccupancy mdp (evalParamPolicy π θ) j p.1 p.2))
    (hf : ∀ j p, |shadowReward j (prob.f j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hg : ∀ j p, |shadowReward j (prob.g j) mdp (evalParamPolicy π θ) p| ≤ M_r)
    (hscore : ∀ s ai, ‖localScore π i (θ i) s ai‖ ≤ M_π)
    (hμ : ∀ j, |μ j| ≤ μMax) :
    ‖truncatedPolicyGrad mdp prob π 0 θ μ sBar aBar i -
        gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i‖ ≤
      (1 + μMax) * M_π * (2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)) /
        (1 - mdp.discount) := by
  have hdec' := hdec
  rw [hasTransitionDecay_def] at hdec'
  rcases hdec' with ⟨_, hχ₀, hγ_chi, _, _⟩
  obtain ⟨s₀, _⟩ := mdp.initDist.support_nonempty
  obtain ⟨a₀i, _⟩ := (π i (θ i) s₀).support_nonempty
  have hMr : 0 ≤ M_r :=
    (abs_nonneg _).trans (hf i (s₀ i, a₀i))
  have hqErr : 0 ≤ 2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) mdp.discount_nonneg) hχ₀) hMr)
      (sub_pos.mpr hγ_chi).le
  exact norm_truncatedPolicyGrad_sub_le_of_decay mdp prob π 0 θ μ sBar aBar i hμMax hqErr hpos
    hdiff hf_diff hg_diff hscore hμ
    (fun j ↦ hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hkhop j (prob.f j) (hf j))
    (fun j ↦ hasShadowQDecay_zero_of_transitionDecay mdp hdec _ hkhop j (prob.g j) (hg j))

end ZeroHopDecay

section KappaOneErratum

private abbrev CEState := Fin 3 → Fin 2
private abbrev CEAction := Fin 3 → Fin 2

private def ceMk3 (x₀ x₁ x₂ : Fin 2) : Fin 3 → Fin 2 :=
  fun i ↦ if i = 0 then x₀ else if i = 1 then x₁ else x₂

@[simp] private lemma ceMk3_zero (x₀ x₁ x₂ : Fin 2) : ceMk3 x₀ x₁ x₂ 0 = x₀ := rfl
@[simp] private lemma ceMk3_one (x₀ x₁ x₂ : Fin 2) : ceMk3 x₀ x₁ x₂ 1 = x₁ := rfl
@[simp] private lemma ceMk3_two (x₀ x₁ x₂ : Fin 2) : ceMk3 x₀ x₁ x₂ 2 = x₂ := rfl

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp
private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by fin_cases x <;> simp

private def ceFin3Equiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun f := (f 0, f 1, f 2)
  invFun t := ceMk3 t.1 t.2.1 t.2.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

private lemma sum_fin3 {M : Type*} [AddCommMonoid M] (g : (Fin 3 → Fin 2) → M) :
    (∑ x : Fin 3 → Fin 2, g x) =
      ∑ x₀ : Fin 2, ∑ x₁ : Fin 2, ∑ x₂ : Fin 2, g (ceMk3 x₀ x₁ x₂) := by
  rw [Fintype.sum_equiv ceFin3Equiv g (fun t ↦ g (ceMk3 t.1 t.2.1 t.2.2))
      (fun x ↦ congrArg g (ceFin3Equiv.left_inv x).symm),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _

private def ceBernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun x : Fin 2 ↦ ENNReal.ofReal (if x = 1 then p else 1 - p)) <| by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0, sub_add_cancel, ENNReal.ofReal_one]

@[simp] private lemma ceBernoulliPMF_toReal_one (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ceBernoulliPMF p hp0 hp1 1).toReal = p := by
  change (ENNReal.ofReal (if (1 : Fin 2) = 1 then p else 1 - p)).toReal = p
  simp [ENNReal.toReal_ofReal hp0]

@[simp] private lemma ceBernoulliPMF_toReal_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (ceBernoulliPMF p hp0 hp1 0).toReal = 1 - p := by
  change (ENNReal.ofReal (if (0 : Fin 2) = 1 then p else 1 - p)).toReal = 1 - p
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

private lemma ceBernoulliPMF_toReal_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (a : Fin 2) :
    (ceBernoulliPMF p hp0 hp1 a).toReal = if a = 1 then p else 1 - p := by
  rcases fin2_cases a with rfl | rfl <;> simp

private lemma ceBernoulliPMF_toReal_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : Fin 2) :
    0 < (ceBernoulliPMF p hp0.le hp1.le a).toReal := by
  rw [ceBernoulliPMF_toReal_apply]
  split_ifs
  · exact hp0
  · exact sub_pos.mpr hp1

private def ceLogisticPMF (z : ℝ) : PMF (Fin 2) :=
  ceBernoulliPMF (Real.sigmoid z) (Real.sigmoid_nonneg z) (Real.sigmoid_le_one z)

private lemma ceLogisticPMF_toReal_apply (z : ℝ) (a : Fin 2) :
    (ceLogisticPMF z a).toReal = if a = 1 then Real.sigmoid z else 1 - Real.sigmoid z :=
  ceBernoulliPMF_toReal_apply _ _ _ a

private lemma ceLogisticPMF_toReal_pos (z : ℝ) (a : Fin 2) :
    0 < (ceLogisticPMF z a).toReal :=
  ceBernoulliPMF_toReal_pos (Real.sigmoid_pos z) (Real.sigmoid_lt_one z) a

private lemma differentiableAt_toReal_ceLogisticPMF (z : ℝ) (a : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ (ceLogisticPMF t a).toReal) z := by
  simp_rw [ceLogisticPMF_toReal_apply]
  split_ifs
  · exact (Real.hasDerivAt_sigmoid z).differentiableAt
  · exact ((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_sigmoid z)).differentiableAt

private lemma hasDerivAt_log_ceLogisticPMF (z : ℝ) (a : Fin 2) :
    HasDerivAt (fun t ↦ Real.log (ceLogisticPMF t a).toReal)
      (if a = 1 then 1 - Real.sigmoid z else -Real.sigmoid z) z := by
  simp_rw [ceLogisticPMF_toReal_apply]
  split_ifs
  · have hd := (Real.hasDerivAt_log (Real.sigmoid_pos z).ne').comp z (Real.hasDerivAt_sigmoid z)
    exact hd.congr_deriv (by rw [inv_mul_cancel_left₀ (Real.sigmoid_pos z).ne'])
  · have hs : HasDerivAt (fun t ↦ 1 - Real.sigmoid t)
        (-(Real.sigmoid z * (1 - Real.sigmoid z))) z :=
      ((hasDerivAt_const z (1 : ℝ)).sub (Real.hasDerivAt_sigmoid z)).congr_deriv (by ring)
    have h1s : 1 - Real.sigmoid z ≠ 0 := (sub_pos.mpr (Real.sigmoid_lt_one z)).ne'
    have hd := (Real.hasDerivAt_log h1s).comp z hs
    exact hd.congr_deriv (by rw [mul_neg, mul_comm (Real.sigmoid z), inv_mul_cancel_left₀ h1s])

private def ceNextState (s : CEState) (a : CEAction) : CEState :=
  ceMk3 (a 0) (a 1) (s 2)

private def ceMDP : MultiAgentCMDP 3 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  localTransition i s a :=
    if i = 0 then PMF.pure (a 0)
    else if i = 1 then PMF.pure (a 1)
    else PMF.pure (s 2)
  initDist := PMF.pure (ceMk3 0 0 1)
  discount := 1 / 2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  graph := lineGraph 3

private lemma ceMDP_globalTransition_toReal (s : CEState) (a : CEAction) (s' : CEState) :
    (ceMDP.globalTransition s a s').toReal = if s' = ceNextState s a then 1 else 0 := by
  rw [MultiAgentCMDP.globalTransition_apply, ENNReal.toReal_prod]
  by_cases hs : s' = ceNextState s a
  · subst hs
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    fin_cases i <;> simp [ceMDP, ceNextState]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs]
    have hne : ∃ i : Fin 3, s' i ≠ ceNextState s a i := by
      by_contra hall
      push Not at hall
      exact hs (funext hall)
    obtain ⟨i, hi⟩ := hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    fin_cases i <;> simp [ceMDP, ceNextState, PMF.pure_apply] at hi ⊢ <;> simp [hi]

private lemma sum_ceMDP_globalTransition_mul (s : CEState) (a : CEAction) (V : CEState → ℝ) :
    (∑ s' : CEState, (ceMDP.globalTransition s a s').toReal * V s') = V (ceNextState s a) := by
  simp_rw [ceMDP_globalTransition_toReal, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ]
  simp only [↓reduceIte]

private lemma ceMDP_transitionInfluenceEntry_eq_zero {i j : Fin 3} (hij : i ≠ j) :
    transitionInfluenceEntry ceMDP i j = 0 := by
  rw [transitionInfluenceEntry_def]
  have hsub : { v : ℝ | ∃ (s s' : CEState) (a a' : CEAction),
      (∀ k, k ≠ j → s k = s' k) ∧ (∀ k, k ≠ j → a k = a' k) ∧
      v = ∑ si : Fin 2, |(ceMDP.localTransition i s a si).toReal -
        (ceMDP.localTransition i s' a' si).toReal| } = {0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨s, s', a, a', hs, ha, rfl⟩
      have hloc : ceMDP.localTransition i s a = ceMDP.localTransition i s' a' := by
        rcases fin3_cases i with rfl | rfl | rfl
        · exact congrArg PMF.pure (ha 0 hij)
        · exact congrArg PMF.pure (ha 1 hij)
        · exact congrArg PMF.pure (hs 2 hij)
      simp [hloc]
    · rintro rfl
      exact ⟨0, 0, 0, 0, fun _ _ ↦ rfl, fun _ _ ↦ rfl, by simp⟩
  rw [hsub, csSup_singleton]

private lemma ceMDP_hasTransitionDecay : HasTransitionDecay ceMDP 10 2 := by
  classical
  rw [hasTransitionDecay_def]
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
  · change (1 / 2 : ℝ) * 2 < 2; norm_num
  · intro i j hnr
    by_cases hij : i = j
    · subst hij; exact absurd (SimpleGraph.Reachable.refl i) hnr
    · exact ceMDP_transitionInfluenceEntry_eq_zero hij
  · intro i
    have hsum : (∑ j ∈ @Finset.filter (Fin 3) (fun j ↦ ceMDP.graph.Reachable i j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ,
          Real.exp (10 * (ceMDP.graph.dist i j : ℝ)) * transitionInfluenceEntry ceMDP i j) =
        transitionInfluenceEntry ceMDP i i := by
      have hi : i ∈ @Finset.filter (Fin 3) (fun j ↦ ceMDP.graph.Reachable i j)
          (fun _ ↦ Classical.propDecidable _) Finset.univ := by simp
      refine (Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd hi h)).trans ?_
      · rw [ceMDP_transitionInfluenceEntry_eq_zero hji.symm, mul_zero]
      · simp
    rw [hsum]
    exact transitionInfluenceEntry_le_two ceMDP i i

private lemma zero_mem_kHop_zero : (0 : Fin 3) ∈ kHopNeighbors (lineGraph 3) 1 0 :=
  self_mem_kHopNeighbors _ _ _

private lemma one_mem_kHop_zero : (1 : Fin 3) ∈ kHopNeighbors (lineGraph 3) 1 0 := by
  rw [mem_kHopNeighbors]
  have hadj : (lineGraph 3).Adj 0 1 := by simp
  exact ⟨hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩

private lemma two_notMem_kHop_zero : (2 : Fin 3) ∉ kHopNeighbors (lineGraph 3) 1 0 := by
  rw [mem_kHopNeighbors]
  rintro ⟨hr, hd⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with hd0 | hd1
  · exact absurd (hr.dist_eq_zero_iff.mp hd0) (by decide)
  · have hadj := SimpleGraph.dist_eq_one_iff_adj.mp hd1
    rw [lineGraph_adj] at hadj
    norm_num at hadj

private lemma two_mem_kHop_one : (2 : Fin 3) ∈ kHopNeighbors (lineGraph 3) 1 1 := by
  rw [mem_kHopNeighbors]
  have hadj : (lineGraph 3).Adj 1 2 := by simp
  exact ⟨hadj.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr hadj).le⟩

private lemma spliceState_kHop_zero (s sBar : CEState) :
    spliceState (kHopNeighbors (lineGraph 3) 1 0)
        (projState (kHopNeighbors (lineGraph 3) 1 0) s) (fun j ↦ sBar j.1) =
      ceMk3 (s 0) (s 1) (sBar 2) := by
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [spliceState_of_mem _ _ zero_mem_kHop_zero, projState_apply, ceMk3_zero]
  · simp only [spliceState_of_mem _ _ one_mem_kHop_zero, projState_apply, ceMk3_one]
  · simp only [spliceState_of_notMem _ _ two_notMem_kHop_zero, ceMk3_two]

private lemma spliceAction_kHop_zero (a aBar : CEAction) :
    spliceAction (kHopNeighbors (lineGraph 3) 1 0)
        (projAction (kHopNeighbors (lineGraph 3) 1 0) a) (fun j ↦ aBar j.1) =
      ceMk3 (a 0) (a 1) (aBar 2) := by
  funext i
  rcases fin3_cases i with rfl | rfl | rfl
  · simp only [spliceAction_of_mem _ _ zero_mem_kHop_zero, projAction_apply, ceMk3_zero]
  · simp only [spliceAction_of_mem _ _ one_mem_kHop_zero, projAction_apply, ceMk3_one]
  · simp only [spliceAction_of_notMem _ _ two_notMem_kHop_zero, ceMk3_two]

private def ceR0 : Fin 2 × Fin 2 → ℝ := fun p ↦ if p.1 = 1 ∧ p.2 = 1 then 1 else 0

private def ceProb : SafeMARLProblem 3 (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  f i := if i = 0 then linearUtility ceR0 else 0
  g _ := 0

private def ceBias0 (s₀ s₁ : Fin 2) : ℝ :=
  if s₀ = 0 then 0
  else if s₁ = 0 then Real.log ((1 / 4 : ℝ) / (1 - 1 / 4))
  else Real.log ((3 / 4 : ℝ) / (1 - 3 / 4))

private def cePolicy : ParamFactorizedPolicy (fun _ : Fin 3 ↦ ℝ) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) :=
  fun i θi s ↦
    if i = 0 then ceLogisticPMF (θi + ceBias0 (s 0) (s 1))
    else if i = 1 then
      ceBernoulliPMF (if s 2 = 1 then 3 / 4 else 1 / 4)
        (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    else ceBernoulliPMF (1 / 2) (by norm_num) (by norm_num)

private lemma cePolicy_isKHopParam : IsKHopParamPolicy ceMDP 1 cePolicy := by
  rw [isKHopParamPolicy_def]
  intro θ
  rw [isKHopPolicy_def]
  intro i s s' hs
  fin_cases i
  · have hs0 : s 0 = s' 0 := by simpa using congr_fun hs ⟨0, zero_mem_kHop_zero⟩
    have hs1 : s 1 = s' 1 := by simpa using congr_fun hs ⟨1, one_mem_kHop_zero⟩
    simp [cePolicy, hs0, hs1]
  · have hs2 : s 2 = s' 2 := by simpa using congr_fun hs ⟨2, two_mem_kHop_one⟩
    simp [cePolicy, hs2]
  · simp [cePolicy]

private lemma cePolicy_pos (θ' : GlobalParam (fun _ : Fin 3 ↦ ℝ)) (j : Fin 3)
    (s : CEState) (aj : Fin 2) : 0 < (cePolicy j (θ' j) s aj).toReal := by
  fin_cases j
  · simp [cePolicy, ceLogisticPMF_toReal_pos]
  · dsimp [cePolicy]
    exact ceBernoulliPMF_toReal_pos (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) aj
  · dsimp [cePolicy]
    exact ceBernoulliPMF_toReal_pos (by norm_num) (by norm_num) aj

private lemma cePolicy_diff (θ' : GlobalParam (fun _ : Fin 3 ↦ ℝ)) (j : Fin 3)
    (s : CEState) (aj : Fin 2) :
    DifferentiableAt ℝ (fun t ↦ (cePolicy j t s aj).toReal) (θ' j) := by
  rcases fin3_cases j with rfl | rfl | rfl
  · simp only [cePolicy, ↓reduceIte]
    exact (differentiableAt_toReal_ceLogisticPMF _ aj).comp (θ' 0)
      ((differentiableAt_id).add_const _)
  · change DifferentiableAt ℝ (fun _ ↦ (cePolicy 1 0 s aj).toReal) (θ' 1)
    exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun _ ↦ (cePolicy 2 0 s aj).toReal) (θ' 2)
    exact differentiableAt_const _

private lemma cePolicy_localScore_zero (θ₀ : ℝ) (s : CEState) (a₀ : Fin 2) :
    localScore cePolicy 0 θ₀ s a₀ =
      if a₀ = 1 then 1 - Real.sigmoid (θ₀ + ceBias0 (s 0) (s 1))
      else -Real.sigmoid (θ₀ + ceBias0 (s 0) (s 1)) := by
  rw [localScore_def, gradient_eq_deriv']
  have hlog : (fun t ↦ Real.log (cePolicy 0 t s a₀).toReal) =
      fun t ↦ Real.log (ceLogisticPMF (t + ceBias0 (s 0) (s 1)) a₀).toReal := rfl
  rw [hlog]
  have hd : HasDerivAt (fun t ↦ Real.log (ceLogisticPMF (t + ceBias0 (s 0) (s 1)) a₀).toReal)
      (if a₀ = 1 then 1 - Real.sigmoid (θ₀ + ceBias0 (s 0) (s 1))
        else -Real.sigmoid (θ₀ + ceBias0 (s 0) (s 1))) θ₀ := by
    have hcomp := (hasDerivAt_log_ceLogisticPMF (θ₀ + ceBias0 (s 0) (s 1)) a₀).comp θ₀
      ((hasDerivAt_id θ₀).add_const (ceBias0 (s 0) (s 1)))
    exact hcomp.congr_deriv (mul_one _)
  exact hd.deriv

private lemma cePolicy_norm_localScore_le (θ' : GlobalParam (fun _ : Fin 3 ↦ ℝ)) (j : Fin 3)
    (s : CEState) (aj : Fin 2) : ‖localScore cePolicy j (θ' j) s aj‖ ≤ 1 := by
  rcases fin3_cases j with rfl | rfl | rfl
  · rw [cePolicy_localScore_zero, Real.norm_eq_abs]
    have h0 := Real.sigmoid_nonneg (θ' 0 + ceBias0 (s 0) (s 1))
    have h1 := Real.sigmoid_le_one (θ' 0 + ceBias0 (s 0) (s 1))
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  · rw [localScore_def, gradient_eq_deriv']
    have hconst : (fun t : ℝ ↦ Real.log (cePolicy 1 t s aj).toReal) =
        fun _ ↦ Real.log (cePolicy 1 0 s aj).toReal := rfl
    rw [hconst, deriv_const, norm_zero]
    norm_num
  · rw [localScore_def, gradient_eq_deriv']
    have hconst : (fun t : ℝ ↦ Real.log (cePolicy 2 t s aj).toReal) =
        fun _ ↦ Real.log (cePolicy 2 0 s aj).toReal := rfl
    rw [hconst, deriv_const, norm_zero]
    norm_num

private lemma sigmoid_ceBias0 (s₀ s₁ : Fin 2) :
    Real.sigmoid (ceBias0 s₀ s₁) =
      if s₀ = 0 then 1 / 2 else if s₁ = 0 then 1 / 4 else 3 / 4 := by
  rcases fin2_cases s₀ with rfl | rfl <;> rcases fin2_cases s₁ with rfl | rfl <;>
    dsimp [ceBias0]
  · simp [Real.sigmoid_zero]
  · simp [Real.sigmoid_zero]
  · exact Real.sigmoid_log_div_one_sub (by norm_num) (by norm_num)
  · exact Real.sigmoid_log_div_one_sub (by norm_num) (by norm_num)

private lemma cePolicy_zero_0_toReal (s : CEState) (a₀ : Fin 2) :
    (cePolicy 0 0 s a₀).toReal =
      let p := if s 0 = 0 then (1 / 2 : ℝ) else if s 1 = 0 then 1 / 4 else 3 / 4
      if a₀ = 1 then p else 1 - p := by
  simp only [cePolicy, ↓reduceIte, ceLogisticPMF_toReal_apply, zero_add, sigmoid_ceBias0]

private lemma cePolicy_zero_1_toReal (s : CEState) (a₁ : Fin 2) :
    (cePolicy 1 0 s a₁).toReal =
      let q := if s 2 = 1 then (3 / 4 : ℝ) else 1 / 4
      if a₁ = 1 then q else 1 - q := by
  dsimp [cePolicy]
  exact ceBernoulliPMF_toReal_apply _ _ _ a₁

private lemma cePolicy_zero_2_toReal (s : CEState) (a₂ : Fin 2) :
    (cePolicy 2 0 s a₂).toReal = 1 / 2 := by
  dsimp [cePolicy]
  rw [ceBernoulliPMF_toReal_apply]
  split_ifs <;> norm_num

private lemma ceProb_shadowReward_zero_f {j : Fin 3} (hj : j ≠ 0)
    (π₀ : FactorizedPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ Fin 2)) :
    shadowReward j (ceProb.f j) ceMDP π₀ = 0 := by
  ext p
  rw [shadowReward_def, eucGrad_apply]
  have hzero : ceProb.f j = 0 := by simp [ceProb, hj]
  rw [hzero]
  simp

private lemma ceProb_shadowReward_g (j : Fin 3)
    (π₀ : FactorizedPolicy (fun _ : Fin 3 ↦ Fin 2) (fun _ ↦ Fin 2)) :
    shadowReward j (ceProb.g j) ceMDP π₀ = 0 := by
  ext p
  rw [shadowReward_def, eucGrad_apply]
  have hzero : ceProb.g j = 0 := rfl
  rw [hzero]
  simp

private def ceV (s : CEState) : ℝ :=
  if s 2 = 0 then
    if s 0 = 0 then 3 / 17 else if s 1 = 0 then 13 / 34 else 33 / 34
  else
    if s 0 = 0 then 1 / 3 else if s 1 = 0 then 1 / 2 else 7 / 6

private lemma ceRandPolicyValue_eq :
    ProbabilityTheory.randPolicyValue ceMDP.globalTransition (liftLocalReward 0 ceR0)
      ceMDP.discount_nonneg ceMDP.discount_lt_one
      (globalPolicy (evalParamPolicy cePolicy 0)) = ceV := by
  symm
  refine ProbabilityTheory.randPolicyValue_unique _ _ _ _ _ ?_
  ext s
  rw [ProbabilityTheory.randPolicyBellmanOp_apply]
  simp_rw [ProbabilityTheory.bellmanActionVal_def, sum_ceMDP_globalTransition_mul,
    liftLocalReward_apply, globalPolicy_apply, ENNReal.toReal_prod, evalParamPolicy_apply]
  rw [sum_fin3]
  simp only [Fin.sum_univ_two, Fin.prod_univ_three, PiLp.zero_apply, ceMk3_zero, ceMk3_one,
    ceMk3_two, cePolicy_zero_0_toReal, cePolicy_zero_1_toReal, cePolicy_zero_2_toReal]
  rcases fin2_cases (s 0) with hs0 | hs0 <;>
    rcases fin2_cases (s 1) with hs1 | hs1 <;>
    rcases fin2_cases (s 2) with hs2 | hs2 <;>
    simp [hs0, hs1, hs2, ceMDP, ceR0, ceNextState, ceV] <;> norm_num

private lemma ceShadowQ_zero_eq (s : CEState) (a : CEAction) :
    shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a =
      ceR0 (s 0, a 0) + (1 / 2 : ℝ) * ceV (ceNextState s a) := by
  rw [shadowQValue_def]
  have hf0 : ceProb.f 0 = linearUtility ceR0 := by simp [ceProb]
  rw [hf0, shadowReward_linearUtility, localRewardQValue_def]
  dsimp only
  rw [ProbabilityTheory.randPolicyQValue_eq_bellmanActionVal, ceRandPolicyValue_eq,
    ProbabilityTheory.bellmanActionVal_def, liftLocalReward_apply, sum_ceMDP_globalTransition_mul]
  rfl

private lemma ceTruncatedShadowQ_zero_eq (s : CEState) (a : CEAction) :
    truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1 (evalParamPolicy cePolicy 0) 0 0
        (projState (kHopNeighbors ceMDP.graph 1 0) s)
        (projAction (kHopNeighbors ceMDP.graph 1 0) a) =
      ceR0 (s 0, a 0) + (1 / 2 : ℝ) * ceV (ceMk3 (a 0) (a 1) 0) := by
  rw [truncatedShadowQValue_def]
  change shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0)
      (spliceState (kHopNeighbors (lineGraph 3) 1 0)
        (projState (kHopNeighbors (lineGraph 3) 1 0) s) (fun j ↦ (0 : CEState) j.1))
      (spliceAction (kHopNeighbors (lineGraph 3) 1 0)
        (projAction (kHopNeighbors (lineGraph 3) 1 0) a) (fun j ↦ (0 : CEAction) j.1)) = _
  rw [spliceState_kHop_zero, spliceAction_kHop_zero, ceShadowQ_zero_eq]
  simp [ceNextState]

private lemma ce_discountedStateOccupancy_eq_zero (s : CEState) (hs2 : s 2 = 0) :
    discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s = 0 := by
  let π₀ := evalParamPolicy cePolicy 0
  let lam := globalOccupancy ceMDP π₀
  have hflow := (isBellmanOccupancyFlow_globalOccupancy ceMDP π₀).flow_eq
  have hnonneg := globalOccupancy_nonneg ceMDP π₀
  let S0 : ℝ := ∑ s' : CEState, if s' 2 = 0 then ∑ a : CEAction, lam (s', a) else 0
  have hS0_flow : ∑ s' : CEState, (if s' 2 = 0 then
        (∑ a : CEAction, lam (s', a)) - ceMDP.discount * ∑ u : CEState, ∑ a : CEAction,
          lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) = 0 := by
    refine Finset.sum_eq_zero fun s' _ ↦ ?_
    split_ifs with hs'
    · rw [hflow s']
      have hne : s' ≠ ceMk3 0 0 1 := fun h ↦ by
        have := congrFun h 2
        rw [hs', ceMk3_two] at this
        exact zero_ne_one this
      simp [ceMDP, PMF.pure_apply, hne]
    · rfl
  have hS0_sub : ∑ s' : CEState, (if s' 2 = 0 then
        (∑ a : CEAction, lam (s', a)) - ceMDP.discount * ∑ u : CEState, ∑ a : CEAction,
          lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) =
      S0 - (1 / 2 : ℝ) * S0 := by
    have hsplit : ∀ s' : CEState, (if s' 2 = 0 then
          (∑ a : CEAction, lam (s', a)) - ceMDP.discount * ∑ u : CEState, ∑ a : CEAction,
            lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) =
        (if s' 2 = 0 then ∑ a : CEAction, lam (s', a) else 0) -
          (1 / 2 : ℝ) * (if s' 2 = 0 then ∑ u : CEState, ∑ a : CEAction,
            lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) := fun s' ↦ by
      split_ifs <;> simp [ceMDP]
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 2
    have hswap : (∑ s' : CEState, if s' 2 = 0 then ∑ u : CEState, ∑ a : CEAction,
          lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) =
        ∑ u : CEState, ∑ a : CEAction, lam (u, a) *
          ∑ s' : CEState, (ceMDP.globalTransition u a s').toReal *
            (if s' 2 = 0 then (1 : ℝ) else 0) := by
      have hr : ∀ s' : CEState, (if s' 2 = 0 then ∑ u : CEState, ∑ a : CEAction,
            lam (u, a) * (ceMDP.globalTransition u a s').toReal else 0) =
          ∑ u : CEState, ∑ a : CEAction, lam (u, a) *
            ((ceMDP.globalTransition u a s').toReal * (if s' 2 = 0 then (1 : ℝ) else 0)) :=
        fun s' ↦ by
          split_ifs
          · refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_; ring
          · simp
      simp_rw [hr]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hnext : ∀ (u : CEState) (a : CEAction),
        (∑ s' : CEState, (ceMDP.globalTransition u a s').toReal *
          (if s' 2 = 0 then (1 : ℝ) else 0)) = if u 2 = 0 then (1 : ℝ) else 0 := fun u a ↦ by
      rw [sum_ceMDP_globalTransition_mul]
      rfl
    simp_rw [hnext, ← Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  have hS0 : S0 = 0 := by linarith [hS0_flow, hS0_sub]
  have hterm0 : (if s 2 = 0 then ∑ a : CEAction, lam (s, a) else 0) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦ by
      split_ifs
      · exact Finset.sum_nonneg fun a _ ↦ hnonneg (s', a)
      · exact le_rfl).mp hS0 s (Finset.mem_univ s)
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hs2 h] at hterm0
  rw [discountedStateOccupancy_eq_one_sub_mul_sum, hterm0, mul_zero]

private lemma ce_action_diff_le_of_two_eq_one (s : CEState) (hs2 : s 2 = 1) :
    ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
        ((1 / 3 : ℝ) * (truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1 (evalParamPolicy cePolicy 0)
            0 0 (projState (kHopNeighbors ceMDP.graph 1 0) s)
            (projAction (kHopNeighbors ceMDP.graph 1 0) a) -
          shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a) *
          localScore cePolicy 0 0 s (a 0)) ≤
      -(1 / 1632 : ℝ) := by
  have hdiff : ∀ a : CEAction,
      truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1 (evalParamPolicy cePolicy 0) 0 0
          (projState (kHopNeighbors ceMDP.graph 1 0) s)
          (projAction (kHopNeighbors ceMDP.graph 1 0) a) -
        shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a =
      (1 / 2 : ℝ) * (ceV (ceMk3 (a 0) (a 1) 0) - ceV (ceMk3 (a 0) (a 1) 1)) := fun a ↦ by
    rw [ceTruncatedShadowQ_zero_eq, ceShadowQ_zero_eq]
    simp [ceNextState, hs2]
    ring
  simp_rw [hdiff, globalPolicy_apply, ENNReal.toReal_prod, evalParamPolicy_apply]
  rw [sum_fin3]
  simp only [Fin.sum_univ_two, Fin.prod_univ_three, PiLp.zero_apply, ceMk3_zero, ceMk3_one,
    ceMk3_two, cePolicy_zero_0_toReal, cePolicy_zero_1_toReal, cePolicy_zero_2_toReal,
    cePolicy_localScore_zero, zero_add, sigmoid_ceBias0]
  rcases fin2_cases (s 0) with hs0 | hs0 <;>
    rcases fin2_cases (s 1) with hs1 | hs1 <;>
    simp [hs0, hs1, hs2, ceV] <;>
    norm_num

/-- Explicit $3$-agent $\kappa = 1$ decoupled-transition counterexample refuting Lemma 3.5 under
Assumptions 3.1 and 3.2
alone: even when $M_{ij} = 0$ for all $i \ne j$, a $1$-hop policy couples agents across distance
$2$, violating the claimed $\mathcal{O}(e^{-\omega \kappa})$ bound at $\kappa = 1$. -/
theorem lemma_truncated_grad_kappa_one_erratum_counterexample :
    ∃ (n : ℕ) (Θ S A : Fin n → Type)
      (_ : ∀ i, Fintype (S i)) (_ : ∀ i, Nontrivial (S i)) (_ : ∀ i, DecidableEq (S i))
      (_ : ∀ i, Fintype (A i)) (_ : ∀ i, Nontrivial (A i)) (_ : ∀ i, DecidableEq (A i))
      (_ : ∀ i, NormedAddCommGroup (Θ i)) (_ : ∀ i, InnerProductSpace ℝ (Θ i))
      (_ : ∀ i, CompleteSpace (Θ i))
      (mdp : MultiAgentCMDP n S A) (prob : SafeMARLProblem n S A)
      (π : ParamFactorizedPolicy Θ S A) (θ : GlobalParam Θ) (μ : Fin n → ℝ)
      (sBar : GlobalState S) (aBar : GlobalAction A) (i : Fin n)
      (ω χ M_r M_π μMax : ℝ),
      0 < mdp.discount ∧ 0 < M_r ∧ 0 < M_π ∧ 0 ≤ μMax ∧
      HasTransitionDecay mdp ω χ ∧
      (∀ a b, a ≠ b → transitionInfluenceEntry mdp a b = 0) ∧
      IsKHopParamPolicy mdp 1 π ∧
      (∀ (θ' : GlobalParam Θ) j s aj, 0 < (π j (θ' j) s aj).toReal) ∧
      (∀ (θ' : GlobalParam Θ) j s aj,
        DifferentiableAt ℝ (fun t ↦ (π j t s aj).toReal) (θ' j)) ∧
      (∀ j, Differentiable ℝ (prob.f j)) ∧
      (∀ j, Differentiable ℝ (prob.g j)) ∧
      (∀ (θ' : GlobalParam Θ) j p,
        |shadowReward j (prob.f j) mdp (evalParamPolicy π θ') p| ≤ M_r) ∧
      (∀ (θ' : GlobalParam Θ) j p,
        |shadowReward j (prob.g j) mdp (evalParamPolicy π θ') p| ≤ M_r) ∧
      (∀ (θ' : GlobalParam Θ) j s aj, ‖localScore π j (θ' j) s aj‖ ≤ M_π) ∧
      (∀ j, |μ j| ≤ μMax) ∧
      (1 + μMax) * M_π * (2 * mdp.discount * χ * M_r / (2 - mdp.discount * χ)) *
          (Real.exp (-ω)) ^ (1 : ℕ) / (1 - mdp.discount) <
        ‖truncatedPolicyGrad mdp prob π 1 θ μ sBar aBar i -
          gradient (fun θ' ↦ prob.lagrangian mdp (evalParamPolicy π θ') μ) θ i‖ := by
  refine ⟨3, fun _ ↦ ℝ, fun _ ↦ Fin 2, fun _ ↦ Fin 2,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    ceMDP, ceProb, cePolicy, 0, 0, 0, 0, 0, 10, 2, 1, 1, 0,
    by dsimp [ceMDP]; norm_num, by norm_num, by norm_num, le_rfl,
    ceMDP_hasTransitionDecay, fun _ _ h ↦ ceMDP_transitionInfluenceEntry_eq_zero h,
    cePolicy_isKHopParam, cePolicy_pos, cePolicy_diff, ?_, ?_, ?_, ?_,
    cePolicy_norm_localScore_le, fun _ ↦ by simp, ?_⟩
  · intro j
    rcases fin3_cases j with rfl | rfl | rfl
    · simpa [ceProb] using differentiable_linearUtility ceR0
    · simp [ceProb]
    · simp [ceProb]
  · intro j; exact differentiable_const (0 : ℝ)
  · intro θ' j p
    rcases fin3_cases j with rfl | rfl | rfl
    · have hf0 : ceProb.f 0 = linearUtility ceR0 := by simp [ceProb]
      rw [hf0, shadowReward_linearUtility]
      dsimp [ceR0]
      split_ifs <;> norm_num
    · rw [ceProb_shadowReward_zero_f (by decide)]; norm_num
    · rw [ceProb_shadowReward_zero_f (by decide)]; norm_num
  · intro θ' j p
    rw [ceProb_shadowReward_g]; norm_num
  · have hlift : ∀ j : Fin 3,
        liftLocalReward (S := fun _ ↦ Fin 2) (A := fun _ ↦ Fin 2) j 0 = 0 :=
      fun j ↦ funext fun _ ↦ funext fun _ ↦ liftLocalReward_apply j 0 _ _
    have hgrad := gradient_lagrangianParam_apply ceMDP ceProb cePolicy 0 0
      (fun j s aj ↦ cePolicy_pos 0 j s aj) (fun j s aj ↦ cePolicy_diff 0 j s aj)
      (fun j ↦ by
        rcases fin3_cases j with rfl | rfl | rfl
        · exact differentiable_linearUtility ceR0 _
        · exact differentiable_const (0 : ℝ) _
        · exact differentiable_const (0 : ℝ) _)
      (fun _ ↦ differentiable_const (0 : ℝ) _) 0
    have hgrad' : gradient (fun θ' ↦ ceProb.lagrangian ceMDP (evalParamPolicy cePolicy θ') 0) 0 0 =
        (1 - ceMDP.discount)⁻¹ * ∑ s : CEState,
          discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s *
            ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
              ((1 / 3 : ℝ) * shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a *
                localScore cePolicy 0 0 s (a 0)) := by
      rw [hgrad]
      refine congr_arg _ (Finset.sum_congr rfl fun s _ ↦ congr_arg _
        (Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_))
      have hsumj : (∑ j : Fin 3,
            (shadowQValue j (ceProb.f j) ceMDP (evalParamPolicy cePolicy 0) s a +
              (0 : Fin 3 → ℝ) j * shadowQValue j (ceProb.g j) ceMDP
                (evalParamPolicy cePolicy 0) s a)) =
          shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a := by
        rw [Fin.sum_univ_three]
        have hq1 : shadowQValue 1 (ceProb.f 1) ceMDP (evalParamPolicy cePolicy 0) s a = 0 := by
          rw [shadowQValue_def, ceProb_shadowReward_zero_f (by decide), localRewardQValue_def]
          dsimp only
          rw [hlift 1, ProbabilityTheory.randPolicyQValue_zero]
        have hq2 : shadowQValue 2 (ceProb.f 2) ceMDP (evalParamPolicy cePolicy 0) s a = 0 := by
          rw [shadowQValue_def, ceProb_shadowReward_zero_f (by decide), localRewardQValue_def]
          dsimp only
          rw [hlift 2, ProbabilityTheory.randPolicyQValue_zero]
        simp [hq1, hq2]
      change ((1 / ((3 : ℕ) : ℝ)) * _) * _ = _
      rw [hsumj]
      norm_num [mul_assoc]
    have htpg : truncatedPolicyGrad ceMDP ceProb cePolicy 1 0 0 0 0 0 =
        (1 - ceMDP.discount)⁻¹ * ∑ s : CEState,
          discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s *
            ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
              ((1 / 3 : ℝ) * truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1
                  (evalParamPolicy cePolicy 0) 0 0 (projState (kHopNeighbors ceMDP.graph 1 0) s)
                  (projAction (kHopNeighbors ceMDP.graph 1 0) a) *
                localScore cePolicy 0 0 s (a 0)) := by
      rw [truncatedPolicyGrad_def]
      refine congr_arg _ (Finset.sum_congr rfl fun s _ ↦ congr_arg _
        (Finset.sum_congr rfl fun a _ ↦ congr_arg _ ?_))
      have hk_eq : kHopNeighbors ceMDP.graph 1 0 = {0, 1} := by
        ext j
        rcases fin3_cases j with rfl | rfl | rfl
        · exact iff_of_true zero_mem_kHop_zero (by decide)
        · exact iff_of_true one_mem_kHop_zero (by decide)
        · exact iff_of_false two_notMem_kHop_zero (by decide)
      have hq1 : truncatedShadowQValue 1 (ceProb.f 1) ceMDP 1 (evalParamPolicy cePolicy 0) 0 0
            (projState (kHopNeighbors ceMDP.graph 1 1) s)
            (projAction (kHopNeighbors ceMDP.graph 1 1) a) = 0 := by
        rw [truncatedShadowQValue_def, shadowQValue_def, ceProb_shadowReward_zero_f (by decide),
          localRewardQValue_def]
        dsimp only
        rw [hlift 1, ProbabilityTheory.randPolicyQValue_zero]
      have hsumj : (∑ j ∈ kHopNeighbors ceMDP.graph 1 0,
            (truncatedShadowQValue j (ceProb.f j) ceMDP 1 (evalParamPolicy cePolicy 0) 0 0
                (projState (kHopNeighbors ceMDP.graph 1 j) s)
                (projAction (kHopNeighbors ceMDP.graph 1 j) a) +
              (0 : Fin 3 → ℝ) j * truncatedShadowQValue j (ceProb.g j) ceMDP 1
                (evalParamPolicy cePolicy 0) 0 0 (projState (kHopNeighbors ceMDP.graph 1 j) s)
                (projAction (kHopNeighbors ceMDP.graph 1 j) a))) =
          truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1 (evalParamPolicy cePolicy 0) 0 0
            (projState (kHopNeighbors ceMDP.graph 1 0) s)
            (projAction (kHopNeighbors ceMDP.graph 1 0) a) := by
        conv_lhs => rw [hk_eq, Finset.sum_pair (by decide)]
        simp [hq1]
      change ((1 / ((3 : ℕ) : ℝ)) * _) * _ = _
      rw [hsumj]
      norm_num [mul_assoc]
    have hsub : truncatedPolicyGrad ceMDP ceProb cePolicy 1 0 0 0 0 0 -
          gradient (fun θ' ↦ ceProb.lagrangian ceMDP (evalParamPolicy cePolicy θ') 0) 0 0 =
        (1 - ceMDP.discount)⁻¹ * ∑ s : CEState,
          discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s *
            ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
              ((1 / 3 : ℝ) * (truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1
                    (evalParamPolicy cePolicy 0) 0 0
                    (projState (kHopNeighbors ceMDP.graph 1 0) s)
                    (projAction (kHopNeighbors ceMDP.graph 1 0) a) -
                  shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a) *
                localScore cePolicy 0 0 s (a 0)) := by
      rw [htpg, hgrad', ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hle_neg : truncatedPolicyGrad ceMDP ceProb cePolicy 1 0 0 0 0 0 -
          gradient (fun θ' ↦ ceProb.lagrangian ceMDP (evalParamPolicy cePolicy θ') 0) 0 0 ≤
        -(1 / 816 : ℝ) := by
      rw [hsub]
      have hs_le : ∀ s : CEState,
          discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s *
              ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
                ((1 / 3 : ℝ) * (truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1
                      (evalParamPolicy cePolicy 0) 0 0
                      (projState (kHopNeighbors ceMDP.graph 1 0) s)
                      (projAction (kHopNeighbors ceMDP.graph 1 0) a) -
                    shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a) *
                  localScore cePolicy 0 0 s (a 0)) ≤
            discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s * -(1 / 1632 : ℝ) := by
        intro s
        rcases fin2_cases (s 2) with hs2 | hs2
        · rw [ce_discountedStateOccupancy_eq_zero s hs2, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (ce_action_diff_le_of_two_eq_one s hs2)
            (discountedStateOccupancy_nonneg _ _ s)
      have hsum_le : (∑ s : CEState,
            discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s *
              ∑ a : CEAction, (globalPolicy (evalParamPolicy cePolicy 0) s a).toReal *
                ((1 / 3 : ℝ) * (truncatedShadowQValue 0 (ceProb.f 0) ceMDP 1
                      (evalParamPolicy cePolicy 0) 0 0
                      (projState (kHopNeighbors ceMDP.graph 1 0) s)
                      (projAction (kHopNeighbors ceMDP.graph 1 0) a) -
                    shadowQValue 0 (ceProb.f 0) ceMDP (evalParamPolicy cePolicy 0) s a) *
                  localScore cePolicy 0 0 s (a 0))) ≤ -(1 / 1632 : ℝ) := by
        calc
          _ ≤ ∑ s : CEState,
                discountedStateOccupancy ceMDP (evalParamPolicy cePolicy 0) s * -(1 / 1632 : ℝ) :=
              Finset.sum_le_sum fun s _ ↦ hs_le s
          _ = -(1 / 1632 : ℝ) := by
              rw [← Finset.sum_mul, sum_discountedStateOccupancy, one_mul]
      have hdisc : (1 - ceMDP.discount)⁻¹ = (2 : ℝ) := by dsimp [ceMDP]; norm_num
      rw [hdisc]
      linarith
    have hnorm : (1 / 816 : ℝ) ≤
        ‖truncatedPolicyGrad ceMDP ceProb cePolicy 1 0 0 0 0 0 -
          gradient (fun θ' ↦ ceProb.lagrangian ceMDP (evalParamPolicy cePolicy θ') 0) 0 0‖ := by
      rw [Real.norm_eq_abs]
      exact (le_neg.mpr hle_neg).trans (neg_le_abs _)
    have hexp : (5 / 2 : ℝ) ^ 10 < Real.exp 10 := by
      have hbase : (5 / 2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (5 / 2 : ℝ) ^ 10 < (Real.exp 1) ^ 10 := by gcongr
      simpa [← Real.exp_nsmul] using hpow
    have hexp_neg : Real.exp (-10) < ((5 / 2 : ℝ) ^ 10)⁻¹ := by
      rw [Real.exp_neg]
      exact inv_strictAnti₀ (by positivity) hexp
    have hrhs_lt : (1 + (0 : ℝ)) * 1 *
          (2 * ceMDP.discount * 2 * 1 / (2 - ceMDP.discount * 2)) *
          (Real.exp (-10)) ^ (1 : ℕ) / (1 - ceMDP.discount) < 1 / 816 := by
      have hdisc : ceMDP.discount = 1 / 2 := rfl
      rw [hdisc, pow_one]
      have h4 : (1 + (0 : ℝ)) * 1 * (2 * (1 / 2) * 2 * 1 / (2 - (1 / 2) * 2)) *
          Real.exp (-10) / (1 - 1 / 2) = 4 * Real.exp (-10) := by ring
      rw [h4]
      linarith [show 4 * ((5 / 2 : ℝ) ^ 10)⁻¹ < 1 / 816 by norm_num]
    exact hrhs_lt.trans_le hnorm

end KappaOneErratum

end Papers.arxiv_2305_17568

