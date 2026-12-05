module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youbang Sun, Tao Liu, Ruida Zhou, P. R.
   Kumar, Shahin Shahrampour, "Provably Fast Convergence of Independent Natural Policy Gradient
   for Markov Potential Games", arXiv:2310.09727 (v1), https://arxiv.org/abs/2310.09727v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_09727.GeneralMPGConvergence
public import Papers.arxiv_2310_09727.PotentialGames

import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Intended-Domain Witnesses and Statement-Discrepancy Counterexamples

This module provides concrete, non-degenerate intended-domain joint non-vacuity witnesses and
Case-1 statement-discrepancy counterexamples for `arXiv:2310.09727v1`, all proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* A multi-state, non-identical-reward, nontrivial-transition two-player two-action Markov
  potential game (`witnessGame`) initialized at an interior non-equilibrium policy
  (`witnessInitPolicy`), jointly satisfying every hypothesis of `StochasticGame.npg_thm`,
  `StochasticGame.npg_thm_lim_of_isolated`, `StochasticGame.exists_isEpsNashPolicy_of_npg_thm_lim`,
  `StochasticGame.thm_gen_mpg_of_isolated`, and
  `StochasticGame.exists_isEpsNashPolicy_of_thm_gen_mpg`
  (`nonvacuity_witnessGame_npg_thm`, `nonvacuity_witnessGame_npg_thm_lim_of_isolated`,
  `nonvacuity_witnessGame_thm_gen_mpg_of_isolated`).
* Counterexample to the proof claim in `lem:potential-func` (`neurips_2023.tex:1065`) that the
  reward class $\mathcal{R}_i$ is a linear subspace
  (`not_zero_mem_potentialRewardClass_scaledAppendixEPotential`).
* Counterexample to the range claim $\delta^k, \delta_K \in (0, 1)$ in `NPG_thm`
  (`neurips_2023.tex:533`) satisfying all standing and local hypotheses including
  `HasIsolatedStationaryPolicies` (`exists_mpgMinSuboptGap_gt_one`), together with the sharp
  interior-policy characterization of $c \in (0, 1)$
  (`mpgInfBestActionMass_lt_one_of_isInteriorPolicy`) and its boundary sharpness lemmas
  (`exists_mpgInfBestActionMass_eq_one_pure`, `exists_mpgInfBestActionMass_eq_one_interior`).
* Mixed best-response NE-gap upper bound (`StochasticGame.neGap_le_sum_of_isBestResponse`)
  corresponding to Eq. `ne-gap-upperbound` (`neurips_2023.tex:347-349`).
-/

public section

namespace Papers.arxiv_2310_09727

open Filter
open scoped BigOperators

/-! ## Section 1: Finite Two-Point Helpers -/

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨n, hn⟩
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> simp

private noncomputable def mkFin2PMF (p1 : ℝ) (hp0 : 0 ≤ p1) (hp1 : p1 ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (fun s : Fin 2 ↦ ENNReal.ofReal (if s = 0 then 1 - p1 else p1)) (by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← ENNReal.ofReal_add (by linarith) hp0]
    norm_num)

private lemma toReal_mkFin2PMF_zero {p1 : ℝ} (hp0 : 0 ≤ p1) (hp1 : p1 ≤ 1) :
    (mkFin2PMF p1 hp0 hp1 0).toReal = 1 - p1 := by
  rw [mkFin2PMF, PMF.ofFintype_apply]
  simp [ENNReal.toReal_ofReal (by linarith : 0 ≤ 1 - p1)]

private lemma toReal_mkFin2PMF_one {p1 : ℝ} (hp0 : 0 ≤ p1) (hp1 : p1 ≤ 1) :
    (mkFin2PMF p1 hp0 hp1 1).toReal = p1 := by
  rw [mkFin2PMF, PMF.ofFintype_apply]
  simp [one_ne_zero, ENNReal.toReal_ofReal hp0]

private lemma toReal_mkFin2PMF_half (s : Fin 2) :
    (mkFin2PMF (1 / 2 : ℝ) (by norm_num) (by norm_num) s).toReal = 1 / 2 := by
  rcases fin2_eq_zero_or_one s with rfl | rfl
  · rw [toReal_mkFin2PMF_zero]; norm_num
  · rw [toReal_mkFin2PMF_one]

private lemma sum_fin2_pmf (p : PMF (Fin 2)) : (p 0).toReal + (p 1).toReal = 1 := by
  simpa only [Fin.sum_univ_two] using PMF.sum_toReal_eq_one p

private lemma forall_fin2_pred (P : Fin 2 → Prop) (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i :=
  fun i ↦ by rcases fin2_eq_zero_or_one i with rfl | rfl <;> [exact h0; exact h1]

private lemma inf'_univ_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1))
  · exact (Finset.le_inf'_iff Finset.univ_nonempty f).mpr fun i _ ↦
      forall_fin2_pred (fun j ↦ min (f 0) (f 1) ≤ f j) (min_le_left _ _) (min_le_right _ _) i

private lemma inf'_univ_fin2_prod (f : Fin 2 × Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f =
      min (min (f (0, 0)) (f (0, 1))) (min (f (1, 0)) (f (1, 1))) := by
  apply le_antisymm
  · exact le_min
      (le_min (Finset.inf'_le _ (Finset.mem_univ (0, 0)))
        (Finset.inf'_le _ (Finset.mem_univ (0, 1))))
      (le_min (Finset.inf'_le _ (Finset.mem_univ (1, 0)))
        (Finset.inf'_le _ (Finset.mem_univ (1, 1))))
  · refine (Finset.le_inf'_iff Finset.univ_nonempty f).mpr ?_
    rintro ⟨i, s⟩ _
    fin_cases i <;> fin_cases s <;>
      [exact (min_le_left _ _).trans (min_le_left _ _);
       exact (min_le_left _ _).trans (min_le_right _ _);
       exact (min_le_right _ _).trans (min_le_left _ _);
       exact (min_le_right _ _).trans (min_le_right _ _)]

private lemma jointAction_fin2_eq (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    a = fun i ↦ if i = 0 then a 0 else a 1 := by
  ext i; fin_cases i <;> rfl

private lemma sum_jointAction_fin2 (f : JointAction (fun _ : Fin 2 ↦ Fin 2) → ℝ) :
    ∑ a : JointAction (fun _ : Fin 2 ↦ Fin 2), f a =
      f (fun i ↦ if i = 0 then 0 else 0) + f (fun i ↦ if i = 0 then 0 else 1) +
        f (fun i ↦ if i = 0 then 1 else 0) + f (fun i ↦ if i = 0 then 1 else 1) := by
  let e : Fin 2 × Fin 2 ≃ JointAction (fun _ : Fin 2 ↦ Fin 2) :=
    { toFun := fun p i ↦ if i = 0 then p.1 else p.2
      invFun := fun a ↦ (a 0, a 1)
      left_inv := fun _ ↦ rfl
      right_inv := fun a ↦ (jointAction_fin2_eq a).symm }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two,
    Fin.sum_univ_two]
  dsimp [e]; ring

private lemma sum_otherAction_fin2_zero (f : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0 → ℝ) :
    ∑ a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0, f a_neg =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : Fin 2 ≃ OtherAction (fun _ : Fin 2 ↦ Fin 2) 0 :=
    { toFun := fun b _ ↦ b
      invFun := fun a_neg ↦ a_neg ⟨1, by decide⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun a_neg ↦ by ext ⟨j, hj⟩; fin_cases j <;> [contradiction; rfl] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma sum_otherAction_fin2_one (f : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1 → ℝ) :
    ∑ a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1, f a_neg =
      f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  let e : Fin 2 ≃ OtherAction (fun _ : Fin 2 ↦ Fin 2) 1 :=
    { toFun := fun b _ ↦ b
      invFun := fun a_neg ↦ a_neg ⟨0, by decide⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun a_neg ↦ by ext ⟨j, hj⟩; fin_cases j <;> [rfl; contradiction] }
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]; rfl

private lemma otherPMF_fin2_zero (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
    (s : Fin 2) (a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 0) :
    (otherPMF (fun j ↦ π j s) 0 a_neg).toReal = (π 1 s (a_neg ⟨1, by decide⟩)).toReal := by
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 0}) = {⟨1, by decide⟩} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
  rw [otherPMF_apply, ENNReal.toReal_prod, huniv, Finset.prod_singleton]

private lemma otherPMF_fin2_one (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
    (s : Fin 2) (a_neg : OtherAction (fun _ : Fin 2 ↦ Fin 2) 1) :
    (otherPMF (fun j ↦ π j s) 1 a_neg).toReal = (π 0 s (a_neg ⟨0, by decide⟩)).toReal := by
  have huniv : (Finset.univ : Finset {j : Fin 2 // j ≠ 1}) = {⟨0, by decide⟩} := by
    ext ⟨j, hj⟩; fin_cases j <;> simp at hj ⊢
  rw [otherPMF_apply, ENNReal.toReal_prod, huniv, Finset.prod_singleton]

private lemma maxActionVal_fin2 (q : Fin 2 → ℝ) : maxActionVal q = max (q 0) (q 1) := by
  rw [maxActionVal_def]
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty q fun i _ ↦
      forall_fin2_pred (fun j ↦ q j ≤ max (q 0) (q 1)) (le_max_left _ _) (le_max_right _ _) i
  · exact max_le (Finset.le_sup' q (Finset.mem_univ 0)) (Finset.le_sup' q (Finset.mem_univ 1))

private lemma argmaxActions_fin2_eq_singleton_one {q : Fin 2 → ℝ} (h : q 0 < q 1) :
    argmaxActions q = {1} := by
  have hm : maxActionVal q = q 1 := by rw [maxActionVal_fin2]; exact max_eq_right h.le
  ext a; rw [mem_argmaxActions_iff, hm, Finset.mem_singleton]
  exact forall_fin2_pred (fun j ↦ q j = q 1 ↔ j = 1)
    ⟨fun heq ↦ absurd heq h.ne, fun h01 ↦ absurd h01 (by decide)⟩ (by simp) a

private lemma actionSuboptGap_fin2_of_lt_one {q : Fin 2 → ℝ} (h : q 0 < q 1) :
    actionSuboptGap q = q 1 - q 0 := by
  have harg := argmaxActions_fin2_eq_singleton_one h
  rw [actionSuboptGap_def]
  let _ := Classical.decEq (Fin 2)
  have hmem0 : (0 : Fin 2) ∈ (Finset.univ : Finset (Fin 2)) \ argmaxActions q :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ 0, by rw [harg]; simp⟩
  split_ifs with h'
  · rw [maxActionVal_fin2, max_eq_right h.le]
    congr 1
    refine le_antisymm (Finset.sup'_le h' q fun a ha ↦ ?_) (Finset.le_sup' q hmem0)
    have ha_ne : a ≠ 1 := by
      have ha' := (Finset.mem_sdiff.mp ha).2
      rw [harg, Finset.mem_singleton] at ha'
      exact ha'
    fin_cases a
    · exact le_rfl
    · exact absurd rfl ha_ne
  · exact absurd ⟨0, hmem0⟩ h'

private lemma toReal_expTiltPMF_ge_self_of_max {A : Type*} [Fintype A] (p : PMF A) (q : A → ℝ)
    {η : ℝ} (hη : 0 ≤ η) {a_star : A} (hmax : ∀ a, q a ≤ q a_star) :
    (p a_star).toReal ≤ (expTiltPMF p q η a_star).toReal := by
  have hZ_pos := expTiltNorm_pos p q η
  have hZ_le : expTiltNorm p q η ≤ Real.exp (η * q a_star) := by
    rw [expTiltNorm_def]
    calc ∑ a : A, (p a).toReal * Real.exp (η * q a)
        ≤ ∑ a : A, (p a).toReal * Real.exp (η * q a_star) :=
          Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hmax a) hη)) ENNReal.toReal_nonneg
      _ = (∑ a : A, (p a).toReal) * Real.exp (η * q a_star) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (η * q a_star) := by rw [PMF.sum_toReal_eq_one, one_mul]
  rw [toReal_expTiltPMF_apply, expTiltWeight_def, le_div_iff₀ hZ_pos]
  exact mul_le_mul_of_nonneg_left hZ_le ENNReal.toReal_nonneg

/-! ## Section 2: Multi-State Non-Cooperative Markov Potential Game Witness -/

/-- Transition probability to state $1$ in `witnessGame`:
$P(1 \mid s, a) = \frac{1}{4}\mathbf{1}_{s=0} + \frac{1}{2}\mathbf{1}_{s=1} +
\frac{1}{8}(\mathbf{1}_{a_0=1} + \mathbf{1}_{a_1=1}) \in [\frac{1}{4}, \frac{3}{4}]$. -/
noncomputable def witnessP1 (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  (if s = 0 then (1 / 4 : ℝ) else 1 / 2) +
    (if a 0 = 1 then 1 / 8 else 0) + (if a 1 = 1 then 1 / 8 else 0)

private lemma witnessP1_bounds (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    1 / 4 ≤ witnessP1 s a ∧ witnessP1 s a ≤ 3 / 4 := by
  dsimp only [witnessP1]
  rcases fin2_eq_zero_or_one s with rfl | rfl <;>
    by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;> simp [h0, h1] <;> norm_num

/-- State-action potential reward $\phi(s, a) = \frac{1}{8} + \frac{1}{4}(\mathbf{1}_{a_0=1} +
\mathbf{1}_{a_1=1}) + \frac{1}{16}\mathbf{1}_{s=1} \in [\frac{1}{8}, \frac{11}{16}]$ for
`witnessGame`. -/
noncomputable def witnessPhi (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  1 / 8 + (if a 0 = 1 then (1 / 4 : ℝ) else 0) + (if a 1 = 1 then 1 / 4 else 0) +
    (if s = 1 then 1 / 16 else 0)

/-- Bounds $0 \le \phi(s, a) \le 1$ on `witnessPhi`. -/
theorem witnessPhi_bounds (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    0 ≤ witnessPhi s a ∧ witnessPhi s a ≤ 1 := by
  dsimp only [witnessPhi]
  rcases fin2_eq_zero_or_one s with rfl | rfl <;>
    by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;> simp [h0, h1] <;> norm_num

/-- Dummy state-only potential shift $\psi_0(0) = \frac{1}{8}$, $\psi_0(1) = 0$ separating Player
$0$'s immediate reward from Player $1$'s in `witnessGame`. -/
noncomputable def witnessPsi0 (s : Fin 2) : ℝ := if s = 0 then 1 / 8 else 0

/-- Concrete $2$-player, $2$-state, $2$-action non-cooperative Markov potential game with
non-identical immediate rewards, nontrivial state transitions, discount $\gamma = 1 / 2$, and
uniform initial distribution $\rho = (1/2, 1/2)$. -/
noncomputable def witnessGame : StochasticGame (Fin 2) (Fin 2) (fun _ ↦ Fin 2) where
  P s a := mkFin2PMF (witnessP1 s a)
    (by linarith [(witnessP1_bounds s a).1]) (by linarith [(witnessP1_bounds s a).2])
  r i s a := if i = 0 then witnessPhi s a + witnessPsi0 s - (1 / 2) * ((1 - witnessP1 s a) *
    (1 / 8)) else witnessPhi s a
  hr_nonneg i s a := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;>
      simp [witnessPhi, witnessPsi0, witnessP1, h0, h1] <;> norm_num
  hr_le_one i s a := by
    rcases fin2_eq_zero_or_one i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;>
      simp [witnessPhi, witnessPsi0, witnessP1, h0, h1] <;> norm_num
  γ := 1 / 2
  hγ_pos := by norm_num
  hγ_lt_one := by norm_num
  ρ := mkFin2PMF (1 / 2) (by norm_num) (by norm_num)

/-- `witnessGame` has genuinely distinct player rewards (`r 0 ≠ r 1`). -/
theorem witnessGame_rewards_distinct : witnessGame.r 0 ≠ witnessGame.r 1 := by
  intro heq
  have h := congr_fun (congr_fun heq 0) (fun _ ↦ 0)
  simp [witnessGame, witnessPhi, witnessPsi0, witnessP1] at h
  norm_num at h

private lemma witnessGame_P_zero (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    (witnessGame.P s a 0).toReal = 1 - witnessP1 s a :=
  toReal_mkFin2PMF_zero (by linarith [(witnessP1_bounds s a).1])
    (by linarith [(witnessP1_bounds s a).2])

private lemma witnessGame_P_one (s : Fin 2) (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    (witnessGame.P s a 1).toReal = witnessP1 s a :=
  toReal_mkFin2PMF_one (by linarith [(witnessP1_bounds s a).1])
    (by linarith [(witnessP1_bounds s a).2])

/-- Player $0$'s state value in `witnessGame` differs from `potentialValue witnessPhi` by the
policy-independent state potential `witnessPsi0`:
$V_0^\pi(s) = \Phi^\pi(s) + \psi_0(s)$. -/
theorem witnessGame_valueFn_zero (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
    (s : Fin 2) :
    witnessGame.valueFn 0 π s = witnessGame.potentialValue witnessPhi π s + witnessPsi0 s := by
  have huniq := ProbabilityTheory.randPolicyValue_unique witnessGame.P (witnessGame.r 0)
    witnessGame.hγ_pos.le witnessGame.hγ_lt_one (jointPolicy π)
    (v := fun s' ↦ witnessGame.potentialValue witnessPhi π s' + witnessPsi0 s') (by
      ext s'
      rw [ProbabilityTheory.randPolicyBellmanOp_apply]
      have hbell := witnessGame.evalValueFn_eq_bellman witnessPhi π s'
      rw [← StochasticGame.potentialValue_def] at hbell
      have hr : ∀ a : JointAction (fun _ : Fin 2 ↦ Fin 2),
          (jointPolicy π s' a).toReal * ProbabilityTheory.bellmanActionVal witnessGame.P
              (witnessGame.r 0) witnessGame.γ
              (fun t ↦ witnessGame.potentialValue witnessPhi π t + witnessPsi0 t) s' a =
            (jointPolicy π s' a).toReal * (witnessPhi s' a + witnessGame.γ * ∑ t : Fin 2,
                (witnessGame.P s' a t).toReal * witnessGame.potentialValue witnessPhi π t) +
              (jointPolicy π s' a).toReal * witnessPsi0 s' := fun a ↦ by
        rw [ProbabilityTheory.bellmanActionVal_def]
        have hp0 : (witnessGame.P s' a 0).toReal = 1 - witnessP1 s' a := witnessGame_P_zero s' a
        have hp1 : (witnessGame.P s' a 1).toReal = witnessP1 s' a := witnessGame_P_one s' a
        have hψ : ∑ t : Fin 2, (witnessGame.P s' a t).toReal * witnessPsi0 t =
            (1 - witnessP1 s' a) * (1 / 8) := by
          rw [Fin.sum_univ_two, hp0, hp1, witnessPsi0, witnessPsi0]
          simp [one_ne_zero]
        have hr0 : witnessGame.r 0 s' a =
            witnessPhi s' a + witnessPsi0 s' - (1 / 2) * ((1 - witnessP1 s' a) * (1 / 8)) := rfl
        have hγ : witnessGame.γ = 1 / 2 := rfl
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hψ, hr0, hγ]
        ring
      simp_rw [hr, Finset.sum_add_distrib, ← Finset.sum_mul, PMF.sum_toReal_eq_one,
        one_mul, ← hbell])
  rw [StochasticGame.valueFn_def, StochasticGame.evalValueFn_def, ← huniq]

/-- `witnessGame` is a Markov potential game with reward potential `witnessPhi`. -/
theorem isMarkovPotentialGame_witnessGame : witnessGame.IsMarkovPotentialGame witnessPhi := by
  rw [StochasticGame.isMarkovPotentialGame_iff]
  intro i s π π'_i
  rcases fin2_eq_zero_or_one i with rfl | rfl
  · rw [witnessGame_valueFn_zero, witnessGame_valueFn_zero]; ring
  · have hr1 : witnessGame.r 1 = witnessPhi := by
      funext s' a; simp [witnessGame, one_ne_zero]
    rw [StochasticGame.valueFn_def, StochasticGame.valueFn_def, hr1,
      ← StochasticGame.potentialValue_def, ← StochasticGame.potentialValue_def]

/-- `witnessGame` satisfies uniform exploration (`HasExploration`) and has mismatch coefficient
$M \le 4$. -/
theorem hasExploration_witnessGame :
    witnessGame.HasExploration ∧ witnessGame.mismatchCoeff ≤ 4 := by
  have hex : witnessGame.HasExploration := by
    rw [StochasticGame.hasExploration_iff_exists_pos_le]
    refine ⟨1 / 4, by norm_num, fun π s ↦ ?_⟩
    rw [StochasticGame.stateVisitation_def]
    have hlow := witnessGame.mul_init_le_stateVisitationFrom witnessGame.ρ π s
    have hρ : (witnessGame.ρ s).toReal = 1 / 2 := toReal_mkFin2PMF_half s
    have hγ : witnessGame.γ = 1 / 2 := rfl
    rw [hρ, hγ] at hlow
    linarith
  have hm : witnessGame.mismatchCoeff ≤ 4 := by
    rw [StochasticGame.mismatchCoeff_def, StochasticGame.mismatchCoeffFrom_def]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨⟨π, s⟩, rfl⟩
    have hlow : 1 / 4 ≤ witnessGame.stateVisitationFrom witnessGame.ρ π s := by
      have h := witnessGame.mul_init_le_stateVisitationFrom witnessGame.ρ π s
      have hρ : (witnessGame.ρ s).toReal = 1 / 2 := toReal_mkFin2PMF_half s
      have hγ : witnessGame.γ = 1 / 2 := rfl
      rw [hρ, hγ] at h
      linarith
    have hinv : (witnessGame.stateVisitationFrom witnessGame.ρ π s)⁻¹ ≤ (1 / 4 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) hlow
    linarith
  exact ⟨hex, hm⟩

private lemma witnessGame_potential_bellman_eq
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) :
    let V0 := witnessGame.potentialValue witnessPhi π 0
    let V1 := witnessGame.potentialValue witnessPhi π 1
    let m0 := (π 0 0 1).toReal + (π 1 0 1).toReal
    let m1 := (π 0 1 1).toReal + (π 1 1 1).toReal
    V0 = 1 / 8 + m0 / 4 + V0 / 2 + (1 / 8 + m0 / 16) * (V1 - V0) ∧
      V1 = 3 / 16 + m1 / 4 + V0 / 2 + (1 / 4 + m1 / 16) * (V1 - V0) := by
  intro V0 V1 m0 m1
  have hrow : ∀ s : Fin 2,
      witnessGame.potentialValue witnessPhi π s =
        1 / 8 + ((π 0 s 1).toReal + (π 1 s 1).toReal) / 4 +
          (if s = 1 then (1 / 16 : ℝ) else 0) + V0 / 2 +
          ((if s = 0 then (1 / 8 : ℝ) else 1 / 4) +
            ((π 0 s 1).toReal + (π 1 s 1).toReal) / 16) * (V1 - V0) := by
    intro s
    have hbell := witnessGame.evalValueFn_eq_bellman witnessPhi π s
    rw [← StochasticGame.potentialValue_def] at hbell
    rw [hbell, sum_jointAction_fin2]
    have hterm : ∀ (x y : Fin 2),
        (jointPolicy π s (fun i ↦ if i = 0 then x else y)).toReal =
          (π 0 s x).toReal * (π 1 s y).toReal := fun x y ↦ by
      rw [jointPolicy_apply, Fin.prod_univ_two, ENNReal.toReal_mul]; rfl
    have hinner : ∀ (a : JointAction (fun _ : Fin 2 ↦ Fin 2)),
        witnessPhi s a + witnessGame.γ * ∑ t : Fin 2,
            (witnessGame.P s a t).toReal * witnessGame.potentialValue witnessPhi π t =
          witnessPhi s a + (1 / 2) * (V0 + witnessP1 s a * (V1 - V0)) := fun a ↦ by
      rw [Fin.sum_univ_two]
      have hp0 : (witnessGame.P s a 0).toReal = 1 - witnessP1 s a := witnessGame_P_zero s a
      have hp1 : (witnessGame.P s a 1).toReal = witnessP1 s a := witnessGame_P_one s a
      have hγ : witnessGame.γ = 1 / 2 := rfl
      rw [hp0, hp1, hγ]
      change _ = witnessPhi s a + 1 / 2 * (V0 + witnessP1 s a * (V1 - V0))
      ring
    simp_rw [hinner, hterm]
    have h0 : (π 0 s 0).toReal = 1 - (π 0 s 1).toReal := by linarith [sum_fin2_pmf (π 0 s)]
    have h1 : (π 1 s 0).toReal = 1 - (π 1 s 1).toReal := by linarith [sum_fin2_pmf (π 1 s)]
    rw [h0, h1]
    rcases fin2_eq_zero_or_one s with rfl | rfl <;>
      (simp only [witnessPhi, witnessP1, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]; ring)
  constructor
  · have h0 := hrow 0
    dsimp only [V0, V1, m0]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte] at h0
    linarith
  · have h1 := hrow 1
    dsimp only [V0, V1, m1]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at h1
    linarith

/-- Exact $2 \times 2$ Bellman relation and uniform bounds $-7/16 \le \Phi^\pi(1) - \Phi^\pi(0) \le
3/4$ for the state-potential difference in `witnessGame` under any decentralized policy $\pi$. -/
theorem witnessGame_potential_diff_bounds
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) :
    let D := witnessGame.potentialValue witnessPhi π 1 -
      witnessGame.potentialValue witnessPhi π 0
    let y := (π 0 1 1).toReal + (π 1 1 1).toReal - ((π 0 0 1).toReal + (π 1 0 1).toReal)
    (14 - y) * D = 1 + 4 * y ∧ (-7 / 16 : ℝ) ≤ D ∧ D ≤ 3 / 4 := by
  intro D y
  obtain ⟨hv0, hv1⟩ := witnessGame_potential_bellman_eq π
  have heq : (14 - y) * D = 1 + 4 * y := by
    dsimp only [D, y] at hv0 hv1 ⊢
    linarith
  have hy_lb : -2 ≤ y := by
    have h00 : (π 0 0 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 0 0), (ENNReal.toReal_nonneg : 0 ≤ (π 0 0 0).toReal)]
    have h10 : (π 1 0 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 1 0), (ENNReal.toReal_nonneg : 0 ≤ (π 1 0 0).toReal)]
    have h01 : 0 ≤ (π 0 1 1).toReal := ENNReal.toReal_nonneg
    have h11 : 0 ≤ (π 1 1 1).toReal := ENNReal.toReal_nonneg
    dsimp only [y]; linarith
  have hy_ub : y ≤ 2 := by
    have h01 : (π 0 1 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 0 1), (ENNReal.toReal_nonneg : 0 ≤ (π 0 1 0).toReal)]
    have h11 : (π 1 1 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 1 1), (ENNReal.toReal_nonneg : 0 ≤ (π 1 1 0).toReal)]
    have h00 : 0 ≤ (π 0 0 1).toReal := ENNReal.toReal_nonneg
    have h10 : 0 ≤ (π 1 0 1).toReal := ENNReal.toReal_nonneg
    dsimp only [y]; linarith
  have hden : 0 < 14 - y := by linarith
  have hlb : -7 / 16 ≤ D := by
    have hmul : (-7 / 16 : ℝ) * (14 - y) ≤ (14 - y) * D := by
      rw [heq]; linarith
    nlinarith
  have hub : D ≤ 3 / 4 := by
    have hmul : (14 - y) * D ≤ (3 / 4 : ℝ) * (14 - y) := by
      rw [heq]; linarith
    nlinarith
  exact ⟨heq, hlb, hub⟩

/-- Exact formula for the marginalized advantage gap between actions $1$ and $0$ in `witnessGame`:
$\bar{A}_i^\pi(s, 1) - \bar{A}_i^\pi(s, 0) = \frac{1}{4} + \frac{1}{16}(\Phi^\pi(1) - \Phi^\pi(0))
\ge \frac{57}{256}$. -/
theorem witnessGame_marginalAdvFn_sub
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) (i s : Fin 2) :
    witnessGame.marginalAdvFn i π s 1 - witnessGame.marginalAdvFn i π s 0 =
      1 / 4 + (witnessGame.potentialValue witnessPhi π 1 -
        witnessGame.potentialValue witnessPhi π 0) / 16 ∧
      57 / 256 ≤ witnessGame.marginalAdvFn i π s 1 - witnessGame.marginalAdvFn i π s 0 := by
  have halign : ∀ ai : Fin 2, witnessGame.marginalAdvFn i π s ai =
      witnessGame.evalMarginalQFn witnessPhi i π s ai -
        witnessGame.potentialValue witnessPhi π s := fun ai ↦ by
    rw [witnessGame.marginalAdvFn_eq_potential_marginalAdvFn isMarkovPotentialGame_witnessGame,
      witnessGame.evalMarginalAdvFn_eq_sub_evalValueFn, StochasticGame.potentialValue_def]
  have hqdiff : witnessGame.evalMarginalQFn witnessPhi i π s 1 -
      witnessGame.evalMarginalQFn witnessPhi i π s 0 =
      1 / 4 + (witnessGame.potentialValue witnessPhi π 1 -
        witnessGame.potentialValue witnessPhi π 0) / 16 := by
    have hq_elt : ∀ a : JointAction (fun _ : Fin 2 ↦ Fin 2),
        witnessGame.evalQFn witnessPhi π s a =
          witnessPhi s a + (1 / 2) * (witnessGame.potentialValue witnessPhi π 0 +
            witnessP1 s a * (witnessGame.potentialValue witnessPhi π 1 -
              witnessGame.potentialValue witnessPhi π 0)) := fun a ↦ by
      rw [StochasticGame.evalQFn_apply, Fin.sum_univ_two]
      have hp0 : (witnessGame.P s a 0).toReal = 1 - witnessP1 s a := witnessGame_P_zero s a
      have hp1 : (witnessGame.P s a 1).toReal = witnessP1 s a := witnessGame_P_one s a
      have hγ : witnessGame.γ = 1 / 2 := rfl
      rw [hp0, hp1, hγ, ← StochasticGame.potentialValue_def]
      ring
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [StochasticGame.evalMarginalQFn_def, StochasticGame.evalMarginalQFn_def,
        sum_otherAction_fin2_zero, sum_otherAction_fin2_zero]
      simp_rw [otherPMF_fin2_zero, hq_elt]
      have hsum : (π 1 s 0).toReal + (π 1 s 1).toReal = 1 := sum_fin2_pmf (π 1 s)
      simp only [Fin.isValue, witnessPhi, witnessP1, insertAction_def, ↓reduceDIte, zero_ne_one,
        one_ne_zero, ↓reduceIte]
      linear_combination (1 / 4 + (witnessGame.potentialValue witnessPhi π 1 -
        witnessGame.potentialValue witnessPhi π 0) / 16) * hsum
    · rw [StochasticGame.evalMarginalQFn_def, StochasticGame.evalMarginalQFn_def,
        sum_otherAction_fin2_one, sum_otherAction_fin2_one]
      simp_rw [otherPMF_fin2_one, hq_elt]
      have hsum : (π 0 s 0).toReal + (π 0 s 1).toReal = 1 := sum_fin2_pmf (π 0 s)
      simp only [Fin.isValue, witnessPhi, witnessP1, insertAction_def, ↓reduceDIte, zero_ne_one,
        ↓reduceIte]
      linear_combination (1 / 4 + (witnessGame.potentialValue witnessPhi π 1 -
        witnessGame.potentialValue witnessPhi π 0) / 16) * hsum
  have heq : witnessGame.marginalAdvFn i π s 1 - witnessGame.marginalAdvFn i π s 0 =
      1 / 4 + (witnessGame.potentialValue witnessPhi π 1 -
        witnessGame.potentialValue witnessPhi π 0) / 16 := by
    rw [halign 1, halign 0]; linarith
  have hlb := (witnessGame_potential_diff_bounds π).2.1
  exact ⟨heq, by linarith⟩

/-- All stationary policies of `witnessGame` are pure (take values in $\{0, 1\}$), hence
`witnessGame.HasIsolatedStationaryPolicies` holds (with isolation radius $1$). -/
theorem hasIsolatedStationaryPolicies_witnessGame : witnessGame.HasIsolatedStationaryPolicies := by
  have hpure : ∀ (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)),
      witnessGame.IsStationaryPolicy π →
        ∀ (i s a : Fin 2), (π i s a).toReal = 0 ∨ (π i s a).toReal = 1 := by
    intro π hstat i s a
    have h0 := StochasticGame.isStationaryPolicy_iff.mp hstat i s 0
    have h1 := StochasticGame.isStationaryPolicy_iff.mp hstat i s 1
    have hsum_adv : (π i s 0).toReal * witnessGame.marginalAdvFn i π s 0 +
        (π i s 1).toReal * witnessGame.marginalAdvFn i π s 1 = 0 := by
      simpa only [Fin.sum_univ_two] using witnessGame.sum_policy_mul_marginalAdvFn_eq_zero i π s
    have hsum_p : (π i s 0).toReal + (π i s 1).toReal = 1 := sum_fin2_pmf (π i s)
    have hgap := (witnessGame_marginalAdvFn_sub π i s).2
    have hor : (π i s 0).toReal = 0 ∨ (π i s 1).toReal = 0 := by
      rcases mul_eq_zero.mp h0 with hp0 | ha0
      · exact Or.inl hp0
      · rcases mul_eq_zero.mp h1 with hp1 | ha1
        · exact Or.inr hp1
        · exfalso; linarith
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rcases hor with h0z | h1z
      · exact Or.inl h0z
      · exact Or.inr (by linarith)
    · rcases hor with h0z | h1z
      · exact Or.inr (by linarith)
      · exact Or.inl h1z
  rw [StochasticGame.hasIsolatedStationaryPolicies_iff]
  intro π hπ
  refine ⟨1, zero_lt_one, fun π' hπ' hdist ↦ ?_⟩
  apply policyToReal_injective
  funext i s a
  simp only [policyToReal_apply]
  have h1 := hdist i s a
  rcases hpure π hπ i s a with ha | ha <;> rcases hpure π' hπ' i s a with ha' | ha' <;>
    rw [ha, ha'] at h1 ⊢ <;> norm_num at h1

/-- Uniform interior initial policy $\pi^0_i(a_i \mid s) = 1/2$ for `witnessGame`. -/
noncomputable def witnessInitPolicy : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2) :=
  fun _ _ ↦ mkFin2PMF (1 / 2) (by norm_num) (by norm_num)

/-- `witnessInitPolicy` lies in the strict interior of the decentralized policy simplex. -/
theorem isInteriorPolicy_witnessInitPolicy : IsInteriorPolicy witnessInitPolicy := by
  rw [isInteriorPolicy_iff]
  intro i s a
  rw [witnessInitPolicy, toReal_mkFin2PMF_half]
  norm_num

/-- `witnessInitPolicy` is not a Nash equilibrium of `witnessGame` (`57 / 256 ≤ neGap`). -/
theorem neGap_witnessInitPolicy_pos : 0 < witnessGame.neGap witnessInitPolicy := by
  let π'_0 : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 1
  have hle := witnessGame.expectedValueFn_update_sub_le_neGap 0 witnessInitPolicy π'_0
  have hpdl := witnessGame.expectedEvalValueFn_update_sub_eq (witnessGame.r 0) witnessGame.ρ
    0 witnessInitPolicy π'_0
  rw [← StochasticGame.expectedValueFn_def, ← StochasticGame.expectedValueFn_def] at hpdl
  have hinner : ∀ s : Fin 2,
      (∑ ai : Fin 2, ((π'_0 s ai).toReal - (witnessInitPolicy 0 s ai).toReal) *
          witnessGame.evalMarginalAdvFn (witnessGame.r 0) 0 witnessInitPolicy s ai) ≥
        57 / 512 := fun s ↦ by
    have h0 : (witnessInitPolicy 0 s 0).toReal = 1 / 2 := toReal_mkFin2PMF_half 0
    have h1 : (witnessInitPolicy 0 s 1).toReal = 1 / 2 := toReal_mkFin2PMF_half 1
    have hzero : (1 / 2 : ℝ) * witnessGame.marginalAdvFn 0 witnessInitPolicy s 0 +
        (1 / 2 : ℝ) * witnessGame.marginalAdvFn 0 witnessInitPolicy s 1 = 0 := by
      have hz := witnessGame.sum_policy_mul_marginalAdvFn_eq_zero 0 witnessInitPolicy s
      rw [Fin.sum_univ_two, h0, h1] at hz
      exact hz
    have hgap := (witnessGame_marginalAdvFn_sub witnessInitPolicy 0 s).2
    rw [Fin.sum_univ_two]
    simp only [π'_0, PMF.pure_apply, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero,
      ENNReal.toReal_one, ← StochasticGame.marginalAdvFn_def, h0, h1]
    linarith
  have hsum_ge : 57 / 256 ≤
      witnessGame.expectedValueFn 0 (Function.update witnessInitPolicy 0 π'_0) -
        witnessGame.expectedValueFn 0 witnessInitPolicy := by
    rw [hpdl]
    have hγ : 1 / (1 - witnessGame.γ) = 2 := by
      have : witnessGame.γ = 1 / 2 := rfl; rw [this]; norm_num
    rw [hγ]
    have h1 : 57 / 512 ≤ ∑ s : Fin 2,
        witnessGame.stateVisitationFrom witnessGame.ρ (Function.update witnessInitPolicy 0 π'_0)
          s * ∑ ai : Fin 2, ((π'_0 s ai).toReal - (witnessInitPolicy 0 s ai).toReal) *
            witnessGame.evalMarginalAdvFn (witnessGame.r 0) 0 witnessInitPolicy s ai := by
      calc (57 / 512 : ℝ)
          = ∑ s : Fin 2, witnessGame.stateVisitationFrom witnessGame.ρ
              (Function.update witnessInitPolicy 0 π'_0) s * (57 / 512) := by
            rw [← Finset.sum_mul, witnessGame.sum_stateVisitationFrom_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hinner s)
              (witnessGame.stateVisitationFrom_nonneg _ _ s)
    linarith
  linarith

private lemma witnessGame_bestActionMass_eq_toReal_one
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) (i s : Fin 2) :
    bestActionMass (π i s) (witnessGame.marginalAdvFn i π s) = (π i s 1).toReal := by
  have hlt : witnessGame.marginalAdvFn i π s 0 < witnessGame.marginalAdvFn i π s 1 := by
    linarith [(witnessGame_marginalAdvFn_sub π i s).2]
  rw [bestActionMass_def, argmaxActions_fin2_eq_singleton_one hlt, Finset.sum_singleton]

private lemma witnessGame_mpgSuboptGap_eq
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) :
    witnessGame.mpgSuboptGap π =
      witnessGame.marginalAdvFn 0 π 0 1 - witnessGame.marginalAdvFn 0 π 0 0 := by
  have hconst : ∀ p : Fin 2 × Fin 2,
      actionSuboptGap (witnessGame.marginalAdvFn p.1 π p.2) =
        witnessGame.marginalAdvFn 0 π 0 1 - witnessGame.marginalAdvFn 0 π 0 0 := fun ⟨i, s⟩ ↦ by
    have hlt : witnessGame.marginalAdvFn i π s 0 < witnessGame.marginalAdvFn i π s 1 := by
      linarith [(witnessGame_marginalAdvFn_sub π i s).2]
    rw [actionSuboptGap_fin2_of_lt_one hlt, (witnessGame_marginalAdvFn_sub π i s).1,
      (witnessGame_marginalAdvFn_sub π 0 0).1]
  rw [StochasticGame.mpgSuboptGap_def]
  simp_rw [hconst]
  rw [inf'_univ_fin2_prod]; simp

private lemma witnessGame_trajectory_one_ge
    (π₀ : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
    {η : ℝ} (hη : 0 ≤ η) (hinit : ∀ i s, 1 / 2 ≤ (π₀ i s 1).toReal) :
    ∀ (k : ℕ) (i s : Fin 2),
      1 / 2 ≤ (witnessGame.mpgNpgTrajectory π₀ η k i s 1).toReal := by
  intro k
  induction k with
  | zero => intro i s; rw [StochasticGame.mpgNpgTrajectory_zero]; exact hinit i s
  | succ k ih =>
    intro i s
    set π_k := witnessGame.mpgNpgTrajectory π₀ η k
    have hmax : ∀ a : Fin 2,
        witnessGame.marginalAdvFn i π_k s a ≤ witnessGame.marginalAdvFn i π_k s 1 := by
      have hgap := (witnessGame_marginalAdvFn_sub π_k i s).2
      exact forall_fin2_pred (fun a ↦
        witnessGame.marginalAdvFn i π_k s a ≤ witnessGame.marginalAdvFn i π_k s 1)
        (by linarith) le_rfl
    have hstep := toReal_expTiltPMF_ge_self_of_max (π_k i s) (witnessGame.marginalAdvFn i π_k s)
      (div_nonneg hη witnessGame.one_sub_γ_pos.le) hmax
    rw [StochasticGame.mpgNpgTrajectory_succ, StochasticGame.mpgNpgStep_apply]
    exact (ih i s).trans hstep

private theorem isNashPolicy_marginalAdvFn_nonpos {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] [∀ j, Fintype (A j)]
    {M : StochasticGame ι S A} {π : DecentralizedPolicy ι S A} (hExplor : M.HasExploration)
    (hNash : M.IsNashPolicy π) (i : ι) (s₀ : S) (a₀ : A i) :
    M.marginalAdvFn i π s₀ a₀ ≤ 0 := by
  classical
  rw [StochasticGame.hasExploration_def] at hExplor
  let π'_i : S → PMF (A i) := fun s ↦ if s = s₀ then PMF.pure a₀ else π i s
  have hdiff_le : M.expectedValueFn i (Function.update π i π'_i) - M.expectedValueFn i π ≤ 0 :=
    sub_nonpos.mpr (StochasticGame.isNashPolicy_iff.mp hNash i π'_i)
  have hpdl := M.expectedEvalValueFn_update_sub_eq (M.r i) M.ρ i π π'_i
  rw [← StochasticGame.expectedValueFn_def, ← StochasticGame.expectedValueFn_def] at hpdl
  have hsum_eq : ∑ s : S, M.stateVisitationFrom M.ρ (Function.update π i π'_i) s *
        ∑ ai : A i, ((π'_i s ai).toReal - (π i s ai).toReal) *
          M.evalMarginalAdvFn (M.r i) i π s ai =
      M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ *
        M.marginalAdvFn i π s₀ a₀ := by
    rw [Finset.sum_eq_single s₀]
    · congr 1
      simp only [π'_i, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
        ← StochasticGame.marginalAdvFn_def, M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero]
      simp [PMF.pure_apply, apply_ite ENNReal.toReal]
    · intro s _ hs; simp [π'_i, hs]
    · intro hs₀; exact (hs₀ (Finset.mem_univ s₀)).elim
  rw [hpdl, hsum_eq] at hdiff_le
  have hpos : 0 < 1 / (1 - M.γ) * M.stateVisitationFrom M.ρ (Function.update π i π'_i) s₀ :=
    mul_pos (div_pos zero_lt_one M.one_sub_γ_pos)
      (hExplor.stateVisitationFrom_pos (Function.update π i π'_i) s₀)
  by_contra hgt
  push Not at hgt
  linarith [mul_pos hpos hgt]

private lemma witnessGame_hasAsymptoticSuboptGap
    {η : ℝ} (hη_pos : 0 < η)
    (hη_le : η ≤ (1 - witnessGame.γ) ^ 2 /
      (2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1)) :
    witnessGame.HasAsymptoticSuboptGap witnessInitPolicy η (57 / 224) := by
  obtain ⟨π_inf, hNash, hTendsto⟩ := witnessGame.exists_nash_tendsto_mpgNpgTrajectory
    isMarkovPotentialGame_witnessGame (fun s a ↦ (witnessPhi_bounds s a).1)
    (fun s a ↦ (witnessPhi_bounds s a).2) zero_lt_one hasExploration_witnessGame.1
    hasIsolatedStationaryPolicies_witnessGame isInteriorPolicy_witnessInitPolicy hη_pos hη_le
  have hExplor := hasExploration_witnessGame.1
  have hStat := hNash.isStationaryPolicy hExplor
  have hπ_inf_0 : ∀ i s : Fin 2, (π_inf i s 0).toReal = 0 := fun i s ↦ by
    have h0 := StochasticGame.isStationaryPolicy_iff.mp hStat i s 0
    have h1_nonpos : witnessGame.marginalAdvFn i π_inf s 1 ≤ 0 :=
      isNashPolicy_marginalAdvFn_nonpos hExplor hNash i s 1
    have hgap := (witnessGame_marginalAdvFn_sub π_inf i s).2
    have ha0_neg : witnessGame.marginalAdvFn i π_inf s 0 < 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_right ha0_neg.ne
  have hπ_inf_1 : ∀ i s : Fin 2, (π_inf i s 1).toReal = 1 := fun i s ↦ by
    linarith [hπ_inf_0 i s, sum_fin2_pmf (π_inf i s)]
  have hD_inf : witnessGame.potentialValue witnessPhi π_inf 1 -
      witnessGame.potentialValue witnessPhi π_inf 0 = 1 / 14 := by
    have heq := (witnessGame_potential_diff_bounds π_inf).1
    dsimp only at heq
    rw [hπ_inf_1 0 1, hπ_inf_1 1 1, hπ_inf_1 0 0, hπ_inf_1 1 0] at heq
    linarith
  have hgap_inf : witnessGame.marginalAdvFn 0 π_inf 0 1 -
      witnessGame.marginalAdvFn 0 π_inf 0 0 = 57 / 224 := by
    rw [(witnessGame_marginalAdvFn_sub π_inf 0 0).1, hD_inf]
    norm_num
  rw [StochasticGame.hasAsymptoticSuboptGap_iff]
  refine ⟨by norm_num, ?_⟩
  simp_rw [witnessGame_mpgSuboptGap_eq]
  rw [← hgap_inf]
  exact (witnessGame.tendsto_marginalAdvFn_of_tendsto_policyToReal 0 hTendsto 0 1).sub
    (witnessGame.tendsto_marginalAdvFn_of_tendsto_policyToReal 0 hTendsto 0 0)

/-- Joint intended-domain non-vacuity witness for `StochasticGame.npg_thm` on the multi-state,
non-identical-reward Markov potential game `witnessGame` starting from `witnessInitPolicy`:
all hypotheses hold simultaneously for every $K \ge 1$ (with $\phi_{\max} = 1$, $c \ge 1/2$, and
$\delta_K \ge 57/256$), yielding the explicit $O(1/K)$ ergodic NE-gap bound. -/
theorem nonvacuity_witnessGame_npg_thm {K : ℕ} (hK : 1 ≤ K) :
    let η := (1 - witnessGame.γ) ^ 2 / (2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1)
    witnessGame.IsMarkovPotentialGame witnessPhi ∧
      (∀ s a, 0 ≤ witnessPhi s a ∧ witnessPhi s a ≤ 1) ∧
      witnessGame.HasExploration ∧
      0 < witnessGame.neGap witnessInitPolicy ∧
      1 / 2 ≤ witnessGame.mpgInfBestActionMass witnessInitPolicy η ∧
      57 / 256 ≤ witnessGame.mpgMinSuboptGap witnessInitPolicy η K ∧
      (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
          witnessGame.neGap (witnessGame.mpgNpgTrajectory witnessInitPolicy η k) ≤
        (2 * witnessGame.mismatchCoeff * 1 / ((K : ℝ) * (1 - witnessGame.γ))) *
          (1 + 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1 /
            (witnessGame.mpgInfBestActionMass witnessInitPolicy η *
              witnessGame.mpgMinSuboptGap witnessInitPolicy η K * (1 - witnessGame.γ))) := by
  intro η
  have hsqn_pos : 0 < Real.sqrt (Fintype.card (Fin 2) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by
    dsimp [η]; have := witnessGame.one_sub_γ_pos; positivity
  have hinit : ∀ i s : Fin 2, 1 / 2 ≤ (witnessInitPolicy i s 1).toReal := fun _ _ ↦ by
    rw [witnessInitPolicy, toReal_mkFin2PMF_half]
  have hc_ge : 1 / 2 ≤ witnessGame.mpgInfBestActionMass witnessInitPolicy η := by
    rw [StochasticGame.mpgInfBestActionMass_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [StochasticGame.mpgBestActionMass_def]
    refine Finset.le_inf' Finset.univ_nonempty _ fun ⟨i, s⟩ _ ↦ ?_
    rw [witnessGame_bestActionMass_eq_toReal_one]
    exact witnessGame_trajectory_one_ge witnessInitPolicy hη_pos.le hinit k i s
  have hδ_ge : 57 / 256 ≤ witnessGame.mpgMinSuboptGap witnessInitPolicy η K := by
    have hK_pos : 0 < K := by omega
    rw [StochasticGame.mpgMinSuboptGap_def]
    simp only [hK_pos, ↓reduceDIte]
    refine Finset.le_inf' _ _ fun k _ ↦ ?_
    rw [witnessGame_mpgSuboptGap_eq]
    exact (witnessGame_marginalAdvFn_sub _ 0 0).2
  exact ⟨isMarkovPotentialGame_witnessGame, witnessPhi_bounds, hasExploration_witnessGame.1,
    neGap_witnessInitPolicy_pos, hc_ge, hδ_ge,
    witnessGame.npg_thm isMarkovPotentialGame_witnessGame (fun s a ↦ (witnessPhi_bounds s a).1)
      (fun s a ↦ (witnessPhi_bounds s a).2) zero_lt_one hasExploration_witnessGame.1
      witnessInitPolicy hK rfl (by linarith) (by linarith)⟩

/-- Joint intended-domain non-vacuity witness for `StochasticGame.npg_thm_lim_of_isolated` and
`StochasticGame.exists_isEpsNashPolicy_of_npg_thm_lim` on `witnessGame` starting from the interior
non-equilibrium policy `witnessInitPolicy` (with $\delta^* = 57/224$). -/
theorem nonvacuity_witnessGame_npg_thm_lim_of_isolated :
    let η := (1 - witnessGame.γ) ^ 2 / (2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1)
    witnessGame.IsMarkovPotentialGame witnessPhi ∧
      witnessGame.HasExploration ∧
      witnessGame.HasIsolatedStationaryPolicies ∧
      IsInteriorPolicy witnessInitPolicy ∧
      0 < witnessGame.neGap witnessInitPolicy ∧
      witnessGame.HasAsymptoticSuboptGap witnessInitPolicy η (57 / 224) ∧
      0 < witnessGame.mpgInfBestActionMass witnessInitPolicy η ∧
      ∃ K' : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ {K : ℕ},
        (2 * witnessGame.mismatchCoeff * 1 / ((1 - witnessGame.γ) * ε)) *
            (1 + 4 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1 /
              (witnessGame.mpgInfBestActionMass witnessInitPolicy η * (57 / 224) *
                (1 - witnessGame.γ)) +
              (K' : ℝ) / (2 * witnessGame.mismatchCoeff)) ≤ (K : ℝ) →
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
              witnessGame.neGap (witnessGame.mpgNpgTrajectory witnessInitPolicy η k) ≤ ε ∧
            ∃ k < K, witnessGame.IsEpsNashPolicy ε
              (witnessGame.mpgNpgTrajectory witnessInitPolicy η k) := by
  intro η
  have hsqn_pos : 0 < Real.sqrt (Fintype.card (Fin 2) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hη_pos : 0 < η := by
    dsimp [η]; have := witnessGame.one_sub_γ_pos; positivity
  have hLim := witnessGame_hasAsymptoticSuboptGap hη_pos le_rfl
  obtain ⟨hc, _⟩ := witnessGame.npg_thm_lim_of_isolated isMarkovPotentialGame_witnessGame
    (fun s a ↦ (witnessPhi_bounds s a).1) (fun s a ↦ (witnessPhi_bounds s a).2) zero_lt_one
    hasExploration_witnessGame.1 hasIsolatedStationaryPolicies_witnessGame
    isInteriorPolicy_witnessInitPolicy rfl hLim
  exact ⟨isMarkovPotentialGame_witnessGame, hasExploration_witnessGame.1,
    hasIsolatedStationaryPolicies_witnessGame, isInteriorPolicy_witnessInitPolicy,
    neGap_witnessInitPolicy_pos, hLim, hc,
    witnessGame.exists_isEpsNashPolicy_of_npg_thm_lim isMarkovPotentialGame_witnessGame
      (fun s a ↦ (witnessPhi_bounds s a).1) (fun s a ↦ (witnessPhi_bounds s a).2) zero_lt_one
      hasExploration_witnessGame.1 rfl hc hLim⟩

/-- Joint intended-domain non-vacuity witness for `StochasticGame.thm_gen_mpg_of_isolated` and
`StochasticGame.exists_isEpsNashPolicy_of_thm_gen_mpg` on `witnessGame` starting from
`witnessInitPolicy` (with $\delta^* = 57/224$). -/
theorem nonvacuity_witnessGame_thm_gen_mpg_of_isolated :
    let η := (1 - witnessGame.γ) ^ 2 /
      (4 * (Fintype.card (Fin 2) : ℝ) * witnessGame.mismatchCoeff ^ 3 *
        (maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) : ℝ))
    witnessGame.IsGeneralMarkovPotentialGame (witnessGame.potentialValue witnessPhi) ∧
      witnessGame.HasExploration ∧
      witnessGame.HasIsolatedStationaryPolicies ∧
      IsInteriorPolicy witnessInitPolicy ∧
      0 < witnessGame.neGap witnessInitPolicy ∧
      witnessGame.HasAsymptoticSuboptGap witnessInitPolicy η (57 / 224) ∧
      0 < witnessGame.mpgInfBestActionMass witnessInitPolicy η ∧
      ∃ K' : ℕ, ∀ {ε : ℝ}, 0 < ε → ∀ {K : ℕ},
        (2 * witnessGame.mismatchCoeff * 1 / ((1 - witnessGame.γ) * ε)) *
            (1 + 8 * (Fintype.card (Fin 2) : ℝ) * witnessGame.mismatchCoeff ^ 3 *
                (maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) : ℝ) /
              (witnessGame.mpgInfBestActionMass witnessInitPolicy η * (57 / 224) *
                (1 - witnessGame.γ)) +
              (K' : ℝ) / (2 * witnessGame.mismatchCoeff)) ≤ (K : ℝ) →
          (1 / (K : ℝ)) * ∑ k ∈ Finset.range K,
              witnessGame.neGap (witnessGame.mpgNpgTrajectory witnessInitPolicy η k) ≤ ε ∧
            ∃ k < K, witnessGame.IsEpsNashPolicy ε
              (witnessGame.mpgNpgTrajectory witnessInitPolicy η k) := by
  intro η
  have hExplor := hasExploration_witnessGame.1
  have hm_ge : 1 ≤ witnessGame.mismatchCoeff := witnessGame.one_le_mismatchCoeff hExplor
  have hm_pos : 0 < witnessGame.mismatchCoeff := witnessGame.mismatchCoeff_pos hExplor
  have hn_pos : 0 < (Fintype.card (Fin 2) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hamax_pos : 0 < (maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) : ℝ) := by
    exact_mod_cast one_le_maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2)
  have hγ_pos := witnessGame.one_sub_γ_pos
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ (1 - witnessGame.γ) ^ 2 /
      (2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1) := by
    have hsqn_lt : Real.sqrt (Fintype.card (Fin 2) : ℝ) < 2 := by
      have h2 : (Fintype.card (Fin 2) : ℝ) = 2 := by norm_num
      rw [h2, Real.sqrt_lt' (by norm_num)]; norm_num
    have hamax_ge : (1 : ℝ) ≤ maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) := by
      exact_mod_cast one_le_maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2)
    have hn_ge : (2 : ℝ) ≤ Fintype.card (Fin 2) := by norm_num
    have hm3_ge : 1 ≤ witnessGame.mismatchCoeff ^ 3 := one_le_pow₀ hm_ge
    have hden_le : 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1 ≤
        4 * (Fintype.card (Fin 2) : ℝ) * witnessGame.mismatchCoeff ^ 3 *
          (maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) : ℝ) := by
      have h1 : 4 * (Fintype.card (Fin 2) : ℝ) * 1 * 1 ≤
          4 * (Fintype.card (Fin 2) : ℝ) * witnessGame.mismatchCoeff ^ 3 *
            (maxActionCard (Fin 2) (fun _ : Fin 2 ↦ Fin 2) : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hm3_ge (by positivity)) hamax_ge
          zero_le_one (by positivity)
      linarith
    exact div_le_div_of_nonneg_left (sq_nonneg _)
      (by positivity : 0 < 2 * Real.sqrt (Fintype.card (Fin 2) : ℝ) * 1) hden_le
  have hLim := witnessGame_hasAsymptoticSuboptGap hη_pos hη_le
  have hMPG := isMarkovPotentialGame_witnessGame.isGeneralMarkovPotentialGame
  have hΦ0 : ∀ π' s, 0 ≤ witnessGame.potentialValue witnessPhi π' s := fun π' s ↦
    witnessGame.potentialValue_nonneg (fun s' a ↦ (witnessPhi_bounds s' a).1) π' s
  have hΦ1 : ∀ π' s, witnessGame.potentialValue witnessPhi π' s ≤ 1 / (1 - witnessGame.γ) :=
    fun π' s ↦ witnessGame.potentialValue_le (fun s' a ↦ (witnessPhi_bounds s' a).2) π' s
  obtain ⟨hc, _⟩ := witnessGame.thm_gen_mpg_of_isolated hMPG hΦ0 hΦ1 hExplor
    hasIsolatedStationaryPolicies_witnessGame isInteriorPolicy_witnessInitPolicy rfl hLim
  exact ⟨hMPG, hExplor, hasIsolatedStationaryPolicies_witnessGame,
    isInteriorPolicy_witnessInitPolicy, neGap_witnessInitPolicy_pos, hLim, hc,
    witnessGame.exists_isEpsNashPolicy_of_thm_gen_mpg hMPG hΦ0 hΦ1 zero_lt_one hExplor rfl hc
      hLim⟩

/-! ## Section 3: Case-1 Statement-Discrepancy Counterexamples and Sharpness Lemmas -/

/-- Counterexample showing that for a nontrivial potential such as `scaledAppendixEPotential`,
the zero reward function does not belong to `potentialRewardClass scaledAppendixEPotential 0`.
This exhibits that $\mathcal{R}_i$ in `lem:potential-func` (`neurips_2023.tex:1065`) is a proper
affine coset of `dummyRewardSubspace`, not a linear subspace. -/
theorem not_zero_mem_potentialRewardClass_scaledAppendixEPotential :
    ¬ ((fun _ : JointAction (fun _ : Fin 2 ↦ Fin 2) ↦ (0 : ℝ)) ∈
        potentialRewardClass scaledAppendixEPotential 0) := by
  rw [mem_potentialRewardClass_iff]
  rintro ⟨g, hg⟩
  let a0 : JointAction (fun _ : Fin 2 ↦ Fin 2) := fun _ ↦ 0
  let a1 : JointAction (fun _ : Fin 2 ↦ Fin 2) := fun i ↦ if i = 0 then 1 else 0
  have hother : otherAction a1 0 = otherAction a0 0 := by
    ext ⟨j, hj⟩
    rcases fin2_eq_zero_or_one j with rfl | rfl
    · contradiction
    · simp [otherAction_apply, a1, a0, one_ne_zero]
  have h0 := hg a0
  have h1 := hg a1
  rw [hother] at h1
  rw [scaledAppendixEPotential_def, appendixEPotential_def] at h0
  rw [scaledAppendixEPotential_def, appendixEPotential_def] at h1
  simp only [a0, a1, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  linarith

private noncomputable def suboptP1 (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) : ℝ :=
  (if a 0 = 1 then (1 / 2 : ℝ) else 0) + (if a 1 = 1 then 1 / 2 else 0)

private lemma suboptP1_bounds (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    0 ≤ suboptP1 a ∧ suboptP1 a ≤ 1 := by
  dsimp only [suboptP1]
  by_cases h0 : a 0 = 1 <;> by_cases h1 : a 1 = 1 <;> simp [h0, h1] <;> norm_num

/-- Concrete $2$-player, $2$-state, $2$-action identical-interest Markov potential game with
additive transition $P(1 \mid s, \mathbf{a}) = \frac{1}{2}(\mathbf{1}_{a_0=1} +
\mathbf{1}_{a_1=1})$,
rewards $r_i(s, \mathbf{a}) = \mathbf{1}_{s=1} \in \{0, 1\}$, discount $\gamma = 19/20$, and uniform
initial distribution $\rho = (1/2, 1/2)$, satisfying `HasIsolatedStationaryPolicies` and exhibiting
a suboptimality gap $\delta^0 = 95 / 48 > 1$ at `suboptCounterPolicy`. -/
noncomputable def suboptCounterGame : StochasticGame (Fin 2) (Fin 2) (fun _ ↦ Fin 2) where
  P _ a := mkFin2PMF (suboptP1 a) (suboptP1_bounds a).1 (suboptP1_bounds a).2
  r _ s _ := if s = 1 then 1 else 0
  hr_nonneg _ s _ := by split_ifs <;> norm_num
  hr_le_one _ s _ := by split_ifs <;> norm_num
  γ := 19 / 20
  hγ_pos := by norm_num
  hγ_lt_one := by norm_num
  ρ := mkFin2PMF (1 / 2) (by norm_num) (by norm_num)

private lemma suboptCounterGame_P_zero (s : Fin 2)
    (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    (suboptCounterGame.P s a 0).toReal = 1 - suboptP1 a :=
  toReal_mkFin2PMF_zero (suboptP1_bounds a).1 (suboptP1_bounds a).2

private lemma suboptCounterGame_P_one (s : Fin 2)
    (a : JointAction (fun _ : Fin 2 ↦ Fin 2)) :
    (suboptCounterGame.P s a 1).toReal = suboptP1 a :=
  toReal_mkFin2PMF_one (suboptP1_bounds a).1 (suboptP1_bounds a).2

/-- Strictly interior non-equilibrium initial policy for `suboptCounterGame`: $(9/10, 1/10)$ at
state $0$ and $(1/10, 9/10)$ at state $1$. -/
noncomputable def suboptCounterPolicy :
    DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2) :=
  fun _ s ↦ if s = 0 then mkFin2PMF (1 / 10) (by norm_num) (by norm_num)
    else mkFin2PMF (9 / 10) (by norm_num) (by norm_num)

private lemma isInteriorPolicy_suboptCounterPolicy : IsInteriorPolicy suboptCounterPolicy := by
  rw [isInteriorPolicy_iff]
  intro i s a
  rcases fin2_eq_zero_or_one s with rfl | rfl <;>
    rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    simp [suboptCounterPolicy, toReal_mkFin2PMF_zero, toReal_mkFin2PMF_one] <;> norm_num

private lemma suboptCounterGame_value_diff_bounds
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) :
    let D := suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0
    let y := ((π 0 1 1).toReal + (π 1 1 1).toReal -
      ((π 0 0 1).toReal + (π 1 0 1).toReal)) / 2
    (1 - (19 / 20 : ℝ) * y) * D = 1 ∧ (20 / 39 : ℝ) ≤ D := by
  intro D y
  have hrow : ∀ s : Fin 2, suboptCounterGame.valueFn 0 π s =
      (if s = 1 then (1 : ℝ) else 0) + (19 / 20) * (suboptCounterGame.valueFn 0 π 0 +
        (((π 0 s 1).toReal + (π 1 s 1).toReal) / 2) * D) := by
    intro s
    have hbell := suboptCounterGame.evalValueFn_eq_bellman (suboptCounterGame.r 0) π s
    rw [← StochasticGame.valueFn_def] at hbell
    rw [hbell, sum_jointAction_fin2]
    have hterm : ∀ (x y : Fin 2),
        (jointPolicy π s (fun i ↦ if i = 0 then x else y)).toReal =
          (π 0 s x).toReal * (π 1 s y).toReal := fun x y ↦ by
      rw [jointPolicy_apply, Fin.prod_univ_two, ENNReal.toReal_mul]; rfl
    have hinner : ∀ a : JointAction (fun _ : Fin 2 ↦ Fin 2),
        suboptCounterGame.r 0 s a + suboptCounterGame.γ * ∑ t : Fin 2,
            (suboptCounterGame.P s a t).toReal * suboptCounterGame.valueFn 0 π t =
          (if s = 1 then (1 : ℝ) else 0) + (19 / 20) *
            (suboptCounterGame.valueFn 0 π 0 + suboptP1 a * D) := fun a ↦ by
      rw [Fin.sum_univ_two, suboptCounterGame_P_zero, suboptCounterGame_P_one]
      have hr : suboptCounterGame.r 0 s a = if s = 1 then 1 else 0 := rfl
      have hγ : suboptCounterGame.γ = 19 / 20 := rfl
      rw [hr, hγ]
      dsimp only [D]
      ring
    simp_rw [hinner, hterm]
    have h00 : (π 0 s 0).toReal = 1 - (π 0 s 1).toReal := by linarith [sum_fin2_pmf (π 0 s)]
    have h10 : (π 1 s 0).toReal = 1 - (π 1 s 1).toReal := by linarith [sum_fin2_pmf (π 1 s)]
    rw [h00, h10]
    simp only [suboptP1, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
    ring
  have hv0 := hrow 0
  have hv1 := hrow 1
  simp only [Fin.isValue, zero_ne_one, ↓reduceIte] at hv0 hv1
  have heq : (1 - (19 / 20 : ℝ) * y) * D = 1 := by
    dsimp only [D, y] at hv0 hv1 ⊢
    linarith
  have hy_lb : -1 ≤ y := by
    have h00 : (π 0 0 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 0 0), (ENNReal.toReal_nonneg : 0 ≤ (π 0 0 0).toReal)]
    have h10 : (π 1 0 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 1 0), (ENNReal.toReal_nonneg : 0 ≤ (π 1 0 0).toReal)]
    have h01 : 0 ≤ (π 0 1 1).toReal := ENNReal.toReal_nonneg
    have h11 : 0 ≤ (π 1 1 1).toReal := ENNReal.toReal_nonneg
    dsimp only [y]; linarith
  have hy_ub : y ≤ 1 := by
    have h01 : (π 0 1 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 0 1), (ENNReal.toReal_nonneg : 0 ≤ (π 0 1 0).toReal)]
    have h11 : (π 1 1 1).toReal ≤ 1 := by
      linarith [sum_fin2_pmf (π 1 1), (ENNReal.toReal_nonneg : 0 ≤ (π 1 1 0).toReal)]
    have h00 : 0 ≤ (π 0 0 1).toReal := ENNReal.toReal_nonneg
    have h10 : 0 ≤ (π 1 0 1).toReal := ENNReal.toReal_nonneg
    dsimp only [y]; linarith
  have hden_pos : 0 < 1 - (19 / 20 : ℝ) * y := by linarith
  have hden_le : 1 - (19 / 20 : ℝ) * y ≤ 39 / 20 := by linarith
  have hD_pos : 0 < D := by nlinarith
  have hD_lb : 20 / 39 ≤ D := by nlinarith
  exact ⟨heq, hD_lb⟩

private lemma suboptCounterGame_marginalAdvFn_sub
    (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)) (i s : Fin 2) :
    suboptCounterGame.marginalAdvFn i π s 1 - suboptCounterGame.marginalAdvFn i π s 0 =
      (19 / 40 : ℝ) * (suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0) ∧
      (19 / 78 : ℝ) ≤
        suboptCounterGame.marginalAdvFn i π s 1 - suboptCounterGame.marginalAdvFn i π s 0 := by
  have hval_eq : suboptCounterGame.valueFn i π = suboptCounterGame.valueFn 0 π := by
    have hri : suboptCounterGame.r i = suboptCounterGame.r 0 := rfl
    rw [StochasticGame.valueFn_def, StochasticGame.valueFn_def, hri]
  have hq_elt : ∀ a : JointAction (fun _ : Fin 2 ↦ Fin 2),
      suboptCounterGame.qFn i π s a =
        (if s = 1 then (1 : ℝ) else 0) + (19 / 20) * (suboptCounterGame.valueFn 0 π 0 +
          suboptP1 a * (suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0)) :=
    fun a ↦ by
      rw [StochasticGame.qFn_def, StochasticGame.evalQFn_apply, Fin.sum_univ_two,
        ← StochasticGame.valueFn_def, hval_eq, suboptCounterGame_P_zero, suboptCounterGame_P_one]
      have hr : suboptCounterGame.r i s a = if s = 1 then 1 else 0 := rfl
      have hγ : suboptCounterGame.γ = 19 / 20 := rfl
      rw [hr, hγ]
      ring
  have heq : suboptCounterGame.marginalAdvFn i π s 1 - suboptCounterGame.marginalAdvFn i π s 0 =
      (19 / 40 : ℝ) * (suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0) := by
    rw [suboptCounterGame.marginalAdvFn_eq_sub_valueFn,
      suboptCounterGame.marginalAdvFn_eq_sub_valueFn]
    simp_rw [StochasticGame.marginalQFn_def, StochasticGame.evalMarginalQFn_def,
      ← StochasticGame.qFn_def]
    rcases fin2_eq_zero_or_one i with rfl | rfl
    · rw [sum_otherAction_fin2_zero, sum_otherAction_fin2_zero]
      simp_rw [otherPMF_fin2_zero, hq_elt]
      have hsum : (π 1 s 0).toReal + (π 1 s 1).toReal = 1 := sum_fin2_pmf (π 1 s)
      simp only [suboptP1, insertAction_def, Fin.isValue, ↓reduceDIte, zero_ne_one,
        one_ne_zero, ↓reduceIte]
      linear_combination ((19 / 40 : ℝ) *
        (suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0)) * hsum
    · rw [sum_otherAction_fin2_one, sum_otherAction_fin2_one]
      simp_rw [otherPMF_fin2_one, hq_elt]
      have hsum : (π 0 s 0).toReal + (π 0 s 1).toReal = 1 := sum_fin2_pmf (π 0 s)
      simp only [suboptP1, insertAction_def, Fin.isValue, ↓reduceDIte, zero_ne_one, ↓reduceIte]
      linear_combination ((19 / 40 : ℝ) *
        (suboptCounterGame.valueFn 0 π 1 - suboptCounterGame.valueFn 0 π 0)) * hsum
  have hD_lb := (suboptCounterGame_value_diff_bounds π).2
  exact ⟨heq, by linarith⟩

private lemma hasIsolatedStationaryPolicies_suboptCounterGame :
    suboptCounterGame.HasIsolatedStationaryPolicies := by
  have hpure : ∀ (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2)),
      suboptCounterGame.IsStationaryPolicy π →
        ∀ (i s a : Fin 2), (π i s a).toReal = 0 ∨ (π i s a).toReal = 1 := by
    intro π hstat i s a
    have h0 := StochasticGame.isStationaryPolicy_iff.mp hstat i s 0
    have h1 := StochasticGame.isStationaryPolicy_iff.mp hstat i s 1
    have hsum_p : (π i s 0).toReal + (π i s 1).toReal = 1 := sum_fin2_pmf (π i s)
    have hgap := (suboptCounterGame_marginalAdvFn_sub π i s).2
    have hor : (π i s 0).toReal = 0 ∨ (π i s 1).toReal = 0 := by
      rcases mul_eq_zero.mp h0 with hp0 | ha0
      · exact Or.inl hp0
      · rcases mul_eq_zero.mp h1 with hp1 | ha1
        · exact Or.inr hp1
        · exfalso; linarith
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · rcases hor with h0z | h1z
      · exact Or.inl h0z
      · exact Or.inr (by linarith)
    · rcases hor with h0z | h1z
      · exact Or.inr (by linarith)
      · exact Or.inl h1z
  rw [StochasticGame.hasIsolatedStationaryPolicies_iff]
  intro π hπ
  refine ⟨1, zero_lt_one, fun π' hπ' hdist ↦ ?_⟩
  apply policyToReal_injective
  funext i s a
  simp only [policyToReal_apply]
  have h1 := hdist i s a
  rcases hpure π hπ i s a with ha | ha <;> rcases hpure π' hπ' i s a with ha' | ha' <;>
    rw [ha, ha'] at h1 ⊢ <;> norm_num at h1

/-- Counterexample to the claim $\delta^k, \delta_K \in (0, 1)$ in `NPG_thm`
(`neurips_2023.tex:533`): on the $[0, 1]$-reward Markov potential game `suboptCounterGame`
satisfying uniform exploration and `HasIsolatedStationaryPolicies`, initialized at the strictly
interior non-equilibrium policy `suboptCounterPolicy`, the initial suboptimality gap equals
$\delta^0 = 95 / 48 > 1$, so `mpgMinSuboptGap _ η 1 = 95 / 48 > 1` for every step size $\eta$. -/
theorem exists_mpgMinSuboptGap_gt_one (η : ℝ) :
    suboptCounterGame.IsMarkovPotentialGame (fun s _ ↦ if s = 1 then 1 else 0) ∧
      suboptCounterGame.HasExploration ∧
      suboptCounterGame.HasIsolatedStationaryPolicies ∧
      IsInteriorPolicy suboptCounterPolicy ∧
      0 < suboptCounterGame.neGap suboptCounterPolicy ∧
      1 < suboptCounterGame.mpgSuboptGap suboptCounterPolicy ∧
      1 < suboptCounterGame.mpgMinSuboptGap suboptCounterPolicy η 1 := by
  have hMPG : suboptCounterGame.IsMarkovPotentialGame (fun s _ ↦ if s = 1 then 1 else 0) := by
    rw [StochasticGame.isMarkovPotentialGame_iff]
    intro i s π π'_i
    have hr : suboptCounterGame.r i = fun s _ ↦ if s = 1 then 1 else 0 := rfl
    rw [StochasticGame.valueFn_def, StochasticGame.valueFn_def, hr,
      ← StochasticGame.potentialValue_def, ← StochasticGame.potentialValue_def]
  have hExplor : suboptCounterGame.HasExploration := by
    rw [StochasticGame.hasExploration_iff_exists_pos_le]
    refine ⟨1 / 40, by norm_num, fun π s ↦ ?_⟩
    rw [StochasticGame.stateVisitation_def]
    have hlow := suboptCounterGame.mul_init_le_stateVisitationFrom suboptCounterGame.ρ π s
    have hρ : (suboptCounterGame.ρ s).toReal = 1 / 2 := toReal_mkFin2PMF_half s
    have hγ : suboptCounterGame.γ = 19 / 20 := rfl
    rw [hρ, hγ] at hlow
    linarith
  have hD_eq : suboptCounterGame.valueFn 0 suboptCounterPolicy 1 -
      suboptCounterGame.valueFn 0 suboptCounterPolicy 0 = 25 / 6 := by
    have heq := (suboptCounterGame_value_diff_bounds suboptCounterPolicy).1
    dsimp only at heq
    have hp0 : (suboptCounterPolicy 0 0 1).toReal = 1 / 10 ∧
        (suboptCounterPolicy 1 0 1).toReal = 1 / 10 := by
      simp [suboptCounterPolicy, toReal_mkFin2PMF_one]
    have hp1 : (suboptCounterPolicy 0 1 1).toReal = 9 / 10 ∧
        (suboptCounterPolicy 1 1 1).toReal = 9 / 10 := by
      simp [suboptCounterPolicy, one_ne_zero, toReal_mkFin2PMF_one]
    rw [hp0.1, hp0.2, hp1.1, hp1.2] at heq
    linarith
  have hdiff_adv : ∀ i s : Fin 2,
      suboptCounterGame.marginalAdvFn i suboptCounterPolicy s 1 -
        suboptCounterGame.marginalAdvFn i suboptCounterPolicy s 0 = 95 / 48 := fun i s ↦ by
    rw [(suboptCounterGame_marginalAdvFn_sub suboptCounterPolicy i s).1, hD_eq]
    norm_num
  have hgap_is : ∀ i s : Fin 2,
      actionSuboptGap (suboptCounterGame.marginalAdvFn i suboptCounterPolicy s) = 95 / 48 :=
    fun i s ↦ by
      have hlt : suboptCounterGame.marginalAdvFn i suboptCounterPolicy s 0 <
          suboptCounterGame.marginalAdvFn i suboptCounterPolicy s 1 := by
        linarith [hdiff_adv i s]
      rw [actionSuboptGap_fin2_of_lt_one hlt, hdiff_adv i s]
  have hsub_eq : suboptCounterGame.mpgSuboptGap suboptCounterPolicy = 95 / 48 := by
    rw [StochasticGame.mpgSuboptGap_def, inf'_univ_fin2_prod]
    simp only [hgap_is, min_self]
  have hmin_eq : suboptCounterGame.mpgMinSuboptGap suboptCounterPolicy η 1 = 95 / 48 := by
    rw [StochasticGame.mpgMinSuboptGap_def]
    simp [Finset.range_one, hsub_eq]
  have hne : 0 < suboptCounterGame.neGap suboptCounterPolicy := by
    let π'_0 : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.pure 1
    have hle := suboptCounterGame.expectedValueFn_update_sub_le_neGap 0 suboptCounterPolicy π'_0
    have hpdl := suboptCounterGame.expectedEvalValueFn_update_sub_eq
      (suboptCounterGame.r 0) suboptCounterGame.ρ 0 suboptCounterPolicy π'_0
    rw [← StochasticGame.expectedValueFn_def, ← StochasticGame.expectedValueFn_def] at hpdl
    have hinner : ∀ s : Fin 2,
        19 / 96 ≤ ∑ ai : Fin 2, ((π'_0 s ai).toReal - (suboptCounterPolicy 0 s ai).toReal) *
          suboptCounterGame.evalMarginalAdvFn (suboptCounterGame.r 0) 0
            suboptCounterPolicy s ai := fun s ↦ by
      have hgap := hdiff_adv 0 s
      rw [Fin.sum_univ_two]
      simp only [π'_0, PMF.pure_apply, zero_ne_one, ↓reduceIte, ENNReal.toReal_zero,
        ENNReal.toReal_one, ← StochasticGame.marginalAdvFn_def]
      rcases fin2_eq_zero_or_one s with rfl | rfl
      · have hp0 : (suboptCounterPolicy 0 0 0).toReal = 9 / 10 := by
          simp [suboptCounterPolicy, toReal_mkFin2PMF_zero]; norm_num
        have hp1 : (suboptCounterPolicy 0 0 1).toReal = 1 / 10 := by
          simp [suboptCounterPolicy, toReal_mkFin2PMF_one]
        rw [hp0, hp1]; linarith
      · have hp0 : (suboptCounterPolicy 0 1 0).toReal = 1 / 10 := by
          simp [suboptCounterPolicy, one_ne_zero, toReal_mkFin2PMF_zero]; norm_num
        have hp1 : (suboptCounterPolicy 0 1 1).toReal = 9 / 10 := by
          simp [suboptCounterPolicy, one_ne_zero, toReal_mkFin2PMF_one]
        rw [hp0, hp1]; linarith
    have hsum_ge : 19 / 96 ≤ ∑ s : Fin 2,
        suboptCounterGame.stateVisitationFrom suboptCounterGame.ρ
          (Function.update suboptCounterPolicy 0 π'_0) s *
          ∑ ai : Fin 2, ((π'_0 s ai).toReal - (suboptCounterPolicy 0 s ai).toReal) *
            suboptCounterGame.evalMarginalAdvFn (suboptCounterGame.r 0) 0
              suboptCounterPolicy s ai := by
      calc (19 / 96 : ℝ)
          = ∑ s : Fin 2, suboptCounterGame.stateVisitationFrom suboptCounterGame.ρ
              (Function.update suboptCounterPolicy 0 π'_0) s * (19 / 96) := by
            rw [← Finset.sum_mul, suboptCounterGame.sum_stateVisitationFrom_eq_one, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hinner s)
              (suboptCounterGame.stateVisitationFrom_nonneg _ _ s)
    have hγ : 1 / (1 - suboptCounterGame.γ) = 20 := by
      have : suboptCounterGame.γ = 19 / 20 := rfl; rw [this]; norm_num
    rw [hpdl, hγ] at hle
    linarith
  exact ⟨hMPG, hExplor, hasIsolatedStationaryPolicies_suboptCounterGame,
    isInteriorPolicy_suboptCounterPolicy, hne, by linarith, by linarith⟩

/-- Boundary sharpness lemma for `mpgInfBestActionMass_lt_one_of_isInteriorPolicy` (`NPG_thm`,
`neurips_2023.tex:531`): under the paper's standing softmax interiority and $\delta^0 > 0$
assumptions, $c < 1$ holds automatically (`mpgInfBestActionMass_lt_one_of_isInteriorPolicy`),
whereas dropping interiority by initializing at the pure optimal policy `fun _ _ ↦ PMF.pure 1` of
`witnessGame` yields $c = 1$ even though $\delta^k = 57/224 > 0$ for all $k$. -/
theorem exists_mpgInfBestActionMass_eq_one_pure (η : ℝ) :
    let π_pure : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2) := fun _ _ ↦ PMF.pure 1
    witnessGame.mpgInfBestActionMass π_pure η = 1 ∧
      ∀ k : ℕ, witnessGame.mpgSuboptGap (witnessGame.mpgNpgTrajectory π_pure η k) = 57 / 224 := by
  intro π_pure
  have hmass : ∀ π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2),
      witnessGame.mpgBestActionMass π =
        min (min ((π 0 0 1).toReal) ((π 0 1 1).toReal))
          (min ((π 1 0 1).toReal) ((π 1 1 1).toReal)) := fun π ↦ by
    rw [StochasticGame.mpgBestActionMass_def, inf'_univ_fin2_prod]
    simp_rw [witnessGame_bestActionMass_eq_toReal_one]
  have hfixed : ∀ k : ℕ, witnessGame.mpgNpgTrajectory π_pure η k = π_pure := by
    intro k
    induction k with
    | zero => rw [StochasticGame.mpgNpgTrajectory_zero]
    | succ k ih =>
      rw [StochasticGame.mpgNpgTrajectory_succ, ih]
      funext i s
      rw [StochasticGame.mpgNpgStep_apply]
      ext a
      rw [expTiltPMF_apply]
      rcases fin2_eq_zero_or_one a with rfl | rfl
      · simp [expTiltWeight_def, π_pure]
      · have hp0 : (π_pure i s 0).toReal = 0 := by simp [π_pure]
        have hp1 : (π_pure i s 1).toReal = 1 := by simp [π_pure]
        have hZ : expTiltNorm (π_pure i s) (witnessGame.marginalAdvFn i π_pure s)
            (η / (1 - witnessGame.γ)) =
            Real.exp (η / (1 - witnessGame.γ) * witnessGame.marginalAdvFn i π_pure s 1) := by
          rw [expTiltNorm_def, Fin.sum_univ_two, hp0, hp1]; ring
        rw [expTiltWeight_def, hZ, hp1, one_mul, div_self (Real.exp_pos _).ne', ENNReal.ofReal_one]
        simp [π_pure]
  have hc1 : witnessGame.mpgInfBestActionMass π_pure η = 1 := by
    rw [StochasticGame.mpgInfBestActionMass_def]
    have hconst : ∀ k : ℕ,
        witnessGame.mpgBestActionMass (witnessGame.mpgNpgTrajectory π_pure η k) = 1 := fun k ↦ by
      rw [hfixed k, hmass]; simp [π_pure]
    have hrange : (Set.range fun k : ℕ ↦
        witnessGame.mpgBestActionMass (witnessGame.mpgNpgTrajectory π_pure η k)) = {1} := by
      ext x; simp [hconst]
    rw [hrange, csInf_singleton]
  have hD : witnessGame.potentialValue witnessPhi π_pure 1 -
      witnessGame.potentialValue witnessPhi π_pure 0 = 1 / 14 := by
    have heq := (witnessGame_potential_diff_bounds π_pure).1
    have h1 : ∀ i s : Fin 2, (π_pure i s 1).toReal = 1 := fun _ _ ↦ by simp [π_pure]
    dsimp only at heq
    simp only [h1] at heq
    linarith
  have hδ : ∀ k : ℕ,
      witnessGame.mpgSuboptGap (witnessGame.mpgNpgTrajectory π_pure η k) = 57 / 224 := fun k ↦ by
    rw [hfixed k, witnessGame_mpgSuboptGap_eq, (witnessGame_marginalAdvFn_sub π_pure 0 0).1, hD]
    norm_num
  exact ⟨hc1, hδ⟩

/-- Boundary sharpness lemma for `mpgInfBestActionMass_lt_one_of_isInteriorPolicy` (`NPG_thm`,
`neurips_2023.tex:531`): under the paper's standing softmax interiority and $\delta^0 > 0$
assumptions, $c < 1$ holds automatically (`mpgInfBestActionMass_lt_one_of_isInteriorPolicy`),
whereas dropping $\delta^0 > 0$ via constant rewards (`r ≡ 0`, where every action is optimal) allows
$c = 1$ even at the strictly interior policy `witnessInitPolicy`. -/
theorem exists_mpgInfBestActionMass_eq_one_interior (η : ℝ) :
    let M : StochasticGame (Fin 2) (Fin 2) (fun _ ↦ Fin 2) :=
      { P := witnessGame.P
        r := fun _ _ _ ↦ 0
        hr_nonneg := fun _ _ _ ↦ le_rfl
        hr_le_one := fun _ _ _ ↦ zero_le_one
        γ := 1 / 2
        hγ_pos := by norm_num
        hγ_lt_one := by norm_num
        ρ := witnessGame.ρ }
    M.HasExploration ∧ IsInteriorPolicy witnessInitPolicy ∧
      M.mpgInfBestActionMass witnessInitPolicy η = 1 := by
  intro M
  have hExplor : M.HasExploration := by
    rw [StochasticGame.hasExploration_iff_exists_pos_le]
    refine ⟨1 / 4, by norm_num, fun π s ↦ ?_⟩
    rw [StochasticGame.stateVisitation_def]
    have hlow := M.mul_init_le_stateVisitationFrom M.ρ π s
    have hρ : (M.ρ s).toReal = 1 / 2 := toReal_mkFin2PMF_half s
    have hγ : M.γ = 1 / 2 := rfl
    rw [hρ, hγ] at hlow
    linarith
  have hval0 : ∀ (i : Fin 2) (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
      (s : Fin 2), M.valueFn i π s = 0 := fun i π s ↦ by
    rw [StochasticGame.valueFn_def]
    exact le_antisymm
      (by simpa only [zero_div] using M.evalValueFn_le (B := 0) (fun _ _ ↦ le_rfl) π s)
      (M.evalValueFn_nonneg (fun _ _ ↦ le_rfl) π s)
  have hadv0 : ∀ (i : Fin 2) (π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2))
      (s a : Fin 2), M.marginalAdvFn i π s a = 0 := fun i π s a ↦ by
    rw [StochasticGame.marginalAdvFn_def, StochasticGame.evalMarginalAdvFn_def]
    refine Finset.sum_eq_zero fun a_neg _ ↦ ?_
    rw [← StochasticGame.advFn_def, StochasticGame.advFn_apply, StochasticGame.qFn_def,
      StochasticGame.evalQFn_apply, ← StochasticGame.valueFn_def, hval0]
    have hr : M.r i s (insertAction a a_neg) = 0 := rfl
    simp [hr, hval0]
  have hmass : ∀ π : DecentralizedPolicy (Fin 2) (Fin 2) (fun _ ↦ Fin 2),
      M.mpgBestActionMass π = 1 := fun π ↦ by
    rw [StochasticGame.mpgBestActionMass_def, inf'_univ_fin2_prod]
    have hloc : ∀ i s : Fin 2, bestActionMass (π i s) (M.marginalAdvFn i π s) = 1 := fun i s ↦ by
      have harg : argmaxActions (M.marginalAdvFn i π s) = Finset.univ := by
        ext a
        have hm : maxActionVal (M.marginalAdvFn i π s) = 0 := by
          simp [maxActionVal_def, hadv0]
        simp [mem_argmaxActions_iff, hm, hadv0]
      rw [bestActionMass_def, harg, PMF.sum_toReal_eq_one]
    simp [hloc]
  have hc1 : M.mpgInfBestActionMass witnessInitPolicy η = 1 := by
    rw [StochasticGame.mpgInfBestActionMass_def]
    have hrange : (Set.range fun k : ℕ ↦
        M.mpgBestActionMass (M.mpgNpgTrajectory witnessInitPolicy η k)) = {1} := by
      ext x; simp [hmass]
    rw [hrange, csInf_singleton]
  exact ⟨hExplor, isInteriorPolicy_witnessInitPolicy, hc1⟩

/-- Sharp characterization restoring $c \in (0, 1)$ in `NPG_thm` (`neurips_2023.tex:531`):
whenever the initial policy $\pi_0$ is strictly interior and `0 < M.mpgSuboptGap π₀` (every agent
and state has at least one suboptimal action), the trajectory infimum optimal-action probability
mass satisfies `M.mpgInfBestActionMass π₀ η < 1` (and for `witnessGame` initialized at
`witnessInitPolicy`, $c < 1$). -/
theorem mpgInfBestActionMass_lt_one_of_isInteriorPolicy {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype S] [Nonempty S]
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) {π₀ : DecentralizedPolicy ι S A}
    (hπ₀ : IsInteriorPolicy π₀) (hδ : 0 < M.mpgSuboptGap π₀) (η : ℝ) :
    M.mpgInfBestActionMass π₀ η < 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨s₀⟩ := ‹Nonempty S›
  have hsub : 0 < actionSuboptGap (M.marginalAdvFn i₀ π₀ s₀) :=
    lt_of_lt_of_le hδ (M.mpgSuboptGap_le_actionSuboptGap π₀ i₀ s₀)
  obtain ⟨a', ha'⟩ := actionSuboptGap_pos_iff.mp hsub
  have ha'_not : a' ∉ argmaxActions (M.marginalAdvFn i₀ π₀ s₀) := (Finset.mem_sdiff.mp ha').2
  have ha'_pos : 0 < (π₀ i₀ s₀ a').toReal := isInteriorPolicy_iff.mp hπ₀ i₀ s₀ a'
  have hbm_lt : bestActionMass (π₀ i₀ s₀) (M.marginalAdvFn i₀ π₀ s₀) < 1 := by
    rw [bestActionMass_def, ← PMF.sum_toReal_eq_one (π₀ i₀ s₀)]
    have hsplit : ∑ a : A i₀, (π₀ i₀ s₀ a).toReal =
        (∑ a ∈ argmaxActions (M.marginalAdvFn i₀ π₀ s₀), (π₀ i₀ s₀ a).toReal) +
          ∑ a ∈ Finset.univ \ argmaxActions (M.marginalAdvFn i₀ π₀ s₀), (π₀ i₀ s₀ a).toReal :=
      (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (add_comm _ _)
    have hsdiff_pos :
        0 < ∑ a ∈ Finset.univ \ argmaxActions (M.marginalAdvFn i₀ π₀ s₀), (π₀ i₀ s₀ a).toReal :=
      lt_of_lt_of_le ha'_pos
        (Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) ha')
    linarith
  have h0_lt : M.mpgBestActionMass (M.mpgNpgTrajectory π₀ η 0) < 1 := by
    rw [StochasticGame.mpgNpgTrajectory_zero]
    exact (M.mpgBestActionMass_le π₀ i₀ s₀).trans_lt hbm_lt
  exact (M.mpgInfBestActionMass_le_mpgBestActionMass π₀ η 0).trans_lt h0_lt

/-! ## Section 4: Mixed Best-Response NE-Gap Upper Bound -/

/-- Mixed best-response version of Eq. `ne-gap-upperbound` (`neurips_2023.tex:347-349`): for any
policy profile $\pi^*$ whose $i$-th component is a (possibly mixed) best response against $\pi_{-i}$
for every agent $i$,
$\mathrm{NE\text{-}gap}(\pi) \le \frac{1}{1-\gamma} \sum_i \sum_s \sum_{a_i}
d_\rho^{\pi_i^*, \pi_{-i}}(s) \pi_i^*(a_i \mid s) \bar{A}_i^\pi(s, a_i)$. -/
theorem StochasticGame.neGap_le_sum_of_isBestResponse {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype S]
    [∀ j, Fintype (A j)] [∀ j, Nonempty (A j)]
    (M : StochasticGame ι S A) (π π_star : DecentralizedPolicy ι S A)
    (hbr : ∀ (i : ι) (π'_i : S → PMF (A i)),
      M.expectedValueFn i (Function.update π i π'_i) ≤
        M.expectedValueFn i (Function.update π i (π_star i))) :
    M.neGap π ≤ 1 / (1 - M.γ) * ∑ i : ι, ∑ s : S, ∑ ai : A i,
      M.stateVisitation (Function.update π i (π_star i)) s *
        (π_star i s ai).toReal * M.marginalAdvFn i π s ai := by
  have hterm : ∀ i : ι,
      M.expectedValueFn i (Function.update π i (π_star i)) - M.expectedValueFn i π =
        1 / (1 - M.γ) * ∑ s : S, ∑ ai : A i,
          M.stateVisitation (Function.update π i (π_star i)) s *
            (π_star i s ai).toReal * M.marginalAdvFn i π s ai := fun i ↦ by
    simp only [StochasticGame.expectedValueFn_def]
    rw [M.expectedEvalValueFn_update_sub_eq]
    congr 1
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, ← StochasticGame.marginalAdvFn_def,
        M.sum_policy_mul_marginalAdvFn_eq_zero, sub_zero, StochasticGame.stateVisitation_def,
        Finset.mul_sum, mul_assoc]
  have hnn : ∀ i : ι,
      0 ≤ M.expectedValueFn i (Function.update π i (π_star i)) - M.expectedValueFn i π :=
    fun i ↦ by
      have hle := hbr i (π i)
      rw [Function.update_eq_self] at hle
      linarith
  rw [M.neGap_eq_sup_bestResponsePolicy π]
  refine (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
    (sub_le_sub_right (hbr i (M.bestResponsePolicy i π)) _).trans
      (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i))).trans_eq ?_
  simp_rw [hterm, ← Finset.mul_sum]

end Papers.arxiv_2310_09727
