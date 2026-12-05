module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "The spread of an epidemic: a game-theoretic approach",
   arXiv:2303.09771 (v1), https://arxiv.org/abs/2303.09771v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Papers.arxiv_2303_09771.Model

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# DVSP Observations, Trajectory Convergence, Absorbing States, and Appendix B

DVSP step observations,
an explicit `n = 4` counterexample to the unconditioned second part of `\label{rem_0.25}`(ii) and
the first branch of `\label{lem_2}`, convergence of the limiting infected set and action
profile, permutation equivariance, measurability of the limits, and
the absorbing-state and early-stability lemmas of Appendix B (`\label{lem_2}`–`\label{lem_4}`).

## Main declarations

- `Papers.arxiv_2303_09771.dvspMidAt_eq_dvsp_of_bestResponse_eq`,
  `dvspMidAt_eq_dvsp_succ_of_infected_eq`, `dvsp_succ_eq_dvsp_of_bestResponse_eq`:
  `\label{rem_0.25}` and its repaired step invariance.
- `Papers.arxiv_2303_09771.counterexample_obs_two_and_lemma_b1`: explicit `n = 4` counterexample
  for `\label{rem_0.25}`(ii) and the first branch of `\label{lem_2}`.
- `Papers.arxiv_2303_09771.action_dvsp_eq_of_ne`, `action_dvsp_eq_of_forall_ne`,
  `action_dvsp_eq_initial_of_le_firstMoveTime`, `action_dvsp_eq_one_of_mem_infected_move`,
  `notMem_infected_succ_of_move`: `\label{rem_0.5}`, `\label{obs_4}`.
- `Papers.arxiv_2303_09771.dvspLimInfected`, `dvspLimAction`, `dvspLimState`,
  `tendsto_dvsp_infected`, `tendsto_dvsp_action`: limiting state and `\label{lem_1}`.
- `Papers.arxiv_2303_09771.dvspLimInfected_perm`, `dvspLimAction_perm`,
  `measurableSet_dvspLimInfected_eq`, `measurable_dvspLimAction`, `measurableSet_dvspLimAction_eq`.
- `Papers.arxiv_2303_09771.IsInfectedAbsorbing`, `dvspLimInfected_eq_of_isInfectedAbsorbing`,
  `infected_succ_eq_of_notMem_of_prev_eq`, `infected_succ_eq_of_mem_action_one_of_prev_eq`,
  `infected_firstMoveTime_zero_eq_singleton`, `dvspLimInfected_eq_of_action_one_and_le_tau`.

## Source correspondence

Source: `diseasepaper.tex` (`arXiv:2303.09771v1`):
- `\label{rem_0.25}`–`\label{obs_4}` (`diseasepaper.tex:248-286`)
- `\label{lem_1}`, `\label{cl_3}` (`diseasepaper.tex:289-292, 1234-1247`)
- `\label{lem_2}`–`\label{lem_4}`, `\label{rem_1}` (`diseasepaper.tex:1251-1370`)

## Formalization Notes

In `\label{rem_0.25}`(ii) (`diseasepaper.tex:252`) and the first branch of `\label{lem_2}`
(`diseasepaper.tex:1253, 1290`), equality $b_{\undertilde{v}_t}(S_t) = a_{\undertilde{v}_t}(S_t)$
yields $\hat{S}_t = S_t$ unconditionally (`dvspMidAt_eq_dvsp_of_bestResponse_eq`), whereas
$\hat{S}_t = S_{t+1}$ and $I(S_{\bar{t}}) = I(S_{\bar{t}+1})$ require $t \ge 1$ and
$I(S_{t-1}) = I(S_t)$. An explicit `n = 4` counterexample under §3's hypotheses is proved in
`counterexample_obs_two_and_lemma_b1`; the repaired versions are
`dvsp_succ_eq_dvsp_of_bestResponse_eq` and `infected_succ_eq_of_mem_action_one_of_prev_eq`.
-/

@[expose] public section

open Filter
open scoped Finset Topology

namespace Papers.arxiv_2303_09771

section ObservationsAndCounterexample

private lemma sum_univ_erase_sub {n : ℕ} (f : Fin n → ℝ) (u : Fin n) :
    ∑ j ∈ Finset.univ.erase u, f j = (∑ m : Fin n, f m) - f u := by
  linarith [Finset.add_sum_erase Finset.univ f (Finset.mem_univ u)]

/-- When `bestResponse` equals the current action of `v t`, `Ŝ_t = S_t`. -/
theorem dvspMidAt_eq_dvsp_of_bestResponse_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ}
    (hb : bestResponse g τ (dvsp g τ S₀ v t) (v t) = (dvsp g τ S₀ v t).action (v t)) :
    dvspMidAt g τ S₀ v t = dvsp g τ S₀ v t :=
  EpidemicState.ext rfl (by simp [hb])

/-- When `I(S_t) = I(S_{t+1})`, the midpoint state equals `dvsp g τ S₀ v (t + 1)`. -/
theorem dvspMidAt_eq_dvsp_succ_of_infected_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ}
    (hI : (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v (t + 1)).infected) :
    dvspMidAt g τ S₀ v t = dvsp g τ S₀ v (t + 1) := EpidemicState.ext hI rfl

/-- If `1 ≤ t`, `I(S_{t-1}) = I(S_t)`, and `bestResponse` equals the current action of `v t`, then
`dvsp g τ S₀ v (t + 1) = dvsp g τ S₀ v t`. -/
theorem dvsp_succ_eq_dvsp_of_bestResponse_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ} (ht : 1 ≤ t)
    (hprev : (dvsp g τ S₀ v (t - 1)).infected = (dvsp g τ S₀ v t).infected)
    (hb : bestResponse g τ (dvsp g τ S₀ v t) (v t) = (dvsp g τ S₀ v t).action (v t)) :
    dvsp g τ S₀ v (t + 1) = dvsp g τ S₀ v t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel] at hprev
  have hmid_prev := dvspMidAt_eq_dvsp_succ_of_infected_eq hprev
  have hmid_curr := dvspMidAt_eq_dvsp_of_bestResponse_eq hb
  have hI_next : (dvsp g τ S₀ v (k + 1)).infected = (dvsp g τ S₀ v (k + 1 + 1)).infected := by
    refine Finset.Subset.antisymm (infected_subset_infected_succ g τ S₀ v (k + 1)) fun j hj ↦ ?_
    rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter] at hj
    refine hj.elim id fun ⟨_, hlt⟩ ↦ ?_
    rw [hmid_curr, ← hmid_prev] at hlt
    rw [infected_dvsp_succ]
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
  exact (dvspMidAt_eq_dvsp_succ_of_infected_eq hI_next).symm.trans hmid_curr

/-- Single-step action persistence for any agent `i ≠ v t`. -/
theorem action_dvsp_eq_of_ne {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ} {i : Fin n} (hne : v t ≠ i) :
    (dvspMidAt g τ S₀ v t).action i = (dvsp g τ S₀ v t).action i ∧
      (dvsp g τ S₀ v (t + 1)).action i = (dvsp g τ S₀ v t).action i := by
  have h : (dvspMidAt g τ S₀ v t).action i = (dvsp g τ S₀ v t).action i := by
    simp [Function.update_of_ne hne.symm]
  exact ⟨h, h⟩

/-- Interval action persistence when `v k ≠ i` for all `s ≤ k < t`. -/
theorem action_dvsp_eq_of_forall_ne {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} {s t : ℕ} (hst : s ≤ t)
    (hne : ∀ k, s ≤ k → k < t → v k ≠ i) :
    (dvsp g τ S₀ v t).action i = (dvsp g τ S₀ v s).action i := by
  induction t, hst using Nat.le_induction with
  | base => rfl
  | succ k hsk ih =>
    rw [(action_dvsp_eq_of_ne (hne k hsk (Nat.lt_succ_self k))).2]
    exact ih fun m hsm hmk ↦ hne m hsm (Nat.lt_succ_of_lt hmk)

/-- Before or at `firstMoveTime v i`, agent `i`'s action equals `S₀.action i`. -/
theorem action_dvsp_eq_initial_of_le_firstMoveTime {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} {t : ℕ} (ht : t ≤ firstMoveTime v i) :
    (dvsp g τ S₀ v t).action i = S₀.action i :=
  action_dvsp_eq_of_forall_ne (Nat.zero_le t) fun _ (_ : 0 ≤ _) hkt ↦
    ne_of_lt_firstMoveTime (lt_of_lt_of_le hkt ht)

/-- Once an infected agent `i ∈ I(S_t)` moves at epoch `t`, their action is `1` for all `t' > t`. -/
theorem action_dvsp_eq_one_of_mem_infected_move {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} {t t' : ℕ}
    (hi : i ∈ (dvsp g τ S₀ v t).infected) (hvt : v t = i) (htt' : t < t') :
    (dvsp g τ S₀ v t').action i = 1 := by
  induction t', htt' using Nat.le_induction with
  | base =>
    rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvt]
    simp [bestResponse_of_mem_infected hi]
  | succ k htk ih =>
    by_cases hvk : v k = i
    · rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvk]
      simp [bestResponse_of_mem_infected (infected_dvsp_mono g τ S₀ v (Nat.le_of_lt htk) hi)]
    · rw [(action_dvsp_eq_of_ne hvk).2, ih]

/-- If an uninfected agent `i ∉ I(S_t)` moves at epoch `t`, `i` stays uninfected at `t + 1`. -/
theorem notMem_infected_succ_of_move {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} {t : ℕ}
    (hi : i ∉ (dvsp g τ S₀ v t).infected) (hvt : v t = i) (hg : ∀ j ≠ i, 0 ≤ g i j)
    (hτ : 0 ≤ τ i) : i ∉ (dvsp g τ S₀ v (t + 1)).infected := by
  rw [infected_dvsp_succ, Finset.mem_union, Finset.mem_filter]; push Not; refine ⟨hi, fun _ ↦ ?_⟩
  have hact : (dvspMidAt g τ S₀ v t).action i = bestResponse g τ (dvsp g τ S₀ v t) i := by
    simp [hvt]
  have hexp : viralExposure g (dvspMidAt g τ S₀ v t) i = viralExposure g (dvsp g τ S₀ v t) i := by
    rw [← hvt, viralExposure_dvspMidAt_self]
  rw [hact, hexp]; exact coe_bestResponse_mul_viralExposure_le hi hg hτ

private lemma sum_erase_fin4 (f : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j ∈ Finset.univ.erase i, f j = (f 0 + f 1 + f 2 + f 3) - f i := by
  rw [sum_univ_erase_sub, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} by decide]
  simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
    Finset.sum_insert (by decide : (2 : Fin 4) ∉ ({3} : Finset (Fin 4))), Finset.sum_singleton]
  ring

/-- Explicit `n = 4` counterexample showing that without `I(S_{t-1}) = I(S_t)`, equality
`bestResponse g τ S_t (v t) = a_{v t}(S_t)` does not imply `I(S_t) = I(S_{t+1})` or
`dvspMidAt g τ S₀ v t = dvsp g τ S₀ v (t + 1)`. -/
theorem counterexample_obs_two_and_lemma_b1 :
    let g := completeGraph 4
    let τ := constImmunity 4 (19 / 50 : ℝ)
    let S₀ := initialState 4 ⟨1 / 2, by norm_num⟩
    ∃ v ∈ infiniteSchedules 4,
      v 2 ∈ (dvsp g τ S₀ v 2).infected ∧
      (dvsp g τ S₀ v 2).action (v 2) = 1 ∧
      bestResponse g τ (dvsp g τ S₀ v 2) (v 2) = (dvsp g τ S₀ v 2).action (v 2) ∧
      (dvsp g τ S₀ v 2).infected ≠ (dvsp g τ S₀ v 3).infected ∧
      dvspMidAt g τ S₀ v 2 ≠ dvsp g τ S₀ v 3 := by
  intro g τ S₀
  let aHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  let v : ℕ → Fin 4 := fun t ↦
    match t with | 0 => 1 | 1 => 0 | 2 => 0 | _ => ⟨t % 4, Nat.mod_lt _ (by decide)⟩
  have hv : v ∈ infiniteSchedules 4 := by
    rw [mem_infiniteSchedules_iff_forall_ge]; intro i t₀
    refine ⟨4 * (t₀ + 1) + i.1, by omega, ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, 4 * (t₀ + 1) + i.1 = m + 3 := ⟨4 * (t₀ + 1) + i.1 - 3, by omega⟩
    rw [hm, show v (m + 3) = ⟨(m + 3) % 4, Nat.mod_lt _ (by decide)⟩ from rfl]
    ext; dsimp only; omega
  refine ⟨v, hv, ?_⟩
  have hbr0 : bestResponse g τ S₀ 1 = 1 := by
    have hr : viralExposure g S₀ 1 = 1 / 3 := by
      rw [viralExposure_completeGraph, sum_erase_fin4,
        show S₀.infected.erase 1 = ({0} : Finset (Fin 4)) by decide, Finset.sum_singleton]
      norm_num [S₀]
    ext; rw [coe_bestResponse_of_notMem_of_pos (by simp [S₀]) (by linarith) (by norm_num [τ]), hr]
    norm_num [τ]
  have hmid0_act : (dvspMidAt g τ S₀ v 0).action = Function.update (fun _ ↦ aHalf) 1 1 := by
    change Function.update (fun _ ↦ aHalf) 1 (bestResponse g τ S₀ 1) = _; rw [hbr0]
  have hI1 : (dvsp g τ S₀ v 1).infected = {0} := by
    refine Finset.Subset.antisymm (fun j hj ↦ ?_) (infected_subset_infected_succ g τ S₀ v 0)
    rw [infected_dvsp_succ (t := 0), Finset.mem_union, Finset.mem_filter] at hj
    refine hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj0 ↦ ?_
    have hj_ne : j ≠ 0 := Finset.notMem_singleton.mp hj0
    have hexp : ((dvspMidAt g τ S₀ v 0).action j : ℝ) * viralExposure g (dvspMidAt g τ S₀ v 0) j ≤
        19 / 50 := by
      rw [viralExposure_completeGraph, sum_erase_fin4, infected_dvspMidAt, dvsp_zero,
        infected_initialState, Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hj_ne),
        Finset.sum_singleton, hmid0_act]
      fin_cases j <;>
        [exact absurd rfl hj_ne; norm_num [aHalf]; norm_num [aHalf]; norm_num [aHalf]]
    linarith [show τ j = 19 / 50 from rfl]
  have hmid1_act : (dvspMidAt g τ S₀ v 1).action =
      Function.update (Function.update (fun _ ↦ aHalf) 1 1) 0 1 := by
    change Function.update (dvsp g τ S₀ v 1).action 0 (bestResponse g τ (dvsp g τ S₀ v 1) 0) = _
    rw [show (dvsp g τ S₀ v 1).action = _ from hmid0_act,
      bestResponse_of_mem_infected (by rw [hI1]; exact Finset.mem_singleton_self 0)]
  have hexp1 : ∀ k : Fin 4, k ≠ 0 → viralExposure g (dvspMidAt g τ S₀ v 1) k =
      1 / (((dvspMidAt g τ S₀ v 1).action 0 : ℝ) + ((dvspMidAt g τ S₀ v 1).action 1 : ℝ) +
        ((dvspMidAt g τ S₀ v 1).action 2 : ℝ) + ((dvspMidAt g τ S₀ v 1).action 3 : ℝ) -
        ((dvspMidAt g τ S₀ v 1).action k : ℝ)) := by
    intro k hk0; rw [viralExposure_completeGraph, sum_erase_fin4, infected_dvspMidAt, hI1,
      Finset.erase_eq_of_notMem (Finset.notMem_singleton.mpr hk0), Finset.sum_singleton, hmid1_act]
    simp
  have hI2 : (dvsp g τ S₀ v 2).infected = {0, 1} := by
    ext j; rw [infected_dvsp_succ (t := 1), Finset.mem_union, Finset.mem_filter, hI1]
    fin_cases j
    · exact iff_of_true (Or.inl (by decide)) (by decide)
    · have hj : τ 1 < ((dvspMidAt g τ S₀ v 1).action 1 : ℝ) *
          viralExposure g (dvspMidAt g τ S₀ v 1) 1 := by
        rw [hexp1 1 (by decide), hmid1_act]; norm_num [τ, aHalf]
      exact iff_of_true (Or.inr ⟨Finset.mem_univ _, hj⟩) (by decide)
    · have hj : ((dvspMidAt g τ S₀ v 1).action 2 : ℝ) *
          viralExposure g (dvspMidAt g τ S₀ v 1) 2 ≤ τ 2 := by
        rw [hexp1 2 (by decide), hmid1_act]; norm_num [τ, aHalf]
      exact iff_of_false
        (fun h ↦ h.elim (by decide) fun ⟨_, hlt⟩ ↦ (not_lt.mpr hj) hlt) (by decide)
    · have hj : ((dvspMidAt g τ S₀ v 1).action 3 : ℝ) *
          viralExposure g (dvspMidAt g τ S₀ v 1) 3 ≤ τ 3 := by
        rw [hexp1 3 (by decide), hmid1_act]; norm_num [τ, aHalf]
      exact iff_of_false
        (fun h ↦ h.elim (by decide) fun ⟨_, hlt⟩ ↦ (not_lt.mpr hj) hlt) (by decide)
  have hv2_mem : v 2 ∈ (dvsp g τ S₀ v 2).infected := by rw [show v 2 = 0 from rfl, hI2]; simp
  have hv2_act : (dvsp g τ S₀ v 2).action (v 2) = 1 := by
    rw [show v 2 = 0 from rfl, show (dvsp g τ S₀ v 2).action = _ from hmid1_act]; simp
  have hv2_br : bestResponse g τ (dvsp g τ S₀ v 2) (v 2) = (dvsp g τ S₀ v 2).action (v 2) := by
    rw [bestResponse_of_mem_infected hv2_mem, hv2_act]
  have h2_mem3 : (2 : Fin 4) ∈ (dvsp g τ S₀ v 3).infected := by
    rw [infected_dvsp_succ (t := 2), Finset.mem_union]; right; rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ 2, ?_⟩
    rw [dvspMidAt_eq_dvsp_of_bestResponse_eq hv2_br, viralExposure_completeGraph, sum_erase_fin4,
      show (dvsp g τ S₀ v 2).infected.erase 2 = ({0, 1} : Finset (Fin 4)) by rw [hI2]; decide,
      show (dvsp g τ S₀ v 2).action = _ from hmid1_act,
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
    norm_num [τ, aHalf]
  have hI_ne : (dvsp g τ S₀ v 2).infected ≠ (dvsp g τ S₀ v 3).infected :=
    fun heq ↦ (by rw [hI2]; decide : (2 : Fin 4) ∉ (dvsp g τ S₀ v 2).infected) (heq ▸ h2_mem3)
  have hmid_inf : (dvspMidAt g τ S₀ v 2).infected = (dvsp g τ S₀ v 2).infected := rfl
  exact ⟨hv2_mem, hv2_act, hv2_br, hI_ne,
    fun heq ↦ hI_ne (hmid_inf.symm.trans (congrArg EpidemicState.infected heq))⟩

end ObservationsAndCounterexample

section ConvergenceAndLimits

/-- Limiting infected set $\bigcup_{t \ge 0} I(S_t(\undertilde{v}))$ along the DVSP trajectory. -/
noncomputable def dvspLimInfected {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ ∃ t, i ∈ (dvsp g τ S₀ v t).infected

theorem dvspLimInfected_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvspLimInfected g τ S₀ v = @Finset.filter _ (fun i ↦ ∃ t, i ∈ (dvsp g τ S₀ v t).infected)
      (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_dvspLimInfected_iff {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {i : Fin n} :
    i ∈ dvspLimInfected g τ S₀ v ↔ ∃ t, i ∈ (dvsp g τ S₀ v t).infected := by
  classical simp [dvspLimInfected_def]

theorem infected_subset_dvspLimInfected {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) (t : ℕ) :
    (dvsp g τ S₀ v t).infected ⊆ dvspLimInfected g τ S₀ v :=
  fun _ hi ↦ mem_dvspLimInfected_iff.mpr ⟨t, hi⟩

/-- Limiting action profile $a_N(S_\infty(\undertilde{v}))$ along `Filter.atTop`. -/
noncomputable def dvspLimAction {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) : Fin n → unitInterval :=
  fun i ↦ limUnder Filter.atTop (fun t ↦ (dvsp g τ S₀ v t).action i)

theorem dvspLimAction_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvspLimAction g τ S₀ v = fun i ↦ limUnder Filter.atTop (fun t ↦ (dvsp g τ S₀ v t).action i) :=
  rfl

/-- Limiting epidemic state $S_\infty(\undertilde{v}) = (I(S_\infty), a_N(S_\infty))$. -/
noncomputable def dvspLimState {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) : EpidemicState n :=
  ⟨dvspLimInfected g τ S₀ v, dvspLimAction g τ S₀ v⟩

theorem dvspLimState_def {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    dvspLimState g τ S₀ v = ⟨dvspLimInfected g τ S₀ v, dvspLimAction g τ S₀ v⟩ := rfl

@[simp, grind =] theorem infected_dvspLimState {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    (dvspLimState g τ S₀ v).infected = dvspLimInfected g τ S₀ v := rfl

@[simp, grind =] theorem action_dvspLimState {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    (dvspLimState g τ S₀ v).action = dvspLimAction g τ S₀ v := rfl

/-- Finite-time stabilization of `I(S_t)` at `dvspLimInfected g τ S₀ v`. -/
theorem exists_infected_eq_dvspLimInfected {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    ∃ t₀ : ℕ, ∀ t ≥ t₀, (dvsp g τ S₀ v t).infected = dvspLimInfected g τ S₀ v := by
  classical
  let T : Fin n → ℕ := fun i ↦ if h : ∃ t, i ∈ (dvsp g τ S₀ v t).infected then Nat.find h else 0
  refine ⟨(dvspLimInfected g τ S₀ v).sup T, fun t ht ↦ ?_⟩
  refine Finset.Subset.antisymm (infected_subset_dvspLimInfected g τ S₀ v t) fun i hi ↦ ?_
  have h_ex : ∃ s, i ∈ (dvsp g τ S₀ v s).infected := mem_dvspLimInfected_iff.mp hi
  have hTi_mem : i ∈ (dvsp g τ S₀ v (T i)).infected := by
    simp only [T, h_ex, ↓reduceDIte]; exact Nat.find_spec h_ex
  exact infected_dvsp_mono g τ S₀ v (le_trans (Finset.le_sup hi) ht) hTi_mem

/-- Eventually-constant convergence of `I(S_t)` to `dvspLimInfected g τ S₀ v`. -/
theorem tendsto_dvsp_infected {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (v : ℕ → Fin n) :
    Filter.Tendsto (fun t ↦ (dvsp g τ S₀ v t).infected) Filter.atTop
      (pure (dvspLimInfected g τ S₀ v)) := by
  rw [tendsto_pure, eventually_atTop]; exact exists_infected_eq_dvspLimInfected g τ S₀ v

/-- If `1 ≤ t` and `I(S_{t-1}) = I(S_t)`, actions are nondecreasing from `t` to `t + 1`. -/
theorem action_dvsp_mono_of_prev_infected_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ} (ht : 1 ≤ t)
    (hprev : (dvsp g τ S₀ v (t - 1)).infected = (dvsp g τ S₀ v t).infected)
    (hg : ∀ p q, p ≠ q → 0 ≤ g p q) (hτ : ∀ k, 0 ≤ τ k) (i : Fin n) :
    (dvsp g τ S₀ v t).action i ≤ (dvsp g τ S₀ v (t + 1)).action i := by
  by_cases hvt : v t = i
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Nat.add_sub_cancel] at hprev
    rw [show (dvsp g τ S₀ v (k + 1 + 1)).action i = bestResponse g τ (dvsp g τ S₀ v (k + 1)) i by
      rw [action_dvsp_succ_eq_dvspMidAt, action_dvspMidAt, hvt, Function.update_self]]
    by_cases hi_inf : i ∈ (dvsp g τ S₀ v (k + 1)).infected
    · rw [bestResponse_of_mem_infected hi_inf]; exact unitInterval.le_one'
    · rcases (viralExposure_nonneg (S := dvsp g τ S₀ v (k + 1))
        fun q hq ↦ hg i q hq.symm).eq_or_lt with hr0 | hrpos
      · rw [bestResponse_of_viralExposure_eq_zero hr0.symm]; exact unitInterval.le_one'
      · rw [← Subtype.coe_le_coe, coe_bestResponse_of_notMem_of_pos hi_inf hrpos (hτ i)]
        refine le_min ((dvsp g τ S₀ v (k + 1)).action i).2.2 ((le_div_iff₀ hrpos).mpr ?_)
        by_contra hlt
        rw [not_le, ← dvspMidAt_eq_dvsp_succ_of_infected_eq hprev] at hlt
        apply hi_inf; rw [infected_dvsp_succ]
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
  · rw [(action_dvsp_eq_of_ne hvt).2]

/-- Convergence of `a_N(S_t)` to `dvspLimAction g τ S₀ v` for every deterministic schedule `v`. -/
theorem tendsto_dvsp_action {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    (S₀ : EpidemicState n) (v : ℕ → Fin n)
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    Filter.Tendsto (fun t ↦ (dvsp g τ S₀ v t).action) Filter.atTop
      (𝓝 (dvspLimAction g τ S₀ v)) := by
  rw [tendsto_pi_nhds]; intro i
  obtain ⟨t₀, ht₀⟩ := exists_infected_eq_dvspLimInfected g τ S₀ v
  let u : ℕ → ℝ := fun m ↦ ((dvsp g τ S₀ v (m + (t₀ + 1))).action i : ℝ)
  have hu_mono : Monotone u := monotone_nat_of_le_succ fun m ↦ Subtype.coe_le_coe.mpr <| by
    have hprev : (dvsp g τ S₀ v (m + (t₀ + 1) - 1)).infected =
        (dvsp g τ S₀ v (m + (t₀ + 1))).infected := by rw [ht₀ _ (by omega), ht₀ _ (by omega)]
    simpa [Nat.add_right_comm, Nat.add_assoc] using
      action_dvsp_mono_of_prev_infected_eq (by omega) hprev hg hτ i
  have hu_bdd : BddAbove (Set.range u) :=
    ⟨1, by rintro _ ⟨m, rfl⟩; exact ((dvsp g τ S₀ v (m + (t₀ + 1))).action i).2.2⟩
  have hu_tendsto :
      Filter.Tendsto (fun t ↦ ((dvsp g τ S₀ v t).action i : ℝ)) Filter.atTop (𝓝 (⨆ m, u m)) :=
    (tendsto_add_atTop_iff_nat (t₀ + 1)).mp (tendsto_atTop_ciSup hu_mono hu_bdd)
  have hmem_Icc : (⨆ m, u m) ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto hu_tendsto
    (Eventually.of_forall fun t ↦ ((dvsp g τ S₀ v t).action i).2)
  have hL_tendsto :
      Filter.Tendsto (fun t ↦ (dvsp g τ S₀ v t).action i) Filter.atTop (𝓝 ⟨⨆ m, u m, hmem_Icc⟩) :=
    tendsto_subtype_rng.mpr hu_tendsto
  have hlim_eq : dvspLimAction g τ S₀ v i = ⟨⨆ m, u m, hmem_Icc⟩ := hL_tendsto.limUnder_eq
  rwa [hlim_eq]

/-- Permutation equivariance of `dvspLimInfected` under `σ : Equiv.Perm (Fin n)` with `σ 0 = 0`. -/
theorem dvspLimInfected_perm {n : ℕ} [NeZero n] (τ : ℝ) (a : unitInterval)
    (σ : Equiv.Perm (Fin n)) (hσ0 : σ 0 = 0) (v : ℕ → Fin n) :
    dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) (fun s ↦ σ (v s)) =
      (dvspLimInfected (completeGraph n) (constImmunity n τ) (initialState n a) v).map
        σ.toEmbedding := by
  ext j; simp only [mem_dvspLimInfected_iff, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, fun ⟨k, ⟨t, ht⟩, hsk⟩ ↦ ⟨t, ?_⟩⟩
  · rw [(dvsp_perm τ a σ hσ0 v t).1, Finset.mem_map] at ht
    rcases ht with ⟨k, hk, hsk⟩; exact ⟨k, ⟨t, hk⟩, hsk⟩
  · subst hsk; rw [(dvsp_perm τ a σ hσ0 v t).1]; exact Finset.mem_map.mpr ⟨k, ht, rfl⟩

/-- Permutation equivariance of `dvspLimAction` under `σ : Equiv.Perm (Fin n)` with `σ 0 = 0`. -/
theorem dvspLimAction_perm {n : ℕ} [NeZero n] (τ : ℝ) (a : unitInterval)
    (σ : Equiv.Perm (Fin n)) (hσ0 : σ 0 = 0) (v : ℕ → Fin n) (i : Fin n) :
    dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) (fun s ↦ σ (v s))
        (σ i) =
      dvspLimAction (completeGraph n) (constImmunity n τ) (initialState n a) v i := by
  simp only [dvspLimAction_def, (dvsp_perm τ a σ hσ0 v _).2 i]

/-- `{v | dvspLimInfected g τ S₀ v = J}` is measurable in `ℕ → Fin n`. -/
theorem measurableSet_dvspLimInfected_eq {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S₀ : EpidemicState n) (J : Finset (Fin n)) :
    MeasurableSet {v : ℕ → Fin n | dvspLimInfected g τ S₀ v = J} := by
  have heq : {v : ℕ → Fin n | dvspLimInfected g τ S₀ v = J} =
      (⋂ i ∈ J, ⋃ t : ℕ, {v | i ∈ (dvsp g τ S₀ v t).infected}) ∩
        (⋂ i ∈ Jᶜ, ⋂ t : ℕ, {v | i ∉ (dvsp g τ S₀ v t).infected}) := by
    ext v; simp only [Finset.ext_iff, mem_dvspLimInfected_iff, Set.mem_ofPred_eq,
      Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Finset.mem_compl]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).2 hi, fun i hi t ht ↦ hi ((h i).1 ⟨t, ht⟩)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun ⟨t, ht⟩ ↦ by_contra fun hn ↦ h2 i hn t ht, fun hi ↦ h1 i hi⟩⟩
  rw [heq]
  exact (MeasurableSet.biInter J.countable_toSet fun i _ ↦
    MeasurableSet.iUnion fun t ↦ measurableSet_dvsp_pred g τ S₀ t (fun S ↦ i ∈ S.infected)).inter
    (MeasurableSet.biInter Jᶜ.countable_toSet fun i _ ↦
      MeasurableSet.iInter fun t ↦ measurableSet_dvsp_pred g τ S₀ t (fun S ↦ i ∉ S.infected))

/-- Measurability of `v ↦ dvspLimAction g τ S₀ v` under nonnegative weights and immunities. -/
theorem measurable_dvspLimAction {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    (S₀ : EpidemicState n) (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    Measurable (dvspLimAction g τ S₀) :=
  Measurable.of_eval fun i ↦ measurable_of_tendsto_metrizable
    (fun t s _ ↦ measurableSet_dvsp_pred g τ S₀ t (fun S ↦ S.action i ∈ s))
    (tendsto_pi_nhds.mpr fun v ↦ tendsto_pi_nhds.mp (tendsto_dvsp_action S₀ v hg hτ) i)

/-- `{v | dvspLimAction g τ S₀ v = x}` is measurable in `ℕ → Fin n`. -/
theorem measurableSet_dvspLimAction_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    (S₀ : EpidemicState n) (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i)
    (x : Fin n → unitInterval) :
    MeasurableSet {v : ℕ → Fin n | dvspLimAction g τ S₀ v = x} := by
  rw [show {v | dvspLimAction g τ S₀ v = x} =
      ⋂ i : Fin n, (fun v ↦ dvspLimAction g τ S₀ v i) ⁻¹' {x i} by ext v; simp [funext_iff]]
  exact MeasurableSet.iInter fun i ↦
    ((measurable_pi_apply i).comp (measurable_dvspLimAction S₀ hg hτ)) (measurableSet_singleton _)

end ConvergenceAndLimits

section AbsorbingAndAppendixB

/-- Infected-absorbing state: infected agents have action `1` and uninfected agents have
`a_j(S) * r_j(S) ≤ τ j`. -/
def IsInfectedAbsorbing {n : ℕ} (g : Fin n → Fin n → ℝ) (τ : Fin n → ℝ)
    (S : EpidemicState n) : Prop :=
  (∀ k ∈ S.infected, S.action k = 1) ∧
    (∀ j ∉ S.infected, (S.action j : ℝ) * viralExposure g S j ≤ τ j)

@[simp, grind =] theorem isInfectedAbsorbing_iff {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} : IsInfectedAbsorbing g τ S ↔
      (∀ k ∈ S.infected, S.action k = 1) ∧
        (∀ j ∉ S.infected, (S.action j : ℝ) * viralExposure g S j ≤ τ j) := Iff.rfl

private lemma viralExposure_updateAction_le_of_notMem {n : ℕ} {g : Fin n → Fin n → ℝ}
    {S : EpidemicState n} {i j : Fin n} {a : unitInterval} (hi : i ∉ S.infected)
    (hai : S.action i ≤ a) (hg : ∀ p q, p ≠ q → 0 ≤ g p q) :
    viralExposure g (S.updateAction i a) j ≤ viralExposure g S j := by
  by_cases hji : j = i
  · subst hji; simp
  · rw [viralExposure_eq_div, viralExposure_eq_div, EpidemicState.infected_updateAction,
      EpidemicState.action_updateAction]
    have hnum_eq : ∑ k ∈ S.infected.erase j, g j k * (Function.update S.action i a k : ℝ) =
        ∑ k ∈ S.infected.erase j, g j k * (S.action k : ℝ) := Finset.sum_congr rfl fun k hk ↦ by
      rw [Function.update_of_ne (fun h : k = i ↦ hi (h ▸ Finset.mem_of_mem_erase hk))]
    rw [hnum_eq]
    set num := ∑ k ∈ S.infected.erase j, g j k * (S.action k : ℝ)
    set den₁ := ∑ k ∈ Finset.univ.erase j, g j k * (S.action k : ℝ)
    set den₂ := ∑ k ∈ Finset.univ.erase j, g j k * (Function.update S.action i a k : ℝ)
    have hnum_nn : 0 ≤ num := Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hg j k (Finset.ne_of_mem_erase hk).symm) (S.action k).2.1
    have hden_nn : 0 ≤ den₁ := Finset.sum_nonneg fun k hk ↦
      mul_nonneg (hg j k (Finset.ne_of_mem_erase hk).symm) (S.action k).2.1
    have hden_le : den₁ ≤ den₂ := Finset.sum_le_sum fun k hk ↦ by
      by_cases hki : k = i
      · subst hki; rw [Function.update_self]
        exact mul_le_mul_of_nonneg_left (Subtype.coe_le_coe.mpr hai)
          (hg j k (Finset.ne_of_mem_erase hk).symm)
      · rw [Function.update_of_ne hki]
    rcases hden_nn.eq_or_lt with hden0 | hden_pos
    · have hle : num ≤ den₁ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase j (Finset.subset_univ _)) fun k hk _ ↦
        mul_nonneg (hg j k (Finset.ne_of_mem_erase hk).symm) (S.action k).2.1
      simp [le_antisymm (hle.trans hden0.symm.le) hnum_nn]
    · exact div_le_div_of_nonneg_left hnum_nn hden_pos hden_le

private lemma infected_dvspStep_eq_of_notMem_and_risk_le {n : ℕ} {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S : EpidemicState n} {i : Fin n} (hi : i ∉ S.infected)
    (hrisk : ∀ j ∉ S.infected, (S.action j : ℝ) * viralExposure g S j ≤ τ j)
    (hg : ∀ p q, p ≠ q → 0 ≤ g p q) (hτ : ∀ k, 0 ≤ τ k) :
    (dvspStep g τ S i).infected = S.infected ∧ ∀ j ∉ S.infected,
      ((dvspMid g τ S i).action j : ℝ) * viralExposure g (dvspMid g τ S i) j ≤ τ j := by
  have hai_le : S.action i ≤ bestResponse g τ S i := by
    rcases (viralExposure_nonneg (S := S) fun q hq ↦ hg i q hq.symm).eq_or_lt with hr0 | hrpos
    · rw [bestResponse_of_viralExposure_eq_zero hr0.symm]; exact unitInterval.le_one'
    · rw [← Subtype.coe_le_coe, coe_bestResponse_of_notMem_of_pos hi hrpos (hτ i)]
      exact le_min (S.action i).2.2 ((le_div_iff₀ hrpos).mpr (hrisk i hi))
  have hmid_risk : ∀ j ∉ S.infected,
      ((dvspMid g τ S i).action j : ℝ) * viralExposure g (dvspMid g τ S i) j ≤ τ j := by
    intro j hj; by_cases hji : j = i
    · subst hji; simp only [action_dvspMid, Function.update_self, viralExposure_dvspMid_self]
      exact coe_bestResponse_mul_viralExposure_le hi (fun q hq ↦ hg j q hq.symm) (hτ j)
    · have hact : (dvspMid g τ S i).action j = S.action j := by
        simp [Function.update_of_ne hji]
      have hexp : viralExposure g (dvspMid g τ S i) j ≤ viralExposure g S j :=
        viralExposure_updateAction_le_of_notMem hi hai_le hg
      exact (mul_le_mul_of_nonneg_left hexp (S.action j).2.1).trans_eq' (by rw [hact])
        |>.trans (hrisk j hj)
  refine ⟨Finset.Subset.antisymm ?_ Finset.subset_union_left, hmid_risk⟩
  intro j hj
  rw [infected_dvspStep, Finset.mem_union, Finset.mem_filter] at hj
  exact hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj_not ↦ hlt.not_ge (hmid_risk j hj_not)

private lemma isInfectedAbsorbing_dvspStep {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S : EpidemicState n} (habs : IsInfectedAbsorbing g τ S)
    (hg : ∀ p q, p ≠ q → 0 ≤ g p q) (hτ : ∀ k, 0 ≤ τ k) (i : Fin n) :
    (dvspStep g τ S i).infected = S.infected ∧ IsInfectedAbsorbing g τ (dvspStep g τ S i) := by
  by_cases hi : i ∈ S.infected
  · have hbr : bestResponse g τ S i = S.action i := by
      rw [bestResponse_of_mem_infected hi, habs.1 i hi]
    have hmid : dvspMid g τ S i = S := EpidemicState.ext rfl (by simp [hbr])
    have hstep : dvspStep g τ S i = S := by
      refine EpidemicState.ext (Finset.Subset.antisymm ?_ Finset.subset_union_left)
        (by rw [action_dvspStep, hmid])
      intro j hj
      rw [infected_dvspStep, hmid, Finset.mem_union, Finset.mem_filter] at hj
      exact hj.elim id fun ⟨_, hlt⟩ ↦ by_contra fun hj_not ↦ hlt.not_ge (habs.2 j hj_not)
    rw [hstep]; exact ⟨rfl, habs⟩
  · obtain ⟨hI, hmid_risk⟩ := infected_dvspStep_eq_of_notMem_and_risk_le hi habs.2 hg hτ
    have hstep_eq_mid : dvspStep g τ S i = dvspMid g τ S i :=
      EpidemicState.ext (hI.trans (infected_dvspMid g τ S i).symm) (action_dvspStep g τ S i)
    refine ⟨hI, ?_⟩
    rw [hstep_eq_mid, isInfectedAbsorbing_iff]
    refine ⟨fun k hk ↦ ?_, hmid_risk⟩
    have hk_inf : k ∈ S.infected := by rwa [infected_dvspMid] at hk
    rw [action_dvspMid, Function.update_of_ne (fun h : k = i ↦ hi (h ▸ hk_inf))]
    exact habs.1 k hk_inf

/-- Persistence of `IsInfectedAbsorbing` and stabilization of `dvspLimInfected` from `t₀`. -/
theorem dvspLimInfected_eq_of_isInfectedAbsorbing {n : ℕ} {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n} {t₀ : ℕ}
    (habs : IsInfectedAbsorbing g τ (dvsp g τ S₀ v t₀))
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    (∀ t ≥ t₀, (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v t₀).infected) ∧
      dvspLimInfected g τ S₀ v = (dvsp g τ S₀ v t₀).infected := by
  have hinv : ∀ t ≥ t₀, (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v t₀).infected ∧
      IsInfectedAbsorbing g τ (dvsp g τ S₀ v t) := fun t ht ↦ by
    induction t, ht using Nat.le_induction with
    | base => exact ⟨rfl, habs⟩
    | succ k _ ih =>
      obtain ⟨hstepI, hstepAbs⟩ := isInfectedAbsorbing_dvspStep ih.2 hg hτ (v k)
      exact ⟨by rw [dvsp_succ, hstepI, ih.1], by rwa [dvsp_succ]⟩
  refine ⟨fun t ht ↦ (hinv t ht).1, Finset.Subset.antisymm ?_
    (infected_subset_dvspLimInfected g τ S₀ v t₀)⟩
  intro i hi; obtain ⟨t, ht⟩ := mem_dvspLimInfected_iff.mp hi
  exact (le_total t t₀).elim (fun h ↦ infected_dvsp_mono g τ S₀ v h ht)
    fun h ↦ (hinv t h).1 ▸ ht

/-- After a static-infection step `I(S_k) = I(S_{k+1})`, every uninfected agent has risk `≤ τ`. -/
theorem risk_le_of_prev_infected_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {k : ℕ}
    (hprev : (dvsp g τ S₀ v k).infected = (dvsp g τ S₀ v (k + 1)).infected) :
    ∀ j ∉ (dvsp g τ S₀ v (k + 1)).infected,
      ((dvsp g τ S₀ v (k + 1)).action j : ℝ) * viralExposure g (dvsp g τ S₀ v (k + 1)) j ≤ τ j := by
  intro j hj; rw [← dvspMidAt_eq_dvsp_succ_of_infected_eq hprev]; by_contra hgt
  apply hj; rw [infected_dvsp_succ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hgt⟩)

/-- If `1 ≤ t`, `I(S_{t-1}) = I(S_t)`, and `v t ∉ I(S_t)`, then `I(S_t) = I(S_{t+1})`. -/
theorem infected_succ_eq_of_notMem_of_prev_eq {n : ℕ} {g : Fin n → Fin n → ℝ} {τ : Fin n → ℝ}
    {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ} (ht : 1 ≤ t)
    (hprev : (dvsp g τ S₀ v (t - 1)).infected = (dvsp g τ S₀ v t).infected)
    (hnotMem : v t ∉ (dvsp g τ S₀ v t).infected)
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v (t + 1)).infected := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  simp only [Nat.add_sub_cancel] at hprev
  exact (infected_dvspStep_eq_of_notMem_and_risk_le hnotMem
    (risk_le_of_prev_infected_eq hprev) hg hτ).1.symm

/-- If `1 ≤ t`, `I(S_{t-1}) = I(S_t)`, `v t ∈ I(S_t)`, and `a_{v t}(S_t) = 1`, then
`I(S_t) = I(S_{t+1})`. -/
theorem infected_succ_eq_of_mem_action_one_of_prev_eq {n : ℕ} {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n} {t : ℕ} (ht : 1 ≤ t)
    (hprev : (dvsp g τ S₀ v (t - 1)).infected = (dvsp g τ S₀ v t).infected)
    (hmem : v t ∈ (dvsp g τ S₀ v t).infected) (hact : (dvsp g τ S₀ v t).action (v t) = 1) :
    (dvsp g τ S₀ v t).infected = (dvsp g τ S₀ v (t + 1)).infected := by
  have hbr : bestResponse g τ (dvsp g τ S₀ v t) (v t) = (dvsp g τ S₀ v t).action (v t) := by
    rw [bestResponse_of_mem_infected hmem, hact]
  exact congrArg EpidemicState.infected (dvsp_succ_eq_dvsp_of_bestResponse_eq ht hprev hbr).symm

/-- If `1 ≤ t₀`, `I(S_{t₀ - 1}) = I(S_{t₀})`, and all infected agents have action `1` at `t₀`,
then `dvspLimInfected g τ S₀ v = I(S_{t₀})`. -/
theorem dvspLimInfected_eq_of_prev_infected_eq_and_action_one {n : ℕ} {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n} {t₀ : ℕ} (ht₀ : 1 ≤ t₀)
    (hprev : (dvsp g τ S₀ v (t₀ - 1)).infected = (dvsp g τ S₀ v t₀).infected)
    (hone : ∀ k ∈ (dvsp g τ S₀ v t₀).infected, (dvsp g τ S₀ v t₀).action k = 1)
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    dvspLimInfected g τ S₀ v = (dvsp g τ S₀ v t₀).infected := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht₀
  simp only [Nat.add_sub_cancel] at hprev
  exact (dvspLimInfected_eq_of_isInfectedAbsorbing
    ⟨hone, risk_le_of_prev_infected_eq hprev⟩ hg hτ).2

/-- If `I(S₀) = {0}`, `a_i(S₀) ≤ τ i`, and `v s ≠ 0` for `s < t̂`, then `I(S_t) = {0}` for
`t ≤ t̂`. -/
theorem infected_eq_singleton_zero_of_lt_move {n : ℕ} [NeZero n] {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n} {t_hat : ℕ}
    (hI0 : S₀.infected = {0}) (ha0 : ∀ i : Fin n, (S₀.action i : ℝ) ≤ τ i)
    (hv0 : ∀ s < t_hat, v s ≠ 0) (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    ∀ t ≤ t_hat, (dvsp g τ S₀ v t).infected = {0} := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro ht
    rcases t with _ | k
    · exact hI0
    · have hk_lt : k < t_hat := Nat.lt_of_succ_le ht
      have hIk : (dvsp g τ S₀ v k).infected = {0} := ih k (Nat.lt_succ_self k) (Nat.le_of_lt hk_lt)
      have hvk_notMem : v k ∉ (dvsp g τ S₀ v k).infected := by
        rw [hIk, Finset.mem_singleton]; exact hv0 k hk_lt
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hrisk0 : ∀ j ∉ S₀.infected, (S₀.action j : ℝ) * viralExposure g S₀ j ≤ τ j :=
          fun j _ ↦ (mul_le_of_le_one_right (S₀.action j).2.1
            (viralExposure_le_one fun q hq ↦ hg j q hq.symm)).trans (ha0 j)
        rw [dvsp_succ, dvsp_zero, (infected_dvspStep_eq_of_notMem_and_risk_le
          (by simpa using hvk_notMem) hrisk0 hg hτ).1, hI0]
      · rw [← infected_succ_eq_of_notMem_of_prev_eq hk_pos
          ((ih (k - 1) (by omega) (by omega)).trans hIk.symm) hvk_notMem hg hτ, hIk]

/-- If `I(S₀) = {0}` and `a_i(S₀) ≤ τ i`, then `I(S_{firstMoveTime v 0}) = {0}`. -/
theorem infected_firstMoveTime_zero_eq_singleton {n : ℕ} [NeZero n] {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n}
    (hI0 : S₀.infected = {0}) (ha0 : ∀ i : Fin n, (S₀.action i : ℝ) ≤ τ i)
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    (dvsp g τ S₀ v (firstMoveTime v 0)).infected = {0} :=
  infected_eq_singleton_zero_of_lt_move hI0 ha0 (fun _ hs ↦ ne_of_lt_firstMoveTime hs) hg hτ
    (firstMoveTime v 0) le_rfl

/-- If at `t₀` all infected agents have action `1` and all uninfected agents have action `≤ τ j`,
then `dvspLimInfected g τ S₀ v = I(S_{t₀})`. -/
theorem dvspLimInfected_eq_of_action_one_and_le_tau {n : ℕ} {g : Fin n → Fin n → ℝ}
    {τ : Fin n → ℝ} {S₀ : EpidemicState n} {v : ℕ → Fin n} {t₀ : ℕ}
    (hone : ∀ k ∈ (dvsp g τ S₀ v t₀).infected, (dvsp g τ S₀ v t₀).action k = 1)
    (hle : ∀ j ∉ (dvsp g τ S₀ v t₀).infected, ((dvsp g τ S₀ v t₀).action j : ℝ) ≤ τ j)
    (hg : ∀ i j, i ≠ j → 0 ≤ g i j) (hτ : ∀ i, 0 ≤ τ i) :
    dvspLimInfected g τ S₀ v = (dvsp g τ S₀ v t₀).infected :=
  (dvspLimInfected_eq_of_isInfectedAbsorbing ⟨hone, fun j hj ↦
    (mul_le_of_le_one_right ((dvsp g τ S₀ v t₀).action j).2.1
      (viralExposure_le_one fun q hq ↦ hg j q hq.symm)).trans (hle j hj)⟩ hg hτ).2

end AbsorbingAndAppendixB

end Papers.arxiv_2303_09771
