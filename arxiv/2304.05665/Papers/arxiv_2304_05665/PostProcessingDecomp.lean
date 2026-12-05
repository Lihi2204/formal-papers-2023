module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.N. van Lieshout, D.T.J. van der Schaft,
   "Dynamic Discretization Discovery for the Multi-Depot Vehicle Scheduling Problem with Trip
   Shifting", arXiv:2304.05665v1, https://arxiv.org/abs/2304.05665v1. Original paper copyright (c)
   2023 R.N. van Lieshout, D.T.J. van der Schaft, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05665.ComponentDecomposition
public import Papers.arxiv_2304_05665.PostProcessing

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Cost-Increase Counterexample to Unguarded Post-Processing Duty Decomposition

Constructs the 7-trip, 2-location, 1-depot MDVSP-TS counterexample
`postProcessDecompSampleInstance` for Section 4.5.2 (`4DDD.tex:239-242`, `194`) of
`arXiv:2304.05665`, showing that optimizing `postProcessDecompObj` over duties supported by a
weakly connected component (`solutionComponentDigraph`) without an explicit cost bound or flow
conservation constraint can strictly increase total operating cost (`4001 → 5003`). Proved under
standard Lean axioms.

## Main declarations

- `postProcessDecompSampleInstance`.
- `ppSample_opt_lower_bound`, `ppSample_zeroDev_impossible_at_opt`.
- `erratum_postProcessDecomp_costIncrease`.

## Source correspondence

Corresponds to Section 4.5.2 (`4DDD.tex:194, 239-242`) of `arXiv:2304.05665`.
-/

@[expose] public section

namespace Papers.arxiv_2304_05665

open Finset

/-! ### 1. 7-trip counterexample instance and optimality lower bound -/

/-- A 2-location, 1-depot, 7-trip MDVSP-TS instance with `deltaMax = 1`, positive trip
durations, and unit distinct-location travel times, exhibiting cost increase under unguarded
post-processing duty decomposition (`4DDD.tex:239-242`). -/
def postProcessDecompSampleInstance : MDVSPTS (Fin 2) (Fin 1) (Fin 7) where
  trip
    | 0 => ⟨0, 0, 14, 15, by decide⟩
    | 1 => ⟨0, 1, 16, 21, by decide⟩
    | 2 => ⟨0, 1, 15, 20, by decide⟩
    | 3 => ⟨0, 1, 15, 25, by decide⟩
    | 4 => ⟨1, 0, 19, 24, by decide⟩
    | 5 => ⟨0, 0, 15, 25, by decide⟩
    | 6 => ⟨1, 0, 21, 26, by decide⟩
  depotLoc _ := 0
  tau k l := if k = l then 0 else 1
  deltaMax := 1
  vehOutCost _ := 500
  vehInCost _ := 500
  tau_nonneg _ _ := by split_ifs <;> decide
  tau_self _ := by simp
  tau_triangle k j l := by fin_cases k <;> fin_cases j <;> fin_cases l <;> decide
  vehOutCost_nonneg _ := by decide
  vehInCost_nonneg _ := by decide

private theorem ppSample_last_trip_endLoc {ts : List (Fin 7)} (hle : ts ≠ [])
    (hfeas : IsIntFeasibleDuty postProcessDecompSampleInstance ts) (h3 : (3 : Fin 7) ∈ ts) :
    (postProcessDecompSampleInstance.trip (ts.getLast hle)).endLoc = 1 := by
  obtain ⟨sched, hsched⟩ := hfeas
  obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp h3
  have hk_last : k = ts.length - 1 := by
    by_contra hne
    have hk1 : k + 1 < ts.length := by omega
    have hlo := (hsched.1 ⟨k, hk⟩).1
    have hhi := (hsched.1 ⟨k + 1, hk1⟩).2
    have hstep := hsched.2 k hk1
    simp only [Fin.getElem_fin] at hlo hhi
    generalize hnx : ts[k + 1] = nx at hstep hhi
    rw [htk] at hstep hlo
    fin_cases nx <;>
      simp [postProcessDecompSampleInstance, MDVSPTS.seqTravel_def, Trip.duration_def]
        at hstep hlo hhi <;>
      omega
  have helem : ts[ts.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hle) Nat.one_pos) = 3 := by
    rw [← htk]; congr 1; exact hk_last.symm
  rw [List.getLast_eq_getElem hle, helem]; rfl

private theorem ppSample_cost_ge_1000 (d : VehicleDuty (Fin 1) (Fin 7)) (hne : d.trips ≠ []) :
    1000 ≤ d.cost postProcessDecompSampleInstance := by
  rcases d with ⟨dep, _ | ⟨m₀, rest⟩⟩
  · exact absurd rfl hne
  · have htn := tailDeadheadCost_nonneg postProcessDecompSampleInstance
      (postProcessDecompSampleInstance.depotLoc dep) rest m₀
    have htau := postProcessDecompSampleInstance.tau_nonneg
      (postProcessDecompSampleInstance.depotLoc dep)
      (postProcessDecompSampleInstance.trip m₀).startLoc
    have hdep : dep = 0 := Subsingleton.elim dep 0
    subst hdep
    simp only [VehicleDuty.cost_cons, postProcessDecompSampleInstance] at htn htau ⊢
    omega

private theorem ppSample_tailDeadhead_endOne (rest : List (Fin 7)) :
    ∀ m₀ : Fin 7,
      (postProcessDecompSampleInstance.trip ((m₀ :: rest).getLast (List.cons_ne_nil _ _))).endLoc =
        1 →
      1 ≤ tailDeadheadCost postProcessDecompSampleInstance 0 rest m₀ := by
  induction rest with
  | nil =>
    intro m₀ hend
    rw [List.getLast_singleton] at hend
    rw [tailDeadheadCost_nil, hend]
    exact le_of_eq (by decide : (1 : ℤ) = postProcessDecompSampleInstance.tau 1 0)
  | cons a r ih =>
    intro m₀ hend
    rw [tailDeadheadCost_cons]
    have htau := postProcessDecompSampleInstance.tau_nonneg
      (postProcessDecompSampleInstance.trip m₀).endLoc
      (postProcessDecompSampleInstance.trip a).startLoc
    have hrec := ih a (by simpa using hend)
    omega

private theorem ppSample_cost_endOne (d : VehicleDuty (Fin 1) (Fin 7)) (hne : d.trips ≠ [])
    (hend : (postProcessDecompSampleInstance.trip (d.trips.getLast hne)).endLoc = 1) :
    1001 ≤ d.cost postProcessDecompSampleInstance := by
  rcases d with ⟨dep, _ | ⟨m₀, rest⟩⟩
  · exact absurd rfl hne
  · have hdep : dep = 0 := Subsingleton.elim dep 0
    subst hdep
    have htail := ppSample_tailDeadhead_endOne rest m₀ hend
    have htau := postProcessDecompSampleInstance.tau_nonneg
      (postProcessDecompSampleInstance.depotLoc 0)
      (postProcessDecompSampleInstance.trip m₀).startLoc
    have hdl : postProcessDecompSampleInstance.depotLoc 0 = 0 := rfl
    have hvo : postProcessDecompSampleInstance.vehOutCost 0 = 500 := rfl
    have hvi : postProcessDecompSampleInstance.vehInCost 0 = 500 := rfl
    rw [hdl] at htau
    rw [VehicleDuty.cost_cons, hdl, hvo, hvi]
    omega

private theorem two_le_list_sum (l : List ℕ) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hne : i ≠ j) : l[i] + l[j] ≤ l.sum := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a ls ih =>
    rcases i with _ | i <;> rcases j with _ | j
    · exact absurd rfl hne
    · have hj' : j < ls.length := by simp only [List.length_cons] at hj; omega
      have hle : ls[j] ≤ ls.sum := List.le_sum_of_mem (List.getElem_mem hj')
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
      omega
    · have hi' : i < ls.length := by simp only [List.length_cons] at hi; omega
      have hle : ls[i] ≤ ls.sum := List.le_sum_of_mem (List.getElem_mem hi')
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, List.sum_cons]
      omega
    · have hi' : i < ls.length := by simp only [List.length_cons] at hi; omega
      have hj' : j < ls.length := by simp only [List.length_cons] at hj; omega
      have hrec := ih hi' hj' (by omega)
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

private theorem ppSample_cover_index {duties : List (VehicleDuty (Fin 1) (Fin 7))}
    (hfull : IsFullSchedule duties) (m : Fin 7) :
    ∃ i : Fin duties.length, m ∈ duties[i.1].trips := by
  have hcov := hfull.2 m
  by_contra hnone; push Not at hnone
  have h0 : (duties.map fun d ↦ d.trips.count m).sum = 0 := by
    rw [List.sum_eq_zero_iff]
    intro c hc
    rcases List.mem_map.mp hc with ⟨d, hd, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
    exact List.count_eq_zero.mpr (hnone ⟨i, hi⟩)
  omega

private theorem ppSample_pairwise_disjoint {duties : List (VehicleDuty (Fin 1) (Fin 7))}
    (hfull : IsFullSchedule duties) {m : Fin 7} {i j : Fin duties.length}
    (hi : m ∈ duties[i.1].trips) (hj : m ∈ duties[j.1].trips) : i = j := by
  by_contra hne
  have hne_val : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
  let l := duties.map fun d ↦ d.trips.count m
  have hi' : i.1 < l.length := by simp [l]
  have hj' : j.1 < l.length := by simp [l]
  have hsum := two_le_list_sum l hi' hj' hne_val
  have hci : 1 ≤ l[i.1] := by
    dsimp only [l]; rw [List.getElem_map]; exact List.count_pos_iff.mpr hi
  have hcj : 1 ≤ l[j.1] := by
    dsimp only [l]; rw [List.getElem_map]; exact List.count_pos_iff.mpr hj
  have hcov : l.sum = 1 := hfull.2 m
  omega

private theorem isIntDutySchedule_mono {L D M : Type*} (inst : MDVSPTS L D M) {ts : List M}
    {sched : Fin ts.length → ℤ} (hsched : IsIntDutySchedule inst ts sched) :
    ∀ {k l : ℕ} (hk : k < ts.length) (hl : l < ts.length), k < l →
      sched ⟨k, hk⟩ + (inst.trip ts[k]).duration ≤ sched ⟨l, hl⟩ := by
  intro k l hk hl hkl
  have hstep : ∀ (j : ℕ) (hj : j + 1 < ts.length),
      sched ⟨j, Nat.lt_of_succ_lt hj⟩ + (inst.trip ts[j]).duration ≤ sched ⟨j + 1, hj⟩ ∧
      sched ⟨j, Nat.lt_of_succ_lt hj⟩ ≤ sched ⟨j + 1, hj⟩ := fun j hj ↦ by
    have htr := hsched.2 j hj
    have htau := inst.tau_nonneg (inst.trip ts[j]).endLoc (inst.trip ts[j + 1]).startLoc
    have hdur := (inst.trip ts[j]).duration_nonneg
    rw [MDVSPTS.seqTravel_def] at htr
    exact ⟨by omega, by omega⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkl
  have hrec : ∀ d' l' (hl_eq : l' = k + d' + 1) (hl' : l' < ts.length),
      sched ⟨k, hk⟩ + (inst.trip ts[k]).duration ≤ sched ⟨l', hl'⟩ := by
    intro d'
    induction d' with
    | zero => rintro _ rfl hl'; exact (hstep k hl').1
    | succ d' ih =>
      rintro l' rfl hl'
      have hlt1 : k + d' + 1 < ts.length := by omega
      exact (ih (k + d' + 1) rfl hlt1).trans (hstep (k + d' + 1) hl').2
  exact hrec d l hd hl

private theorem ppSample_late_incompatible {ts : List (Fin 7)}
    (hfeas : IsIntFeasibleDuty postProcessDecompSampleInstance ts) {a b : Fin 7}
    (ha3456 : a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6) (hb3456 : b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6)
    (hne : a ≠ b) (ha : a ∈ ts) (hb : b ∈ ts) : False := by
  obtain ⟨sched, hsched⟩ := hfeas
  obtain ⟨ka, hka, hta⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨kb, hkb, htb⟩ := List.mem_iff_getElem.mp hb
  have hne_k : ka ≠ kb := fun h ↦ by subst h; exact hne (hta.symm.trans htb)
  have hpair : ∀ x y : Fin 7,
      (x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6) → (y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6) →
      ∀ kx ky (hkx : kx < ts.length) (hky : ky < ts.length),
        ts[kx] = x → ts[ky] = y → kx < ky → False := by
    intro x y hx hy kx ky hkx hky htx hty hlt
    have hmono := isIntDutySchedule_mono postProcessDecompSampleInstance hsched hkx hky hlt
    have hlo := (hsched.1 ⟨kx, hkx⟩).1
    have hhi := (hsched.1 ⟨ky, hky⟩).2
    simp only [Fin.getElem_fin] at hlo hhi
    rw [htx] at hlo hmono
    rw [hty] at hhi
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      simp [postProcessDecompSampleInstance, Trip.duration_def] at hlo hhi hmono <;>
      omega
  rcases lt_or_gt_of_ne hne_k with hlt | hgt
  · exact hpair a b ha3456 hb3456 ka kb hka hkb hta htb hlt
  · exact hpair b a hb3456 ha3456 kb ka hkb hka htb hta hgt

/-- Every integer-time feasible full schedule for `postProcessDecompSampleInstance` has total
operating cost at least `4001`. -/
theorem ppSample_opt_lower_bound {duties : List (VehicleDuty (Fin 1) (Fin 7))}
    (hfull : IsFullSchedule duties)
    (hfeas : ∀ d ∈ duties, IsIntFeasibleDuty postProcessDecompSampleInstance d.trips) :
    4001 ≤ totalDutyCost postProcessDecompSampleInstance duties := by
  obtain ⟨i3, hm3⟩ := ppSample_cover_index hfull 3
  obtain ⟨i4, hm4⟩ := ppSample_cover_index hfull 4
  obtain ⟨i5, hm5⟩ := ppSample_cover_index hfull 5
  obtain ⟨i6, hm6⟩ := ppSample_cover_index hfull 6
  have hne34 : i3 ≠ i4 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inl rfl)) (by decide) hm3 (h ▸ hm4)
  have hne35 : i3 ≠ i5 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) hm3 (h ▸ hm5)
  have hne36 : i3 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm3 (h ▸ hm6)
  have hne45 : i4 ≠ i5 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i4.isLt)) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) hm4 (h ▸ hm5)
  have hne46 : i4 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i4.isLt)) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm4 (h ▸ hm6)
  have hne56 : i5 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i5.isLt))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm5 (h ▸ hm6)
  let c : Fin duties.length → ℤ := fun i ↦ duties[i.1].cost postProcessDecompSampleInstance
  have hsum_eq : totalDutyCost postProcessDecompSampleInstance duties =
      ∑ i : Fin duties.length, c i := by
    rw [totalDutyCost_def, Fin.sum_univ_def]
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp [c]
  have hc3 : 1001 ≤ c i3 := by
    have hne3 := hfull.1 duties[i3.1] (List.getElem_mem i3.isLt)
    have hl3 := ppSample_last_trip_endLoc hne3 (hfeas _ (List.getElem_mem i3.isLt)) hm3
    exact ppSample_cost_endOne duties[i3.1] hne3 hl3
  have hc_ge : ∀ i : Fin duties.length, 1000 ≤ c i := fun i ↦
    ppSample_cost_ge_1000 duties[i.1] (hfull.1 _ (List.getElem_mem i.isLt))
  let S : Finset (Fin duties.length) := {i3, i4, i5, i6}
  have hsub : ∑ i ∈ S, c i ≤ ∑ i : Fin duties.length, c i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦
      duties[i.1].cost_nonneg postProcessDecompSampleInstance
  have hS : ∑ i ∈ S, c i = c i3 + c i4 + c i5 + c i6 := by
    simp only [S]
    rw [Finset.sum_insert (by simp [hne34, hne35, hne36]),
      Finset.sum_insert (by simp [hne45, hne46]),
      Finset.sum_pair hne56]
    ring
  rw [hsum_eq]
  have h4 := hc_ge i4
  have h5 := hc_ge i5
  have h6 := hc_ge i6
  omega

private theorem ppSample_next_of_unshifted_one (x : Fin 7)
    (hstep : (postProcessDecompSampleInstance.trip 1).schedStart +
      postProcessDecompSampleInstance.seqTravel 1 x ≤
      (postProcessDecompSampleInstance.trip x).schedStart) : x = 6 := by
  (fin_cases x <;>
    simp [postProcessDecompSampleInstance, MDVSPTS.seqTravel_def, Trip.duration_def] at hstep)
  dsimp only; rfl

private theorem ppSample_next_of_unshifted_two (x : Fin 7)
    (hstep : (postProcessDecompSampleInstance.trip 2).schedStart +
      postProcessDecompSampleInstance.seqTravel 2 x ≤
      (postProcessDecompSampleInstance.trip x).schedStart) : x = 6 := by
  (fin_cases x <;>
    simp [postProcessDecompSampleInstance, MDVSPTS.seqTravel_def, Trip.duration_def] at hstep)
  dsimp only; rfl

private theorem ppSample_unshifted_next_eq_six {ts : List (Fin 7)} {k : ℕ}
    (hk : k < ts.length) (hk1 : k + 1 < ts.length)
    (hsched : IsIntDutySchedule postProcessDecompSampleInstance ts
      (fun i ↦ (postProcessDecompSampleInstance.trip ts[i]).schedStart))
    (hm : ts[k] = 1 ∨ ts[k] = 2) : ts[k + 1] = 6 := by
  have hstep := hsched.2 k hk1
  simp only [Fin.getElem_fin] at hstep
  rcases hm with h1 | h2
  · rw [h1] at hstep; exact ppSample_next_of_unshifted_one _ hstep
  · rw [h2] at hstep; exact ppSample_next_of_unshifted_two _ hstep

/-- No optimal full schedule (`totalDutyCost ≤ 4001`) for `postProcessDecompSampleInstance` can
simultaneously achieve zero post-processing deviation on all of its duties. -/
theorem ppSample_zeroDev_impossible_at_opt {duties : List (VehicleDuty (Fin 1) (Fin 7))}
    (hfull : IsFullSchedule duties)
    (hfeas : ∀ d ∈ duties, IsIntFeasibleDuty postProcessDecompSampleInstance d.trips)
    (hle : totalDutyCost postProcessDecompSampleInstance duties ≤ 4001)
    (hdev0 : ∀ d ∈ duties, minDutyDeviation postProcessDecompSampleInstance d.trips = 0) :
    False := by
  obtain ⟨i3, hm3⟩ := ppSample_cover_index hfull 3
  obtain ⟨i4, hm4⟩ := ppSample_cover_index hfull 4
  obtain ⟨i5, hm5⟩ := ppSample_cover_index hfull 5
  obtain ⟨i6, hm6⟩ := ppSample_cover_index hfull 6
  obtain ⟨i1, hm1⟩ := ppSample_cover_index hfull 1
  obtain ⟨i2, hm2⟩ := ppSample_cover_index hfull 2
  have hne34 : i3 ≠ i4 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inl rfl)) (by decide) hm3 (h ▸ hm4)
  have hne35 : i3 ≠ i5 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) hm3 (h ▸ hm5)
  have hne36 : i3 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i3.isLt)) (Or.inl rfl)
      (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm3 (h ▸ hm6)
  have hne45 : i4 ≠ i5 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i4.isLt)) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inl rfl))) (by decide) hm4 (h ▸ hm5)
  have hne46 : i4 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i4.isLt)) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm4 (h ▸ hm6)
  have hne56 : i5 ≠ i6 := fun h ↦
    ppSample_late_incompatible (hfeas _ (List.getElem_mem i5.isLt))
      (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl))) (by decide) hm5 (h ▸ hm6)
  let c : Fin duties.length → ℤ := fun i ↦ duties[i.1].cost postProcessDecompSampleInstance
  have hsum_eq : totalDutyCost postProcessDecompSampleInstance duties =
      ∑ i : Fin duties.length, c i := by
    rw [totalDutyCost_def, Fin.sum_univ_def]
    congr 1
    exact List.ext_getElem (by simp) fun i hi _ ↦ by simp [c]
  have hc3 : 1001 ≤ c i3 := by
    have hne3 := hfull.1 duties[i3.1] (List.getElem_mem i3.isLt)
    exact ppSample_cost_endOne duties[i3.1] hne3
      (ppSample_last_trip_endLoc hne3 (hfeas _ (List.getElem_mem i3.isLt)) hm3)
  have hc_ge : ∀ i : Fin duties.length, 1000 ≤ c i := fun i ↦
    ppSample_cost_ge_1000 duties[i.1] (hfull.1 _ (List.getElem_mem i.isLt))
  let S : Finset (Fin duties.length) := {i3, i4, i5, i6}
  have hS : ∑ i ∈ S, c i = c i3 + c i4 + c i5 + c i6 := by
    simp only [S]
    rw [Finset.sum_insert (by simp [hne34, hne35, hne36]),
      Finset.sum_insert (by simp [hne45, hne46]),
      Finset.sum_pair hne56]
    ring
  have hallS : ∀ j : Fin duties.length, j ∈ S := fun j ↦ by
    by_contra hj
    have hsub : ∑ i ∈ insert j S, c i ≤ ∑ i : Fin duties.length, c i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (insert j S))
        fun i _ _ ↦ duties[i.1].cost_nonneg postProcessDecompSampleInstance
    rw [Finset.sum_insert hj, hS, ← hsum_eq] at hsub
    have hcj := hc_ge j; have hc4 := hc_ge i4; have hc5 := hc_ge i5; have hc6 := hc_ge i6
    omega
  have hno_extra_endOne : ∀ j : Fin duties.length, j ≠ i3 → 1001 ≤ c j → False := fun j hj hcj ↦ by
    have hsub : ∑ i ∈ S, c i ≤ ∑ i : Fin duties.length, c i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        fun i _ _ ↦ duties[i.1].cost_nonneg postProcessDecompSampleInstance
    rw [hS, ← hsum_eq] at hsub
    have hjS := hallS j
    simp only [S, mem_insert, mem_singleton, hj, false_or] at hjS
    have hc4 := hc_ge i4; have hc5 := hc_ge i5; have hc6 := hc_ge i6
    rcases hjS with rfl | rfl | rfl <;> omega
  have hunshifted : ∀ i : Fin duties.length,
      IsIntDutySchedule postProcessDecompSampleInstance duties[i.1].trips
        (fun idx ↦ (postProcessDecompSampleInstance.trip duties[i.1].trips[idx]).schedStart) := by
    intro i
    obtain ⟨sched, hsched⟩ := hfeas duties[i.1] (List.getElem_mem i.isLt)
    have hnn : ∀ idx : Fin duties[i.1].trips.length, 0 ≤ sched idx := fun idx ↦ by
      have hlo := (hsched.1 idx).1
      have h13 : ∀ x : Fin 7,
          13 ≤ (postProcessDecompSampleInstance.trip x).schedStart -
            (postProcessDecompSampleInstance.deltaMax : ℤ) := fun x ↦ by fin_cases x <;> decide
      have := h13 duties[i.1].trips[idx]
      omega
    exact (minDutyDeviation_eq_zero_iff postProcessDecompSampleInstance ⟨sched, hsched, hnn⟩).mp
      (hdev0 duties[i.1] (List.getElem_mem i.isLt)) |>.1
  have hne_i3 := hfull.1 duties[i3.1] (List.getElem_mem i3.isLt)
  have h3last : duties[i3.1].trips.getLast hne_i3 = 3 := by
    obtain ⟨k3, hk3, htk3⟩ := List.mem_iff_getElem.mp hm3
    have hl_not : k3 = duties[i3.1].trips.length - 1 := by
      by_contra hne3
      have hk31 : k3 + 1 < duties[i3.1].trips.length := by omega
      have hstep3 := (hunshifted i3).2 k3 hk31
      simp only [Fin.getElem_fin] at hstep3
      rw [htk3] at hstep3
      generalize hnx : duties[i3.1].trips[k3 + 1] = nx at hstep3
      fin_cases nx <;>
        simp [postProcessDecompSampleInstance, MDVSPTS.seqTravel_def,
          Trip.duration_def] at hstep3
    rw [List.getLast_eq_getElem hne_i3, ← htk3]; congr 1; exact hl_not.symm
  have hto6 : ∀ m : Fin 7, m = 1 ∨ m = 2 →
      (postProcessDecompSampleInstance.trip m).endLoc = 1 →
      ∀ (im : Fin duties.length), m ∈ duties[im.1].trips →
      ∃ (k : ℕ) (hk : k + 1 < duties[im.1].trips.length),
        duties[im.1].trips[k]'(by omega) = m ∧
        duties[im.1].trips[k + 1] = 6 ∧ im = i6 := by
    intro m hm_or hendm im hmm
    obtain ⟨k, hk, htk⟩ := List.mem_iff_getElem.mp hmm
    have hk1 : k + 1 < duties[im.1].trips.length := by
      by_contra hge
      have hkl : k = duties[im.1].trips.length - 1 := by omega
      have hne_im := hfull.1 duties[im.1] (List.getElem_mem im.isLt)
      have hlast_eq : duties[im.1].trips.getLast hne_im = m := by
        rw [List.getLast_eq_getElem hne_im, ← htk]; congr 1; exact hkl.symm
      have hcost_im : 1001 ≤ c im :=
        ppSample_cost_endOne duties[im.1] hne_im (by rw [hlast_eq]; exact hendm)
      by_cases him3 : im = i3
      · have hlast_eq' : duties[i3.1].trips.getLast hne_i3 = m := by
          have : duties[im.1].trips.getLast hne_im = m := hlast_eq
          subst him3; exact this
        rw [h3last] at hlast_eq'
        rcases hm_or with rfl | rfl <;> simp at hlast_eq'
      · exact hno_extra_endOne im him3 hcost_im
    have hnx6 : duties[im.1].trips[k + 1] = 6 :=
      ppSample_unshifted_next_eq_six hk hk1 (hunshifted im) (htk ▸ hm_or)
    have hm6' : (6 : Fin 7) ∈ duties[im.1].trips := hnx6 ▸ List.getElem_mem hk1
    exact ⟨k, hk1, htk, hnx6, ppSample_pairwise_disjoint hfull hm6' hm6⟩
  obtain ⟨k1, hk1, htk1, hnx1, h16⟩ := hto6 1 (Or.inl rfl) rfl i1 hm1
  obtain ⟨k2, hk2, htk2, hnx2, h26⟩ := hto6 2 (Or.inr rfl) rfl i2 hm2
  have hk1' : k1 + 1 < duties[i6.1].trips.length := h16 ▸ hk1
  have hk2' : k2 + 1 < duties[i6.1].trips.length := h26 ▸ hk2
  have hnx1' : duties[i6.1].trips[k1 + 1] = 6 := by
    have : duties[i1.1].trips[k1 + 1] = 6 := hnx1
    subst h16; exact this
  have hnx2' : duties[i6.1].trips[k2 + 1] = 6 := by
    have : duties[i2.1].trips[k2 + 1] = 6 := hnx2
    subst h26; exact this
  have hnodup6 : duties[i6.1].trips.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro m
    have hcov := hfull.2 m
    have hc_le : duties[i6.1].trips.count m ≤ (duties.map fun d ↦ d.trips.count m).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨duties[i6.1], List.getElem_mem i6.isLt, rfl⟩)
    omega
  have heq_idx : k1 + 1 = k2 + 1 :=
    (List.nodup_iff_injective_getElem.mp hnodup6)
      (a₁ := ⟨k1 + 1, hk1'⟩) (a₂ := ⟨k2 + 1, hk2'⟩) (hnx1'.trans hnx2'.symm) |>
      congrArg Fin.val
  have heq_k : k1 = k2 := by omega
  have hm1' : duties[i6.1].trips[k1]'(by omega) = 1 := by
    have : duties[i1.1].trips[k1] = 1 := htk1
    subst h16; exact this
  have hm2' : duties[i6.1].trips[k2]'(by omega) = 2 := by
    have : duties[i2.1].trips[k2] = 2 := htk2
    subst h26; exact this
  have h12 : (1 : Fin 7) = 2 := by
    calc (1 : Fin 7) = duties[i6.1].trips[k1] := hm1'.symm
      _ = duties[i6.1].trips[k2] := by congr 1
      _ = 2 := hm2'
  exact absurd h12 (by decide)

/-! ### 2. Full counterexample theorem for Section 4.5.2 -/

private theorem ppSample_minDev_zero_of_unshifted {p : List (Fin 7)}
    (hsched : IsIntDutySchedule postProcessDecompSampleInstance p
      (fun i ↦ (postProcessDecompSampleInstance.trip p[i]).schedStart)) :
    minDutyDeviation postProcessDecompSampleInstance p = 0 := by
  have hnn : ∀ i : Fin p.length, 0 ≤ (postProcessDecompSampleInstance.trip p[i]).schedStart := by
    intro i
    have h14 : ∀ x : Fin 7, 0 ≤ (postProcessDecompSampleInstance.trip x).schedStart :=
      fun x ↦ by fin_cases x <;> decide
    exact h14 p[i]
  exact (minDutyDeviation_eq_zero_iff postProcessDecompSampleInstance ⟨_, hsched, hnn⟩).mpr
    ⟨hsched, hnn⟩

private theorem walk_active_of_summand {L M : Type*} {nodes : L → Finset ℤ}
    {layer : TimeSpaceLayer L M nodes} {u₀ v₀ : LayerNode L nodes}
    (w : TauCeti.ArrowWalk (LayerArc layer) u₀ v₀)
    (a : Σ (u v : LayerNode L nodes), LayerArc layer u v)
    (ha : a ∈ w.arrows) : 0 < TauCeti.walkAssignment w (1 : ℤ) a.2.2 := by
  induction w with
  | nil => simp at ha
  | @cons wMid vEnd p e ih =>
    change a ∈ (TauCeti.ArrowWalk.cons p e).arrows at ha
    rw [TauCeti.ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    change 0 < TauCeti.walkAssignment (TauCeti.ArrowWalk.cons p e) (1 : ℤ) a.2.2
    rw [TauCeti.walkAssignment_cons]
    rcases ha with ha_p | rfl
    · have h1 := ih ha_p
      have h2 : 0 ≤ TauCeti.Assignment.single e (1 : ℤ) a.2.2 := by
        rw [TauCeti.Assignment.single_apply]; split_ifs <;> decide
      change 0 < TauCeti.walkAssignment p (1 : ℤ) a.2.2 +
        TauCeti.Assignment.single e (1 : ℤ) a.2.2
      omega
    · have h1 : 0 ≤ TauCeti.walkAssignment p (1 : ℤ) e :=
        TauCeti.walkAssignment_nonneg p (by decide : (0 : ℤ) ≤ 1) wMid vEnd e
      have h2 : TauCeti.Assignment.single e (1 : ℤ) e = 1 :=
        TauCeti.Assignment.single_apply_self e 1
      change 0 < TauCeti.walkAssignment p (1 : ℤ) e + TauCeti.Assignment.single e (1 : ℤ) e
      omega

/-- Erratum counterexample for Section 4.5.2 (`4DDD.tex:194, 239-242`): on
`postProcessDecompSampleInstance` (strictly positive trip durations and distinct-location travel
times, `deltaMax = 1`), the minimum achievable full-schedule cost is `OPT = 4001`, and every
optimal full schedule has strictly positive total timetable deviation. Yet on the single weakly
connected component `W` of an optimal flow `x`, minimizing `postProcessDecompObj` under only
binary selection and trip coverage (`IsDutyDecompCover`) admits a zero-deviation solution whose
operating cost strictly increases to `5003 > 4001`. -/
theorem erratum_postProcessDecomp_costIncrease :
    let inst := postProcessDecompSampleInstance
    (∀ m : Fin 7, 0 < (inst.trip m).duration) ∧
    (∀ k l : Fin 2, k ≠ l → 0 < inst.tau k l) ∧
    ∃ x : Fin 1 → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ,
      IsNetworkFlow (fullNetworkLayer inst) x ∧
      networkFlowCost inst (fullNetworkLayer inst) x = 4001 ∧
      (∀ duties : List (VehicleDuty (Fin 1) (Fin 7)), IsFullSchedule duties →
        (∀ d ∈ duties, IsContinuousFeasibleDuty inst d.trips) → 4001 ≤ totalDutyCost inst duties) ∧
      (∀ dutiesOpt : List (VehicleDuty (Fin 1) (Fin 7)), IsFullSchedule dutiesOpt →
        (∀ d ∈ dutiesOpt, IsContinuousFeasibleDuty inst d.trips) →
        totalDutyCost inst dutiesOpt ≤ 4001 →
        ∃ d ∈ dutiesOpt, 0 < minDutyDeviation inst d.trips) ∧
      ∃ (W : (solutionComponentDigraph (fullNetworkLayer inst) x).WCC)
        (P : Finset (VehicleDuty (Fin 1) (Fin 7))) (z : List (Fin 7) → ℝ),
        (∀ p ∈ P, p.trips ≠ [] ∧ p.trips.Nodup ∧ IsContinuousFeasibleDuty inst p.trips ∧
          ∃ w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd,
            walkTrips w = p.trips ∧ IsWalkSupportedByWCC x W w) ∧
        (∀ ts ∈ ([⟨0, [0, 3]⟩, ⟨0, [1, 4]⟩, ⟨0, [2, 6]⟩, ⟨0, [5]⟩] :
            List (VehicleDuty (Fin 1) (Fin 7))),
          ts ∈ P ∧
            ∃ w : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd,
              walkTrips w = ts.trips ∧ IsWalkActiveInFlow x w ∧
                IsWalkSupportedByWCC x W w) ∧
        IsDutyDecompCover Finset.univ (P.image VehicleDuty.trips) z ∧
        postProcessDecompObj inst (P.image VehicleDuty.trips) z = 0 ∧
        (let sel := (P.filter fun p ↦ z p.trips = 1).toList;
          IsFullSchedule sel ∧ (∀ d ∈ sel, IsContinuousFeasibleDuty inst d.trips) ∧
          4001 < totalDutyCost inst sel ∧ totalDutyCost inst sel = 5003 ∧
          ¬ IsCostPreservingPostProcessDecomp inst P (fun d ↦ z d.trips) 4001) := by
  classical
  intro inst
  have hdur : ∀ m : Fin 7, 0 < (inst.trip m).duration := fun m ↦ by
    fin_cases m <;> simp [Trip.duration_def, inst, postProcessDecompSampleInstance]
  have htau : ∀ k l : Fin 2, k ≠ l → 0 < inst.tau k l := fun k l hne ↦ by
    fin_cases k <;> fin_cases l <;> simp_all [inst, postProcessDecompSampleInstance]
  have h0_14 : (14 : ℤ) ∈ fullNodes inst 0 := mem_fullNodes_start inst 0 (by decide) (by decide)
  have h0_15 : (15 : ℤ) ∈ fullNodes inst 0 := by
    have h := mem_fullNodes_end inst 0 (t := 14) (by decide) (by decide)
    simp only [Trip.duration_def, inst] at h
    exact h
  have h1_25 : (25 : ℤ) ∈ fullNodes inst 1 := by
    have h := mem_fullNodes_end inst 3 (t := 15) (by decide) (by decide)
    simp only [Trip.duration_def, inst] at h
    exact h
  have h1_20 : (20 : ℤ) ∈ fullNodes inst 1 := by
    have h := mem_fullNodes_end inst 1 (t := 15) (by decide) (by decide)
    simp only [Trip.duration_def, inst] at h
    exact h
  have h0_25 : (25 : ℤ) ∈ fullNodes inst 0 := by
    have h := mem_fullNodes_end inst 4 (t := 20) (by decide) (by decide)
    simp only [Trip.duration_def, inst] at h
    exact h
  have h1_21 : (21 : ℤ) ∈ fullNodes inst 1 := mem_fullNodes_start inst 6 (by decide) (by decide)
  have h0_26 : (26 : ℤ) ∈ fullNodes inst 0 := by
    have h := mem_fullNodes_end inst 6 (t := 21) (by decide) (by decide)
    simp only [Trip.duration_def, inst] at h
    exact h
  have htr0 : (fullNetworkLayer inst).hasTrip 0 0 14 0 15 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr1 : (fullNetworkLayer inst).hasTrip 1 0 15 1 20 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr2 : (fullNetworkLayer inst).hasTrip 2 0 15 1 20 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr3 : (fullNetworkLayer inst).hasTrip 3 0 15 1 25 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr4 : (fullNetworkLayer inst).hasTrip 4 1 20 0 25 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr5 : (fullNetworkLayer inst).hasTrip 5 0 15 0 25 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have htr6 : (fullNetworkLayer inst).hasTrip 6 1 21 0 26 := by
    rw [fullNetworkLayer_hasTrip_iff, Trip.duration_def]; refine ⟨rfl, rfl, ?_, ?_, ?_⟩ <;> decide
  have hwait1 : (fullNetworkLayer inst).hasWait 1 20 21 :=
    ⟨h1_20, h1_21, by decide, fun t'' _ ↦ by omega⟩
  let w03 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
            (LayerArc.pullOut (hl := h0_14) trivial))
          (LayerArc.trip (hk := h0_14) (hl := h0_15) 0 htr0))
        (LayerArc.trip (hk := h0_15) (hl := h1_25) 3 htr3))
      (LayerArc.pullIn (hl := h1_25) trivial)
  let w14 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
            (LayerArc.pullOut (hl := h0_15) trivial))
          (LayerArc.trip (hk := h0_15) (hl := h1_20) 1 htr1))
        (LayerArc.trip (hk := h1_20) (hl := h0_25) 4 htr4))
      (LayerArc.pullIn (hl := h0_25) trivial)
  let w26 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
              (LayerArc.pullOut (hl := h0_15) trivial))
            (LayerArc.trip (hk := h0_15) (hl := h1_20) 2 htr2))
          (LayerArc.wait (ht := h1_20) (ht' := h1_21) hwait1))
        (LayerArc.trip (hk := h1_21) (hl := h0_26) 6 htr6))
      (LayerArc.pullIn (hl := h0_26) trivial)
  let w5 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
          (LayerArc.pullOut (hl := h0_15) trivial))
        (LayerArc.trip (hk := h0_15) (hl := h0_25) 5 htr5))
      (LayerArc.pullIn (hl := h0_25) trivial)
  let w16 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons
          (TauCeti.ArrowWalk.cons
            (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
              (LayerArc.pullOut (hl := h0_15) trivial))
            (LayerArc.trip (hk := h0_15) (hl := h1_20) 1 htr1))
          (LayerArc.wait (ht := h1_20) (ht' := h1_21) hwait1))
        (LayerArc.trip (hk := h1_21) (hl := h0_26) 6 htr6))
      (LayerArc.pullIn (hl := h0_26) trivial)
  let w2 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
          (LayerArc.pullOut (hl := h0_15) trivial))
        (LayerArc.trip (hk := h0_15) (hl := h1_20) 2 htr2))
      (LayerArc.pullIn (hl := h1_20) trivial)
  let w4 : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst)) .depotStart .depotEnd :=
    TauCeti.ArrowWalk.cons
      (TauCeti.ArrowWalk.cons
        (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil _)
          (LayerArc.pullOut (hl := h1_20) trivial))
        (LayerArc.trip (hk := h1_20) (hl := h0_25) 4 htr4))
      (LayerArc.pullIn (hl := h0_25) trivial)
  let x : Fin 1 → TauCeti.Assignment (LayerArc (fullNetworkLayer inst)) ℤ := fun _ ↦
    TauCeti.walkAssignment w03 1 + TauCeti.walkAssignment w14 1 +
      TauCeti.walkAssignment w26 1 + TauCeti.walkAssignment w5 1
  have hx_flow : IsNetworkFlow (fullNetworkLayer inst) x := by
    refine ⟨fun d u v e ↦ ?_, fun d v hv1 hv2 ↦ ?_, fun m ↦ ?_⟩
    · fin_cases d
      change 0 ≤ TauCeti.walkAssignment w03 (1 : ℤ) e + TauCeti.walkAssignment w14 (1 : ℤ) e +
        TauCeti.walkAssignment w26 (1 : ℤ) e + TauCeti.walkAssignment w5 (1 : ℤ) e
      have h1 : 0 ≤ TauCeti.walkAssignment w03 (1 : ℤ) e :=
        TauCeti.walkAssignment_nonneg w03 (by decide : (0 : ℤ) ≤ 1) u v e
      have h2 : 0 ≤ TauCeti.walkAssignment w14 (1 : ℤ) e :=
        TauCeti.walkAssignment_nonneg w14 (by decide : (0 : ℤ) ≤ 1) u v e
      have h3 : 0 ≤ TauCeti.walkAssignment w26 (1 : ℤ) e :=
        TauCeti.walkAssignment_nonneg w26 (by decide : (0 : ℤ) ≤ 1) u v e
      have h4 : 0 ≤ TauCeti.walkAssignment w5 (1 : ℤ) e :=
        TauCeti.walkAssignment_nonneg w5 (by decide : (0 : ℤ) ≤ 1) u v e
      omega
    · fin_cases d
      change TauCeti.excessAt (TauCeti.walkAssignment w03 1 + TauCeti.walkAssignment w14 1 +
        TauCeti.walkAssignment w26 1 + TauCeti.walkAssignment w5 1) v = 0
      simp [TauCeti.excessAt_add, TauCeti.excessAt_walkAssignment, hv1, hv2]
    · simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, x,
        tripFlow_add, tripFlow_walkAssignment, one_mul]
      have hwt03 : walkTrips w03 = [0, 3] := by
        simp only [w03, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
      have hwt14 : walkTrips w14 = [1, 4] := by
        simp only [w14, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
      have hwt26 : walkTrips w26 = [2, 6] := by
        simp only [w26, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
      have hwt5 : walkTrips w5 = [5] := by
        simp only [w5, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append]
      rw [hwt03, hwt14, hwt26, hwt5]
      fin_cases m <;> decide
  have hx_cost : networkFlowCost inst (fullNetworkLayer inst) x = 4001 := by
    simp only [networkFlowCost_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      x, TauCeti.assignmentCost_add_right, TauCeti.assignmentCost_walkAssignment, smul_eq_mul,
      one_mul]
    have hpo_eq : ∀ {t : ℤ} {hl : t ∈ fullNodes inst 0},
        layerArcCost inst (fullNetworkLayer inst) 0
          (LayerArc.pullOut (hl := hl) trivial) = 500 := by
      intro t hl
      rw [layerArcCost_pullOut inst (fullNetworkLayer inst) 0 trivial]
      simp [inst, postProcessDecompSampleInstance]
    have hpi0_eq : ∀ {t : ℤ} {hl : t ∈ fullNodes inst 0},
        layerArcCost inst (fullNetworkLayer inst) 0
          (LayerArc.pullIn (hl := hl) trivial) = 500 := by
      intro t hl
      rw [layerArcCost_pullIn inst (fullNetworkLayer inst) 0 trivial]
      simp [inst, postProcessDecompSampleInstance]
    have hpi1_eq : ∀ {t : ℤ} {hl : t ∈ fullNodes inst 1},
        layerArcCost inst (fullNetworkLayer inst) 0
          (LayerArc.pullIn (hl := hl) trivial) = 501 := by
      intro t hl
      rw [layerArcCost_pullIn inst (fullNetworkLayer inst) 0 trivial]
      simp [inst, postProcessDecompSampleInstance]
    have hw03c : TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) 0) w03 = 1001 := by
      simp only [w03, TauCeti.walkCost_cons, TauCeti.walkCost_nil, layerArcCost_trip,
        hpo_eq, hpi1_eq]
      norm_num
    have hw14c : TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) 0) w14 = 1000 := by
      simp only [w14, TauCeti.walkCost_cons, TauCeti.walkCost_nil, layerArcCost_trip,
        hpo_eq, hpi0_eq]
      norm_num
    have hw26c : TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) 0) w26 = 1000 := by
      simp only [w26, TauCeti.walkCost_cons, TauCeti.walkCost_nil, layerArcCost_trip,
        layerArcCost_wait, hpo_eq, hpi0_eq]
      norm_num
    have hw5c : TauCeti.walkCost (layerArcCost inst (fullNetworkLayer inst) 0) w5 = 1000 := by
      simp only [w5, TauCeti.walkCost_cons, TauCeti.walkCost_nil, layerArcCost_trip,
        hpo_eq, hpi0_eq]
      norm_num
    rw [hw03c, hw14c, hw26c, hw5c]
    norm_num
  have hact_of : ∀ (w' : TauCeti.ArrowWalk (LayerArc (fullNetworkLayer inst))
      .depotStart .depotEnd),
      (∀ a ∈ w'.arrows,
        a ∈ w03.arrows ∨ a ∈ w14.arrows ∨ a ∈ w26.arrows ∨ a ∈ w5.arrows) →
      IsWalkActiveInFlow x w' := fun w' hmem a ha ↦ by
    refine ⟨0, ?_⟩
    change 0 < TauCeti.walkAssignment w03 (1 : ℤ) a.2.2 +
      TauCeti.walkAssignment w14 (1 : ℤ) a.2.2 +
      TauCeti.walkAssignment w26 (1 : ℤ) a.2.2 +
      TauCeti.walkAssignment w5 (1 : ℤ) a.2.2
    have hn1 : 0 ≤ TauCeti.walkAssignment w03 (1 : ℤ) a.2.2 :=
      TauCeti.walkAssignment_nonneg w03 (by decide : (0 : ℤ) ≤ 1) a.1 a.2.1 a.2.2
    have hn2 : 0 ≤ TauCeti.walkAssignment w14 (1 : ℤ) a.2.2 :=
      TauCeti.walkAssignment_nonneg w14 (by decide : (0 : ℤ) ≤ 1) a.1 a.2.1 a.2.2
    have hn3 : 0 ≤ TauCeti.walkAssignment w26 (1 : ℤ) a.2.2 :=
      TauCeti.walkAssignment_nonneg w26 (by decide : (0 : ℤ) ≤ 1) a.1 a.2.1 a.2.2
    have hn4 : 0 ≤ TauCeti.walkAssignment w5 (1 : ℤ) a.2.2 :=
      TauCeti.walkAssignment_nonneg w5 (by decide : (0 : ℤ) ≤ 1) a.1 a.2.1 a.2.2
    rcases hmem a ha with h | h | h | h
    · have := walk_active_of_summand w03 a h; linarith
    · have := walk_active_of_summand w14 a h; linarith
    · have := walk_active_of_summand w26 a h; linarith
    · have := walk_active_of_summand w5 a h; linarith
  have hact03 : IsWalkActiveInFlow x w03 := hact_of w03 fun a ha ↦ Or.inl ha
  have hact14 : IsWalkActiveInFlow x w14 := hact_of w14 fun a ha ↦ Or.inr (Or.inl ha)
  have hact26 : IsWalkActiveInFlow x w26 := hact_of w26 fun a ha ↦ Or.inr (Or.inr (Or.inl ha))
  have hact5 : IsWalkActiveInFlow x w5 := hact_of w5 fun a ha ↦ Or.inr (Or.inr (Or.inr ha))
  let s15 : StationNode (Fin 2) (fullNodes inst) := ⟨0, 15, h0_15⟩
  let W := (solutionComponentDigraph (fullNetworkLayer inst) x).toWCC s15
  have hs15_03 : stationToLayer s15 ∈ w03.vertices := by simp [w03, stationToLayer_def, s15]
  have hs15_14 : stationToLayer s15 ∈ w14.vertices := by simp [w14, stationToLayer_def, s15]
  have hs15_26 : stationToLayer s15 ∈ w26.vertices := by simp [w26, stationToLayer_def, s15]
  have hs15_5 : stationToLayer s15 ∈ w5.vertices := by simp [w5, stationToLayer_def, s15]
  have hW03 : IsWalkSupportedByWCC x W w03 := isWalkSupportedByWCC_of_active x w03 hact03 hs15_03
  have hW14 : IsWalkSupportedByWCC x W w14 := isWalkSupportedByWCC_of_active x w14 hact14 hs15_14
  have hW26 : IsWalkSupportedByWCC x W w26 := isWalkSupportedByWCC_of_active x w26 hact26 hs15_26
  have hW5 : IsWalkSupportedByWCC x W w5 := isWalkSupportedByWCC_of_active x w5 hact5 hs15_5
  have hW16 : IsWalkSupportedByWCC x W w16 := by
    intro s hs
    simp only [w16, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((((hs | hs) | hs) | hs) | hs) | hs
    · exact absurd hs (by simp [stationToLayer_def])
    · exact hW14 s (by simp [w14, hs])
    · exact hW14 s (by simp [w14, hs])
    · exact hW26 s (by simp [w26, hs])
    · exact hW26 s (by simp [w26, hs])
    · exact absurd hs (by simp [stationToLayer_def])
  have hW2 : IsWalkSupportedByWCC x W w2 := by
    intro s hs
    simp only [w2, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact absurd hs (by simp [stationToLayer_def])
    · exact hW26 s (by simp [w26, hs])
    · exact hW26 s (by simp [w26, hs])
    · exact absurd hs (by simp [stationToLayer_def])
  have hW4 : IsWalkSupportedByWCC x W w4 := by
    intro s hs
    simp only [w4, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at hs
    rcases hs with ((hs | hs) | hs) | hs
    · exact absurd hs (by simp [stationToLayer_def])
    · exact hW14 s (by simp [w14, hs])
    · exact hW14 s (by simp [w14, hs])
    · exact absurd hs (by simp [stationToLayer_def])
  let P : Finset (VehicleDuty (Fin 1) (Fin 7)) :=
    {⟨0, [0, 3]⟩, ⟨0, [1, 4]⟩, ⟨0, [2, 6]⟩, ⟨0, [5]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩}
  let z : List (Fin 7) → ℝ := fun ts ↦
    if ts = [0, 3] ∨ ts = [1, 6] ∨ ts = [2] ∨ ts = [4] ∨ ts = [5] then 1 else 0
  have hu03 : IsIntDutySchedule inst [0, 3]
      (fun i ↦ (inst.trip ([0, 3] : List (Fin 7))[i]).schedStart) :=
    ⟨fun i ↦ by fin_cases i <;> simp [inst, postProcessDecompSampleInstance], fun i hi ↦ by
      rcases i with _ | k
      · simp [MDVSPTS.seqTravel_def, Trip.duration_def, inst, postProcessDecompSampleInstance]
      · simp at hi⟩
  have hf03 : IsIntFeasibleDuty inst [0, 3] := ⟨_, hu03⟩
  have hf14 : IsIntFeasibleDuty inst [1, 4] :=
    ⟨fun | 0 => 15 | 1 => 20,
      fun i ↦ by fin_cases i <;> simp [inst, postProcessDecompSampleInstance], fun i hi ↦ by
      rcases i with _ | k
      · simp [MDVSPTS.seqTravel_def, Trip.duration_def, inst, postProcessDecompSampleInstance]
      · simp at hi⟩
  have hf26 : IsIntFeasibleDuty inst [2, 6] :=
    ⟨fun | 0 => 15 | 1 => 21,
      fun i ↦ by fin_cases i <;> simp [inst, postProcessDecompSampleInstance], fun i hi ↦ by
      rcases i with _ | k
      · simp [MDVSPTS.seqTravel_def, Trip.duration_def, inst, postProcessDecompSampleInstance]
      · simp at hi⟩
  have hu5 : IsIntDutySchedule inst [5]
      (fun i ↦ (inst.trip ([5] : List (Fin 7))[i]).schedStart) :=
    ⟨fun i ↦ by fin_cases i; simp [inst, postProcessDecompSampleInstance], fun _ hi ↦ by simp at hi⟩
  have hf5 : IsIntFeasibleDuty inst [5] := ⟨_, hu5⟩
  have hu16 : IsIntDutySchedule inst [1, 6]
      (fun i ↦ (inst.trip ([1, 6] : List (Fin 7))[i]).schedStart) :=
    ⟨fun i ↦ by fin_cases i <;> simp [inst, postProcessDecompSampleInstance], fun i hi ↦ by
      rcases i with _ | k
      · simp [MDVSPTS.seqTravel_def, Trip.duration_def, inst, postProcessDecompSampleInstance]
      · simp at hi⟩
  have hf16 : IsIntFeasibleDuty inst [1, 6] := ⟨_, hu16⟩
  have hu2 : IsIntDutySchedule inst [2]
      (fun i ↦ (inst.trip ([2] : List (Fin 7))[i]).schedStart) :=
    ⟨fun i ↦ by fin_cases i; simp [inst, postProcessDecompSampleInstance], fun _ hi ↦ by simp at hi⟩
  have hf2 : IsIntFeasibleDuty inst [2] := ⟨_, hu2⟩
  have hu4 : IsIntDutySchedule inst [4]
      (fun i ↦ (inst.trip ([4] : List (Fin 7))[i]).schedStart) :=
    ⟨fun i ↦ by fin_cases i; simp [inst, postProcessDecompSampleInstance], fun _ hi ↦ by simp at hi⟩
  have hf4 : IsIntFeasibleDuty inst [4] := ⟨_, hu4⟩
  have hm03 : minDutyDeviation inst [0, 3] = 0 := ppSample_minDev_zero_of_unshifted hu03
  have hm16 : minDutyDeviation inst [1, 6] = 0 := ppSample_minDev_zero_of_unshifted hu16
  have hm2 : minDutyDeviation inst [2] = 0 := ppSample_minDev_zero_of_unshifted hu2
  have hm4 : minDutyDeviation inst [4] = 0 := ppSample_minDev_zero_of_unshifted hu4
  have hm5 : minDutyDeviation inst [5] = 0 := ppSample_minDev_zero_of_unshifted hu5
  have hPim : P.image VehicleDuty.trips =
      {[0, 3], [1, 4], [2, 6], [5], [1, 6], [2], [4]} := by
    simp [P, Finset.image_insert]
  have hcov : IsDutyDecompCover Finset.univ (P.image VehicleDuty.trips) z := by
    refine ⟨fun ts _ ↦ by dsimp only [z]; split_ifs <;> simp [Optimization.isBinary_iff],
      fun m _ ↦ ?_⟩
    rw [hPim, Finset.sum_filter]
    fin_cases m <;> simp [z]
  have hobj : postProcessDecompObj inst (P.image VehicleDuty.trips) z = 0 := by
    rw [postProcessDecompObj_def, hPim]
    refine Finset.sum_eq_zero fun ts hts ↦ ?_
    dsimp only [z]
    split_ifs with h
    · rcases h with rfl | rfl | rfl | rfl | rfl
      · simp [hm03]
      · simp [hm16]
      · simp [hm2]
      · simp [hm4]
      · simp [hm5]
    · simp
  let selFin : Finset (VehicleDuty (Fin 1) (Fin 7)) :=
    {⟨0, [0, 3]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩, ⟨0, [5]⟩}
  have hfilt : P.filter (fun p ↦ z p.trips = 1) = selFin := by
    ext p
    simp only [P, selFin, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, z]
    constructor
    · rintro ⟨hp, hz⟩
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at hz <;> simp
    · intro hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
  let sel := (P.filter fun p ↦ z p.trips = 1).toList
  have hsel_perm : sel.Perm [⟨0, [0, 3]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩, ⟨0, [5]⟩] := by
    dsimp only [sel]
    rw [hfilt]
    have hnd : ([⟨0, [0, 3]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩,
        ⟨0, [5]⟩] : List (VehicleDuty (Fin 1) (Fin 7))).Nodup := by
      simp [List.nodup_cons]
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).mpr fun a ↦ ?_
    simp only [selFin, Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false]
  have hsel_cost : totalDutyCost inst sel = 5003 := by
    have hsum_perm : totalDutyCost inst sel =
        totalDutyCost inst [⟨0, [0, 3]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩, ⟨0, [5]⟩] := by
      rw [totalDutyCost_def, totalDutyCost_def]
      exact (hsel_perm.map (VehicleDuty.cost inst)).sum_eq
    rw [hsum_perm]
    simp [totalDutyCost_cons, totalDutyCost_nil, VehicleDuty.cost_cons,
      tailDeadheadCost_cons, tailDeadheadCost_nil, inst, postProcessDecompSampleInstance]
  have hsel_full : IsFullSchedule sel := by
    refine ⟨fun d hd ↦ ?_, fun m ↦ ?_⟩
    · have hp := hsel_perm.mem_iff.mp hd
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> simp
    · have hsum_m : (sel.map fun d ↦ d.trips.count m).sum =
          (([⟨0, [0, 3]⟩, ⟨0, [1, 6]⟩, ⟨0, [2]⟩, ⟨0, [4]⟩, ⟨0, [5]⟩] :
            List (VehicleDuty (Fin 1) (Fin 7))).map fun d ↦ d.trips.count m).sum :=
        (hsel_perm.map fun d ↦ d.trips.count m).sum_eq
      rw [hsum_m]
      fin_cases m <;> decide
  have hsel_feas : ∀ d ∈ sel, IsContinuousFeasibleDuty inst d.trips := by
    intro d hd
    rw [isContinuousFeasibleDuty_iff_isIntFeasibleDuty]
    have hp := hsel_perm.mem_iff.mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact hf03
    · exact hf16
    · exact hf2
    · exact hf4
    · exact hf5
  have hnot_cp : ¬ IsCostPreservingPostProcessDecomp inst P (fun d ↦ z d.trips) 4001 := by
    intro hcp
    have hpres := isCostPreservingPostProcessDecomp_preserves_opt inst P (fun d ↦ z d.trips)
      4001 (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rcases Finset.mem_insert.mp hp with rfl | hp; · simp
        rw [Finset.mem_singleton.mp hp]; simp)
      (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rcases Finset.mem_insert.mp hp with rfl | hp; · decide
        rw [Finset.mem_singleton.mp hp]; decide)
      (fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf03
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf14
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf26
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf5
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf16
        rcases Finset.mem_insert.mp hp with rfl | hp; · exact hf2
        rw [Finset.mem_singleton.mp hp]; exact hf4) hcp
    have hle_sel : totalDutyCost inst sel ≤ 4001 := hpres.2.2
    omega
  refine ⟨hdur, htau, x, hx_flow, hx_cost, fun duties hf hc ↦ ?_,
    fun dutiesOpt hf hc hle ↦ ?_, W, P, z, fun p hp ↦ ?_, fun d hd ↦ ?_,
    hcov, hobj, hsel_full, hsel_feas, by change 4001 < totalDutyCost inst sel; omega,
    hsel_cost, hnot_cp⟩
  · exact ppSample_opt_lower_bound hf
      (fun d hd ↦ (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mp (hc d hd))
  · by_contra hno; push Not at hno
    exact ppSample_zeroDev_impossible_at_opt hf
      (fun d hd ↦ (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst d.trips).mp (hc d hd))
      hle (fun d hd ↦ Nat.eq_zero_of_le_zero (hno d hd))
  · rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf03, w03,
        by simp only [w03, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW03⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf14, w14,
        by simp only [w14, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW14⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf26, w26,
        by simp only [w26, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW26⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf5, w5,
        by simp only [w5, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW5⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf16, w16,
        by simp only [w16, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW16⟩
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨by simp, by decide,
        (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf2, w2,
        by simp only [w2, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW2⟩
    rw [Finset.mem_singleton.mp hp]
    exact ⟨by simp, by decide,
      (isContinuousFeasibleDuty_iff_isIntFeasibleDuty inst _).mpr hf4, w4,
      by simp only [w4, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append], hW4⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨by simp [P], w03,
        by simp only [w03, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append],
        hact03, hW03⟩
    · exact ⟨by simp [P], w14,
        by simp only [w14, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append],
        hact14, hW14⟩
    · exact ⟨by simp [P], w26,
        by simp only [w26, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append],
        hact26, hW26⟩
    · exact ⟨by simp [P], w5,
        by simp only [w5, walkTrips_cons, walkTrips_nil, List.nil_append, List.cons_append],
        hact5, hW5⟩

end Papers.arxiv_2304_05665
