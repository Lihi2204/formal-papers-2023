module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Montemanni, Mauro Dell'Amico,
   Andrea Corsini, "Parallel drone scheduling vehicle routing problems with collective drones",
   arXiv:2307.03523, https://arxiv.org/abs/2307.03523. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03523.MultiTruckCP

/-!
# Projection from `(CP3)` to `(CP2)` and Conditional Return-Time Bound for PDSVRP-c

Formalizes the projection from the 3-indices Constraint Programming model `(CP3)` to the
2-indices Constraint Programming model `(CP2)`, the resulting combinatorial schedule soundness
theorem for `(CP2)`, and the Section 3.2 general-travel-time conditional bound remark for
`arXiv:2307.03523`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2307_03523.cp3_to_cp2_feasible`: projection of any feasible `(CP3)` solution
  to a feasible `(CP2)` solution preserving `alpha`.
- `Papers.arxiv_2307_03523.schedule_to_cp2_feasible`: feasibility of every combinatorial
  schedule `sched : Schedule inst` in `(CP2)` with `alpha = sched.makespan`.
- `Papers.arxiv_2307_03523.cp2_general_travelTime_conditional`,
  `Papers.arxiv_2307_03523.cp2_eq_2b_implies_conditional`: Section 3.2 conditional return-time
  bound without the triangle inequality and implication from `(2b)`.

## Source correspondence

Corresponds to `PDSTSP-c404.tex` (`arXiv:2307.03523`):
- Section 3.2 (`\label{vrp2}`, equations `(1b)`–`(18b)` / `(17)`–`(33)` and line 233): 2-indices
  CP model `(CP2)` and general-travel-time conditional return-time remark.
- Section 3.3 (`\label{vrp3}`, equations `(1c)`–`(18c)` / `(34)`–`(50)`): 3-indices CP model
  `(CP3)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_03523

open PaperLib

private lemma cite_pos {P : Prop} (h : P) (x : ℝ) :
    @ite ℝ P (Classical.propDecidable _) x 0 = x :=
  (@ite_eq_left_iff ℝ P (Classical.propDecidable _) x 0).mpr fun hn ↦ (hn h).elim

private lemma cite_neg {P : Prop} (h : ¬ P) (x : ℝ) :
    @ite ℝ P (Classical.propDecidable _) x 0 = 0 :=
  (@ite_eq_right_iff ℝ P (Classical.propDecidable _) x 0).mpr fun hp ↦ (h hp).elim

private lemma isBinary_sum_of_le_one {α : Type*} (s : Finset α) {g : α → ℝ}
    (hg : ∀ a ∈ s, Optimization.IsBinary (g a)) (hle : ∑ a ∈ s, g a ≤ 1) :
    Optimization.IsBinary (∑ a ∈ s, g a) := by
  classical
  have hrew : ∑ a ∈ s, g a = ((s.filter fun a ↦ g a = 1).card : ℝ) := by
    have h1 : ∑ a ∈ s, g a = ∑ a ∈ s, (if g a = 1 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun a ha ↦ by
        rcases hg a ha with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
    rw [h1, Finset.sum_boole]
  rw [hrew] at hle ⊢
  have hc : (s.filter fun a ↦ g a = 1).card ≤ 1 := by exact_mod_cast hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with h0 | h1 <;>
    [simp [h0, Optimization.isBinary_iff]; simp [h1, Optimization.isBinary_iff]]

private lemma existsUnique_of_sum_binary_eq_one {α : Type*} [Fintype α] {g : α → ℝ}
    (hg : ∀ a, Optimization.IsBinary (g a)) (hsum : ∑ a : α, g a = 1) : ∃! a : α, g a = 1 := by
  classical
  have hex : ∃ a : α, g a = 1 := by
    by_contra hall; push Not at hall
    linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦ (hg a).eq_zero_of_ne_one (hall a)]
  obtain ⟨a, ha⟩ := hex
  refine ⟨a, ha, fun b hb ↦ ?_⟩
  by_contra hne
  have hle := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have hge := Finset.single_le_sum (fun x _ ↦ (hg x).nonneg)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ b⟩)
  linarith

/-! ### Projection from `(CP3)` to `(CP2)` -/

private def tourPrefixTime {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) (idx : ℕ) : ℝ :=
  if h0 : 0 < L.length then
    inst.truckTime none (some L[0]) +
      ∑ m ∈ Finset.range idx,
        if hm : m + 1 < L.length then inst.truckTime (some L[m]) (some L[m + 1]) else 0
  else 0

private lemma tourPrefixTime_nonneg {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) (idx : ℕ) : 0 ≤ tourPrefixTime inst L idx := by
  dsimp only [tourPrefixTime]; split_ifs with h0
  · refine add_nonneg (inst.truckTime_nonneg _ _) (Finset.sum_nonneg fun m _ ↦ ?_)
    split_ifs <;> [exact inst.truckTime_nonneg _ _; exact le_rfl]
  · exact le_rfl

private lemma tourPrefixTime_succ {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (L : List C) {k : ℕ} (hk : k + 1 < L.length) :
    tourPrefixTime inst L (k + 1) =
      tourPrefixTime inst L k + inst.truckTime (some L[k]) (some L[k + 1]) := by
  have h0 : 0 < L.length := by omega
  simp only [tourPrefixTime, h0, ↓reduceDIte, Finset.sum_range_succ, hk]; ring

private lemma truckTime_suffix_le {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {L : List C} (hne : L ≠ []) (idx : ℕ) (hidx : idx < L.length) :
    inst.truckTime (some L[idx]) none ≤
      (∑ m ∈ Finset.Ico idx (L.length - 1),
        if hm : m + 1 < L.length then inst.truckTime (some L[m]) (some L[m + 1]) else 0) +
      inst.truckTime (some (L.getLast hne)) none := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_sub_one_of_lt hidx)
  induction d generalizing idx with
  | zero =>
      have heq : idx = L.length - 1 := by omega
      subst heq; rw [Finset.Ico_self, Finset.sum_empty, zero_add, List.getLast_eq_getElem hne]
  | succ d ih =>
      have hidx1 : idx + 1 < L.length := by omega
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : idx < L.length - 1)]
      simp only [hidx1, ↓reduceDIte]
      linarith [inst.truckTime_triangle (some L[idx]) (some L[idx + 1]) none,
        ih (idx + 1) hidx1 (by omega)]

private lemma tourPrefixTime_add_return_le {C : Type*} [Fintype C]
    (inst : ProblemInstance C) {L : List C} (hne : L ≠ []) (hnd : L.Nodup)
    {idx : ℕ} (hidx : idx < L.length) :
    tourPrefixTime inst L idx + inst.truckTime (some L[idx]) none ≤ truckRouteDuration inst L := by
  have h0 : 0 < L.length := List.length_pos_of_ne_nil hne
  rw [truckRouteDuration_eq_path_sum inst hne hnd]
  simp only [tourPrefixTime, h0, ↓reduceDIte, List.head_eq_getElem]
  have hsuf := truckTime_suffix_le inst hne idx hidx
  have hsplit := Finset.sum_range_add_sum_Ico
    (fun m ↦ if hm : m + 1 < L.length then inst.truckTime (some L[m]) (some L[m + 1]) else 0)
    (by omega : idx ≤ L.length - 1)
  linarith

private lemma cp3_sum_one_sub_w_le_one {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) (j : C) :
    (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) ≤ 1 := by
  rw [isCP3Feasible_iff] at h
  rcases h with ⟨_, _, h4c, h4ac, _, _, _, hdf⟩
  rw [droneFlowFeasible_iff] at hdf
  by_cases hj : j ∈ inst.truckOnly
  · have h1 := h4ac j hj
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; linarith
  · rw [h4c j hj]
    linarith [Finset.sum_nonneg fun k (hk : k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j)) ↦
      (hdf.2.2.2.2.2.2.1 j hj k hk).nonneg]

private lemma cp3_isBinary_sum_w_off_diag {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) {a b : Option C} (hab : a ≠ b) :
    Optimization.IsBinary (∑ r : Fin inst.numTrucks, sol3.w r a b) := by
  have hcopy := h
  rw [isCP3Feasible_iff] at h
  have h6c := h.2.2.2.2.1; have hw_bin := h.2.2.2.2.2.2.1
  refine isBinary_sum_of_le_one Finset.univ (fun r _ ↦ ?_) ?_
  · have hb := (h6c r).isBinary a b; rw [cite_pos hab] at hb; exact hb
  · cases b with
    | some j =>
        calc (∑ r : Fin inst.numTrucks, sol3.w r a (some j))
              ≤ ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j)) :=
                Finset.sum_le_sum fun r _ ↦ by
                  have hle := Finset.single_le_sum
                    (f := fun a' ↦ @ite ℝ (a' ≠ (some j : Option C)) (Classical.propDecidable _)
                      (sol3.w r a' (some j)) 0)
                    (fun a' _ ↦ by
                      by_cases ha' : a' ≠ some j
                      · rw [cite_pos ha']; exact (hw_bin r a' (some j)).nonneg
                      · rw [cite_neg ha'])
                    (Finset.mem_univ a)
                  rw [(h6c r).sum_in_eq (some j), cite_pos hab] at hle; exact hle
          _ ≤ 1 := cp3_sum_one_sub_w_le_one hcopy j
    | none =>
        cases a with
        | none => exact (hab rfl).elim
        | some i =>
            calc (∑ r : Fin inst.numTrucks, sol3.w r (some i) none)
                  ≤ ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some i) (some i)) :=
                    Finset.sum_le_sum fun r _ ↦ by
                      have hle := Finset.single_le_sum
                        (f := fun b' ↦ @ite ℝ ((some i : Option C) ≠ b') (Classical.propDecidable _)
                          (sol3.w r (some i) b') 0)
                        (fun b' _ ↦ by
                          by_cases hb' : (some i : Option C) ≠ b'
                          · rw [cite_pos hb']; exact (hw_bin r (some i) b').nonneg
                          · rw [cite_neg hb'])
                        (Finset.mem_univ (none : Option C))
                      rw [(h6c r).sum_out_eq (some i), cite_pos hab] at hle; exact hle
              _ ≤ 1 := cp3_sum_one_sub_w_le_one hcopy i

private lemma cp3_exists_tourList {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) (r : Fin inst.numTrucks) (hr : 1 - sol3.w r none none = 1) :
    ∃ L : List C, L ≠ [] ∧ L.Nodup ∧
      (∀ a b : Option C, a ≠ b → sol3.w r a b = Optimization.tourArcFlow L a b) ∧
      (∀ j : C,
        1 - sol3.w r (some j) (some j) = @ite ℝ (j ∈ L) (Classical.propDecidable _) 1 0) := by
  rw [isCP3Feasible_iff] at h
  obtain ⟨L, ⟨hne, hnd, hw, hu⟩, _⟩ := (h.2.2.2.2.1 r).existsUnique_tourList hr
  refine ⟨L, hne, hnd, fun a b hab ↦ ?_, fun j ↦ ?_⟩
  · simpa [hab] using congrFun (congrFun hw a) b
  · simpa using congrFun hu (some j)

private noncomputable def cp3TruckTour {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) (r : Fin inst.numTrucks) : List C :=
  if hr : 1 - sol3.w r none none = 1 then Classical.choose (cp3_exists_tourList h r hr) else []

private lemma cp3TruckTour_spec {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) (r : Fin inst.numTrucks) (hr : 1 - sol3.w r none none = 1) :
    cp3TruckTour h r ≠ [] ∧ (cp3TruckTour h r).Nodup ∧
      (∀ a b : Option C, a ≠ b → sol3.w r a b = Optimization.tourArcFlow (cp3TruckTour h r) a b) ∧
      (∀ j : C, 1 - sol3.w r (some j) (some j) =
        @ite ℝ (j ∈ cp3TruckTour h r) (Classical.propDecidable _) 1 0) := by
  have heq : cp3TruckTour h r = Classical.choose (cp3_exists_tourList h r hr) := by
    dsimp only [cp3TruckTour]; split
    · rfl
    · exact False.elim (‹¬ 1 - sol3.w r none none = 1› hr)
  rw [heq]; exact Classical.choose_spec (cp3_exists_tourList h r hr)

private noncomputable def idxInTour {C : Type*} (j : C) (L : List C) : ℕ :=
  @List.idxOf C (@instBEqOfDecidableEq C (Classical.typeDecidableEq C)) j L

private lemma idxInTour_lt_length {C : Type*} {j : C} {L : List C} (hj : j ∈ L) :
    idxInTour j L < L.length := by
  classical
  change @List.idxOf C (@instBEqOfDecidableEq C (Classical.typeDecidableEq C)) j L < L.length
  let _ : DecidableEq C := Classical.typeDecidableEq C
  exact List.idxOf_lt_length_iff.mpr hj

private lemma getElem_idxInTour {C : Type*} {j : C} {L : List C} (hj : j ∈ L) :
    L[idxInTour j L]'(idxInTour_lt_length hj) = j := by
  classical
  let _ : DecidableEq C := Classical.typeDecidableEq C
  exact List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hj)

private lemma idxInTour_getElem {C : Type*} {L : List C} (hnd : L.Nodup) {k : ℕ}
    (hk : k < L.length) : idxInTour L[k] L = k := by
  classical
  let _ : DecidableEq C := Classical.typeDecidableEq C
  exact List.Nodup.idxOf_getElem hnd k hk

private noncomputable def cp3ToCP2 {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) : CP2Solution C where
  x a b :=
    @ite ℝ (a = b) (Classical.propDecidable _)
      (match a with
      | none => @ite ℝ ((∑ r : Fin inst.numTrucks, (1 - sol3.w r none none)) = 0)
          (Classical.propDecidable _) 1 0
      | some j => 1 - ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j)))
      (∑ r : Fin inst.numTrucks, sol3.w r a b)
  z := sol3.z
  y a b :=
    @ite ℝ
      ((∀ i : C, a = some i → ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some i) (some i)) = 0) ∧
       (∀ j : C, b = some j → ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j)) = 0))
      (Classical.propDecidable _) (sol3.y a b) 0
  f := sol3.f
  tBar a :=
    match a with
    | none => 0
    | some j =>
        if hr : ∃ r : Fin inst.numTrucks, 1 - sol3.w r (some j) (some j) = 1 then
          let r := Classical.choose hr; let L := cp3TruckTour h r
          tourPrefixTime inst L (idxInTour j L)
        else sol3.T (some j)
  alpha := sol3.alpha

private lemma dfj_cut_w {C : Type*} [Fintype C] (w : Option C → Option C → ℝ)
    (hw : Optimization.IsDFJTourFlow
      (fun a b ↦ @ite ℝ (a ≠ b) (Classical.propDecidable _) (w a b) 0) (fun a ↦ 1 - w a a))
    {S : Finset C} (hS : S.Nonempty) :
    (∑ i ∈ S, ∑ j ∈ S, @ite ℝ (i ≠ j) (Classical.propDecidable _) (w (some i) (some j)) 0) ≤
      (S.card : ℝ) - 1 := by
  have h1 := hw.dfj_cut hS
  have heq : (∑ i ∈ S, ∑ j ∈ S,
      @ite ℝ (i ≠ j) (Classical.propDecidable _)
        (@ite ℝ ((some i : Option C) ≠ some j) (Classical.propDecidable _)
          (w (some i) (some j)) 0) 0) =
      ∑ i ∈ S, ∑ j ∈ S, @ite ℝ (i ≠ j) (Classical.propDecidable _) (w (some i) (some j)) 0 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : i ≠ j
      · rw [cite_pos hij, cite_pos (fun h ↦ hij (Option.some.inj h)), cite_pos hij]
      · rw [cite_neg hij, cite_neg hij]
  linarith

/-- Projection of any feasible 3-indices multi-truck CP solution `sol3` to a feasible 2-indices
CP solution `sol2` with `sol2.alpha = sol3.alpha` by aggregating per-truck arc flows
`sol2.x a b = ∑ r, sol3.w r a b` on off-diagonal arcs. -/
theorem cp3_to_cp2_feasible {C : Type*} [Fintype C]
    {inst : ProblemInstance C} {sol3 : CP3Solution C inst.numTrucks}
    (h : IsCP3Feasible inst sol3) :
    ∃ sol2 : CP2Solution C,
      IsCP2Feasible inst sol2 ∧ sol2.alpha = sol3.alpha ∧
      (∀ a b : Option C, a ≠ b → sol2.x a b = ∑ r : Fin inst.numTrucks, sol3.w r a b) ∧
      (∀ j : C, sol2.x (some j) (some j) =
        1 - ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) ∧
      sol2.x none none =
        @ite ℝ ((∑ r : Fin inst.numTrucks, (1 - sol3.w r none none)) = 0)
          (Classical.propDecidable _) 1 0 := by
  classical
  have h_copy := h
  rw [isCP3Feasible_iff] at h
  rcases h with ⟨h2c, h3c, h4c, h4ac, h6c, _, hw_bin, hdf⟩
  rw [droneFlowFeasible_iff] at hdf
  rcases hdf with ⟨h7c, h8c, h9c, h10c, h12c, h13c, h16c, h17c, h18c, halpha⟩
  have hu_bin : ∀ r : Fin inst.numTrucks, ∀ a : Option C,
      Optimization.IsBinary (1 - sol3.w r a a) := fun r a ↦ (h6c r).isBinary_u a
  have hsum_u_bin : ∀ j : C,
      Optimization.IsBinary (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) :=
    fun j ↦ isBinary_sum_of_le_one Finset.univ (fun r _ ↦ hu_bin r (some j))
      (cp3_sum_one_sub_w_le_one h_copy j)
  have htBar_truck : ∀ (r : Fin inst.numTrucks) (j : C),
      1 - sol3.w r (some j) (some j) = 1 →
      1 - sol3.w r none none = 1 ∧ j ∈ cp3TruckTour h_copy r ∧
        (cp3ToCP2 h_copy).tBar (some j) =
          tourPrefixTime inst (cp3TruckTour h_copy r) (idxInTour j (cp3TruckTour h_copy r)) := by
    intro r j hrj
    have hr0 : 1 - sol3.w r none none = 1 := by
      have hle := (h6c r).u_some_le_u_none j
      rcases (h6c r).isBinary_u_none with h0 | h1 <;> linarith
    obtain ⟨_, _, _, huL⟩ := cp3TruckTour_spec h_copy r hr0
    have hjL : j ∈ cp3TruckTour h_copy r := by
      by_contra hnot; have h0 := huL j; simp [hnot, hrj] at h0
    have hex : ∃ r' : Fin inst.numTrucks, 1 - sol3.w r' (some j) (some j) = 1 := ⟨r, hrj⟩
    have hr_eq : Classical.choose hex = r := by
      have h1 : ∑ r' : Fin inst.numTrucks, (1 - sol3.w r' (some j) (some j)) = 1 := by
        rcases hsum_u_bin j with h0 | h1
        · linarith [Finset.single_le_sum (fun r' _ ↦ (hu_bin r' (some j)).nonneg)
            (Finset.mem_univ r)]
        · exact h1
      rcases existsUnique_of_sum_binary_eq_one (fun r' ↦ hu_bin r' (some j)) h1 with
        ⟨rStar, _, huniq⟩
      exact (huniq (Classical.choose hex) (Classical.choose_spec hex)).trans (huniq r hrj).symm
    refine ⟨hr0, hjL, ?_⟩
    dsimp only [cp3ToCP2]; split
    · simp only [hr_eq]
    · exact False.elim (‹¬ ∃ r', 1 - sol3.w r' (some j) (some j) = 1› hex)
  have htBar_drone : ∀ j : C,
      (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) = 0 →
      (cp3ToCP2 h_copy).tBar (some j) = sol3.T (some j) := by
    intro j hsum0
    have hno : ¬ ∃ r : Fin inst.numTrucks, 1 - sol3.w r (some j) (some j) = 1 := by
      rintro ⟨r, hr1⟩
      linarith [Finset.single_le_sum (fun r' _ ↦ (hu_bin r' (some j)).nonneg) (Finset.mem_univ r)]
    dsimp only [cp3ToCP2]; split
    · exact False.elim (hno ‹∃ r', 1 - sol3.w r' (some j) (some j) = 1›)
    · rfl
  have htBar_ret_le : ∀ j : C,
      (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) = 1 →
      (cp3ToCP2 h_copy).tBar (some j) + inst.truckTime (some j) none ≤ sol3.alpha := by
    intro j h1
    rcases existsUnique_of_sum_binary_eq_one (fun r' ↦ hu_bin r' (some j)) h1 with ⟨r, hr1, _⟩
    obtain ⟨hr0, hjL, htBar_eq⟩ := htBar_truck r j hr1
    obtain ⟨hne, hnd, hwL, _⟩ := cp3TruckTour_spec h_copy r hr0
    rw [htBar_eq]
    have hidx : idxInTour j (cp3TruckTour h_copy r) < (cp3TruckTour h_copy r).length :=
      idxInTour_lt_length hjL
    have hpref := tourPrefixTime_add_return_le inst hne hnd hidx
    rw [getElem_idxInTour hjL] at hpref
    have hdur : truckRouteDuration inst (cp3TruckTour h_copy r) ≤ sol3.alpha := by
      rw [truckRouteDuration_of_ne_nil inst hne]
      have hrew :
          (∑ a : Option C, ∑ b : Option C,
            inst.truckTime a b * Optimization.tourArcFlow (cp3TruckTour h_copy r) a b) =
          ∑ a : Option C, ∑ b : Option C,
            @ite ℝ (a ≠ b) (Classical.propDecidable _) (inst.truckTime a b * sol3.w r a b) 0 :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          by_cases hab : a = b
          · subst hab; simp [inst.truckTime_self]
          · simp [hab, hwL a b hab]
      rw [hrew]; exact h2c r
    linarith
  have hactive_zero : ∀ j : C,
      (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) ≠ 0 → j ∉ inst.truckOnly →
      (∀ a : Option C, IsDroneNode inst a → a ≠ some j → sol3.f a (some j) = 0) ∧
      (∀ b : Option C, IsDroneNode inst b → b ≠ some j → sol3.f (some j) b = 0) := by
    intro j hne0 hj
    have hjNode : IsDroneNode inst (some j) := (isDroneNode_some_iff inst j).mpr hj
    have hsum1 := (hsum_u_bin j).eq_one_of_ne_zero hne0
    have hzsum : ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol3.z j k = 0 := by
      linarith [h4c j hj]
    have hkz : ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), (k : ℝ) * sol3.z j k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        have hzk0 := (Finset.sum_eq_zero_iff_of_nonneg fun k' hk' ↦
          (h16c j hj k' hk').nonneg).mp hzsum k hk
        simp [hzk0]
    have hin0 : (∑ a : Option C, @ite ℝ (IsDroneNode inst a ∧ a ≠ some j)
        (Classical.propDecidable _) (sol3.f a (some j)) 0) = 0 := by rw [h8c j hj, hkz]
    have hout0 : (∑ b : Option C, @ite ℝ (IsDroneNode inst b ∧ b ≠ some j)
        (Classical.propDecidable _) (sol3.f (some j) b) 0) = 0 := by
      rw [← h9c (some j) hjNode, hin0]
    refine ⟨fun a ha hne ↦ ?_, fun b hb hne ↦ ?_⟩
    · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun a' _ ↦ by
        by_cases ha' : IsDroneNode inst a' ∧ a' ≠ some j
        · rw [cite_pos ha']; exact (h13c a' (some j) ha'.1 hjNode ha'.2).1
        · rw [cite_neg ha']).mp hin0 a (Finset.mem_univ a)
      rw [cite_pos ⟨ha, hne⟩] at hterm; exact hterm
    · have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun b' _ ↦ by
        by_cases hb' : IsDroneNode inst b' ∧ b' ≠ some j
        · rw [cite_pos hb']; exact (h13c (some j) b' hjNode hb'.1 hb'.2.symm).1
        · rw [cite_neg hb']).mp hout0 b (Finset.mem_univ b)
      rw [cite_pos ⟨hb, hne⟩] at hterm; exact hterm
  have hx_off : ∀ a b : Option C, a ≠ b →
      (cp3ToCP2 h_copy).x a b = ∑ r : Fin inst.numTrucks, sol3.w r a b := fun a b hab ↦ by
    dsimp only [cp3ToCP2]
    exact (@ite_eq_right_iff ℝ (a = b) (Classical.propDecidable _) _ _).mpr fun h ↦ (hab h).elim
  have hx_some : ∀ j : C,
      (cp3ToCP2 h_copy).x (some j) (some j) =
        1 - ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j)) := fun j ↦ by
    dsimp only [cp3ToCP2]
    exact (@ite_eq_left_iff ℝ ((some j : Option C) = some j) (Classical.propDecidable _) _ _).mpr
      fun h ↦ (h rfl).elim
  have hx_none :
      (cp3ToCP2 h_copy).x none none =
        @ite ℝ ((∑ r : Fin inst.numTrucks, (1 - sol3.w r none none)) = 0)
          (Classical.propDecidable _) 1 0 := by
    dsimp only [cp3ToCP2]
    exact (@ite_eq_left_iff ℝ ((none : Option C) = none) (Classical.propDecidable _) _ _).mpr
      fun h ↦ (h rfl).elim
  have hsum_out : ∀ a : Option C,
      (∑ b : Option C,
        @ite ℝ (a ≠ b) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x a b) 0) =
      ∑ r : Fin inst.numTrucks, (1 - sol3.w r a a) := fun a ↦ by
    have h1 :
        (∑ b : Option C, @ite ℝ (a ≠ b) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x a b) 0) =
        ∑ r : Fin inst.numTrucks, ∑ b : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol3.w r a b) 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ ↦ by by_cases hb : a ≠ b <;> simp [hx_off a b, hb]
    rw [h1]; simp only [(h6c _).sum_out_eq a]
  have hsum_in : ∀ b : Option C,
      (∑ a : Option C,
        @ite ℝ (a ≠ b) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x a b) 0) =
      ∑ r : Fin inst.numTrucks, (1 - sol3.w r b b) := fun b ↦ by
    have h1 :
        (∑ a : Option C, @ite ℝ (a ≠ b) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x a b) 0) =
        ∑ r : Fin inst.numTrucks, ∑ a : Option C,
          @ite ℝ (a ≠ b) (Classical.propDecidable _) (sol3.w r a b) 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ by by_cases ha : a ≠ b <;> simp [hx_off a b, ha]
    rw [h1]; simp only [(h6c _).sum_in_eq b]
  refine ⟨cp3ToCP2 h_copy, ?_, rfl, hx_off, hx_some, hx_none⟩
  rw [isCP2Feasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; rcases hsum_u_bin j with h0 | h1
    · have hx0 : (cp3ToCP2 h_copy).x (some j) none = 0 := by
        rw [hx_off (some j) none (by simp)]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hu0 := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦
          (hu_bin r' (some j)).nonneg).mp h0 r (Finset.mem_univ r)
        have hle := Finset.single_le_sum
          (f := fun b ↦ @ite ℝ ((some j : Option C) ≠ b) (Classical.propDecidable _)
            (sol3.w r (some j) b) 0)
          (fun b _ ↦ by
            by_cases hb : (some j : Option C) ≠ b
            · rw [cite_pos hb]; exact (hw_bin r (some j) b).nonneg
            · rw [cite_neg hb])
          (Finset.mem_univ (none : Option C))
        rw [(h6c r).sum_out_eq (some j), cite_pos (by simp : (some j : Option C) ≠ none)] at hle
        linarith [(hw_bin r (some j) none).nonneg]
      have hjcf : j ∉ inst.truckOnly := by
        intro hjmem; have h1 := h4ac j hjmem
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] at h0; linarith
      rw [hx0, mul_zero, add_zero, htBar_drone j h0]; exact h3c j hjcf
    · have hx_le : (cp3ToCP2 h_copy).x (some j) none ≤ 1 := by
        rw [hx_off (some j) none (by simp)]
        exact (cp3_isBinary_sum_w_off_diag h_copy (by simp : (some j : Option C) ≠ none)).le_one
      have hret := htBar_ret_le j h1
      have hmul := mul_le_of_le_one_right (inst.truckTime_nonneg (some j) none) hx_le
      change (cp3ToCP2 h_copy).tBar (some j) + inst.truckTime (some j) none *
        (cp3ToCP2 h_copy).x (some j) none ≤ sol3.alpha; linarith
  · intro j hj; rcases hsum_u_bin j with h0 | h1
    · rw [htBar_drone j h0]; exact h3c j hj
    · have hret := htBar_ret_le j h1; have hnn := inst.truckTime_nonneg (some j) none
      change (cp3ToCP2 h_copy).tBar (some j) ≤ sol3.alpha; linarith
  · intro j hj; rw [hx_some]
    change 1 - ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j)) =
      ∑ k ∈ Finset.Icc (inst.minDrones j) (inst.maxDrones j), sol3.z j k; linarith [h4c j hj]
  · intro j hj; rw [hx_some]; have h1 := h4ac j hj
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]; linarith
  · intro j _; rw [hx_some]; exact (hsum_u_bin j).one_sub
  · intro j; rw [hx_some, hsum_out (some j)]; exact (sub_sub_cancel 1 _).symm
  · intro j; rw [hx_some, hsum_in (some j)]; exact (sub_sub_cancel 1 _).symm
  · rw [hsum_in none, hsum_out none]
  · intro H hH
    let Hr : Fin inst.numTrucks → Finset C := fun r ↦
      H.filter fun i ↦ 1 - sol3.w r (some i) (some i) = 1
    have hdisj : ∀ r₁ r₂ : Fin inst.numTrucks, r₁ ≠ r₂ → Disjoint (Hr r₁) (Hr r₂) := by
      intro r₁ r₂ hne; rw [Finset.disjoint_left]; intro i hi₁ hi₂
      have h1 := (Finset.mem_filter.mp hi₁).2; have h2 := (Finset.mem_filter.mp hi₂).2
      have hle := cp3_sum_one_sub_w_le_one h_copy i
      have hge : (1 - sol3.w r₁ (some i) (some i)) + (1 - sol3.w r₂ (some i) (some i)) ≤
          ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some i) (some i)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₁)]
        linarith [Finset.single_le_sum (fun r _ ↦ (hu_bin r (some i)).nonneg)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ r₂⟩)]
      linarith
    have hcard_le : (∑ r : Fin inst.numTrucks, (Hr r).card) ≤ H.card := by
      rw [← Finset.card_biUnion (fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne)]
      exact Finset.card_le_card (Finset.biUnion_subset.mpr fun r _ ↦ Finset.filter_subset _ H)
    have htruck_cut : ∀ r : Fin inst.numTrucks,
        (∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0) =
        ∑ i ∈ Hr r, ∑ j ∈ Hr r,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 := by
      intro r
      have hsum_i : (∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0) =
          ∑ i ∈ Hr r, ∑ j ∈ H,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 := by
        refine (Finset.sum_subset (Finset.filter_subset _ H) fun i hiH hiNot ↦ ?_).symm
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hij : i ≠ j
        · rw [cite_pos hij]
          have hle := Finset.single_le_sum
            (f := fun b ↦ @ite ℝ ((some i : Option C) ≠ b) (Classical.propDecidable _)
              (sol3.w r (some i) b) 0)
            (fun b _ ↦ by
              by_cases hb : (some i : Option C) ≠ b
              · rw [cite_pos hb]; exact (hw_bin r (some i) b).nonneg
              · rw [cite_neg hb])
            (Finset.mem_univ (some j))
          rw [(h6c r).sum_out_eq (some i), cite_pos (fun h ↦ hij (Option.some.inj h))] at hle
          have hu0 : 1 - sol3.w r (some i) (some i) = 0 := by
            rcases hu_bin r (some i) with h0 | h1
            · exact h0
            · exact (hiNot (Finset.mem_filter.mpr ⟨hiH, h1⟩)).elim
          linarith [(hw_bin r (some i) (some j)).nonneg]
        · exact cite_neg hij _
      rw [hsum_i]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine (Finset.sum_subset (Finset.filter_subset _ H) fun j hjH hjNot ↦ ?_).symm
      by_cases hij : i ≠ j
      · rw [cite_pos hij]
        have hle := Finset.single_le_sum
          (f := fun a ↦ @ite ℝ (a ≠ (some j : Option C)) (Classical.propDecidable _)
            (sol3.w r a (some j)) 0)
          (fun a _ ↦ by
            by_cases ha : a ≠ (some j : Option C)
            · rw [cite_pos ha]; exact (hw_bin r a (some j)).nonneg
            · rw [cite_neg ha])
          (Finset.mem_univ (some i))
        rw [(h6c r).sum_in_eq (some j), cite_pos (fun h ↦ hij (Option.some.inj h))] at hle
        have hu0 : 1 - sol3.w r (some j) (some j) = 0 := by
          rcases hu_bin r (some j) with h0 | h1
          · exact h0
          · exact (hjNot (Finset.mem_filter.mpr ⟨hjH, h1⟩)).elim
        linarith [(hw_bin r (some i) (some j)).nonneg]
      · exact cite_neg hij _
    have hrew : (∑ i ∈ H, ∑ j ∈ H,
        @ite ℝ (i ≠ j) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x (some i) (some j)) 0) =
        ∑ r : Fin inst.numTrucks, ∑ i ∈ Hr r, ∑ j ∈ Hr r,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 := by
      have hpull : (∑ i ∈ H, ∑ j ∈ H,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) ((cp3ToCP2 h_copy).x (some i) (some j)) 0) =
          ∑ i ∈ H, ∑ j ∈ H, ∑ r : Fin inst.numTrucks,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          by_cases hij : i ≠ j
          · rw [cite_pos hij, hx_off (some i) (some j) (fun h ↦ hij (Option.some.inj h))]
            exact Finset.sum_congr rfl fun r _ ↦ (cite_pos hij _).symm
          · rw [cite_neg hij]
            exact (Finset.sum_eq_zero fun r _ ↦ cite_neg hij _).symm
      rw [hpull]
      calc (∑ i ∈ H, ∑ j ∈ H, ∑ r : Fin inst.numTrucks,
              @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0)
          = ∑ i ∈ H, ∑ r : Fin inst.numTrucks, ∑ j ∈ H,
              @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ r : Fin inst.numTrucks, ∑ i ∈ H, ∑ j ∈ H,
              @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 :=
            Finset.sum_comm
        _ = ∑ r : Fin inst.numTrucks, ∑ i ∈ Hr r, ∑ j ∈ Hr r,
              @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0 :=
            Finset.sum_congr rfl fun r _ ↦ htruck_cut r
    rw [hrew]
    by_cases hex_ne : ∃ r₀ : Fin inst.numTrucks, (Hr r₀).Nonempty
    · obtain ⟨r₀, hr₀⟩ := hex_ne
      have hle_sum :
          (∑ r : Fin inst.numTrucks, ∑ i ∈ Hr r, ∑ j ∈ Hr r,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0) ≤
          (∑ r : Fin inst.numTrucks, ((Hr r).card : ℝ)) - 1 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
          ← Finset.add_sum_erase Finset.univ (fun r ↦ ((Hr r).card : ℝ)) (Finset.mem_univ r₀)]
        have h0 := dfj_cut_w (sol3.w r₀) (h6c r₀) hr₀
        have hrest : (∑ r ∈ Finset.univ.erase r₀, ∑ i ∈ Hr r, ∑ j ∈ Hr r,
            @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0) ≤
            ∑ r ∈ Finset.univ.erase r₀, ((Hr r).card : ℝ) :=
          Finset.sum_le_sum fun r _ ↦ by
            by_cases hre : (Hr r).Nonempty
            · linarith [dfj_cut_w (sol3.w r) (h6c r) hre]
            · rw [Finset.not_nonempty_iff_eq_empty] at hre; simp [hre]
        linarith
      have hcard_real : (∑ r : Fin inst.numTrucks, ((Hr r).card : ℝ)) ≤ (H.card : ℝ) := by
        exact_mod_cast hcard_le
      linarith
    · push Not at hex_ne
      have hzero : (∑ r : Fin inst.numTrucks, ∑ i ∈ Hr r, ∑ j ∈ Hr r,
          @ite ℝ (i ≠ j) (Classical.propDecidable _) (sol3.w r (some i) (some j)) 0) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by simp [hex_ne r]
      rw [hzero]; have hcard_pos : (1 : ℝ) ≤ (H.card : ℝ) := by exact_mod_cast hH.card_pos
      exact sub_nonneg.mpr hcard_pos
  · calc (∑ j : C, (cp3ToCP2 h_copy).x none (some j))
        = ∑ r : Fin inst.numTrucks, ∑ j : C, sol3.w r none (some j) := by
          simp_rw [hx_off none (some _) (by simp)]; rw [Finset.sum_comm]
      _ ≤ ∑ r : Fin inst.numTrucks, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          have h1 := (h6c r).sum_out_eq none; rw [Fintype.sum_option] at h1
          have hsum_eq : (∑ x : C, @ite ℝ (¬none = some x) (Classical.propDecidable _)
              (sol3.w r none (some x)) 0) = ∑ x : C, sol3.w r none (some x) :=
            Finset.sum_congr rfl fun x _ ↦ by simp
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add] at h1
          linarith [(hw_bin r none none).nonneg]
      _ = (inst.numTrucks : ℝ) := by simp
  · intro a j ha hx1; rw [hx_off a (some j) ha] at hx1
    rcases existsUnique_of_sum_binary_eq_one
      (fun r ↦ by have hb := (h6c r).isBinary a (some j); simpa [ha] using hb) hx1 with
      ⟨r, hr1, _⟩
    have hu1 : 1 - sol3.w r (some j) (some j) = 1 := by
      have hle := Finset.single_le_sum
        (fun a' _ ↦ ((h6c r).isBinary a' (some j)).nonneg) (Finset.mem_univ a)
      rw [(h6c r).sum_in_eq (some j), cite_pos ha, hr1] at hle
      rcases hu_bin r (some j) with h0 | h1 <;> linarith
    obtain ⟨hr0, hjL, htBar_j⟩ := htBar_truck r j hu1
    obtain ⟨hne, hnd, hwL, _⟩ := cp3TruckTour_spec h_copy r hr0
    have harc : Optimization.IsTourArc (cp3TruckTour h_copy r) a (some j) := by
      rw [← Optimization.tourArcFlow_eq_one_iff, ← hwL a (some j) ha]; exact hr1
    rw [htBar_j]; cases a with
    | none =>
        have hhead : (cp3TruckTour h_copy r).head hne = j :=
          Option.some.inj ((Optimization.isTourArc_none_left_iff_of_ne_nil hne).mp harc).symm
        have hidx0 : idxInTour j (cp3TruckTour h_copy r) = 0 := by
          rw [← hhead, List.head_eq_getElem]; exact idxInTour_getElem hnd _
        rw [hidx0]
        simp only [tourPrefixTime, Finset.range_zero, Finset.sum_empty, add_zero, cp3ToCP2]
        split_ifs with hlen
        · rw [← List.head_eq_getElem hne, hhead]; linarith
        · exact (hlen (List.length_pos_of_ne_nil hne)).elim
    | some i =>
        have hui1 : 1 - sol3.w r (some i) (some i) = 1 := by
          have hle := Finset.single_le_sum
            (fun b' _ ↦ ((h6c r).isBinary (some i) b').nonneg) (Finset.mem_univ (some j))
          rw [(h6c r).sum_out_eq (some i), cite_pos ha, hr1] at hle
          rcases hu_bin r (some i) with h0 | h1 <;> linarith
        obtain ⟨_, _, htBar_i⟩ := htBar_truck r i hui1
        obtain ⟨k, hk, hi_eq, hj_eq⟩ := Optimization.isTourArc_some_some_iff_getElem.mp harc
        have hidxi : idxInTour i (cp3TruckTour h_copy r) = k := by
          rw [← hi_eq]; exact idxInTour_getElem hnd _
        have hidxj : idxInTour j (cp3TruckTour h_copy r) = k + 1 := by
          rw [← hj_eq]; exact idxInTour_getElem hnd _
        rw [htBar_i, hidxi, hidxj, tourPrefixTime_succ inst (cp3TruckTour h_copy r) hk,
          hi_eq, hj_eq]
  · intro a b; by_cases hab : a = b
    · subst hab; cases a with
      | none =>
          rw [hx_none]; split_ifs
          · exact Optimization.isBinary_one
          · exact Optimization.isBinary_zero
      | some j => rw [hx_some]; exact (hsum_u_bin j).one_sub
    · rw [hx_off a b hab]; exact cp3_isBinary_sum_w_off_diag h_copy hab
  · rw [droneFlowFeasible_iff]
    refine ⟨h7c, h8c, h9c, ?_, ?_, h13c, h16c, ?_, ?_, halpha⟩
    · intro a b ha hb hab; dsimp only [cp3ToCP2]
      split_ifs with hend
      · exact h10c a b ha hb hab
      · rw [mul_zero]
        have hf0 : sol3.f a b = 0 := by
          by_cases ha_end : ∀ i : C, a = some i →
              ∑ r : Fin inst.numTrucks, (1 - sol3.w r (some i) (some i)) = 0
          · push Not at hend; obtain ⟨j, hbj, hjne⟩ := hend ha_end; subst hbj
            have hj : j ∉ inst.truckOnly := (isDroneNode_some_iff inst j).mp hb
            exact (hactive_zero j hjne hj).1 a ha hab
          · push Not at ha_end; obtain ⟨i, hai, hine⟩ := ha_end; subst hai
            have hi : i ∉ inst.truckOnly := (isDroneNode_some_iff inst i).mp ha
            exact (hactive_zero i hine hi).2 b hb hab.symm
        rw [hf0]
    · intro a j hj ha hab hy1; dsimp only [cp3ToCP2] at hy1
      split_ifs at hy1 with hend
      · rw [htBar_drone j (hend.2 j rfl)]
        cases a with
        | none =>
            dsimp only [cp3ToCP2]; have hT0 : 0 ≤ sol3.T none := h18c none (isDroneNode_none inst)
            linarith [h12c none j hj ha hab hy1]
        | some i => rw [htBar_drone i (hend.1 i rfl)]; exact h12c (some i) j hj ha hab hy1
      · norm_num at hy1
    · intro a b ha hb hab; dsimp only [cp3ToCP2]
      split_ifs with hend
      · exact h17c a b ha hb hab
      · exact Optimization.isBinary_zero
    · intro v hv; cases v with
      | none => dsimp only [cp3ToCP2]; exact le_rfl
      | some j =>
          simp only [cp3ToCP2]; split_ifs
          · exact tourPrefixTime_nonneg _ _ _
          · exact h18c (some j) hv
  · intro v; cases v with
    | none => dsimp only [cp3ToCP2]; exact le_rfl
    | some j =>
      dsimp only [cp3ToCP2]; split_ifs
      · exact tourPrefixTime_nonneg _ _ _
      · by_cases hj : j ∈ inst.truckOnly
        · exfalso
          have h1 := h4ac j hj
          have hle : (∑ r : Fin inst.numTrucks, (1 - sol3.w r (some j) (some j))) = 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]; linarith
          rcases existsUnique_of_sum_binary_eq_one (fun r ↦ hu_bin r (some j)) hle with ⟨r, hr, _⟩
          exact ‹¬ ∃ r : Fin inst.numTrucks, 1 - sol3.w r (some j) (some j) = 1› ⟨r, hr⟩
        · exact h18c (some j) ((isDroneNode_some_iff inst j).mpr hj)

/-- Every combinatorial PDSVRP-c schedule `sched : Schedule inst` admits a feasible 2-indices
multi-truck CP solution with makespan `sol.alpha = sched.makespan`. -/
theorem schedule_to_cp2_feasible {C : Type*} [Fintype C]
    {inst : ProblemInstance C} (sched : Schedule inst) :
    ∃ sol : CP2Solution C, IsCP2Feasible inst sol ∧ sol.alpha = sched.makespan := by
  obtain ⟨sol3, h3, halpha3⟩ := schedule_to_cp3_feasible sched
  obtain ⟨sol2, h2, halpha2, _⟩ := cp3_to_cp2_feasible h3
  exact ⟨sol2, h2, halpha2.trans halpha3⟩

/-! ### General Travel-Time Conditional Bound Remark (Section 3.2, Line 233) -/

/-- Conditional return-time bound for arbitrary travel times `t`: along any nonempty duplicate-free
truck route `0 = v_0 → v_1 → … → v_k → 0` active in `x`, if `0 ≤ tBar none` and `tBar` satisfies
the arc arrival propagation inequalities `tBar a + t a (some j) ≤ tBar (some j)` whenever
`x a (some j) = 1`, then the conditional return-time bound
`x (some j) none = 1 → tBar (some j) + t (some j) none ≤ alpha` implies
`∑ a, ∑ b, t a b * tourArcFlow L a b ≤ alpha` without requiring the triangle inequality. -/
theorem cp2_general_travelTime_conditional {C : Type*} [Fintype C]
    (t : Option C → Option C → ℝ) (x : Option C → Option C → ℝ)
    (tBar : Option C → ℝ) (alpha : ℝ) (htBar0 : 0 ≤ tBar none)
    (h6bb : ∀ a : Option C, ∀ j : C, a ≠ some j → x a (some j) = 1 →
      tBar a + t a (some j) ≤ tBar (some j))
    (hcond : ∀ j : C, x (some j) none = 1 → tBar (some j) + t (some j) none ≤ alpha)
    {L : List C} (hne : L ≠ []) (hnd : L.Nodup)
    (hactive : ∀ a b : Option C, Optimization.IsTourArc L a b → x a b = 1) :
    ∑ a : Option C, ∑ b : Option C, t a b * Optimization.tourArcFlow L a b ≤ alpha := by
  rw [Optimization.sum_tourArcFlow_weight_split hne hnd t]
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hprefix : ∀ k : ℕ, ∀ hk : k < L.length,
      t none (some (L.head hne)) +
        (∑ m ∈ Finset.range k,
          if hm : m + 1 < L.length then t (some L[m]) (some L[m + 1]) else 0) ≤
        tBar (some L[k]) := by
    intro k; induction k with
    | zero =>
        intro _; simp only [Finset.range_zero, Finset.sum_empty, add_zero]
        have harc0 : Optimization.IsTourArc L none (some (L.head hne)) :=
          (Optimization.isTourArc_none_left_iff_of_ne_nil hne).mpr rfl
        have hstep0 := h6bb none (L.head hne) (by simp) (hactive none (some (L.head hne)) harc0)
        rw [← List.head_eq_getElem hne]; linarith
    | succ k ih =>
        intro hk1; have hk : k < L.length := by omega
        rw [Finset.sum_range_succ]; split_ifs
        have harc : Optimization.IsTourArc L (some L[k]) (some L[k + 1]) :=
          Optimization.isTourArc_some_some_iff_getElem.mpr ⟨k, hk1, rfl, rfl⟩
        have hne_arc : (some L[k] : Option C) ≠ some L[k + 1] := fun heq ↦ by
          have hidx := (List.Nodup.getElem_inj_iff hnd).mp (Option.some.inj heq); omega
        linarith [h6bb (some L[k]) L[k + 1] hne_arc
          (hactive (some L[k]) (some L[k + 1]) harc), ih hk]
  have hlast := hprefix (L.length - 1) (by omega)
  rw [← List.getLast_eq_getElem hne] at hlast
  have harc_ret : Optimization.IsTourArc L (some (L.getLast hne)) none :=
    (Optimization.isTourArc_none_right_iff_of_ne_nil hne).mpr rfl
  linarith [hcond (L.getLast hne) (hactive (some (L.getLast hne)) none harc_ret)]

/-- Whenever `sol.x (some j) none = 1`, the additive return-time bound
`sol.tBar (some j) + inst.truckTime (some j) none * sol.x (some j) none ≤ sol.alpha` yields
`sol.tBar (some j) + inst.truckTime (some j) none ≤ sol.alpha`. -/
theorem cp2_eq_2b_implies_conditional {C : Type*} [Fintype C]
    (inst : ProblemInstance C) (sol : CP2Solution C)
    (h2b : ∀ j : C,
      sol.tBar (some j) + inst.truckTime (some j) none * sol.x (some j) none ≤ sol.alpha)
    (j : C) (hx : sol.x (some j) none = 1) :
    sol.tBar (some j) + inst.truckTime (some j) none ≤ sol.alpha := by
  have h := h2b j; rw [hx, mul_one] at h; exact h

end Papers.arxiv_2307_03523
