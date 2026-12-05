module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.ReductionGadgets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# NP-Completeness of Discrete and NP-Hardness of Continuous Collision-Free Schedules

This module completes the proofs of **Theorem 7** and **Theorem 9** of `arXiv:2305.01015` by
combining the polynomial-time reduction `reduceFormula` (`ReductionBuild`), validity and coupling
bounds (`ReductionValid`), and gadget soundness/completeness (`ReductionGadgets`) with
`Cslib.Complexity.ThreeSATThree_npHard`.

## Main results

* `Papers.arxiv_2305_01015.theorem7_npComplete`: **Discrete Collision-free Schedule** restricted
  to horizontal expansions with coupling size at most `5` is `NPComplete` under `encGridInstance`.
* `Papers.arxiv_2305_01015.theorem7_npComplete_of_ge`: the same `NPComplete` result for any
  constant coupling-size bound `B ≥ 5`.
* `Papers.arxiv_2305_01015.theorem7_general_npComplete`: unrestricted **Discrete Collision-free
  Schedule** is `NPComplete` under `encGridInstance`.
* `Papers.arxiv_2305_01015.theorem9_npHard`: **Continuous Collision-free Schedule** is `NPHard`
  under `encGridInstance`.
* `Papers.arxiv_2305_01015.nonvacuity_complexity_witnesses`: concrete positive and negative
  instances inhabiting the complexity decision problems.
-/

namespace Papers.arxiv_2305_01015

open Cslib.Logic.PL Cslib.Complexity

public section

/-! ### Unified SAT extraction and 3-phase discrete schedule construction -/

private theorem satisfiable_of_chain_and_gadgets (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < N)
    (hne : ∀ c ∈ ψ, c ≠ [])
    (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (τ : ContinuousSchedule (N + N + N + N + ψ.length + 2))
    (hgad : ∀ t : ℝ, ∀ spec ∈ buildGadgetSpecs strictOrder N ψ,
      GadgetHoldsAt (N + N + N + N + ψ.length + 2) τ t spec)
    (hchain : ∀ j (hj : j < N + N + ψ.length + 1),
      τ ⟨N + N + j, by omega⟩ + 1 ≤ τ ⟨N + N + j + 1, by omega⟩) :
    ψ.Satisfiable := by
  have hchain_dist : ∀ j₁ j₂ (h1 : j₁ ≤ j₂) (h2 : j₂ ≤ N + N + ψ.length + 1),
      τ ⟨N + N + j₁, by omega⟩ + ((j₂ - j₁ : ℕ) : ℝ) ≤ τ ⟨N + N + j₂, by omega⟩ := by
    intro j₁ j₂ h1 h2
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h1
    induction d with
    | zero => simp
    | succ d ih =>
      have hprev := ih (by omega) (by omega)
      have hstep := hchain (j₁ + d) (by omega)
      have hcast : ((j₁ + (d + 1) - j₁ : ℕ) : ℝ) = ((j₁ + d - j₁ : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show j₁ + (d + 1) - j₁ = (j₁ + d - j₁) + 1 by omega)
      have heq1 : (⟨N + N + (j₁ + d) + 1, by omega⟩ : Fin (N + N + N + N + ψ.length + 2)) =
          ⟨N + N + (j₁ + (d + 1)), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq1] at hstep
      linarith
  let T : ℝ := τ ⟨N + N + (N + 1), by omega⟩
  have hvar_01 : ∀ i (hi : i < N),
      (progress (τ ⟨i + i, by omega⟩) T = 1 ∧ progress (τ ⟨i + i + 1, by omega⟩) T = 0) ∨
      (progress (τ ⟨i + i, by omega⟩) T = 0 ∧ progress (τ ⟨i + i + 1, by omega⟩) T = 1) := by
    intro i hi
    have hv1_mem : ((0, (i + i, i + i + 1)), (N + N + i, 0)) ∈
        buildGadgetSpecs strictOrder N ψ := by
      rw [buildGadgetSpecs_eq]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl ⟨i, hi, rfl⟩))
    have hv2_mem : ((2, (i + i, i + i + 1)), (N + N + N + 2 + ψ.length + i, 0)) ∈
        buildGadgetSpecs strictOrder N ψ := by
      rw [buildGadgetSpecs_eq]
      simp only [List.mem_append, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨i, hi, rfl⟩))
    have hyT : τ ⟨N + N + i, by omega⟩ + 2 ≤ T := by
      have hd := hchain_dist i (N + 1) (by omega) (by omega)
      have h2 : (2 : ℝ) ≤ ((N + 1 - i : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N + 1 - i by omega)
      linarith
    have hTz : T + 1 ≤ τ ⟨N + N + N + 2 + ψ.length + i, by omega⟩ := by
      have hd := hchain_dist (N + 1) (N + 2 + ψ.length + i) (by omega) (by omega)
      have h1 : (1 : ℝ) ≤ ((N + 2 + ψ.length + i - (N + 1) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ N + 2 + ψ.length + i - (N + 1) by omega)
      have heq : (⟨N + N + (N + 2 + ψ.length + i), by omega⟩ :
          Fin (N + N + N + N + ψ.length + 2)) =
          ⟨N + N + N + 2 + ψ.length + i, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq] at hd
      linarith
    let t₁ := τ ⟨N + N + i, by omega⟩ + 1
    have hv1 := hgad t₁ _ hv1_mem
    rw [gadgetHoldsAt_zero] at hv1
    simp only [
      coupProg_of_lt _ _ (show i + i < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show i + i + 1 < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show N + N + i < N + N + N + N + ψ.length + 2 by omega)] at hv1
    have hy1 : progress (τ ⟨N + N + i, by omega⟩) t₁ = 1 := progress_eq_one_of_le (le_refl _)
    rw [hy1] at hv1
    have hone : progress (τ ⟨i + i, by omega⟩) T = 1 ∨
        progress (τ ⟨i + i + 1, by omega⟩) T = 1 := by
      by_cases hpos : 0 < progress (τ ⟨i + i, by omega⟩) t₁
      · left
        have hlt := (progress_pos_iff _ _).mp hpos
        exact progress_eq_one_of_le (by linarith)
      · right
        have hpos2 : 0 < progress (τ ⟨i + i + 1, by omega⟩) t₁ := by
          have := progress_nonneg (τ ⟨i + i, by omega⟩) t₁; linarith
        have hlt := (progress_pos_iff _ _).mp hpos2
        exact progress_eq_one_of_le (by linarith)
    have hv2 := hgad T _ hv2_mem
    rw [gadgetHoldsAt_two] at hv2
    simp only [
      coupProg_of_lt _ _ (show i + i < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show i + i + 1 < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show N + N + N + 2 + ψ.length + i < N + N + N + N + ψ.length + 2 by
        omega)] at hv2
    have hz0 : progress (τ ⟨N + N + N + 2 + ψ.length + i, by omega⟩) T = 0 :=
      progress_eq_zero_of_le (by linarith)
    rw [hz0] at hv2
    have ha0 := progress_nonneg (τ ⟨i + i, by omega⟩) T
    have hb0 := progress_nonneg (τ ⟨i + i + 1, by omega⟩) T
    rcases hone with h1 | h2
    · left; exact ⟨h1, by linarith⟩
    · right; exact ⟨by linarith, h2⟩
  let σ : ℕ → Bool := fun i =>
    if h : i < N then decide (progress (τ ⟨i + i, by omega⟩) T = 1) else false
  have hbar_val : ∀ l : Literal ℕ, l.1 < N →
      (coupProg τ T (barCoup l) = 0 ∧ Literal.eval σ l = true) ∨
      (coupProg τ T (barCoup l) = 1 ∧ Literal.eval σ l = false) := by
    intro l hl
    have hlt_b : barCoup l < N + N + N + N + ψ.length + 2 := by
      rw [barCoup_eq]; split_ifs <;> omega
    rw [coupProg_of_lt _ _ hlt_b]
    rcases hvar_01 l.1 hl with ⟨h1, h0⟩ | ⟨h0, h1⟩
    · have hσ : σ l.1 = true := by simp [σ, hl, h1]
      cases hb : l.2
      · right
        have hbc : (⟨barCoup l, hlt_b⟩ : Fin (N + N + N + N + ψ.length + 2)) =
            ⟨l.1 + l.1, by omega⟩ := Fin.ext (by simp [barCoup_eq, hb])
        rw [hbc]; exact ⟨h1, by simp [Literal.eval, hσ, hb]⟩
      · left
        have hbc : (⟨barCoup l, hlt_b⟩ : Fin (N + N + N + N + ψ.length + 2)) =
            ⟨l.1 + l.1 + 1, by omega⟩ := Fin.ext (by simp [barCoup_eq, hb])
        rw [hbc]; exact ⟨h0, by simp [Literal.eval, hσ, hb]⟩
    · have hσ : σ l.1 = false := by simp [σ, hl, h0]
      cases hb : l.2
      · left
        have hbc : (⟨barCoup l, hlt_b⟩ : Fin (N + N + N + N + ψ.length + 2)) =
            ⟨l.1 + l.1, by omega⟩ := Fin.ext (by simp [barCoup_eq, hb])
        rw [hbc]; exact ⟨h0, by simp [Literal.eval, hσ, hb]⟩
      · right
        have hbc : (⟨barCoup l, hlt_b⟩ : Fin (N + N + N + N + ψ.length + 2)) =
            ⟨l.1 + l.1 + 1, by omega⟩ := Fin.ext (by simp [barCoup_eq, hb])
        rw [hbc]; exact ⟨h1, by simp [Literal.eval, hσ, hb]⟩
  refine ⟨σ, ?_⟩
  unfold CNF.eval
  rw [List.all_eq_true]
  intro c hc
  rcases List.getElem_of_mem hc with ⟨h, hh, rfl⟩
  have hcl_mem : (ψ[h], h) ∈ ψ.zipIdx := by
    rw [List.mem_iff_getElem]; exact ⟨h, by simpa using hh, by simp [List.getElem_zipIdx]⟩
  have hTu : T + 1 ≤ τ ⟨N + N + N + 2 + h, by omega⟩ := by
    have hd := hchain_dist (N + 1) (N + 2 + h) (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ ((N + 2 + h - (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ N + 2 + h - (N + 1) by omega)
    have heq : (⟨N + N + (N + 2 + h), by omega⟩ : Fin (N + N + N + N + ψ.length + 2)) =
        ⟨N + N + N + 2 + h, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at hd
    linarith
  have hu0 : coupProg τ T (N + N + N + 2 + h) = 0 := by
    rw [coupProg_of_lt _ _ (by omega)]
    exact progress_eq_zero_of_le (by linarith)
  have hne_c := hne _ hc
  have hw_c := hw _ hc
  have hvars_c := hvars _ hc
  have hspec_mem : (let c := ψ[h]; let uh := N + N + N + 2 + h;
      if c.length == 1 then ((1, (barCoup (c.getD 0 (0, true)), uh)), (0, 0))
      else if c.length == 2 then
        ((2, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))), (uh, 0))
      else
        ((3, (barCoup (c.getD 0 (0, true)), barCoup (c.getD 1 (0, true)))),
          (barCoup (c.getD 2 (0, true)), uh))) ∈ buildGadgetSpecs strictOrder N ψ := by
    rw [buildGadgetSpecs_eq]
    simp only [List.mem_append, List.mem_map]
    exact Or.inl (Or.inr ⟨(ψ[h], h), hcl_mem, rfl⟩)
  have hcl_holds := hgad T _ hspec_mem
  generalize hceq : ψ[h] = cl at hne_c hw_c hvars_c hcl_holds ⊢
  rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, rest⟩⟩⟩
  · exact absurd rfl hne_c
  · simp only [List.length_cons, List.length_nil, show (0 + 1 == 1) = true from rfl, ↓reduceIte,
      List.getD_cons_zero, gadgetHoldsAt_one, hu0] at hcl_holds
    rcases hbar_val l0 (hvars_c l0 (by simp)) with ⟨_, ht⟩ | ⟨h1, _⟩
    · simp [Clause.eval, ht]
    · linarith
  · simp only [List.length_cons, List.length_nil, show (0 + 1 + 1 == 1) = false from rfl,
      show (0 + 1 + 1 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      List.getD_cons_zero, List.getD_cons_succ, gadgetHoldsAt_two, hu0] at hcl_holds
    rcases hbar_val l0 (hvars_c l0 (by simp)) with ⟨_, ht⟩ | ⟨h10, _⟩
    · simp [Clause.eval, ht]
    · rcases hbar_val l1 (hvars_c l1 (by simp)) with ⟨_, ht⟩ | ⟨h11, _⟩
      · simp [Clause.eval, ht]
      · linarith
  · cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil, show (0 + 1 + 1 + 1 == 1) = false from rfl,
        show (0 + 1 + 1 + 1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ, gadgetHoldsAt_three, hu0] at hcl_holds
      rcases hbar_val l0 (hvars_c l0 (by simp)) with ⟨_, ht⟩ | ⟨h10, _⟩
      · simp [Clause.eval, ht]
      · rcases hbar_val l1 (hvars_c l1 (by simp)) with ⟨_, ht⟩ | ⟨h11, _⟩
        · simp [Clause.eval, ht]
        · rcases hbar_val l2 (hvars_c l2 (by simp)) with ⟨_, ht⟩ | ⟨h12, _⟩
          · simp [Clause.eval, ht]
          · linarith
    | cons _ _ => simp only [List.length_cons] at hw_c; omega

private theorem hasDiscreteCollisionFree_of_satisfiable (strictOrder : Bool) (N : ℕ) (ψ : CNF ℕ)
    (hvars : ∀ c ∈ ψ, ∀ l ∈ c, l.1 < N)
    (hne : ∀ c ∈ ψ, c ≠ [])
    (hw : ∀ c ∈ ψ, c.length ≤ 3)
    (hv : (buildGridInstance (N + N + N + N + ψ.length + 2)
      (buildGadgetSpecs strictOrder N ψ)).Valid)
    (hsat : ψ.Satisfiable) :
    HasDiscreteCollisionFreeSchedule ((buildGridInstance (N + N + N + N + ψ.length + 2)
      (buildGadgetSpecs strictOrder N ψ)).toOpSystem hv) := by
  let specs := buildGadgetSpecs strictOrder N ψ
  rcases hsat with ⟨σ, hσ⟩
  let f : Fin (N + N + N + N + ψ.length + 2) → ℤ := fun c =>
    if c.val < N + N then
      let i := c.val / 2
      let chosen := if σ i then i + i else i + i + 1
      if c.val = chosen then (i : ℤ)
      else ((3 * N + ψ.length + 2 + i : ℕ) : ℤ)
    else
      ((N + (c.val - (N + N)) : ℕ) : ℤ)
  have hfinj : Function.Injective f := by
    intro c₁ c₂ heq
    apply Fin.ext
    have h1 := c₁.isLt; have h2 := c₂.isLt
    dsimp only [f] at heq
    by_cases ha1 : c₁.val < N + N <;> by_cases ha2 : c₂.val < N + N <;>
      simp only [ha1, ha2, ↓reduceIte] at heq
    · have hdiv : c₁.val / 2 = c₂.val / 2 := by split_ifs at heq <;> omega
      rw [hdiv] at heq
      split_ifs at heq <;> omega
    · split_ifs at heq <;> omega
    · split_ifs at heq <;> omega
    · omega
  let d : DiscreteSchedule (N + N + N + N + ψ.length + 2) := ⟨f, hfinj⟩
  refine ⟨d, buildGridInstance_noCollision_of_gadgetHolds (N + N + N + N + ψ.length + 2)
    specs hv d.toContinuous ?_⟩
  intro t g hg
  have hspec_mem : specs[g] ∈ buildGadgetSpecs strictOrder N ψ := List.getElem_mem hg
  rw [buildGadgetSpecs_eq] at hspec_mem
  simp only [List.mem_append, List.mem_map, List.mem_range] at hspec_mem
  have hf_chain : ∀ j (hj : j < N + N + ψ.length + 2),
      d.toContinuous ⟨N + N + j, by omega⟩ = ((N + j : ℕ) : ℝ) := fun j hj => by
    simp only [d, DiscreteSchedule.toContinuous_apply, f, show ¬ (N + N + j < N + N) by omega,
      ↓reduceIte, show N + N + j - (N + N) = j by omega, Int.cast_natCast]
  have hf_lit : ∀ i (hi : i < N),
      (if σ i then d.toContinuous ⟨i + i, by omega⟩ = (i : ℝ) ∧
        d.toContinuous ⟨i + i + 1, by omega⟩ = ((3 * N + ψ.length + 2 + i : ℕ) : ℝ)
       else d.toContinuous ⟨i + i + 1, by omega⟩ = (i : ℝ) ∧
        d.toContinuous ⟨i + i, by omega⟩ = ((3 * N + ψ.length + 2 + i : ℕ) : ℝ)) := by
    intro i hi
    have hd1 : (i + i) / 2 = i := by omega
    have hd2 : (i + i + 1) / 2 = i := by omega
    cases hsi : σ i <;>
      simp only [d, DiscreteSchedule.toContinuous_apply, f, show i + i < N + N by omega,
        show i + i + 1 < N + N by omega, hd1, hd2, hsi, Bool.false_eq_true, ↓reduceIte,
        show i + i ≠ i + i + 1 by omega, show i + i + 1 ≠ i + i by omega,
        Int.cast_natCast, and_self]
  have hbar_true : ∀ (l : Literal ℕ) (hl : l.1 < N), Literal.eval σ l = true →
      d.toContinuous ⟨barCoup l, by rw [barCoup_eq]; split_ifs <;> omega⟩ =
        ((3 * N + ψ.length + 2 + l.1 : ℕ) : ℝ) := by
    rintro ⟨lv, lb⟩ hl hev
    have hfl := hf_lit lv hl
    cases hsi : σ lv <;> cases lb <;> simp [Literal.eval, hsi] at hev
    · simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hfl
      convert hfl.2 using 2; exact Fin.ext (by simp [barCoup_false])
    · simp only [hsi, ↓reduceIte] at hfl
      convert hfl.2 using 2; exact Fin.ext (by simp [barCoup_true])
  rcases hspec_mem with (((⟨i, hi, heq⟩ | ⟨i, hi, heq⟩) | ⟨ch, hch, heq⟩) | ⟨j, hj, heq⟩)
  · rw [← heq, gadgetHoldsAt_zero]
    simp only [
      coupProg_of_lt _ _ (show i + i < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show i + i + 1 < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show N + N + i < N + N + N + N + ψ.length + 2 by omega),
      hf_chain i (by omega)]
    have hfl := hf_lit i hi
    have hle : (i : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast (show i ≤ N + i by omega)
    cases hsi : σ i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hfl
    · rw [hfl.1]
      have := progress_antitone_left hle t
      have := progress_nonneg (d.toContinuous ⟨i + i, by omega⟩) t
      linarith
    · rw [hfl.1]
      have := progress_antitone_left hle t
      have := progress_nonneg (d.toContinuous ⟨i + i + 1, by omega⟩) t
      linarith
  · rw [← heq, gadgetHoldsAt_two]
    simp only [
      coupProg_of_lt _ _ (show i + i < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show i + i + 1 < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show N + N + N + 2 + ψ.length + i < N + N + N + N + ψ.length + 2 by
        omega)]
    have hz : d.toContinuous ⟨N + N + N + 2 + ψ.length + i, by omega⟩ =
        ((N + (N + 2 + ψ.length + i) : ℕ) : ℝ) := by
      have heq' : (⟨N + N + N + 2 + ψ.length + i, by omega⟩ :
          Fin (N + N + N + N + ψ.length + 2)) =
          ⟨N + N + (N + 2 + ψ.length + i), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq']; exact hf_chain (N + 2 + ψ.length + i) (by omega)
    rw [hz]
    have hle : ((N + (N + 2 + ψ.length + i) : ℕ) : ℝ) ≤
        ((3 * N + ψ.length + 2 + i : ℕ) : ℝ) := by
      exact_mod_cast (show N + (N + 2 + ψ.length + i) ≤ 3 * N + ψ.length + 2 + i by omega)
    have hfl := hf_lit i hi
    cases hsi : σ i <;> simp only [hsi, Bool.false_eq_true, ↓reduceIte] at hfl
    · rw [hfl.2]
      have := progress_antitone_left hle t
      have := progress_le_one (d.toContinuous ⟨i + i + 1, by omega⟩) t
      linarith
    · rw [hfl.2]
      have := progress_antitone_left hle t
      have := progress_le_one (d.toContinuous ⟨i + i, by omega⟩) t
      linarith
  · rw [← heq]
    rcases List.getElem_of_mem hch with ⟨h, hh, hcheq⟩
    rw [List.getElem_zipIdx] at hcheq
    have hch1 : ch.1 = ψ[h]'(by simpa using hh) := (congrArg Prod.fst hcheq).symm
    have hch2 : ch.2 = h := by simpa using (congrArg Prod.snd hcheq).symm
    have hh' : h < ψ.length := by simpa using hh
    have hc_mem : ch.1 ∈ ψ := hch1 ▸ List.getElem_mem hh'
    have hne_c := hne _ hc_mem
    have hw_c := hw _ hc_mem
    have hvars_c := hvars _ hc_mem
    have hev_c : ch.1.eval σ = true := by
      unfold CNF.eval at hσ; exact List.all_eq_true.mp hσ ch.1 hc_mem
    have hu_eq : coupProg d.toContinuous t (N + N + N + 2 + ch.2) =
        progress ((N + (N + 2 + h) : ℕ) : ℝ) t := by
      rw [hch2, coupProg_of_lt _ _ (by omega)]
      have heq' : (⟨N + N + N + 2 + h, by omega⟩ : Fin (N + N + N + N + ψ.length + 2)) =
          ⟨N + N + (N + 2 + h), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq', hf_chain (N + 2 + h) (by omega)]
    have hlit_le : ∀ l : Literal ℕ, l.1 < N → Literal.eval σ l = true →
        coupProg d.toContinuous t (barCoup l) ≤
          coupProg d.toContinuous t (N + N + N + 2 + ch.2) := by
      intro l hl hevl
      have hlt_b : barCoup l < N + N + N + N + ψ.length + 2 := by
        rw [barCoup_eq]; split_ifs <;> omega
      rw [coupProg_of_lt _ _ hlt_b, hbar_true l hl hevl, hu_eq]
      exact progress_antitone_left
        (by exact_mod_cast (show N + (N + 2 + h) ≤ 3 * N + ψ.length + 2 + l.1 by omega)) t
    generalize hc_gen : ch.1 = cl at hne_c hw_c hvars_c hev_c ⊢
    rcases cl with _ | ⟨l0, _ | ⟨l1, _ | ⟨l2, rest⟩⟩⟩
    · exact absurd rfl hne_c
    · simp only [List.length_cons, List.length_nil, show (0 + 1 == 1) = true from rfl, ↓reduceIte,
        List.getD_cons_zero, gadgetHoldsAt_one]
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hev_c
      exact hlit_le l0 (hvars_c l0 (by simp)) hev_c
    · simp only [List.length_cons, List.length_nil, show (0 + 1 + 1 == 1) = false from rfl,
        show (0 + 1 + 1 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        List.getD_cons_zero, List.getD_cons_succ, gadgetHoldsAt_two]
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hev_c
      rcases hev_c with h0 | h1
      · linarith [hlit_le l0 (hvars_c l0 (by simp)) h0,
          coupProg_le_one d.toContinuous t (barCoup l1)]
      · linarith [hlit_le l1 (hvars_c l1 (by simp)) h1,
          coupProg_le_one d.toContinuous t (barCoup l0)]
    · cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil, show (0 + 1 + 1 + 1 == 1) = false from rfl,
          show (0 + 1 + 1 + 1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          List.getD_cons_zero, List.getD_cons_succ, gadgetHoldsAt_three]
        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
          Bool.or_eq_true] at hev_c
        rcases hev_c with h0 | h1 | h2
        · linarith [hlit_le l0 (hvars_c l0 (by simp)) h0,
            coupProg_le_one d.toContinuous t (barCoup l1),
            coupProg_le_one d.toContinuous t (barCoup l2)]
        · linarith [hlit_le l1 (hvars_c l1 (by simp)) h1,
            coupProg_le_one d.toContinuous t (barCoup l0),
            coupProg_le_one d.toContinuous t (barCoup l2)]
        · linarith [hlit_le l2 (hvars_c l2 (by simp)) h2,
            coupProg_le_one d.toContinuous t (barCoup l0),
            coupProg_le_one d.toContinuous t (barCoup l1)]
      | cons _ _ => simp only [List.length_cons] at hw_c; omega
  · rw [← heq]
    have hcj := hf_chain j (by omega)
    have hcj1 : d.toContinuous ⟨N + N + j + 1, by omega⟩ = ((N + (j + 1) : ℕ) : ℝ) := by
      have heq' : (⟨N + N + j + 1, by omega⟩ : Fin (N + N + N + N + ψ.length + 2)) =
          ⟨N + N + (j + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [heq']; exact hf_chain (j + 1) (by omega)
    cases strictOrder
    · simp only [Bool.false_eq_true, ↓reduceIte, gadgetHoldsAt_one,
        coupProg_of_lt _ _ (show N + N + j < N + N + N + N + ψ.length + 2 by omega),
        coupProg_of_lt _ _ (show N + N + j + 1 < N + N + N + N + ψ.length + 2 by omega),
        hcj, hcj1]
      exact progress_antitone_left (by exact_mod_cast (show N + j ≤ N + (j + 1) by omega)) t
    · simp only [↓reduceIte, gadgetHoldsAt_four,
        coupProg_of_lt _ _ (show N + N + j < N + N + N + N + ψ.length + 2 by omega),
        coupProg_of_lt _ _ (show N + N + j + 1 < N + N + N + N + ψ.length + 2 by omega),
        hcj, hcj1]
      rintro ⟨hlt1, hpos⟩
      have h1 := (progress_lt_one_iff _ _).mp hlt1
      have h2 := (progress_pos_iff _ _).mp hpos
      have hcast : ((N + (j + 1) : ℕ) : ℝ) = ((N + j : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show N + (j + 1) = N + j + 1 by omega)
      linarith

/-! ### Reduction equivalences and headline complexity theorems -/

private theorem compact_props (φ : CNF ℕ)
    (hw : ∀ c ∈ φ, c.length ≤ 3) (hcnt : ∀ v, φ.vars.count v ≤ 3)
    (hne : ∀ c ∈ φ, c ≠ []) :
    (∀ c ∈ φ.compact, ∀ l ∈ c, l.1 < φ.vars.length) ∧
    (∀ c ∈ φ.compact, c ≠ []) ∧
    (∀ c ∈ φ.compact, c.length ≤ 3) ∧
    (∀ v, φ.compact.vars.count v ≤ 3) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc l hl
    apply CNF.mem_vars_compact_lt φ
    unfold CNF.vars
    exact List.mem_map.mpr ⟨l, List.mem_flatten.mpr ⟨c, hc, hl⟩, rfl⟩
  · intro c hc hnil
    have h0 : 0 ∈ φ.compact.map List.length := List.mem_map.mpr ⟨c, hc, by simp [hnil]⟩
    rw [CNF.map_length_compact] at h0
    rcases List.mem_map.mp h0 with ⟨c', hc', hlen⟩
    exact hne c' hc' (List.eq_nil_of_length_eq_zero hlen)
  · intro c hc
    have hmem : c.length ∈ φ.compact.map List.length := List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [CNF.map_length_compact] at hmem
    rcases List.mem_map.mp hmem with ⟨c', hc', hlen⟩
    rw [← hlen]; exact hw c' hc'
  · intro v
    exact CNF.count_vars_relabel_le_of_injOn φ φ.vars.idxOf
      (fun _ ha _ _ h => (List.idxOf_inj ha).1 h) hcnt v

private theorem discrete_chain_of_gadgets (N : ℕ) (ψ : CNF ℕ)
    (d : DiscreteSchedule (N + N + N + N + ψ.length + 2))
    (hgad : ∀ t : ℝ, ∀ spec ∈ buildGadgetSpecs false N ψ,
      GadgetHoldsAt (N + N + N + N + ψ.length + 2) d.toContinuous t spec) :
    ∀ j (hj : j < N + N + ψ.length + 1),
      d.toContinuous ⟨N + N + j, by omega⟩ + 1 ≤ d.toContinuous ⟨N + N + j + 1, by omega⟩ := by
  intro j hj
  have hmem : ((1, (N + N + j + 1, N + N + j)), (0, 0)) ∈ buildGadgetSpecs false N ψ := by
    rw [buildGadgetSpecs_eq]
    simp only [List.mem_append, List.mem_map, List.mem_range, Bool.false_eq_true, ↓reduceIte]
    exact Or.inr ⟨j, hj, rfl⟩
  have hle : d.1 ⟨N + N + j, by omega⟩ ≤ d.1 ⟨N + N + j + 1, by omega⟩ := by
    by_contra hgt; push Not at hgt
    have hh := hgad (d.1 ⟨N + N + j, by omega⟩ : ℝ) _ hmem
    rw [gadgetHoldsAt_one] at hh
    simp only [
      coupProg_of_lt _ _ (show N + N + j + 1 < N + N + N + N + ψ.length + 2 by omega),
      coupProg_of_lt _ _ (show N + N + j < N + N + N + N + ψ.length + 2 by omega),
      DiscreteSchedule.toContinuous_apply] at hh
    have h1 : progress (d.1 ⟨N + N + j + 1, by omega⟩ : ℝ) (d.1 ⟨N + N + j, by omega⟩ : ℝ) = 1 :=
      progress_eq_one_of_le (by exact_mod_cast (show d.1 ⟨N + N + j + 1, by omega⟩ + 1 ≤
        d.1 ⟨N + N + j, by omega⟩ by omega))
    have h0 : progress (d.1 ⟨N + N + j, by omega⟩ : ℝ) (d.1 ⟨N + N + j, by omega⟩ : ℝ) = 0 :=
      progress_eq_zero_of_le (le_refl _)
    linarith
  have hne : d.1 ⟨N + N + j, by omega⟩ ≠ d.1 ⟨N + N + j + 1, by omega⟩ := by
    intro heq
    have hf := congrArg Fin.val (d.2 heq)
    dsimp only at hf; omega
  change (d.1 ⟨N + N + j, by omega⟩ : ℝ) + 1 ≤ (d.1 ⟨N + N + j + 1, by omega⟩ : ℝ)
  exact_mod_cast (show d.1 ⟨N + N + j, by omega⟩ + 1 ≤ d.1 ⟨N + N + j + 1, by omega⟩ by omega)

private theorem continuous_chain_of_gadgets (N : ℕ) (ψ : CNF ℕ)
    (τ : ContinuousSchedule (N + N + N + N + ψ.length + 2))
    (hgad : ∀ t : ℝ, ∀ spec ∈ buildGadgetSpecs true N ψ,
      GadgetHoldsAt (N + N + N + N + ψ.length + 2) τ t spec) :
    ∀ j (hj : j < N + N + ψ.length + 1),
      τ ⟨N + N + j, by omega⟩ + 1 ≤ τ ⟨N + N + j + 1, by omega⟩ := by
  intro j hj
  have hmem : ((4, (N + N + j, N + N + j + 1)), (0, 0)) ∈ buildGadgetSpecs true N ψ := by
    rw [buildGadgetSpecs_eq]
    simp only [List.mem_append, List.mem_map, List.mem_range, ↓reduceIte]
    exact Or.inr ⟨j, hj, rfl⟩
  by_contra hlt; push Not at hlt
  let t := (τ ⟨N + N + j + 1, by omega⟩ + (τ ⟨N + N + j, by omega⟩ + 1)) / 2
  have hh := hgad t _ hmem
  rw [gadgetHoldsAt_four] at hh
  simp only [
    coupProg_of_lt _ _ (show N + N + j < N + N + N + N + ψ.length + 2 by omega),
    coupProg_of_lt _ _ (show N + N + j + 1 < N + N + N + N + ψ.length + 2 by omega)] at hh
  exact hh ⟨(progress_lt_one_iff _ _).mpr (by dsimp only [t]; linarith),
    (progress_pos_iff _ _).mpr (by dsimp only [t]; linarith)⟩

/-- Correctness of `reduceFormula false` for `DiscreteCollisionFreeHorizExpConstSet B` (`B ≥ 5`). -/
theorem mem_ThreeSATThree_iff_discreteHorizExpConst {B : ℕ} (hB : 5 ≤ B) (φ : CNF ℕ) :
    φ ∈ Cslib.Complexity.ThreeSATThree ↔
      reduceFormula false φ ∈ DiscreteCollisionFreeHorizExpConstSet B := by
  rw [reduceFormula_eq]
  split_ifs with hbad hemp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hbad
    refine ⟨fun hmem => ?_, fun h => absurd h (noInst_not_mem_discreteHorizExpConst B)⟩
    exfalso
    rcases hbad with hsyn | hany
    · have hok : threeSATThreeSyntaxCheck φ = true :=
        (threeSATThreeSyntaxCheck_iff φ).mpr ⟨hmem.1, hmem.2.1⟩
      rw [hok] at hsyn; cases hsyn
    · rcases List.any_eq_true.mp hany with ⟨c, hc, hnil⟩
      rcases hmem.2.2 with ⟨σ, hσ⟩
      have hev := List.all_eq_true.mp hσ c hc
      rw [List.isEmpty_iff.mp hnil] at hev
      simp [Clause.eval] at hev
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨fun _ => yesInst_mem_discreteHorizExpConst B, fun _ => ?_⟩
    exact ⟨(fun _ h => by cases h), (fun _ => by simp [CNF.vars]), ⟨fun _ => true, rfl⟩⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
    rcases (threeSATThreeSyntaxCheck_iff φ).mp hbad.1 with ⟨hw, hcnt⟩
    have hne : ∀ c ∈ φ, c ≠ [] := fun c hc hnil =>
      hbad.2 (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
    rcases compact_props φ hw hcnt hne with ⟨hvars, hne', hw', hcnt'⟩
    let ψ := φ.compact
    let N := φ.vars.length
    let K := N + N + N + N + ψ.length + 2
    let specs := buildGadgetSpecs false N ψ
    have hsv := buildGadgetSpecs_valid false N ψ hvars
    have hv := buildGridInstance_valid K specs hsv
    have htags : ∀ spec ∈ specs, spec.1.1 ≤ 3 := by
      intro spec hs
      dsimp only [specs] at hs
      rw [buildGadgetSpecs_eq] at hs
      simp only [List.mem_append, List.mem_map, List.mem_range,
        Bool.false_eq_true, ↓reduceIte] at hs
      rcases hs with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
      · dsimp only; omega
      · dsimp only; omega
      · split_ifs <;> (dsimp only; omega)
      · dsimp only; omega
    have hH := buildGridInstance_allHorizontal K specs hv htags
    have hE := buildGridInstance_allExpansions K specs hv
    have hC5 := buildGadgetSpecs_couplingSizeLe false N ψ hvars hne' hw' hcnt' hv
    have hCB : ((buildGridInstance K specs).toOpSystem hv).CouplingSizeLe B :=
      fun c => (hC5 c).trans hB
    constructor
    · intro hmem
      have hsat : ψ.Satisfiable := (CNF.satisfiable_compact φ).mpr hmem.2.2
      exact ⟨hv, hH, hE, hCB,
        hasDiscreteCollisionFree_of_satisfiable false N ψ hvars hne' hw' hv hsat⟩
    · rintro ⟨hv', _, _, _, ⟨d, hnc⟩⟩
      have hgad : ∀ t : ℝ, ∀ spec ∈ specs, GadgetHoldsAt K d.toContinuous t spec := by
        intro t spec hs
        rcases List.getElem_of_mem hs with ⟨g, hg, rfl⟩
        exact buildGridInstance_gadgetHolds_of_noCollision K specs hv' d.toContinuous t
          (fun h => hnc ⟨t, Or.inr h⟩) hg
      have hsat := satisfiable_of_chain_and_gadgets false N ψ hvars hne' hw' d.toContinuous
        hgad (discrete_chain_of_gadgets N ψ d hgad)
      exact ⟨hw, hcnt, (CNF.satisfiable_compact φ).mp hsat⟩

/-- Correctness of `reduceFormula false` for unrestricted `DiscreteCollisionFreeSet`. -/
theorem mem_ThreeSATThree_iff_discrete (φ : CNF ℕ) :
    φ ∈ Cslib.Complexity.ThreeSATThree ↔ reduceFormula false φ ∈ DiscreteCollisionFreeSet := by
  constructor
  · intro h
    rcases (mem_ThreeSATThree_iff_discreteHorizExpConst (le_refl 5) φ).mp h with ⟨hv, _, _, _, hcf⟩
    exact ⟨hv, hcf⟩
  · intro h
    have hbad_or : reduceFormula false φ ∈ DiscreteCollisionFreeHorizExpConstSet 5 := by
      rw [reduceFormula_eq] at h ⊢
      split_ifs at h ⊢ with hbad hemp
      · exact absurd h noInst_not_mem_discrete
      · exact yesInst_mem_discreteHorizExpConst 5
      · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
        rcases (threeSATThreeSyntaxCheck_iff φ).mp hbad.1 with ⟨hw, hcnt⟩
        have hne : ∀ c ∈ φ, c ≠ [] := fun c hc hnil =>
          hbad.2 (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
        rcases compact_props φ hw hcnt hne with ⟨hvars, hne', hw', hcnt'⟩
        rcases h with ⟨hv, hcf⟩
        have htags : ∀ spec ∈ buildGadgetSpecs false φ.vars.length φ.compact, spec.1.1 ≤ 3 := by
          intro spec hs
          rw [buildGadgetSpecs_eq] at hs
          simp only [List.mem_append, List.mem_map, List.mem_range,
            Bool.false_eq_true, ↓reduceIte] at hs
          rcases hs with (((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩)
          · dsimp only; omega
          · dsimp only; omega
          · split_ifs <;> (dsimp only; omega)
          · dsimp only; omega
        exact ⟨hv, buildGridInstance_allHorizontal _ _ hv htags,
          buildGridInstance_allExpansions _ _ hv,
          buildGadgetSpecs_couplingSizeLe false _ _ hvars hne' hw' hcnt' hv, hcf⟩
    exact (mem_ThreeSATThree_iff_discreteHorizExpConst (le_refl 5) φ).mpr hbad_or

/-- Correctness of `reduceFormula true` for `ContinuousCollisionFreeSet`. -/
theorem mem_ThreeSATThree_iff_continuous (φ : CNF ℕ) :
    φ ∈ Cslib.Complexity.ThreeSATThree ↔ reduceFormula true φ ∈ ContinuousCollisionFreeSet := by
  rw [reduceFormula_eq]
  split_ifs with hbad hemp
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hbad
    refine ⟨fun hmem => ?_, fun h => absurd h noInst_not_mem_continuous⟩
    exfalso
    rcases hbad with hsyn | hany
    · have hok : threeSATThreeSyntaxCheck φ = true :=
        (threeSATThreeSyntaxCheck_iff φ).mpr ⟨hmem.1, hmem.2.1⟩
      rw [hok] at hsyn; cases hsyn
    · rcases List.any_eq_true.mp hany with ⟨c, hc, hnil⟩
      rcases hmem.2.2 with ⟨σ, hσ⟩
      have hev := List.all_eq_true.mp hσ c hc
      rw [List.isEmpty_iff.mp hnil] at hev
      simp [Clause.eval] at hev
  · have hnil : φ = [] := List.isEmpty_iff.mp hemp
    subst hnil
    refine ⟨fun _ => yesInst_mem_continuous, fun _ => ?_⟩
    exact ⟨(fun _ h => by cases h), (fun _ => by simp [CNF.vars]), ⟨fun _ => true, rfl⟩⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad
    rcases (threeSATThreeSyntaxCheck_iff φ).mp hbad.1 with ⟨hw, hcnt⟩
    have hne : ∀ c ∈ φ, c ≠ [] := fun c hc hnil =>
      hbad.2 (List.any_eq_true.mpr ⟨c, hc, by simp [hnil]⟩)
    rcases compact_props φ hw hcnt hne with ⟨hvars, hne', hw', _⟩
    let ψ := φ.compact
    let N := φ.vars.length
    let K := N + N + N + N + ψ.length + 2
    let specs := buildGadgetSpecs true N ψ
    have hsv := buildGadgetSpecs_valid true N ψ hvars
    have hv := buildGridInstance_valid K specs hsv
    constructor
    · intro hmem
      have hsat : ψ.Satisfiable := (CNF.satisfiable_compact φ).mpr hmem.2.2
      rcases hasDiscreteCollisionFree_of_satisfiable true N ψ hvars hne' hw' hv hsat with ⟨d, hd⟩
      exact ⟨hv, ⟨d.toContinuous, hd⟩⟩
    · rintro ⟨hv', ⟨τ, hnc⟩⟩
      have hgad : ∀ t : ℝ, ∀ spec ∈ specs, GadgetHoldsAt K τ t spec := by
        intro t spec hs
        rcases List.getElem_of_mem hs with ⟨g, hg, rfl⟩
        exact buildGridInstance_gadgetHolds_of_noCollision K specs hv' τ t
          (fun h => hnc ⟨t, Or.inr h⟩) hg
      have hsat := satisfiable_of_chain_and_gadgets true N ψ hvars hne' hw' τ
        hgad (continuous_chain_of_gadgets N ψ τ hgad)
      exact ⟨hw, hcnt, (CNF.satisfiable_compact φ).mp hsat⟩

/-- **Theorem 7 (`arXiv:2305.01015`, any constant coupling bound `B ≥ 5`)**: **Discrete
Collision-free Schedule** restricted to horizontal expansions with coupling size at most `B` is
`NPComplete` under `encGridInstance`. -/
theorem theorem7_npComplete_of_ge {B : ℕ} (hB : 5 ≤ B) :
    Cslib.Complexity.NPComplete encGridInstance (DiscreteCollisionFreeHorizExpConstSet B) :=
  ⟨discreteCollisionFreeHorizExpConst_in_NP B,
   Cslib.Complexity.ThreeSATThree_npHard.trans
     ⟨reduceFormula false, computableInPolyTime_reduceFormula false,
       mem_ThreeSATThree_iff_discreteHorizExpConst hB⟩⟩

/-- **Theorem 7 (`arXiv:2305.01015`)**: **Discrete Collision-free Schedule** restricted to
horizontal expansions with constant coupling size (`≤ 5`) is `NPComplete` under
`encGridInstance`. -/
theorem theorem7_npComplete :
    Cslib.Complexity.NPComplete encGridInstance (DiscreteCollisionFreeHorizExpConstSet 5) :=
  theorem7_npComplete_of_ge (le_refl 5)

/-- **Theorem 7 (unrestricted variant, `arXiv:2305.01015`)**: unrestricted **Discrete
Collision-free Schedule** is `NPComplete` under `encGridInstance`. -/
theorem theorem7_general_npComplete :
    Cslib.Complexity.NPComplete encGridInstance DiscreteCollisionFreeSet :=
  ⟨discreteCollisionFree_in_NP,
   Cslib.Complexity.ThreeSATThree_npHard.trans
     ⟨reduceFormula false, computableInPolyTime_reduceFormula false,
       mem_ThreeSATThree_iff_discrete⟩⟩

/-- **Theorem 9 (`arXiv:2305.01015`)**: **Continuous Collision-free Schedule** is `NPHard` under
`encGridInstance`. -/
theorem theorem9_npHard :
    Cslib.Complexity.NPHard encGridInstance ContinuousCollisionFreeSet :=
  Cslib.Complexity.ThreeSATThree_npHard.trans
    ⟨reduceFormula true, computableInPolyTime_reduceFormula true,
      mem_ThreeSATThree_iff_continuous⟩

/-! ### Non-vacuity witnesses for complexity decision problems -/

/-- Non-trivial positive and negative instances inhabiting the complexity decision languages
(`DiscreteCollisionFreeHorizExpConstSet 5`, `DiscreteCollisionFreeSet`, and
`ContinuousCollisionFreeSet`), including non-trivial reduced 3SAT-3 instances with multiple
coupled gadgets. -/
theorem nonvacuity_complexity_witnesses :
    (∃ g, g ∈ DiscreteCollisionFreeHorizExpConstSet 5 ∧ 2 ≤ g.positions.length ∧
      1 ≤ g.numCouplings) ∧
    (∃ g, g ∉ DiscreteCollisionFreeHorizExpConstSet 5 ∧ g.Valid) ∧
    (∃ g, g ∈ ContinuousCollisionFreeSet ∧ 2 ≤ g.positions.length ∧ 1 ≤ g.numCouplings) ∧
    (∃ g, g ∉ ContinuousCollisionFreeSet ∧ g.Valid) := by
  let φ : CNF ℕ := [[(0, true)]]
  have hφ : φ ∈ Cslib.Complexity.ThreeSATThree := by
    refine ⟨?_, ?_, ⟨fun _ => true, by decide⟩⟩
    · intro c hc; simp only [φ, List.mem_singleton] at hc; subst hc; decide
    · intro v
      have hvars : φ.vars = [0] := rfl
      rw [hvars]
      by_cases hv : v = 0
      · subst hv; decide
      · simp [Ne.symm hv]
  have hsyn : threeSATThreeSyntaxCheck φ = true := by decide
  have hne : φ.any List.isEmpty = false := by decide
  have hemp : φ.isEmpty = false := by decide
  have hred_sz : ∀ b : Bool,
      2 ≤ (reduceFormula b φ).positions.length ∧ 1 ≤ (reduceFormula b φ).numCouplings := by
    intro b
    rw [reduceFormula_eq]
    simp only [hsyn, hne, hemp, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    rw [buildGridInstance_positions_length]
    refine ⟨?_, ?_⟩
    · have hlen : 0 < (buildGadgetSpecs b φ.vars.length φ.compact).length := by
        rw [buildGadgetSpecs_eq]; simp
      omega
    · rw [buildGridInstance_numCouplings]; omega
  refine ⟨⟨reduceFormula false φ,
      (mem_ThreeSATThree_iff_discreteHorizExpConst (le_refl 5) φ).mp hφ,
      (hred_sz false).1, (hred_sz false).2⟩,
    ⟨noInst, noInst_not_mem_discreteHorizExpConst 5, noInst_valid⟩,
    ⟨reduceFormula true φ,
      (mem_ThreeSATThree_iff_continuous φ).mp hφ,
      (hred_sz true).1, (hred_sz true).2⟩,
    ⟨noInst, noInst_not_mem_continuous, noInst_valid⟩⟩

end

end Papers.arxiv_2305_01015
