module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josu Oca, Montserrat Hermo, Alexander
   Bolotov, "A Correct Algorithm for Identifying Independent Variable Sets in Reactive Systems",
   arXiv:2307.00540, https://arxiv.org/abs/2307.00540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00540.Algorithm
import Cslib.Foundations.Data.OmegaSequence.Init
import Mathlib.Tactic.FinCases

/-!
# Worked Paper Examples and Joint Non-Vacuity Witnesses

This module formalizes key worked examples from Oca, Hermo, and Bolotov (`arXiv:2307.00540`)
and provides concrete non-degenerate joint-hypothesis witnesses for the main theorems.

## Main definitions

- `Papers.arxiv_2307_00540.ex1Formula`: Specification from Examples 1 and 2 (`ex:numberzero`,
  `ex:numberone`).
- `Papers.arxiv_2307_00540.ex2Formula`: Specification from Examples 3 and 4 (`ex:numbertwo`,
  `ex:not-ind`).
- `Papers.arxiv_2307_00540.ex8Formula`: Specification from Example 8 (lines 881–888).
- `Papers.arxiv_2307_00540.exIntroFormula`: Motivating specification from Section 1 and
  Example 9 (`ex:intro`, lines 236, 891–910).

## Main results

- `Papers.arxiv_2307_00540.ex1_isRealisable`: Example 1 winning strategy and realisability.
- `Papers.arxiv_2307_00540.ex2_dependent_a`: Examples 3–4 dependence of `{a}` in `ex2Formula`.
- `Papers.arxiv_2307_00540.ex8_partition_eq`: Example 8 produces partition `{{a}, {b}}`.
- `Papers.arxiv_2307_00540.exIntro_partition_eq`: Example 9 (`ex:intro`) produces the exact
  canonical minimal independent partition `{{t}, {v, w, z}}` for every sound and complete solver
  and every choice function.
- `Papers.arxiv_2307_00540.theorem1_nonvacuity_witness`,
  `Papers.arxiv_2307_00540.lemma8_nonvacuity_witness`,
  `Papers.arxiv_2307_00540.lemma9_repair_nonvacuity_witness`,
  `Papers.arxiv_2307_00540.whileLoop_exit_not_certified_witness`: Joint non-vacuity and
  sharpness witnesses.
-/

public section

namespace Papers.arxiv_2307_00540

/-! ### Examples 1 and 2 (`ex:numberzero`, `ex:numberone`, lines 265–276, 318–329) -/

/-- Specification from Examples 1 and 2 (`ex:numberzero`):
`□(p → (a ∨ (b ∧ c))) ∧ ◇(p → (d ∨ e)) ∧ ◇(¬p → ¬e)` over `ℰ = {p}` and
`𝒮 = {a, b, c, d, e}` (`Fin 5`: `0=a, 1=b, 2=c, 3=d, 4=e`). -/
def ex1Formula : LTLFormula (Unit ⊕ Fin 5) :=
  let p : LTLFormula (Unit ⊕ Fin 5) := .atom (.inl ())
  let a : LTLFormula (Unit ⊕ Fin 5) := .atom (.inr 0)
  let b : LTLFormula (Unit ⊕ Fin 5) := .atom (.inr 1)
  let c : LTLFormula (Unit ⊕ Fin 5) := .atom (.inr 2)
  let d : LTLFormula (Unit ⊕ Fin 5) := .atom (.inr 3)
  let e : LTLFormula (Unit ⊕ Fin 5) := .atom (.inr 4)
  (LTLFormula.always (p.imp (a.or (b.and c)))).and
    ((LTLFormula.eventually (p.imp (d.or e))).and
      (LTLFormula.eventually (p.neg.imp e.neg)))

/-- Constant strategy `σ(_) = {a, d}` from Example 1 (`ex:numberzero`). -/
def ex1Strategy : Strategy Unit (Fin 5) := fun _ => {(0 : Fin 5), 3}

/-- Example 1 (`ex:numberzero`): `σ(_) = {a, d}` is a winning strategy for `ex1Formula`. -/
theorem ex1_isWinningStrategy : IsWinningStrategy ex1Formula ex1Strategy := by
  rw [isWinningStrategy_iff]
  intro env
  simp only [ex1Formula, sat_and, sat_always_iff, sat_eventually_iff, sat_imp, sat_or, sat_neg,
    sat_atom, Cslib.ωSequence.get_drop, add_zero, Strategy.mem_trace_inr_iff, ex1Strategy,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun k _ => Or.inl (Or.inl trivial), ⟨0, fun _ => Or.inl (Or.inr trivial)⟩,
    ⟨0, fun _ h => ?_⟩⟩
  rcases h with h40 | h43
  · exact absurd h40 (by decide)
  · exact absurd h43 (by decide)

theorem ex1_isRealisable : IsRealisable ex1Formula :=
  isRealisable_iff.mpr ⟨ex1Strategy, ex1_isWinningStrategy⟩

/-- Example 2 (`ex:numberone`): for `E = {p}^ω`, `σ^E ↾ {a} = {p, a}^ω`. -/
theorem ex1_proj_a :
    traceProj ({(0 : Fin 5)} : Set (Fin 5))
      (ex1Strategy.trace (Cslib.ωSequence.const {()})) =
    Cslib.ωSequence.const {Sum.inl (), Sum.inr (0 : Fin 5)} := by
  apply Cslib.ωSequence.ext
  intro i; ext v
  cases v with
  | inl u =>
    cases u
    simp [Cslib.ωSequence.get_const]
  | inr s =>
    simp only [mem_traceProj_inr_iff, Strategy.mem_trace_inr_iff, ex1Strategy,
      Cslib.ωSequence.get_const, Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
    fin_cases s <;> simp

/-! ### Examples 3 and 4 (`ex:numbertwo`, `ex:not-ind`, lines 375–381, 439–442) -/

/-- Specification from Examples 3 and 4 (`ex:numbertwo`):
`□((p → (a ∨ b)) ∧ (¬p → (¬a ∧ b)) ∧ c)` over `ℰ = {p}` and `𝒮 = {a, b, c}`
(`Fin 3`: `0=a, 1=b, 2=c`). -/
def ex2Formula : LTLFormula (Unit ⊕ Fin 3) :=
  let p : LTLFormula (Unit ⊕ Fin 3) := .atom (.inl ())
  let a : LTLFormula (Unit ⊕ Fin 3) := .atom (.inr 0)
  let b : LTLFormula (Unit ⊕ Fin 3) := .atom (.inr 1)
  let c : LTLFormula (Unit ⊕ Fin 3) := .atom (.inr 2)
  LTLFormula.always ((p.imp (a.or b)).and ((p.neg.imp (a.neg.and b)).and c))

theorem sat_ex2Formula_iff (α : SystemTrace Unit (Fin 3)) :
    Sat α ex2Formula ↔
      ∀ k : ℕ,
        (Sum.inl () ∈ α k → Sum.inr (0 : Fin 3) ∈ α k ∨ Sum.inr 1 ∈ α k) ∧
        (Sum.inl () ∉ α k → Sum.inr (0 : Fin 3) ∉ α k ∧ Sum.inr 1 ∈ α k) ∧
        Sum.inr (2 : Fin 3) ∈ α k := by
  simp [ex2Formula, sat_always_iff, Cslib.ωSequence.get_drop]

/-- Example 3 (`ex:numbertwo`) & Example 4 (`ex:not-ind`):
`{p, c}^ω ∈ (Σ_φ ↾ {b, c}) ⋈ (Σ_φ ↾ {a})` yet `{p, c}^ω ∉ Σ_φ`, so `{a}` is dependent. -/
theorem ex2_dependent_a : IsDependent ex2Formula ({(0 : Fin 3)} : Set (Fin 3)) := by
  rw [isDependent_iff, isIndependent_iff]
  intro hEq
  let pc : SystemTrace Unit (Fin 3) := Cslib.ωSequence.const {Sum.inl (), Sum.inr (2 : Fin 3)}
  let pac : SystemTrace Unit (Fin 3) :=
    Cslib.ωSequence.const {Sum.inl (), Sum.inr (0 : Fin 3), Sum.inr 2}
  let pbc : SystemTrace Unit (Fin 3) :=
    Cslib.ωSequence.const {Sum.inl (), Sum.inr (1 : Fin 3), Sum.inr 2}
  have hpac : pac ∈ models ex2Formula := by
    rw [mem_models_iff, sat_ex2Formula_iff]
    intro k; simp [pac]
  have hpbc : pbc ∈ models ex2Formula := by
    rw [mem_models_iff, sat_ex2Formula_iff]
    intro k; simp [pbc]
  have hmem : pc ∈ traceJoin ({(0 : Fin 3)} : Set (Fin 3)) ({0}ᶜ)
      (traceSetProj {0} (models ex2Formula)) (traceSetProj ({0}ᶜ) (models ex2Formula)) := by
    rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff]
    refine ⟨by rw [Set.union_compl_self]; exact isTraceOver_univ pc, ⟨pbc, hpbc, ?_⟩,
      ⟨pac, hpac, ?_⟩⟩
    · apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl u => cases u; simp [pc, pbc]
      | inr s =>
        simp only [mem_traceProj_inr_iff, pc, pbc, Cslib.ωSequence.get_const,
          Set.mem_insert_iff, Set.mem_singleton_iff, Sum.inr.injEq]
        fin_cases s <;> simp
    · apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl u => cases u; simp [pc, pac]
      | inr s =>
        simp only [mem_traceProj_inr_iff, pc, pac, Cslib.ωSequence.get_const,
          Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff, Sum.inr.injEq]
        fin_cases s <;> simp
  rw [hEq, mem_models_iff, sat_ex2Formula_iff] at hmem
  have h0 := (hmem 0).1 (by simp [pc])
  simp [pc] at h0

/-- In `ex2Formula`, `{c}` is independent while `{a}` and `{b}` are coupled. -/
theorem ex2_independent_c : IsIndependent ex2Formula ({(2 : Fin 3)} : Set (Fin 3)) := by
  rw [isIndependent_iff_subset]
  intro α hα
  rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff] at hα
  rcases hα with ⟨_, ⟨α₁, hα₁, hproj₁⟩, ⟨α₂, hα₂, hproj₂⟩⟩
  rw [mem_models_iff, sat_ex2Formula_iff] at hα₁ hα₂ ⊢
  intro k
  have hc : Sum.inr (2 : Fin 3) ∈ α k := by
    have h := congrArg (fun t => Sum.inr (2 : Fin 3) ∈ t k) hproj₁
    simp only [mem_traceProj_inr_iff, Set.mem_singleton_iff, and_true] at h
    exact h.mp (hα₁ k).2.2
  have hp : Sum.inl () ∈ α k ↔ Sum.inl () ∈ α₂ k := by
    have h := congrArg (fun t => Sum.inl () ∈ t k) hproj₂
    simpa using h.symm
  have ha : Sum.inr (0 : Fin 3) ∈ α k ↔ Sum.inr (0 : Fin 3) ∈ α₂ k := by
    have h := congrArg (fun t => Sum.inr (0 : Fin 3) ∈ t k) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    simpa [h02] using h.symm
  have hb : Sum.inr (1 : Fin 3) ∈ α k ↔ Sum.inr (1 : Fin 3) ∈ α₂ k := by
    have h := congrArg (fun t => Sum.inr (1 : Fin 3) ∈ t k) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simpa [h12] using h.symm
  refine ⟨fun hpk => ?_, fun hnpk => ?_, hc⟩
  · rcases (hα₂ k).1 (hp.mp hpk) with h0 | h1
    · exact Or.inl (ha.mpr h0)
    · exact Or.inr (hb.mpr h1)
  · have h := (hα₂ k).2.1 (fun h => hnpk (hp.mpr h))
    exact ⟨fun ha0 => h.1 (ha.mp ha0), hb.mpr h.2⟩

/-! ### Example 8 (lines 881–888): `◇(p → ○(a ∧ b)) ∧ □¬b` -/

/-- Specification from Example 8 (lines 881–888):
`◇(p → ○(a ∧ b)) ∧ □¬b` over `ℰ = {p}` and `𝒮 = {a, b}` (`Fin 2`: `0=a, 1=b`). -/
def ex8Formula : LTLFormula (Unit ⊕ Fin 2) :=
  let p : LTLFormula (Unit ⊕ Fin 2) := .atom (.inl ())
  let a : LTLFormula (Unit ⊕ Fin 2) := .atom (.inr 0)
  let b : LTLFormula (Unit ⊕ Fin 2) := .atom (.inr 1)
  (LTLFormula.eventually (p.imp (LTLFormula.next (a.and b)))).and
    (LTLFormula.always b.neg)

theorem sat_ex8Formula_iff (α : SystemTrace Unit (Fin 2)) :
    Sat α ex8Formula ↔ (∃ k : ℕ, Sum.inl () ∉ α k) ∧ ∀ k : ℕ, Sum.inr (1 : Fin 2) ∉ α k := by
  simp only [ex8Formula, sat_and, sat_eventually_iff, sat_imp, sat_next, sat_atom,
    sat_always_iff, sat_neg, Cslib.ωSequence.get_drop, add_zero]
  constructor
  · rintro ⟨⟨k, hk⟩, hnb⟩
    refine ⟨⟨k, fun hp => ?_⟩, hnb⟩
    have h := hk hp
    exact hnb (k + 1) (by simpa [Cslib.ωSequence.get_drop, add_comm] using h.2)
  · rintro ⟨⟨k, hnp⟩, hnb⟩
    exact ⟨⟨k, fun hp => (hnp hp).elim⟩, hnb⟩

theorem ex8_independent_a : IsIndependent ex8Formula ({(0 : Fin 2)} : Set (Fin 2)) := by
  rw [isIndependent_iff_subset]
  intro α hα
  rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff] at hα
  rcases hα with ⟨_, _, ⟨α₂, hα₂, hproj₂⟩⟩
  rw [mem_models_iff, sat_ex8Formula_iff] at hα₂ ⊢
  constructor
  · obtain ⟨k, hnp⟩ := hα₂.1
    refine ⟨k, fun hp => hnp ?_⟩
    have h := congrArg (fun t => Sum.inl () ∈ t k) hproj₂
    simp only [mem_traceProj_inl_iff] at h
    exact h.mpr hp
  · intro k hb
    have h := congrArg (fun t => Sum.inr (1 : Fin 2) ∈ t k) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    exact hα₂.2 k (by simpa [h10] using h.mpr ⟨hb, h10⟩)

/-- Example 8 (lines 881–888): `Partition` returns `{{a}, {b}}` for every sound and complete
solver and every choice function. -/
theorem ex8_partition_eq
    (solver : LTLSolver Unit (Fin 2))
    (chooseSeed : (rem : Finset (Fin 2)) → rem.Nonempty → {x : Fin 2 // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar Unit (Fin 2)) → (A : Finset (Fin 2)) →
      A.Nonempty → {z : Fin 2 // z ∈ A}) :
    (partition solver chooseSeed chooseDep ex8Formula Finset.univ).1 = {{0}, {1}} := by
  obtain ⟨hProps, _, hCover, hCanon⟩ := partition_correct solver chooseSeed chooseDep ex8Formula
  have hInd0 : IsIndependent ex8Formula (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    simpa using ex8_independent_a
  have hInd1 : IsIndependent ex8Formula (({1} : Finset (Fin 2)) : Set (Fin 2)) := by
    have hc : (({1} : Finset (Fin 2)) : Set (Fin 2)) = ({0} : Set (Fin 2))ᶜ := by
      ext s; fin_cases s <;> simp
    rw [hc]
    exact isIndependent_compl ex8_independent_a
  have hInsep0 : IsInseparable ex8Formula (({0} : Finset (Fin 2)) : Set (Fin 2)) :=
    isInseparable_of_isIndependent_of_isAtomicSubset hInd0
      (by simpa using isAtomicSubset_singleton _ 0)
  have hInsep1 : IsInseparable ex8Formula (({1} : Finset (Fin 2)) : Set (Fin 2)) :=
    isInseparable_of_isIndependent_of_isAtomicSubset hInd1
      (by simpa using isAtomicSubset_singleton _ 1)
  have h0mem := hCanon {0} ⟨0, by simp⟩ hInd0 hInsep0
  have h1mem := hCanon {1} ⟨1, by simp⟩ hInd1 hInsep1
  ext W
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hW
    obtain ⟨⟨w, hw⟩, hWind, hWinsep⟩ := hProps W hW
    have hAtom := isAtomicSubset_of_isInseparable hWinsep
    fin_cases w
    · rcases isAtomicSubset_iff.mp hAtom _ hInd0 with hsub | hdisj
      · left
        ext s
        simp only [Finset.mem_singleton]
        exact ⟨fun hs => by simpa using hsub hs, fun hs => hs ▸ hw⟩
      · exact (Set.disjoint_left.mp hdisj hw (by simp)).elim
    · rcases isAtomicSubset_iff.mp hAtom _ hInd1 with hsub | hdisj
      · right
        ext s
        simp only [Finset.mem_singleton]
        exact ⟨fun hs => by simpa using hsub hs, fun hs => hs ▸ hw⟩
      · exact (Set.disjoint_left.mp hdisj hw (by simp)).elim
  · rintro (rfl | rfl)
    · exact h0mem
    · exact h1mem

/-! ### Section 1 & Example 9 (`ex:intro`, lines 236, 891–910) -/

/-- Motivating specification from Section 1 (line 236) and Example 9 (`ex:intro`, lines 891–910):
`□((p → ○(v ∧ ¬t)) ∧ (¬p → ○(¬v ∧ t)) ∧ (v → ○(¬w ∧ z)) ∧ (¬v → ○(w ∧ ¬z)))`
over `ℰ = {p}` (`Unit`) and `𝒮 = {t, v, w, z}` (`Fin 4`: `0=t, 1=v, 2=w, 3=z`). -/
def exIntroFormula : LTLFormula (Unit ⊕ Fin 4) :=
  let p : LTLFormula (Unit ⊕ Fin 4) := .atom (.inl ())
  let t : LTLFormula (Unit ⊕ Fin 4) := .atom (.inr 0)
  let v : LTLFormula (Unit ⊕ Fin 4) := .atom (.inr 1)
  let w : LTLFormula (Unit ⊕ Fin 4) := .atom (.inr 2)
  let z : LTLFormula (Unit ⊕ Fin 4) := .atom (.inr 3)
  LTLFormula.always
    ((p.imp (LTLFormula.next (v.and t.neg))).and
      ((p.neg.imp (LTLFormula.next (v.neg.and t))).and
        ((v.imp (LTLFormula.next (w.neg.and z))).and
          (v.neg.imp (LTLFormula.next (w.and z.neg))))))

theorem sat_exIntroFormula_iff (α : SystemTrace Unit (Fin 4)) :
    Sat α exIntroFormula ↔
      ∀ k : ℕ,
        (Sum.inl () ∈ α k → Sum.inr (1 : Fin 4) ∈ α (k + 1) ∧ Sum.inr 0 ∉ α (k + 1)) ∧
        (Sum.inl () ∉ α k → Sum.inr (1 : Fin 4) ∉ α (k + 1) ∧ Sum.inr 0 ∈ α (k + 1)) ∧
        (Sum.inr (1 : Fin 4) ∈ α k → Sum.inr (2 : Fin 4) ∉ α (k + 1) ∧ Sum.inr 3 ∈ α (k + 1)) ∧
        (Sum.inr (1 : Fin 4) ∉ α k → Sum.inr (2 : Fin 4) ∈ α (k + 1) ∧ Sum.inr 3 ∉ α (k + 1)) := by
  simp only [exIntroFormula, sat_always_iff, sat_and, sat_imp, sat_next, sat_neg, sat_atom,
    Cslib.ωSequence.get_drop, add_zero, Cslib.ωSequence.drop_drop]

/-- `{t}` is independent in `exIntroFormula`. -/
theorem exIntro_independent_t : IsIndependent exIntroFormula ({(0 : Fin 4)} : Set (Fin 4)) := by
  rw [isIndependent_iff_subset]
  intro α hα
  rw [mem_traceJoin_iff, mem_traceSetProj_iff, mem_traceSetProj_iff] at hα
  rcases hα with ⟨_, ⟨α₁, hα₁, hproj₁⟩, ⟨α₂, hα₂, hproj₂⟩⟩
  rw [mem_models_iff, sat_exIntroFormula_iff] at hα₁ hα₂ ⊢
  have hp₁ : ∀ i, Sum.inl () ∈ α i ↔ Sum.inl () ∈ α₁ i := fun i => by
    have h := congrArg (fun x => Sum.inl () ∈ x i) hproj₁; simpa using h.symm
  have hp₂ : ∀ i, Sum.inl () ∈ α i ↔ Sum.inl () ∈ α₂ i := fun i => by
    have h := congrArg (fun x => Sum.inl () ∈ x i) hproj₂; simpa using h.symm
  have ht : ∀ i, Sum.inr (0 : Fin 4) ∈ α i ↔ Sum.inr (0 : Fin 4) ∈ α₁ i := fun i => by
    have h := congrArg (fun x => Sum.inr (0 : Fin 4) ∈ x i) hproj₁
    simp only [mem_traceProj_inr_iff, Set.mem_singleton_iff, and_true] at h
    exact Iff.of_eq h.symm
  have hv : ∀ i, Sum.inr (1 : Fin 4) ∈ α i ↔ Sum.inr (1 : Fin 4) ∈ α₂ i := fun i => by
    have h := congrArg (fun x => Sum.inr (1 : Fin 4) ∈ x i) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    simpa [h10] using h.symm
  have hw : ∀ i, Sum.inr (2 : Fin 4) ∈ α i ↔ Sum.inr (2 : Fin 4) ∈ α₂ i := fun i => by
    have h := congrArg (fun x => Sum.inr (2 : Fin 4) ∈ x i) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h20 : (2 : Fin 4) ≠ 0 := by decide
    simpa [h20] using h.symm
  have hz : ∀ i, Sum.inr (3 : Fin 4) ∈ α i ↔ Sum.inr (3 : Fin 4) ∈ α₂ i := fun i => by
    have h := congrArg (fun x => Sum.inr (3 : Fin 4) ∈ x i) hproj₂
    simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, Set.mem_singleton_iff] at h
    have h30 : (3 : Fin 4) ≠ 0 := by decide
    simpa [h30] using h.symm
  intro k
  refine ⟨fun hpk => ⟨(hv _).mpr ((hα₂ k).1 ((hp₂ k).mp hpk)).1,
      fun ht' => ((hα₁ k).1 ((hp₁ k).mp hpk)).2 ((ht _).mp ht')⟩,
    fun hnpk => ⟨fun hv' => ((hα₂ k).2.1 (fun h => hnpk ((hp₂ k).mpr h))).1 ((hv _).mp hv'),
      (ht _).mpr ((hα₁ k).2.1 (fun h => hnpk ((hp₁ k).mpr h))).2⟩,
    fun hvk => ⟨fun hw' => ((hα₂ k).2.2.1 ((hv k).mp hvk)).1 ((hw _).mp hw'),
      (hz _).mpr ((hα₂ k).2.2.1 ((hv k).mp hvk)).2⟩,
    fun hnvk => ⟨(hw _).mpr ((hα₂ k).2.2.2 (fun h => hnvk ((hv k).mpr h))).1,
      fun hz' => ((hα₂ k).2.2.2 (fun h => hnvk ((hv k).mpr h))).2 ((hz _).mp hz')⟩⟩

/-- Canonical model of `exIntroFormula` on `E = ∅^ω` with initial value `v₀ = b`:
at step 0: `{v}` if `b` else `∅`; at step 1: `{t, z}` if `b` else `{t, w}`; at step `k ≥ 2`:
`{t, w}`. -/
private def exIntroModel (b : Bool) : SystemTrace Unit (Fin 4) :=
  ⟨fun i =>
    match i with
    | 0 => if b then {Sum.inr (1 : Fin 4)} else ∅
    | 1 => if b then {Sum.inr (0 : Fin 4), Sum.inr 3} else {Sum.inr (0 : Fin 4), Sum.inr 2}
    | _ + 2 => {Sum.inr (0 : Fin 4), Sum.inr 2}⟩

private theorem exIntroModel_sat (b : Bool) : exIntroModel b ∈ models exIntroFormula := by
  rw [mem_models_iff, sat_exIntroFormula_iff]
  intro k
  cases b <;> cases k with
  | zero => simp [exIntroModel]
  | succ k =>
    cases k with
    | zero => simp [exIntroModel]
    | succ k => simp [exIntroModel]

/-- `{v, w, z}` is independent in `exIntroFormula` (complement of `{t}`). -/
private theorem exIntro_independent_vwz :
    IsIndependent exIntroFormula
      (({(1 : Fin 4), 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  have hc : (({(1 : Fin 4), 2, 3} : Finset (Fin 4)) : Set (Fin 4)) = ({0} : Set (Fin 4))ᶜ := by
    ext s; fin_cases s <;> simp
  rw [hc]
  exact isIndependent_compl exIntro_independent_t

/-- `{v, w, z}` is inseparable (minimal independent) in `exIntroFormula`. -/
theorem exIntro_inseparable_vwz :
    IsInseparable exIntroFormula (({(1 : Fin 4), 2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
  rw [isInseparable_iff_no_proper_independent exIntro_independent_vwz]
  intro U hUss hUne hUind
  -- Any independent set U separating two of {1, 2, 3} allows mixing exIntroModel true and false.
  have hNoSplit : ∀ {x y : Fin 4}, x ∈ ({1, 2, 3} : Set (Fin 4)) → y ∈ ({1, 2, 3} : Set (Fin 4)) →
      x ∈ U → y ∉ U → False := by
    intro x y hx hy hxU hyNotU
    -- Build α agreeing with exIntroModel true on U and exIntroModel false on Uᶜ.
    let α : SystemTrace Unit (Fin 4) :=
      ⟨fun i => {v | match v with
        | .inl _ => False
        | .inr s => (s ∈ U ∧ Sum.inr s ∈ exIntroModel true i) ∨
                    (s ∉ U ∧ Sum.inr s ∈ exIntroModel false i)}⟩
    have hαU : traceProj U α = traceProj U (exIntroModel true) := by
      apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl _ =>
        cases i with
        | zero => simp [α, exIntroModel]
        | succ i => cases i <;> simp [α, exIntroModel]
      | inr s =>
        simp only [mem_traceProj_inr_iff, α]
        by_cases hs : s ∈ U <;> simp [hs]
    have hαUc : traceProj Uᶜ α = traceProj Uᶜ (exIntroModel false) := by
      apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl _ =>
        cases i with
        | zero => simp [α, exIntroModel]
        | succ i => cases i <;> simp [α, exIntroModel]
      | inr s =>
        simp only [mem_traceProj_inr_iff, Set.mem_compl_iff, α]
        by_cases hs : s ∈ U <;> simp [hs]
    have hαMod : α ∈ models exIntroFormula := by
      rw [← isIndependent_iff.mp hUind, mem_traceJoin_iff, mem_traceSetProj_iff,
        mem_traceSetProj_iff]
      refine ⟨by rw [Set.union_compl_self]; exact isTraceOver_univ α,
        ⟨exIntroModel true, exIntroModel_sat true, hαU.symm⟩,
        ⟨exIntroModel false, exIntroModel_sat false, hαUc.symm⟩⟩
    rw [mem_models_iff, sat_exIntroFormula_iff] at hαMod
    have hstep0 := hαMod 0
    -- Inspect values of v₀, w₁, z₁ in α:
    have hv0 : Sum.inr (1 : Fin 4) ∈ α 0 ↔ (1 : Fin 4) ∈ U := by
      simp [α, exIntroModel]
    have hw1 : Sum.inr (2 : Fin 4) ∈ α 1 ↔ (2 : Fin 4) ∉ U := by
      simp [α, exIntroModel]
    have hz1 : Sum.inr (3 : Fin 4) ∈ α 1 ↔ (3 : Fin 4) ∈ U := by
      simp [α, exIntroModel]
    have h12 : (1 : Fin 4) ∈ U ↔ (2 : Fin 4) ∈ U := by
      by_cases h1 : (1 : Fin 4) ∈ U
      · have hnotw := (hstep0.2.2.1 (hv0.mpr h1)).1
        have h2 : (2 : Fin 4) ∈ U := by
          by_contra h2n; exact hnotw (hw1.mpr h2n)
        tauto
      · have hw' := (hstep0.2.2.2 (fun h => h1 (hv0.mp h))).1
        have h2n : (2 : Fin 4) ∉ U := hw1.mp hw'
        tauto
    have h13 : (1 : Fin 4) ∈ U ↔ (3 : Fin 4) ∈ U := by
      by_cases h1 : (1 : Fin 4) ∈ U
      · have hz' := (hstep0.2.2.1 (hv0.mpr h1)).2
        have h3 : (3 : Fin 4) ∈ U := hz1.mp hz'
        tauto
      · have hnotz := (hstep0.2.2.2 (fun h => h1 (hv0.mp h))).2
        have h3n : (3 : Fin 4) ∉ U := fun h3 => hnotz (hz1.mpr h3)
        tauto
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> tauto
  obtain ⟨x, hxU⟩ := hUne
  have hxVWZ : x ∈ ({(1 : Fin 4), 2, 3} : Set (Fin 4)) := by
    have h := hUss.subset hxU
    simpa using h
  have hnotAll : ∃ y ∈ ({(1 : Fin 4), 2, 3} : Set (Fin 4)), y ∉ U := by
    by_contra hall
    push Not at hall
    apply hUss.not_subset
    intro s hs
    exact hall s (by simpa using hs)
  obtain ⟨y, hyVWZ, hyNotU⟩ := hnotAll
  exact hNoSplit hxVWZ hyVWZ hxU hyNotU

/-- Example 9 (`ex:intro`, lines 236 & 891–910): `Partition` produces the exact canonical minimal
independent partition `{{t}, {v, w, z}}` for every sound and complete LTL solver and every choice
function (fixing the incompleteness of Iannopollo's `DC` algorithm). -/
theorem exIntro_partition_eq
    (solver : LTLSolver Unit (Fin 4))
    (chooseSeed : (rem : Finset (Fin 4)) → rem.Nonempty → {x : Fin 4 // x ∈ rem})
    (chooseDep : LTLFormula (ExtVar Unit (Fin 4)) → (A : Finset (Fin 4)) →
      A.Nonempty → {z : Fin 4 // z ∈ A}) :
    (partition solver chooseSeed chooseDep exIntroFormula Finset.univ).1 =
      {{0}, {1, 2, 3}} := by
  obtain ⟨hProps, _, _, hCanon⟩ := partition_correct solver chooseSeed chooseDep exIntroFormula
  have hIndT : IsIndependent exIntroFormula (({0} : Finset (Fin 4)) : Set (Fin 4)) := by
    simpa using exIntro_independent_t
  have hInsepT : IsInseparable exIntroFormula (({0} : Finset (Fin 4)) : Set (Fin 4)) :=
    isInseparable_of_isIndependent_of_isAtomicSubset hIndT
      (by simpa using isAtomicSubset_singleton _ 0)
  have hTmem := hCanon {0} ⟨0, by simp⟩ hIndT hInsepT
  have hVWZmem := hCanon {1, 2, 3} ⟨1, by simp⟩ exIntro_independent_vwz exIntro_inseparable_vwz
  ext W
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hW
    obtain ⟨⟨w, hw⟩, hWind, hWinsep⟩ := hProps W hW
    have hAtom := isAtomicSubset_of_isInseparable hWinsep
    have hAtomVWZ := isAtomicSubset_of_isInseparable exIntro_inseparable_vwz
    have hEqVWZ : ∀ (w : Fin 4), w ∈ ({1, 2, 3} : Finset (Fin 4)) → w ∈ W →
        W = {1, 2, 3} := by
      intro w hwVWZ hwW
      have h1 : (W : Set (Fin 4)) ⊆ ({1, 2, 3} : Finset (Fin 4)) := by
        rcases isAtomicSubset_iff.mp hAtom _ exIntro_independent_vwz with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hwW hwVWZ).elim
      have h2 : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊆ (W : Set (Fin 4)) := by
        rcases isAtomicSubset_iff.mp hAtomVWZ _ hWind with hsub | hdisj
        · exact hsub
        · exact (Set.disjoint_left.mp hdisj hwVWZ hwW).elim
      exact Finset.coe_injective (Set.Subset.antisymm h1 h2)
    fin_cases w
    · rcases isAtomicSubset_iff.mp hAtom _ hIndT with hsub | hdisj
      · left
        ext s; simp only [Finset.mem_singleton]
        exact ⟨fun hs => by simpa using hsub hs, fun hs => hs ▸ hw⟩
      · exact (Set.disjoint_left.mp hdisj hw (by simp)).elim
    · exact Or.inr (hEqVWZ 1 (by simp) hw)
    · exact Or.inr (hEqVWZ 2 (by simp) hw)
    · exact Or.inr (hEqVWZ 3 (by simp) hw)
  · rintro (rfl | rfl)
    · exact hTmem
    · exact hVWZmem

/-! ### Joint non-vacuity and sharpness witnesses for main theorems -/

/-- Joint non-vacuity witness for Theorem 1 (`lookForDependentVariables_correct`):
all preconditions are jointly satisfied on `exIntroFormula` with `W = {w}` (`{2}`),
`Y = {t, v, z}` (`{0, 1, 3}`), `U = ∅`, and the classical solver, and `Look_for_dependent_variables`
returns `{v, w, z}` (`{1, 2, 3}`). -/
theorem theorem1_nonvacuity_witness :
    let W : Finset (Fin 4) := {2}
    let Y : Finset (Fin 4) := {0, 1, 3}
    let Φ := diffFormula exIntroFormula W Y
    ∃ (μ : ExtTrace Unit (Fin 4)),
      Disjoint W Y ∧
      IsIndependent exIntroFormula (((W : Set (Fin 4)) ∪ (Y : Set (Fin 4)))ᶜ) ∧
      IsInseparable exIntroFormula (W : Set (Fin 4)) ∧
      Sat μ Φ ∧
      (∀ (chooseDep : LTLFormula (ExtVar Unit (Fin 4)) →
          (A : Finset (Fin 4)) → A.Nonempty → {z : Fin 4 // z ∈ A}),
        (lookForDependentVariables classicalLTLSolver chooseDep exIntroFormula Φ
          (diffVars Y μ) W Y).1 = {1, 2, 3}) := by
  let W : Finset (Fin 4) := {2}
  let Y : Finset (Fin 4) := {0, 1, 3}
  have hdisj : Disjoint W Y := by decide
  have hcover : ((W : Set (Fin 4)) ∪ (Y : Set (Fin 4)))ᶜ = ∅ := by
    ext s; fin_cases s <;> simp [W, Y]
  have hUind : IsIndependent exIntroFormula (((W : Set (Fin 4)) ∪ (Y : Set (Fin 4)))ᶜ) := by
    rw [hcover]; exact isIndependent_empty _
  have hInsepW : IsInseparable exIntroFormula (W : Set (Fin 4)) := by
    rw [isInseparable_iff]
    intro U hUss ⟨u, hu⟩
    have hu2 : u = 2 := by simpa [W] using hUss.subset hu
    subst hu2
    exact absurd (Set.singleton_subset_iff.mpr hu) (by simpa [W] using hUss.not_subset)
  -- Witness μ combining exIntroModel true (on W' and Y) with exIntroModel false (on W and Y').
  let μ : ExtTrace Unit (Fin 4) :=
    ⟨fun i => {v | match v with
      | .env _ => False
      | .sys s => if s = 2 then Sum.inr s ∈ exIntroModel false i
                  else Sum.inr s ∈ exIntroModel true i
      | .primed s => if s = 2 then Sum.inr s ∈ exIntroModel true i
                     else Sum.inr s ∈ exIntroModel false i}⟩
  have hunpW : unprimeTrace (W : Set (Fin 4)) μ = exIntroModel true := by
    apply Cslib.ωSequence.ext; intro i; ext v
    cases v with
    | inl _ =>
      cases i with
      | zero => simp [μ, exIntroModel]
      | succ i => cases i <;> simp [μ, exIntroModel]
    | inr s =>
      by_cases hs : s = 2
      · subst hs
        rw [mem_unprimeTrace_inr_of_mem (by simp [W])]
        simp [μ]
      · rw [mem_unprimeTrace_inr_of_not_mem (by simp [W, hs])]
        simp [μ, hs]
  have hunpY : unprimeTrace (Y : Set (Fin 4)) μ = exIntroModel false := by
    apply Cslib.ωSequence.ext; intro i; ext v
    cases v with
    | inl _ =>
      cases i with
      | zero => simp [μ, exIntroModel]
      | succ i => cases i <;> simp [μ, exIntroModel]
    | inr s =>
      by_cases hs : s = 2
      · subst hs
        rw [mem_unprimeTrace_inr_of_not_mem (by simp [Y])]
        simp [μ]
      · have hsY : s ∈ (Y : Set (Fin 4)) := by fin_cases s <;> simp [Y] at hs ⊢
        rw [mem_unprimeTrace_inr_of_mem hsY]
        simp [μ, hs]
  have hμSat : Sat μ (diffFormula exIntroFormula W Y) := by
    rw [sat_diffFormula_iff, sat_and, sat_projFormula_iff, sat_projFormula_iff, sat_neg,
      sat_embedFormula_iff, hunpW, hunpY]
    refine ⟨⟨mem_models_iff.mp (exIntroModel_sat true),
      mem_models_iff.mp (exIntroModel_sat false)⟩, ?_⟩
    rw [sat_exIntroFormula_iff]
    intro h
    have hv0 : Sum.inr (1 : Fin 4) ∈ restrictUnprimed μ 0 := by simp [μ, exIntroModel]
    have hw1 : Sum.inr (2 : Fin 4) ∈ restrictUnprimed μ 1 := by simp [μ, exIntroModel]
    exact ((h 0).2.2.1 hv0).1 hw1
  refine ⟨μ, hdisj, hUind, hInsepW, hμSat, ?_⟩
  intro chooseDep
  have hspec := lookForDependentVariables_spec classicalLTLSolver chooseDep exIntroFormula Y.card
    (diffFormula exIntroFormula W Y) (diffVars Y μ) W Y μ rfl hdisj hUind
    (isAtomicSubset_of_isInseparable hInsepW) rfl hμSat rfl
  set Wout := (lookForDependentVariables classicalLTLSolver chooseDep exIntroFormula
    (diffFormula exIntroFormula W Y) (diffVars Y μ) W Y).1
  have h2mem : (2 : Fin 4) ∈ Wout := hspec.1 (by simp [W])
  have hIndOut : IsIndependent exIntroFormula (Wout : Set (Fin 4)) := hspec.2.2.1
  have hAtomOut : IsAtomicSubset exIntroFormula (Wout : Set (Fin 4)) :=
    isAtomicSubset_of_isInseparable hspec.2.2.2.1
  have hAtomVWZ := isAtomicSubset_of_isInseparable exIntro_inseparable_vwz
  have h1 : (Wout : Set (Fin 4)) ⊆ ({1, 2, 3} : Finset (Fin 4)) := by
    rcases isAtomicSubset_iff.mp hAtomOut _ exIntro_independent_vwz with hsub | hdisj'
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj' h2mem (by simp)).elim
  have h2 : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊆ (Wout : Set (Fin 4)) := by
    rcases isAtomicSubset_iff.mp hAtomVWZ _ hIndOut with hsub | hdisj'
    · exact hsub
    · exact (Set.disjoint_left.mp hdisj' (by simp) h2mem).elim
  exact Finset.coe_injective (Set.Subset.antisymm h1 h2)

/-- Joint non-vacuity witness for Lemma 8 (`isCertifiedDependent_of_unsat_eq`) on `ex2Formula`
with `W = {a}`, independent `U = {c}`, `Y = {b}`, and `z = b`. -/
theorem lemma8_nonvacuity_witness :
    let W : Set (Fin 3) := {0}
    let U : Set (Fin 3) := {2}
    let Y : Set (Fin 3) := {1}
    Disjoint W U ∧ Disjoint W Y ∧ Disjoint U Y ∧
    W ∪ U ∪ Y = Set.univ ∧
    IsIndependent ex2Formula U ∧
    (1 : Fin 3) ∈ Y ∧
    (∃ β : ExtTrace Unit (Fin 3),
      Sat β (((projFormula W ex2Formula).and (projFormula Y ex2Formula)).and
        (embedFormula ex2Formula).neg)) ∧
    (∀ α : ExtTrace Unit (Fin 3),
      (∀ i : ℕ, ExtVar.sys (1 : Fin 3) ∈ α i ↔ ExtVar.primed (1 : Fin 3) ∈ α i) →
      Sat α ((projFormula W ex2Formula).and (projFormula Y ex2Formula)) →
      Sat (restrictUnprimed α) ex2Formula) ∧
    IsCertifiedDependent ex2Formula W 1 := by
  let W : Set (Fin 3) := {0}
  let U : Set (Fin 3) := {2}
  let Y : Set (Fin 3) := {1}
  have hWU : Disjoint W U := by
    rw [Set.disjoint_left]; intro s h1 h2; simp [W, U] at h1 h2; omega
  have hWY : Disjoint W Y := by
    rw [Set.disjoint_left]; intro s h1 h2; simp [W, Y] at h1 h2; omega
  have hUY : Disjoint U Y := by
    rw [Set.disjoint_left]; intro s h1 h2; simp [U, Y] at h1 h2; omega
  have hcov : W ∪ U ∪ Y = Set.univ := by
    ext s; fin_cases s <;> simp [W, U, Y]
  have hi1 : ∃ β : ExtTrace Unit (Fin 3),
      Sat β (((projFormula W ex2Formula).and (projFormula Y ex2Formula)).and
        (embedFormula ex2Formula).neg) := by
    let β : ExtTrace Unit (Fin 3) :=
      Cslib.ωSequence.const {ExtVar.env (), ExtVar.sys (2 : Fin 3),
        ExtVar.primed (0 : Fin 3), ExtVar.primed (1 : Fin 3)}
    refine ⟨β, ?_⟩
    rw [sat_and, sat_and, sat_projFormula_iff, sat_projFormula_iff, sat_neg, sat_embedFormula_iff,
      sat_ex2Formula_iff, sat_ex2Formula_iff, sat_ex2Formula_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro k
      have h0 : Sum.inr (0 : Fin 3) ∈ unprimeTrace W β k := by
        rw [mem_unprimeTrace_inr_of_mem (by simp [W])]; simp [β]
      have h2 : Sum.inr (2 : Fin 3) ∈ unprimeTrace W β k := by
        rw [mem_unprimeTrace_inr_of_not_mem (by simp [W])]; simp [β]
      exact ⟨fun _ => Or.inl h0, fun hnp => (hnp (by simp [β])).elim, h2⟩
    · intro k
      have h1 : Sum.inr (1 : Fin 3) ∈ unprimeTrace Y β k := by
        rw [mem_unprimeTrace_inr_of_mem (by simp [Y])]; simp [β]
      have h2 : Sum.inr (2 : Fin 3) ∈ unprimeTrace Y β k := by
        rw [mem_unprimeTrace_inr_of_not_mem (by simp [Y])]; simp [β]
      exact ⟨fun _ => Or.inr h1, fun hnp => (hnp (by simp [β])).elim, h2⟩
    · intro hall
      have h0 := (hall 0).1 (by simp [β])
      simp [β] at h0
  have hi2 : ∀ α : ExtTrace Unit (Fin 3),
      (∀ i : ℕ, ExtVar.sys (1 : Fin 3) ∈ α i ↔ ExtVar.primed (1 : Fin 3) ∈ α i) →
      Sat α ((projFormula W ex2Formula).and (projFormula Y ex2Formula)) →
      Sat (restrictUnprimed α) ex2Formula := by
    intro α hbEq hα
    rw [sat_and, sat_projFormula_iff, sat_projFormula_iff] at hα
    have heq : unprimeTrace Y α = restrictUnprimed α := by
      apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl e => simp
      | inr s =>
        by_cases hs : s ∈ Y
        · have hs1 : s = 1 := by simpa [Y] using hs
          subst hs1
          rw [mem_unprimeTrace_inr_of_mem hs, mem_restrictUnprimed_inr_iff]
          exact (hbEq i).symm
        · rw [mem_unprimeTrace_inr_of_not_mem hs, mem_restrictUnprimed_inr_iff]
    rw [← heq]
    exact hα.2
  have hcert : IsCertifiedDependent ex2Formula W 1 :=
    isCertifiedDependent_of_unsat_eq ex2Formula hWU hWY hUY hcov ex2_independent_c rfl hi1 hi2
  exact ⟨hWU, hWY, hUY, hcov, ex2_independent_c, rfl, hi1, hi2, hcert⟩

/-- Joint non-vacuity witness for the sharp repair of Lemma 9(ii)
(`isCertifiedDependent_of_and_alwaysLiterals_of_independent`) on `ex2Formula` with `W = {a}`,
`z = b`, and independent literal `□c`. -/
theorem lemma9_repair_nonvacuity_witness :
    let W : Set (Fin 3) := {0}
    let lits : List (SysLiteral (Fin 3)) := [⟨2, true⟩]
    (∀ ℓ ∈ lits, ℓ.var ∉ W ∧ ℓ.var ≠ 1) ∧
    IsIndependent ex2Formula (literalVars lits) ∧
    IsCertifiedDependent (ex2Formula.and (alwaysLiterals lits)) W 1 ∧
    IsCertifiedDependent ex2Formula W 1 := by
  let W : Set (Fin 3) := {0}
  let lits : List (SysLiteral (Fin 3)) := [⟨2, true⟩]
  have hdisj : ∀ ℓ ∈ lits, ℓ.var ∉ W ∧ ℓ.var ≠ 1 := by
    intro ℓ hℓ
    simp only [lits, List.mem_singleton] at hℓ
    subst hℓ
    simp [W]
  have hvars : literalVars lits = ({(2 : Fin 3)} : Set (Fin 3)) := by
    ext s
    rw [mem_literalVars_iff]
    simp [lits, eq_comm]
  have hIndR : IsIndependent ex2Formula (literalVars lits) := by
    rw [hvars]; exact ex2_independent_c
  have hCertOrig : IsCertifiedDependent ex2Formula W 1 := lemma8_nonvacuity_witness.2.2.2.2.2.2.2.2
  have hModsEq : models (ex2Formula.and (alwaysLiterals lits)) = models ex2Formula := by
    ext α
    rw [mem_models_iff, mem_models_iff, sat_and, sat_ex2Formula_iff, sat_alwaysLiterals_iff]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      intro k ℓ hℓ
      simp only [lits, List.mem_singleton] at hℓ
      subst hℓ
      simpa using (h k).2.2
  have hCertAnd : IsCertifiedDependent (ex2Formula.and (alwaysLiterals lits)) W 1 := by
    rw [isCertifiedDependent_iff, hModsEq]
    exact isCertifiedDependent_iff.mp hCertOrig
  exact ⟨hdisj, hIndR, hCertAnd,
    isCertifiedDependent_of_and_alwaysLiterals_of_independent ex2Formula lits hdisj hIndR hCertAnd⟩

/-- Witness showing that the intermediate proof claim (Eq. `eq:porfin`, `main.tex:959-960`) in the
paper's proof of Theorem 1 can fail while Theorem 1 itself remains valid: on
`trivialIICounterexampleFormula = □((p ∨ ¬p) ∧ (c → (a ↔ b)))`, locking `c ↔ c'` keeps
`diffFormula φ {a} {b, c}` satisfiable while adding `b ↔ b'` makes it unsatisfiable, so the while
loop can exit with `z = b` even though `¬ IsCertifiedDependent φ {a} b`; yet `Partition` still
returns the exact minimal independent set `{a, b, c}`. -/
theorem whileLoop_exit_not_certified_witness :
    let W : Finset (Fin 3) := {0}
    let Y : Finset (Fin 3) := {1, 2}
    let R' : Finset (Fin 3) := {2}
    (∃ ν : ExtTrace Unit (Fin 3),
      Sat ν (diffFormula trivialIICounterexampleFormula W Y) ∧
      ∀ v ∈ R', Sat ν (eqPrimed v)) ∧
    (∀ α : ExtTrace Unit (Fin 3),
      Sat α (diffFormula trivialIICounterexampleFormula W Y) →
      (∀ v ∈ R', Sat α (eqPrimed v)) →
      ¬ Sat α (eqPrimed (1 : Fin 3))) ∧
    ¬ IsCertifiedDependent trivialIICounterexampleFormula (W : Set (Fin 3)) 1 := by
  let W : Finset (Fin 3) := {0}
  let Y : Finset (Fin 3) := {1, 2}
  let R' : Finset (Fin 3) := {2}
  refine ⟨?_, ?_, ?_⟩
  · -- ν = {a, c, b', c'}^ω: unprimed has a=1, b=0, c=1 (¬φ); φ'_{a} has a'=0, b=0, c=1 (sat);
    -- φ'_{b,c} has a=1, b'=1, c'=1 (sat); c = c' = 1 (satisfies eqPrimed c).
    let ν : ExtTrace Unit (Fin 3) :=
      Cslib.ωSequence.const {ExtVar.sys (0 : Fin 3), ExtVar.sys 2,
        ExtVar.primed (1 : Fin 3), ExtVar.primed 2}
    refine ⟨ν, ?_, ?_⟩
    · rw [sat_diffFormula_iff, sat_and, sat_projFormula_iff, sat_projFormula_iff, sat_neg,
        sat_embedFormula_iff, sat_trivialIICounterexampleFormula_iff,
        sat_trivialIICounterexampleFormula_iff, sat_trivialIICounterexampleFormula_iff]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro k _
        rw [mem_unprimeTrace_inr_of_mem (by simp),
          mem_unprimeTrace_inr_of_not_mem (by simp)]
        simp [ν]
      · intro k _
        rw [mem_unprimeTrace_inr_of_not_mem (by simp),
          mem_unprimeTrace_inr_of_mem (by simp)]
        simp [ν]
      · intro h
        have h0 := h 0 (by simp [ν])
        simp [ν] at h0
    · intro v hv
      simp only [Finset.mem_singleton] at hv
      subst hv
      rw [sat_eqPrimed_iff]
      intro i; simp [ν]
  · intro α hDiff hLocks hbEq
    rw [sat_diffFormula_iff, sat_and, sat_projFormula_iff, sat_projFormula_iff, sat_neg,
      sat_embedFormula_iff] at hDiff
    have hcEq := sat_eqPrimed_iff.mp (hLocks 2 (by simp))
    have hbEq' := sat_eqPrimed_iff.mp hbEq
    have heq : unprimeTrace (Y : Set (Fin 3)) α = restrictUnprimed α := by
      apply Cslib.ωSequence.ext; intro i; ext v
      cases v with
      | inl e => simp
      | inr s =>
        fin_cases s
        · rw [mem_unprimeTrace_inr_of_not_mem (by simp [Y]), mem_restrictUnprimed_inr_iff]
        · rw [mem_unprimeTrace_inr_of_mem (by simp [Y]), mem_restrictUnprimed_inr_iff]
          exact (hbEq' i).symm
        · rw [mem_unprimeTrace_inr_of_mem (by simp [Y]), mem_restrictUnprimed_inr_iff]
          exact (hcEq i).symm
    exact hDiff.2 (heq ▸ hDiff.1.2)
  · simpa [W] using not_isCertifiedDependent_trivialIICounterexample

end Papers.arxiv_2307_00540
