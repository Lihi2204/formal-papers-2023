module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diptarka Chakraborty, Sourav Chakraborty,
   Gunjan Kumar, Kuldeep S. Meel, "Approximate Model Counting: Is SAT Oracle More Powerful than
   NP Oracle?", arXiv:2306.10281, https://arxiv.org/abs/2306.10281, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2023.129. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10281.SemiObliviousRealization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Simulation Policy and Pointwise Joint Distribution for Lemma 3.2

Constructs under standard Lean axioms `simPolicy`, `simJointPrefix`, and `detJointPrefix` for
Lemma 3.2 of *Approximate Model Counting: Is SAT Oracle More Powerful than
NP Oracle?* (`arXiv:2306.10281v1`), and proves `detJointPrefix_apply_pointwise`.

## Main declarations

- `Papers.arxiv_2306_10281.simState`, `Papers.arxiv_2306_10281.simPolicy`,
  `Papers.arxiv_2306_10281.simState_valid_invariant`: trace reconstruction and simulation policy.
- `Papers.arxiv_2306_10281.simJointPrefix`, `Papers.arxiv_2306_10281.detJointPrefix`,
  `Papers.arxiv_2306_10281.detJointPrefix_apply_pointwise`: joint trace distributions.

## Source correspondence

Formalizes Section 3.1 (`core-adaptive.tex:104-121`) of *Approximate Model
Counting: Is SAT Oracle More Powerful than NP Oracle?* (`arXiv:2306.10281v1`).

## Formalization Notes

None.
-/

public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2306_10281

/-! ### Smallest-Permutation Element and Simulation State -/

section SimConstruction

/-- Unique element of `takeSmallestPerm π F 1` when `1 ≤ F.card`. -/
noncomputable def takeSmallestPermElem {n : ℕ} (π : Equiv.Perm (Fin n → Bool))
    (F : Finset (Fin n → Bool)) (hF : 1 ≤ F.card) : Fin n → Bool :=
  Classical.choose (Finset.card_eq_one.mp (card_takeSmallestPerm π F hF))

private lemma takeSmallestPermElem_eq_singleton {n : ℕ} (π : Equiv.Perm (Fin n → Bool))
    (F : Finset (Fin n → Bool)) (hF : 1 ≤ F.card) :
    takeSmallestPerm π F 1 = {takeSmallestPermElem π F hF} :=
  Classical.choose_spec (Finset.card_eq_one.mp (card_takeSmallestPerm π F hF))

/-- Membership of `takeSmallestPermElem π F hF` in `F`. -/
lemma takeSmallestPermElem_mem {n : ℕ} (π : Equiv.Perm (Fin n → Bool))
    (F : Finset (Fin n → Bool)) (hF : 1 ≤ F.card) : takeSmallestPermElem π F hF ∈ F :=
  takeSmallestPerm_subset π F 1
    ((takeSmallestPermElem_eq_singleton π F hF).symm ▸ Finset.mem_singleton_self _)

private lemma takeSmallestPermElem_conj {n : ℕ} (σ π : Equiv.Perm (Fin n → Bool))
    {F : Finset (Fin n → Bool)} (hF : 1 ≤ F.card) (hFσ : 1 ≤ (permuteSet σ F).card) :
    takeSmallestPermElem (σ.symm.trans π) (permuteSet σ F) hFσ =
      σ (takeSmallestPermElem π F hF) := by
  have hsing : ({takeSmallestPermElem (σ.symm.trans π) (permuteSet σ F) hFσ} :
      Finset (Fin n → Bool)) = {σ (takeSmallestPermElem π F hF)} := by
    rw [← takeSmallestPermElem_eq_singleton _ _ hFσ, takeSmallestPerm_conj,
      takeSmallestPermElem_eq_singleton π F hF]
    ext z; simp [mem_permuteSet_iff, Equiv.symm_apply_eq]
  exact Finset.singleton_injective hsing

/-- Sampling a uniformly random permutation makes `takeSmallestPermElem π F hF` uniform on `F`. -/
lemma takeSmallestPermElem_mem_iff_map_uniform {n : ℕ}
    (F : Finset (Fin n → Bool)) (hF : 1 ≤ F.card) :
    (unifFintypePMF (Equiv.Perm (Fin n → Bool))).map (fun π ↦ takeSmallestPermElem π F hF) =
      uniformFinsetPMF F (Finset.card_pos.mp hF) := by
  classical
  refine pmf_eq_uniformFinsetPMF_of_const _ F (Finset.card_pos.mp hF) ?_ ?_
  · intro x hx; rw [PMF.map_apply]
    exact tsum_eq_zero_iff.mpr fun π ↦ ite_eq_right fun hEq ↦ by
      subst hEq; exact hx (takeSmallestPermElem_mem π F hF)
  · intro x₁ hx₁ x₂ hx₂; let σ : Equiv.Perm (Fin n → Bool) := Equiv.swap x₁ x₂
    have hFσ : permuteSet σ F = F := permuteSet_swap_eq (iff_of_true hx₁ hx₂)
    let ePerm : Equiv.Perm (Fin n → Bool) ≃ Equiv.Perm (Fin n → Bool) :=
      ⟨fun π ↦ σ.symm.trans π, fun π ↦ σ.trans π, fun π ↦ by ext x; simp, fun π ↦ by ext x; simp⟩
    refine unifFintypePMF_map_const _ ePerm fun π ↦ ?_; dsimp only [ePerm, Equiv.coe_fn_mk]
    have hF' : 1 ≤ (permuteSet σ F).card := by rw [hFσ]; exact hF
    have hEq : ∀ (G : Finset (Fin n → Bool)) (_ : G = F) (hG' : 1 ≤ G.card),
        takeSmallestPermElem (σ.symm.trans π) G hG' =
          takeSmallestPermElem (σ.symm.trans π) F hF := by rintro G rfl _; rfl
    rw [← hEq (permuteSet σ F) hFσ hF', takeSmallestPermElem_conj σ π hF hF']
    exact ⟨fun h ↦ by rw [h, Equiv.swap_apply_left],
      fun h ↦ σ.injective (by rw [h, Equiv.swap_apply_left])⟩

/-- Inversion of `stepConfigOfSample A s a = .bot`. -/
lemma stepConfigOfSample_eq_bot {n i : ℕ} {A : Fin i → Finset (Fin n → Bool)}
    {s : Fin i → Option (Fin n → Bool)} {a : Option (Fin n → Bool)}
    (h : stepConfigOfSample A s a = .bot) : a = none := by
  cases a with
  | none => rfl
  | some x =>
    by_cases hx : x ∈ seenSet s
    · obtain ⟨_, _, _, hsc⟩ := stepConfigOfSample_some_of_mem A s hx; rw [hsc] at h; cases h
    · rw [stepConfigOfSample_some_of_notMem A s hx] at h; cases h

/-- Inversion of `stepConfigOfSample A s a = .seen j`. -/
lemma stepConfigOfSample_eq_seen {n i : ℕ} {A : Fin i → Finset (Fin n → Bool)}
    {s : Fin i → Option (Fin n → Bool)} {a : Option (Fin n → Bool)} {j : Fin i}
    (h : stepConfigOfSample A s a = .seen j) :
    ∃ x, a = some x ∧ s j = some x ∧ ∀ r : Fin i, r < j → s r ≠ some x := by
  cases a with
  | none => rw [stepConfigOfSample_none] at h; cases h
  | some x =>
    by_cases hx : x ∈ seenSet s
    · obtain ⟨j₀, hj₀, hj₀_min, hsc⟩ := stepConfigOfSample_some_of_mem A s hx
      rw [hsc, StepConfig.seen.injEq] at h; subst h; exact ⟨x, rfl, hj₀, hj₀_min⟩
    · rw [stepConfigOfSample_some_of_notMem A s hx] at h; cases h

/-- Inversion of `stepConfigOfSample A s a = .unseenAtom b`. -/
lemma stepConfigOfSample_eq_unseenAtom {n i : ℕ} {A : Fin i → Finset (Fin n → Bool)}
    {s : Fin i → Option (Fin n → Bool)} {a : Option (Fin n → Bool)} {b : Fin i → Bool}
    (h : stepConfigOfSample A s a = .unseenAtom b) :
    ∃ x, a = some x ∧ x ∉ seenSet s ∧ ∀ r : Fin i, decide (x ∈ A r) = b r := by
  cases a with
  | none => rw [stepConfigOfSample_none] at h; cases h
  | some x =>
    by_cases hx : x ∈ seenSet s
    · obtain ⟨_, _, _, hsc⟩ := stepConfigOfSample_some_of_mem A s hx; rw [hsc] at h; cases h
    · rw [stepConfigOfSample_some_of_notMem A s hx, StepConfig.unseenAtom.injEq] at h
      exact ⟨x, rfl, hx, fun r ↦ congr_fun h r⟩

/-- Reconstructs the simulated trace of `D₀` up to step `i` from configuration history `c` and
step permutations `simPerm`, returning a validity flag `true` on consistent configurations. -/
noncomputable def simState {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) :
    (i : ℕ) → (hi : i ≤ q) → ((t : Fin i) → StepConfig t.val) → StepTrace n i × Bool
  | 0, _, _ => ((Fin.elim0, Fin.elim0), true)
  | i + 1, hi, c =>
    let prev := simState D₀ simPerm i (Nat.le_of_succ_le hi) fun t ↦ c t.castSucc
    let tr₀ := prev.1
    if _hvalid : prev.2 = true then
      let Q_sim := sol (D₀.query ⟨i, hi⟩ tr₀.2)
      match c (Fin.last i) with
      | .bot => ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), true)
      | .seen j =>
        let _ : DecidablePred fun r : Fin i ↦ tr₀.2 r = tr₀.2 j := Classical.decPred _
        if _h : ∃ x : Fin n → Bool,
            tr₀.2 j = some x ∧ x ∈ Q_sim ∧ ∀ r : Fin i, r < j → tr₀.2 r ≠ some x then
          ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 (tr₀.2 j)), true)
        else ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), false)
      | .unseenAtom b₀ =>
        let F := Q_sim ∩ (atom tr₀.1 b₀ \ seenSet tr₀.2)
        if hF : 1 ≤ F.card then
          ((Fin.snoc tr₀.1 Q_sim,
            Fin.snoc tr₀.2 (some (takeSmallestPermElem (simPerm ⟨i, hi⟩) F hF))), true)
        else ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), false)
    else ((Fin.snoc tr₀.1 ∅, Fin.snoc tr₀.2 none), false)

/-- Base case of `simState` at step `0`. -/
@[simp]
lemma simState_zero {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (h0 : 0 ≤ q)
    (c : (t : Fin 0) → StepConfig t.val) :
    simState D₀ simPerm 0 h0 c = ((Fin.elim0, Fin.elim0), true) := by rfl

/-- Step unfolding of `simState` when the prefix state is valid. -/
lemma simState_succ_of_valid {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) {i : ℕ} (hi : i + 1 ≤ q)
    (c : (t : Fin (i + 1)) → StepConfig t.val)
    (hv : (simState D₀ simPerm i (Nat.le_of_succ_le hi) fun t ↦ c t.castSucc).2 = true) :
    simState D₀ simPerm (i + 1) hi c =
      let tr₀ := (simState D₀ simPerm i (Nat.le_of_succ_le hi) fun t ↦ c t.castSucc).1
      let Q_sim := sol (D₀.query ⟨i, hi⟩ tr₀.2)
      match c (Fin.last i) with
      | .bot => ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), true)
      | .seen j =>
        let _ : DecidablePred fun r : Fin i ↦ tr₀.2 r = tr₀.2 j := Classical.decPred _
        if _h : ∃ x : Fin n → Bool,
            tr₀.2 j = some x ∧ x ∈ Q_sim ∧ ∀ r : Fin i, r < j → tr₀.2 r ≠ some x then
          ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 (tr₀.2 j)), true)
        else ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), false)
      | .unseenAtom b₀ =>
        let F := Q_sim ∩ (atom tr₀.1 b₀ \ seenSet tr₀.2)
        if hF : 1 ≤ F.card then
          ((Fin.snoc tr₀.1 Q_sim,
            Fin.snoc tr₀.2 (some (takeSmallestPermElem (simPerm ⟨i, hi⟩) F hF))), true)
        else ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), false) := by
  dsimp only [simState]; exact dite_eq_left hv

/-- Taking `Fin.init` of the trace produced by `simState` recovers the step-`i` trace. -/
lemma simState_init_fst {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) {i : ℕ} (hi : i + 1 ≤ q)
    (c : (t : Fin (i + 1)) → StepConfig t.val) :
    (Fin.init (simState D₀ simPerm (i + 1) hi c).1.1,
     Fin.init (simState D₀ simPerm (i + 1) hi c).1.2) =
      (simState D₀ simPerm i (Nat.le_of_succ_le hi) fun t ↦ c t.castSucc).1 := by
  dsimp only [simState]
  by_cases hv : (simState D₀ simPerm i (Nat.le_of_succ_le hi) fun t ↦ c t.castSucc).2 = true
  · rw [dite_eq_left hv]
    cases c (Fin.last i) with
    | bot => ext1 <;> simp
    | seen _ => dsimp only; split_ifs <;> (ext1 <;> simp)
    | unseenAtom _ => dsimp only; split_ifs <;> (ext1 <;> simp)
  · rw [dite_eq_right hv]; ext1 <;> simp

/-- Unseen atom query counts chosen by the simulation policy at step `i`. -/
noncomputable def simKChoice {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (i : Fin q)
    (c : (t : Fin i.val) → StepConfig t.val) (b : Fin i.val → Bool) : ℕ :=
  let st := simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c
  if st.2 = true then (sol (D₀.query i st.1.2) ∩ (atom st.1.1 b \ seenSet st.1.2)).card else 0

/-- Formula for `simKChoice` when the prefix `simState` is valid. -/
lemma simKChoice_of_valid {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (i : Fin q)
    {c : (t : Fin i.val) → StepConfig t.val}
    (hv : (simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c).2 = true)
    (b : Fin i.val → Bool) :
    simKChoice D₀ simPerm i c b =
      let tr₀ := (simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c).1
      (sol (D₀.query i tr₀.2) ∩ (atom tr₀.1 b \ seenSet tr₀.2)).card := by
  dsimp only [simKChoice]; exact ite_eq_left hv

/-- Seen-sample index set chosen by the simulation policy at step `i`. -/
noncomputable def simKSet {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (i : Fin q)
    (c : (t : Fin i.val) → StepConfig t.val) : Finset (Fin i.val) :=
  let st := simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c
  if st.2 = true then
    Finset.univ.filter fun j : Fin i.val ↦ ∃ x ∈ sol (D₀.query i st.1.2), st.1.2 j = some x
  else ∅

/-- Formula for `simKSet` when the prefix `simState` is valid. -/
lemma simKSet_of_valid {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (i : Fin q)
    {c : (t : Fin i.val) → StepConfig t.val}
    (hv : (simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c).2 = true) :
    simKSet D₀ simPerm i c =
      let tr₀ := (simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c).1
      Finset.univ.filter fun j : Fin i.val ↦ ∃ x ∈ sol (D₀.query i tr₀.2), tr₀.2 j = some x := by
  dsimp only [simKSet]; exact ite_eq_left hv

private lemma atom_snoc_sdiff_eq {n i : ℕ} (A : Fin i → Finset (Fin n → Bool))
    (Q S : Finset (Fin n → Bool)) (b : Fin (i + 1) → Bool) :
    atom (Fin.snoc A Q) b \ S =
      if b (Fin.last i) = true then Q ∩ (atom A (Fin.init b) \ S)
      else (atom A (Fin.init b) \ S) \ (Q ∩ (atom A (Fin.init b) \ S)) := by
  have hsp : ∀ y, y ∈ atom (Fin.snoc A Q) b ↔
      y ∈ atom A (Fin.init b) ∧ (b (Fin.last i) = true ↔ y ∈ Q) := fun y ↦ by
    rw [mem_atom_iff]; refine ⟨fun hall ↦ ⟨mem_atom_iff.mpr fun r ↦ ?_, ?_⟩, fun ⟨hb₀, hbl⟩ j ↦ ?_⟩
    · simpa [Fin.init] using hall r.castSucc
    · have hl := hall (Fin.last i); simp only [Fin.snoc_last] at hl; rw [← hl, decide_eq_true_eq]
    · refine Fin.lastCases ?_ (fun r ↦ by simpa [Fin.init] using mem_atom_iff.mp hb₀ r) j
      simp only [Fin.snoc_last]; cases hlast : b (Fin.last i) <;> simp_all
  cases hbl : b (Fin.last i) <;>
    (ext y; simp only [hbl, Bool.false_eq_true, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter,
      hsp y]; tauto)

private lemma unseenAtomCard_step_of_eq {n i : ℕ} (tr₀ : StepTrace n i)
    (Q : Finset (Fin n → Bool)) (ai : Option (Fin n → Bool))
    (hai : ∀ x, ai = some x → x ∈ Q) (b : Fin (i + 1) → Bool) :
    (atom (Fin.snoc tr₀.1 Q) b \ seenSet (Fin.snoc tr₀.2 ai)).card =
      let k := fun b' : Fin i → Bool ↦ (Q ∩ (atom tr₀.1 b' \ seenSet tr₀.2)).card
      let u := fun b' : Fin i → Bool ↦ (atom tr₀.1 b' \ seenSet tr₀.2).card
      if b (Fin.last i) = true then
        if stepConfigOfSample tr₀.1 tr₀.2 ai = StepConfig.unseenAtom (Fin.init b) then
          k (Fin.init b) - 1
        else k (Fin.init b)
      else u (Fin.init b) - k (Fin.init b) := by
  dsimp only; have hbase := atom_snoc_sdiff_eq tr₀.1 Q (seenSet tr₀.2) b
  cases hai_eq : ai with
  | none =>
    rw [seenSet_snoc_none, hbase, stepConfigOfSample_none]; cases b (Fin.last i)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Finset.card_sdiff_of_subset Finset.inter_subset_right
    · simp
  | some x =>
    by_cases hxS : x ∈ seenSet tr₀.2
    · obtain ⟨_, _, _, hsc⟩ := stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 hxS
      rw [seenSet_snoc_some, Finset.insert_eq_of_mem hxS, hbase, hsc]; cases b (Fin.last i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact Finset.card_sdiff_of_subset Finset.inter_subset_right
      · simp
    · have hsdiff_ins : atom (Fin.snoc tr₀.1 Q) b \ seenSet (Fin.snoc tr₀.2 (some x)) =
          (atom (Fin.snoc tr₀.1 Q) b \ seenSet tr₀.2) \ {x} := by
        rw [seenSet_snoc_some]; ext y; simp [and_assoc, and_comm]
      rw [hsdiff_ins, hbase, stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2 hxS]
      have hxQ := hai x hai_eq
      let bx : Fin i → Bool := fun j ↦ decide (x ∈ tr₀.1 j)
      have hxbx : x ∈ atom tr₀.1 bx := mem_atom_iff.mpr fun _ ↦ rfl
      cases hbl : b (Fin.last i)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx_not : x ∉ (atom tr₀.1 (Fin.init b) \ seenSet tr₀.2) \
            (Q ∩ (atom tr₀.1 (Fin.init b) \ seenSet tr₀.2)) := by
          simp only [Finset.mem_sdiff, Finset.mem_inter, not_and]
          intro h1 hn; exact hn hxQ h1.1 h1.2
        rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx_not,
          Finset.card_sdiff_of_subset Finset.inter_subset_right]
      · simp only [↓reduceIte, StepConfig.unseenAtom.injEq]
        by_cases hbx : bx = Fin.init b
        · rw [ite_eq_left hbx, ← hbx]
          have hx_in : x ∈ Q ∩ (atom tr₀.1 bx \ seenSet tr₀.2) :=
            Finset.mem_inter.mpr ⟨hxQ, Finset.mem_sdiff.mpr ⟨hxbx, hxS⟩⟩
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx_in),
            Finset.card_singleton]
        · rw [ite_eq_right hbx]
          have hx_not : x ∉ Q ∩ (atom tr₀.1 (Fin.init b) \ seenSet tr₀.2) := fun hm ↦
            hbx (funext fun j ↦ by
              simpa [bx] using
                (mem_atom_iff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).1 j))
          rw [Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem hx_not]

/-- Structural invariant of valid `simState`: samples belong to query sets, `configPrefix`
recovers `c`, and unseen atom sizes match `unseenAtomCardAux`. -/
lemma simState_valid_invariant {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) :
    ∀ (i : ℕ) (hi : i ≤ q) (c : (t : Fin i) → StepConfig t.val),
      (simState D₀ simPerm i hi c).2 = true →
      (∀ (m : Fin i) (x : Fin n → Bool),
        (simState D₀ simPerm i hi c).1.2 m = some x →
          x ∈ (simState D₀ simPerm i hi c).1.1 m) ∧
      (configPrefix (simState D₀ simPerm i hi c).1 = c) ∧
      (∀ b : Fin i → Bool,
        (atom (simState D₀ simPerm i hi c).1.1 b \
            seenSet (simState D₀ simPerm i hi c).1.2).card =
          unseenAtomCardAux n (simKChoice D₀ simPerm) i hi c b) := by
  intro i hi; induction i with
  | zero =>
    intro c _; refine ⟨fun m ↦ Fin.elim0 m, funext fun t ↦ Fin.elim0 t, fun b ↦ ?_⟩
    simp [simState, atom_zero, seenSet_zero, unseenAtomCardAux_zero]
  | succ i ih =>
    intro c hvalid; have hi_le : i ≤ q := Nat.le_of_succ_le hi
    let c₀ : (t : Fin i) → StepConfig t.val := fun t ↦ c t.castSucc
    let st₀ := simState D₀ simPerm i hi_le c₀
    have hst₀_valid : st₀.2 = true := by
      by_contra hnot
      have hf : (simState D₀ simPerm (i + 1) hi c).2 = false :=
        congr_arg Prod.snd (dite_eq_right hnot)
      rw [hvalid] at hf; cases hf
    obtain ⟨hsol₀, hcfg₀, hcard₀⟩ := ih hi_le c₀ hst₀_valid
    set tr₀ := st₀.1; set Q_sim := sol (D₀.query ⟨i, hi⟩ tr₀.2)
    have hfinish : ∀ ai : Option (Fin n → Bool),
        (simState D₀ simPerm (i + 1) hi c).1 = (Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 ai) →
        stepConfigOfSample tr₀.1 tr₀.2 ai = c (Fin.last i) → (∀ x, ai = some x → x ∈ Q_sim) →
        (∀ (m : Fin (i + 1)) (x : Fin n → Bool),
          (simState D₀ simPerm (i + 1) hi c).1.2 m = some x →
            x ∈ (simState D₀ simPerm (i + 1) hi c).1.1 m) ∧
        (configPrefix (simState D₀ simPerm (i + 1) hi c).1 = c) ∧
        (∀ b : Fin (i + 1) → Bool,
          (atom (simState D₀ simPerm (i + 1) hi c).1.1 b \
              seenSet (simState D₀ simPerm (i + 1) hi c).1.2).card =
            unseenAtomCardAux n (simKChoice D₀ simPerm) (i + 1) hi c b) := by
      intro ai hst hlast hai; rw [hst]; refine ⟨fun m x hmx ↦ ?_, funext fun t ↦ ?_, fun b ↦ ?_⟩
      · refine Fin.lastCases (fun h ↦ by simp only [Fin.snoc_last] at h ⊢; exact hai x h)
          (fun r h ↦ by simp only [Fin.snoc_castSucc] at h ⊢; exact hsol₀ r x h) m hmx
      · refine Fin.lastCases (by rw [configPrefix_snoc_last, hlast])
          (fun r ↦ by rw [configPrefix_snoc_castSucc, hcfg₀]) t
      · rw [unseenAtomCardAux_succ, unseenAtomCard_step_of_eq tr₀ Q_sim ai hai b]
        have hk_eq := simKChoice_of_valid D₀ simPerm ⟨i, hi⟩ hst₀_valid (Fin.init b)
        dsimp only at hk_eq ⊢; rw [hk_eq, ← hcard₀ (Fin.init b), hlast]
    have hst_unfold := simState_succ_of_valid D₀ simPerm hi c hst₀_valid
    cases hci : c (Fin.last i) with
    | bot =>
      have hst_eq : simState D₀ simPerm (i + 1) hi c =
          ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 none), true) := by rw [hst_unfold, hci]
      exact hfinish none (congr_arg Prod.fst hst_eq) (by rw [hci, stepConfigOfSample_none])
        (fun _ h ↦ by simp at h)
    | seen j =>
      have hcond : ∃ x : Fin n → Bool,
          tr₀.2 j = some x ∧ x ∈ Q_sim ∧ ∀ r : Fin i, r < j → tr₀.2 r ≠ some x := by
        by_contra hnot
        have hf : (simState D₀ simPerm (i + 1) hi c).2 = false := by
          rw [hst_unfold, hci]; exact congr_arg Prod.snd (dite_eq_right hnot)
        rw [hvalid] at hf; cases hf
      obtain ⟨x, hxj, hxQ, hxmin⟩ := hcond
      have hst_eq : simState D₀ simPerm (i + 1) hi c =
          ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 (tr₀.2 j)), true) := by
        rw [hst_unfold, hci]; exact dite_eq_left ⟨x, hxj, hxQ, hxmin⟩
      have hlast : stepConfigOfSample tr₀.1 tr₀.2 (tr₀.2 j) = c (Fin.last i) := by
        obtain ⟨j₀, hj₀, hj₀_min, hsc⟩ :=
          stepConfigOfSample_some_of_mem tr₀.1 tr₀.2 (mem_seenSet_iff.mpr ⟨j, hxj⟩)
        have hjEq : j₀ = j := by
          rcases lt_trichotomy j₀ j with hlt | rfl | hgt
          · exact absurd hj₀ (hxmin j₀ hlt)
          · rfl
          · exact absurd hxj (hj₀_min j hgt)
        rw [hxj, hsc, hjEq, hci]
      exact hfinish (tr₀.2 j) (congr_arg Prod.fst hst_eq) hlast fun y hy ↦ by
        rw [hxj, Option.some.injEq] at hy; subst hy; exact hxQ
    | unseenAtom b₀ =>
      let F := Q_sim ∩ (atom tr₀.1 b₀ \ seenSet tr₀.2)
      have hF : 1 ≤ F.card := by
        by_contra hnot
        have hf : (simState D₀ simPerm (i + 1) hi c).2 = false := by
          rw [hst_unfold, hci]; exact congr_arg Prod.snd (dite_eq_right hnot)
        rw [hvalid] at hf; cases hf
      let x_sim := takeSmallestPermElem (simPerm ⟨i, hi⟩) F hF
      have hst_eq : simState D₀ simPerm (i + 1) hi c =
          ((Fin.snoc tr₀.1 Q_sim, Fin.snoc tr₀.2 (some x_sim)), true) := by
        rw [hst_unfold, hci]; exact dite_eq_left hF
      have hx_mem := takeSmallestPermElem_mem (simPerm ⟨i, hi⟩) F hF
      have hlast : stepConfigOfSample tr₀.1 tr₀.2 (some x_sim) = c (Fin.last i) := by
        rw [stepConfigOfSample_some_of_notMem tr₀.1 tr₀.2
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx_mem).2).2, hci]
        exact congr_arg StepConfig.unseenAtom
          (funext (mem_atom_iff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx_mem).2).1))
      exact hfinish (some x_sim) (congr_arg Prod.fst hst_eq) hlast fun y hy ↦ by
        simp only [Option.some.injEq] at hy; subst hy; exact (Finset.mem_inter.mp hx_mem).1

/-- Capacity bound `simKChoice ≤ unseenAtomCardAux`. -/
lemma simKChoice_le {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (i : Fin q)
    (c : (t : Fin i.val) → StepConfig t.val) (b : Fin i.val → Bool) :
    simKChoice D₀ simPerm i c b ≤
      unseenAtomCardAux n (simKChoice D₀ simPerm) i.val (Nat.le_of_lt i.isLt) c b := by
  dsimp only [simKChoice]
  by_cases hvalid : (simState D₀ simPerm i.val (Nat.le_of_lt i.isLt) c).2 = true
  · rw [ite_eq_left hvalid, ← (simState_valid_invariant D₀ simPerm i.val _ c hvalid).2.2 b]
    exact Finset.card_le_card Finset.inter_subset_right
  · rw [ite_eq_right hvalid]; exact Nat.zero_le _

/-- Semi-oblivious simulation policy associated with `D₀` and `simPerm`. -/
noncomputable def simPolicy {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) : SemiObliviousPolicy n q where
  kChoice := simKChoice D₀ simPerm
  KChoice := simKSet D₀ simPerm
  output c := D₀.output (simState D₀ simPerm q le_rfl c).1.2
  kChoice_le := simKChoice_le D₀ simPerm

/-- First-stage count choice of `simPolicy`. -/
@[simp]
lemma simPolicy_kChoice {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) :
    (simPolicy D₀ simPerm).kChoice = simKChoice D₀ simPerm := by rfl

/-- First-stage seen-sample selection of `simPolicy`. -/
@[simp]
lemma simPolicy_KChoice {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) :
    (simPolicy D₀ simPerm).KChoice = simKSet D₀ simPerm := by rfl

/-- Output estimator of `simPolicy`. -/
@[simp]
lemma simPolicy_output {n q : ℕ} (D₀ : DetQueryCounter n q)
    (simPerm : Fin q → Equiv.Perm (Fin n → Bool)) (c : (t : Fin q) → StepConfig t.val) :
    (simPolicy D₀ simPerm).output c = D₀.output (simState D₀ simPerm q le_rfl c).1.2 := by rfl

end SimConstruction

/-! ### Trace Validity, Isomorphism Counting, and Joint Prefix Distributions -/

section JointPrefix

/-- Compatibility of a trace `tr` with `satSampleOracle` on formula `φ`. -/
def IsRealCompatTrace {n i : ℕ} (φ : BooleanCircuit.Formula (Fin n))
    (tr : StepTrace n i) : Prop :=
  (∀ (m : Fin i) (x : Fin n → Bool), tr.2 m = some x → x ∈ tr.1 m ∧ x ∈ sol φ) ∧
  (∀ m : Fin i, tr.2 m = none → sol φ ∩ tr.1 m = ∅)

/-- Definitional unfolding of `IsRealCompatTrace`. -/
lemma isRealCompatTrace_def {n i : ℕ} (φ : BooleanCircuit.Formula (Fin n))
    (tr : StepTrace n i) :
    IsRealCompatTrace φ tr ↔
      (∀ (m : Fin i) (x : Fin n → Bool), tr.2 m = some x → x ∈ tr.1 m ∧ x ∈ sol φ) ∧
      (∀ m : Fin i, tr.2 m = none → sol φ ∩ tr.1 m = ∅) := by rfl

/-- Snoc decomposition of `IsRealCompatTrace`. -/
lemma isRealCompatTrace_snoc {n i : ℕ} (φ : BooleanCircuit.Formula (Fin n))
    (tr : StepTrace n i) (A : Finset (Fin n → Bool)) (a : Option (Fin n → Bool)) :
    IsRealCompatTrace φ (Fin.snoc tr.1 A, Fin.snoc tr.2 a) ↔
      IsRealCompatTrace φ tr ∧
        (∀ x, a = some x → x ∈ A ∧ x ∈ sol φ) ∧ (a = none → sol φ ∩ A = ∅) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun m x hmx ↦ by simpa using h1 m.castSucc x (by simp [hmx]),
        fun m hm ↦ by simpa using h2 m.castSucc (by simp [hm])⟩,
      fun x hx ↦ by simpa using h1 (Fin.last i) x (by simp [hx]),
      fun ha ↦ by simpa using h2 (Fin.last i) (by simp [ha])⟩
  · rintro ⟨⟨h1, h2⟩, ha1, ha2⟩
    refine ⟨fun m x hmx ↦ ?_, fun m hm ↦ ?_⟩
    · refine Fin.lastCases (fun h ↦ by simp only [Fin.snoc_last] at h ⊢; exact ha1 x h)
        (fun r h ↦ by simp only [Fin.snoc_castSucc] at h ⊢; exact h1 r x h) m hmx
    · refine Fin.lastCases (fun h ↦ by simp only [Fin.snoc_last] at h ⊢; exact ha2 h)
        (fun r h ↦ by simp only [Fin.snoc_castSucc] at h ⊢; exact h2 r h) m hm

/-- Validity predicate stating that `tr` is generated by running `D₀` sequentially. -/
def IsSimValidTrace {n q : ℕ} (D₀ : DetQueryCounter n q) :
    (i : ℕ) → (hi : i ≤ q) → StepTrace n i → Prop
  | 0, _, tr => tr = (Fin.elim0, Fin.elim0)
  | i + 1, hi, tr =>
    IsSimValidTrace D₀ i (Nat.le_of_succ_le hi)
        (takePrefix tr.1 i (Nat.le_succ i), takePrefix tr.2 i (Nat.le_succ i)) ∧
      tr.1 (Fin.last i) = sol (D₀.query ⟨i, hi⟩ (takePrefix tr.2 i (Nat.le_succ i))) ∧
      ∀ x : Fin n → Bool, tr.2 (Fin.last i) = some x → x ∈ tr.1 (Fin.last i)

/-- Snoc characterization of `IsSimValidTrace`. -/
lemma isSimValidTrace_snoc_iff {n q : ℕ} (D₀ : DetQueryCounter n q) (i : ℕ)
    (hi : i + 1 ≤ q) (tr₀ : StepTrace n i) (A : Finset (Fin n → Bool))
    (a : Option (Fin n → Bool)) :
    IsSimValidTrace D₀ (i + 1) hi (Fin.snoc tr₀.1 A, Fin.snoc tr₀.2 a) ↔
      IsSimValidTrace D₀ i (Nat.le_of_succ_le hi) tr₀ ∧
        A = sol (D₀.query ⟨i, hi⟩ tr₀.2) ∧ ∀ x : Fin n → Bool, a = some x → x ∈ A := by
  have h1 : takePrefix (Fin.snoc tr₀.1 A) i (Nat.le_succ i) = tr₀.1 := by
    rw [takePrefix_snoc _ _ _ le_rfl, takePrefix_self]
  have h2 : takePrefix (Fin.snoc tr₀.2 a) i (Nat.le_succ i) = tr₀.2 := by
    rw [takePrefix_snoc _ _ _ le_rfl, takePrefix_self]
  simp [IsSimValidTrace, h1, h2]

/-- Base case of `IsSimValidTrace` at length `0`. -/
lemma isSimValidTrace_zero_iff {n q : ℕ} (D₀ : DetQueryCounter n q) (h0 : 0 ≤ q)
    (tr : StepTrace n 0) : IsSimValidTrace D₀ 0 h0 tr ↔ tr = (Fin.elim0, Fin.elim0) := by rfl

/-- Number of permutations mapping a trace `tr` to any isomorphic trace. -/
def traceIsoCard {n i : ℕ} (tr : StepTrace n i) : ℕ :=
  ∏ b : Fin i → Bool, (atom tr.1 b \ seenSet tr.2).card.factorial

/-- Definitional unfolding of `traceIsoCard`. -/
lemma traceIsoCard_def {n i : ℕ} (tr : StepTrace n i) :
    traceIsoCard tr = ∏ b : Fin i → Bool, (atom tr.1 b \ seenSet tr.2).card.factorial := by rfl

/-- Value of `traceIsoCard` at length `0`. -/
lemma traceIsoCard_zero {n : ℕ} (tr : StepTrace n 0) :
    traceIsoCard tr = (2 ^ n).factorial := by
  have h1 : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext b; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext x; exact Fin.elim0 x
  rw [traceIsoCard, h1, Finset.prod_singleton, atom_zero, seenSet_zero, Finset.sdiff_empty,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- Positivity of `traceIsoCard`. -/
lemma traceIsoCard_pos {n i : ℕ} (tr : StepTrace n i) : 0 < traceIsoCard tr :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Exact count of permutations `σ` sending `tr₁` to `tr₂` via `permuteTrace`. -/
lemma card_perm_fixing_trace {n i : ℕ} {tr₁ tr₂ : StepTrace n i}
    (hseen : ∀ m : Fin i, (tr₁.2 m = none ↔ tr₂.2 m = none) ∧
      ∀ r : Fin i, tr₁.2 r = tr₁.2 m ↔ tr₂.2 r = tr₂.2 m)
    (hatom : ∀ b : Fin i → Bool,
      (atom tr₁.1 b \ seenSet tr₁.2).card = (atom tr₂.1 b \ seenSet tr₂.2).card)
    (hseen_atom : ∀ (m : Fin i) (x₁ x₂ : Fin n → Bool),
      tr₁.2 m = some x₁ → tr₂.2 m = some x₂ →
      ∀ j : Fin i, decide (x₁ ∈ tr₁.1 j) = decide (x₂ ∈ tr₂.1 j)) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n → Bool) ↦ permuteTrace σ tr₁ = tr₂).card =
      traceIsoCard tr₁ := by
  classical
  have hseen_bij : ∃ g : ↥(seenSet tr₁.2) ≃ ↥(seenSet tr₂.2),
      ∀ (m : Fin i) (x₁ : Fin n → Bool) (hx₁ : x₁ ∈ seenSet tr₁.2),
        tr₁.2 m = some x₁ → ∃ x₂, tr₂.2 m = some x₂ ∧ (g ⟨x₁, hx₁⟩).1 = x₂ := by
    let hit₁ : ∀ x ∈ seenSet tr₁.2, Fin i := fun _ hx ↦ Classical.choose (mem_seenSet_iff.mp hx)
    let hit₂ : ∀ y ∈ seenSet tr₂.2, Fin i := fun _ hy ↦ Classical.choose (mem_seenSet_iff.mp hy)
    have hhit₁_eq : ∀ x hx, tr₁.2 (hit₁ x hx) = some x :=
      fun _ hx ↦ Classical.choose_spec (mem_seenSet_iff.mp hx)
    have hhit₂_eq : ∀ y hy, tr₂.2 (hit₂ y hy) = some y :=
      fun _ hy ↦ Classical.choose_spec (mem_seenSet_iff.mp hy)
    have hto_mem : ∀ x hx, ∃ y, tr₂.2 (hit₁ x hx) = some y := fun x hx ↦ by
      cases h2 : tr₂.2 (hit₁ x hx) with
      | none => exact absurd ((hseen _).1.mpr h2) (by simp [hhit₁_eq x hx])
      | some y => exact ⟨y, rfl⟩
    have hinv_mem : ∀ y hy, ∃ x, tr₁.2 (hit₂ y hy) = some x := fun y hy ↦ by
      cases h1 : tr₁.2 (hit₂ y hy) with
      | none => exact absurd ((hseen _).1.mp h1) (by simp [hhit₂_eq y hy])
      | some x => exact ⟨x, rfl⟩
    let toFun : ↥(seenSet tr₁.2) → ↥(seenSet tr₂.2) := fun ⟨x, hx⟩ ↦
      ⟨Classical.choose (hto_mem x hx),
        mem_seenSet_iff.mpr ⟨hit₁ x hx, Classical.choose_spec (hto_mem x hx)⟩⟩
    let invFun : ↥(seenSet tr₂.2) → ↥(seenSet tr₁.2) := fun ⟨y, hy⟩ ↦
      ⟨Classical.choose (hinv_mem y hy),
        mem_seenSet_iff.mpr ⟨hit₂ y hy, Classical.choose_spec (hinv_mem y hy)⟩⟩
    have hto_eq : ∀ x hx, tr₂.2 (hit₁ x hx) = some (toFun ⟨x, hx⟩).1 :=
      fun x hx ↦ Classical.choose_spec (hto_mem x hx)
    have hinv_eq : ∀ y hy, tr₁.2 (hit₂ y hy) = some (invFun ⟨y, hy⟩).1 :=
      fun y hy ↦ Classical.choose_spec (hinv_mem y hy)
    refine ⟨⟨toFun, invFun, fun ⟨x, hx⟩ ↦ Subtype.ext ?_, fun ⟨y, hy⟩ ↦ Subtype.ext ?_⟩,
        fun m x₁ hx₁ hm₁ ↦ ?_⟩
    · have htmp : tr₂.2 (hit₂ (toFun ⟨x, hx⟩).1 (toFun ⟨x, hx⟩).2) = tr₂.2 (hit₁ x hx) :=
        (hhit₂_eq (toFun ⟨x, hx⟩).1 (toFun ⟨x, hx⟩).2).trans (hto_eq x hx).symm
      have heq := ((hseen _).2 _).mpr htmp
      rw [hinv_eq (toFun ⟨x, hx⟩).1 (toFun ⟨x, hx⟩).2, hhit₁_eq x hx] at heq
      exact Option.some.inj heq
    · have htmp : tr₁.2 (hit₁ (invFun ⟨y, hy⟩).1 (invFun ⟨y, hy⟩).2) = tr₁.2 (hit₂ y hy) :=
        (hhit₁_eq (invFun ⟨y, hy⟩).1 (invFun ⟨y, hy⟩).2).trans (hinv_eq y hy).symm
      have heq := ((hseen _).2 _).mp htmp
      rw [hto_eq (invFun ⟨y, hy⟩).1 (invFun ⟨y, hy⟩).2, hhit₂_eq y hy] at heq
      exact Option.some.inj heq
    · have heq₂ := ((hseen _).2 _).mp (hm₁.trans (hhit₁_eq x₁ hx₁).symm)
      exact ⟨(toFun ⟨x₁, hx₁⟩).1, heq₂.trans (hto_eq x₁ hx₁), rfl⟩
  obtain ⟨g, hg⟩ := hseen_bij
  let B₁ := fun b ↦ atom tr₁.1 b \ seenSet tr₁.2
  let B₂ := fun b ↦ atom tr₂.1 b \ seenSet tr₂.2
  let P := ∀ b : Fin i → Bool, ↥(B₁ b) ≃ ↥(B₂ b)
  let sig₁ : (Fin n → Bool) → (Fin i → Bool) := fun x j ↦ decide (x ∈ tr₁.1 j)
  let sig₂ : (Fin n → Bool) → (Fin i → Bool) := fun y j ↦ decide (y ∈ tr₂.1 j)
  have hsig₁ : ∀ {b x}, x ∈ atom tr₁.1 b → sig₁ x = b := fun hx ↦ funext (mem_atom_iff.mp hx)
  have hsig₂ : ∀ {b y}, y ∈ atom tr₂.1 b → sig₂ y = b := fun hy ↦ funext (mem_atom_iff.mp hy)
  let buildFun : P → (Fin n → Bool) → (Fin n → Bool) := fun f x ↦
    if hx : x ∈ seenSet tr₁.2 then (g ⟨x, hx⟩).1
    else (f (sig₁ x) ⟨x, Finset.mem_sdiff.mpr ⟨mem_atom_iff.mpr fun _ ↦ rfl, hx⟩⟩).1
  have hbuild_injFun : ∀ f : P, Function.Injective (buildFun f) := fun f x₁ x₂ hEq ↦ by
    have hdisj : ∀ a b, a ∈ seenSet tr₁.2 → b ∉ seenSet tr₁.2 → buildFun f a ≠ buildFun f b := by
      intro a b ha hb h; dsimp only [buildFun] at h; rw [dite_eq_left ha, dite_eq_right hb] at h
      exact (Finset.mem_sdiff.mp (Subtype.coe_prop _)).2 (h ▸ (g ⟨a, ha⟩).2)
    by_cases hx₁ : x₁ ∈ seenSet tr₁.2 <;> by_cases hx₂ : x₂ ∈ seenSet tr₁.2
    · dsimp only [buildFun] at hEq; rw [dite_eq_left hx₁, dite_eq_left hx₂] at hEq
      exact congr_arg Subtype.val (g.injective (Subtype.ext hEq))
    · exact absurd hEq (hdisj x₁ x₂ hx₁ hx₂)
    · exact absurd hEq.symm (hdisj x₂ x₁ hx₂ hx₁)
    · dsimp only [buildFun] at hEq; rw [dite_eq_right hx₁, dite_eq_right hx₂] at hEq
      have hs12 : sig₁ x₁ = sig₁ x₂ := by
        have hs1 : sig₂ (buildFun f x₁) = sig₁ x₁ := by
          dsimp only [buildFun]; rw [dite_eq_right hx₁]
          exact hsig₂ (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1
        have hs2 : sig₂ (buildFun f x₂) = sig₁ x₂ := by
          dsimp only [buildFun]; rw [dite_eq_right hx₂]
          exact hsig₂ (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1
        rw [← hs1, ← hs2]; dsimp only [buildFun]
        rw [dite_eq_right hx₁, dite_eq_right hx₂, hEq]
      have hcoe : ∀ {b₁ b₂ : Fin i → Bool} (_ : b₁ = b₂) (z : ↥(B₁ b₁)) (w : ↥(B₁ b₂)),
          (f b₁ z).1 = (f b₂ w).1 → z.1 = w.1 := by
        rintro b₁ _ rfl z w hzw; exact congr_arg Subtype.val ((f b₁).injective (Subtype.ext hzw))
      exact hcoe hs12 _ _ hEq
  let build : P → Equiv.Perm (Fin n → Bool) := fun f ↦
    Equiv.ofBijective (buildFun f) (Finite.injective_iff_bijective.mp (hbuild_injFun f))
  have hbuild_mem : ∀ f : P, permuteTrace (build f) tr₁ = tr₂ := fun f ↦ by
    have hsig_eq : ∀ x : Fin n → Bool, sig₂ (build f x) = sig₁ x := fun x ↦ by
      by_cases hx : x ∈ seenSet tr₁.2
      · obtain ⟨m, hm₁⟩ := mem_seenSet_iff.mp hx; obtain ⟨x₂, hm₂, hgx⟩ := hg m x hx hm₁
        have hbf : build f x = x₂ := by
          change buildFun f x = x₂; dsimp only [buildFun]; rw [dite_eq_left hx, hgx]
        rw [hbf]; exact funext fun j ↦ (hseen_atom m x x₂ hm₁ hm₂ j).symm
      · have hyA : build f x ∈ atom tr₂.1 (sig₁ x) := by
          change buildFun f x ∈ atom tr₂.1 (sig₁ x); dsimp only [buildFun]
          rw [dite_eq_right hx]; exact (Finset.mem_sdiff.mp (Subtype.coe_prop _)).1
        exact hsig₂ hyA
    ext1
    · funext j; ext y; rw [permuteTrace_fst, mem_permuteSet_iff]
      simpa only [sig₁, sig₂, Equiv.apply_symm_apply, decide_eq_decide]
        using (congr_fun (hsig_eq ((build f).symm y)) j).symm
    · funext m; cases hm₁ : tr₁.2 m with
      | none => simp [hm₁, (hseen m).1.mp hm₁]
      | some x₁ =>
        have hx₁ := mem_seenSet_iff.mpr ⟨m, hm₁⟩; obtain ⟨x₂, hm₂, hgx⟩ := hg m x₁ hx₁ hm₁
        have hbf : build f x₁ = x₂ := by
          change buildFun f x₁ = x₂; dsimp only [buildFun]; rw [dite_eq_left hx₁, hgx]
        simp [hm₁, hm₂, hbf]
  have hbuild_inj : Function.Injective build := fun f₁ f₂ hEq ↦ by
    funext b; ext ⟨x, hx⟩
    have hxS := (Finset.mem_sdiff.mp hx).2; have hsb := hsig₁ (Finset.mem_sdiff.mp hx).1
    have h1 : build f₁ x = (f₁ b ⟨x, hx⟩).1 := by
      change buildFun f₁ x = _; dsimp only [buildFun]; rw [dite_eq_right hxS]; subst hsb; rfl
    have h2 : build f₂ x = (f₂ b ⟨x, hx⟩).1 := by
      change buildFun f₂ x = _; dsimp only [buildFun]; rw [dite_eq_right hxS]; subst hsb; rfl
    rw [← h1, ← h2, hEq]
  have hbuild_surj : ∀ σ : Equiv.Perm (Fin n → Bool),
      permuteTrace σ tr₁ = tr₂ → ∃ f : P, build f = σ := fun σ hσ ↦ by
    rw [permuteTrace_def] at hσ
    have hA : ∀ b, permuteSet σ (atom tr₁.1 b) = atom tr₂.1 b := fun b ↦ by
      rw [← atom_permuteTrace, show (fun t ↦ permuteSet σ (tr₁.1 t)) = tr₂.1 from
        congr_arg Prod.fst hσ]
    have hS : seenSet tr₂.2 = permuteSet σ (seenSet tr₁.2) := by
      rw [← seenSet_permuteTrace, show (fun t ↦ (tr₁.2 t).map σ) = tr₂.2 from
        congr_arg Prod.snd hσ]
    let f : P := fun b ↦
      { toFun := fun x ↦ ⟨σ x.1, Finset.mem_sdiff.mpr
          ⟨by rw [← hA b, mem_permuteSet_iff, Equiv.symm_apply_apply]
              exact (Finset.mem_sdiff.mp x.2).1,
           fun hyS ↦ (Finset.mem_sdiff.mp x.2).2 <| by
             rwa [hS, mem_permuteSet_iff, Equiv.symm_apply_apply] at hyS⟩⟩
        invFun := fun y ↦ ⟨σ.symm y.1, Finset.mem_sdiff.mpr
          ⟨by have hy := (Finset.mem_sdiff.mp y.2).1; rwa [← hA b, mem_permuteSet_iff] at hy,
           fun hxS ↦ (Finset.mem_sdiff.mp y.2).2 <| by rwa [hS, mem_permuteSet_iff]⟩⟩
        left_inv := fun _ ↦ by ext1; simp, right_inv := fun _ ↦ by ext1; simp }
    refine ⟨f, Equiv.ext fun x ↦ ?_⟩
    by_cases hx : x ∈ seenSet tr₁.2
    · obtain ⟨m, hm₁⟩ := mem_seenSet_iff.mp hx; obtain ⟨x₂, hm₂, hgx⟩ := hg m x hx hm₁
      have hmσ := congr_fun (congr_arg Prod.snd hσ) m
      dsimp only at hmσ; rw [hm₁, Option.map_some, hm₂, Option.some.injEq] at hmσ
      change buildFun f x = σ x; dsimp only [buildFun]; rw [dite_eq_left hx, hgx, hmσ]
    · change buildFun f x = σ x; dsimp only [buildFun]; rw [dite_eq_right hx]; rfl
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin n → Bool) ↦ permuteTrace σ tr₁ = tr₂
  have hcard : S.card = Fintype.card P := (Fintype.card_of_bijective
    (f := fun f : P ↦ (⟨build f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbuild_mem f⟩⟩ : ↥S))
    ⟨fun _ _ h ↦ hbuild_inj (congr_arg Subtype.val h),
     fun ⟨σ, hσ⟩ ↦ let ⟨f, hf⟩ := hbuild_surj σ (Finset.mem_filter.mp hσ).2
       ⟨f, Subtype.ext hf⟩⟩).trans (Fintype.card_coe S) |>.symm
  rw [hcard, Fintype.card_pi]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [Fintype.card_equiv (Fintype.equivOfCardEq <| by simp only [Fintype.card_coe]; exact hatom b),
    Fintype.card_coe]

/-- Exact cardinality of `candidateUnseenFamily`. -/
lemma card_candidateUnseenFamily {n i : ℕ} (A : Fin i → Finset (Fin n → Bool))
    (s : Fin i → Option (Fin n → Bool)) (k : (Fin i → Bool) → ℕ) :
    (candidateUnseenFamily A s k).card =
      ∏ b : Fin i → Bool, (atom A b \ seenSet s).card.choose (k b) := by
  classical
  let B := fun b ↦ atom A b \ seenSet s; let fam := fun b ↦ Finset.powersetCard (k b) (B b)
  let toU : ((b : Fin i → Bool) → Finset (Fin n → Bool)) → Finset (Fin n → Bool) :=
    fun f ↦ Finset.univ.biUnion f
  let ofU : Finset (Fin n → Bool) → (b : Fin i → Bool) → Finset (Fin n → Bool) :=
    fun U b ↦ U ∩ atom A b
  have hcard : (candidateUnseenFamily A s k).card = (Fintype.piFinset fam).card := by
    refine Finset.card_bij (fun U _ ↦ ofU U) ?_ ?_ ?_
    · intro U hU; rw [mem_candidateUnseenFamily_iff] at hU; rw [Fintype.mem_piFinset]
      intro b; rw [Finset.mem_powersetCard]
      refine ⟨fun x hx ↦ ?_, hU.2 b⟩
      obtain ⟨hxU, hxA⟩ := Finset.mem_inter.mp hx
      exact Finset.mem_sdiff.mpr ⟨hxA, Finset.disjoint_left.mp hU.1 hxU⟩
    · intro U₁ _ U₂ _ hEq; ext x
      simpa [ofU, mem_atom_iff.mpr (fun _ ↦ rfl)]
        using congr_arg (fun S ↦ x ∈ S) (congr_fun hEq (fun j ↦ decide (x ∈ A j)))
    · intro f hf; rw [Fintype.mem_piFinset] at hf
      have hf_sub : ∀ b, f b ⊆ B b := fun b ↦ (Finset.mem_powersetCard.mp (hf b)).1
      have hpart : ∀ b, toU f ∩ atom A b = f b := fun b ↦ by
        ext x; simp only [toU, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and]
        refine ⟨fun ⟨⟨b', hb'⟩, hxb⟩ ↦ ?_,
          fun hxb ↦ ⟨⟨b, hxb⟩, (Finset.mem_sdiff.mp (hf_sub b hxb)).1⟩⟩
        by_cases hbb : b' = b
        · subst hbb; exact hb'
        · exact absurd hxb (Finset.disjoint_left.mp (disjoint_atom A hbb)
            (Finset.mem_sdiff.mp (hf_sub b' hb')).1)
      refine ⟨toU f, mem_candidateUnseenFamily_iff.mpr ⟨Finset.disjoint_left.mpr fun x hx hxS ↦ ?_,
        fun b ↦ by rw [hpart b, (Finset.mem_powersetCard.mp (hf b)).2]⟩, funext hpart⟩
      rw [Finset.mem_biUnion] at hx; obtain ⟨b, _, hxb⟩ := hx
      exact (Finset.mem_sdiff.mp (hf_sub b hxb)).2 hxS
  rw [hcard, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun b _ ↦ Finset.card_powersetCard (k b) (B b)

/-- Joint prefix trace distribution `(tr_real, tr_sim)` induced by `simPolicy D₀`. -/
noncomputable def simJointPrefix {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q) :
    PMF (StepTrace n i × StepTrace n i) :=
  (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind fun simPerm ↦
    ((simPolicy D₀ simPerm).runTracePrefix φ i hi).map fun tr_real ↦
      (tr_real, (simState D₀ simPerm i hi (configPrefix tr_real)).1)

/-- Definitional unfolding of `simJointPrefix`. -/
lemma simJointPrefix_def {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q) :
    simJointPrefix D₀ φ i hi =
      (unifFintypePMF (Fin q → Equiv.Perm (Fin n → Bool))).bind fun simPerm ↦
        ((simPolicy D₀ simPerm).runTracePrefix φ i hi).map fun tr_real ↦
          (tr_real, (simState D₀ simPerm i hi (configPrefix tr_real)).1) := by rfl

/-- Joint prefix trace distribution `(tr_real, tr_sim)` induced by running `D₀` on a uniformly
permuted formula `φ` and unpermuting back to `tr_real`. -/
noncomputable def detJointPrefix {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q) :
    PMF (StepTrace n i × StepTrace n i) :=
  (unifFintypePMF (Equiv.Perm (Fin n → Bool))).bind fun σ ↦
    (D₀.runSatSamplePrefix (formulaOfSet (permuteSet σ (sol φ))) i hi).map fun s_sim ↦
      let A_sim : Fin i → Finset (Fin n → Bool) := fun t ↦
        sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
          (takePrefix s_sim t.val (Nat.le_of_lt t.isLt)))
      (permuteTrace σ.symm (A_sim, s_sim), (A_sim, s_sim))

/-- Definitional unfolding of `detJointPrefix`. -/
lemma detJointPrefix_def {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q) :
    detJointPrefix D₀ φ i hi =
      (unifFintypePMF (Equiv.Perm (Fin n → Bool))).bind fun σ ↦
        (D₀.runSatSamplePrefix (formulaOfSet (permuteSet σ (sol φ))) i hi).map fun s_sim ↦
          let A_sim : Fin i → Finset (Fin n → Bool) := fun t ↦
            sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
              (takePrefix s_sim t.val (Nat.le_of_lt t.isLt)))
          (permuteTrace σ.symm (A_sim, s_sim), (A_sim, s_sim)) := by rfl

/-- Base case of `simJointPrefix` at `i = 0`. -/
lemma simJointPrefix_zero {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    simJointPrefix D₀ φ 0 (Nat.zero_le q) =
      PMF.pure ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0)) := by
  simp only [simJointPrefix, SemiObliviousPolicy.runTracePrefix_zero, PMF.pure_map, simState,
    PMF.bind_const]

/-- Base case of `detJointPrefix` at `i = 0`. -/
lemma detJointPrefix_zero {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) :
    detJointPrefix D₀ φ 0 (Nat.zero_le q) =
      PMF.pure ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0)) := by
  have hpair : ∀ σ : Equiv.Perm (Fin n → Bool),
      (permuteTrace σ.symm ((fun t : Fin 0 ↦
        sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt (Nat.zero_le q)⟩
          (takePrefix (Fin.elim0 : Fin 0 → Option (Fin n → Bool)) t.val (Nat.le_of_lt t.isLt)))),
        (Fin.elim0 : Fin 0 → Option (Fin n → Bool))),
       ((fun t : Fin 0 ↦
        sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt (Nat.zero_le q)⟩
          (takePrefix (Fin.elim0 : Fin 0 → Option (Fin n → Bool)) t.val (Nat.le_of_lt t.isLt)))),
        (Fin.elim0 : Fin 0 → Option (Fin n → Bool)))) =
      ((Fin.elim0, Fin.elim0), (Fin.elim0, Fin.elim0)) := fun _ ↦ by
    ext1 <;> ext1 <;> funext r <;> exact Fin.elim0 r
  simp only [detJointPrefix, DetQueryCounter.runSatSamplePrefix_zero, PMF.pure_map, hpair,
    PMF.bind_const]

/-- Prefix trace congruence when step permutations agree on indices `< i`. -/
lemma simTrace_congr_lt {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) {sp₁ sp₂ : Fin q → Equiv.Perm (Fin n → Bool)} :
    ∀ (i : ℕ) (hi : i ≤ q),
      (∀ t : Fin q, t.val < i → sp₁ t = sp₂ t) →
      (simPolicy D₀ sp₁).runTracePrefix φ i hi = (simPolicy D₀ sp₂).runTracePrefix φ i hi ∧
      (∀ c : (t : Fin i) → StepConfig t.val, simState D₀ sp₁ i hi c = simState D₀ sp₂ i hi c) := by
  intro i hi; induction i with
  | zero => intro _; exact ⟨by simp [SemiObliviousPolicy.runTracePrefix_zero], fun _ ↦ rfl⟩
  | succ i ih =>
    intro hagree; have hi_le : i ≤ q := Nat.le_of_succ_le hi
    obtain ⟨ih_tr, ih_st⟩ := ih hi_le fun t ht ↦ hagree t (Nat.lt_succ_of_lt ht)
    have hst : ∀ c : (t : Fin (i + 1)) → StepConfig t.val,
        simState D₀ sp₁ (i + 1) hi c = simState D₀ sp₂ (i + 1) hi c := fun c ↦ by
      dsimp only [simState]; rw [ih_st (fun t ↦ c t.castSucc), hagree ⟨i, hi⟩ (Nat.lt_succ_self i)]
    refine ⟨?_, hst⟩
    rw [SemiObliviousPolicy.runTracePrefix_succ, SemiObliviousPolicy.runTracePrefix_succ, ih_tr]
    refine congr_arg (PMF.bind _) (funext fun tr ↦ ?_); dsimp only
    have hk : (simPolicy D₀ sp₁).kChoice ⟨i, hi⟩ (configPrefix tr) =
        (simPolicy D₀ sp₂).kChoice ⟨i, hi⟩ (configPrefix tr) :=
      funext fun b ↦ by dsimp only [simPolicy, simKChoice]; rw [ih_st (configPrefix tr)]
    have hK : (simPolicy D₀ sp₁).KChoice ⟨i, hi⟩ (configPrefix tr) =
        (simPolicy D₀ sp₂).KChoice ⟨i, hi⟩ (configPrefix tr) := by
      dsimp only [simPolicy, simKSet]; rw [ih_st (configPrefix tr)]
    rw [hk, hK]

/-- One-step combinatorial identity relating `traceIsoCard` before and after appending `(Q, ai)`. -/
lemma prod_factorial_step_mul {n i : ℕ} (tr : StepTrace n i)
    (Q : Finset (Fin n → Bool)) (ai : Option (Fin n → Bool))
    (hai : ∀ x, ai = some x → x ∈ Q) :
    let k := fun b : Fin i → Bool ↦ (Q ∩ (atom tr.1 b \ seenSet tr.2)).card
    let u := fun b : Fin i → Bool ↦ (atom tr.1 b \ seenSet tr.2).card
    (traceIsoCard (Fin.snoc tr.1 Q, Fin.snoc tr.2 ai) : ℝ≥0∞) *
        (∏ b : Fin i → Bool, (u b).choose (k b) : ℕ) *
        (match stepConfigOfSample tr.1 tr.2 ai with
         | .unseenAtom b₀ => (k b₀ : ℝ≥0∞)
         | _ => 1) =
      (traceIsoCard tr : ℝ≥0∞) := by
  intro k u
  let cT := fun b : Fin i → Bool ↦
    (atom (Fin.snoc tr.1 Q) (Fin.snoc b true) \ seenSet (Fin.snoc tr.2 ai)).card
  let cF := fun b : Fin i → Bool ↦
    (atom (Fin.snoc tr.1 Q) (Fin.snoc b false) \ seenSet (Fin.snoc tr.2 ai)).card
  have hle : ∀ b : Fin i → Bool, k b ≤ u b := fun b ↦ Finset.card_le_card Finset.inter_subset_right
  have hprod_snoc : traceIsoCard (Fin.snoc tr.1 Q, Fin.snoc tr.2 ai) =
      ∏ b : Fin i → Bool, (cT b).factorial * (cF b).factorial := by
    rw [traceIsoCard]
    let e : (Fin (i + 1) → Bool) ≃ (Fin i → Bool) × Bool :=
      (Fin.snocEquiv (fun _ ↦ Bool)).symm.trans (Equiv.prodComm _ _)
    rw [Fintype.prod_equiv e _ (fun p ↦ (atom (Fin.snoc tr.1 Q) (Fin.snoc p.1 p.2) \
        seenSet (Fin.snoc tr.2 ai)).card.factorial) (fun b ↦ by
      simp [e, Fin.snoc_init_self b]), Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun b _ ↦ Fintype.prod_bool _
  have hcard_t : ∀ b, cT b = if stepConfigOfSample tr.1 tr.2 ai = .unseenAtom b then k b - 1
      else k b := fun b ↦ by
    dsimp only [cT]; rw [unseenAtomCard_step_of_eq tr Q ai hai]; simp [Fin.init_snoc, k]
  have hcard_f : ∀ b, cF b = u b - k b := fun b ↦ by
    dsimp only [cF]; rw [unseenAtomCard_step_of_eq tr Q ai hai]; simp [Fin.init_snoc, u, k]
  have hnot_unseen : ∀ b, stepConfigOfSample tr.1 tr.2 ai ≠ .unseenAtom b →
      (cT b).factorial * (cF b).factorial * (u b).choose (k b) = (u b).factorial := fun b hne ↦ by
    rw [hcard_t b, hcard_f b, ite_eq_right hne]
    calc (k b).factorial * (u b - k b).factorial * (u b).choose (k b)
        = (u b).choose (k b) * (k b).factorial * (u b - k b).factorial := by ring
      _ = (u b).factorial := Nat.choose_mul_factorial_mul_factorial (hle b)
  cases hc : stepConfigOfSample tr.1 tr.2 ai with
  | bot | seen _ =>
    have hnat : traceIsoCard (Fin.snoc tr.1 Q, Fin.snoc tr.2 ai) *
        (∏ b : Fin i → Bool, (u b).choose (k b)) = traceIsoCard tr := by
      rw [hprod_snoc, ← Finset.prod_mul_distrib, traceIsoCard]
      exact Finset.prod_congr rfl fun b _ ↦ hnot_unseen b (by rw [hc]; simp)
    rw [← Nat.cast_mul, hnat, mul_one]
  | unseenAtom b₀ =>
    obtain ⟨x, hx_eq, hxS, hbx⟩ := stepConfigOfSample_eq_unseenAtom hc
    have hkb₀_pos : k b₀ ≠ 0 := (Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr
      ⟨hai x hx_eq, Finset.mem_sdiff.mpr ⟨mem_atom_iff.mpr hbx, hxS⟩⟩⟩).ne'
    have hnat : traceIsoCard (Fin.snoc tr.1 Q, Fin.snoc tr.2 ai) *
        (∏ b : Fin i → Bool, (u b).choose (k b)) * k b₀ = traceIsoCard tr := by
      rw [hprod_snoc, ← Finset.prod_mul_distrib, traceIsoCard,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b₀),
        ← Finset.mul_prod_erase Finset.univ (fun b ↦ (u b).factorial) (Finset.mem_univ b₀)]
      have hterm0 : (cT b₀).factorial * (cF b₀).factorial * (u b₀).choose (k b₀) * k b₀ =
          (u b₀).factorial := by
        rw [hcard_t b₀, hcard_f b₀, hc, ite_eq_left rfl]
        calc (k b₀ - 1).factorial * (u b₀ - k b₀).factorial * (u b₀).choose (k b₀) * k b₀
            = (u b₀).choose (k b₀) * (k b₀ * (k b₀ - 1).factorial) *
                (u b₀ - k b₀).factorial := by ring
          _ = (u b₀).choose (k b₀) * (k b₀).factorial * (u b₀ - k b₀).factorial := by
              rw [Nat.mul_factorial_pred hkb₀_pos]
          _ = (u b₀).factorial := Nat.choose_mul_factorial_mul_factorial (hle b₀)
      have hrest : ∏ b ∈ Finset.univ.erase b₀,
            (cT b).factorial * (cF b).factorial * (u b).choose (k b) =
          ∏ b ∈ Finset.univ.erase b₀, (u b).factorial :=
        Finset.prod_congr rfl fun b hb ↦ hnot_unseen b (by
          rw [hc]; intro hEq; exact (Finset.mem_erase.mp hb).1 (StepConfig.unseenAtom.inj hEq).symm)
      rw [mul_assoc _ _ (k b₀), mul_comm (∏ _ ∈ _, _) (k b₀), ← mul_assoc, hterm0, hrest]
    simpa only [Nat.cast_mul] using congr_arg (Nat.cast : ℕ → ℝ≥0∞) hnat

/-- Exact pointwise formula for `detJointPrefix`. -/
lemma detJointPrefix_apply_pointwise {n q : ℕ} (D₀ : DetQueryCounter n q)
    (φ : BooleanCircuit.Formula (Fin n)) (i : ℕ) (hi : i ≤ q)
    (tr_real tr_sim : StepTrace n i) :
    detJointPrefix D₀ φ i hi (tr_real, tr_sim) =
      @ite ℝ≥0∞ (IsSimValidTrace D₀ i hi tr_sim ∧ IsRealCompatTrace φ tr_real ∧
          (∃ σ : Equiv.Perm (Fin n → Bool), permuteTrace σ tr_real = tr_sim))
        (Classical.propDecidable _)
        ((traceIsoCard tr_real : ℝ≥0∞) *
          (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ≥0∞)⁻¹ *
          ∏ t : Fin i, satSampleOracle φ (formulaOfSet (tr_real.1 t)) (tr_real.2 t))
        0 := by
  classical
  have hrun_prod : ∀ (σ : Equiv.Perm (Fin n → Bool)) (j : ℕ) (hj : j ≤ q)
      (s_sim : Fin j → Option (Fin n → Bool)),
      D₀.runSatSamplePrefix (formulaOfSet (permuteSet σ (sol φ))) j hj s_sim =
        ∏ t : Fin j, satSampleOracle (formulaOfSet (permuteSet σ (sol φ)))
          (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hj⟩
            (takePrefix s_sim t.val (Nat.le_of_lt t.isLt))) (s_sim t) := by
    intro σ j hj; induction j with
    | zero =>
      intro s_sim; rw [DetQueryCounter.runSatSamplePrefix_zero, PMF.pure_apply,
        ite_eq_left (funext fun r ↦ Fin.elim0 r)]; simp
    | succ j ihj =>
      intro s_sim; have hj_le : j ≤ q := Nat.le_of_succ_le hj
      rw [DetQueryCounter.runSatSamplePrefix_succ_apply, ihj hj_le (Fin.init s_sim),
        Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun t _ ↦ ?_; rw [takePrefix_init, Fin.init_def]; rfl
      · rw [init_eq_takePrefix]; rfl
  have hsim_valid_of_A : ∀ (j : ℕ) (hj : j ≤ q) (tr : StepTrace n j)
      (s_sim : Fin j → Option (Fin n → Bool)),
      (∀ t : Fin j, tr.1 t = sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hj⟩
          (takePrefix s_sim t.val (Nat.le_of_lt t.isLt)))) → tr.2 = s_sim →
      (∀ t : Fin j, ∀ x : Fin n → Bool, tr.2 t = some x → x ∈ tr.1 t) →
      IsSimValidTrace D₀ j hj tr := by
    intro j; induction j with
    | zero => intro _ tr _ _ _ _; ext1 <;> funext t <;> exact Fin.elim0 t
    | succ j ihj =>
      intro hj tr s_sim hA hs hx; have hj_le : j ≤ q := Nat.le_of_succ_le hj
      have hsnoc : tr = (Fin.snoc (takePrefix tr.1 j (Nat.le_succ j)) (tr.1 (Fin.last j)),
          Fin.snoc (takePrefix tr.2 j (Nat.le_succ j)) (tr.2 (Fin.last j))) := by
        ext1 <;> funext t <;> refine Fin.lastCases (by simp) (fun r ↦ ?_) t <;>
          (simp [takePrefix_apply]; rfl)
      rw [hsnoc]
      refine (isSimValidTrace_snoc_iff D₀ j hj
        (takePrefix tr.1 j (Nat.le_succ j), takePrefix tr.2 j (Nat.le_succ j))
        (tr.1 (Fin.last j)) (tr.2 (Fin.last j))).mpr
        ⟨ihj hj_le _ (Fin.init s_sim) (fun t ↦ ?_) ?_ (fun t x htx ↦ ?_), ?_,
          fun x hlast ↦ hx (Fin.last j) x hlast⟩
      · dsimp only; rw [takePrefix_apply, takePrefix_init]; exact hA t.castSucc
      · funext r; simp [takePrefix_apply, hs, Fin.init]; rfl
      · simp only [takePrefix_apply] at htx ⊢; exact hx t.castSucc x htx
      · have hpre : takePrefix s_sim j (Nat.le_succ j) = takePrefix tr.2 j (Nat.le_succ j) :=
          funext fun r ↦ by simp [takePrefix_apply, hs]
        have hlast := hA (Fin.last j); simp only [Fin.val_last] at hlast; dsimp only
        rw [hlast, hpre]
  have hsimA_of_valid : ∀ (j : ℕ) (hj : j ≤ q) (tr : StepTrace n j),
      IsSimValidTrace D₀ j hj tr →
      (fun t : Fin j ↦ sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hj⟩
        (takePrefix tr.2 t.val (Nat.le_of_lt t.isLt)))) = tr.1 := by
    intro j; induction j with
    | zero => intro _ _ _; funext t; exact Fin.elim0 t
    | succ j ihj =>
      intro hj tr hv; have hj_le : j ≤ q := Nat.le_of_succ_le hj
      simp only [IsSimValidTrace] at hv
      have hih := ihj hj_le (takePrefix tr.1 j (Nat.le_succ j), takePrefix tr.2 j (Nat.le_succ j))
        hv.1
      funext t; refine Fin.lastCases (by simp [hv.2.1]) (fun r ↦ ?_) t
      have hr := congr_fun hih r; dsimp only at hr
      rw [takePrefix_takePrefix, takePrefix_apply] at hr; exact hr
  have hdet_eval : ∀ σ : Equiv.Perm (Fin n → Bool),
      ((D₀.runSatSamplePrefix (formulaOfSet (permuteSet σ (sol φ))) i hi).map fun s_sim ↦
        let A_sim : Fin i → Finset (Fin n → Bool) := fun t ↦
          sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
            (takePrefix s_sim t.val (Nat.le_of_lt t.isLt)))
        (permuteTrace σ.symm (A_sim, s_sim), (A_sim, s_sim))) (tr_real, tr_sim) =
      if IsSimValidTrace D₀ i hi tr_sim ∧ permuteTrace σ tr_real = tr_sim then
        ∏ t : Fin i, satSampleOracle (formulaOfSet (permuteSet σ (sol φ)))
          (formulaOfSet (tr_sim.1 t)) (tr_sim.2 t)
      else 0 := by
    intro σ; rw [PMF.map_apply, tsum_fintype]
    by_cases hcond : IsSimValidTrace D₀ i hi tr_sim ∧ permuteTrace σ tr_real = tr_sim
    · rw [ite_eq_left hcond, Finset.sum_eq_single tr_sim.2
        (fun s _ hne ↦ ite_eq_right fun hEq ↦
          hne (congr_arg Prod.snd (congr_arg Prod.snd hEq.symm)))
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hA_eq := hsimA_of_valid i hi tr_sim hcond.1
      have hpair : (tr_real, tr_sim) =
          (permuteTrace σ.symm ((fun t : Fin i ↦ sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
              (takePrefix tr_sim.2 t.val (Nat.le_of_lt t.isLt)))), tr_sim.2),
           ((fun t : Fin i ↦ sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
              (takePrefix tr_sim.2 t.val (Nat.le_of_lt t.isLt)))), tr_sim.2)) := by
        rw [hA_eq, ← hcond.2, permuteTrace_symm_apply]
      rw [ite_eq_left hpair, hrun_prod σ i hi tr_sim.2]
      refine Finset.prod_congr rfl fun t _ ↦
        DFunLike.congr_fun (satSampleOracle_eq_of_sol_eq ?_) (tr_sim.2 t)
      simp only [sol_inf, sol_formulaOfSet, congr_fun hA_eq t]
    · rw [ite_eq_right hcond]; refine Finset.sum_eq_zero fun s_sim _ ↦ ?_
      by_cases hEq : (tr_real, tr_sim) =
          (let A_sim : Fin i → Finset (Fin n → Bool) := fun t ↦
            sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
              (takePrefix s_sim t.val (Nat.le_of_lt t.isLt)));
          (permuteTrace σ.symm (A_sim, s_sim), (A_sim, s_sim)))
      · rw [ite_eq_left hEq]
        have hA_eq : tr_sim.1 = fun t : Fin i ↦ sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
            (takePrefix s_sim t.val (Nat.le_of_lt t.isLt))) :=
          (congr_arg Prod.fst (congr_arg Prod.snd hEq.symm)).symm
        have hs_eq : tr_sim.2 = s_sim := (congr_arg Prod.snd (congr_arg Prod.snd hEq.symm)).symm
        have hperm_eq : permuteTrace σ tr_real = tr_sim := by
          have h1 : tr_real = permuteTrace σ.symm tr_sim := by
            have h := congr_arg Prod.fst hEq; dsimp only at h
            change tr_real = permuteTrace σ.symm _ at h; rw [← hA_eq, ← hs_eq] at h; exact h
          rw [h1, permuteTrace_apply_symm]
        by_cases hall : ∀ t x, tr_sim.2 t = some x → x ∈ tr_sim.1 t
        · exact False.elim (hcond
            ⟨hsim_valid_of_A i hi tr_sim s_sim (fun t ↦ congr_fun hA_eq t) hs_eq hall, hperm_eq⟩)
        · push Not at hall; obtain ⟨t, x, htx, hxnot⟩ := hall
          rw [hrun_prod σ i hi s_sim]; refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
          have hqt : sol (D₀.query ⟨t.val, lt_of_lt_of_le t.isLt hi⟩
              (takePrefix s_sim t.val (Nat.le_of_lt t.isLt))) = tr_sim.1 t :=
            (congr_fun hA_eq t).symm
          rw [← hs_eq] at hqt; rw [← hs_eq, htx, satSampleOracle_apply_some, sol_inf, hqt]
          exact ite_eq_right fun hmem ↦ hxnot (Finset.mem_inter.mp hmem).2
      · rw [ite_eq_right hEq]
  rw [detJointPrefix, PMF.bind_apply, tsum_fintype]; simp_rw [hdet_eval, unifFintypePMF_apply]
  by_cases hvalid : IsSimValidTrace D₀ i hi tr_sim ∧ IsRealCompatTrace φ tr_real ∧
      (∃ σ : Equiv.Perm (Fin n → Bool), permuteTrace σ tr_real = tr_sim)
  · rw [ite_eq_left hvalid]; obtain ⟨hv_sim, _, σ₀, hσ₀⟩ := hvalid
    have hterm : ∀ σ : Equiv.Perm (Fin n → Bool),
        (if IsSimValidTrace D₀ i hi tr_sim ∧ permuteTrace σ tr_real = tr_sim then
          ∏ t : Fin i, satSampleOracle (formulaOfSet (permuteSet σ (sol φ)))
            (formulaOfSet (tr_sim.1 t)) (tr_sim.2 t) else 0) =
        if permuteTrace σ tr_real = tr_sim then
          ∏ t : Fin i, satSampleOracle φ (formulaOfSet (tr_real.1 t)) (tr_real.2 t) else 0 := by
      intro σ; by_cases hσ : permuteTrace σ tr_real = tr_sim
      · rw [ite_eq_left ⟨hv_sim, hσ⟩, ite_eq_left hσ]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        have htA : tr_sim.1 t = permuteSet σ (tr_real.1 t) := by
          rw [← congr_fun (congr_arg Prod.fst hσ) t, permuteTrace_fst]
        have hsol_eq : sol ((formulaOfSet (permuteSet σ (sol φ))).inf (formulaOfSet (tr_sim.1 t))) =
            permuteSet σ (sol (φ.inf (formulaOfSet (tr_real.1 t)))) := by
          rw [sol_inf, sol_formulaOfSet, sol_formulaOfSet, sol_inf, sol_formulaOfSet,
            htA, permuteSet_inter]
        have hts : tr_sim.2 t = (tr_real.2 t).map σ := by
          rw [← congr_fun (congr_arg Prod.snd hσ) t, permuteTrace_snd]
        rw [← satSampleOracle_permute σ hsol_eq, hts, PMF.map_apply]
        cases ha : tr_real.2 t with
        | none =>
          rw [tsum_eq_single none]
          · simp
          · intro y hy; cases y <;> simp_all
        | some x =>
          rw [tsum_eq_single (some x)]
          · simp
          · intro y hy; cases y with
            | none => simp
            | some z =>
              simp only [Option.map_some, Option.some.injEq]
              exact ite_eq_right fun hEq ↦ hy (by rw [σ.injective hEq.symm])
      · rw [ite_eq_right (fun h ↦ hσ h.2), ite_eq_right hσ]
    simp_rw [hterm, mul_ite, mul_zero, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin n → Bool) ↦
        permuteTrace σ tr_real = tr_sim).card = traceIsoCard tr_real := by
      rw [permuteTrace_def] at hσ₀
      have hfst : tr_sim.1 = fun t ↦ permuteSet σ₀ (tr_real.1 t) := (congr_arg Prod.fst hσ₀).symm
      have hsnd : tr_sim.2 = fun t ↦ (tr_real.2 t).map σ₀ := (congr_arg Prod.snd hσ₀).symm
      refine card_perm_fixing_trace ?_ ?_ ?_
      · intro m; simp only [hsnd]; constructor
        · cases tr_real.2 m <;> simp
        · intro r; cases tr_real.2 r <;> cases tr_real.2 m <;> simp [σ₀.injective.eq_iff]
      · intro b
        rw [show atom tr_sim.1 b = permuteSet σ₀ (atom tr_real.1 b) from by
            rw [hfst, atom_permuteTrace],
          show seenSet tr_sim.2 = permuteSet σ₀ (seenSet tr_real.2) from by
            rw [hsnd, seenSet_permuteTrace],
          show permuteSet σ₀ (atom tr_real.1 b) \ permuteSet σ₀ (seenSet tr_real.2) =
            permuteSet σ₀ (atom tr_real.1 b \ seenSet tr_real.2) by
              ext y; simp [mem_permuteSet_iff], card_permuteSet]
      · intro m x₁ x₂ hm₁ hm₂ j
        have hm := congr_fun hsnd m; rw [hm₁, hm₂, Option.map_some, Option.some.injEq] at hm
        simp only [hm, hfst, mem_permuteSet_iff, Equiv.symm_apply_apply]
    rw [hcard]; ring
  · rw [ite_eq_right hvalid]
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases hcond : IsSimValidTrace D₀ i hi tr_sim ∧ permuteTrace σ tr_real = tr_sim
    · rw [ite_eq_left hcond]
      have hnot_real : ¬ IsRealCompatTrace φ tr_real := fun hr ↦ hvalid ⟨hcond.1, hr, σ, hcond.2⟩
      have hprod0 : (∏ t : Fin i, satSampleOracle (formulaOfSet (permuteSet σ (sol φ)))
          (formulaOfSet (tr_sim.1 t)) (tr_sim.2 t)) = 0 := by
        rw [IsRealCompatTrace] at hnot_real; push Not at hnot_real
        have hmA : ∀ m : Fin i, tr_sim.1 m = permuteSet σ (tr_real.1 m) := fun m ↦ by
          rw [← congr_fun (congr_arg Prod.fst hcond.2) m, permuteTrace_fst]
        by_cases h1 : ∀ (m : Fin i) (x : Fin n → Bool), tr_real.2 m = some x →
            x ∈ tr_real.1 m ∧ x ∈ sol φ
        · obtain ⟨m, hm, hne⟩ := hnot_real h1; refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          have hm_sim : tr_sim.2 m = none := by
            rw [← congr_fun (congr_arg Prod.snd hcond.2) m, permuteTrace_snd, hm]; rfl
          rw [hm_sim, satSampleOracle_apply_none, sol_inf, sol_formulaOfSet, sol_formulaOfSet,
            hmA m, ← permuteSet_inter]
          exact ite_eq_right fun hemp ↦ hne.ne_empty (by
            have h := congr_arg (permuteSet σ.symm) hemp
            rwa [permuteSet_symm_apply, permuteSet_empty] at h)
        · push Not at h1; obtain ⟨m, x, hmx, hxnot⟩ := h1
          refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
          have hm_sim : tr_sim.2 m = some (σ x) := by
            rw [← congr_fun (congr_arg Prod.snd hcond.2) m, permuteTrace_snd, hmx]; rfl
          rw [hm_sim, satSampleOracle_apply_some, sol_inf, sol_formulaOfSet, sol_formulaOfSet,
            hmA m, ← permuteSet_inter]
          exact ite_eq_right fun hmem ↦ by
            rw [mem_permuteSet_iff, Equiv.symm_apply_apply, Finset.mem_inter] at hmem
            exact hxnot hmem.2 hmem.1
      rw [hprod0, mul_zero]
    · rw [ite_eq_right hcond, mul_zero]

end JointPrefix
end Papers.arxiv_2306_10281
end
