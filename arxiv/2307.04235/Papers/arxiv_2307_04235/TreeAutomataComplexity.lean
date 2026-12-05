module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukáš Holík, Jiří Šimáček, "Optimizing an
   LTS-Simulation Algorithm (Technical Report)", arXiv:2307.04235,
   https://arxiv.org/abs/2307.04235. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04235.TreeAutomata

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity of OLRT and LRT on Tree Automata Translations

This module formalizes the complexity bounds of Section 6 (`main.tex:915-968`) of Holík and
Šimáček (`arXiv:2307.04235`) for computing downward and upward tree-automata simulations via
OLRT and LRT on the translated LTSs `A^•` and `A^⊙`:

- **Quotient sizes and complexity expressions (`main.tex:939-964`)**:
  `qQuotD` (`|Q/D|`), `lhsQuotD` (`|Lhs/D|`), `downQuotCard` (`|(Lhs ∪ Q)/D|`), `qQuotU` (`|Q/U|`),
  `envQuotU` (`|Env/U|`), `upQuotCard` (`|P_{∼^⊙}|`), together with `spaceD`, `timeD`, `spaceU`,
  `timeU`, `spaceDOld`, `timeDOld`, `spaceUOld`, and `timeUOld`.
- **Downward translation complexity (`downward_olrt_complexity`, `downward_lrt_complexity`,
  `main.tex:939-949, 959-961`)**: exact structural bounds on `A^•` showing that OLRT space is
  bounded by `spaceD A`, specialized OLRT time is bounded by `4 * timeD A`, LRT space equals
  `spaceDOld A`, and LRT time is bounded by `2 * timeDOld A`.
- **Upward translation complexity (`upward_olrt_complexity`, `upward_olrt_complexity_of_le`,
  `upward_lrt_complexity`, `main.tex:950-955, 962-964`)**: exact structural bounds on `A^⊙`
  exploiting that every environment block has at most one incoming position label (`1 .. r_m`) and
  that the sets `{e ∈ Env | e.sym = f}` are pairwise disjoint across `f ∈ Σ`, eliminating both
  the `r_m` factor on `|Env/U| |Q|` and the `|Σ|` factor on `|Q/U| |Env|`.
-/

public section

namespace Papers.arxiv_2307_04235

open Cslib

section TAComplexityDefs

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Number of equivalence classes `|Q / D|` of states under downward simulation. -/
@[expose] noncomputable def qQuotD (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (maxDownwardSim A)).partition.parts.card

/-- Number of equivalence classes `|Lhs / D|` of left-hand sides under extended `D`. -/
@[expose] noncomputable def lhsQuotD (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (downwardSimLhs A)).partition.parts.card

/-- Number of equivalence classes `|P_{∼^•}|` of `Q^•` under `∼^•`. -/
@[expose] noncomputable def downQuotCard (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts.card

/-- Number of equivalence classes `|Q / U|` of states under upward simulation induced by `D`. -/
@[expose] noncomputable def qQuotU (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (maxUpwardSim A (maxDownwardSim A))).partition.parts.card

/-- Number of equivalence classes `|Env / U|` of environments under extended `U`. -/
@[expose] noncomputable def envQuotU (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (upwardSimEnv A)).partition.parts.card

/-- Number of equivalence classes `|P_{∼^⊙}|` of `Q^⊙` under `∼^⊙`. -/
@[expose] noncomputable def upQuotCard (A : TreeAutomaton Q Γ) : ℕ :=
  (coarsestPairOfRel (maxSim (upwardLTS A)
    (upwardInit A (maxDownwardSim A)))).partition.parts.card

/-- `Space_D` for OLRT on `A^•` (`main.tex:941-945`). -/
@[expose] noncomputable def spaceD (A : TreeAutomaton Q Γ) : ℕ :=
  (A.maxRank + Fintype.card Γ) * (A.lhsSet.card + Fintype.card Q) +
    downQuotCard A ^ 2 +
    Fintype.card Γ * lhsQuotD A * Fintype.card Q +
    A.maxRank * qQuotD A * A.lhsSet.card

/-- `Time_D` for OLRT on `A^•` (`main.tex:946-949`). -/
@[expose] noncomputable def timeD (A : TreeAutomaton Q Γ) : ℕ :=
  spaceD A + Fintype.card Γ * qQuotD A ^ 2 + lhsQuotD A * A.rules.card

/-- `Space_U` for OLRT on `A^⊙` (`main.tex:952-953`). -/
@[expose] noncomputable def spaceU (A : TreeAutomaton Q Γ) : ℕ :=
  (A.maxRank + Fintype.card Γ) * A.envSet.card +
    envQuotU A ^ 2 +
    envQuotU A * Fintype.card Q +
    qQuotU A * A.envSet.card

/-- `Time_U` for OLRT on `A^⊙` (`main.tex:953-954`). -/
@[expose] noncomputable def timeU (A : TreeAutomaton Q Γ) : ℕ :=
  spaceU A + Fintype.card Γ * qQuotU A ^ 2 + envQuotU A * totalTransCard (upwardLTS A)

/-- `Space_D^{old}` for LRT on `A^•` (`main.tex:960`). -/
@[expose] noncomputable def spaceDOld (A : TreeAutomaton Q Γ) : ℕ :=
  (Fintype.card Γ + A.maxRank) * (Fintype.card Q + A.lhsSet.card) * downQuotCard A

/-- `Time_D^{old}` for LRT on `A^•` (`main.tex:961`). -/
@[expose] noncomputable def timeDOld (A : TreeAutomaton Q Γ) : ℕ :=
  spaceDOld A + A.rules.card * downQuotCard A

/-- `Space_U^{old}` for LRT on `A^⊙` (`main.tex:963`). -/
@[expose] noncomputable def spaceUOld (A : TreeAutomaton Q Γ) : ℕ :=
  Fintype.card Γ * A.envSet.card * envQuotU A

/-- `Time_U^{old}` for LRT on `A^⊙` (`main.tex:964`). -/
@[expose] noncomputable def timeUOld (A : TreeAutomaton Q Γ) : ℕ :=
  spaceUOld A + A.maxRank * A.rules.card * envQuotU A

/-- OLRT time expression on `A^•` with the specialized `I^• ∩ Out` initialization of
`main.tex:898-906`, which refines `Q` over `Σ` in time `|Σ| * |Q / D|^2` and partitions `Lhs`
by length in linear time `|Lhs| + r_m`. -/
@[expose] noncomputable def olrtDownwardSpecializedTime (A : TreeAutomaton Q Γ) : ℕ :=
  Fintype.card Γ * qQuotD A ^ 2 +
    (A.lhsSet.card + A.maxRank) +
    olrtSpaceExpr (downwardLTS A) (downwardInit A) +
    ∑ B ∈ (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts,
      ((∑ a ∈ inLabelsBlock (downwardLTS A) B, labelTransCard (downwardLTS A) a) +
        ∑ v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B,
          inDegree (downwardLTS A) v)

/-- OLRT time expression on `A^⊙` with the specialized `I^⊙ ∩ Out` initialization of
`main.tex:898-906`, which refines `Q` over `Σ` in time `|Σ| * |Q / U|^2` and leaves `Env`
unchanged (since `(e₁^⊙, e₂^⊙) ∈ I^⊙` already enforces `e₁.sym = e₂.sym`). -/
@[expose] noncomputable def olrtUpwardSpecializedTime (A : TreeAutomaton Q Γ) : ℕ :=
  Fintype.card Γ * qQuotU A ^ 2 +
    olrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) +
    ∑ B ∈ (coarsestPairOfRel (maxSim (upwardLTS A)
        (upwardInit A (maxDownwardSim A)))).partition.parts,
      ((∑ a ∈ inLabelsBlock (upwardLTS A) B, labelTransCard (upwardLTS A) a) +
        ∑ v ∈ relImage (interOut (upwardLTS A) (upwardInit A (maxDownwardSim A))) B,
          inDegree (upwardLTS A) v)

end TAComplexityDefs

section DownwardBounds

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Blocks of `P_{∼^•}` containing a state `Sum.inl q` have cardinality at most `|Q / D|`. -/
theorem downward_qBlocks_card_le (A : TreeAutomaton Q Γ) :
    (by classical
      exact ((coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts.filter
        (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)).card) ≤ qQuotD A := by
  classical
  let Pdown := (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
  let PQ := (coarsestPairOfRel (maxDownwardSim A)).partition
  let s := Pdown.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)
  have hex : ∀ B ∈ s, ∃ q : Q, Sum.inl q ∈ B := fun B hB ↦ (Finset.mem_filter.mp hB).2
  let pick : Finset (DownwardState A) → Finset Q := fun B ↦
    if h : B ∈ s then PQ.part (hex B h).choose else ∅
  refine Finset.card_le_card_of_injOn (s := s) (t := PQ.parts) pick ?_ ?_
  · intro B hB
    have hB' : B ∈ s := hB
    dsimp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true hB')]
    exact PQ.part_mem.mpr (Finset.mem_univ _)
  · intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ s := hB₁
    have hB₂' : B₂ ∈ s := hB₂
    let q₁ := (hex B₁ hB₁').choose
    let q₂ := (hex B₂ hB₂').choose
    have hq₁ : Sum.inl q₁ ∈ B₁ := (hex B₁ hB₁').choose_spec
    have hq₂ : Sum.inl q₂ ∈ B₂ := (hex B₂ hB₂').choose_spec
    have hPQ_eq : PQ.part q₁ = PQ.part q₂ := by
      have hp1 : pick B₁ = PQ.part q₁ := by
        dsimp only [pick, q₁]; rw [dite_eq_left_of_eq_true (eq_true hB₁')]
      have hp2 : pick B₂ = PQ.part q₂ := by
        dsimp only [pick, q₂]; rw [dite_eq_left_of_eq_true (eq_true hB₂')]
      rw [← hp1, ← hp2, heq]
    have hD_eqv :=
      ((coarsestPairOfRel_isCoarsestInducing (maxDownwardSim A)).part_eq_iff_preorder_equiv
        q₁ q₂).mp hPQ_eq
    have hsim_eqv :
        maxSim (downwardLTS A) (downwardInit A) (Sum.inl q₁) (Sum.inl q₂) ∧
        maxSim (downwardLTS A) (downwardInit A) (Sum.inl q₂) (Sum.inl q₁) :=
      ⟨(downward_sim_iff A q₁ q₂).mpr hD_eqv.1, (downward_sim_iff A q₂ q₁).mpr hD_eqv.2⟩
    have hPdown_eq : Pdown.part (Sum.inl q₁) = Pdown.part (Sum.inl q₂) :=
      ((coarsestPairOfRel_isCoarsestInducing
        (maxSim (downwardLTS A) (downwardInit A))).part_eq_iff_preorder_equiv _ _).mpr hsim_eqv
    rw [Pdown.part_eq_of_mem (Finset.mem_filter.mp hB₁').1 hq₁,
      Pdown.part_eq_of_mem (Finset.mem_filter.mp hB₂').1 hq₂] at hPdown_eq
    exact hPdown_eq

/-- Blocks of `P_{∼^•}` containing a left-hand side `Sum.inr l` have cardinality at most
`|Lhs / D|`. -/
theorem downward_lhsBlocks_card_le (A : TreeAutomaton Q Γ) :
    (by classical
      exact ((coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts.filter
        (fun B ↦ ∃ l : LhsNode A, Sum.inr l ∈ B)).card) ≤ lhsQuotD A := by
  classical
  let Pdown := (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
  let PL := (coarsestPairOfRel (downwardSimLhs A)).partition
  let s := Pdown.parts.filter (fun B ↦ ∃ l : LhsNode A, Sum.inr l ∈ B)
  have hex : ∀ B ∈ s, ∃ l : LhsNode A, Sum.inr l ∈ B := fun B hB ↦ (Finset.mem_filter.mp hB).2
  let pick : Finset (DownwardState A) → Finset (LhsNode A) := fun B ↦
    if h : B ∈ s then PL.part (hex B h).choose else ∅
  refine Finset.card_le_card_of_injOn (s := s) (t := PL.parts) pick ?_ ?_
  · intro B hB
    have hB' : B ∈ s := hB
    dsimp only [pick]
    rw [dite_eq_left_of_eq_true (eq_true hB')]
    exact PL.part_mem.mpr (Finset.mem_univ _)
  · intro B₁ hB₁ B₂ hB₂ heq
    have hB₁' : B₁ ∈ s := hB₁
    have hB₂' : B₂ ∈ s := hB₂
    let l₁ := (hex B₁ hB₁').choose
    let l₂ := (hex B₂ hB₂').choose
    have hl₁ : Sum.inr l₁ ∈ B₁ := (hex B₁ hB₁').choose_spec
    have hl₂ : Sum.inr l₂ ∈ B₂ := (hex B₂ hB₂').choose_spec
    have hPL_eq : PL.part l₁ = PL.part l₂ := by
      have hp1 : pick B₁ = PL.part l₁ := by
        dsimp only [pick, l₁]; rw [dite_eq_left_of_eq_true (eq_true hB₁')]
      have hp2 : pick B₂ = PL.part l₂ := by
        dsimp only [pick, l₂]; rw [dite_eq_left_of_eq_true (eq_true hB₂')]
      rw [← hp1, ← hp2, heq]
    have hD_eqv :=
      ((coarsestPairOfRel_isCoarsestInducing (downwardSimLhs A)).part_eq_iff_preorder_equiv
        l₁ l₂).mp hPL_eq
    have hsim_eqv := (downward_sim_equiv_lhs_iff A l₁ l₂).mpr hD_eqv
    have hPdown_eq : Pdown.part (Sum.inr l₁) = Pdown.part (Sum.inr l₂) :=
      ((coarsestPairOfRel_isCoarsestInducing
        (maxSim (downwardLTS A) (downwardInit A))).part_eq_iff_preorder_equiv _ _).mpr hsim_eqv
    rw [Pdown.part_eq_of_mem (Finset.mem_filter.mp hB₁').1 hl₁,
      Pdown.part_eq_of_mem (Finset.mem_filter.mp hB₂').1 hl₂] at hPdown_eq
    exact hPdown_eq

/-- Number of transitions of `A^•` labeled by symbols `f ∈ Σ` is at most `|Δ|`. -/
theorem downward_sum_labelTrans_sym_le (A : TreeAutomaton Q Γ) :
    ∑ f : Γ, labelTransCard (downwardLTS A) (Sum.inl f) ≤ A.rules.card := by
  classical
  have hrew : ∀ f : Γ, labelTransCard (downwardLTS A) (Sum.inl f) =
      (A.rules.filter (fun t ↦ t.sym = f)).card := by
    intro f
    rw [labelTransCard_eq_card_pairs]
    symm
    refine Finset.card_bij
      (fun t ht ↦ (Sum.inl t.rhs, Sum.inr ⟨t.lhsList,
        (A.mem_lhsSet _).mpr ⟨t, (Finset.mem_filter.mp ht).1, rfl⟩⟩)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨ht_mem, hsym⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        (downwardLTS_tr_iff A _ _ _).mpr ⟨t, ht_mem, hsym, rfl, rfl⟩⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have hsym₁ := (Finset.mem_filter.mp ht₁).2
      have hsym₂ := (Finset.mem_filter.mp ht₂).2
      simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at heq
      obtain ⟨hrhs, hlhs⟩ := heq
      have hsym : t₁.sym = t₂.sym := hsym₁.trans hsym₂.symm
      cases t₁ with
      | mk f₁ l₁ r₁ =>
        cases t₂ with
        | mk f₂ l₂ r₂ =>
          dsimp only at hsym hrhs hlhs
          subst hsym; subst hrhs
          congr 1
          funext i
          have hi1 : i.1 < (⟨f₁, l₁, r₁⟩ : TARule Q Γ A.rank).lhsList.length := by simp [i.2]
          have hi2 : i.1 < (⟨f₁, l₂, r₁⟩ : TARule Q Γ A.rank).lhsList.length := by simp [i.2]
          have hget := congrArg (fun xs : List Q ↦ xs[i.1]?) hlhs
          rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hget
          simpa using Option.some.inj hget
    · intro ⟨u, v⟩ huv
      have htr := (downwardLTS_tr_iff A u (Sum.inl f) v).mp (Finset.mem_filter.mp huv).2
      match u, v with
      | Sum.inl q, Sum.inr l =>
        obtain ⟨t, ht, hsym, hrhs, hlhs⟩ := htr
        refine ⟨t, Finset.mem_filter.mpr ⟨ht, hsym⟩, ?_⟩
        ext <;> simp [hrhs, hlhs]
      | Sum.inl _, Sum.inl _ => exact htr.elim
      | Sum.inr _, _ => exact htr.elim
  simp_rw [hrew]
  rw [← Finset.card_biUnion]
  · refine Finset.card_le_card fun t ht ↦ ?_
    obtain ⟨_, _, ht'⟩ := Finset.mem_biUnion.mp ht
    exact (Finset.mem_filter.mp ht').1
  · intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro t h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- For each position index `i : Fin A.maxRank`, `|δ_i^•| ≤ |Lhs(A)|`. -/
theorem downward_labelTrans_idx_le (A : TreeAutomaton Q Γ) (i : Fin A.maxRank) :
    labelTransCard (downwardLTS A) (Sum.inr i) ≤ A.lhsSet.card := by
  classical
  rw [labelTransCard_eq_sum_postImage, Fintype.sum_sum_type]
  have hQ0 : ∑ q : Q, (postImage (downwardLTS A) (Sum.inr i) (Sum.inl q)).card = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have htr := (downwardLTS_tr_iff A _ _ _).mp
      ((mem_postImage (downwardLTS A) (Sum.inr i) (Sum.inl q) w).mp hw)
    cases w <;> exact htr
  rw [hQ0, zero_add]
  calc ∑ l : LhsNode A, (postImage (downwardLTS A) (Sum.inr i) (Sum.inr l)).card
      ≤ ∑ _l : LhsNode A, 1 := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        rw [Finset.card_le_one]
        intro w₁ hw₁ w₂ hw₂
        have h1 := (downwardLTS_tr_iff A _ _ _).mp
          ((mem_postImage (downwardLTS A) (Sum.inr i) (Sum.inr l) w₁).mp hw₁)
        have h2 := (downwardLTS_tr_iff A _ _ _).mp
          ((mem_postImage (downwardLTS A) (Sum.inr i) (Sum.inr l) w₂).mp hw₂)
        match w₁, w₂ with
        | Sum.inl _, Sum.inl _ =>
          congr 1
          exact h1.2.symm.trans h2.2
        | Sum.inl _, Sum.inr _ => exact h2.elim
        | Sum.inr _, _ => exact h1.elim
    _ = A.lhsSet.card := by simp

/-- Total transitions of `A^•`: `|δ^•| ≤ |Δ| + r_m * |Lhs(A)|`. -/
theorem downward_totalTransCard_le (A : TreeAutomaton Q Γ) :
    totalTransCard (downwardLTS A) ≤ A.rules.card + A.maxRank * A.lhsSet.card := by
  rw [totalTransCard_eq_sum, Fintype.sum_sum_type]
  have h1 := downward_sum_labelTrans_sym_le A
  have h2 : ∑ i : Fin A.maxRank, labelTransCard (downwardLTS A) (Sum.inr i) ≤
      A.maxRank * A.lhsSet.card := by
    calc ∑ i : Fin A.maxRank, labelTransCard (downwardLTS A) (Sum.inr i)
        ≤ ∑ _i : Fin A.maxRank, A.lhsSet.card :=
          Finset.sum_le_sum fun i _ ↦ downward_labelTrans_idx_le A i
      _ = A.maxRank * A.lhsSet.card := by simp
  omega

/-- Pre-image cardinality bounds on `A^•`: `|δ_f^{• -1}(Q^•)| ≤ |Q|` and
`|δ_i^{• -1}(Q^•)| ≤ |Lhs(A)|`. -/
theorem downward_preImage_card_le (A : TreeAutomaton Q Γ) :
    (∀ f : Γ, (preImage (downwardLTS A) (Sum.inl f) Finset.univ).card ≤ Fintype.card Q) ∧
    (∀ i : Fin A.maxRank,
      (preImage (downwardLTS A) (Sum.inr i) Finset.univ).card ≤ A.lhsSet.card) := by
  classical
  constructor
  · intro f
    have hsub : preImage (downwardLTS A) (Sum.inl f) Finset.univ ⊆
        (Finset.univ : Finset Q).image Sum.inl := by
      intro u hu
      obtain ⟨v, _, htr⟩ := (mem_preImage (downwardLTS A) (Sum.inl f) Finset.univ u).mp hu
      rw [downwardLTS_tr_iff] at htr
      cases u with
      | inl q => exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      | inr _ => exact htr.elim
    calc (preImage (downwardLTS A) (Sum.inl f) Finset.univ).card
        ≤ ((Finset.univ : Finset Q).image Sum.inl).card := Finset.card_le_card hsub
      _ = Fintype.card Q := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
  · intro i
    have hsub : preImage (downwardLTS A) (Sum.inr i) Finset.univ ⊆
        (Finset.univ : Finset (LhsNode A)).image Sum.inr := by
      intro u hu
      obtain ⟨v, _, htr⟩ := (mem_preImage (downwardLTS A) (Sum.inr i) Finset.univ u).mp hu
      rw [downwardLTS_tr_iff] at htr
      cases u with
      | inl _ => exact htr.elim
      | inr l => exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
    calc (preImage (downwardLTS A) (Sum.inr i) Finset.univ).card
        ≤ ((Finset.univ : Finset (LhsNode A)).image Sum.inr).card := Finset.card_le_card hsub
      _ = A.lhsSet.card := by rw [Finset.card_image_of_injective _ Sum.inr_injective]; simp

/-- Incoming-label block bounds on `A^•`: blocks with `f ∈ in(B)` number at most `|Lhs / D|` and
blocks with `i ∈ in(B)` number at most `|Q / D|`. -/
theorem downward_inBlocks_card_le (A : TreeAutomaton Q Γ) :
    (∀ f : Γ,
      (inBlocks (downwardLTS A)
        (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
        (Sum.inl f)).card ≤ lhsQuotD A) ∧
    (∀ i : Fin A.maxRank,
      (inBlocks (downwardLTS A)
        (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
        (Sum.inr i)).card ≤ qQuotD A) := by
  classical
  let Pdown := (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
  constructor
  · intro f
    have hsub : inBlocks (downwardLTS A) Pdown (Sum.inl f) ⊆
        Pdown.parts.filter (fun B ↦ ∃ l : LhsNode A, Sum.inr l ∈ B) := by
      intro B hB
      obtain ⟨hBmem, hin⟩ := (mem_inBlocks _ _ _ _).mp hB
      obtain ⟨u, w, hwB, htr⟩ := (mem_inLabelsBlock _ _ _).mp hin
      rw [downwardLTS_tr_iff] at htr
      match u, w with
      | Sum.inl _, Sum.inr l => exact Finset.mem_filter.mpr ⟨hBmem, l, hwB⟩
      | Sum.inl _, Sum.inl _ => exact htr.elim
      | Sum.inr _, _ => exact htr.elim
    exact (Finset.card_le_card hsub).trans (downward_lhsBlocks_card_le A)
  · intro i
    have hsub : inBlocks (downwardLTS A) Pdown (Sum.inr i) ⊆
        Pdown.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B) := by
      intro B hB
      obtain ⟨hBmem, hin⟩ := (mem_inBlocks _ _ _ _).mp hB
      obtain ⟨u, w, hwB, htr⟩ := (mem_inLabelsBlock _ _ _).mp hin
      rw [downwardLTS_tr_iff] at htr
      match u, w with
      | Sum.inr _, Sum.inl q => exact Finset.mem_filter.mpr ⟨hBmem, q, hwB⟩
      | Sum.inr _, Sum.inr _ => exact htr.elim
      | Sum.inl _, _ => exact htr.elim
    exact (Finset.card_le_card hsub).trans (downward_qBlocks_card_le A)

/-- Sum of in-degrees over `LhsNode A` (at most `|Δ|`) and over `Q` (at most `r_m * |Lhs(A)|`). -/
theorem downward_sum_inDegree_parts (A : TreeAutomaton Q Γ) :
    (∑ l : LhsNode A, inDegree (downwardLTS A) (Sum.inr l) ≤ A.rules.card) ∧
    (∑ q : Q, inDegree (downwardLTS A) (Sum.inl q) ≤ A.maxRank * A.lhsSet.card) := by
  have h1 : ∑ l : LhsNode A, inDegree (downwardLTS A) (Sum.inr l) =
      ∑ f : Γ, labelTransCard (downwardLTS A) (Sum.inl f) := by
    simp_rw [inDegree_eq_sum, Fintype.sum_sum_type]
    have hidx0 : ∀ l : LhsNode A,
        ∑ i : Fin A.maxRank, (preImage (downwardLTS A) (Sum.inr i) {Sum.inr l}).card = 0 := by
      intro l
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, htr⟩ := (mem_preImage _ _ _ _).mp hu
      have hwl : w = Sum.inr l := Finset.mem_singleton.mp hw
      subst hwl
      rw [downwardLTS_tr_iff] at htr
      cases u <;> exact htr
    simp_rw [hidx0, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [labelTransCard_eq_sum_preImage, Fintype.sum_sum_type]
    have hq0 : ∑ q : Q, (preImage (downwardLTS A) (Sum.inl f) {Sum.inl q}).card = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, htr⟩ := (mem_preImage _ _ _ _).mp hu
      have hwq : w = Sum.inl q := Finset.mem_singleton.mp hw
      subst hwq
      rw [downwardLTS_tr_iff] at htr
      cases u <;> exact htr
    rw [hq0, zero_add]
  have h2 : ∑ q : Q, inDegree (downwardLTS A) (Sum.inl q) =
      ∑ i : Fin A.maxRank, labelTransCard (downwardLTS A) (Sum.inr i) := by
    simp_rw [inDegree_eq_sum, Fintype.sum_sum_type]
    have hsym0 : ∀ q : Q,
        ∑ f : Γ, (preImage (downwardLTS A) (Sum.inl f) {Sum.inl q}).card = 0 := by
      intro q
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, htr⟩ := (mem_preImage _ _ _ _).mp hu
      have hwq : w = Sum.inl q := Finset.mem_singleton.mp hw
      subst hwq
      rw [downwardLTS_tr_iff] at htr
      cases u <;> exact htr
    simp_rw [hsym0, zero_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [labelTransCard_eq_sum_preImage, Fintype.sum_sum_type]
    have hl0 : ∑ l : LhsNode A, (preImage (downwardLTS A) (Sum.inr i) {Sum.inr l}).card = 0 := by
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, htr⟩ := (mem_preImage _ _ _ _).mp hu
      have hwl : w = Sum.inr l := Finset.mem_singleton.mp hw
      subst hwl
      rw [downwardLTS_tr_iff] at htr
      cases u <;> exact htr
    rw [hl0, add_zero]
  refine ⟨h1 ▸ downward_sum_labelTrans_sym_le A, ?_⟩
  rw [h2]
  calc ∑ i : Fin A.maxRank, labelTransCard (downwardLTS A) (Sum.inr i)
      ≤ ∑ _i : Fin A.maxRank, A.lhsSet.card :=
        Finset.sum_le_sum fun i _ ↦ downward_labelTrans_idx_le A i
    _ = A.maxRank * A.lhsSet.card := by simp

/-- At most one block of `P_{∼^•}` contains a dead state (a state with no outgoing transitions). -/
private theorem downward_deadBlocks_card_le_one (A : TreeAutomaton Q Γ) :
    (by classical
      exact ((coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts.filter
        (fun B ↦ ∃ u ∈ B, ∀ a, ¬(downwardLTS A).HasOutLabel u a)).card) ≤ 1 := by
  classical
  let Pdown := (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
  rw [Finset.card_le_one]
  intro B₁ hB₁ B₂ hB₂
  obtain ⟨hB₁mem, u₁, hu₁B₁, hdead₁⟩ := Finset.mem_filter.mp hB₁
  obtain ⟨hB₂mem, u₂, hu₂B₂, hdead₂⟩ := Finset.mem_filter.mp hB₂
  have hsim12 : maxSim (downwardLTS A) (downwardInit A) u₁ u₂ := by
    refine le_maxSim (ρ := fun x y ↦ x = u₁ ∧ y = u₂)
      (fun x y _ ↦ (downwardInit_iff A x y).mpr trivial) ?_ ⟨rfl, rfl⟩
    rintro _ _ ⟨rfl, rfl⟩ a u' htr
    exact (hdead₁ a ⟨u', htr⟩).elim
  have hsim21 : maxSim (downwardLTS A) (downwardInit A) u₂ u₁ := by
    refine le_maxSim (ρ := fun x y ↦ x = u₂ ∧ y = u₁)
      (fun x y _ ↦ (downwardInit_iff A x y).mpr trivial) ?_ ⟨rfl, rfl⟩
    rintro _ _ ⟨rfl, rfl⟩ a u' htr
    exact (hdead₂ a ⟨u', htr⟩).elim
  have hpeq : Pdown.part u₁ = Pdown.part u₂ :=
    ((coarsestPairOfRel_isCoarsestInducing
      (maxSim (downwardLTS A) (downwardInit A))).part_eq_iff_preorder_equiv u₁ u₂).mpr
      ⟨hsim12, hsim21⟩
  rw [Pdown.part_eq_of_mem hB₁mem hu₁B₁, Pdown.part_eq_of_mem hB₂mem hu₂B₂] at hpeq
  exact hpeq

/-- **Downward OLRT Space and Time Complexity** (`main.tex:939-949`):
on `A^•` and `I^•`:
- `olrtSpaceExpr (downwardLTS A) (downwardInit A) ≤ spaceD A` (exact, constant 1);
- `olrtDownwardSpecializedTime A ≤ 5 * timeD A`. -/
theorem downward_olrt_complexity (A : TreeAutomaton Q Γ) :
    olrtSpaceExpr (downwardLTS A) (downwardInit A) ≤ spaceD A ∧
    olrtDownwardSpecializedTime A ≤ 5 * timeD A := by
  classical
  let Pdown := (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition
  have hcard_L : Fintype.card (TreeLabel A) = Fintype.card Γ + A.maxRank := card_treeLabel A
  have hcard_S : Fintype.card (DownwardState A) = Fintype.card Q + A.lhsSet.card :=
    card_downwardState A
  have hswap_in : ∀ f : TreeLabel A → ℕ,
      ∑ B ∈ Pdown.parts, ∑ a ∈ inLabelsBlock (downwardLTS A) B, f a =
        ∑ a : TreeLabel A, (inBlocks (downwardLTS A) Pdown a).card * f a := by
    intro f
    calc ∑ B ∈ Pdown.parts, ∑ a ∈ inLabelsBlock (downwardLTS A) B, f a
        = ∑ B ∈ Pdown.parts, ∑ a : TreeLabel A,
            if a ∈ inLabelsBlock (downwardLTS A) B then f a else 0 := by
          refine Finset.sum_congr rfl fun B _ ↦ ?_
          rw [← Finset.sum_filter]; congr 1; ext a; simp
      _ = ∑ a : TreeLabel A, ∑ B ∈ Pdown.parts,
            if a ∈ inLabelsBlock (downwardLTS A) B then f a else 0 := Finset.sum_comm
      _ = ∑ a : TreeLabel A, (inBlocks (downwardLTS A) Pdown a).card * f a := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.sum_filter]
          have hfilt : Pdown.parts.filter (fun B ↦ a ∈ inLabelsBlock (downwardLTS A) B) =
              inBlocks (downwardLTS A) Pdown a := by ext B; simp
          rw [hfilt]; simp
  -- Counter sum bound: `∑_B ∑_{a ∈ in(B)} |δ_a⁻¹(Q^•)| ≤ |Σ| |Lhs/D| |Q| + r_m |Q/D| |Lhs|`.
  have hcnt : ∑ B ∈ Pdown.parts, ∑ a ∈ inLabelsBlock (downwardLTS A) B,
        (preImage (downwardLTS A) a Finset.univ).card ≤
      Fintype.card Γ * lhsQuotD A * Fintype.card Q +
        A.maxRank * qQuotD A * A.lhsSet.card := by
    rw [hswap_in, Fintype.sum_sum_type]
    have h1 : ∑ f : Γ, (inBlocks (downwardLTS A) Pdown (Sum.inl f)).card *
          (preImage (downwardLTS A) (Sum.inl f) Finset.univ).card ≤
        Fintype.card Γ * lhsQuotD A * Fintype.card Q := by
      calc ∑ f : Γ, (inBlocks (downwardLTS A) Pdown (Sum.inl f)).card *
              (preImage (downwardLTS A) (Sum.inl f) Finset.univ).card
          ≤ ∑ _f : Γ, lhsQuotD A * Fintype.card Q := by
            refine Finset.sum_le_sum fun f _ ↦ Nat.mul_le_mul
              ((downward_inBlocks_card_le A).1 f) ((downward_preImage_card_le A).1 f)
        _ = Fintype.card Γ * (lhsQuotD A * Fintype.card Q) := by simp
        _ = Fintype.card Γ * lhsQuotD A * Fintype.card Q := by ring
    have h2 : ∑ i : Fin A.maxRank, (inBlocks (downwardLTS A) Pdown (Sum.inr i)).card *
          (preImage (downwardLTS A) (Sum.inr i) Finset.univ).card ≤
        A.maxRank * qQuotD A * A.lhsSet.card := by
      calc ∑ i : Fin A.maxRank, (inBlocks (downwardLTS A) Pdown (Sum.inr i)).card *
              (preImage (downwardLTS A) (Sum.inr i) Finset.univ).card
          ≤ ∑ _i : Fin A.maxRank, qQuotD A * A.lhsSet.card := by
            refine Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul
              ((downward_inBlocks_card_le A).2 i) ((downward_preImage_card_le A).2 i)
        _ = A.maxRank * (qQuotD A * A.lhsSet.card) := by simp
        _ = A.maxRank * qQuotD A * A.lhsSet.card := by ring
    omega
  have hspace : olrtSpaceExpr (downwardLTS A) (downwardInit A) ≤ spaceD A := by
    rw [olrtSpaceExpr_eq]
    unfold spaceD downQuotCard
    rw [hcard_L, hcard_S]
    have hmul : (Fintype.card Γ + A.maxRank) * (Fintype.card Q + A.lhsSet.card) =
        (A.maxRank + Fintype.card Γ) * (A.lhsSet.card + Fintype.card Q) := by ring
    dsimp only [Pdown] at hcnt
    omega
  refine ⟨hspace, ?_⟩
  -- Lines 14–16 bound on `A^•`: `≤ |Lhs/D| |Δ| + r_m |Q/D| |Lhs|`.
  have h1416 : ∑ B ∈ Pdown.parts, ∑ a ∈ inLabelsBlock (downwardLTS A) B,
        labelTransCard (downwardLTS A) a ≤
      lhsQuotD A * A.rules.card + A.maxRank * qQuotD A * A.lhsSet.card := by
    rw [hswap_in, Fintype.sum_sum_type]
    have h1 : ∑ f : Γ, (inBlocks (downwardLTS A) Pdown (Sum.inl f)).card *
          labelTransCard (downwardLTS A) (Sum.inl f) ≤ lhsQuotD A * A.rules.card := by
      calc ∑ f : Γ, (inBlocks (downwardLTS A) Pdown (Sum.inl f)).card *
              labelTransCard (downwardLTS A) (Sum.inl f)
          ≤ ∑ f : Γ, lhsQuotD A * labelTransCard (downwardLTS A) (Sum.inl f) :=
            Finset.sum_le_sum fun f _ ↦
              Nat.mul_le_mul_right _ ((downward_inBlocks_card_le A).1 f)
        _ = lhsQuotD A * ∑ f : Γ, labelTransCard (downwardLTS A) (Sum.inl f) := by
            rw [Finset.mul_sum]
        _ ≤ lhsQuotD A * A.rules.card :=
            Nat.mul_le_mul_left _ (downward_sum_labelTrans_sym_le A)
    have h2 : ∑ i : Fin A.maxRank, (inBlocks (downwardLTS A) Pdown (Sum.inr i)).card *
          labelTransCard (downwardLTS A) (Sum.inr i) ≤ A.maxRank * qQuotD A * A.lhsSet.card := by
      calc ∑ i : Fin A.maxRank, (inBlocks (downwardLTS A) Pdown (Sum.inr i)).card *
              labelTransCard (downwardLTS A) (Sum.inr i)
          ≤ ∑ _i : Fin A.maxRank, qQuotD A * A.lhsSet.card :=
            Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul
              ((downward_inBlocks_card_le A).2 i) (downward_labelTrans_idx_le A i)
        _ = A.maxRank * (qQuotD A * A.lhsSet.card) := by simp
        _ = A.maxRank * qQuotD A * A.lhsSet.card := by ring
    omega
  -- Lines 17–20 bound on `A^•`: `≤ 2 * (|Lhs/D| |Δ| + r_m |Q/D| |Lhs|)`.
  have h1720 : ∑ B ∈ Pdown.parts,
        ∑ v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B,
          inDegree (downwardLTS A) v ≤
      2 * (lhsQuotD A * A.rules.card + A.maxRank * qQuotD A * A.lhsSet.card) := by
    let deadBlocks := Pdown.parts.filter (fun B ↦ ∃ u ∈ B, ∀ a, ¬(downwardLTS A).HasOutLabel u a)
    let lhsBlocks := Pdown.parts.filter (fun B ↦ ∃ l : LhsNode A, Sum.inr l ∈ B)
    let qBlocks := Pdown.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)
    have hswap : ∑ B ∈ Pdown.parts,
          ∑ v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B,
            inDegree (downwardLTS A) v =
        ∑ v : DownwardState A,
          (Pdown.parts.filter (fun B ↦
            v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card *
            inDegree (downwardLTS A) v := by
      calc ∑ B ∈ Pdown.parts,
              ∑ v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B,
                inDegree (downwardLTS A) v
          = ∑ B ∈ Pdown.parts, ∑ v : DownwardState A,
              if v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B then
                inDegree (downwardLTS A) v else 0 := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [← Finset.sum_filter]; congr 1; ext v; simp
        _ = ∑ v : DownwardState A, ∑ B ∈ Pdown.parts,
              if v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B then
                inDegree (downwardLTS A) v else 0 := Finset.sum_comm
        _ = ∑ v : DownwardState A,
              (Pdown.parts.filter (fun B ↦
                v ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card *
                inDegree (downwardLTS A) v := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [← Finset.sum_filter]; simp
    rw [hswap, Fintype.sum_sum_type]
    have hQpart : ∑ q : Q,
          (Pdown.parts.filter (fun B ↦
            Sum.inl q ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card *
            inDegree (downwardLTS A) (Sum.inl q) ≤
        2 * (A.maxRank * qQuotD A * A.lhsSet.card) := by
      by_cases hQne : Nonempty Q
      · obtain ⟨q₀⟩ := hQne
        have hqQuot_pos : 1 ≤ qQuotD A := by
          unfold qQuotD
          exact Finset.card_pos.mpr
            ⟨_, (coarsestPairOfRel (maxDownwardSim A)).partition.part_mem.mpr (Finset.mem_univ q₀)⟩
        have hsub : ∀ q : Q,
            Pdown.parts.filter (fun B ↦
              Sum.inl q ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B) ⊆
            qBlocks ∪ deadBlocks := by
          intro q B hB
          obtain ⟨hBmem, hrel⟩ := Finset.mem_filter.mp hB
          obtain ⟨u, huB, huv⟩ := (mem_relImage _ _ _).mp hrel
          have hout := ((interOut_iff _ _ _ _).mp huv).2
          cases u with
          | inl q' => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBmem, q', huB⟩)
          | inr l' =>
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBmem, Sum.inr l', huB, ?_⟩)
            intro a ha
            have hqout := (outputPreorder_iff _ _ _).mp hout a ha
            cases a with
            | inl f =>
              obtain ⟨w, hw⟩ := ha; rw [downwardLTS_tr_iff] at hw; exact hw
            | inr i =>
              obtain ⟨w, hw⟩ := hqout; rw [downwardLTS_tr_iff] at hw; exact hw
        have hcard : ∀ q : Q,
            (Pdown.parts.filter (fun B ↦
              Sum.inl q ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card ≤
            2 * qQuotD A := by
          intro q
          calc (Pdown.parts.filter _).card
              ≤ (qBlocks ∪ deadBlocks).card := Finset.card_le_card (hsub q)
            _ ≤ qBlocks.card + deadBlocks.card := Finset.card_union_le _ _
            _ ≤ qQuotD A + 1 :=
                Nat.add_le_add (downward_qBlocks_card_le A) (downward_deadBlocks_card_le_one A)
            _ ≤ 2 * qQuotD A := by omega
        calc ∑ q : Q, (Pdown.parts.filter _).card * inDegree (downwardLTS A) (Sum.inl q)
            ≤ ∑ q : Q, (2 * qQuotD A) * inDegree (downwardLTS A) (Sum.inl q) :=
              Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul_right _ (hcard q)
          _ = (2 * qQuotD A) * ∑ q : Q, inDegree (downwardLTS A) (Sum.inl q) := by
              rw [Finset.mul_sum]
          _ ≤ (2 * qQuotD A) * (A.maxRank * A.lhsSet.card) :=
              Nat.mul_le_mul_left _ (downward_sum_inDegree_parts A).2
          _ = 2 * (A.maxRank * qQuotD A * A.lhsSet.card) := by ring
      · have : IsEmpty Q := not_nonempty_iff.mp hQne
        simp
    have hLpart : ∑ l : LhsNode A,
          (Pdown.parts.filter (fun B ↦
            Sum.inr l ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card *
            inDegree (downwardLTS A) (Sum.inr l) ≤
        2 * (lhsQuotD A * A.rules.card) := by
      by_cases hLne : Nonempty (LhsNode A)
      · obtain ⟨l₀⟩ := hLne
        have hlQuot_pos : 1 ≤ lhsQuotD A := by
          unfold lhsQuotD
          exact Finset.card_pos.mpr
            ⟨_, (coarsestPairOfRel (downwardSimLhs A)).partition.part_mem.mpr (Finset.mem_univ l₀)⟩
        have hsub : ∀ l : LhsNode A,
            Pdown.parts.filter (fun B ↦
              Sum.inr l ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B) ⊆
            lhsBlocks ∪ deadBlocks := by
          intro l B hB
          obtain ⟨hBmem, hrel⟩ := Finset.mem_filter.mp hB
          obtain ⟨u, huB, huv⟩ := (mem_relImage _ _ _).mp hrel
          have hout := ((interOut_iff _ _ _ _).mp huv).2
          cases u with
          | inr l' => exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hBmem, l', huB⟩)
          | inl q' =>
            refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hBmem, Sum.inl q', huB, ?_⟩)
            intro a ha
            have hlout := (outputPreorder_iff _ _ _).mp hout a ha
            cases a with
            | inr i =>
              obtain ⟨w, hw⟩ := ha; rw [downwardLTS_tr_iff] at hw; exact hw
            | inl f =>
              obtain ⟨w, hw⟩ := hlout; rw [downwardLTS_tr_iff] at hw; exact hw
        have hcard : ∀ l : LhsNode A,
            (Pdown.parts.filter (fun B ↦
              Sum.inr l ∈ relImage (interOut (downwardLTS A) (downwardInit A)) B)).card ≤
            2 * lhsQuotD A := by
          intro l
          calc (Pdown.parts.filter _).card
              ≤ (lhsBlocks ∪ deadBlocks).card := Finset.card_le_card (hsub l)
            _ ≤ lhsBlocks.card + deadBlocks.card := Finset.card_union_le _ _
            _ ≤ lhsQuotD A + 1 :=
                Nat.add_le_add (downward_lhsBlocks_card_le A) (downward_deadBlocks_card_le_one A)
            _ ≤ 2 * lhsQuotD A := by omega
        calc ∑ l : LhsNode A, (Pdown.parts.filter _).card * inDegree (downwardLTS A) (Sum.inr l)
            ≤ ∑ l : LhsNode A, (2 * lhsQuotD A) * inDegree (downwardLTS A) (Sum.inr l) :=
              Finset.sum_le_sum fun l _ ↦ Nat.mul_le_mul_right _ (hcard l)
          _ = (2 * lhsQuotD A) * ∑ l : LhsNode A, inDegree (downwardLTS A) (Sum.inr l) := by
              rw [Finset.mul_sum]
          _ ≤ (2 * lhsQuotD A) * A.rules.card :=
              Nat.mul_le_mul_left _ (downward_sum_inDegree_parts A).1
          _ = 2 * (lhsQuotD A * A.rules.card) := by ring
      · have : IsEmpty (LhsNode A) := not_nonempty_iff.mp hLne
        simp
    omega
  -- Linear `Lhs` initialization term `A.lhsSet.card + A.maxRank ≤ 2 * spaceD A`.
  have hlin : A.lhsSet.card + A.maxRank ≤ spaceD A := by
    by_cases hrules : A.rules.Nonempty
    · obtain ⟨t, ht⟩ := hrules
      have hl_pos : 1 ≤ A.lhsSet.card :=
        Finset.card_pos.mpr ⟨t.lhsList, (A.mem_lhsSet _).mpr ⟨t, ht, rfl⟩⟩
      have hsym_pos : 1 ≤ Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨t.sym⟩
      have h1 : A.lhsSet.card + A.maxRank ≤
          (A.maxRank + Fintype.card Γ) * (A.lhsSet.card + Fintype.card Q) := by
        nlinarith
      unfold spaceD
      omega
    · have hemp : A.rules = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrules
      have hmax0 : A.maxRank = 0 := A.maxRank_eq_zero_of_rules_empty hemp
      have hl0 : A.lhsSet.card = 0 := by rw [A.lhsSet_eq_empty_of_rules_empty hemp]; rfl
      rw [hmax0, hl0]
      exact Nat.zero_le _
  -- Combine all pieces into `olrtDownwardSpecializedTime A ≤ 4 * timeD A`.
  unfold olrtDownwardSpecializedTime timeD
  rw [Finset.sum_add_distrib]
  dsimp only [Pdown] at h1416 h1720
  have hrm_le_space : A.maxRank * qQuotD A * A.lhsSet.card ≤ spaceD A := by
    unfold spaceD; omega
  omega

/-- **Downward LRT Space and Time Complexity** (`main.tex:959-961`):
on `A^•` and `I^•`, `lrtSpaceExpr = spaceDOld A` and `lrtTimeExpr ≤ 2 * timeDOld A`. -/
theorem downward_lrt_complexity (A : TreeAutomaton Q Γ) :
    lrtSpaceExpr (downwardLTS A) (downwardInit A) = spaceDOld A ∧
    lrtTimeExpr (downwardLTS A) (downwardInit A) ≤ 2 * timeDOld A := by
  have hcard_L : Fintype.card (TreeLabel A) = Fintype.card Γ + A.maxRank := card_treeLabel A
  have hcard_S : Fintype.card (DownwardState A) = Fintype.card Q + A.lhsSet.card :=
    card_downwardState A
  have hspace : lrtSpaceExpr (downwardLTS A) (downwardInit A) = spaceDOld A := by
    rw [lrtSpaceExpr_eq]
    unfold spaceDOld downQuotCard
    rw [hcard_L, hcard_S]
    ring
  refine ⟨hspace, ?_⟩
  have htr := downward_totalTransCard_le A
  have hmul : downQuotCard A * totalTransCard (downwardLTS A) ≤ timeDOld A := by
    calc downQuotCard A * totalTransCard (downwardLTS A)
        ≤ downQuotCard A * (A.rules.card + A.maxRank * A.lhsSet.card) :=
          Nat.mul_le_mul_left _ htr
      _ = A.rules.card * downQuotCard A + A.maxRank * A.lhsSet.card * downQuotCard A := by ring
      _ ≤ A.rules.card * downQuotCard A + spaceDOld A := by
          unfold spaceDOld
          have h1 : A.maxRank * A.lhsSet.card ≤
              (Fintype.card Γ + A.maxRank) * (Fintype.card Q + A.lhsSet.card) :=
            Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_left _ _)
          have h2 := Nat.mul_le_mul_right (downQuotCard A) h1
          omega
      _ = timeDOld A := by unfold timeDOld; ring
  rw [lrtTimeExpr_eq]
  have hsp_eq : Fintype.card (TreeLabel A) * downQuotCard A * Fintype.card (DownwardState A) =
      spaceDOld A := by
    change Fintype.card (TreeLabel A) *
      (coarsestPairOfRel (maxSim (downwardLTS A) (downwardInit A))).partition.parts.card *
      Fintype.card (DownwardState A) = spaceDOld A
    rw [← lrtSpaceExpr_eq]
    exact hspace
  have hsp_le : spaceDOld A ≤ timeDOld A := by unfold timeDOld; omega
  dsimp only [downQuotCard] at hmul hsp_eq
  omega

end DownwardBounds

section UpwardBounds

variable {Q Γ : Type*} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Every block of `P_{∼^⊙}` is either wholly contained in `Q` or wholly contained in `Env(A)`,
and `upQuotCard A = qQuotU A + envQuotU A`. -/
theorem upward_quotient_split (A : TreeAutomaton Q Γ) :
    let Pup := (coarsestPairOfRel (maxSim (upwardLTS A)
      (upwardInit A (maxDownwardSim A)))).partition
    (∀ B ∈ Pup.parts, (∀ u ∈ B, ∃ q, u = Sum.inl q) ∨ (∀ u ∈ B, ∃ e, u = Sum.inr e)) ∧
    (by classical exact (Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)).card) = qQuotU A ∧
    (by classical exact (Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)).card) =
      envQuotU A ∧
    upQuotCard A = qQuotU A + envQuotU A := by
  classical
  let simUp := maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A))
  let Pup := (coarsestPairOfRel simUp).partition
  let PQ := (coarsestPairOfRel (maxUpwardSim A (maxDownwardSim A))).partition
  let PE := (coarsestPairOfRel (upwardSimEnv A)).partition
  have hpure : ∀ B ∈ Pup.parts,
      (∀ u ∈ B, ∃ q, u = Sum.inl q) ∨ (∀ u ∈ B, ∃ e, u = Sum.inr e) := by
    intro B hB
    obtain ⟨u₀, hu₀B⟩ := Pup.nonempty_of_mem_parts hB
    cases u₀ with
    | inl q₀ =>
      left
      intro u huB
      cases u with
      | inl q => exact ⟨q, rfl⟩
      | inr e =>
        have hpeq : Pup.part (Sum.inl q₀) = Pup.part (Sum.inr e) := by
          rw [Pup.part_eq_of_mem hB hu₀B, Pup.part_eq_of_mem hB huB]
        have hsim := ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv
          (Sum.inl q₀) (Sum.inr e)).mp hpeq
        exact (not_upwardInit_inl_inr A (maxDownwardSim A) q₀ e (maxSim_subset hsim.1)).elim
    | inr e₀ =>
      right
      intro u huB
      cases u with
      | inr e => exact ⟨e, rfl⟩
      | inl q =>
        have hpeq : Pup.part (Sum.inr e₀) = Pup.part (Sum.inl q) := by
          rw [Pup.part_eq_of_mem hB hu₀B, Pup.part_eq_of_mem hB huB]
        have hsim := ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv
          (Sum.inr e₀) (Sum.inl q)).mp hpeq
        exact (not_upwardInit_inr_inl A (maxDownwardSim A) e₀ q (maxSim_subset hsim.1)).elim
  have hQeq : (Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)).card = qQuotU A := by
    refine Finset.card_bij
      (fun B (hB : B ∈ Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)) ↦
        PQ.part (Finset.mem_filter.mp hB).2.choose) ?_ ?_ ?_
    · intro B _
      exact PQ.part_mem.mpr (Finset.mem_univ _)
    · intro B₁ hB₁ B₂ hB₂ heq
      let q₁ := (Finset.mem_filter.mp hB₁).2.choose
      let q₂ := (Finset.mem_filter.mp hB₂).2.choose
      have hq₁ : Sum.inl q₁ ∈ B₁ := (Finset.mem_filter.mp hB₁).2.choose_spec
      have hq₂ : Sum.inl q₂ ∈ B₂ := (Finset.mem_filter.mp hB₂).2.choose_spec
      have hU := ((coarsestPairOfRel_isCoarsestInducing
        (maxUpwardSim A (maxDownwardSim A))).part_eq_iff_preorder_equiv q₁ q₂).mp heq
      have hsim : simUp (Sum.inl q₁) (Sum.inl q₂) ∧ simUp (Sum.inl q₂) (Sum.inl q₁) :=
        ⟨(upward_sim_iff A (maxDownwardSim A) q₁ q₂).mpr hU.1,
         (upward_sim_iff A (maxDownwardSim A) q₂ q₁).mpr hU.2⟩
      have hpeq : Pup.part (Sum.inl q₁) = Pup.part (Sum.inl q₂) :=
        ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv _ _).mpr hsim
      rw [Pup.part_eq_of_mem (Finset.mem_filter.mp hB₁).1 hq₁,
        Pup.part_eq_of_mem (Finset.mem_filter.mp hB₂).1 hq₂] at hpeq
      exact hpeq
    · intro C hC
      obtain ⟨q, hqC⟩ := PQ.nonempty_of_mem_parts hC
      let B := Pup.part (Sum.inl q)
      have hBmem : B ∈ Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B) :=
        Finset.mem_filter.mpr ⟨Pup.part_mem.mpr (Finset.mem_univ _),
          q, Pup.mem_part_self.mpr (Finset.mem_univ _)⟩
      refine ⟨B, hBmem, ?_⟩
      let q' := (Finset.mem_filter.mp hBmem).2.choose
      have hq'B : Sum.inl q' ∈ B := (Finset.mem_filter.mp hBmem).2.choose_spec
      have hpeq : Pup.part (Sum.inl q') = Pup.part (Sum.inl q) := by
        rw [Pup.part_eq_of_mem (Pup.part_mem.mpr (Finset.mem_univ _)) hq'B]
      have hsim := ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv
        (Sum.inl q') (Sum.inl q)).mp hpeq
      have hU : maxUpwardSim A (maxDownwardSim A) q' q ∧
          maxUpwardSim A (maxDownwardSim A) q q' :=
        ⟨(upward_sim_iff A (maxDownwardSim A) q' q).mp hsim.1,
         (upward_sim_iff A (maxDownwardSim A) q q').mp hsim.2⟩
      have hPQ : PQ.part q' = PQ.part q :=
        ((coarsestPairOfRel_isCoarsestInducing
          (maxUpwardSim A (maxDownwardSim A))).part_eq_iff_preorder_equiv q' q).mpr hU
      rw [hPQ, PQ.part_eq_of_mem hC hqC]
  have hEeq : (Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)).card = envQuotU A := by
    refine Finset.card_bij
      (fun B (hB : B ∈ Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)) ↦
        PE.part (Finset.mem_filter.mp hB).2.choose) ?_ ?_ ?_
    · intro B _
      exact PE.part_mem.mpr (Finset.mem_univ _)
    · intro B₁ hB₁ B₂ hB₂ heq
      let e₁ := (Finset.mem_filter.mp hB₁).2.choose
      let e₂ := (Finset.mem_filter.mp hB₂).2.choose
      have he₁ : Sum.inr e₁ ∈ B₁ := (Finset.mem_filter.mp hB₁).2.choose_spec
      have he₂ : Sum.inr e₂ ∈ B₂ := (Finset.mem_filter.mp hB₂).2.choose_spec
      have hU := ((coarsestPairOfRel_isCoarsestInducing
        (upwardSimEnv A)).part_eq_iff_preorder_equiv e₁ e₂).mp heq
      have hsim : simUp (Sum.inr e₁) (Sum.inr e₂) ∧ simUp (Sum.inr e₂) (Sum.inr e₁) :=
        ⟨(upward_sim_env_iff A e₁ e₂).mpr hU.1, (upward_sim_env_iff A e₂ e₁).mpr hU.2⟩
      have hpeq : Pup.part (Sum.inr e₁) = Pup.part (Sum.inr e₂) :=
        ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv _ _).mpr hsim
      rw [Pup.part_eq_of_mem (Finset.mem_filter.mp hB₁).1 he₁,
        Pup.part_eq_of_mem (Finset.mem_filter.mp hB₂).1 he₂] at hpeq
      exact hpeq
    · intro C hC
      obtain ⟨e, heC⟩ := PE.nonempty_of_mem_parts hC
      let B := Pup.part (Sum.inr e)
      have hBmem : B ∈ Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B) :=
        Finset.mem_filter.mpr ⟨Pup.part_mem.mpr (Finset.mem_univ _),
          e, Pup.mem_part_self.mpr (Finset.mem_univ _)⟩
      refine ⟨B, hBmem, ?_⟩
      let e' := (Finset.mem_filter.mp hBmem).2.choose
      have he'B : Sum.inr e' ∈ B := (Finset.mem_filter.mp hBmem).2.choose_spec
      have hpeq : Pup.part (Sum.inr e') = Pup.part (Sum.inr e) := by
        rw [Pup.part_eq_of_mem (Pup.part_mem.mpr (Finset.mem_univ _)) he'B]
      have hsim := ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv
        (Sum.inr e') (Sum.inr e)).mp hpeq
      have hU : upwardSimEnv A e' e ∧ upwardSimEnv A e e' :=
        ⟨(upward_sim_env_iff A e' e).mp hsim.1, (upward_sim_env_iff A e e').mp hsim.2⟩
      have hPE : PE.part e' = PE.part e :=
        ((coarsestPairOfRel_isCoarsestInducing
          (upwardSimEnv A)).part_eq_iff_preorder_equiv e' e).mpr hU
      rw [hPE, PE.part_eq_of_mem hC heC]
  have hsum_card : upQuotCard A = qQuotU A + envQuotU A := by
    have hunion : Pup.parts =
        Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B) ∪
        Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B) := by
      ext B
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hB
        obtain ⟨u, huB⟩ := Pup.nonempty_of_mem_parts hB
        cases u with
        | inl q => exact Or.inl ⟨hB, q, huB⟩
        | inr e => exact Or.inr ⟨hB, e, huB⟩
      · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
    have hdisj : Disjoint (Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B))
        (Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)) := by
      rw [Finset.disjoint_left]
      intro B h1 h2
      obtain ⟨hBmem, q, hqB⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, e, heB⟩ := Finset.mem_filter.mp h2
      rcases hpure B hBmem with hQ | hE
      · obtain ⟨_, h⟩ := hQ (Sum.inr e) heB; cases h
      · obtain ⟨_, h⟩ := hE (Sum.inl q) hqB; cases h
    change Pup.parts.card = qQuotU A + envQuotU A
    rw [hunion, Finset.card_union_of_disjoint hdisj, hQeq, hEeq]
  exact ⟨hpure, hQeq, hEeq, hsum_card⟩

/-- Key structural property of `A^⊙`: every block `B ∈ P_{∼^⊙}` has **at most one** incoming
position label `Sum.inr i` (`i : Fin A.maxRank`). -/
theorem upward_block_in_idx_card_le_one (A : TreeAutomaton Q Γ) {B : Finset (UpwardState A)}
    (hB : B ∈ (coarsestPairOfRel (maxSim (upwardLTS A)
      (upwardInit A (maxDownwardSim A)))).partition.parts) :
    (by classical
      exact (Finset.univ.filter
        (fun i : Fin A.maxRank ↦ Sum.inr i ∈ inLabelsBlock (upwardLTS A) B)).card) ≤ 1 := by
  classical
  let simUp := maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A))
  let Pup := (coarsestPairOfRel simUp).partition
  rw [Finset.card_le_one]
  intro i₁ hi₁ i₂ hi₂
  have hin₁ := (mem_inLabelsBlock (upwardLTS A) B (Sum.inr i₁)).mp (Finset.mem_filter.mp hi₁).2
  have hin₂ := (mem_inLabelsBlock (upwardLTS A) B (Sum.inr i₂)).mp (Finset.mem_filter.mp hi₂).2
  obtain ⟨u₁, w₁, hw₁B, htr₁⟩ := hin₁
  obtain ⟨u₂, w₂, hw₂B, htr₂⟩ := hin₂
  rw [upwardLTS_tr_iff] at htr₁ htr₂
  cases u₁ <;> cases w₁ <;> try exact htr₁.elim
  cases u₂ <;> cases w₂ <;> try exact htr₂.elim
  rename_i q₁ e₁ q₂ e₂
  obtain ⟨t₁, _, hi₁', _, he₁⟩ := htr₁
  obtain ⟨t₂, _, hi₂', _, he₂⟩ := htr₂
  have hpeq : Pup.part (Sum.inr e₁) = Pup.part (Sum.inr e₂) := by
    rw [Pup.part_eq_of_mem hB hw₁B, Pup.part_eq_of_mem hB hw₂B]
  have hsim := ((coarsestPairOfRel_isCoarsestInducing simUp).part_eq_iff_preorder_equiv
    (Sum.inr e₁) (Sum.inr e₂)).mp hpeq
  have hinit := (upwardInit_inr_iff A (maxDownwardSim A) e₁ e₂).mp (maxSim_subset hsim.1)
  have hi₁_lt1 : i₁.1 < e₁.1.ctx.length := by rw [← he₁]; simpa using hi₁'
  have hi₁_lt2 : i₁.1 < e₂.1.ctx.length := hinit.2.1 ▸ hi₁_lt1
  have hmatch := hinit.2.2 i₁.1 hi₁_lt1 hi₁_lt2
  have hget1 : e₁.1.ctx[i₁.1]'hi₁_lt1 = none := by
    simp [← he₁]
  have hget2 : e₂.1.ctx[i₁.1]'hi₁_lt2 =
      if (⟨i₁.1, by rw [← he₂] at hi₁_lt2; simpa using hi₁_lt2⟩ : Fin (A.rank t₂.sym)) =
          ⟨i₂.1, hi₂'⟩ then none
      else some (t₂.lhs ⟨i₁.1, by rw [← he₂] at hi₁_lt2; simpa using hi₁_lt2⟩) := by
    simp [← he₂]
  rw [hget1, hget2] at hmatch
  by_contra hne
  have hne_fin : (⟨i₁.1, by rw [← he₂] at hi₁_lt2; simpa using hi₁_lt2⟩ : Fin (A.rank t₂.sym)) ≠
      ⟨i₂.1, hi₂'⟩ := fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
  simp [hne_fin] at hmatch

/-- Key structural property of `A^⊙`: the sets `preImage (upwardLTS A) (Sum.inl f) Finset.univ`
and `labelTransCard (upwardLTS A) (Sum.inl f)` sum over `f ∈ Γ` to `|Env(A)|`, and
`∑ q : Q, inDegree (upwardLTS A) (Sum.inl q) = |Env(A)|`. -/
theorem upward_sym_sums_eq_env (A : TreeAutomaton Q Γ) :
    (∑ f : Γ, (preImage (upwardLTS A) (Sum.inl f) Finset.univ).card = A.envSet.card) ∧
    (∑ f : Γ, labelTransCard (upwardLTS A) (Sum.inl f) = A.envSet.card) ∧
    (∑ q : Q, inDegree (upwardLTS A) (Sum.inl q) = A.envSet.card) := by
  classical
  have hpre : ∀ f : Γ, (preImage (upwardLTS A) (Sum.inl f) Finset.univ).card =
      ((Finset.univ : Finset (EnvNode A)).filter (fun e ↦ e.1.sym = f)).card := by
    intro f
    have heq : preImage (upwardLTS A) (Sum.inl f) Finset.univ =
        ((Finset.univ : Finset (EnvNode A)).filter (fun e ↦ e.1.sym = f)).image Sum.inr := by
      ext u
      simp only [mem_preImage, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨w, htr⟩
        rw [upwardLTS_tr_iff] at htr
        match u, w with
        | Sum.inr e, Sum.inl _ => exact ⟨e, htr.1, rfl⟩
        | Sum.inr _, Sum.inr _ => exact htr.elim
        | Sum.inl _, _ => exact htr.elim
      · rintro ⟨e, hsym, rfl⟩
        exact ⟨Sum.inl e.1.rhs, (upwardLTS_tr_iff A _ _ _).mpr ⟨hsym, rfl⟩⟩
    rw [heq, Finset.card_image_of_injective _ Sum.inr_injective]
  have hsum_filt : ∑ f : Γ,
      ((Finset.univ : Finset (EnvNode A)).filter (fun e ↦ e.1.sym = f)).card = A.envSet.card := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ : Finset Γ).biUnion
          (fun f ↦ (Finset.univ : Finset (EnvNode A)).filter (fun e ↦ e.1.sym = f)) =
          Finset.univ := by
        ext e; simp
      rw [huniv]; simp
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have h1 : ∑ f : Γ, (preImage (upwardLTS A) (Sum.inl f) Finset.univ).card = A.envSet.card := by
    simp_rw [hpre]; exact hsum_filt
  have htr : ∀ f : Γ, labelTransCard (upwardLTS A) (Sum.inl f) =
      ((Finset.univ : Finset (EnvNode A)).filter (fun e ↦ e.1.sym = f)).card := by
    intro f
    rw [labelTransCard_eq_sum_postImage, Fintype.sum_sum_type]
    have hq0 : ∑ q : Q, (postImage (upwardLTS A) (Sum.inl f) (Sum.inl q)).card = 0 := by
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have h := (upwardLTS_tr_iff A _ _ _).mp ((mem_postImage _ _ _ _).mp hw)
      cases w <;> exact h
    rw [hq0, zero_add]
    have he : ∀ e : EnvNode A, (postImage (upwardLTS A) (Sum.inl f) (Sum.inr e)).card =
        if e.1.sym = f then 1 else 0 := by
      intro e
      by_cases hf : e.1.sym = f
      · simp only [hf, ↓reduceIte]
        have hsing : postImage (upwardLTS A) (Sum.inl f) (Sum.inr e) = {Sum.inl e.1.rhs} := by
          ext w
          simp only [mem_postImage, Finset.mem_singleton, upwardLTS_tr_iff]
          cases w with
          | inr _ => simp
          | inl q => simp [hf, eq_comm]
        rw [hsing, Finset.card_singleton]
      · simp only [hf, ↓reduceIte]
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro w hw
        have h := (upwardLTS_tr_iff A _ _ _).mp ((mem_postImage _ _ _ _).mp hw)
        cases w with
        | inr _ => exact h
        | inl _ => exact hf h.1
    simp_rw [he]
    rw [← Finset.sum_filter]; simp
  have h2 : ∑ f : Γ, labelTransCard (upwardLTS A) (Sum.inl f) = A.envSet.card := by
    simp_rw [htr]; exact hsum_filt
  have h3 : ∑ q : Q, inDegree (upwardLTS A) (Sum.inl q) = A.envSet.card := by
    rw [← h2]
    simp_rw [inDegree_eq_sum, Fintype.sum_sum_type]
    have hidx0 : ∀ q : Q,
        ∑ i : Fin A.maxRank, (preImage (upwardLTS A) (Sum.inr i) {Sum.inl q}).card = 0 := by
      intro q
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, h⟩ := (mem_preImage _ _ _ _).mp hu
      have hwq : w = Sum.inl q := Finset.mem_singleton.mp hw
      subst hwq
      rw [upwardLTS_tr_iff] at h
      cases u <;> exact h
    simp_rw [hidx0, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [labelTransCard_eq_sum_preImage, Fintype.sum_sum_type]
    have he0 : ∑ e : EnvNode A, (preImage (upwardLTS A) (Sum.inl f) {Sum.inr e}).card = 0 := by
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      obtain ⟨w, hw, h⟩ := (mem_preImage _ _ _ _).mp hu
      have hwe : w = Sum.inr e := Finset.mem_singleton.mp hw
      subst hwe
      rw [upwardLTS_tr_iff] at h
      cases u <;> exact h
    rw [he0, add_zero]
  exact ⟨h1, h2, h3⟩

/-- Upper bounds on `|Env(A)|` and `|δ^⊙|` in terms of `r_m * |Δ|`. -/
theorem upward_size_le_maxRank_rules (A : TreeAutomaton Q Γ) :
    A.envSet.card ≤ A.maxRank * A.rules.card ∧
    totalTransCard (upwardLTS A) ≤ 2 * (A.maxRank * A.rules.card) := by
  classical
  have henv : A.envSet.card ≤ A.maxRank * A.rules.card := by
    rw [A.envSet_eq_biUnion]
    calc (A.rules.biUnion fun t ↦ Finset.univ.image fun i : Fin (A.rank t.sym) ↦ t.toEnv i).card
        ≤ ∑ t ∈ A.rules, (Finset.univ.image fun i : Fin (A.rank t.sym) ↦ t.toEnv i).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ t ∈ A.rules, A.rank t.sym := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin (A.rank t.sym))))
      _ ≤ ∑ _t ∈ A.rules, A.maxRank := Finset.sum_le_sum fun t ht ↦ A.rank_le_maxRank ht
      _ = A.rules.card * A.maxRank := by simp
      _ = A.maxRank * A.rules.card := by ring
  have hidx : ∑ i : Fin A.maxRank, labelTransCard (upwardLTS A) (Sum.inr i) ≤
      A.maxRank * A.rules.card := by
    have heach : ∀ i : Fin A.maxRank, labelTransCard (upwardLTS A) (Sum.inr i) ≤ A.rules.card := by
      intro i
      rw [labelTransCard_eq_card_pairs]
      let s := Finset.univ.filter
        (fun uv : UpwardState A × UpwardState A ↦ (upwardLTS A).Tr uv.1 (Sum.inr i) uv.2)
      have hex : ∀ p ∈ s, ∃ t, ∃ ht : t ∈ A.rules, ∃ hi : i.1 < A.rank t.sym,
          p = (Sum.inl (t.lhs ⟨i.1, hi⟩), Sum.inr ⟨t.toEnv ⟨i.1, hi⟩,
            (A.mem_envSet _).mpr ⟨t, ht, ⟨i.1, hi⟩, rfl⟩⟩) := by
        intro ⟨u, v⟩ hp
        have htr := (upwardLTS_tr_iff A u (Sum.inr i) v).mp (Finset.mem_filter.mp hp).2
        match u, v with
        | Sum.inl q, Sum.inr e =>
          obtain ⟨t, ht, hi, hq, he⟩ := htr
          exact ⟨t, ht, hi, by subst hq; congr 2; exact Subtype.ext he.symm⟩
        | Sum.inl _, Sum.inl _ => exact htr.elim
        | Sum.inr _, _ => exact htr.elim
      let pick : UpwardState A × UpwardState A → Option (TARule Q Γ A.rank) := fun p ↦
        if h : p ∈ s then some (hex p h).choose else none
      have hcard_opt : s.card ≤ (A.rules.image some).card := by
        refine Finset.card_le_card_of_injOn (s := s) (t := A.rules.image some) pick ?_ ?_
        · intro p hp
          have hp' : p ∈ s := hp
          dsimp only [pick]
          rw [dite_eq_left_of_eq_true (eq_true hp')]
          exact Finset.mem_image.mpr ⟨_, (hex p hp').choose_spec.1, rfl⟩
        · intro p₁ hp₁ p₂ hp₂ heq
          have hp₁' : p₁ ∈ s := hp₁
          have hp₂' : p₂ ∈ s := hp₂
          have h1 := (hex p₁ hp₁').choose_spec
          have h2 := (hex p₂ hp₂').choose_spec
          have ht_eq : (hex p₁ hp₁').choose = (hex p₂ hp₂').choose := by
            have h1' : pick p₁ = some (hex p₁ hp₁').choose := by
              dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hp₁')]
            have h2' : pick p₂ = some (hex p₂ hp₂').choose := by
              dsimp only [pick]; rw [dite_eq_left_of_eq_true (eq_true hp₂')]
            rw [h1', h2'] at heq
            exact Option.some.inj heq
          obtain ⟨ht₁, hi₁, hp1_eq⟩ := h1
          obtain ⟨ht₂, hi₂, hp2_eq⟩ := h2
          rw [hp1_eq, hp2_eq]
          have hdep : ∀ (t₁ t₂ : TARule Q Γ A.rank)
              (h₁ : i.1 < A.rank t₁.sym) (h₂ : i.1 < A.rank t₂.sym)
              (hr₁ : t₁ ∈ A.rules) (hr₂ : t₂ ∈ A.rules), t₁ = t₂ →
              ((Sum.inl (t₁.lhs ⟨i.1, h₁⟩), Sum.inr ⟨t₁.toEnv ⟨i.1, h₁⟩,
                (A.mem_envSet _).mpr ⟨t₁, hr₁, ⟨i.1, h₁⟩, rfl⟩⟩) :
                  UpwardState A × UpwardState A) =
              (Sum.inl (t₂.lhs ⟨i.1, h₂⟩), Sum.inr ⟨t₂.toEnv ⟨i.1, h₂⟩,
                (A.mem_envSet _).mpr ⟨t₂, hr₂, ⟨i.1, h₂⟩, rfl⟩⟩) := by
            rintro t _ _ _ _ _ rfl; rfl
          exact hdep _ _ hi₁ hi₂ ht₁ ht₂ ht_eq
      simpa [Finset.card_image_of_injective _ (Option.some_injective _)] using hcard_opt
    calc ∑ i : Fin A.maxRank, labelTransCard (upwardLTS A) (Sum.inr i)
        ≤ ∑ _i : Fin A.maxRank, A.rules.card := Finset.sum_le_sum fun i _ ↦ heach i
      _ = A.maxRank * A.rules.card := by simp
  refine ⟨henv, ?_⟩
  rw [totalTransCard_eq_sum, Fintype.sum_sum_type, (upward_sym_sums_eq_env A).2.1]
  omega

/-- **Unconditional Upward OLRT Space and Time Complexity** (`main.tex:950-955`):
exact bounds holding for every finite tree automaton `A` (including degenerate cases where
`|Env(A)| < |Q|`). -/
theorem upward_olrt_complexity (A : TreeAutomaton Q Γ) :
    olrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤
      2 * (spaceU A + (A.maxRank + Fintype.card Γ) * Fintype.card Q + qQuotU A ^ 2) ∧
    olrtUpwardSpecializedTime A ≤
      4 * (timeU A + (A.maxRank + Fintype.card Γ) * Fintype.card Q + qQuotU A ^ 2) := by
  classical
  let simUp := maxSim (upwardLTS A) (upwardInit A (maxDownwardSim A))
  let Pup := (coarsestPairOfRel simUp).partition
  obtain ⟨hpure, hQcard, hEcard, hupCard⟩ := upward_quotient_split A
  let qBlocks := Pup.parts.filter (fun B ↦ ∃ q : Q, Sum.inl q ∈ B)
  let eBlocks := Pup.parts.filter (fun B ↦ ∃ e : EnvNode A, Sum.inr e ∈ B)
  have hcard_L : Fintype.card (TreeLabel A) = Fintype.card Γ + A.maxRank := card_treeLabel A
  have hcard_S : Fintype.card (UpwardState A) = Fintype.card Q + A.envSet.card :=
    card_upwardState A
  have hpre_idx : ∀ i : Fin A.maxRank,
      (preImage (upwardLTS A) (Sum.inr i) Finset.univ).card ≤ Fintype.card Q := by
    intro i
    have hsub : preImage (upwardLTS A) (Sum.inr i) Finset.univ ⊆
        (Finset.univ : Finset Q).image Sum.inl := by
      intro u hu
      obtain ⟨v, _, htr⟩ := (mem_preImage _ _ _ _).mp hu
      rw [upwardLTS_tr_iff] at htr
      cases u with
      | inl q => exact Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩
      | inr _ => exact htr.elim
    calc (preImage (upwardLTS A) (Sum.inr i) Finset.univ).card
        ≤ ((Finset.univ : Finset Q).image Sum.inl).card := Finset.card_le_card hsub
      _ = Fintype.card Q := by rw [Finset.card_image_of_injective _ Sum.inl_injective]; simp
  have hin_split : ∀ (f : TreeLabel A → ℕ) (B : Finset (UpwardState A)),
      ∑ a ∈ inLabelsBlock (upwardLTS A) B, f a =
        (∑ sym ∈ Finset.univ.filter (fun sym : Γ ↦
            Sum.inl sym ∈ inLabelsBlock (upwardLTS A) B), f (Sum.inl sym)) +
        (∑ idx ∈ Finset.univ.filter (fun idx : Fin A.maxRank ↦
            Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B), f (Sum.inr idx)) := by
    intro f B
    calc ∑ a ∈ inLabelsBlock (upwardLTS A) B, f a
        = ∑ a : TreeLabel A, if a ∈ inLabelsBlock (upwardLTS A) B then f a else 0 := by
          rw [← Finset.sum_filter]; congr 1; ext a; simp
      _ = (∑ sym : Γ, if Sum.inl sym ∈ inLabelsBlock (upwardLTS A) B then f (Sum.inl sym) else 0) +
          (∑ idx : Fin A.maxRank,
            if Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B then f (Sum.inr idx) else 0) :=
          Fintype.sum_sum_type _
      _ = _ := by rw [← Finset.sum_filter, ← Finset.sum_filter]
  have hB_q_no_idx : ∀ B ∈ qBlocks, ∀ idx : Fin A.maxRank,
      Sum.inr idx ∉ inLabelsBlock (upwardLTS A) B := by
    intro B hB idx hin
    obtain ⟨hBmem, q, hqB⟩ := Finset.mem_filter.mp hB
    obtain ⟨u, w, hwB, htr⟩ := (mem_inLabelsBlock _ _ _).mp hin
    rw [upwardLTS_tr_iff] at htr
    match u, w with
    | Sum.inl _, Sum.inr e =>
      rcases hpure B hBmem with hQ | hE
      · obtain ⟨_, h⟩ := hQ (Sum.inr e) hwB; cases h
      · obtain ⟨_, h⟩ := hE (Sum.inl q) hqB; cases h
    | Sum.inl _, Sum.inl _ => exact htr.elim
    | Sum.inr _, _ => exact htr.elim
  have hB_e_no_sym : ∀ B ∈ eBlocks, ∀ sym : Γ,
      Sum.inl sym ∉ inLabelsBlock (upwardLTS A) B := by
    intro B hB sym hin
    obtain ⟨hBmem, e, heB⟩ := Finset.mem_filter.mp hB
    obtain ⟨u, w, hwB, htr⟩ := (mem_inLabelsBlock _ _ _).mp hin
    rw [upwardLTS_tr_iff] at htr
    match u, w with
    | Sum.inr _, Sum.inl q =>
      rcases hpure B hBmem with hQ | hE
      · obtain ⟨_, h⟩ := hQ (Sum.inr e) heB; cases h
      · obtain ⟨_, h⟩ := hE (Sum.inl q) hwB; cases h
    | Sum.inr _, Sum.inr _ => exact htr.elim
    | Sum.inl _, _ => exact htr.elim
  have hunion : Pup.parts = qBlocks ∪ eBlocks := by
    ext B
    simp only [qBlocks, eBlocks, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hB
      obtain ⟨u, huB⟩ := Pup.nonempty_of_mem_parts hB
      cases u with
      | inl q => exact Or.inl ⟨hB, q, huB⟩
      | inr e => exact Or.inr ⟨hB, e, huB⟩
    · rintro (⟨hB, _⟩ | ⟨hB, _⟩) <;> exact hB
  have hdisj : Disjoint qBlocks eBlocks := by
    rw [Finset.disjoint_left]
    intro B h1 h2
    obtain ⟨hBmem, q, hqB⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, e, heB⟩ := Finset.mem_filter.mp h2
    rcases hpure B hBmem with hQ | hE
    · obtain ⟨_, h⟩ := hQ (Sum.inr e) heB; cases h
    · obtain ⟨_, h⟩ := hE (Sum.inl q) hqB; cases h
  have hqBlocks_card : qBlocks.card = qQuotU A := hQcard
  have heBlocks_card : eBlocks.card = envQuotU A := hEcard
  -- Counter sum bound: `≤ |Q/U| |Env| + |Env/U| |Q|`.
  have hcnt : ∑ B ∈ Pup.parts, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
        (preImage (upwardLTS A) a Finset.univ).card ≤
      qQuotU A * A.envSet.card + envQuotU A * Fintype.card Q := by
    rw [hunion, Finset.sum_union hdisj]
    have hQsum : ∑ B ∈ qBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
          (preImage (upwardLTS A) a Finset.univ).card ≤ qQuotU A * A.envSet.card := by
      calc ∑ B ∈ qBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
              (preImage (upwardLTS A) a Finset.univ).card
          ≤ ∑ _B ∈ qBlocks, A.envSet.card := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            rw [hin_split]
            have h0 : Finset.univ.filter (fun idx : Fin A.maxRank ↦
                Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B) = ∅ := by
              ext idx; simp [hB_q_no_idx B hB idx]
            rw [h0, Finset.sum_empty, add_zero]
            calc ∑ sym ∈ Finset.univ.filter _,
                    (preImage (upwardLTS A) (Sum.inl sym) Finset.univ).card
                ≤ ∑ sym : Γ, (preImage (upwardLTS A) (Sum.inl sym) Finset.univ).card :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ Nat.zero_le _)
              _ = A.envSet.card := (upward_sym_sums_eq_env A).1
        _ = qQuotU A * A.envSet.card := by simp [hqBlocks_card]
    have hEsum : ∑ B ∈ eBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
          (preImage (upwardLTS A) a Finset.univ).card ≤ envQuotU A * Fintype.card Q := by
      calc ∑ B ∈ eBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
              (preImage (upwardLTS A) a Finset.univ).card
          ≤ ∑ _B ∈ eBlocks, Fintype.card Q := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            rw [hin_split]
            have h0 : Finset.univ.filter (fun sym : Γ ↦
                Sum.inl sym ∈ inLabelsBlock (upwardLTS A) B) = ∅ := by
              ext sym; simp [hB_e_no_sym B hB sym]
            rw [h0, Finset.sum_empty, zero_add]
            calc ∑ idx ∈ Finset.univ.filter _,
                    (preImage (upwardLTS A) (Sum.inr idx) Finset.univ).card
                ≤ ∑ _idx ∈ Finset.univ.filter _, Fintype.card Q :=
                  Finset.sum_le_sum fun idx _ ↦ hpre_idx idx
              _ = (Finset.univ.filter (fun idx : Fin A.maxRank ↦
                    Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B)).card * Fintype.card Q := by simp
              _ ≤ 1 * Fintype.card Q := Nat.mul_le_mul_right _
                  (upward_block_in_idx_card_le_one A (Finset.mem_filter.mp hB).1)
              _ = Fintype.card Q := one_mul _
        _ = envQuotU A * Fintype.card Q := by simp [heBlocks_card]
    omega
  -- Space bound.
  have hspace : olrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤
      2 * (spaceU A + (A.maxRank + Fintype.card Γ) * Fintype.card Q + qQuotU A ^ 2) := by
    rw [olrtSpaceExpr_eq]
    unfold spaceU
    rw [hcard_L, hcard_S]
    change upQuotCard A ^ 2 + (Fintype.card Γ + A.maxRank) * (Fintype.card Q + A.envSet.card) +
      ∑ B ∈ Pup.parts, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
        (preImage (upwardLTS A) a Finset.univ).card ≤ _
    rw [hupCard]
    have hsq : (qQuotU A + envQuotU A) ^ 2 ≤ 2 * (qQuotU A ^ 2 + envQuotU A ^ 2) := by
      nlinarith [sq_nonneg ((qQuotU A : ℤ) - envQuotU A)]
    have hmul : (Fintype.card Γ + A.maxRank) * (Fintype.card Q + A.envSet.card) =
        (A.maxRank + Fintype.card Γ) * A.envSet.card +
          (A.maxRank + Fintype.card Γ) * Fintype.card Q := by ring
    omega
  refine ⟨hspace, ?_⟩
  -- Lines 14–16 bound on `A^⊙`: `≤ |Q/U| |Env| + |Env/U| |δ^⊙|`.
  have h1416 : ∑ B ∈ Pup.parts, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
        labelTransCard (upwardLTS A) a ≤
      qQuotU A * A.envSet.card + envQuotU A * totalTransCard (upwardLTS A) := by
    rw [hunion, Finset.sum_union hdisj]
    have hQsum : ∑ B ∈ qBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
          labelTransCard (upwardLTS A) a ≤ qQuotU A * A.envSet.card := by
      calc ∑ B ∈ qBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
              labelTransCard (upwardLTS A) a
          ≤ ∑ _B ∈ qBlocks, A.envSet.card := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            rw [hin_split]
            have h0 : Finset.univ.filter (fun idx : Fin A.maxRank ↦
                Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B) = ∅ := by
              ext idx; simp [hB_q_no_idx B hB idx]
            rw [h0, Finset.sum_empty, add_zero]
            calc ∑ sym ∈ Finset.univ.filter _, labelTransCard (upwardLTS A) (Sum.inl sym)
                ≤ ∑ sym : Γ, labelTransCard (upwardLTS A) (Sum.inl sym) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                    (fun _ _ _ ↦ Nat.zero_le _)
              _ = A.envSet.card := (upward_sym_sums_eq_env A).2.1
        _ = qQuotU A * A.envSet.card := by simp [hqBlocks_card]
    have hEsum : ∑ B ∈ eBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
          labelTransCard (upwardLTS A) a ≤ envQuotU A * totalTransCard (upwardLTS A) := by
      calc ∑ B ∈ eBlocks, ∑ a ∈ inLabelsBlock (upwardLTS A) B,
              labelTransCard (upwardLTS A) a
          ≤ ∑ _B ∈ eBlocks, totalTransCard (upwardLTS A) := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            rw [hin_split]
            have h0 : Finset.univ.filter (fun sym : Γ ↦
                Sum.inl sym ∈ inLabelsBlock (upwardLTS A) B) = ∅ := by
              ext sym; simp [hB_e_no_sym B hB sym]
            rw [h0, Finset.sum_empty, zero_add]
            calc ∑ idx ∈ Finset.univ.filter _, labelTransCard (upwardLTS A) (Sum.inr idx)
                ≤ ∑ _idx ∈ Finset.univ.filter _, totalTransCard (upwardLTS A) :=
                  Finset.sum_le_sum fun idx _ ↦ by
                    rw [totalTransCard_eq_sum]
                    exact Finset.single_le_sum (f := fun a ↦ labelTransCard (upwardLTS A) a)
                      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (Sum.inr idx))
              _ = (Finset.univ.filter (fun idx : Fin A.maxRank ↦
                    Sum.inr idx ∈ inLabelsBlock (upwardLTS A) B)).card *
                    totalTransCard (upwardLTS A) := by simp
              _ ≤ 1 * totalTransCard (upwardLTS A) := Nat.mul_le_mul_right _
                  (upward_block_in_idx_card_le_one A (Finset.mem_filter.mp hB).1)
              _ = totalTransCard (upwardLTS A) := one_mul _
        _ = envQuotU A * totalTransCard (upwardLTS A) := by
            simp [heBlocks_card]
    omega
  -- Lines 17–20 bound on `A^⊙`: `≤ |Q/U| |Env| + |Env/U| |δ^⊙|`.
  have h1720 : ∑ B ∈ Pup.parts,
        ∑ v ∈ relImage (interOut (upwardLTS A) (upwardInit A (maxDownwardSim A))) B,
          inDegree (upwardLTS A) v ≤
      qQuotU A * A.envSet.card + envQuotU A * totalTransCard (upwardLTS A) := by
    rw [hunion, Finset.sum_union hdisj]
    have hQsum : ∑ B ∈ qBlocks,
          ∑ v ∈ relImage (interOut (upwardLTS A) (upwardInit A (maxDownwardSim A))) B,
            inDegree (upwardLTS A) v ≤ qQuotU A * A.envSet.card := by
      calc ∑ B ∈ qBlocks, ∑ v ∈ relImage _ B, inDegree (upwardLTS A) v
          ≤ ∑ _B ∈ qBlocks, A.envSet.card := by
            refine Finset.sum_le_sum fun B hB ↦ ?_
            have hsub : relImage (interOut (upwardLTS A) (upwardInit A (maxDownwardSim A))) B ⊆
                (Finset.univ : Finset Q).image Sum.inl := by
              intro v hv
              obtain ⟨u, huB, huv⟩ := (mem_relImage _ _ _).mp hv
              have hinit := ((interOut_iff _ _ _ _).mp huv).1
              obtain ⟨hBmem, q₀, hq₀B⟩ := Finset.mem_filter.mp hB
              rcases hpure B hBmem with hQ | hE
              · obtain ⟨q, rfl⟩ := hQ u huB
                cases v with
                | inl q' => exact Finset.mem_image.mpr ⟨q', Finset.mem_univ q', rfl⟩
                | inr e' => exact (not_upwardInit_inl_inr A _ q e' hinit).elim
              · obtain ⟨_, h⟩ := hE (Sum.inl q₀) hq₀B; cases h
            calc ∑ v ∈ relImage _ B, inDegree (upwardLTS A) v
                ≤ ∑ v ∈ (Finset.univ : Finset Q).image Sum.inl, inDegree (upwardLTS A) v :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
              _ = ∑ q : Q, inDegree (upwardLTS A) (Sum.inl q) :=
                  Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl.inj h)
              _ = A.envSet.card := (upward_sym_sums_eq_env A).2.2
        _ = qQuotU A * A.envSet.card := by simp [hqBlocks_card]
    have hEsum : ∑ B ∈ eBlocks,
          ∑ v ∈ relImage (interOut (upwardLTS A) (upwardInit A (maxDownwardSim A))) B,
            inDegree (upwardLTS A) v ≤ envQuotU A * totalTransCard (upwardLTS A) := by
      calc ∑ B ∈ eBlocks, ∑ v ∈ relImage _ B, inDegree (upwardLTS A) v
          ≤ ∑ _B ∈ eBlocks, totalTransCard (upwardLTS A) := by
            refine Finset.sum_le_sum fun B _ ↦ ?_
            calc ∑ v ∈ relImage _ B, inDegree (upwardLTS A) v
                ≤ ∑ v : UpwardState A, inDegree (upwardLTS A) v :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    (fun _ _ _ ↦ Nat.zero_le _)
              _ = totalTransCard (upwardLTS A) := sum_inDegree_eq_totalTransCard (upwardLTS A)
        _ = envQuotU A * totalTransCard (upwardLTS A) := by
            simp [heBlocks_card]
    omega
  unfold olrtUpwardSpecializedTime timeU
  rw [Finset.sum_add_distrib]
  dsimp only [Pup, simUp] at h1416 h1720
  have hqenv_le_sp : qQuotU A * A.envSet.card ≤ spaceU A := by unfold spaceU; omega
  omega

/-- **Upward OLRT Space and Time Complexity under `|Q| ≤ |Env|` and `|Q/U| ≤ |Env/U|`**
(`main.tex:950-955`): when `|Q| ≤ |Env|` and `|Q/U| ≤ |Env/U|` (the non-degenerate regime in which
`main.tex:952-953` drops `|Q|` relative to `|Env|` and `|Q/U|^2` relative to `|Env/U|^2`), OLRT
runs in space `O(spaceU A)` and time `O(timeU A)`. -/
theorem upward_olrt_complexity_of_le (A : TreeAutomaton Q Γ)
    (hQE : Fintype.card Q ≤ A.envSet.card) (hQU : qQuotU A ≤ envQuotU A) :
    olrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 4 * spaceU A ∧
    olrtUpwardSpecializedTime A ≤ 8 * timeU A := by
  obtain ⟨hsp, htm⟩ := upward_olrt_complexity A
  have hextra : (A.maxRank + Fintype.card Γ) * Fintype.card Q + qQuotU A ^ 2 ≤ spaceU A := by
    have h1 := Nat.mul_le_mul_left (A.maxRank + Fintype.card Γ) hQE
    have h2 : qQuotU A ^ 2 ≤ envQuotU A ^ 2 := Nat.pow_le_pow_left hQU 2
    unfold spaceU
    omega
  have hsp_le_tm : spaceU A ≤ timeU A := by unfold timeU; omega
  omega

/-- **Upward LRT Comparison Complexity** (`main.tex:962-964`):
under `|Q| ≤ |Env|`, `|Q/U| ≤ |Env/U|`, and `r_m ≤ |Σ|`, LRT on `A^⊙` and `I^⊙` satisfies
`lrtSpaceExpr ≤ 8 * spaceUOld A` and `lrtTimeExpr ≤ 12 * timeUOld A`. -/
theorem upward_lrt_complexity (A : TreeAutomaton Q Γ)
    (hQE : Fintype.card Q ≤ A.envSet.card) (hQU : qQuotU A ≤ envQuotU A)
    (hrm : A.maxRank ≤ Fintype.card Γ) :
    lrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 8 * spaceUOld A ∧
    lrtTimeExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 12 * timeUOld A := by
  have hupCard := (upward_quotient_split A).2.2.2
  have hcard_L : Fintype.card (TreeLabel A) = Fintype.card Γ + A.maxRank := card_treeLabel A
  have hcard_S : Fintype.card (UpwardState A) = Fintype.card Q + A.envSet.card :=
    card_upwardState A
  have hL_le : Fintype.card (TreeLabel A) ≤ 2 * Fintype.card Γ := by omega
  have hS_le : Fintype.card (UpwardState A) ≤ 2 * A.envSet.card := by omega
  have hP_le : upQuotCard A ≤ 2 * envQuotU A := by omega
  have hsp : lrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ 8 * spaceUOld A := by
    rw [lrtSpaceExpr_eq]
    unfold spaceUOld
    change Fintype.card (TreeLabel A) * upQuotCard A * Fintype.card (UpwardState A) ≤ _
    calc Fintype.card (TreeLabel A) * upQuotCard A * Fintype.card (UpwardState A)
        ≤ (2 * Fintype.card Γ) * (2 * envQuotU A) * (2 * A.envSet.card) :=
          Nat.mul_le_mul (Nat.mul_le_mul hL_le hP_le) hS_le
      _ = 8 * (Fintype.card Γ * A.envSet.card * envQuotU A) := by ring
  refine ⟨hsp, ?_⟩
  have htr : upQuotCard A * totalTransCard (upwardLTS A) ≤
      4 * (A.maxRank * A.rules.card * envQuotU A) := by
    calc upQuotCard A * totalTransCard (upwardLTS A)
        ≤ (2 * envQuotU A) * (2 * (A.maxRank * A.rules.card)) :=
          Nat.mul_le_mul hP_le (upward_size_le_maxRank_rules A).2
      _ = 4 * (A.maxRank * A.rules.card * envQuotU A) := by ring
  rw [lrtTimeExpr_eq]
  unfold timeUOld
  rw [← lrtSpaceExpr_eq]
  change upQuotCard A * totalTransCard (upwardLTS A) +
    lrtSpaceExpr (upwardLTS A) (upwardInit A (maxDownwardSim A)) ≤ _
  omega

end UpwardBounds

end Papers.arxiv_2307_04235
