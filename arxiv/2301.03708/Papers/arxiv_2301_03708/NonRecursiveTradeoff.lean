module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arto Salomaa, Kai Salomaa, Taylor J. Smith,
   "Descriptional Complexity of Finite Automata -- Selected Highlights", arXiv:2301.03708,
   https://arxiv.org/abs/2301.03708, DOI: https://doi.org/10.46298/fi.10876. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03708.Defs
public import Mathlib.Computability.Halting

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.Primrec.List

/-!
# Section 2: Non-Recursive Trade-Offs (Theorem 1 / `tatta1`)

Formalization and proof of Theorem 1 of `arXiv:2301.03708` (citing
Hartmanis 1983 and Kutrib 2005), together with a concrete non-vacuity witness instantiating
all hypotheses via the halting problem and Busy-Beaver length thresholds.
-/

public section

namespace Papers.arxiv_2301_03708

/-- Given a finite list `L` of elements each having a witness `b : β`, there is a uniform
upper bound `M : ℕ` on the `Encodable` codes of the witnesses. -/
private theorem exists_bound_of_forall_mem {α β : Type*} [Encodable β] {p : α → β → Prop}
    (L : List α) (h : ∀ a ∈ L, ∃ b : β, p a b) :
    ∃ M : ℕ, ∀ a ∈ L, ∃ k < M, ∃ b ∈ Encodable.decode (α := β) k, p a b := by
  induction L with
  | nil => exact ⟨0, by simp⟩
  | cons a L ih =>
    obtain ⟨b, hb⟩ := h a List.mem_cons_self
    obtain ⟨M, hM⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem a ha')
    refine ⟨max (Encodable.encode b + 1) M, fun a' ha' => ?_⟩
    rcases List.mem_cons.mp ha' with rfl | ha'
    · exact ⟨Encodable.encode b, lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
        b, by simp [Encodable.encodek], hb⟩
    · obtain ⟨k, hk, b', hb', hp⟩ := hM a' ha'
      exact ⟨k, lt_of_lt_of_le hk (le_max_right _ _), b', hb', hp⟩

/-- **Theorem 1 (`tatta1`, Hartmanis 1983 / Kutrib 2005)**:
Let `S₁` and `S₂` be effective descriptional systems for recursive languages with complexity
measures `c₁` and `c₂`. The trade-off between `S₁` and `S₂` is non-recursive if there exist a
descriptional system `S₃`, a property `P` that is not semi-decidable (`¬ REPred`) for languages
represented in `S₃`, and an effective procedure `g : D₃ → D₁` such that for every `r : D₃`,
`S₁.lang (g r)` has a representation in `S₂` if and only if `¬ P (S₃.lang r)`. -/
theorem nonRecursiveTradeoff_of_nonSemiDecidable
    {α α₃ D₁ D₂ D₃ : Type*}
    [Primcodable α] [Primcodable D₁] [Primcodable D₂] [Primcodable D₃]
    {S₁ : DescriptionalSystem α D₁} {S₂ : DescriptionalSystem α D₂}
    {S₃ : DescriptionalSystem α₃ D₃}
    {c₁ : D₁ → ℕ} {c₂ : D₂ → ℕ}
    (hS₁ : S₁.IsEffective) (hS₂ : S₂.IsEffective)
    (hc₁ : Computable c₁) (hc₂ : IsComplexityMeasure c₂)
    {P : Language α₃ → Prop}
    (hP : ¬ REPred fun r : D₃ => P (S₃.lang r))
    {g : D₃ → D₁} (hg : Computable g)
    (hred : ∀ r : D₃, (∃ r₂ : D₂, S₂.lang r₂ = S₁.lang (g r)) ↔ ¬ P (S₃.lang r)) :
    HasNonRecursiveTradeoff S₁ c₁ S₂ c₂ := by
  rw [hasNonRecursiveTradeoff_iff]
  intro f hf hbound
  rw [isTradeoffUpperBound_iff] at hbound
  obtain ⟨_, enumLe₂, henum, henum_iff⟩ := isComplexityMeasure_iff.mp hc₂
  let candList : D₃ → List D₂ := fun r => enumLe₂ (f (c₁ (g r)))
  have hcandList : Computable candList := henum.comp (hf.comp (hc₁.comp hg))
  -- Witness predicate: `k` decodes to a word `w` separating `S₂.lang r₂` from `S₁.lang (g r)`.
  let sepWord : (D₃ × D₂) × ℕ → Prop := fun q =>
    ∃ w ∈ Encodable.decode (α := List α) q.2,
      ¬ (w ∈ S₂.lang q.1.2 ↔ w ∈ S₁.lang (g q.1.1))
  have hsepWord : ComputablePred sepWord := by
    obtain ⟨b₁, hb₁, hpb₁⟩ := ComputablePred.computable_iff.mp
      (DescriptionalSystem.isEffective_iff.mp hS₁)
    obtain ⟨b₂, hb₂, hpb₂⟩ := ComputablePred.computable_iff.mp
      (DescriptionalSystem.isEffective_iff.mp hS₂)
    have hdec : Computable fun q : (D₃ × D₂) × List α =>
        b₂ (q.1.2, q.2) != b₁ (g q.1.1, q.2) := by
      have h2 : Computable fun q : (D₃ × D₂) × List α => b₂ (q.1.2, q.2) :=
        hb₂.comp (Computable.pair (Computable.snd.comp Computable.fst) Computable.snd)
      have h1 : Computable fun q : (D₃ × D₂) × List α => b₁ (g q.1.1, q.2) :=
        hb₁.comp (Computable.pair (hg.comp (Computable.fst.comp Computable.fst)) Computable.snd)
      exact (Computable.cond h2 (Primrec.not.to_comp.comp h1) h1).of_eq fun q => by
        cases b₂ (q.1.2, q.2) <;> cases b₁ (g q.1.1, q.2) <;> rfl
    have hopt : Computable fun q : (D₃ × D₂) × ℕ =>
        ((Encodable.decode (α := List α) q.2).map fun w =>
          b₂ (q.1.2, w) != b₁ (g q.1.1, w)).getD false :=
      Computable.option_getD
        (Computable.option_map (Computable.decode.comp Computable.snd)
          (hdec.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂)
        (Computable.const false)
    refine ComputablePred.computable_iff.mpr ⟨_, hopt, funext fun q => propext ?_⟩
    cases hdw : Encodable.decode (α := List α) q.2 with
    | none => simp [sepWord, hdw]
    | some w =>
      have heq1 : (w ∈ S₁.lang (g q.1.1)) = (b₁ (g q.1.1, w) = true) := congrFun hpb₁ (g q.1.1, w)
      have heq2 : (w ∈ S₂.lang q.1.2) = (b₂ (q.1.2, w) = true) := congrFun hpb₂ (q.1.2, w)
      simp only [sepWord, hdw, Option.mem_def, Option.some.injEq, exists_eq_left',
        Option.map_some, Option.getD_some, heq1, heq2, bne_iff_ne, ne_eq]
      cases b₂ (q.1.2, w) <;> cases b₁ (g q.1.1, w) <;> simp
  -- Existential search over `k < M` for each candidate `r₂`.
  have hsepLt : ComputablePred fun p : (D₃ × ℕ) × D₂ =>
      ∃ k < p.1.2, sepWord ((p.1.1, p.2), k) := by
    have hcomp : ComputablePred fun q : ((D₃ × ℕ) × D₂) × ℕ =>
        sepWord ((q.1.1.1, q.1.2), q.2) :=
      hsepWord.comp (Computable.pair
        (Computable.pair (Computable.fst.comp (Computable.fst.comp Computable.fst))
          (Computable.snd.comp Computable.fst))
        Computable.snd)
    exact ComputablePred.exists_lt
      (p := fun (p : (D₃ × ℕ) × D₂) (k : ℕ) => sepWord ((p.1.1, p.2), k)) hcomp
      (Computable.snd.comp Computable.fst)
  -- Universal quantification over the computable finite list `candList r`.
  have hsepAll : ComputablePred fun p : D₃ × ℕ =>
      ∀ r₂ ∈ candList p.1, ∃ k < p.2, sepWord ((p.1, r₂), k) := by
    have hneg := (ComputablePred.exists_mem_list
      (p := fun (p : D₃ × ℕ) (r₂ : D₂) => ¬ ∃ k < p.2, sepWord ((p.1, r₂), k))
      hsepLt.not (hcandList.comp Computable.fst)).not
    refine hneg.of_eq fun p => ?_
    simp
  -- Projecting `∃ M` shows `fun r => P (S₃.lang r)` is recursively enumerable.
  have hre : REPred fun r : D₃ => ∃ M : ℕ, ∀ r₂ ∈ candList r,
      ∃ k < M, sepWord ((r, r₂), k) :=
    ComputablePred.rePred_exists (p := fun (r : D₃) (M : ℕ) =>
      ∀ r₂ ∈ candList r, ∃ k < M, sepWord ((r, r₂), k)) hsepAll
  apply hP
  refine hre.of_eq fun r => ?_
  constructor
  · rintro ⟨M, hM⟩
    by_contra hnotP
    obtain ⟨r₂, hr₂eq⟩ := (hred r).mpr hnotP
    obtain ⟨r₂', hr₂'eq, hr₂'le⟩ := hbound (g r) ⟨r₂, hr₂eq⟩
    have hr₂'mem : r₂' ∈ candList r := (henum_iff _ _).mpr hr₂'le
    obtain ⟨k, _, w, _, hdiff⟩ := hM r₂' hr₂'mem
    exact hdiff (by rw [hr₂'eq])
  · intro hPr
    have hall : ∀ r₂ ∈ candList r, ∃ w : List α, ¬ (w ∈ S₂.lang r₂ ↔ w ∈ S₁.lang (g r)) := by
      intro r₂ _
      by_contra hno
      push Not at hno
      have heq : S₂.lang r₂ = S₁.lang (g r) := by
        ext w
        exact hno w
      exact (hred r).mp ⟨r₂, heq⟩ hPr
    obtain ⟨M, hM⟩ := exists_bound_of_forall_mem (candList r) hall
    exact ⟨M, fun r₂ hr₂ => hM r₂ hr₂⟩

/-! ### Non-Vacuity Witness (Halting Problem / Busy-Beaver Trade-Off) -/

/-- Effective descriptional system `S₁` of halting-threshold languages indexed by
`Nat.Partrec.Code`: a word `w : List Bool` is accepted iff code `c` halts on `0` within
`w.length` steps. -/
private def haltingThresholdSystem : DescriptionalSystem Bool Nat.Partrec.Code where
  lang c := {w : List Bool | (c.evaln w.length 0).isSome}

/-- Effective descriptional system `S₂` of nonempty length-threshold languages `{w | k ≤ w.length}`
indexed by `k : ℕ`. -/
private def lengthThresholdSystem : DescriptionalSystem Bool ℕ where
  lang k := {w : List Bool | k ≤ w.length}

/-- Unconditional non-degenerate non-vacuity witness for Theorem 1 (`tatta1`): all hypotheses are
jointly inhabited by concrete effective descriptional systems over `Bool` (`S₁ = S₃` via
`Nat.Partrec.Code` halting-time languages and `S₂` via length thresholds), yielding a genuine
non-recursive trade-off. -/
theorem nonRecursiveTradeoff_nonvacuous :
    ∃ (S₁ : DescriptionalSystem Bool Nat.Partrec.Code)
      (S₂ : DescriptionalSystem Bool ℕ)
      (c₁ : Nat.Partrec.Code → ℕ) (c₂ : ℕ → ℕ)
      (P : Language Bool → Prop) (g : Nat.Partrec.Code → Nat.Partrec.Code),
      S₁.IsEffective ∧ S₂.IsEffective ∧
      IsComplexityMeasure c₁ ∧ IsComplexityMeasure c₂ ∧
      (¬ REPred fun r => P (S₁.lang r)) ∧
      Computable g ∧
      (∀ r, (∃ r₂, S₂.lang r₂ = S₁.lang (g r)) ↔ ¬ P (S₁.lang r)) ∧
      HasNonRecursiveTradeoff S₁ c₁ S₂ c₂ := by
  have hS₁ : haltingThresholdSystem.IsEffective := by
    rw [DescriptionalSystem.isEffective_iff]
    have hcomp : Computable fun p : Nat.Partrec.Code × List Bool =>
        (p.1.evaln p.2.length 0).isSome :=
      Primrec.option_isSome.to_comp.comp
        (Nat.Partrec.Code.primrec_evaln.to_comp.comp
          (Computable.pair
            (Computable.pair (Computable.list_length.comp Computable.snd) Computable.fst)
            (Computable.const 0)))
    exact ComputablePred.computable_iff.mpr ⟨_, hcomp, funext fun p => rfl⟩
  have hS₂ : lengthThresholdSystem.IsEffective := by
    rw [DescriptionalSystem.isEffective_iff]
    have hcomp : Computable fun p : ℕ × List Bool => decide (p.1 ≤ p.2.length) :=
      Primrec.nat_le.decide.to_comp.comp Computable.fst
        (Computable.list_length.comp Computable.snd)
    exact ComputablePred.computable_iff.mpr ⟨_, hcomp, funext fun p => by
      change (p.1 ≤ p.2.length) = (decide (p.1 ≤ p.2.length) = true)
      simp⟩
  have hc₁ : IsComplexityMeasure (Encodable.encode : Nat.Partrec.Code → ℕ) := by
    rw [isComplexityMeasure_iff]
    refine ⟨Computable.encode, fun n =>
      (List.range (n + 1)).map (Denumerable.ofNat Nat.Partrec.Code), ?_, ?_⟩
    · have hmap : Primrec fun n : ℕ =>
          (List.range (n + 1)).map (Denumerable.ofNat Nat.Partrec.Code) :=
        Primrec.list_map (Primrec.list_range.comp Primrec.succ)
          ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.snd)
      exact hmap.to_comp
    · intro n c
      simp only [List.mem_map, List.mem_range, Nat.lt_succ_iff]
      constructor
      · rintro ⟨k, hk, rfl⟩
        simpa [Denumerable.encode_ofNat] using hk
      · intro hle
        exact ⟨Encodable.encode c, hle, Denumerable.ofNat_encode c⟩
  have hc₂ : IsComplexityMeasure (id : ℕ → ℕ) :=
    isComplexityMeasure_iff.mpr ⟨Computable.id, fun n => List.range (n + 1),
      (Primrec.list_range.comp Primrec.succ).to_comp, fun n k => by simp⟩
  have hzero_iff : ∀ c : Nat.Partrec.Code,
      haltingThresholdSystem.lang c = (0 : Language Bool) ↔ ¬ (c.eval 0).Dom := by
    intro c
    constructor
    · intro hempty hdom
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      have hmem : List.replicate k true ∈ haltingThresholdSystem.lang c := by
        change (c.evaln (List.replicate k true).length 0).isSome = true
        rw [List.length_replicate]
        exact Option.isSome_iff_exists.mpr ⟨y, hk⟩
      rw [hempty] at hmem
      exact hmem
    · intro hndom
      ext w
      change (c.evaln w.length 0).isSome = true ↔ False
      simp only [iff_false]
      intro hsome
      rcases Option.isSome_iff_exists.mp hsome with ⟨y, hy⟩
      exact hndom (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩)
  have hP : ¬ REPred fun c : Nat.Partrec.Code =>
      haltingThresholdSystem.lang c = (0 : Language Bool) := by
    intro hre
    exact ComputablePred.halting_problem_not_re 0 (hre.of_eq hzero_iff)
  have hred : ∀ c : Nat.Partrec.Code,
      (∃ k : ℕ, lengthThresholdSystem.lang k = haltingThresholdSystem.lang c) ↔
        ¬ (haltingThresholdSystem.lang c = (0 : Language Bool)) := by
    intro c
    constructor
    · rintro ⟨k, hkeq⟩ hempty
      have hmem : List.replicate k true ∈ lengthThresholdSystem.lang k := by
        change k ≤ (List.replicate k true).length
        simp
      rw [hkeq, hempty] at hmem
      exact hmem
    · intro hne
      have hdom : (c.eval 0).Dom := by
        by_contra hndom
        exact hne ((hzero_iff c).mpr hndom)
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
      have hex : ∃ k : ℕ, (c.evaln k 0).isSome := by
        obtain ⟨k, hk⟩ := Nat.Partrec.Code.evaln_complete.mp hy
        exact ⟨k, Option.isSome_iff_exists.mpr ⟨y, hk⟩⟩
      classical
      let k₀ := Nat.find hex
      refine ⟨k₀, ?_⟩
      ext w
      change k₀ ≤ w.length ↔ (c.evaln w.length 0).isSome = true
      constructor
      · intro hle
        have hspec : (c.evaln k₀ 0).isSome := Nat.find_spec hex
        rcases Option.isSome_iff_exists.mp hspec with ⟨y', hy'⟩
        exact Option.isSome_iff_exists.mpr ⟨y', Nat.Partrec.Code.evaln_mono hle hy'⟩
      · intro hsome
        exact Nat.find_min' hex hsome
  exact ⟨haltingThresholdSystem, lengthThresholdSystem, Encodable.encode, id,
    fun L => L = (0 : Language Bool), id,
    hS₁, hS₂, hc₁, hc₂, hP, Computable.id, hred,
    nonRecursiveTradeoff_of_nonSemiDecidable (S₃ := haltingThresholdSystem)
      (P := fun L => L = (0 : Language Bool))
      hS₁ hS₂ (isComplexityMeasure_iff.mp hc₁).1 hc₂ hP Computable.id hred⟩

end Papers.arxiv_2301_03708
