module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balder ten Cate, Maurice Funk, Jean
   Christoph Jung, Carsten Lutz, "Extremal Fitting CQs do not Generalize", arXiv:2312.03407,
   https://arxiv.org/abs/2312.03407. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03407.PACLearning
public import Papers.arxiv_2312_03407.PathDuality
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi

/-!
# Most-General Fittings Preclude Sample-Efficient PAC Learning

This module formalizes Section 3 of ten Cate, Funk, Jung, and Lutz, *Extremal Fitting CQs do not
Generalize* (`arXiv:2312.03407`), including Figure 1 (`fig:example`), the join-duality Claim, and
Theorem 4 (`thm:most-general-not-sample-efficient`), together with its corollaries for weakly
most-general fitting algorithms and multi-arity CQ algorithms.

## Main definitions

* `Papers.arxiv_2312_03407.MGRel`, `mgSchema`: the three-symbol schema `{A, B, R}` of Section 3.
* `Papers.arxiv_2312_03407.mgTargetPath`, `mgTargetCQ`, `mgPosExample`: the target path CQ `q_T`
  of length `n` and its canonical positive example `(I_{q_T}, x₀)`.
* `Papers.arxiv_2312_03407.mgBranchPath`, `mgNegExample`: the `2ⁿ` branch path queries `q ∈ S`
  and their relativized dual negative examples `(D_q, a_q)`.
* `Papers.arxiv_2312_03407.mgJoinExample`, `mgEmptyCQ`: the join query `q_{S'}` for nonempty
  `S' ⊆ S`, and the safe strongly most-general fitting `q*(y₀) :- R(y₀, y₁)` for `S' = ∅`.
* `Papers.arxiv_2312_03407.mgDist`: the hard distribution `P` assigning weight `1/2` to
  `(I_{q_T}, x₀)` and `1/2^{n+1}` to each `(D_q, a_q)`.

## Main results

* `Papers.arxiv_2312_03407.figure1_example`: concrete verification of Figure 1 (`fig:example`,
  `n = 2`), including the relativized homomorphism duality and exact cardinality `7` of `adom(D_q)`.
* `Papers.arxiv_2312_03407.mgJoin_isHomDuality`: the Section 3 Claim that
  `({(I_{q_{S'}}, y₀)}, {(D_q, a_q) | q ∈ S'})` is a homomorphism duality relative to
  `(I_{q_T}, x₀)`.
* `Papers.arxiv_2312_03407.strongly_most_general_not_sample_efficient_pac`: **Theorem 4**
  (`thm:most-general-not-sample-efficient`) — no unary fitting algorithm that always produces a
  strongly most-general fitting CQ (when it exists) is a sample-efficient PAC learning algorithm.
* `Papers.arxiv_2312_03407.weakly_most_general_not_sample_efficient_pac`: corollary for weakly
  most-general fitting algorithms (Section 2.2 / Section 3).
* `Papers.arxiv_2312_03407.strongly_most_general_not_sample_efficient_pac_all_arities` and
  `Papers.arxiv_2312_03407.weakly_most_general_not_sample_efficient_pac_all_arities`: multi-arity
  versions.
-/

public section

namespace Papers.arxiv_2312_03407

open MeasureTheory
open scoped ENNReal NNReal

section SchemaAndExamples

/-- Relation symbols `{A, B, R}` used in Section 3 (Theorem 4 and Figure 1). -/
inductive MGRel : Type
  | A
  | B
  | R
  deriving DecidableEq

instance instFintypeMGRel : Fintype MGRel :=
  ⟨{.A, .B, .R}, fun r ↦ by cases r <;> simp⟩

/-- The Section 3 schema containing unary symbols `A`, `B` and binary symbol `R`. -/
abbrev mgSchema : Schema.{0} where
  Rel := MGRel
  arity
    | .A => 1
    | .B => 1
    | .R => 2

theorem mgSchema_size : mgSchema.size = 7 := by
  rw [Schema.size_eq_sum]
  change ∑ r : MGRel, (mgSchema.arity r + 1) = 7
  rfl

/-- Maps `false ↦ A` and `true ↦ B` for indexing the `2ⁿ` branch queries in `S`. -/
def mgChoiceRel (b : Bool) : MGRel := if b then .B else .A

private theorem mgChoiceRel_arity (b : Bool) : mgSchema.arity (mgChoiceRel b) = 1 := by
  cases b <;> rfl

private theorem mgChoiceRel_injective : Function.Injective mgChoiceRel := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp [mgChoiceRel] at h ⊢

/-- Target path presentation of `q_T` of length `n`: `R`-path of length `n` with both `A` and `B`
at every non-root vertex `1, ..., n`. -/
def mgTargetPath (n : ℕ) (hn : 0 < n) : PathPresentation mgSchema ℕ where
  len := n
  len_pos := hn
  verts := fun i ↦ i.val
  verts_injective := fun _ _ h ↦ Fin.ext h
  edgeRel := fun _ ↦ .R
  edgeRel_arity := fun _ ↦ rfl
  unaryPreds := fun _ ↦ {MGRel.A, MGRel.B}
  unaryPreds_arity := fun _ P hP ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl <;> rfl

theorem mgTargetPath_size (n : ℕ) (hn : 0 < n) :
    (mgTargetPath n hn).toInstance.size = 3 * n := by
  rw [(mgTargetPath n hn).size_eq]
  have h2 : ({MGRel.A, MGRel.B} : Finset MGRel).card = 2 := by decide
  have hsum : ∑ i : Fin (mgTargetPath n hn).len,
      ((mgTargetPath n hn).unaryPreds i).card = 2 * n := by
    change ∑ _i : Fin n, ({MGRel.A, MGRel.B} : Finset MGRel).card = 2 * n
    rw [Finset.sum_const_nat (fun _ _ ↦ h2), Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsum]
  change n + 2 * n = 3 * n
  omega

/-- Positive example `(I_{q_T}, x₀)` of Section 3. -/
noncomputable def mgPosExample (n : ℕ) (hn : 0 < n) : DataExample mgSchema ℕ 1 :=
  (mgTargetPath n hn).toExample

/-- Target unary CQ `q_T` of Section 3. -/
noncomputable def mgTargetCQ (n : ℕ) (hn : 0 < n) : ConjunctiveQuery mgSchema ℕ 1 :=
  (mgPosExample n hn).canonicalCQ

theorem mgPosExample_size (n : ℕ) (hn : 0 < n) : (mgPosExample n hn).inst.size = 3 * n := by
  rw [mgPosExample, PathPresentation.toExample_inst, mgTargetPath_size]

theorem mgTargetCQ_size (n : ℕ) (hn : 0 < n) : (mgTargetCQ n hn).size = 3 * n := by
  rw [mgTargetCQ, DataExample.canonicalCQ_size, mgPosExample_size]

theorem mgTargetCQ_eval_pos (n : ℕ) (hn : 0 < n) :
    (mgTargetCQ n hn).Eval (mgPosExample n hn).inst (mgPosExample n hn).tuple := by
  rw [mgTargetCQ, DataExample.canonicalCQ_eval_iff_hom]
  exact DataExample.Hom.refl _

/-- Branch path presentation of `q_α ∈ S` (`α : Fin n → Bool`): `R`-path of length `n` with
`A(y_{i+1})` when `α i = false` and `B(y_{i+1})` when `α i = true`. -/
def mgBranchPath (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) : PathPresentation mgSchema ℕ where
  len := n
  len_pos := hn
  verts := fun i ↦ i.val
  verts_injective := fun _ _ h ↦ Fin.ext h
  edgeRel := fun _ ↦ .R
  edgeRel_arity := fun _ ↦ rfl
  unaryPreds := fun i ↦ {mgChoiceRel (α i)}
  unaryPreds_arity := fun i P hP ↦ by
    rw [Finset.mem_singleton.1 hP]
    exact mgChoiceRel_arity (α i)

theorem mgBranchPath_size (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    (mgBranchPath n hn α).toInstance.size = 2 * n := by
  rw [(mgBranchPath n hn α).size_eq]
  have hsum : ∑ i : Fin (mgBranchPath n hn α).len,
      ((mgBranchPath n hn α).unaryPreds i).card = n := by
    change ∑ i : Fin n, ({mgChoiceRel (α i)} : Finset MGRel).card = n
    rw [Finset.sum_const_nat (fun _ _ ↦ Finset.card_singleton _), Finset.card_univ,
      Fintype.card_fin, mul_one]
  rw [hsum]
  change n + n = 2 * n
  omega

theorem mgBranchPath_hom_target (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    (mgBranchPath n hn α).toExample.Hom (mgPosExample n hn) := by
  refine (path_hom_iff _ _).2 ⟨le_rfl, fun _ ↦ rfl, fun i P hP ↦ ?_⟩
  change P ∈ ({mgChoiceRel (α i)} : Finset MGRel) at hP
  rw [Finset.mem_singleton.1 hP]
  change mgChoiceRel (α i) ∈ ({MGRel.A, MGRel.B} : Finset MGRel)
  cases α i <;> simp [mgChoiceRel]

theorem mgBranchPath_hom_iff (n : ℕ) (hn : 0 < n) (α β : Fin n → Bool) :
    (mgBranchPath n hn α).toExample.Hom (mgBranchPath n hn β).toExample ↔ α = β := by
  constructor
  · intro h
    obtain ⟨_, _, hun⟩ := (path_hom_iff _ _).1 h
    funext i
    have hmem : mgChoiceRel (α i) ∈ (mgBranchPath n hn β).unaryPreds i :=
      hun i (Finset.mem_singleton_self _)
    exact mgChoiceRel_injective (Finset.mem_singleton.1 hmem)
  · rintro rfl
    exact DataExample.Hom.refl _

private theorem mgBranchPath_hne (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    1 < (mgBranchPath n hn α).len ∨
      ((mgBranchPath n hn α).unaryPreds ⟨0, (mgBranchPath n hn α).len_pos⟩).Nonempty :=
  Or.inr ⟨mgChoiceRel (α ⟨0, hn⟩), Finset.mem_singleton_self _⟩

/-- The core Lemma 1 dual `(D_q, a_q)` of `mgBranchPath n hn α` relative to `mgTargetPath n hn`
prior to reindexing into `ℕ`. -/
noncomputable def mgNegCoreExample (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    DataExample mgSchema (Fin (n + 1) × DualTag mgSchema) 1 :=
  DualTag.pathDualCoreExample (mgBranchPath n hn α) (mgTargetPath n hn) (mgBranchPath_hne n hn α)

/-- **Figure 1** (`fig:example`): For `n = 2` and `I_q` labeled by `A(y₁), B(y₂)` relative to
`I_{q_T}` labeled by `A, B` at `x₁, x₂`, the Lemma 1 construction `D_q` yields a relativized
homomorphism duality relative to `(I_{q_T}, x₀)` with `|D_q| ≤ 3·2·(2·2+1)² = 150` and active
domain of size `7` (matching the 7 vertices in Figure 1). -/
theorem figure1_example :
    let α : Fin 2 → Bool := fun i ↦ decide (i.val = 1)
    let eI := (mgBranchPath 2 (by omega) α).toExample
    let eJ := (mgTargetPath 2 (by omega)).toExample
    let eD := mgNegCoreExample 2 (by omega) α
    IsPathExample eI ∧ IsPathExample eJ ∧
      IsHomDualityRelativeTo eJ {eI} {eD} ∧
      eD.inst.size ≤ 150 ∧
      ∃ V7 : Finset (Fin 3 × DualTag mgSchema),
        V7.card = 7 ∧ ∀ x, x ∈ eD.inst.adom ↔ x ∈ V7 := by
  intro α eI eJ eD
  refine ⟨IsPathExample.of_presentation _, IsPathExample.of_presentation _,
    DualTag.pathDualCoreExample_isHomDuality _ _ (mgBranchPath_hom_target 2 (by omega) α) _,
    ?_, ?_⟩
  · have hle := DualTag.dualInstance_size_le (mgBranchPath 2 (by omega) α)
      (mgTargetPath 2 (by omega))
    rw [mgTargetPath_size, mgBranchPath_size] at hle
    have h150 : 3 * 2 * (2 * 2 + 1) ^ 2 = 150 := by decide
    rw [h150] at hle
    change (mgNegCoreExample 2 (by omega) α).inst.size ≤ 150
    rw [mgNegCoreExample, DualTag.pathDualCoreExample_inst]
    exact hle
  · classical
    let pI := mgBranchPath 2 (by omega) α
    let pJ := mgTargetPath 2 (by omega)
    have hlenI : pI.len = 2 := rfl
    have hlenJ : pJ.len = 2 := rfl
    let V7 : Finset (Fin 3 × DualTag mgSchema) :=
      {(0, .dummy), (0, .nextEdge 0),
       (1, .prevEdge 1), (1, .nextEdge 1), (1, .unary 1 MGRel.A),
       (2, .prevEdge 2), (2, .unary 2 MGRel.B)}
    refine ⟨V7, by simp [V7], fun ⟨i, t⟩ ↦ ?_⟩
    simp only [eD, mgNegCoreExample, DualTag.pathDualCoreExample_inst]
    change (i, t) ∈ (DualTag.dualInstance pI pJ).adom ↔ (i, t) ∈ V7
    constructor
    · intro ha
      obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 ha
      have hvalid : t ∈ DualTag.validTags pI i.val := by
        rcases (DualTag.mem_dualInstance_facts_iff pI pJ).1 hf with
            ⟨j, t1, t2, ht1, ht2, _, rfl⟩ | ⟨j, P, hP, t', ht', _, rfl⟩
        · simp only [binaryFact_args] at hfl
          split_ifs at hfl with hl0
          · have hiEq : i = j.castSucc := congrArg Prod.fst hfl.symm
            have htEq : t = t1 := congrArg Prod.snd hfl.symm
            rw [hiEq, htEq]; exact ht1
          · have hiEq : i = j.succ := congrArg Prod.fst hfl.symm
            have htEq : t = t2 := congrArg Prod.snd hfl.symm
            rw [hiEq, htEq]; exact ht2
        · simp only [unaryFact_args] at hfl
          have hiEq : i = j.succ := congrArg Prod.fst hfl.symm
          have htEq : t = t' := congrArg Prod.snd hfl.symm
          rw [hiEq, htEq]; exact ht'
      fin_cases i
      · rcases (DualTag.mem_validTags_zero_iff pI).1 hvalid with rfl | rfl <;> simp [V7]
      · rcases (DualTag.mem_validTags_mid_iff pI (by decide) (by rw [hlenI]; decide)).1 hvalid with
            rfl | rfl | ⟨P, hP, rfl⟩
        · simp [V7]
        · simp [V7]
        · change P ∈ ({mgChoiceRel (α 0)} : Finset MGRel) at hP
          rw [Finset.mem_singleton.1 hP]
          simp [V7, α, mgChoiceRel]
      · have hv2 : t ∈ DualTag.validTags pI pI.len := by simpa [hlenI] using hvalid
        rcases (DualTag.mem_validTags_len_iff pI).1 hv2 with rfl | ⟨P, hP, rfl⟩
        · simp [V7, hlenI]
        · change P ∈ ({mgChoiceRel (α 1)} : Finset MGRel) at hP
          rw [Finset.mem_singleton.1 hP]
          simp [V7, hlenI, α, mgChoiceRel]
    · intro hmem
      have hEdge : ∀ (j : Fin pJ.len) (t1 t2 : DualTag mgSchema),
          t1 ∈ DualTag.validTags pI j.val → t2 ∈ DualTag.validTags pI (j.val + 1) →
          ¬ (j.val < pI.len ∧ t1 = .nextEdge j.val ∧ t2 = .prevEdge (j.val + 1)) →
          binaryFact (pJ.edgeRel j) (pJ.edgeRel_arity j) (j.castSucc, t1) (j.succ, t2) ∈
            (DualTag.dualInstance pI pJ).facts :=
        fun j t1 t2 ht1 ht2 hok ↦
          (DualTag.mem_dualInstance_facts_iff pI pJ).2 (Or.inl ⟨j, t1, t2, ht1, ht2, hok, rfl⟩)
      have h0d : DualTag.dummy ∈ DualTag.validTags pI 0 :=
        (DualTag.mem_validTags_zero_iff pI).2 (Or.inl rfl)
      have h0n : DualTag.nextEdge 0 ∈ DualTag.validTags pI 0 :=
        (DualTag.mem_validTags_zero_iff pI).2 (Or.inr rfl)
      have h1p : DualTag.prevEdge 1 ∈ DualTag.validTags pI 1 :=
        (DualTag.mem_validTags_mid_iff pI (by omega) (by rw [hlenI]; omega)).2 (Or.inl rfl)
      have h1n : DualTag.nextEdge 1 ∈ DualTag.validTags pI 1 :=
        (DualTag.mem_validTags_mid_iff pI (by omega) (by rw [hlenI]; omega)).2 (Or.inr (Or.inl rfl))
      have h1A : DualTag.unary 1 MGRel.A ∈ DualTag.validTags pI 1 :=
        (DualTag.mem_validTags_mid_iff pI (by omega) (by rw [hlenI]; omega)).2
          (Or.inr (Or.inr ⟨MGRel.A, by simp [pI, mgBranchPath, α, mgChoiceRel], rfl⟩))
      have h2p : DualTag.prevEdge 2 ∈ DualTag.validTags pI 2 := by
        rw [← hlenI]; exact (DualTag.mem_validTags_len_iff pI).2 (Or.inl rfl)
      have h2B : DualTag.unary 2 MGRel.B ∈ DualTag.validTags pI 2 := by
        rw [← hlenI]
        exact (DualTag.mem_validTags_len_iff pI).2
          (Or.inr ⟨MGRel.B, by simp [pI, mgBranchPath, α, mgChoiceRel], rfl⟩)
      let j0 : Fin pJ.len := ⟨0, by rw [hlenJ]; omega⟩
      let j1 : Fin pJ.len := ⟨1, by rw [hlenJ]; omega⟩
      simp only [V7, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact binaryFact_fst_mem_adom
          (hEdge j0 .dummy (.prevEdge 1) h0d h1p (by rintro ⟨_, h, _⟩; cases h))
      · exact binaryFact_fst_mem_adom
          (hEdge j0 (.nextEdge 0) (.nextEdge 1) h0n h1n (by rintro ⟨_, _, h⟩; cases h))
      · exact binaryFact_snd_mem_adom
          (hEdge j0 .dummy (.prevEdge 1) h0d h1p (by rintro ⟨_, h, _⟩; cases h))
      · exact binaryFact_snd_mem_adom
          (hEdge j0 (.nextEdge 0) (.nextEdge 1) h0n h1n (by rintro ⟨_, _, h⟩; cases h))
      · exact binaryFact_snd_mem_adom
          (hEdge j0 .dummy (.unary 1 MGRel.A) h0d h1A (by rintro ⟨_, h, _⟩; cases h))
      · exact binaryFact_snd_mem_adom
          (hEdge j1 (.prevEdge 1) (.prevEdge 2) h1p h2p (by rintro ⟨_, h, _⟩; cases h))
      · exact binaryFact_snd_mem_adom
          (hEdge j1 (.prevEdge 1) (.unary 2 MGRel.B) h1p h2B (by rintro ⟨_, h, _⟩; cases h))

/-- Negative example `(D_q, a_q)` over `ℕ`, obtained by reindexing `mgNegCoreExample` into `ℕ`. -/
noncomputable def mgNegExample (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    DataExample mgSchema ℕ 1 :=
  (mgNegCoreExample n hn α).exists_iso_nat.choose

private theorem mgNegExample_spec (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    (mgNegExample n hn α).inst.size = (mgNegCoreExample n hn α).inst.size ∧
      (mgNegCoreExample n hn α).HomEquiv (mgNegExample n hn α) :=
  (mgNegCoreExample n hn α).exists_iso_nat.choose_spec

theorem mgNegExample_size_le (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    (mgNegExample n hn α).inst.size ≤ 3 * n * (2 * n + 1) ^ 2 := by
  rw [(mgNegExample_spec n hn α).1, mgNegCoreExample, DualTag.pathDualCoreExample_inst]
  have hle := DualTag.dualInstance_size_le (mgBranchPath n hn α) (mgTargetPath n hn)
  rw [mgTargetPath_size, mgBranchPath_size] at hle
  exact hle

theorem mgNegExample_hom_pos (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    (mgNegExample n hn α).Hom (mgPosExample n hn) :=
  (mgNegExample_spec n hn α).2.mpr.trans
    (DualTag.pathDualCoreExample_hom_target (mgBranchPath n hn α) (mgTargetPath n hn) _)

theorem mgNegExample_isHomDuality (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    IsHomDualityRelativeTo (mgPosExample n hn)
      {(mgBranchPath n hn α).toExample} {mgNegExample n hn α} := by
  have hcore := DualTag.pathDualCoreExample_isHomDuality (mgBranchPath n hn α)
    (mgTargetPath n hn) (mgBranchPath_hom_target n hn α) (mgBranchPath_hne n hn α)
  have hIso := (mgNegExample_spec n hn α).2
  refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
  refine (hcore.iff_of_hom he'J).trans ⟨fun hno d hd he'd ↦ ?_, fun hno d hd he'd ↦ ?_⟩
  · rw [Finset.mem_singleton.1 hd] at he'd
    exact hno _ (Finset.mem_singleton_self _) (he'd.trans hIso.mpr)
  · rw [Finset.mem_singleton.1 hd] at he'd
    exact hno _ (Finset.mem_singleton_self _) (he'd.trans hIso.mp)

theorem mgNegExample_not_eval (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    ¬ (mgTargetCQ n hn).Eval (mgNegExample n hn α).inst (mgNegExample n hn α).tuple := by
  rw [mgTargetCQ, DataExample.canonicalCQ_eval_iff_hom]
  intro hpos
  have hdual := (mgNegExample_isHomDuality n hn α).iff_of_hom (DataExample.Hom.refl _)
  have hno := hdual.1 ⟨_, Finset.mem_singleton_self _, mgBranchPath_hom_target n hn α⟩
  exact hno _ (Finset.mem_singleton_self _) hpos

theorem mgNegExample_ne_pos (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    mgNegExample n hn α ≠ mgPosExample n hn := by
  intro h
  have hev := mgTargetCQ_eval_pos n hn
  rw [← h] at hev
  exact mgNegExample_not_eval n hn α hev

theorem mgBranchPath_hom_neg_iff (n : ℕ) (hn : 0 < n) (α β : Fin n → Bool) :
    (mgBranchPath n hn α).toExample.Hom (mgNegExample n hn β) ↔ α ≠ β := by
  have hdual := (mgNegExample_isHomDuality n hn β).iff_of_hom (mgBranchPath_hom_target n hn α)
  constructor
  · intro h rfl
    have hno := hdual.1 ⟨_, Finset.mem_singleton_self _, DataExample.Hom.refl _⟩
    exact hno _ (Finset.mem_singleton_self _) h
  · intro hne
    by_contra hnot
    obtain ⟨f, hf, hfb⟩ := hdual.2 fun d hd he'd ↦ by
      rw [Finset.mem_singleton.1 hd] at he'd
      exact hnot he'd
    rw [Finset.mem_singleton.1 hf] at hfb
    exact hne ((mgBranchPath_hom_iff n hn β α).1 hfb).symm

theorem mgNegExample_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (mgNegExample n hn) := by
  intro α β hEq
  by_contra hne
  have h1 : (mgBranchPath n hn α).toExample.Hom (mgNegExample n hn β) :=
    (mgBranchPath_hom_neg_iff n hn α β).2 hne
  rw [← hEq] at h1
  exact (mgBranchPath_hom_neg_iff n hn α α).1 h1 rfl

end SchemaAndExamples

section JoinQueryAndClaim

/-- Vertex map embedding branch `α` into the disjoint-existential-variable join `Option ((Fin n →
Bool) × Fin n)` sharing root `none`. -/
private def mgJoinVert {n : ℕ} (α : Fin n → Bool) (j : Fin (n + 1)) :
    Option ((Fin n → Bool) × Fin n) :=
  if h : j.val = 0 then none else some (α, ⟨j.val - 1, by omega⟩)

private theorem mgJoinVert_zero {n : ℕ} (α : Fin n → Bool) :
    mgJoinVert α 0 = none := by
  simp [mgJoinVert]

private theorem mgJoinVert_succ {n : ℕ} (α : Fin n → Bool) (i : Fin n) :
    mgJoinVert α i.succ = some (α, i) := by
  simp [mgJoinVert]

/-- The database instance `I_{q_{S'}}` joining all branches `q_α` (`α ∈ S'`) at shared root
`none` with disjoint existential variables `some (α, i)`. -/
def mgJoinInstance {n : ℕ} (S' : Finset (Fin n → Bool)) :
    DatabaseInstance mgSchema (Option ((Fin n → Bool) × Fin n)) :=
  ⟨S'.biUnion fun α ↦
    (Finset.univ.image fun i : Fin n ↦
      binaryFact (S := mgSchema) .R rfl (mgJoinVert α i.castSucc) (mgJoinVert α i.succ)) ∪
    (Finset.univ.image fun i : Fin n ↦
      unaryFact (S := mgSchema) (mgChoiceRel (α i)) (mgChoiceRel_arity (α i)) (some (α, i)))⟩

private theorem mem_mgJoinInstance_facts_iff {n : ℕ} (S' : Finset (Fin n → Bool))
    (f : Fact mgSchema (Option ((Fin n → Bool) × Fin n))) :
    f ∈ (mgJoinInstance S').facts ↔
      (∃ α ∈ S', ∃ i : Fin n,
        f = binaryFact (S := mgSchema) .R rfl (mgJoinVert α i.castSucc) (mgJoinVert α i.succ)) ∨
      (∃ α ∈ S', ∃ i : Fin n,
        f = unaryFact (S := mgSchema) (mgChoiceRel (α i))
          (mgChoiceRel_arity (α i)) (some (α, i))) := by
  simp only [mgJoinInstance, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨α, hα, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · exact Or.inl ⟨α, hα, i, rfl⟩
    · exact Or.inr ⟨α, hα, i, rfl⟩
  · rintro (⟨α, hα, i, rfl⟩ | ⟨α, hα, i, rfl⟩)
    · exact ⟨α, hα, Or.inl ⟨i, rfl⟩⟩
    · exact ⟨α, hα, Or.inr ⟨i, rfl⟩⟩

private theorem mgJoinVert_mem_adom {n : ℕ} (hn : 0 < n) {S' : Finset (Fin n → Bool)}
    {α : Fin n → Bool} (hα : α ∈ S') (j : Fin (n + 1)) :
    mgJoinVert α j ∈ (mgJoinInstance S').adom := by
  by_cases hj : j.val = 0
  · have hEq : j = (⟨0, hn⟩ : Fin n).castSucc := Fin.ext hj
    rw [hEq]
    exact binaryFact_fst_mem_adom ((mem_mgJoinInstance_facts_iff S' _).2
      (Or.inl ⟨α, hα, ⟨0, hn⟩, rfl⟩))
  · have hEq : j = (⟨j.val - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
    rw [hEq]
    exact binaryFact_snd_mem_adom ((mem_mgJoinInstance_facts_iff S' _).2
      (Or.inl ⟨α, hα, ⟨j.val - 1, by omega⟩, rfl⟩))

/-- The canonical data example `(I_{q_{S'}}, y₀)` of the join CQ `q_{S'}` for nonempty `S'`. -/
def mgJoinExample (n : ℕ) (hn : 0 < n) (S' : Finset (Fin n → Bool)) (hS' : S'.Nonempty) :
    DataExample mgSchema (Option ((Fin n → Bool) × Fin n)) 1 where
  inst := mgJoinInstance S'
  tuple := fun _ ↦ none
  tuple_mem_adom := fun _ ↦ by
    obtain ⟨α, hα⟩ := hS'
    rw [← mgJoinVert_zero α]
    exact mgJoinVert_mem_adom hn hα 0

/-- Universal property of the join example `(I_{q_{S'}}, y₀)`: homomorphisms out of it correspond
bijectively to families of homomorphisms out of each branch `(I_q, y₀)` (`q ∈ S'`). -/
theorem mgJoinExample_hom_iff {Z : Type*} (n : ℕ) (hn : 0 < n) (S' : Finset (Fin n → Bool))
    (hS' : S'.Nonempty) (e : DataExample mgSchema Z 1) :
    (mgJoinExample n hn S' hS').Hom e ↔
      ∀ α ∈ S', (mgBranchPath n hn α).toExample.Hom e := by
  constructor
  · intro h α hα
    have hbr : (mgBranchPath n hn α).toExample.Hom (mgJoinExample n hn S' hS') := by
      have ha_lt : ∀ a : (mgBranchPath n hn α).toExample.inst.adom, a.1 < n + 1 := by
        intro a
        obtain ⟨j, hj⟩ := (mgBranchPath n hn α).mem_adom_iff.1 (by
          rw [← PathPresentation.toExample_inst]; exact a.2)
        change j.val = a.1 at hj
        rw [← hj]; exact j.isLt
      let gFun : (mgBranchPath n hn α).toExample.inst.adom →
          (mgJoinExample n hn S' hS').inst.adom :=
        fun a ↦ ⟨mgJoinVert α ⟨a.1, ha_lt a⟩, mgJoinVert_mem_adom hn hα _⟩
      refine DataExample.Hom.of_hom ⟨⟨gFun, fun f hf ↦ ?_⟩, fun l ↦ ?_⟩
      · have hf' : f ∈ (mgBranchPath n hn α).toInstance.facts := by
          rwa [← PathPresentation.toExample_inst]
        rcases (mgBranchPath n hn α).mem_toInstance_facts_iff.1 hf' with
            ⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩
        · have hmap : (⟨(binaryFact ((mgBranchPath n hn α).edgeRel i)
                ((mgBranchPath n hn α).edgeRel_arity i)
                ((mgBranchPath n hn α).verts i.castSucc)
                ((mgBranchPath n hn α).verts i.succ)).rel,
              fun l ↦ (gFun ⟨(binaryFact ((mgBranchPath n hn α).edgeRel i)
                ((mgBranchPath n hn α).edgeRel_arity i)
                ((mgBranchPath n hn α).verts i.castSucc)
                ((mgBranchPath n hn α).verts i.succ)).args l,
                (mgBranchPath n hn α).toExample.inst.arg_mem_adom hf l⟩).1⟩ :
              Fact mgSchema (Option ((Fin n → Bool) × Fin n))) =
              binaryFact (S := mgSchema) .R rfl
                (mgJoinVert α i.castSucc) (mgJoinVert α i.succ) := by
            refine Fact.ext_same_rel (funext fun l ↦ ?_)
            simp only [binaryFact_args, gFun]
            split_ifs <;> rfl
          rw [hmap]
          exact (mem_mgJoinInstance_facts_iff S' _).2 (Or.inl ⟨α, hα, i, rfl⟩)
        · have hPEq : P = mgChoiceRel (α i) := Finset.mem_singleton.1 hP
          subst hPEq
          have hPa := (mgBranchPath n hn α).unaryPreds_arity i _ hP
          have hmap : (⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i)) hPa
                ((mgBranchPath n hn α).verts i.succ)).rel,
              fun l ↦ (gFun ⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i)) hPa
                ((mgBranchPath n hn α).verts i.succ)).args l,
                (mgBranchPath n hn α).toExample.inst.arg_mem_adom hf l⟩).1⟩ :
              Fact mgSchema (Option ((Fin n → Bool) × Fin n))) =
              unaryFact (S := mgSchema) (mgChoiceRel (α i))
                (mgChoiceRel_arity (α i)) (some (α, i)) := by
            refine Fact.ext_same_rel (funext fun _ ↦ ?_)
            simp only [unaryFact_args, gFun]
            change mgJoinVert α ⟨i.val + 1, _⟩ = some (α, i)
            simp [mgJoinVert]
            rfl
          rw [hmap]
          exact (mem_mgJoinInstance_facts_iff S' _).2 (Or.inr ⟨α, hα, i, rfl⟩)
      · have hl0 : l = 0 := Subsingleton.elim l 0
        subst hl0
        have ht0 : (mgBranchPath n hn α).toExample.tuple 0 = 0 := by
          rw [PathPresentation.toExample_tuple]; rfl
        change mgJoinVert α ⟨(mgBranchPath n hn α).toExample.tuple 0, _⟩ = none
        simp only [mgJoinVert, ht0, ↓reduceDIte]
    exact hbr.trans h
  · intro hall
    classical
    have hhom : ∀ α : Fin n → Bool, α ∈ S' → ExampleHom (mgBranchPath n hn α).toExample e :=
      fun α hα ↦ (hall α hα).nonempty.some
    have hvm : ∀ (α : Fin n → Bool) (j : Fin (n + 1)),
        (mgBranchPath n hn α).verts j ∈ (mgBranchPath n hn α).toExample.inst.adom :=
      fun α j ↦ by rw [PathPresentation.toExample_inst]; exact (mgBranchPath n hn α).vert_mem_adom j
    let fMap : (mgJoinInstance S').adom → e.inst.adom := fun x ↦
      match hx : x.1 with
      | none => ⟨e.tuple 0, e.tuple_mem_adom 0⟩
      | some (α, i) =>
        if hα : α ∈ S' then
          (hhom α hα).toFun ⟨(mgBranchPath n hn α).verts i.succ, hvm α i.succ⟩
        else
          ⟨e.tuple 0, e.tuple_mem_adom 0⟩
    have hfMap_vert : ∀ (α : Fin n → Bool) (hα : α ∈ S') (j : Fin (n + 1))
        (hm : mgJoinVert α j ∈ (mgJoinInstance S').adom),
        (fMap ⟨mgJoinVert α j, hm⟩).1 =
          ((hhom α hα).toFun ⟨(mgBranchPath n hn α).verts j, hvm α j⟩).1 := by
      intro α hα j hm
      rcases j with ⟨k, hk⟩
      cases k with
      | zero =>
        have hzero : mgJoinVert α ⟨0, hk⟩ = none := mgJoinVert_zero α
        dsimp only [fMap]
        split
        · have hsub : (⟨(mgBranchPath n hn α).verts ⟨0, hk⟩, hvm α ⟨0, hk⟩⟩ :
              (mgBranchPath n hn α).toExample.inst.adom) =
              ⟨(mgBranchPath n hn α).toExample.tuple 0,
                (mgBranchPath n hn α).toExample.tuple_mem_adom 0⟩ :=
            Subtype.ext (by
              change 0 = (mgBranchPath n hn α).toExample.tuple 0
              rw [PathPresentation.toExample_tuple]; rfl)
          exact ((hhom α hα).map_tuple 0).symm.trans
            (congrArg (fun a ↦ ((hhom α hα).toFun a).1) hsub.symm)
        · exfalso; rename_i hEq; rw [hzero] at hEq; cases hEq
      | succ k =>
        let idx : Fin n := ⟨k, Nat.lt_of_succ_lt_succ hk⟩
        have hsucc : mgJoinVert α ⟨k + 1, hk⟩ = some (α, idx) := mgJoinVert_succ α idx
        dsimp only [fMap]
        split
        · exfalso; rename_i hEq; rw [hsucc] at hEq; cases hEq
        · rename_i α' i' hEq
          rw [hsucc] at hEq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq).symm
          rw [dite_eq_left hα]
          rfl
    refine DataExample.Hom.of_hom ⟨⟨fMap, fun f hf ↦ ?_⟩, fun l ↦ ?_⟩
    · rcases (mem_mgJoinInstance_facts_iff S' f).1 hf with
          ⟨α, hα, i, rfl⟩ | ⟨α, hα, i, rfl⟩
      · have hedge : binaryFact (S := mgSchema) .R rfl ((mgBranchPath n hn α).verts i.castSucc)
            ((mgBranchPath n hn α).verts i.succ) ∈ (mgBranchPath n hn α).toExample.inst.facts := by
          rw [PathPresentation.toExample_inst]; exact (mgBranchPath n hn α).edge_mem_toInstance i
        have hbr := (hhom α hα).map_fact _ hedge
        have hEq : (⟨(binaryFact (S := mgSchema) .R rfl
              (mgJoinVert α i.castSucc) (mgJoinVert α i.succ)).rel,
              fun l ↦ (fMap ⟨(binaryFact (S := mgSchema) .R rfl
                (mgJoinVert α i.castSucc) (mgJoinVert α i.succ)).args l,
                (mgJoinInstance S').arg_mem_adom hf l⟩).1⟩ : Fact mgSchema Z) =
            ⟨(binaryFact (S := mgSchema) .R rfl ((mgBranchPath n hn α).verts i.castSucc)
                ((mgBranchPath n hn α).verts i.succ)).rel, fun l ↦ ((hhom α hα).toFun
              ⟨(binaryFact (S := mgSchema) .R rfl ((mgBranchPath n hn α).verts i.castSucc)
                ((mgBranchPath n hn α).verts i.succ)).args l,
              (mgBranchPath n hn α).toExample.inst.arg_mem_adom hedge l⟩).1⟩ := by
          refine Fact.ext_same_rel (funext fun l ↦ ?_)
          simp only [binaryFact_args]
          split_ifs with hl0
          · exact (hfMap_vert α hα i.castSucc (mgJoinVert_mem_adom hn hα i.castSucc)).trans
              (congrArg (fun a ↦ ((hhom α hα).toFun a).1)
                (Subtype.ext (by change _ = if l.val = 0 then _ else _; rw [ite_eq_left hl0])))
          · exact (hfMap_vert α hα i.succ (mgJoinVert_mem_adom hn hα i.succ)).trans
              (congrArg (fun a ↦ ((hhom α hα).toFun a).1)
                (Subtype.ext (by change _ = if l.val = 0 then _ else _; rw [ite_eq_right hl0])))
        rw [hEq]; exact hbr
      · have hun : unaryFact (S := mgSchema) (mgChoiceRel (α i)) (mgChoiceRel_arity (α i))
            ((mgBranchPath n hn α).verts i.succ) ∈ (mgBranchPath n hn α).toExample.inst.facts := by
          rw [PathPresentation.toExample_inst]
          exact (mgBranchPath n hn α).unary_mem_toInstance i (Finset.mem_singleton_self _)
        have hbr := (hhom α hα).map_fact _ hun
        have hEq : (⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i))
              (mgChoiceRel_arity (α i)) (some (α, i))).rel,
              fun l ↦ (fMap ⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i))
                (mgChoiceRel_arity (α i)) (some (α, i))).args l,
                (mgJoinInstance S').arg_mem_adom hf l⟩).1⟩ : Fact mgSchema Z) =
            ⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i)) (mgChoiceRel_arity (α i))
                ((mgBranchPath n hn α).verts i.succ)).rel, fun l ↦ ((hhom α hα).toFun
              ⟨(unaryFact (S := mgSchema) (mgChoiceRel (α i)) (mgChoiceRel_arity (α i))
                ((mgBranchPath n hn α).verts i.succ)).args l,
              (mgBranchPath n hn α).toExample.inst.arg_mem_adom hun l⟩).1⟩ := by
          refine Fact.ext_same_rel (funext fun l ↦ ?_)
          simp only [unaryFact_args]
          have hmv := hfMap_vert α hα i.succ
            (by rw [mgJoinVert_succ]; exact (mgJoinInstance S').arg_mem_adom hf l)
          have hmv' : (fMap ⟨some (α, i), (mgJoinInstance S').arg_mem_adom hf l⟩).1 =
              ((hhom α hα).toFun ⟨(mgBranchPath n hn α).verts i.succ, hvm α i.succ⟩).1 := by
            simpa only [mgJoinVert_succ] using hmv
          exact hmv'.trans (congrArg (fun a ↦ ((hhom α hα).toFun a).1) (Subtype.ext rfl))
        rw [hEq]; exact hbr
    · have hl0 : l = 0 := Subsingleton.elim l 0
      subst hl0
      rfl

/-- **Section 3 Claim** (L645): For every nonempty `S' ⊆ S`,
`({(I_{q_{S'}}, y₀)}, {(D_q, a_q) | q ∈ S'})` is a homomorphism duality relative to
`(I_{q_T}, x₀)`. -/
theorem mgJoin_isHomDuality (n : ℕ) (hn : 0 < n) (S' : Finset (Fin n → Bool))
    (hS' : S'.Nonempty) :
    IsHomDualityRelativeTo (mgPosExample n hn)
      {mgJoinExample n hn S' hS'} (S'.image (mgNegExample n hn)) := by
  refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
  rw [show (∃ f ∈ ({mgJoinExample n hn S' hS'} : Finset _), f.Hom e') ↔
      (mgJoinExample n hn S' hS').Hom e' by simp]
  rw [mgJoinExample_hom_iff n hn S' hS' e']
  constructor
  · intro hall d hd he'd
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hd
    have hdual := (mgNegExample_isHomDuality n hn α).iff_of_hom he'J
    exact hdual.1 ⟨_, Finset.mem_singleton_self _, hall α hα⟩ _
      (Finset.mem_singleton_self _) he'd
  · intro hno α hα
    have hdual := (mgNegExample_isHomDuality n hn α).iff_of_hom he'J
    obtain ⟨f, hf, hfe'⟩ := hdual.2 fun d hd he'd ↦ by
      rw [Finset.mem_singleton.1 hd] at he'd
      exact hno (mgNegExample n hn α) (Finset.mem_image_of_mem _ hα) he'd
    rwa [Finset.mem_singleton.1 hf] at hfe'

/-- Any branch `q_β` with `β ∉ S'` does NOT map homomorphically into `(I_{q_{S'}}, y₀)`. -/
theorem mgBranchPath_not_hom_mgJoin (n : ℕ) (hn : 0 < n) (S' : Finset (Fin n → Bool))
    (hS' : S'.Nonempty) {β : Fin n → Bool} (hβ : β ∉ S') :
    ¬ (mgBranchPath n hn β).toExample.Hom (mgJoinExample n hn S' hS') := by
  intro hhom
  obtain ⟨h⟩ := hhom.nonempty
  have hlen : (mgBranchPath n hn β).len = n := rfl
  have hvm : ∀ j : Fin (n + 1),
      (mgBranchPath n hn β).verts j ∈ (mgBranchPath n hn β).toExample.inst.adom :=
    fun j ↦ by rw [PathPresentation.toExample_inst]; exact (mgBranchPath n hn β).vert_mem_adom j
  have hf0 : binaryFact (S := mgSchema) .R rfl
      ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).castSucc)
      ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).succ) ∈
      (mgBranchPath n hn β).toExample.inst.facts := by
    rw [PathPresentation.toExample_inst]; exact (mgBranchPath n hn β).edge_mem_toInstance ⟨0, hn⟩
  have hmap0 := h.map_fact _ hf0
  obtain ⟨α, hα, i₀, hi₀⟩ : ∃ α ∈ S', ∃ i₀ : Fin n,
      (⟨(binaryFact (S := mgSchema) .R rfl
          ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).castSucc)
          ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).succ)).rel,
        fun l ↦ (h.toFun ⟨(binaryFact (S := mgSchema) .R rfl
          ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).castSucc)
          ((mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).succ)).args l,
          (mgBranchPath n hn β).toExample.inst.arg_mem_adom hf0 l⟩).1⟩ :
        Fact mgSchema (Option ((Fin n → Bool) × Fin n))) =
      binaryFact (S := mgSchema) .R rfl (mgJoinVert α i₀.castSucc) (mgJoinVert α i₀.succ) := by
    rcases (mem_mgJoinInstance_facts_iff S' _).1 hmap0 with hbin | ⟨α, _, i, hun⟩
    · exact hbin
    · exfalso
      have hrel : MGRel.R = mgChoiceRel (α i) := congrArg Fact.rel hun
      cases hb : α i <;> simp [mgChoiceRel, hb] at hrel
  have h0a := fact_args_congr_eq hi₀ 0 (by rw [binaryFact_rel]; decide)
    (by rw [binaryFact_rel]; decide)
  have h0b := fact_args_congr_eq hi₀ 1 (by rw [binaryFact_rel]; decide)
    (by rw [binaryFact_rel]; decide)
  simp only [binaryFact_args, ↓reduceIte, one_ne_zero] at h0a h0b
  have hroot : (h.toFun ⟨(mgBranchPath n hn β).verts 0, hvm 0⟩).1 = none := by
    have hsub : (⟨(mgBranchPath n hn β).verts 0, hvm 0⟩ :
        (mgBranchPath n hn β).toExample.inst.adom) =
        ⟨(mgBranchPath n hn β).toExample.tuple 0,
          (mgBranchPath n hn β).toExample.tuple_mem_adom 0⟩ :=
      Subtype.ext (PathPresentation.toExample_tuple (mgBranchPath n hn β) 0).symm
    rw [hsub]; exact h.map_tuple 0
  have hsub0 : (⟨(mgBranchPath n hn β).verts (⟨0, hn⟩ : Fin n).castSucc,
      (mgBranchPath n hn β).toExample.inst.arg_mem_adom hf0 ⟨0, by rw [binaryFact_rel]; decide⟩⟩ :
      (mgBranchPath n hn β).toExample.inst.adom) =
      ⟨(mgBranchPath n hn β).verts 0, hvm 0⟩ := Subtype.ext rfl
  rw [hsub0, hroot] at h0a
  have hi0_zero : i₀.val = 0 := by
    by_contra hne0
    have : mgJoinVert α i₀.castSucc = some (α, ⟨i₀.val - 1, by omega⟩) := by
      simp [mgJoinVert, hne0]
    rw [this] at h0a; cases h0a
  have hi0Eq : i₀ = ⟨0, hn⟩ := Fin.ext hi0_zero
  subst hi0Eq
  have hstep : ∀ k (hk1 : 1 ≤ k) (hkn : k ≤ n),
      (h.toFun ⟨(mgBranchPath n hn β).verts ⟨k, by omega⟩, hvm ⟨k, by omega⟩⟩).1 =
        some (α, ⟨k - 1, by omega⟩) := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hkn
      by_cases hk0 : k = 0
      · subst hk0
        rw [mgJoinVert_succ] at h0b
        exact h0b
      · have ihk := ih (by omega) (by omega)
        let j : Fin n := ⟨k, hkn⟩
        have hfj : binaryFact (S := mgSchema) .R rfl
            ((mgBranchPath n hn β).verts j.castSucc) ((mgBranchPath n hn β).verts j.succ) ∈
            (mgBranchPath n hn β).toExample.inst.facts := by
          rw [PathPresentation.toExample_inst]; exact (mgBranchPath n hn β).edge_mem_toInstance j
        have hmapj := h.map_fact _ hfj
        rcases (mem_mgJoinInstance_facts_iff S' _).1 hmapj with
            ⟨α', _, i', hi'⟩ | ⟨α', _, i', hun⟩
        · have ha := fact_args_congr_eq hi' 0
            (by rw [binaryFact_rel]; decide) (by rw [binaryFact_rel]; decide)
          have hb := fact_args_congr_eq hi' 1
            (by rw [binaryFact_rel]; decide) (by rw [binaryFact_rel]; decide)
          simp only [binaryFact_args, ↓reduceIte, one_ne_zero] at ha hb
          have hsubk : (⟨(mgBranchPath n hn β).verts j.castSucc,
              (mgBranchPath n hn β).toExample.inst.arg_mem_adom hfj
                ⟨0, by rw [binaryFact_rel]; decide⟩⟩ :
              (mgBranchPath n hn β).toExample.inst.adom) =
              ⟨(mgBranchPath n hn β).verts ⟨k, by omega⟩, hvm ⟨k, by omega⟩⟩ := Subtype.ext rfl
          rw [hsubk, ihk] at ha
          have hi'ne0 : i'.val ≠ 0 := by
            intro hz
            have : mgJoinVert α' i'.castSucc = none := by simp [mgJoinVert, hz]
            rw [this] at ha; cases ha
          have hmv : mgJoinVert α' i'.castSucc = some (α', ⟨i'.val - 1, by omega⟩) := by
            simp [mgJoinVert, hi'ne0]
          rw [hmv] at ha
          obtain ⟨hαEq, hi'Eq⟩ := Prod.mk.inj (Option.some.inj ha)
          subst hαEq
          have hi'val : i'.val = k := by
            have := congrArg Fin.val hi'Eq; dsimp only at this; omega
          have hi'Fin : i' = ⟨k, hkn⟩ := Fin.ext hi'val
          rw [hi'Fin, mgJoinVert_succ] at hb
          exact hb
        · exfalso
          have hrel : MGRel.R = mgChoiceRel (α' i') := congrArg Fact.rel hun
          cases hb : α' i' <;> simp [mgChoiceRel, hb] at hrel
  have hβα : β = α := by
    funext i
    have hfu : unaryFact (S := mgSchema) (mgChoiceRel (β i)) (mgChoiceRel_arity (β i))
        ((mgBranchPath n hn β).verts i.succ) ∈ (mgBranchPath n hn β).toExample.inst.facts := by
      rw [PathPresentation.toExample_inst]
      exact (mgBranchPath n hn β).unary_mem_toInstance i (Finset.mem_singleton_self _)
    have hmapu := h.map_fact _ hfu
    rcases (mem_mgJoinInstance_facts_iff S' _).1 hmapu with
        ⟨α', _, i', hbin⟩ | ⟨α', _, i', hun⟩
    · exfalso
      have hrel : mgChoiceRel (β i) = MGRel.R := congrArg Fact.rel hbin
      cases hb : β i <;> simp [mgChoiceRel, hb] at hrel
    · have hrel : mgChoiceRel (β i) = mgChoiceRel (α' i') := congrArg Fact.rel hun
      have h0 := fact_args_congr_eq hun 0
        (by rw [unaryFact_rel, mgChoiceRel_arity]; omega)
        (by rw [unaryFact_rel, mgChoiceRel_arity]; omega)
      simp only [unaryFact_args] at h0
      have hsubi : (⟨(mgBranchPath n hn β).verts i.succ,
          (mgBranchPath n hn β).toExample.inst.arg_mem_adom hfu
            ⟨0, by rw [unaryFact_rel, mgChoiceRel_arity]; omega⟩⟩ :
          (mgBranchPath n hn β).toExample.inst.adom) =
          ⟨(mgBranchPath n hn β).verts ⟨i.val + 1, by omega⟩, hvm ⟨i.val + 1, by omega⟩⟩ :=
        Subtype.ext rfl
      rw [hsubi, hstep (i.val + 1) (by omega) (by omega)] at h0
      obtain ⟨hαEq, hi'Eq⟩ := Prod.mk.inj (Option.some.inj h0)
      subst hαEq
      have hiEq : i' = i := Fin.ext (by simpa using (congrArg Fin.val hi'Eq).symm)
      subst hiEq
      exact mgChoiceRel_injective hrel
  exact hβ (hβα ▸ hα)

/-- For `β ∉ S'`, `(I_{q_{S'}}, y₀)` maps homomorphically to `(D_{q_β}, a_{q_β})` (so `q_{S'}`
misclassifies `(D_{q_β}, a_{q_β})` as positive). -/
theorem mgJoin_hom_neg_of_not_mem (n : ℕ) (hn : 0 < n) (S' : Finset (Fin n → Bool))
    (hS' : S'.Nonempty) {β : Fin n → Bool} (hβ : β ∉ S') :
    (mgJoinExample n hn S' hS').Hom (mgNegExample n hn β) := by
  have htoPos : (mgJoinExample n hn S' hS').Hom (mgPosExample n hn) :=
    (mgJoinExample_hom_iff n hn S' hS' _).2 fun α _ ↦ mgBranchPath_hom_target n hn α
  have hdual := (mgNegExample_isHomDuality n hn β).iff_of_hom htoPos
  by_contra hnot
  obtain ⟨f, hf, hfe⟩ := hdual.2 fun d hd he'd ↦ by
    rw [Finset.mem_singleton.1 hd] at he'd; exact hnot he'd
  rw [Finset.mem_singleton.1 hf] at hfe
  exact mgBranchPath_not_hom_mgJoin n hn S' hS' hβ hfe

/-- The safe unary CQ `q*(y₀) :- R(y₀, y₁)` used as the strongly most-general fitting when
`E = ({(I_{q_T}, x₀)}, ∅)` (`S' = ∅`). -/
def mgEmptyCQ : ConjunctiveQuery mgSchema ℕ 1 where
  body := ⟨{binaryFact (S := mgSchema) .R rfl 0 1}⟩
  ans := fun _ ↦ 0
  ans_mem_adom := fun _ ↦ binaryFact_fst_mem_adom (Finset.mem_singleton_self _)

/-- Relative to `(I_{q_T}, x₀)`, `({I_{q*}}, ∅)` is a homomorphism duality: every `(J', b')`
mapping to `(I_{q_T}, x₀)` satisfies `(I_{q*}, y₀) → (J', b')`. -/
theorem mgEmptyCQ_isHomDuality (n : ℕ) (hn : 0 < n) :
    IsHomDualityRelativeTo (mgPosExample n hn) {mgEmptyCQ.canonicalExample}
      (∅ : Finset (DataExample mgSchema ℕ 1)) := by
  refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
  constructor
  · intro _ d hd; exact (Finset.notMem_empty d hd).elim
  · intro _
    refine ⟨mgEmptyCQ.canonicalExample, Finset.mem_singleton_self _, ?_⟩
    obtain ⟨h⟩ := he'J.nonempty
    obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 (e'.tuple_mem_adom 0)
    have hmap : (⟨f.rel, fun i ↦ (h.toFun ⟨f.args i, e'.inst.arg_mem_adom hf i⟩).1⟩ :
        Fact mgSchema ℕ) ∈ (mgTargetPath n hn).toInstance.facts :=
      (congrArg DatabaseInstance.facts (PathPresentation.toExample_inst (mgTargetPath n hn))) ▸
        h.map_fact f hf
    rcases (mgTargetPath n hn).mem_toInstance_facts_iff.1 hmap with
        ⟨j, hj⟩ | ⟨j, P, hP, hj⟩
    · have hrel : f.rel = MGRel.R := congrArg Fact.rel hj
      have harity : mgSchema.arity f.rel = 2 := by rw [hrel]
      have hlEq := fact_args_congr_eq hj l.val l.isLt
        (by change l.val < mgSchema.arity ((mgTargetPath n hn).edgeRel j)
            rw [(mgTargetPath n hn).edgeRel_arity j]; have := l.isLt; omega)
      have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
          ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
      have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = 0 := by
        rw [hsub]
        exact (h.map_tuple 0).trans (PathPresentation.toExample_tuple (mgTargetPath n hn) 0)
      simp only [binaryFact_args] at hlEq; rw [hval] at hlEq
      split_ifs at hlEq with hl0
      · have harg0 : f.args ⟨0, by omega⟩ = e'.tuple 0 := by
          have hl' : l = ⟨0, by omega⟩ := Fin.ext hl0; rwa [← hl']
        have hbin : binaryFact (S := mgSchema) .R rfl (e'.tuple 0) (f.args ⟨1, by omega⟩) ∈
            e'.inst.facts := by
          have hEq : binaryFact (S := mgSchema) .R rfl (e'.tuple 0) (f.args ⟨1, by omega⟩) =
              binaryFact f.rel harity (f.args ⟨0, by omega⟩) (f.args ⟨1, by omega⟩) :=
            binaryFact_congr hrel.symm harg0.symm rfl
          rw [hEq, ← fact_eq_binaryFact harity]; exact hf
        let gFun : mgEmptyCQ.canonicalExample.inst.adom → e'.inst.adom := fun a ↦
          if a.1 = 0 then ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩
          else ⟨f.args ⟨1, by omega⟩, e'.inst.arg_mem_adom hf ⟨1, by omega⟩⟩
        refine DataExample.Hom.of_hom ⟨⟨gFun, fun ft hft ↦ ?_⟩, fun idx ↦ ?_⟩
        · have hft' : ft ∈ mgEmptyCQ.body.facts := by
            rwa [← ConjunctiveQuery.canonicalExample_inst]
          have hftEq : ft = binaryFact (S := mgSchema) .R rfl 0 1 := Finset.mem_singleton.1 hft'
          subst hftEq
          have hfact : (⟨(binaryFact (S := mgSchema) .R rfl 0 1).rel,
                fun r ↦ (gFun ⟨(binaryFact (S := mgSchema) .R rfl 0 1).args r,
                  mgEmptyCQ.canonicalExample.inst.arg_mem_adom hft r⟩).1⟩ : Fact mgSchema _) =
              binaryFact (S := mgSchema) .R rfl (e'.tuple 0) (f.args ⟨1, by omega⟩) := by
            refine Fact.ext_same_rel (funext fun r ↦ ?_)
            simp only [binaryFact_args, gFun]
            split_ifs <;> simp_all
          rw [hfact]; exact hbin
        · have h0 : idx = 0 := Subsingleton.elim idx 0
          subst h0
          change (gFun ⟨mgEmptyCQ.canonicalExample.tuple 0, _⟩).1 = e'.tuple 0
          have ht0 : mgEmptyCQ.canonicalExample.tuple 0 = 0 :=
            ConjunctiveQuery.canonicalExample_tuple mgEmptyCQ ▸ rfl
          simp [gFun, ht0]
      · exfalso
        change (0 : ℕ) = j.val + 1 at hlEq
        omega
    · exfalso
      have hrel : f.rel = P := congrArg Fact.rel hj
      have harP := (mgTargetPath n hn).unaryPreds_arity j P hP
      have har : mgSchema.arity f.rel = 1 := hrel ▸ harP
      have hl1 : l.val < 1 := har ▸ l.isLt
      have hlEq := fact_args_congr_eq hj l.val l.isLt
        (by rw [unaryFact_rel, harP]; exact hl1)
      have hsub : (⟨f.args l, e'.inst.arg_mem_adom hf l⟩ : e'.inst.adom) =
          ⟨e'.tuple 0, e'.tuple_mem_adom 0⟩ := Subtype.ext hfl
      have hval : (h.toFun ⟨f.args l, e'.inst.arg_mem_adom hf l⟩).1 = 0 := by
        rw [hsub]
        exact (h.map_tuple 0).trans (PathPresentation.toExample_tuple (mgTargetPath n hn) 0)
      simp only [unaryFact_args] at hlEq; rw [hval] at hlEq
      change (0 : ℕ) = j.val + 1 at hlEq
      omega

end JoinQueryAndClaim

section DistributionAndTheorem4

/-- Map indexing the support of `mgDist n hn`: `none ↦ (I_{q_T}, x₀)` and
`some α ↦ (D_{q_α}, a_{q_α})`. -/
noncomputable def mgSupportMap (n : ℕ) (hn : 0 < n) :
    Option (Fin n → Bool) → DataExample mgSchema ℕ 1
  | none => mgPosExample n hn
  | some α => mgNegExample n hn α

theorem mgSupportMap_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (mgSupportMap n hn) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some β => exact (mgNegExample_ne_pos n hn β h.symm).elim
  | some α =>
    cases y with
    | none => exact (mgNegExample_ne_pos n hn α h).elim
    | some β => exact congrArg some (mgNegExample_injective n hn h)

private noncomputable def mgBasePMF (n : ℕ) : PMF (Option (Fin n → Bool)) :=
  ⟨fun x ↦ match x with
    | none => (2 : ℝ≥0∞)⁻¹
    | some _ => ((2 : ℝ≥0∞) ^ (n + 1))⁻¹, by
    have hsum : ∑ x : Option (Fin n → Bool), (match x with
        | none => (2 : ℝ≥0∞)⁻¹
        | some _ => ((2 : ℝ≥0∞) ^ (n + 1))⁻¹) = 1 := by
      rw [Fintype.sum_option]
      have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have hpow : (2 : ℝ≥0∞) ^ n * ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
      rw [hpow, ENNReal.inv_two_add_inv_two]
    exact hsum ▸ hasSum_fintype _⟩

/-- The Section 3 distribution `P`: assigns probability `1/2` to `(I_{q_T}, x₀)`, probability
`1/2^{n+1}` to each negative example `(D_q, a_q)` (`q ∈ S`), and `0` to all other examples. -/
noncomputable def mgDist (n : ℕ) (hn : 0 < n) : PMF (DataExample mgSchema ℕ 1) :=
  (mgBasePMF n).bind fun x ↦ PMF.pure (mgSupportMap n hn x)

private theorem mgDist_apply_supportMap (n : ℕ) (hn : 0 < n) (x : Option (Fin n → Bool)) :
    mgDist n hn (mgSupportMap n hn x) = mgBasePMF n x := by
  rw [mgDist, PMF.bind_apply]
  rw [tsum_eq_single x]
  · simp [PMF.pure_apply]
  · intro y hy
    have hne : mgSupportMap n hn x ≠ mgSupportMap n hn y :=
      fun h ↦ hy (mgSupportMap_injective n hn h).symm
    simp [PMF.pure_apply, hne]

theorem mgDist_apply_pos (n : ℕ) (hn : 0 < n) :
    mgDist n hn (mgPosExample n hn) = (2 : ℝ≥0∞)⁻¹ :=
  (mgDist_apply_supportMap n hn none).trans rfl

theorem mgDist_apply_neg (n : ℕ) (hn : 0 < n) (α : Fin n → Bool) :
    mgDist n hn (mgNegExample n hn α) = ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ :=
  (mgDist_apply_supportMap n hn (some α)).trans rfl

theorem mem_support_mgDist_iff (n : ℕ) (hn : 0 < n) (e : DataExample mgSchema ℕ 1) :
    e ∈ (mgDist n hn).support ↔
      e = mgPosExample n hn ∨ ∃ α : Fin n → Bool, e = mgNegExample n hn α := by
  rw [mgDist, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨x, _, hx⟩
    rw [PMF.mem_support_pure_iff _ _] at hx
    cases x with
    | none => exact Or.inl hx
    | some α => exact Or.inr ⟨α, hx⟩
  · rintro (rfl | ⟨α, rfl⟩)
    · refine ⟨none, ?_, by simp [mgSupportMap]⟩
      rw [PMF.mem_support_iff]; change (2 : ℝ≥0∞)⁻¹ ≠ 0; simp
    · refine ⟨some α, ?_, by simp [mgSupportMap]⟩
      rw [PMF.mem_support_iff]; change ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ≠ 0; simp

theorem mgDist_support_size_le (n : ℕ) (hn : 0 < n) :
    ∀ e ∈ (mgDist n hn).support, e.inst.size ≤ 3 * n * (2 * n + 1) ^ 2 := by
  intro e he
  rcases (mem_support_mgDist_iff n hn e).1 he with rfl | ⟨α, rfl⟩
  · rw [mgPosExample_size]
    have h1 : 1 ≤ (2 * n + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
    exact (Nat.mul_one _).symm.le.trans (Nat.mul_le_mul_left _ h1)
  · exact mgNegExample_size_le n hn α

/-- Elementary asymptotic dominance: exponential `2^{n - 1}` eventually exceeds any polynomial
bound `C · (14 + 3n + 3n(2n + 1)²)^d`. -/
private theorem exists_mg_n (C d : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      max (C * (14 + 3 * n + 3 * n * (2 * n + 1) ^ 2) ^ d) 2 < 2 ^ (n - 1) := by
  let A : ℕ := 44 * (4 * d + 2) ^ 3
  let t : ℕ := max (max (C + 1) A) 2
  let n : ℕ := (4 * d + 1) * t + 1
  have ht2 : 2 ≤ t := le_max_right _ _
  have htC : C < t :=
    lt_of_lt_of_le (Nat.lt_succ_self C) ((le_max_left _ _).trans (le_max_left _ _))
  have htA : A ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hn_pos : 0 < n := by omega
  have hsub : n - 1 = (4 * d + 1) * t := by omega
  have hn_le : n ≤ (4 * d + 2) * t := by
    change (4 * d + 1) * t + 1 ≤ (4 * d + 2) * t
    have : (4 * d + 2) * t = (4 * d + 1) * t + t := by ring
    omega
  have hpoly_le : 14 + 3 * n + 3 * n * (2 * n + 1) ^ 2 ≤ 44 * n ^ 3 := by
    have h1 : 2 * n + 1 ≤ 3 * n := by omega
    have h2 : (2 * n + 1) ^ 2 ≤ (3 * n) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 3 * n * (2 * n + 1) ^ 2 ≤ 27 * n ^ 3 := by
      calc 3 * n * (2 * n + 1) ^ 2 ≤ 3 * n * (3 * n) ^ 2 := Nat.mul_le_mul_left _ h2
        _ = 27 * n ^ 3 := by ring
    have hn3 : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right hn_pos (by omega)
    have h13 : 1 ≤ n ^ 3 := Nat.one_le_pow 3 n hn_pos
    omega
  have hbase : 14 + 3 * n + 3 * n * (2 * n + 1) ^ 2 ≤ 2 ^ (4 * t) := by
    calc 14 + 3 * n + 3 * n * (2 * n + 1) ^ 2
        ≤ 44 * n ^ 3 := hpoly_le
      _ ≤ 44 * ((4 * d + 2) * t) ^ 3 := Nat.mul_le_mul_left 44 (Nat.pow_le_pow_left hn_le 3)
      _ = A * t ^ 3 := by dsimp only [A]; ring
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ htA
      _ = t ^ 4 := by ring
      _ ≤ (2 ^ t) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 4
      _ = 2 ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have hC_lt : C < 2 ^ t := htC.trans (Nat.lt_two_pow_self (n := t))
  have hmain : C * (14 + 3 * n + 3 * n * (2 * n + 1) ^ 2) ^ d < 2 ^ (n - 1) := by
    rw [hsub]
    calc C * (14 + 3 * n + 3 * n * (2 * n + 1) ^ 2) ^ d
        ≤ C * (2 ^ (4 * t)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
      _ < 2 ^ t * (2 ^ (4 * t)) ^ d :=
          Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.pow_pos (by omega)))
      _ = 2 ^ ((4 * d + 1) * t) := by
          rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2_lt : 2 < 2 ^ (n - 1) := by
    rw [hsub]
    have hexp : 2 ≤ (4 * d + 1) * t := by nlinarith
    calc 2 < 2 ^ 2 := by decide
      _ ≤ 2 ^ ((4 * d + 1) * t) := Nat.pow_le_pow_right (by omega) hexp
  exact ⟨n, hn_pos, max_lt hmain h2_lt⟩

/-- Probability under `samplePMF (mgDist n hn) N` that `(I_{q_T}, x₀)` appears in the sample is
at least `1 - (1/2)^N`. -/
private theorem prob_pos_in_sample_ge (n : ℕ) (hn : 0 < n) (N : ℕ) :
    1 - (2 : ℝ≥0∞)⁻¹ ^ N ≤
      (samplePMF (mgDist n hn) N).toMeasure
        {s : Fin N → DataExample mgSchema ℕ 1 |
          (∀ i, s i ∈ (mgDist n hn).support) ∧ ∃ i, s i = mgPosExample n hn} := by
  let A : Set (Fin N → DataExample mgSchema ℕ 1) :=
    {s | (∀ i, s i ∈ (mgDist n hn).support) ∧ ∃ i, s i = mgPosExample n hn}
  let B : Set (Fin N → DataExample mgSchema ℕ 1) :=
    {s | (∀ i, s i ∈ (mgDist n hn).support) ∧ ∀ i, s i ≠ mgPosExample n hn}
  let S_supp : Set (Fin N → DataExample mgSchema ℕ 1) :=
    {s | ∀ i, s i ∈ (mgDist n hn).support}
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun s hA hB ↦ by
    obtain ⟨i, hi⟩ := hA.2
    exact hB.2 i hi
  have hunion : A ∪ B = S_supp := by
    ext s
    simp only [Set.mem_union, A, B, S_supp, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · intro hs
      by_cases hex : ∃ i, s i = mgPosExample n hn
      · exact Or.inl ⟨hs, hex⟩
      · push Not at hex; exact Or.inr ⟨hs, hex⟩
  have hS_one : (samplePMF (mgDist n hn) N).toMeasure S_supp = 1 := by
    have hcompl : (samplePMF (mgDist n hn) N).toMeasure S_suppᶜ = 0 := by
      rw [PMF.toMeasure_apply_eq_zero_iff (samplePMF (mgDist n hn) N)
        (Set.to_countable S_suppᶜ).measurableSet]
      refine Set.disjoint_left.2 fun s hs hnot ↦ hnot fun i ↦ ?_
      exact mem_support_samplePMF_iff.1 hs i
    have htot := measure_add_measure_compl (μ := (samplePMF (mgDist n hn) N).toMeasure)
      (s := S_supp) (Set.to_countable S_supp).measurableSet
    rw [hcompl, add_zero] at htot
    simpa using htot
  have hadd : (samplePMF (mgDist n hn) N).toMeasure A +
      (samplePMF (mgDist n hn) N).toMeasure B = 1 := by
    rw [← measure_union hdisj (Set.to_countable B).measurableSet, hunion, hS_one]
  -- Bound `μ(B) = (1/2)^N`: every `s ∈ B` takes values in `mgNegExample`, indexed by
  -- `Fin N → (Fin n → Bool)`.
  let toSample : (Fin N → (Fin n → Bool)) → (Fin N → DataExample mgSchema ℕ 1) :=
    fun u i ↦ mgNegExample n hn (u i)
  have hB_eq : B = Set.range toSample := by
    ext s
    simp only [B, Set.mem_ofPred_eq, Set.mem_range, toSample]
    constructor
    · rintro ⟨hsupp, hne⟩
      have hex : ∀ i, ∃ α : Fin n → Bool, s i = mgNegExample n hn α := fun i ↦ by
        rcases (mem_support_mgDist_iff n hn (s i)).1 (hsupp i) with hpos | hneg
        · exact (hne i hpos).elim
        · exact hneg
      exact ⟨fun i ↦ (hex i).choose, funext fun i ↦ (hex i).choose_spec.symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨fun i ↦ (mem_support_mgDist_iff n hn _).2 (Or.inr ⟨u i, rfl⟩),
        fun i ↦ mgNegExample_ne_pos n hn (u i)⟩
  have hB_meas : (samplePMF (mgDist n hn) N).toMeasure B = (2 : ℝ≥0∞)⁻¹ ^ N := by
    classical
    have hfin : B = ↑(Finset.univ.image toSample) := by
      rw [hB_eq]; ext s; simp
    rw [hfin, PMF.toMeasure_apply_finset]
    have hinj : Function.Injective toSample := fun u v h ↦ funext fun i ↦
      mgNegExample_injective n hn (congrFun h i)
    rw [Finset.sum_image (fun u _ v _ h ↦ hinj h)]
    have hterm : ∀ u : Fin N → (Fin n → Bool),
        samplePMF (mgDist n hn) N (toSample u) = ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ^ N := by
      intro u
      rw [samplePMF_apply]
      simp only [toSample, mgDist_apply_neg, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : ((2 : ℝ≥0∞) ^ n) ^ N * ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ^ N = (2 : ℝ≥0∞)⁻¹ ^ N := by
      rw [← mul_pow]
      congr 1
      rw [pow_succ, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
        ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
    exact hpow
  rw [hB_meas] at hadd
  exact tsub_le_iff_left.2 (by rw [add_comm, hadd])

/-- **Theorem 4** (`thm:most-general-not-sample-efficient`): Let `A` be a fitting algorithm for
unary CQs that always produces a strongly most-general fitting CQ whenever one exists. Then `A` is
not a sample-efficient PAC learning algorithm. -/
theorem strongly_most_general_not_sample_efficient_pac (A : CQAlgorithm 1)
    (hA : A.IsStronglyMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithm 1 A := by
  intro hse
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithm_iff.1 hse
  obtain ⟨C, d, hbound⟩ := hpoly.exists_nat_bound
  obtain ⟨n, hn, hn_large⟩ := exists_mg_n C d
  let sE : ℕ := 3 * n * (2 * n + 1) ^ 2
  let N : ℕ := max (m 2 4 mgSchema.size (3 * n) sE) 2
  have hN_ge_m : m 2 4 mgSchema.size (3 * n) sE ≤ N := le_max_left _ _
  have hN_ge_2 : 2 ≤ N := le_max_right _ _
  have hN_lt : N < 2 ^ (n - 1) := by
    have hm_le : m 2 4 mgSchema.size (3 * n) sE ≤
        C * (14 + 3 * n + 3 * n * (2 * n + 1) ^ 2) ^ d := by
      have hb := hbound 2 4 mgSchema.size (3 * n) sE (by norm_num) (by norm_num)
      have hcast : ((2 : ℝ) + 4 + (mgSchema.size : ℝ) + (3 * n : ℕ) + (sE : ℕ) + 1) =
          ((14 + 3 * n + 3 * n * (2 * n + 1) ^ 2 : ℕ) : ℝ) := by
        rw [mgSchema_size]; dsimp only [sE]; push_cast; ring
      rw [hcast] at hb
      exact_mod_cast hb
    exact lt_of_le_of_lt (max_le_max_right 2 hm_le) hn_large
  -- Apply the PAC guarantee at `ε = 1/4`, `δ = 1/2`, `S = mgSchema`, `q_T = mgTargetCQ n hn`,
  -- `P = mgDist n hn`, sample size `N`.
  have hfail_le : ((samplePMF (mgDist n hn) N).bind fun s ↦
      A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
        ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).toMeasure
        {qH | ENNReal.ofReal (1 / 4 : ℝ) < cqError (mgDist n hn) (mgTargetCQ n hn) qH} ≤
      ENNReal.ofReal (1 / 2 : ℝ) :=
    hpac.fail_le (1 / 4 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      mgSchema (3 * n) sE (mgDist n hn) (mgDist_support_size_le n hn) (mgTargetCQ n hn)
      (mgTargetCQ_size n hn).le N (by
        have h1 : (1 / 2 : ℝ)⁻¹ = 2 := by norm_num
        have h2 : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
        rw [h1, h2]; exact hN_ge_m)
  -- Show that whenever `s` lies in the support and contains `mgPosExample n hn`, every `qH` in
  -- the support of `A.run` has `cqError > 1/4`.
  let GoodS : Set (Fin N → DataExample mgSchema ℕ 1) :=
    {s | (∀ i, s i ∈ (mgDist n hn).support) ∧ ∃ i, s i = mgPosExample n hn}
  let FailQ : Set (ConjunctiveQuery mgSchema ℕ 1) :=
    {qH | ENNReal.ofReal (1 / 4 : ℝ) < cqError (mgDist n hn) (mgTargetCQ n hn) qH}
  have herr_good : ∀ s ∈ GoodS,
      ∀ qH ∈ (A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
        ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).support,
        qH ∈ FailQ := by
    intro s hs qH hqH
    let E := labeledExamplesOfSample (mgTargetCQ n hn) s
    let S' : Finset (Fin n → Bool) :=
      Finset.univ.filter fun α ↦ ∃ i : Fin N, s i = mgNegExample n hn α
    have hEpos : E.pos = {mgPosExample n hn} := by
      ext e
      rw [mem_pos_labeledExamplesOfSample_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hev⟩
        rcases (mem_support_mgDist_iff n hn (s i)).1 (hs.1 i) with hpos | ⟨α, hneg⟩
        · exact hpos
        · rw [hneg] at hev; exact (mgNegExample_not_eval n hn α hev).elim
      · rintro rfl
        exact ⟨hs.2, mgTargetCQ_eval_pos n hn⟩
    have hEneg : E.neg = S'.image (mgNegExample n hn) := by
      ext e
      rw [mem_neg_labeledExamplesOfSample_iff, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩
        rcases (mem_support_mgDist_iff n hn (s i)).1 (hs.1 i) with hpos | ⟨α, hneg⟩
        · rw [hpos] at hnot; exact (hnot (mgTargetCQ_eval_pos n hn)).elim
        · exact ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, i, hneg⟩, hneg.symm⟩
      · rintro ⟨α, hα, rfl⟩
        exact ⟨(Finset.mem_filter.1 hα).2, mgNegExample_not_eval n hn α⟩
    have hS'_card : S'.card ≤ N := by
      have hsub : S'.image (mgNegExample n hn) ⊆ Finset.univ.image s := by
        intro e he
        obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 he
        obtain ⟨i, hi⟩ := (Finset.mem_filter.1 hα).2
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
      calc S'.card = (S'.image (mgNegExample n hn)).card :=
            (Finset.card_image_of_injective S' (mgNegExample_injective n hn)).symm
        _ ≤ (Finset.univ.image s).card := Finset.card_le_card hsub
        _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
        _ = N := by simp
    -- Every `β ∉ S'` is misclassified by `qH` (both for `S'.Nonempty` and `S' = ∅`).
    have hEEq : E = ⟨{mgPosExample n hn}, E.neg⟩ := LabeledExamples.ext hEpos rfl
    have hmisclass : ∀ β : Fin n → Bool, β ∉ S' →
        qH.Eval (mgNegExample n hn β).inst (mgNegExample n hn β).tuple := by
      intro β hβ
      by_cases hS'ne : S'.Nonempty
      · -- Main case `S' ≠ ∅`: `q_{S'}` (reindexed into `ℕ`) is a strongly most-general fitting.
        obtain ⟨eJoinNat, _, hIsoJoin⟩ := (mgJoinExample n hn S' hS'ne).exists_iso_nat
        let qS' : ConjunctiveQuery mgSchema ℕ 1 := eJoinNat.canonicalCQ
        have hqS'_dual : IsHomDualityRelativeTo (mgPosExample n hn)
            {qS'.canonicalExample} E.neg := by
          rw [hEneg]
          have hclaim := mgJoin_isHomDuality n hn S' hS'ne
          have hIsoAll : (mgJoinExample n hn S' hS'ne).HomEquiv qS'.canonicalExample := by
            simpa only [qS', DataExample.canonicalExample_canonicalCQ] using hIsoJoin
          refine IsHomDualityRelativeTo.mk fun e' he'J ↦ ?_
          refine ⟨fun ⟨f, hf, hfe'⟩ ↦ ?_, fun hno ↦ ?_⟩
          · rw [Finset.mem_singleton.1 hf] at hfe'
            exact (hclaim.iff_of_hom he'J).1
              ⟨_, Finset.mem_singleton_self _, hIsoAll.mp.trans hfe'⟩
          · obtain ⟨f, hf, hfe'⟩ := (hclaim.iff_of_hom he'J).2 hno
            rw [Finset.mem_singleton.1 hf] at hfe'
            exact ⟨qS'.canonicalExample, Finset.mem_singleton_self _, hIsoAll.mpr.trans hfe'⟩
        have hqS'_fits : qS'.Fits ⟨{mgPosExample n hn}, E.neg⟩ := by
          have hqToPos : qS'.canonicalExample.Hom (mgPosExample n hn) := by
            simpa only [qS', DataExample.canonicalExample_canonicalCQ] using
              (hIsoJoin.mpr.trans ((mgJoinExample_hom_iff n hn S' hS'ne _).2 fun α _ ↦
                mgBranchPath_hom_target n hn α))
          refine ConjunctiveQuery.Fits.mk (fun e he ↦ ?_) (fun e he hqe ↦ ?_)
          · rw [Finset.mem_singleton.1 he, ConjunctiveQuery.eval_iff_hom]
            exact hqToPos
          · rw [ConjunctiveQuery.eval_iff_hom] at hqe
            have hno := (hqS'_dual.iff_of_hom hqToPos).1
              ⟨qS'.canonicalExample, Finset.mem_singleton_self _, DataExample.Hom.refl _⟩
            exact hno e he hqe
        have hqS'_smg : IsStronglyMostGeneralFitting qS' E := by
          rw [hEEq]
          exact (strongly_most_general_fitting_iff_of_pos_singleton qS' (mgPosExample n hn)
            E.neg).2 ⟨hqS'_fits, hqS'_dual⟩
        have hqH_smg : IsStronglyMostGeneralFitting qH E :=
          hA.stronglyMostGeneral_of_mem_support mgSchema E _ ⟨qS', hqS'_smg⟩ hqH
        have hqH_cont : qS'.Contained qH := hqH_smg.fits_contained hqS'_smg.fits
        have hqS'_eval : qS'.Eval (mgNegExample n hn β).inst (mgNegExample n hn β).tuple := by
          rw [DataExample.canonicalCQ_eval_iff_hom]
          exact hIsoJoin.mpr.trans (mgJoin_hom_neg_of_not_mem n hn S' hS'ne hβ)
        exact hqH_cont.eval_of_eval hqS'_eval
      · -- Edge case `S' = ∅`: `mgEmptyCQ` is a strongly most-general fitting.
        rw [Finset.not_nonempty_iff_eq_empty] at hS'ne
        have hEnegEmpty : E.neg = ∅ := by rw [hEneg, hS'ne, Finset.image_empty]
        have hEmpty_fits : mgEmptyCQ.Fits ⟨{mgPosExample n hn}, E.neg⟩ := by
          refine ConjunctiveQuery.Fits.mk (fun e he ↦ ?_) (fun e he ↦ ?_)
          · rw [Finset.mem_singleton.1 he, ConjunctiveQuery.eval_iff_hom]
            have hdual := (mgEmptyCQ_isHomDuality n hn).iff_of_hom (DataExample.Hom.refl _)
            obtain ⟨f, hf, hfe⟩ := hdual.2 fun d hd ↦ (Finset.notMem_empty d hd).elim
            rwa [Finset.mem_singleton.1 hf] at hfe
          · rw [hEnegEmpty] at he; exact (Finset.notMem_empty e he).elim
        have hEmpty_smg : IsStronglyMostGeneralFitting mgEmptyCQ E := by
          rw [hEEq]
          exact (strongly_most_general_fitting_iff_of_pos_singleton mgEmptyCQ (mgPosExample n hn)
            E.neg).2 ⟨hEmpty_fits, by rw [hEnegEmpty]; exact mgEmptyCQ_isHomDuality n hn⟩
        have hqH_smg : IsStronglyMostGeneralFitting qH E :=
          hA.stronglyMostGeneral_of_mem_support mgSchema E _ ⟨mgEmptyCQ, hEmpty_smg⟩ hqH
        have hqH_cont : mgEmptyCQ.Contained qH := hqH_smg.fits_contained hEmpty_smg.fits
        have hEmpty_eval : mgEmptyCQ.Eval (mgNegExample n hn β).inst
            (mgNegExample n hn β).tuple := by
          rw [ConjunctiveQuery.eval_iff_hom]
          have hdual := (mgEmptyCQ_isHomDuality n hn).iff_of_hom (mgNegExample_hom_pos n hn β)
          obtain ⟨f, hf, hfe⟩ := hdual.2 fun d hd ↦ (Finset.notMem_empty d hd).elim
          rwa [Finset.mem_singleton.1 hf] at hfe
        exact hqH_cont.eval_of_eval hEmpty_eval
    -- Lower-bound `cqError` by summing over `β ∈ Finset.univ \ S'`.
    let Missed : Finset (DataExample mgSchema ℕ 1) :=
      (Finset.univ \ S').image (mgNegExample n hn)
    have hsum_le : ∑ e ∈ Missed, mgDist n hn e ≤
        cqError (mgDist n hn) (mgTargetCQ n hn) qH := by
      refine sum_le_cqError (mgDist n hn) (mgTargetCQ n hn) qH Missed fun e he ↦ ?_
      obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.1 he
      have hβ_not : β ∉ S' := (Finset.mem_sdiff.1 hβ).2
      have hqH_t : cqConcept qH (mgNegExample n hn β) = true :=
        (cqConcept_eq_true_iff qH _).2 (hmisclass β hβ_not)
      have hqT_f : cqConcept (mgTargetCQ n hn) (mgNegExample n hn β) = false :=
        Bool.eq_false_iff.2 fun h ↦
          mgNegExample_not_eval n hn β ((cqConcept_eq_true_iff (mgTargetCQ n hn) _).1 h)
      rw [hqH_t, hqT_f]; decide
    have hcard_miss : 2 ^ (n - 1) < (Finset.univ \ S').card := by
      have hsub : S' ⊆ Finset.univ := Finset.subset_univ S'
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hsub, Finset.card_univ, Fintype.card_fun,
        Fintype.card_bool, Fintype.card_fin]
      have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
        have h1 : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_lhs => rw [h1, pow_succ]
        ring
      omega
    have hsum_eq : ∑ e ∈ Missed, mgDist n hn e =
        ((Finset.univ \ S').card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ h ↦ mgNegExample_injective n hn h)]
      simp only [mgDist_apply_neg, Finset.sum_const, nsmul_eq_mul]
    have hquarter_lt : ENNReal.ofReal (1 / 4 : ℝ) <
        ((Finset.univ \ S').card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
      have hq : ENNReal.ofReal (1 / 4 : ℝ) =
          ((2 ^ (n - 1) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        have h14 : ENNReal.ofReal (1 / 4 : ℝ) = ((2 : ℝ≥0∞) ^ 2)⁻¹ := by
          rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
          norm_num
        rw [h14]
        have hn1 : n + 1 = (n - 1) + 2 := by omega
        rw [hn1, pow_add, ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]
      rw [hq]
      have hne0 : ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ≠ 0 := by simp
      have hneTop : ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ≠ ⊤ := by simp
      rw [mul_comm ((2 ^ (n - 1) : ℕ) : ℝ≥0∞), mul_comm ((Finset.univ \ S').card : ℝ≥0∞)]
      exact ENNReal.mul_lt_mul_right hne0 hneTop (Nat.cast_lt.2 hcard_miss)
    exact lt_of_lt_of_le hquarter_lt (hsum_eq ▸ hsum_le)
  -- Sum `herr_good` over `s ∈ GoodS` to obtain failure probability `≥ μ(GoodS)`.
  have hfail_ge : (samplePMF (mgDist n hn) N).toMeasure GoodS ≤
      ((samplePMF (mgDist n hn) N).bind fun s ↦
        A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
          ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).toMeasure
        FailQ := by
    rw [PMF.toMeasure_bind_apply (samplePMF (mgDist n hn) N) _ FailQ MeasurableSet.of_discrete,
      PMF.toMeasure_apply (samplePMF (mgDist n hn) N) (s := GoodS)
        (Set.to_countable GoodS).measurableSet]
    refine tsum_le_tsum fun s ↦ ?_
    by_cases hs : s ∈ GoodS
    · rw [Set.indicator_of_mem hs]
      have h1 : (A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
          ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).toMeasure
          FailQ = 1 := by
        have hcompl : (A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
            ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).toMeasure
            FailQᶜ = 0 := by
          rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
          exact Set.disjoint_left.2 fun q hq hnot ↦ hnot (herr_good s hs q hq)
        have htot := measure_add_measure_compl
          (μ := (A.run mgSchema (labeledExamplesOfSample (mgTargetCQ n hn) s)
            ⟨mgTargetCQ n hn, self_fits_labeledExamplesOfSample (mgTargetCQ n hn) s⟩).toMeasure)
          (s := FailQ) MeasurableSet.of_discrete
        rw [hcompl, add_zero] at htot
        simpa using htot
      rw [h1, mul_one]
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  -- Combine `1 - (1/2)^N ≤ μ(GoodS) ≤ fail_prob ≤ 1/2` with `N ≥ 2` for a contradiction.
  have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) < 1 - (2 : ℝ≥0∞)⁻¹ ^ N := by
    have hpow : (2 : ℝ≥0∞)⁻¹ ^ N ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 :=
      pow_le_pow_of_le_one zero_le (by norm_num) hN_ge_2
    have hsub_ge : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ ^ 2 ≤ 1 - (2 : ℝ≥0∞)⁻¹ ^ N :=
      tsub_le_tsub_left hpow 1
    have hlt : ENNReal.ofReal (1 / 2 : ℝ) < 1 - (2 : ℝ≥0∞)⁻¹ ^ 2 := by
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      have hsq : (2 : ℝ≥0∞)⁻¹ ^ 2 = (4 : ℝ≥0∞)⁻¹ := by
        rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp))]; norm_num
      have hsum_lt : (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ < 1 := by
        calc (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ < (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ :=
              ENNReal.add_lt_add_left (by simp) (ENNReal.inv_lt_inv.2 (by norm_num))
          _ = 1 := ENNReal.inv_two_add_inv_two
      rw [h12, hsq]
      by_contra hle
      push Not at hle
      have h1le : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by
        calc (1 : ℝ≥0∞) = (1 - (4 : ℝ≥0∞)⁻¹) + (4 : ℝ≥0∞)⁻¹ :=
              (tsub_add_cancel_of_le (by norm_num : (4 : ℝ≥0∞)⁻¹ ≤ 1)).symm
          _ ≤ (2 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := add_le_add hle le_rfl
      exact not_lt_of_ge h1le hsum_lt
    exact lt_of_lt_of_le hlt hsub_ge
  exact not_lt_of_ge (hfail_le.trans' (hfail_ge.trans' (prob_pos_in_sample_ge n hn N))) hhalf_lt

/-- Corollary of Theorem 4 for weakly most-general fitting algorithms (Section 2.2 / Section 3):
any unary fitting algorithm that always produces a weakly most-general fitting CQ (when it exists)
is not a sample-efficient PAC learning algorithm. -/
theorem weakly_most_general_not_sample_efficient_pac (A : CQAlgorithm 1)
    (hA : A.IsWeaklyMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithm 1 A :=
  strongly_most_general_not_sample_efficient_pac A hA.toIsStronglyMostGeneralFittingAlg

/-- Corollary of Theorem 4 for minimal-basis most-general fitting algorithms (Section 3): any
unary fitting algorithm that always produces an element of a subset-minimal basis of most-general
fitting CQs (when a basis exists) is not a sample-efficient PAC learning algorithm. -/
theorem minimal_basis_most_general_not_sample_efficient_pac (A : CQAlgorithm 1)
    (hA : A.IsMinimalBasisMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithm 1 A :=
  strongly_most_general_not_sample_efficient_pac A hA.toIsStronglyMostGeneralFittingAlg

/-- Multi-arity version of Theorem 4: no CQ fitting algorithm defined across all arities that
always produces a strongly most-general fitting CQ (when it exists) is a sample-efficient PAC
learning algorithm. -/
theorem strongly_most_general_not_sample_efficient_pac_all_arities (A : MultiArityCQAlgorithm)
    (hA : ∀ k, (A.toArity k).IsStronglyMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithmAllArities A := fun hse ↦ by
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithmAllArities_iff.1 hse
  exact strongly_most_general_not_sample_efficient_pac (A.toArity 1) (hA 1)
    (isSampleEfficientPACLearningAlgorithm_iff.2 ⟨m, hpoly, hpac 1⟩)

/-- Multi-arity version of the weakly most-general corollary of Theorem 4. -/
theorem weakly_most_general_not_sample_efficient_pac_all_arities (A : MultiArityCQAlgorithm)
    (hA : ∀ k, (A.toArity k).IsWeaklyMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithmAllArities A := fun hse ↦ by
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithmAllArities_iff.1 hse
  exact weakly_most_general_not_sample_efficient_pac (A.toArity 1) (hA 1)
    (isSampleEfficientPACLearningAlgorithm_iff.2 ⟨m, hpoly, hpac 1⟩)

/-- Multi-arity version of the minimal-basis most-general corollary of Theorem 4. -/
theorem minimal_basis_most_general_not_sample_efficient_pac_all_arities
    (A : MultiArityCQAlgorithm)
    (hA : ∀ k, (A.toArity k).IsMinimalBasisMostGeneralFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithmAllArities A := fun hse ↦ by
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithmAllArities_iff.1 hse
  exact minimal_basis_most_general_not_sample_efficient_pac (A.toArity 1) (hA 1)
    (isSampleEfficientPACLearningAlgorithm_iff.2 ⟨m, hpoly, hpac 1⟩)

end DistributionAndTheorem4

end Papers.arxiv_2312_03407
