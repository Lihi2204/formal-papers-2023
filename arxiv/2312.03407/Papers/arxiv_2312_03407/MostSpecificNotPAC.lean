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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Most-Specific Fittings Preclude Sample-Efficient PAC Learning

This module formalizes Section 4 of ten Cate, Funk, Jung, and Lutz, *Extremal Fitting CQs do not
Generalize* (`arXiv:2312.03407`), culminating in Theorem 5
(`thm:most-specific-is-not-sample-efficient`) and its multi-arity corollary.

## Main definitions

* `Papers.arxiv_2312_03407.MSRel`, `msSchema`: the two-symbol schema `{A, R}` of Section 4.
* `Papers.arxiv_2312_03407.msTargetCQ`: the unary target CQ `q_T(x₀) :- A(x₀)` of size `1`.
* `Papers.arxiv_2312_03407.msHalfSubsets`: the family `N^{1/2}` of `r`-element subsets of
  `Fin (2 * r)` (cardinality `Nat.choose (2 * r) r`).
* `Papers.arxiv_2312_03407.msSubsetPath`, `msFullPath`: the path instances `I_S` and
  `I_{1,...,n}`.
* `Papers.arxiv_2312_03407.msPosExample`: the positive examples `(I'_S, a₀)` obtained by
  adding `A(a₀)` to the Lemma 1 relativized dual `(J_S, a₀)` and reindexing into `ℕ`.
* `Papers.arxiv_2312_03407.msDist`: the uniform distribution `P` over
  `{(I'_S, a₀) | S ∈ N^{1/2}}`.

## Main results

* `Papers.arxiv_2312_03407.most_specific_not_sample_efficient_pac`: **Theorem 5**
  (`thm:most-specific-is-not-sample-efficient`) — no unary fitting algorithm that always produces
  a most-specific fitting CQ is a sample-efficient PAC learning algorithm.
* `Papers.arxiv_2312_03407.most_specific_not_sample_efficient_pac_all_arities`: multi-arity
  version of Theorem 5.
-/

public section

namespace Papers.arxiv_2312_03407

open MeasureTheory
open scoped ENNReal NNReal

section SchemaAndExamples

/-- Relation symbols `{A, R}` used in Section 4 (Theorem 5). -/
inductive MSRel : Type
  | A
  | R
  deriving DecidableEq

instance instFintypeMSRel : Fintype MSRel :=
  ⟨{.A, .R}, fun r ↦ by cases r <;> simp⟩

/-- The Section 4 schema containing unary symbol `A` and binary symbol `R`. -/
abbrev msSchema : Schema.{0} where
  Rel := MSRel
  arity
    | .A => 1
    | .R => 2

theorem msSchema_size : msSchema.size = 5 := by
  rw [Schema.size_eq_sum]
  change ∑ r : MSRel, (msSchema.arity r + 1) = 5
  rfl

/-- Target unary CQ `q_T(x₀) :- A(x₀)` of Section 4. -/
def msTargetCQ : ConjunctiveQuery msSchema ℕ 1 where
  body := ⟨{unaryFact (S := msSchema) .A rfl 0}⟩
  ans := fun _ ↦ 0
  ans_mem_adom := fun _ ↦ unaryFact_mem_adom (Finset.mem_singleton_self _)

theorem msTargetCQ_size : msTargetCQ.size = 1 := by
  rw [ConjunctiveQuery.size_eq_body_size, DatabaseInstance.size_eq_card]
  change ({unaryFact (S := msSchema) .A rfl 0} : Finset (Fact msSchema ℕ)).card = 1
  exact Finset.card_singleton _

theorem msTargetCQ_eval_iff {Z : Type*} (e : DataExample msSchema Z 1) :
    msTargetCQ.Eval e.inst e.tuple ↔
      unaryFact (S := msSchema) .A rfl (e.tuple 0) ∈ e.inst.facts := by
  rw [ConjunctiveQuery.eval_iff_hom]
  constructor
  · intro hhom
    obtain ⟨h⟩ := hhom.nonempty
    have hf : unaryFact (S := msSchema) .A rfl 0 ∈ msTargetCQ.canonicalExample.inst.facts := by
      rw [ConjunctiveQuery.canonicalExample_inst]; exact Finset.mem_singleton_self _
    have hmap := h.map_fact _ hf
    have hEq : (⟨(unaryFact (S := msSchema) .A rfl 0).rel, fun l ↦
          (h.toFun ⟨(unaryFact (S := msSchema) .A rfl 0).args l,
            msTargetCQ.canonicalExample.inst.arg_mem_adom hf l⟩).1⟩ : Fact msSchema Z) =
        unaryFact (S := msSchema) .A rfl (e.tuple 0) := by
      refine Fact.ext_same_rel (funext fun l ↦ ?_)
      have hsub : (⟨(unaryFact (S := msSchema) .A rfl 0).args l,
            msTargetCQ.canonicalExample.inst.arg_mem_adom hf l⟩ :
            msTargetCQ.canonicalExample.inst.adom) =
          ⟨msTargetCQ.canonicalExample.tuple 0,
            msTargetCQ.canonicalExample.tuple_mem_adom 0⟩ :=
        Subtype.ext (by dsimp only; rw [ConjunctiveQuery.canonicalExample_tuple]; rfl)
      rw [hsub]; exact h.map_tuple 0
    rwa [hEq] at hmap
  · intro hA
    let gFun : msTargetCQ.canonicalExample.inst.adom → e.inst.adom :=
      fun _ ↦ ⟨e.tuple 0, e.tuple_mem_adom 0⟩
    refine DataExample.Hom.of_hom ⟨⟨gFun, fun f hf ↦ ?_⟩, fun l ↦ ?_⟩
    · have hf' : f ∈ msTargetCQ.body.facts := by
        rwa [← ConjunctiveQuery.canonicalExample_inst]
      have hfEq : f = unaryFact (S := msSchema) .A rfl 0 := Finset.mem_singleton.1 hf'
      subst hfEq
      have hEq : (⟨(unaryFact (S := msSchema) .A rfl 0).rel, fun l ↦
            (gFun ⟨(unaryFact (S := msSchema) .A rfl 0).args l,
              msTargetCQ.canonicalExample.inst.arg_mem_adom hf l⟩).1⟩ : Fact msSchema Z) =
          unaryFact (S := msSchema) .A rfl (e.tuple 0) :=
        Fact.ext_same_rel (funext fun _ ↦ rfl)
      rw [hEq]; exact hA
    · have hl0 : l = 0 := Subsingleton.elim l 0
      subst hl0; rfl

/-- The family `N^{1/2}` of `r`-element subsets of `{0, ..., 2r - 1}` (shifted from `{1, ..., 2r}`
by `1` to match `Fin (2 * r)`). -/
def msHalfSubsets (r : ℕ) : Finset (Finset (Fin (2 * r))) :=
  (Finset.univ : Finset (Fin (2 * r))).powersetCard r

theorem msHalfSubsets_card (r : ℕ) : (msHalfSubsets r).card = Nat.choose (2 * r) r := by
  rw [msHalfSubsets, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem mem_msHalfSubsets_iff {r : ℕ} {S : Finset (Fin (2 * r))} :
    S ∈ msHalfSubsets r ↔ S.card = r := by
  simp [msHalfSubsets, Finset.mem_powersetCard]

/-- Path presentation of `I_S` (`S ⊆ Fin (2 * r)`): `R`-path of length `2 * r` with `A(b_{i+1})`
for every `i ∈ S`. -/
def msSubsetPath (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    PathPresentation msSchema ℕ where
  len := 2 * r
  len_pos := by omega
  verts := fun i ↦ i.val
  verts_injective := fun _ _ h ↦ Fin.ext h
  edgeRel := fun _ ↦ .R
  edgeRel_arity := fun _ ↦ rfl
  unaryPreds := fun i ↦ if i ∈ S then {.A} else ∅
  unaryPreds_arity := fun i P hP ↦ by
    split_ifs at hP
    · rw [Finset.mem_singleton.1 hP]
    · exact (Finset.notMem_empty P hP).elim

/-- The full path presentation `I_{1, ..., 2r}` with `A` at every non-root vertex. -/
def msFullPath (r : ℕ) (hr : 0 < r) : PathPresentation msSchema ℕ :=
  msSubsetPath r hr Finset.univ

theorem msSubsetPath_size_le (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msSubsetPath r hr S).toInstance.size ≤ 4 * r := by
  rw [(msSubsetPath r hr S).size_eq]
  have hsum : ∑ i : Fin (msSubsetPath r hr S).len, ((msSubsetPath r hr S).unaryPreds i).card ≤
      2 * r := by
    change ∑ i : Fin (2 * r), ((if i ∈ S then ({MSRel.A} : Finset MSRel) else ∅)).card ≤ 2 * r
    calc ∑ i : Fin (2 * r), (if i ∈ S then ({MSRel.A} : Finset MSRel) else ∅).card
        ≤ ∑ _i : Fin (2 * r), 1 := Finset.sum_le_sum fun i _ ↦ by
          split_ifs <;> simp
      _ = 2 * r := by simp
  change 2 * r + ∑ i : Fin (msSubsetPath r hr S).len,
    ((msSubsetPath r hr S).unaryPreds i).card ≤ 4 * r
  omega

theorem msSubsetPath_hom_iff (r : ℕ) (hr : 0 < r) (S₁ S₂ : Finset (Fin (2 * r))) :
    (msSubsetPath r hr S₁).toExample.Hom (msSubsetPath r hr S₂).toExample ↔ S₁ ⊆ S₂ := by
  classical
  rw [path_hom_iff]
  constructor
  · rintro ⟨_, _, hun⟩ i hi
    have hmem : MSRel.A ∈ (msSubsetPath r hr S₁).unaryPreds i := by
      change MSRel.A ∈ (if i ∈ S₁ then ({MSRel.A} : Finset MSRel) else ∅)
      rw [ite_eq_left hi]; exact Finset.mem_singleton_self _
    have hmem2 := hun i hmem
    change MSRel.A ∈ (if i ∈ S₂ then ({MSRel.A} : Finset MSRel) else ∅) at hmem2
    split_ifs at hmem2 with hi2
    · exact hi2
    · exact (Finset.notMem_empty _ hmem2).elim
  · intro hsub
    refine ⟨le_rfl, fun _ ↦ rfl, fun i P hP ↦ ?_⟩
    dsimp only [msSubsetPath] at hP ⊢
    split_ifs at hP with hi1
    · have hi2 : (⟨i.val, i.isLt⟩ : Fin (2 * r)) ∈ S₂ := hsub hi1
      rw [ite_eq_left hi2]; exact hP
    · exact (Finset.notMem_empty P hP).elim

theorem msSubsetPath_hom_full (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msSubsetPath r hr S).toExample.Hom (msFullPath r hr).toExample :=
  (msSubsetPath_hom_iff r hr S Finset.univ).2 (Finset.subset_univ S)

private theorem msSubsetPath_len_gt_one (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    1 < (msSubsetPath r hr S).len ∨
      ((msSubsetPath r hr S).unaryPreds ⟨0, (msSubsetPath r hr S).len_pos⟩).Nonempty :=
  Or.inl (by change 1 < 2 * r; omega)

/-- Core Lemma 1 dual `(J_S, a₀)` of `(I_S, b₀)` relative to `(I_{1,...,2r}, b₀)`. -/
noncomputable def msDualCore (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    DataExample msSchema (Fin (2 * r + 1) × DualTag msSchema) 1 :=
  DualTag.pathDualCoreExample (msSubsetPath r hr S) (msFullPath r hr)
    (msSubsetPath_len_gt_one r hr S)

/-- Augmented core example `(I'_S, a₀)` obtained by inserting `A(a₀)` into `J_S`. -/
noncomputable def msAugCore (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    DataExample msSchema (Fin (2 * r + 1) × DualTag msSchema) 1 := by
  classical
  exact
    { inst := ⟨insert (unaryFact (S := msSchema) .A rfl (0, DualTag.nextEdge 0))
        (DualTag.dualInstance (msSubsetPath r hr S) (msFullPath r hr)).facts⟩
      tuple := fun _ ↦ (0, DualTag.nextEdge 0)
      tuple_mem_adom := fun _ ↦ unaryFact_mem_adom (Finset.mem_insert_self _ _) }

private theorem msAugCore_facts (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    ∀ f, f ∈ (msAugCore r hr S).inst.facts ↔
      f = unaryFact (S := msSchema) .A rfl (0, DualTag.nextEdge 0) ∨
        f ∈ (DualTag.dualInstance (msSubsetPath r hr S) (msFullPath r hr)).facts := by
  classical
  intro f
  change f ∈ insert _ _ ↔ _
  exact Finset.mem_insert

theorem msAugCore_size_le (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msAugCore r hr S).inst.size ≤ 4 * r * (4 * r + 1) ^ 2 + 1 := by
  classical
  rw [DatabaseInstance.size_eq_card]
  have hfactsEq : (msAugCore r hr S).inst.facts =
      insert (unaryFact (S := msSchema) .A rfl (0, DualTag.nextEdge 0))
        (DualTag.dualInstance (msSubsetPath r hr S) (msFullPath r hr)).facts := by
    ext f; exact (msAugCore_facts r hr S f).trans Finset.mem_insert.symm
  have hins : (msAugCore r hr S).inst.facts.card ≤
      (DualTag.dualInstance (msSubsetPath r hr S) (msFullPath r hr)).facts.card + 1 := by
    rw [hfactsEq]; exact Finset.card_insert_le _ _
  have hdual := DualTag.dualInstance_size_le (msSubsetPath r hr S) (msFullPath r hr)
  rw [DatabaseInstance.size_eq_card] at hdual
  have h1 := msSubsetPath_size_le r hr S
  have h2 := msSubsetPath_size_le r hr Finset.univ
  have hmul : (msFullPath r hr).toInstance.size * ((msSubsetPath r hr S).toInstance.size + 1) ^ 2 ≤
      4 * r * (4 * r + 1) ^ 2 :=
    Nat.mul_le_mul h2 (Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 2)
  omega

theorem msDualCore_hom_augCore (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msDualCore r hr S).Hom (msAugCore r hr S) := by
  have hsub : (msDualCore r hr S).inst.facts ⊆ (msAugCore r hr S).inst.facts := by
    intro f hf
    rw [msDualCore, DualTag.pathDualCoreExample_inst] at hf
    exact (msAugCore_facts r hr S f).2 (Or.inr hf)
  have hadom : ∀ x ∈ (msDualCore r hr S).inst.adom, x ∈ (msAugCore r hr S).inst.adom := by
    intro x hx
    obtain ⟨f, hf, l, rfl⟩ := DatabaseInstance.mem_adom_iff.1 hx
    exact (msAugCore r hr S).inst.arg_mem_adom (hsub hf) l
  refine DataExample.Hom.of_hom ⟨⟨fun a ↦ ⟨a.1, hadom a.1 a.2⟩, fun f hf ↦ hsub hf⟩, fun l ↦ ?_⟩
  have hl0 : l = 0 := Subsingleton.elim l 0
  subst hl0
  change (msDualCore r hr S).tuple 0 = (0, DualTag.nextEdge 0)
  rw [msDualCore, DualTag.pathDualCoreExample_tuple]
  rfl

/-- Adding `A(a₀)` to `J_S` preserves `(I_S, b₀) ⇸ (I'_S, a₀)`, because every homomorphism from the
`R`-path `I_S` maps `b_k` to level `k`, so all unary atoms `A(b_{i+1})` land at levels `≥ 1 ≠ 0`
and never use the added root atom `A(a₀)`. -/
theorem msSubsetPath_not_hom_augCore (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    ¬ (msSubsetPath r hr S).toExample.Hom (msAugCore r hr S) := by
  intro hhom
  obtain ⟨h⟩ := hhom.nonempty
  have hlen : (msSubsetPath r hr S).len = 2 * r := rfl
  have hvm : ∀ j : Fin (2 * r + 1),
      (msSubsetPath r hr S).verts j ∈ (msSubsetPath r hr S).toExample.inst.adom :=
    fun j ↦ by rw [PathPresentation.toExample_inst]; exact (msSubsetPath r hr S).vert_mem_adom j
  -- First coordinate tracks path position along `R`-edges.
  have hlevel : ∀ k (hk : k ≤ 2 * r),
      (h.toFun ⟨(msSubsetPath r hr S).verts ⟨k, by omega⟩, hvm ⟨k, by omega⟩⟩).1.1.val = k := by
    intro k
    induction k with
    | zero =>
      intro _
      have hroot : (h.toFun ⟨(msSubsetPath r hr S).verts ⟨0, by omega⟩,
          hvm ⟨0, by omega⟩⟩).1 = (0, .nextEdge 0) := by
        have hsub : (⟨(msSubsetPath r hr S).verts ⟨0, by omega⟩, hvm ⟨0, by omega⟩⟩ :
            (msSubsetPath r hr S).toExample.inst.adom) =
            ⟨(msSubsetPath r hr S).toExample.tuple 0,
              (msSubsetPath r hr S).toExample.tuple_mem_adom 0⟩ :=
          Subtype.ext (by
            change 0 = (msSubsetPath r hr S).toExample.tuple 0
            rw [PathPresentation.toExample_tuple]; rfl)
        rw [hsub]; exact h.map_tuple 0
      rw [hroot]; rfl
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      let i : Fin (2 * r) := ⟨k, hk⟩
      have hf : binaryFact (S := msSchema) .R rfl ((msSubsetPath r hr S).verts i.castSucc)
          ((msSubsetPath r hr S).verts i.succ) ∈ (msSubsetPath r hr S).toExample.inst.facts := by
        rw [PathPresentation.toExample_inst]; exact (msSubsetPath r hr S).edge_mem_toInstance i
      have hmap := h.map_fact _ hf
      rcases (msAugCore_facts r hr S _).1 hmap with hA | hdual
      · exfalso
        have hrel : MSRel.R = MSRel.A := congrArg Fact.rel hA
        cases hrel
      · rcases (DualTag.mem_dualInstance_facts_iff (msSubsetPath r hr S)
            (msFullPath r hr)).1 hdual with
            ⟨j, t1, t2, _, _, _, hj⟩ | ⟨j, P, hP, t', _, _, hj⟩
        · have h0 := fact_args_congr_eq hj 0 (by rw [binaryFact_rel]; decide)
            (by rw [binaryFact_rel, (msFullPath r hr).edgeRel_arity j]; omega)
          have h1 := fact_args_congr_eq hj 1 (by rw [binaryFact_rel]; decide)
            (by rw [binaryFact_rel, (msFullPath r hr).edgeRel_arity j]; omega)
          simp only [binaryFact_args, ↓reduceIte, one_ne_zero] at h0 h1
          have hsub0 : (⟨(msSubsetPath r hr S).verts i.castSucc,
              (msSubsetPath r hr S).toExample.inst.arg_mem_adom hf
                ⟨0, by rw [binaryFact_rel]; decide⟩⟩ :
              (msSubsetPath r hr S).toExample.inst.adom) =
              ⟨(msSubsetPath r hr S).verts ⟨k, by omega⟩, hvm ⟨k, by omega⟩⟩ := Subtype.ext rfl
          rw [hsub0] at h0
          have hjval : j.val = k := by
            have := congrArg (fun x : Fin (2 * r + 1) × DualTag msSchema ↦ x.1.val) h0
            simpa [ihk] using this.symm
          have hsub1 : (⟨(msSubsetPath r hr S).verts i.succ,
              (msSubsetPath r hr S).toExample.inst.arg_mem_adom hf
                ⟨1, by rw [binaryFact_rel]; decide⟩⟩ :
              (msSubsetPath r hr S).toExample.inst.adom) =
              ⟨(msSubsetPath r hr S).verts ⟨k + 1, by omega⟩, hvm ⟨k + 1, by omega⟩⟩ :=
            Subtype.ext rfl
          rw [hsub1] at h1
          have := congrArg (fun x : Fin (2 * r + 1) × DualTag msSchema ↦ x.1.val) h1
          simpa [hjval] using this
        · exfalso
          have hrel : MSRel.R = P := congrArg Fact.rel hj
          have ha := (msFullPath r hr).unaryPreds_arity j P hP
          rw [← hrel] at ha
          cases ha
  -- Hence every mapped fact of `I_S` already lies in `dualInstance`, contradicting Lemma 1.
  have hfact_dual : ∀ f (hf : f ∈ (msSubsetPath r hr S).toExample.inst.facts),
      (⟨f.rel, fun l ↦
        (h.toFun ⟨f.args l, (msSubsetPath r hr S).toExample.inst.arg_mem_adom hf l⟩).1⟩ :
        Fact msSchema (Fin (2 * r + 1) × DualTag msSchema)) ∈
        (msDualCore r hr S).inst.facts := by
    intro f hf
    rw [msDualCore, DualTag.pathDualCoreExample_inst]
    have hmap := h.map_fact f hf
    rcases (msAugCore_facts r hr S _).1 hmap with hA | hdual
    · exfalso
      have hf' : f ∈ (msSubsetPath r hr S).toInstance.facts := by
        rwa [← PathPresentation.toExample_inst]
      rcases (msSubsetPath r hr S).mem_toInstance_facts_iff.1 hf' with
          ⟨i, rfl⟩ | ⟨i, P, hP, rfl⟩
      · have hrel : MSRel.R = MSRel.A := congrArg Fact.rel hA
        cases hrel
      · have hPa := (msSubsetPath r hr S).unaryPreds_arity i P hP
        have h0 := fact_args_congr_eq hA 0
          (by rw [unaryFact_rel, hPa]; omega)
          (by rw [unaryFact_rel]; decide)
        simp only [unaryFact_args] at h0
        have hi_lt : i.val < 2 * r := by have := i.isLt; omega
        have hsub : (⟨(msSubsetPath r hr S).verts i.succ,
            (msSubsetPath r hr S).toExample.inst.arg_mem_adom hf
              ⟨0, by rw [unaryFact_rel, hPa]; omega⟩⟩ :
            (msSubsetPath r hr S).toExample.inst.adom) =
            ⟨(msSubsetPath r hr S).verts ⟨i.val + 1, by omega⟩, hvm ⟨i.val + 1, by omega⟩⟩ :=
          Subtype.ext rfl
        rw [hsub] at h0
        have hfst := congrArg (fun x : Fin (2 * r + 1) × DualTag msSchema ↦ x.1.val) h0
        rw [hlevel (i.val + 1) (by omega)] at hfst
        simp at hfst
    · exact hdual
  have htoCore : (msSubsetPath r hr S).toExample.Hom (msDualCore r hr S) := by
    refine DataExample.Hom.of_hom ⟨⟨fun a ↦ ⟨(h.toFun a).1, ?_⟩, hfact_dual⟩, fun l ↦ ?_⟩
    · obtain ⟨f, hf, l, hfl⟩ := DatabaseInstance.mem_adom_iff.1 a.2
      have hsub : (⟨f.args l, (msSubsetPath r hr S).toExample.inst.arg_mem_adom hf l⟩ :
          (msSubsetPath r hr S).toExample.inst.adom) = a := Subtype.ext hfl
      rw [← hsub]
      exact (msDualCore r hr S).inst.arg_mem_adom (hfact_dual f hf) l
    · have hmt : (h.toFun ⟨(msSubsetPath r hr S).toExample.tuple l,
          (msSubsetPath r hr S).toExample.tuple_mem_adom l⟩).1 = (0, DualTag.nextEdge 0) :=
        h.map_tuple l
      have hct : (msDualCore r hr S).tuple l = (0, DualTag.nextEdge 0) :=
        DualTag.pathDualCoreExample_tuple _ _ _ l
      exact hmt.trans hct.symm
  exact DualTag.not_hom_pathDualCoreExample (msSubsetPath r hr S) (msFullPath r hr)
    (msSubsetPath_hom_full r hr S) (msSubsetPath_len_gt_one r hr S) htoCore

/-- Positive example `(I'_S, a₀)` over `ℕ`, obtained by reindexing `msAugCore` into `ℕ`. -/
noncomputable def msPosExample (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    DataExample msSchema ℕ 1 :=
  (msAugCore r hr S).exists_iso_nat.choose

private theorem msPosExample_spec (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msPosExample r hr S).inst.size = (msAugCore r hr S).inst.size ∧
      (msAugCore r hr S).HomEquiv (msPosExample r hr S) :=
  (msAugCore r hr S).exists_iso_nat.choose_spec

theorem msPosExample_size_le (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    (msPosExample r hr S).inst.size ≤ 4 * r * (4 * r + 1) ^ 2 + 1 :=
  (msPosExample_spec r hr S).1.le.trans (msAugCore_size_le r hr S)

theorem msTargetCQ_eval_pos (r : ℕ) (hr : 0 < r) (S : Finset (Fin (2 * r))) :
    msTargetCQ.Eval (msPosExample r hr S).inst (msPosExample r hr S).tuple := by
  have hcore : msTargetCQ.Eval (msAugCore r hr S).inst (msAugCore r hr S).tuple :=
    (msTargetCQ_eval_iff _).2 ((msAugCore_facts r hr S _).2 (Or.inl rfl))
  rw [ConjunctiveQuery.eval_iff_hom] at hcore ⊢
  exact hcore.trans (msPosExample_spec r hr S).2.mp

theorem msSubsetPath_hom_pos_iff (r : ℕ) (hr : 0 < r) {S₁ S₂ : Finset (Fin (2 * r))}
    (hS₁ : S₁ ∈ msHalfSubsets r) (hS₂ : S₂ ∈ msHalfSubsets r) :
    (msSubsetPath r hr S₁).toExample.Hom (msPosExample r hr S₂) ↔ S₁ ≠ S₂ := by
  constructor
  · intro h rfl
    exact msSubsetPath_not_hom_augCore r hr S₁ (h.trans (msPosExample_spec r hr S₁).2.mpr)
  · intro hne
    have hnot : ¬ (msSubsetPath r hr S₂).toExample.Hom (msSubsetPath r hr S₁).toExample := by
      rw [msSubsetPath_hom_iff]
      intro hsub
      exact hne (Finset.eq_of_subset_of_card_le hsub
        (by rw [mem_msHalfSubsets_iff.1 hS₁, mem_msHalfSubsets_iff.1 hS₂])).symm
    have hdual := (DualTag.pathDualCoreExample_isHomDuality (msSubsetPath r hr S₂)
      (msFullPath r hr) (msSubsetPath_hom_full r hr S₂)
      (msSubsetPath_len_gt_one r hr S₂)).iff_of_hom (msSubsetPath_hom_full r hr S₁)
    have htoCore : (msSubsetPath r hr S₁).toExample.Hom (msDualCore r hr S₂) := by
      by_contra hnotD
      obtain ⟨f, hf, hfe⟩ := hdual.2 fun d hd he'd ↦ by
        rw [Finset.mem_singleton.1 hd] at he'd; exact hnotD he'd
      rw [Finset.mem_singleton.1 hf] at hfe
      exact hnot hfe
    exact (htoCore.trans (msDualCore_hom_augCore r hr S₂)).trans
      (msPosExample_spec r hr S₂).2.mp

theorem msPosExample_injOn (r : ℕ) (hr : 0 < r) :
    Set.InjOn (msPosExample r hr) (msHalfSubsets r : Set (Finset (Fin (2 * r)))) := by
  intro S₁ hS₁ S₂ hS₂ hEq
  by_contra hne
  have h1 : (msSubsetPath r hr S₁).toExample.Hom (msPosExample r hr S₂) :=
    (msSubsetPath_hom_pos_iff r hr hS₁ hS₂).2 hne
  rw [← hEq] at h1
  exact (msSubsetPath_hom_pos_iff r hr hS₁ hS₁).1 h1 rfl

end SchemaAndExamples

section DistributionAndTheorem5

private noncomputable def msBasePMF (r : ℕ) :
    PMF {S : Finset (Fin (2 * r)) // S ∈ msHalfSubsets r} :=
  ⟨fun _ ↦ ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹, by
    have hsum : ∑ _x : {S : Finset (Fin (2 * r)) // S ∈ msHalfSubsets r},
        ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ = 1 := by
      have hcard : Fintype.card {S : Finset (Fin (2 * r)) // S ∈ msHalfSubsets r} =
          Nat.choose (2 * r) r := by
        rw [Fintype.card_coe, msHalfSubsets_card]
      have hpos : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
      simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hpos.ne') (ENNReal.natCast_ne_top _)
    exact hsum ▸ hasSum_fintype _⟩

/-- The Section 4 distribution `P`: uniform over `{(I'_S, a₀) | S ∈ N^{1/2}}` and `0` elsewhere. -/
noncomputable def msDist (r : ℕ) (hr : 0 < r) : PMF (DataExample msSchema ℕ 1) :=
  (msBasePMF r).bind fun S ↦ PMF.pure (msPosExample r hr S.1)

theorem msDist_apply_pos (r : ℕ) (hr : 0 < r) {S : Finset (Fin (2 * r))}
    (hS : S ∈ msHalfSubsets r) :
    msDist r hr (msPosExample r hr S) = ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ := by
  rw [msDist, PMF.bind_apply]
  rw [tsum_eq_single (⟨S, hS⟩ : {T // T ∈ msHalfSubsets r})]
  · simp only [PMF.pure_apply, ↓reduceIte, mul_one]; rfl
  · intro T hT
    have hne : msPosExample r hr S ≠ msPosExample r hr T.1 := fun h ↦
      hT (Subtype.ext (msPosExample_injOn r hr hS T.2 h).symm)
    simp [PMF.pure_apply, hne]

theorem mem_support_msDist_iff (r : ℕ) (hr : 0 < r) (e : DataExample msSchema ℕ 1) :
    e ∈ (msDist r hr).support ↔ ∃ S ∈ msHalfSubsets r, e = msPosExample r hr S := by
  rw [msDist, PMF.mem_support_bind_iff]
  constructor
  · rintro ⟨⟨S, hS⟩, _, hmem⟩
    exact ⟨S, hS, (PMF.mem_support_pure_iff _ _).1 hmem⟩
  · rintro ⟨S, hS, rfl⟩
    refine ⟨⟨S, hS⟩, ?_, by simp⟩
    rw [PMF.mem_support_iff]
    change ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ ≠ 0
    simp [ENNReal.natCast_ne_top]

theorem msDist_support_size_le (r : ℕ) (hr : 0 < r) :
    ∀ e ∈ (msDist r hr).support, e.inst.size ≤ 4 * r * (4 * r + 1) ^ 2 + 1 := by
  intro e he
  obtain ⟨S, _, rfl⟩ := (mem_support_msDist_iff r hr e).1 he
  exact msPosExample_size_le r hr S

/-- Elementary central binomial asymptotic bound: `2 · max(C · (12 + 4r(4r+1)²)^d, 1) < C(2r, r)`
for sufficiently large `r ≥ 1`. -/
private theorem exists_ms_r (C d : ℕ) :
    ∃ r : ℕ, 0 < r ∧
      2 * max (C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d) 1 < Nat.choose (2 * r) r := by
  have hbinom : ∀ m : ℕ, 2 ^ (2 * m) ≤ (2 * m + 1) * Nat.choose (2 * m) m := by
    intro m
    calc 2 ^ (2 * m) = ∑ k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) k :=
          (Nat.sum_range_choose (2 * m)).symm
      _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), Nat.choose (2 * m) m :=
          Finset.sum_le_sum fun k _ ↦ by
            have hmid := Nat.choose_le_middle k (2 * m)
            simpa [Nat.mul_div_cancel_left m (by omega : 0 < 2)] using hmid
      _ = (2 * m + 1) * Nat.choose (2 * m) m := by simp
  let A : ℕ := 112 * (4 * d + 2) ^ 3
  let t : ℕ := max (max (C + 1) A) 4
  let r : ℕ := (4 * d + 2) * t
  have ht4 : 4 ≤ t := le_max_right _ _
  have htC : C < t :=
    lt_of_lt_of_le (Nat.lt_succ_self C) ((le_max_left _ _).trans (le_max_left _ _))
  have htA : A ≤ t := (le_max_right _ _).trans (le_max_left _ _)
  have hr_pos : 0 < r := by
    dsimp only [r]; exact Nat.mul_pos (by omega) (by omega)
  have hpoly_le : 12 + 4 * r * (4 * r + 1) ^ 2 ≤ 112 * r ^ 3 := by
    have h1 : 4 * r + 1 ≤ 5 * r := by omega
    have h2 : (4 * r + 1) ^ 2 ≤ (5 * r) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : 4 * r * (4 * r + 1) ^ 2 ≤ 100 * r ^ 3 := by
      calc 4 * r * (4 * r + 1) ^ 2 ≤ 4 * r * (5 * r) ^ 2 := Nat.mul_le_mul_left _ h2
        _ = 100 * r ^ 3 := by ring
    have h13 : 1 ≤ r ^ 3 := Nat.one_le_pow 3 r hr_pos
    omega
  have hbase : 12 + 4 * r * (4 * r + 1) ^ 2 ≤ 2 ^ (4 * t) := by
    calc 12 + 4 * r * (4 * r + 1) ^ 2
        ≤ 112 * r ^ 3 := hpoly_le
      _ = A * t ^ 3 := by dsimp only [A, r]; ring
      _ ≤ t * t ^ 3 := Nat.mul_le_mul_right _ htA
      _ = t ^ 4 := by ring
      _ ≤ (2 ^ t) ^ 4 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 4
      _ = 2 ^ (4 * t) := by rw [← pow_mul]; ring_nf
  have hC_lt : C < 2 ^ t := htC.trans (Nat.lt_two_pow_self (n := t))
  have hmain : max (C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d) 1 < 2 ^ ((4 * d + 1) * t) := by
    refine max_lt ?_ ?_
    · calc C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d
          ≤ C * (2 ^ (4 * t)) ^ d := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hbase d)
        _ < 2 ^ t * (2 ^ (4 * t)) ^ d :=
            Nat.mul_lt_mul_of_pos_right hC_lt (Nat.pow_pos (Nat.pow_pos (by omega)))
        _ = 2 ^ ((4 * d + 1) * t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    · have hexp : 1 ≤ (4 * d + 1) * t := by nlinarith
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ ((4 * d + 1) * t) := Nat.pow_le_pow_right (by omega) hexp
  have hfac : 2 * (2 * r + 1) ≤ 2 ^ (2 * t) := by
    have h6 : 2 * (2 * r + 1) ≤ 6 * r := by omega
    have h6A : 6 * (4 * d + 2) ≤ A := by
      dsimp only [A]
      have h1 : 1 ≤ (4 * d + 2) ^ 2 := Nat.one_le_pow 2 _ (by omega)
      nlinarith
    calc 2 * (2 * r + 1) ≤ 6 * r := h6
      _ = (6 * (4 * d + 2)) * t := by dsimp only [r]; ring
      _ ≤ A * t := Nat.mul_le_mul_right t h6A
      _ ≤ t * t := Nat.mul_le_mul_right t htA
      _ = t ^ 2 := by ring
      _ ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := t)).le 2
      _ = 2 ^ (2 * t) := by rw [← pow_mul]; ring_nf
  have hprod : (2 * r + 1) * (2 * max (C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d) 1) <
      (2 * r + 1) * Nat.choose (2 * r) r := by
    calc (2 * r + 1) * (2 * max (C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d) 1)
        = (2 * (2 * r + 1)) * max (C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d) 1 := by ring
      _ < 2 ^ (2 * t) * 2 ^ ((4 * d + 1) * t) :=
          lt_of_le_of_lt (Nat.mul_le_mul_right _ hfac)
            (Nat.mul_lt_mul_of_pos_left hmain (Nat.pow_pos (by omega)))
      _ = 2 ^ ((4 * d + 3) * t) := by rw [← pow_add]; congr 1; ring
      _ ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by dsimp only [r]; nlinarith)
      _ ≤ (2 * r + 1) * Nat.choose (2 * r) r := hbinom r
  exact ⟨r, hr_pos, lt_of_mul_lt_mul_left hprod (Nat.zero_le _)⟩

/-- **Theorem 5** (`thm:most-specific-is-not-sample-efficient`): Let `A` be a fitting algorithm for
unary CQs that always produces a most-specific fitting CQ. Then `A` is not a sample-efficient PAC
learning algorithm. -/
theorem most_specific_not_sample_efficient_pac (A : CQAlgorithm 1)
    (hA : A.IsMostSpecificFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithm 1 A := by
  intro hse
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithm_iff.1 hse
  obtain ⟨C, d, hbound⟩ := hpoly.exists_nat_bound
  obtain ⟨r, hr, hr_large⟩ := exists_ms_r C d
  let sE : ℕ := 4 * r * (4 * r + 1) ^ 2 + 1
  let N : ℕ := max (m 2 2 msSchema.size 1 sE) 1
  have hN_ge_m : m 2 2 msSchema.size 1 sE ≤ N := le_max_left _ _
  have h2N_lt : 2 * N < Nat.choose (2 * r) r := by
    have hm_le : m 2 2 msSchema.size 1 sE ≤ C * (12 + 4 * r * (4 * r + 1) ^ 2) ^ d := by
      have hb := hbound 2 2 msSchema.size 1 sE (by norm_num) (by norm_num)
      have hcast : ((2 : ℝ) + 2 + (msSchema.size : ℝ) + (1 : ℕ) + (sE : ℕ) + 1) =
          ((12 + 4 * r * (4 * r + 1) ^ 2 : ℕ) : ℝ) := by
        rw [msSchema_size]; dsimp only [sE]; push_cast; ring
      rw [hcast] at hb
      exact_mod_cast hb
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (max_le_max_right 1 hm_le)) hr_large
  -- Apply the PAC guarantee at `ε = 1/2`, `δ = 1/2`, `S = msSchema`, `q_T = msTargetCQ`,
  -- `P = msDist r hr`, `s_Q = 1`, `s_E = sE`, sample size `N`.
  have hfail_le : ((samplePMF (msDist r hr) N).bind fun s ↦
      A.run msSchema (labeledExamplesOfSample msTargetCQ s)
        ⟨msTargetCQ, self_fits_labeledExamplesOfSample msTargetCQ s⟩).toMeasure
        {qH | ENNReal.ofReal (1 / 2 : ℝ) < cqError (msDist r hr) msTargetCQ qH} ≤
      ENNReal.ofReal (1 / 2 : ℝ) :=
    hpac.fail_le (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      msSchema 1 sE (msDist r hr) (msDist_support_size_le r hr) msTargetCQ msTargetCQ_size.le N
      (by rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]; exact hN_ge_m)
  -- Show that for EVERY sample `s` in the support of `samplePMF`, every `qH` returned by `A`
  -- has `cqError > 1/2`.
  let FailQ : Set (ConjunctiveQuery msSchema ℕ 1) :=
    {qH | ENNReal.ofReal (1 / 2 : ℝ) < cqError (msDist r hr) msTargetCQ qH}
  have herr_supp : ∀ s ∈ (samplePMF (msDist r hr) N).support,
      ∀ qH ∈ (A.run msSchema (labeledExamplesOfSample msTargetCQ s)
        ⟨msTargetCQ, self_fits_labeledExamplesOfSample msTargetCQ s⟩).support,
        qH ∈ FailQ := by
    intro s hs qH hqH
    have hs_i : ∀ i : Fin N, s i ∈ (msDist r hr).support :=
      mem_support_samplePMF_iff.1 hs
    let E := labeledExamplesOfSample msTargetCQ s
    have hEneg : E.neg = ∅ := by
      ext e
      rw [mem_neg_labeledExamplesOfSample_iff]
      simp only [Finset.notMem_empty, iff_false, not_and, not_not]
      rintro ⟨i, rfl⟩
      obtain ⟨S, _, hSi⟩ := (mem_support_msDist_iff r hr (s i)).1 (hs_i i)
      rw [hSi]; exact msTargetCQ_eval_pos r hr S
    have hqH_msf : IsMostSpecificFitting qH E :=
      hA.mostSpecific_of_mem_support msSchema E _ hqH
    -- Every `S ∈ N^{1/2}` whose positive example `(I'_S, a₀)` is not in `E.pos` is misclassified.
    classical
    let Missed : Finset (Finset (Fin (2 * r))) :=
      (msHalfSubsets r).filter fun S ↦ msPosExample r hr S ∉ E.pos
    have hmisclass : ∀ S ∈ Missed,
        ¬ qH.Eval (msPosExample r hr S).inst (msPosExample r hr S).tuple := by
      intro S hS hqH_eval
      have hS_half : S ∈ msHalfSubsets r := (Finset.mem_filter.1 hS).1
      have hS_notE : msPosExample r hr S ∉ E.pos := (Finset.mem_filter.1 hS).2
      let qS : ConjunctiveQuery msSchema ℕ 1 := (msSubsetPath r hr S).toExample.canonicalCQ
      have hqS_fits : qS.Fits E := by
        refine ConjunctiveQuery.Fits.mk (fun e he ↦ ?_) (fun e he ↦ ?_)
        · obtain ⟨⟨i, rfl⟩, _⟩ := (mem_pos_labeledExamplesOfSample_iff msTargetCQ s e).1 he
          obtain ⟨S', hS'_half, hSi⟩ := (mem_support_msDist_iff r hr (s i)).1 (hs_i i)
          have hne : S ≠ S' := by
            rintro rfl; exact hS_notE (hSi ▸ he)
          rw [hSi, DataExample.canonicalCQ_eval_iff_hom]
          exact (msSubsetPath_hom_pos_iff r hr hS_half hS'_half).2 hne
        · rw [hEneg] at he; exact (Finset.notMem_empty e he).elim
      have hcont : qH.Contained qS := hqH_msf.contained_of_fits hqS_fits
      have hS_hom_qH : (msSubsetPath r hr S).toExample.Hom qH.canonicalExample := by
        have h1 := (ConjunctiveQuery.contained_iff_hom qH qS).1 hcont
        simpa only [qS, DataExample.canonicalExample_canonicalCQ] using h1
      have hqH_hom_pos : qH.canonicalExample.Hom (msPosExample r hr S) :=
        (ConjunctiveQuery.eval_iff_hom qH _).1 hqH_eval
      exact (msSubsetPath_hom_pos_iff r hr hS_half hS_half).1 (hS_hom_qH.trans hqH_hom_pos) rfl
    have hsum_le : ∑ e ∈ Missed.image (msPosExample r hr), msDist r hr e ≤
        cqError (msDist r hr) msTargetCQ qH := by
      refine sum_le_cqError (msDist r hr) msTargetCQ qH _ fun e he ↦ ?_
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 he
      have hqH_f : cqConcept qH (msPosExample r hr S) = false :=
        Bool.eq_false_iff.2 fun h ↦
          hmisclass S hS ((cqConcept_eq_true_iff qH _).1 h)
      have hqT_t : cqConcept msTargetCQ (msPosExample r hr S) = true :=
        (cqConcept_eq_true_iff msTargetCQ _).2 (msTargetCQ_eval_pos r hr S)
      rw [hqH_f, hqT_t]; decide
    have hMissed_card : Nat.choose (2 * r) r < 2 * Missed.card := by
      let Hit : Finset (Finset (Fin (2 * r))) :=
        (msHalfSubsets r).filter fun S ↦ msPosExample r hr S ∈ E.pos
      have hpart : Hit.card + Missed.card = (msHalfSubsets r).card :=
        Finset.card_filter_add_card_filter_not _
      have hHit_le : Hit.card ≤ N := by
        have hsub : Hit.image (msPosExample r hr) ⊆ Finset.univ.image s := by
          intro e he
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 he
          obtain ⟨⟨i, hi⟩, _⟩ :=
            (mem_pos_labeledExamplesOfSample_iff msTargetCQ s _).1 (Finset.mem_filter.1 hS).2
          exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
        have hinjHit : Set.InjOn (msPosExample r hr) (Hit : Set (Finset (Fin (2 * r)))) :=
          (msPosExample_injOn r hr).mono (Finset.filter_subset _ _)
        calc Hit.card = (Hit.image (msPosExample r hr)).card :=
              (Finset.card_image_of_injOn hinjHit).symm
          _ ≤ (Finset.univ.image s).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
          _ = N := by simp
      rw [msHalfSubsets_card] at hpart
      omega
    have hinjM : Set.InjOn (msPosExample r hr) (Missed : Set (Finset (Fin (2 * r)))) :=
      (msPosExample_injOn r hr).mono (Finset.filter_subset _ _)
    have hsum_eq : ∑ e ∈ Missed.image (msPosExample r hr), msDist r hr e =
        (Missed.card : ℝ≥0∞) * ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ := by
      rw [Finset.sum_image (fun a ha b hb h ↦ hinjM ha hb h)]
      have hconst : ∀ S ∈ Missed,
          msDist r hr (msPosExample r hr S) = ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ :=
        fun S hS ↦ msDist_apply_pos r hr (Finset.mem_filter.1 hS).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hhalf_lt : ENNReal.ofReal (1 / 2 : ℝ) <
        (Missed.card : ℝ≥0∞) * ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ := by
      have hposC : 0 < Nat.choose (2 * r) r := Nat.choose_pos (by omega)
      have h12 : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
        norm_num
      rw [h12]
      have hL : (2 : ℝ≥0∞)⁻¹ * (2 * (Nat.choose (2 * r) r : ℝ≥0∞)) =
          (Nat.choose (2 * r) r : ℝ≥0∞) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
      have hR : (Missed.card : ℝ≥0∞) * ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ *
          (2 * (Nat.choose (2 * r) r : ℝ≥0∞)) = ((2 * Missed.card : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]
        calc (Missed.card : ℝ≥0∞) * ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ *
              (2 * (Nat.choose (2 * r) r : ℝ≥0∞))
            = (2 * (Missed.card : ℝ≥0∞)) *
              (((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ * (Nat.choose (2 * r) r : ℝ≥0∞)) := by ring
          _ = 2 * (Missed.card : ℝ≥0∞) * 1 := by
              rw [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 hposC.ne') (ENNReal.natCast_ne_top _)]
          _ = 2 * (Missed.card : ℝ≥0∞) := mul_one _
      have hprod_lt : (2 : ℝ≥0∞)⁻¹ * (2 * (Nat.choose (2 * r) r : ℝ≥0∞)) <
          (Missed.card : ℝ≥0∞) * ((Nat.choose (2 * r) r : ℝ≥0∞))⁻¹ *
            (2 * (Nat.choose (2 * r) r : ℝ≥0∞)) := by
        rw [hL, hR]; exact Nat.cast_lt.2 hMissed_card
      by_contra hle
      push Not at hle
      exact not_le_of_gt hprod_lt (mul_le_mul hle le_rfl zero_le zero_le)
    exact lt_of_lt_of_le hhalf_lt (hsum_eq ▸ hsum_le)
  -- Since `herr_supp` holds for EVERY sample in the support, failure probability equals `1 > 1/2`.
  have hfail_eq_one : ((samplePMF (msDist r hr) N).bind fun s ↦
      A.run msSchema (labeledExamplesOfSample msTargetCQ s)
        ⟨msTargetCQ, self_fits_labeledExamplesOfSample msTargetCQ s⟩).toMeasure FailQ = 1 := by
    have hcompl : ((samplePMF (msDist r hr) N).bind fun s ↦
        A.run msSchema (labeledExamplesOfSample msTargetCQ s)
          ⟨msTargetCQ, self_fits_labeledExamplesOfSample msTargetCQ s⟩).toMeasure FailQᶜ = 0 := by
      rw [PMF.toMeasure_apply_eq_zero_iff _ MeasurableSet.of_discrete]
      refine Set.disjoint_left.2 fun qH hqH hnot ↦ ?_
      rw [PMF.mem_support_bind_iff] at hqH
      obtain ⟨s, hs, hqHs⟩ := hqH
      exact hnot (herr_supp s hs qH hqHs)
    have htot := measure_add_measure_compl
      (μ := ((samplePMF (msDist r hr) N).bind fun s ↦
        A.run msSchema (labeledExamplesOfSample msTargetCQ s)
          ⟨msTargetCQ, self_fits_labeledExamplesOfSample msTargetCQ s⟩).toMeasure)
      (s := FailQ) MeasurableSet.of_discrete
    rw [hcompl, add_zero] at htot
    simpa using htot
  rw [hfail_eq_one] at hfail_le
  have hlt1 : ENNReal.ofReal (1 / 2 : ℝ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact not_lt_of_ge hfail_le hlt1

/-- Multi-arity version of Theorem 5: no CQ fitting algorithm defined across all arities that
always produces a most-specific fitting CQ is a sample-efficient PAC learning algorithm. -/
theorem most_specific_not_sample_efficient_pac_all_arities (A : MultiArityCQAlgorithm)
    (hA : ∀ k, (A.toArity k).IsMostSpecificFittingAlg) :
    ¬ IsSampleEfficientPACLearningAlgorithmAllArities A := fun hse ↦ by
  obtain ⟨m, hpoly, hpac⟩ := isSampleEfficientPACLearningAlgorithmAllArities_iff.1 hse
  exact most_specific_not_sample_efficient_pac (A.toArity 1) (hA 1)
    (isSampleEfficientPACLearningAlgorithm_iff.2 ⟨m, hpoly, hpac 1⟩)

end DistributionAndTheorem5

end Papers.arxiv_2312_03407
