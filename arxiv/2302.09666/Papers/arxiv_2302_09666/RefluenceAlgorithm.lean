module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elod P. Csirmaz, Laszlo Csirmaz,
   "Synchronizing Many Filesystems in Near Linear Time", arXiv:2302.09666 (v1),
   https://arxiv.org/abs/2302.09666. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2302_09666.BasicAlgorithms
public import Papers.arxiv_2302_09666.UpdateAndRefluence
import Mathlib.Data.List.Sort
import Mathlib.SetTheory.Cardinal.Order

/-!
# Lexicographic Node Order Existence, Sequence Canonization, and Refluence Checking

Formalization of universal existence of parent-consistent lexicographic node orders, set-execution
characterization of initial segments, concrete initial segments of the four-command example,
stable-sort sequence canonization, and near-linear refluence checking from `arXiv:2302.09666v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_09666.exists_linearOrder_isLexConsistent`
* `Papers.arxiv_2302_09666.isInitialSegment_iff_execSet_bind`,
  `Papers.arxiv_2302_09666.isInitialSegment_exampleSetE_iff`,
  `Papers.arxiv_2302_09666.properInitialSegment_exampleSetE_iff`
* `Papers.arxiv_2302_09666.stableSortCmdSeq`,
  `Papers.arxiv_2302_09666.cmdsOnNode_stableSortCmdSeq`,
  `Papers.arxiv_2302_09666.algCanonizeScan`, `Papers.arxiv_2302_09666.algCanonize`,
  `Papers.arxiv_2302_09666.algCanonize_eq_canonizeSet`,
  `Papers.arxiv_2302_09666.sameNodeChainOk`,
  `Papers.arxiv_2302_09666.breakingButCanonizableSeq`
* `Papers.arxiv_2302_09666.algIsRefluentScan`, `Papers.arxiv_2302_09666.algCheckRefluent`,
  `Papers.arxiv_2302_09666.algCheckRefluent_eq_true_iff`,
  `Papers.arxiv_2302_09666.cmdUpNode`, `Papers.arxiv_2302_09666.cmdUpCount`

## Source correspondence

* `\label{sec:algorithms}` (lines 1237–1239): `exists_linearOrder_isLexConsistent`.
* `\label{def:iseg}`, `\label{eq:example}` (Section 2.4, lines 837–856):
  `isInitialSegment_iff_execSet_bind`, `isInitialSegment_exampleSetE_iff`,
  `properInitialSegment_exampleSetE_iff`.
* `\label{alg:canonize}`, `\label{code:4}` (Section 4.3, lines 1409–1463): `stableSortCmdSeq`,
  `cmdsOnNode_stableSortCmdSeq`, `algCanonizeScan`, `algCanonize`, `algCanonize_eq_canonizeSet`,
  `sameNodeChainOk`, `breakingButCanonizableSeq`.
* `\label{alg:refluent}`, `\label{code:6}` (Section 5.1, lines 1748–1815): `algIsRefluentScan`,
  `algCheckRefluent`, `algIsRefluentScan_eq_true_iff`, `algCheckRefluent_eq_true_iff`,
  `cmdUpNode`, `cmdUpCount`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_09666

/-! ### 1. Universal Existence of Parent-Consistent Node Orders and Initial Segment Properties -/

section LexOrderAndInitialSegments

private def revAncestorPath {N : Type*} [ForestNamespace N] (n : N) : List N :=
  match hp : ForestNamespace.parent n with
  | none => [n]
  | some p =>
    have : depth p < depth n := by rw [depth_of_parent_eq_some hp]; omega
    n :: revAncestorPath p
termination_by depth n

private lemma revAncestorPath_head? {N : Type*} [ForestNamespace N] (n : N) :
    (revAncestorPath n).head? = some n := by
  unfold revAncestorPath
  split <;> simp

private lemma revAncestorPath_none {N : Type*} [ForestNamespace N] {n : N}
    (hp : ForestNamespace.parent n = none) : revAncestorPath n = [n] := by
  conv_lhs => unfold revAncestorPath
  split
  · rfl
  · next q hq => rw [hp] at hq; cases hq

private lemma revAncestorPath_parent_eq_some {N : Type*} [ForestNamespace N] {n p : N}
    (hp : ForestNamespace.parent n = some p) : revAncestorPath n = n :: revAncestorPath p := by
  conv_lhs => unfold revAncestorPath
  split
  · next hq => rw [hp] at hq; cases hq
  · next q hq =>
    have hqp : q = p := Option.some.inj (hq.symm.trans hp)
    subst hqp; rfl

private def ancestorPath {N : Type*} [ForestNamespace N] (n : N) : List N :=
  (revAncestorPath n).reverse

private lemma ancestorPath_getLast? {N : Type*} [ForestNamespace N] (n : N) :
    (ancestorPath n).getLast? = some n := by
  simp [ancestorPath, List.getLast?_reverse, revAncestorPath_head?]

private lemma ancestorPath_injective {N : Type*} [ForestNamespace N] :
    Function.Injective (ancestorPath (N := N)) := by
  intro m n h
  have hlast := congrArg List.getLast? h
  simp only [ancestorPath_getLast?, Option.some.injEq] at hlast
  exact hlast

private lemma revAncestorPath_suffix_iff {N : Type*} [ForestNamespace N] (m n : N) :
    revAncestorPath m <:+ revAncestorPath n ↔ IsAncestor m n := by
  constructor
  · intro ⟨pref, hpref⟩
    induction pref generalizing n with
    | nil =>
      rw [List.nil_append] at hpref
      have hm : m = n := by
        have hhead := congrArg List.head? hpref
        simpa [revAncestorPath_head?] using hhead
      exact hm ▸ isAncestor_refl n
    | cons x xs ih =>
      cases hp : ForestNamespace.parent n with
      | none =>
        rw [revAncestorPath_none hp, List.cons_append, List.cons.injEq] at hpref
        have hh := congrArg List.head? hpref.2
        simp [revAncestorPath_head?] at hh
      | some p =>
        rw [revAncestorPath_parent_eq_some hp, List.cons_append, List.cons.injEq] at hpref
        exact isAncestor_trans (ih p hpref.2)
          (isAncestor_of_isProperAncestor (isProperAncestor_of_parent_eq_some hp))
  · intro hanc
    obtain ⟨k, hk⟩ := isAncestor_iff.mp hanc
    clear hanc
    induction k generalizing n with
    | zero =>
      simp only [parentIter_zero, Option.some.injEq] at hk
      subst hk; exact List.suffix_refl _
    | succ k ih =>
      rw [parentIter_succ_apply] at hk
      cases hp : ForestNamespace.parent n with
      | none => simp [hp] at hk
      | some p =>
        rw [hp, Option.bind_some] at hk
        obtain ⟨l, hl⟩ := ih p hk
        exact ⟨n :: l, by rw [revAncestorPath_parent_eq_some hp, ← hl]; rfl⟩

private lemma ancestorPath_prefix_iff {N : Type*} [ForestNamespace N] (m n : N) :
    ancestorPath m <+: ancestorPath n ↔ IsAncestor m n := by
  rw [← revAncestorPath_suffix_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t.reverse, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨t.reverse, ?_⟩⟩
  · have := congrArg List.reverse ht
    simpa [ancestorPath] using this
  · have := congrArg List.reverse ht
    simpa [ancestorPath] using this

private lemma lex_of_prefix_ne {α : Type*} {r : α → α → Prop} :
    ∀ {xs ys : List α}, xs <+: ys → xs ≠ ys → List.Lex r xs ys
  | [], [], _, hne => absurd rfl hne
  | [], _ :: _, _, _ => List.Lex.nil
  | x :: xs, _ :: ys, ⟨t, ht⟩, hne => by
    simp only [List.cons_append, List.cons.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩
    exact List.Lex.cons (lex_of_prefix_ne ⟨t, rfl⟩ fun h ↦ hne (congrArg (x :: ·) h))

private lemma prefix_of_lex_of_lex {α : Type*} {r : α → α → Prop} [Std.Asymm r] :
    ∀ {xs ys zs : List α}, xs <+: zs → List.Lex r xs ys → List.Lex r ys zs → xs <+: ys
  | [], _, _, _, _, _ => List.nil_prefix
  | _ :: xs, ys, _, ⟨t, rfl⟩, hxy, hyz => by
    cases ys with
    | nil => nomatch hxy
    | cons _ ys =>
      cases hxy with
      | rel hlt => cases hyz with
        | rel hlt' => exact absurd hlt' (asymm hlt)
        | cons => exact absurd rfl (ne_of_irrefl hlt)
      | cons hxy' => cases hyz with
        | rel hlt' => exact absurd rfl (ne_of_irrefl hlt')
        | cons hyz' =>
          exact List.cons_prefix_cons.mpr ⟨rfl, prefix_of_lex_of_lex ⟨t, rfl⟩ hxy' hyz'⟩

/-- Explicit parent-consistent lexicographic linear order on any `ForestNamespace N`, preserving
an existing `[DecidableEq N]` instance definitionally (`toDecidableEq = ‹DecidableEq N›`). -/
@[instance_reducible]
noncomputable def lexConsistentLinearOrder (N : Type*) [ForestNamespace N] [DecidableEq N] :
    LinearOrder N :=
  let lin₀ : LinearOrder N := Classical.choose (exists_wellFoundedLT N)
  let instList : LinearOrder (List N) := @List.instLinearOrder N lin₀
  @Function.Injective.linearOrder N (List N)
    instList
    ⟨fun a b ↦ @LE.le (List N) instList.toLE (ancestorPath a) (ancestorPath b)⟩
    ⟨fun a b ↦ @LT.lt (List N) instList.toLT (ancestorPath a) (ancestorPath b)⟩
    ⟨fun a b ↦ @ite N (@LE.le (List N) instList.toLE (ancestorPath a) (ancestorPath b))
      (instList.toDecidableLE _ _) b a⟩
    ⟨fun a b ↦ @ite N (@LE.le (List N) instList.toLE (ancestorPath a) (ancestorPath b))
      (instList.toDecidableLE _ _) a b⟩
    ⟨fun a b ↦ @Ord.compare (List N) instList.toOrd (ancestorPath a) (ancestorPath b)⟩
    ‹DecidableEq N›
    (fun _ _ ↦ Classical.propDecidable _)
    (fun _ _ ↦ Classical.propDecidable _)
    ancestorPath ancestorPath_injective .rfl .rfl
    (fun a b ↦ (@apply_ite N (List N) ancestorPath _ (instList.toDecidableLE _ _) a b).trans
      (@min_def (List N) instList _ _).symm)
    (fun a b ↦ (@apply_ite N (List N) ancestorPath _ (instList.toDecidableLE _ _) b a).trans
      (@max_def (List N) instList _ _).symm)
    (fun _ _ ↦ rfl)

theorem lexConsistentLinearOrder_toDecidableEq (N : Type*) [ForestNamespace N]
    [dec : DecidableEq N] : (lexConsistentLinearOrder N).toDecidableEq = dec := by
  unfold lexConsistentLinearOrder; rfl

theorem isLexConsistent_lexConsistentLinearOrder (N : Type*) [ForestNamespace N]
    [DecidableEq N] : @IsLexConsistent N _ (lexConsistentLinearOrder N) := by
  let lin₀ : LinearOrder N := Classical.choose (exists_wellFoundedLT N)
  let lin : LinearOrder N := lexConsistentLinearOrder N
  have hlt_iff : ∀ a b : N, @LT.lt N lin.toLT a b ↔
      @List.Lex N lin₀.lt (ancestorPath a) (ancestorPath b) := fun _ _ ↦ Iff.rfl
  refine @IsLexConsistent.mk N _ lin ?_ ?_
  · intro a b hab
    rw [hlt_iff]
    exact lex_of_prefix_ne (ancestorPath_prefix_iff a b |>.mpr (isAncestor_of_isProperAncestor hab))
      fun h ↦ (isProperAncestor_iff_isAncestor_and_ne.mp hab).2 (ancestorPath_injective h)
  · intro a b c hac hab hbc
    rw [hlt_iff] at hab hbc
    have hpref : ancestorPath a <+: ancestorPath b :=
      @prefix_of_lex_of_lex N (@LT.lt N lin₀.toLT)
        ⟨fun _ _ h ↦ @lt_asymm N lin₀.toPreorder _ _ h⟩ _ _ _
        ((ancestorPath_prefix_iff a c).mpr (isAncestor_of_isProperAncestor hac)) hab hbc
    have hanc : IsAncestor a b := (ancestorPath_prefix_iff a b).mp hpref
    refine isProperAncestor_iff_isAncestor_and_ne.mpr ⟨hanc, fun h ↦ ?_⟩
    subst h
    have hself : @LT.lt N lin.toLT a a := (hlt_iff a a).mpr hab
    exact @lt_irrefl N lin.toPreorder a hself

/-- Every `ForestNamespace` with decidable equality admits a parent-consistent lexicographic
linear order whose `toDecidableEq` is definitionally that `DecidableEq` instance. -/
theorem exists_linearOrder_isLexConsistent_of_decidableEq (N : Type*) [ForestNamespace N]
    [dec : DecidableEq N] :
    ∃ lin : LinearOrder N, @IsLexConsistent N _ lin ∧ lin.toDecidableEq = dec :=
  ⟨lexConsistentLinearOrder N, isLexConsistent_lexConsistentLinearOrder N,
    lexConsistentLinearOrder_toDecidableEq N⟩

/-- Every `ForestNamespace` admits a parent-consistent lexicographic linear order. -/
theorem exists_linearOrder_isLexConsistent (N : Type*) [ForestNamespace N] :
    ∃ lin : LinearOrder N, @IsLexConsistent N _ lin :=
  ⟨@lexConsistentLinearOrder N _ (Classical.decEq N),
    @isLexConsistent_lexConsistentLinearOrder N _ (Classical.decEq N)⟩

/-- Set-execution characterization of initial segments: for canonical `A` and `B ⊆ A`, `B ⋐ A` iff
both `B` and `A \ B` are canonical and `execSet A Φ = (execSet B Φ).bind (execSet (A \ B))` for
every filesystem `Φ`. -/
theorem isInitialSegment_iff_execSet_bind {N C : Type*} [ForestNamespace N]
    [DecidableEq N] [DecidableEq C] {A B : Finset (Cmd N C)}
    (hA : IsCanonicalSet A) (hBA : B ⊆ A) :
    IsInitialSegment B A ↔ IsCanonicalSet B ∧ IsCanonicalSet (A \ B) ∧
      ∀ Φ : Filesystem N C, execSet A Φ = (execSet B Φ).bind (execSet (A \ B)) := by
  refine ⟨fun hseg ↦ ⟨isCanonicalSet_of_isInitialSegment hseg,
    isCanonicalSet_sdiff_of_isInitialSegment hseg, execSet_eq_bind_of_isInitialSegment hseg⟩,
    fun ⟨_, _, hbind⟩ ↦ isInitialSegment_iff.mpr ⟨hA, hBA, fun σ τ hσB hτA ho ↦ ?_⟩⟩
  by_contra hτnB
  have hτAB : τ ∈ A \ B := Finset.mem_sdiff.mpr ⟨hτA, hτnB⟩
  obtain ⟨Φ, hΦA⟩ := exists_setApplicable_of_isCanonicalSet hA
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (isSome_execSet_iff_setApplicable.mpr hΦA)
  have hbind' := (hbind Φ).symm.trans hΨ
  rcases Option.bind_eq_some_iff.mp hbind' with ⟨Θ, hΘB, hΨAB⟩
  have hΘσ : Θ σ.node = σ.output := val_eq_output_of_execSet_eq_some hΘB hσB
  have hΘτ : Θ τ.node = τ.input := by
    have happ := (execSet_eq_some_iff.mp hΨAB).2.1
    have hAB := (execSet_eq_some_iff.mp hΨAB).1
    exact (claim1Cond_iff.mp ((setApplicable_iff_claim1Cond hAB).mp happ) τ hτAB).1
  rcases execOrder_iff.mp ho with hd | hc
  · rcases isDestructorPair_iff.mp hd with ⟨hp, hτi, _, _, hσo⟩
    exact hσo (hΘσ.symm.trans (Θ.parent_eq_dir_of_ne_empty hp (by rwa [hΘτ])))
  · rcases isConstructorPair_iff.mp hc with ⟨hp, hτi, _, _, hσo⟩
    exact hτi (hΘτ.symm.trans (Θ.parent_eq_dir_of_ne_empty hp (by rwa [hΘσ])))

/-- Classification of all initial segments of the four-command example `exampleSetE c`. -/
theorem isInitialSegment_exampleSetE_iff {C : Type*} [DecidableEq C] (c : C)
    (B : Finset (Cmd PathNode C)) :
    IsInitialSegment B (exampleSetE c) ↔
      ∃ k ≤ 4, B = ((exampleSeqE c).take k).toFinset := by
  refine ⟨fun hseg ↦ ?_, fun ⟨k, _, hB⟩ ↦ hB ▸ isInitialSegment_take_exampleSetE c k⟩
  rcases isInitialSegment_iff.mp hseg with ⟨_, hBA, hdown⟩
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"
  let pABC := pAB.child "c"; let pD := pABC.child "d"
  let σ₄ : Cmd PathNode C := ⟨pD, .file c, .empty⟩
  let σ₃ : Cmd PathNode C := rmdir pABC
  let σ₂ : Cmd PathNode C := rmdir pAB
  let σ₁ : Cmd PathNode C := ⟨pA, .dir, .file c⟩
  have h43 : ExecOrder σ₄ σ₃ := execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr
    ⟨rfl, by simp [σ₄], rfl, rfl, by simp [σ₃]⟩))
  have h32 : ExecOrder σ₃ σ₂ := execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr
    ⟨rfl, by simp [σ₃], rfl, rfl, by simp [σ₂]⟩))
  have h21 : ExecOrder σ₂ σ₁ := execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr
    ⟨rfl, by simp [σ₂], rfl, rfl, by simp [σ₁]⟩))
  have hmemE : ∀ τ : Cmd PathNode C, τ ∈ exampleSetE c ↔
      τ = σ₄ ∨ τ = σ₃ ∨ τ = σ₂ ∨ τ = σ₁ := fun τ ↦ by
    change τ ∈ ([σ₄, σ₃, σ₂, σ₁] : List (Cmd PathNode C)).toFinset ↔ _
    simp
  have hσ₄E : σ₄ ∈ exampleSetE c := (hmemE σ₄).mpr (Or.inl rfl)
  have hσ₃E : σ₃ ∈ exampleSetE c := (hmemE σ₃).mpr (Or.inr (Or.inl rfl))
  have hσ₂E : σ₂ ∈ exampleSetE c := (hmemE σ₂).mpr (Or.inr (Or.inr (Or.inl rfl)))
  by_cases h1 : σ₁ ∈ B
  · have h2 : σ₂ ∈ B := hdown h1 hσ₂E h21
    have h3 : σ₃ ∈ B := hdown h2 hσ₃E h32
    have h4 : σ₄ ∈ B := hdown h3 hσ₄E h43
    refine ⟨4, le_rfl, ?_⟩
    ext τ; rw [show (exampleSeqE c).take 4 = [σ₄, σ₃, σ₂, σ₁] from rfl, List.mem_toFinset]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨fun hτ ↦ (hmemE τ).mp (hBA hτ),
      fun hτ ↦ by rcases hτ with rfl | rfl | rfl | rfl <;> assumption⟩
  · by_cases h2 : σ₂ ∈ B
    · have h3 : σ₃ ∈ B := hdown h2 hσ₃E h32
      have h4 : σ₄ ∈ B := hdown h3 hσ₄E h43
      refine ⟨3, by omega, ?_⟩
      ext τ; rw [show (exampleSeqE c).take 3 = [σ₄, σ₃, σ₂] from rfl, List.mem_toFinset]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun hτ ↦ ?_, fun hτ ↦ by rcases hτ with rfl | rfl | rfl <;> assumption⟩
      rcases (hmemE τ).mp (hBA hτ) with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), absurd hτ h1]
    · by_cases h3 : σ₃ ∈ B
      · have h4 : σ₄ ∈ B := hdown h3 hσ₄E h43
        refine ⟨2, by omega, ?_⟩
        ext τ; rw [show (exampleSeqE c).take 2 = [σ₄, σ₃] from rfl, List.mem_toFinset]
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨fun hτ ↦ ?_, fun hτ ↦ by rcases hτ with rfl | rfl <;> assumption⟩
        rcases (hmemE τ).mp (hBA hτ) with rfl | rfl | rfl | rfl
        exacts [Or.inl rfl, Or.inr rfl, absurd hτ h2, absurd hτ h1]
      · by_cases h4 : σ₄ ∈ B
        · refine ⟨1, by omega, ?_⟩
          ext τ; rw [show (exampleSeqE c).take 1 = [σ₄] from rfl, List.mem_toFinset]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          refine ⟨fun hτ ↦ ?_, fun hτ ↦ hτ ▸ h4⟩
          rcases (hmemE τ).mp (hBA hτ) with rfl | rfl | rfl | rfl
          exacts [rfl, absurd hτ h3, absurd hτ h2, absurd hτ h1]
        · refine ⟨0, by omega, ?_⟩
          ext τ; simp only [List.take_zero, List.toFinset_nil, Finset.notMem_empty, iff_false]
          intro hτ
          rcases (hmemE τ).mp (hBA hτ) with rfl | rfl | rfl | rfl <;> contradiction

/-- Exact characterization of the three proper initial segments of `exampleSetE c`. -/
theorem properInitialSegment_exampleSetE_iff {C : Type*} [DecidableEq C] (c : C)
    (B : Finset (Cmd PathNode C)) :
    (IsInitialSegment B (exampleSetE c) ∧ B.Nonempty ∧ B ≠ exampleSetE c) ↔
      let pA := PathNode.root.child "a"; let pAB := pA.child "b"
      let pABC := pAB.child "c"; let pD := pABC.child "d"
      B = {⟨pD, .file c, .empty⟩, rmdir pAB, rmdir pABC} ∨
        B = {⟨pD, .file c, .empty⟩, rmdir pABC} ∨
        B = {⟨pD, .file c, .empty⟩} := by
  dsimp only
  let pA := PathNode.root.child "a"; let pAB := pA.child "b"
  let pABC := pAB.child "c"; let pD := pABC.child "d"
  let σ₄ : Cmd PathNode C := ⟨pD, .file c, .empty⟩
  let σ₃ : Cmd PathNode C := rmdir pABC
  let σ₂ : Cmd PathNode C := rmdir pAB
  let σ₁ : Cmd PathNode C := ⟨pA, .dir, .file c⟩
  have h1_not : σ₁ ∉ ({σ₄, σ₂, σ₃} : Finset (Cmd PathNode C)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_⟩
    · intro h; have hc := congrArg (fun x ↦ x.node.components.length) h; change 1 = 4 at hc; omega
    · intro h; have hc := congrArg (fun x ↦ x.node.components.length) h; change 1 = 2 at hc; omega
    · intro h; have hc := congrArg (fun x ↦ x.node.components.length) h; change 1 = 3 at hc; omega
  have h1_not2 : σ₁ ∉ ({σ₄, σ₃} : Finset (Cmd PathNode C)) :=
    fun h ↦ h1_not (by
      rcases Finset.mem_insert.mp h with heq | h'
      · exact heq ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h'))
  have h1_not3 : σ₁ ∉ ({σ₄} : Finset (Cmd PathNode C)) :=
    fun h ↦ h1_not (Finset.mem_singleton.mp h ▸ Finset.mem_insert_self _ _)
  have h1E : σ₁ ∈ exampleSetE c := by
    change σ₁ ∈ ([σ₄, σ₃, σ₂, σ₁] : List (Cmd PathNode C)).toFinset; simp
  have ht1 : ((exampleSeqE c).take 1).toFinset = {σ₄} := by
    ext x; rw [show (exampleSeqE c).take 1 = [σ₄] from rfl, List.mem_toFinset]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_singleton]
  have ht2 : ((exampleSeqE c).take 2).toFinset = {σ₄, σ₃} := by
    ext x; rw [show (exampleSeqE c).take 2 = [σ₄, σ₃] from rfl, List.mem_toFinset]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
  have ht3 : ((exampleSeqE c).take 3).toFinset = {σ₄, σ₂, σ₃} := by
    ext x; rw [show (exampleSeqE c).take 3 = [σ₄, σ₃, σ₂] from rfl, List.mem_toFinset]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]
    tauto
  constructor
  · rintro ⟨hseg, hne, hneE⟩
    obtain ⟨k, hk, rfl⟩ := (isInitialSegment_exampleSetE_iff c B).mp hseg
    have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk_cases with rfl | rfl | rfl | rfl | rfl
    · simp at hne
    · exact Or.inr (Or.inr ht1)
    · exact Or.inr (Or.inl ht2)
    · exact Or.inl ht3
    · exfalso; apply hneE
      change (([σ₄, σ₃, σ₂, σ₁] : List (Cmd PathNode C)).take 4).toFinset = _
      rfl
  · rintro (rfl | rfl | rfl)
    · exact ⟨(isInitialSegment_exampleSetE_iff c _).mpr ⟨3, by omega, ht3.symm⟩,
        ⟨σ₄, Finset.mem_insert_self _ _⟩, fun h ↦ h1_not (h ▸ h1E)⟩
    · exact ⟨(isInitialSegment_exampleSetE_iff c _).mpr ⟨2, by omega, ht2.symm⟩,
        ⟨σ₄, Finset.mem_insert_self _ _⟩, fun h ↦ h1_not2 (h ▸ h1E)⟩
    · exact ⟨(isInitialSegment_exampleSetE_iff c _).mpr ⟨1, by omega, ht1.symm⟩,
        ⟨σ₄, Finset.mem_singleton_self _⟩, fun h ↦ h1_not3 (h ▸ h1E)⟩

end LexOrderAndInitialSegments

/-! ### 2. Transforming a Command Sequence to a Canonical Set (Algorithm 4) -/

section CanonizeAlgorithm

/-- Stable node-lexicographic merge sort of a command sequence, preserving relative order of
commands on the same node. -/
def stableSortCmdSeq {N C : Type*} [LinearOrder N] (α : List (Cmd N C)) : List (Cmd N C) :=
  α.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node))

theorem stableSortCmdSeq_def {N C : Type*} [LinearOrder N] (α : List (Cmd N C)) :
    stableSortCmdSeq α = α.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node)) := by
  unfold stableSortCmdSeq; rfl

theorem perm_stableSortCmdSeq {N C : Type*} [LinearOrder N] (α : List (Cmd N C)) :
    (stableSortCmdSeq α).Perm α :=
  List.mergeSort_perm α _

theorem pairwise_node_le_stableSortCmdSeq {N C : Type*} [LinearOrder N] (α : List (Cmd N C)) :
    (stableSortCmdSeq α).Pairwise (fun σ τ ↦ σ.node ≤ τ.node) := by
  rw [stableSortCmdSeq_def]
  exact (List.pairwise_mergeSort
    (le := fun σ τ : Cmd N C ↦ decide (σ.node ≤ τ.node))
    (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
    (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.node b.node)
    α).imp (by simp)

/-- Stability of `stableSortCmdSeq`: for every node `n`, the subsequence of commands on `n` is
identical before and after sorting. -/
theorem cmdsOnNode_stableSortCmdSeq {N C : Type*} [LinearOrder N] [DecidableEq N]
    (α : List (Cmd N C)) (n : N) :
    cmdsOnNode (stableSortCmdSeq α) n = cmdsOnNode α n := by
  rw [stableSortCmdSeq_def, cmdsOnNode_def, cmdsOnNode_def]
  have hsub : (α.filter (fun σ ↦ decide (σ.node = n))).Sublist
      (α.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node))) := by
    refine List.sublist_mergeSort
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a.node b.node)
      ?_ List.filter_sublist
    refine List.pairwise_of_forall_mem_list fun a ha b hb ↦ ?_
    have ha' : a.node = n := of_decide_eq_true (List.mem_filter.mp ha).2
    have hb' : b.node = n := of_decide_eq_true (List.mem_filter.mp hb).2
    simp [ha', hb']
  have hfilt_sub : (α.filter (fun σ ↦ decide (σ.node = n))).Sublist
      ((α.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node))).filter
        (fun σ ↦ decide (σ.node = n))) := by
    simpa [List.filter_filter] using hsub.filter (fun σ ↦ decide (σ.node = n))
  have hperm : ((α.mergeSort (fun σ τ ↦ decide (σ.node ≤ τ.node))).filter
      (fun σ ↦ decide (σ.node = n))).Perm (α.filter (fun σ ↦ decide (σ.node = n))) :=
    (List.mergeSort_perm α _).filter _
  exact (hfilt_sub.eq_of_length hperm.length_eq.symm).symm

/-- Auxiliary left-to-right scan accumulating `(firstIn, lastOut)` on the current node `curNode`. -/
def algCanonizeAux {N C : Type*} [DecidableEq N] [DecidableEq C]
    (curNode : N) (firstIn lastOut : NodeVal C) :
    List (Cmd N C) → Finset (Cmd N C)
  | [] => if firstIn = lastOut then ∅ else {⟨curNode, firstIn, lastOut⟩}
  | σ :: rest =>
    if σ.node = curNode then
      algCanonizeAux curNode firstIn σ.output rest
    else
      let restSet := algCanonizeAux σ.node σ.input σ.output rest
      if firstIn = lastOut then restSet else insert ⟨curNode, firstIn, lastOut⟩ restSet

/-- Left-to-right scan of a node-sorted command sequence producing the canonized command set. -/
def algCanonizeScan {N C : Type*} [DecidableEq N] [DecidableEq C] :
    List (Cmd N C) → Finset (Cmd N C)
  | [] => ∅
  | σ :: rest => algCanonizeAux σ.node σ.input σ.output rest

/-- Algorithm 4 (`\label{alg:canonize}`, Code 4): transform a command sequence `α` into its
canonical command set by stable node sorting followed by a single left-to-right scan. -/
def algCanonize {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    (α : List (Cmd N C)) : Finset (Cmd N C) :=
  algCanonizeScan (stableSortCmdSeq α)

private def lastOutOnNode {N C : Type*} [DecidableEq N]
    (curNode : N) (lastOut : NodeVal C) : List (Cmd N C) → NodeVal C
  | [] => lastOut
  | σ :: rest =>
    if σ.node = curNode then lastOutOnNode curNode σ.output rest else lastOut

private lemma lastOutOnNode_spec {N C : Type*} [LinearOrder N] [DecidableEq N] :
    ∀ (rest : List (Cmd N C)) (curNode : N) (lastOut : NodeVal C),
      (∀ τ ∈ rest, curNode ≤ τ.node) →
      rest.Pairwise (fun a b ↦ a.node ≤ b.node) →
      (cmdsOnNode rest curNode = [] → lastOutOnNode curNode lastOut rest = lastOut) ∧
      (∀ h : cmdsOnNode rest curNode ≠ [],
        lastOutOnNode curNode lastOut rest = ((cmdsOnNode rest curNode).getLast h).output)
  | [], curNode, lastOut, _, _ => ⟨fun _ ↦ rfl, fun h ↦ absurd (cmdsOnNode_nil curNode) h⟩
  | σ :: rest, curNode, lastOut, hle, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw'⟩
    have hcur_le : curNode ≤ σ.node := hle σ List.mem_cons_self
    unfold lastOutOnNode
    split_ifs with hnode
    · obtain ⟨ih_nil, ih_ne⟩ := lastOutOnNode_spec rest curNode σ.output
        (fun τ hτ ↦ hcur_le.trans (hhead τ hτ)) hpw'
      have hcmds : cmdsOnNode (σ :: rest) curNode = σ :: cmdsOnNode rest curNode := by
        simp [cmdsOnNode_cons, hnode]
      refine ⟨fun hnil ↦ absurd (hcmds ▸ hnil) (List.cons_ne_nil _ _), fun hne ↦ ?_⟩
      by_cases hr : cmdsOnNode rest curNode = []
      · have hlast : (cmdsOnNode (σ :: rest) curNode).getLast hne = σ := by simp [hcmds, hr]
        rw [hlast]; exact ih_nil hr
      · have hlast : (cmdsOnNode (σ :: rest) curNode).getLast hne =
            (cmdsOnNode rest curNode).getLast hr := by simp [hcmds, List.getLast_cons hr]
        rw [hlast]; exact ih_ne hr
    · have hlt : curNode < σ.node := lt_of_le_of_ne hcur_le (Ne.symm hnode)
      have hnil : cmdsOnNode (σ :: rest) curNode = [] := by
        rw [cmdsOnNode_def, List.filter_eq_nil_iff]
        intro τ hτ
        rcases List.mem_cons.mp hτ with rfl | hτ'
        · simp [hnode]
        · have hτ_gt : curNode < τ.node := lt_of_lt_of_le hlt (hhead τ hτ')
          simp [ne_of_gt hτ_gt]
      exact ⟨fun _ ↦ rfl, fun hne ↦ absurd hnil hne⟩

private lemma canonizeSet_cons_sorted {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    (σ : Cmd N C) (rest : List (Cmd N C))
    (hhead : ∀ τ ∈ rest, σ.node ≤ τ.node) (hpw : rest.Pairwise (fun a b ↦ a.node ≤ b.node)) :
    canonizeSet (σ :: rest) =
      (if σ.input = lastOutOnNode σ.node σ.output rest then ∅
        else {⟨σ.node, σ.input, lastOutOnNode σ.node σ.output rest⟩}) ∪
      canonizeSet (rest.filter fun τ ↦ decide (τ.node ≠ σ.node)) := by
  obtain ⟨hlast_nil, hlast_ne⟩ := lastOutOnNode_spec rest σ.node σ.output hhead hpw
  ext ξ; rw [Finset.mem_union, mem_canonizeSet_iff]
  by_cases hξ : ξ.node = σ.node
  · have hno_filt : ξ ∉ canonizeSet (rest.filter fun τ ↦ decide (τ.node ≠ σ.node)) := by
      intro hmem
      obtain ⟨τ, hτ_filt, hτn⟩ := cmdsOnNode_ne_nil_iff.mp (mem_canonizeSet_iff.mp hmem).choose
      have hτ_ne := (List.mem_filter.mp hτ_filt).2
      simp only [decide_eq_true_eq] at hτ_ne
      exact hτ_ne (hτn.trans hξ)
    have hcmds : cmdsOnNode (σ :: rest) σ.node = σ :: cmdsOnNode rest σ.node := by
      simp [cmdsOnNode_cons]
    have hne : cmdsOnNode (σ :: rest) σ.node ≠ [] := by rw [hcmds]; exact List.cons_ne_nil _ _
    have hhead_in : ((cmdsOnNode (σ :: rest) σ.node).head hne).input = σ.input := by
      simp [hcmds]
    have hlast_out : ((cmdsOnNode (σ :: rest) σ.node).getLast hne).output =
        lastOutOnNode σ.node σ.output rest := by
      by_cases hr : cmdsOnNode rest σ.node = []
      · have hl : (cmdsOnNode (σ :: rest) σ.node).getLast hne = σ := by simp [hcmds, hr]
        rw [hl, hlast_nil hr]
      · have hl : (cmdsOnNode (σ :: rest) σ.node).getLast hne =
            (cmdsOnNode rest σ.node).getLast hr := by simp [hcmds, List.getLast_cons hr]
        rw [hl, hlast_ne hr]
    simp only [hno_filt, or_false]
    constructor
    · rintro ⟨hne', hin, hout, hio⟩
      have hcmds' : cmdsOnNode (σ :: rest) ξ.node = σ :: cmdsOnNode rest σ.node := by
        rw [hξ, hcmds]
      have hhead_eq : ((cmdsOnNode (σ :: rest) ξ.node).head hne').input = σ.input := by
        simp only [hcmds', List.head_cons]
      have hlast_eq : ((cmdsOnNode (σ :: rest) ξ.node).getLast hne').output =
          lastOutOnNode σ.node σ.output rest := by
        have hgl? : (cmdsOnNode (σ :: rest) ξ.node).getLast? =
            (cmdsOnNode (σ :: rest) σ.node).getLast? := by rw [hξ]
        rw [List.getLast?_eq_some_getLast hne', List.getLast?_eq_some_getLast hne,
          Option.some.injEq] at hgl?
        rw [hgl?, hlast_out]
      have hin' : σ.input = ξ.input := hhead_eq.symm.trans hin.symm
      have hout' : lastOutOnNode σ.node σ.output rest = ξ.output := hlast_eq.symm.trans hout.symm
      have hne_val : σ.input ≠ lastOutOnNode σ.node σ.output rest :=
        fun heq ↦ hio (hin'.symm.trans (heq.trans hout'))
      rw [ite_eq_right hne_val, Finset.mem_singleton]
      exact Cmd.ext hξ hin'.symm hout'.symm
    · intro hmem; split_ifs at hmem with heq
      · simp at hmem
      · rw [Finset.mem_singleton.mp hmem]
        exact ⟨hne, hhead_in.symm, hlast_out.symm, heq⟩
  · have hno_sing : ξ ∉ (if σ.input = lastOutOnNode σ.node σ.output rest then (∅ : Finset (Cmd N C))
        else {⟨σ.node, σ.input, lastOutOnNode σ.node σ.output rest⟩}) := by
      split_ifs
      · exact Finset.notMem_empty _
      · rw [Finset.mem_singleton]; intro h; have hn := congrArg Cmd.node h; exact hξ hn
    have hcmds_eq : cmdsOnNode (σ :: rest) ξ.node =
        cmdsOnNode (rest.filter fun τ ↦ decide (τ.node ≠ σ.node)) ξ.node := by
      rw [cmdsOnNode_def, cmdsOnNode_def, List.filter_cons,
        decide_eq_false (Ne.symm hξ), ite_eq_right Bool.false_ne_true, List.filter_filter]
      congr 1; ext τ; by_cases hτ : τ.node = ξ.node <;> simp [hτ, hξ]
    simp only [hno_sing, false_or, mem_canonizeSet_iff, hcmds_eq]

private lemma algCanonizeAux_eq {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C] :
    ∀ (rest : List (Cmd N C)) (curNode : N) (firstIn lastOut : NodeVal C),
      (∀ τ ∈ rest, curNode ≤ τ.node) →
      rest.Pairwise (fun a b ↦ a.node ≤ b.node) →
      algCanonizeAux curNode firstIn lastOut rest =
        (if firstIn = lastOutOnNode curNode lastOut rest then ∅
          else {⟨curNode, firstIn, lastOutOnNode curNode lastOut rest⟩}) ∪
        canonizeSet (rest.filter fun τ ↦ decide (τ.node ≠ curNode))
  | [], curNode, firstIn, lastOut, _, _ => by
    simp only [algCanonizeAux, lastOutOnNode, canonizeSet_def, List.filter_nil, List.map_nil,
      List.filterMap_nil, List.toFinset_nil, Finset.union_empty]; rfl
  | σ :: rest, curNode, firstIn, lastOut, hle, hpw => by
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw'⟩
    have hcur_le : curNode ≤ σ.node := hle σ List.mem_cons_self
    unfold algCanonizeAux lastOutOnNode
    by_cases hnode : σ.node = curNode
    · rw [ite_eq_left hnode, ite_eq_left hnode]
      have hih := algCanonizeAux_eq rest curNode firstIn σ.output
        (fun τ hτ ↦ hcur_le.trans (hhead τ hτ)) hpw'
      have hfilt : (σ :: rest).filter (fun τ ↦ decide (τ.node ≠ curNode)) =
          rest.filter (fun τ ↦ decide (τ.node ≠ curNode)) := by
        simp [hnode]
      rw [hih, hfilt]
    · rw [ite_eq_right hnode, ite_eq_right hnode]
      have hih := algCanonizeAux_eq rest σ.node σ.input σ.output hhead hpw'
      have hlt : curNode < σ.node := lt_of_le_of_ne hcur_le (Ne.symm hnode)
      have hfilt : (σ :: rest).filter (fun τ ↦ decide (τ.node ≠ curNode)) = σ :: rest := by
        rw [List.filter_cons, decide_eq_true hnode, ite_eq_left rfl, List.filter_eq_self.mpr]
        intro τ hτ; exact decide_eq_true (ne_of_gt (lt_of_lt_of_le hlt (hhead τ hτ)))
      rw [hfilt, canonizeSet_cons_sorted σ rest hhead hpw', ← hih]
      dsimp only; split_ifs <;> simp

/-- Correctness of Algorithm 4 (`\label{alg:canonize}`, Code 4): `algCanonize α` computes
`canonizeSet α` for every command sequence `α`. -/
theorem algCanonize_eq_canonizeSet {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    (α : List (Cmd N C)) : algCanonize α = canonizeSet α := by
  rw [algCanonize, ← canonizeSet_eq_of_cmdsOnNode_eq (cmdsOnNode_stableSortCmdSeq α)]
  have hpw := pairwise_node_le_stableSortCmdSeq α
  cases hs : stableSortCmdSeq α with
  | nil => simp [algCanonizeScan, canonizeSet_def]
  | cons σ rest =>
    rw [hs] at hpw
    rcases List.pairwise_cons.mp hpw with ⟨hhead, hpw'⟩
    simp only [algCanonizeScan]
    rw [algCanonizeAux_eq rest σ.node σ.input σ.output hhead hpw',
      canonizeSet_cons_sorted σ rest hhead hpw']

/-- On any non-breaking command sequence `α`, Algorithm 4 produces a canonical command set whose
canonical sequences semantically extend `α`. -/
theorem isCanonicalSet_algCanonize_of_isNonBreaking {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} (hnb : IsNonBreaking α) :
    IsCanonicalSet (algCanonize α) := by
  rw [algCanonize_eq_canonizeSet]; exact isCanonicalSet_canonizeSet_of_isNonBreaking hnb

theorem exists_isCanonicalSeq_semLe_algCanonize_of_isNonBreaking {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} (hnb : IsNonBreaking α) :
    ∃ αStar : List (Cmd N C), IsCanonicalSeq αStar ∧ αStar.toFinset = algCanonize α ∧
      SemLe α αStar := by
  obtain ⟨αStar, hcan, hset, hsem, _⟩ := exists_isCanonicalSeq_semLe_of_isNonBreaking hnb
  exact ⟨αStar, hcan, hset.trans (algCanonize_eq_canonizeSet α).symm, hsem⟩

private def sameNodeAdjacentOk {N C : Type*} [DecidableEq N] [DecidableEq C] :
    List (Cmd N C) → Bool
  | [] => true
  | [_] => true
  | σ :: τ :: rest =>
    (if σ.node = τ.node then decide (σ.output = τ.input) else true) &&
      sameNodeAdjacentOk (τ :: rest)

/-- Diagnostic check for Algorithm 4: verifies that consecutive commands on the same node in
`stableSortCmdSeq α` have matching output and input values (`σ₁.output = σ₂.input`). -/
def sameNodeChainOk {N C : Type*} [LinearOrder N] [DecidableEq N] [DecidableEq C]
    (α : List (Cmd N C)) : Bool :=
  sameNodeAdjacentOk (stableSortCmdSeq α)

private lemma exists_adj_same_node_ne_of_sameNodeAdjacentOk_eq_false {N C : Type*}
    [DecidableEq N] [DecidableEq C] :
    ∀ {xs : List (Cmd N C)}, sameNodeAdjacentOk xs = false →
      ∃ l₁ σ₁ σ₂ l₂, xs = l₁ ++ σ₁ :: σ₂ :: l₂ ∧ σ₁.node = σ₂.node ∧ σ₁.output ≠ σ₂.input
  | [], h => by simp [sameNodeAdjacentOk] at h
  | [_], h => by simp [sameNodeAdjacentOk] at h
  | σ :: τ :: rest, h => by
    simp only [sameNodeAdjacentOk, Bool.and_eq_false_iff] at h
    rcases h with h1 | h2
    · by_cases hnode : σ.node = τ.node
      · simp only [ite_eq_left hnode, decide_eq_false_iff_not] at h1
        exact ⟨[], σ, τ, rest, rfl, hnode, h1⟩
      · simp [hnode] at h1
    · obtain ⟨l₁, σ₁, σ₂, l₂, heq, hn, hio⟩ :=
        exists_adj_same_node_ne_of_sameNodeAdjacentOk_eq_false h2
      exact ⟨σ :: l₁, σ₁, σ₂, l₂, by rw [heq]; rfl, hn, hio⟩

private lemma head_cmdsOnNode_input_of_execSeq {N C : Type*} [ForestNamespace N] [DecidableEq N] :
    ∀ {β : List (Cmd N C)} {Φ Ψ : Filesystem N C} {n : N} (hne : cmdsOnNode β n ≠ []),
      execSeq β Φ = some Ψ → ((cmdsOnNode β n).head hne).input = Φ n
  | [], _, _, _, hne, _ => absurd (cmdsOnNode_nil _) hne
  | τ :: β, Φ, Ψ, n, hne, hexec => by
    rcases Option.bind_eq_some_iff.mp hexec with ⟨Θ, hτcmd, hβexec⟩
    rcases execCmd_eq_some_iff.mp hτcmd with ⟨hτapp, rfl⟩
    by_cases hτn : τ.node = n
    · subst hτn
      have hcons : cmdsOnNode (τ :: β) τ.node = τ :: cmdsOnNode β τ.node := by
        simp [cmdsOnNode_cons]
      have hhead : (cmdsOnNode (τ :: β) τ.node).head hne = τ := by
        simp only [hcons, List.head_cons]
      rw [hhead]; exact ((Cmd.applicable_def τ Φ).mp hτapp).1.symm
    · have hcons : cmdsOnNode (τ :: β) n = cmdsOnNode β n := by simp [cmdsOnNode_cons, hτn]
      have hne' : cmdsOnNode β n ≠ [] := hcons ▸ hne
      have hhead : (cmdsOnNode (τ :: β) n).head hne = (cmdsOnNode β n).head hne' := by
        simp only [hcons]
      rw [hhead, head_cmdsOnNode_input_of_execSeq hne' hβexec,
        Cmd.apply_ne τ Φ hτapp (Ne.symm hτn)]

private lemma adj_cmdsOnNode_output_eq_input_of_execSeq {N C : Type*} [ForestNamespace N]
    [DecidableEq N] :
    ∀ {α : List (Cmd N C)} {Φ Ψ : Filesystem N C} {n : N} {l₁ l₂ : List (Cmd N C)}
      {σ₁ σ₂ : Cmd N C},
      execSeq α Φ = some Ψ → cmdsOnNode α n = l₁ ++ σ₁ :: σ₂ :: l₂ → σ₁.output = σ₂.input
  | [], _, _, _, _, _, _, _, _, hcmds => by simp [cmdsOnNode_nil] at hcmds
  | τ :: β, Φ, Ψ, n, l₁, l₂, σ₁, σ₂, hexec, hcmds => by
    rcases Option.bind_eq_some_iff.mp hexec with ⟨Θ, hτcmd, hβexec⟩
    rcases execCmd_eq_some_iff.mp hτcmd with ⟨hτapp, rfl⟩
    by_cases hτn : τ.node = n
    · subst hτn
      simp only [cmdsOnNode_cons, ↓reduceIte] at hcmds
      cases l₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hcmds
        rcases hcmds with ⟨rfl, hβcmds⟩
        have hne : cmdsOnNode β τ.node ≠ [] := by rw [hβcmds]; exact List.cons_ne_nil _ _
        have hhead : ((cmdsOnNode β τ.node).head hne).input = (τ.apply Φ hτapp) τ.node :=
          head_cmdsOnNode_input_of_execSeq hne hβexec
        have hhead_eq : (cmdsOnNode β τ.node).head hne = σ₂ := by
          simp only [hβcmds, List.head_cons]
        rw [hhead_eq, Cmd.apply_node] at hhead
        exact hhead.symm
      | cons τ' l₁' =>
        simp only [List.cons_append, List.cons.injEq] at hcmds
        exact adj_cmdsOnNode_output_eq_input_of_execSeq hβexec hcmds.2
    · simp only [cmdsOnNode_cons, hτn, ↓reduceIte] at hcmds
      exact adj_cmdsOnNode_output_eq_input_of_execSeq hβexec hcmds

/-- If consecutive same-node commands in `stableSortCmdSeq α` fail to chain
(`σ₁.output ≠ σ₂.input`), then `α` is breaking. -/
theorem isBreaking_of_not_sameNodeChainOk {N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)} (h : sameNodeChainOk α = false) :
    IsBreaking α := by
  obtain ⟨l₁, σ₁, σ₂, l₂, hsort_eq, hnode, hio⟩ :=
    exists_adj_same_node_ne_of_sameNodeAdjacentOk_eq_false h
  have hcmds_sort : cmdsOnNode (l₁ ++ σ₁ :: σ₂ :: l₂) σ₁.node =
      cmdsOnNode l₁ σ₁.node ++ σ₁ :: σ₂ :: cmdsOnNode l₂ σ₁.node := by
    rw [cmdsOnNode_def, List.filter_append, List.filter_cons, List.filter_cons]
    simp only [decide_true, decide_eq_true hnode.symm, ↓reduceIte, ← cmdsOnNode_def]
  have hcmds : cmdsOnNode α σ₁.node =
      cmdsOnNode l₁ σ₁.node ++ σ₁ :: σ₂ :: cmdsOnNode l₂ σ₁.node := by
    rw [← cmdsOnNode_stableSortCmdSeq α, hsort_eq, hcmds_sort]
  rw [isBreaking_iff]; intro hnb
  obtain ⟨Φ, hΦ⟩ := isNonBreaking_iff.mp hnb
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp ((seqApplicable_iff α Φ).mp hΦ)
  exact hio (adj_cmdsOnNode_output_eq_input_of_execSeq hΨ hcmds)

/-- If `algCanonize α` is not canonical, then `α` was breaking. -/
theorem isBreaking_of_not_isCanonicalSet_algCanonize {N C : Type*} [ForestNamespace N]
    [LinearOrder N] [DecidableEq N] [DecidableEq C] {α : List (Cmd N C)}
    (h : ¬ IsCanonicalSet (algCanonize α)) :
    IsBreaking α := isBreaking_iff.mpr fun hnb ↦ h (isCanonicalSet_algCanonize_of_isNonBreaking hnb)

/-- A breaking command sequence whose same-node chain check passes and whose Algorithm 4 output
is nonetheless a valid canonical command set. -/
def breakingButCanonizableSeq : List (Cmd PathNode Unit) :=
  [rmdir (PathNode.root.child "a"),
   ⟨(PathNode.root.child "a").child "b", .file (), .empty⟩]

theorem breakingButCanonizableSeq_spec :
    IsBreaking breakingButCanonizableSeq ∧
      sameNodeChainOk breakingButCanonizableSeq = true ∧
      IsCanonicalSet (algCanonize breakingButCanonizableSeq) := by
  let pA := PathNode.root.child "a"
  let pAB := pA.child "b"
  let σ₁ : Cmd PathNode Unit := rmdir pA
  let σ₂ : Cmd PathNode Unit := ⟨pAB, .file (), .empty⟩
  have hlt_node : σ₁.node < σ₂.node :=
    IsLexConsistent.lt_of_isProperAncestor
      (isProperAncestor_of_parent_eq_some (n := pAB) (p := pA) rfl)
  have hpne : pAB ≠ pA := by
    intro h; have hc := congrArg (fun x ↦ x.components.length) h; change 2 = 1 at hc; omega
  have hsort : stableSortCmdSeq breakingButCanonizableSeq = [σ₁, σ₂] := by
    have hperm : (stableSortCmdSeq breakingButCanonizableSeq).Perm [σ₁, σ₂] :=
      perm_stableSortCmdSeq breakingButCanonizableSeq
    have hpw := pairwise_node_le_stableSortCmdSeq breakingButCanonizableSeq
    have hlen : (stableSortCmdSeq breakingButCanonizableSeq).length = 2 := hperm.length_eq
    have hnd : (stableSortCmdSeq breakingButCanonizableSeq).Nodup :=
      hperm.nodup_iff.mpr (List.nodup_cons.mpr ⟨fun h ↦ by
        simp only [List.mem_singleton] at h
        exact hpne (congrArg Cmd.node h).symm, List.nodup_singleton _⟩)
    cases hs : stableSortCmdSeq breakingButCanonizableSeq with
    | nil => simp [hs] at hlen
    | cons a l =>
      cases l with
      | nil => simp [hs] at hlen
      | cons b l' =>
        cases l' with
        | cons _ _ => simp [hs] at hlen
        | nil =>
          rw [hs] at hperm hpw hnd
          have ha : a = σ₁ ∨ a = σ₂ := by simpa using hperm.mem_iff.mp List.mem_cons_self
          have hb : b = σ₁ ∨ b = σ₂ := by
            simpa using hperm.mem_iff.mp (List.mem_cons_of_mem a List.mem_cons_self)
          have hab : a ≠ b :=
            (List.nodup_cons.mp hnd).1 |> fun h ↦ fun heq ↦ h (heq ▸ List.mem_cons_self)
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · rfl
          · exact absurd (List.pairwise_pair.mp hpw) (not_le_of_gt hlt_node)
          · exact absurd rfl hab
  refine ⟨?_, ?_, ?_⟩
  · rw [isBreaking_iff]; intro hnb
    obtain ⟨Φ, hΦ⟩ := isNonBreaking_iff.mp hnb
    rcases (seqApplicable_pair σ₁ σ₂ Φ).mp hΦ with ⟨h₁, h₂⟩
    have hne : σ₁.output ≠ .dir := by simp [σ₁]
    have h1_bad := (Cmd.applicable_iff σ₁ Φ).mp h₁ |>.2.2 hne pAB rfl
    have h2_in := ((Cmd.applicable_def σ₂ (σ₁.apply Φ h₁)).mp h₂).1
    rw [Cmd.apply_ne σ₁ Φ h₁ hpne] at h2_in
    change Φ pAB = .empty at h1_bad
    change Φ pAB = .file () at h2_in
    rw [h1_bad] at h2_in; cases h2_in
  · rw [sameNodeChainOk, hsort]
    simp [sameNodeAdjacentOk, show σ₁.node ≠ σ₂.node from ne_of_lt hlt_node]
  · have hset : algCanonize breakingButCanonizableSeq =
        ({σ₂, σ₁} : Finset (Cmd PathNode Unit)) := by
      rw [algCanonize, hsort]
      dsimp only [algCanonizeScan, algCanonizeAux]
      rw [ite_eq_right (ne_of_gt hlt_node)]
      rw [ite_eq_right (fun h ↦ by cases h), ite_eq_right (fun h ↦ by cases h)]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      change (x = σ₁ ∨ x = σ₂) ↔ (x = σ₂ ∨ x = σ₁)
      exact or_comm
    rw [hset]
    have hord : ExecOrder σ₂ σ₁ := execOrder_iff.mpr (Or.inl (isDestructorPair_iff.mpr
      ⟨rfl, by simp [σ₂], rfl, rfl, by simp [σ₁]⟩))
    refine isCanonicalSet_iff.mpr ⟨?_, ?_, isExecConnected_iff.mpr fun a b ha hb hne _ ↦ ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · rw [Cmd.isNull_iff]; intro h; cases h
      · rw [Finset.mem_singleton.mp hx', Cmd.isNull_iff]; simp [σ₁]
    · intro a b ha hb hn
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb'] at hn ⊢; exact absurd hn (ne_of_gt hlt_node)
      · rw [Finset.mem_singleton.mp ha'] at hn ⊢; exact absurd hn (ne_of_lt hlt_node)
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    · rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact absurd rfl hne
      · rw [Finset.mem_singleton.mp hb']
        exact execChain_iff.mpr (Or.inl (execPath_iff.mpr (.single
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            hord⟩)))
      · rw [Finset.mem_singleton.mp ha']
        exact execChain_iff.mpr (Or.inr (execPath_iff.mpr (.single
          ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
            hord⟩)))
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb'] at hne
        exact absurd rfl hne

end CanonizeAlgorithm

/-! ### 3. Near-Linear Refluence Checking Algorithm (Algorithm 6) -/

section RefluenceCheckAlgorithm

/-- Single-pass scan of a node-sorted union list `seq` with `algAddUp` pointers and node index sets
`nodeIndexFinset A`, checking conditions (a)–(d) of Theorem 9 (`\label{alg:refluent}`, Code 6). -/
def algIsRefluentScan {ι N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    [Fintype ι] [DecidableEq ι] (A : ι → Finset (Cmd N C)) (seq : List (Cmd N C)) : Bool :=
  let up := algAddUp seq
  (List.finRange seq.length).all fun i ↦
    (if h : 0 < i.1 then
      if seq[i.1 - 1].node = seq[i].node then decide (seq[i.1 - 1].input = seq[i].input) else true
    else true) &&
    match up i with
    | none => true
    | some u =>
      decide (ForestNamespace.parent seq[i].node = some seq[u].node) &&
      (if seq[u].input ≠ .dir then
        decide (nodeIndexFinset A seq[i].node ⊆ nodeIndexFinset A seq[u].node) else true) &&
      (if seq[i].input ≠ .empty then
        decide (nodeIndexFinset A seq[u].node ⊆ nodeIndexFinset A seq[i].node) else true)

theorem algIsRefluentScan_def {ι N C : Type*} [ForestNamespace N] [DecidableEq N] [DecidableEq C]
    [Fintype ι] [DecidableEq ι] (A : ι → Finset (Cmd N C)) (seq : List (Cmd N C)) :
    algIsRefluentScan A seq =
      (List.finRange seq.length).all fun i ↦
        (if h : 0 < i.1 then
          if seq[i.1 - 1].node = seq[i].node then
            decide (seq[i.1 - 1].input = seq[i].input)
          else true
        else true) &&
        match algAddUp seq i with
        | none => true
        | some u =>
          decide (ForestNamespace.parent seq[i].node = some seq[u].node) &&
          (if seq[u].input ≠ .dir then
            decide (nodeIndexFinset A seq[i].node ⊆ nodeIndexFinset A seq[u].node) else true) &&
          (if seq[i].input ≠ .empty then
            decide (nodeIndexFinset A seq[u].node ⊆ nodeIndexFinset A seq[i].node) else true) := by
  unfold algIsRefluentScan; rfl

/-- Algorithm 6 (`\label{alg:refluent}`, Code 6): sort `⋃ᵢ Aᵢ` lexicographically, attach `up`
pointers via `algAddUp`, compute node index sets, and run `algIsRefluentScan`. -/
noncomputable def algCheckRefluent {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] [DecidableEq ι] (A : ι → Finset (Cmd N C)) :
    Bool :=
  algIsRefluentScan A (sortCmdFinset (Finset.univ.biUnion A))

theorem algCheckRefluent_def {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [DecidableEq N] [DecidableEq C] [Fintype ι] [DecidableEq ι] (A : ι → Finset (Cmd N C)) :
    algCheckRefluent A = algIsRefluentScan A (sortCmdFinset (Finset.univ.biUnion A)) := by
  unfold algCheckRefluent; rfl

private lemma input_eq_of_adj_input_eq {N C : Type*} [LinearOrder N]
    {seq : List (Cmd N C)} (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hadj : ∀ k (hk : k + 1 < seq.length), seq[k].node = seq[k + 1].node →
      seq[k].input = seq[k + 1].input)
    {a b : ℕ} (ha : a < seq.length) (hb : b < seq.length) (hab : a ≤ b)
    (hnode : seq[a].node = seq[b].node) : seq[a].input = seq[b].input := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rfl
  | succ d ih =>
    have had : a + d < seq.length := by omega
    have hle1 : seq[a].node ≤ seq[a + d].node := by
      rcases eq_or_lt_of_le (Nat.le_add_right a d) with h | hlt
      · simp [← h]
      · exact (List.pairwise_iff_getElem.mp hsorted) a (a + d) ha had hlt
    have hle2 : seq[a + d].node ≤ seq[a + (d + 1)].node :=
      (List.pairwise_iff_getElem.mp hsorted) (a + d) (a + (d + 1)) had hb (by omega)
    have hmid : seq[a + d].node = seq[a + (d + 1)].node :=
      le_antisymm hle2 (hnode ▸ hle1)
    exact (ih had (Nat.le_add_right a d) (hnode.trans hmid.symm)).trans (hadj (a + d) hb hmid)

/-- Correctness of `algIsRefluentScan` on any node-sorted sequence enumerating `⋃ᵢ Aᵢ`. -/
theorem algIsRefluentScan_eq_true_iff {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    (A : ι → Finset (Cmd N C)) {seq : List (Cmd N C)}
    (hsorted : seq.Pairwise (fun σ τ ↦ σ.node ≤ τ.node))
    (hset : seq.toFinset = Finset.univ.biUnion A) :
    algIsRefluentScan A seq = true ↔ CheckRefluentCond A := by
  have himg : seq.toFinset.image Cmd.node = (Finset.univ.biUnion A).image Cmd.node := by rw [hset]
  have hmem_img : ∀ n : N, n ∈ seq.toFinset.image Cmd.node ↔ (nodeIndexFinset A n).Nonempty := by
    intro n
    simp only [himg, Finset.mem_image, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.Nonempty, mem_nodeIndexFinset_iff]
    exact ⟨fun ⟨σ, ⟨i, hσ⟩, hn⟩ ↦ ⟨i, σ, hσ, hn⟩, fun ⟨i, σ, hσ, hn⟩ ↦ ⟨σ, ⟨i, hσ⟩, hn⟩⟩
  rw [algIsRefluentScan_def, List.all_eq_true, checkRefluentCond_iff_nodeIndexFinset]
  constructor
  · intro hall
    have hadj : ∀ k (hk : k + 1 < seq.length), seq[k].node = seq[k + 1].node →
        seq[k].input = seq[k + 1].input := fun k hk hnode ↦ by
      have hi := hall ⟨k + 1, hk⟩ (List.mem_finRange ⟨k + 1, hk⟩)
      simp only [Bool.and_eq_true, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel] at hi
      have h1 := hi.1
      split_ifs at h1 with hnode'
      · exact of_decide_eq_true h1
      · exact absurd hnode hnode'
    have ha : ∀ i j, ∀ σ ∈ A i, ∀ τ ∈ A j, σ.node = τ.node → σ.input = τ.input := by
      intro i j σ hσ τ hτ hnode
      have hσ_mem : σ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hσ⟩)
      have hτ_mem : τ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hτ⟩)
      obtain ⟨a, ha_lt, rfl⟩ := List.getElem_of_mem hσ_mem
      obtain ⟨b, hb_lt, rfl⟩ := List.getElem_of_mem hτ_mem
      rcases le_total a b with hab | hba
      · exact input_eq_of_adj_input_eq hsorted hadj ha_lt hb_lt hab hnode
      · exact (input_eq_of_adj_input_eq hsorted hadj hb_lt ha_lt hba hnode.symm).symm
    have hup_ok : ∀ (k u : Fin seq.length), algAddUp seq k = some u →
        ForestNamespace.parent seq[k].node = some seq[u].node ∧
        (seq[u].input ≠ .dir → nodeIndexFinset A seq[k].node ⊆ nodeIndexFinset A seq[u].node) ∧
        (seq[k].input ≠ .empty →
          nodeIndexFinset A seq[u].node ⊆ nodeIndexFinset A seq[k].node) := by
      intro k u hup
      have hk := hall k (List.mem_finRange k)
      simp only [Bool.and_eq_true, hup] at hk
      rcases hk with ⟨_, ⟨hpar, hsub1⟩, hsub2⟩
      refine ⟨of_decide_eq_true hpar, fun hndir ↦ ?_, fun hnemp ↦ ?_⟩
      · rw [ite_eq_left hndir] at hsub1; exact of_decide_eq_true hsub1
      · rw [ite_eq_left hnemp] at hsub2; exact of_decide_eq_true hsub2
    refine ⟨ha, ?_, ?_, ?_⟩
    · intro m n p hmn hn hm hp
      rcases hn with ⟨i, hi_idx⟩
      rcases mem_nodeIndexFinset_iff.mp hi_idx with ⟨σ, hσ, rfl⟩
      have hσ_mem : σ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hσ⟩)
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hσ_mem
      have hm_img : m ∈ seq.toFinset.image Cmd.node := (hmem_img m).mpr hm
      cases hup : algAddUp seq ⟨k, hk_lt⟩ with
      | none =>
        have hnone := lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted hup
        exact absurd hmn (lowestProperAncestor_eq_none_iff.mp hnone m hm_img)
      | some u =>
        have hp' := (hup_ok ⟨k, hk_lt⟩ u hup).1
        have hu_mem : seq[u].node ∈ seq.toFinset.image Cmd.node :=
          Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr (List.getElem_mem u.2))
        have hp_eq : p = seq[u].node := Option.some.inj (hp.symm.trans hp')
        exact (hmem_img p).mp (hp_eq ▸ hu_mem)
    · intro i j σ hσ τ hτ hp hndir
      have hσ_mem : σ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hσ⟩)
      have hτ_mem : τ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hτ⟩)
      obtain ⟨u₀, hu₀_lt, rfl⟩ := List.getElem_of_mem hσ_mem
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hτ_mem
      have hlpa := lowestProperAncestor_eq_some_of_parent_eq_some hp
        (Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr (List.getElem_mem hu₀_lt)))
      cases hup : algAddUp seq ⟨k, hk_lt⟩ with
      | none =>
        have hnone := lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted hup
        change lowestProperAncestor (seq.toFinset.image Cmd.node) seq[k].node = none at hnone
        rw [hnone] at hlpa; cases hlpa
      | some u =>
        have hu_spec := (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted hup).2
        have hnode_eq : seq[u].node = seq[u₀].node := Option.some.inj (hu_spec.symm.trans hlpa)
        have hσu_mem : seq[u] ∈ Finset.univ.biUnion A :=
          hset ▸ List.mem_toFinset.mpr (List.getElem_mem u.2)
        obtain ⟨iu, _, hσu⟩ := Finset.mem_biUnion.mp hσu_mem
        have hin_eq : seq[u].input = seq[u₀].input := ha iu i seq[u] hσu seq[u₀] hσ hnode_eq
        rw [← hnode_eq]
        exact (hup_ok ⟨k, hk_lt⟩ u hup).2.1 (hin_eq ▸ hndir)
    · intro i j σ hσ τ hτ hp hnemp
      have hσ_mem : σ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hσ⟩)
      have hτ_mem : τ ∈ seq :=
        List.mem_toFinset.mp (hset ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hτ⟩)
      obtain ⟨u₀, hu₀_lt, rfl⟩ := List.getElem_of_mem hσ_mem
      obtain ⟨k, hk_lt, rfl⟩ := List.getElem_of_mem hτ_mem
      have hlpa := lowestProperAncestor_eq_some_of_parent_eq_some hp
        (Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr (List.getElem_mem hu₀_lt)))
      cases hup : algAddUp seq ⟨k, hk_lt⟩ with
      | none =>
        have hnone := lowestProperAncestor_image_eq_none_of_algAddUp_eq_none hsorted hup
        change lowestProperAncestor (seq.toFinset.image Cmd.node) seq[k].node = none at hnone
        rw [hnone] at hlpa; cases hlpa
      | some u =>
        have hu_spec := (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted hup).2
        have hnode_eq : seq[u].node = seq[u₀].node := Option.some.inj (hu_spec.symm.trans hlpa)
        rw [← hnode_eq]
        exact (hup_ok ⟨k, hk_lt⟩ u hup).2.2 hnemp
  · rintro ⟨ha, hb, hc, hd⟩ k _
    have h1 : (if h : 0 < k.1 then
        if seq[k.1 - 1].node = seq[k].node then decide (seq[k.1 - 1].input = seq[k].input)
        else true else true) = true := by
      split_ifs with hpos hnode
      · have hprev_mem : seq[k.1 - 1] ∈ Finset.univ.biUnion A :=
          hset ▸ List.mem_toFinset.mpr (List.getElem_mem (by omega))
        have hk_mem : seq[k] ∈ Finset.univ.biUnion A :=
          hset ▸ List.mem_toFinset.mpr (List.getElem_mem k.2)
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hprev_mem
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hk_mem
        exact decide_eq_true (ha i j seq[k.1 - 1] hi seq[k] hj hnode)
      · rfl
      · rfl
    rw [h1, Bool.true_and]
    cases hup : algAddUp seq k with
    | none => rfl
    | some u =>
      have hu_spec := (lowestProperAncestor_image_eq_some_of_algAddUp_eq_some hsorted hup).2
      have hanc : IsProperAncestor seq[u].node seq[k].node :=
        (lowestProperAncestor_eq_some_iff.mp hu_spec).2.1
      rcases isProperAncestor_iff_exists_parent.mp hanc with ⟨p, hp, _⟩
      have hu_ne : (nodeIndexFinset A seq[u].node).Nonempty :=
        (hmem_img seq[u].node).mp
          (Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr (List.getElem_mem u.2)))
      have hk_ne : (nodeIndexFinset A seq[k].node).Nonempty :=
        (hmem_img seq[k].node).mp
          (Finset.mem_image_of_mem Cmd.node (List.mem_toFinset.mpr (List.getElem_mem k.2)))
      have hp_mem : p ∈ seq.toFinset.image Cmd.node :=
        (hmem_img p).mpr (hb _ _ p hanc hk_ne hu_ne hp)
      have hlpa := lowestProperAncestor_eq_some_of_parent_eq_some hp hp_mem
      have hp' : ForestNamespace.parent seq[k].node = some seq[u].node :=
        Option.some.inj (hu_spec.symm.trans hlpa) ▸ hp
      have hu_mem : seq[u] ∈ Finset.univ.biUnion A :=
        hset ▸ List.mem_toFinset.mpr (List.getElem_mem u.2)
      have hk_mem : seq[k] ∈ Finset.univ.biUnion A :=
        hset ▸ List.mem_toFinset.mpr (List.getElem_mem k.2)
      obtain ⟨iu, _, hσu⟩ := Finset.mem_biUnion.mp hu_mem
      obtain ⟨ik, _, hσk⟩ := Finset.mem_biUnion.mp hk_mem
      have hpar_b : decide (ForestNamespace.parent seq[k].node = some seq[u].node) = true :=
        decide_eq_true hp'
      have hc_b : (if seq[u].input ≠ .dir then
          decide (nodeIndexFinset A seq[k].node ⊆ nodeIndexFinset A seq[u].node)
          else true) = true := by
        split_ifs with hndir
        · exact decide_eq_true (hc iu ik seq[u] hσu seq[k] hσk hp' hndir)
        · rfl
      have hd_b : (if seq[k].input ≠ .empty then
          decide (nodeIndexFinset A seq[u].node ⊆ nodeIndexFinset A seq[k].node)
          else true) = true := by
        split_ifs with hnemp
        · exact decide_eq_true (hd iu ik seq[u] hσu seq[k] hσk hp' hnemp)
        · rfl
      dsimp only
      rw [hpar_b, hc_b, hd_b]; rfl

/-- Correctness of Algorithm 6 (`\label{alg:refluent}`, Code 6): on canonical command sets `Aᵢ`,
`algCheckRefluent A` returns `true` iff the sets `Aᵢ` are jointly refluent. -/
theorem algCheckRefluent_eq_true_iff {ι N C : Type*} [ForestNamespace N] [LinearOrder N]
    [IsLexConsistent N] [DecidableEq N] [DecidableEq C] [Fintype ι] [DecidableEq ι]
    {A : ι → Finset (Cmd N C)} (hcan : ∀ i, IsCanonicalSet (A i)) :
    algCheckRefluent A = true ↔ AreJointlyRefluent A := by
  rw [algCheckRefluent_def,
    algIsRefluentScan_eq_true_iff A (pairwise_node_le_sortCmdFinset _) (toFinset_sortCmdFinset _),
    areJointlyRefluent_iff_checkRefluentCond hcan]

/-- Per-set command `up`-pointer target at node `n` in `A i`: the lowest proper ancestor of `n`
acted on by `A i`. -/
noncomputable def cmdUpNode {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (A_i : Finset (Cmd N C)) (n : N) : Option N :=
  lowestProperAncestor (A_i.image Cmd.node) n

/-- Number of command sets `A i` with a command at `n` whose `up` pointer targets `p`. -/
noncomputable def cmdUpCount {ι N C : Type*} [ForestNamespace N] [DecidableEq N] [Fintype ι]
    (A : ι → Finset (Cmd N C)) (n p : N) : ℕ :=
  ((nodeIndexFinset A n).filter fun i ↦ cmdUpNode (A i) n = some p).card

theorem cmdUpNode_eq_some_parent_iff {N C : Type*} [ForestNamespace N] [DecidableEq N]
    (A_i : Finset (Cmd N C)) {n p : N} (hp : ForestNamespace.parent n = some p) :
    cmdUpNode A_i n = some p ↔ ∃ σ ∈ A_i, σ.node = p := by
  unfold cmdUpNode
  constructor
  · intro h
    rcases Finset.mem_image.mp (lowestProperAncestor_eq_some_iff.mp h).1 with ⟨σ, hσ, rfl⟩
    exact ⟨σ, hσ, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact lowestProperAncestor_eq_some_of_parent_eq_some hp (Finset.mem_image_of_mem Cmd.node hσ)

/-- Pointer-following and pointer-counting equivalences for checking $I_n \subseteq I_{\parent n}$
and $I_{\parent n} \subseteq I_n$ in Algorithm 6 (`\label{alg:refluent}`, lines 1769–1773). -/
theorem nodeIndexFinset_subset_iff_cmdUpNode {ι N C : Type*} [ForestNamespace N] [DecidableEq N]
    [Fintype ι] (A : ι → Finset (Cmd N C)) {n p : N}
    (hp : ForestNamespace.parent n = some p) :
    (nodeIndexFinset A n ⊆ nodeIndexFinset A p ↔
      ∀ i ∈ nodeIndexFinset A n, cmdUpNode (A i) n = some p) ∧
    (nodeIndexFinset A p ⊆ nodeIndexFinset A n ↔
      cmdUpCount A n p = (nodeIndexFinset A p).card) := by
  classical
  have hup_iff : ∀ i : ι, cmdUpNode (A i) n = some p ↔ i ∈ nodeIndexFinset A p := fun i ↦ by
    rw [cmdUpNode_eq_some_parent_iff (A i) hp, mem_nodeIndexFinset_iff]
  refine ⟨⟨fun hsub i hi ↦ (hup_iff i).mpr (hsub hi),
      fun hall i hi ↦ (hup_iff i).mp (hall i hi)⟩, ?_⟩
  have hfilt : (nodeIndexFinset A n).filter (fun i ↦ cmdUpNode (A i) n = some p) =
      nodeIndexFinset A n ∩ nodeIndexFinset A p := by
    ext i; simp only [Finset.mem_filter, Finset.mem_inter, hup_iff]
  unfold cmdUpCount
  rw [hfilt]
  constructor
  · intro hsub
    rw [Finset.inter_eq_right.mpr hsub]
  · intro hcard
    have heq := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (le_of_eq hcard.symm)
    exact Finset.inter_eq_right.mp heq

/-- Direct `PathNode` composition check: `algCanonize (exampleSeqE c)` produces a canonical set
admitting a canonical ordering semantically extending `exampleSeqE c`. -/
theorem algCanonize_exampleSeqE {C : Type*} [DecidableEq C] (c : C) :
    IsCanonicalSet (algCanonize (exampleSeqE c)) ∧
      ∃ αStar : List (Cmd PathNode C), IsCanonicalSeq αStar ∧
        αStar.toFinset = algCanonize (exampleSeqE c) ∧ SemLe (exampleSeqE c) αStar :=
  let hnb := isNonBreaking_of_isCanonicalSeq (isCanonicalSeq_exampleSeqE c)
  ⟨isCanonicalSet_algCanonize_of_isNonBreaking hnb,
    exists_isCanonicalSeq_semLe_algCanonize_of_isNonBreaking hnb⟩

end RefluenceCheckAlgorithm

end Papers.arxiv_2302_09666
end
