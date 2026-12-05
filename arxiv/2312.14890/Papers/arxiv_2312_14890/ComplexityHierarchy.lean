module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lizhou Fan, Wenyue Hua, Lingyao Li, Haoyang
   Ling, Yongfeng Zhang, "NPHardEval: Dynamic Benchmark on Reasoning Ability of Large Language
   Models via Complexity Classes", arXiv:2312.14890, https://arxiv.org/abs/2312.14890. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14890.Defs
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sum
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Rice

/-!
# Complexity-Class Hierarchy and Optimization-Decision Bridges (`arXiv:2312.14890`, §3.1)

Formalizes the complexity-class relationships of Section 3.1 (`paper.tex:241-311`) and Figure 1
(`paper.tex:207-212`, `Fig:pnp_rel`) on multi-tape Turing machines under standard Lean axioms:

* `P ⊆ NP`, `NP-complete = NP ∩ NP-hard`, and `NP-complete ⊆ NP-hard`;
* Equivalence of `P = NP` collapses for `NP-complete` and `NP-hard` problems (`paper.tex:290, 310`),
  and disjointness of `P` from `NP-complete` and `NP-hard` under `PNeNPConjecture` (`Fig:pnp_rel`);
* Unconditional existence of an `NP-hard` problem outside `NP` (`haltingOrThreeColoring`,
  formalizing `paper.tex:310` and the `NP-Hard \ NP` region of `Fig:pnp_rel`);
* General minimization and maximization bridges reducing decision problems in polynomial time to
  exact optimization solvers.
-/

public section

namespace Papers.arxiv_2312_14890

open Turing Turing.MultiTapeTM ComputableInPolyTime Cslib.Complexity

/-! ### Euler-diagram inclusions and intersections (`paper.tex:207-212, 247-250, 290, 310`) -/

/-- Every polynomial-time decision problem belongs to `NP` (`P ⊆ NP`, `paper.tex:248`,
`Fig:pnp_rel`). -/
public theorem pClass_subset_npClass {α : Type} (enc : α ↪ List Bool) :
    PClass enc ⊆ NPClass enc :=
  Cslib.Complexity.P_subset_NP

/-- Every `NP-complete` problem belongs to `NP` (`paper.tex:290`, `Fig:pnp_rel`). -/
public theorem npComplete_subset_npClass {β : Type} (encB : β ↪ List Bool) :
    {B : Set β | NPCompletePred encB B} ⊆ NPClass encB :=
  fun _ h => h.1

/-- Every `NP-complete` problem is `NP-hard` (`paper.tex:290, 310`, `Fig:pnp_rel`). -/
public theorem npComplete_subset_npHard {β : Type} (encB : β ↪ List Bool) :
    {B : Set β | NPCompletePred encB B} ⊆ {B : Set β | NPHardPred encB B} :=
  fun _ h => h.2

/-- Exact Euler-diagram characterization (`Fig:pnp_rel`, `paper.tex:207-212, 290, 310`):
`NP-complete` is the intersection of `NP` and `NP-hard`. -/
public theorem npComplete_eq_np_inter_npHard {β : Type} (encB : β ↪ List Bool) :
    {B : Set β | NPCompletePred encB B} = NPClass encB ∩ {B : Set β | NPHardPred encB B} :=
  rfl

/-! ### Polynomial-time collapse and conditional disjointness (`paper.tex:209, 249, 290, 310`) -/

/-- Solving any `NP-hard` problem in polynomial time implies `P = NP` across every instance
encoding (`paper.tex:310`). -/
public theorem p_eq_np_of_npHard_mem_p {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hHard : NPHardPred encB B) (hP : B ∈ PClass encB) {α : Type} (enc : α ↪ List Bool) :
    PClass enc = NPClass enc :=
  Cslib.Complexity.P_subset_NP.antisymm fun _ hA => (hHard enc _ hA).mem_P hP

/-- If any `NP-complete` problem is solvable in polynomial time, then every problem in `NP` is
solvable in polynomial time (`paper.tex:290`). -/
public theorem np_subset_p_of_npComplete_mem_p {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hNPC : NPCompletePred encB B) (hP : B ∈ PClass encB) {α : Type} (enc : α ↪ List Bool) :
    NPClass enc ⊆ PClass enc :=
  fun _ hA => (hNPC.2 enc _ hA).mem_P hP

/-- An `NP-complete` problem lies outside `P` if and only if `PNeNPConjecture` holds
(`paper.tex:209, 290`). -/
public theorem not_mem_p_iff_pNeNP_of_npComplete {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hNPC : NPCompletePred encB B) :
    B ∉ PClass encB ↔ PNeNPConjecture := by
  rw [hNPC.mem_P_iff, pNeNPConjecture_iff_not_forall_eq]

/-- Under `PNeNPConjecture`, no `NP-hard` problem belongs to `P` (`paper.tex:209, 310`). -/
public theorem not_mem_p_of_npHard_of_pNeNP {β : Type} {encB : β ↪ List Bool} {B : Set β}
    (hSep : PNeNPConjecture) (hHard : NPHardPred encB B) :
    B ∉ PClass encB := by
  intro hP
  exact pNeNPConjecture_iff_not_forall_eq.mp hSep fun enc =>
    p_eq_np_of_npHard_mem_p hHard hP enc

/-- Under `PNeNPConjecture`, `P` and `NP-complete` are disjoint (`Fig:pnp_rel`,
`paper.tex:209, 249, 290`). -/
public theorem disjoint_p_npComplete_of_pNeNP {β : Type} (encB : β ↪ List Bool)
    (hSep : PNeNPConjecture) :
    Disjoint (PClass encB) {B : Set β | NPCompletePred encB B} :=
  Set.disjoint_left.mpr fun _ hP hNPC =>
    (not_mem_p_iff_pNeNP_of_npComplete hNPC).mpr hSep hP

/-- Under `PNeNPConjecture`, `P` and `NP-hard` are disjoint (`Fig:pnp_rel`,
`paper.tex:209, 249, 310`). -/
public theorem disjoint_p_npHard_of_pNeNP {β : Type} (encB : β ↪ List Bool)
    (hSep : PNeNPConjecture) :
    Disjoint (PClass encB) {B : Set β | NPHardPred encB B} :=
  Set.disjoint_left.mpr fun _ hP hHard =>
    not_mem_p_of_npHard_of_pNeNP hSep hHard hP

/-- `PNeNPConjecture` across arbitrary encodings is equivalent to `P encBits ≠ NP encBits` on raw
bit strings. -/
public theorem pNeNPConjecture_iff_bits :
    PNeNPConjecture ↔ PClass encBits ≠ NPClass encBits := by
  refine ⟨fun h hEq => ?_, fun h =>
    pNeNPConjecture_iff_not_forall_eq.mpr fun hAll => h (hAll encBits)⟩
  let rawSAT : Set (List Bool) := {w | cnfDecoder.decode w ∈ SAT}
  have hToSAT : PolyTimeReducible encBits encCNF rawSAT SAT :=
    ⟨cnfDecoder.decode, cnfDecoder.computableInPolyTime, fun _ => Iff.rfl⟩
  have hFromSAT : PolyTimeReducible encCNF encBits SAT rawSAT :=
    ⟨encCNF, ComputableInPolyTime.of_eq (encIn := encCNF) (encOut := encBits) fun _ => rfl,
      fun φ => by simp only [rawSAT, Set.mem_ofPred_eq, cnfDecoder.decode_enc]⟩
  have hMemNP : rawSAT ∈ NP encBits := hToSAT.mem_NP SAT.mem_NP
  have hMemP : rawSAT ∈ P encBits := by
    have hEq' : P encBits = NP encBits := hEq
    rwa [hEq']
  have hSATP : SAT ∈ P encCNF := hFromSAT.mem_P hMemP
  exact (not_mem_p_iff_pNeNP_of_npComplete CookLevin.SAT_npComplete).mpr h hSATP

/-- `NPNeCoNPConjecture` holds if and only if `coNP` is not contained in `NP` across all instance
encodings. -/
public theorem npNeCoNPConjecture_iff_not_coNP_subset_NP :
    NPNeCoNPConjecture ↔ ¬ ∀ {γ : Type} (encC : γ ↪ List Bool), coNP encC ⊆ NP encC := by
  rw [npNeCoNPConjecture_iff_not_forall_eq, ← Cslib.Complexity.NP_eq_coNP_iff_coNP_subset_NP]

/-! ### Unconditional witness of `NP-Hard \ NP` (`paper.tex:310`, `Fig:pnp_rel`) -/

/-- Disjoint sum of `ThreeColoring` and the blank-tape halting problem: an explicit decision
problem that is unconditionally `NP-hard` yet outside `NP` (`paper.tex:310`, `Fig:pnp_rel`). -/
public def haltingOrThreeColoring : Set (Cslib.Complexity.Graph ⊕ List Bool) :=
  {z | Sum.elim (· ∈ Cslib.Complexity.ThreeColoring)
    (fun w => (Universal.decodeDesc w).Halts []) z}

private theorem isDecidable_of_mem_NP {α : Type} {enc : α ↪ List Bool} {A : Set α}
    (hA : A ∈ NP enc) : IsDecidable A enc := by
  obtain ⟨p, V, hV, hVer⟩ := mem_NP.mp hA
  let ν : α → ℕ := fun a => p.eval (enc a).length
  have hν : ComputableInPolyTime ν enc encUnary :=
    (unary_eval p).comp (encoding_length enc)
  let count : α × ℕ → ℕ := fun x => if decide (2 ^ ν x.1 ≤ x.2) then ν x.1 else 0
  have hνFst : ComputableInPolyTime (fun x : α × ℕ => ν x.1)
      (encPair enc encUnary) encUnary := hν.comp (fst enc encUnary)
  have hGuard : ComputableInPolyTime (fun x : α × ℕ => decide (2 ^ ν x.1 ≤ x.2))
      (encPair enc encUnary) encBool :=
    binary_le' (binary_two_pow.comp hνFst) (unary_to_binary.comp (snd enc encUnary))
  have hCount : ComputableInPolyTime count (encPair enc encUnary) encUnary :=
    ite hGuard hνFst (const 0)
  have hEnum : ComputableInPolyTime
      (fun x : α × ℕ => Cslib.BitString.enumList (count x))
      (encPair enc encUnary) (encList encBits) := by
    refine bitsEnumList hCount (size := fun L => L * (2 * L + 1) + 1) (by fun_prop) fun x => ?_
    dsimp only [count]
    split_ifs with hle
    · have hle' : 2 ^ ν x.1 ≤ x.2 := of_decide_eq_true hle
      have hx2 : x.2 ≤ (encPair enc encUnary x).length := by
        simp only [length_encPair, encUnary_apply, List.length_replicate]
        omega
      have hpow : 2 ^ ν x.1 ≤ (encPair enc encUnary x).length := hle'.trans hx2
      have hνle : ν x.1 ≤ (encPair enc encUnary x).length :=
        (Nat.le_of_lt (ν x.1).lt_two_pow_self).trans hpow
      have hmul : 2 ^ ν x.1 * (2 * ν x.1 + 1) ≤
          (encPair enc encUnary x).length * (2 * (encPair enc encUnary x).length + 1) :=
        Nat.mul_le_mul hpow (by omega)
      omega
    · simp
  let checkPadded : α × ℕ → Bool := fun x =>
    (Cslib.BitString.enumList (count x)).any fun w => V (x.1, w)
  have hCheckPadded : ComputableInPolyTime checkPadded (encPair enc encUnary) encBool :=
    anyWithInput hEnum (hV.comp (((fst enc encUnary).comp (fst _ encBits)).prod (snd _ encBits)))
  obtain ⟨_, _, hO⟩ := hCheckPadded.exists_computableInO_pad hν
  refine isDecidable_iff.mpr ⟨fun a => checkPadded (a, 2 ^ ν a), ?_, fun a => ?_⟩
  · obtain ⟨_, hc, -⟩ := hO
    exact hc.isComputable
  · simp only [checkPadded, count, le_rfl, decide_true, ↓reduceIte, List.any_eq_true,
      Cslib.BitString.mem_enumList]
    exact hVer a

/-- `haltingOrThreeColoring` is `NP-hard` via the left injection from `ThreeColoring`. -/
public theorem haltingOrThreeColoring_npHard :
    NPHardPred (encSum Cslib.Complexity.encGraph encBits) haltingOrThreeColoring := by
  have hInl : ComputableInPolyTime
      (Sum.inl : Cslib.Complexity.Graph → Cslib.Complexity.Graph ⊕ List Bool)
      Cslib.Complexity.encGraph (encSum Cslib.Complexity.encGraph encBits) := by
    have hRaw : ComputableInPolyTime
        (fun G : Cslib.Complexity.Graph => [false] ++ Cslib.Complexity.encGraph G)
        Cslib.Complexity.encGraph encBits :=
      bitsAppend (const [false])
        (ComputableInPolyTime.of_eq (encIn := Cslib.Complexity.encGraph) (encOut := encBits)
          fun _ => rfl)
    exact hRaw.of_enc_eq fun _ => rfl
  exact ThreeColoring_npHard.trans ⟨Sum.inl, hInl, fun _ => Iff.rfl⟩

/-- `haltingOrThreeColoring` does not belong to `NP`, because `NP ⊆ EXP` consists solely of
decidable languages while blank-tape halting is undecidable (`Rice`). -/
public theorem haltingOrThreeColoring_not_mem_np :
    haltingOrThreeColoring ∉ NPClass (encSum Cslib.Complexity.encGraph encBits) := by
  intro hNP
  have hInr : ComputableInPolyTime
      (Sum.inr : List Bool → Cslib.Complexity.Graph ⊕ List Bool)
      encBits (encSum Cslib.Complexity.encGraph encBits) :=
    (bitsAppend (const [true]) id').of_enc_eq fun _ => rfl
  have hRed : PolyTimeReducible encBits (encSum Cslib.Complexity.encGraph encBits)
      {w | (Universal.decodeDesc w).Halts []} haltingOrThreeColoring :=
    ⟨Sum.inr, hInr, fun _ => Iff.rfl⟩
  exact not_isDecidable_halts [] (isDecidable_of_mem_NP (hRed.mem_NP hNP))

/-- Unconditional existence of an `NP-hard` problem that does not belong to `NP`, formalizing
Section 3.1.3 (`paper.tex:310`) and the outer region of Figure 1 (`Fig:pnp_rel`). -/
public theorem exists_npHard_not_mem_np :
    ∃ B : Set (Cslib.Complexity.Graph ⊕ List Bool),
      NPHardPred (encSum Cslib.Complexity.encGraph encBits) B ∧
        B ∉ NPClass (encSum Cslib.Complexity.encGraph encBits) :=
  ⟨haltingOrThreeColoring, haltingOrThreeColoring_npHard, haltingOrThreeColoring_not_mem_np⟩

/-! ### General optimization-to-decision reduction bridges (`paper.tex:299, 310-320`) -/

/-- If a minimization objective `opt : α → ℕ` is computable in polynomial time and characterizes an
`NP-hard` threshold decision problem `{x | opt (proj x) ≤ bound x}`, then `P = NP`. -/
public theorem p_eq_np_of_computableInPolyTime_minOpt {α δ : Type}
    {encA : α ↪ List Bool} {encD : δ ↪ List Bool}
    {proj : δ → α} {bound : δ → ℕ} {opt : α → ℕ} {Dec : Set δ}
    (hProj : ComputableInPolyTime proj encD encA)
    (hBound : ComputableInPolyTime bound encD encNat)
    (hIff : ∀ x, x ∈ Dec ↔ opt (proj x) ≤ bound x)
    (hHard : NPHardPred encD Dec)
    (hOpt : ComputableInPolyTime opt encA encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc := by
  have hDecP : Dec ∈ PClass encD := by
    rw [mem_P]
    exact ⟨fun x => decide (opt (proj x) ≤ bound x),
      binary_le' (hOpt.comp hProj) hBound,
      fun x => (hIff x).trans (by simp)⟩
  exact p_eq_np_of_npHard_mem_p hHard hDecP enc

/-- If a maximization objective `opt : α → ℕ` is computable in polynomial time and characterizes an
`NP-hard` threshold decision problem `{x | goal x ≤ opt (proj x)}`, then `P = NP`. -/
public theorem p_eq_np_of_computableInPolyTime_maxOpt {α δ : Type}
    {encA : α ↪ List Bool} {encD : δ ↪ List Bool}
    {proj : δ → α} {goal : δ → ℕ} {opt : α → ℕ} {Dec : Set δ}
    (hProj : ComputableInPolyTime proj encD encA)
    (hGoal : ComputableInPolyTime goal encD encNat)
    (hIff : ∀ x, x ∈ Dec ↔ goal x ≤ opt (proj x))
    (hHard : NPHardPred encD Dec)
    (hOpt : ComputableInPolyTime opt encA encNat)
    {γ : Type} (enc : γ ↪ List Bool) :
    PClass enc = NPClass enc := by
  have hDecP : Dec ∈ PClass encD := by
    rw [mem_P]
    exact ⟨fun x => decide (goal x ≤ opt (proj x)),
      binary_le' hGoal (hOpt.comp hProj),
      fun x => (hIff x).trans (by simp)⟩
  exact p_eq_np_of_npHard_mem_p hHard hDecP enc

end Papers.arxiv_2312_14890
