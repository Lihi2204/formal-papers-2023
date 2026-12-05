module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chuyu Xiong, "Superpositioner -- A
   non-logical computation model", arXiv:2309.08618v1, https://arxiv.org/abs/2309.08618v1. Original
   paper copyright (c) 2023 Chuyu Xiong, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Definitions for Superpositioners, Dispositioners, and Conceiving Spaces

This module formalizes the core mathematical definitions of Chuyu Xiong,
*"Superpositioner -- A non-logical computation model"* (`arXiv:2309.08618v1`, written in Chinese
as *"叠加体 -- 一种非逻辑的计算模型"*), under standard Lean axioms, reusing `Cslib.BitString`
and `Cslib.BooleanFunction` as canonical carriers for $B^N$ and $B^N \to B$.

## Main definitions

* `Papers.arxiv_2309_08618.Superpositioner`: a scale-$N$ superpositioner (定义 3.1,
  `content.tex:47-57`) consisting of $N$ reentry Boolean functions $f_i : B^N \to B$.
* `Papers.arxiv_2309_08618.reflexiveSuperpositioner`,
  `Papers.arxiv_2309_08618.yinYangSuperpositioner`,
  `Papers.arxiv_2309_08618.yangYangSuperpositioner`,
  `Papers.arxiv_2309_08618.yinYinSuperpositioner`,
  `Papers.arxiv_2309_08618.negYinYangSuperpositioner`,
  `Papers.arxiv_2309_08618.pqrSuperpositioner`,
  `Papers.arxiv_2309_08618.wuXingSuperpositioner`: concrete superpositioners from §2
  (Eqs. (1)–(3), `content.tex:30-34`) and 例 3.1 (`content.tex:61-84`).
* `Papers.arxiv_2309_08618.ReentrySeq`, `Papers.arxiv_2309_08618.ExtendedReentrySeq`,
  `Papers.arxiv_2309_08618.Superpositioner.stepMap`,
  `Papers.arxiv_2309_08618.Superpositioner.zeroMap`,
  `Papers.arxiv_2309_08618.Superpositioner.evalConfig`,
  `Papers.arxiv_2309_08618.Superpositioner.dispose`,
  `Papers.arxiv_2309_08618.Superpositioner.intrinsicFunctions`: reentry configurations,
  induced $N$-bit state maps $C \diamond S$, disposition $(C \diamond S)_{j_1}$, and intrinsic
  function sets (定义 3.2, 定义 3.3, 定义 4.2; `content.tex:89-103, 182-187, 220-223`).
* `Papers.arxiv_2309_08618.Dispositioner`: probabilistic dispositioner selecting reentry
  configurations according to a `PMF` tendency (定义 3.3, `content.tex:182-187`).
* `Papers.arxiv_2309_08618.ConceivingSpace`,
  `Papers.arxiv_2309_08618.Superpositioner.construct`,
  `Papers.arxiv_2309_08618.ParamBooleanFunction`: conceiving spaces, Boolean functions
  constructed from feed-in functions $C \diamond S \diamond (g_1, \ldots, g_N)$, and
  parameterized Boolean functions (定义 4.1, 定义 4.3, 定义 4.4;
  `content.tex:210-213, 231-237, 250-253`).
-/

public section

namespace Papers.arxiv_2309_08618

open Cslib

/-- A superpositioner (叠加体, 定义 3.1, `content.tex:47-57`) of scale `N`, consisting of `N`
Boolean reentry functions `f_i : B^N → B` re-entering at nodes `b_0, ..., b_{N-1}`. -/
@[ext]
structure Superpositioner (N : ℕ) where
  /-- The `N` Boolean reentry functions `f_i : BitString N → Bool`. -/
  reentry : Fin N → BooleanFunction N

namespace Superpositioner

/-- The scale (尺度, `content.tex:55`) of a superpositioner `C : Superpositioner N` is `N`. -/
@[expose]
def scale {N : ℕ} (_ : Superpositioner N) : ℕ := N

/-- The scale of `C : Superpositioner N` equals `N`. -/
@[simp]
theorem scale_eq {N : ℕ} (C : Superpositioner N) : C.scale = N := rfl

/-- Single-node reentry update map `F_j : B^N → B^N` (定义 3.2, `content.tex:90-92`), updating
coordinate `j` to `C.reentry j b` while leaving all other coordinates unchanged. -/
@[expose]
def stepMap {N : ℕ} (C : Superpositioner N) (j : Fin N) (b : BitString N) : BitString N :=
  Function.update b j (C.reentry j b)

/-- Evaluating `C.stepMap j b` at the updated coordinate `j` yields `C.reentry j b`. -/
@[simp]
theorem stepMap_self {N : ℕ} (C : Superpositioner N) (j : Fin N) (b : BitString N) :
    C.stepMap j b j = C.reentry j b := by
  simp [stepMap]

/-- Evaluating `C.stepMap j b` at any coordinate `k ≠ j` leaves `b k` unchanged. -/
@[simp]
theorem stepMap_of_ne {N : ℕ} (C : Superpositioner N) {j k : Fin N} (b : BitString N)
    (h : k ≠ j) : C.stepMap j b k = b k := by
  simp [stepMap, h]

/-- Full coordinate formula for `C.stepMap j b k`. -/
theorem stepMap_apply {N : ℕ} (C : Superpositioner N) (j k : Fin N) (b : BitString N) :
    C.stepMap j b k = if k = j then C.reentry j b else b k := by
  by_cases h : k = j
  · subst h; simp
  · simp [h]

/-- The identity state-space map `F_0 : B^N → B^N` associated with the special no-reentry
configuration `S = (0)` (定义 3.2, `content.tex:92-94`). -/
@[expose]
def zeroMap {N : ℕ} (_ : Superpositioner N) : BitString N → BitString N := id

/-- `C.zeroMap` acts as the identity on `BitString N`. -/
@[simp]
theorem zeroMap_apply {N : ℕ} (C : Superpositioner N) (b : BitString N) :
    C.zeroMap b = b := rfl

/-- State-space map `B^N → B^N` induced by a finite list of node indices `[j_1, ..., j_K]`
via composition `F_{j_1} ∘ ⋯ ∘ F_{j_K}`, with the empty list giving `F_0 = id`
(定义 3.2, `content.tex:95-98`). -/
@[expose]
def evalSchedule {N : ℕ} (C : Superpositioner N) (w : List (Fin N)) :
    BitString N → BitString N :=
  w.foldr (fun j acc ↦ C.stepMap j ∘ acc) id

/-- The empty reentry schedule induces the identity state map `id`. -/
@[simp]
theorem evalSchedule_nil {N : ℕ} (C : Superpositioner N) :
    C.evalSchedule [] = id := rfl

/-- Prepending `j` to schedule `w` applies `C.stepMap j` after `C.evalSchedule w`. -/
@[simp]
theorem evalSchedule_cons {N : ℕ} (C : Superpositioner N) (j : Fin N) (w : List (Fin N))
    (b : BitString N) :
    C.evalSchedule (j :: w) b = C.stepMap j (C.evalSchedule w b) := rfl

/-- A singleton schedule `[j]` acts as `C.stepMap j`. -/
@[simp]
theorem evalSchedule_singleton {N : ℕ} (C : Superpositioner N) (j : Fin N) (b : BitString N) :
    C.evalSchedule [j] b = C.stepMap j b := rfl

/-- Schedule evaluation is compositional under list concatenation:
`C.evalSchedule (u ++ v) b = C.evalSchedule u (C.evalSchedule v b)`. -/
theorem evalSchedule_append {N : ℕ} (C : Superpositioner N) (u v : List (Fin N))
    (b : BitString N) :
    C.evalSchedule (u ++ v) b = C.evalSchedule u (C.evalSchedule v b) := by
  induction u with
  | nil => rfl
  | cons j u ih => simp only [List.cons_append, evalSchedule_cons, ih]

end Superpositioner

/-- A positive-length reentry configuration `S = (j_1, ..., j_K)` (`K ≥ 1`, `j_i ∈ Fin N`)
with output readout node `head = j_1` and prior reentry steps `tail = [j_2, ..., j_K]`
(定义 3.2, 定义 3.3, 定义 4.2; `content.tex:95-98, 182-187, 220-223`). -/
@[ext]
structure ReentrySeq (N : ℕ) where
  /-- The leading node index `j_1`, applied last and read out under disposition. -/
  head : Fin N
  /-- The preceding node indices `[j_2, ..., j_K]`, applied from right to left before `head`. -/
  tail : List (Fin N)
  deriving DecidableEq

namespace ReentrySeq

/-- The underlying nonempty list `[j_1, j_2, ..., j_K]` of a reentry configuration. -/
@[expose]
def toList {N : ℕ} (S : ReentrySeq N) : List (Fin N) :=
  S.head :: S.tail

/-- The positive length `K ≥ 1` of a reentry configuration `S = (j_1, ..., j_K)`. -/
@[expose]
def length {N : ℕ} (S : ReentrySeq N) : ℕ :=
  S.tail.length + 1

/-- `S.length` equals `S.tail.length + 1`. -/
theorem length_eq {N : ℕ} (S : ReentrySeq N) : S.length = S.tail.length + 1 := rfl

/-- Every reentry configuration in `ReentrySeq N` has positive length. -/
theorem length_pos {N : ℕ} (S : ReentrySeq N) : 0 < S.length :=
  Nat.succ_pos _

/-- The list length of `S.toList` equals `S.length`. -/
@[simp]
theorem length_toList {N : ℕ} (S : ReentrySeq N) : S.toList.length = S.length := by
  simp [toList, length]

/-- A length-1 reentry configuration `(j_1)`. -/
@[expose]
def singleton {N : ℕ} (j₁ : Fin N) : ReentrySeq N :=
  ⟨j₁, []⟩

/-- Head of `singleton j₁` is `j₁`. -/
@[simp]
theorem singleton_head {N : ℕ} (j₁ : Fin N) : (singleton j₁).head = j₁ := rfl

/-- Tail of `singleton j₁` is `[]`. -/
@[simp]
theorem singleton_tail {N : ℕ} (j₁ : Fin N) : (singleton j₁).tail = [] := rfl

/-- A length-2 reentry configuration `(j_1, j_2)`. -/
@[expose]
def ofPair {N : ℕ} (j₁ j₂ : Fin N) : ReentrySeq N :=
  ⟨j₁, [j₂]⟩

/-- Head of `ofPair j₁ j₂` is `j₁`. -/
@[simp]
theorem ofPair_head {N : ℕ} (j₁ j₂ : Fin N) : (ofPair j₁ j₂).head = j₁ := rfl

/-- Tail of `ofPair j₁ j₂` is `[j₂]`. -/
@[simp]
theorem ofPair_tail {N : ℕ} (j₁ j₂ : Fin N) : (ofPair j₁ j₂).tail = [j₂] := rfl

/-- A length-3 reentry configuration `(j_1, j_2, j_3)`. -/
@[expose]
def ofTriple {N : ℕ} (j₁ j₂ j₃ : Fin N) : ReentrySeq N :=
  ⟨j₁, [j₂, j₃]⟩

/-- Head of `ofTriple j₁ j₂ j₃` is `j₁`. -/
@[simp]
theorem ofTriple_head {N : ℕ} (j₁ j₂ j₃ : Fin N) : (ofTriple j₁ j₂ j₃).head = j₁ := rfl

/-- Tail of `ofTriple j₁ j₂ j₃` is `[j₂, j₃]`. -/
@[simp]
theorem ofTriple_tail {N : ℕ} (j₁ j₂ j₃ : Fin N) : (ofTriple j₁ j₂ j₃).tail = [j₂, j₃] := rfl

/-- Repeat a single node index `j` `k + 1` times to form `(j, ..., j)` of length `k + 1`. -/
@[expose]
def replicateSucc {N : ℕ} (j : Fin N) (k : ℕ) : ReentrySeq N :=
  ⟨j, List.replicate k j⟩

/-- `replicateSucc j k` has length `k + 1`. -/
@[simp]
theorem length_replicateSucc {N : ℕ} (j : Fin N) (k : ℕ) :
    (replicateSucc j k).length = k + 1 := by
  simp [replicateSucc, length]

end ReentrySeq

/-- An extended reentry configuration covering both node readout under the special identity
configuration `S = (0)` (`zero node`, yielding the coordinate projection `b ↦ b node`) and
positive-length reentry configurations (`seq S`, yielding `(C ⋄ S)_{j_1}`)
(定义 3.2 & 定义 4.2; `content.tex:98-105, 220-223`). -/
inductive ExtendedReentrySeq (N : ℕ) where
  /-- Read out node `node` under the special identity configuration `S = (0)` (`F_0 = id`). -/
  | zero (node : Fin N) : ExtendedReentrySeq N
  /-- Apply positive-length reentry configuration `S` and read out node `S.head`. -/
  | seq (S : ReentrySeq N) : ExtendedReentrySeq N
  deriving DecidableEq

namespace Superpositioner

/-- The `N`-dimensional Boolean map `h = C ⋄ S = F_{j_1} ∘ ⋯ ∘ F_{j_K} : B^N → B^N` induced by
reentry configuration `S` (定义 3.2, `content.tex:97-98`). -/
@[expose]
def evalConfig {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) :
    BitString N → BitString N :=
  C.evalSchedule S.toList

/-- Evaluating `C.evalConfig S` applies `C.stepMap S.head` to `C.evalSchedule S.tail b`. -/
@[simp]
theorem evalConfig_eq {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) (b : BitString N) :
    C.evalConfig S b = C.stepMap S.head (C.evalSchedule S.tail b) := rfl

/-- Evaluating `C.evalConfig` on a singleton configuration `(j)` equals `C.stepMap j`. -/
@[simp]
theorem evalConfig_singleton {N : ℕ} (C : Superpositioner N) (j : Fin N) (b : BitString N) :
    C.evalConfig (ReentrySeq.singleton j) b = C.stepMap j b := rfl

/-- Disposition (解叠, 定义 3.3 & 定义 4.2, `content.tex:182-187, 220-223`): the deterministic
Boolean function `g = (C ⋄ S)_{j_1} : B^N → B` valued at node `b_{j_1}` obtained from `S`. -/
@[expose]
def dispose {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) : BooleanFunction N :=
  fun b ↦ C.evalConfig S b S.head

/-- `C.dispose S b` equals `C.reentry S.head` applied after `C.evalSchedule S.tail`. -/
@[simp]
theorem dispose_apply {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) (b : BitString N) :
    C.dispose S b = C.reentry S.head (C.evalSchedule S.tail b) := by
  simp [dispose, evalConfig, ReentrySeq.toList]

/-- Disposing the singleton configuration `(j)` yields the `j`-th reentry function `C.reentry j`. -/
theorem dispose_singleton {N : ℕ} (C : Superpositioner N) (j : Fin N) (b : BitString N) :
    C.dispose (ReentrySeq.singleton j) b = C.reentry j b := by
  simp

/-- Extended disposition mapping `ExtendedReentrySeq.zero j` to the coordinate projection
`b ↦ b j` (from `F_0 = C ⋄ (0)`) and `ExtendedReentrySeq.seq S` to `C.dispose S`. -/
@[expose]
def disposeExt {N : ℕ} (C : Superpositioner N) : ExtendedReentrySeq N → BooleanFunction N
  | .zero j => fun b ↦ b j
  | .seq S => C.dispose S

/-- Extended disposition at `zero j` yields the `j`-th coordinate projection. -/
@[simp]
theorem disposeExt_zero {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    C.disposeExt (.zero j) = fun b ↦ b j := rfl

/-- Extended disposition at `seq S` agrees with `C.dispose S`. -/
@[simp]
theorem disposeExt_seq {N : ℕ} (C : Superpositioner N) (S : ReentrySeq N) :
    C.disposeExt (.seq S) = C.dispose S := rfl

/-- The set of intrinsic Boolean functions of `C` valued at a specific node `b_j`
(`content.tex:175-176, 220-225`), comprising the coordinate projection `b ↦ b j` together with
all `(C ⋄ S)_j` for reentry configurations `S` with `S.head = j`. -/
def intrinsicFunctionsAt {N : ℕ} (C : Superpositioner N) (j : Fin N) :
    Set (BooleanFunction N) :=
  {fun b ↦ b j} ∪ {g | ∃ S : ReentrySeq N, S.head = j ∧ C.dispose S = g}

/-- Characterization of membership in `C.intrinsicFunctionsAt j`. -/
theorem mem_intrinsicFunctionsAt_iff {N : ℕ} (C : Superpositioner N) (j : Fin N)
    (g : BooleanFunction N) :
    g ∈ C.intrinsicFunctionsAt j ↔
      g = (fun b ↦ b j) ∨ ∃ S : ReentrySeq N, S.head = j ∧ C.dispose S = g := by
  rfl

/-- The intrinsic function set (内蕴函数集, 定义 4.2, `content.tex:220-223`) of a superpositioner
`C`, consisting of all coordinate projections `b ↦ b j` and all disposed functions `(C ⋄ S)_{j_1}`
over positive-length reentry configurations `S`. -/
def intrinsicFunctions {N : ℕ} (C : Superpositioner N) : Set (BooleanFunction N) :=
  {g | ∃ j : Fin N, g = fun b ↦ b j} ∪ Set.range C.dispose

/-- Characterization of membership in `C.intrinsicFunctions`. -/
theorem mem_intrinsicFunctions_iff {N : ℕ} (C : Superpositioner N) (g : BooleanFunction N) :
    g ∈ C.intrinsicFunctions ↔
      (∃ j : Fin N, g = fun b ↦ b j) ∨ ∃ S : ReentrySeq N, C.dispose S = g := by
  rfl

/-- The transformation monoid of all `N`-dimensional Boolean maps `B^N → B^N` generated by the
reentry maps `F_1, ..., F_N` together with the identity map `F_0 = id`
(定义 3.2, `content.tex:90-98`). -/
def stateMaps {N : ℕ} (C : Superpositioner N) : Set (BitString N → BitString N) :=
  Set.range C.evalSchedule

/-- Characterization of membership in `C.stateMaps`. -/
theorem mem_stateMaps_iff {N : ℕ} (C : Superpositioner N) (h : BitString N → BitString N) :
    h ∈ C.stateMaps ↔ ∃ w : List (Fin N), C.evalSchedule w = h := by
  rfl

/-- The Boolean function `h = C ⋄ S ⋄ (g_1, ..., g_N) : B^M → B` constructed on `C` from
reentry configuration `S` and feed-in functions `feed : Fin N → BooleanFunction M`
(定义 4.3, `content.tex:231-237`). -/
@[expose]
def construct {N M : ℕ} (C : Superpositioner N) (S : ReentrySeq N)
    (feed : Fin N → BooleanFunction M) : BooleanFunction M :=
  fun x ↦ C.dispose S (fun i ↦ feed i x)

/-- Pointwise evaluation of `C.construct S feed`. -/
@[simp]
theorem construct_apply {N M : ℕ} (C : Superpositioner N) (S : ReentrySeq N)
    (feed : Fin N → BooleanFunction M) (x : BitString M) :
    C.construct S feed x = C.dispose S (fun i ↦ feed i x) := rfl

/-- Extended Boolean function construction on `C` allowing both coordinate projections (`zero j`)
and positive-length reentry configurations (`seq S`) (例 4.1, `content.tex:242-246`). -/
@[expose]
def constructExt {N M : ℕ} (C : Superpositioner N) (cfg : ExtendedReentrySeq N)
    (feed : Fin N → BooleanFunction M) : BooleanFunction M :=
  fun x ↦ C.disposeExt cfg (fun i ↦ feed i x)

/-- Pointwise evaluation of `C.constructExt`. -/
@[simp]
theorem constructExt_apply {N M : ℕ} (C : Superpositioner N) (cfg : ExtendedReentrySeq N)
    (feed : Fin N → BooleanFunction M) (x : BitString M) :
    C.constructExt cfg feed x = C.disposeExt cfg (fun i ↦ feed i x) := rfl

/-- Constructing with `zero j` returns the `j`-th feed-in function `feed j`. -/
@[simp]
theorem constructExt_zero {N M : ℕ} (C : Superpositioner N) (j : Fin N)
    (feed : Fin N → BooleanFunction M) :
    C.constructExt (.zero j) feed = feed j := rfl

/-- Constructing with `seq S` agrees with `C.construct S feed`. -/
@[simp]
theorem constructExt_seq {N M : ℕ} (C : Superpositioner N) (S : ReentrySeq N)
    (feed : Fin N → BooleanFunction M) :
    C.constructExt (.seq S) feed = C.construct S feed := rfl

/-- All Boolean functions on `B^M` constructible on `C` from a fixed tuple of feed-in functions
`feed : Fin N → BooleanFunction M` by substituting `feed` into `C`'s intrinsic functions
(定义 4.3 & 例 4.1, `content.tex:231-246`). -/
def constructedFunctions {N M : ℕ} (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) : Set (BooleanFunction M) :=
  {h | ∃ g ∈ C.intrinsicFunctions, h = fun x ↦ g (fun i ↦ feed i x)}

/-- Characterization of membership in `C.constructedFunctions feed`. -/
theorem mem_constructedFunctions_iff {N M : ℕ} (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) (h : BooleanFunction M) :
    h ∈ C.constructedFunctions feed ↔
      ∃ g ∈ C.intrinsicFunctions, h = fun x ↦ g (fun i ↦ feed i x) := by
  rfl

end Superpositioner

/-- A dispositioner (解叠器, 定义 3.3, `content.tex:182-187`) for a superpositioner `C`, modeled
by a probability mass function `tendency` over `ExtendedReentrySeq N` representing the external
selection bias over reentry configurations. -/
structure Dispositioner {N : ℕ} (C : Superpositioner N) where
  /-- Probability distribution governing configuration selection. -/
  tendency : PMF (ExtendedReentrySeq N)

namespace Dispositioner

/-- The probability distribution over `BooleanFunction N` induced by applying disposition to the
configurations sampled by `D` (定义 3.3, 例 3.5, 例 3.6; `content.tex:182-200`). -/
noncomputable def outputDistribution {N : ℕ} {C : Superpositioner N} (D : Dispositioner C) :
    PMF (BooleanFunction N) :=
  PMF.map C.disposeExt D.tendency

/-- `D.outputDistribution` is the pushforward of `D.tendency` along `C.disposeExt`. -/
theorem outputDistribution_eq_map {N : ℕ} {C : Superpositioner N} (D : Dispositioner C) :
    D.outputDistribution = PMF.map C.disposeExt D.tendency := by
  rfl

/-- Output bit distribution at input `b : BitString N` produced by `C` paired with `D`. -/
noncomputable def evalAt {N : ℕ} {C : Superpositioner N} (D : Dispositioner C)
    (b : BitString N) : PMF Bool :=
  PMF.map (fun g : BooleanFunction N ↦ g b) D.outputDistribution

/-- `D.evalAt b` is the pushforward of `D.outputDistribution` under evaluation at `b`. -/
theorem evalAt_eq_map {N : ℕ} {C : Superpositioner N} (D : Dispositioner C) (b : BitString N) :
    D.evalAt b = PMF.map (fun g : BooleanFunction N ↦ g b) D.outputDistribution := by
  rfl

end Dispositioner

/-- A conceiving space (思绪空间, 定义 4.1, `content.tex:210-213`) over `M` bits, consisting of a
workspace collection of `M`-bit Boolean functions. -/
@[ext]
structure ConceivingSpace (M : ℕ) where
  /-- The family of `M`-bit Boolean functions active in the conceiving space. -/
  functions : Set (BooleanFunction M)

namespace ConceivingSpace

/-- A conceiving space `W` over `M` bits hosts a superpositioner `C` via feed-in functions
`feed : Fin N → BooleanFunction M` when all feed-in functions and all Boolean functions
constructed on `C` from `feed` belong to `W` (`content.tex:227-240`). -/
def HostsSuperpositioner {M N : ℕ} (W : ConceivingSpace M) (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) : Prop :=
  (∀ i, feed i ∈ W.functions) ∧ C.constructedFunctions feed ⊆ W.functions

/-- Characterization of `W.HostsSuperpositioner C feed`. -/
theorem hostsSuperpositioner_iff {M N : ℕ} (W : ConceivingSpace M) (C : Superpositioner N)
    (feed : Fin N → BooleanFunction M) :
    W.HostsSuperpositioner C feed ↔
      (∀ i, feed i ∈ W.functions) ∧ C.constructedFunctions feed ⊆ W.functions := by
  rfl

end ConceivingSpace

/-- A parameterized Boolean function `φ(x, p) : B^M → B` on `B^M` with `J` binary parameters
`p ∈ B^J` (定义 4.4, `content.tex:250-253`). -/
abbrev ParamBooleanFunction (M J : ℕ) : Type :=
  BitString M → BitString J → Bool

/-- Canonical currying equivalence between `ParamBooleanFunction M J` and `B^M × B^J → B`
(定义 4.4, `content.tex:251`). -/
@[expose]
def paramBooleanFunctionUncurriedEquiv (M J : ℕ) :
    ParamBooleanFunction M J ≃ (BitString M × BitString J → Bool) :=
  (Equiv.curry (BitString M) (BitString J) Bool).symm

/-- Evaluating `paramBooleanFunctionUncurriedEquiv` on `(x, p)` gives `φ x p`. -/
@[simp]
theorem paramBooleanFunctionUncurriedEquiv_apply {M J : ℕ} (φ : ParamBooleanFunction M J)
    (xp : BitString M × BitString J) :
    paramBooleanFunctionUncurriedEquiv M J φ xp = φ xp.1 xp.2 := rfl

/-! ### Concrete Superpositioners from §2 and 例 3.1 (`content.tex:30-34, 61-84`) -/

/-- Singleton / reflexive superpositioner (单点叠加体 / 自反叠加体, 例 3.1, `content.tex:63`):
scale `N = 1` with `f_1(b) = ¬b`. -/
@[expose]
def reflexiveSuperpositioner : Superpositioner 1 where
  reentry _ b := !(b 0)

/-- Reentry equation for `reflexiveSuperpositioner`. -/
@[simp]
theorem reflexiveSuperpositioner_reentry (i : Fin 1) (b : BitString 1) :
    reflexiveSuperpositioner.reentry i b = !(b 0) := rfl

/-- Yin-Yang superpositioner (阴阳叠加体, 例 3.1, `content.tex:65-66`): scale `N = 2` with
`f_1(b_1, b_2) = b_1 ∧ b_2` and `f_2(b_1, b_2) = b_1 ⊕ b_2`. -/
@[expose]
def yinYangSuperpositioner : Superpositioner 2 where
  reentry := ![fun b ↦ b 0 && b 1, fun b ↦ xor (b 0) (b 1)]

/-- First reentry function `f_1(b_1, b_2) = b_1 ∧ b_2` of `yinYangSuperpositioner`. -/
@[simp]
theorem yinYangSuperpositioner_reentry_zero (b : BitString 2) :
    yinYangSuperpositioner.reentry 0 b = (b 0 && b 1) := rfl

/-- Second reentry function `f_2(b_1, b_2) = b_1 ⊕ b_2` of `yinYangSuperpositioner`. -/
@[simp]
theorem yinYangSuperpositioner_reentry_one (b : BitString 2) :
    yinYangSuperpositioner.reentry 1 b = xor (b 0) (b 1) := rfl

/-- Yang-Yang superpositioner (阳阳叠加体, 例 3.1, `content.tex:68`): scale `N = 2` with
`f_1(b_1, b_2) = b_1 ∧ b_2` and `f_2(b_1, b_2) = b_1 ∧ b_2`. -/
@[expose]
def yangYangSuperpositioner : Superpositioner 2 where
  reentry := ![fun b ↦ b 0 && b 1, fun b ↦ b 0 && b 1]

/-- First reentry function of `yangYangSuperpositioner`. -/
@[simp]
theorem yangYangSuperpositioner_reentry_zero (b : BitString 2) :
    yangYangSuperpositioner.reentry 0 b = (b 0 && b 1) := rfl

/-- Second reentry function of `yangYangSuperpositioner`. -/
@[simp]
theorem yangYangSuperpositioner_reentry_one (b : BitString 2) :
    yangYangSuperpositioner.reentry 1 b = (b 0 && b 1) := rfl

/-- Yin-Yin superpositioner (阴阴叠加体, 例 3.1 & `content.tex:67, 143`): scale `N = 2` with
`f_1(b_1, b_2) = b_1 ⊕ b_2` and `f_2(b_1, b_2) = b_1 ⊕ b_2`. -/
@[expose]
def yinYinSuperpositioner : Superpositioner 2 where
  reentry := ![fun b ↦ xor (b 0) (b 1), fun b ↦ xor (b 0) (b 1)]

/-- First reentry function of `yinYinSuperpositioner`. -/
@[simp]
theorem yinYinSuperpositioner_reentry_zero (b : BitString 2) :
    yinYinSuperpositioner.reentry 0 b = xor (b 0) (b 1) := rfl

/-- Second reentry function of `yinYinSuperpositioner`. -/
@[simp]
theorem yinYinSuperpositioner_reentry_one (b : BitString 2) :
    yinYinSuperpositioner.reentry 1 b = xor (b 0) (b 1) := rfl

/-- Negative Yin-Yang superpositioner (负阴阳叠加体, 例 3.1, `content.tex:69-70`): scale `N = 2`
with `f_1(b_1, b_2) = b_1 ∨ b_2` and `f_2(b_1, b_2) = b_1 ⊕ b_2`. -/
@[expose]
def negYinYangSuperpositioner : Superpositioner 2 where
  reentry := ![fun b ↦ b 0 || b 1, fun b ↦ xor (b 0) (b 1)]

/-- First reentry function of `negYinYangSuperpositioner`. -/
@[simp]
theorem negYinYangSuperpositioner_reentry_zero (b : BitString 2) :
    negYinYangSuperpositioner.reentry 0 b = (b 0 || b 1) := rfl

/-- Second reentry function of `negYinYangSuperpositioner`. -/
@[simp]
theorem negYinYangSuperpositioner_reentry_one (b : BitString 2) :
    negYinYangSuperpositioner.reentry 1 b = xor (b 0) (b 1) := rfl

/-- PQR superpositioner (PQR线路 / PQR叠加体, §2 `eq:p`–`eq:r` & 例 3.1, `content.tex:30-34, 73`):
scale `N = 3` with `f_1(P, Q, R) = Q ∨ R`, `f_2(P, Q, R) = R`, and `f_3(P, Q, R) = P ⊕ Q`. -/
@[expose]
def pqrSuperpositioner : Superpositioner 3 where
  reentry := ![fun b ↦ b 1 || b 2, fun b ↦ b 2, fun b ↦ xor (b 0) (b 1)]

/-- Node `P` (`0`) reentry equation `P = Q ∨ R` (`eq:p`, `content.tex:31`). -/
@[simp]
theorem pqrSuperpositioner_reentry_zero (b : BitString 3) :
    pqrSuperpositioner.reentry 0 b = (b 1 || b 2) := rfl

/-- Node `Q` (`1`) reentry equation `Q = R` (`eq:q`, `content.tex:32`). -/
@[simp]
theorem pqrSuperpositioner_reentry_one (b : BitString 3) :
    pqrSuperpositioner.reentry 1 b = b 2 := rfl

/-- Node `R` (`2`) reentry equation `R = P ⊕ Q` (`eq:r`, `content.tex:33`). -/
@[simp]
theorem pqrSuperpositioner_reentry_two (b : BitString 3) :
    pqrSuperpositioner.reentry 2 b = xor (b 0) (b 1) := rfl

/-- Generation-inhibition Boolean function (生克函数, 例 3.1, `content.tex:83`):
`sk(x, y, z) = (y ∧ ¬z) ∨ (x ∧ ¬(y ⊕ z))`, where `y` generates `x` and `z` inhibits `x`. -/
@[expose]
def shengKe (x y z : Bool) : Bool :=
  (y && !z) || (x && !(xor y z))

/-- Five-Elements / Wu-Xing superpositioner (五行叠加体, 例 3.1, `content.tex:75-84`):
scale `N = 5` with `b_i = sk(b_i, b_{i+3 mod 5}, b_{i+4 mod 5})`, matching
`(b_1, b_4, b_5)`, `(b_2, b_5, b_1)`, `(b_3, b_1, b_2)`, `(b_4, b_2, b_3)`, `(b_5, b_3, b_4)`. -/
@[expose]
def wuXingSuperpositioner : Superpositioner 5 where
  reentry i b := shengKe (b i) (b ⟨(i.val + 3) % 5, by omega⟩) (b ⟨(i.val + 4) % 5, by omega⟩)

/-- Reentry equation of `wuXingSuperpositioner` at node `i : Fin 5`. -/
@[simp]
theorem wuXingSuperpositioner_reentry (i : Fin 5) (b : BitString 5) :
    wuXingSuperpositioner.reentry i b =
      shengKe (b i) (b ⟨(i.val + 3) % 5, by omega⟩) (b ⟨(i.val + 4) % 5, by omega⟩) := rfl

/-- Coordinate projection superpositioner of scale `N`, whose `i`-th reentry function is the
coordinate projection `b ↦ b i`. -/
@[expose]
def projectionSuperpositioner (N : ℕ) : Superpositioner N where
  reentry i b := b i

/-- Reentry equation of `projectionSuperpositioner N` at node `i`. -/
@[simp]
theorem projectionSuperpositioner_reentry {N : ℕ} (i : Fin N) (b : BitString N) :
    (projectionSuperpositioner N).reentry i b = b i := rfl

end Papers.arxiv_2309_08618
