module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Färber, "Denotational Semantics and
   a Fast Interpreter for jq", arXiv:2302.10576, https://arxiv.org/abs/2302.10576. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10576.Interpreter

/-!
# Iterator Size Hints, Cloning Analysis, and Cartesian Strictness (Sections 4.2, 4.4, 4.5)

This module formalizes the performance-critical static bounds, cloning reductions, and strict
Cartesian evaluation trade-offs of `jaq` from Sections 4.2, 4.4, and 4.5 of Michael Färber,
*Denotational Semantics and a Fast Interpreter for jq* (`arXiv:2302.10576`):

## Main definitions

- `SizeHint`, `sizeHint`: Rust `Iterator::size_hint` lower/upper output-count bounds
  (`main.tex:941-965`).
- `clonesPipe`, `clonesComma`, `clonesBindGeneral`, `clonesBindBounded`, `evalBindOptimized`:
  cloning-count analysis and single-output binding specialization (`main.tex:1019-1120`).
- `evalCartJq`, `evalCartStrict`: jq's reversed-order Cartesian evaluation and `jaq`'s strict
  right-hand-side Cartesian evaluation (`main.tex:635-639`, `1121-1165`).

## Main results

- `sizeHint_sound`, `sizeHint_comma_lower`, `evalCore_length_eq_one_of_sizeHint`: soundness of
  `Iterator::size_hint`, additivity on `f, g` (`main.tex:949-954`), and exact-1 output length.
- `evalBindOptimized_eq`, `clonesBindBounded_lt_general`: correctness and clone reduction of
  `jaq`'s single-output binding optimization (`main.tex:1103-1119`), plus `example_clone_concat`
  (`main.tex:1070-1076`).
- `cart_equiv_naive_bind`: equivalence `l ∘ r ≡ l as $x | r as $y | $x ∘ $y` (`main.tex:1138-1141`).
- `evalCartJq_eq_of_le_one`, `evalCartJq_ne_denot`: agreement of jq's reversed Cartesian order on
  `≤ 1` outputs and counterexample `(0, 2) + (1, 2)` on multiple outputs (`main.tex:635-639`,
  `1149-1153`).
- `evalCartStrict_eq_of_finished`, `evalCartStrict_div_of_infinite`: exact agreement of `jaq`'s
  strict Cartesian evaluation whenever `r` finishes and divergence on infinite `r = fibFilter`
  (`main.tex:1153-1164`).
-/

public section

namespace Papers.arxiv_2302_10576

/-! ### Iterator `size_hint` Bounds (`main.tex:941-965`) -/

/-- Rust `Iterator::size_hint` pair `(lower, upper)` bounding the number of yielded elements
(`main.tex:943-959`). -/
@[ext] public structure SizeHint : Type where
  /-- Guaranteed lower bound on output stream length. -/
  lower : ℕ
  /-- Optional guaranteed upper bound on output stream length. -/
  upper : Option ℕ
  deriving DecidableEq, Repr

namespace SizeHint

/-- A length `n` satisfies `sh : SizeHint` iff `sh.lower ≤ n` and `n ≤ u` whenever
`sh.upper = some u`. -/
@[expose] public def Satisfies (sh : SizeHint) (n : ℕ) : Prop :=
  sh.lower ≤ n ∧ ∀ u, sh.upper = some u → n ≤ u

/-- `Iterator::chain` size hint for concatenation `f, g` (`main.tex:949-954`). -/
@[expose] public def chain (a b : SizeHint) : SizeHint :=
  ⟨a.lower + b.lower,
   match a.upper, b.upper with
   | some u₁, some u₂ => some (u₁ + u₂)
   | _, _ => none⟩

/-- Product size hint for `flatMap` over an outer stream and uniform inner bound. -/
@[expose] public def product (a b : SizeHint) : SizeHint :=
  ⟨a.lower * b.lower,
   match a.upper, b.upper with
   | some u₁, some u₂ => some (u₁ * u₂)
   | _, _ => none⟩

/-- Union (join) size hint covering two alternative branches. -/
@[expose] public def union (a b : SizeHint) : SizeHint :=
  ⟨min a.lower b.lower,
   match a.upper, b.upper with
   | some u₁, some u₂ => some (max u₁ u₂)
   | _, _ => none⟩

/-- Join with singleton length `1` (accounting for `.err ↦ [.err]` propagation). -/
@[expose] public def orOne (a : SizeHint) : SizeHint :=
  a.union ⟨1, some 1⟩

private theorem satisfies_append {a b : SizeHint} {m n : ℕ}
    (ha : a.Satisfies m) (hb : b.Satisfies n) : (a.chain b).Satisfies (m + n) := by
  refine ⟨Nat.add_le_add ha.1 hb.1, fun u hu ↦ ?_⟩
  simp only [chain] at hu
  cases ha' : a.upper with
  | none => simp only [ha'] at hu; cases hu
  | some u₁ =>
    cases hb' : b.upper with
    | none => simp only [ha', hb'] at hu; cases hu
    | some u₂ =>
      simp only [ha', hb', Option.some.injEq] at hu
      subst hu
      exact Nat.add_le_add (ha.2 u₁ ha') (hb.2 u₂ hb')

private theorem satisfies_flatMap {α β : Type*} {a b : SizeHint} {l : List α} {f : α → List β}
    (hl : a.Satisfies l.length) (hf : ∀ x ∈ l, b.Satisfies (f x).length) :
    (a.product b).Satisfies (l.flatMap f).length := by
  have hlow : ∀ (xs : List α), (∀ x ∈ xs, b.lower ≤ (f x).length) →
      xs.length * b.lower ≤ (xs.flatMap f).length := by
    intro xs hxs
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.add_mul, Nat.one_mul]
      have hx := hxs x List.mem_cons_self
      have hr := ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
      omega
  refine ⟨le_trans (Nat.mul_le_mul_right b.lower hl.1)
    (hlow l fun x hx ↦ (hf x hx).1), fun u hu ↦ ?_⟩
  simp only [product] at hu
  cases ha' : a.upper with
  | none => simp only [ha'] at hu; cases hu
  | some u₁ =>
    cases hb' : b.upper with
    | none => simp only [ha', hb'] at hu; cases hu
    | some u₂ =>
      simp only [ha', hb', Option.some.injEq] at hu
      subst hu
      have hup : ∀ (xs : List α), (∀ x ∈ xs, (f x).length ≤ u₂) →
          (xs.flatMap f).length ≤ xs.length * u₂ := by
        intro xs hxs
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.length_cons, List.flatMap_cons, List.length_append, Nat.add_mul,
            Nat.one_mul]
          have hx := hxs x List.mem_cons_self
          have hr := ih fun y hy ↦ hxs y (List.mem_cons_of_mem x hy)
          omega
      exact le_trans (hup l fun x hx ↦ (hf x hx).2 u₂ hb')
        (Nat.mul_le_mul_right u₂ (hl.2 u₁ ha'))

end SizeHint

/-- Static `Iterator::size_hint` inference for `CoreFilter` (`main.tex:943-965`). -/
@[expose] public def sizeHint : CoreFilter → SizeHint
  | .empty => ⟨0, some 0⟩
  | .int _ | .var _ | .id | .arr _ => ⟨1, some 1⟩
  | .iter => ⟨0, none⟩
  | .index f => sizeHint f
  | .tryOpt f => ⟨0, (sizeHint f).upper⟩
  | .pipe f g => (sizeHint f).product (sizeHint g).orOne
  | .comma f g => (sizeHint f).chain (sizeHint g)
  | .update .empty _ => ⟨1, some 1⟩
  | .update .id σ => sizeHint σ
  | .update .iter _ => ⟨1, some 1⟩
  | .update _ _ => ⟨0, none⟩
  | .or f g => (sizeHint f).product (sizeHint g).orOne
  | .and f g => (sizeHint f).product (sizeHint g).orOne
  | .cart _ f g => (sizeHint f).product (sizeHint g)
  | .ite cond t e => (sizeHint cond).product (((sizeHint t).union (sizeHint e)).orOne)
  | .bind f _ g => (sizeHint f).product (sizeHint g)
  | .fold _ _ _ _ _ => ⟨0, none⟩

/-- Example (`main.tex:949-954`): the `size_hint` lower bound of `f, g` equals the sum of the
lower bounds of `f` and `g`. -/
public theorem sizeHint_comma_lower (f g : CoreFilter) :
    (sizeHint (.comma f g)).lower = (sizeHint f).lower + (sizeHint g).lower := rfl

/-- **Soundness of `Iterator::size_hint`** (`main.tex:943-959`): for every `CoreFilter`, context
`c`, and non-error input `u`, the actual output count `(evalCore cf c (.ok u)).length` satisfies
`sizeHint cf`. -/
public theorem sizeHint_sound :
    ∀ (cf : CoreFilter) (c : Ctx) (u : Val), (sizeHint cf).Satisfies (evalCore cf c (.ok u)).length
  | .empty, _, _ => ⟨le_refl 0, fun _ h ↦ by cases h; exact le_refl 0⟩
  | .int _, _, _ => ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
  | .var _, _, _ => ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
  | .id, _, _ => ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
  | .iter, _, _ => ⟨Nat.zero_le _, fun _ h ↦ by cases h⟩
  | .arr f, c, u => by
    simp only [sizeHint, evalCore, SizeHint.Satisfies, collectArrayList_length]
    exact ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
  | .index f, c, u => by
    simpa [sizeHint, evalCore] using sizeHint_sound f c u
  | .tryOpt f, c, u => by
    have hf := sizeHint_sound f c u
    have hle : ((evalCore f c (.ok u)).flatMap fun (x : ValResult) ↦
        match x with | .err => [] | .ok w => [ValResult.ok w]).length ≤
        (evalCore f c (.ok u)).length := by
      induction (evalCore f c (.ok u)) with
      | nil => simp
      | cons a rest ih =>
        cases a <;>
          simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] <;>
          omega
    exact ⟨Nat.zero_le _, fun hi hhi ↦ le_trans hle (hf.2 hi hhi)⟩
  | .comma f g, c, u => by
    simp only [sizeHint, evalCore_comma, List.length_append]
    exact SizeHint.satisfies_append (sizeHint_sound f c u) (sizeHint_sound g c u)
  | .pipe f g, c, u => by
    refine SizeHint.satisfies_flatMap (sizeHint_sound f c u) fun x _ ↦ ?_
    cases x with
    | err =>
      simp only [evalCore_err, List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
        SizeHint.Satisfies]
      refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
      cases h : (sizeHint g).upper with
      | none => simp only [h] at hhi; cases hhi
      | some ug => simp only [h, Option.some.injEq] at hhi; subst hhi; omega
    | ok w =>
      have hg := sizeHint_sound g c w
      refine ⟨le_trans (Nat.min_le_left _ 1) hg.1, fun hi hhi ↦ ?_⟩
      simp only [SizeHint.orOne, SizeHint.union] at hhi
      cases h : (sizeHint g).upper with
      | none => simp only [h] at hhi; cases hhi
      | some ug =>
        simp only [h, Option.some.injEq] at hhi; subst hhi
        have := hg.2 ug h; omega
  | .bind f x g, c, u =>
    SizeHint.satisfies_flatMap (sizeHint_sound f c u) fun val _ ↦
      sizeHint_sound g (Function.update c x val) u
  | .cart op f g, c, u => by
    simp only [sizeHint, evalCore_cart]
    have hflat : ((evalCore f c (.ok u)).flatMap fun x ↦
          (evalCore g c (.ok u)).map fun y ↦ op.eval x y).length =
        ((evalCore f c (.ok u)).flatMap fun _ ↦ evalCore g c (.ok u)).length := by
      induction (evalCore f c (.ok u)) with
      | nil => simp
      | cons _ rest ih => simp [ih]
    rw [hflat]
    exact SizeHint.satisfies_flatMap (sizeHint_sound f c u) fun _ _ ↦ sizeHint_sound g c u
  | .or f g, c, u => by
    refine SizeHint.satisfies_flatMap (sizeHint_sound f c u) fun x _ ↦ ?_
    cases x with
    | err =>
      simp only [iteList_err, List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
        SizeHint.Satisfies]
      refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
      cases h : (sizeHint g).upper with
      | none => simp only [h] at hhi; cases hhi
      | some ug => simp only [h, Option.some.injEq] at hhi; subst hhi; omega
    | ok w =>
      simp only [iteList_ok]
      split_ifs
      · simp only [List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
          SizeHint.Satisfies]
        refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
        cases h : (sizeHint g).upper with
        | none => simp only [h] at hhi; cases hhi
        | some ug => simp only [h, Option.some.injEq] at hhi; subst hhi; omega
      · have hg := sizeHint_sound g c u
        refine ⟨le_trans (Nat.min_le_left _ 1) hg.1, fun hi hhi ↦ ?_⟩
        simp only [SizeHint.orOne, SizeHint.union] at hhi
        cases h : (sizeHint g).upper with
        | none => simp only [h] at hhi; cases hhi
        | some ug =>
          simp only [h, Option.some.injEq] at hhi; subst hhi
          have := hg.2 ug h; omega
  | .and f g, c, u => by
    refine SizeHint.satisfies_flatMap (sizeHint_sound f c u) fun x _ ↦ ?_
    cases x with
    | err =>
      simp only [iteList_err, List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
        SizeHint.Satisfies]
      refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
      cases h : (sizeHint g).upper with
      | none => simp only [h] at hhi; cases hhi
      | some ug => simp only [h, Option.some.injEq] at hhi; subst hhi; omega
    | ok w =>
      simp only [iteList_ok]
      split_ifs
      · simp only [List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
          SizeHint.Satisfies]
        refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
        cases h : (sizeHint g).upper with
        | none => simp only [h] at hhi; cases hhi
        | some ug => simp only [h, Option.some.injEq] at hhi; subst hhi; omega
      · have hg := sizeHint_sound g c u
        refine ⟨le_trans (Nat.min_le_left _ 1) hg.1, fun hi hhi ↦ ?_⟩
        simp only [SizeHint.orOne, SizeHint.union] at hhi
        cases h : (sizeHint g).upper with
        | none => simp only [h] at hhi; cases hhi
        | some ug =>
          simp only [h, Option.some.injEq] at hhi; subst hhi
          have := hg.2 ug h; omega
  | .ite cond t e, c, u => by
    refine SizeHint.satisfies_flatMap (sizeHint_sound cond c u) fun x _ ↦ ?_
    cases x with
    | err =>
      simp only [iteList_err, List.length_cons, List.length_nil, SizeHint.orOne, SizeHint.union,
        SizeHint.Satisfies]
      refine ⟨Nat.min_le_right _ 1, fun hi hhi ↦ ?_⟩
      cases ht' : (sizeHint t).upper with
      | none => simp only [ht'] at hhi; cases hhi
      | some ut =>
        cases he' : (sizeHint e).upper with
        | none => simp only [ht', he'] at hhi; cases hhi
        | some ue => simp only [ht', he', Option.some.injEq] at hhi; subst hhi; omega
    | ok w =>
      simp only [iteList_ok]
      split_ifs
      · have ht := sizeHint_sound t c u
        refine ⟨le_trans (Nat.min_le_left _ 1) (le_trans (Nat.min_le_left _ _) ht.1),
          fun hi hhi ↦ ?_⟩
        simp only [SizeHint.orOne, SizeHint.union] at hhi
        cases ht' : (sizeHint t).upper with
        | none => simp only [ht'] at hhi; cases hhi
        | some ut =>
          cases he' : (sizeHint e).upper with
          | none => simp only [ht', he'] at hhi; cases hhi
          | some ue =>
            simp only [ht', he', Option.some.injEq] at hhi; subst hhi
            have := ht.2 ut ht'; omega
      · have he := sizeHint_sound e c u
        refine ⟨le_trans (Nat.min_le_left _ 1) (le_trans (Nat.min_le_right _ _) he.1),
          fun hi hhi ↦ ?_⟩
        simp only [SizeHint.orOne, SizeHint.union] at hhi
        cases ht' : (sizeHint t).upper with
        | none => simp only [ht'] at hhi; cases hhi
        | some ut =>
          cases he' : (sizeHint e).upper with
          | none => simp only [ht', he'] at hhi; cases hhi
          | some ue =>
            simp only [ht', he', Option.some.injEq] at hhi; subst hhi
            have := he.2 ue he'; omega
  | .update μ σ, c, u => by
    cases μ with
    | empty =>
      simp only [sizeHint, evalCore_update, evalCoreUpdate_empty, List.length_cons,
        List.length_nil, SizeHint.Satisfies]
      exact ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
    | id =>
      simpa [sizeHint, evalCore_update, evalCoreUpdate_id] using sizeHint_sound σ c u
    | iter =>
      cases u with
      | bool _ =>
        simp only [sizeHint, evalCore_update, evalCoreUpdate_iter_bool, List.length_cons,
          List.length_nil, SizeHint.Satisfies]
        exact ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
      | int _ =>
        simp only [sizeHint, evalCore_update, evalCoreUpdate_iter_int, List.length_cons,
          List.length_nil, SizeHint.Satisfies]
        exact ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
      | arr vs =>
        simp only [sizeHint, evalCore_update, evalCoreUpdate_iter_arr, collectArrayList_length,
          SizeHint.Satisfies]
        exact ⟨le_refl 1, fun _ h ↦ by cases h; exact le_refl 1⟩
    | int _ | var _ | index _ | arr _ | tryOpt _ | pipe _ _ | comma _ _ | update _ _ | or _ _
      | and _ _ | cart _ _ _ | ite _ _ _ | bind _ _ _ | fold _ _ _ _ _ =>
      exact ⟨Nat.zero_le _, fun _ h ↦ by cases h⟩
  | .fold _ _ _ _ _, _, _ => ⟨Nat.zero_le _, fun _ h ↦ by cases h⟩

/-- Whenever `sizeHint f = ⟨1, some 1⟩`, `f` yields exactly one output on every non-error value
(`main.tex:1114-1119`). -/
public theorem evalCore_length_eq_one_of_sizeHint {f : CoreFilter}
    (hf : sizeHint f = ⟨1, some 1⟩) (c : Ctx) (u : Val) :
    (evalCore f c (.ok u)).length = 1 := by
  have hs := sizeHint_sound f c u
  rw [hf] at hs
  exact le_antisymm (hs.2 1 rfl) hs.1

/-! ### Cloning Analysis and Single-Output Bind Optimization (`main.tex:1019-1120`) -/

/-- Number of input value clones required by composition `f | g` (`main.tex:1051-1056`): `0`. -/
@[expose] public def clonesPipe : ℕ := 0

/-- Number of input value clones required by concatenation `f, g` (`main.tex:1058-1065`): `1`. -/
@[expose] public def clonesComma : ℕ := 1

/-- Number of input value clones required by general binding `f as $x | g` when `f` produces `n`
outputs (`main.tex:1100-1105`): `n + 1` (one clone for `f`, plus one clone per call to `g`). -/
@[expose] public def clonesBindGeneral (n : ℕ) : ℕ := n + 1

/-- Number of input value clones when `f` is known in advance to produce `n ≥ 1` outputs
(`main.tex:1103-1107`): `n` (moving the original input into the final call to `g`). -/
@[expose] public def clonesBindBounded (n : ℕ) : ℕ := n

/-- `jaq`'s single-output binding specialization (`main.tex:1108-1119`): when `sizeHint f = (1, 1)`,
pass one clone to `f` and move the original input directly into the sole invocation of `g`. -/
@[expose] public def evalBindOptimized (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (c : Ctx) (v : ValResult) : List ValResult :=
  match v with
  | .err => [.err]
  | .ok u =>
    if sizeHint f = ⟨1, some 1⟩ then
      match evalCore f c (.ok u) with
      | [val] => evalCore g (Function.update c x val) (.ok u)
      | xs => xs.flatMap fun val ↦ evalCore g (Function.update c x val) (.ok u)
    else
      (evalCore f c (.ok u)).flatMap fun val ↦ evalCore g (Function.update c x val) (.ok u)

/-- **Correctness of Single-Output Bind Specialization** (`main.tex:1108-1119`):
`evalBindOptimized` agrees identically with `evalCore (.bind f x g)` on all inputs, and strictly
reduces input clones from `clonesBindGeneral 1 = 2` to `clonesBindBounded 1 = 1` when
`sizeHint f = ⟨1, some 1⟩`. -/
public theorem evalBindOptimized_eq (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (c : Ctx) (v : ValResult) :
    evalBindOptimized f x g c v = evalCore (.bind f x g) c v := by
  cases v with
  | err => rfl
  | ok u =>
    simp only [evalBindOptimized, evalCore_bind]
    split_ifs with h
    · cases hf : evalCore f c (.ok u) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b bs => rfl
    · rfl

/-- Bounded-output bind strictly saves one input clone relative to general bind
(`main.tex:1105-1111`): `clonesBindBounded n < clonesBindGeneral n` (in particular `1 < 2` for
`n = 1`). -/
public theorem clonesBindBounded_lt_general (n : ℕ) :
    clonesBindBounded n < clonesBindGeneral n :=
  Nat.lt_succ_self n

/-- Example (`main.tex:1070-1076`): `(. + [0]), 1` on `[1, 2]` yields `⟨[1, 2, 0], 1⟩`, and the
right-hand branch `1` is input-independent (`∀ u₁ u₂, 1|^c_{u₁} = 1|^c_{u₂}`). -/
public theorem example_clone_concat :
    evalDenot emptyDefEnv (.comma (.cart .add .id (.arr (.int 0))) (.int 1)) emptyCtx
        (.ok (.arr [.int 1, .int 2])) =
      LazyStream.ofList [.ok (.arr [.int 1, .int 2, .int 0]), .ok (.int 1)] ∧
    ∀ c u₁ u₂, evalDenot emptyDefEnv (.int 1) c (.ok u₁) =
      evalDenot emptyDefEnv (.int 1) c (.ok u₂) := by
  refine ⟨?_, fun _ _ _ ↦ by simp⟩
  have h0 : collectArrayLazy (LazyStream.cons (.ok (.int 0)) LazyStream.nil) =
      LazyStream.singleton (.ok (.arr [.int 0])) := by
    simpa using collectArrayLazy_ofList_ok [.int 0]
  simp [h0, ← LazyStream.ofList_singleton]

/-! ### Section 4.5 Strictness and Cartesian Product Evaluation (`main.tex:1121-1165`) -/

/-- Naive bind expansion of Cartesian operators (`main.tex:1138-1141`):
`l ∘ r ≡ l as $x | r as $y | $x ∘ $y` whenever `$x ∉ r.freeVars` and `$y ≠ $x`. -/
public theorem cart_equiv_naive_bind (env : DefEnv) (hclosed : ClosedEnv env)
    (op : CartOp) (l r : Filter) (x y : VarName) (hx : x ∉ r.freeVars) (hxy : y ≠ x) :
    FilterEquiv env (.cart op l r)
      (.bind l x (.bind r y (.cart op (.var x) (.var y)))) := by
  intro c v
  cases v with
  | err => simp
  | ok u =>
    simp only [evalDenot_cart, evalDenot_bind, evalDenot_var, LazyStream.bind_singleton]
    refine LazyStream.bind_congr_fun fun a ↦ ?_
    rw [evalDenot_update_notMem hclosed r c x a (.ok u) hx]
    refine LazyStream.bind_congr_fun fun b ↦ ?_
    rw [Function.update_of_ne hxy.symm, Function.update_self, Function.update_self]

/-- jq's reversed-order Cartesian evaluation (`main.tex:636-637`, `1149-1153`):
`∑_{y ∈ r|^c_v} ∑_{x ∈ l|^c_v} ⟨x ∘ y⟩`. -/
public noncomputable def evalCartJq (env : DefEnv) (op : CartOp) (l r : Filter)
    (c : Ctx) (v : ValResult) : LazyStream ValResult :=
  match v with
  | .err => LazyStream.singleton .err
  | .ok u =>
    (evalDenot env r c (.ok u)).bind fun y ↦
      (evalDenot env l c (.ok u)).bind fun x ↦ LazyStream.singleton (op.eval x y)

/-- jq's reversed Cartesian order agrees with `evalDenot (.cart op l r)` whenever `l` and `r`
yield finite streams with at most one element on at least one side (`main.tex:638-639`). -/
public theorem evalCartJq_eq_of_le_one (env : DefEnv) (op : CartOp) (l r : Filter)
    (c : Ctx) (u : Val) (ls rs : List ValResult)
    (hl : evalDenot env l c (.ok u) = LazyStream.ofList ls)
    (hr : evalDenot env r c (.ok u) = LazyStream.ofList rs)
    (hle : ls.length ≤ 1 ∨ rs.length ≤ 1) :
    evalCartJq env op l r c (.ok u) = evalDenot env (.cart op l r) c (.ok u) := by
  simp only [evalCartJq, evalDenot_cart, hl, hr]
  have hflat_nil : ∀ xs : List ValResult, xs.flatMap (fun _ ↦ ([] : List ValResult)) = [] := by
    intro xs; induction xs <;> simp [*]
  rcases hle with hls | hrs
  · cases ls with
    | nil =>
      simp only [LazyStream.ofList_nil, LazyStream.bind_nil]
      have hnil : (fun _ : ValResult ↦ (LazyStream.nil : LazyStream ValResult)) =
          fun _ ↦ LazyStream.ofList ([] : List ValResult) :=
        funext fun _ ↦ LazyStream.ofList_nil.symm
      rw [hnil, ← LazyStream.ofList_flatMap, hflat_nil, LazyStream.ofList_nil]
    | cons a tail =>
      cases tail with
      | nil => simp
      | cons _ _ => simp at hls
  · cases rs with
    | nil =>
      simp only [LazyStream.ofList_nil, LazyStream.bind_nil]
      have hnil : (fun _ : ValResult ↦ (LazyStream.nil : LazyStream ValResult)) =
          fun _ ↦ LazyStream.ofList ([] : List ValResult) :=
        funext fun _ ↦ LazyStream.ofList_nil.symm
      rw [hnil, ← LazyStream.ofList_flatMap, hflat_nil, LazyStream.ofList_nil]
    | cons b tail =>
      cases tail with
      | nil => simp
      | cons _ _ => simp at hrs

/-- Order divergence between Färber's semantics and jq on multiple outputs (`main.tex:635-639`,
`1152-1153`): `(0, 2) + (1, 2)` yields `⟨1, 2, 3, 4⟩` under `evalDenot` vs. `⟨1, 3, 2, 4⟩` under
`evalCartJq`. -/
public theorem evalCartJq_ne_denot :
    let l : Filter := .comma (.int 0) (.int 2)
    let r : Filter := .comma (.int 1) (.int 2)
    evalDenot emptyDefEnv (.cart .add l r) emptyCtx (.ok (.int 0)) =
        LazyStream.ofList [.ok (.int 1), .ok (.int 2), .ok (.int 3), .ok (.int 4)] ∧
      evalCartJq emptyDefEnv .add l r emptyCtx (.ok (.int 0)) =
        LazyStream.ofList [.ok (.int 1), .ok (.int 3), .ok (.int 2), .ok (.int 4)] ∧
      evalDenot emptyDefEnv (.cart .add l r) emptyCtx (.ok (.int 0)) ≠
        evalCartJq emptyDefEnv .add l r emptyCtx (.ok (.int 0)) := by
  have h1 : evalDenot emptyDefEnv (.cart .add (.comma (.int 0) (.int 2)) (.comma (.int 1) (.int 2)))
      emptyCtx (.ok (.int 0)) =
      LazyStream.ofList [.ok (.int 1), .ok (.int 2), .ok (.int 3), .ok (.int 4)] := by
    simp [← LazyStream.ofList_singleton]
  have h2 : evalCartJq emptyDefEnv .add (.comma (.int 0) (.int 2)) (.comma (.int 1) (.int 2))
      emptyCtx (.ok (.int 0)) =
      LazyStream.ofList [.ok (.int 1), .ok (.int 3), .ok (.int 2), .ok (.int 4)] := by
    simp [evalCartJq, ← LazyStream.ofList_singleton]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have hget := congrArg (fun s ↦ s.get? 1) heq
  simp at hget

/-- `jaq`'s strict right-hand-side Cartesian evaluation (`main.tex:1153-1164`): strictly collects
all outputs of `r` before streaming `l`. If `r` finishes, it yields the exact same stream as
`evalDenot (.cart op l r)`; if `r` does not finish (diverges or is infinite), collection never
terminates (`LazyStream.div`). -/
public noncomputable def evalCartStrict (env : DefEnv) (op : CartOp) (l r : Filter)
    (c : Ctx) (v : ValResult) : LazyStream ValResult :=
  match v with
  | .err => LazyStream.singleton .err
  | .ok u =>
    let rs := evalDenot env r c (.ok u)
    @ite _ rs.finished (Classical.propDecidable _)
      ((evalDenot env l c (.ok u)).bind fun x ↦
        rs.bind fun y ↦ LazyStream.singleton (op.eval x y))
      LazyStream.div

/-- **Soundness of `jaq`'s Strict Cartesian Evaluation** (`main.tex:1153-1161`): whenever the
right-hand filter `r` finishes (produces a finite stream), `evalCartStrict` produces the exact
same output stream and order as the lazy denotational semantics `evalDenot (.cart op l r)` (even
when `l` is infinite). -/
public theorem evalCartStrict_eq_of_finished (env : DefEnv) (op : CartOp) (l r : Filter)
    (c : Ctx) (u : Val) (hfin : (evalDenot env r c (.ok u)).finished) :
    evalCartStrict env op l r c (.ok u) = evalDenot env (.cart op l r) c (.ok u) := by
  simp [evalCartStrict, hfin]

/-- **Strictness Trade-off on Infinite Right-Hand Side** (`main.tex:1161-1164`): on
`empty + fibFilter` (where `fibFilter` is the infinite Fibonacci stream from `main.tex:218`),
lazy denotational semantics returns `LazyStream.nil`, whereas `evalCartStrict` diverges
(`LazyStream.div`). -/
public theorem evalCartStrict_div_of_infinite :
    evalDenot stdEnv (.cart .add .empty fibFilter) emptyCtx (.ok (.int 0)) = LazyStream.nil ∧
      evalCartStrict stdEnv .add .empty fibFilter emptyCtx (.ok (.int 0)) = LazyStream.div ∧
      evalDenot stdEnv (.cart .add .empty fibFilter) emptyCtx (.ok (.int 0)) ≠
        evalCartStrict stdEnv .add .empty fibFilter emptyCtx (.ok (.int 0)) := by
  have h1 : evalDenot stdEnv (.cart .add .empty fibFilter) emptyCtx (.ok (.int 0)) =
      LazyStream.nil := by
    simp
  have h2 : evalCartStrict stdEnv .add .empty fibFilter emptyCtx (.ok (.int 0)) =
      LazyStream.div := by
    simp [evalCartStrict, example_fib_infinite]
  refine ⟨h1, h2, fun heq ↦ ?_⟩
  rw [h1, h2] at heq
  have hfin : (LazyStream.div : LazyStream ValResult).finished :=
    heq ▸ LazyStream.finished_nil
  exact LazyStream.finished_div hfin

end Papers.arxiv_2302_10576
