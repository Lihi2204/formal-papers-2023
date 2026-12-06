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
- `clonesPipe`, `clonesComma`, `clonesBindGeneral`, `clonesBindBounded`, `evalCoreClones`,
  `evalBindOptimized`: instrumented `Rc` clone-counting evaluator and single-output binding
  specialization (`main.tex:1019-1120`).
- `evalCartJq`, `evalCartStrict`: jq's reversed-order Cartesian evaluation and `jaq`'s strict
  right-hand-side Cartesian evaluation (`main.tex:635-639`, `1121-1165`).

## Main results

- `sizeHint_sound`, `sizeHint_comma_lower`, `evalCore_length_eq_one_of_sizeHint`: soundness of
  `Iterator::size_hint`, additivity on `f, g` (`main.tex:949-954`), and exact-1 output length.
- `evalCoreClones_fst`, `evalCoreClones_pipe`, `evalCoreClones_comma`,
  `evalCoreClones_bind_general`, `evalCoreClones_bind_single`, `evalCoreClones_opt_le`,
  `evalCoreClones_bind_opt_lt`, `evalBindOptimized_eq`, `clonesBindBounded_lt_general`:
  semantic soundness and strict `Rc` clone reduction of `jaq`'s single-output binding
  optimization (`main.tex:1051-1119`), plus `example_clone_concat` (`main.tex:1070-1076`).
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
pass one clone to `f` and move the original input directly into the sole invocation of `g`
(with no multi-output fallback, justified by `evalCore_length_eq_one_of_sizeHint`). -/
@[expose] public def evalBindOptimized (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (c : Ctx) (v : ValResult) : List ValResult :=
  match v with
  | .err => [.err]
  | .ok u =>
    if sizeHint f = ⟨1, some 1⟩ then
      match evalCore f c (.ok u) with
      | [val] => evalCore g (Function.update c x val) (.ok u)
      | _ => []
    else
      (evalCore f c (.ok u)).flatMap fun val ↦ evalCore g (Function.update c x val) (.ok u)

/-- **Correctness of Single-Output Bind Specialization** (`main.tex:1108-1119`):
`evalBindOptimized` agrees identically with `evalCore (.bind f x g)` on all inputs, relying
genuinely on `sizeHint_sound` (via `evalCore_length_eq_one_of_sizeHint`) to rule out non-singleton
outputs on the specialized fast path. -/
public theorem evalBindOptimized_eq (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (c : Ctx) (v : ValResult) :
    evalBindOptimized f x g c v = evalCore (.bind f x g) c v := by
  cases v with
  | err => rfl
  | ok u =>
    simp only [evalBindOptimized, evalCore_bind]
    split_ifs with h
    · have hlen := evalCore_length_eq_one_of_sizeHint h c u
      cases hf : evalCore f c (.ok u) with
      | nil => simp [hf] at hlen
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b bs => simp [hf] at hlen
    · rfl

/-- Bounded-output bind strictly saves one input clone relative to general bind
(`main.tex:1105-1111`): `clonesBindBounded n < clonesBindGeneral n` (in particular `1 < 2` for
`n = 1`). -/
public theorem clonesBindBounded_lt_general (n : ℕ) :
    clonesBindBounded n < clonesBindGeneral n :=
  Nat.lt_succ_self n

/-- Instrumented fold evaluator returning `(outputs, cloneCount)` (`main.tex:1019-1120`). -/
@[expose] public def evalFoldClones (kind : FoldKind) :
    List ValResult → ValResult → (ValResult → ValResult → List ValResult × ℕ) →
      List ValResult × ℕ
  | _, .err, _ => ([.err], 0)
  | [], .ok u, _ => ([.ok u], 0)
  | x :: xt, .ok u, step =>
    let stepRes := step (.ok u) x
    let restPairs := stepRes.1.map fun acc' ↦ evalFoldClones kind xt acc' step
    let rest := restPairs.flatMap Prod.fst
    let krest := (restPairs.map Prod.snd).sum
    match kind with
    | .reduce => (rest, stepRes.2 + krest)
    | .foreach => (.ok u :: rest, stepRes.2 + krest)

private theorem evalFoldList_cons_ok (kind : FoldKind) (x : ValResult) (xt : List ValResult)
    (u : Val) (step : ValResult → ValResult → List ValResult) :
    evalFoldList kind (x :: xt) (.ok u) step =
      let rest := (step (.ok u) x).flatMap fun acc' ↦ evalFoldList kind xt acc' step
      match kind with
      | .reduce => rest
      | .foreach => .ok u :: rest := rfl

private theorem evalFoldClones_fst (kind : FoldKind) (xs : List ValResult) (acc : ValResult)
    (step : ValResult → ValResult → List ValResult × ℕ) :
    (evalFoldClones kind xs acc step).1 = evalFoldList kind xs acc (fun a x ↦ (step a x).1) := by
  induction xs generalizing acc with
  | nil => cases acc <;> rfl
  | cons x xt ih =>
    cases acc with
    | err => rfl
    | ok u =>
      rw [evalFoldList_cons_ok]
      dsimp only [evalFoldClones]
      have hflat : ((step (.ok u) x).1.map fun acc' ↦ evalFoldClones kind xt acc' step).flatMap
            Prod.fst =
          (step (.ok u) x).1.flatMap fun acc' ↦
            evalFoldList kind xt acc' (fun a y ↦ (step a y).1) := by
        rw [List.flatMap_map]
        congr 1
        funext acc'
        exact ih acc'
      cases kind <;> simp [hflat]

private theorem sum_map_le_sum_map {α : Type*} (l : List α) {f g : α → ℕ}
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    omega

private theorem evalFoldClones_snd_mono (kind : FoldKind) (xs : List ValResult) (acc : ValResult)
    {s₁ s₂ : ValResult → ValResult → List ValResult × ℕ}
    (hfst : ∀ a b, (s₁ a b).1 = (s₂ a b).1) (hsnd : ∀ a b, (s₁ a b).2 ≤ (s₂ a b).2) :
    (evalFoldClones kind xs acc s₁).2 ≤ (evalFoldClones kind xs acc s₂).2 := by
  induction xs generalizing acc with
  | nil => cases acc <;> simp [evalFoldClones]
  | cons x xt ih =>
    cases acc with
    | err => simp [evalFoldClones]
    | ok u =>
      simp only [evalFoldClones]
      have h1 := hsnd (.ok u) x
      have h2 : ((s₁ (.ok u) x).1.map fun acc' ↦ (evalFoldClones kind xt acc' s₁).2).sum ≤
          ((s₂ (.ok u) x).1.map fun acc' ↦ (evalFoldClones kind xt acc' s₂).2).sum := by
        rw [hfst (.ok u) x]
        exact sum_map_le_sum_map _ fun acc' _ ↦ ih acc'
      cases kind <;> simp only [List.map_map, Function.comp_def] <;> omega

mutual
/-- Instrumented `Rc`-cloning evaluator for `CoreFilter` (`main.tex:1019-1120`), returning
`(outputs, cloneCount)`. When `optBind = true`, bindings with `sizeHint f = ⟨1, some 1⟩` move the
original input directly into `g` (`clonesBindBounded 1 = 1` clone) instead of cloning for every
output (`clonesBindGeneral 1 = 2` clones). -/
@[expose] public def evalCoreClones (optBind : Bool) :
    CoreFilter → Ctx → ValResult → List ValResult × ℕ
  | _, _, .err => ([.err], 0)
  | .empty, _, .ok _ => ([], 0)
  | .int n, _, .ok _ => ([.ok (.int n)], 0)
  | .var x, c, .ok _ => ([c x], 0)
  | .id, _, .ok u => ([.ok u], 0)
  | .iter, _, .ok (.arr vs) => (vs.map ValResult.ok, 0)
  | .iter, _, .ok (.bool _) => ([.err], 0)
  | .iter, _, .ok (.int _) => ([.err], 0)
  | .index f, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    (resF.1.map fun i ↦ indexVal (.ok u) i, 1 + resF.2)
  | .arr f, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    (collectArrayList resF.1, resF.2)
  | .tryOpt f, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    (resF.1.flatMap fun x ↦ match x with | .err => [] | .ok w => [.ok w], resF.2)
  | .pipe f g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resGs := resF.1.map fun x ↦ evalCoreClones optBind g c x
    (resGs.flatMap Prod.fst, clonesPipe + resF.2 + (resGs.map Prod.snd).sum)
  | .comma f g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resG := evalCoreClones optBind g c (.ok u)
    (resF.1 ++ resG.1, clonesComma + resF.2 + resG.2)
  | .update μ σ, c, .ok u =>
    evalCoreUpdateClones optBind μ (evalCoreClones optBind σ c) c (.ok u)
  | .or f g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resGs := resF.1.map fun x ↦
      match x with
      | .err => ([.err], 0)
      | .ok w =>
        if w = .bool true then ([.ok (.bool true)], 0)
        else evalCoreClones optBind g c (.ok u)
    (resGs.flatMap Prod.fst, 1 + resF.2 + (resGs.map Prod.snd).sum)
  | .and f g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resGs := resF.1.map fun x ↦
      match x with
      | .err => ([.err], 0)
      | .ok w =>
        if w = .bool false then ([.ok (.bool false)], 0)
        else evalCoreClones optBind g c (.ok u)
    (resGs.flatMap Prod.fst, 1 + resF.2 + (resGs.map Prod.snd).sum)
  | .cart op f g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resG := evalCoreClones optBind g c (.ok u)
    (resF.1.flatMap fun x ↦ resG.1.map fun y ↦ op.eval x y, 1 + resF.2 + resG.2)
  | .ite cond t e, c, .ok u =>
    let resC := evalCoreClones optBind cond c (.ok u)
    let resBs := resC.1.map fun x ↦
      match x with
      | .err => ([.err], 0)
      | .ok w =>
        if w = .bool true then evalCoreClones optBind t c (.ok u)
        else evalCoreClones optBind e c (.ok u)
    (resBs.flatMap Prod.fst, 1 + resC.2 + (resBs.map Prod.snd).sum)
  | .bind f x g, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    if optBind = true ∧ sizeHint f = ⟨1, some 1⟩ then
      match resF.1 with
      | [val] =>
        let resG := evalCoreClones optBind g (Function.update c x val) (.ok u)
        (resG.1, clonesBindBounded 1 + resF.2 + resG.2)
      | _ => ([], clonesBindBounded 1 + resF.2)
    else
      let resGs := resF.1.map fun val ↦ evalCoreClones optBind g (Function.update c x val) (.ok u)
      (resGs.flatMap Prod.fst, clonesBindGeneral resF.1.length + resF.2 + (resGs.map Prod.snd).sum)
  | .fold kind xs x init body, c, .ok u =>
    let resXs := evalCoreClones optBind xs c (.ok u)
    let resInit := evalCoreClones optBind init c (.ok u)
    let resBs := resInit.1.map fun i ↦
      evalFoldClones kind resXs.1 i fun acc val ↦
        evalCoreClones optBind body (Function.update c x val) acc
    (resBs.flatMap Prod.fst, 1 + resXs.2 + resInit.2 + (resBs.map Prod.snd).sum)

/-- Instrumented `Rc`-cloning update evaluator corresponding to `evalCoreUpdate`. -/
@[expose] public def evalCoreUpdateClones (optBind : Bool) :
    CoreFilter → (ValResult → List ValResult × ℕ) → Ctx → ValResult → List ValResult × ℕ
  | _, _, _, .err => ([.err], 0)
  | .empty, _, _, .ok u => ([.ok u], 0)
  | .id, upd, _, .ok u => upd (.ok u)
  | .pipe f g, upd, c, .ok u =>
    evalCoreUpdateClones optBind f (evalCoreUpdateClones optBind g upd c) c (.ok u)
  | .comma f g, upd, c, .ok u =>
    let resF := evalCoreUpdateClones optBind f upd c (.ok u)
    let resGs := resF.1.map (evalCoreUpdateClones optBind g upd c)
    (resGs.flatMap Prod.fst, resF.2 + (resGs.map Prod.snd).sum)
  | .bind f x g, upd, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resFold := evalFoldClones .reduce resF.1 (.ok u) fun acc val ↦
      evalCoreUpdateClones optBind g upd (Function.update c x val) acc
    (resFold.1, 1 + resF.2 + resFold.2)
  | .ite cond t e, upd, c, .ok u =>
    let resC := evalCoreClones optBind cond c (.ok u)
    let resFold := evalFoldClones .reduce resC.1 (.ok u) fun acc b ↦
      match b with
      | .err => ([.err], 0)
      | .ok w =>
        if w = .bool true then evalCoreUpdateClones optBind t upd c acc
        else evalCoreUpdateClones optBind e upd c acc
    (resFold.1, 1 + resC.2 + resFold.2)
  | .index f, upd, c, .ok u =>
    let resF := evalCoreClones optBind f c (.ok u)
    let resFold := evalFoldClones .reduce resF.1 (.ok u) fun acc idx ↦
      match acc, idx with
      | .ok (.arr vs), .ok (.int i) =>
        if h : 0 ≤ i ∧ i.toNat < vs.length then
          (collectArrayList (((vs.take i.toNat).map ValResult.ok) ++
            (upd (.ok vs[i.toNat])).1 ++ ((vs.drop (i.toNat + 1)).map ValResult.ok)),
            (upd (.ok vs[i.toNat])).2)
        else ([.err], 0)
      | _, _ => ([.err], 0)
    (resFold.1, 1 + resF.2 + resFold.2)
  | .iter, upd, _, .ok (.arr vs) =>
    let resUpds := (vs.map ValResult.ok).map upd
    (collectArrayList (resUpds.flatMap Prod.fst), (resUpds.map Prod.snd).sum)
  | .iter, _, _, .ok (.bool _) => ([.err], 0)
  | .iter, _, _, .ok (.int _) => ([.err], 0)
  | .int _, _, _, .ok _ => ([.err], 0)
  | .var _, _, _, .ok _ => ([.err], 0)
  | .arr _, _, _, .ok _ => ([.err], 0)
  | .tryOpt _, _, _, .ok _ => ([.err], 0)
  | .update _ _, _, _, .ok _ => ([.err], 0)
  | .or _ _, _, _, .ok _ => ([.err], 0)
  | .and _ _, _, _, .ok _ => ([.err], 0)
  | .cart _ _ _, _, _, .ok _ => ([.err], 0)
  | .fold _ _ _ _ _, _, _, .ok _ => ([.err], 0)
end

private theorem evalCore_index_eq (f : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.index f) c (.ok u) = (evalCore f c (.ok u)).map fun i ↦ indexVal (.ok u) i := rfl

private theorem evalCore_arr_eq (f : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.arr f) c (.ok u) = collectArrayList (evalCore f c (.ok u)) := rfl

private theorem evalCore_tryOpt_eq (f : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.tryOpt f) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun x ↦ match x with | .err => [] | .ok w => [.ok w] := rfl

private theorem evalCore_pipe_eq (f g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.pipe f g) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun x ↦ evalCore g c x := rfl

private theorem evalCore_or_eq (f g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.or f g) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun x ↦
        iteList x (.bool true) [.ok (.bool true)] (evalCore g c (.ok u)) := rfl

private theorem evalCore_and_eq (f g : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.and f g) c (.ok u) =
      (evalCore f c (.ok u)).flatMap fun x ↦
        iteList x (.bool false) [.ok (.bool false)] (evalCore g c (.ok u)) := rfl

private theorem evalCore_ite_eq (cond t e : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.ite cond t e) c (.ok u) =
      (evalCore cond c (.ok u)).flatMap fun x ↦
        iteList x (.bool true) (evalCore t c (.ok u)) (evalCore e c (.ok u)) := rfl

private theorem evalCore_fold_eq (kind : FoldKind) (xs : CoreFilter) (x : VarName)
    (init body : CoreFilter) (c : Ctx) (u : Val) :
    evalCore (.fold kind xs x init body) c (.ok u) =
      (evalCore init c (.ok u)).flatMap fun i ↦
        evalFoldList kind (evalCore xs c (.ok u)) i fun acc val ↦
          evalCore body (Function.update c x val) acc := rfl

private theorem evalCoreUpdate_pipe_eq (f g : CoreFilter) (upd : ValResult → List ValResult)
    (c : Ctx) (u : Val) :
    evalCoreUpdate (.pipe f g) upd c (.ok u) =
      evalCoreUpdate f (evalCoreUpdate g upd c) c (.ok u) := rfl

private theorem evalCoreUpdate_comma_eq (f g : CoreFilter) (upd : ValResult → List ValResult)
    (c : Ctx) (u : Val) :
    evalCoreUpdate (.comma f g) upd c (.ok u) =
      (evalCoreUpdate f upd c (.ok u)).flatMap (evalCoreUpdate g upd c) := rfl

private theorem evalCoreUpdate_bind_eq (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (upd : ValResult → List ValResult) (c : Ctx) (u : Val) :
    evalCoreUpdate (.bind f x g) upd c (.ok u) =
      evalFoldList .reduce (evalCore f c (.ok u)) (.ok u) fun acc val ↦
        evalCoreUpdate g upd (Function.update c x val) acc := rfl

private theorem evalCoreUpdate_ite_eq (cond t e : CoreFilter) (upd : ValResult → List ValResult)
    (c : Ctx) (u : Val) :
    evalCoreUpdate (.ite cond t e) upd c (.ok u) =
      evalFoldList .reduce (evalCore cond c (.ok u)) (.ok u) fun acc b ↦
        iteList b (.bool true) (evalCoreUpdate t upd c acc) (evalCoreUpdate e upd c acc) := rfl

private theorem evalCoreUpdate_index_eq (f : CoreFilter) (upd : ValResult → List ValResult)
    (c : Ctx) (u : Val) :
    evalCoreUpdate (.index f) upd c (.ok u) =
      evalFoldList .reduce (evalCore f c (.ok u)) (.ok u) fun acc idx ↦
        updateIndexList upd acc idx := rfl

private theorem updateIndexList_arr_int_eq (upd : ValResult → List ValResult) (vs : List Val)
    (i : ℤ) :
    updateIndexList upd (.ok (.arr vs)) (.ok (.int i)) =
      if h : 0 ≤ i ∧ i.toNat < vs.length then
        collectArrayList (((vs.take i.toNat).map ValResult.ok) ++
          upd (.ok vs[i.toNat]) ++ ((vs.drop (i.toNat + 1)).map ValResult.ok))
      else [.err] := rfl

private theorem evalCoreClones_and_update_fst (optBind : Bool) :
    ∀ (cf : CoreFilter) (c : Ctx) (v : ValResult),
      (evalCoreClones optBind cf c v).1 = evalCore cf c v ∧
      ∀ (upd : ValResult → List ValResult × ℕ),
        (evalCoreUpdateClones optBind cf upd c v).1 =
          evalCoreUpdate cf (fun x ↦ (upd x).1) c v
  | cf, c, .err => by
    refine ⟨by cases cf <;> rfl, fun _ ↦ by cases cf <;> rfl⟩
  | .empty, _, .ok _ => ⟨rfl, fun _ ↦ rfl⟩
  | .int _, _, .ok _ => ⟨rfl, fun _ ↦ rfl⟩
  | .var _, _, .ok _ => ⟨rfl, fun _ ↦ rfl⟩
  | .id, _, .ok _ => ⟨rfl, fun _ ↦ rfl⟩
  | .iter, _, .ok (.arr vs) => ⟨rfl, fun upd ↦ by
      dsimp only [evalCoreUpdateClones]
      rw [evalCoreUpdate_iter_arr, List.flatMap_map]⟩
  | .iter, _, .ok (.bool _) => ⟨rfl, fun _ ↦ rfl⟩
  | .iter, _, .ok (.int _) => ⟨rfl, fun _ ↦ rfl⟩
  | .index f, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    refine ⟨by dsimp only [evalCoreClones]; rw [evalCore_index_eq, ihf], fun upd ↦ ?_⟩
    dsimp only [evalCoreUpdateClones]
    rw [evalCoreUpdate_index_eq, evalFoldClones_fst, ihf]
    congr 1
    funext acc idx
    cases acc with
    | err => rfl
    | ok v =>
      cases v with
      | bool _ | int _ => rfl
      | arr vs =>
        cases idx with
        | err => rfl
        | ok w =>
          cases w with
          | bool _ | arr _ => rfl
          | int i =>
            rw [updateIndexList_arr_int_eq]
            dsimp only
            split_ifs <;> rfl
  | .arr f, c, .ok u =>
    ⟨by dsimp only [evalCoreClones]
        rw [evalCore_arr_eq, (evalCoreClones_and_update_fst optBind f c (.ok u)).1],
     fun _ ↦ rfl⟩
  | .tryOpt f, c, .ok u => by
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp only [evalCoreClones]
    rw [evalCore_tryOpt_eq, (evalCoreClones_and_update_fst optBind f c (.ok u)).1]
  | .pipe f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    have hfst : (evalCoreClones optBind (.pipe f g) c (.ok u)).1 =
        evalCore (.pipe f g) c (.ok u) := by
      dsimp only [evalCoreClones]
      rw [evalCore_pipe_eq, ihf, List.flatMap_map]
      congr 1
      funext x
      exact (evalCoreClones_and_update_fst optBind g c x).1
    refine ⟨hfst, fun upd ↦ ?_⟩
    dsimp only [evalCoreUpdateClones]
    rw [evalCoreUpdate_pipe_eq, (evalCoreClones_and_update_fst optBind f c (.ok u)).2]
    congr 1
    funext x
    exact (evalCoreClones_and_update_fst optBind g c x).2 upd
  | .comma f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_fst optBind g c (.ok u)).1
    refine ⟨by dsimp only [evalCoreClones]; rw [evalCore_comma, ihf, ihg], fun upd ↦ ?_⟩
    dsimp only [evalCoreUpdateClones]
    rw [evalCoreUpdate_comma_eq, List.flatMap_map,
      (evalCoreClones_and_update_fst optBind f c (.ok u)).2 upd]
    congr 1
    funext x
    exact (evalCoreClones_and_update_fst optBind g c x).2 upd
  | .update μ σ, c, .ok u => by
    have hμ := (evalCoreClones_and_update_fst optBind μ c (.ok u)).2 (evalCoreClones optBind σ c)
    have hσ : (fun x ↦ (evalCoreClones optBind σ c x).1) = evalCore σ c :=
      funext fun x ↦ (evalCoreClones_and_update_fst optBind σ c x).1
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp only [evalCoreClones]
    rw [evalCore_update, hμ, hσ]
  | .or f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_fst optBind g c (.ok u)).1
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp only [evalCoreClones]
    rw [evalCore_or_eq, ihf, List.flatMap_map]
    congr 1
    funext x
    cases x with
    | err => rfl
    | ok w =>
      simp only [iteList_ok]
      split_ifs <;> simp [ihg]
  | .and f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_fst optBind g c (.ok u)).1
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp only [evalCoreClones]
    rw [evalCore_and_eq, ihf, List.flatMap_map]
    congr 1
    funext x
    cases x with
    | err => rfl
    | ok w =>
      simp only [iteList_ok]
      split_ifs <;> simp [ihg]
  | .cart op f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_fst optBind g c (.ok u)).1
    exact ⟨by dsimp only [evalCoreClones]; rw [evalCore_cart, ihf, ihg], fun _ ↦ rfl⟩
  | .ite cond t e, c, .ok u => by
    have ihc := (evalCoreClones_and_update_fst optBind cond c (.ok u)).1
    have iht := (evalCoreClones_and_update_fst optBind t c (.ok u)).1
    have ihe := (evalCoreClones_and_update_fst optBind e c (.ok u)).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · dsimp only [evalCoreClones]
      rw [evalCore_ite_eq, ihc, List.flatMap_map]
      congr 1
      funext x
      cases x with
      | err => rfl
      | ok w =>
        simp only [iteList_ok]
        split_ifs <;> simp [iht, ihe]
    · dsimp only [evalCoreUpdateClones]
      rw [evalCoreUpdate_ite_eq, evalFoldClones_fst, ihc]
      congr 1
      funext acc b
      cases b with
      | err => rfl
      | ok w =>
        simp only [iteList_ok]
        split_ifs
        · exact (evalCoreClones_and_update_fst optBind t c acc).2 upd
        · exact (evalCoreClones_and_update_fst optBind e c acc).2 upd
  | .bind f x g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_fst optBind f c (.ok u)).1
    refine ⟨?_, fun upd ↦ ?_⟩
    · simp only [evalCoreClones, evalCore_bind]
      split_ifs with h
      · have hlen := evalCore_length_eq_one_of_sizeHint h.2 c u
        rw [← ihf] at hlen
        cases hres : (evalCoreClones optBind f c (.ok u)).1 with
        | nil => simp [hres] at hlen
        | cons a rest =>
          cases rest with
          | nil =>
            simp only [ihf] at hres
            simp [hres, (evalCoreClones_and_update_fst optBind g (Function.update c x a) (.ok u)).1]
          | cons b bs => simp [hres] at hlen
      · simp only [ihf, List.flatMap_map]
        congr 1
        funext val
        exact (evalCoreClones_and_update_fst optBind g (Function.update c x val) (.ok u)).1
    · dsimp only [evalCoreUpdateClones]
      rw [evalCoreUpdate_bind_eq, evalFoldClones_fst, ihf]
      congr 1
      funext acc val
      exact (evalCoreClones_and_update_fst optBind g (Function.update c x val) acc).2 upd
  | .fold kind xs x init body, c, .ok u => by
    have ihxs := (evalCoreClones_and_update_fst optBind xs c (.ok u)).1
    have ihinit := (evalCoreClones_and_update_fst optBind init c (.ok u)).1
    refine ⟨?_, fun _ ↦ rfl⟩
    dsimp only [evalCoreClones]
    rw [evalCore_fold_eq, ihxs, ihinit, List.flatMap_map]
    congr 1
    funext i
    rw [evalFoldClones_fst]
    congr 1
    funext acc val
    exact (evalCoreClones_and_update_fst optBind body (Function.update c x val) acc).1

/-- **Soundness of Instrumented `Rc`-Cloning Semantics** (`main.tex:1019-1120`): for both the
general (`optBind = false`) and single-output optimized (`optBind = true`) evaluators,
`evalCoreClones` produces the exact same output stream as `evalCore`. -/
public theorem evalCoreClones_fst (optBind : Bool) (cf : CoreFilter) (c : Ctx) (v : ValResult) :
    (evalCoreClones optBind cf c v).1 = evalCore cf c v :=
  (evalCoreClones_and_update_fst optBind cf c v).1

/-- Exact `Rc` clone decomposition for composition `f | g` (`main.tex:1051-1056`): `0` clones
(`clonesPipe = 0`) at the combinator, plus clones inside `f` and each invocation of `g`. -/
public theorem evalCoreClones_pipe (optBind : Bool) (f g : CoreFilter) (c : Ctx) (u : Val) :
    (evalCoreClones optBind (.pipe f g) c (.ok u)).2 =
      clonesPipe + (evalCoreClones optBind f c (.ok u)).2 +
        ((evalCore f c (.ok u)).map fun x ↦ (evalCoreClones optBind g c x).2).sum := by
  dsimp only [evalCoreClones]
  rw [← evalCoreClones_fst optBind f c (.ok u), List.map_map]
  rfl

/-- Exact `Rc` clone decomposition for concatenation `f, g` (`main.tex:1058-1065`): `1` clone
(`clonesComma = 1`) at the combinator, plus clones inside `f` and `g`. -/
public theorem evalCoreClones_comma (optBind : Bool) (f g : CoreFilter) (c : Ctx) (u : Val) :
    (evalCoreClones optBind (.comma f g) c (.ok u)).2 =
      clonesComma + (evalCoreClones optBind f c (.ok u)).2 +
        (evalCoreClones optBind g c (.ok u)).2 := rfl

/-- Exact `Rc` clone decomposition for general binding `f as $x | g` (`main.tex:1100-1105`):
when `f` produces `n = (evalCore f c (.ok u)).length` outputs, the general evaluator performs
`clonesBindGeneral n = n + 1` input clones at the bind combinator. -/
public theorem evalCoreClones_bind_general (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (c : Ctx) (u : Val) :
    (evalCoreClones false (.bind f x g) c (.ok u)).2 =
      clonesBindGeneral (evalCore f c (.ok u)).length + (evalCoreClones false f c (.ok u)).2 +
        ((evalCore f c (.ok u)).map fun val ↦
          (evalCoreClones false g (Function.update c x val) (.ok u)).2).sum := by
  dsimp only [evalCoreClones]
  rw [← evalCoreClones_fst false f c (.ok u), List.map_map]
  rfl

/-- Exact `Rc` clone decomposition for single-output optimized binding (`main.tex:1108-1119`):
when `sizeHint f = ⟨1, some 1⟩`, `evalCore f c (.ok u) = [val]` and the bind combinator performs
only `clonesBindBounded 1 = 1` input clone. -/
public theorem evalCoreClones_bind_single (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (hf : sizeHint f = ⟨1, some 1⟩) (c : Ctx) (u : Val) :
    ∃ val, evalCore f c (.ok u) = [val] ∧
      (evalCoreClones true (.bind f x g) c (.ok u)).2 =
        clonesBindBounded 1 + (evalCoreClones true f c (.ok u)).2 +
          (evalCoreClones true g (Function.update c x val) (.ok u)).2 := by
  have hlen := evalCore_length_eq_one_of_sizeHint hf c u
  rw [← evalCoreClones_fst true f c (.ok u)] at hlen
  cases hres : (evalCoreClones true f c (.ok u)).1 with
  | nil => simp [hres] at hlen
  | cons val rest =>
    cases rest with
    | nil =>
      refine ⟨val, ?_, ?_⟩
      · simpa [evalCoreClones_fst true f c (.ok u)] using hres
      · simp [evalCoreClones, hf, hres]
    | cons _ _ => simp [hres] at hlen

private theorem evalCoreClones_and_update_opt_le :
    ∀ (cf : CoreFilter) (c : Ctx) (v : ValResult),
      (evalCoreClones true cf c v).2 ≤ (evalCoreClones false cf c v).2 ∧
      ∀ (u₁ u₂ : ValResult → List ValResult × ℕ),
        (∀ x, (u₁ x).1 = (u₂ x).1) →
        (∀ x, (u₁ x).2 ≤ (u₂ x).2) →
        (evalCoreUpdateClones true cf u₁ c v).2 ≤ (evalCoreUpdateClones false cf u₂ c v).2
  | cf, c, .err => by
    refine ⟨by cases cf <;> simp [evalCoreClones], fun _ _ _ _ ↦ by
      cases cf <;> simp [evalCoreUpdateClones]⟩
  | .empty, _, .ok _ => ⟨le_refl 0, fun _ _ _ _ ↦ le_refl 0⟩
  | .int _, _, .ok _ => ⟨le_refl 0, fun _ _ _ _ ↦ le_refl 0⟩
  | .var _, _, .ok _ => ⟨le_refl 0, fun _ _ _ _ ↦ le_refl 0⟩
  | .id, _, .ok u => ⟨le_refl 0, fun _ _ _ h2 ↦ h2 (.ok u)⟩
  | .iter, _, .ok (.arr vs) => ⟨le_refl 0, fun u₁ u₂ _ h2 ↦ by
      simp only [evalCoreUpdateClones, List.map_map, Function.comp_def]
      exact sum_map_le_sum_map _ fun y _ ↦ h2 (.ok y)⟩
  | .iter, _, .ok (.bool _) => ⟨le_refl 0, fun _ _ _ _ ↦ le_refl 0⟩
  | .iter, _, .ok (.int _) => ⟨le_refl 0, fun _ _ _ _ ↦ le_refl 0⟩
  | .index f, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    refine ⟨by simp [evalCoreClones]; omega, fun u₁ u₂ h1 h2 ↦ ?_⟩
    simp only [evalCoreUpdateClones]
    have hxs : (evalCoreClones true f c (.ok u)).1 = (evalCoreClones false f c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    rw [hxs]
    have hfold := evalFoldClones_snd_mono .reduce (evalCoreClones false f c (.ok u)).1 (.ok u)
      (s₁ := fun acc idx ↦ match acc, idx with
        | .ok (.arr vs), .ok (.int i) =>
          if h : 0 ≤ i ∧ i.toNat < vs.length then
            (collectArrayList (((vs.take i.toNat).map ValResult.ok) ++
              (u₁ (.ok vs[i.toNat])).1 ++ ((vs.drop (i.toNat + 1)).map ValResult.ok)),
              (u₁ (.ok vs[i.toNat])).2)
          else ([.err], 0)
        | _, _ => ([.err], 0))
      (s₂ := fun acc idx ↦ match acc, idx with
        | .ok (.arr vs), .ok (.int i) =>
          if h : 0 ≤ i ∧ i.toNat < vs.length then
            (collectArrayList (((vs.take i.toNat).map ValResult.ok) ++
              (u₂ (.ok vs[i.toNat])).1 ++ ((vs.drop (i.toNat + 1)).map ValResult.ok)),
              (u₂ (.ok vs[i.toNat])).2)
          else ([.err], 0)
        | _, _ => ([.err], 0))
      (fun acc idx ↦ by
        cases acc with
        | err => rfl
        | ok v => cases v with
          | bool _ | int _ => rfl
          | arr vs => cases idx with
            | err => rfl
            | ok w => cases w with
              | bool _ | arr _ => rfl
              | int i => dsimp only; split_ifs <;> simp [h1])
      (fun acc idx ↦ by
        cases acc with
        | err => exact le_refl 0
        | ok v => cases v with
          | bool _ | int _ => exact le_refl 0
          | arr vs => cases idx with
            | err => exact le_refl 0
            | ok w => cases w with
              | bool _ | arr _ => exact le_refl 0
              | int i => dsimp only; split_ifs with h <;> [exact h2 _; exact le_refl 0])
    exact Nat.add_le_add (Nat.add_le_add_left ihf 1) hfold
  | .arr f, c, .ok u =>
    ⟨(evalCoreClones_and_update_opt_le f c (.ok u)).1, fun _ _ _ _ ↦ le_refl 0⟩
  | .tryOpt f, c, .ok u =>
    ⟨(evalCoreClones_and_update_opt_le f c (.ok u)).1, fun _ _ _ _ ↦ le_refl 0⟩
  | .pipe f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    have hxs : (evalCoreClones true f c (.ok u)).1 = (evalCoreClones false f c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun u₁ u₂ h1 h2 ↦ ?_⟩
    · simp only [evalCoreClones, hxs, List.map_map, Function.comp_def]
      have hsum : ((evalCoreClones false f c (.ok u)).1.map
            (fun x ↦ (evalCoreClones true g c x).2)).sum ≤
          ((evalCoreClones false f c (.ok u)).1.map
            (fun x ↦ (evalCoreClones false g c x).2)).sum :=
        sum_map_le_sum_map _ fun x _ ↦ (evalCoreClones_and_update_opt_le g c x).1
      omega
    · simp only [evalCoreUpdateClones]
      exact (evalCoreClones_and_update_opt_le f c (.ok u)).2
        (evalCoreUpdateClones true g u₁ c) (evalCoreUpdateClones false g u₂ c)
        (fun x ↦ by simp [(evalCoreClones_and_update_fst true g c x).2,
          (evalCoreClones_and_update_fst false g c x).2, funext h1])
        (fun x ↦ (evalCoreClones_and_update_opt_le g c x).2 u₁ u₂ h1 h2)
  | .comma f g, c, .ok u => by
    have ihf := evalCoreClones_and_update_opt_le f c (.ok u)
    have ihg := evalCoreClones_and_update_opt_le g c (.ok u)
    refine ⟨by simp [evalCoreClones]; omega, fun u₁ u₂ h1 h2 ↦ ?_⟩
    simp only [evalCoreUpdateClones, List.map_map, Function.comp_def]
    have hxs : (evalCoreUpdateClones true f u₁ c (.ok u)).1 =
        (evalCoreUpdateClones false f u₂ c (.ok u)).1 := by
      rw [(evalCoreClones_and_update_fst true f c (.ok u)).2,
        (evalCoreClones_and_update_fst false f c (.ok u)).2, funext h1]
    have hf := ihf.2 u₁ u₂ h1 h2
    have hsum : ((evalCoreUpdateClones true f u₁ c (.ok u)).1.map
          (fun x ↦ (evalCoreUpdateClones true g u₁ c x).2)).sum ≤
        ((evalCoreUpdateClones false f u₂ c (.ok u)).1.map
          (fun x ↦ (evalCoreUpdateClones false g u₂ c x).2)).sum := by
      rw [hxs]
      exact sum_map_le_sum_map _ fun x _ ↦
        (evalCoreClones_and_update_opt_le g c x).2 u₁ u₂ h1 h2
    omega
  | .update μ σ, c, .ok u => by
    have hμ := (evalCoreClones_and_update_opt_le μ c (.ok u)).2
      (evalCoreClones true σ c) (evalCoreClones false σ c)
      (fun x ↦ by rw [evalCoreClones_fst, evalCoreClones_fst])
      (fun x ↦ (evalCoreClones_and_update_opt_le σ c x).1)
    exact ⟨hμ, fun _ _ _ _ ↦ le_refl 0⟩
  | .or f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_opt_le g c (.ok u)).1
    have hxs : (evalCoreClones true f c (.ok u)).1 = (evalCoreClones false f c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun _ _ _ _ ↦ le_refl 0⟩
    simp only [evalCoreClones, hxs, List.map_map, Function.comp_def]
    have hsum := sum_map_le_sum_map (evalCoreClones false f c (.ok u)).1
      (f := fun x : ValResult ↦ (match x with
        | .err => ([ValResult.err], 0)
        | .ok w => if w = Val.bool true then ([ValResult.ok (.bool true)], 0)
          else evalCoreClones true g c (.ok u)).2)
      (g := fun x : ValResult ↦ (match x with
        | .err => ([ValResult.err], 0)
        | .ok w => if w = Val.bool true then ([ValResult.ok (.bool true)], 0)
          else evalCoreClones false g c (.ok u)).2)
      fun x _ ↦ by
        cases x with
        | err => exact le_refl 0
        | ok w => dsimp only; split_ifs <;> [exact le_refl 0; exact ihg]
    omega
  | .and f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_opt_le g c (.ok u)).1
    have hxs : (evalCoreClones true f c (.ok u)).1 = (evalCoreClones false f c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun _ _ _ _ ↦ le_refl 0⟩
    simp only [evalCoreClones, hxs, List.map_map, Function.comp_def]
    have hsum := sum_map_le_sum_map (evalCoreClones false f c (.ok u)).1
      (f := fun x : ValResult ↦ (match x with
        | .err => ([ValResult.err], 0)
        | .ok w => if w = Val.bool false then ([ValResult.ok (.bool false)], 0)
          else evalCoreClones true g c (.ok u)).2)
      (g := fun x : ValResult ↦ (match x with
        | .err => ([ValResult.err], 0)
        | .ok w => if w = Val.bool false then ([ValResult.ok (.bool false)], 0)
          else evalCoreClones false g c (.ok u)).2)
      fun x _ ↦ by
        cases x with
        | err => exact le_refl 0
        | ok w => dsimp only; split_ifs <;> [exact le_refl 0; exact ihg]
    omega
  | .cart _ f g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    have ihg := (evalCoreClones_and_update_opt_le g c (.ok u)).1
    exact ⟨by simp [evalCoreClones]; omega, fun _ _ _ _ ↦ le_refl 0⟩
  | .ite cond t e, c, .ok u => by
    have ihc := (evalCoreClones_and_update_opt_le cond c (.ok u)).1
    have iht := (evalCoreClones_and_update_opt_le t c (.ok u)).1
    have ihe := (evalCoreClones_and_update_opt_le e c (.ok u)).1
    have hxs : (evalCoreClones true cond c (.ok u)).1 =
        (evalCoreClones false cond c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun u₁ u₂ h1 h2 ↦ ?_⟩
    · simp only [evalCoreClones, hxs, List.map_map, Function.comp_def]
      have hsum := sum_map_le_sum_map (evalCoreClones false cond c (.ok u)).1
        (f := fun x : ValResult ↦ (match x with
          | .err => ([ValResult.err], 0)
          | .ok w => if w = Val.bool true then evalCoreClones true t c (.ok u)
            else evalCoreClones true e c (.ok u)).2)
        (g := fun x : ValResult ↦ (match x with
          | .err => ([ValResult.err], 0)
          | .ok w => if w = Val.bool true then evalCoreClones false t c (.ok u)
            else evalCoreClones false e c (.ok u)).2)
        fun x _ ↦ by
          cases x with
          | err => exact le_refl 0
          | ok w => dsimp only; split_ifs <;> [exact iht; exact ihe]
      omega
    · simp only [evalCoreUpdateClones, hxs]
      have hfold := evalFoldClones_snd_mono .reduce (evalCoreClones false cond c (.ok u)).1
        (.ok u)
        (s₁ := fun acc b ↦ match b with
          | .err => ([.err], 0)
          | .ok w => if w = .bool true then evalCoreUpdateClones true t u₁ c acc
            else evalCoreUpdateClones true e u₁ c acc)
        (s₂ := fun acc b ↦ match b with
          | .err => ([.err], 0)
          | .ok w => if w = .bool true then evalCoreUpdateClones false t u₂ c acc
            else evalCoreUpdateClones false e u₂ c acc)
        (fun acc b ↦ by
          cases b with
          | err => rfl
          | ok w =>
            dsimp only; split_ifs
            · rw [(evalCoreClones_and_update_fst true t c acc).2,
                (evalCoreClones_and_update_fst false t c acc).2, funext h1]
            · rw [(evalCoreClones_and_update_fst true e c acc).2,
                (evalCoreClones_and_update_fst false e c acc).2, funext h1])
        (fun acc b ↦ by
          cases b with
          | err => exact le_refl 0
          | ok w =>
            dsimp only; split_ifs
            · exact (evalCoreClones_and_update_opt_le t c acc).2 u₁ u₂ h1 h2
            · exact (evalCoreClones_and_update_opt_le e c acc).2 u₁ u₂ h1 h2)
      omega
  | .bind f x g, c, .ok u => by
    have ihf := (evalCoreClones_and_update_opt_le f c (.ok u)).1
    have hxs : (evalCoreClones true f c (.ok u)).1 = (evalCoreClones false f c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun u₁ u₂ h1 h2 ↦ ?_⟩
    · by_cases hf : sizeHint f = ⟨1, some 1⟩
      · obtain ⟨val, hval, hsingle⟩ := evalCoreClones_bind_single f x g hf c u
        have hgen := evalCoreClones_bind_general f x g c u
        have ihg := (evalCoreClones_and_update_opt_le g (Function.update c x val) (.ok u)).1
        rw [hsingle, hgen, hval]
        simp only [clonesBindBounded, clonesBindGeneral, List.length_singleton, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · simp only [evalCoreClones, hf, and_false, ↓reduceIte, Bool.false_eq_true,
          hxs, List.map_map, Function.comp_def]
        have hsum := sum_map_le_sum_map (evalCoreClones false f c (.ok u)).1
          (f := fun val ↦ (evalCoreClones true g (Function.update c x val) (.ok u)).2)
          (g := fun val ↦ (evalCoreClones false g (Function.update c x val) (.ok u)).2)
          fun val _ ↦ (evalCoreClones_and_update_opt_le g (Function.update c x val) (.ok u)).1
        omega
    · simp only [evalCoreUpdateClones, hxs]
      have hfold := evalFoldClones_snd_mono .reduce (evalCoreClones false f c (.ok u)).1 (.ok u)
        (s₁ := fun acc val ↦ evalCoreUpdateClones true g u₁ (Function.update c x val) acc)
        (s₂ := fun acc val ↦ evalCoreUpdateClones false g u₂ (Function.update c x val) acc)
        (fun acc val ↦ by
          rw [(evalCoreClones_and_update_fst true g (Function.update c x val) acc).2,
            (evalCoreClones_and_update_fst false g (Function.update c x val) acc).2, funext h1])
        (fun acc val ↦
          (evalCoreClones_and_update_opt_le g (Function.update c x val) acc).2 u₁ u₂ h1 h2)
      omega
  | .fold kind xs x init body, c, .ok u => by
    have ihxs := (evalCoreClones_and_update_opt_le xs c (.ok u)).1
    have ihinit := (evalCoreClones_and_update_opt_le init c (.ok u)).1
    have hxs : (evalCoreClones true xs c (.ok u)).1 =
        (evalCoreClones false xs c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    have hinit : (evalCoreClones true init c (.ok u)).1 =
        (evalCoreClones false init c (.ok u)).1 := by
      rw [evalCoreClones_fst, evalCoreClones_fst]
    refine ⟨?_, fun _ _ _ _ ↦ le_refl 0⟩
    simp only [evalCoreClones, hxs, hinit, List.map_map, Function.comp_def]
    have hsum := sum_map_le_sum_map (evalCoreClones false init c (.ok u)).1
      (f := fun i ↦ (evalFoldClones kind (evalCoreClones false xs c (.ok u)).1 i fun acc val ↦
        evalCoreClones true body (Function.update c x val) acc).2)
      (g := fun i ↦ (evalFoldClones kind (evalCoreClones false xs c (.ok u)).1 i fun acc val ↦
        evalCoreClones false body (Function.update c x val) acc).2)
      fun i _ ↦ evalFoldClones_snd_mono kind (evalCoreClones false xs c (.ok u)).1 i
        (fun acc val ↦ by rw [evalCoreClones_fst, evalCoreClones_fst])
        (fun acc val ↦ (evalCoreClones_and_update_opt_le body (Function.update c x val) acc).1)
    omega

/-- Single-output binding specialization never increases total `Rc` clones on any `CoreFilter`
(`main.tex:1108-1119`). -/
public theorem evalCoreClones_opt_le (cf : CoreFilter) (c : Ctx) (v : ValResult) :
    (evalCoreClones true cf c v).2 ≤ (evalCoreClones false cf c v).2 :=
  (evalCoreClones_and_update_opt_le cf c v).1

/-- **Strict Clone Reduction in Instrumented `Rc` Semantics** (`main.tex:1105-1119`):
whenever `sizeHint f = ⟨1, some 1⟩`, the specialized evaluator `evalCoreClones true` on
`f as $x | g` performs strictly fewer `Rc` clones than `evalCoreClones false` on every context `c`
and non-error input `u`. -/
public theorem evalCoreClones_bind_opt_lt (f : CoreFilter) (x : VarName) (g : CoreFilter)
    (hf : sizeHint f = ⟨1, some 1⟩) (c : Ctx) (u : Val) :
    (evalCoreClones true (.bind f x g) c (.ok u)).2 <
      (evalCoreClones false (.bind f x g) c (.ok u)).2 := by
  obtain ⟨val, hval, hsingle⟩ := evalCoreClones_bind_single f x g hf c u
  have hgen := evalCoreClones_bind_general f x g c u
  have hleF := evalCoreClones_opt_le f c (.ok u)
  have hleG := evalCoreClones_opt_le g (Function.update c x val) (.ok u)
  rw [hsingle, hgen, hval]
  simp only [clonesBindBounded, clonesBindGeneral, List.length_singleton, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega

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
