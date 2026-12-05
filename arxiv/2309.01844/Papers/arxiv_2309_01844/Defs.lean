module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.PartrecCode
public import Mathlib.Computability.RE
public import TauCeti.Computability.Jump.Basic
public import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Relative

/-!
# Acceptable Numbering, Multi-Argument Oracles, and Computable Subsets

Foundational computability primitives for Layth Al-Hellawi, Rachael Alvir, Barbara F. Csima, and
Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"* (`arXiv:2309.01844`, `Draft2.tex`)
under standard Lean axioms: the acceptable Gödel numbering $\varphi_i$ (`evalCode`), uniform s-m-n
specialization (`curryIdx`, `exists_computable_index_of_partrec₂`), oracle representations of
multi-argument partial and total functions (`pfunOracle`, `funOracle`), $\mathbf{0}'$-computable
predicates and selectors, and characteristic-function indices $a$ of computable subsets
$C_a \subseteq \mathbb{N}$ (`IsCompSetIndex`, `compSet`).

## Main declarations

- `Papers.arxiv_2309_01844.evalCode`: standard acceptable Gödel numbering $\varphi_i$ of partial
  recursive functions `ℕ →. ℕ`.
- `Papers.arxiv_2309_01844.curryIdx`,
  `Papers.arxiv_2309_01844.exists_computable_index_of_partrec₂`:
  uniform s-m-n combinators.
- `Papers.arxiv_2309_01844.pfunOracle`, `Papers.arxiv_2309_01844.funOracle`: partial-function
  and total-function oracle representations on `Primcodable` input domains.
- `Papers.arxiv_2309_01844.computablePredIn_zeroJump_of_rePred`,
  `Papers.arxiv_2309_01844.exists_zeroJump_selector`: $\mathbf{0}'$-decision of `REPred`
  predicates and $\mathbf{0}'$-recursive witness selection.
- `Papers.arxiv_2309_01844.IsCompSetIndex`, `Papers.arxiv_2309_01844.compSet`: indices $a$ of
  computable subsets $C_a \subseteq \mathbb{N}$ via characteristic functions.

## Source correspondence

- Standing computability conventions and numbered sets $C_a$:
  `Draft2.tex`, lines 70–142 (`arXiv:2309.01844`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_01844

open Encodable Denumerable

/-! ### Acceptable numbering $\varphi_i$ and uniform s-m-n combinators -/

/-- Standard acceptable Gödel numbering $\varphi_i : \mathbb{N} \rightharpoonup \mathbb{N}$ induced
by `Nat.Partrec.Code`. -/
def evalCode (i : ℕ) : ℕ →. ℕ :=
  (ofNat Nat.Partrec.Code i).eval

theorem evalCode_def (i : ℕ) : evalCode i = (ofNat Nat.Partrec.Code i).eval := by rfl

@[simp]
theorem evalCode_encode (c : Nat.Partrec.Code) : evalCode (encode c) = c.eval := by
  simp [evalCode]

/-- Universal evaluation `(i, x) ↦ φ_i(x)` is partial recursive. -/
theorem partrec₂_evalCode : Partrec₂ evalCode :=
  Nat.Partrec.Code.eval_part.comp ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst).to_comp
    Computable.snd

/-- Every partial recursive `f : ℕ →. ℕ` has an index `i` with `evalCode i = f`. -/
theorem exists_evalCode_eq {f : ℕ →. ℕ} (hf : Nat.Partrec f) : ∃ i : ℕ, evalCode i = f := by
  obtain ⟨c, rfl⟩ := Nat.Partrec.Code.exists_code.mp hf
  exact ⟨encode c, evalCode_encode c⟩

/-- Uniform s-m-n specialization on numerical indices: `φ_{curryIdx i p}(x) = φ_i(pair p x)`. -/
def curryIdx (i p : ℕ) : ℕ :=
  encode ((ofNat Nat.Partrec.Code i).curry p)

theorem curryIdx_def (i p : ℕ) : curryIdx i p = encode ((ofNat Nat.Partrec.Code i).curry p) := by
  rfl

/-- `curryIdx` is primitive recursive. -/
theorem primrec₂_curryIdx : Primrec₂ curryIdx :=
  Primrec.encode.comp <|
    Nat.Partrec.Code.primrec₂_curry.comp
      ((Primrec.ofNat Nat.Partrec.Code).comp Primrec.fst) Primrec.snd

/-- `curryIdx` is computable. -/
theorem computable₂_curryIdx : Computable₂ curryIdx :=
  primrec₂_curryIdx.to_comp

@[simp]
theorem evalCode_curryIdx (i p x : ℕ) :
    evalCode (curryIdx i p) x = evalCode i (Nat.pair p x) := by
  simp [curryIdx, Nat.Partrec.Code.eval_curry, evalCode]

/-- Uniform s-m-n theorem on `Primcodable` parameter spaces: any `Partrec₂` family `f : α → ℕ →. ℕ`
admits a total computable index map `idx : α → ℕ` with `evalCode (idx a) x = f a x`. -/
theorem exists_computable_index_of_partrec₂ {α : Type*} [Primcodable α] {f : α → ℕ →. ℕ}
    (hf : Partrec₂ f) : ∃ idx : α → ℕ, Computable idx ∧ ∀ a x, evalCode (idx a) x = f a x := by
  let g : ℕ →. ℕ := fun p ↦ (decode (α := α) p.unpair.1 : Part α).bind fun a ↦ f a p.unpair.2
  have hg_part : Partrec g := by
    refine Partrec.bind (Computable.ofOption (Primrec.decode.comp
      (Primrec.fst.comp Primrec.unpair)).to_comp) ?_
    exact hf.comp Computable.snd (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).to_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg_part)
  refine ⟨fun a ↦ encode (c.curry (encode a)), ?_, ?_⟩
  · exact (Primrec.encode.comp
      (Nat.Partrec.Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode)).to_comp
  · intro a x
    rw [evalCode_encode, Nat.Partrec.Code.eval_curry, hc]
    simp [g]

/-! ### Relative predicate computability and single-oracle selection -/

/-- Monadic bind composition of oracle-recursive partial functions. -/
theorem RecursiveIn.bind {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {O : Set (ℕ →. ℕ)} {f : α →. β} {g : β →. γ}
    (hf : RecursiveIn O f) (hg : RecursiveIn O g) :
    RecursiveIn O (fun a ↦ (f a).bind g) := by
  refine (Nat.RecursiveIn.comp hg hf).of_eq fun n ↦ ?_
  cases decode (α := α) n with
  | none => simp
  | some a =>
    ext z
    simp only [Part.bind_eq_bind, Part.coe_some, Part.bind_some, Part.mem_bind_iff,
      Part.mem_map_iff, Part.mem_coe, Option.mem_def]
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, b', hb', c, hc, rfl⟩
      rw [encodek] at hb'
      cases Option.some.inj hb'
      exact ⟨c, Part.mem_bind_iff.mpr ⟨b, hb, hc⟩, rfl⟩
    · rintro ⟨c, hbc, rfl⟩
      obtain ⟨b, hb, hc⟩ := Part.mem_bind_iff.mp hbc
      exact ⟨encode b, ⟨b, hb, rfl⟩, b, encodek b, c, hc, rfl⟩

/-- A predicate `p : α → Prop` is computable relative to an oracle set `G` when it admits a
`G`-computable Boolean characteristic function. -/
def ComputablePredIn {α : Type*} [Primcodable α] (G : Set (ℕ →. ℕ)) (p : α → Prop) : Prop :=
  ∃ f : α → Bool, ComputableIn G f ∧ ∀ a, p a ↔ f a = true

/-- Characterization of `ComputablePredIn` via a `G`-computable Boolean decider. -/
theorem computablePredIn_iff {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p : α → Prop} :
    ComputablePredIn G p ↔ ∃ f : α → Bool, ComputableIn G f ∧ ∀ a, p a ↔ f a = true := Iff.rfl

/-- Extensionality for `ComputablePredIn`. -/
theorem ComputablePredIn.of_eq {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p q : α → Prop}
    (hp : ComputablePredIn G p) (h : ∀ a, p a ↔ q a) : ComputablePredIn G q := by
  obtain ⟨f, hf, hiff⟩ := hp
  exact ⟨f, hf, fun a ↦ (h a).symm.trans (hiff a)⟩

/-- Negation closure of `ComputablePredIn`. -/
theorem ComputablePredIn.not {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p : α → Prop}
    (hp : ComputablePredIn G p) : ComputablePredIn G (fun a ↦ ¬ p a) := by
  obtain ⟨f, hf, hiff⟩ := hp
  exact ⟨fun a ↦ !(f a), Primrec.not.computableIn.comp hf, fun a ↦ by simp [hiff a]⟩

/-- Conjunction closure of `ComputablePredIn`. -/
theorem ComputablePredIn.and {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p q : α → Prop}
    (hp : ComputablePredIn G p) (hq : ComputablePredIn G q) :
    ComputablePredIn G (fun a ↦ p a ∧ q a) := by
  obtain ⟨f, hf, hf_iff⟩ := hp
  obtain ⟨g, hg, hg_iff⟩ := hq
  exact ⟨fun a ↦ f a && g a, Primrec.and.computableIn.comp (hf.pair hg),
    fun a ↦ by simp [hf_iff a, hg_iff a]⟩

/-- Disjunction closure of `ComputablePredIn`. -/
theorem ComputablePredIn.or {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p q : α → Prop}
    (hp : ComputablePredIn G p) (hq : ComputablePredIn G q) :
    ComputablePredIn G (fun a ↦ p a ∨ q a) := by
  obtain ⟨f, hf, hf_iff⟩ := hp
  obtain ⟨g, hg, hg_iff⟩ := hq
  exact ⟨fun a ↦ f a || g a, Primrec.or.computableIn.comp (hf.pair hg),
    fun a ↦ by simp [hf_iff a, hg_iff a]⟩

/-- Preimage closure of `ComputablePredIn` along a `G`-computable map. -/
theorem ComputablePredIn.preimage {α β : Type*} [Primcodable α] [Primcodable β]
    {G : Set (ℕ →. ℕ)} {f : α → β} {p : β → Prop}
    (hp : ComputablePredIn G p) (hf : ComputableIn G f) :
    ComputablePredIn G (fun a ↦ p (f a)) := by
  obtain ⟨g, hg, hg_iff⟩ := hp
  exact ⟨fun a ↦ g (f a), hg.comp hf, fun a ↦ hg_iff (f a)⟩

/-- Relative computability with the empty oracle set coincides with `ComputablePred`. -/
theorem computablePredIn_empty_iff {α : Type*} [Primcodable α] {p : α → Prop} :
    ComputablePredIn ∅ p ↔ ComputablePred p := by
  rw [ComputablePred.computable_iff]
  constructor
  · rintro ⟨f, hf, hiff⟩
    exact ⟨f, recursiveIn_empty_iff.mp hf, funext fun a ↦ propext (hiff a)⟩
  · rintro ⟨f, hf, heq⟩
    exact ⟨f, recursiveIn_empty_iff.mpr hf, fun a ↦ Eq.to_iff (congrFun heq a)⟩

/-- Every computable predicate is computable relative to any oracle set `G`. -/
theorem computablePredIn_of_computablePred {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}
    {p : α → Prop} (hp : ComputablePred p) : ComputablePredIn G p := by
  obtain ⟨_, hf⟩ := hp
  exact ⟨fun a ↦ decide (p a), hf.computableIn, fun a ↦ by simp⟩

/-- Preimage of a computably enumerable predicate along a total computable map, preserving the
`REPred` head constant for dot notation such as `.of_eq`. -/
theorem rePred_preimage {α β : Type*} [Primcodable α] [Primcodable β] {f : α → β} {Q : β → Prop}
    (hQ : REPred Q) (hf : Computable f) : REPred fun a ↦ Q (f a) :=
  hQ.comp hf

/-- For a set `A : Set ℕ`, `ComputablePredIn {O} (· ∈ A)` is equivalent to `A.oracle ≤ᵀ O`. -/
theorem computablePredIn_singleton_iff_turingReducible_oracle {A : Set ℕ} {O : ℕ →. ℕ} :
    ComputablePredIn {O} (· ∈ A) ↔ TuringReducible A.oracle O := by
  constructor
  · rintro ⟨f, hf, hiff⟩
    have hcond : ComputableIn {O} (fun n ↦ bif f n then (1 : ℕ) else 0) :=
      (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp hf
    refine RecursiveIn.iff_nat.mp (hcond.recursiveIn.of_eq fun n ↦ ?_)
    by_cases hn : n ∈ A
    · simp [Set.oracle_apply, Set.indicator_of_mem hn, (hiff n).mp hn]
    · have hf0 : f n = false := by
        cases hfn : f n
        · rfl
        · exact absurd ((hiff n).mpr hfn) hn
      simp [Set.oracle_apply, Set.indicator_of_notMem hn, hf0]
  · intro hred
    have hind : ComputableIn {O} (A.indicator 1 : ℕ → ℕ) :=
      (RecursiveIn.iff_nat.mpr hred).of_eq fun n ↦ by simp [Set.oracle_apply]
    refine ⟨fun n ↦ A.indicator 1 n == 1,
      (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp hind, fun n ↦ ?_⟩
    by_cases hn : n ∈ A
    · simp [hn]
    · simp [hn]

/-- A predicate `p : α → Prop` is computably enumerable relative to an oracle set `G` when its
partial assertion is `G`-recursive. -/
def REPredIn {α : Type*} [Primcodable α] (G : Set (ℕ →. ℕ)) (p : α → Prop) : Prop :=
  RecursiveIn G (fun a ↦ Part.assert (p a) fun _ ↦ Part.some ())

/-- Every `G`-computable predicate is `G`-computably enumerable. -/
theorem ComputablePredIn.rePredIn {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)} {p : α → Prop}
    (hp : ComputablePredIn G p) : REPredIn G p := by
  obtain ⟨f, hf, hiff⟩ := hp
  have hbr : Partrec (fun b : Bool ↦ Part.assert (b = true) fun _ ↦ Part.some ()) :=
    (Primrec.eq.comp Primrec.id (Primrec.const true)).computablePred.to_re
  refine (RecursiveIn.bind hf.recursiveIn hbr.recursiveIn).of_eq fun a ↦ ?_
  ext ⟨⟩
  simp [hiff a]

/-- Uniform selection for a binary relation `REPredIn` relative to a total single oracle. -/
theorem REPredIn.exists_selector {α β : Type*} [Primcodable α] [Primcodable β]
    {f : ℕ → ℕ} {R : α × β → Prop} (hR : REPredIn {((f : ℕ → ℕ) : ℕ →. ℕ)} R) :
    ∃ s : α →. β, RecursiveIn {((f : ℕ → ℕ) : ℕ →. ℕ)} s ∧
      (∀ a, (s a).Dom ↔ ∃ b, R (a, b)) ∧ ∀ a, ∀ b ∈ s a, R (a, b) := by
  let O : ℕ →. ℕ := ((f : ℕ → ℕ) : ℕ →. ℕ)
  obtain ⟨c, hc⟩ := TauCeti.Oracle.Single.Code.exists_code.mp hR
  have hσ : ComputableIn₂ {O} (fun (_ : ℕ) (z : ℕ) ↦ f z) :=
    ComputableIn.comp
      (RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.oracle O (Set.mem_singleton O)))
      ComputableIn.snd
  have hevaln := TauCeti.Oracle.Single.Code.computableIn_evaln hσ
  let test : ℕ → ℕ := fun m ↦
    cond (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (f z))
      m.unpair.2.unpair.1 c (Nat.pair m.unpair.1 m.unpair.2.unpair.2)).isSome 0 1
  have htest_comp : ComputableIn {O} test := by
    have harg : ComputableIn {O}
        (fun m : ℕ ↦ (0, m.unpair.2.unpair.1, c, Nat.pair m.unpair.1 m.unpair.2.unpair.2)) :=
      ((Primrec.const 0).pair
        ((Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))).pair
          ((Primrec.const c).pair
            (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.unpair)
              (Primrec.snd.comp (Primrec.unpair.comp
                (Primrec.snd.comp Primrec.unpair))))))).computableIn
    exact (Primrec.cond Primrec.option_isSome (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (hevaln.comp harg)
  have htest_nat : Nat.RecursiveIn {O} (fun m ↦ Part.some (test m)) :=
    RecursiveIn.iff_nat.mp htest_comp
  have hrfind : RecursiveIn {O}
      (fun na : ℕ ↦ Nat.rfind fun k ↦ Part.some (test (Nat.pair na k) == 0)) :=
    RecursiveIn.iff_nat.mpr htest_nat.rfind
  let s : α →. β := fun a ↦
    (Nat.rfind fun k ↦ Part.some (test (Nat.pair (encode a) k) == 0)).bind
      fun k ↦ (decode (α := β) k.unpair.2 : Part β)
  have hs_rec : RecursiveIn {O} s := by
    have hdec : RecursiveIn {O} (fun k : ℕ ↦ (decode (α := β) k.unpair.2 : Part β)) :=
      (Computable.ofOption
        (Primrec.decode.comp (Primrec.snd.comp Primrec.unpair)).to_comp).recursiveIn
    exact (RecursiveIn.bind (RecursiveIn.bind Primrec.encode.computableIn.recursiveIn hrfind)
      hdec).of_eq fun a ↦ by simp [s]
  have hsound : ∀ (a : α) (k : ℕ), test (Nat.pair (encode a) k) = 0 →
      ∃ b : β, decode (α := β) k.unpair.2 = some b ∧ R (a, b) := by
    intro a k h0
    simp only [test, Nat.unpair_pair] at h0
    have hsome : (TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (f z))
        k.unpair.1 c (Nat.pair (encode a) k.unpair.2)).isSome = true := by
      cases hopt : TauCeti.Oracle.Single.Code.evaln (fun z ↦ some (f z))
          k.unpair.1 c (Nat.pair (encode a) k.unpair.2) <;> simp_all
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hsome
    have hev : d.output ∈ TauCeti.Oracle.Single.Code.eval O c
        (Nat.pair (encode a) k.unpair.2) :=
      (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln
        (O := O) (σ := fun z ↦ some (f z)) (by simp [O, eq_comm])).mpr ⟨k.unpair.1, d, hd, rfl⟩
    rw [hc] at hev
    simp only [decode_prod_val, Nat.unpair_pair, encodek, Option.bind_some, Part.mem_bind_iff,
      Part.mem_coe, Option.mem_def, Option.map_eq_some_iff, Part.mem_map_iff,
      Part.mem_assert_iff] at hev
    obtain ⟨⟨a', b⟩, ⟨b', hb', hpair⟩, _, ⟨hR', _⟩, _⟩ := hev
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨b', hb', hR'⟩
  have hmem_s : ∀ a b, b ∈ s a → R (a, b) := by
    intro a b hb
    simp only [s, Part.mem_bind_iff, Part.mem_coe, Option.mem_def] at hb
    obtain ⟨k, hk, hdec_b⟩ := hb
    have hk0 : test (Nat.pair (encode a) k) = 0 := by
      have hspec := (Nat.mem_rfind.mp hk).1
      simpa using hspec
    obtain ⟨b', hb', hR'⟩ := hsound a k hk0
    rw [hdec_b] at hb'
    cases Option.some.inj hb'
    exact hR'
  refine ⟨s, hs_rec, ?_, hmem_s⟩
  intro a
  constructor
  · intro hdom
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hdom
    exact ⟨b, hmem_s a b hb⟩
  · rintro ⟨b, hRab⟩
    have hev : encode () ∈ TauCeti.Oracle.Single.Code.eval O c (encode (a, b)) := by
      rw [hc]
      simp [encodek, hRab, Unique.exists_iff]
    obtain ⟨fuel, d, hd, _⟩ := (TauCeti.Oracle.Single.Code.mem_eval_iff_exists_evaln
      (O := O) (σ := fun z ↦ some (f z)) (by simp [O, eq_comm])).mp hev
    have hdom_rfind : (Nat.rfind fun k ↦
        Part.some (test (Nat.pair (encode a) k) == 0)).Dom := by
      refine Nat.rfind_dom.mpr ⟨Nat.pair fuel (encode b), ?_, fun _ ↦ trivial⟩
      rw [encode_prod_val] at hd
      simp [test, hd]
    obtain ⟨k, hk⟩ := Part.dom_iff_mem.mp hdom_rfind
    have hk0 : test (Nat.pair (encode a) k) = 0 := by
      have hspec := (Nat.mem_rfind.mp hk).1
      simpa using hspec
    obtain ⟨b₀, hb₀, _⟩ := hsound a k hk0
    refine Part.dom_iff_mem.mpr ⟨b₀, ?_⟩
    simp only [s, Part.mem_bind_iff, Part.mem_coe, Option.mem_def]
    exact ⟨k, hk, hb₀⟩

/-! ### Oracle encodings of multi-argument functions and $\mathbf{0}'$-search -/

/-- Partial-function oracle on `ℕ` encoding `F : α →. ℕ` via `Encodable.decode`. -/
def pfunOracle {α : Type*} [Primcodable α] (F : α →. ℕ) : ℕ →. ℕ :=
  fun n ↦ (decode (α := α) n : Part α).bind fun a ↦ F a

theorem pfunOracle_def {α : Type*} [Primcodable α] (F : α →. ℕ) :
    pfunOracle F = fun n ↦ (decode (α := α) n : Part α).bind fun a ↦ F a := by rfl

@[simp]
theorem pfunOracle_encode {α : Type*} [Primcodable α] (F : α →. ℕ) (a : α) :
    pfunOracle F (encode a) = F a := by
  simp [pfunOracle]

@[simp]
theorem pfunOracle_ofNat {α : Type*} [Denumerable α] (F : α →. ℕ) (n : ℕ) :
    pfunOracle F n = F (ofNat α n) := by
  simp [pfunOracle]

/-- `F` is recursive in its own `pfunOracle`. -/
theorem recursiveIn_pfunOracle_self {α : Type*} [Primcodable α] (F : α →. ℕ) :
    RecursiveIn {pfunOracle F} F := by
  have h1 : RecursiveIn {pfunOracle F} (fun a : α ↦ Part.some (encode a)) :=
    Primrec.encode.computableIn.recursiveIn
  have h2 : RecursiveIn {pfunOracle F} (fun x : ℕ ↦ pfunOracle F x) :=
    RecursiveIn.iff_nat.mpr (Nat.RecursiveIn.oracle (pfunOracle F) (Set.mem_singleton _))
  exact (RecursiveIn.bind h1 h2).of_eq fun a ↦ by simp

/-- Turing reducibility of `pfunOracle F` to `O` is equivalent to `RecursiveIn {O} F`. -/
theorem turingReducible_pfunOracle_iff {α : Type*} [Primcodable α] {F : α →. ℕ} {O : ℕ →. ℕ} :
    TuringReducible (pfunOracle F) O ↔ RecursiveIn {O} F := by
  constructor
  · intro hF
    refine (recursiveIn_pfunOracle_self F).subst ?_
    intro g hg
    rw [Set.mem_singleton_iff.mp hg]
    exact hF
  · intro hF
    have hdec : RecursiveIn {O} (fun n : ℕ ↦ (decode (α := α) n : Part α)) :=
      (Computable.ofOption Primrec.decode.to_comp).recursiveIn
    exact (RecursiveIn.bind hdec (g := fun a ↦ F a) hF).of_eq fun _ ↦ rfl

/-- Total-function oracle on `ℕ` encoding `F : α → ℕ` via `Encodable.decode`. -/
def funOracle {α : Type*} [Primcodable α] (F : α → ℕ) : ℕ →. ℕ :=
  pfunOracle (fun a ↦ Part.some (F a))

theorem funOracle_def {α : Type*} [Primcodable α] (F : α → ℕ) :
    funOracle F = pfunOracle (fun a ↦ Part.some (F a)) := by rfl

@[simp]
theorem funOracle_encode {α : Type*} [Primcodable α] (F : α → ℕ) (a : α) :
    funOracle F (encode a) = Part.some (F a) := by
  simp [funOracle, pfunOracle]

@[simp]
theorem funOracle_ofNat {α : Type*} [Denumerable α] (F : α → ℕ) (n : ℕ) :
    funOracle F n = Part.some (F (ofNat α n)) := by
  simp [funOracle, pfunOracle]

/-- `F` is computable in its own `funOracle`. -/
theorem computableIn_funOracle_self {α : Type*} [Primcodable α] (F : α → ℕ) :
    ComputableIn {funOracle F} F :=
  recursiveIn_pfunOracle_self (fun a ↦ Part.some (F a))

/-- Turing reducibility of `funOracle F` to `O` is equivalent to `ComputableIn {O} F`. -/
theorem turingReducible_funOracle_iff {α : Type*} [Primcodable α] {F : α → ℕ} {O : ℕ →. ℕ} :
    TuringReducible (funOracle F) O ↔ ComputableIn {O} F :=
  turingReducible_pfunOracle_iff

/-- Every recursively enumerable predicate `REPred p` is $\mathbf{0}'$-computable. -/
theorem computablePredIn_zeroJump_of_rePred {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : REPred p) : ComputablePredIn {(∅ : Set ℕ).jump.oracle} p := by
  let A : Set ℕ := {n | ∃ a : α, decode (α := α) n = some a ∧ p a}
  have hA : REPred (· ∈ A) := by
    have hbind : Partrec (fun n : ℕ ↦
        (decode (α := α) n : Part α).bind fun a ↦ Part.assert (p a) fun _ ↦ Part.some ()) := by
      refine Partrec.bind (Computable.ofOption Primrec.decode.to_comp) ?_
      exact hp.comp Computable.snd
    refine hbind.of_eq fun n ↦ ?_
    ext ⟨⟩
    simp [A]
  have hred : TuringReducible A.oracle (∅ : Set ℕ).jump.oracle :=
    Set.turingReducible_jump_of_rePred ∅ hA
  have hmem : ComputablePredIn {(∅ : Set ℕ).jump.oracle} (· ∈ A) :=
    computablePredIn_singleton_iff_turingReducible_oracle.mpr hred
  exact (hmem.preimage Primrec.encode.computableIn).of_eq fun a ↦ by simp [A]

/-- Uniform $\mathbf{0}'$-recursive selector for any predicate `REPredIn` relative to
$\mathbf{0}'$. -/
theorem exists_zeroJump_selector {α β : Type*} [Primcodable α] [Primcodable β] {R : α × β → Prop}
    (hR : REPredIn {(∅ : Set ℕ).jump.oracle} R) :
    ∃ s : α →. β, RecursiveIn {(∅ : Set ℕ).jump.oracle} s ∧
      (∀ a, (s a).Dom ↔ ∃ b, R (a, b)) ∧ ∀ a, ∀ b ∈ s a, R (a, b) := by
  have horacle : ((∅ : Set ℕ).jump.oracle : ℕ →. ℕ) =
      (((∅ : Set ℕ).jump.indicator 1 : ℕ → ℕ) : ℕ →. ℕ) := by
    ext n y
    simp [Set.oracle_apply]
  rw [horacle] at hR ⊢
  exact hR.exists_selector

/-! ### Computable subsets $C_a \subseteq \mathbb{N}$ -/

/-- `IsCompSetIndex a` holds when $\varphi_a$ is a total `{0, 1}`-valued characteristic function on
`ℕ`. -/
def IsCompSetIndex (a : ℕ) : Prop :=
  ∀ x : ℕ, evalCode a x = Part.some 1 ∨ evalCode a x = Part.some 0

theorem isCompSetIndex_def (a : ℕ) :
    IsCompSetIndex a = ∀ x : ℕ, evalCode a x = Part.some 1 ∨ evalCode a x = Part.some 0 := by rfl

@[simp]
theorem isCompSetIndex_iff {a : ℕ} :
    IsCompSetIndex a ↔ ∀ x : ℕ, evalCode a x = Part.some 1 ∨ evalCode a x = Part.some 0 := by rfl

/-- The subset $C_a \subseteq \mathbb{N}$ represented by characteristic index `a`. -/
def compSet (a : ℕ) : Set ℕ :=
  {x : ℕ | evalCode a x = Part.some 1}

theorem compSet_def (a : ℕ) : compSet a = {x : ℕ | evalCode a x = Part.some 1} := by rfl

@[simp]
theorem mem_compSet_iff {a x : ℕ} : x ∈ compSet a ↔ evalCode a x = Part.some 1 := by rfl

/-- Outside `compSet a`, a valid characteristic index evaluates to `0`. -/
theorem IsCompSetIndex.evalCode_eq_zero_iff {a x : ℕ} (ha : IsCompSetIndex a) :
    evalCode a x = Part.some 0 ↔ x ∉ compSet a := by
  rcases ha x with h1 | h0
  · simp [compSet, h1]
  · simp [compSet, h0]

/-- Evaluation at a valid computable-set index always converges. -/
theorem IsCompSetIndex.dom_evalCode {a : ℕ} (ha : IsCompSetIndex a) (x : ℕ) :
    (evalCode a x).Dom := by
  rcases ha x with h1 | h0
  · rw [h1]; trivial
  · rw [h0]; trivial

/-- Every set `compSet a` with `IsCompSetIndex a` is a computable subset of `ℕ`. -/
theorem IsCompSetIndex.computablePred {a : ℕ} (ha : IsCompSetIndex a) :
    ComputablePred (· ∈ compSet a) := by
  rw [ComputablePred.computable_iff]
  classical
  refine ⟨fun x ↦ decide (x ∈ compSet a), ?_, funext fun x ↦ propext decide_eq_true_iff.symm⟩
  have hev : Partrec (evalCode a) := partrec₂_evalCode.comp (Computable.const a) Computable.id
  have hp : Partrec (fun x : ℕ ↦ (evalCode a x).map (· == 1)) :=
    Partrec.map hev (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to_comp
  refine Partrec.of_eq hp fun x ↦ ?_
  rcases ha x with h1 | h0
  · simp [compSet, h1]
  · simp [compSet, h0]

/-- Uniform partial recursive boolean membership evaluation `(a, x) ↦ (φ_a(x) == 1)`. -/
def evalCompSetBool (a x : ℕ) : Part Bool :=
  (evalCode a x).map (· == 1)

theorem evalCompSetBool_def (a x : ℕ) : evalCompSetBool a x = (evalCode a x).map (· == 1) := by
  rfl

/-- `evalCompSetBool` is partial recursive in `(a, x)`. -/
theorem partrec₂_evalCompSetBool : Partrec₂ evalCompSetBool :=
  Partrec.map partrec₂_evalCode (Primrec.beq.comp Primrec.snd (Primrec.const 1)).to_comp

/-- On a valid computable-set index `a`, `evalCompSetBool a x` halts and decides `x ∈ compSet a`. -/
theorem IsCompSetIndex.evalCompSetBool_eq {a x : ℕ} (ha : IsCompSetIndex a) :
    ∃ b : Bool, evalCompSetBool a x = Part.some b ∧ (b = true ↔ x ∈ compSet a) := by
  rcases ha x with h1 | h0
  · exact ⟨true, by simp [evalCompSetBool, h1], by simp [compSet, h1]⟩
  · exact ⟨false, by simp [evalCompSetBool, h0], by simp [compSet, h0]⟩

/-- Uniform index constructor for any computable family of subsets `P : α → ℕ → Prop`. -/
theorem exists_compSetIndex_of_computablePred {α : Type*} [Primcodable α] {P : α → ℕ → Prop}
    (hP : ComputablePred (fun p : α × ℕ ↦ P p.1 p.2)) :
    ∃ idx : α → ℕ, Computable idx ∧
      ∀ a, IsCompSetIndex (idx a) ∧ ∀ x, x ∈ compSet (idx a) ↔ P a x := by
  obtain ⟨f, hf, hiff⟩ := ComputablePred.computable_iff.mp hP
  have hpart : Partrec₂ (fun (a : α) (x : ℕ) ↦ Part.some (bif f (a, x) then 1 else 0)) :=
    Computable.partrec (Computable.cond hf (Computable.const 1) (Computable.const 0))
  obtain ⟨idx, hidx, heval⟩ := exists_computable_index_of_partrec₂ hpart
  refine ⟨idx, hidx, fun a ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · rw [heval]
    cases f (a, x) <;> simp
  · have hfa : P a x ↔ f (a, x) = true := Eq.to_iff (congrFun hiff (a, x))
    rw [mem_compSet_iff, heval, hfa]
    cases f (a, x) <;> simp

/-- Every computable subset `S : Set ℕ` has an index `a` with `IsCompSetIndex a` and
`compSet a = S`. -/
theorem exists_single_compSetIndex {S : Set ℕ} (hS : ComputablePred (· ∈ S)) :
    ∃ a : ℕ, IsCompSetIndex a ∧ compSet a = S := by
  obtain ⟨f, hf, hiff⟩ := ComputablePred.computable_iff.mp hS
  let P : Unit → ℕ → Prop := fun _ x ↦ x ∈ S
  have hunit : ComputablePred (fun p : Unit × ℕ ↦ P p.1 p.2) := by
    rw [ComputablePred.computable_iff]
    refine ⟨fun p ↦ f p.2, hf.comp Computable.snd, ?_⟩
    funext ⟨_, x⟩
    exact congrFun hiff x
  obtain ⟨idx, _, hspec⟩ := exists_compSetIndex_of_computablePred (P := P) hunit
  exact ⟨idx (), (hspec ()).1, Set.ext (hspec ()).2⟩

end Papers.arxiv_2309_01844
