module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benno van den Berg, Marcus Briet, "Arrow
   algebras", arXiv:2308.14096 (v5), https://arxiv.org/abs/2308.14096v5. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14096.PCAApplications
public import PaperLib.Computability.TypeTheory.PartialCombinatoryAlgebra
public import Mathlib.Computability.Partrec

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Pairing

/-!
# Kleene's Second Algebra ($K_2$) as Absolute and Relative PCAs (`arXiv:2308.14096v5`)

Formalizes Example `{examplepca}` item (2) of Benno van den Berg and Marcus Briet,
*"Arrow algebras"* (`arXiv:2308.14096v5`), constructing Kleene's second algebra $K_2$ on `ℕ → ℕ`
both as an absolute discrete partial combinatory algebra (filter `Set.univ`) and as a relative
discrete partial combinatory algebra (filter of total computable functions), together with explicit
primitive recursive combinators `k2K` and `k2S`, non-totality, non-absoluteness of the relative
PCA, and concrete `pcaArrowAlgebra` and `perArrowAlgebra` witnesses, verified under standard Lean
axioms.

## Main declarations

- `seqEncode`, `seqDecode`, `seqPrefix`, `seqPrefixCode`, `consSeq`: primitive recursive sequence
  coding and prefix/prepend operations on `ℕ → ℕ`.
- `k2Eval`, `k2App`, `computable_k2App`: partial continuous functional application $F_\alpha(\beta)$
  and Kleene $K_2$ application on `DiscretePoset (ℕ → ℕ)`, preserving computability.
- `k2K`, `k2S`, `evalPrefixOpt`, `evalPrefix`, `consecEval`, `simS`: explicit primitive recursive
  combinators `K` and `S` for $K_2$ via bounded prefix simulation.
- `kleeneSecondPCA`, `kleeneSecondRelPCA`: absolute and relative discrete PCAs on
  `DiscretePoset (ℕ → ℕ)` (`{examplepca}` item (2)), with `kleeneSecondPCA_isDiscrete`,
  `kleeneSecondPCA_isAbsolute`, `not_isTotal_kleeneSecondPCA`, `kleeneSecondPCA_kComb_ne_sComb`,
  `kleeneSecondRelPCA_isDiscrete`, `not_isAbsolute_kleeneSecondRelPCA`,
  `not_isTotal_kleeneSecondRelPCA`, `kleeneSecondRelPCA_kComb_ne_sComb`, and
  `exists_kleeneSecond_arrowAlgebras`.

## Source correspondence

Corresponds to `arrow_algebra_revised.tex`
(`arXiv:2308.14096v5`): Example `{examplepca}` item (2) (lines 235–242, noting `v5`'s "if"
phrasing for $F_\alpha(\beta) = m$ and the filter of total computable functions), feeding into
`{arrowalgfrompcas}` (lines 420–424) and `{PERsasanarrowalgebra}` (lines 453–455).
Formalization notes: None.
-/

public section

namespace Papers.arxiv_2308_14096

open PartialApplicativePoset

/-! ### Section 1: Primitive Recursive Sequence Coding and Prefix Operations -/

section SequenceCoding

/-- Encodes a finite list `l : List ℕ` into `ℕ` via `0` for `[]` and `Nat.pair a (seqEncode l) + 1`
for `a :: l`. -/
def seqEncode : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.pair a (seqEncode l) + 1

@[simp, grind =]
theorem seqEncode_nil : seqEncode [] = 0 := by rfl

@[simp, grind =]
theorem seqEncode_cons (a : ℕ) (l : List ℕ) :
    seqEncode (a :: l) = Nat.pair a (seqEncode l) + 1 := by rfl

/-- Decodes `c : ℕ` back to a finite list `List ℕ`, inverse to `seqEncode`. -/
def seqDecode : ℕ → List ℕ
  | 0 => []
  | c + 1 =>
    let p := Nat.unpair c
    p.1 :: seqDecode p.2
termination_by c => c
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le c)

@[simp, grind =]
theorem seqDecode_zero : seqDecode 0 = [] := by rw [seqDecode]

@[simp]
theorem seqDecode_succ (c : ℕ) :
    seqDecode (c + 1) = c.unpair.1 :: seqDecode c.unpair.2 := by
  rw [seqDecode]

@[simp, grind =]
theorem seqDecode_seqEncode (l : List ℕ) : seqDecode (seqEncode l) = l := by
  induction l with
  | nil => rw [seqEncode_nil, seqDecode_zero]
  | cons a l ih => simp only [seqEncode_cons, seqDecode_succ, Nat.unpair_pair, ih]

@[simp, grind =]
theorem seqEncode_seqDecode (c : ℕ) : seqEncode (seqDecode c) = c := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    cases c with
    | zero => rw [seqDecode_zero, seqEncode_nil]
    | succ c =>
      have hlt : c.unpair.2 < c + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le c)
      simp only [seqDecode_succ, seqEncode_cons, ih _ hlt, Nat.pair_unpair]

theorem seqEncode_injective : Function.Injective seqEncode := fun _ _ h ↦ by
  have := congrArg seqDecode h; simpa only [seqDecode_seqEncode] using this

theorem seqDecode_injective : Function.Injective seqDecode := fun _ _ h ↦ by
  have := congrArg seqEncode h; simpa only [seqEncode_seqDecode] using this

@[simp]
theorem seqEncode_inj {l₁ l₂ : List ℕ} : seqEncode l₁ = seqEncode l₂ ↔ l₁ = l₂ :=
  seqEncode_injective.eq_iff

@[simp]
theorem seqEncode_eq_zero_iff {l : List ℕ} : seqEncode l = 0 ↔ l = [] := by
  rw [← seqEncode_nil, seqEncode_inj]

theorem length_le_seqEncode (l : List ℕ) : l.length ≤ seqEncode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.length_cons, seqEncode_cons]
    exact Nat.succ_le_succ (ih.trans (Nat.right_le_pair a (seqEncode l)))

theorem primrec_seqEncode : Primrec seqEncode := by
  have hfold : Primrec fun l : List ℕ ↦ l.foldr (fun a acc ↦ Nat.pair a acc + 1) 0 :=
    Primrec.list_foldr Primrec.id (Primrec.const 0) <| Primrec.to₂ <| Primrec.succ.comp <|
      Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine hfold.of_eq fun l ↦ ?_
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem primrec_seqDecode : Primrec seqDecode := by
  let g (_ : Unit) (prev : List (List ℕ)) : Option (List ℕ) :=
    Nat.casesOn prev.length (some []) fun c ↦ (prev[c.unpair.2]?).map (c.unpair.1 :: ·)
  have hg : Primrec₂ g := by
    have hidx : Primrec₂ fun (_ : Unit × List (List ℕ)) (c : ℕ) ↦ c.unpair.2 :=
      Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
    have hget : Primrec₂ fun (p : Unit × List (List ℕ)) (c : ℕ) ↦ p.2[c.unpair.2]? :=
      Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hidx
    have hcons : Primrec₂ fun (q : (Unit × List (List ℕ)) × ℕ) (l : List ℕ) ↦
        q.2.unpair.1 :: l :=
      Primrec.list_cons.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
    have hg0 := Primrec.nat_casesOn (α := Unit × List (List ℕ)) (β := Option (List ℕ))
      (Primrec.list_length.comp Primrec.snd)
      (Primrec.const (some ([] : List ℕ))) (Primrec.to₂ <| Primrec.option_map hget hcons)
    exact Primrec₂.mk <| hg0.of_eq fun ⟨_, _⟩ ↦ rfl
  have hstrong : Primrec₂ fun (_ : Unit) c ↦ seqDecode c := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) c ↦ seqDecode c) hg fun _ n ↦ ?_
    cases n with
    | zero => simp [g]
    | succ c =>
      have hlt : c.unpair.2 < c + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le c)
      simp only [g, List.length_map, List.length_range, List.getElem?_map,
        List.getElem?_range hlt, Option.map_map, Function.comp_def, Option.map_some, seqDecode_succ]
  exact hstrong.comp (Primrec.const ()) Primrec.id

/-- Finite prefix `[β 0, ..., β (n - 1)]` of a sequence `β : ℕ → ℕ`. -/
def seqPrefix (β : ℕ → ℕ) (n : ℕ) : List ℕ :=
  List.ofFn (fun i : Fin n ↦ β i)

theorem seqPrefix_def (β : ℕ → ℕ) (n : ℕ) :
    seqPrefix β n = List.ofFn (fun i : Fin n ↦ β i) := by rfl

@[simp, grind =]
theorem seqPrefix_zero (β : ℕ → ℕ) : seqPrefix β 0 = [] := by simp [seqPrefix]

@[simp, grind =]
theorem seqPrefix_length (β : ℕ → ℕ) (n : ℕ) : (seqPrefix β n).length = n := by simp [seqPrefix]

theorem seqPrefix_succ (β : ℕ → ℕ) (n : ℕ) :
    seqPrefix β (n + 1) = seqPrefix β n ++ [β n] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [seqPrefix_length] at hi₁
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi₁ with hin | rfl
  · rw [List.getElem_append_left (by simpa using hin)]
    simp only [seqPrefix_def, List.getElem_ofFn]
  · rw [List.getElem_append_right (by simp)]
    simp only [seqPrefix_length, Nat.sub_self, List.getElem_cons_zero]
    simp only [seqPrefix_def, List.getElem_ofFn]

theorem seqPrefix_take {β : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) :
    (seqPrefix β n).take m = seqPrefix β m := by
  induction n generalizing m with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp h; simp
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le h with hlt | rfl
    · have hmn : m ≤ n := Nat.lt_succ_iff.mp hlt
      rw [seqPrefix_succ, List.take_append_of_le_length (by simpa using hmn), ih hmn]
    · rw [List.take_of_length_le (by simp)]

theorem seqPrefix_getElem? {β : ℕ → ℕ} {i n : ℕ} (hi : i < n) :
    (seqPrefix β n)[i]? = some (β i) := by
  simp [seqPrefix, hi]

private lemma seqPrefix_getElem?_eq (φ : ℕ → ℕ) (L c v : ℕ)
    (hcv : (seqPrefix φ L)[c]? = some v) : φ c = v := by
  by_cases hlt : c < L
  · rw [seqPrefix_getElem? hlt, Option.some.injEq] at hcv
    exact hcv
  · have hge : (seqPrefix φ L).length ≤ c := by simpa using Nat.le_of_not_lt hlt
    simp [List.getElem?_eq_none hge] at hcv

/-- Coded finite prefix `seqEncode (seqPrefix β n)` of a sequence `β : ℕ → ℕ`. -/
def seqPrefixCode (β : ℕ → ℕ) (n : ℕ) : ℕ :=
  seqEncode (seqPrefix β n)

theorem seqPrefixCode_def (β : ℕ → ℕ) (n : ℕ) :
    seqPrefixCode β n = seqEncode (seqPrefix β n) := by rfl

@[simp, grind =]
theorem seqPrefixCode_zero (β : ℕ → ℕ) : seqPrefixCode β 0 = 0 := by simp [seqPrefixCode]

/-- Prepends `n : ℕ` to a sequence `β : ℕ → ℕ`, denoted `[n] * β` in the paper. -/
def consSeq (n : ℕ) (β : ℕ → ℕ) : ℕ → ℕ := fun i ↦ Nat.casesOn i n β

theorem consSeq_def (n : ℕ) (β : ℕ → ℕ) : consSeq n β = fun i ↦ Nat.casesOn i n β := by rfl

@[simp, grind =]
theorem consSeq_zero (n : ℕ) (β : ℕ → ℕ) : consSeq n β 0 = n := by rfl

@[simp, grind =]
theorem consSeq_succ (n : ℕ) (β : ℕ → ℕ) (i : ℕ) : consSeq n β (i + 1) = β i := by rfl

@[simp, grind =]
theorem seqPrefix_consSeq_succ (n : ℕ) (β : ℕ → ℕ) (k : ℕ) :
    seqPrefix (consSeq n β) (k + 1) = n :: seqPrefix β k := by
  simp [seqPrefix, List.ofFn_succ, consSeq]

theorem computable_consSeq {β : ℕ → ℕ} (hβ : Computable β) :
    Computable₂ (fun n k ↦ consSeq n β k) :=
  (Computable.nat_casesOn (α := ℕ × ℕ) Computable.snd Computable.fst
    (hβ.comp Computable.snd).to₂).of_eq fun ⟨_, _⟩ ↦ rfl

theorem computable_seqPrefix_comp {fn : ℕ → ℕ → ℕ} (hfn : Computable₂ fn) :
    Computable₂ (fun n k ↦ seqPrefix (fn n) k) := by
  let step (p : ℕ × ℕ) (q : ℕ × List ℕ) : List ℕ := q.2 ++ [fn p.1 q.1]
  have hstep : Computable₂ step :=
    Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hfn.comp (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd))
  have hrec : Computable fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ List ℕ) [] (fun y ih ↦ step p (y, ih)) p.2 :=
    Computable.nat_rec Computable.snd (Computable.const []) hstep
  refine hrec.of_eq fun ⟨n, k⟩ ↦ ?_
  induction k with
  | zero => simp
  | succ k ih => simp [seqPrefix_succ, ih, step]

theorem computable_seqPrefixCode_comp {fn : ℕ → ℕ → ℕ} (hfn : Computable₂ fn) :
    Computable₂ (fun n k ↦ seqPrefixCode (fn n) k) :=
  primrec_seqEncode.to_comp.comp₂ (computable_seqPrefix_comp hfn)

theorem computable_seqPrefixCode {β : ℕ → ℕ} (hβ : Computable β) :
    Computable (seqPrefixCode β) :=
  (computable_seqPrefixCode_comp (hβ.comp Computable.snd).to₂).comp
    (Computable.const 0) Computable.id

end SequenceCoding

/-! ### Section 2: Continuous Functional `k2Eval` and $K_2$ Application `k2App` -/

section KleeneSecondApp

/-- Partial continuous functional $F_\alpha(\beta)$ of Example `{examplepca}` item (2): searches
for the least `n` with `α (seqPrefixCode β n) ≠ 0` and returns `α (seqPrefixCode β n) - 1`. -/
def k2Eval (α β : ℕ → ℕ) : Part ℕ :=
  (Nat.rfind (fun n ↦ Part.some (decide (α (seqPrefixCode β n) ≠ 0)))).map fun n ↦
    α (seqPrefixCode β n) - 1

theorem k2Eval_def (α β : ℕ → ℕ) :
    k2Eval α β =
      (Nat.rfind (fun n ↦ Part.some (decide (α (seqPrefixCode β n) ≠ 0)))).map fun n ↦
        α (seqPrefixCode β n) - 1 := by rfl

theorem mem_k2Eval_iff {α β : ℕ → ℕ} {m : ℕ} :
    m ∈ k2Eval α β ↔
      ∃ n : ℕ, (∀ i < n, α (seqPrefixCode β i) = 0) ∧ α (seqPrefixCode β n) = m + 1 := by
  rw [k2Eval_def, Part.mem_map_iff]
  let p : ℕ →. Bool := fun n ↦ Part.some (decide (α (seqPrefixCode β n) ≠ 0))
  change (∃ n ∈ Nat.rfind p, α (seqPrefixCode β n) - 1 = m) ↔ _
  simp only [Nat.mem_rfind (p := p), p, Part.mem_some_iff, eq_comm (a := true),
    eq_comm (a := false), decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, not_not]
  constructor
  · rintro ⟨n, ⟨hne, h0⟩, hsub⟩
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
    rw [hk, Nat.succ_sub_one] at hsub
    exact ⟨n, fun i hi ↦ h0 hi, hk.trans (congrArg Nat.succ hsub)⟩
  · rintro ⟨n, h0, hn⟩
    exact ⟨n, ⟨fun h ↦ by simp [hn] at h, fun {i} hi ↦ h0 i hi⟩, by simp [hn]⟩

theorem k2Eval_dom_iff {α β : ℕ → ℕ} :
    (k2Eval α β).Dom ↔ ∃ n : ℕ, α (seqPrefixCode β n) ≠ 0 := by
  constructor
  · intro hdom
    obtain ⟨m, hm⟩ := Part.dom_iff_mem.mp hdom
    obtain ⟨n, _, hn⟩ := mem_k2Eval_iff.mp hm
    exact ⟨n, by simp [hn]⟩
  · rintro ⟨n, hn⟩
    obtain ⟨n₀, hn₀, _⟩ := Nat.rfind_min' (p := fun k ↦ decide (α (seqPrefixCode β k) ≠ 0))
      (decide_eq_true hn)
    exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map (fun k ↦ α (seqPrefixCode β k) - 1) hn₀⟩

theorem k2Eval_eq_some {α β : ℕ → ℕ} {n m : ℕ}
    (h0 : ∀ i < n, α (seqPrefixCode β i) = 0) (hn : α (seqPrefixCode β n) = m + 1) :
    k2Eval α β = Part.some m :=
  Part.eq_some_iff.mpr (mem_k2Eval_iff.mpr ⟨n, h0, hn⟩)

theorem partrec_k2Eval {α : ℕ → ℕ} {fn : ℕ → ℕ → ℕ}
    (hα : Computable α) (hfn : Computable₂ fn) :
    Partrec fun n ↦ k2Eval α (fn n) := by
  have hg : Computable₂ fun n k ↦ α (seqPrefixCode (fn n) k) :=
    hα.comp₂ (computable_seqPrefixCode_comp hfn)
  have hpred : Computable₂ fun n k ↦ decide (α (seqPrefixCode (fn n) k) ≠ 0) :=
    (Primrec.not.comp (Primrec.beq.comp Primrec.id (Primrec.const 0))).to_comp.comp₂ hg
  have hsub : Computable₂ fun n k ↦ α (seqPrefixCode (fn n) k) - 1 :=
    (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)).to_comp.comp₂ hg
  exact (Partrec.rfind hpred.partrec₂).map hsub

theorem partrec_k2Eval_consSeq {α β : ℕ → ℕ} (hα : Computable α) (hβ : Computable β) :
    Partrec fun n ↦ k2Eval α (consSeq n β) :=
  partrec_k2Eval hα (computable_consSeq hβ)

/-- Kleene's second partial application `α · β` on `DiscretePoset (ℕ → ℕ)`: defined iff
`F_α([n] * β)` converges for every `n : ℕ`, with `(α · β)(n) = F_α([n] * β)`. -/
@[expose]
def k2App (α β : DiscretePoset (ℕ → ℕ)) : Part (DiscretePoset (ℕ → ℕ)) where
  Dom := ∀ n : ℕ, (k2Eval α.val (consSeq n β.val)).Dom
  get h := DiscretePoset.of fun n ↦ (k2Eval α.val (consSeq n β.val)).get (h n)

theorem k2App_dom_iff {α β : DiscretePoset (ℕ → ℕ)} :
    (k2App α β).Dom ↔ ∀ n : ℕ, (k2Eval α.val (consSeq n β.val)).Dom := by rfl

@[simp, grind =]
theorem k2App_get_apply {α β : DiscretePoset (ℕ → ℕ)} (h : (k2App α β).Dom) (n : ℕ) :
    ((k2App α β).get h).val n = (k2Eval α.val (consSeq n β.val)).get (h n) := by rfl

theorem mem_k2App_get_k2Eval {α β : DiscretePoset (ℕ → ℕ)} (h : (k2App α β).Dom) (n : ℕ) :
    ((k2App α β).get h).val n ∈ k2Eval α.val (consSeq n β.val) :=
  Part.get_mem (h n)

theorem computable_k2App {α β : DiscretePoset (ℕ → ℕ)}
    (hα : Computable α.val) (hβ : Computable β.val) (h : (k2App α β).Dom) :
    Computable ((k2App α β).get h).val :=
  (partrec_k2Eval_consSeq hα hβ).of_eq_tot fun n ↦ mem_k2App_get_k2Eval h n

end KleeneSecondApp

/-! ### Section 3: Explicit Combinators `k2K` and `k2S` -/

section Combinators

/-- Explicit primitive recursive code for the $K$ combinator in $K_2$. -/
def k2K (d : ℕ) : ℕ :=
  match seqDecode d with
  | [] => 0
  | c :: rest =>
    match seqDecode c with
    | [m] => if rest.length ≤ m then 0 else rest[m]?.getD 0 + 2
    | _ => 1

theorem primrec_k2K : Primrec k2K := by
  let branch (rest : List ℕ) (m : ℕ) : ℕ :=
    if rest.length ≤ m then 0 else rest[m]?.getD 0 + 2
  have hbranch : Primrec₂ branch :=
    Primrec.ite
      (Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst) Primrec.snd)
      (Primrec.const 0)
      (Primrec.nat_add.comp
        (Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
          (Primrec.const 0))
        (Primrec.const 2))
  have htail : Primrec₂ fun (p : List ℕ × List ℕ) (mt : ℕ × List ℕ) ↦
      (List.casesOn mt.2 (branch p.1 mt.1) fun _ _ ↦ 1 : ℕ) := by
    have ht0 : Primrec fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
        (List.casesOn q.2.2 (branch q.1.1 q.2.1) fun _ _ ↦ 1 : ℕ) :=
      Primrec.list_casesOn (Primrec.snd.comp Primrec.snd)
        (hbranch.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec₂.const 1)
    exact Primrec₂.mk <| ht0.of_eq fun ⟨p, mt⟩ ↦ by cases mt.2 <;> rfl
  have hinner : Primrec₂ fun (rest : List ℕ) (lc : List ℕ) ↦
      (List.casesOn lc 1 fun m tail ↦ List.casesOn tail (branch rest m) fun _ _ ↦ 1 : ℕ) := by
    have hi0 : Primrec fun q : List ℕ × List ℕ ↦
        (List.casesOn q.2 1 fun m tail ↦ List.casesOn tail (branch q.1 m) fun _ _ ↦ 1 : ℕ) :=
      Primrec.list_casesOn Primrec.snd (Primrec.const 1) htail
    exact Primrec₂.mk <| hi0.of_eq fun ⟨rest, lc⟩ ↦ by cases lc <;> rfl
  have houter : Primrec fun l : List ℕ ↦
      (List.casesOn l 0 fun c rest ↦
        List.casesOn (seqDecode c) 1 fun m tail ↦
          List.casesOn tail (branch rest m) fun _ _ ↦ 1 : ℕ) := by
    have ho0 : Primrec fun l : List ℕ ↦
        (List.casesOn l 0 fun c rest ↦
          List.casesOn (seqDecode c) 1 fun m tail ↦
            List.casesOn tail (branch rest m) fun _ _ ↦ 1 : ℕ) :=
      Primrec.list_casesOn Primrec.id (Primrec.const 0)
        (Primrec.to₂ <| hinner.comp (Primrec.snd.comp Primrec.snd)
          (primrec_seqDecode.comp (Primrec.fst.comp Primrec.snd)))
    exact ho0.of_eq fun l ↦ by cases l <;> rfl
  refine (houter.comp primrec_seqDecode).of_eq fun d ↦ ?_
  cases h1 : seqDecode d with
  | nil => simp [k2K, h1]
  | cons c rest =>
    cases h2 : seqDecode c with
    | nil => simp [k2K, h1, h2]
    | cons m tail => cases tail <;> simp [k2K, h1, h2, branch]

theorem computable_k2K : Computable k2K := primrec_k2K.to_comp

private lemma k2Eval_k2K_non_singleton (α : ℕ → ℕ) {c : ℕ}
    (hns : ∀ m : ℕ, seqDecode c ≠ [m]) :
    k2Eval k2K (consSeq c α) = Part.some 0 := by
  refine k2Eval_eq_some (n := 1) ?_ ?_
  · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp [k2K]
  · simp only [seqPrefixCode_def, seqPrefix_consSeq_succ, seqPrefix_zero, k2K, seqDecode_seqEncode]

private lemma k2Eval_k2K_singleton (α : ℕ → ℕ) (m : ℕ) :
    k2Eval k2K (consSeq (seqEncode [m]) α) = Part.some (α m + 1) := by
  refine k2Eval_eq_some (n := m + 2) ?_ ?_
  · intro i hi
    cases i with
    | zero => simp [k2K]
    | succ k =>
      have hk : k ≤ m := Nat.lt_succ_iff.mp (Nat.lt_succ_iff.mp hi)
      simp [k2K, seqPrefixCode_def, hk]
  · rw [seqPrefixCode_def, seqPrefix_consSeq_succ, k2K, seqDecode_seqEncode]
    dsimp only
    rw [seqDecode_seqEncode]
    dsimp only
    simp only [seqPrefix_length, Nat.not_succ_le_self, ↓reduceIte,
      seqPrefix_getElem? (Nat.lt_succ_self m), Option.getD_some]

theorem k2K_dom₁ (α : DiscretePoset (ℕ → ℕ)) :
    (k2App (DiscretePoset.of k2K) α).Dom := by
  intro c
  by_cases hs : ∃ m : ℕ, seqDecode c = [m]
  · obtain ⟨m, hm⟩ := hs
    have hc : c = seqEncode [m] := by rw [← seqEncode_seqDecode c, hm]
    rw [hc, k2Eval_k2K_singleton]; exact Part.some_dom _
  · push Not at hs
    rw [k2Eval_k2K_non_singleton α.val hs]; exact Part.some_dom _

private lemma k2Eval_k2K_app₁ (α β : DiscretePoset (ℕ → ℕ)) (n : ℕ) :
    k2Eval ((k2App (DiscretePoset.of k2K) α).get (k2K_dom₁ α)).val (consSeq n β.val) =
      Part.some (α.val n) := by
  have hk₁ := k2K_dom₁ α
  have h0 : ((k2App (DiscretePoset.of k2K) α).get hk₁).val
      (seqPrefixCode (consSeq n β.val) 0) = 0 := by
    rw [k2App_get_apply, seqPrefixCode_zero]
    exact Part.get_eq_of_mem
      (Part.eq_some_iff.mp (k2Eval_k2K_non_singleton α.val (fun m h ↦ by simp at h))) (hk₁ 0)
  have h1 : ((k2App (DiscretePoset.of k2K) α).get hk₁).val
      (seqPrefixCode (consSeq n β.val) 1) = α.val n + 1 := by
    have hpc : seqPrefixCode (consSeq n β.val) 1 = seqEncode [n] := by simp [seqPrefixCode_def]
    rw [k2App_get_apply, hpc]
    exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_k2K_singleton α.val n)) _
  exact k2Eval_eq_some (fun i hi ↦ by obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; exact h0) h1

theorem k2K_dom₂ (α β : DiscretePoset (ℕ → ℕ)) :
    (k2App ((k2App (DiscretePoset.of k2K) α).get (k2K_dom₁ α)) β).Dom := by
  intro n; rw [k2Eval_k2K_app₁ α β n]; exact Part.some_dom _

theorem k2K_app (α β : DiscretePoset (ℕ → ℕ)) :
    (k2App ((k2App (DiscretePoset.of k2K) α).get (k2K_dom₁ α)) β).get (k2K_dom₂ α β) = α := by
  ext n
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_k2K_app₁ α β n)) _

private def evalPrefixStep (f : ℕ → Option ℕ) (xs : List ℕ)
    (st : Option (Option ℕ)) (i : ℕ) : Option (Option ℕ) :=
  match st with
  | some r => some r
  | none =>
    match f (seqEncode (xs.take i)) with
    | none => some none
    | some 0 => none
    | some (m + 1) => some (some m)

/-- Bounded prefix evaluation using an `Option ℕ` oracle `f` over prefixes `xs.take i` for
`i = 0, ..., xs.length`: aborts with `none` on `none`, continues on `some 0`, and halts with
`some m` on `some (m + 1)`. -/
def evalPrefixOpt (f : ℕ → Option ℕ) (xs : List ℕ) : Option ℕ :=
  ((List.range (xs.length + 1)).foldl (evalPrefixStep f xs) none).bind id

/-- Bounded prefix evaluation using a finite list `g : List ℕ` as lookup table (`g[c]?`). -/
def evalPrefix (g xs : List ℕ) : Option ℕ := evalPrefixOpt (fun c ↦ g[c]?) xs

/-- Evaluates `evalPrefix gb (k :: gs)` for consecutive `k = 0, ..., L - 1` while `isSome`. -/
def consecEval (gb gs : List ℕ) (L : ℕ) : List ℕ :=
  (((List.range L).map (fun k ↦ evalPrefix gb (k :: gs))).takeWhile Option.isSome).filterMap id

/-- Finite-prefix simulation of `(α · γ) · (β · γ)` at input `n` using prefixes `gs`, `bs`, `as`. -/
def simS (n : ℕ) (gs bs as : List ℕ) : Option ℕ :=
  let bc := consecEval bs gs gs.length
  evalPrefixOpt (fun c ↦ evalPrefix as (c :: gs)) (n :: bc)

private lemma primrec_evalPrefixOpt {α : Type*} [Primcodable α]
    {f : α → ℕ → Option ℕ} {xs : α → List ℕ} (hf : Primrec₂ f) (hxs : Primrec xs) :
    Primrec fun a ↦ evalPrefixOpt (f a) (xs a) := by
  have hstep : Primrec₂ fun (a : α) (p : Option (Option ℕ) × ℕ) ↦
      evalPrefixStep (f a) (xs a) p.1 p.2 := by
    have hnat : Primrec₂ fun (_ : α × (Option (Option ℕ) × ℕ)) (v : ℕ) ↦
        (Nat.casesOn v (none : Option (Option ℕ)) fun m ↦ some (some m) :
          Option (Option ℕ)) := by
      have hss : Primrec₂ fun (_ : (α × (Option (Option ℕ) × ℕ)) × ℕ) (m : ℕ) ↦
          some (some m) :=
        Primrec.to₂ <| (Primrec.option_some (α := Option ℕ)).comp
          ((Primrec.option_some (α := ℕ)).comp Primrec.snd)
      have hn0 : Primrec fun p : (α × (Option (Option ℕ) × ℕ)) × ℕ ↦
          (Nat.casesOn p.2 (none : Option (Option ℕ)) fun m ↦ some (some m) :
            Option (Option ℕ)) :=
        Primrec.nat_casesOn Primrec.snd (Primrec.const (none : Option (Option ℕ))) hss
      exact Primrec₂.mk <| hn0.of_eq fun ⟨_, v⟩ ↦ by cases v <;> rfl
    have hval : Primrec₂ fun (a : α) (p : Option (Option ℕ) × ℕ) ↦
        (Option.casesOn (f a (seqEncode ((xs a).take p.2))) (some (none : Option ℕ))
          (Nat.casesOn · none fun m ↦ some (some m)) : Option (Option ℕ)) := by
      have hv0 : Primrec fun q : α × (Option (Option ℕ) × ℕ) ↦
          (Option.casesOn (f q.1 (seqEncode ((xs q.1).take q.2.2))) (some (none : Option ℕ))
            (Nat.casesOn · none fun m ↦ some (some m)) : Option (Option ℕ)) :=
        Primrec.option_casesOn
          (hf.comp Primrec.fst
            (primrec_seqEncode.comp (Primrec.list_take.comp (Primrec.snd.comp Primrec.snd)
              (hxs.comp Primrec.fst))))
          (Primrec.const (some (none : Option ℕ))) hnat
      exact Primrec₂.mk <| hv0.of_eq fun ⟨a, p⟩ ↦ by
        cases f a (seqEncode ((xs a).take p.2)) <;> rfl
    have hs0 : Primrec fun q : α × (Option (Option ℕ) × ℕ) ↦
        (Option.casesOn q.2.1
          (Option.casesOn (f q.1 (seqEncode ((xs q.1).take q.2.2))) (some (none : Option ℕ))
            (Nat.casesOn · none fun m ↦ some (some m)))
          some : Option (Option ℕ)) :=
      Primrec.option_casesOn (Primrec.fst.comp Primrec.snd) hval
        (Primrec.to₂ <| Primrec.option_some.comp Primrec.snd)
    refine Primrec₂.mk <| hs0.of_eq fun ⟨a, st, i⟩ ↦ ?_
    cases st with
    | some r => rfl
    | none =>
      cases h : f a (seqEncode ((xs a).take i)) with
      | none => simp [evalPrefixStep, h]
      | some v => cases v <;> simp [evalPrefixStep, h]
  have hfold : Primrec fun a ↦
      (List.range ((xs a).length + 1)).foldl (evalPrefixStep (f a) (xs a)) none :=
    Primrec.list_foldl (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp hxs)))
      (Primrec.const none) hstep
  exact Primrec.option_bind hfold Primrec.snd.to₂

private lemma primrec₂_evalPrefix : Primrec₂ evalPrefix :=
  primrec_evalPrefixOpt (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    Primrec.snd

private lemma primrec_consecEval {α : Type*} [Primcodable α]
    {gb gs : α → List ℕ} {L : α → ℕ}
    (hgb : Primrec gb) (hgs : Primrec gs) (hL : Primrec L) :
    Primrec fun a ↦ consecEval (gb a) (gs a) (L a) := by
  have hmap : Primrec fun a ↦ (List.range (L a)).map (fun k ↦ evalPrefix (gb a) (k :: gs a)) :=
    Primrec.list_map (Primrec.list_range.comp hL)
      (primrec₂_evalPrefix.comp (hgb.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (hgs.comp Primrec.fst)))
  exact Primrec.listFilterMap ((Primrec.list_takeWhile Primrec.option_isSome).comp hmap)
    Primrec₂.right

private lemma primrec_simS {α : Type*} [Primcodable α]
    {n : α → ℕ} {gs bs as : α → List ℕ}
    (hn : Primrec n) (hgs : Primrec gs) (hbs : Primrec bs) (has : Primrec as) :
    Primrec fun a ↦ simS (n a) (gs a) (bs a) (as a) := by
  have hbc : Primrec fun a ↦ consecEval (bs a) (gs a) (gs a).length :=
    primrec_consecEval hbs hgs (Primrec.list_length.comp hgs)
  have hf : Primrec₂ fun a c ↦ evalPrefix (as a) (c :: gs a) :=
    primrec₂_evalPrefix.comp (has.comp Primrec.fst)
      (Primrec.list_cons.comp Primrec.snd (hgs.comp Primrec.fst))
  exact primrec_evalPrefixOpt hf (Primrec.list_cons.comp hn hbc)

/-- Explicit primitive recursive code for the $S$ combinator in $K_2$. -/
def k2S (e : ℕ) : ℕ :=
  match seqDecode e with
  | [] => 0
  | d :: as =>
    match seqDecode d with
    | [] => 1
    | c :: bs =>
      match seqDecode c with
      | [] => 2
      | n :: gs =>
        let L := gs.length
        if bs.length < L then 1
        else if as.length < L then 0
        else match simS n gs (bs.take L) (as.take L) with
          | none => 2
          | some m => m + 3

theorem primrec_k2S : Primrec k2S := by
  let stepSim (q : (List ℕ × List ℕ) × (ℕ × List ℕ)) : ℕ :=
    if q.1.2.length < q.2.2.length then 1
    else if q.1.1.length < q.2.2.length then 0
    else Option.casesOn (simS q.2.1 q.2.2 (q.1.2.take q.2.2.length) (q.1.1.take q.2.2.length))
      2 (· + 3)
  have hL : Primrec fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦ q.2.2.length :=
    Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)
  have hbsL : PrimrecPred fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
      q.1.2.length < q.2.2.length :=
    Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) hL
  have hasL : PrimrecPred fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
      q.1.1.length < q.2.2.length :=
    Primrec.nat_lt.comp (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst)) hL
  have hsim : Primrec fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
      simS q.2.1 q.2.2 (q.1.2.take q.2.2.length) (q.1.1.take q.2.2.length) :=
    primrec_simS (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.list_take.comp hL (Primrec.snd.comp Primrec.fst))
      (Primrec.list_take.comp hL (Primrec.fst.comp Primrec.fst))
  have hopt : Primrec fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
      (Option.casesOn (simS q.2.1 q.2.2 (q.1.2.take q.2.2.length) (q.1.1.take q.2.2.length))
        (2 : ℕ) (fun m : ℕ ↦ m + 3) : ℕ) := by
    have hadd3 : Primrec₂ fun (_ : (List ℕ × List ℕ) × (ℕ × List ℕ)) (m : ℕ) ↦ m + 3 :=
      Primrec.nat_add.comp Primrec.snd (Primrec.const 3)
    have hopt0 : Primrec fun q : (List ℕ × List ℕ) × (ℕ × List ℕ) ↦
        (Option.casesOn (simS q.2.1 q.2.2 (q.1.2.take q.2.2.length) (q.1.1.take q.2.2.length))
          (2 : ℕ) (fun m : ℕ ↦ m + 3) : ℕ) :=
      Primrec.option_casesOn hsim (Primrec.const 2) hadd3
    exact hopt0.of_eq fun q ↦ by
      cases simS q.2.1 q.2.2 (q.1.2.take q.2.2.length) (q.1.1.take q.2.2.length) <;> rfl
  have hc_step : Primrec stepSim :=
    Primrec.ite hbsL (Primrec.const 1) (Primrec.ite hasL (Primrec.const 0) hopt)
  have hd_step : Primrec₂ fun (as : List ℕ) (cbs : ℕ × List ℕ) ↦
      (List.casesOn (seqDecode cbs.1) 2 fun n gs ↦ stepSim ((as, cbs.2), (n, gs)) : ℕ) := by
    have hd0 : Primrec fun q : List ℕ × (ℕ × List ℕ) ↦
        (List.casesOn (seqDecode q.2.1) 2 fun n gs ↦ stepSim ((q.1, q.2.2), (n, gs)) : ℕ) :=
      Primrec.list_casesOn (primrec_seqDecode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const 2)
        (Primrec.to₂ <| hc_step.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd))
    exact Primrec₂.mk <| hd0.of_eq fun ⟨as, cbs⟩ ↦ by cases seqDecode cbs.1 <;> rfl
  have he_step : Primrec fun l : List ℕ ↦
      (List.casesOn l 0 fun d as ↦
        List.casesOn (seqDecode d) 1 fun c bs ↦
          List.casesOn (seqDecode c) 2 fun n gs ↦ stepSim ((as, bs), (n, gs)) : ℕ) := by
    have hd_sub : Primrec fun p : List ℕ × (ℕ × List ℕ) ↦
        (List.casesOn (seqDecode p.2.1) 1 fun c bs ↦
          List.casesOn (seqDecode c) 2 fun n gs ↦ stepSim ((p.2.2, bs), (n, gs)) : ℕ) :=
      Primrec.list_casesOn
        (primrec_seqDecode.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 1)
        (Primrec.to₂ <| hd_step.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
    have he0 : Primrec fun l : List ℕ ↦
        (List.casesOn l 0 fun d as ↦
          List.casesOn (seqDecode d) 1 fun c bs ↦
            List.casesOn (seqDecode c) 2 fun n gs ↦ stepSim ((as, bs), (n, gs)) : ℕ) :=
      Primrec.list_casesOn Primrec.id (Primrec.const 0) (Primrec.to₂ hd_sub)
    exact he0.of_eq fun l ↦ by
      cases l with
      | nil => rfl
      | cons d as => cases seqDecode d <;> rfl
  refine (he_step.comp primrec_seqDecode).of_eq fun e ↦ ?_
  cases h1 : seqDecode e with
  | nil => simp [k2S, h1]
  | cons d as =>
    cases h2 : seqDecode d with
    | nil => simp [k2S, h1, h2]
    | cons c bs =>
      cases h3 : seqDecode c with
      | nil => simp [k2S, h1, h2, h3, stepSim]
      | cons n gs =>
        simp [k2S, h1, h2, h3, stepSim]
        cases simS n gs (bs.take gs.length) (as.take gs.length) <;> rfl

theorem computable_k2S : Computable k2S := primrec_k2S.to_comp

private lemma foldl_evalPrefixStep_spec (f : ℕ → Option ℕ) (xs : List ℕ) (k : ℕ) :
    ((List.range k).foldl (evalPrefixStep f xs) none = none ↔
        ∀ i < k, f (seqEncode (xs.take i)) = some 0) ∧
      (∀ m : ℕ, (List.range k).foldl (evalPrefixStep f xs) none = some (some m) ↔
        ∃ i < k, (∀ j < i, f (seqEncode (xs.take j)) = some 0) ∧
          f (seqEncode (xs.take i)) = some (m + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range k).foldl (evalPrefixStep f xs) none
    constructor
    · constructor
      · intro hst i hi
        cases hst0 : st with
        | some r => simp [evalPrefixStep, hst0] at hst
        | none =>
          have h0 : ∀ j < k, f (seqEncode (xs.take j)) = some 0 := ih.1.mp hst0
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | hikeq
          · exact h0 i hik
          · subst hikeq
            rw [hst0, evalPrefixStep] at hst
            cases hf : f (seqEncode (xs.take i)) with
            | none => simp [hf] at hst
            | some v => cases v with
              | zero => rfl
              | succ m => simp [hf] at hst
      · intro h0
        rw [ih.1.mpr fun j hj ↦ h0 j (Nat.lt_succ_of_lt hj)]
        simp [evalPrefixStep, h0 k (Nat.lt_succ_self k)]
    · intro m
      constructor
      · intro hst
        cases hst0 : st with
        | some r =>
          simp only [evalPrefixStep, hst0, Option.some.injEq] at hst; subst hst
          obtain ⟨i, hik, h0, hi⟩ := (ih.2 m).mp hst0
          exact ⟨i, Nat.lt_succ_of_lt hik, h0, hi⟩
        | none =>
          have h0 : ∀ j < k, f (seqEncode (xs.take j)) = some 0 := ih.1.mp hst0
          simp only [evalPrefixStep, hst0] at hst
          cases hf : f (seqEncode (xs.take k)) with
          | none => simp [hf] at hst
          | some v => cases v with
            | zero => simp [hf] at hst
            | succ m' =>
              simp only [hf, Option.some.injEq] at hst; subst hst
              exact ⟨k, Nat.lt_succ_self k, h0, hf⟩
      · rintro ⟨i, hi, h0, hfi⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
        · rw [(ih.2 m).mpr ⟨i, hik, h0, hfi⟩]; rfl
        · rw [ih.1.mpr h0]; simp [evalPrefixStep, hfi]

private lemma evalPrefixOpt_eq_some_iff {f : ℕ → Option ℕ} {xs : List ℕ} {m : ℕ} :
    evalPrefixOpt f xs = some m ↔
      ∃ i ≤ xs.length, (∀ j < i, f (seqEncode (xs.take j)) = some 0) ∧
        f (seqEncode (xs.take i)) = some (m + 1) := by
  have hbind : ∀ o : Option (Option ℕ), o.bind id = some m ↔ o = some (some m) := by
    intro o; cases o <;> simp
  rw [evalPrefixOpt, hbind]
  simpa only [Nat.lt_succ_iff] using (foldl_evalPrefixStep_spec f xs (xs.length + 1)).2 m

private lemma evalPrefixOpt_mono {f₁ f₂ : ℕ → Option ℕ} {xs₁ xs₂ : List ℕ} {m : ℕ}
    (hf : ∀ c v, f₁ c = some v → f₂ c = some v) (hlen : xs₁.length ≤ xs₂.length)
    (htake : ∀ i ≤ xs₁.length, xs₂.take i = xs₁.take i)
    (h : evalPrefixOpt f₁ xs₁ = some m) :
    evalPrefixOpt f₂ xs₂ = some m := by
  obtain ⟨i, hi, h0, hfi⟩ := evalPrefixOpt_eq_some_iff.mp h
  refine evalPrefixOpt_eq_some_iff.mpr ⟨i, hi.trans hlen, fun j hj ↦ ?_, ?_⟩
  · rw [htake j (hj.le.trans hi)]; exact hf _ _ (h0 j hj)
  · rw [htake i hi]; exact hf _ _ hfi

private lemma evalPrefix_mono {γ β : ℕ → ℕ} {k L₁ L₂ m : ℕ} (hL : L₁ ≤ L₂)
    (h : evalPrefix (seqPrefix β L₁) (k :: seqPrefix γ L₁) = some m) :
    evalPrefix (seqPrefix β L₂) (k :: seqPrefix γ L₂) = some m := by
  refine evalPrefixOpt_mono (f₁ := fun c ↦ (seqPrefix β L₁)[c]?)
    (f₂ := fun c ↦ (seqPrefix β L₂)[c]?) ?_ (by simp [hL]) ?_ h
  · intro c v hcv
    have hlt : c < L₁ := by
      by_contra hge
      have hlen : (seqPrefix β L₁).length ≤ c := by simpa using Nat.le_of_not_lt hge
      rw [List.getElem?_eq_none hlen] at hcv
      cases hcv
    rw [seqPrefix_getElem? hlt] at hcv
    rw [seqPrefix_getElem? (lt_of_lt_of_le hlt hL)]; exact hcv
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      have hiL : i ≤ L₁ := by simpa using hi
      simp [seqPrefix_take (hiL.trans hL), seqPrefix_take hiL]

private lemma evalPrefix_sound {φ γ : ℕ → ℕ} {g : List ℕ} {L k m : ℕ}
    (hg : ∀ c v, g[c]? = some v → φ c = v)
    (h : evalPrefix g (k :: seqPrefix γ L) = some m) :
    m ∈ k2Eval φ (consSeq k γ) := by
  obtain ⟨i, hi, h0, hfi⟩ := evalPrefixOpt_eq_some_iff.mp h
  have hiL : i ≤ L + 1 := by simpa using hi
  have htake : ∀ t ≤ L + 1, (k :: seqPrefix γ L).take t = seqPrefix (consSeq k γ) t := by
    intro t ht
    cases t with
    | zero => simp
    | succ t => simp [seqPrefix_take (Nat.le_of_succ_le_succ ht)]
  refine mem_k2Eval_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hj0 := h0 j hj; rw [htake j (hj.le.trans hiL)] at hj0; exact hg _ _ hj0
  · rw [htake i hiL] at hfi; exact hg _ _ hfi

private lemma evalPrefix_complete {φ γ : ℕ → ℕ} {k m ib L : ℕ}
    (h0 : ∀ t < ib, φ (seqPrefixCode (consSeq k γ) t) = 0)
    (hib : φ (seqPrefixCode (consSeq k γ) ib) = m + 1)
    (hL₁ : ib ≤ L + 1) (hL₂ : ∀ t ≤ ib, seqPrefixCode (consSeq k γ) t < L) :
    evalPrefix (seqPrefix φ L) (k :: seqPrefix γ L) = some m := by
  have htake : ∀ t ≤ L + 1, (k :: seqPrefix γ L).take t = seqPrefix (consSeq k γ) t := by
    intro t ht
    cases t with
    | zero => simp
    | succ t => simp [seqPrefix_take (Nat.le_of_succ_le_succ ht)]
  refine evalPrefixOpt_eq_some_iff.mpr ⟨ib, by simpa using hL₁, fun j hj ↦ ?_, ?_⟩
  · rw [htake j (hj.le.trans hL₁), ← seqPrefixCode_def, seqPrefix_getElem? (hL₂ j hj.le)]
    exact congrArg some (h0 j hj)
  · rw [htake ib hL₁, ← seqPrefixCode_def, seqPrefix_getElem? (hL₂ ib le_rfl)]
    exact congrArg some hib

private lemma takeWhile_isSome_filterMap_spec :
    ∀ (os : List (Option ℕ)),
      let res := (os.takeWhile Option.isSome).filterMap id
      res.length ≤ os.length ∧
        (∀ (k : ℕ) (hk : k < res.length), os[k]? = some (some res[k])) ∧
        (∀ M ≤ os.length, (∀ k < M, ∃ v, os[k]? = some (some v)) → M ≤ res.length)
  | [] => by simp
  | none :: os => by
    intro res; have hres : res = [] := rfl
    refine ⟨by simp [hres], fun k hk ↦ by simp [hres] at hk, fun M _ hall ↦ ?_⟩
    cases M with
    | zero => exact Nat.zero_le _
    | succ M => obtain ⟨v, hv⟩ := hall 0 (Nat.zero_lt_succ M); simp at hv
  | some v :: os => by
    have ih := takeWhile_isSome_filterMap_spec os
    intro res
    have hres : res = v :: (os.takeWhile Option.isSome).filterMap id := by simp [res]
    refine ⟨by simp only [hres, List.length_cons]; exact Nat.succ_le_succ ih.1, fun k hk ↦ ?_,
      fun M hM hall ↦ ?_⟩
    · cases k with
      | zero => simp [hres]
      | succ k =>
        have hk' : k < ((os.takeWhile Option.isSome).filterMap id).length := by
          simp only [hres, List.length_cons] at hk; exact Nat.lt_of_succ_lt_succ hk
        simpa [hres] using ih.2.1 k hk'
    · cases M with
      | zero => exact Nat.zero_le _
      | succ M =>
        simp only [hres, List.length_cons]
        exact Nat.succ_le_succ (ih.2.2 M (Nat.le_of_succ_le_succ hM) fun k hk ↦ by
          simpa using hall (k + 1) (Nat.succ_lt_succ hk))

private lemma consecEval_sound {β γ : ℕ → ℕ} {bs gs : List ℕ} {L : ℕ}
    (hbs : ∀ c v, bs[c]? = some v → β c = v)
    (hgs : gs = seqPrefix γ gs.length)
    (hb : ∀ k, (k2Eval β (consSeq k γ)).Dom)
    (b : ℕ → ℕ) (hb_eq : ∀ k, b k = (k2Eval β (consSeq k γ)).get (hb k)) :
    ∀ k < (consecEval bs gs L).length, k < L ∧ (consecEval bs gs L)[k]! = b k := by
  have hspec := takeWhile_isSome_filterMap_spec
    ((List.range L).map (fun k ↦ evalPrefix bs (k :: gs)))
  intro k hk
  have hklen : k < L := by simpa using hk.trans_le hspec.1
  have hos := hspec.2.1 k hk
  simp only [List.getElem?_map, List.getElem?_range hklen, Option.map_some,
    Option.some.injEq] at hos
  set val := (consecEval bs gs L)[k]
  have hos' : evalPrefix bs (k :: gs) = some val := hos
  have hsound : val ∈ k2Eval β (consSeq k γ) := by
    rw [hgs] at hos'; exact evalPrefix_sound hbs hos'
  have hget : val = b k := by
    rw [hb_eq k]; exact (Part.get_eq_of_mem hsound (hb k)).symm
  refine ⟨hklen, ?_⟩
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact hget

private lemma consecEval_length_ge {gb gs : List ℕ} {L M : ℕ} (hML : M ≤ L)
    (h : ∀ k < M, (evalPrefix gb (k :: gs)).isSome) :
    M ≤ (consecEval gb gs L).length := by
  have hspec := takeWhile_isSome_filterMap_spec
    ((List.range L).map (fun k ↦ evalPrefix gb (k :: gs)))
  refine hspec.2.2 M (by simpa using hML) fun k hk ↦ ?_
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (h k hk)
  exact ⟨v, by simp [lt_of_lt_of_le hk hML, hv]⟩

private lemma consecEval_eq_seqPrefix {β γ : ℕ → ℕ} {bs gs : List ℕ} {L : ℕ}
    (hbs : ∀ c v, bs[c]? = some v → β c = v)
    (hgs : gs = seqPrefix γ gs.length)
    (hb : ∀ k, (k2Eval β (consSeq k γ)).Dom)
    (b : ℕ → ℕ) (hb_eq : ∀ k, b k = (k2Eval β (consSeq k γ)).get (hb k)) :
    consecEval bs gs L = seqPrefix b (consecEval bs gs L).length := by
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  have h := (consecEval_sound hbs hgs hb b hb_eq i hi₁).2
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at h
  simp [seqPrefix, h]

private lemma simS_sound {α β γ : ℕ → ℕ} {n L m : ℕ}
    (hα : ∀ c, (k2Eval α (consSeq c γ)).Dom) (hβ : ∀ k, (k2Eval β (consSeq k γ)).Dom)
    (a b : ℕ → ℕ) (ha_eq : ∀ c, a c = (k2Eval α (consSeq c γ)).get (hα c))
    (hb_eq : ∀ k, b k = (k2Eval β (consSeq k γ)).get (hβ k))
    (hsim : simS n (seqPrefix γ L) (seqPrefix β L) (seqPrefix α L) = some m) :
    m ∈ k2Eval a (consSeq n b) := by
  set bc := consecEval (seqPrefix β L) (seqPrefix γ L) (seqPrefix γ L).length
  have hbc : bc = seqPrefix b bc.length :=
    consecEval_eq_seqPrefix (seqPrefix_getElem?_eq β L) (by simp) hβ b hb_eq
  rw [simS] at hsim
  obtain ⟨i, hi, h0, hfi⟩ := evalPrefixOpt_eq_some_iff.mp hsim
  have hi' : i ≤ bc.length + 1 := by simpa [bc] using hi
  have htake : ∀ j ≤ bc.length + 1, (n :: bc).take j = seqPrefix (consSeq n b) j := fun j hj ↦ by
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, hbc, seqPrefix_take (Nat.le_of_succ_le_succ hj),
        seqPrefix_consSeq_succ]
  refine mem_k2Eval_iff.mpr ⟨i, fun j hj ↦ ?_, ?_⟩
  · have hj0 := h0 j hj; rw [htake j (hj.le.trans hi')] at hj0
    rw [ha_eq, seqPrefixCode_def]
    exact Part.get_eq_of_mem (evalPrefix_sound (seqPrefix_getElem?_eq α L) hj0) (hα _)
  · rw [htake i hi'] at hfi
    rw [ha_eq, seqPrefixCode_def]
    exact Part.get_eq_of_mem (evalPrefix_sound (seqPrefix_getElem?_eq α L) hfi) (hα _)

private lemma k2Eval_k2S_zero (α : ℕ → ℕ) :
    k2Eval k2S (consSeq 0 α) = Part.some 0 := by
  refine k2Eval_eq_some (n := 1) ?_ (by simp [k2S, seqPrefixCode_def])
  intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp [k2S]

private lemma k2Eval_k2S_cons_zero (α : ℕ → ℕ) (bs : List ℕ) :
    k2Eval k2S (consSeq (seqEncode (0 :: bs)) α) = Part.some 1 := by
  refine k2Eval_eq_some (n := 1) ?_ (by simp [k2S, seqPrefixCode_def])
  intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp [k2S]

private lemma k2Eval_k2S_short (α : ℕ → ℕ) (n : ℕ) (gs bs : List ℕ) (hbs : bs.length < gs.length) :
    k2Eval k2S (consSeq (seqEncode (seqEncode (n :: gs) :: bs)) α) = Part.some 0 := by
  refine k2Eval_eq_some (n := 1) ?_ (by simp [k2S, seqPrefixCode_def, hbs])
  intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; simp [k2S]

private lemma k2Eval_k2S_long_none (α : ℕ → ℕ) (n : ℕ) (gs bs : List ℕ)
    (hbs : gs.length ≤ bs.length)
    (hnone : simS n gs (bs.take gs.length) (seqPrefix α gs.length) = none) :
    k2Eval k2S (consSeq (seqEncode (seqEncode (n :: gs) :: bs)) α) = Part.some 1 := by
  have hnb : ¬ bs.length < gs.length := Nat.not_lt.mpr hbs
  have htake : (seqPrefix α gs.length).take gs.length = seqPrefix α gs.length :=
    List.take_of_length_le (by simp)
  refine k2Eval_eq_some (n := gs.length + 1) ?_ ?_
  · intro i hi
    cases i with
    | zero => simp [k2S]
    | succ k => simp [k2S, seqPrefixCode_def, hnb, Nat.lt_of_succ_lt_succ hi]
  · simp [k2S, seqPrefixCode_def, hnb, htake, hnone]

private lemma k2Eval_k2S_long_some (α : ℕ → ℕ) (n : ℕ) (gs bs : List ℕ) {m : ℕ}
    (hbs : gs.length ≤ bs.length)
    (hsome : simS n gs (bs.take gs.length) (seqPrefix α gs.length) = some m) :
    k2Eval k2S (consSeq (seqEncode (seqEncode (n :: gs) :: bs)) α) = Part.some (m + 2) := by
  have hnb : ¬ bs.length < gs.length := Nat.not_lt.mpr hbs
  have htake : (seqPrefix α gs.length).take gs.length = seqPrefix α gs.length :=
    List.take_of_length_le (by simp)
  refine k2Eval_eq_some (n := gs.length + 1) ?_ ?_
  · intro i hi
    cases i with
    | zero => simp [k2S]
    | succ k => simp [k2S, seqPrefixCode_def, hnb, Nat.lt_of_succ_lt_succ hi]
  · simp [k2S, seqPrefixCode_def, hnb, htake, hsome]

theorem k2S_dom₁ (α : DiscretePoset (ℕ → ℕ)) :
    (k2App (DiscretePoset.of k2S) α).Dom := by
  intro d
  cases hd : seqDecode d with
  | nil =>
    rw [show d = 0 from by rw [← seqEncode_seqDecode d, hd, seqEncode_nil], k2Eval_k2S_zero]
    exact Part.some_dom _
  | cons c bs =>
    have hdc : d = seqEncode (c :: bs) := by rw [← seqEncode_seqDecode d, hd]
    cases hc : seqDecode c with
    | nil =>
      rw [hdc, show c = 0 from by rw [← seqEncode_seqDecode c, hc, seqEncode_nil],
        k2Eval_k2S_cons_zero]
      exact Part.some_dom _
    | cons n gs =>
      rw [hdc, show c = seqEncode (n :: gs) from by rw [← seqEncode_seqDecode c, hc]]
      by_cases hbs : bs.length < gs.length
      · rw [k2Eval_k2S_short α.val n gs bs hbs]; exact Part.some_dom _
      · have hge : gs.length ≤ bs.length := Nat.le_of_not_lt hbs
        cases hsim : simS n gs (bs.take gs.length) (seqPrefix α.val gs.length) with
        | none => rw [k2Eval_k2S_long_none α.val n gs bs hge hsim]; exact Part.some_dom _
        | some m => rw [k2Eval_k2S_long_some α.val n gs bs hge hsim]; exact Part.some_dom _

private lemma s1_zero (α : DiscretePoset (ℕ → ℕ)) :
    ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val 0 = 0 := by
  rw [k2App_get_apply]; exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_k2S_zero α.val)) _

private lemma s1_cons_zero (α : DiscretePoset (ℕ → ℕ)) (bs : List ℕ) :
    ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val (seqEncode (0 :: bs)) = 1 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_k2S_cons_zero α.val bs)) _

private lemma s1_short (α : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs bs : List ℕ)
    (hbs : bs.length < gs.length) :
    ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val
      (seqEncode (seqEncode (n :: gs) :: bs)) = 0 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_k2S_short α.val n gs bs hbs)) _

private lemma s1_long_none (α : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs bs : List ℕ)
    (hbs : gs.length ≤ bs.length)
    (hnone : simS n gs (bs.take gs.length) (seqPrefix α.val gs.length) = none) :
    ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val
      (seqEncode (seqEncode (n :: gs) :: bs)) = 1 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem
    (Part.eq_some_iff.mp (k2Eval_k2S_long_none α.val n gs bs hbs hnone)) _

private lemma s1_long_some (α : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs bs : List ℕ) {m : ℕ}
    (hbs : gs.length ≤ bs.length)
    (hsome : simS n gs (bs.take gs.length) (seqPrefix α.val gs.length) = some m) :
    ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val
      (seqEncode (seqEncode (n :: gs) :: bs)) = m + 2 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem
    (Part.eq_some_iff.mp (k2Eval_k2S_long_some α.val n gs bs hbs hsome)) _

private lemma k2Eval_s1_zero (α β : DiscretePoset (ℕ → ℕ)) :
    k2Eval ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val (consSeq 0 β.val) =
      Part.some 0 := by
  refine k2Eval_eq_some (n := 1) ?_ ?_
  · intro i hi; obtain rfl : i = 0 := Nat.lt_one_iff.mp hi; rw [seqPrefixCode_zero, s1_zero]
  · have hpc : seqPrefixCode (consSeq 0 β.val) 1 = seqEncode [0] := by simp [seqPrefixCode_def]
    rw [hpc]; exact s1_cons_zero α []

private lemma k2Eval_s1_cons_none (α β : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs : List ℕ)
    (hnone : simS n gs (seqPrefix β.val gs.length) (seqPrefix α.val gs.length) = none) :
    k2Eval ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val
      (consSeq (seqEncode (n :: gs)) β.val) = Part.some 0 := by
  have htake : (seqPrefix β.val gs.length).take gs.length = seqPrefix β.val gs.length :=
    List.take_of_length_le (by simp)
  refine k2Eval_eq_some (n := gs.length + 1) ?_ ?_
  · intro i hi
    cases i with
    | zero => rw [seqPrefixCode_zero, s1_zero]
    | succ k =>
      simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
      exact s1_short α n gs (seqPrefix β.val k) (by simpa using Nat.lt_of_succ_lt_succ hi)
  · simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
    exact s1_long_none α n gs (seqPrefix β.val gs.length) (by simp) (by rw [htake]; exact hnone)

private lemma k2Eval_s1_cons_some (α β : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs : List ℕ) {m : ℕ}
    (hsome : simS n gs (seqPrefix β.val gs.length) (seqPrefix α.val gs.length) = some m) :
    k2Eval ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)).val
      (consSeq (seqEncode (n :: gs)) β.val) = Part.some (m + 1) := by
  have htake : (seqPrefix β.val gs.length).take gs.length = seqPrefix β.val gs.length :=
    List.take_of_length_le (by simp)
  refine k2Eval_eq_some (n := gs.length + 1) ?_ ?_
  · intro i hi
    cases i with
    | zero => rw [seqPrefixCode_zero, s1_zero]
    | succ k =>
      simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
      exact s1_short α n gs (seqPrefix β.val k) (by simpa using Nat.lt_of_succ_lt_succ hi)
  · simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
    exact s1_long_some α n gs (seqPrefix β.val gs.length) (by simp) (by rw [htake]; exact hsome)

theorem k2S_dom₂ (α β : DiscretePoset (ℕ → ℕ)) :
    (k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).Dom := by
  intro c
  cases hc : seqDecode c with
  | nil =>
    rw [show c = 0 from by rw [← seqEncode_seqDecode c, hc, seqEncode_nil], k2Eval_s1_zero]
    exact Part.some_dom _
  | cons n gs =>
    rw [show c = seqEncode (n :: gs) from by rw [← seqEncode_seqDecode c, hc]]
    cases hsim : simS n gs (seqPrefix β.val gs.length) (seqPrefix α.val gs.length) with
    | none => rw [k2Eval_s1_cons_none α β n gs hsim]; exact Part.some_dom _
    | some m => rw [k2Eval_s1_cons_some α β n gs hsim]; exact Part.some_dom _

private lemma s2_zero (α β : DiscretePoset (ℕ → ℕ)) :
    ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
      (k2S_dom₂ α β)).val 0 = 0 := by
  rw [k2App_get_apply]; exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_s1_zero α β)) _

private lemma s2_cons_none (α β : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs : List ℕ)
    (hnone : simS n gs (seqPrefix β.val gs.length) (seqPrefix α.val gs.length) = none) :
    ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
      (k2S_dom₂ α β)).val (seqEncode (n :: gs)) = 0 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_s1_cons_none α β n gs hnone)) _

private lemma s2_cons_some (α β : DiscretePoset (ℕ → ℕ)) (n : ℕ) (gs : List ℕ) {m : ℕ}
    (hsome : simS n gs (seqPrefix β.val gs.length) (seqPrefix α.val gs.length) = some m) :
    ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
      (k2S_dom₂ α β)).val (seqEncode (n :: gs)) = m + 1 := by
  rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2Eval_s1_cons_some α β n gs hsome)) _

private lemma exists_forall_lt_of_mono {M : ℕ} {P : ℕ → ℕ → Prop}
    (hmono : ∀ k < M, ∀ ⦃L L'⦄, L ≤ L' → P k L → P k L')
    (hex : ∀ k < M, ∃ L, P k L) : ∃ L, ∀ k < M, P k L := by
  induction M with
  | zero => exact ⟨0, fun _ hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | succ M ih =>
    obtain ⟨L₁, hL₁⟩ := ih (fun k hk L L' hLL' ↦ hmono k (Nat.lt_succ_of_lt hk) hLL')
      (fun k hk ↦ hex k (Nat.lt_succ_of_lt hk))
    obtain ⟨L₂, hL₂⟩ := hex M (Nat.lt_succ_self M)
    refine ⟨max L₁ L₂, fun k hk ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk' | hkeq
    · exact hmono k hk (le_max_left L₁ L₂) (hL₁ k hk')
    · subst hkeq; exact hmono k (Nat.lt_succ_self k) (le_max_right L₁ L₂) hL₂

private lemma exists_evalPrefix_complete {φ γ : ℕ → ℕ} (k : ℕ)
    (hdom : (k2Eval φ (consSeq k γ)).Dom) :
    ∃ L, evalPrefix (seqPrefix φ L) (k :: seqPrefix γ L) =
      some ((k2Eval φ (consSeq k γ)).get hdom) := by
  obtain ⟨ib, h0, hib⟩ := mem_k2Eval_iff.mp (Part.get_mem hdom)
  obtain ⟨B, hB⟩ := exists_forall_lt_of_mono
    (M := ib + 1) (P := fun t L ↦ seqPrefixCode (consSeq k γ) t < L)
    (fun _ _ _ _ hLL' htL ↦ lt_of_lt_of_le htL hLL')
    (fun t _ ↦ ⟨seqPrefixCode (consSeq k γ) t + 1, Nat.lt_succ_self _⟩)
  exact ⟨max ib B, evalPrefix_complete h0 hib (le_trans (le_max_left ib B) (Nat.le_succ _))
    fun t ht ↦ lt_of_lt_of_le (hB t (Nat.lt_succ_iff.mpr ht)) (le_max_right ib B)⟩

private lemma exists_simS_complete {α β γ : DiscretePoset (ℕ → ℕ)}
    (hαγ : (k2App α γ).Dom) (hβγ : (k2App β γ).Dom)
    (hαβγ : (k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).Dom) (n : ℕ) :
    ∃ L, simS n (seqPrefix γ.val L) (seqPrefix β.val L) (seqPrefix α.val L) =
      some (((k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).get hαβγ).val n) := by
  set a := (k2App α γ).get hαγ
  set b := (k2App β γ).get hβγ
  obtain ⟨ia, ha0, haia⟩ := mem_k2Eval_iff.mp (mem_k2App_get_k2Eval hαβγ n)
  obtain ⟨L₁, hL₁⟩ := exists_forall_lt_of_mono (M := ia)
    (P := fun k L ↦ evalPrefix (seqPrefix β.val L) (k :: seqPrefix γ.val L) = some (b.val k))
    (fun _ _ _ _ hLL' h ↦ evalPrefix_mono hLL' h) fun k _ ↦ exists_evalPrefix_complete k (hβγ k)
  obtain ⟨L₂, hL₂⟩ := exists_forall_lt_of_mono (M := ia + 1)
    (P := fun j L ↦ evalPrefix (seqPrefix α.val L)
      (seqPrefixCode (consSeq n b.val) j :: seqPrefix γ.val L) =
        some (a.val (seqPrefixCode (consSeq n b.val) j)))
    (fun _ _ _ _ hLL' h ↦ evalPrefix_mono hLL' h)
    fun j _ ↦ exists_evalPrefix_complete (seqPrefixCode (consSeq n b.val) j) (hαγ _)
  set L := max ia (max L₁ L₂)
  have hbL : ∀ k < ia, evalPrefix (seqPrefix β.val L) (k :: seqPrefix γ.val L) = some (b.val k) :=
    fun k hk ↦ evalPrefix_mono (le_trans (le_max_left _ _) (le_max_right _ _)) (hL₁ k hk)
  have haL : ∀ j ≤ ia, evalPrefix (seqPrefix α.val L)
      (seqPrefixCode (consSeq n b.val) j :: seqPrefix γ.val L) =
        some (a.val (seqPrefixCode (consSeq n b.val) j)) :=
    fun j hj ↦ evalPrefix_mono (le_trans (le_max_right _ _) (le_max_right _ _))
      (hL₂ j (Nat.lt_succ_iff.mpr hj))
  refine ⟨L, ?_⟩
  rw [simS]
  set bc := consecEval (seqPrefix β.val L) (seqPrefix γ.val L) (seqPrefix γ.val L).length
  have hiaL : ia ≤ L := le_max_left ia (max L₁ L₂)
  have hbc_len : ia ≤ bc.length :=
    consecEval_length_ge (by simpa using hiaL) fun k hk ↦ by
      rw [hbL k hk]; rfl
  have hbc_eq : bc = seqPrefix b.val bc.length :=
    consecEval_eq_seqPrefix (seqPrefix_getElem?_eq β.val L) (by simp) hβγ b.val (fun _ ↦ rfl)
  have htake : ∀ j ≤ ia, (n :: bc).take j = seqPrefix (consSeq n b.val) j := fun j hj ↦ by
    cases j with
    | zero => simp
    | succ j =>
      rw [List.take_succ_cons, hbc_eq, seqPrefix_take (Nat.le_of_succ_le (hj.trans hbc_len)),
        seqPrefix_consSeq_succ]
  refine evalPrefixOpt_eq_some_iff.mpr ⟨ia, by simpa using Nat.le_succ_of_le hbc_len, ?_, ?_⟩
  · intro j hj; rw [htake j hj.le]; exact (haL j hj.le).trans (congrArg some (ha0 j hj))
  · rw [htake ia le_rfl]; exact (haL ia le_rfl).trans (congrArg some haia)

private lemma k2S_eval_eq_some {α β γ : DiscretePoset (ℕ → ℕ)}
    (hαγ : (k2App α γ).Dom) (hβγ : (k2App β γ).Dom)
    (hαβγ : (k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).Dom) (n : ℕ) :
    k2Eval ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
        (k2S_dom₂ α β)).val (consSeq n γ.val) =
      Part.some (((k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).get hαβγ).val n) := by
  set a := (k2App α γ).get hαγ
  set b := (k2App β γ).get hβγ
  set m := ((k2App a b).get hαβγ).val n
  have hm : m ∈ k2Eval a.val (consSeq n b.val) := mem_k2App_get_k2Eval hαβγ n
  obtain ⟨L_ex, hL_ex⟩ := exists_simS_complete hαγ hβγ hαβγ n
  let P : ℕ → Prop := fun L ↦
    (simS n (seqPrefix γ.val L) (seqPrefix β.val L) (seqPrefix α.val L)).isSome
  classical
  have hexP : ∃ L, P L := ⟨L_ex, by simp [P, hL_ex]⟩
  let L₀ := Nat.find hexP
  obtain ⟨m', hm'⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hexP)
  have hm_eq : m' = m := Part.mem_unique
    (simS_sound hαγ hβγ a.val b.val (fun _ ↦ rfl) (fun _ ↦ rfl) hm') hm
  subst hm_eq
  refine k2Eval_eq_some (n := L₀ + 1) ?_ ?_
  · intro i hi
    cases i with
    | zero => rw [seqPrefixCode_zero, s2_zero]
    | succ L =>
      have hnone : simS n (seqPrefix γ.val L) (seqPrefix β.val L) (seqPrefix α.val L) = none :=
        Option.not_isSome_iff_eq_none.mp (Nat.find_min hexP (Nat.lt_of_succ_lt_succ hi))
      simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
      exact s2_cons_none α β n (seqPrefix γ.val L) (by simpa using hnone)
  · simp only [seqPrefixCode_def, seqPrefix_consSeq_succ]
    exact s2_cons_some α β n (seqPrefix γ.val L₀) (by simpa using hm')

theorem k2S_app_dom {α β γ : DiscretePoset (ℕ → ℕ)}
    (hαγ : (k2App α γ).Dom) (hβγ : (k2App β γ).Dom)
    (hαβγ : (k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).Dom) :
    (k2App ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
      (k2S_dom₂ α β)) γ).Dom := fun n ↦ by
  rw [k2S_eval_eq_some hαγ hβγ hαβγ n]; exact Part.some_dom _

theorem k2S_app_eq {α β γ : DiscretePoset (ℕ → ℕ)}
    (hαγ : (k2App α γ).Dom) (hβγ : (k2App β γ).Dom)
    (hαβγ : (k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).Dom) :
    (k2App ((k2App ((k2App (DiscretePoset.of k2S) α).get (k2S_dom₁ α)) β).get
        (k2S_dom₂ α β)) γ).get (k2S_app_dom hαγ hβγ hαβγ) =
      (k2App ((k2App α γ).get hαγ) ((k2App β γ).get hβγ)).get hαβγ := by
  ext n; rw [k2App_get_apply]
  exact Part.get_eq_of_mem (Part.eq_some_iff.mp (k2S_eval_eq_some hαγ hβγ hαβγ n)) _

end Combinators

/-! ### Section 4: Absolute and Relative $K_2$ PCAs and Arrow Algebras -/

section KleeneSecondPCAs

/-- Partial applicative poset structure on `DiscretePoset (ℕ → ℕ)` for Kleene's second algebra
$K_2$ with application `k2App`. -/
@[expose, instance_reducible]
def kleeneSecondPAP : PartialApplicativePoset (DiscretePoset (ℕ → ℕ)) where
  app := k2App
  app_dom_mono ha hb h' := by
    obtain rfl := DiscretePoset.le_iff.mp ha
    obtain rfl := DiscretePoset.le_iff.mp hb
    exact h'
  app_get_le ha hb _ := by
    obtain rfl := DiscretePoset.le_iff.mp ha
    obtain rfl := DiscretePoset.le_iff.mp hb
    exact le_rfl

/-- Kleene's second algebra $K_2$ as an absolute discrete PCA on `DiscretePoset (ℕ → ℕ)`
(Example `{examplepca}` item (2)). -/
@[expose, instance_reducible]
def kleeneSecondPCA : PartialCombinatoryAlgebra (DiscretePoset (ℕ → ℕ)) where
  toPartialApplicativePoset := kleeneSecondPAP
  filter := Set.univ
  isFilter := @isApplicativeFilter_univ _ kleeneSecondPAP
  kComb := DiscretePoset.of k2K
  sComb := DiscretePoset.of k2S
  kComb_mem := Set.mem_univ _
  sComb_mem := Set.mem_univ _
  kComb_dom₁ := k2K_dom₁
  kComb_dom₂ := k2K_dom₂
  kComb_app := k2K_app
  sComb_dom₁ := k2S_dom₁
  sComb_dom₂ := k2S_dom₂
  sComb_app_dom := k2S_app_dom
  sComb_app_le hac hbc habc := DiscretePoset.le_iff.mpr (k2S_app_eq hac hbc habc)

@[simp, grind =]
theorem kleeneSecondPCA_app (α β : DiscretePoset (ℕ → ℕ)) :
    @app (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset α β = k2App α β := by
  rfl

@[simp, grind =]
theorem kleeneSecondPCA_filter :
    (kleeneSecondPCA.filter : Set (DiscretePoset (ℕ → ℕ))) = Set.univ := by rfl

/-- Kleene's second algebra $K_2$ as a relative discrete PCA on `DiscretePoset (ℕ → ℕ)` whose
distinguished filter consists of total computable functions (Example `{examplepca}` item (2)). -/
@[expose, instance_reducible]
def kleeneSecondRelPCA : PartialCombinatoryAlgebra (DiscretePoset (ℕ → ℕ)) where
  toPartialApplicativePoset := kleeneSecondPAP
  filter := { α : DiscretePoset (ℕ → ℕ) | Computable α.val }
  isFilter := (@isApplicativeFilter_iff _ kleeneSecondPAP).mpr
    ⟨fun {α β} h hα hβ ↦ computable_k2App hα hβ h,
      fun {α β} hab hα ↦ by obtain rfl := DiscretePoset.le_iff.mp hab; exact hα⟩
  kComb := DiscretePoset.of k2K
  sComb := DiscretePoset.of k2S
  kComb_mem := computable_k2K
  sComb_mem := computable_k2S
  kComb_dom₁ := k2K_dom₁
  kComb_dom₂ := k2K_dom₂
  kComb_app := k2K_app
  sComb_dom₁ := k2S_dom₁
  sComb_dom₂ := k2S_dom₂
  sComb_app_dom := k2S_app_dom
  sComb_app_le hac hbc habc := DiscretePoset.le_iff.mpr (k2S_app_eq hac hbc habc)

@[grind =]
theorem kleeneSecondRelPCA_app (α β : DiscretePoset (ℕ → ℕ)) :
    @app (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset α β =
      k2App α β := by rfl

@[simp, grind =]
theorem kleeneSecondRelPCA_filter :
    (kleeneSecondRelPCA.filter : Set (DiscretePoset (ℕ → ℕ))) =
      { α : DiscretePoset (ℕ → ℕ) | Computable α.val } := by rfl

/-- The absolute Kleene second algebra `kleeneSecondPCA` is discrete. -/
theorem kleeneSecondPCA_isDiscrete :
    @IsDiscrete (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset :=
  isDiscrete_discretePoset _ rfl

/-- The absolute Kleene second algebra `kleeneSecondPCA` has filter `Set.univ`. -/
theorem kleeneSecondPCA_isAbsolute : IsAbsoluteFilter kleeneSecondPCA.filter := by
  rw [isAbsoluteFilter_iff, kleeneSecondPCA_filter]

private theorem k2App_const_zero_not_dom (β : DiscretePoset (ℕ → ℕ)) :
    ¬ (k2App (DiscretePoset.of (fun _ : ℕ ↦ 0)) β).Dom := by
  intro hdom
  obtain ⟨k, hk⟩ := k2Eval_dom_iff.mp (hdom 0)
  exact hk rfl

/-- The absolute Kleene second algebra `kleeneSecondPCA` is strictly partial (`¬ IsTotal`). -/
theorem not_isTotal_kleeneSecondPCA :
    ¬ @IsTotal (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset := by
  intro htot
  rw [@isTotal_iff (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset] at htot
  have h := htot (DiscretePoset.of (fun _ ↦ 0)) (DiscretePoset.of (fun _ ↦ 0))
  rw [kleeneSecondPCA_app] at h
  exact k2App_const_zero_not_dom _ h

/-- The combinators $K$ and $S$ of `kleeneSecondPCA` are distinct. -/
theorem kleeneSecondPCA_kComb_ne_sComb :
    kleeneSecondPCA.kComb ≠ kleeneSecondPCA.sComb :=
  @PartialCombinatoryAlgebra.kComb_ne_sComb (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA inferInstance

/-- The relative Kleene second algebra `kleeneSecondRelPCA` is discrete. -/
theorem kleeneSecondRelPCA_isDiscrete :
    @IsDiscrete (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset :=
  isDiscrete_discretePoset _ rfl

private noncomputable def diagonalNonComputable (n : ℕ) : ℕ := by
  classical
  exact if 0 ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) n then 1 else 0

private theorem not_computable_diagonalNonComputable : ¬ Computable diagonalNonComputable := by
  classical
  intro hc
  obtain ⟨c, hceval⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc)
  let n : ℕ := Encodable.encode c
  have heval : Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) n =
      Part.some (diagonalNonComputable n) := by
    simpa [n] using congrFun hceval n
  by_cases hmem : 0 ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) n
  · have hval : diagonalNonComputable n = 1 := by
      dsimp only [diagonalNonComputable]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    rw [heval, Part.mem_some_iff, hval] at hmem
    exact Nat.zero_ne_one hmem
  · have hval : diagonalNonComputable n = 0 := by
      dsimp only [diagonalNonComputable]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    rw [heval, Part.mem_some_iff, hval] at hmem
    exact hmem rfl

/-- The relative Kleene second algebra `kleeneSecondRelPCA` is not absolute, witnessed by a
diagonal non-computable sequence. -/
theorem not_isAbsolute_kleeneSecondRelPCA : ¬ IsAbsoluteFilter kleeneSecondRelPCA.filter := by
  intro habs
  rw [isAbsoluteFilter_iff, kleeneSecondRelPCA_filter] at habs
  have hmem : DiscretePoset.of diagonalNonComputable ∈
      { α : DiscretePoset (ℕ → ℕ) | Computable α.val } := by
    rw [habs]; exact Set.mem_univ _
  exact not_computable_diagonalNonComputable hmem

/-- The relative Kleene second algebra `kleeneSecondRelPCA` is strictly partial (`¬ IsTotal`). -/
theorem not_isTotal_kleeneSecondRelPCA :
    ¬ @IsTotal (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset := by
  intro htot
  rw [@isTotal_iff (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset] at htot
  have h := htot (DiscretePoset.of (fun _ ↦ 0)) (DiscretePoset.of (fun _ ↦ 0))
  rw [kleeneSecondRelPCA_app] at h
  exact k2App_const_zero_not_dom _ h

/-- The combinators $K$ and $S$ of `kleeneSecondRelPCA` are distinct. -/
theorem kleeneSecondRelPCA_kComb_ne_sComb :
    kleeneSecondRelPCA.kComb ≠ kleeneSecondRelPCA.sComb :=
  @PartialCombinatoryAlgebra.kComb_ne_sComb (DiscretePoset (ℕ → ℕ))
    kleeneSecondRelPCA inferInstance

/-- Downset arrow algebra induced by the absolute Kleene second PCA `kleeneSecondPCA`. -/
@[expose] def kleeneSecondArrowAlgebra : ArrowAlgebra.{0} :=
  @pcaArrowAlgebra (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA

/-- PER arrow algebra induced by the absolute Kleene second PCA `kleeneSecondPCA`. -/
@[expose] def kleeneSecondPERArrowAlgebra : ArrowAlgebra.{0} :=
  @perArrowAlgebra (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA

/-- Downset arrow algebra induced by the relative Kleene second PCA `kleeneSecondRelPCA`. -/
@[expose] def kleeneSecondRelArrowAlgebra : ArrowAlgebra.{0} :=
  @pcaArrowAlgebra (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA

/-- PER arrow algebra induced by the relative Kleene second PCA `kleeneSecondRelPCA`. -/
@[expose] def kleeneSecondRelPERArrowAlgebra : ArrowAlgebra.{0} :=
  @perArrowAlgebra (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA

/-- Non-vacuity witness: both absolute and relative Kleene second PCAs yield concrete nontrivial,
discrete, strictly partial downset and PER arrow algebras that are join-compatible and binary
implicative. -/
theorem exists_kleeneSecond_arrowAlgebras :
    (Nontrivial (DiscretePoset (ℕ → ℕ)) ∧
      @IsDiscrete (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset ∧
      ¬ @IsTotal (DiscretePoset (ℕ → ℕ)) kleeneSecondPCA.toPartialApplicativePoset ∧
      IsAbsoluteFilter kleeneSecondPCA.filter ∧
      kleeneSecondArrowAlgebra.toArrowStructure.IsCompatibleWithJoins ∧
      kleeneSecondArrowAlgebra.toArrowStructure.IsBinaryImplicative ∧
      kleeneSecondPERArrowAlgebra.toArrowStructure.IsCompatibleWithJoins ∧
      kleeneSecondPERArrowAlgebra.toArrowStructure.IsBinaryImplicative) ∧
    (Nontrivial (DiscretePoset (ℕ → ℕ)) ∧
      @IsDiscrete (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset ∧
      ¬ @IsTotal (DiscretePoset (ℕ → ℕ)) kleeneSecondRelPCA.toPartialApplicativePoset ∧
      ¬ IsAbsoluteFilter kleeneSecondRelPCA.filter ∧
      kleeneSecondRelArrowAlgebra.toArrowStructure.IsCompatibleWithJoins ∧
      kleeneSecondRelArrowAlgebra.toArrowStructure.IsBinaryImplicative ∧
      kleeneSecondRelPERArrowAlgebra.toArrowStructure.IsCompatibleWithJoins ∧
      kleeneSecondRelPERArrowAlgebra.toArrowStructure.IsBinaryImplicative) := by
  refine ⟨⟨inferInstance, kleeneSecondPCA_isDiscrete, not_isTotal_kleeneSecondPCA,
      kleeneSecondPCA_isAbsolute, ?_, ?_, ?_, ?_⟩,
    ⟨inferInstance, kleeneSecondRelPCA_isDiscrete, not_isTotal_kleeneSecondRelPCA,
      not_isAbsolute_kleeneSecondRelPCA, ?_, ?_, ?_, ?_⟩⟩
  · exact @pcaArrowStructure_isCompatibleWithJoins (DiscretePoset (ℕ → ℕ))
      kleeneSecondPCA.toPartialApplicativePoset
  · exact @pcaArrowStructure_isBinaryImplicative (DiscretePoset (ℕ → ℕ))
      kleeneSecondPCA.toPartialApplicativePoset
  · exact @perArrowStructure_isCompatibleWithJoins (DiscretePoset (ℕ → ℕ))
      kleeneSecondPCA.toPartialApplicativePoset
  · exact @perArrowStructure_isBinaryImplicative (DiscretePoset (ℕ → ℕ))
      kleeneSecondPCA.toPartialApplicativePoset
  · exact @pcaArrowStructure_isCompatibleWithJoins (DiscretePoset (ℕ → ℕ))
      kleeneSecondRelPCA.toPartialApplicativePoset
  · exact @pcaArrowStructure_isBinaryImplicative (DiscretePoset (ℕ → ℕ))
      kleeneSecondRelPCA.toPartialApplicativePoset
  · exact @perArrowStructure_isCompatibleWithJoins (DiscretePoset (ℕ → ℕ))
      kleeneSecondRelPCA.toPartialApplicativePoset
  · exact @perArrowStructure_isBinaryImplicative (DiscretePoset (ℕ → ℕ))
      kleeneSecondRelPCA.toPartialApplicativePoset

end KleeneSecondPCAs

end Papers.arxiv_2308_14096
