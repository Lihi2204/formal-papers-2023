module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Vereshchagin, "On information
   content in certain objects", arXiv:2307.04530 (v1), https://arxiv.org/abs/2307.04530v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.KolmogorovComplexity.TotalComplexity

/-!
# Ten Algorithmic-Information Objects and Paired Binary-String Encodings

This module formalizes Section 1 and Section 2 object definitions from Nikolay Vereshchagin,
*"On information content in certain objects"* (`arXiv:2307.04530v1`), together with their canonical
binary-string pairing and basic API:

- Canonical primitive-recursive binary-string pairing `encodeObj` and decoders (`decodeObjNat`,
  `decodeObjVal`, `decodeObj`), together with `exists_totalComplexityCond_encodeObj_le`.
- The 10 algorithmic-information objects at level $n \in \mathbb{N}$ relative to a programming
  language $U$ (and Kleene code $c$ with $U = \mathrm{evalPlainCode}\ c$):
  `maxSimpleNat` ($B^U_n$), `busyBeaverTime` ($BB^c_n$), `longestRunningProg` ($T^c_n$),
  `simpleWordsWithComplexity` ($LC^U_n$), `simpleWordList` ($L^U_n$), `haltingProgList`
  ($\tilde{L}^U_n$), `complexityGraphOnLength` ($G^U_n$), `lexFirstIncompressible` ($H^U_n$),
  `simpleWordCount` ($N^U_n$), and `haltingProgCount` ($\tilde{N}^U_n$).
- Paired encodings `encB`..`encNtilde`, `InfoObject`, `infoObjectEnc`, and `IsLargeObject`.

## Main declarations

* `encodeObj`, `decodeObjNat`, `decodeObjVal`, `decodeObj`, `mapEncodeObj`: primitive-recursive
  binary pairing of `Encodable` objects with `n : ℕ` and uniform `totalComplexityCond` bounds.
* `maxSimpleNat`, `busyBeaverTime`, `longestRunningProg`, `simpleWordsWithComplexity`,
  `simpleWordList`, `haltingProgList`, `complexityGraphOnLength`, `lexFirstIncompressible`,
  `simpleWordCount`, `haltingProgCount`: the 10 natural objects of Section 1.
* `encB`, `encBB`, `encT`, `encLC`, `encL`, `encLtilde`, `encG`, `encH`, `encN`, `encNtilde`,
  `InfoObject`, `infoObjectEnc`, `IsLargeObject`: paired encodings and large-object classifier.

## Source correspondence

* Section 1 (`main-eng.tex`, lines 92–123, 177–178): the 10 objects `maxSimpleNat` through
  `haltingProgCount`, their pairing `(X^U_n, n)`, and `IsLargeObject`.
* Section 2 (`main-eng.tex`, lines 231–289): string encodings and machine-relative plain and total
  Kolmogorov complexities imported from `PaperLib.Computability.KolmogorovComplexity`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_04530
open Computability PaperLib.Computability Encodable Denumerable Computable
open scoped KolmogorovComplexity

/-- Classical boolean decision helper for propositions inside noncomputable list operations. -/
noncomputable def cdecide (P : Prop) : Bool := @decide P (Classical.propDecidable P)
lemma cdecide_def (P : Prop) : cdecide P = @decide P (Classical.propDecidable P) := by rfl
@[simp, grind =] lemma cdecide_eq_true_iff {P : Prop} : cdecide P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)
@[simp, grind =] lemma cdecide_eq_false_iff {P : Prop} : cdecide P = false ↔ ¬ P :=
  @decide_eq_false_iff_not P (Classical.propDecidable P)

/-! ## Primitive-Recursive List Combinators (`filter`, `find?`, `any`, `mem`) -/
/-- Filtering a primitive-recursive list by a primitive-recursive predicate is primitive recursive.
-/
lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a : α ↦ (f a).filter (p a)) := by
  have hcond : PrimrecPred (fun q : α × β × List β ↦ p q.1 q.2.1 = true) :=
    Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
  have hstep := Primrec.ite hcond
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const []) hstep.to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => by_cases h : p a x = true <;> simp [h, ih]
/-- Searching a primitive-recursive list by a primitive-recursive predicate is primitive recursive.
-/
lemma primrec_list_find? {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a : α ↦ (f a).find? (p a)) := by
  have hcond : PrimrecPred (fun q : α × β × Option β ↦ p q.1 q.2.1 = true) :=
    Primrec.eq.comp (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.const true)
  have hstep := Primrec.ite hcond
    (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr hf (Primrec.const none) hstep.to₂).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => by_cases h : p a x = true <;> simp [h, ih]
/-- Existential list search `List.any` over primitive-recursive inputs is primitive recursive. -/
lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec (fun a : α ↦ (f a).any (p a)) := by
  refine (Primrec.option_isSome.comp (primrec_list_find? hf hp)).of_eq fun a ↦ ?_
  induction f a with
  | nil => rfl
  | cons x xs ih => by_cases h : p a x = true <;> simp [h, ih]
/-- Deciding list membership between primitive-recursive expressions is primitive recursive. -/
lemma primrec_list_decide_mem {α β : Type*} [Primcodable α] [Primcodable β]
    {x : α → β} {f : α → List β} [∀ a, Decidable (x a ∈ f a)]
    (hx : Primrec x) (hf : Primrec f) : Primrec (fun a : α ↦ decide (x a ∈ f a)) := by
  classical
  have hp : Primrec₂ (fun (a : α) (y : β) ↦ decide (x a = y)) :=
    ((Primrec.eq.comp (hx.comp Primrec.fst) Primrec.snd).decide).to₂
  refine (primrec_list_any hf hp).of_eq fun a ↦ ?_
  by_cases h : x a ∈ f a
  · rw [decide_eq_true h, List.any_eq_true]; exact ⟨x a, h, decide_eq_true rfl⟩
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro hany
    rcases List.any_eq_true.mp hany with ⟨y, hy, heq⟩; exact h ((of_decide_eq_true heq) ▸ hy)

/-! ## Section 1: Canonical Binary-String Pairing with `n` -/
/-- Canonical binary-string encoding of a pair `(x, n)` where `x : α` (`[Encodable α]`) and
`n : ℕ`, defined via `Computability.pairStrings` and `Computability.natAsString`. -/
def encodeObj {α : Type*} [Encodable α] (x : α) (n : ℕ) : List Bool :=
  pairStrings (natAsString (encode x)) (natAsString n)
lemma encodeObj_def {α : Type*} [Encodable α] (x : α) (n : ℕ) :
    encodeObj x n = pairStrings (natAsString (encode x)) (natAsString n) := by rfl
/-- Extraction of the parameter `n : ℕ` from an `encodeObj`-encoded binary word `u : List Bool`.
-/
def decodeObjNat (u : List Bool) : ℕ :=
  match decodeWithIndex u with
  | none => 0
  | some (k, s) => s.length - k
lemma decodeObjNat_def (u : List Bool) :
    decodeObjNat u =
      match decodeWithIndex u with | none => 0 | some (k, s) => s.length - k := by rfl
/-- Extraction of the encoded value `x : α` from an `encodeObj`-encoded binary word `u`. -/
def decodeObjVal (α : Type*) [Encodable α] (u : List Bool) : Option α :=
  match decodeWithIndex u with | none => none | some (k, _) => decode (α := α) k
lemma decodeObjVal_def (α : Type*) [Encodable α] (u : List Bool) :
    decodeObjVal α u =
      match decodeWithIndex u with | none => none | some (k, _) => decode (α := α) k := by rfl
/-- Combined decoder recovering `some (x, n)` from `encodeObj x n`. -/
def decodeObj (α : Type*) [Encodable α] (u : List Bool) : Option (α × ℕ) :=
  (decodeObjVal α u).map fun x ↦ (x, decodeObjNat u)
lemma decodeObj_def (α : Type*) [Encodable α] (u : List Bool) :
    decodeObj α u = (decodeObjVal α u).map fun x ↦ (x, decodeObjNat u) := by rfl
@[simp, grind =] lemma decodeWithIndex_encodeObj {α : Type*} [Encodable α] (x : α) (n : ℕ) :
    decodeWithIndex (encodeObj x n) =
      some (encode x, natAsString (encode x) ++ natAsString n) := by
  simp [encodeObj, pairStrings_def]
@[simp, grind =] lemma decodeObjNat_encodeObj {α : Type*} [Encodable α] (x : α) (n : ℕ) :
    decodeObjNat (encodeObj x n) = n := by simp [decodeObjNat]
@[simp, grind =] lemma decodeObjVal_encodeObj {α : Type*} [Encodable α] (x : α) (n : ℕ) :
    decodeObjVal α (encodeObj x n) = some x := by simp [decodeObjVal]
@[simp, grind =] lemma decodeObj_encodeObj {α : Type*} [Encodable α] (x : α) (n : ℕ) :
    decodeObj α (encodeObj x n) = some (x, n) := by simp [decodeObj]
/-- Uncurried `encodeObj` is injective on `α × ℕ`. -/
theorem encodeObj_injective {α : Type*} [Encodable α] :
    Function.Injective (Function.uncurry (encodeObj (α := α))) := by
  rintro ⟨x₁, n₁⟩ ⟨x₂, n₂⟩ h; simpa using congr_arg (decodeObj α) h
@[simp, grind =] lemma encodeObj_inj {α : Type*} [Encodable α] {x₁ x₂ : α} {n₁ n₂ : ℕ} :
    encodeObj x₁ n₁ = encodeObj x₂ n₂ ↔ x₁ = x₂ ∧ n₁ = n₂ := by
  simpa [Prod.mk.injEq] using (encodeObj_injective.eq_iff (a := (x₁, n₁)) (b := (x₂, n₂)))
/-- Over any `Primcodable` type `α`, `encodeObj` is primitive recursive in `(x, n)`. -/
theorem primrec_encodeObj {α : Type*} [Primcodable α] : Primrec₂ (encodeObj (α := α)) :=
  primrec_pairStrings.comp
    ((primrec_natAsString.comp (Primrec.encode.comp Primrec.fst)).pair
      (primrec_natAsString.comp Primrec.snd))
/-- The parameter decoder `decodeObjNat` is primitive recursive. -/
theorem primrec_decodeObjNat : Primrec decodeObjNat := by
  have hp : Primrec (fun u : List Bool ↦ (decodeWithIndex u).getD (0, [])) :=
    Primrec.option_getD.comp primrec_decodeWithIndex (Primrec.const (0, []))
  have hsub := Primrec.nat_sub.comp
    (Primrec.list_length.comp (Primrec.snd.comp hp)) (Primrec.fst.comp hp)
  refine hsub.of_eq fun u ↦ ?_; simp only [decodeObjNat]
  rcases decodeWithIndex u with _ | ⟨k, s⟩ <;> rfl
/-- Over any `Primcodable` type `α`, `decodeObjVal α` is primitive recursive. -/
theorem primrec_decodeObjVal (α : Type*) [Primcodable α] : Primrec (decodeObjVal α) := by
  have hbind : Primrec (fun u ↦ (decodeWithIndex u).bind fun ks ↦ decode (α := α) ks.1) :=
    Primrec.option_bind primrec_decodeWithIndex
      (Primrec.decode.comp (Primrec.fst.comp Primrec.snd)).to₂
  refine hbind.of_eq fun u ↦ ?_; simp only [decodeObjVal]
  rcases decodeWithIndex u with _ | ⟨k, s⟩ <;> rfl
/-- Over any `Primcodable` type `α`, `decodeObj α` is primitive recursive. -/
theorem primrec_decodeObj (α : Type*) [Primcodable α] : Primrec (decodeObj α) :=
  Primrec.option_map (primrec_decodeObjVal α)
    (Primrec.snd.pair (primrec_decodeObjNat.comp Primrec.fst)).to₂
/-- Canonical total binary-string transformer lifting `g : α → ℕ → β` along `encodeObj`. -/
def mapEncodeObj {α β : Type*} [Encodable α] [Encodable β] (d₀ : α) (g : α → ℕ → β)
    (u : List Bool) : List Bool :=
  let n := decodeObjNat u
  encodeObj (g ((decodeObjVal α u).getD d₀) n) n
lemma mapEncodeObj_def {α β : Type*} [Encodable α] [Encodable β] (d₀ : α) (g : α → ℕ → β)
    (u : List Bool) :
    mapEncodeObj d₀ g u = encodeObj (g ((decodeObjVal α u).getD d₀) (decodeObjNat u))
      (decodeObjNat u) := by rfl
@[simp, grind =] lemma mapEncodeObj_encodeObj {α β : Type*} [Encodable α] [Encodable β]
    (d₀ : α) (g : α → ℕ → β) (x : α) (n : ℕ) :
    mapEncodeObj d₀ g (encodeObj x n) = encodeObj (g x n) n := by simp [mapEncodeObj]
/-- Over `Primcodable` types, `mapEncodeObj` of a primitive-recursive map `g` is primitive
recursive. -/
theorem primrec_mapEncodeObj {α β : Type*} [Primcodable α] [Primcodable β]
    (d₀ : α) {g : α → ℕ → β} (hg : Primrec₂ g) : Primrec (mapEncodeObj d₀ g) := by
  have hx := Primrec.option_getD.comp (primrec_decodeObjVal α) (Primrec.const d₀)
  exact primrec_encodeObj.comp (hg.comp hx primrec_decodeObjNat) primrec_decodeObjNat
/-- For any computable total function `f : List Bool → List Bool`, the total conditional
Kolmogorov complexity `totalComplexityCond (f y) y` is uniformly bounded by a constant `d : ℕ`. -/
theorem exists_totalComplexityCond_apply_le {f : List Bool → List Bool} (hf : Computable f) :
    ∃ d : ℕ, ∀ y : List Bool, totalComplexityCond (f y) y ≤ d := by
  have hM : IsPlainMachine (fun _ y ↦ Part.some (f y)) := (hf.comp Computable.snd).partrec
  obtain ⟨d, hd⟩ := totalComplexityCond_le_of_isPlainMachine hM
  exact ⟨d, fun y ↦ by simpa using hd [] (f y) y (Part.mem_some (f y)) (fun _ ↦ trivial)⟩
/-- For any primitive-recursive transformation `g : α → ℕ → β` (`[Primcodable α] [Primcodable
β]`), there exists a uniform constant `d : ℕ` such that `totalComplexityCond (encodeObj (g x n) n)
(encodeObj x n) ≤ d` for all `x : α` and `n : ℕ`. -/
theorem exists_totalComplexityCond_encodeObj_le {α β : Type*} [Primcodable α] [Primcodable β]
    (d₀ : α) {g : α → ℕ → β} (hg : Primrec₂ g) :
    ∃ d : ℕ, ∀ (x : α) (n : ℕ),
      totalComplexityCond (encodeObj (g x n) n) (encodeObj x n) ≤ d := by
  obtain ⟨d, hd⟩ := exists_totalComplexityCond_apply_le (primrec_mapEncodeObj d₀ hg).to_comp
  exact ⟨d, fun x n ↦ by simpa [mapEncodeObj_encodeObj] using hd (encodeObj x n)⟩

/-! ## Section 2: The 10 Natural Algorithmic-Information Objects -/
/-- Canonical duplicate-free length-lexicographic list of all binary programs of length `< n`. -/
def progsLengthLt (n : ℕ) : List (List Bool) := (List.range n).flatMap wordsOfLength
lemma progsLengthLt_def (n : ℕ) :
    progsLengthLt n = (List.range n).flatMap wordsOfLength := by rfl
@[simp, grind =] lemma progsLengthLt_zero : progsLengthLt 0 = [] := by rfl
lemma progsLengthLt_succ (n : ℕ) :
    progsLengthLt (n + 1) = progsLengthLt n ++ wordsOfLength n := by
  simp [progsLengthLt, List.range_succ]
@[simp, grind =] lemma mem_progsLengthLt {n : ℕ} {p : List Bool} :
    p ∈ progsLengthLt n ↔ p.length < n := by
  simp only [progsLengthLt, List.mem_flatMap, List.mem_range, mem_wordsOfLength]
  exact ⟨fun ⟨k, hk, hlen⟩ ↦ hlen ▸ hk, fun h ↦ ⟨p.length, h, rfl⟩⟩
/-- `progsLengthLt n` is duplicate-free. -/
theorem nodup_progsLengthLt (n : ℕ) : (progsLengthLt n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [progsLengthLt_succ, List.nodup_append]
    refine ⟨ih, nodup_wordsOfLength n, fun p hp₁ q hq hpq ↦ ?_⟩
    subst hpq; have hlt := mem_progsLengthLt.mp hp₁; have heq := mem_wordsOfLength.mp hq; omega
@[simp, grind =] lemma toFinset_progsLengthLt (n : ℕ) :
    (progsLengthLt n).toFinset = stringsLengthLt n := by
  ext p; simp [mem_progsLengthLt, mem_stringsLengthLt]
@[simp, grind =] lemma length_progsLengthLt (n : ℕ) : (progsLengthLt n).length = 2 ^ n - 1 := by
  rw [← List.toFinset_card_of_nodup (nodup_progsLengthLt n), toFinset_progsLengthLt,
    card_stringsLengthLt]
/-- `progsLengthLt` is primitive recursive. -/
theorem primrec_progsLengthLt : Primrec progsLengthLt := by
  have hrec : Primrec (Nat.rec ([] : List (List Bool)) (fun k acc ↦ acc ++ wordsOfLength k)) :=
    Primrec.nat_rec₁ []
      (Primrec.list_append.comp Primrec.snd (primrec_wordsOfLength.comp Primrec.fst)).to₂
  refine hrec.of_eq fun n ↦ ?_
  induction n with
  | zero => rfl
  | succ n ih => simp [progsLengthLt_succ, ih]
/-- For every machine `U` and bound `n : ℕ`, `{m : ℕ | plainComplexityNatOn U m < n}` is finite.
-/
theorem finite_plainComplexityNatOn_lt (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    {m : ℕ | plainComplexityNatOn U m < n}.Finite :=
  (finite_plainComplexityOn_lt U n).preimage natAsString_injective.injOn
/-- Object 1 ($B^U_n$): maximal natural number $m \in \mathbb{N}$ of plain `U`-complexity `< n`.
-/
noncomputable def maxSimpleNat (U : List Bool → List Bool →. List Bool) (n : ℕ) : ℕ :=
  (finite_plainComplexityNatOn_lt U n).toFinset.sup id
lemma maxSimpleNat_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    maxSimpleNat U n = (finite_plainComplexityNatOn_lt U n).toFinset.sup id := by rfl
lemma le_maxSimpleNat_of_plainComplexityNatOn_lt
    {U : List Bool → List Bool →. List Bool} {n m : ℕ} (h : plainComplexityNatOn U m < n) :
    m ≤ maxSimpleNat U n := Finset.le_sup (f := id) ((Set.Finite.mem_toFinset _).mpr h)
/-- Every `m > maxSimpleNat U n` has plain `U`-complexity at least `n`. -/
theorem plainComplexityNatOn_gt_of_gt_maxSimpleNat
    {U : List Bool → List Bool →. List Bool} {n m : ℕ} (h : maxSimpleNat U n < m) :
    (n : ℕ∞) ≤ plainComplexityNatOn U m :=
  le_of_not_gt fun hlt ↦ h.not_ge (le_maxSimpleNat_of_plainComplexityNatOn_lt hlt)
/-- Monotonicity of bounded-step evaluation `Computability.evalPlainStep` in the step budget. -/
lemma evalPlainStep_mono {c : Nat.Partrec.Code} {p y x : List Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : x ∈ evalPlainStep c p y k₁) : x ∈ evalPlainStep c p y k₂ := by
  rcases mem_evalPlainStep_iff.mp h with ⟨m, hm, rfl⟩
  exact mem_evalPlainStep_iff.mpr ⟨m, Nat.Partrec.Code.evaln_mono hk hm, rfl⟩
lemma evalPlainStep_eq_of_isSome_of_le {c : Nat.Partrec.Code} {p y : List Bool} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : (evalPlainStep c p y k₁).isSome = true) :
    evalPlainStep c p y k₂ = evalPlainStep c p y k₁ := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h; rw [hx]; exact evalPlainStep_mono hk hx
/-- Minimal halting step-time of Kleene code `c` on `(p, [])`, returning `0` on divergence. -/
noncomputable def progHaltingTime (c : Nat.Partrec.Code) (p : List Bool) : ℕ :=
  @dite _ (codeStepTime c p []).Dom (Classical.propDecidable _)
    (fun h ↦ (codeStepTime c p []).get h) (fun _ ↦ 0)
lemma progHaltingTime_def (c : Nat.Partrec.Code) (p : List Bool) :
    progHaltingTime c p =
      @dite _ (codeStepTime c p []).Dom (Classical.propDecidable _)
        (fun h ↦ (codeStepTime c p []).get h) (fun _ ↦ 0) := by rfl
lemma progHaltingTime_of_dom {c : Nat.Partrec.Code} {p : List Bool}
    (h : (codeStepTime c p []).Dom) : progHaltingTime c p = (codeStepTime c p []).get h := by
  simp only [progHaltingTime]; split_ifs; rfl
lemma progHaltingTime_of_not_dom {c : Nat.Partrec.Code} {p : List Bool}
    (h : ¬ (codeStepTime c p []).Dom) : progHaltingTime c p = 0 := by simp [progHaltingTime, h]
lemma progHaltingTime_mem_codeStepTime {c : Nat.Partrec.Code} {p : List Bool}
    (h : (evalPlainCode c p []).Dom) : progHaltingTime c p ∈ codeStepTime c p [] := by
  have hdom : (codeStepTime c p []).Dom := codeStepTime_dom_iff.mpr h
  rw [progHaltingTime_of_dom hdom]; exact Part.get_mem hdom
/-- Object 2 ($BB^c_n$): maximal running time `progHaltingTime c p` over halting programs `p` of
length `< n` on empty input `[]`. -/
noncomputable def busyBeaverTime (c : Nat.Partrec.Code) (n : ℕ) : ℕ :=
  (stringsLengthLt n).sup (progHaltingTime c)
lemma busyBeaverTime_def (c : Nat.Partrec.Code) (n : ℕ) :
    busyBeaverTime c n = (stringsLengthLt n).sup (progHaltingTime c) := by rfl
@[simp, grind =] lemma busyBeaverTime_zero (c : Nat.Partrec.Code) : busyBeaverTime c 0 = 0 := by
  rfl
lemma progHaltingTime_le_busyBeaverTime {c : Nat.Partrec.Code} {n : ℕ} {p : List Bool}
    (hp : p.length < n) : progHaltingTime c p ≤ busyBeaverTime c n :=
  Finset.le_sup (mem_stringsLengthLt.mpr hp)
/-- `busyBeaverTime c` is monotone in `n`. -/
theorem busyBeaverTime_mono (c : Nat.Partrec.Code) : Monotone (busyBeaverTime c) := by
  intro n₁ n₂ hn; refine Finset.sup_mono fun p hp ↦ ?_
  rw [mem_stringsLengthLt] at hp ⊢; exact hp.trans_le hn
/-- Every halting program `p` of length `< n` halts within any step budget
`t ≥ busyBeaverTime c n`. -/
theorem evalPlainStep_busyBeaverTime {c : Nat.Partrec.Code} {n t : ℕ} {p : List Bool}
    (hp : p.length < n) (ht : busyBeaverTime c n ≤ t) (hdom : (evalPlainCode c p []).Dom) :
    (evalPlainStep c p [] t).isSome = true := by
  have hmem := progHaltingTime_mem_codeStepTime hdom
  have hle : progHaltingTime c p ≤ t := (progHaltingTime_le_busyBeaverTime hp).trans ht
  rw [evalPlainStep_eq_of_isSome_of_le hle (evalPlainStep_codeStepTime hmem)]
  exact evalPlainStep_codeStepTime hmem
lemma evalPlainStep_isSome_iff_of_busyBeaverTime_le
    {c : Nat.Partrec.Code} {n t : ℕ} {p : List Bool}
    (hp : p.length < n) (ht : busyBeaverTime c n ≤ t) :
    (evalPlainStep c p [] t).isSome = true ↔ (evalPlainCode c p []).Dom := by
  refine ⟨fun h ↦ ?_, evalPlainStep_busyBeaverTime hp ht⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  exact (mem_evalPlainCode_of_mem_evalPlainStep hx).fst
lemma evalPlainStep_eq_some_iff_of_busyBeaverTime_le
    {c : Nat.Partrec.Code} {n t : ℕ} {p x : List Bool}
    (hp : p.length < n) (ht : busyBeaverTime c n ≤ t) :
    evalPlainStep c p [] t = some x ↔ x ∈ evalPlainCode c p [] := by
  refine ⟨fun h ↦ mem_evalPlainCode_of_mem_evalPlainStep h, fun hx ↦ ?_⟩
  obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.mp (evalPlainStep_busyBeaverTime hp ht hx.fst)
  rw [Part.mem_unique (mem_evalPlainCode_of_mem_evalPlainStep hx') hx] at hx'; exact hx'
/-- Object 3 ($T^c_n$): the first program `p ∈ progsLengthLt n` halting on `[]` with
`progHaltingTime c p = busyBeaverTime c n` (defaulting to `[]` if no program of length `< n`
halts). -/
noncomputable def longestRunningProg (c : Nat.Partrec.Code) (n : ℕ) : List Bool :=
  ((progsLengthLt n).find? fun p ↦
    cdecide ((evalPlainCode c p []).Dom ∧ progHaltingTime c p = busyBeaverTime c n)).getD []
lemma longestRunningProg_def (c : Nat.Partrec.Code) (n : ℕ) :
    longestRunningProg c n =
      ((progsLengthLt n).find? fun p ↦
        cdecide ((evalPlainCode c p []).Dom ∧ progHaltingTime c p = busyBeaverTime c n)).getD [] :=
  by rfl
lemma exists_mem_progsLengthLt_busyBeaverTime {c : Nat.Partrec.Code} {n : ℕ}
    (hex : ∃ p : List Bool, p.length < n ∧ (evalPlainCode c p []).Dom) :
    ∃ p ∈ progsLengthLt n,
      (evalPlainCode c p []).Dom ∧ progHaltingTime c p = busyBeaverTime c n := by
  classical
  rcases hex with ⟨p₀, hp₀_len, hp₀_dom⟩
  let S := (stringsLengthLt n).filter fun p ↦ (evalPlainCode c p []).Dom
  have hS : S.Nonempty := ⟨p₀, Finset.mem_filter.mpr ⟨mem_stringsLengthLt.mpr hp₀_len, hp₀_dom⟩⟩
  obtain ⟨p, hpS, hsup⟩ := Finset.exists_mem_eq_sup S hS (progHaltingTime c)
  rcases Finset.mem_filter.mp hpS with ⟨hp_lt, hp_dom⟩
  refine ⟨p, mem_progsLengthLt.mpr (mem_stringsLengthLt.mp hp_lt), hp_dom, ?_⟩
  rw [busyBeaverTime_def, ← hsup]
  refine le_antisymm (Finset.sup_mono (Finset.filter_subset _ _)) (Finset.sup_le fun q hq ↦ ?_)
  by_cases hq_dom : (evalPlainCode c q []).Dom
  · exact Finset.le_sup (Finset.mem_filter.mpr ⟨hq, hq_dom⟩)
  · simp [progHaltingTime_of_not_dom (mt codeStepTime_dom_iff.mp hq_dom)]
/-- Whenever some program of length `< n` halts on `[]` under `c`, `longestRunningProg c n` has
length `< n`, halts on `[]`, and attains `progHaltingTime c (longestRunningProg c n) =
busyBeaverTime c n`. -/
theorem longestRunningProg_spec {c : Nat.Partrec.Code} {n : ℕ}
    (hex : ∃ p : List Bool, p.length < n ∧ (evalPlainCode c p []).Dom) :
    (longestRunningProg c n).length < n ∧ (evalPlainCode c (longestRunningProg c n) []).Dom ∧
      progHaltingTime c (longestRunningProg c n) = busyBeaverTime c n := by
  obtain ⟨p, hp_mem, hp_dom, hp_eq⟩ := exists_mem_progsLengthLt_busyBeaverTime hex
  have hnone : (progsLengthLt n).find? (fun q ↦ cdecide ((evalPlainCode c q []).Dom ∧
          progHaltingTime c q = busyBeaverTime c n)) ≠ none := by
    intro h; have hfalse := List.find?_eq_none.mp h p hp_mem; simp [hp_dom, hp_eq] at hfalse
  rcases hfind : (progsLengthLt n).find? (fun q ↦ cdecide ((evalPlainCode c q []).Dom ∧
        progHaltingTime c q = busyBeaverTime c n)) with _ | q
  · exact absurd hfind hnone
  · have hq_mem : q ∈ progsLengthLt n := List.mem_of_find?_eq_some hfind
    have hq_pred := List.find?_some hfind; simp only [cdecide_eq_true_iff] at hq_pred
    simp only [longestRunningProg, hfind, Option.getD_some]
    exact ⟨mem_progsLengthLt.mp hq_mem, hq_pred.1, hq_pred.2⟩
/-- Specification of `longestRunningProg c n` whenever `0 < busyBeaverTime c n`. -/
lemma longestRunningProg_spec_of_busyBeaverTime_pos {c : Nat.Partrec.Code} {n : ℕ}
    (hpos : 0 < busyBeaverTime c n) :
    (longestRunningProg c n).length < n ∧
      busyBeaverTime c n ∈ codeStepTime c (longestRunningProg c n) [] := by
  have hex : ∃ p : List Bool, p.length < n ∧ (evalPlainCode c p []).Dom := by
    by_contra h; push Not at h
    have hzero : busyBeaverTime c n = 0 := by
      rw [busyBeaverTime_def]
      refine le_antisymm (Finset.sup_le fun p hp ↦ ?_) (Nat.zero_le _)
      rw [progHaltingTime_of_not_dom (mt codeStepTime_dom_iff.mp (h p (mem_stringsLengthLt.mp hp)))]
    omega
  obtain ⟨hlen, hdom, htime⟩ := longestRunningProg_spec hex
  exact ⟨hlen, htime ▸ progHaltingTime_mem_codeStepTime hdom⟩
/-- Object 6 ($\tilde{L}^U_n$): canonical length-lexicographic list of all binary programs of
length `< n` that halt on empty input `[]` under machine `U`. -/
noncomputable def haltingProgList (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List (List Bool) := (progsLengthLt n).filter fun p ↦ cdecide (U p []).Dom
lemma haltingProgList_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    haltingProgList U n = (progsLengthLt n).filter fun p ↦ cdecide (U p []).Dom := by rfl
@[simp, grind =] lemma mem_haltingProgList {U : List Bool → List Bool →. List Bool} {n : ℕ}
    {p : List Bool} : p ∈ haltingProgList U n ↔ p.length < n ∧ (U p []).Dom := by
  simp [haltingProgList]
/-- `haltingProgList U n` is duplicate-free. -/
theorem nodup_haltingProgList (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (haltingProgList U n).Nodup := (nodup_progsLengthLt n).filter _
/-- List of outputs emitted by halting programs `p ∈ haltingProgList U n` on empty input `[]`. -/
noncomputable def haltingOutputs (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List (List Bool) :=
  (haltingProgList U n).map fun p ↦
    @dite _ (U p []).Dom (Classical.propDecidable _) (fun h ↦ (U p []).get h) (fun _ ↦ [])
lemma haltingOutputs_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    haltingOutputs U n =
      (haltingProgList U n).map fun p ↦
        @dite _ (U p []).Dom (Classical.propDecidable _) (fun h ↦ (U p []).get h) (fun _ ↦ []) :=
  by rfl
lemma mem_haltingOutputs_of_plainComplexityOn_lt
    {U : List Bool → List Bool →. List Bool} {n : ℕ} {x : List Bool}
    (hx : plainComplexityOn U x < n) : x ∈ haltingOutputs U n := by
  obtain ⟨p, hp_len, hp_mem⟩ := plainComplexityOn_lt_iff.mp hx
  have hp_lt : p.length < n := Nat.cast_lt.mp hp_len; have hdom : (U p []).Dom := hp_mem.fst
  rw [haltingOutputs_def, List.mem_map]
  exact ⟨p, mem_haltingProgList.mpr ⟨hp_lt, hdom⟩, by simp [hdom, Part.get_eq_of_mem hp_mem]⟩
/-- Object 5 ($L^U_n$): canonical length-lexicographic list of all binary words `x` with plain
`U`-complexity `plainComplexityOn U x < n`. -/
noncomputable def simpleWordList (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List (List Bool) :=
  (progsLengthLt (maxLenList (haltingOutputs U n) + 1)).filter fun x ↦
    cdecide (plainComplexityOn U x < n)
lemma simpleWordList_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    simpleWordList U n =
      (progsLengthLt (maxLenList (haltingOutputs U n) + 1)).filter fun x ↦
        cdecide (plainComplexityOn U x < n) := by rfl
@[simp, grind =] lemma mem_simpleWordList {U : List Bool → List Bool →. List Bool} {n : ℕ}
    {x : List Bool} : x ∈ simpleWordList U n ↔ plainComplexityOn U x < n := by
  simp only [simpleWordList, List.mem_filter, mem_progsLengthLt, cdecide_eq_true_iff,
    and_iff_right_iff_imp]
  intro hx
  exact Nat.lt_succ_of_le (length_le_maxLenList (mem_haltingOutputs_of_plainComplexityOn_lt hx))
/-- `simpleWordList U n` is duplicate-free. -/
theorem nodup_simpleWordList (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (simpleWordList U n).Nodup := (nodup_progsLengthLt _).filter _
@[simp, grind =] lemma toFinset_simpleWordList (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (simpleWordList U n).toFinset = (finite_plainComplexityOn_lt U n).toFinset := by ext x; simp
/-- Object 4 ($LC^U_n$): canonical length-lexicographic list of all pairs
`(x, (plainComplexityOn U x).toNat)` with `plainComplexityOn U x < n`. -/
noncomputable def simpleWordsWithComplexity (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List (List Bool × ℕ) := (simpleWordList U n).map fun x ↦ (x, (plainComplexityOn U x).toNat)
lemma simpleWordsWithComplexity_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    simpleWordsWithComplexity U n =
      (simpleWordList U n).map fun x ↦ (x, (plainComplexityOn U x).toNat) := by rfl
@[simp, grind =] lemma map_fst_simpleWordsWithComplexity
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (simpleWordsWithComplexity U n).map Prod.fst = simpleWordList U n := by
  rw [simpleWordsWithComplexity_def, List.map_map]; exact List.map_id _
@[simp, grind =] lemma length_simpleWordsWithComplexity
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (simpleWordsWithComplexity U n).length = (simpleWordList U n).length := by
  simp [simpleWordsWithComplexity]
/-- Exact characterization of `maxSimpleNat U n` via the unary words in `simpleWordList U n`. -/
theorem maxSimpleNat_eq_maxLenList_simpleWordList
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    maxSimpleNat U n =
      maxLenList ((simpleWordList U n).filter fun x ↦ decide (x = natAsString x.length)) := by
  refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) ?_
  · have hlt : plainComplexityNatOn U m < n := (Set.Finite.mem_toFinset _).mp hm
    have hmem : natAsString m ∈
        (simpleWordList U n).filter fun x ↦ decide (x = natAsString x.length) := by
      rw [List.mem_filter, mem_simpleWordList]; exact ⟨hlt, by simp⟩
    simpa using length_le_maxLenList hmem
  · generalize hL :
      ((simpleWordList U n).filter fun x ↦ decide (x = natAsString x.length)) = L
    have hsub : ∀ x ∈ L, x ∈ simpleWordList U n ∧ x = natAsString x.length := by
      intro x hx; rw [← hL, List.mem_filter, decide_eq_true_iff] at hx; exact hx
    clear hL; induction L with
    | nil => simp
    | cons x xs ih =>
      rw [maxLenList_cons, max_le_iff]; rcases hsub x List.mem_cons_self with ⟨hx_mem, hx_eq⟩
      have hlt : plainComplexityNatOn U x.length < n := by
        rw [plainComplexityNatOn_def, ← hx_eq]; exact mem_simpleWordList.mp hx_mem
      exact ⟨le_maxSimpleNat_of_plainComplexityNatOn_lt hlt,
        ih fun y hy ↦ hsub y (List.mem_cons_of_mem x hy)⟩
/-- Object 7 ($G^U_n$): the graph of $x \mapsto C_U(x)$ on binary words of length `n`. -/
noncomputable def complexityGraphOnLength (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List (List Bool × ℕ) := (wordsOfLength n).map fun x ↦ (x, (plainComplexityOn U x).toNat)
lemma complexityGraphOnLength_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    complexityGraphOnLength U n =
      (wordsOfLength n).map fun x ↦ (x, (plainComplexityOn U x).toNat) := by rfl
/-- Object 8 ($H^U_n$): the lexicographically first incompressible binary word of length `n` with
`(n : ℕ∞) ≤ plainComplexityOn U w`. -/
noncomputable def lexFirstIncompressible (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    List Bool :=
  ((wordsOfLength n).find? fun w ↦ cdecide ((n : ℕ∞) ≤ plainComplexityOn U w)).getD (natAsString n)
lemma lexFirstIncompressible_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    lexFirstIncompressible U n =
      ((wordsOfLength n).find? fun w ↦ cdecide ((n : ℕ∞) ≤ plainComplexityOn U w)).getD
        (natAsString n) := by rfl
lemma find?_wordsOfLength_incompressible (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    ((wordsOfLength n).find? fun w ↦ cdecide ((n : ℕ∞) ≤ plainComplexityOn U w)) =
      some (lexFirstIncompressible U n) := by
  obtain ⟨x, hx_len, hx_ge⟩ := exists_length_eq_and_le_plainComplexityOn U n
  have hnone :
      ((wordsOfLength n).find? fun w ↦ cdecide ((n : ℕ∞) ≤ plainComplexityOn U w)) ≠ none := by
    intro h; have hfalse := List.find?_eq_none.mp h x (mem_wordsOfLength.mpr hx_len)
    simp [hx_ge] at hfalse
  rcases hfind : (wordsOfLength n).find? fun w ↦ cdecide ((n : ℕ∞) ≤ plainComplexityOn U w)
    with _ | w
  · exact absurd hfind hnone
  · simp [lexFirstIncompressible, hfind]
lemma mem_wordsOfLength_lexFirstIncompressible (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    lexFirstIncompressible U n ∈ wordsOfLength n :=
  List.mem_of_find?_eq_some (find?_wordsOfLength_incompressible U n)
@[simp, grind =] theorem length_lexFirstIncompressible
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (lexFirstIncompressible U n).length = n :=
  mem_wordsOfLength.mp (mem_wordsOfLength_lexFirstIncompressible U n)
/-- `lexFirstIncompressible U n` has plain `U`-complexity at least `n`. -/
theorem le_plainComplexityOn_lexFirstIncompressible
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    (n : ℕ∞) ≤ plainComplexityOn U (lexFirstIncompressible U n) := by
  simpa using List.find?_some (find?_wordsOfLength_incompressible U n)
private lemma not_lex_lt_and_lex_lt {u v : List Bool}
    (h₁ : List.Lex (· < ·) u v) (h₂ : List.Lex (· < ·) v u) : False := by
  induction h₁ with
  | nil => cases h₂
  | @rel a l₁ b l₂ hab =>
    cases h₂ with
    | rel hba => revert hab hba; cases a <;> cases b <;> decide
    | cons _ => revert hab; cases a <;> decide
  | @cons a l₁ l₂ _ ih =>
    cases h₂ with
    | rel hba => revert hba; cases a <;> decide
    | cons h₂' => exact ih h₂'
private lemma not_lex_lt_self (u : List Bool) : ¬ List.Lex (· < ·) u u :=
  fun h ↦ not_lex_lt_and_lex_lt h h
/-- Every binary word `w` of length `n` preceding `lexFirstIncompressible U n` in
`List.Lex (· < ·)` has `plainComplexityOn U w < n`. -/
theorem plainComplexityOn_lt_of_lex_lt_lexFirstIncompressible
    {U : List Bool → List Bool →. List Bool} {n : ℕ} {w : List Bool}
    (hw : w.length = n) (hlex : List.Lex (· < ·) w (lexFirstIncompressible U n)) :
    plainComplexityOn U w < n := by
  rcases List.find?_eq_some_iff_append.mp (find?_wordsOfLength_incompressible U n) with
    ⟨_, xs, ys, heq, hxs⟩
  have hw_mem : w ∈ wordsOfLength n := mem_wordsOfLength.mpr hw; rw [heq] at hw_mem
  rcases List.mem_append.mp hw_mem with h_in_xs | h_in_tail
  · have hfalse := hxs w h_in_xs
    simp only [Bool.not_eq_true', cdecide_eq_false_iff, not_le] at hfalse; exact hfalse
  · rcases List.mem_cons.mp h_in_tail with rfl | h_in_ys
    · exact False.elim (not_lex_lt_self _ hlex)
    · have hpair := wordsOfLength_pairwise_lex n
      rw [heq, List.pairwise_append] at hpair
      exact False.elim (not_lex_lt_and_lex_lt hlex ((List.pairwise_cons.mp hpair.2.1).1 w h_in_ys))
/-- Characterization of `lexFirstIncompressible U n` via `simpleWordList U n`. -/
lemma lexFirstIncompressible_eq_find?_simpleWordList
    (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    lexFirstIncompressible U n =
      ((wordsOfLength n).find? fun w ↦ !decide (w ∈ simpleWordList U n)).getD (natAsString n) := by
  rw [lexFirstIncompressible_def]; congr 2; ext w
  by_cases h : plainComplexityOn U w < n
  · simp [mem_simpleWordList, h, not_le_of_gt h]
  · simp [mem_simpleWordList, h, le_of_not_gt h]
/-- Characterization of `lexFirstIncompressible U n` via `complexityGraphOnLength U n`. -/
lemma lexFirstIncompressible_eq_find?_complexityGraphOnLength
    {U : List Bool → List Bool →. List Bool} {n : ℕ}
    (hfin : ∀ w ∈ wordsOfLength n, plainComplexityOn U w < ⊤) :
    lexFirstIncompressible U n =
      (((complexityGraphOnLength U n).find? fun xc ↦ decide (n ≤ xc.2)).map Prod.fst).getD
        (natAsString n) := by
  rw [lexFirstIncompressible_def, complexityGraphOnLength_def, List.find?_map, Option.map_map]
  have hfun : (Prod.fst ∘ fun x : List Bool ↦ (x, (plainComplexityOn U x).toNat)) = id := rfl
  rw [hfun, Option.map_id]; congr 1; refine List.find?_congr (fun w hw ↦ ?_)
  have htop : plainComplexityOn U w ≠ ⊤ := (hfin w hw).ne
  have hiff : (n : ℕ∞) ≤ plainComplexityOn U w ↔ n ≤ (plainComplexityOn U w).toNat := by
    conv_lhs => rw [← ENat.natCast_toNat htop]
    exact Nat.cast_le
  by_cases h : n ≤ (plainComplexityOn U w).toNat <;> simp [h, hiff]
/-- Object 9 ($N^U_n = |L^U_n|$): number of binary words of plain `U`-complexity `< n`. -/
noncomputable def simpleWordCount (U : List Bool → List Bool →. List Bool) (n : ℕ) : ℕ :=
  (simpleWordList U n).length
lemma simpleWordCount_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    simpleWordCount U n = (simpleWordList U n).length := by rfl
/-- `simpleWordCount U n` equals the `Nat.card` of `{x | plainComplexityOn U x < n}`. -/
theorem simpleWordCount_eq_natCard (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    simpleWordCount U n = Nat.card {x : List Bool | plainComplexityOn U x < n} := by
  let instFintype : Fintype {x : List Bool | plainComplexityOn U x < n} :=
    (finite_plainComplexityOn_lt U n).fintype
  rw [simpleWordCount_def, ← List.toFinset_card_of_nodup (nodup_simpleWordList U n),
    toFinset_simpleWordList, Nat.card_eq_fintype_card, Set.Finite.card_toFinset]
/-- Upper bound `simpleWordCount U n ≤ 2 ^ n - 1`. -/
theorem simpleWordCount_le (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    simpleWordCount U n ≤ 2 ^ n - 1 := by
  rw [simpleWordCount_eq_natCard]; exact card_plainComplexityOn_lt U n
/-- Object 10 ($\tilde{N}^U_n = |\tilde{L}^U_n|$): number of halting binary programs of length
`< n` on empty input `[]` under machine `U`. -/
noncomputable def haltingProgCount (U : List Bool → List Bool →. List Bool) (n : ℕ) : ℕ :=
  (haltingProgList U n).length
lemma haltingProgCount_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    haltingProgCount U n = (haltingProgList U n).length := by rfl
/-- Upper bound `haltingProgCount U n ≤ 2 ^ n - 1`. -/
theorem haltingProgCount_le (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    haltingProgCount U n ≤ 2 ^ n - 1 :=
  (List.length_filter_le _ _).trans_eq (length_progsLengthLt n)

/-! ## Paired Binary-String Encodings and `InfoObject` -/
/-- Paired binary-string encoding of $(B^U_n, n)$. -/
noncomputable def encB (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (maxSimpleNat U n) n
lemma encB_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encB U n = encodeObj (maxSimpleNat U n) n := by rfl
/-- Paired binary-string encoding of $(BB^c_n, n)$. -/
noncomputable def encBB (c : Nat.Partrec.Code) (n : ℕ) : List Bool :=
  encodeObj (busyBeaverTime c n) n
lemma encBB_def (c : Nat.Partrec.Code) (n : ℕ) :
    encBB c n = encodeObj (busyBeaverTime c n) n := by rfl
/-- Paired binary-string encoding of $(T^c_n, n)$. -/
noncomputable def encT (c : Nat.Partrec.Code) (n : ℕ) : List Bool :=
  encodeObj (longestRunningProg c n) n
lemma encT_def (c : Nat.Partrec.Code) (n : ℕ) :
    encT c n = encodeObj (longestRunningProg c n) n := by rfl
/-- Paired binary-string encoding of $(LC^U_n, n)$. -/
noncomputable def encLC (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (simpleWordsWithComplexity U n) n
lemma encLC_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encLC U n = encodeObj (simpleWordsWithComplexity U n) n := by rfl
/-- Paired binary-string encoding of $(L^U_n, n)$. -/
noncomputable def encL (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (simpleWordList U n) n
lemma encL_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encL U n = encodeObj (simpleWordList U n) n := by rfl
/-- Paired binary-string encoding of $(\tilde{L}^U_n, n)$. -/
noncomputable def encLtilde (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (haltingProgList U n) n
lemma encLtilde_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encLtilde U n = encodeObj (haltingProgList U n) n := by rfl
/-- Paired binary-string encoding of $(G^U_n, n)$. -/
noncomputable def encG (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (complexityGraphOnLength U n) n
lemma encG_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encG U n = encodeObj (complexityGraphOnLength U n) n := by rfl
/-- Paired binary-string encoding of $(H^U_n, n)$. -/
noncomputable def encH (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (lexFirstIncompressible U n) n
lemma encH_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encH U n = encodeObj (lexFirstIncompressible U n) n := by rfl
/-- Paired binary-string encoding of $(N^U_n, n)$. -/
noncomputable def encN (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (simpleWordCount U n) n
lemma encN_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encN U n = encodeObj (simpleWordCount U n) n := by rfl
/-- Paired binary-string encoding of $(\tilde{N}^U_n, n)$. -/
noncomputable def encNtilde (U : List Bool → List Bool →. List Bool) (n : ℕ) : List Bool :=
  encodeObj (haltingProgCount U n) n
lemma encNtilde_def (U : List Bool → List Bool →. List Bool) (n : ℕ) :
    encNtilde U n = encodeObj (haltingProgCount U n) n := by rfl
/-- Enumeration of the 10 algorithmic-information objects $(X^U_n, n)$ studied in Section 1. -/
inductive InfoObject : Type
  | B | BB | T | LC | L | Ltilde | G | H | N | Ntilde
  deriving DecidableEq, Repr
/-- Section 1 classification of large objects (`B`, `BB`, `LC`). -/
def IsLargeObject (X : InfoObject) : Prop := X = .B ∨ X = .BB ∨ X = .LC
lemma isLargeObject_def (X : InfoObject) :
    IsLargeObject X = (X = .B ∨ X = .BB ∨ X = .LC) := by rfl
@[simp, grind =] lemma isLargeObject_iff {X : InfoObject} :
    IsLargeObject X ↔ X = .B ∨ X = .BB ∨ X = .LC := Iff.rfl
/-- Paired binary-string encoding of the object $X^c_n$ for `X : InfoObject`, Kleene code `c :
Nat.Partrec.Code` (`U = evalPlainCode c`), and parameter `n : ℕ`. -/
noncomputable def infoObjectEnc (X : InfoObject) (c : Nat.Partrec.Code) (n : ℕ) : List Bool :=
  match X with
  | .B => encB (evalPlainCode c) n | .BB => encBB c n | .T => encT c n
  | .LC => encLC (evalPlainCode c) n | .L => encL (evalPlainCode c) n
  | .Ltilde => encLtilde (evalPlainCode c) n | .G => encG (evalPlainCode c) n
  | .H => encH (evalPlainCode c) n | .N => encN (evalPlainCode c) n
  | .Ntilde => encNtilde (evalPlainCode c) n
lemma infoObjectEnc_def (X : InfoObject) (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc X c n =
      match X with
      | .B => encB (evalPlainCode c) n | .BB => encBB c n | .T => encT c n
      | .LC => encLC (evalPlainCode c) n | .L => encL (evalPlainCode c) n
      | .Ltilde => encLtilde (evalPlainCode c) n | .G => encG (evalPlainCode c) n
      | .H => encH (evalPlainCode c) n | .N => encN (evalPlainCode c) n
      | .Ntilde => encNtilde (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_B (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .B c n = encB (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_BB (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .BB c n = encBB c n := by rfl
@[simp, grind =] lemma infoObjectEnc_T (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .T c n = encT c n := by rfl
@[simp, grind =] lemma infoObjectEnc_LC (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .LC c n = encLC (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_L (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .L c n = encL (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_Ltilde (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .Ltilde c n = encLtilde (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_G (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .G c n = encG (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_H (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .H c n = encH (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_N (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .N c n = encN (evalPlainCode c) n := by rfl
@[simp, grind =] lemma infoObjectEnc_Ntilde (c : Nat.Partrec.Code) (n : ℕ) :
    infoObjectEnc .Ntilde c n = encNtilde (evalPlainCode c) n := by rfl
@[simp, grind =] lemma decodeObjNat_infoObjectEnc (X : InfoObject) (c : Nat.Partrec.Code) (n : ℕ) :
    decodeObjNat (infoObjectEnc X c n) = n := by
  cases X <;> simp [encB, encBB, encT, encLC, encL, encLtilde, encG, encH, encN, encNtilde]

end Papers.arxiv_2307_04530
end
