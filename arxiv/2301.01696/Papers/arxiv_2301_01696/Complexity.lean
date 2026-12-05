module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Ann Goldberg, Marc Roth,
   "Parameterised and Fine-grained Subgraph Counting, modulo $2$", arXiv:2301.01696,
   https://arxiv.org/abs/2301.01696, DOI: https://doi.org/10.1007/s00453-023-01178-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01696.Defs
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import Mathlib.Computability.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Machines.Turing.TM2.Computable
import Mathlib.Computability.Primrec.List

/-!
# Parameterised Turing Reductions and `⊕W[1]` Containment

This file builds the compositional API for non-adaptive parameterised Turing reductions
(`FPTQueryListReduction`) lifting into `FPTTuringReducible`, proves closure of `FPT` under
parameterised query-list reductions and transitivity of query-list reductions, and provides
polynomial-time list deduplication (`dedupFirst`).
-/

public section

namespace Papers.arxiv_2301_01696

open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM

/-! ### Helper Lemmas on `IsComputable`, `queryWords`, and `List` Operations -/

section Helpers

/-- Every polynomial-time function is computable (`IsComputable`). -/
theorem isComputable_of_polyTime {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α → β} (hf : ComputableInPolyTime f encA encB) : IsComputable f encA encB :=
  hf.isComputable

/-- Any `Computable` function `ℕ → ℕ` is `IsComputable` under `encNat`. -/
theorem isComputable_nat_of_computable {f : ℕ → ℕ} (hf : Computable f) :
    IsComputable f encNat encNat := by
  have h := (Turing.MultiTapeTM.isComputable_iff_computable (α := ℕ) (β := ℕ) (f := f)).mpr hf
  have henc : (Encodable.encode' ℕ).trans encNat = encNat := by
    ext n; rfl
  rwa [henc] at h

/-- Any `IsComputable` function `ℕ → ℕ` under `encNat` is `Computable`. -/
theorem computable_of_isComputable_nat {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    Computable f := by
  have henc : (Encodable.encode' ℕ).trans encNat = encNat := by
    ext n; rfl
  exact (Turing.MultiTapeTM.isComputable_iff_computable (α := ℕ) (β := ℕ) (f := f)).mp
    (by rwa [henc])

/-- Constant functions `ℕ → ℕ` are `IsComputable`. -/
theorem isComputable_nat_const (c : ℕ) : IsComputable (fun _ : ℕ => c) encNat encNat :=
  isComputable_nat_of_computable (Computable.const (α := ℕ) c)

/-- Pointwise maximum of two computable functions `ℕ → ℕ` is computable. -/
theorem isComputable_nat_max {f g : ℕ → ℕ} (hf : IsComputable f encNat encNat)
    (hg : IsComputable g encNat encNat) :
    IsComputable (fun n => max (f n) (g n)) encNat encNat := by
  have hf' := computable_of_isComputable_nat hf
  have hg' := computable_of_isComputable_nat hg
  have hmax : Computable (fun p : ℕ × ℕ => max p.1 p.2) := by
    have haddsub : Computable (fun p : ℕ × ℕ => p.1 + (p.2 - p.1)) :=
      (Primrec.nat_add.comp Primrec.fst
        (Primrec.nat_sub.comp Primrec.snd Primrec.fst)).to_comp
    exact haddsub.of_eq fun p => by omega
  exact isComputable_nat_of_computable (hmax.comp (Computable.pair hf' hg'))

/-- Prefix sum `n ↦ ∑ j ∈ Finset.range (n + 1), f j` of a computable function `f : ℕ → ℕ`
is computable. -/
theorem isComputable_nat_prefixSum {f : ℕ → ℕ} (hf : IsComputable f encNat encNat) :
    IsComputable (fun n => ∑ j ∈ Finset.range (n + 1), f j) encNat encNat := by
  have hf' := computable_of_isComputable_nat hf
  have hrec : Computable (fun n : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k acc => acc + f (k + 1)) n) := by
    have hstep : Computable (fun p : ℕ × (ℕ × ℕ) => p.2.2 + f (p.2.1 + 1)) := by
      have h1 : Computable (fun p : ℕ × (ℕ × ℕ) => p.2.2) :=
        (Primrec.snd.comp Primrec.snd).to_comp
      have h2 : Computable (fun p : ℕ × (ℕ × ℕ) => f (p.2.1 + 1)) :=
        hf'.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp
      exact Computable₂.comp Primrec.nat_add.to_comp.to₂ h1 h2
    have h0 : Computable (fun _ : ℕ => f 0) := Computable.const (α := ℕ) (f 0)
    have hr : Partrec (fun n : ℕ =>
        Nat.rec (motive := fun _ => Part ℕ) (Part.some (f 0))
          (fun k ih => ih.bind fun acc => Part.some (acc + f (k + 1))) n) :=
      Partrec.nat_rec Computable.id h0 hstep.partrec.to₂
    exact hr.of_eq fun n => by
      induction n with
      | zero => rfl
      | succ k ih =>
        change (Nat.rec (motive := fun _ => Part ℕ) (Part.some (f 0))
          (fun k ih => ih.bind fun acc => Part.some (acc + f (k + 1))) k).bind
          (fun acc => Part.some (acc + f (k + 1))) = _
        rw [ih]
        simp [Part.bind_some]
  refine isComputable_nat_of_computable (hrec.of_eq fun n => ?_)
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]

/-- Composition of prefix sum with a computable function `g : ℕ → ℕ` is computable. -/
theorem isComputable_nat_prefixSum_comp {f g : ℕ → ℕ} (hf : IsComputable f encNat encNat)
    (hg : IsComputable g encNat encNat) :
    IsComputable (fun n => ∑ j ∈ Finset.range (g n + 1), f j) encNat encNat :=
  (isComputable_nat_prefixSum hf).comp hg

/-- Every query issued by `queryWords words` belongs to `words`. -/
theorem mem_queriesWith_queryWords (answer : Unit × List Bool → List Bool)
    (words : List (List Bool)) {q : Unit × List Bool}
    (hq : q ∈ OracleComp.queriesWith answer (queryWords words)) :
    q.2 ∈ words := by
  have key : ∀ (ws : List (List Bool)) (acc : List Bool),
      ∀ r ∈ OracleComp.queriesWith answer
        (OracleComp.iterate ws.length queryWordsStep (ws, acc)),
      r.2 ∈ ws := by
    intro ws
    induction ws with
    | nil =>
      intro acc r hr
      simp [OracleComp.queriesWith_pure] at hr
    | cons w ws ih =>
      intro acc r hr
      rw [List.length_cons, OracleComp.iterate_succ_bind, OracleComp.queriesWith_bind] at hr
      rw [List.mem_append] at hr
      rcases hr with hstep | hrest
      · simp only [queryWordsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
          List.headD_cons, OracleComp.queriesWith_map, OracleComp.queriesWith_query,
          List.mem_singleton] at hstep
        subst hstep
        exact List.mem_cons_self
      · have hnext : OracleComp.interpret (m := Id) answer (queryWordsStep (w :: ws, acc)) =
            (ws, acc ++ [List.take 1 (answer ((), w)) == [true]]) := by
          simp only [queryWordsStep, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, OracleComp.interpret_map, OracleComp.interpret_query]
          rfl
        rw [hnext] at hrest
        exact List.mem_cons_of_mem w (ih _ r hrest)
  rw [queryWords, OracleComp.queriesWith_map] at hq
  exact key words [] q hq

/-- Boolean XOR fold over a list of Booleans. -/
@[expose]
def boolListXor (bs : List Bool) : Bool :=
  bs.foldl xor false

theorem boolListXor_def (bs : List Bool) :
    boolListXor bs = (bs.foldl xor false) := rfl

theorem boolListXor_eq_fun : boolListXor = fun bs => bs.foldl xor false := rfl

theorem boolListXor_nil : boolListXor [] = false := rfl

theorem boolListXor_cons (b : Bool) (bs : List Bool) :
    boolListXor (b :: bs) = xor b (boolListXor bs) := by
  unfold boolListXor
  have hgen : ∀ (init : Bool) (xs : List Bool),
      xs.foldl xor init = xor init (xs.foldl xor false) := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init x), ih x, Bool.xor_assoc]
  simpa [List.foldl_cons, Bool.false_xor] using hgen b bs

theorem boolListXor_append (bs₁ bs₂ : List Bool) :
    boolListXor (bs₁ ++ bs₂) = xor (boolListXor bs₁) (boolListXor bs₂) := by
  induction bs₁ with
  | nil => simp [boolListXor_nil]
  | cons b bs₁ ih => simp [boolListXor_cons, ih]

/-- `boolListXor` of decision Booleans is `true` iff an odd number of entries are `true`. -/
theorem boolListXor_eq_decide_odd_countP {α : Type*} (xs : List α) (p : α → Bool) :
    boolListXor (xs.map p) = decide (Odd (xs.countP p)) := by
  induction xs with
  | nil => simp [boolListXor_nil]
  | cons x xs ih =>
    simp only [List.map_cons, boolListXor_cons, ih, List.countP_cons]
    cases hp : p x with
    | false => simp
    | true =>
      simp only [↓reduceIte, Bool.true_xor]
      by_cases hodd : Odd (xs.countP p)
      · have heven : ¬Odd (xs.countP p + 1) := by
          rcases hodd with ⟨k, hk⟩
          rintro ⟨m, hm⟩
          omega
        simp [hodd, heven]
      · have hodd' : Odd (xs.countP p + 1) := by
          rcases Nat.even_or_odd (xs.countP p) with ⟨k, hk⟩ | h
          · exact ⟨k, by omega⟩
          · exact absurd h hodd
        simp [hodd, hodd']

/-- `boolListXor` is computable in polynomial time on `encBits`. -/
theorem computableInPolyTime_boolListXor :
    ComputableInPolyTime boolListXor encBits encBool := by
  unfold boolListXor
  refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encBits) (encB := encBool)
    (list := id) (init := fun _ => false) (step := xor)
    ComputableInPolyTime.id' (ComputableInPolyTime.const false)
    (ComputableInPolyTime.of_finite fun p : Bool × Bool => xor p.1 p.2)
    (B := fun _ => 1) (PolyBounded.const 1) fun _ _ _ => by simp

/-- Split a raw bitstring `bits` into chunks of lengths specified by `lens`. -/
@[expose]
def splitByLengths : List ℕ → List Bool → List (List Bool)
  | [], _ => []
  | n :: ns, bits => bits.take n :: splitByLengths ns (bits.drop n)

theorem splitByLengths_flatten (chunks : List (List Bool)) :
    splitByLengths (chunks.map List.length) chunks.flatten = chunks := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons, List.flatten_cons, splitByLengths,
      List.take_left, List.drop_left, ih]

/-- Tail-recursive step implementing `splitByLengths` so we can certify polynomial time cleanly. -/
private def splitByLengthsAcc (lens : List ℕ) (bits : List Bool) : List (List Bool) :=
  (lens.foldl (fun (st : List Bool × List (List Bool)) (n : ℕ) =>
    (st.1.drop n, st.2 ++ [st.1.take n])) (bits, [])).2

private theorem splitByLengthsAcc_eq (lens : List ℕ) (bits : List Bool) :
    splitByLengthsAcc lens bits = splitByLengths lens bits := by
  have hgen : ∀ (ns : List ℕ) (bs : List Bool) (acc : List (List Bool)),
      (ns.foldl (fun (st : List Bool × List (List Bool)) (n : ℕ) =>
        (st.1.drop n, st.2 ++ [st.1.take n])) (bs, acc)).2 =
      acc ++ splitByLengths ns bs := by
    intro ns
    induction ns with
    | nil => intro bs acc; simp [splitByLengths]
    | cons n ns ih =>
      intro bs acc
      simp only [List.foldl_cons, splitByLengths, ih, List.append_assoc, List.singleton_append]
  simpa [splitByLengthsAcc] using hgen lens bits []

private theorem computableInPolyTime_splitByLengths :
    ComputableInPolyTime (fun p : List ℕ × List Bool => splitByLengths p.1 p.2)
      (encPair (encList encUnary) encBits) (encList encBits) := by
  have heq : (fun p : List ℕ × List Bool => splitByLengths p.1 p.2) =
      fun p => splitByLengthsAcc p.1 p.2 :=
    funext fun p => (splitByLengthsAcc_eq p.1 p.2).symm
  rw [heq]
  unfold splitByLengthsAcc
  have hstep : ComputableInPolyTime
      (fun q : (List Bool × List (List Bool)) × ℕ =>
        (q.1.1.drop q.2, q.1.2 ++ [q.1.1.take q.2]))
      (encPair (encPair encBits (encList encBits)) encUnary)
      (encPair encBits (encList encBits)) := by
    refine ComputableInPolyTime.pair (enc₁ := encBits) (enc₂ := encList encBits) ?_ ?_
    · exact ComputableInPolyTime.bitsDropWithInput
        ((ComputableInPolyTime.fst encBits (encList encBits)).comp
          (ComputableInPolyTime.fst (encPair encBits (encList encBits)) encUnary))
        (ComputableInPolyTime.snd (encPair encBits (encList encBits)) encUnary)
    · exact ComputableInPolyTime.listAppend'
        ((ComputableInPolyTime.snd encBits (encList encBits)).comp
          (ComputableInPolyTime.fst (encPair encBits (encList encBits)) encUnary))
        (ComputableInPolyTime.cons'
          (ComputableInPolyTime.bitsTakeWithInput
            ((ComputableInPolyTime.fst encBits (encList encBits)).comp
              (ComputableInPolyTime.fst (encPair encBits (encList encBits)) encUnary))
            (ComputableInPolyTime.snd (encPair encBits (encList encBits)) encUnary))
          (ComputableInPolyTime.const []))
  have hfold : ComputableInPolyTime
      (fun p : List ℕ × List Bool =>
        p.1.foldl (fun (st : List Bool × List (List Bool)) (n : ℕ) =>
          (st.1.drop n, st.2 ++ [st.1.take n])) (p.2, []))
      (encPair (encList encUnary) encBits) (encPair encBits (encList encBits)) := by
    refine ComputableInPolyTime.foldl'
      (encA := encUnary) (encL := encList encUnary) (encB := encPair encBits (encList encBits))
      (list := Prod.fst) (init := fun p => (p.2, []))
      (ComputableInPolyTime.fst _ _)
      (ComputableInPolyTime.pair (enc₁ := encBits) (enc₂ := encList encBits)
        (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const []))
      hstep
      (B := fun p => 2 * (p.2.length + 1) + 1 + 2 * (p.1.length + 1) * (p.2.length + 1) + 2)
      ?_ ?_
    · refine PolyBounded.of_forall_le 8 2 fun p => ?_
      have hlen1 : p.1.length ≤ (encList encUnary p.1).length :=
        length_le_length_encList encUnary p.1
      have hpair : (encPair (encList encUnary) encBits p).length =
          2 * (encList encUnary p.1).length + 1 + p.2.length := by
        simp
      have h1 : p.1.length ≤ (encPair (encList encUnary) encBits p).length := by omega
      have h2 : p.2.length ≤ (encPair (encList encUnary) encBits p).length := by omega
      nlinarith
    · intro p i hi
      have hinv : ∀ (ns : List ℕ) (bs : List Bool) (acc : List (List Bool)),
          let res := ns.foldl (fun (st : List Bool × List (List Bool)) (n : ℕ) =>
            (st.1.drop n, st.2 ++ [st.1.take n])) (bs, acc)
          res.1.length ≤ bs.length ∧
          res.2.length = acc.length + ns.length ∧
          ∀ c ∈ res.2, c ∈ acc ∨ c.length ≤ bs.length := by
        intro ns
        induction ns with
        | nil =>
          intro bs acc
          exact ⟨le_rfl, by simp, fun c hc => Or.inl hc⟩
        | cons n ns ih =>
          intro bs acc
          simp only [List.foldl_cons]
          have h := ih (bs.drop n) (acc ++ [bs.take n])
          have hdrop : (bs.drop n).length ≤ bs.length := by
            rw [List.length_drop]; omega
          have htake : (bs.take n).length ≤ bs.length := by
            rw [List.length_take]; omega
          refine ⟨h.1.trans hdrop, ?_, ?_⟩
          · rw [h.2.1, List.length_append, List.length_singleton, List.length_cons]
            omega
          · intro c hc
            rcases h.2.2 c hc with hc' | hlen
            · rw [List.mem_append, List.mem_singleton] at hc'
              rcases hc' with hc'' | rfl
              · exact Or.inl hc''
              · exact Or.inr htake
            · exact Or.inr (hlen.trans hdrop)
      have h := hinv (p.1.take i) p.2 []
      set res := (p.1.take i).foldl (fun (st : List Bool × List (List Bool)) (n : ℕ) =>
        (st.1.drop n, st.2 ++ [st.1.take n])) (p.2, [])
      have hres1 : res.1.length ≤ p.2.length := h.1
      have hres2len : res.2.length ≤ p.1.length := by
        have := h.2.1
        simp only [List.length_nil, zero_add, List.length_take] at this
        omega
      have hres2el : ∀ c ∈ res.2, c.length ≤ p.2.length := fun c hc => by
        rcases h.2.2 c hc with hnil | hle
        · simp at hnil
        · exact hle
      have henc2 : (encList encBits res.2).length ≤ res.2.length * (2 * p.2.length + 1) := by
        have := length_encList_le encBits res.2 (b := p.2.length) hres2el
        simpa [Nat.mul_comm] using this
      rw [length_encPair]
      simp only [encBits_apply]
      nlinarith
  exact (ComputableInPolyTime.snd encBits (encList encBits)).comp hfold

end Helpers

/-! ### Non-Adaptive Parameterised Query-List Reductions -/

section QueryListReduction

/-- A non-adaptive parameterised query-list (truth-table) reduction from `(A, κA)` to `(B, κB)`:
given `(a, pad)`, it computes a list of target instances `queries (a, pad)` in polynomial time in
`|encA a| + pad`, queries the `B`-oracle on each of them, and combines the resulting answer bits via
`post ((a, pad), answers)` in polynomial time. Whenever `pad ≥ f (κA a)`, the combined answer
decides `a ∈ A` and every query `b` satisfies `κB b ≤ g (κA a)`. -/
structure FPTQueryListReduction {α β : Type} (encA : α ↪ List Bool) (encB : β ↪ List Bool)
    (κA : α → ℕ) (κB : β → ℕ) (A : Set α) (B : Set β) where
  /-- Polynomial-time query generator parameterized by unary budget `pad`. -/
  queries : α × ℕ → List β
  /-- Polynomial-time post-processing of the Boolean oracle replies. -/
  post : (α × ℕ) × List Bool → Bool
  /-- Computable padding threshold function. -/
  f : ℕ → ℕ
  /-- Computable output parameter bound. -/
  g : ℕ → ℕ
  /-- `f` is computable. -/
  hf : IsComputable f encNat encNat
  /-- `g` is computable. -/
  hg : IsComputable g encNat encNat
  /-- `queries` runs in polynomial time in `|encA a| + pad`. -/
  hqueries : ComputableInPolyTime queries (encPair encA encUnary) (encList encB)
  /-- `post` runs in polynomial time in `|encA a| + pad + |answers|`. -/
  hpost : ComputableInPolyTime post (encPair (encPair encA encUnary) encBits) encBool
  /-- Semantic correctness for every `pad ≥ f (κA a)`. -/
  hcorrect :
    ∀ (a : α) (pad : ℕ), f (κA a) ≤ pad →
      post ((a, pad),
          (queries (a, pad)).map (fun b => @decide (b ∈ B) (Classical.propDecidable _))) =
        @decide (a ∈ A) (Classical.propDecidable _)
  /-- Parameter bound on all emitted queries for every `pad ≥ f (κA a)`. -/
  hparam : ∀ (a : α) (pad : ℕ), f (κA a) ≤ pad →
    ∀ b ∈ queries (a, pad), κB b ≤ g (κA a)

/-- Every non-adaptive `FPTQueryListReduction` yields an `FPTTuringReducible` witness. -/
theorem FPTQueryListReduction.toFPTTuringReducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (R : FPTQueryListReduction encA encB κA κB A B) :
    FPTTuringReducible encA encB κA κB A B := by
  classical
  let words : α × ℕ → List (List Bool) := fun p => (R.queries p).map encB
  have hwords : ComputableInPolyTime words (encPair encA encUnary) (encList encBits) := by
    have hmap : ComputableInPolyTime (List.map encB) (encList encB) (encList encBits) :=
      ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.id' (encIn := encList encB)) fun bs => by
        simp [encList, List.flatMap_map, Function.comp_def]
    exact hmap.comp R.hqueries
  let prog : α × ℕ → WordQueryComp Unit Bool := fun p =>
    (fun ans => R.post (p, ans)) <$> queryWords (words p)
  refine ⟨prog, R.f, R.g, R.hf, R.hg, ?_, ?_, ?_⟩
  · have hq : IsOraclePPTOn (encPair encA encUnary) encBits
        (fun p => OracleComp.interpret ProbOracleComp.query (queryWords (words p))) :=
      isOraclePPTOn_queryWords.preprocess hwords
    simpa only [prog, OracleComp.interpret_map] using
      hq.map_with (f := fun p ans => R.post (p, ans)) R.hpost
  · intro a pad hpad
    simp only [prog, OracleComp.interpret_map, interpret_queryWords, words, List.map_map]
    have hmap_eq : ((fun word => decide (word ∈ encB '' B)) ∘ encB) =
        fun b => decide (b ∈ B) := by
      funext b
      simp
    rw [hmap_eq]
    exact R.hcorrect a pad hpad
  · intro a pad hpad q hq
    simp only [prog, OracleComp.queriesWith_map] at hq
    have hmem := mem_queriesWith_queryWords _ _ hq
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hbeq⟩
    exact ⟨b, hbeq, R.hparam a pad hpad b hb⟩

/-- Reflexivity of `FPTQueryListReduction`. -/
noncomputable def FPTQueryListReduction.refl {α : Type} (encA : α ↪ List Bool) (κA : α → ℕ)
    (A : Set α) : FPTQueryListReduction encA encA κA κA A A where
  queries p := [p.1]
  post q := q.2.headD false
  f _ := 0
  g n := n
  hf := isComputable_nat_const 0
  hg := isComputable_id encNat
  hqueries := ComputableInPolyTime.cons' (ComputableInPolyTime.fst encA encUnary)
    (ComputableInPolyTime.const [])
  hpost := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableInPolyTime.snd _ _)
  hcorrect a _ _ := by classical simp
  hparam _ _ _ b hb := by
    simp only [List.mem_singleton] at hb
    subst hb
    exact le_rfl

/-- Construct a 1-query (many-one) `FPTQueryListReduction`. -/
noncomputable def FPTQueryListReduction.of_manyOne {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (red : α × ℕ → β) (f g : ℕ → ℕ)
    (hf : IsComputable f encNat encNat) (hg : IsComputable g encNat encNat)
    (hred : ComputableInPolyTime red (encPair encA encUnary) encB)
    (hcorrect : ∀ a pad, f (κA a) ≤ pad → (red (a, pad) ∈ B ↔ a ∈ A))
    (hparam : ∀ a pad, f (κA a) ≤ pad → κB (red (a, pad)) ≤ g (κA a)) :
    FPTQueryListReduction encA encB κA κB A B where
  queries p := [red p]
  post q := q.2.headD false
  f := f
  g := g
  hf := hf
  hg := hg
  hqueries := ComputableInPolyTime.cons' hred (ComputableInPolyTime.const [])
  hpost := (ComputableInPolyTime.headD (encA := encBool) (encL := encBits) false).comp
    (ComputableInPolyTime.snd _ _)
  hcorrect a pad hpad := by
    classical
    simp only [List.map_singleton, List.headD_cons, decide_eq_decide]
    exact hcorrect a pad hpad
  hparam a pad hpad b hb := by
    simp only [List.mem_singleton] at hb
    subst hb
    exact hparam a pad hpad

/-- Construct a non-adaptive XOR `FPTQueryListReduction` (`a ∈ A ↔ Odd #{b ∈ queries | b ∈ B}`). -/
noncomputable def FPTQueryListReduction.of_xor {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {A : Set α} {B : Set β}
    (queries : α × ℕ → List β) (f g : ℕ → ℕ)
    (hf : IsComputable f encNat encNat) (hg : IsComputable g encNat encNat)
    (hqueries : ComputableInPolyTime queries (encPair encA encUnary) (encList encB))
    (hcorrect :
      ∀ a pad, f (κA a) ≤ pad →
        (Odd ((queries (a, pad)).countP
            (fun b => @decide (b ∈ B) (Classical.propDecidable _))) ↔
          a ∈ A))
    (hparam : ∀ a pad, f (κA a) ≤ pad → ∀ b ∈ queries (a, pad), κB b ≤ g (κA a)) :
    FPTQueryListReduction encA encB κA κB A B where
  queries := queries
  post q := boolListXor q.2
  f := f
  g := g
  hf := hf
  hg := hg
  hqueries := hqueries
  hpost := computableInPolyTime_boolListXor.comp (ComputableInPolyTime.snd _ _)
  hcorrect a pad hpad := by
    classical
    rw [boolListXor_eq_decide_odd_countP, decide_eq_decide]
    exact hcorrect a pad hpad
  hparam := hparam

/-- Transitivity of `FPTQueryListReduction`. -/
noncomputable def FPTQueryListReduction.trans {α β γ : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {κA : α → ℕ} {κB : β → ℕ} {κC : γ → ℕ} {A : Set α} {B : Set β} {C : Set γ}
    (R₁ : FPTQueryListReduction encA encB κA κB A B)
    (R₂ : FPTQueryListReduction encB encC κB κC B C) :
    FPTQueryListReduction encA encC κA κC A C where
  queries p := (R₁.queries p).flatMap fun b => R₂.queries (b, p.2)
  post q :=
    let bs := R₁.queries q.1
    let lens := bs.map fun b => (R₂.queries (b, q.1.2)).length
    let chunks := splitByLengths lens q.2
    let bAns := (bs.zip chunks).map fun bc => R₂.post ((bc.1, q.1.2), bc.2)
    R₁.post (q.1, bAns)
  f k := max (R₁.f k) (∑ j ∈ Finset.range (R₁.g k + 1), R₂.f j)
  g k := ∑ j ∈ Finset.range (R₁.g k + 1), R₂.g j
  hf := isComputable_nat_max R₁.hf (isComputable_nat_prefixSum_comp R₂.hf R₁.hg)
  hg := isComputable_nat_prefixSum_comp R₂.hg R₁.hg
  hqueries := by
    exact ComputableInPolyTime.flatMapWithInput R₁.hqueries
      (R₂.hqueries.comp (ComputableInPolyTime.pair
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.fst _ _))))
  hpost := by
    have hbs : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => R₁.queries q.1)
        (encPair (encPair encA encUnary) encBits) (encList encB) :=
      R₁.hqueries.comp (ComputableInPolyTime.fst _ _)
    have hpad : ComputableInPolyTime (fun q : (α × ℕ) × List Bool => q.1.2)
        (encPair (encPair encA encUnary) encBits) encUnary :=
      (ComputableInPolyTime.snd encA encUnary).comp (ComputableInPolyTime.fst _ _)
    have hR2q : ComputableInPolyTime
        (fun p : ((α × ℕ) × List Bool) × β => (R₂.queries (p.2, p.1.1.2)).length)
        (encPair (encPair (encPair encA encUnary) encBits) encB) encUnary :=
      (ComputableInPolyTime.length (enc := encC)).comp
        (R₂.hqueries.comp (ComputableInPolyTime.pair
          (ComputableInPolyTime.snd _ _)
          (hpad.comp (ComputableInPolyTime.fst _ _))))
    have hlens : ComputableInPolyTime
        (fun q : (α × ℕ) × List Bool =>
          (R₁.queries q.1).map fun b => (R₂.queries (b, q.1.2)).length)
        (encPair (encPair encA encUnary) encBits) (encList encUnary) :=
      ComputableInPolyTime.mapWithInput hbs hR2q
    have hchunks : ComputableInPolyTime
        (fun q : (α × ℕ) × List Bool =>
          splitByLengths ((R₁.queries q.1).map fun b => (R₂.queries (b, q.1.2)).length) q.2)
        (encPair (encPair encA encUnary) encBits) (encList encBits) :=
      computableInPolyTime_splitByLengths.comp
        (ComputableInPolyTime.pair (enc₁ := encList encUnary) (enc₂ := encBits)
          hlens (ComputableInPolyTime.snd _ _))
    have hzip : ComputableInPolyTime
        (fun q : (α × ℕ) × List Bool =>
          (R₁.queries q.1).zip
            (splitByLengths ((R₁.queries q.1).map fun b => (R₂.queries (b, q.1.2)).length) q.2))
        (encPair (encPair encA encUnary) encBits) (encList (encPair encB encBits)) :=
      (ComputableInPolyTime.zip (encA := encB) (encB := encBits)).comp
        (ComputableInPolyTime.pair (enc₁ := encList encB) (enc₂ := encList encBits) hbs hchunks)
    have hstep : ComputableInPolyTime
        (fun p : ((α × ℕ) × List Bool) × (β × List Bool) =>
          R₂.post ((p.2.1, p.1.1.2), p.2.2))
        (encPair (encPair (encPair encA encUnary) encBits) (encPair encB encBits)) encBool :=
      R₂.hpost.comp (ComputableInPolyTime.pair (enc₁ := encPair encB encUnary) (enc₂ := encBits)
        (ComputableInPolyTime.pair (enc₁ := encB) (enc₂ := encUnary) (enc := encPair encB encUnary)
          ((ComputableInPolyTime.fst encB encBits).comp (ComputableInPolyTime.snd _ _))
          (hpad.comp (ComputableInPolyTime.fst _ _)))
        ((ComputableInPolyTime.snd encB encBits).comp (ComputableInPolyTime.snd _ _)))
    have hbAnsList : ComputableInPolyTime
        (fun q : (α × ℕ) × List Bool =>
          ((R₁.queries q.1).zip
            (splitByLengths ((R₁.queries q.1).map fun b => (R₂.queries (b, q.1.2)).length) q.2)).map
              fun bc => R₂.post ((bc.1, q.1.2), bc.2))
        (encPair (encPair encA encUnary) encBits) (encList encBool) :=
      ComputableInPolyTime.mapWithInput hzip hstep
    have hconv : ComputableInPolyTime (id : List Bool → List Bool) (encList encBool) encBits := by
      have hfold : ComputableInPolyTime
          (fun bs : List Bool => bs.foldl (fun acc b => acc ++ [b]) [])
          (encList encBool) encBits := by
        refine ComputableInPolyTime.foldl' (encA := encBool) (encL := encList encBool)
          (encB := encBits) (list := id) (init := fun _ => [])
          (step := fun acc b => acc ++ [b])
          ComputableInPolyTime.id' (ComputableInPolyTime.const [])
          (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.snd encBits encBool)
              fun _ => rfl))
          (B := fun bs => (encList encBool bs).length)
          (PolyBounded.of_forall_le 1 1 fun bs => by simp)
          fun bs i hi => ?_
        have hlen : ((bs.take i).foldl (fun acc b => acc ++ [b]) []).length =
            (bs.take i).length := by
          have hgen : ∀ (l : List Bool) (acc : List Bool),
              (l.foldl (fun a b => a ++ [b]) acc).length = acc.length + l.length := by
            intro l; induction l with
            | nil => intro acc; simp
            | cons x xs ih =>
              intro acc
              rw [List.foldl_cons, ih, List.length_append, List.length_singleton, List.length_cons]
              omega
          simpa using hgen (bs.take i) []
        change ((bs.take i).foldl (fun acc b => acc ++ [b]) []).length ≤ (encList encBool bs).length
        rw [hlen, List.length_take]
        have hbl : bs.length ≤ (encList encBool bs).length :=
          length_le_length_encList encBool bs
        omega
      have heq : (id : List Bool → List Bool) =
          fun bs => bs.foldl (fun acc b => acc ++ [b]) [] := by
        funext bs
        have hgen : ∀ (l acc : List Bool),
            l.foldl (fun a b => a ++ [b]) acc = acc ++ l := by
          intro l; induction l with
          | nil => intro acc; simp
          | cons x xs ih => intro acc; simp [ih, List.append_assoc]
        simpa using (hgen bs []).symm
      rw [heq]
      exact hfold
    have hbAnsBits := hconv.comp hbAnsList
    exact R₁.hpost.comp (ComputableInPolyTime.pair (enc₁ := encPair encA encUnary) (enc₂ := encBits)
      (ComputableInPolyTime.fst _ _) hbAnsBits)
  hcorrect a pad hpad := by
    classical
    have hpad1 : R₁.f (κA a) ≤ pad := le_trans (le_max_left _ _) hpad
    have hpad2 : ∀ b ∈ R₁.queries (a, pad), R₂.f (κB b) ≤ pad := fun b hb => by
      have hkb : κB b ≤ R₁.g (κA a) := R₁.hparam a pad hpad1 b hb
      have hle : R₂.f (κB b) ≤ ∑ j ∈ Finset.range (R₁.g (κA a) + 1), R₂.f j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb))
      exact hle.trans ((le_max_right _ _).trans hpad)
    dsimp only
    let bs := R₁.queries (a, pad)
    let chunks := bs.map fun b => (R₂.queries (b, pad)).map fun c => decide (c ∈ C)
    have hflat : ((bs.flatMap fun b => R₂.queries (b, pad)).map fun c => decide (c ∈ C)) =
        chunks.flatten := by
      dsimp only [chunks]
      induction bs with
      | nil => rfl
      | cons b l ih => simp [List.flatMap_cons, List.map_append, ih]
    have hlens : (bs.map fun b => (R₂.queries (b, pad)).length) = chunks.map List.length := by
      simp [chunks, List.map_map]
    rw [hflat, hlens, splitByLengths_flatten]
    have hzip : (bs.zip chunks).map (fun bc => R₂.post ((bc.1, pad), bc.2)) =
        bs.map fun b => decide (b ∈ B) := by
      have hgen : ∀ (l : List β), (∀ b ∈ l, R₂.f (κB b) ≤ pad) →
          (l.zip (l.map fun b => (R₂.queries (b, pad)).map fun c => decide (c ∈ C))).map
            (fun bc => R₂.post ((bc.1, pad), bc.2)) = l.map fun b => decide (b ∈ B) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons b l ih =>
          intro hall
          simp only [List.map_cons, List.zip_cons_cons,
            R₂.hcorrect b pad (hall b List.mem_cons_self),
            ih fun x hx => hall x (List.mem_cons_of_mem b hx)]
      exact hgen bs hpad2
    rw [hzip]
    exact R₁.hcorrect a pad hpad1
  hparam a pad hpad c hc := by
    have hpad1 : R₁.f (κA a) ≤ pad := le_trans (le_max_left _ _) hpad
    rw [List.mem_flatMap] at hc
    rcases hc with ⟨b, hb, hc⟩
    have hkb : κB b ≤ R₁.g (κA a) := R₁.hparam a pad hpad1 b hb
    have hpad2 : R₂.f (κB b) ≤ pad :=
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb))).trans ((le_max_right _ _).trans hpad)
    exact (R₂.hparam b pad hpad2 c hc).trans
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hkb)))

/-- Monotonicity of `⊕Sub(ℋ)` under inclusion of pattern graph classes `ℋ₁ ⊆ ℋ₂`. -/
noncomputable def paritySub_mono {ℋ₁ ℋ₂ : Set Graph} (hsub : ℋ₁ ⊆ ℋ₂) :
    FPTQueryListReduction (encSubInstanceOn ℋ₁) (encSubInstanceOn ℋ₂)
      (paramSub ℋ₁) (paramSub ℋ₂) (ParitySub ℋ₁) (ParitySub ℋ₂) :=
  FPTQueryListReduction.of_manyOne
    (red := fun p => ⟨p.1.1, hsub p.1.2⟩)
    (f := fun _ => 0) (g := id)
    (isComputable_nat_const 0) (isComputable_id encNat)
    (ComputableInPolyTime.of_enc_eq (ComputableInPolyTime.fst (encSubInstanceOn ℋ₁) encUnary)
      fun _ => rfl)
    (fun _ _ _ => Iff.rfl)
    (fun _ _ _ => le_rfl)

end QueryListReduction

/-! ### Polynomial-Time Deduplication (`dedupFirst`) -/

section DedupFirst

/-- Polynomial-time dedup keeping the first occurrence of each element (equivalent up to
permutation to `List.dedup`, with `Nodup` and identical membership). -/
@[expose]
def dedupFirst {α : Type*} [DecidableEq α] (l : List α) : List α :=
  l.foldl (fun acc a => if a ∈ acc then acc else acc ++ [a]) []

theorem mem_dedupFirst {α : Type*} [DecidableEq α] {l : List α} {a : α} :
    a ∈ dedupFirst l ↔ a ∈ l := by
  have hgen : ∀ (xs acc : List α),
      a ∈ xs.foldl (fun r x => if x ∈ r then r else r ++ [x]) acc ↔ a ∈ acc ∨ a ∈ xs := by
    intro xs
    induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.mem_cons]
      split_ifs with hx
      · constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl hx
          · exact Or.inr h
      · simp only [List.mem_append, List.mem_singleton]
        tauto
  simpa [dedupFirst] using hgen l []

theorem nodup_dedupFirst {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).Nodup := by
  have hgen : ∀ (xs acc : List α), acc.Nodup →
      (xs.foldl (fun r x => if x ∈ r then r else r ++ [x]) acc).Nodup := by
    intro xs
    induction xs with
    | nil => intro acc h; exact h
    | cons x xs ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      split_ifs with hx
      · exact ih acc hacc
      · refine ih _ ?_
        rw [List.nodup_append]
        refine ⟨hacc, List.nodup_singleton x, fun y hy z hz heq => ?_⟩
        rw [List.mem_singleton] at hz
        subst hz; subst heq
        exact hx hy
  exact hgen l [] List.nodup_nil

theorem dedupFirst_perm_dedup {α : Type*} [DecidableEq α] (l : List α) :
    (dedupFirst l).Perm l.dedup :=
  (List.perm_ext_iff_of_nodup (nodup_dedupFirst l) (List.nodup_dedup l)).mpr fun a => by
    rw [mem_dedupFirst, List.mem_dedup]

theorem computableInPolyTime_dedupFirst {α : Type} [DecidableEq α] (encA : α ↪ List Bool) :
    ComputableInPolyTime (dedupFirst (α := α)) (encList encA) (encList encA) := by
  unfold dedupFirst
  have hstep : ComputableInPolyTime
      (fun p : List α × α => if p.2 ∈ p.1 then p.1 else p.1 ++ [p.2])
      (encPair (encList encA) encA) (encList encA) := by
    have hite : ComputableInPolyTime
        (fun p : List α × α => if decide (p.2 ∈ p.1) = true then p.1 else p.1 ++ [p.2])
        (encPair (encList encA) encA) (encList encA) :=
      ComputableInPolyTime.ite
        (ComputableInPolyTime.decide_mem
          (ComputableInPolyTime.fst (encList encA) encA)
          (ComputableInPolyTime.snd (encList encA) encA))
        (ComputableInPolyTime.fst _ _)
        (ComputableInPolyTime.listAppend' (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.cons' (ComputableInPolyTime.snd _ _)
            (ComputableInPolyTime.const [])))
    have heq : (fun p : List α × α => if p.2 ∈ p.1 then p.1 else p.1 ++ [p.2]) =
        fun p => if decide (p.2 ∈ p.1) = true then p.1 else p.1 ++ [p.2] := by
      funext p; simp
    rw [heq]
    exact hite
  refine ComputableInPolyTime.foldl' (encA := encA) (encL := encList encA) (encB := encList encA)
    (list := id) (init := fun _ => [])
    ComputableInPolyTime.id' (ComputableInPolyTime.const []) hstep
    (B := fun l => (encList encA l).length)
    (PolyBounded.of_forall_le 1 1 fun _ => by simp)
    fun l i hi => ?_
  have hsub : ∀ (xs acc : List α),
      (encList encA (xs.foldl (fun a x => if x ∈ a then a else a ++ [x]) acc)).length ≤
        (encList encA acc).length + (encList encA xs).length := by
    intro xs
    induction xs with
    | nil => intro acc; simp [length_encList]
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 := ih (if x ∈ acc then acc else acc ++ [x])
      have h2 : (encList encA (if x ∈ acc then acc else acc ++ [x])).length ≤
          (encList encA acc).length + (2 * (encA x).length + 1) := by
        split_ifs
        · omega
        · rw [length_encList, List.map_append, List.sum_append, ← length_encList]
          simp [length_encList]
      have h3 : (encList encA (x :: xs)).length =
          (2 * (encA x).length + 1) + (encList encA xs).length := by
        rw [length_encList, List.map_cons, List.sum_cons, ← length_encList]
      omega
  have h0 := hsub (l.take i) []
  have htake : (encList encA (l.take i)).length ≤ (encList encA l).length :=
    length_encList_take_le encA l i
  have hnil : (encList encA []).length = 0 := by simp
  rw [hnil, zero_add] at h0
  exact h0.trans htake

end DedupFirst

end Papers.arxiv_2301_01696
