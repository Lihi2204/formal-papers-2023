module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.GuruswamiTrevisan
public import Papers.arxiv_2304_02781.RepeatTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Construction of Base Tree `L` (`arXiv:2304.02781`, Section 4)

Formalizes variable compression (`compressAndCap`) and the polynomial-time construction
`buildLPreorder` of the preorder token representation of `buildL (compressAndCap k φ)`
(`main.tex:224`).

## Main definitions

* `compressAndCapUnary`, `compressAndCap`: variable-index compression and width-`k` clause capping.
* `encTok`, `clausePreorderAux`, `buildLPreorder`: preorder token builders for `L_C` and `L`.

## Main results

* `isExactKHS_compressAndCap`, `satisfiableOneIn_compressAndCap_iff`,
  `satFracOneIn_compressAndCap_le`: exactness and satisfaction preservation under `compressAndCap`.
* `buildLPreorder_eq`, `isPolyTime_buildLPreorder`: polynomial-time computability of `L`.
* `queriesSet_buildLTreeAux_lt_all`, `length_dtToPreorder_buildLTreeAux_le`: structural bounds on
  `buildLTreeAux` for all compressed instances.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Complexity
open Turing.MultiTapeTM

/-! ### Part 1: Variable compression and width capping (`compressAndCap`) -/

/-- Unary variable-index representation of `compressAndCap k φ`: replaces every variable `v` in
`c.take k` by `φ.flatten.idxOf v`. -/
@[expose] def compressAndCapUnary (k : ℕ) (φ : OneInEKHS) : List (List ℕ) :=
  let vars := φ.flatten
  φ.map fun c => (c.take k).map fun v => vars.idxOf v

/-- Variable-compressed, width-capped `OneInEKHS` instance (`compressAndCapUnary k φ`). -/
@[expose] def compressAndCap (k : ℕ) (φ : OneInEKHS) : OneInEKHS :=
  compressAndCapUnary k φ

/-- `compressAndCapUnary k` is computable in polynomial time. -/
theorem isPolyTime_compressAndCapUnary (k : ℕ) :
    ComputableInPolyTime (compressAndCapUnary k) encOneInEKHS (encList (encList encUnary)) := by
  let encC := encList encNat
  have hvars : ComputableInPolyTime (fun φ : OneInEKHS => φ.flatten) encOneInEKHS encC :=
    ComputableInPolyTime.flatten encNat
  have hinner : ComputableInPolyTime
      (fun p : List ℕ × List ℕ => (p.2.take k).map fun v => p.1.idxOf v)
      (encPair encC encC) (encList encUnary) := by
    have htake : ComputableInPolyTime (fun p : List ℕ × List ℕ => p.2.take k)
        (encPair encC encC) encC :=
      ComputableInPolyTime.listTakeWithInput (ComputableInPolyTime.snd encC encC) (.const k)
    have hidx : ComputableInPolyTime (fun q : List ℕ × ℕ => q.1.idxOf q.2)
        (encPair encC encNat) encUnary :=
      ComputableInPolyTime.idxOf encNat
    exact ComputableInPolyTime.mapWith
      (encIn := encPair encC encC) (encP := encC) (encA := encNat) (encB := encUnary)
      hidx (ComputableInPolyTime.fst encC encC) htake
  exact ComputableInPolyTime.mapWith
    (encIn := encOneInEKHS) (encP := encC) (encA := encC) (encB := encList encUnary)
    hinner hvars .id'

/-- `compressAndCap` preserves the number of clauses. -/
theorem length_compressAndCap (k : ℕ) (φ : OneInEKHS) :
    (compressAndCap k φ).length = φ.length := by
  simp [compressAndCap, compressAndCapUnary]

/-- `compressAndCap` preserves nonemptiness. -/
theorem compressAndCap_ne_nil_iff {k : ℕ} {φ : OneInEKHS} :
    compressAndCap k φ ≠ [] ↔ φ ≠ [] := by
  simp [compressAndCap, compressAndCapUnary]

/-- Every clause in `compressAndCap k φ` has length at most `k`. -/
theorem clause_length_le_compressAndCap {k : ℕ} {φ : OneInEKHS} {c : List ℕ}
    (hc : c ∈ compressAndCap k φ) : c.length ≤ k := by
  simp only [compressAndCap, compressAndCapUnary, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  simp [List.length_take]

private theorem mem_clause_compressAndCap_le {k : ℕ} {φ : OneInEKHS} {c : List ℕ}
    (hc : c ∈ compressAndCap k φ) {w : ℕ} (hw : w ∈ c) :
    w ≤ φ.flatten.length := by
  simp only [compressAndCap, compressAndCapUnary, List.mem_map] at hc
  obtain ⟨d, _, rfl⟩ := hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.1 hw
  exact List.idxOf_le_length

/-- `numVarsOf (compressAndCap k φ)` is bounded by `φ.flatten.length + 1`. -/
theorem numVarsOf_compressAndCap_le (k : ℕ) (φ : OneInEKHS) :
    numVarsOf (compressAndCap k φ) ≤ φ.flatten.length + 1 := by
  have hinner : ∀ (c : List ℕ) (M init : ℕ), (∀ w ∈ c, w ≤ M) → init ≤ M →
      c.foldl max init ≤ M := by
    intro c
    induction c with
    | nil => intro _ _ _ hi; exact hi
    | cons w ws ih =>
      intro M init hw hi
      exact ih M (max init w) (fun u hu => hw u (List.mem_cons_of_mem _ hu))
        (max_le hi (hw w (List.mem_cons_self ..)))
  have houter : ∀ (cs : OneInEKHS) (M init : ℕ),
      (∀ c ∈ cs, ∀ w ∈ c, w ≤ M) → init ≤ M →
      cs.foldl (fun acc c => max acc (c.foldl max 0)) init ≤ M := by
    intro cs
    induction cs with
    | nil => intro _ _ _ hi; exact hi
    | cons c rest ih =>
      intro M init hcs hi
      have hc := hinner c M 0 (hcs c (List.mem_cons_self ..)) (Nat.zero_le M)
      exact ih M (max init (c.foldl max 0))
        (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) (max_le hi hc)
  have h := houter (compressAndCap k φ) φ.flatten.length 0
    (fun c hc w hw => mem_clause_compressAndCap_le hc hw) (Nat.zero_le _)
  exact numVarsOf_le_of_foldl_le h

/-- On a well-formed `IsExactKHS k φ`, `compressAndCap k φ` preserves `IsExactKHS k`. -/
theorem isExactKHS_compressAndCap {k : ℕ} {φ : OneInEKHS} (hk : IsExactKHS k φ) :
    IsExactKHS k (compressAndCap k φ) := by
  intro c' hc'
  simp only [compressAndCap, compressAndCapUnary, List.mem_map] at hc'
  obtain ⟨c, hc, rfl⟩ := hc'
  obtain ⟨hlen, hnd⟩ := hk c hc
  rw [List.take_of_length_le hlen.le]
  refine ⟨by simp [hlen], ?_⟩
  rw [List.nodup_map_iff_inj_on hnd]
  intro v₁ hv₁ v₂ hv₂ heq
  have hm₁ : v₁ ∈ φ.flatten := List.mem_flatten.2 ⟨c, hc, hv₁⟩
  have hm₂ : v₂ ∈ φ.flatten := List.mem_flatten.2 ⟨c, hc, hv₂⟩
  have hlt₁ : φ.flatten.idxOf v₁ < φ.flatten.length := List.idxOf_lt_length_iff.2 hm₁
  have hlt₂ : φ.flatten.idxOf v₂ < φ.flatten.length := List.idxOf_lt_length_iff.2 hm₂
  have hg₁ : φ.flatten[φ.flatten.idxOf v₁] = v₁ := List.getElem_idxOf hlt₁
  have hg₂ : φ.flatten[φ.flatten.idxOf v₂] = v₂ := List.getElem_idxOf hlt₂
  rw [← hg₁, ← hg₂]
  congr 1

private theorem countSatOneIn_compressAndCap_pull {k : ℕ} {φ : OneInEKHS} (hk : IsExactKHS k φ)
    (β : ℕ → Bool) :
    countSatOneIn (compressAndCap k φ) β =
      countSatOneIn φ (fun v => β (φ.flatten.idxOf v)) := by
  unfold compressAndCap compressAndCapUnary
  rw [countSatOneIn_map]
  refine List.countP_congr fun c hc => ?_
  rw [List.take_of_length_le (hk c hc).1.le, evalOneInClause_map]

/-- `compressAndCap k φ` preserves 1-in-`k` satisfiability on `IsExactKHS k φ`. -/
theorem satisfiableOneIn_compressAndCap_iff {k : ℕ} {φ : OneInEKHS}
    (hk : IsExactKHS k φ) :
    SatisfiableOneIn (compressAndCap k φ) ↔ SatisfiableOneIn φ := by
  constructor
  · rintro ⟨β, hβ⟩
    refine ⟨fun v => β (φ.flatten.idxOf v), fun c hc => ?_⟩
    obtain ⟨hlen, _⟩ := hk c hc
    have hc' : (c.take k).map (fun v => φ.flatten.idxOf v) ∈ compressAndCap k φ := by
      simp only [compressAndCap, compressAndCapUnary, List.mem_map]
      exact ⟨c, hc, rfl⟩
    have h := hβ _ hc'
    rwa [List.take_of_length_le hlen.le, evalOneInClause_map] at h
  · rintro ⟨α, hα⟩
    refine ⟨fun i => α (φ.flatten.getD i 0), fun c' hc' => ?_⟩
    simp only [compressAndCap, compressAndCapUnary, List.mem_map] at hc'
    obtain ⟨c, hc, rfl⟩ := hc'
    obtain ⟨hlen, _⟩ := hk c hc
    rw [List.take_of_length_le hlen.le, evalOneInClause_map,
      evalOneInClause_congr fun v hv => by
        have hm : v ∈ φ.flatten := List.mem_flatten.2 ⟨c, hc, hv⟩
        have hlt : φ.flatten.idxOf v < φ.flatten.length := List.idxOf_lt_length_iff.2 hm
        rw [list_getD_eq _ _ hlt, List.getElem_idxOf hlt]]
    exact hα c hc

/-- `compressAndCap k φ` preserves soundness bounds on `satFracOneIn`. -/
theorem satFracOneIn_compressAndCap_le {k : ℕ} {φ : OneInEKHS} (hk : IsExactKHS k φ)
    {s : ℝ} (h : ∀ α : ℕ → Bool, satFracOneIn φ α ≤ s) (β : ℕ → Bool) :
    satFracOneIn (compressAndCap k φ) β ≤ s := by
  rw [satFracOneIn_congr (countSatOneIn_compressAndCap_pull hk β) (length_compressAndCap k φ)]
  exact h _

/-! ### Part 2: Unary arithmetic & polynomial-time `buildLPreorder` -/

private theorem filter_range_eq_range {p : ℕ → Bool} :
    ∀ {n k : ℕ}, k ≤ n → (∀ q < k, p q = true) → (∀ q, k ≤ q → p q = false) →
      (List.range n).filter p = List.range k := by
  intro n
  induction n with
  | zero =>
    intro k hkn _ _
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | succ n ih =>
    intro k hkn h1 h2
    rw [List.range_succ, List.filter_append, List.filter_singleton]
    by_cases h : k ≤ n
    · rw [ih h h1 h2, h2 n h]; simp
    · have hk : k = n + 1 := by omega
      subst hk
      rw [h1 n (by omega), List.range_succ]
      congr 1
      exact List.filter_eq_self.2 fun q hq => h1 q (by have := List.mem_range.1 hq; omega)

/-- Division on unary naturals is polynomial-time computable. -/
theorem isPolyTime_unary_div :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1 / p.2)
      (encPair encUnary encUnary) encUnary := by
  have hzero : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == 0)
      (encPair encUnary encUnary) encBool :=
    ComputableInPolyTime.unary_beq (ComputableInPolyTime.snd encUnary encUnary) (.const 0)
  have hfilt : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        ((List.range (p.1 + 1)).filter fun q => decide (p.2 * (q + 1) ≤ p.1)).length)
      (encPair encUnary encUnary) encUnary := by
    have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range (p.1 + 1))
        (encPair encUnary encUnary) (encList encUnary) :=
      ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.fst encUnary encUnary) (.const 1))
    have htest : ComputableInPolyTime
        (fun t : (ℕ × ℕ) × ℕ => decide (t.1.2 * (t.2 + 1) ≤ t.1.1))
        (encPair (encPair encUnary encUnary) encUnary) encBool := by fun_prop
    exact (ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWith htest .id' hrng)
  have hite := hzero.ite (.const 0) hfilt
  refine hite.of_enc_eq fun ⟨a, b⟩ => ?_
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hb_ne : (b == 0) = false := beq_false_of_ne hb.ne'
    have heq := filter_range_eq_range (p := fun q => decide (b * (q + 1) ≤ a))
      ((Nat.div_le_self a b).trans (Nat.le_succ a))
      (fun q hq => decide_eq_true (by
        have hq' : q + 1 ≤ a / b := hq
        rw [Nat.mul_comm]
        exact (Nat.le_div_iff_mul_le hb).1 hq'))
      (fun q hq => decide_eq_false (by
        intro hle
        rw [Nat.mul_comm] at hle
        have hq' := (Nat.le_div_iff_mul_le hb).2 hle
        omega))
    simp [hb_ne, heq]

/-- `Nat.sqrt l + 1` on unary naturals is polynomial-time computable. -/
theorem isPolyTime_unary_sqrt_succ :
    ComputableInPolyTime (fun l : ℕ => Nat.sqrt l + 1) encUnary encUnary := by
  have hrng : ComputableInPolyTime (fun l : ℕ => List.range (l + 1))
      encUnary (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' .id' (.const 1))
  have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.2 * p.2 ≤ p.1))
      (encPair encUnary encUnary) encBool := by fun_prop
  have hlen := (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWith htest .id' hrng)
  refine hlen.of_enc_eq fun l => ?_
  have heq := filter_range_eq_range (p := fun s => decide (s * s ≤ l))
    (Nat.succ_le_succ (Nat.sqrt_le_self l))
    (fun s hs => decide_eq_true (Nat.le_sqrt.1 (Nat.lt_succ_iff.1 hs)))
    (fun s hs => decide_eq_false (fun h => by
      have := Nat.le_sqrt.2 h
      omega))
  simp [heq]

/-- `paramL` is polynomial-time computable on `OneInEKHS`. -/
theorem isPolyTime_paramL :
    ComputableInPolyTime paramL encOneInEKHS encUnary := by
  have hlen : ComputableInPolyTime (fun φ : OneInEKHS => φ.length) encOneInEKHS encUnary :=
    ComputableInPolyTime.length_list (encList encNat)
  have hcond : ComputableInPolyTime (fun φ : OneInEKHS => decide (φ.length ≤ 1))
      encOneInEKHS encBool := by
    have : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
        (encPair encUnary encUnary) encBool := by fun_prop
    simpa only [Function.comp_def] using this.comp (hlen.prod (.const 1))
  have hsub : ComputableInPolyTime (fun φ : OneInEKHS => φ.length - 1) encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_sub' hlen (.const 1)
  have hsz : ComputableInPolyTime (fun φ : OneInEKHS => (φ.length - 1).size)
      encOneInEKHS encUnary := by
    have hbin := ComputableInPolyTime.unary_to_binary.comp hsub
    have hsize : ComputableInPolyTime Nat.size encNat encUnary := by fun_prop
    simpa only [Function.comp_def] using hsize.comp hbin
  have hlog : ComputableInPolyTime (fun φ : OneInEKHS => (φ.length - 1).size - 1)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_sub' hsz (.const 1)
  have hdiv : ComputableInPolyTime (fun φ : OneInEKHS => ((φ.length - 1).size - 1) / 2 + 1)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_add' (isPolyTime_unary_div.comp (hlog.prod (.const 2))) (.const 1)
  have hite := hcond.ite (.const 1) hdiv
  refine hite.of_enc_eq fun φ => ?_
  by_cases h : φ.length ≤ 1
  · simp [h, paramL_of_length_le_one h]
  · have hgt : 1 < φ.length := Nat.lt_of_not_ge h
    have hne : φ.length - 1 ≠ 0 := by omega
    simp [h, paramL_of_one_lt_length hgt, Nat.size_eq_log_two_add_one hne]

/-- `numVarsOf (compressAndCap k φ)` is polynomial-time computable in unary. -/
theorem isPolyTime_numVarsOf_compressAndCap (k : ℕ) :
    ComputableInPolyTime (fun φ : OneInEKHS => numVarsOf (compressAndCap k φ))
      encOneInEKHS encUnary := by
  have hφu := isPolyTime_compressAndCapUnary k
  have hmaxClause : ComputableInPolyTime (fun c : List ℕ => c.foldl max 0)
      (encList encUnary) encUnary :=
    ComputableInPolyTime.foldl' .id' (.const 0) ComputableInPolyTime.unary_max
      (B := fun c => (encList encUnary c).length) .self (fun c i _ => by
        simp only [encUnary_apply, List.length_replicate]
        have hle : ∀ (l : List ℕ) (init : ℕ), init ≤ (encList encUnary c).length →
            (∀ x ∈ l, x ≤ (encList encUnary c).length) →
            l.foldl max init ≤ (encList encUnary c).length := by
          intro l
          induction l with
          | nil => intro _ hi _; exact hi
          | cons a as ih =>
            intro init hi hl
            exact ih (max init a) (max_le hi (hl a (List.mem_cons_self ..)))
              (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact hle (c.take i) 0 (Nat.zero_le _) fun x hx => by
          have hmem : x ∈ c := List.mem_of_mem_take hx
          have h1 := SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) c x hmem
          simpa using h1)
  have hmaxAll : ComputableInPolyTime
      (fun cs : List (List ℕ) => cs.foldl (fun acc c => max acc (c.foldl max 0)) 0)
      (encList (encList encUnary)) encUnary := by
    have hstep : ComputableInPolyTime
        (fun p : ℕ × List ℕ => max p.1 (p.2.foldl max 0))
        (encPair encUnary (encList encUnary)) encUnary :=
      ComputableInPolyTime.unary_max.comp
        ((ComputableInPolyTime.fst encUnary (encList encUnary)).prod
          (hmaxClause.comp (ComputableInPolyTime.snd encUnary (encList encUnary))))
    exact ComputableInPolyTime.foldl' .id' (.const 0) hstep
      (B := fun cs => (encList (encList encUnary) cs).length) .self (fun cs i _ => by
        simp only [encUnary_apply, List.length_replicate]
        have hc_le : ∀ c ∈ cs, c.foldl max 0 ≤ (encList (encList encUnary) cs).length := by
          intro c hc
          have hcel := SizedListEncoding.length_elem_le (encA := encList encUnary)
            (encL := encList (encList encUnary)) cs c hc
          have haux : ∀ (l : List ℕ) (init : ℕ), init ≤ (encList encUnary c).length →
              (∀ x ∈ l, x ≤ (encList encUnary c).length) →
              l.foldl max init ≤ (encList encUnary c).length := by
            intro l
            induction l with
            | nil => intro _ hi _; exact hi
            | cons a as ih =>
              intro init hi hl
              exact ih (max init a) (max_le hi (hl a (List.mem_cons_self ..)))
                (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          refine (haux c 0 (Nat.zero_le _) fun x hx => ?_).trans hcel
          simpa using SizedListEncoding.length_elem_le (encA := encUnary)
            (encL := encList encUnary) c x hx
        have hout : ∀ (l : List (List ℕ)) (init : ℕ),
            init ≤ (encList (encList encUnary) cs).length →
            (∀ c ∈ l, c.foldl max 0 ≤ (encList (encList encUnary) cs).length) →
            l.foldl (fun acc c => max acc (c.foldl max 0)) init ≤
              (encList (encList encUnary) cs).length := by
          intro l
          induction l with
          | nil => intro _ hi _; exact hi
          | cons d ds ih =>
            intro init hi hl
            exact ih (max init (d.foldl max 0)) (max_le hi (hl d (List.mem_cons_self ..)))
              (fun e he => hl e (List.mem_cons_of_mem _ he))
        exact hout (cs.take i) 0 (Nat.zero_le _) fun c hc => hc_le c (List.mem_of_mem_take hc))
  exact ComputableInPolyTime.unary_add' (.const 1) (hmaxAll.comp hφu)

/-- Framed pair encoding of a preorder token `(Bool × ℕ)` (a Boolean node/leaf flag paired with a
binary natural number). -/
abbrev encTok : Bool × ℕ ↪ List Bool := encPair encBool encNat

/-- Bit-length bound for `encTok` from a bit-length bound on `encNat`. -/
theorem length_encTok_le_of_encNat {tk : Bool × ℕ} {m : ℕ} (h : (encNat tk.2).length ≤ m) :
    (encTok tk).length ≤ m + 6 := by
  simp only [encTok, length_encPair, encBool_apply, List.length_singleton]
  omega

/-- Bounded-depth preorder token builder for `clauseTreeAux c zIdx zeros` when `c.length ≤ d`. -/
def clausePreorderAux : ℕ → List ℕ → ℕ → ℕ → List (Bool × ℕ)
  | 0, _, zIdx, zeros =>
    if zeros == 0 then [(true, zIdx), (false, 1), (false, 0)]
    else if zeros == 1 then [(true, zIdx), (false, 1), (false, 1)]
    else [(true, zIdx), (false, 0), (false, 0)]
  | d + 1, c, zIdx, zeros =>
    if c.isEmpty then
      if zeros == 0 then [(true, zIdx), (false, 1), (false, 0)]
      else if zeros == 1 then [(true, zIdx), (false, 1), (false, 1)]
      else [(true, zIdx), (false, 0), (false, 0)]
    else
      (true, c.headD 0) ::
        (clausePreorderAux d c.tail zIdx (zeros + 1) ++
          clausePreorderAux d c.tail zIdx zeros)

private theorem clausePreorderAux_eq {d : ℕ} {c : List ℕ} (hc : c.length ≤ d) (zIdx zeros : ℕ) :
    clausePreorderAux d c zIdx zeros = dtToPreorder (clauseTreeAux c zIdx zeros) := by
  induction d generalizing c zeros with
  | zero =>
    have hc0 : c.length = 0 := by omega
    rcases List.eq_nil_of_length_eq_zero hc0 with rfl
    rcases zeros with _ | _ | zeros <;> rfl
  | succ d ih =>
    rcases c with _ | ⟨v, vs⟩
    · rcases zeros with _ | _ | zeros <;> rfl
    · have hvs : vs.length ≤ d := by simpa using hc
      simp only [clausePreorderAux, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        List.headD_cons, List.tail_cons, ih hvs (zeros + 1), ih hvs zeros,
        clauseTreeAux_cons, dtToPreorder_node]

private theorem isPolyTime_clausePreorderAux (d : ℕ) :
    ∀ zeros : ℕ, ComputableInPolyTime
      (fun p : List ℕ × ℕ => clausePreorderAux d p.1 p.2 zeros)
      (encPair (encList encUnary) encUnary) (encList encTok) := by
  induction d with
  | zero =>
    intro zeros
    have hz : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.snd (encList encUnary) encUnary)
    have htokZ : ComputableInPolyTime (fun p : List ℕ × ℕ => (true, p.2))
        (encPair (encList encUnary) encUnary) encTok :=
      (ComputableInPolyTime.const (encOut := encBool) true).prod hz
    rcases zeros with _ | _ | zeros
    · exact htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
        [(false, 1), (false, 0)])
    · exact htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
        [(false, 1), (false, 1)])
    · exact (htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
        [(false, 0), (false, 0)])).of_enc_eq fun _ => rfl
  | succ d ih =>
    intro zeros
    have hemp : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.isEmpty)
        (encPair (encList encUnary) encUnary) encBool :=
      (ComputableInPolyTime.listIsEmpty' encUnary).comp'
        (ComputableInPolyTime.fst (encList encUnary) encUnary)
    have hz : ComputableInPolyTime (fun p : List ℕ × ℕ => p.2)
        (encPair (encList encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.snd (encList encUnary) encUnary)
    have htokZ : ComputableInPolyTime (fun p : List ℕ × ℕ => (true, p.2))
        (encPair (encList encUnary) encUnary) encTok :=
      (ComputableInPolyTime.const (encOut := encBool) true).prod hz
    have hbase : ComputableInPolyTime
        (fun p : List ℕ × ℕ => clausePreorderAux 0 p.1 p.2 zeros)
        (encPair (encList encUnary) encUnary) (encList encTok) := by
      rcases zeros with _ | _ | zeros
      · exact htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
          [(false, 1), (false, 0)])
      · exact htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
          [(false, 1), (false, 1)])
      · exact (htokZ.cons' (ComputableInPolyTime.const (encOut := encList encTok)
          [(false, 0), (false, 0)])).of_enc_eq fun _ => rfl
    have hv : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.headD 0)
        (encPair (encList encUnary) encUnary) encNat :=
      ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.listHeadDWithInput
          (ComputableInPolyTime.fst (encList encUnary) encUnary)
          (ComputableInPolyTime.const (encOut := encUnary) 0))
    have htokV : ComputableInPolyTime (fun p : List ℕ × ℕ => (true, p.1.headD 0))
        (encPair (encList encUnary) encUnary) encTok :=
      (ComputableInPolyTime.const (encOut := encBool) true).prod hv
    have htail : ComputableInPolyTime (fun p : List ℕ × ℕ => (p.1.tail, p.2))
        (encPair (encList encUnary) encUnary) (encPair (encList encUnary) encUnary) :=
      ((ComputableInPolyTime.listTail encUnary).comp'
        (ComputableInPolyTime.fst (encList encUnary) encUnary)).prod
        (ComputableInPolyTime.snd (encList encUnary) encUnary)
    have hr0 := (ih (zeros + 1)).comp' htail
    have hr1 := (ih zeros).comp' htail
    have hrec : ComputableInPolyTime
        (fun p : List ℕ × ℕ =>
          (true, p.1.headD 0) ::
            (clausePreorderAux d p.1.tail p.2 (zeros + 1) ++
              clausePreorderAux d p.1.tail p.2 zeros))
        (encPair (encList encUnary) encUnary) (encList encTok) :=
      htokV.cons' ((ComputableInPolyTime.listAppend encTok).comp' (hr0.prod hr1))
    exact (hemp.ite' hbase hrec).of_enc_eq fun p => by
      simp only [clausePreorderAux]

/-- One top-down expansion step of the selector state layer `(ones, firstBit, clauseIdx)` in `L`. -/
def expandLStates (stepIdx : ℕ) (sts : List ((ℕ × Bool) × ℕ)) :
    List ((ℕ × Bool) × ℕ) :=
  sts.flatMap fun s =>
    if stepIdx == 0 then
      [((s.1.1, false), 0), ((s.1.1 + 1, true), 0)]
    else
      [((s.1.1, s.1.2), 2 * s.2 + if s.1.2 then 1 else 0),
       ((s.1.1 + 1, s.1.2), 2 * s.2 + if s.1.2 then 0 else 1)]

/-- One bottom-up pairing step of adjacent preorder token lists in `L`. -/
def pairLSubtrees (n : ℕ) (layer : List (List (Bool × ℕ))) (jM : ℕ × ℕ) :
    List (List (Bool × ℕ)) :=
  (List.range jM.2).map fun t =>
    (true, n + jM.1) :: (layer.getD (2 * t) [] ++ layer.getD (2 * t + 1) [])

/-- Executable polynomial-time preorder token builder for `buildL (compressAndCap k φ)`. -/
@[expose] def buildLPreorder (k : ℕ) (φ : OneInEKHS) : List (Bool × ℕ) :=
  let φu := compressAndCapUnary k φ
  let n := numVarsOf (compressAndCap k φ)
  let l := paramL (compressAndCap k φ)
  let zIdx := n + 2 * l + 1
  let depth := 2 * l + 1
  let states := (List.range depth).foldl (fun sts d => expandLStates d sts) [((0, false), 0)]
  let leaves : List (List (Bool × ℕ)) := states.map fun s =>
    if s.1.1 ≤ l then [(false, 1)]
    else
      let c := if s.2 < φu.length then φu.getD s.2 [] else φu.getD 0 []
      clausePreorderAux k c zIdx 0
  let pows := (List.range depth).foldl (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1]
  let pairs := ((List.range depth).map fun j => (j, pows.getD j 1)).reverse
  (pairs.foldl (pairLSubtrees n) leaves).headD []

private theorem flatMap_pair_getD {α β : Type*} (l : List α) (f g : α → β) (d : β)
    {t : ℕ} (ht : t < l.length) :
    (l.flatMap fun x => [f x, g x]).getD (2 * t) d = f l[t] ∧
    (l.flatMap fun x => [f x, g x]).getD (2 * t + 1) d = g l[t] := by
  induction l generalizing t with
  | nil => simp at ht
  | cons a as ih =>
    cases t with
    | zero => simp [List.getD]
    | succ t =>
      obtain ⟨h0, h1⟩ := ih (Nat.lt_of_succ_lt_succ ht)
      have idx1 : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by omega
      have idx0 : 2 * (t + 1) = 2 * t + 2 := by omega
      rw [idx1, idx0]
      simpa [List.flatMap_cons, List.getD] using ⟨h0, h1⟩

private theorem pows_foldl_eq (m : ℕ) :
    (List.range m).foldl (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1] =
      (List.range (m + 1)).map (fun i => 2 ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hlen : ((List.range (m + 1)).map (fun i => 2 ^ i)).length - 1 = m := by simp
    have hget : ((List.range (m + 1)).map (fun i => 2 ^ i)).getD m 1 = 2 ^ m := by
      rw [list_getD_eq _ _ (by simp)]; simp
    rw [hlen, hget, ← pow_succ', List.range_succ (n := m + 1), List.map_append, List.map_singleton]

private theorem stsAt_length (d : ℕ) :
    ((List.range d).foldl (fun sts i => expandLStates i sts) [((0, false), 0)]).length =
      2 ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hexp : ∀ l : List ((ℕ × Bool) × ℕ), expandLStates d l =
        l.flatMap fun s =>
          if d == 0 then [((s.1.1, false), 0), ((s.1.1 + 1, true), 0)]
          else [((s.1.1, s.1.2), 2 * s.2 + if s.1.2 then 1 else 0),
                ((s.1.1 + 1, s.1.2), 2 * s.2 + if s.1.2 then 0 else 1)] := fun _ => rfl
    rw [hexp, List.length_flatMap]
    have hmap : (((List.range d).foldl (fun sts i => expandLStates i sts)
        [((0, false), 0)]).map fun s =>
        (if d == 0 then [((s.1.1, false), 0), ((s.1.1 + 1, true), 0)]
         else [((s.1.1, s.1.2), 2 * s.2 + if s.1.2 then 1 else 0),
               ((s.1.1 + 1, s.1.2), 2 * s.2 + if s.1.2 then 0 else 1)]).length) =
        List.replicate ((List.range d).foldl (fun sts i => expandLStates i sts)
          [((0, false), 0)]).length 2 := by
      rw [List.map_eq_replicate_iff]
      intro _ _; split_ifs <;> rfl
    rw [hmap, List.sum_replicate, smul_eq_mul, ih, pow_succ]

/-- `buildLPreorder k φ` equals `dtToPreorder` of `buildLTreeAux` on `compressAndCap k φ`. -/
theorem buildLPreorder_eq (k : ℕ) (φ : OneInEKHS) :
    let φ' := compressAndCap k φ
    buildLPreorder k φ =
      dtToPreorder (buildLTreeAux φ' (numVarsOf φ') (paramL φ') (2 * paramL φ' + 1) 0 false 0) := by
  intro φ'
  set n := numVarsOf φ'
  set l := paramL φ'
  set depth := 2 * l + 1
  let stsAt (d : ℕ) : List ((ℕ × Bool) × ℕ) :=
    (List.range d).foldl (fun sts i => expandLStates i sts) [((0, false), 0)]
  let pairs := ((List.range depth).map fun j =>
    (j, ((List.range depth).foldl (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1]).getD j
      1)).reverse
  have hpairs_eq : pairs = ((List.range depth).map fun j => (j, 2 ^ j)).reverse := by
    dsimp only [pairs]
    rw [pows_foldl_eq]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < depth + 1 := by have := List.mem_range.1 hj; omega
    rw [list_getD_eq _ _ (by simpa using hj')]
    simp
  let leaves : List (List (Bool × ℕ)) := (stsAt depth).map fun s =>
    if s.1.1 ≤ l then [(false, 1)]
    else
      let c := if s.2 < φ'.length then φ'.getD s.2 [] else φ'.getD 0 []
      clausePreorderAux k c (n + 2 * l + 1) 0
  have hleaves : leaves = (stsAt depth).map fun s =>
      dtToPreorder (buildLTreeAux φ' n l 0 s.1.1 s.1.2 s.2) := by
    refine List.map_congr_left fun s _ => ?_
    simp only [buildLTreeAux_zero]
    by_cases h1 : s.1.1 ≤ l
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      have hc_len : (if s.2 < φ'.length then φ'.getD s.2 [] else φ'.getD 0 []).length ≤ k := by
        rcases eq_or_ne φ' [] with hemp | hne
        · simp [hemp]
        · have hpos : 0 < φ'.length := List.length_pos_of_ne_nil hne
          by_cases hs : s.2 < φ'.length
          · rw [ite_eq_left hs, list_getD_eq _ _ hs]
            exact clause_length_le_compressAndCap (List.getElem_mem hs)
          · rw [ite_eq_right hs, list_getD_eq _ _ hpos]
            exact clause_length_le_compressAndCap (List.getElem_mem hpos)
      exact clausePreorderAux_eq hc_len (n + 2 * l + 1) 0
  have hinv : ∀ r ≤ depth,
      (((List.range depth).map fun j => (j, 2 ^ j)).reverse.take r).foldl (pairLSubtrees n) leaves =
        (stsAt (depth - r)).map fun s =>
          dtToPreorder (buildLTreeAux φ' n l r s.1.1 s.1.2 s.2) := by
    intro r
    induction r with
    | zero => simpa using hleaves
    | succ r ih =>
      intro hr
      have hlen_rev : (((List.range depth).map fun j => (j, 2 ^ j)).reverse).length = depth := by
        simp
      have hlt_rev : r < (((List.range depth).map fun j => (j, 2 ^ j)).reverse).length := by
        rw [hlen_rev]; exact hr
      rw [List.take_add_one, List.getElem?_eq_getElem hlt_rev, Option.toList_some,
        List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      set d := depth - (r + 1)
      have hrev_elem : (((List.range depth).map fun j => (j, 2 ^ j)).reverse)[r]'hlt_rev =
          (d, 2 ^ d) := by
        rw [List.getElem_reverse]
        simp only [List.length_map, List.length_range]
        have heq_idx : depth - 1 - r = d := by omega
        simp [heq_idx]
      rw [hrev_elem]
      have hsts_step : stsAt (depth - r) = expandLStates d (stsAt d) := by
        have hsub : depth - r = d + 1 := by omega
        rw [hsub]
        simp [stsAt, List.range_succ]
      rw [hsts_step]
      unfold pairLSubtrees
      dsimp only
      apply List.ext_getElem
      · simp [stsAt, stsAt_length d]
      · intro t ht1 _
        simp only [List.length_map, List.length_range] at ht1
        have ht_len : t < (stsAt d).length := by rwa [stsAt_length d]
        simp only [List.getElem_map, List.getElem_range]
        let fL (s : (ℕ × Bool) × ℕ) : (ℕ × Bool) × ℕ :=
          if d == 0 then ((s.1.1, false), 0)
          else ((s.1.1, s.1.2), 2 * s.2 + if s.1.2 then 1 else 0)
        let fR (s : (ℕ × Bool) × ℕ) : (ℕ × Bool) × ℕ :=
          if d == 0 then ((s.1.1 + 1, true), 0)
          else ((s.1.1 + 1, s.1.2), 2 * s.2 + if s.1.2 then 0 else 1)
        have hexp : (expandLStates d (stsAt d)).map
            (fun s => dtToPreorder (buildLTreeAux φ' n l r s.1.1 s.1.2 s.2)) =
            (stsAt d).flatMap fun s =>
              [dtToPreorder (buildLTreeAux φ' n l r (fL s).1.1 (fL s).1.2 (fL s).2),
               dtToPreorder (buildLTreeAux φ' n l r (fR s).1.1 (fR s).1.2 (fR s).2)] := by
          unfold expandLStates
          rw [List.map_flatMap]
          refine List.flatMap_congr fun s _ => ?_
          by_cases hd0 : d = 0 <;> simp [fL, fR, hd0]
        rw [hexp]
        obtain ⟨hg0, hg1⟩ := flatMap_pair_getD (stsAt d)
          (fun s => dtToPreorder (buildLTreeAux φ' n l r (fL s).1.1 (fL s).1.2 (fL s).2))
          (fun s => dtToPreorder (buildLTreeAux φ' n l r (fR s).1.1 (fR s).1.2 (fR s).2))
          [] ht_len
        rw [hg0, hg1]
        have hj_eq : 2 * l + 1 - (r + 1) = d := by omega
        by_cases hr2 : r = 2 * l
        · have hd0 : d = 0 := by omega
          simp [buildLTreeAux_succ, hr2, hd0, fL, fR]
        · have hd0 : (d == 0) = false := beq_false_of_ne (by omega)
          simp [buildLTreeAux_succ, hr2, hj_eq, hd0, fL, fR]
  have hfin := hinv depth le_rfl
  have htake_all : (((List.range depth).map fun j => (j, 2 ^ j)).reverse).take depth =
      ((List.range depth).map fun j => (j, 2 ^ j)).reverse :=
    List.take_of_length_le (by simp)
  rw [htake_all, Nat.sub_self] at hfin
  have hdef : buildLPreorder k φ = (pairs.foldl (pairLSubtrees n) leaves).headD [] := rfl
  rw [hdef, hpairs_eq, hfin]
  simp [stsAt]

private theorem two_pow_two_paramL_le (φ : OneInEKHS) :
    2 ^ (2 * paramL φ) ≤ 4 * φ.length + 4 := by
  rcases eq_or_ne φ [] with rfl | hne
  · simp [paramL_of_length_le_one]
  · have := two_pow_paramL_le φ hne
    omega

private theorem add_two_pow_le (n d : ℕ) : (n + 2) ^ d ≤ 2 ^ d * (n + 1) ^ d := by
  calc (n + 2) ^ d ≤ (2 * (n + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
    _ = 2 ^ d * (n + 1) ^ d := Nat.mul_pow 2 (n + 1) d

private theorem clausePreorderAux_len_succ (d : ℕ) :
    ∀ (c : List ℕ) (z zeros : ℕ), (clausePreorderAux d c z zeros).length + 1 ≤ 4 * 2 ^ d := by
  induction d with
  | zero =>
    intro c z zeros
    rcases zeros with _ | _ | zeros <;> simp [clausePreorderAux]
  | succ d ih =>
    intro c z zeros
    simp only [clausePreorderAux]
    by_cases hc : c.isEmpty
    · rw [ite_eq_left hc]
      have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
      have hlen : (if zeros == 0 then [(true, z), (false, 1), (false, 0)]
          else if zeros == 1 then [(true, z), (false, 1), (false, 1)]
          else [(true, z), (false, 0), (false, 0)]).length = 3 := by
        split_ifs <;> rfl
      rw [hlen, pow_succ']
      omega
    · rw [ite_eq_right hc]
      have h0 := ih c.tail z (zeros + 1)
      have h1 := ih c.tail z zeros
      simp only [List.length_cons, List.length_append, pow_succ']
      omega

/-- `buildLPreorder k` is computable in polynomial time (`main.tex:224`). -/
theorem isPolyTime_buildLPreorder (k : ℕ) :
    ComputableInPolyTime (buildLPreorder k) encOneInEKHS (encList encTok) := by
  let encSt := encPair (encPair encUnary encBool) encUnary
  have hφu := isPolyTime_compressAndCapUnary k
  have hn := isPolyTime_numVarsOf_compressAndCap k
  have hl : ComputableInPolyTime (fun φ : OneInEKHS => paramL (compressAndCap k φ))
      encOneInEKHS encUnary := by
    have : (fun φ : OneInEKHS => paramL (compressAndCap k φ)) = paramL := by
      funext φ; exact paramL_congr_length (length_compressAndCap k φ)
    rw [this]; exact isPolyTime_paramL
  have hdepth : ComputableInPolyTime (fun φ : OneInEKHS => 2 * paramL (compressAndCap k φ) + 1)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) hl) (.const 1)
  have hzIdx : ComputableInPolyTime
      (fun φ : OneInEKHS => numVarsOf (compressAndCap k φ) + 2 * paramL (compressAndCap k φ) + 1)
      encOneInEKHS encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' hn (ComputableInPolyTime.unary_mul' (.const 2) hl))
      (.const 1)
  have hexpand : ComputableInPolyTime
      (fun p : List ((ℕ × Bool) × ℕ) × ℕ => expandLStates p.2 p.1)
      (encPair (encList encSt) encUnary) (encList encSt) := by
    have hbody : ComputableInPolyTime
        (fun q : ℕ × ((ℕ × Bool) × ℕ) =>
          if q.1 == 0 then
            ([((q.2.1.1, false), 0), ((q.2.1.1 + 1, true), 0)] : List ((ℕ × Bool) × ℕ))
          else
            [((q.2.1.1, q.2.1.2), 2 * q.2.2 + if q.2.1.2 then 1 else 0),
             ((q.2.1.1 + 1, q.2.1.2), 2 * q.2.2 + if q.2.1.2 then 0 else 1)])
        (encPair encUnary encSt) (encList encSt) := by
      have hd0 : ComputableInPolyTime (fun q : ℕ × ((ℕ × Bool) × ℕ) => q.1 == 0)
          (encPair encUnary encSt) encBool :=
        ComputableInPolyTime.unary_beq (ComputableInPolyTime.fst encUnary encSt) (.const 0)
      have hsnd := ComputableInPolyTime.snd encUnary encSt
      have hones := (hsnd.fst').fst'
      have hfb := (hsnd.fst').snd'
      have hidx := hsnd.snd'
      have hones1 := ComputableInPolyTime.unary_add' hones (.const 1)
      have hb0 : ComputableInPolyTime
          (fun q : ℕ × ((ℕ × Bool) × ℕ) => [((q.2.1.1, false), 0), ((q.2.1.1 + 1, true), 0)])
          (encPair encUnary encSt) (encList encSt) :=
        ((hones.prod (.const false)).prod (.const 0)).cons'
          (((hones1.prod (.const true)).prod (.const 0)).cons' (.const []))
      have h2idx := ComputableInPolyTime.unary_mul' (.const 2) hidx
      have hiL := ComputableInPolyTime.unary_add' h2idx (hfb.ite' (.const 1) (.const 0))
      have hiR := ComputableInPolyTime.unary_add' h2idx (hfb.ite' (.const 0) (.const 1))
      have hb1 : ComputableInPolyTime
          (fun q : ℕ × ((ℕ × Bool) × ℕ) =>
            [((q.2.1.1, q.2.1.2), 2 * q.2.2 + if q.2.1.2 then 1 else 0),
             ((q.2.1.1 + 1, q.2.1.2), 2 * q.2.2 + if q.2.1.2 then 0 else 1)])
          (encPair encUnary encSt) (encList encSt) :=
        ((hones.prod hfb).prod hiL).cons'
          (((hones1.prod hfb).prod hiR).cons' (.const []))
      exact hd0.ite' hb0 hb1
    exact ComputableInPolyTime.flatMapWith
      (encIn := encPair (encList encSt) encUnary) (encP := encUnary) (encA := encSt)
      (encB := encSt) hbody
      (ComputableInPolyTime.snd (encList encSt) encUnary)
      (ComputableInPolyTime.fst (encList encSt) encUnary)
  have hstates : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        (List.range (2 * paramL (compressAndCap k φ) + 1)).foldl
          (fun sts d => expandLStates d sts) [((0, false), 0)])
      encOneInEKHS (encList encSt) := by
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.range.comp hdepth) (.const [((0, false), 0)]) hexpand
      (B := fun φ => 1024 * ((encOneInEKHS φ).length + 2) ^ 2)
      (.of_forall_le 4096 2 fun φ => by
        have h := add_two_pow_le (encOneInEKHS φ).length 2
        norm_num at h; omega)
      (fun φ i hi => ?_)
    simp only [List.length_range] at hi
    set l := paramL (compressAndCap k φ)
    rw [List.take_range, Nat.min_eq_left hi]
    have hpow_le : 2 ^ i ≤ 8 * ((encOneInEKHS φ).length + 1) := by
      have h1 : 2 ^ i ≤ 2 ^ (2 * l + 1) := Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 2 ^ (2 * l + 1) = 2 * 2 ^ (2 * l) := pow_succ' 2 (2 * l)
      have h3 : 2 ^ (2 * l) ≤ 4 * (compressAndCap k φ).length + 4 :=
        two_pow_two_paramL_le (compressAndCap k φ)
      rw [length_compressAndCap] at h3
      have h4 := length_le_encOneInEKHS φ
      omega
    have hlen_bnd : ∀ d ≤ i,
        let sts := (List.range d).foldl (fun sts j => expandLStates j sts) [((0, false), 0)]
        sts.length = 2 ^ d ∧ ∀ s ∈ sts, s.1.1 ≤ d ∧ s.2 < 2 ^ d := by
      intro d _
      refine ⟨stsAt_length d, ?_⟩
      induction d with
      | zero => simp
      | succ d ihd =>
        have hmem_d := ihd (by omega)
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        intro s' hs'
        unfold expandLStates at hs'
        obtain ⟨s, hs, hmem'⟩ := List.mem_flatMap.1 hs'
        obtain ⟨ho, hx⟩ := hmem_d s hs
        by_cases hd0 : d = 0
        · simp only [hd0, beq_self_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hmem'
          rcases hmem' with rfl | rfl <;> refine ⟨by dsimp only; omega, by simp⟩
        · have hd_f : (d == 0) = false := beq_false_of_ne hd0
          simp only [hd_f, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
            or_false] at hmem'
          rcases hmem' with rfl | rfl <;> cases s.1.2 <;>
            refine ⟨by dsimp only; omega, by simp [pow_succ]; omega⟩
    obtain ⟨hlen_i, hmem_i⟩ := hlen_bnd i le_rfl
    have helem : ∀ s ∈ (List.range i).foldl (fun sts j => expandLStates j sts) [((0, false), 0)],
        (encSt s).length ≤ 5 * (2 ^ i) + 6 := by
      intro s hs
      obtain ⟨ho, hx⟩ := hmem_i s hs
      have hi_le : i ≤ 2 ^ i := Nat.le_of_lt Nat.lt_two_pow_self
      simp only [encSt, length_encPair, encUnary_apply, List.length_replicate, encBool_apply,
        List.length_singleton]
      omega
    have htot := length_encList_le encSt _ helem
    rw [hlen_i] at htot
    have hpow_le2 : 2 ^ i ≤ 8 * ((encOneInEKHS φ).length + 2) := by omega
    have h2_le : 2 * (5 * 2 ^ i + 6) + 1 ≤ 128 * ((encOneInEKHS φ).length + 2) := by omega
    calc (encList encSt _).length
        ≤ 2 ^ i * (2 * (5 * 2 ^ i + 6) + 1) := htot
      _ ≤ (8 * ((encOneInEKHS φ).length + 2)) * (128 * ((encOneInEKHS φ).length + 2)) :=
          Nat.mul_le_mul hpow_le2 h2_le
      _ = 1024 * ((encOneInEKHS φ).length + 2) ^ 2 := by ring
  let encParL := encPair (encPair (encList (encList encUnary)) encUnary) encUnary
  have hparL : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        ((compressAndCapUnary k φ, paramL (compressAndCap k φ)),
          numVarsOf (compressAndCap k φ) + 2 * paramL (compressAndCap k φ) + 1))
      encOneInEKHS encParL :=
    (hφu.prod hl).prod hzIdx
  have hleafStep : ComputableInPolyTime
      (fun q : ((List (List ℕ) × ℕ) × ℕ) × ((ℕ × Bool) × ℕ) =>
        if q.2.1.1 ≤ q.1.1.2 then ([(false, 1)] : List (Bool × ℕ))
        else
          let c := if q.2.2 < q.1.1.1.length then q.1.1.1.getD q.2.2 [] else q.1.1.1.getD 0 []
          clausePreorderAux k c q.1.2 0)
      (encPair encParL encSt) (encList encTok) := by
    have hfst := ComputableInPolyTime.fst encParL encSt
    have hsnd := ComputableInPolyTime.snd encParL encSt
    have hones := (hsnd.fst').fst'
    have hidx := hsnd.snd'
    have hφp := (hfst.fst').fst'
    have hlp := (hfst.fst').snd'
    have hzp := hfst.snd'
    have hle_cond : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × ℕ) × ((ℕ × Bool) × ℕ) => decide (q.2.1.1 ≤ q.1.1.2))
        (encPair encParL encSt) encBool := by
      have : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
          (encPair encUnary encUnary) encBool := by fun_prop
      simpa only [Function.comp_def] using this.comp (hones.prod hlp)
    have hlt_cond : ComputableInPolyTime
        (fun q : ((List (List ℕ) × ℕ) × ℕ) × ((ℕ × Bool) × ℕ) =>
          decide (q.2.2 < q.1.1.1.length))
        (encPair encParL encSt) encBool := by
      have hlenφ := (ComputableInPolyTime.length_list (encList encUnary)).comp hφp
      have : ComputableInPolyTime (fun p : ℕ × ℕ => decide (p.1 < p.2))
          (encPair encUnary encUnary) encBool := by fun_prop
      simpa only [Function.comp_def] using this.comp (hidx.prod hlenφ)
    have hc_sel := hlt_cond.ite'
      (ComputableInPolyTime.listGetDWithInput hφp hidx [])
      (ComputableInPolyTime.listGetDWithInput hφp (.const 0) [])
    have hcl := (isPolyTime_clausePreorderAux k 0).comp' (hc_sel.prod hzp)
    exact (hle_cond.ite' (.const [(false, 1)]) hcl).of_enc_eq fun q => by
      simp only [decide_eq_true_eq]
  have hleaves : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        let φu := compressAndCapUnary k φ
        let n := numVarsOf (compressAndCap k φ)
        let l := paramL (compressAndCap k φ)
        let zIdx := n + 2 * l + 1
        let states := (List.range (2 * l + 1)).foldl (fun sts d => expandLStates d sts)
          [((0, false), 0)]
        states.map fun s =>
          if s.1.1 ≤ l then [(false, 1)]
          else
            let c := if s.2 < φu.length then φu.getD s.2 [] else φu.getD 0 []
            clausePreorderAux k c zIdx 0)
      encOneInEKHS (encList (encList encTok)) :=
    ComputableInPolyTime.mapWith hleafStep hparL hstates
  have hpows : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        (List.range (2 * paramL (compressAndCap k φ) + 1)).foldl
          (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1])
      encOneInEKHS (encList encUnary) := by
    have hpstep : ComputableInPolyTime
        (fun p : List ℕ × ℕ => p.1 ++ [2 * p.1.getD (p.1.length - 1) 1])
        (encPair (encList encUnary) encUnary) (encList encUnary) := by
      have hp1 := ComputableInPolyTime.fst (encList encUnary) encUnary
      have hidx := ComputableInPolyTime.unary_sub'
        ((ComputableInPolyTime.length_list encUnary).comp hp1) (.const 1)
      have hlast := ComputableInPolyTime.listGetDWithInput hp1 hidx 1
      have h2 := ComputableInPolyTime.unary_mul' (.const 2) hlast
      have hsing : ComputableInPolyTime
          (fun p : List ℕ × ℕ => [2 * p.1.getD (p.1.length - 1) 1])
          (encPair (encList encUnary) encUnary) (encList encUnary) :=
        h2.cons' (.const [])
      exact (ComputableInPolyTime.listAppend encUnary).comp' (hp1.prod hsing)
    refine ComputableInPolyTime.foldl'
      (ComputableInPolyTime.range.comp hdepth) (.const [1]) hpstep
      (B := fun φ => 64 * ((encOneInEKHS φ).length + 2) ^ 2)
      (.of_forall_le 256 2 fun φ => by
        have h := add_two_pow_le (encOneInEKHS φ).length 2
        norm_num at h; omega)
      (fun φ i hi => ?_)
    simp only [List.length_range] at hi
    rw [List.take_range, Nat.min_eq_left hi, pows_foldl_eq i]
    have hpow_le : 2 ^ i ≤ 8 * ((encOneInEKHS φ).length + 1) := by
      have h1 : 2 ^ i ≤ 2 ^ (2 * paramL (compressAndCap k φ) + 1) :=
        Nat.pow_le_pow_right (by norm_num) hi
      have h2 : 2 ^ (2 * paramL (compressAndCap k φ) + 1) =
          2 * 2 ^ (2 * paramL (compressAndCap k φ)) := pow_succ' 2 _
      have h3 := two_pow_two_paramL_le (compressAndCap k φ)
      rw [length_compressAndCap] at h3
      have h4 := length_le_encOneInEKHS φ
      omega
    have helem : ∀ x ∈ (List.range (i + 1)).map (fun j => 2 ^ j),
        (encUnary x).length ≤ 8 * ((encOneInEKHS φ).length + 1) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj' : j ≤ i := by have := List.mem_range.1 hj; omega
      simp only [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_right (by norm_num) hj').trans hpow_le
    have htot := length_encList_le encUnary _ helem
    have hl_le : paramL (compressAndCap k φ) ≤ (encOneInEKHS φ).length + 1 := by
      have h1 := paramL_le_log_add_one (compressAndCap k φ)
      rw [length_compressAndCap] at h1
      have h2 := Nat.log_le_self 2 φ.length
      have h3 := length_le_encOneInEKHS φ
      omega
    have hi_le : i + 1 ≤ 2 * ((encOneInEKHS φ).length + 2) := by omega
    simp only [List.length_map, List.length_range] at htot
    have h2_le : 2 * (8 * ((encOneInEKHS φ).length + 1)) + 1 ≤
        32 * ((encOneInEKHS φ).length + 2) := by omega
    calc (encList encUnary _).length
        ≤ (i + 1) * (2 * (8 * ((encOneInEKHS φ).length + 1)) + 1) := htot
      _ ≤ (2 * ((encOneInEKHS φ).length + 2)) * (32 * ((encOneInEKHS φ).length + 2)) :=
          Nat.mul_le_mul hi_le h2_le
      _ = 64 * ((encOneInEKHS φ).length + 2) ^ 2 := by ring
  have hpairs : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        let depth := 2 * paramL (compressAndCap k φ) + 1
        let pows := (List.range depth).foldl
          (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1]
        ((List.range depth).map fun j => (j, pows.getD j 1)).reverse)
      encOneInEKHS (encList (encPair encUnary encUnary)) := by
    have hmap : ComputableInPolyTime
        (fun p : List ℕ × ℕ => (p.2, p.1.getD p.2 1))
        (encPair (encList encUnary) encUnary) (encPair encUnary encUnary) :=
      (ComputableInPolyTime.snd (encList encUnary) encUnary).prod
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.fst (encList encUnary) encUnary)
          (ComputableInPolyTime.snd (encList encUnary) encUnary) 1)
    exact (ComputableInPolyTime.listReverse (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.mapWith hmap hpows (ComputableInPolyTime.range.comp hdepth))
  have hpairStep : ComputableInPolyTime
      (fun q : (ℕ × List (List (Bool × ℕ))) × (ℕ × ℕ) => pairLSubtrees q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary (encList (encList encTok))) (encPair encUnary encUnary))
      (encList (encList encTok)) := by
    let encQ := encPair (encPair encUnary (encList (encList encTok))) (encPair encUnary encUnary)
    have hM : ComputableInPolyTime (fun q : (ℕ × List (List (Bool × ℕ))) × (ℕ × ℕ) =>
        List.range q.2.2) encQ (encList encUnary) :=
      ComputableInPolyTime.range.comp
        ((ComputableInPolyTime.snd (encPair encUnary (encList (encList encTok)))
          (encPair encUnary encUnary)).snd')
    have hinner : ComputableInPolyTime
        (fun r : ((ℕ × List (List (Bool × ℕ))) × (ℕ × ℕ)) × ℕ =>
          (true, r.1.1.1 + r.1.2.1) ::
            (r.1.1.2.getD (2 * r.2) [] ++ r.1.1.2.getD (2 * r.2 + 1) []))
        (encPair encQ encUnary) (encList encTok) := by
      have hrfst := ComputableInPolyTime.fst encQ encUnary
      have hn' := (hrfst.fst').fst'
      have hlay := (hrfst.fst').snd'
      have hj' := (hrfst.snd').fst'
      have ht' := ComputableInPolyTime.snd encQ encUnary
      have hqj := ComputableInPolyTime.unary_to_binary.comp'
        (ComputableInPolyTime.unary_add' hn' hj')
      have htok := (ComputableInPolyTime.const (encOut := encBool) true).prod hqj
      have h2t := ComputableInPolyTime.unary_mul' (.const 2) ht'
      have h2t1 := ComputableInPolyTime.unary_add' h2t (.const 1)
      have hl0 := ComputableInPolyTime.listGetDWithInput hlay h2t []
      have hl1 := ComputableInPolyTime.listGetDWithInput hlay h2t1 []
      exact htok.cons' ((ComputableInPolyTime.listAppend encTok).comp' (hl0.prod hl1))
    exact ComputableInPolyTime.mapWith hinner .id' hM
  have hfoldPairs : ComputableInPolyTime
      (fun φ : OneInEKHS =>
        let φu := compressAndCapUnary k φ
        let n := numVarsOf (compressAndCap k φ)
        let l := paramL (compressAndCap k φ)
        let zIdx := n + 2 * l + 1
        let depth := 2 * l + 1
        let states := (List.range depth).foldl (fun sts d => expandLStates d sts)
          [((0, false), 0)]
        let leaves := states.map fun s =>
          if s.1.1 ≤ l then [(false, 1)]
          else
            let c := if s.2 < φu.length then φu.getD s.2 [] else φu.getD 0 []
            clausePreorderAux k c zIdx 0
        let pows := (List.range depth).foldl
          (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1]
        let pairs := ((List.range depth).map fun j => (j, pows.getD j 1)).reverse
        pairs.foldl (pairLSubtrees n) leaves)
      encOneInEKHS (encList (encList encTok)) := by
    refine ComputableInPolyTime.foldlWith hn hpairs hleaves hpairStep
      (B := fun φ => 16384 * (2 ^ k + 1) * ((encOneInEKHS φ).length + 2) ^ 3)
      (.of_forall_le (16384 * (2 ^ k + 1) * 8) 3 fun φ => by
        have h := add_two_pow_le (encOneInEKHS φ).length 3
        norm_num at h
        have hmul := Nat.mul_le_mul_left (16384 * (2 ^ k + 1)) h
        linarith)
      (fun φ r hr => ?_)
    set φ' := compressAndCap k φ
    set n := numVarsOf φ'
    set l := paramL φ'
    set depth := 2 * l + 1
    simp only [List.length_reverse, List.length_map, List.length_range] at hr
    have hpairs_eq : ((List.range depth).map fun j =>
        (j, ((List.range depth).foldl
          (fun ps _ => ps ++ [2 * ps.getD (ps.length - 1) 1]) [1]).getD j 1)).reverse =
        ((List.range depth).map fun j => (j, 2 ^ j)).reverse := by
      rw [pows_foldl_eq]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have hj' : j < depth + 1 := by have := List.mem_range.1 hj; omega
      rw [list_getD_eq _ _ (by simpa using hj')]; simp
    rw [hpairs_eq]
    let leafVal := ((List.range depth).foldl (fun sts d => expandLStates d sts)
      [((0, false), 0)]).map fun s =>
        if s.1.1 ≤ l then [(false, 1)]
        else
          let c := if s.2 < (compressAndCapUnary k φ).length
            then (compressAndCapUnary k φ).getD s.2 [] else (compressAndCapUnary k φ).getD 0 []
          clausePreorderAux k c (n + 2 * l + 1) 0
    have hl_lin : l ≤ (encOneInEKHS φ).length + 1 := by
      have h1 : l ≤ Nat.log 2 φ'.length + 1 := paramL_le_log_add_one φ'
      have h2 : φ'.length = φ.length := length_compressAndCap k φ
      rw [h2] at h1
      have h3 := Nat.log_le_self 2 φ.length
      have h4 := length_le_encOneInEKHS φ
      omega
    have hN : n + 2 * l + 1 ≤ 4 * ((encOneInEKHS φ).length + 2) := by
      have hn_le : n ≤ (encOneInEKHS φ).length + 1 :=
        (numVarsOf_compressAndCap_le k φ).trans
          (Nat.add_le_add_right (length_flatten_le_encOneInEKHS φ) 1)
      omega
    let B_tok := 4 * ((encOneInEKHS φ).length + 2) + 4
    have htok_le : ∀ v ≤ n + 2 * l + 1, ∀ b : Bool, (encTok (b, v)).length ≤ B_tok := by
      intro v hv b
      have hbits : (encNat v).length ≤ v := length_encNat_le_self v
      simp only [encTok, length_encPair, encBool_apply, List.length_singleton, B_tok]
      omega
    have hsum_pair : ∀ (lay : List (List (Bool × ℕ))) (j M : ℕ),
        ((pairLSubtrees n lay (j, M)).map List.length).sum ≤ M + (lay.map List.length).sum ∧
        (∀ ts ∈ pairLSubtrees n lay (j, M), ∀ tk ∈ ts,
          (tk.2 ≤ n + j) ∨ (∃ ts' ∈ lay, tk ∈ ts')) := by
      intro lay j M
      refine ⟨?_, ?_⟩
      · unfold pairLSubtrees; dsimp only
        induction M generalizing lay with
        | zero => simp
        | succ M ihM =>
          rw [@List.range_succ_eq_map M, List.map_cons, List.map_cons, List.sum_cons]
          simp only [Nat.mul_zero, Nat.zero_add, List.length_cons, List.length_append]
          rcases lay with _ | ⟨a, _ | ⟨b, rest⟩⟩
          · rw [List.map_map, List.map_map]
            have h1 : (List.range M).map
                ((List.length ∘ fun t =>
                  (true, n + j) :: (([] : List (List (Bool × ℕ))).getD (2 * t) [] ++
                    ([] : List (List (Bool × ℕ))).getD (2 * t + 1) [])) ∘ Nat.succ) =
                List.replicate (List.range M).length 1 := by
              rw [List.map_eq_replicate_iff]; intro _ _; simp [List.getD]
            rw [h1, List.sum_replicate, List.length_range]; simp [List.getD]; omega
          · rw [List.map_map, List.map_map]
            have h1 : (List.range M).map
                ((List.length ∘ fun t =>
                  (true, n + j) :: ([a].getD (2 * t) [] ++
                    [a].getD (2 * t + 1) [])) ∘ Nat.succ) =
                List.replicate (List.range M).length 1 := by
              rw [List.map_eq_replicate_iff]; intro t _
              simp only [Function.comp_apply, Nat.succ_eq_add_one]
              have idx1 : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by omega
              have idx0 : 2 * (t + 1) = 2 * t + 2 := by omega
              rw [idx1, idx0]; simp [List.getD]
            rw [h1, List.sum_replicate, List.length_range]; simp [List.getD]; omega
          · have heq_rest : ((List.range M).map Nat.succ).map
                (fun t => (true, n + j) :: ((a :: b :: rest).getD (2 * t) [] ++
                  (a :: b :: rest).getD (2 * t + 1) [])) =
                (List.range M).map (fun t => (true, n + j) :: (rest.getD (2 * t) [] ++
                  rest.getD (2 * t + 1) [])) := by
              rw [List.map_map]
              refine List.map_congr_left fun t _ => ?_
              simp only [Function.comp_apply, Nat.succ_eq_add_one]
              have idx1 : 2 * (t + 1) + 1 = 2 * t + 1 + 2 := by omega
              have idx0 : 2 * (t + 1) = 2 * t + 2 := by omega
              rw [idx1, idx0]
              rfl
            rw [heq_rest]
            have hih := ihM rest
            have hg0 : (a :: b :: rest).getD 0 [] = a := rfl
            have hg1 : (a :: b :: rest).getD 1 [] = b := rfl
            rw [hg0, hg1]
            simp only [List.map_cons, List.sum_cons]
            omega
      · intro ts hts tk htk
        unfold pairLSubtrees at hts
        obtain ⟨t, _, rfl⟩ := List.mem_map.1 hts
        rcases List.mem_cons.1 htk with rfl | htk'
        · exact Or.inl le_rfl
        · rcases List.mem_append.1 htk' with h0 | h1
          · by_cases ht0 : 2 * t < lay.length
            · rw [list_getD_eq _ _ ht0] at h0
              exact Or.inr ⟨lay[2 * t], List.getElem_mem ht0, h0⟩
            · simp [List.getD, List.getElem?_eq_none (by omega : lay.length ≤ 2 * t)] at h0
          · by_cases ht1 : 2 * t + 1 < lay.length
            · rw [list_getD_eq _ _ ht1] at h1
              exact Or.inr ⟨lay[2 * t + 1], List.getElem_mem ht1, h1⟩
            · simp [List.getD, List.getElem?_eq_none (by omega : lay.length ≤ 2 * t + 1)] at h1
    have hleaf_tok : ∀ ts ∈ leafVal, ∀ tk ∈ ts, tk.2 ≤ n + 2 * l + 1 := by
      intro ts hts tk htk
      obtain ⟨s, _, hts_eq⟩ := List.mem_map.1 hts
      rw [← hts_eq] at htk
      by_cases hs1 : s.1.1 ≤ l
      · simp only [hs1, ↓reduceIte, List.mem_singleton] at htk
        subst htk; omega
      · simp only [hs1, ↓reduceIte] at htk
        set c := if s.2 < (compressAndCapUnary k φ).length
          then (compressAndCapUnary k φ).getD s.2 [] else (compressAndCapUnary k φ).getD 0 []
        have hc_eq : c = if s.2 < φ'.length then φ'.getD s.2 [] else φ'.getD 0 [] := rfl
        have hc_len : c.length ≤ k := by
          rw [hc_eq]
          rcases eq_or_ne φ' [] with hemp | hne
          · simp [hemp]
          · have hpos := List.length_pos_of_ne_nil hne
            by_cases hlt : s.2 < φ'.length
            · rw [ite_eq_left hlt, list_getD_eq _ _ hlt]
              exact clause_length_le_compressAndCap (List.getElem_mem hlt)
            · rw [ite_eq_right hlt, list_getD_eq _ _ hpos]
              exact clause_length_le_compressAndCap (List.getElem_mem hpos)
        have hc_var : ∀ w ∈ c, w < n := by
          rw [hc_eq]
          rcases eq_or_ne φ' [] with hemp | hne
          · simp [hemp]
          · have hpos := List.length_pos_of_ne_nil hne
            by_cases hlt : s.2 < φ'.length
            · rw [ite_eq_left hlt, list_getD_eq _ _ hlt]
              exact fun w hw => mem_clause_lt_numVarsOf (List.getElem_mem hlt) hw
            · rw [ite_eq_right hlt, list_getD_eq _ _ hpos]
              exact fun w hw => mem_clause_lt_numVarsOf (List.getElem_mem hpos) hw
        change tk ∈ clausePreorderAux k c (n + 2 * l + 1) 0 at htk
        rw [clausePreorderAux_eq hc_len] at htk
        have hpre : ∀ (u : DecisionTree ℕ Bool) (tk' : Bool × ℕ),
            tk' ∈ dtToPreorder u → tk'.2 ≤ 1 ∨ tk'.2 ∈ queriesSet u := by
          intro u; induction u with
          | leaf b =>
            intro tk' h; simp only [dtToPreorder_leaf, List.mem_singleton] at h
            subst h; left; cases b <;> simp
          | node v u0 u1 i0 i1 =>
            intro tk' h; simp only [dtToPreorder_node, List.mem_cons, List.mem_append] at h
            rcases h with rfl | h0 | h1
            · right; simp
            · exact (i0 tk' h0).imp id fun hq => by simp [hq]
            · exact (i1 tk' h1).imp id fun hq => by simp [hq]
        rcases hpre _ tk htk with hle1 | hq
        · omega
        · rw [queriesSet_clauseTreeAux] at hq
          simp only [Finset.mem_insert, List.mem_toFinset] at hq
          rcases hq with heq | hmem
          · omega
          · have := hc_var tk.2 hmem; omega
    have hfold_bnd : ∀ m ≤ depth,
        let lay := (((List.range depth).map fun j => (j, 2 ^ j)).reverse.take m).foldl
          (pairLSubtrees n) leafVal
        lay.length ≤ 2 ^ depth ∧
        (lay.map List.length).sum ≤ m * 2 ^ depth + (leafVal.map List.length).sum ∧
        ∀ ts ∈ lay, ∀ tk ∈ ts, tk.2 ≤ n + 2 * l + 1 := by
      intro m hm; induction m with
      | zero =>
        refine ⟨?_, by simp, hleaf_tok⟩
        simp only [List.take_zero, List.foldl_nil, leafVal, List.length_map]
        exact (stsAt_length depth).le
      | succ m ihm =>
        obtain ⟨_, hsum_m, htk_m⟩ := ihm (by omega)
        have hlt_rev : m < (((List.range depth).map fun j => (j, 2 ^ j)).reverse).length := by
          simp; omega
        rw [List.take_add_one, List.getElem?_eq_getElem hlt_rev, Option.toList_some,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
        set d := depth - 1 - m
        have hrev_elem : (((List.range depth).map fun j => (j, 2 ^ j)).reverse)[m]'hlt_rev =
            (d, 2 ^ d) := by rw [List.getElem_reverse]; simp [d]
        rw [hrev_elem]
        have hd_le : 2 ^ d ≤ 2 ^ depth := Nat.pow_le_pow_right (by norm_num) (by omega)
        set prevLay := (((List.range depth).map fun j => (j, 2 ^ j)).reverse.take m).foldl
          (pairLSubtrees n) leafVal
        obtain ⟨hsp1, hsp2⟩ := hsum_pair prevLay d (2 ^ d)
        refine ⟨by simp [pairLSubtrees, hd_le], ?_, ?_⟩
        · have hmul_succ : (m + 1) * 2 ^ depth = m * 2 ^ depth + 2 ^ depth := Nat.succ_mul m _
          rw [hmul_succ]
          omega
        · intro ts hts tk htk
          rcases hsp2 ts hts tk htk with h1 | ⟨ts', hts', htk'⟩
          · have : d ≤ 2 * l := by omega
            omega
          · exact htk_m ts' hts' tk htk'
    obtain ⟨hl_r, hsum_r, htk_r⟩ := hfold_bnd r hr
    have henc_nested : ∀ (lay : List (List (Bool × ℕ))),
        (∀ ts ∈ lay, ∀ tk ∈ ts, (encTok tk).length ≤ B_tok) →
        (encList (encList encTok) lay).length ≤
          lay.length + (lay.map List.length).sum * (4 * B_tok + 2) := by
      intro lay hlay; induction lay with
      | nil => simp
      | cons ts rest ihr =>
        have hts_len := length_encList_le encTok ts
          (fun tk htk => hlay ts (List.mem_cons_self ..) tk htk)
        have hrest_len := ihr fun ts' hts' => hlay ts' (List.mem_cons_of_mem _ hts')
        simp only [encList_cons, List.length_append, length_frame, List.length_cons,
          List.map_cons, List.sum_cons, Nat.add_mul]
        nlinarith
    have hlay_enc := henc_nested _ (fun ts hts tk htk =>
      htok_le tk.2 (htk_r ts hts tk htk) tk.1)
    have hleaf_sum : (leafVal.map List.length).sum ≤ 2 ^ depth * (4 * 2 ^ k) := by
      have hle_each : ∀ ts ∈ leafVal, ts.length ≤ 4 * 2 ^ k := by
        intro ts hts
        obtain ⟨s, _, rfl⟩ := List.mem_map.1 hts
        by_cases hs1 : s.1.1 ≤ l
        · simp only [hs1, ↓reduceIte, List.length_singleton]
          have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
          omega
        · simp only [hs1, ↓reduceIte]
          exact Nat.le_of_succ_le (clausePreorderAux_len_succ k _ (n + 2 * l + 1) 0)
      have hbound := List.sum_le_length_nsmul (leafVal.map List.length) (4 * 2 ^ k)
        (fun x hx => by obtain ⟨ts, hts, rfl⟩ := List.mem_map.1 hx; exact hle_each ts hts)
      simpa [leafVal, stsAt_length depth] using hbound
    set N_len := (encOneInEKHS φ).length
    have h2depth : 2 ^ depth ≤ 8 * (N_len + 2) := by
      have h1 : 2 ^ depth = 2 * 2 ^ (2 * l) := pow_succ' 2 (2 * l)
      have h2 := two_pow_two_paramL_le φ'
      have hlen_eq : φ'.length = φ.length := length_compressAndCap k φ
      rw [hlen_eq] at h2
      have h3 : φ.length ≤ N_len := length_le_encOneInEKHS φ
      have hl_eq : l = paramL φ' := rfl
      rw [hl_eq] at h1
      omega
    have hr_le : r ≤ 2 * (N_len + 2) := by omega
    have hB_tok_eq : 4 * B_tok + 2 = 16 * N_len + 50 := by dsimp [B_tok]; omega
    rw [hB_tok_eq] at hlay_enc
    have hprod1 : r * 2 ^ depth ≤ 16 * (N_len + 2) ^ 2 := by
      calc r * 2 ^ depth ≤ (2 * (N_len + 2)) * (8 * (N_len + 2)) := Nat.mul_le_mul hr_le h2depth
        _ = 16 * (N_len + 2) ^ 2 := by ring
    have hprod2 : 2 ^ depth * (4 * 2 ^ k) ≤ 32 * 2 ^ k * (N_len + 2) ^ 2 := by
      have h1 : N_len + 2 ≤ (N_len + 2) ^ 2 := Nat.le_self_pow (by norm_num) (N_len + 2)
      calc 2 ^ depth * (4 * 2 ^ k) ≤ (8 * (N_len + 2)) * (4 * 2 ^ k) :=
            Nat.mul_le_mul_right _ h2depth
        _ = 32 * 2 ^ k * (N_len + 2) := by ring
        _ ≤ 32 * 2 ^ k * (N_len + 2) ^ 2 := Nat.mul_le_mul_left _ h1
    have hsum_tot : ((((List.range depth).map fun j => (j, 2 ^ j)).reverse.take r).foldl
        (pairLSubtrees n) leafVal |>.map List.length).sum ≤
        32 * (2 ^ k + 1) * (N_len + 2) ^ 2 := by
      have h1 : 16 * (N_len + 2) ^ 2 + 32 * 2 ^ k * (N_len + 2) ^ 2 ≤
          32 * (2 ^ k + 1) * (N_len + 2) ^ 2 := by
        have hlin : 16 + 32 * 2 ^ k ≤ 32 * (2 ^ k + 1) := by
          rw [Nat.mul_add, Nat.mul_one, Nat.add_comm 16]
          exact Nat.add_le_add_left (by norm_num) _
        calc 16 * (N_len + 2) ^ 2 + 32 * 2 ^ k * (N_len + 2) ^ 2
            = (16 + 32 * 2 ^ k) * (N_len + 2) ^ 2 := by ring
          _ ≤ (32 * (2 ^ k + 1)) * (N_len + 2) ^ 2 := Nat.mul_le_mul_right _ hlin
      exact hsum_r.trans ((Nat.add_le_add hprod1 (hleaf_sum.trans hprod2)).trans h1)
    have hmul_tot : ((((List.range depth).map fun j => (j, 2 ^ j)).reverse.take r).foldl
        (pairLSubtrees n) leafVal |>.map List.length).sum * (16 * N_len + 50) ≤
        800 * (2 ^ k + 1) * (N_len + 2) ^ 3 := by
      calc _ ≤ (32 * (2 ^ k + 1) * (N_len + 2) ^ 2) * (25 * (N_len + 2)) :=
            Nat.mul_le_mul hsum_tot (by omega)
        _ = 800 * (2 ^ k + 1) * (N_len + 2) ^ 3 := by ring
    have hl_r_pow : 2 ^ depth ≤ 8 * (2 ^ k + 1) * (N_len + 2) ^ 3 := by
      have h1 : N_len + 2 ≤ (N_len + 2) ^ 3 := Nat.le_self_pow (by norm_num) (N_len + 2)
      have h2 : 1 ≤ 2 ^ k + 1 := Nat.le_add_left 1 (2 ^ k)
      calc 2 ^ depth ≤ 8 * (N_len + 2) := h2depth
        _ ≤ 8 * (N_len + 2) ^ 3 := Nat.mul_le_mul_left 8 h1
        _ = 8 * 1 * (N_len + 2) ^ 3 := by ring
        _ ≤ 8 * (2 ^ k + 1) * (N_len + 2) ^ 3 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h2)
    have htot_lay := hlay_enc.trans (Nat.add_le_add (hl_r.trans hl_r_pow) hmul_tot)
    dsimp only [leafVal] at htot_lay
    refine htot_lay.trans ?_
    have : 8 * (2 ^ k + 1) * (N_len + 2) ^ 3 + 800 * (2 ^ k + 1) * (N_len + 2) ^ 3 =
        808 * (2 ^ k + 1) * (N_len + 2) ^ 3 := by ring
    rw [this]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))
  exact ComputableInPolyTime.listHeadDWithInput hfoldPairs (.const [])

/-! ### Part 3: Structural bounds on `buildLTreeAux` for all compressed instances -/

/-- Every variable queried in `buildLTreeAux φ'` is `< numVarsOf φ' + 2 * paramL φ' + 2`
unconditionally (including when `φ' = []`). -/
theorem queriesSet_buildLTreeAux_lt_all (φ' : OneInEKHS) :
    let n := numVarsOf φ'
    let l := paramL φ'
    ∀ (rem : ℕ) (_ : rem ≤ 2 * l + 1) (ones : ℕ) (fb : Bool) (idx : ℕ),
      ∀ v ∈ queriesSet (buildLTreeAux φ' n l rem ones fb idx), v < n + 2 * l + 2 := by
  intro n l rem
  induction rem with
  | zero =>
    intro _ ones fb idx v hv
    simp only [buildLTreeAux_zero] at hv
    by_cases h1 : ones ≤ l
    · simp [h1] at hv
    · simp only [h1, ↓reduceIte, queriesSet_clauseTreeAux, Finset.mem_insert,
        List.mem_toFinset] at hv
      rcases hv with rfl | hmem
      · omega
      · rcases eq_or_ne φ' [] with hemp | hne
        · simp [hemp] at hmem
        · have hpos := List.length_pos_of_ne_nil hne
          by_cases hs : idx < φ'.length
          · rw [ite_eq_left hs, list_getD_eq _ _ hs] at hmem
            have := mem_clause_lt_numVarsOf (List.getElem_mem hs) hmem
            omega
          · rw [ite_eq_right hs, list_getD_eq _ _ hpos] at hmem
            have := mem_clause_lt_numVarsOf (List.getElem_mem hpos) hmem
            omega
  | succ rem ih =>
    intro hrem ones fb idx v hv
    simp only [buildLTreeAux_succ] at hv
    by_cases hr : rem = 2 * l
    · rw [ite_eq_left hr] at hv
      simp only [queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | h0 | h1
      · omega
      · exact ih (by omega) _ _ _ v h0
      · exact ih (by omega) _ _ _ v h1
    · rw [ite_eq_right hr] at hv
      simp only [queriesSet_node, Finset.mem_insert, Finset.mem_union] at hv
      rcases hv with rfl | h0 | h1
      · omega
      · exact ih (by omega) _ _ _ v h0
      · exact ih (by omega) _ _ _ v h1

/-- Preorder token count bound for `buildLTreeAux` when every clause of `φ'` has length `≤ k`. -/
theorem length_dtToPreorder_buildLTreeAux_le {k : ℕ} (φ' : OneInEKHS)
    (hk : ∀ c ∈ φ', c.length ≤ k) (n l : ℕ) :
    ∀ rem o fb idx,
      (dtToPreorder (buildLTreeAux φ' n l rem o fb idx)).length + 1 ≤
        2 ^ rem * (4 * 2 ^ k) := by
  have hcl : ∀ (c : List ℕ) (z zeros : ℕ), c.length ≤ k →
      (dtToPreorder (clauseTreeAux c z zeros)).length + 1 ≤ 4 * 2 ^ k := by
    intro c z zeros hc
    have haux : ∀ (d : ℕ) (u : List ℕ) (zeros' : ℕ), u.length ≤ d →
        (dtToPreorder (clauseTreeAux u z zeros')).length + 1 ≤ 4 * 2 ^ d := by
      intro d; induction d with
      | zero =>
        intro u zeros' hu
        have hu0 : u.length = 0 := by omega
        rcases List.eq_nil_of_length_eq_zero hu0 with rfl
        simp
      | succ d ihd =>
        intro u zeros' hu
        rcases u with _ | ⟨v, vs⟩
        · have hp : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          simp only [clauseTreeAux_nil, dtToPreorder_node, dtToPreorder_leaf, List.length_cons,
            List.length_append, List.length_nil, pow_succ']
          omega
        · have hvs : vs.length ≤ d := by simpa using hu
          have h0 := ihd vs (zeros' + 1) hvs
          have h1 := ihd vs zeros' hvs
          simp only [clauseTreeAux_cons, dtToPreorder_node, List.length_cons, List.length_append,
            pow_succ']
          omega
    exact haux k c zeros hc
  intro rem
  induction rem with
  | zero =>
    intro o fb idx
    simp only [buildLTreeAux_zero, pow_zero, one_mul]
    by_cases ho : o ≤ l
    · have hp : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      simp only [ho, ↓reduceIte, dtToPreorder_leaf, List.length_singleton]
      omega
    · simp only [ho, ↓reduceIte]
      have hc : (if idx < φ'.length then φ'.getD idx [] else φ'.getD 0 []).length ≤ k := by
        rcases eq_or_ne φ' [] with hemp | hne
        · simp [hemp]
        · have hpos := List.length_pos_of_ne_nil hne
          by_cases hs : idx < φ'.length
          · rw [ite_eq_left hs, list_getD_eq _ _ hs]
            exact hk _ (List.getElem_mem hs)
          · rw [ite_eq_right hs, list_getD_eq _ _ hpos]
            exact hk _ (List.getElem_mem hpos)
      exact hcl _ _ _ hc
  | succ rem ih =>
    intro o fb idx
    simp only [buildLTreeAux_succ]
    have hpow : 2 ^ (rem + 1) * (4 * 2 ^ k) = 2 * (2 ^ rem * (4 * 2 ^ k)) := by
      rw [pow_succ', Nat.mul_assoc]
    by_cases hr : rem = 2 * l
    · rw [ite_eq_left hr, hpow]
      have h0 := ih o false 0
      have h1 := ih (o + 1) true 0
      simp only [dtToPreorder_node, List.length_cons, List.length_append]
      omega
    · rw [ite_eq_right hr, hpow]
      have h0 := ih o fb (2 * idx + if fb then 1 else 0)
      have h1 := ih (o + 1) fb (2 * idx + if fb then 0 else 1)
      simp only [dtToPreorder_node, List.length_cons, List.length_append]
      omega

end Papers.arxiv_2304_02781
