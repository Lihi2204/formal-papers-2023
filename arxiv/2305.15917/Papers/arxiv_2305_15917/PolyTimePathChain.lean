module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leif Eriksson, Victor Lagerkvist, "A Fast
   Algorithm for Consistency Checking Partially Ordered Time", arXiv:2305.15917,
   https://arxiv.org/abs/2305.15917. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15917.Defs
public import Papers.arxiv_2305_15917.BasicLemmas
public import Papers.arxiv_2305_15917.PolyTimeBase
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Path-Chain DAG Reachability

This module constructs `pathChainPairMat` using `n`-step DAG reachability over `n × n` flat bit
matrices, proves exact agreement with `IsPathChainPair`, and certifies polynomial-time
computability.
-/

public section

namespace Papers.arxiv_2305_15917

open Turing.MultiTapeTM

/-! ### Flat `n × n` Pair-Bit-Matrix Helpers and Path-Chain DAG Reachability -/

/-- Build an `n × n` flat bit vector from a boolean predicate `f a b`. -/
private def buildPairMat (n : ℕ) (f : ℕ → ℕ → Bool) : List Bool :=
  (List.range n).flatMap fun a => (List.range n).map fun b => f a b

/-- Read entry `(a, b)` from an `n × n` flat bit vector. -/
private def pairMatGet (n : ℕ) (R : List Bool) (a b : ℕ) : Bool :=
  R.getD (a * n + b) false

private theorem length_flatMap_const' {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (g a).length = c) : (l.flatMap g).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hc a (by simp), ih (fun x hx => hc x (by simp [hx]))]
    ring

private theorem getD_flatMap_const' {α β : Type*} (l : List α) (g : α → List β) (c : ℕ)
    (hc : ∀ a ∈ l, (g a).length = c) (d : β)
    (idx : ℕ) (hidx : idx < l.length) (off : ℕ) (hoff : off < c) :
    (l.flatMap g).getD (idx * c + off) d = (g (l[idx]'hidx)).getD off d := by
  induction l generalizing idx with
  | nil => simp at hidx
  | cons a rest ih =>
    simp only [List.flatMap_cons]
    rcases idx with _ | idx'
    · have hlen : (g a).length = c := hc a (by simp)
      have hlt : off < (g a).length := hlen ▸ hoff
      rw [zero_mul, zero_add, List.getD,
        List.getElem?_eq_getElem (by simp [List.length_append]; omega),
        List.getElem_append_left hlt]
      simp [List.getD, List.getElem?_eq_getElem hlt]
    · have hlen : (g a).length = c := hc a (by simp)
      have hrest_len : (rest.flatMap g).length = rest.length * c :=
        length_flatMap_const' rest g c (fun x hx => hc x (by simp [hx]))
      have hidx' : idx' < rest.length := by simp at hidx; omega
      have htot : (idx' + 1) * c + off < (g a ++ rest.flatMap g).length := by
        rw [List.length_append, hlen, hrest_len]
        have hsucc : (idx' + 1) * c = idx' * c + c := Nat.succ_mul idx' c
        have h1 : idx' * c + c ≤ rest.length * c := by
          have := Nat.mul_le_mul_right c hidx'
          rwa [Nat.succ_mul] at this
        omega
      rw [List.getD, List.getElem?_eq_getElem htot,
        List.getElem_append_right (by rw [hlen]; nlinarith)]
      have hsub : (idx' + 1) * c + off - (g a).length = idx' * c + off := by
        rw [hlen, Nat.succ_mul]; omega
      simp only [hsub, List.getElem_cons_succ, Option.getD_some]
      rw [← ih (fun x hx => hc x (by simp [hx])) idx' hidx', List.getD,
        List.getElem?_eq_getElem (by rw [hrest_len]; nlinarith)]
      rfl

private theorem buildPairMat_length (n : ℕ) (f : ℕ → ℕ → Bool) :
    (buildPairMat n f).length = n * n := by
  unfold buildPairMat
  rw [length_flatMap_const' _ _ n (fun a _ => by simp), List.length_range]

private theorem pairMatGet_buildPairMat (n : ℕ) (f : ℕ → ℕ → Bool) {a b : ℕ}
    (ha : a < n) (hb : b < n) :
    pairMatGet n (buildPairMat n f) a b = f a b := by
  unfold pairMatGet buildPairMat
  rw [getD_flatMap_const' (List.range n) (fun x => (List.range n).map fun y => f x y) n
    (fun _ _ => by simp) false a (by simpa using ha) b hb]
  simp only [List.getElem_range]
  rw [List.getD, List.getElem?_eq_getElem (by
    simp only [List.length_map, List.length_range]; exact hb)]
  simp

private theorem computableInPolyTime_buildPairMat {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ => f q.1.1 q.1.2 q.2)
      (encPair (encPair encIn encUnary) encUnary) encBool) :
    ComputableInPolyTime (fun x => buildPairMat (n x) (f x)) encIn encBits := by
  have hlist : ComputableInPolyTime (fun x => buildPairMat (n x) (f x))
      encIn (encList encBool) := by
    unfold buildPairMat
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.unary_range' hn) ?_
    exact ComputableInPolyTime.mapWith hf (by fun_prop)
      (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop)))
  exact (bits_encList_polyTime encBool).2.comp hlist

private theorem computableInPolyTime_pairMatGet {γ : Type} {encIn : γ ↪ List Bool}
    {n a b : γ → ℕ} {R : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hR : ComputableInPolyTime R encIn encBits)
    (ha : ComputableInPolyTime a encIn encUnary)
    (hb : ComputableInPolyTime b encIn encUnary) :
    ComputableInPolyTime (fun x => pairMatGet (n x) (R x) (a x) (b x)) encIn encBool :=
  ComputableInPolyTime.bitsGetDWithInput hR
    (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' ha hn) hb) false

/-- Whether `(a, b)` is a valid pair node in a path-chain: `a ∥_P b` and `(f a b).erase .eq =
{.lt, .gt}`. -/
private def isValidPCPair (n : ℕ) (cls : List ℕ) (M : List Bool) (a b : ℕ) : Bool :=
  (a != b) && (cls.getD a 0 == cls.getD b 0) &&
  matGet n M a b 0 && matGet n M a b 1 && !matGet n M a b 2

/-- Whether `f x y ⊆ {.lt, .eq}` (`gt ∉ f x y ∧ par ∉ f x y`). -/
private def isLeqEdge (n : ℕ) (M : List Bool) (x y : ℕ) : Bool :=
  !matGet n M x y 1 && !matGet n M x y 2

/-- Directed path-chain step `(a₁, b₁) → (a₂, b₂)`: `P.lt a₁ a₂` and `f a₁ b₂ ⊆ {.lt, .eq}`. -/
private def pcEdge (n : ℕ) (cls : List ℕ) (M : List Bool) (a1 _b1 a2 b2 : ℕ) : Bool :=
  decide (cls.getD a1 0 < cls.getD a2 0) && isLeqEdge n M a1 b2

private def reachFromUInit (n : ℕ) (cls : List ℕ) (M : List Bool) (u : ℕ) : List Bool :=
  buildPairMat n fun a b =>
    isValidPCPair n cls M a b &&
    ((u == b) || (decide (cls.getD u 0 < cls.getD b 0) && isLeqEdge n M u b))

private def reachFromUStep (n : ℕ) (cls : List ℕ) (M : List Bool) (R : List Bool) : List Bool :=
  buildPairMat n fun a2 b2 =>
    pairMatGet n R a2 b2 ||
    (isValidPCPair n cls M a2 b2 &&
      (List.range n).any fun a1 =>
        (List.range n).any fun b1 =>
          pairMatGet n R a1 b1 && pcEdge n cls M a1 b1 a2 b2)

private def reachFromU (n : ℕ) (cls : List ℕ) (M : List Bool) (u : ℕ) : List Bool :=
  (reachFromUStep n cls M)^[n] (reachFromUInit n cls M u)

private def reachToVInit (n : ℕ) (cls : List ℕ) (M : List Bool) (v : ℕ) : List Bool :=
  buildPairMat n fun a b =>
    isValidPCPair n cls M a b &&
    ((v == a) || (decide (cls.getD a 0 < cls.getD v 0) && isLeqEdge n M a v))

private def reachToVStep (n : ℕ) (cls : List ℕ) (M : List Bool) (T : List Bool) : List Bool :=
  buildPairMat n fun a1 b1 =>
    pairMatGet n T a1 b1 ||
    (isValidPCPair n cls M a1 b1 &&
      (List.range n).any fun a2 =>
        (List.range n).any fun b2 =>
          pairMatGet n T a2 b2 && pcEdge n cls M a1 b1 a2 b2)

private def reachToV (n : ℕ) (cls : List ℕ) (M : List Bool) (v : ℕ) : List Bool :=
  (reachToVStep n cls M)^[n] (reachToVInit n cls M v)

/-- Polynomial-time DAG reachability predicate deciding `IsPathChainPair`. -/
public def pathChainPairMat (n : ℕ) (cls : List ℕ) (M : List Bool) (a b : ℕ) : Bool :=
  (List.range n).any fun u =>
    (List.range n).any fun v =>
      decide (cls.getD u 0 < cls.getD v 0) &&
      !matGet n M u v 0 && !matGet n M u v 1 && matGet n M u v 2 &&
      pairMatGet n (reachFromU n cls M u) a b &&
      pairMatGet n (reachToV n cls M v) a b

private theorem isValidPCPair_iff (n : ℕ) (cls : List ℕ) (M : List Bool) (a b : Fin n) :
    let P := poOfLayer fun i : Fin n => cls.getD i.val 0
    isValidPCPair n cls M a.val b.val = true ↔
      inducedRel P a b = .par ∧ (matToMrn n M a b).erase .eq = {.lt, .gt} := by
  intro P
  unfold isValidPCPair
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq]
  have hpar : (a.val ≠ b.val ∧ cls.getD a.val 0 = cls.getD b.val 0) ↔ inducedRel P a b = .par := by
    rw [inducedRel_poOfLayer]
    constructor
    · rintro ⟨hne, heq⟩
      have hne' : a ≠ b := fun h => hne (congrArg Fin.val h)
      simp only [hne', ↓reduceIte]
      rw [heq]
      simp
    · intro h
      by_cases hab : a = b
      · simp [hab] at h
      · simp only [hab, ↓reduceIte] at h
        split_ifs at h with c1 c2
        exact ⟨fun h' => hab (Fin.ext h'), by omega⟩
  have her : (matGet n M a.val b.val 0 = true ∧ matGet n M a.val b.val 1 = true ∧
      matGet n M a.val b.val 2 = false) ↔ (matToMrn n M a b).erase .eq = {.lt, .gt} := by
    rw [Finset.ext_iff]
    constructor
    · rintro ⟨h0, h1, h2⟩ r
      cases r <;> simp [mem_matToMrn_iff, PotRel.toIdx_lt, PotRel.toIdx_gt, PotRel.toIdx_par,
        PotRel.toIdx_eq, h0, h1, h2]
    · intro h
      have hlt := (h .lt).mpr (by simp)
      have hgt := (h .gt).mpr (by simp)
      have hpar' := (h .par).not.mpr (by simp)
      simp only [Finset.mem_erase, mem_matToMrn_iff, PotRel.toIdx_lt, PotRel.toIdx_gt,
        PotRel.toIdx_par] at hlt hgt hpar'
      exact ⟨hlt.2, hgt.2, Bool.eq_false_iff.mpr fun ht => hpar' ⟨by decide, ht⟩⟩
  constructor
  · rintro ⟨⟨⟨⟨hne, heq⟩, h0⟩, h1⟩, h2⟩
    exact ⟨hpar.mp ⟨hne, heq⟩, her.mp ⟨h0, h1, h2⟩⟩
  · rintro ⟨hp, he⟩
    obtain ⟨hne, heq⟩ := hpar.mpr hp
    obtain ⟨h0, h1, h2⟩ := her.mpr he
    exact ⟨⟨⟨⟨hne, heq⟩, h0⟩, h1⟩, h2⟩

private theorem isLeqEdge_iff (n : ℕ) (M : List Bool) (x y : Fin n) :
    isLeqEdge n M x.val y.val = true ↔ matToMrn n M x y ⊆ {.lt, .eq} := by
  unfold isLeqEdge
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩ r hr
    rw [mem_matToMrn_iff] at hr
    cases r
    · simp
    · simp [PotRel.toIdx_gt, h1] at hr
    · simp [PotRel.toIdx_par, h2] at hr
    · simp
  · intro hsub
    constructor
    · exact Bool.eq_false_iff.mpr fun h => by
        have := hsub ((mem_matToMrn_iff n M x y .gt).mpr h); simp at this
    · exact Bool.eq_false_iff.mpr fun h => by
        have := hsub ((mem_matToMrn_iff n M x y .par).mpr h); simp at this

private theorem erase_eq_par_iff (n : ℕ) (M : List Bool) (u v : Fin n) :
    (matGet n M u.val v.val 0 = false ∧ matGet n M u.val v.val 1 = false ∧
      matGet n M u.val v.val 2 = true) ↔ (matToMrn n M u v).erase .eq = {.par} := by
  rw [Finset.ext_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩ r
    cases r <;> simp [mem_matToMrn_iff, PotRel.toIdx_lt, PotRel.toIdx_gt, PotRel.toIdx_par,
      PotRel.toIdx_eq, h0, h1, h2]
  · intro h
    have h0 := (h .lt).not.mpr (by simp)
    have h1 := (h .gt).not.mpr (by simp)
    have h2 := (h .par).mpr (by simp)
    simp only [Finset.mem_erase, mem_matToMrn_iff, PotRel.toIdx_lt, PotRel.toIdx_gt,
      PotRel.toIdx_par] at h0 h1 h2
    exact ⟨Bool.eq_false_iff.mpr fun ht => h0 ⟨by decide, ht⟩,
      Bool.eq_false_iff.mpr fun ht => h1 ⟨by decide, ht⟩, h2.2⟩

private theorem reachFromU_iff (n : ℕ) (cls : List ℕ) (M : List Bool) (u : Fin n) :
    let P := poOfLayer fun i : Fin n => cls.getD i.val 0
    ∀ (k : ℕ) (a b : Fin n),
      pairMatGet n ((reachFromUStep n cls M)^[k] (reachFromUInit n cls M u.val)) a.val b.val =
        true ↔
      ∃ pairs : List (Fin n × Fin n),
        1 ≤ pairs.length ∧ pairs.length ≤ k + 1 ∧
        pairs.getLast? = some (a, b) ∧
        (∀ p ∈ pairs, inducedRel P p.1 p.2 = .par ∧
          (matToMrn n M p.1 p.2).erase .eq = {.lt, .gt}) ∧
        (∀ i (hi : i + 1 < pairs.length),
          P.lt pairs[i].1 pairs[i + 1].1 ∧
          matToMrn n M pairs[i].1 pairs[i + 1].2 ⊆ {.lt, .eq}) ∧
        (∀ first, pairs.head? = some first →
          u = first.2 ∨ (P.lt u first.2 ∧ matToMrn n M u first.2 ⊆ {.lt, .eq})) := by
  intro P k
  induction k with
  | zero =>
    intro a b
    simp only [Function.iterate_zero_apply, reachFromUInit]
    rw [pairMatGet_buildPairMat n _ a.isLt b.isLt]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      isValidPCPair_iff, isLeqEdge_iff]
    constructor
    · rintro ⟨hv, hu⟩
      refine ⟨[(a, b)], by simp, by simp, rfl,
        fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hv,
        fun i hi => by simp at hi, fun first hf => ?_⟩
      simp only [List.head?_cons, Option.some.injEq] at hf; subst hf
      rcases hu with heq | ⟨hlt, hsub⟩
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨hlt, hsub⟩
    · rintro ⟨pairs, hlen1, hlen2, hlast, hval, _, hhead⟩
      have hlen : pairs.length = 1 := by omega
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast; subst hlast
      refine ⟨hval (a, b) (by simp), ?_⟩
      rcases hhead (a, b) rfl with rfl | ⟨hlt, hsub⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hsub⟩
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply']
    unfold reachFromUStep
    rw [pairMatGet_buildPairMat n _ a.isLt b.isLt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      isValidPCPair_iff]
    constructor
    · rintro (hprev | ⟨hv, ⟨a1, ha1, b1, hb1, hr1, hedge⟩⟩)
      · obtain ⟨pairs, h1, h2, hlast, hval, hstep, hhead⟩ := (ih a b).mp hprev
        exact ⟨pairs, h1, by omega, hlast, hval, hstep, hhead⟩
      · obtain ⟨pairs, h1, h2, hlast, hval, hstep, hhead⟩ := (ih ⟨a1, ha1⟩ ⟨b1, hb1⟩).mp hr1
        unfold pcEdge at hedge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
        refine ⟨pairs ++ [(a, b)], by simp, by simp; omega, by simp, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_append.mp hp with hp | hp
          · exact hval p hp
          · simp only [List.mem_singleton] at hp; subst hp; exact hv
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < pairs.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
            exact hstep i hlt
          · have hi_eq : i = pairs.length - 1 := by omega
            have hget_i : (pairs ++ [(a, b)])[i]'(by simp; omega) = (⟨a1, ha1⟩, ⟨b1, hb1⟩) := by
              rw [List.getElem_append_left (by omega)]
              have hl : pairs.getLast (by intro h; simp [h] at h1) = (⟨a1, ha1⟩, ⟨b1, hb1⟩) := by
                rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at h1)] at hlast
                exact Option.some.inj hlast
              simpa [List.getLast_eq_getElem, hi_eq] using hl
            have hget_s : (pairs ++ [(a, b)])[i + 1]'(by simp; omega) = (a, b) := by
              rw [List.getElem_append_right (by omega)]
              simp [hi_eq]
            rw [hget_i, hget_s]
            exact ⟨hedge.1, (isLeqEdge_iff n M ⟨a1, ha1⟩ b).mp hedge.2⟩
        · intro first hf
          rw [List.head?_append_of_ne_nil _ (by intro h; simp [h] at h1)] at hf
          exact hhead first hf
    · rintro ⟨pairs, h1, h2, hlast, hval, hstep, hhead⟩
      by_cases hle : pairs.length ≤ k + 1
      · exact Or.inl ((ih a b).mpr ⟨pairs, h1, hle, hlast, hval, hstep, hhead⟩)
      · right
        have hlen_ge2 : 2 ≤ pairs.length := by omega
        have hne : pairs ≠ [] := by intro h; simp [h] at h1
        have hlast_eq : pairs[pairs.length - 1]'(by omega) = (a, b) := by
          have := List.getLast?_eq_some_getLast hne
          rw [hlast] at this
          simpa [List.getLast_eq_getElem] using Option.some.inj this |>.symm
        let pre := pairs.take (pairs.length - 1)
        have hpre_len : pre.length = pairs.length - 1 := by simp [pre]
        have hpre_ne : pre ≠ [] := by intro h; simp [h] at hpre_len; omega
        set p1 := pre[pre.length - 1]'(by omega)
        refine ⟨hval (a, b) (List.mem_of_getLast? hlast),
          p1.1.val, p1.1.isLt, p1.2.val, p1.2.isLt, ?_, ?_⟩
        · apply (ih p1.1 p1.2).mpr
          refine ⟨pre, by omega, by omega, ?_, ?_, ?_, ?_⟩
          · rw [List.getLast?_eq_some_getLast hpre_ne, List.getLast_eq_getElem]
          · intro p hp; exact hval p (List.mem_of_mem_take hp)
          · intro i hi
            have hi' : i + 1 < pairs.length := by omega
            have h1' : pre[i] = pairs[i] := List.getElem_take
            have h2' : pre[i + 1] = pairs[i + 1] := List.getElem_take
            rw [h1', h2']; exact hstep i hi'
          · intro first hf
            have : pre.head? = pairs.head? := by
              rw [List.head?_eq_getElem?, List.head?_eq_getElem?]
              simp [pre, List.getElem?_take_of_lt (by omega : 0 < pairs.length - 1)]
            rw [this] at hf
            exact hhead first hf
        · have hp1_eq : p1 = pairs[pairs.length - 2]'(by omega) := by
            simp only [p1, pre, List.getElem_take]
            congr 1; simp only [List.length_take]; omega
          have hst := hstep (pairs.length - 2) (by omega)
          have hs_eq : pairs[pairs.length - 2 + 1]'(by omega) = (a, b) := by
            convert hlast_eq using 1; congr 1; omega
          rw [hs_eq] at hst
          unfold pcEdge
          simp only [Bool.and_eq_true, decide_eq_true_eq, isLeqEdge_iff]
          rw [hp1_eq]
          exact hst

private theorem reachToV_iff (n : ℕ) (cls : List ℕ) (M : List Bool) (v : Fin n) :
    let P := poOfLayer fun i : Fin n => cls.getD i.val 0
    ∀ (k : ℕ) (a b : Fin n),
      pairMatGet n ((reachToVStep n cls M)^[k] (reachToVInit n cls M v.val)) a.val b.val =
        true ↔
      ∃ pairs : List (Fin n × Fin n),
        1 ≤ pairs.length ∧ pairs.length ≤ k + 1 ∧
        pairs.head? = some (a, b) ∧
        (∀ p ∈ pairs, inducedRel P p.1 p.2 = .par ∧
          (matToMrn n M p.1 p.2).erase .eq = {.lt, .gt}) ∧
        (∀ i (hi : i + 1 < pairs.length),
          P.lt pairs[i].1 pairs[i + 1].1 ∧
          matToMrn n M pairs[i].1 pairs[i + 1].2 ⊆ {.lt, .eq}) ∧
        (∀ last, pairs.getLast? = some last →
          v = last.1 ∨ (P.lt last.1 v ∧ matToMrn n M last.1 v ⊆ {.lt, .eq})) := by
  intro P k
  induction k with
  | zero =>
    intro a b
    simp only [Function.iterate_zero_apply, reachToVInit]
    rw [pairMatGet_buildPairMat n _ a.isLt b.isLt]
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      isValidPCPair_iff, isLeqEdge_iff]
    constructor
    · rintro ⟨hv, hv'⟩
      refine ⟨[(a, b)], by simp, by simp, rfl,
        fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hv,
        fun i hi => by simp at hi, fun last hl => ?_⟩
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      rcases hv' with heq | ⟨hlt, hsub⟩
      · exact Or.inl (Fin.ext heq)
      · exact Or.inr ⟨hlt, hsub⟩
    · rintro ⟨pairs, hlen1, hlen2, hhead, hval, _, hlast⟩
      have hlen : pairs.length = 1 := by omega
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp hlen
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      refine ⟨hval (a, b) (by simp), ?_⟩
      rcases hlast (a, b) rfl with rfl | ⟨hlt, hsub⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hlt, hsub⟩
  | succ k ih =>
    intro a b
    rw [Function.iterate_succ_apply']
    unfold reachToVStep
    rw [pairMatGet_buildPairMat n _ a.isLt b.isLt]
    simp only [Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true, List.mem_range,
      isValidPCPair_iff]
    constructor
    · rintro (hprev | ⟨hv, ⟨a2, ha2, b2, hb2, hr2, hedge⟩⟩)
      · obtain ⟨pairs, h1, h2, hhead, hval, hstep, hlast⟩ := (ih a b).mp hprev
        exact ⟨pairs, h1, by omega, hhead, hval, hstep, hlast⟩
      · obtain ⟨pairs, h1, h2, hhead, hval, hstep, hlast⟩ := (ih ⟨a2, ha2⟩ ⟨b2, hb2⟩).mp hr2
        unfold pcEdge at hedge
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hedge
        refine ⟨(a, b) :: pairs, by simp, by simp; omega, rfl, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact hv
          · exact hval p hp
        · intro i hi
          rcases i with _ | i'
          · have hfst : pairs[0]'(by omega) = (⟨a2, ha2⟩, ⟨b2, hb2⟩) := by
              have h0 := List.head?_eq_getElem? (l := pairs)
              rw [hhead, List.getElem?_eq_getElem (by omega)] at h0
              exact (Option.some.inj h0).symm
            rw [List.getElem_cons_zero, List.getElem_cons_succ, hfst]
            exact ⟨hedge.1, (isLeqEdge_iff n M a ⟨b2, hb2⟩).mp hedge.2⟩
          · exact hstep i' (by simp at hi; omega)
        · intro last hl
          have hne : pairs ≠ [] := by intro h; simp [h] at h1
          rw [List.getLast?_cons_of_ne_nil hne] at hl
          exact hlast last hl
    · rintro ⟨pairs, h1, h2, hhead, hval, hstep, hlast⟩
      by_cases hle : pairs.length ≤ k + 1
      · exact Or.inl ((ih a b).mpr ⟨pairs, h1, hle, hhead, hval, hstep, hlast⟩)
      · right
        cases h : pairs with
        | nil => simp [h] at h1
        | cons hd tl =>
          rw [h] at hhead
          simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
          have htl_len : 1 ≤ tl.length := by simp [h] at hle; omega
          have htl_ne : tl ≠ [] := by intro ht; simp [ht] at htl_len
          cases htl : tl with
          | nil => exact absurd htl htl_ne
          | cons hd2 tl2 =>
            refine ⟨hval (a, b) (by simp [h]), hd2.1.val, hd2.1.isLt, hd2.2.val, hd2.2.isLt,
              ?_, ?_⟩
            · apply (ih hd2.1 hd2.2).mpr
              refine ⟨hd2 :: tl2, by simp, by
                rw [h, htl] at h2; simp only [List.length_cons] at h2 ⊢; omega, rfl,
                fun p hp => hval p (by simp [h, htl, hp]),
                fun i hi => by
                  have := hstep (i + 1) (by
                    rw [h, htl]; simp only [List.length_cons] at hi ⊢; omega)
                  simpa only [h, htl, List.getElem_cons_succ] using this,
                fun last hl => ?_⟩
              rw [h, htl, List.getLast?_cons_of_ne_nil (by simp)] at hlast
              exact hlast last hl
            · have hst := hstep 0 (by simp [h, htl])
              simp only [h, htl, List.getElem_cons_zero, List.getElem_cons_succ] at hst
              unfold pcEdge
              simp only [Bool.and_eq_true, decide_eq_true_eq, isLeqEdge_iff]
              exact hst

private theorem list_strict_len_le {n : ℕ} {P : PartialOrder (Fin n)}
    (pairs : List (Fin n × Fin n))
    (hstep : ∀ i (hi : i + 1 < pairs.length), P.lt pairs[i].1 pairs[i + 1].1) :
    pairs.length ≤ n := by
  have hlt : ∀ d i j (hi : i < pairs.length) (hj : j < pairs.length),
      j = i + d → 0 < d → P.lt pairs[i].1 pairs[j].1 := by
    intro d
    induction d with
    | zero => intro _ _ _ _ _ h; omega
    | succ d ih =>
      intro i j hi hj hjd _
      rcases d with _ | d'
      · subst hjd; exact hstep i hj
      · have hmid : i + d' + 1 < pairs.length := by omega
        have hs := hstep (i + d' + 1) (by omega)
        have hj_eq : j = i + d' + 1 + 1 := by omega
        subst hj_eq
        exact lt_trans (ih i (i + d' + 1) hi hmid (by omega) (by omega)) hs
  have hnodup : (pairs.map Prod.fst).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    simp only [List.getElem_map] at hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · have := hlt (j.val - i.val) i.val j.val (by simpa using i.isLt) (by simpa using j.isLt)
        (by omega) (by omega)
      rw [hij] at this; exact lt_irrefl _ this
    · have := hlt (i.val - j.val) j.val i.val (by simpa using j.isLt) (by simpa using i.isLt)
        (by omega) (by omega)
      rw [hij] at this; exact lt_irrefl _ this
  have hcard := List.Nodup.length_le_card hnodup
  simpa [Fintype.card_fin] using hcard

/-- Exact equivalence between `pathChainPairMat` and `IsPathChainPair`. -/
public theorem pathChainPairMat_iff (n : ℕ) (cls : List ℕ) (M : List Bool)
    (hM : composePO (poOfLayer fun i : Fin n => cls.getD i.val 0) (matToMrn n M) = matToMrn n M)
    (a b : Fin n) :
    pathChainPairMat n cls M a.val b.val = true ↔
      IsPathChainPair (poOfLayer fun i : Fin n => cls.getD i.val 0) (matToMrn n M) a b := by
  set P : PartialOrder (Fin n) := poOfLayer fun i : Fin n => cls.getD i.val 0
  unfold pathChainPairMat
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨u, hu, v, hv, ⟨⟨⟨⟨hlt_uv, h0⟩, h1⟩, h2⟩, hru⟩, hrv⟩
    let uf : Fin n := ⟨u, hu⟩; let vf : Fin n := ⟨v, hv⟩
    obtain ⟨p1, hp1_1, _, hp1_last, hp1_val, hp1_step, hp1_head⟩ :=
      (reachFromU_iff n cls M uf n a b).mp hru
    obtain ⟨p2, hp2_1, _, hp2_head, hp2_val, hp2_step, hp2_last⟩ :=
      (reachToV_iff n cls M vf n a b).mp hrv
    have hp1_ne : p1 ≠ [] := by intro h; simp [h] at hp1_1
    have hp2_ne : p2 ≠ [] := by intro h; simp [h] at hp2_1
    cases hp2_eq : p2 with
    | nil => exact absurd hp2_eq hp2_ne
    | cons hd2 tl2 =>
      rw [hp2_eq] at hp2_head
      simp only [List.head?_cons, Option.some.injEq] at hp2_head; subst hp2_head
      refine ⟨uf, vf, p1 ++ tl2, hlt_uv,
        by
          rw [hM]
          exact (erase_eq_par_iff n M uf vf).mp ⟨by simpa using h0, by simpa using h1, h2⟩,
        List.mem_append_left _ (List.mem_of_getLast? hp1_last), ?_, ?_, ?_, ?_⟩
      · intro p hp; rw [hM]
        rcases List.mem_append.mp hp with hp | hp
        · exact hp1_val p hp
        · exact hp2_val p (by simp [hp2_eq, hp])
      · intro i hi; rw [hM]
        simp only [List.length_append] at hi
        by_cases hlt1 : i + 1 < p1.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt1]
          exact hp1_step i hlt1
        · by_cases hi_eq : i + 1 = p1.length
          · have hget_i : (p1 ++ tl2)[i]'(by simp; omega) = (a, b) := by
              rw [List.getElem_append_left (by omega)]
              have := List.getLast?_eq_some_getLast hp1_ne
              rw [hp1_last] at this
              have hgl := Option.some.inj this
              rw [List.getLast_eq_getElem] at hgl
              convert hgl.symm using 1; congr 1; omega
            have hget_s : (p1 ++ tl2)[i + 1]'(by simp; omega) =
                tl2[0]'(by omega) := by
              rw [List.getElem_append_right (by omega)]
              congr 1; omega
            rw [hget_i, hget_s]
            have hst := hp2_step 0 (by simp [hp2_eq]; omega)
            simpa [hp2_eq] using hst
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hst := hp2_step (i - p1.length + 1) (by simp [hp2_eq]; omega)
            simp only [hp2_eq, List.getElem_cons_succ] at hst
            have hidx : i + 1 - p1.length = i - p1.length + 1 := by omega
            simpa only [hidx] using hst
      · intro first hf; rw [hM]
        rw [List.head?_append_of_ne_nil _ hp1_ne] at hf
        exact hp1_head first hf
      · intro last hl; rw [hM]
        by_cases htl : tl2 = []
        · subst htl; simp only [List.append_nil] at hl
          rw [hp2_eq] at hp2_last
          rw [hl] at hp1_last
          exact hp2_last last (by simpa using hp1_last.symm)
        · rw [List.getLast?_append_of_ne_nil _ htl] at hl
          rw [hp2_eq, List.getLast?_cons_of_ne_nil htl] at hp2_last
          exact hp2_last last hl
  · rintro ⟨u, v, pairs, hlt_uv, her_uv, hab_mem, hval, hstep, hhead, hlast⟩
    rw [hM] at her_uv hval hstep hhead hlast
    obtain ⟨idx, hidx, hget_idx⟩ := List.mem_iff_getElem.mp hab_mem
    have hlen_le : pairs.length ≤ n := list_strict_len_le pairs (fun i hi => (hstep i hi).1)
    obtain ⟨h0, h1, h2⟩ := (erase_eq_par_iff n M u v).mpr her_uv
    refine ⟨u.val, u.isLt, v.val, v.isLt,
      ⟨⟨⟨⟨hlt_uv, by simp [h0]⟩, by simp [h1]⟩, h2⟩, ?_⟩, ?_⟩
    · apply (reachFromU_iff n cls M u n a b).mpr
      let pre := pairs.take (idx + 1)
      have hpre_len : pre.length = idx + 1 := by simp [pre]; omega
      have hpre_ne : pre ≠ [] := by intro h; simp [h] at hpre_len
      refine ⟨pre, by omega, by omega, ?_,
        fun p hp => hval p (List.mem_of_mem_take hp), ?_, ?_⟩
      · rw [List.getLast?_eq_some_getLast hpre_ne, List.getLast_eq_getElem]
        simp only [pre, List.getElem_take, hpre_len, Nat.add_sub_cancel, hget_idx]
      · intro i hi
        have h1' : pre[i] = pairs[i] := List.getElem_take
        have h2' : pre[i + 1] = pairs[i + 1] := List.getElem_take
        rw [h1', h2']; exact hstep i (by omega)
      · intro first hf
        have : pre.head? = pairs.head? := by
          cases h : pairs with
          | nil => simp [h] at hidx
          | cons hd tl => simp [pre, h]
        rw [this] at hf
        exact hhead first hf
    · apply (reachToV_iff n cls M v n a b).mpr
      let suf := pairs.drop idx
      have hsuf_len : suf.length = pairs.length - idx := by simp [suf]
      have hsuf_ne : suf ≠ [] := by intro h; simp [h] at hsuf_len; omega
      refine ⟨suf, by omega, by omega, ?_,
        fun p hp => hval p (List.mem_of_mem_drop hp), ?_, ?_⟩
      · cases h : suf with
        | nil => exact absurd h hsuf_ne
        | cons hd tl =>
          have : suf[0]'(by omega) = (a, b) := by simp [suf, hget_idx]
          simpa [h] using this
      · intro i hi
        have h1' : suf[i] = pairs[idx + i] := List.getElem_drop
        have h2' : suf[i + 1] = pairs[idx + (i + 1)] := List.getElem_drop
        rw [h1', h2']
        have hst := hstep (idx + i) (by omega)
        have hidx_eq : idx + (i + 1) = idx + i + 1 := by omega
        simpa only [hidx_eq] using hst
      · intro last hl
        have : suf.getLast? = pairs.getLast? := by
          rw [List.getLast?_eq_some_getLast hsuf_ne,
            List.getLast?_eq_some_getLast (by intro h; simp [h] at hidx)]
          congr 1
          simp only [List.getLast_eq_getElem, suf, List.getElem_drop, hsuf_len]
          congr 1; omega
        rw [this] at hl
        exact hlast last hl

/-- `reachFromU` is computable in polynomial time. -/
private theorem computableInPolyTime_reachFromU :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List Bool) × ℕ => reachFromU p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary) encBits := by
  unfold reachFromU
  let encIn := encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary
  have hidIn : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × List Bool) × ℕ => p) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p => p.1.1.1) encIn encUnary := hidIn.fst'.fst'.fst'
  have hcls : ComputableInPolyTime (fun p => p.1.1.2) encIn (encList encUnary) :=
    hidIn.fst'.fst'.snd'
  have hM : ComputableInPolyTime (fun p => p.1.2) encIn encBits := hidIn.fst'.snd'
  have hu : ComputableInPolyTime (fun p => p.2) encIn encUnary := hidIn.snd'
  have hvalid : ∀ {γ : Type} {e : γ ↪ List Bool} {fn fa fb : γ → ℕ} {fc : γ → List ℕ}
      {fM : γ → List Bool},
      ComputableInPolyTime fn e encUnary → ComputableInPolyTime fc e (encList encUnary) →
      ComputableInPolyTime fM e encBits → ComputableInPolyTime fa e encUnary →
      ComputableInPolyTime fb e encUnary →
      ComputableInPolyTime (fun x => isValidPCPair (fn x) (fc x) (fM x) (fa x) (fb x)) e encBool :=
    fun hfn hfc hfM hfa hfb => by
      unfold isValidPCPair
      have c1 := ComputableInPolyTime.bool_not.comp (hfa.beq hfb)
      have c2 := (ComputableInPolyTime.listGetDWithInput hfc hfa 0).beq
        (ComputableInPolyTime.listGetDWithInput hfc hfb 0)
      have c3 := computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 0)
      have c4 := computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 1)
      have c5 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 2))
      have b_and := ComputableInPolyTime.bool_and
      exact b_and.comp
        ((b_and.comp ((b_and.comp ((b_and.comp (c1.prod c2)).prod c3)).prod c4)).prod c5)
  have hleq : ∀ {γ : Type} {e : γ ↪ List Bool} {fn fx fy : γ → ℕ} {fM : γ → List Bool},
      ComputableInPolyTime fn e encUnary → ComputableInPolyTime fM e encBits →
      ComputableInPolyTime fx e encUnary → ComputableInPolyTime fy e encUnary →
      ComputableInPolyTime (fun x => isLeqEdge (fn x) (fM x) (fx x) (fy x)) e encBool :=
    fun hfn hfM hfx hfy => by
      unfold isLeqEdge
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_matGet hfn hfM hfx hfy (ComputableInPolyTime.const 1))).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_matGet hfn hfM hfx hfy (ComputableInPolyTime.const 2))))
  have hinit : ComputableInPolyTime
      (fun p => reachFromUInit p.1.1.1 p.1.1.2 p.1.2 p.2) encIn encBits := by
    unfold reachFromUInit
    refine computableInPolyTime_buildPairMat hn ?_
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hidQ : ComputableInPolyTime (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q)
        encQ encQ := ComputableInPolyTime.of_eq fun _ => rfl
    have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1) encQ encUnary :=
      hidQ.fst'.fst'.fst'.fst'.fst'
    have qcls : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ (encList encUnary) :=
      hidQ.fst'.fst'.fst'.fst'.snd'
    have qM : ComputableInPolyTime (fun q => q.1.1.1.2) encQ encBits := hidQ.fst'.fst'.fst'.snd'
    have qu : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary := hidQ.fst'.fst'.snd'
    have qa : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
    have qb : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
    have hv := hvalid qn qcls qM qa qb
    have hlt := ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.listGetDWithInput qcls qu 0)
      (ComputableInPolyTime.listGetDWithInput qcls qb 0)
    have hle := hleq qn qM qu qb
    exact ComputableInPolyTime.bool_and.comp
      (hv.prod (ComputableInPolyTime.bool_or.comp
        ((qu.beq qb).prod (ComputableInPolyTime.bool_and.comp (hlt.prod hle)))))
  have hstep : ComputableInPolyTime
      (fun s : (((ℕ × List ℕ) × List Bool) × ℕ) × List Bool =>
        reachFromUStep s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2)
      (encPair encIn encBits) encBits := by
    unfold reachFromUStep
    refine computableInPolyTime_buildPairMat (hn.comp (by fun_prop)) ?_
    let encQ := encPair (encPair (encPair encIn encBits) encUnary) encUnary
    have hidQ : ComputableInPolyTime
        (fun q : ((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) => q) encQ encQ :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) encQ encUnary :=
      hidQ.fst'.fst'.fst'.fst'.fst'.fst'
    have qcls : ComputableInPolyTime (fun q => q.1.1.1.1.1.2) encQ (encList encUnary) :=
      hidQ.fst'.fst'.fst'.fst'.fst'.snd'
    have qM : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ encBits :=
      hidQ.fst'.fst'.fst'.fst'.snd'
    have qR : ComputableInPolyTime (fun q => q.1.1.2) encQ encBits := hidQ.fst'.fst'.snd'
    have qa2 : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
    have qb2 : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
    have hcur := computableInPolyTime_pairMatGet qn qR qa2 qb2
    have hv := hvalid qn qcls qM qa2 qb2
    have hany : ComputableInPolyTime
        (fun q : ((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) =>
          (List.range q.1.1.1.1.1.1).any fun a1 =>
            (List.range q.1.1.1.1.1.1).any fun b1 =>
              pairMatGet q.1.1.1.1.1.1 q.1.1.2 a1 b1 &&
              pcEdge q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 a1 b1 q.1.2 q.2) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' qn) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.unary_range' (qn.comp (by fun_prop))) ?_
      let encT := encPair (encPair encQ encUnary) encUnary
      have hidT : ComputableInPolyTime
          (fun t : ((((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) => t)
          encT encT := ComputableInPolyTime.of_eq fun _ => rfl
      have tn : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.1) encT encUnary :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
      have tcls : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.2) encT (encList encUnary) :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have tM : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.2) encT encBits :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have tR : ComputableInPolyTime (fun t => t.1.1.1.1.2) encT encBits :=
        hidT.fst'.fst'.fst'.fst'.snd'
      have ta2 : ComputableInPolyTime (fun t => t.1.1.1.2) encT encUnary :=
        hidT.fst'.fst'.fst'.snd'
      have tb2 : ComputableInPolyTime (fun t => t.1.1.2) encT encUnary := hidT.fst'.fst'.snd'
      have ta1 : ComputableInPolyTime (fun t => t.1.2) encT encUnary := hidT.fst'.snd'
      have tb1 : ComputableInPolyTime (fun t => t.2) encT encUnary := hidT.snd'
      have hr1 := computableInPolyTime_pairMatGet tn tR ta1 tb1
      have hlt := ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.listGetDWithInput tcls ta1 0)
        (ComputableInPolyTime.listGetDWithInput tcls ta2 0)
      have hle := hleq tn tM ta1 tb2
      exact ComputableInPolyTime.bool_and.comp
        (hr1.prod (ComputableInPolyTime.bool_and.comp (hlt.prod hle)))
    exact ComputableInPolyTime.bool_or.comp
      (hcur.prod (ComputableInPolyTime.bool_and.comp (hv.prod hany)))
  have hgrowth : ComputableInPolyTime (fun p => p.1.1.1 * p.1.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' hn hn
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hn hinit hstep
    (growth := fun p => p.1.1.1 * p.1.1.1) ⟨hgrowth.polyBounded, fun p _ => by
      simp only [encBits_apply, buildPairMat_length, reachFromUStep]; omega⟩

/-- `reachToV` is computable in polynomial time. -/
private theorem computableInPolyTime_reachToV :
    ComputableInPolyTime
      (fun p : ((ℕ × List ℕ) × List Bool) × ℕ => reachToV p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary) encBits := by
  unfold reachToV
  let encIn := encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary
  have hidIn : ComputableInPolyTime (fun p : ((ℕ × List ℕ) × List Bool) × ℕ => p) encIn encIn :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hn : ComputableInPolyTime (fun p => p.1.1.1) encIn encUnary := hidIn.fst'.fst'.fst'
  have hcls : ComputableInPolyTime (fun p => p.1.1.2) encIn (encList encUnary) :=
    hidIn.fst'.fst'.snd'
  have hM : ComputableInPolyTime (fun p => p.1.2) encIn encBits := hidIn.fst'.snd'
  have hv_in : ComputableInPolyTime (fun p => p.2) encIn encUnary := hidIn.snd'
  have hvalid : ∀ {γ : Type} {e : γ ↪ List Bool} {fn fa fb : γ → ℕ} {fc : γ → List ℕ}
      {fM : γ → List Bool},
      ComputableInPolyTime fn e encUnary → ComputableInPolyTime fc e (encList encUnary) →
      ComputableInPolyTime fM e encBits → ComputableInPolyTime fa e encUnary →
      ComputableInPolyTime fb e encUnary →
      ComputableInPolyTime (fun x => isValidPCPair (fn x) (fc x) (fM x) (fa x) (fb x)) e encBool :=
    fun hfn hfc hfM hfa hfb => by
      unfold isValidPCPair
      have c1 := ComputableInPolyTime.bool_not.comp (hfa.beq hfb)
      have c2 := (ComputableInPolyTime.listGetDWithInput hfc hfa 0).beq
        (ComputableInPolyTime.listGetDWithInput hfc hfb 0)
      have c3 := computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 0)
      have c4 := computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 1)
      have c5 := ComputableInPolyTime.bool_not.comp
        (computableInPolyTime_matGet hfn hfM hfa hfb (ComputableInPolyTime.const 2))
      have b_and := ComputableInPolyTime.bool_and
      exact b_and.comp
        ((b_and.comp ((b_and.comp ((b_and.comp (c1.prod c2)).prod c3)).prod c4)).prod c5)
  have hleq : ∀ {γ : Type} {e : γ ↪ List Bool} {fn fx fy : γ → ℕ} {fM : γ → List Bool},
      ComputableInPolyTime fn e encUnary → ComputableInPolyTime fM e encBits →
      ComputableInPolyTime fx e encUnary → ComputableInPolyTime fy e encUnary →
      ComputableInPolyTime (fun x => isLeqEdge (fn x) (fM x) (fx x) (fy x)) e encBool :=
    fun hfn hfM hfx hfy => by
      unfold isLeqEdge
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_matGet hfn hfM hfx hfy (ComputableInPolyTime.const 1))).prod
          (ComputableInPolyTime.bool_not.comp
            (computableInPolyTime_matGet hfn hfM hfx hfy (ComputableInPolyTime.const 2))))
  have hinit : ComputableInPolyTime
      (fun p => reachToVInit p.1.1.1 p.1.1.2 p.1.2 p.2) encIn encBits := by
    unfold reachToVInit
    refine computableInPolyTime_buildPairMat hn ?_
    let encQ := encPair (encPair encIn encUnary) encUnary
    have hidQ : ComputableInPolyTime (fun q : ((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ => q)
        encQ encQ := ComputableInPolyTime.of_eq fun _ => rfl
    have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1) encQ encUnary :=
      hidQ.fst'.fst'.fst'.fst'.fst'
    have qcls : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ (encList encUnary) :=
      hidQ.fst'.fst'.fst'.fst'.snd'
    have qM : ComputableInPolyTime (fun q => q.1.1.1.2) encQ encBits := hidQ.fst'.fst'.fst'.snd'
    have qv : ComputableInPolyTime (fun q => q.1.1.2) encQ encUnary := hidQ.fst'.fst'.snd'
    have qa : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
    have qb : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
    have hv := hvalid qn qcls qM qa qb
    have hlt := ComputableInPolyTime.unary_lt'
      (ComputableInPolyTime.listGetDWithInput qcls qa 0)
      (ComputableInPolyTime.listGetDWithInput qcls qv 0)
    have hle := hleq qn qM qa qv
    exact ComputableInPolyTime.bool_and.comp
      (hv.prod (ComputableInPolyTime.bool_or.comp
        ((qv.beq qa).prod (ComputableInPolyTime.bool_and.comp (hlt.prod hle)))))
  have hstep : ComputableInPolyTime
      (fun s : (((ℕ × List ℕ) × List Bool) × ℕ) × List Bool =>
        reachToVStep s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2)
      (encPair encIn encBits) encBits := by
    unfold reachToVStep
    refine computableInPolyTime_buildPairMat (hn.comp (by fun_prop)) ?_
    let encQ := encPair (encPair (encPair encIn encBits) encUnary) encUnary
    have hidQ : ComputableInPolyTime
        (fun q : ((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) => q) encQ encQ :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have qn : ComputableInPolyTime (fun q => q.1.1.1.1.1.1) encQ encUnary :=
      hidQ.fst'.fst'.fst'.fst'.fst'.fst'
    have qcls : ComputableInPolyTime (fun q => q.1.1.1.1.1.2) encQ (encList encUnary) :=
      hidQ.fst'.fst'.fst'.fst'.fst'.snd'
    have qM : ComputableInPolyTime (fun q => q.1.1.1.1.2) encQ encBits :=
      hidQ.fst'.fst'.fst'.fst'.snd'
    have qT : ComputableInPolyTime (fun q => q.1.1.2) encQ encBits := hidQ.fst'.fst'.snd'
    have qa1 : ComputableInPolyTime (fun q => q.1.2) encQ encUnary := hidQ.fst'.snd'
    have qb1 : ComputableInPolyTime (fun q => q.2) encQ encUnary := hidQ.snd'
    have hcur := computableInPolyTime_pairMatGet qn qT qa1 qb1
    have hv := hvalid qn qcls qM qa1 qb1
    have hany : ComputableInPolyTime
        (fun q : ((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) =>
          (List.range q.1.1.1.1.1.1).any fun a2 =>
            (List.range q.1.1.1.1.1.1).any fun b2 =>
              pairMatGet q.1.1.1.1.1.1 q.1.1.2 a2 b2 &&
              pcEdge q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.2 q.2 a2 b2) encQ encBool := by
      refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' qn) ?_
      refine ComputableInPolyTime.anyWithInput
        (ComputableInPolyTime.unary_range' (qn.comp (by fun_prop))) ?_
      let encT := encPair (encPair encQ encUnary) encUnary
      have hidT : ComputableInPolyTime
          (fun t : ((((((((ℕ × List ℕ) × List Bool) × ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ) => t)
          encT encT := ComputableInPolyTime.of_eq fun _ => rfl
      have tn : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.1) encT encUnary :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.fst'
      have tcls : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.1.2) encT (encList encUnary) :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have tM : ComputableInPolyTime (fun t => t.1.1.1.1.1.1.2) encT encBits :=
        hidT.fst'.fst'.fst'.fst'.fst'.fst'.snd'
      have tT : ComputableInPolyTime (fun t => t.1.1.1.1.2) encT encBits :=
        hidT.fst'.fst'.fst'.fst'.snd'
      have ta1 : ComputableInPolyTime (fun t => t.1.1.1.2) encT encUnary :=
        hidT.fst'.fst'.fst'.snd'
      have tb1 : ComputableInPolyTime (fun t => t.1.1.2) encT encUnary := hidT.fst'.fst'.snd'
      have ta2 : ComputableInPolyTime (fun t => t.1.2) encT encUnary := hidT.fst'.snd'
      have tb2 : ComputableInPolyTime (fun t => t.2) encT encUnary := hidT.snd'
      have hr2 := computableInPolyTime_pairMatGet tn tT ta2 tb2
      have hlt := ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.listGetDWithInput tcls ta1 0)
        (ComputableInPolyTime.listGetDWithInput tcls ta2 0)
      have hle := hleq tn tM ta1 tb2
      exact ComputableInPolyTime.bool_and.comp
        (hr2.prod (ComputableInPolyTime.bool_and.comp (hlt.prod hle)))
    exact ComputableInPolyTime.bool_or.comp
      (hcur.prod (ComputableInPolyTime.bool_and.comp (hv.prod hany)))
  have hgrowth : ComputableInPolyTime (fun p => p.1.1.1 * p.1.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_mul' hn hn
  refine ComputableInPolyTime.iterateWithInput_of_bounded_growth hn hinit hstep
    (growth := fun p => p.1.1.1 * p.1.1.1) ⟨hgrowth.polyBounded, fun p _ => by
      simp only [encBits_apply, buildPairMat_length, reachToVStep]; omega⟩

/-- `pathChainPairMat` is computable in polynomial time. -/
public theorem computableInPolyTime_pathChainPairMat :
    ComputableInPolyTime
      (fun p : (((ℕ × List ℕ) × List Bool) × ℕ) × ℕ =>
        pathChainPairMat p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary) encUnary)
      encBool := by
  unfold pathChainPairMat
  let encP := encPair (encPair (encPair (encPair encUnary (encList encUnary)) encBits) encUnary)
    encUnary
  have hn : ComputableInPolyTime (fun p => p.1.1.1.1) encP encUnary := by fun_prop
  refine ComputableInPolyTime.anyWithInput (ComputableInPolyTime.unary_range' hn) ?_
  refine ComputableInPolyTime.anyWithInput
    (ComputableInPolyTime.unary_range' (hn.comp (by fun_prop))) ?_
  let encT := encPair (encPair encP encUnary) encUnary
  have hidT : ComputableInPolyTime
      (fun t : (((((ℕ × List ℕ) × List Bool) × ℕ) × ℕ) × ℕ) × ℕ => t) encT encT :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have tn : ComputableInPolyTime (fun t => t.1.1.1.1.1.1) encT encUnary :=
    hidT.fst'.fst'.fst'.fst'.fst'.fst'
  have tcls : ComputableInPolyTime (fun t => t.1.1.1.1.1.2) encT (encList encUnary) :=
    hidT.fst'.fst'.fst'.fst'.fst'.snd'
  have tM : ComputableInPolyTime (fun t => t.1.1.1.1.2) encT encBits :=
    hidT.fst'.fst'.fst'.fst'.snd'
  have ta : ComputableInPolyTime (fun t => t.1.1.1.2) encT encUnary := hidT.fst'.fst'.fst'.snd'
  have tb : ComputableInPolyTime (fun t => t.1.1.2) encT encUnary := hidT.fst'.fst'.snd'
  have tu : ComputableInPolyTime (fun t => t.1.2) encT encUnary := hidT.fst'.snd'
  have tv : ComputableInPolyTime (fun t => t.2) encT encUnary := hidT.snd'
  have hlt := ComputableInPolyTime.unary_lt'
    (ComputableInPolyTime.listGetDWithInput tcls tu 0)
    (ComputableInPolyTime.listGetDWithInput tcls tv 0)
  have hm0 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_matGet tn tM tu tv (ComputableInPolyTime.const 0))
  have hm1 := ComputableInPolyTime.bool_not.comp
    (computableInPolyTime_matGet tn tM tu tv (ComputableInPolyTime.const 1))
  have hm2 := computableInPolyTime_matGet tn tM tu tv (ComputableInPolyTime.const 2)
  have hru := computableInPolyTime_pairMatGet tn
    (computableInPolyTime_reachFromU.comp (((tn.prod tcls).prod tM).prod tu)) ta tb
  have hrv := computableInPolyTime_pairMatGet tn
    (computableInPolyTime_reachToV.comp (((tn.prod tcls).prod tM).prod tv)) ta tb
  have b_and := ComputableInPolyTime.bool_and
  exact b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp ((b_and.comp
    (hlt.prod hm0)).prod hm1)).prod hm2)).prod hru)).prod hrv)


end Papers.arxiv_2305_15917
