module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilan Doron-Arad, Ariel Kulik, Hadas
   Shachnai, "Lower Bounds for Matroid Optimization Problems with a Linear Constraint",
   arXiv:2307.07773, https://arxiv.org/abs/2307.07773. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import Papers.arxiv_2307_07773.PiMatroid
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Logics.Propositional.CNF.Compact
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import Mathlib.Combinatorics.Matroid.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Matroid Decoders, SAT-Matroids, and Structured Decoded EMB

This module formalizes the standard computational model definitions and SAT-matroid decoder from
Section 4 of *Lower Bounds for Matroid Optimization Problems with a Linear Constraint*
(`arXiv:2307.07773`):

- `encFinset`, `assocLookup`, and `MatroidDecoder` (`def:encode`): polynomial-time matroid decoders
  on multi-tape Turing machines (`Turing.MultiTapeTM.ComputableInPolyTime`), together with
  `MatroidDecoder.indep_time_poly_in_code` confirming that membership for `S ⊆ E_{f(I)}` runs in
  time `|I|^{O(1)}`.
- `SATInstance`, `SATInstance.solutions`, `SATInstance.ofCNF`, and `satMatroid` (`def:SATmatroid`):
  CNF instances on `[n(A)]` and the SAT-matroid `M_{n(A),k,α}(𝒮(A))`.
- `fSAT` (`def:SATencoder`), `length_encSATCode_le` (`lem:encodable`), and `fSATRank`: the
  SAT-decoder, its polynomial encoding-size bound, and its polynomial-time rank formula.
- `DecodedEMBInstance`, `IsStructuredEMB` (`def:problemE`), `mkStructuredEMB`, and `obs_YesNoD`
  (`obs:YesNoD`): `f`-decoded EMB instances and structured `f_SAT`-decoded instances.
-/

public section

namespace Papers.arxiv_2307_07773

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Bitstring encoding of finite sets and association lists -/

/-- Canonical bitstring encoding of a finite set `S ⊆ ℕ` as its ascending binary list. -/
def encFinset : Finset ℕ ↪ List Bool where
  toFun S := encList encNat (S.sort (· ≤ ·))
  inj' S T h := by
    have hlist : S.sort (· ≤ ·) = T.sort (· ≤ ·) := (encList encNat).injective h
    ext x
    rw [← Finset.mem_sort (r := (· ≤ ·)), hlist, Finset.mem_sort (r := (· ≤ ·))]

theorem encFinset_apply (S : Finset ℕ) :
    encFinset S = encList encNat (S.sort (· ≤ ·)) := by
  rfl

private theorem finset_sum_eq_sort_map_sum (S : Finset ℕ) (f : ℕ → ℕ) :
    ∑ e ∈ S, f e = ((S.sort (· ≤ ·)).map f).sum := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.sort_eq S (· ≤ ·)]
  rfl

theorem setSum_eq_sort_sum (S : Finset ℕ) : setSum S = (S.sort (· ≤ ·)).sum := by
  rw [setSum_eq, finset_sum_eq_sort_map_sum S (fun x => x), List.map_id']

theorem groundSet_sort_eq (n : ℕ) :
    (groundSet n).sort (· ≤ ·) = (List.range n).map (· + 1) := by
  have hsorted : ((List.range n).map (· + 1)).Pairwise (· ≤ ·) := by
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun {a b} h => by omega)
  have hnodup : ((List.range n).map (· + 1)).Nodup := by
    rw [List.nodup_map_iff (fun _ _ h => by omega)]
    exact List.nodup_range
  have hmem : ∀ x, x ∈ (groundSet n).sort (· ≤ ·) ↔ x ∈ (List.range n).map (· + 1) := by
    intro x
    simp only [Finset.mem_sort, mem_groundSet, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x - 1, by omega, by omega⟩
    · rintro ⟨j, hj, rfl⟩
      omega
  exact ((List.perm_ext_iff_of_nodup (Finset.sort_nodup _ (· ≤ ·)) hnodup).mpr hmem).eq_of_pairwise
    (fun _ _ _ _ h1 h2 => Nat.le_antisymm h1 h2) (Finset.pairwise_sort _ _) hsorted

theorem length_encFinset_eq_sum (S : Finset ℕ) :
    (encFinset S).length = ∑ e ∈ S, (2 * (encNat e).length + 1) := by
  rw [encFinset_apply, length_encList, finset_sum_eq_sort_map_sum]

theorem length_encFinset_mono {S T : Finset ℕ} (hST : S ⊆ T) :
    (encFinset S).length ≤ (encFinset T).length := by
  rw [length_encFinset_eq_sum, length_encFinset_eq_sum]
  exact Finset.sum_le_sum_of_subset hST

theorem computableInPolyTime_finset_sort :
    ComputableInPolyTime (fun S : Finset ℕ => S.sort (· ≤ ·)) encFinset (encList encNat) :=
  ComputableInPolyTime.of_eq fun _ => rfl

theorem computableInPolyTime_finset_card :
    ComputableInPolyTime (fun S : Finset ℕ => S.card) encFinset encUnary := by
  have h := (ComputableInPolyTime.length_list encNat).comp computableInPolyTime_finset_sort
  simpa [Function.comp_def, Finset.length_sort] using h

theorem computableInPolyTime_finset_setSum :
    ComputableInPolyTime setSum encFinset encNat := by
  have h := ComputableInPolyTime.binary_sum.comp computableInPolyTime_finset_sort
  have hfun : (List.sum ∘ fun S : Finset ℕ => S.sort (· ≤ ·)) = setSum := by
    funext S
    exact (setSum_eq_sort_sum S).symm
  rwa [hfun] at h

theorem computableInPolyTime_finset_mem :
    ComputableInPolyTime (fun p : Finset ℕ × ℕ => decide (p.2 ∈ p.1))
      (encPair encFinset encNat) encBool := by
  have hlist : ComputableInPolyTime (fun p : Finset ℕ × ℕ => p.1.sort (· ≤ ·))
      (encPair encFinset encNat) (encList encNat) :=
    computableInPolyTime_finset_sort.comp (ComputableInPolyTime.fst encFinset encNat)
  have hval : ComputableInPolyTime (fun p : Finset ℕ × ℕ => p.2)
      (encPair encFinset encNat) encNat :=
    ComputableInPolyTime.snd encFinset encNat
  have h := ComputableInPolyTime.decide_mem hlist hval
  have hfun : (fun p : Finset ℕ × ℕ => decide (p.2 ∈ p.1.sort (· ≤ ·))) =
      (fun p : Finset ℕ × ℕ => decide (p.2 ∈ p.1)) := by
    funext p
    simp [Finset.mem_sort]
  rwa [hfun] at h

theorem computableInPolyTime_finset_subset :
    ComputableInPolyTime (fun p : Finset ℕ × Finset ℕ => decide (p.1 ⊆ p.2))
      (encPair encFinset encFinset) encBool := by
  have hpar : ComputableInPolyTime (fun p : Finset ℕ × Finset ℕ => p.2)
      (encPair encFinset encFinset) encFinset :=
    ComputableInPolyTime.snd encFinset encFinset
  have hlist : ComputableInPolyTime (fun p : Finset ℕ × Finset ℕ => p.1.sort (· ≤ ·))
      (encPair encFinset encFinset) (encList encNat) :=
    computableInPolyTime_finset_sort.comp (ComputableInPolyTime.fst encFinset encFinset)
  have h := ComputableInPolyTime.allWith computableInPolyTime_finset_mem hpar hlist
  have hfun :
      (fun p : Finset ℕ × Finset ℕ => (p.1.sort (· ≤ ·)).all fun x => decide (x ∈ p.2)) =
      (fun p : Finset ℕ × Finset ℕ => decide (p.1 ⊆ p.2)) := by
    funext ⟨S, T⟩
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Finset.mem_sort, decide_eq_true_eq]
    rfl
  rwa [hfun] at h

theorem computableInPolyTime_groundSet_list :
    ComputableInPolyTime (fun n : ℕ => (List.range n).map (· + 1)) encUnary (encList encNat) := by
  have hrange : ComputableInPolyTime List.range encUnary (encList encUnary) :=
    ComputableInPolyTime.unary_range' ComputableInPolyTime.id'
  have hmap := ComputableInPolyTime.mapWith
    (encP := encBool) (encA := encUnary) (encB := encNat)
    (f := fun p : Bool × ℕ => p.2 + 1)
    (ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.snd encBool encUnary)
        (ComputableInPolyTime.const 1)))
    (ComputableInPolyTime.const false) hrange
  simpa using hmap

theorem computableInPolyTime_groundSet :
    ComputableInPolyTime groundSet encUnary encFinset := by
  refine ComputableInPolyTime.of_enc_eq computableInPolyTime_groundSet_list fun n => ?_
  rw [encFinset_apply, groundSet_sort_eq]

/-- Association-list lookup returning `0` when key `e` is absent. -/
def assocLookup (l : List (ℕ × ℕ)) (e : ℕ) : ℕ :=
  ((l.find? fun kv => kv.1 == e).map Prod.snd).getD 0

theorem assocLookup_map {l : List ℕ} {g : ℕ → ℕ} {e : ℕ} (he : e ∈ l) :
    assocLookup (l.map fun x => (x, g x)) e = g e := by
  induction l with
  | nil => simp at he
  | cons a t ih =>
    simp only [List.map_cons, assocLookup, List.find?_cons]
    by_cases h : a = e
    · subst h
      simp
    · have hbeq : (a == e) = false := beq_false_of_ne h
      rw [hbeq]
      have het : e ∈ t := (List.mem_cons.mp he).resolve_left (Ne.symm h)
      exact ih het

theorem computableInPolyTime_assocLookup :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => assocLookup p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encNat) encNat := by
  set encL := encList (encPair encNat encNat)
  have hlist : ComputableInPolyTime (fun p : List (ℕ × ℕ) × ℕ => p.1)
      (encPair encL encNat) encL :=
    ComputableInPolyTime.fst encL encNat
  have htest : ComputableInPolyTime (fun q : (List (ℕ × ℕ) × ℕ) × (ℕ × ℕ) => q.2.1 == q.1.2)
      (encPair (encPair encL encNat) (encPair encNat encNat)) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.fst encNat encNat).comp
        (ComputableInPolyTime.snd (encPair encL encNat) (encPair encNat encNat)))
      ((ComputableInPolyTime.snd encL encNat).comp
        (ComputableInPolyTime.fst (encPair encL encNat) (encPair encNat encNat)))
  have hfind := ComputableInPolyTime.findWithInput
    (test := fun (p : List (ℕ × ℕ) × ℕ) (kv : ℕ × ℕ) => kv.1 == p.2) hlist htest
  have hmap := ComputableInPolyTime.optionMapWithInput
    (f := fun (_ : List (ℕ × ℕ) × ℕ) (kv : ℕ × ℕ) => kv.2) hfind
    (ComputableInPolyTime.snd'
      (ComputableInPolyTime.snd (encPair encL encNat) (encPair encNat encNat)))
  exact ComputableInPolyTime.optionGetDWithInput hmap (ComputableInPolyTime.const 0)

/-- Sum of `assocLookup l e` over `e ∈ S`. -/
def assocWeightSum (l : List (ℕ × ℕ)) (S : Finset ℕ) : ℕ :=
  ∑ e ∈ S, assocLookup l e

theorem assocWeightSum_eq (l : List (ℕ × ℕ)) (S : Finset ℕ) :
    assocWeightSum l S = ∑ e ∈ S, assocLookup l e := by
  rfl

theorem assocWeightSum_eq_sort_sum (l : List (ℕ × ℕ)) (S : Finset ℕ) :
    assocWeightSum l S = ((S.sort (· ≤ ·)).map (assocLookup l)).sum := by
  rw [assocWeightSum, finset_sum_eq_sort_map_sum]

theorem computableInPolyTime_assocWeightSum :
    ComputableInPolyTime (fun p : List (ℕ × ℕ) × Finset ℕ => assocWeightSum p.1 p.2)
      (encPair (encList (encPair encNat encNat)) encFinset) encNat := by
  set encL := encList (encPair encNat encNat)
  have hpar : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Finset ℕ => p.1)
      (encPair encL encFinset) encL :=
    ComputableInPolyTime.fst encL encFinset
  have hlist : ComputableInPolyTime (fun p : List (ℕ × ℕ) × Finset ℕ => p.2.sort (· ≤ ·))
      (encPair encL encFinset) (encList encNat) :=
    computableInPolyTime_finset_sort.comp (ComputableInPolyTime.snd encL encFinset)
  have hmap := ComputableInPolyTime.mapWith computableInPolyTime_assocLookup hpar hlist
  have hsum := ComputableInPolyTime.binary_sum.comp hmap
  have hfun : (List.sum ∘ fun p : List (ℕ × ℕ) × Finset ℕ =>
        (p.2.sort (· ≤ ·)).map (assocLookup p.1)) =
      (fun p : List (ℕ × ℕ) × Finset ℕ => assocWeightSum p.1 p.2) := by
    funext p
    exact (assocWeightSum_eq_sort_sum p.1 p.2).symm
  rwa [hfun] at hsum

/-! ### Matroid decoders (`def:encode`) -/

/-- **Definition 4.1 (`def:encode`)**: A matroid decoder `f : {0,1}^* → Matroid ℕ` maps every
bitstring `I` to a finite matroid `f(I)` on `E_{f(I)} ⊆ ℕ` such that both `I ↦ E_{f(I)}` and
independence testing `(I, S) ↦ (S ∈ ℐ_{f(I)})` are computable in polynomial time. -/
structure MatroidDecoder where
  /-- The decoded matroid `f(I)` on `ℕ`. -/
  matroid : List Bool → Matroid ℕ
  /-- The finite ground set `E_{f(I)} ⊆ ℕ`. -/
  ground : List Bool → Finset ℕ
  /-- Ground-set consistency: `(f(I)).E = E_{f(I)}`. -/
  ground_eq : ∀ I, (matroid I).E = (ground I : Set ℕ)
  /-- Condition 1 (`def:encode`): `I ↦ E_{f(I)}` is computable in time `|I|^{O(1)}`. -/
  computableInPolyTime_ground : ComputableInPolyTime ground encBits encFinset
  /-- Condition 2 (`def:encode`): `(I, S) ↦ (S ∈ ℐ_{f(I)})` is computable in polynomial time,
  hence in time `|I|^{O(1)}` whenever `S ⊆ E_{f(I)}`. -/
  computableInPolyTime_indep :
    ∃ dec : List Bool × Finset ℕ → Bool,
      ComputableInPolyTime dec (encPair encBits encFinset) encBool ∧
      ∀ I S, dec (I, S) = true ↔ (matroid I).Indep (S : Set ℕ)

namespace MatroidDecoder

/-- Confirming Condition 2 of Definition 4.1 (`def:encode`): for every `MatroidDecoder f`,
there exist constants `C, d : ℕ` and a multi-tape Turing machine deciding `S ∈ ℐ_{f(I)}`
within time `C * (|I| + 1) ^ d` on every `I ∈ {0,1}^*` and every `S ⊆ E_{f(I)}`. -/
theorem indep_time_poly_in_code (f : MatroidDecoder) :
    ∃ (dec : List Bool × Finset ℕ → Bool) (C d : ℕ) (k : ℕ) (State : Type)
      (_ : Finite State) (tm : Turing.MultiTapeTM k Bool State),
      (∀ I S, dec (I, S) = true ↔ (f.matroid I).Indep (S : Set ℕ)) ∧
      (∀ I S, S ⊆ f.ground I →
        tm.Computes (encPair encBits encFinset (I, S)) (encBool (dec (I, S))) ∧
        tm.RunsInTime (encPair encBits encFinset (I, S)) (C * (I.length + 1) ^ d)) := by
  obtain ⟨dec, hdec_poly, hdec_iff⟩ := f.computableInPolyTime_indep
  obtain ⟨t, s, ht_poly, -, k, State, hfin, tm, htm⟩ := hdec_poly
  obtain ⟨ct, dt, hct⟩ := Cslib.polynomiallyBounded_iff_le.mp ht_poly
  obtain ⟨pg, hpg⟩ := f.computableInPolyTime_ground.polyBounded_length.exists_polynomial
  -- Bound `pg.eval |I| ≤ cg * (|I| + 1) ^ dg` via `PolynomiallyBounded`.
  have hpg_poly : Cslib.PolynomiallyBounded (fun n => pg.eval n) := by
    rw [Cslib.polynomiallyBounded_iff_le]
    refine ⟨pg.sum (fun _ a => a), pg.natDegree, fun n => ?_⟩
    rw [Polynomial.eval_eq_sum]
    calc pg.sum (fun i a => a * n ^ i)
        ≤ pg.sum (fun _ a => a * (n + 1) ^ pg.natDegree) := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          have hdeg : i ≤ pg.natDegree := Polynomial.le_natDegree_of_mem_supp i hi
          calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (Nat.le_succ n) i
            _ ≤ (n + 1) ^ pg.natDegree :=
                Nat.pow_le_pow_right (Nat.succ_pos n) hdeg
      _ = pg.sum (fun _ a => a) * (n + 1) ^ pg.natDegree := by
          rw [Polynomial.sum, Polynomial.sum, Finset.sum_mul]
  obtain ⟨cg, dg, hcg⟩ := Cslib.polynomiallyBounded_iff_le.mp hpg_poly
  refine ⟨dec, ct * (cg + 4) ^ dt, dt * (dg + 1), k, State, hfin, tm, hdec_iff, ?_⟩
  intro I S hS
  have hrun := htm (I, S)
  refine ⟨hrun.1, hrun.2.1.mono ?_⟩
  have hpair_len : (encPair encBits encFinset (I, S)).length + 1 ≤
      (cg + 4) * (I.length + 1) ^ (dg + 1) := by
    rw [length_encPair]
    have hS_le : (encFinset S).length ≤ (encFinset (f.ground I)).length :=
      length_encFinset_mono hS
    have hg_le : (encFinset (f.ground I)).length ≤ cg * (I.length + 1) ^ dg :=
      (hpg I).trans (hcg I.length)
    have hpow1 : I.length + 1 ≤ (I.length + 1) ^ (dg + 1) := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos I.length) (Nat.le_add_left 1 dg)
    have hpowg : (I.length + 1) ^ dg ≤ (I.length + 1) ^ (dg + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos I.length) (Nat.le_succ dg)
    have h1_le : 1 ≤ (I.length + 1) ^ (dg + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hcg_le : cg * (I.length + 1) ^ dg ≤ cg * (I.length + 1) ^ (dg + 1) :=
      Nat.mul_le_mul_left cg hpowg
    simp only [encBits_apply]
    nlinarith
  calc t (encPair encBits encFinset (I, S)).length
      ≤ ct * ((encPair encBits encFinset (I, S)).length + 1) ^ dt := hct _
    _ ≤ ct * ((cg + 4) * (I.length + 1) ^ (dg + 1)) ^ dt :=
        Nat.mul_le_mul_left ct (Nat.pow_le_pow_left hpair_len dt)
    _ = ct * (cg + 4) ^ dt * ((I.length + 1) ^ (dg + 1)) ^ dt := by rw [mul_pow, mul_assoc]
    _ = ct * (cg + 4) ^ dt * (I.length + 1) ^ (dt * (dg + 1)) := by
        rw [← pow_mul, mul_comm (dg + 1) dt]

end MatroidDecoder

/-- Non-vacuity witness for `MatroidDecoder`: a free-matroid decoder decoding unary `n` into the
free matroid on `[n]` (cf. uniform matroid decoder `f_u` in Section 4, `main.tex:1101`). -/
def freeMatroidDecoder : MatroidDecoder where
  matroid I := Matroid.freeOn (groundSet (Decoder.unary.decode I) : Set ℕ)
  ground I := groundSet (Decoder.unary.decode I)
  ground_eq I := by simp
  computableInPolyTime_ground :=
    computableInPolyTime_groundSet.comp Decoder.unary.computableInPolyTime
  computableInPolyTime_indep := by
    refine ⟨fun p => decide (p.2 ⊆ groundSet (Decoder.unary.decode p.1)), ?_, ?_⟩
    · have hground : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => groundSet (Decoder.unary.decode p.1))
          (encPair encBits encFinset) encFinset :=
        computableInPolyTime_groundSet.comp
          (Decoder.unary.computableInPolyTime.comp (ComputableInPolyTime.fst encBits encFinset))
      exact computableInPolyTime_finset_subset.comp
        ((ComputableInPolyTime.snd encBits encFinset).prod hground)
    · intro I S
      simp [Matroid.freeOn_indep_iff]

/-! ### SAT instances and SAT-matroids (`def:SATmatroid`) -/

/-- A SAT instance `A = (V, V̄, 𝒞)` with `n(A) = numVars` variables indexed by `[n(A)]` and clauses
`clauses` (`main.tex:1210–1215`). -/
@[ext]
structure SATInstance where
  /-- Number of variables `n(A)`. -/
  numVars : ℕ
  /-- CNF clauses over variable indices `1, ..., n(A)`. -/
  clauses : CNF ℕ

/-- Bitstring encoding of a `SATInstance`, storing `numVars` in unary so `n(A) ≤ |A|`
(`main.tex:1225`). -/
def encSATInstance : SATInstance ↪ List Bool where
  toFun A := encPair encUnary encCNF (A.numVars, A.clauses)
  inj' A B h := by
    have hp := (encPair encUnary encCNF).injective h
    exact SATInstance.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)

theorem encSATInstance_apply (A : SATInstance) :
    encSATInstance A = encPair encUnary encCNF (A.numVars, A.clauses) := by
  rfl

theorem numVars_le_length_encSATInstance (A : SATInstance) :
    A.numVars ≤ (encSATInstance A).length := by
  rw [encSATInstance_apply, length_encPair, encUnary_apply, List.length_replicate]
  omega

/-- Polynomial-time total decoder for `encSATInstance`. -/
def satInstanceDecoder : Decoder encSATInstance :=
  Decoder.map (Decoder.pair Decoder.unary cnfDecoder)
    (fun p => ⟨p.1, p.2⟩) (fun A => (A.numVars, A.clauses))
    (fun _ => rfl) (fun _ => rfl)

namespace SATInstance

/-- Boolean evaluator deciding whether `S ⊆ [n(A)]` satisfies every clause of `A`
(`main.tex:1211–1215`). -/
def satBool (A : SATInstance) (S : Finset ℕ) : Bool :=
  decide (S ⊆ groundSet A.numVars) &&
    A.clauses.all fun c =>
      c.any fun l =>
        decide (1 ≤ l.1) && decide (l.1 ≤ A.numVars) && (decide (l.1 ∈ S) == l.2)

/-- The set `𝒮(A) ⊆ 2^{[n(A)]}` of solutions of SAT instance `A` (`main.tex:1215`). -/
def solutions (A : SATInstance) : Set (Finset ℕ) :=
  {S | A.satBool S = true}

theorem mem_solutions_iff_satBool (A : SATInstance) (S : Finset ℕ) :
    S ∈ A.solutions ↔ A.satBool S = true := by
  rfl

theorem mem_solutions_iff (A : SATInstance) (S : Finset ℕ) :
    S ∈ A.solutions ↔
      S ⊆ groundSet A.numVars ∧
        ∀ c ∈ A.clauses, ∃ i ∈ groundSet A.numVars,
          ((i, true) ∈ c ∧ i ∈ S) ∨ ((i, false) ∈ c ∧ i ∉ S) := by
  simp only [solutions, Set.mem_ofPred_eq, satBool, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => forall₂_congr fun c _ => ?_
  constructor
  · rintro ⟨⟨i, b⟩, hmem, ⟨h1, h2⟩, hval⟩
    refine ⟨i, mem_groundSet.mpr ⟨h1, h2⟩, ?_⟩
    cases b with
    | true => exact Or.inl ⟨hmem, by simpa using hval⟩
    | false => exact Or.inr ⟨hmem, by simpa using hval⟩
  · rintro ⟨i, hi, ⟨hmem, hin⟩ | ⟨hmem, hnot⟩⟩
    · exact ⟨(i, true), hmem, mem_groundSet.mp hi, by simp [hin]⟩
    · exact ⟨(i, false), hmem, mem_groundSet.mp hi, by simp [hnot]⟩

theorem subset_groundSet_of_mem_solutions {A : SATInstance} {S : Finset ℕ}
    (hS : S ∈ A.solutions) : S ⊆ groundSet A.numVars :=
  ((mem_solutions_iff A S).mp hS).1

theorem computableInPolyTime_numVars :
    ComputableInPolyTime SATInstance.numVars encSATInstance encUnary := by
  have h : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.1) (encPair encUnary encCNF) encUnary :=
    ComputableInPolyTime.fst encUnary encCNF
  have hpair : ComputableInPolyTime (fun A : SATInstance => (A.numVars, A.clauses))
      encSATInstance (encPair encUnary encCNF) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.comp hpair

theorem computableInPolyTime_clauses :
    ComputableInPolyTime SATInstance.clauses encSATInstance encCNF := by
  have h : ComputableInPolyTime (fun p : ℕ × CNF ℕ => p.2) (encPair encUnary encCNF) encCNF :=
    ComputableInPolyTime.snd encUnary encCNF
  have hpair : ComputableInPolyTime (fun A : SATInstance => (A.numVars, A.clauses))
      encSATInstance (encPair encUnary encCNF) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact h.comp hpair

theorem computableInPolyTime_satBool :
    ComputableInPolyTime (fun p : SATInstance × Finset ℕ => p.1.satBool p.2)
      (encPair encSATInstance encFinset) encBool := by
  set encP := encPair encSATInstance encFinset
  have hA : ComputableInPolyTime (fun p : SATInstance × Finset ℕ => p.1) encP encSATInstance :=
    ComputableInPolyTime.fst encSATInstance encFinset
  have hS : ComputableInPolyTime (fun p : SATInstance × Finset ℕ => p.2) encP encFinset :=
    ComputableInPolyTime.snd encSATInstance encFinset
  have hn_u : ComputableInPolyTime (fun p : SATInstance × Finset ℕ => p.1.numVars) encP encUnary :=
    computableInPolyTime_numVars.comp hA
  have hsub : ComputableInPolyTime
      (fun p : SATInstance × Finset ℕ => decide (p.2 ⊆ groundSet p.1.numVars)) encP encBool :=
    computableInPolyTime_finset_subset.comp (hS.prod (computableInPolyTime_groundSet.comp hn_u))
  have hlit : ComputableInPolyTime
      (fun q : (SATInstance × Finset ℕ) × Literal ℕ =>
        decide (1 ≤ q.2.1) && decide (q.2.1 ≤ q.1.1.numVars) && (decide (q.2.1 ∈ q.1.2) == q.2.2))
      (encPair encP (encPair encNat encBool)) encBool := by
    have hq1 : ComputableInPolyTime (fun q : (SATInstance × Finset ℕ) × Literal ℕ => q.1)
        (encPair encP (encPair encNat encBool)) encP :=
      ComputableInPolyTime.fst encP (encPair encNat encBool)
    have hq2 : ComputableInPolyTime (fun q : (SATInstance × Finset ℕ) × Literal ℕ => q.2)
        (encPair encP (encPair encNat encBool)) (encPair encNat encBool) :=
      ComputableInPolyTime.snd encP (encPair encNat encBool)
    have hl1 : ComputableInPolyTime (fun q : (SATInstance × Finset ℕ) × Literal ℕ => q.2.1)
        (encPair encP (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.fst' hq2
    have hl2 : ComputableInPolyTime (fun q : (SATInstance × Finset ℕ) × Literal ℕ => q.2.2)
        (encPair encP (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.snd' hq2
    have hn_b : ComputableInPolyTime (fun q : (SATInstance × Finset ℕ) × Literal ℕ => q.1.1.numVars)
        (encPair encP (encPair encNat encBool)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (hn_u.comp hq1)
    have h1 : ComputableInPolyTime
        (fun q : (SATInstance × Finset ℕ) × Literal ℕ => decide (1 ≤ q.2.1))
        (encPair encP (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hl1
    have h2 : ComputableInPolyTime
        (fun q : (SATInstance × Finset ℕ) × Literal ℕ => decide (q.2.1 ≤ q.1.1.numVars))
        (encPair encP (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.binary_le' hl1 hn_b
    have hmem : ComputableInPolyTime
        (fun q : (SATInstance × Finset ℕ) × Literal ℕ => decide (q.2.1 ∈ q.1.2))
        (encPair encP (encPair encNat encBool)) encBool :=
      computableInPolyTime_finset_mem.comp ((hS.comp hq1).prod hl1)
    have hbeq : ComputableInPolyTime
        (fun q : (SATInstance × Finset ℕ) × Literal ℕ => decide (q.2.1 ∈ q.1.2) == q.2.2)
        (encPair encP (encPair encNat encBool)) encBool :=
      ComputableInPolyTime.beq hmem hl2
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) hbeq
  have hclause : ComputableInPolyTime
      (fun q : (SATInstance × Finset ℕ) × Clause ℕ =>
        q.2.any fun l =>
          decide (1 ≤ l.1) && decide (l.1 ≤ q.1.1.numVars) && (decide (l.1 ∈ q.1.2) == l.2))
      (encPair encP (encList (encPair encNat encBool))) encBool :=
    ComputableInPolyTime.anyWith hlit
      (ComputableInPolyTime.fst encP (encList (encPair encNat encBool)))
      (ComputableInPolyTime.snd encP (encList (encPair encNat encBool)))
  have hcnf : ComputableInPolyTime
      (fun p : SATInstance × Finset ℕ =>
        p.1.clauses.all fun c =>
          c.any fun l =>
            decide (1 ≤ l.1) && decide (l.1 ≤ p.1.numVars) && (decide (l.1 ∈ p.2) == l.2))
      encP encBool :=
    ComputableInPolyTime.allWith hclause ComputableInPolyTime.id'
      (computableInPolyTime_clauses.comp hA)
  exact ComputableInPolyTime.bool_and' hsub hcnf

/-- Convert an arbitrary `CNF ℕ` formula into a `SATInstance` whose variables lie in `[n(A)]`. -/
def ofCNF (φ : CNF ℕ) : SATInstance where
  numVars := φ.vars.length
  clauses := φ.compact.relabel (· + 1)

theorem computableInPolyTime_ofCNF :
    ComputableInPolyTime ofCNF encCNF encSATInstance := by
  have hvars : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars.length) encCNF encUnary :=
    SAT.computableInPolyTime_vars_length ComputableInPolyTime.id'
  have hcomp : ComputableInPolyTime (CNF.compact (V := ℕ))
      (encCNFOver encNat) (encCNFOver encUnary) :=
    CNF.isPolyTime_compact encNat
  have hadd1 : ComputableInPolyTime (fun x : ℕ => x + 1) encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_add' ComputableInPolyTime.id' (ComputableInPolyTime.const 1))
  have hrel : ComputableInPolyTime (CNF.relabel (· + 1))
      (encCNFOver encUnary) (encCNFOver encNat) :=
    CNF.computableInPolyTime_relabel hadd1
  have hclauses : ComputableInPolyTime (fun φ : CNF ℕ => φ.compact.relabel (· + 1))
      encCNF encCNF := hrel.comp hcomp
  have hpair : ComputableInPolyTime
      (fun φ : CNF ℕ => (φ.vars.length, φ.compact.relabel (· + 1)))
      encCNF (encPair encUnary encCNF) :=
    hvars.prod hclauses
  exact ComputableInPolyTime.of_enc_eq hpair fun _ => rfl

theorem ofCNF_solutions_nonempty_iff (φ : CNF ℕ) :
    (ofCNF φ).solutions.Nonempty ↔ φ.Satisfiable := by
  have hsat_rel : (ofCNF φ).clauses.Satisfiable ↔ φ.Satisfiable := by
    change (φ.compact.relabel (· + 1)).Satisfiable ↔ φ.Satisfiable
    rw [CNF.satisfiable_relabel (fun _ _ h => by omega), CNF.satisfiable_compact]
  have hvars_bound : ∀ c ∈ (ofCNF φ).clauses, ∀ l ∈ c, l.1 ∈ groundSet (ofCNF φ).numVars := by
    intro c hc ⟨v, b⟩ hlb
    have hv : v ∈ (ofCNF φ).clauses.vars := CNF.mem_vars.mpr ⟨c, hc, b, hlb⟩
    change v ∈ (φ.compact.relabel (· + 1)).vars at hv
    rw [CNF.vars_relabel] at hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    have hlt := CNF.mem_vars_compact_lt φ hu
    exact mem_groundSet.mpr ⟨by omega, by simpa [ofCNF] using Nat.succ_le_of_lt hlt⟩
  constructor
  · rintro ⟨S, hS⟩
    rw [← hsat_rel]
    refine ⟨fun i => decide (i ∈ S), ?_⟩
    rw [CNF.eval_eq_true_iff]
    intro c hc
    obtain ⟨i, -, ⟨hmem, hin⟩ | ⟨hmem, hnot⟩⟩ := ((mem_solutions_iff _ _).mp hS).2 c hc
    · exact (Clause.eval_eq_true_iff _ c).mpr ⟨(i, true), hmem, by simp [hin]⟩
    · exact (Clause.eval_eq_true_iff _ c).mpr ⟨(i, false), hmem, by simp [hnot]⟩
  · intro hsat
    obtain ⟨σ, hσ⟩ := hsat_rel.mpr hsat
    refine ⟨(groundSet (ofCNF φ).numVars).filter (fun i => σ i = true), ?_⟩
    rw [mem_solutions_iff]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro c hc
    obtain ⟨⟨i, b⟩, hmem, hval⟩ :=
      (Clause.eval_eq_true_iff σ c).mp ((CNF.eval_eq_true_iff σ _).mp hσ c hc)
    have hi : i ∈ groundSet (ofCNF φ).numVars := hvars_bound c hc (i, b) hmem
    refine ⟨i, hi, ?_⟩
    cases b with
    | true =>
      exact Or.inl ⟨hmem, Finset.mem_filter.mpr ⟨hi, hval⟩⟩
    | false =>
      exact Or.inr ⟨hmem, fun h => by
        have htrue := (Finset.mem_filter.mp h).2
        simp [hval] at htrue⟩

end SATInstance

/-- Validity predicate for SAT-matroid parameters `(A, k, α)`: `k ∈ [n(A)]` and `α ∈ [n(A)^2]`
(`def:SATmatroid`, `main.tex:1222`). -/
def SATCodeValid (A : SATInstance) (k α : ℕ) : Prop :=
  1 ≤ k ∧ k ≤ A.numVars ∧ 1 ≤ α ∧ α ≤ A.numVars ^ 2

theorem satCodeValid_iff (A : SATInstance) (k α : ℕ) :
    SATCodeValid A k α ↔ 1 ≤ k ∧ k ≤ A.numVars ∧ 1 ≤ α ∧ α ≤ A.numVars ^ 2 := by
  rfl

/-- **Definition 4.4 (`def:SATmatroid`)**: The SAT-matroid `M_{n(A),k,α}(𝒮(A))` on ground set
`[n(A)]` for a SAT instance `A`, `k ∈ [n(A)]`, and `α ∈ [n(A)^2]`. -/
def satMatroid (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α) : Matroid ℕ :=
  piMatroid A.numVars k α (lt_of_lt_of_le hvalid.1 hvalid.2.1) hvalid.1 hvalid.2.2.1 A.solutions

@[simp]
theorem satMatroid_E (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α) :
    (satMatroid A k α hvalid).E = (groundSet A.numVars : Set ℕ) :=
  piMatroid_E A.numVars k α _ _ _ A.solutions

theorem satMatroid_indep_finset_iff (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α)
    (S : Finset ℕ) :
    (satMatroid A k α hvalid).Indep (S : Set ℕ) ↔ piIndepPred A.numVars k α A.solutions S :=
  piMatroid_indep_finset_iff A.numVars k α _ _ _ A.solutions S

/-! ### The SAT-decoder `f_SAT` and Lemma 4.5 (`def:SATencoder`, `lem:encodable`) -/

/-- Canonical bitstring encoding of a triple `(A, k, α)` for `f_SAT`. -/
def encSATCode : (SATInstance × ℕ × ℕ) ↪ List Bool :=
  encPair encSATInstance (encPair encNat encNat)

theorem encSATCode_apply (p : SATInstance × ℕ × ℕ) :
    encSATCode p = encPair encSATInstance (encPair encNat encNat) p := by
  rfl

/-- Polynomial-time total decoder for `encSATCode`. -/
def satCodeDecoder : Decoder encSATCode :=
  Decoder.pair satInstanceDecoder (Decoder.pair Decoder.nat Decoder.nat)

theorem length_encSATInstance_le_encSATCode (A : SATInstance) (k α : ℕ) :
    (encSATInstance A).length ≤ (encSATCode (A, k, α)).length := by
  rw [encSATCode, length_encPair]
  dsimp only
  omega

/-- **Lemma 4.5 (`lem:encodable`, encoding-size bound)**: For every valid `(A, k, α)` with
`k ∈ [n(A)]` and `α ∈ [n(A)^2]`, the code `I = encSATCode (A, k, α)` satisfies
`|I| ≤ 6 * (|A| + 1)^2 = |A|^{O(1)}`. -/
theorem length_encSATCode_le (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α) :
    (encSATCode (A, k, α)).length ≤ 6 * ((encSATInstance A).length + 1) ^ 2 := by
  have hn : A.numVars ≤ (encSATInstance A).length := numVars_le_length_encSATInstance A
  have hk : (encNat k).length ≤ (encSATInstance A).length :=
    (length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self).trans (hvalid.2.1.trans hn)
  have hα : (encNat α).length ≤ (encSATInstance A).length ^ 2 := by
    have h1 : (encNat α).length ≤ α := length_encNat_le_of_lt_two_pow Nat.lt_two_pow_self
    have h2 : α ≤ A.numVars ^ 2 := hvalid.2.2.2
    have h3 : A.numVars ^ 2 ≤ (encSATInstance A).length ^ 2 := Nat.pow_le_pow_left hn 2
    exact h1.trans (h2.trans h3)
  rw [encSATCode, length_encPair, length_encPair]
  nlinarith

/-- Helper Boolean check for `SATCodeValid A k α`. -/
private def satCodeValidBool (p : SATInstance × ℕ × ℕ) : Bool :=
  decide (1 ≤ p.2.1) && decide (p.2.1 ≤ p.1.numVars) &&
    decide (1 ≤ p.2.2) && decide (p.2.2 ≤ p.1.numVars * p.1.numVars)

private theorem satCodeValidBool_eq_true_iff (p : SATInstance × ℕ × ℕ) :
    satCodeValidBool p = true ↔ SATCodeValid p.1 p.2.1 p.2.2 := by
  simp only [satCodeValidBool, SATCodeValid, Bool.and_eq_true, decide_eq_true_eq, sq]
  tauto

private theorem computableInPolyTime_satCodeValidBool :
    ComputableInPolyTime satCodeValidBool encSATCode encBool := by
  have hA : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1) encSATCode encSATInstance :=
    ComputableInPolyTime.fst encSATInstance (encPair encNat encNat)
  have hkα : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.2) encSATCode
      (encPair encNat encNat) :=
    ComputableInPolyTime.snd encSATInstance (encPair encNat encNat)
  have hk : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.2.1) encSATCode encNat :=
    ComputableInPolyTime.fst' hkα
  have hα : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.2.2) encSATCode encNat :=
    ComputableInPolyTime.snd' hkα
  have hn : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1.numVars) encSATCode encNat :=
    ComputableInPolyTime.unary_to_binary.comp (SATInstance.computableInPolyTime_numVars.comp hA)
  have hn2 : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1.numVars * p.1.numVars)
      encSATCode encNat :=
    ComputableInPolyTime.binary_mul.comp (hn.prod hn)
  have h1 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hk
  have h2 := ComputableInPolyTime.binary_le' hk hn
  have h3 := ComputableInPolyTime.binary_le' (ComputableInPolyTime.const 1) hα
  have h4 := ComputableInPolyTime.binary_le' hα hn2
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

/-- Underlying matroid map for `fSAT` (`def:SATencoder`). Valid bitstrings decode to the
SAT-matroid `M_{n(A),k,α}(𝒮(A))`; malformed bitstrings decode to the empty matroid `(∅, {∅})`. -/
def fSATMatroid (I : List Bool) : Matroid ℕ :=
  let p := satCodeDecoder.decode I
  if h : satCodeValidBool p = true then
    satMatroid p.1 p.2.1 p.2.2 ((satCodeValidBool_eq_true_iff p).mp h)
  else
    Matroid.emptyOn ℕ

/-- Underlying ground set map for `fSAT`. -/
def fSATGround (I : List Bool) : Finset ℕ :=
  let p := satCodeDecoder.decode I
  if satCodeValidBool p then groundSet p.1.numVars else ∅

private theorem fSATMatroid_ground_eq (I : List Bool) :
    (fSATMatroid I).E = (fSATGround I : Set ℕ) := by
  dsimp only [fSATMatroid, fSATGround]
  split_ifs <;> simp

/-- **Definition 4.5 (`def:SATencoder`) and Lemma 4.5 (`lem:encodable`)**: The SAT-decoder
`f_SAT`, verified to be a polynomial-time `MatroidDecoder`. -/
def fSAT : MatroidDecoder where
  matroid := fSATMatroid
  ground := fSATGround
  ground_eq := fSATMatroid_ground_eq
  computableInPolyTime_ground := by
    have hdec := satCodeDecoder.computableInPolyTime
    have hvalid := computableInPolyTime_satCodeValidBool.comp hdec
    have hground : ComputableInPolyTime
        (fun I : List Bool => groundSet (satCodeDecoder.decode I).1.numVars) encBits encFinset :=
      computableInPolyTime_groundSet.comp
        (SATInstance.computableInPolyTime_numVars.comp
          ((ComputableInPolyTime.fst encSATInstance (encPair encNat encNat)).comp hdec))
    exact ComputableInPolyTime.ite hvalid hground (ComputableInPolyTime.const ∅)
  computableInPolyTime_indep := by
    refine ⟨fun p =>
        let dec := satCodeDecoder.decode p.1
        if satCodeValidBool dec then
          decide (p.2 ⊆ groundSet dec.1.numVars) &&
            (decide (p.2.card < dec.2.1) ||
              (decide (p.2.card = dec.2.1) &&
                (decide (setSum p.2 ≠ dec.2.2) || dec.1.satBool p.2)))
        else
          decide (p.2 = ∅), ?_, ?_⟩
    · set encIn := encPair encBits encFinset
      have hI : ComputableInPolyTime (fun p : List Bool × Finset ℕ => p.1) encIn encBits :=
        ComputableInPolyTime.fst encBits encFinset
      have hS : ComputableInPolyTime (fun p : List Bool × Finset ℕ => p.2) encIn encFinset :=
        ComputableInPolyTime.snd encBits encFinset
      have hdec : ComputableInPolyTime (fun p : List Bool × Finset ℕ => satCodeDecoder.decode p.1)
          encIn encSATCode :=
        satCodeDecoder.computableInPolyTime.comp hI
      have hvalid : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => satCodeValidBool (satCodeDecoder.decode p.1))
          encIn encBool :=
        computableInPolyTime_satCodeValidBool.comp hdec
      have hA : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => (satCodeDecoder.decode p.1).1) encIn encSATInstance :=
        (ComputableInPolyTime.fst encSATInstance (encPair encNat encNat)).comp hdec
      have hkα : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => (satCodeDecoder.decode p.1).2)
          encIn (encPair encNat encNat) :=
        (ComputableInPolyTime.snd encSATInstance (encPair encNat encNat)).comp hdec
      have hk : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => (satCodeDecoder.decode p.1).2.1) encIn encNat :=
        ComputableInPolyTime.fst' hkα
      have hα : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => (satCodeDecoder.decode p.1).2.2) encIn encNat :=
        ComputableInPolyTime.snd' hkα
      have hG : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => groundSet (satCodeDecoder.decode p.1).1.numVars)
          encIn encFinset :=
        computableInPolyTime_groundSet.comp (SATInstance.computableInPolyTime_numVars.comp hA)
      have hsub : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ =>
            decide (p.2 ⊆ groundSet (satCodeDecoder.decode p.1).1.numVars))
          encIn encBool :=
        computableInPolyTime_finset_subset.comp (hS.prod hG)
      have hcard : ComputableInPolyTime (fun p : List Bool × Finset ℕ => p.2.card) encIn encNat :=
        ComputableInPolyTime.unary_to_binary.comp (computableInPolyTime_finset_card.comp hS)
      have hsum : ComputableInPolyTime (fun p : List Bool × Finset ℕ => setSum p.2) encIn encNat :=
        computableInPolyTime_finset_setSum.comp hS
      have hlt := ComputableInPolyTime.binary_lt' hcard hk
      have heq := ComputableInPolyTime.decide_eq' hcard hk
      have hne := ComputableInPolyTime.decide_ne hsum hα
      have hsat : ComputableInPolyTime
          (fun p : List Bool × Finset ℕ => (satCodeDecoder.decode p.1).1.satBool p.2)
          encIn encBool :=
        SATInstance.computableInPolyTime_satBool.comp (hA.prod hS)
      have hyes := ComputableInPolyTime.bool_and' hsub
        (ComputableInPolyTime.bool_or' hlt
          (ComputableInPolyTime.bool_and' heq (ComputableInPolyTime.bool_or' hne hsat)))
      have hno := ComputableInPolyTime.decide_eq' hS (ComputableInPolyTime.const ∅)
      exact ComputableInPolyTime.ite hvalid hyes hno
    · intro I S
      dsimp only [fSATMatroid]
      split_ifs with hb
      · simp only [satMatroid_indep_finset_iff, piIndepPred_iff,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        rfl
      · simp only [decide_eq_true_eq, Matroid.emptyOn_indep_iff, Finset.coe_eq_empty]

theorem fSAT_matroid_encSATCode (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α) :
    fSAT.matroid (encSATCode (A, k, α)) = satMatroid A k α hvalid := by
  change fSATMatroid (encSATCode (A, k, α)) = satMatroid A k α hvalid
  have hb : satCodeValidBool (A, k, α) = true := (satCodeValidBool_eq_true_iff _).mpr hvalid
  simp only [fSATMatroid, satCodeDecoder.decode_enc, hb, ↓reduceDIte]

theorem fSAT_ground_encSATCode (A : SATInstance) (k α : ℕ) (hvalid : SATCodeValid A k α) :
    fSAT.ground (encSATCode (A, k, α)) = groundSet A.numVars := by
  change fSATGround (encSATCode (A, k, α)) = groundSet A.numVars
  have hb : satCodeValidBool (A, k, α) = true := (satCodeValidBool_eq_true_iff _).mpr hvalid
  simp only [fSATGround, satCodeDecoder.decode_enc, hb, ↓reduceIte]

/-- Closed-form rank of `fSAT.matroid I`, computable in polynomial time via `piMatroid_eRank_toNat`.
-/
def fSATRank (I : List Bool) : ℕ :=
  let dec := satCodeDecoder.decode I
  if satCodeValidBool dec then
    if decide (dec.2.1 < dec.1.numVars) ||
        decide (dec.1.numVars * (dec.1.numVars + 1) ≠ 2 * dec.2.2) ||
        dec.1.satBool (groundSet dec.1.numVars) then
      dec.2.1
    else
      dec.2.1 - 1
  else
    0

theorem fSATRank_eq_eRank_toNat (I : List Bool) :
    fSATRank I = (fSAT.matroid I).eRank.toNat := by
  classical
  change fSATRank I = (fSATMatroid I).eRank.toNat
  dsimp only [fSATRank, fSATMatroid]
  by_cases hb : satCodeValidBool (satCodeDecoder.decode I) = true
  · have h : SATCodeValid (satCodeDecoder.decode I).1 (satCodeDecoder.decode I).2.1
        (satCodeDecoder.decode I).2.2 := (satCodeValidBool_eq_true_iff _).mp hb
    simp only [hb, ↓reduceIte, ↓reduceDIte, satMatroid]
    rw [piMatroid_eRank_toNat (lt_of_lt_of_le h.1 h.2.1) h.1 h.2.1 h.2.2.1]
    set A := (satCodeDecoder.decode I).1
    set k := (satCodeDecoder.decode I).2.1
    set α := (satCodeDecoder.decode I).2.2
    have hsum_eq : 2 * setSum (groundSet A.numVars) = A.numVars * (A.numVars + 1) :=
      two_mul_setSum_groundSet A.numVars
    have hcond :
        (decide (k < A.numVars) || decide (A.numVars * (A.numVars + 1) ≠ 2 * α) ||
          A.satBool (groundSet A.numVars)) = true ↔
        k < A.numVars ∨ setSum (groundSet A.numVars) ≠ α ∨ groundSet A.numVars ∈ A.solutions := by
      rw [← hsum_eq]
      simp only [Bool.or_eq_true, decide_eq_true_eq, SATInstance.solutions, Set.mem_ofPred_eq]
      constructor
      · rintro ((h1 | h2) | h3)
        · exact Or.inl h1
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h3)
      · rintro (h1 | h2 | h3)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (by omega))
        · exact Or.inr h3
    by_cases hc : k < A.numVars ∨ setSum (groundSet A.numVars) ≠ α ∨
        groundSet A.numVars ∈ A.solutions
    · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
    · rw [ite_eq_right (fun ht => hc (hcond.mp ht)), ite_eq_right (fun h' => absurd h' hc)]
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte]
    have hB : (Matroid.emptyOn ℕ).IsBase ∅ := Matroid.emptyOn_isBase_iff.mpr rfl
    rw [← hB.encard_eq_eRank]
    simp

theorem computableInPolyTime_fSATRank :
    ComputableInPolyTime fSATRank encBits encNat := by
  have hdec := satCodeDecoder.computableInPolyTime
  have hvalid := computableInPolyTime_satCodeValidBool.comp hdec
  have hA : ComputableInPolyTime (fun I : List Bool => (satCodeDecoder.decode I).1)
      encBits encSATInstance :=
    (ComputableInPolyTime.fst encSATInstance (encPair encNat encNat)).comp hdec
  have hkα : ComputableInPolyTime (fun I : List Bool => (satCodeDecoder.decode I).2)
      encBits (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encSATInstance (encPair encNat encNat)).comp hdec
  have hk := ComputableInPolyTime.fst' hkα
  have hα := ComputableInPolyTime.snd' hkα
  have hn_u : ComputableInPolyTime (fun I : List Bool => (satCodeDecoder.decode I).1.numVars)
      encBits encUnary :=
    SATInstance.computableInPolyTime_numVars.comp hA
  have hn : ComputableInPolyTime (fun I : List Bool => (satCodeDecoder.decode I).1.numVars)
      encBits encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn_u
  have hlt := ComputableInPolyTime.binary_lt' hk hn
  have hnn1 : ComputableInPolyTime
      (fun I : List Bool =>
        (satCodeDecoder.decode I).1.numVars * ((satCodeDecoder.decode I).1.numVars + 1))
      encBits encNat :=
    ComputableInPolyTime.binary_mul.comp
      (hn.prod (ComputableInPolyTime.binary_add' hn (ComputableInPolyTime.const 1)))
  have h2α : ComputableInPolyTime (fun I : List Bool => 2 * (satCodeDecoder.decode I).2.2)
      encBits encNat :=
    ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hα)
  have hne := ComputableInPolyTime.decide_ne hnn1 h2α
  have hsat : ComputableInPolyTime
      (fun I : List Bool =>
        (satCodeDecoder.decode I).1.satBool (groundSet (satCodeDecoder.decode I).1.numVars))
      encBits encBool :=
    SATInstance.computableInPolyTime_satBool.comp
      (hA.prod (computableInPolyTime_groundSet.comp hn_u))
  have hcond := ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_or' hlt hne) hsat
  have hksub := ComputableInPolyTime.binary_sub' hk (ComputableInPolyTime.const 1)
  exact ComputableInPolyTime.ite hvalid
    (ComputableInPolyTime.ite hcond hk hksub) (ComputableInPolyTime.const 0)

/-! ### `f`-decoded EMB and structured `f_SAT`-decoded EMB (`def:problemE`, `obs:YesNoD`) -/

/-- An `f`-decoded EMB instance `U = (I, c, T)` (`main.tex:1094–1099`), with weight function `c`
represented explicitly as an association list `List (ℕ × ℕ)`. -/
@[ext]
structure DecodedEMBInstance where
  /-- Bitstring `I ∈ {0,1}^*` decoded by `f`. -/
  code : List Bool
  /-- Explicit weight table encoding `c : E_{f(I)} → ℕ`. -/
  weights : List (ℕ × ℕ)
  /-- Target weight `T ∈ ℕ`. -/
  target : ℕ

/-- Canonical bitstring encoding of a `DecodedEMBInstance`. -/
def encDecodedEMB : DecodedEMBInstance ↪ List Bool where
  toFun U :=
    encPair encBits (encPair (encList (encPair encNat encNat)) encNat) (U.code, U.weights, U.target)
  inj' U V h := by
    have hp := (encPair encBits (encPair (encList (encPair encNat encNat)) encNat)).injective h
    exact DecodedEMBInstance.ext (congrArg Prod.fst hp)
      (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)

theorem encDecodedEMB_apply (U : DecodedEMBInstance) :
    encDecodedEMB U =
      encPair encBits (encPair (encList (encPair encNat encNat)) encNat)
        (U.code, U.weights, U.target) := by
  rfl

namespace DecodedEMBInstance

/-- Weight `c(e)` of element `e` in `U`. -/
def weight (U : DecodedEMBInstance) (e : ℕ) : ℕ :=
  assocLookup U.weights e

theorem weight_eq (U : DecodedEMBInstance) (e : ℕ) :
    U.weight e = assocLookup U.weights e := by
  rfl

/-- Underlying `EMBInstance` decoded from `U` via matroid decoder `f`. -/
def toEMB (f : MatroidDecoder) (U : DecodedEMBInstance) : EMBInstance where
  ground := f.ground U.code
  matroid := f.matroid U.code
  ground_eq := f.ground_eq U.code
  weight := U.weight
  target := U.target

@[simp]
theorem toEMB_ground (f : MatroidDecoder) (U : DecodedEMBInstance) :
    (U.toEMB f).ground = f.ground U.code := by
  rfl

@[simp]
theorem toEMB_matroid (f : MatroidDecoder) (U : DecodedEMBInstance) :
    (U.toEMB f).matroid = f.matroid U.code := by
  rfl

@[simp]
theorem toEMB_weight (f : MatroidDecoder) (U : DecodedEMBInstance) :
    (U.toEMB f).weight = U.weight := by
  rfl

@[simp]
theorem toEMB_target (f : MatroidDecoder) (U : DecodedEMBInstance) :
    (U.toEMB f).target = U.target := by
  rfl

/-- Parameter `n = |E_{f(I)}| + 1` in Theorem 4.2 / Theorem 4.8 (`thm:embA`, `thm:embD`). -/
def nParam (f : MatroidDecoder) (U : DecodedEMBInstance) : ℕ :=
  (f.ground U.code).card + 1

theorem nParam_eq (f : MatroidDecoder) (U : DecodedEMBInstance) :
    U.nParam f = (f.ground U.code).card + 1 := by
  rfl

/-- Parameter `m = c(E_{f(I)}) + 1` in Theorem 4.2 / Theorem 4.8 (`thm:embA`, `thm:embD`). -/
def mParam (f : MatroidDecoder) (U : DecodedEMBInstance) : ℕ :=
  (∑ e ∈ f.ground U.code, U.weight e) + 1

theorem mParam_eq (f : MatroidDecoder) (U : DecodedEMBInstance) :
    U.mParam f = (∑ e ∈ f.ground U.code, U.weight e) + 1 := by
  rfl

/-- `S` is a solution of `f`-decoded EMB instance `U` (`main.tex:1097`). -/
def IsSolution (f : MatroidDecoder) (U : DecodedEMBInstance) (S : Finset ℕ) : Prop :=
  (U.toEMB f).IsSolution S

/-- `U` is a yes-instance of `f`-decoded EMB (`main.tex:1098`). -/
def IsYes (f : MatroidDecoder) (U : DecodedEMBInstance) : Prop :=
  (U.toEMB f).IsYes

theorem isYes_eq_toEMB (f : MatroidDecoder) (U : DecodedEMBInstance) :
    U.IsYes f ↔ (U.toEMB f).IsYes := by
  rfl

theorem isYes_iff (f : MatroidDecoder) (U : DecodedEMBInstance) :
    U.IsYes f ↔ ∃ S : Finset ℕ, U.IsSolution f S :=
  (U.toEMB f).isYes_iff

theorem isSolution_iff (f : MatroidDecoder) (U : DecodedEMBInstance) (S : Finset ℕ) :
    U.IsSolution f S ↔ (f.matroid U.code).IsBase (S : Set ℕ) ∧ ∑ e ∈ S, U.weight e = U.target :=
  (U.toEMB f).isSolution_iff

theorem computableInPolyTime_code :
    ComputableInPolyTime DecodedEMBInstance.code encDecodedEMB encBits := by
  have hpair : ComputableInPolyTime
      (fun U : DecodedEMBInstance => (U.code, U.weights, U.target)) encDecodedEMB
      (encPair encBits (encPair (encList (encPair encNat encNat)) encNat)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ComputableInPolyTime.fst' hpair

theorem computableInPolyTime_weights :
    ComputableInPolyTime DecodedEMBInstance.weights encDecodedEMB
      (encList (encPair encNat encNat)) := by
  have hpair : ComputableInPolyTime
      (fun U : DecodedEMBInstance => (U.code, U.weights, U.target)) encDecodedEMB
      (encPair encBits (encPair (encList (encPair encNat encNat)) encNat)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ComputableInPolyTime.fst' (ComputableInPolyTime.snd' hpair)

theorem computableInPolyTime_target :
    ComputableInPolyTime DecodedEMBInstance.target encDecodedEMB encNat := by
  have hpair : ComputableInPolyTime
      (fun U : DecodedEMBInstance => (U.code, U.weights, U.target)) encDecodedEMB
      (encPair encBits (encPair (encList (encPair encNat encNat)) encNat)) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact ComputableInPolyTime.snd' (ComputableInPolyTime.snd' hpair)

end DecodedEMBInstance

/-- **Definition 4.6 (`def:problemE`)**: An `f_SAT`-decoded EMB instance `U = (I, c, T)` is
*structured* if `I = (A, k, α)` is valid (`k ∈ [n(A)]`, `α ∈ [n(A)^2]`), `T = α`, and `c(i) = i`
for every `i ∈ [n(A)]`. -/
def IsStructuredEMB (U : DecodedEMBInstance) : Prop :=
  ∃ A k α, SATCodeValid A k α ∧ U.code = encSATCode (A, k, α) ∧
    U.target = α ∧ ∀ i ∈ groundSet A.numVars, U.weight i = i

/-- Canonical constructor of the structured `f_SAT`-decoded EMB instance `U_{k,α}` for `(A, k, α)`
(`main.tex:1292`). -/
def mkStructuredEMB (A : SATInstance) (k α : ℕ) : DecodedEMBInstance where
  code := encSATCode (A, k, α)
  weights := (List.range A.numVars).map fun j => (j + 1, j + 1)
  target := α

@[simp]
theorem mkStructuredEMB_code (A : SATInstance) (k α : ℕ) :
    (mkStructuredEMB A k α).code = encSATCode (A, k, α) := by
  rfl

@[simp]
theorem mkStructuredEMB_target (A : SATInstance) (k α : ℕ) :
    (mkStructuredEMB A k α).target = α := by
  rfl

theorem mkStructuredEMB_weight {A : SATInstance} {k α i : ℕ} (hi : i ∈ groundSet A.numVars) :
    (mkStructuredEMB A k α).weight i = i := by
  have hi_mem : i ∈ (List.range A.numVars).map (· + 1) := by
    rw [← groundSet_sort_eq]
    exact (Finset.mem_sort (· ≤ ·)).mpr hi
  have hmap : ((List.range A.numVars).map fun j => (j + 1, j + 1)) =
      ((List.range A.numVars).map (· + 1)).map (fun x => (x, x)) := by
    simp [List.map_map, Function.comp_def]
  change assocLookup ((List.range A.numVars).map fun j => (j + 1, j + 1)) i = i
  rw [hmap]
  exact assocLookup_map (g := id) hi_mem

theorem mkStructuredEMB_isStructured {A : SATInstance} {k α : ℕ} (hvalid : SATCodeValid A k α) :
    IsStructuredEMB (mkStructuredEMB A k α) :=
  ⟨A, k, α, hvalid, rfl, rfl, fun _ hi => mkStructuredEMB_weight hi⟩

theorem computableInPolyTime_mkStructuredEMB :
    ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => mkStructuredEMB p.1 p.2.1 p.2.2)
      (encPair encSATInstance (encPair encNat encNat)) encDecodedEMB := by
  have hcode : ComputableInPolyTime
      (fun p : SATInstance × ℕ × ℕ => encSATCode (p.1, p.2.1, p.2.2))
      encSATCode encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hA : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.1) encSATCode encSATInstance :=
    ComputableInPolyTime.fst encSATInstance (encPair encNat encNat)
  have hlist : ComputableInPolyTime
      (fun p : SATInstance × ℕ × ℕ => (List.range p.1.numVars).map (· + 1))
      encSATCode (encList encNat) :=
    computableInPolyTime_groundSet_list.comp (SATInstance.computableInPolyTime_numVars.comp hA)
  have hdup : ComputableInPolyTime (fun q : Bool × ℕ => (q.2, q.2))
      (encPair encBool encNat) (encPair encNat encNat) :=
    (ComputableInPolyTime.snd encBool encNat).prod (ComputableInPolyTime.snd encBool encNat)
  have hweights : ComputableInPolyTime
      (fun p : SATInstance × ℕ × ℕ => (List.range p.1.numVars).map fun j => (j + 1, j + 1))
      encSATCode (encList (encPair encNat encNat)) := by
    have h := ComputableInPolyTime.mapWith hdup (ComputableInPolyTime.const false) hlist
    have hfun : (fun p : SATInstance × ℕ × ℕ =>
          ((List.range p.1.numVars).map (· + 1)).map fun x => (x, x)) =
        (fun p : SATInstance × ℕ × ℕ => (List.range p.1.numVars).map fun j => (j + 1, j + 1)) := by
      funext p
      simp [List.map_map, Function.comp_def]
    rwa [hfun] at h
  have htarget : ComputableInPolyTime (fun p : SATInstance × ℕ × ℕ => p.2.2) encSATCode encNat :=
    ComputableInPolyTime.snd' (ComputableInPolyTime.snd encSATInstance (encPair encNat encNat))
  exact ComputableInPolyTime.of_enc_eq (hcode.prod (hweights.prod htarget)) fun _ => rfl

/-- **Observation 4.7 (`obs:YesNoD`)**: For every structured `f_SAT`-decoded EMB instance
`U = (I, c, T)` with `I = (A, k, α)` (`k ∈ [n(A)]`, `α ∈ [n(A)^2]`) and every `S ⊆ [n(A)]`,
`S` is a solution of `U` if and only if `S ∈ 𝒮(A)`, `|S| = k`, and `setSum S = c(S) = α`. -/
theorem obs_YesNoD {U : DecodedEMBInstance} {A : SATInstance} {k α : ℕ}
    (hvalid : SATCodeValid A k α) (hcode : U.code = encSATCode (A, k, α))
    (hT : U.target = α) (hc : ∀ i ∈ groundSet A.numVars, U.weight i = i)
    (S : Finset ℕ) :
    U.IsSolution fSAT S ↔ S ∈ A.solutions ∧ S.card = k ∧ setSum S = α := by
  rw [DecodedEMBInstance.isSolution_iff, hcode, fSAT_matroid_encSATCode A k α hvalid, hT]
  have hbase_iff :
      (satMatroid A k α hvalid).IsBase (S : Set ℕ) ∧ ∑ e ∈ S, U.weight e = α ↔
      (inducedEMB A.numVars k α (lt_of_lt_of_le hvalid.1 hvalid.2.1) hvalid.1 hvalid.2.2.1
        A.solutions).IsSolution S := by
    rw [EMBInstance.isSolution_iff, inducedEMB_matroid, inducedEMB_weight, inducedEMB_target]
    refine and_congr_right fun hbase => ?_
    have hsub : S ⊆ groundSet A.numVars := by
      have hSE : (S : Set ℕ) ⊆ (satMatroid A k α hvalid).E := hbase.subset_ground
      rw [satMatroid_E] at hSE
      exact Finset.coe_subset.mp hSE
    have hsum : ∑ e ∈ S, U.weight e = ∑ e ∈ S, e :=
      Finset.sum_congr rfl fun e he => hc e (hsub he)
    rw [hsum]
    rfl
  rw [hbase_iff, inducedEMB_isSolution_iff (lt_of_lt_of_le hvalid.1 hvalid.2.1)
    hvalid.1 hvalid.2.1 hvalid.2.2.1 A.solutions S]
  constructor
  · rintro ⟨-, hmem, hcard, hsum⟩
    exact ⟨hmem, hcard, hsum⟩
  · rintro ⟨hmem, hcard, hsum⟩
    exact ⟨SATInstance.subset_groundSet_of_mem_solutions hmem, hmem, hcard, hsum⟩

theorem obs_YesNoD_isYes {U : DecodedEMBInstance} {A : SATInstance} {k α : ℕ}
    (hvalid : SATCodeValid A k α) (hcode : U.code = encSATCode (A, k, α))
    (hT : U.target = α) (hc : ∀ i ∈ groundSet A.numVars, U.weight i = i) :
    U.IsYes fSAT ↔ ∃ S ∈ A.solutions, S.card = k ∧ setSum S = α := by
  rw [DecodedEMBInstance.isYes_iff]
  exact exists_congr fun S => obs_YesNoD hvalid hcode hT hc S

end Papers.arxiv_2307_07773
