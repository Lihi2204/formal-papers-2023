module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nina Chiarelli, Clément Dallard, Andreas
   Darmann, Stefan Lendl, Martin Milanič, Peter Muršič, Ulrich Pferschy, "Minimizing Maximum
   Dissatisfaction in the Allocation of Indivisible Items under a Common Preference Graph",
   arXiv:2312.01804, https://arxiv.org/abs/2312.01804. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2312_01804.LenstraSolverDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeOptionPrimitives
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Polynomial-Time Certificates for Lenstra Linear Algebra and Euclid Subroutines

This module proves `ComputableInPolyTime` certificates for the encoding accessors, size-bound
lemmas, generic rational/integer range-sum combinators, clamped rational linear algebra
(`ratRREFClamped`, `ratDet`, `ratSolve`, `ratInv`, `ratNullVec`), and unimodular Euclidean
reduction (`euclid2Nat`, `euclid2Int`, `euclidUnimodular`) used by `lenstraDecider`.
-/

namespace Papers.arxiv_2312_01804

public section

open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Encoding Accessors and Bit-Length Size Bounds -/

/-- Encoding of `RatRREFState`. -/
@[expose]
def encRatRREFState : RatRREFState ↪ List Bool :=
  encPair (encList (encList encRat)) (encPair (encList (encPair encUnary encUnary)) encRat)

/-- Binary encoding of `EuclidNatState`. -/
@[expose]
def encEuclidNatState : EuclidNatState ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encNat
    (encPair encNat (encPair encNat encBool)))))

/-- Encoding of `UnimodState`. -/
@[expose]
def encUnimodState : UnimodState ↪ List Bool :=
  encPair (encList encIntBin) (encPair (encList (encList encIntBin)) (encList (encList encIntBin)))

/-- The `IntLinearSystem.numVars` field is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_intLinearSystem_numVars :
    ComputableInPolyTime IntLinearSystem.numVars encIntLinearSystem encUnary :=
  (fst encUnary _).comp (of_eq (f := fun s : IntLinearSystem => (s.numVars, s.rows))
    (encIn := encIntLinearSystem)
    (encOut := encPair encUnary (encList (encPair (encList encIntBin) encIntBin)))
    fun _ => rfl)

/-- The `IntLinearSystem.rows` field is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_intLinearSystem_rows :
    ComputableInPolyTime IntLinearSystem.rows encIntLinearSystem
      (encList (encPair (encList encIntBin) encIntBin)) :=
  (snd encUnary _).comp (of_eq (f := fun s : IntLinearSystem => (s.numVars, s.rows))
    (encIn := encIntLinearSystem)
    (encOut := encPair encUnary (encList (encPair (encList encIntBin) encIntBin)))
    fun _ => rfl)

/-- Constructing an `IntLinearSystem` from `(numVars, rows)` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_intLinearSystem_mk :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ × ℤ) => IntLinearSystem.mk p.1 p.2)
      (encPair encUnary (encList (encPair (encList encIntBin) encIntBin))) encIntLinearSystem :=
  of_eq fun _ => rfl

/-- Bit-length bound on an encoded integer vector passing `vecIntSizeOk`. -/
theorem length_encList_int_of_vecIntSizeOk {B C : ℕ} {v : List ℤ}
    (hlen : v.length ≤ C) (hok : vecIntSizeOk B v = true) :
    (encList encIntBin v).length ≤ C * (2 * (B + 1) + 1) := by
  have hall : ∀ z ∈ v, (encIntBin z).length ≤ B + 1 := fun z hz => by
    have h := (List.all_eq_true.mp hok) z hz
    simp only [intSizeOk_eq, decide_eq_true_eq] at h
    rw [length_encIntBin]; omega
  exact le_trans (length_encList_le encIntBin v hall) (Nat.mul_le_mul_right _ hlen)

/-- Bit-length bound on an encoded integer matrix passing `matIntSizeOk`. -/
theorem length_encList_int_of_matIntSizeOk {B R C : ℕ} {M : List (List ℤ)}
    (hR : M.length ≤ R) (hC : ∀ row ∈ M, row.length ≤ C) (hok : matIntSizeOk B M = true) :
    (encList (encList encIntBin) M).length ≤ R * (2 * (C * (2 * (B + 1) + 1)) + 1) := by
  have hall : ∀ row ∈ M, (encList encIntBin row).length ≤ C * (2 * (B + 1) + 1) := fun row hr =>
    length_encList_int_of_vecIntSizeOk (hC row hr) ((List.all_eq_true.mp hok) row hr)
  exact le_trans (length_encList_le (encList encIntBin) M hall) (Nat.mul_le_mul_right _ hR)

/-- Bit-length bound on an encoded rational matrix passing `matRatSizeOk`. -/
theorem length_encList_rat_of_matRatSizeOk {B R C : ℕ} {M : List (List ℚ)}
    (hR : M.length ≤ R) (hC : ∀ row ∈ M, row.length ≤ C) (hok : matRatSizeOk B M = true) :
    (encList (encList encRat) M).length ≤ R * (2 * (C * (2 * (3 * B + 3) + 1)) + 1) := by
  have hall : ∀ row ∈ M, (encList encRat row).length ≤ C * (2 * (3 * B + 3) + 1) := fun row hr => by
    have hrow_ok := (List.all_eq_true.mp hok) row hr
    have hq : ∀ q ∈ row, (encRat q).length ≤ 3 * B + 3 := fun q hqm => by
      have h := (List.all_eq_true.mp hrow_ok) q hqm
      simp only [ratSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq] at h
      rw [length_encRat]; omega
    exact le_trans (length_encList_le encRat row hq) (Nat.mul_le_mul_right _ (hC row hr))
  exact le_trans (length_encList_le (encList encRat) M hall) (Nat.mul_le_mul_right _ hR)

/-- Bit-length bound on an encoded `IntLinearSystem` passing `sysSizeOk`. -/
theorem length_encIntLinearSystem_of_sysSizeOk {B R V : ℕ} {sys : IntLinearSystem}
    (hok : sysSizeOk B R V sys = true) :
    (encIntLinearSystem sys).length ≤
      2 * V + 1 + R * (2 * (2 * (V * (2 * (B + 1) + 1)) + 1 + (B + 1)) + 1) := by
  simp only [sysSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨hv, hr⟩, hall⟩ := hok
  have hrow : ∀ r ∈ sys.rows,
      (encPair (encList encIntBin) encIntBin r).length ≤
        2 * (V * (2 * (B + 1) + 1)) + 1 + (B + 1) := fun r hrm => by
    obtain ⟨⟨hrl, hrz⟩, hr2⟩ := hall r hrm
    have h1 := length_encList_int_of_vecIntSizeOk hrl (List.all_eq_true.mpr hrz)
    simp only [intSizeOk_eq, decide_eq_true_eq] at hr2
    rw [length_encPair, length_encIntBin]; omega
  have hlist := le_trans (length_encList_le _ sys.rows hrow) (Nat.mul_le_mul_right _ hr)
  have hpair : (encIntLinearSystem sys).length =
      (encPair encUnary (encList (encPair (encList encIntBin) encIntBin))
        (sys.numVars, sys.rows)).length := rfl
  rw [hpair, length_encPair, encUnary_apply, List.length_replicate]
  dsimp only
  omega

/-- Maximum of numerator and denominator binary sizes of `q : ℚ`. -/
private def ratMaxBits (q : ℚ) : ℕ :=
  max q.num.natAbs.size q.den.size

private lemma ratMaxBits_add_le (a b : ℚ) :
    ratMaxBits (a + b) ≤ ratMaxBits a + ratMaxBits b + 1 := by
  dsimp only [ratMaxBits]
  have hnum : (a + b).num.natAbs.size ≤
      max a.num.natAbs.size a.den.size + max b.num.natAbs.size b.den.size + 1 := by
    have h1 := (Nat.size_le_size (Rat.natAbs_num_add_le a b)).trans (Nat.size_add_le_max _ _)
    have h2 : (a.num.natAbs * b.den).size ≤ a.num.natAbs.size + b.den.size := Nat.size_mul_le _ _
    have h3 : (b.num.natAbs * a.den).size ≤ b.num.natAbs.size + a.den.size := Nat.size_mul_le _ _
    omega
  have hden : (a + b).den.size ≤ a.den.size + b.den.size :=
    (Nat.size_le_size (Rat.den_add_le a b)).trans (Nat.size_mul_le _ _)
  omega

private lemma sum_length_le_encList {α : Type*} (enc : α ↪ List Bool) (L : List α) :
    (L.map fun a => (enc a).length).sum ≤ (encList enc L).length := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame]
    omega

/-- Left-fold sum of a list of rationals is computable in polynomial time. -/
theorem computableInPolyTime_ratListSum :
    ComputableInPolyTime (fun L : List ℚ => L.foldl (· + ·) 0) (encList encRat) encRat := by
  refine (foldl_spec (encA := encRat) (encB := encRat) (encL := encList encRat)
    (list := id) (init := fun _ => (0 : ℚ)) (step := (· + ·))
    id' (const 0) rat_add
    (fun _ consumed acc => ratMaxBits acc ≤ (consumed.map fun q => ratMaxBits q + 1).sum + 1)
    (fun _ => by simp [ratMaxBits])
    (fun _ consumed acc q _ hinv => by
      simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
        List.sum_nil, add_zero]
      have := ratMaxBits_add_le acc q
      omega)
    (size := fun L => 3 * (encList encRat L).length + 6)
    (((PolyBounded.const 3).mul .self).add (.const 6))
    (fun L consumed acc hpre hinv => by
      have hle_elem : ∀ q : ℚ, ratMaxBits q + 1 ≤ (encRat q).length := fun q => by
        dsimp only [ratMaxBits]; rw [length_encRat]; omega
      have hsum1 : (consumed.map fun q => ratMaxBits q + 1).sum ≤
          (consumed.map fun q => (encRat q).length).sum := by
        clear hinv hpre acc
        induction consumed with
        | nil => simp
        | cons q qs ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hle_elem q) ih
      have hsum2 : (consumed.map fun q => (encRat q).length).sum ≤ (encList encRat L).length :=
        le_trans (sum_length_le_encList encRat consumed)
          (length_encList_sublist encRat hpre.sublist)
      have hacc : (encRat acc).length ≤ 3 * ratMaxBits acc + 3 := by
        dsimp only [ratMaxBits]; rw [length_encRat]; omega
      omega)).1

/-- Uncurried option elimination combinator avoiding higher-order unification. -/
theorem optionElimWith {α β γ : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {encC : γ ↪ List Bool} {value : α → Option β} {fallback : α → γ} {body : α × β → γ}
    (hvalue : ComputableInPolyTime value encA (encOption encB))
    (hfallback : ComputableInPolyTime fallback encA encC)
    (hbody : ComputableInPolyTime body (encPair encA encB) encC) :
    ComputableInPolyTime (fun a => (value a).elim (fallback a) (fun b => body (a, b)))
      encA encC :=
  optionElimWithInput hvalue hfallback hbody

/-- Uniform polynomial-time certificate for summing `f (x, j)` over `j ∈ List.range (n x)`
in `ℚ`. -/
theorem computableInPolyTime_ratSumRange {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ × ℕ → ℚ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encRat) :
    ComputableInPolyTime
      (fun x => (List.range (n x)).foldl (fun acc j => acc + f (x, j)) 0) encIn encRat := by
  have h := computableInPolyTime_ratListSum.comp (mapWith hf id' (range.comp hn))
  refine h.of_enc_eq fun x => congrArg encRat ?_
  simp only [Function.comp_apply, List.foldl_map]

/-- Uniform polynomial-time certificate for summing `f (x, j)` over `j ∈ List.range (n x)`
in `ℤ`. -/
theorem computableInPolyTime_intSumRange {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {f : γ × ℕ → ℤ}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hf : ComputableInPolyTime f (encPair encIn encUnary) encIntBin) :
    ComputableInPolyTime
      (fun x => (List.range (n x)).foldl (fun acc j => acc + f (x, j)) 0) encIn encIntBin := by
  have h := intBin_sum.comp (mapWith hf id' (range.comp hn))
  refine h.of_enc_eq fun x => congrArg encIntBin ?_
  simp only [Function.comp_apply, List.sum_eq_foldl, List.foldl_map]

/-- Maximum of a unary list of naturals via left fold is computable in polynomial time. -/
private theorem computableInPolyTime_unaryMaxFold :
    ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.foldl max p.1)
      (encPair encUnary (encList encUnary)) encUnary := by
  refine (foldl_spec (encA := encUnary) (encB := encUnary) (encL := encList encUnary)
    (list := Prod.snd) (init := Prod.fst) (step := max)
    (snd _ _) (fst _ _) (unary_max' (fst _ _) (snd _ _))
    (fun p _ acc => acc ≤ (encPair encUnary (encList encUnary) p).length)
    (fun p => by
      rw [length_encPair, encUnary_apply, List.length_replicate]; omega)
    (fun p _ acc a hpre hinv => by
      have ha_mem : a ∈ p.2 := hpre.subset (by simp)
      have ha_le : a ≤ (encList encUnary p.2).length := by
        simpa [encUnary_apply, List.length_replicate] using
          SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
            p.2 a ha_mem
      have hr := length_le_encPair_right encUnary (encList encUnary) p
      exact max_le hinv (le_trans ha_le hr))
    (size := fun p => (encPair encUnary (encList encUnary) p).length)
    .self
    (fun _ _ acc _ hinv => by simpa [encUnary_apply, List.length_replicate] using hinv)).1

/-- `maxSysBits` is computable in polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_maxSysBits :
    ComputableInPolyTime maxSysBits encIntLinearSystem encUnary := by
  let encRow := encPair (encList encIntBin) encIntBin
  let encQ := encPair encUnary encRow
  have hrowMax : ComputableInPolyTime
      (fun q : ℕ × (List ℤ × ℤ) =>
        max (q.2.1.foldl (fun m z => max m z.natAbs.size) q.1) q.2.2.natAbs.size)
      encQ encUnary := by
    have hmap : ComputableInPolyTime
        (fun q : ℕ × (List ℤ × ℤ) => q.2.1.map fun z => z.natAbs.size)
        encQ (encList encUnary) :=
      mapWith (binary_size.comp (intBin_natAbs.comp (snd encQ encIntBin)))
        id' ((fst (encList encIntBin) encIntBin).comp (snd encUnary encRow))
    have hfold : ComputableInPolyTime
        (fun q : ℕ × (List ℤ × ℤ) => q.2.1.foldl (fun m z => max m z.natAbs.size) q.1)
        encQ encUnary := by
      refine (computableInPolyTime_unaryMaxFold.comp ((fst encUnary encRow).prod hmap)).of_enc_eq
        fun q => congrArg encUnary ?_
      simp only [Function.comp_apply, List.foldl_map]
    exact unary_max' hfold
      (binary_size.comp (intBin_natAbs.comp ((snd (encList encIntBin) encIntBin).comp
        (snd encUnary encRow))))
  refine (foldl_spec (encA := encRow) (encB := encUnary) (encL := encList encRow)
    (list := IntLinearSystem.rows) (init := fun _ => 1)
    (step := fun acc r => max (r.1.foldl (fun m z => max m z.natAbs.size) acc) r.2.natAbs.size)
    computableInPolyTime_intLinearSystem_rows (const 1) hrowMax
    (fun sys _ acc => acc ≤ (encIntLinearSystem sys).length + 1)
    (fun _ => by omega)
    (fun sys _ acc r hpre hinv => by
      have hr_mem : r ∈ sys.rows := hpre.subset (by simp)
      have hr_len : (encPair (encList encIntBin) encIntBin r).length ≤
          (encIntLinearSystem sys).length := by
        have h1 := SizedListEncoding.length_elem_le (encA := encRow) (encL := encList encRow)
          sys.rows r hr_mem
        have h2 := length_le_encPair_right encUnary (encList encRow) (sys.numVars, sys.rows)
        exact le_trans h1 h2
      have hr2_le : r.2.natAbs.size ≤ (encIntLinearSystem sys).length + 1 := by
        have h1 := length_le_encPair_right (encList encIntBin) encIntBin r
        rw [length_encIntBin] at h1; omega
      have hfold_le : ∀ (zs : List ℤ) (a : ℕ),
          a ≤ (encIntLinearSystem sys).length + 1 →
          (∀ z ∈ zs, z.natAbs.size ≤ (encIntLinearSystem sys).length + 1) →
          zs.foldl (fun m z => max m z.natAbs.size) a ≤ (encIntLinearSystem sys).length + 1 := by
        intro zs
        induction zs with
        | nil => intro a ha _; exact ha
        | cons z tl ih =>
          intro a ha hall
          exact ih (max a z.natAbs.size) (max_le ha (hall z List.mem_cons_self))
            (fun w hw => hall w (List.mem_cons_of_mem _ hw))
      have hzs : ∀ z ∈ r.1, z.natAbs.size ≤ (encIntLinearSystem sys).length + 1 := fun z hz => by
        have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
          r.1 z hz
        have h2 := length_le_encPair_left (encList encIntBin) encIntBin r
        rw [length_encIntBin] at h1; omega
      exact max_le (hfold_le r.1 acc hinv hzs) hr2_le)
    (size := fun sys => (encIntLinearSystem sys).length + 1)
    (PolyBounded.self.add (.const 1))
    (fun _ _ acc _ hinv => by simpa [encUnary_apply, List.length_replicate] using hinv)).1

section SizePredsAndLinAlg

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool
  encIntLinearSystem

/-- Polynomial-time `intSizeOk` predicate on `(B, z)` with unary `B` and binary `z`. -/
@[fun_prop]
theorem computableInPolyTime_intSizeOk :
    ComputableInPolyTime (fun p : ℕ × ℤ => intSizeOk p.1 p.2)
      (encPair encUnary encIntBin) encBool :=
  (unary_le' (binary_size.comp (intBin_natAbs.comp (snd encUnary encIntBin)))
    (fst encUnary encIntBin)).of_enc_eq fun _ => rfl

/-- Polynomial-time `ratSizeOk` predicate on `(B, q)` with unary `B` and binary `q`. -/
@[fun_prop]
theorem computableInPolyTime_ratSizeOk :
    ComputableInPolyTime (fun p : ℕ × ℚ => ratSizeOk p.1 p.2)
      (encPair encUnary encRat) encBool :=
  (bool_and'
    (unary_le' (binary_size.comp (intBin_natAbs.comp (rat_num.comp (snd encUnary encRat))))
      (fst encUnary encRat))
    (unary_le' (binary_size.comp (rat_den.comp (snd encUnary encRat)))
      (fst encUnary encRat))).of_enc_eq fun _ => rfl

/-- Polynomial-time `vecIntSizeOk` predicate. -/
@[fun_prop]
theorem computableInPolyTime_vecIntSizeOk :
    ComputableInPolyTime (fun p : ℕ × List ℤ => vecIntSizeOk p.1 p.2)
      (encPair encUnary (encList encIntBin)) encBool :=
  (allWith computableInPolyTime_intSizeOk
    (fst encUnary (encList encIntBin)) (snd encUnary (encList encIntBin))).of_enc_eq fun _ => rfl

/-- Polynomial-time `matIntSizeOk` predicate. -/
@[fun_prop]
theorem computableInPolyTime_matIntSizeOk :
    ComputableInPolyTime (fun p : ℕ × List (List ℤ) => matIntSizeOk p.1 p.2)
      (encPair encUnary (encList (encList encIntBin))) encBool :=
  (allWith computableInPolyTime_vecIntSizeOk
    (fst encUnary (encList (encList encIntBin)))
    (snd encUnary (encList (encList encIntBin)))).of_enc_eq fun _ => rfl

/-- Polynomial-time `matRatSizeOk` predicate. -/
@[fun_prop]
theorem computableInPolyTime_matRatSizeOk :
    ComputableInPolyTime (fun p : ℕ × List (List ℚ) => matRatSizeOk p.1 p.2)
      (encPair encUnary (encList (encList encRat))) encBool := by
  have hrow : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2.all (ratSizeOk p.1))
      (encPair encUnary (encList encRat)) encBool :=
    allWith computableInPolyTime_ratSizeOk (fst encUnary (encList encRat))
      (snd encUnary (encList encRat))
  exact (allWith hrow (fst encUnary (encList (encList encRat)))
    (snd encUnary (encList (encList encRat)))).of_enc_eq fun _ => rfl

/-- Polynomial-time `sysSizeOk` predicate. -/
@[fun_prop]
theorem computableInPolyTime_sysSizeOk :
    ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × IntLinearSystem =>
      sysSizeOk p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) encUnary) encIntLinearSystem) encBool := by
  let encP := encPair (encPair (encPair encUnary encUnary) encUnary) encIntLinearSystem
  let encRow := encPair (encList encIntBin) encIntBin
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × IntLinearSystem => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encUnary).comp (fst _ _))
  have hR : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × IntLinearSystem => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encUnary).comp (fst _ _))
  have hV : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × IntLinearSystem => p.1.2)
      encP encUnary := (snd _ encUnary).comp (fst _ _)
  have hsys : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × IntLinearSystem => p.2)
      encP encIntLinearSystem := snd _ _
  have h1 := unary_le' (computableInPolyTime_intLinearSystem_numVars.comp hsys) hV
  have h2 := unary_le' ((length_list encRow).comp
    (computableInPolyTime_intLinearSystem_rows.comp hsys)) hR
  have hrowCheck : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List ℤ × ℤ) =>
        decide (q.2.1.length ≤ q.1.2) && q.2.1.all (intSizeOk q.1.1) && intSizeOk q.1.1 q.2.2)
      (encPair (encPair encUnary encUnary) encRow) encBool := by
    let encQ := encPair (encPair encUnary encUnary) encRow
    have qB : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List ℤ × ℤ) => q.1.1) encQ encUnary :=
      (fst encUnary encUnary).comp (fst _ _)
    have qV : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List ℤ × ℤ) => q.1.2) encQ encUnary :=
      (snd encUnary encUnary).comp (fst _ _)
    have q1 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List ℤ × ℤ) => q.2.1)
        encQ (encList encIntBin) := (fst (encList encIntBin) encIntBin).comp (snd _ _)
    have q2 : ComputableInPolyTime (fun q : (ℕ × ℕ) × (List ℤ × ℤ) => q.2.2) encQ encIntBin :=
      (snd (encList encIntBin) encIntBin).comp (snd _ _)
    exact bool_and'
      (bool_and' (unary_le' ((length_list encIntBin).comp q1) qV)
        (computableInPolyTime_vecIntSizeOk.comp (qB.prod q1)))
      (computableInPolyTime_intSizeOk.comp (qB.prod q2))
  have h3 := allWith hrowCheck (hB.prod hV) (computableInPolyTime_intLinearSystem_rows.comp hsys)
  exact (bool_and' (bool_and' h1 h2) h3).of_enc_eq fun _ => rfl

/-! ### Polynomial-Time Rational Linear Algebra (`ratRREFClamped`, `ratDet`, `ratSolve`) -/

/-- `ratRREFColStep` is computable in polynomial time. -/
theorem computableInPolyTime_ratRREFColStep :
    ComputableInPolyTime (fun p : RatRREFState × ℕ => ratRREFColStep p.1 p.2)
      (encPair encRatRREFState encUnary) encRatRREFState := by
  let encP := encPair encRatRREFState encUnary
  let encMat := encList (encList encRat)
  let encPiv := encList (encPair encUnary encUnary)
  have hmat : ComputableInPolyTime (fun p : RatRREFState × ℕ => p.1.1) encP encMat :=
    (fst encMat _).comp (fst encRatRREFState encUnary)
  have hpiv : ComputableInPolyTime (fun p : RatRREFState × ℕ => p.1.2.1) encP encPiv :=
    (fst encPiv encRat).comp ((snd encMat _).comp (fst encRatRREFState encUnary))
  have hdet : ComputableInPolyTime (fun p : RatRREFState × ℕ => p.1.2.2) encP encRat :=
    (snd encPiv encRat).comp ((snd encMat _).comp (fst encRatRREFState encUnary))
  have hcol : ComputableInPolyTime (fun p : RatRREFState × ℕ => p.2) encP encUnary :=
    snd encRatRREFState encUnary
  have hfindTest : ComputableInPolyTime
      (fun q : (RatRREFState × ℕ) × ℕ =>
        !(q.1.1.2.1.any fun prc => prc.1 == q.2) &&
          !decide ((q.1.1.1.getD q.2 []).getD q.1.2 0 = 0))
      (encPair encP encUnary) encBool := by
    have hany := anyWith (unary_beq (fst encUnary encUnary |>.comp (snd encUnary _))
        (fst encUnary (encPair encUnary encUnary)))
      (snd encP encUnary) (hpiv.comp (fst encP encUnary))
    have hent := listGetDWithInput
      (listGetDWithInput (hmat.comp (fst encP encUnary)) (snd encP encUnary) [])
      (hcol.comp (fst encP encUnary)) 0
    exact bool_and' (bool_not.comp hany) (bool_not.comp (rat_isZero' hent))
  have hfind := findWith hfindTest id' (range.comp ((length_list (encList encRat)).comp hmat))
  have hnone : ComputableInPolyTime (fun p : RatRREFState × ℕ => (p.1.1, p.1.2.1, (0 : ℚ)))
      encP encRatRREFState := hmat.prod (hpiv.prod (const 0))
  have hsome : ComputableInPolyTime
      (fun q : (RatRREFState × ℕ) × ℕ =>
        let pr := q.2
        let piv := (q.1.1.1.getD pr []).getD q.1.2 0
        let pRow := (q.1.1.1.getD pr []).map fun x => x / piv
        let mat' := (List.range q.1.1.1.length).map fun i =>
          if i == pr then pRow
          else
            let row := q.1.1.1.getD i []
            let f := row.getD q.1.2 0
            (List.range row.length).map fun j => row.getD j 0 - f * pRow.getD j 0
        (mat', q.1.1.2.1 ++ [(pr, q.1.2)], q.1.1.2.2 * piv))
      (encPair encP encUnary) encRatRREFState := by
    let encQ := encPair encP encUnary
    have hm := hmat.comp (fst encP encUnary)
    have hpv := hpiv.comp (fst encP encUnary)
    have hdt := hdet.comp (fst encP encUnary)
    have hc := hcol.comp (fst encP encUnary)
    have hpr : ComputableInPolyTime (fun q : (RatRREFState × ℕ) × ℕ => q.2) encQ encUnary :=
      snd encP encUnary
    have hpivVal := listGetDWithInput (listGetDWithInput hm hpr []) hc 0
    have hpRow : ComputableInPolyTime
        (fun q : (RatRREFState × ℕ) × ℕ =>
          (q.1.1.1.getD q.2 []).map fun x => x / (q.1.1.1.getD q.2 []).getD q.1.2 0)
        encQ (encList encRat) :=
      mapWith (rat_div' (snd encRat encRat) (fst encRat encRat)) hpivVal
        (listGetDWithInput hm hpr [])
    have hrowStep : ComputableInPolyTime
        (fun r : ((RatRREFState × ℕ) × ℕ) × ℕ =>
          let pr := r.1.2
          let piv := (r.1.1.1.1.getD pr []).getD r.1.1.2 0
          let pRow := (r.1.1.1.1.getD pr []).map fun x => x / piv
          if r.2 == pr then pRow
          else
            let row := r.1.1.1.1.getD r.2 []
            let f := row.getD r.1.1.2 0
            (List.range row.length).map fun j => row.getD j 0 - f * pRow.getD j 0)
        (encPair encQ encUnary) (encList encRat) := by
      let encR := encPair encQ encUnary
      have hcond := unary_beq (snd encQ encUnary) (hpr.comp (fst encQ encUnary))
      have hrow := listGetDWithInput (hm.comp (fst encQ encUnary)) (snd encQ encUnary) []
      have hf := listGetDWithInput hrow (hc.comp (fst encQ encUnary)) 0
      have hpR := hpRow.comp (fst encQ encUnary)
      have helse := mapWith
        (rat_sub'
          (listGetDWithInput (hrow.comp (fst encR encUnary)) (snd encR encUnary) 0)
          (rat_mul' (hf.comp (fst encR encUnary))
            (listGetDWithInput (hpR.comp (fst encR encUnary)) (snd encR encUnary) 0)))
        id' (range.comp ((length_list encRat).comp hrow))
      exact hcond.ite hpR helse
    have hmat' := mapWith hrowStep id' (range.comp ((length_list (encList encRat)).comp hm))
    have hpiv' := (listAppend (encPair encUnary encUnary)).comp
      (hpv.prod ((cons (encPair encUnary encUnary)).comp ((hpr.prod hc).prod (const []))))
    exact hmat'.prod (hpiv'.prod (rat_mul' hdt hpivVal))
  have h := optionElimWith hfind hnone hsome
  refine h.of_enc_eq fun p => congrArg encRatRREFState ?_
  rw [ratRREFColStep_eq]
  dsimp only [Option.elim, Function.comp_apply, id_eq]
  cases (List.range p.1.1.length).find? fun r =>
      !(p.1.2.1.any fun prc => prc.1 == r) && !decide ((p.1.1.getD r []).getD p.2 0 = 0) <;>
    rfl

/-- `ratRREFColStepClamped` is computable in polynomial time. -/
theorem computableInPolyTime_ratRREFColStepClamped :
    ComputableInPolyTime
      (fun p : (ℕ × RatRREFState) × ℕ => ratRREFColStepClamped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encRatRREFState) encUnary) encRatRREFState := by
  let encP := encPair (encPair encUnary encRatRREFState) encUnary
  let encMat := encList (encList encRat)
  let encPiv := encList (encPair encUnary encUnary)
  have hB : ComputableInPolyTime (fun p : (ℕ × RatRREFState) × ℕ => p.1.1) encP encUnary :=
    (fst encUnary encRatRREFState).comp (fst _ encUnary)
  have hst : ComputableInPolyTime (fun p : (ℕ × RatRREFState) × ℕ => p.1.2) encP encRatRREFState :=
    (snd encUnary encRatRREFState).comp (fst _ encUnary)
  have hst' := computableInPolyTime_ratRREFColStep.comp (hst.prod (snd _ encUnary))
  have hok1 := bool_and'
    (computableInPolyTime_matRatSizeOk.comp (hB.prod ((fst encMat _).comp hst)))
    (computableInPolyTime_ratSizeOk.comp
      (hB.prod ((snd encPiv encRat).comp ((snd encMat _).comp hst))))
  have hok2 := bool_and'
    (computableInPolyTime_matRatSizeOk.comp (hB.prod ((fst encMat _).comp hst')))
    (computableInPolyTime_ratSizeOk.comp
      (hB.prod ((snd encPiv encRat).comp ((snd encMat _).comp hst'))))
  exact (hok1.ite (hok2.ite hst' hst) hst).of_enc_eq fun _ => rfl

end SizePredsAndLinAlg

/-- `ratRREFClamped` is computable in polynomial time. -/
theorem computableInPolyTime_ratRREFClamped :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) => ratRREFClamped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) encRatRREFState := by
  let encIn := encPair (encPair encUnary encUnary) (encList (encList encRat))
  let bound (p : (ℕ × ℕ) × List (List ℚ)) : ℕ :=
    let B := p.1.1
    let C := p.1.2
    let R := p.2.length
    let W := (encList (encList encRat) p.2).length
    2 * (R * (2 * (W * (2 * (3 * B + 3) + 1)) + 1) + W) + 1 +
      (2 * (C * (2 * (2 * R + 1 + C) + 1)) + 1 + (3 * B + 6))
  have hbound_pb : PolyBounded (fun p => (encIn p).length) bound := by
    have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.1) encIn encUnary :=
      (fst _ _).comp (fst _ _)
    have hC : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.2) encIn encUnary :=
      (snd _ _).comp (fst _ _)
    have hR : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.2.length)
        encIn encUnary := (length_list _).comp (snd _ _)
    have hW : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × List (List ℚ) => (encList (encList encRat) p.2).length)
        encIn encUnary := (encoding_length _).comp (snd _ _)
    have hb_comp : ComputableInPolyTime bound encIn encUnary := by
      dsimp only [bound]
      refine unary_add' (unary_add' (unary_mul' (const 2) (unary_add' ?_ hW)) (const 1))
        (unary_add' (unary_add' (unary_mul' (const 2) ?_) (const 1))
          (unary_add' (unary_mul' (const 3) hB) (const 6)))
      · exact unary_mul' hR (unary_add' (unary_mul' (const 2)
          (unary_mul' hW (unary_add' (unary_mul' (const 2)
            (unary_add' (unary_mul' (const 3) hB) (const 3))) (const 1)))) (const 1))
      · exact unary_mul' hC (unary_add' (unary_mul' (const 2)
          (unary_add' (unary_add' (unary_mul' (const 2) hR) (const 1)) hC)) (const 1))
    exact hb_comp.polyBounded
  have hstep_pres : ∀ (p : (ℕ × ℕ) × List (List ℚ)) (consumed : List ℕ) (st : RatRREFState)
      (col : ℕ), consumed ++ [col] <+: List.range p.1.2 →
      (st.1.length = p.2.length ∧
        (∀ row ∈ st.1, row.length ≤ (encList (encList encRat) p.2).length) ∧
        st.2.1.length ≤ consumed.length ∧
        (∀ prc ∈ st.2.1, prc.1 ≤ p.2.length ∧ prc.2 ≤ p.1.2) ∧
        (st = (p.2, [], 1) ∨ (matRatSizeOk p.1.1 st.1 = true ∧ ratSizeOk p.1.1 st.2.2 = true))) →
      let st' := ratRREFColStepClamped p.1.1 st col
      st'.1.length = p.2.length ∧
        (∀ row ∈ st'.1, row.length ≤ (encList (encList encRat) p.2).length) ∧
        st'.2.1.length ≤ (consumed ++ [col]).length ∧
        (∀ prc ∈ st'.2.1, prc.1 ≤ p.2.length ∧ prc.2 ≤ p.1.2) ∧
        (st' = (p.2, [], 1) ∨
          (matRatSizeOk p.1.1 st'.1 = true ∧ ratSizeOk p.1.1 st'.2.2 = true)) := by
    intro p consumed st col hpre ⟨hlen, hrowl, hpivl, hpivb, hsz⟩
    have hcol_lt : col < p.1.2 := List.mem_range.mp (hpre.subset (by simp))
    rw [ratRREFColStepClamped_eq]; dsimp only
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true] at h2
      rw [ratRREFColStep_eq]; dsimp only
      cases hfind : (List.range st.1.length).find? fun r =>
          !(st.2.1.any fun prc => prc.1 == r) && !decide ((st.1.getD r []).getD col 0 = 0) with
      | none =>
        simp only [List.length_append, List.length_singleton]
        refine ⟨hlen, hrowl, by omega, hpivb, Or.inr ?_⟩
        rw [ratRREFColStep_eq] at h2; dsimp only at h2; rw [hfind] at h2; exact h2
      | some pr =>
        have hpr_lt : pr < st.1.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
        refine ⟨by simp [hlen], fun row hrm => ?_, by simp; omega, fun prc hpm => ?_, Or.inr ?_⟩
        · simp only [List.mem_map, List.mem_range] at hrm
          obtain ⟨i, hi, rfl⟩ := hrm
          split_ifs
          · simp only [List.length_map]
            rw [List.getD_eq_getElem _ _ hpr_lt]
            exact hrowl _ (List.getElem_mem hpr_lt)
          · simp only [List.length_map, List.length_range]
            rw [List.getD_eq_getElem _ _ hi]
            exact hrowl _ (List.getElem_mem hi)
        · simp only [List.mem_append, List.mem_singleton] at hpm
          rcases hpm with hp1 | rfl
          · exact hpivb prc hp1
          · exact ⟨by omega, by omega⟩
        · rw [ratRREFColStep_eq] at h2; dsimp only at h2; rw [hfind] at h2; exact h2
    · exact ⟨hlen, hrowl, by simp; omega, hpivb, hsz⟩
    · exact ⟨hlen, hrowl, by simp; omega, hpivb, hsz⟩
  refine (foldlWith_spec (encA := encUnary) (encB := encRatRREFState) (encL := encList encUnary)
    (encP := encUnary)
    (par := fun p : (ℕ × ℕ) × List (List ℚ) => p.1.1)
    (list := fun p => List.range p.1.2)
    (init := fun p => (p.2, [], (1 : ℚ)))
    (step := ratRREFColStepClamped)
    ((fst _ _).comp (fst _ _)) (range.comp ((snd _ _).comp (fst _ _)))
    ((snd _ _).prod ((const []).prod (const 1)))
    computableInPolyTime_ratRREFColStepClamped
    (fun p consumed st =>
      st.1.length = p.2.length ∧
      (∀ row ∈ st.1, row.length ≤ (encList (encList encRat) p.2).length) ∧
      st.2.1.length ≤ consumed.length ∧
      (∀ prc ∈ st.2.1, prc.1 ≤ p.2.length ∧ prc.2 ≤ p.1.2) ∧
      (st = (p.2, [], 1) ∨ (matRatSizeOk p.1.1 st.1 = true ∧ ratSizeOk p.1.1 st.2.2 = true)))
    (fun p => ⟨rfl, fun row hrm => by
      have h1 := SizedListEncoding.length_elem_le (encA := encList encRat)
        (encL := encList (encList encRat)) p.2 row hrm
      have h2 := SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) row
      exact le_trans h2 h1,
      le_rfl, fun _ h => by simp at h, Or.inl rfl⟩)
    hstep_pres hbound_pb
    (fun p consumed st hpre ⟨hlen, hrowl, hpivl, hpivb, hsz⟩ => by
      have hcl : consumed.length ≤ p.1.2 := by
        simpa [List.length_range] using hpre.length_le
      have hpiv_len : (encList (encPair encUnary encUnary) st.2.1).length ≤
          p.1.2 * (2 * (2 * p.2.length + 1 + p.1.2) + 1) := by
        have hall : ∀ prc ∈ st.2.1,
            (encPair encUnary encUnary prc).length ≤ 2 * p.2.length + 1 + p.1.2 := fun prc hp => by
          have ⟨h1, h2⟩ := hpivb prc hp
          rw [length_encPair, encUnary_apply, encUnary_apply, List.length_replicate,
            List.length_replicate]
          omega
        exact le_trans (length_encList_le _ st.2.1 hall) (Nat.mul_le_mul_right _ (by omega))
      dsimp only [encRatRREFState, bound]
      rw [length_encPair, length_encPair]
      rcases hsz with rfl | ⟨hm, hd⟩
      · have h1 : (encRat (1 : ℚ)).length = 6 := by
          rw [length_encRat]; decide
        have hnil : (encList (encPair encUnary encUnary) []).length = 0 := by simp
        dsimp only
        rw [h1, hnil]; omega
      · have hm_len := length_encList_rat_of_matRatSizeOk (le_of_eq hlen) hrowl hm
        have hd_len : (encRat st.2.2).length ≤ 3 * p.1.1 + 3 := by
          simp only [ratSizeOk_eq, Bool.and_eq_true, decide_eq_true_eq] at hd
          rw [length_encRat]; omega
        omega)).1

/-- `listPermSign` is computable in polynomial time. -/
theorem computableInPolyTime_listPermSign :
    ComputableInPolyTime listPermSign (encList encUnary) encRat := by
  let encL := encList encUnary
  have hcnt : ComputableInPolyTime
      (fun q : List ℕ × ℕ =>
        (List.range q.1.length).countP fun b =>
          decide (q.2 < b) && decide (q.1.getD b 0 < q.1.getD q.2 0))
      (encPair encL encUnary) encUnary := by
    let encQ := encPair encL encUnary
    have htest : ComputableInPolyTime
        (fun r : (List ℕ × ℕ) × ℕ =>
          decide (r.1.2 < r.2) && decide (r.1.1.getD r.2 0 < r.1.1.getD r.1.2 0))
        (encPair encQ encUnary) encBool := by
      have hL : ComputableInPolyTime (fun r : (List ℕ × ℕ) × ℕ => r.1.1)
          (encPair encQ encUnary) encL := (fst encL encUnary).comp (fst encQ encUnary)
      have ha : ComputableInPolyTime (fun r : (List ℕ × ℕ) × ℕ => r.1.2)
          (encPair encQ encUnary) encUnary := (snd encL encUnary).comp (fst encQ encUnary)
      have hb : ComputableInPolyTime (fun r : (List ℕ × ℕ) × ℕ => r.2)
          (encPair encQ encUnary) encUnary := snd encQ encUnary
      exact bool_and' (unary_lt' ha hb)
        (unary_lt' (listGetDWithInput hL hb 0) (listGetDWithInput hL ha 0))
    exact countPWith htest id' (range.comp ((length_list encUnary).comp (fst encL encUnary)))
  have hinvs : ComputableInPolyTime
      (fun L : List ℕ =>
        (List.range L.length).foldl (fun acc a =>
          acc + (List.range L.length).countP fun b =>
            decide (a < b) && decide (L.getD b 0 < L.getD a 0)) 0)
      encL encUnary := by
    have hstep : ComputableInPolyTime
        (fun q : (List ℕ × ℕ) × ℕ =>
          q.1.2 + (List.range q.1.1.length).countP fun b =>
            decide (q.2 < b) && decide (q.1.1.getD b 0 < q.1.1.getD q.2 0))
        (encPair (encPair encL encUnary) encUnary) encUnary :=
      unary_add' ((snd encL encUnary).comp (fst _ encUnary))
        (hcnt.comp (((fst encL encUnary).comp (fst _ encUnary)).prod (snd _ encUnary)))
    exact foldlWith_of_bounded_growth (encA := encUnary) (encB := encUnary)
      (encL := encL) (encP := encL)
      (par := id) (list := fun L => List.range L.length) (init := fun _ => 0)
      (step := fun L acc a => acc + (List.range L.length).countP fun b =>
        decide (a < b) && decide (L.getD b 0 < L.getD a 0))
      id' (range.comp (length_list encUnary)) (const 0) hstep
      (growth := fun L => L.length) (length_list encUnary).polyBounded
      (fun L acc a _ => by
        simp only [encUnary_apply, List.length_replicate, id_eq]
        have hle : ((List.range L.length).countP fun b =>
            decide (a < b) && decide (L.getD b 0 < L.getD a 0)) ≤ L.length := by
          have h := List.countP_le_length (l := List.range L.length)
            (p := fun b => decide (a < b) && decide (L.getD b 0 < L.getD a 0))
          rwa [List.length_range] at h
        omega)
  exact ((unary_beq (unary_mod' hinvs (const 2)) (const 0)).ite (const (1 : ℚ))
    (const (-1))).of_enc_eq fun _ => rfl

section HighLevelLinAlg

attribute [local irreducible] encRat encIntBin encNat encUnary encList encPair encOption encBool

/-- `ratDet` is computable in polynomial time. -/
theorem computableInPolyTime_ratDet :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => ratDet p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat))) encRat := by
  let encP := encPair (encPair encUnary encUnary) (encList (encList encRat))
  let encPiv := encList (encPair encUnary encUnary)
  have hst := computableInPolyTime_ratRREFClamped
  have hpiv : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) => (ratRREFClamped p.1.1 p.1.2 p.2).2.1)
      encP encPiv := (fst encPiv encRat).comp ((snd (encList (encList encRat)) _).comp hst)
  have hdet : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List (List ℚ) => (ratRREFClamped p.1.1 p.1.2 p.2).2.2)
      encP encRat := (snd encPiv encRat).comp ((snd (encList (encList encRat)) _).comp hst)
  have hcond := unary_beq ((length_list (encPair encUnary encUnary)).comp hpiv)
    ((snd encUnary encUnary).comp (fst _ _))
  have hsign := computableInPolyTime_listPermSign.comp
    (mapWith ((fst encUnary encUnary).comp (snd encBool (encPair encUnary encUnary)))
      (const true) hpiv)
  exact (hcond.ite (rat_mul' hsign hdet) (const 0)).of_enc_eq fun p => congrArg encRat (by
    rfl)

/-- `ratSolve` is computable in polynomial time. -/
theorem computableInPolyTime_ratSolve :
    ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List (List ℚ)) × List ℚ => ratSolve p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encUnary encUnary) (encList (encList encRat))) (encList encRat))
      (encOption (encList encRat)) := by
  let encMat := encList (encList encRat)
  let encPiv := encList (encPair encUnary encUnary)
  let encP := encPair (encPair (encPair encUnary encUnary) encMat) (encList encRat)
  have hB : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List ℚ => p.1.1.1)
      encP encUnary := (fst encUnary encUnary).comp ((fst _ encMat).comp (fst _ (encList encRat)))
  have hp : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List ℚ => p.1.1.2)
      encP encUnary := (snd encUnary encUnary).comp ((fst _ encMat).comp (fst _ (encList encRat)))
  have hM : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List ℚ => p.1.2)
      encP encMat := (snd _ encMat).comp (fst _ (encList encRat))
  have hb : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (List ℚ)) × List ℚ => p.2)
      encP (encList encRat) := snd _ (encList encRat)
  have haugRow : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List (List ℚ)) × List ℚ) × ℕ =>
        ((List.range q.1.1.1.2).map fun j => (q.1.1.2.getD q.2 []).getD j 0) ++ [q.1.2.getD q.2 0])
      (encPair encP encUnary) (encList encRat) := by
    let encQ := encPair encP encUnary
    have hrow := mapWith
      (listGetDWithInput (fst (encList encRat) encUnary) (snd (encList encRat) encUnary) 0)
      (listGetDWithInput (hM.comp (fst encP encUnary)) (snd encP encUnary) [])
      (range.comp (hp.comp (fst encP encUnary)))
    have hbi := listGetDWithInput (hb.comp (fst encP encUnary)) (snd encP encUnary) 0
    exact (listAppend encRat).comp (hrow.prod ((cons encRat).comp (hbi.prod (const []))))
  have haug := mapWith haugRow id' (range.comp hp)
  have hst := computableInPolyTime_ratRREFClamped.comp ((hB.prod hp).prod haug)
  have hmat := (fst encMat _).comp hst
  have hpivs := (fst encPiv encRat).comp ((snd encMat _).comp hst)
  have hcond := unary_beq ((length_list (encPair encUnary encUnary)).comp hpivs) hp
  have hcolVal : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List (List ℚ)) × List ℚ) × ℕ =>
        let aug := (List.range q.1.1.1.2).map fun i =>
          ((List.range q.1.1.1.2).map fun j => (q.1.1.2.getD i []).getD j 0) ++ [q.1.2.getD i 0]
        let st := ratRREFClamped q.1.1.1.1 q.1.1.1.2 aug
        match st.2.1.find? fun prc => prc.2 == q.2 with
        | some (pr, _) => (st.1.getD pr []).getD q.1.1.1.2 0
        | none => 0)
      (encPair encP encUnary) encRat := by
    let encQ := encPair encP encUnary
    have hfind := findWith
      (unary_beq ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
        (fst encUnary (encPair encUnary encUnary)))
      (snd encP encUnary) (hpivs.comp (fst encP encUnary))
    have hbody := optionElimWith hfind (const (0 : ℚ))
      (listGetDWithInput
        (listGetDWithInput (hmat.comp ((fst encP encUnary).comp (fst encQ _)))
          ((fst encUnary encUnary).comp (snd encQ _)) [])
        (hp.comp ((fst encP encUnary).comp (fst encQ _))) 0)
    refine hbody.of_enc_eq fun q => congrArg encRat ?_
    dsimp only [Function.comp_apply]
    cases (ratRREFClamped q.1.1.1.1 q.1.1.1.2 _).2.1.find? (fun prc => prc.2 == q.2) <;> rfl
  have hsol := mapWith hcolVal id' (range.comp hp)
  exact (hcond.ite ((optionSome (encList encRat)).comp hsol) (const none)).of_enc_eq fun p =>
    congrArg (encOption (encList encRat)) rfl

/-- `ratInv` is computable in polynomial time. -/
theorem computableInPolyTime_ratInv :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => ratInv p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat)))
      (encOption (encList (encList encRat))) := by
  let encMat := encList (encList encRat)
  let encPiv := encList (encPair encUnary encUnary)
  let encP := encPair (encPair encUnary encUnary) encMat
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst _ encMat)
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst _ encMat)
  have hM : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.2) encP encMat :=
    snd _ encMat
  have haugRow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℚ)) × ℕ =>
        ((List.range q.1.1.2).map fun j => (q.1.2.getD q.2 []).getD j 0) ++
        ((List.range q.1.1.2).map fun j => if q.2 == j then (1 : ℚ) else 0))
      (encPair encP encUnary) (encList encRat) := by
    have hleft := mapWith
      (listGetDWithInput (fst (encList encRat) encUnary) (snd (encList encRat) encUnary) 0)
      (listGetDWithInput (hM.comp (fst encP encUnary)) (snd encP encUnary) [])
      (range.comp (hp.comp (fst encP encUnary)))
    have hright := mapWith
      ((unary_beq (fst encUnary encUnary) (snd encUnary encUnary)).ite
        (const (encOut := encRat) (1 : ℚ)) (const (encOut := encRat) (0 : ℚ)))
      (snd encP encUnary) (range.comp (hp.comp (fst encP encUnary)))
    exact (listAppend encRat).comp (hleft.prod hright)
  have haug := mapWith haugRow id' (range.comp hp)
  have hst := computableInPolyTime_ratRREFClamped.comp ((hB.prod hp).prod haug)
  have hmat := (fst encMat _).comp hst
  have hpivs := (fst encPiv encRat).comp ((snd encMat _).comp hst)
  have hcond := unary_beq ((length_list (encPair encUnary encUnary)).comp hpivs) hp
  have hcolRow : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℚ)) × ℕ =>
        let aug := (List.range q.1.1.2).map fun i =>
          ((List.range q.1.1.2).map fun j => (q.1.2.getD i []).getD j 0) ++
          ((List.range q.1.1.2).map fun j => if i == j then (1 : ℚ) else 0)
        let st := ratRREFClamped q.1.1.1 q.1.1.2 aug
        match st.2.1.find? fun prc => prc.2 == q.2 with
        | some (pr, _) => (List.range q.1.1.2).map fun j => (st.1.getD pr []).getD (q.1.1.2 + j) 0
        | none => List.replicate q.1.1.2 0)
      (encPair encP encUnary) (encList encRat) := by
    let encQ := encPair encP encUnary
    have hfind := findWith
      (unary_beq ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
        (fst encUnary (encPair encUnary encUnary)))
      (snd encP encUnary) (hpivs.comp (fst encP encUnary))
    have hnone := replicate (encA := encRat) (hp.comp (fst encP encUnary))
      (const (encOut := encRat) (0 : ℚ))
    have hsome := mapWith
      (listGetDWithInput (fst (encPair (encList encRat) encUnary) encUnary |>.fst')
        (unary_add' (fst (encPair (encList encRat) encUnary) encUnary |>.snd')
          (snd (encPair (encList encRat) encUnary) encUnary)) 0)
      ((listGetDWithInput (hmat.comp ((fst encP encUnary).comp (fst encQ _)))
          ((fst encUnary encUnary).comp (snd encQ _)) []).prod
        (hp.comp ((fst encP encUnary).comp (fst encQ _))))
      (range.comp (hp.comp ((fst encP encUnary).comp (fst encQ _))))
    have hbody := optionElimWith hfind hnone hsome
    refine hbody.of_enc_eq fun q => congrArg (encList encRat) ?_
    dsimp only [Function.comp_apply]
    cases (ratRREFClamped q.1.1.1 q.1.1.2 _).2.1.find? (fun prc => prc.2 == q.2) <;> rfl
  have hinv := mapWith hcolRow id' (range.comp hp)
  exact (hcond.ite ((optionSome encMat).comp hinv) (const none)).of_enc_eq fun p =>
    congrArg (encOption encMat) rfl

/-- `ratNullVec` is computable in polynomial time. -/
theorem computableInPolyTime_ratNullVec :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => ratNullVec p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) (encList (encList encRat)))
      (encOption (encList encIntBin)) := by
  let encMat := encList (encList encRat)
  let encPiv := encList (encPair encUnary encUnary)
  let encP := encPair (encPair encUnary encUnary) encMat
  have hB : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.1) encP encUnary :=
    (fst encUnary encUnary).comp (fst _ encMat)
  have hp : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.1.2) encP encUnary :=
    (snd encUnary encUnary).comp (fst _ encMat)
  have hD : ComputableInPolyTime (fun p : (ℕ × ℕ) × List (List ℚ) => p.2) encP encMat :=
    snd _ encMat
  have hrectRow : ComputableInPolyTime
      (fun q : ℕ × List ℚ => (List.range q.1).map fun j => q.2.getD j 0)
      (encPair encUnary (encList encRat)) (encList encRat) :=
    mapWith (listGetDWithInput (fst (encList encRat) encUnary) (snd (encList encRat) encUnary) 0)
      (snd encUnary (encList encRat)) (range.comp (fst encUnary (encList encRat)))
  have hrect := mapWith hrectRow hp hD
  have hst := computableInPolyTime_ratRREFClamped.comp ((hB.prod hp).prod hrect)
  have hmat := (fst encMat _).comp hst
  have hpivs := (fst encPiv encRat).comp ((snd encMat _).comp hst)
  have hfindFree := findWith
    (bool_not.comp (anyWith
      (unary_beq ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
        (fst encUnary (encPair encUnary encUnary)))
      (snd encPiv encUnary) (fst encPiv encUnary)))
    hpivs (range.comp hp)
  have hsome : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × List (List ℚ)) × ℕ =>
        let n := q.1.1.2
        let rect := q.1.2.map fun row => (List.range n).map fun j => row.getD j 0
        let st := ratRREFClamped q.1.1.1 n rect
        let c₀ := q.2
        let w : List ℚ := (List.range n).map fun col =>
          if col == c₀ then 1
          else
            match st.2.1.find? fun prc => prc.2 == col with
            | some (pr, _) => -((st.1.getD pr []).getD c₀ 0)
            | none => 0
        let denProd : ℤ := w.foldl (fun acc x => acc * (x.den : ℤ)) 1
        some (w.map fun x => x.num * (denProd / (x.den : ℤ))))
      (encPair encP encUnary) (encOption (encList encIntBin)) := by
    let encQ := encPair encP encUnary
    have hwCol : ComputableInPolyTime
        (fun r : (((ℕ × ℕ) × List (List ℚ)) × ℕ) × ℕ =>
          let n := r.1.1.1.2
          let rect := r.1.1.2.map fun row => (List.range n).map fun j => row.getD j 0
          let st := ratRREFClamped r.1.1.1.1 n rect
          if r.2 == r.1.2 then (1 : ℚ)
          else
            match st.2.1.find? fun prc => prc.2 == r.2 with
            | some (pr, _) => -((st.1.getD pr []).getD r.1.2 0)
            | none => 0)
        (encPair encQ encUnary) encRat := by
      let encR := encPair encQ encUnary
      have hcond := unary_beq (snd encQ encUnary) ((snd encP encUnary).comp (fst encQ encUnary))
      have hfind := findWith
        (unary_beq ((snd encUnary encUnary).comp (snd encUnary (encPair encUnary encUnary)))
          (fst encUnary (encPair encUnary encUnary)))
        (snd encQ encUnary) (hpivs.comp ((fst encP encUnary).comp (fst encQ encUnary)))
      have helse := optionElimWith hfind (const (0 : ℚ))
        (rat_neg' (listGetDWithInput
          (listGetDWithInput
            (hmat.comp ((fst encP encUnary).comp ((fst encQ encUnary).comp (fst encR _))))
            ((fst encUnary encUnary).comp (snd encR _)) [])
          ((snd encP encUnary).comp ((fst encQ encUnary).comp (fst encR _))) 0))
      refine (hcond.ite (const (1 : ℚ)) helse).of_enc_eq fun r => congrArg encRat ?_
      dsimp only [Function.comp_apply]
      by_cases heq : (r.2 == r.1.2) = true
      · simp [heq]
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        cases (ratRREFClamped r.1.1.1.1 r.1.1.1.2 _).2.1.find? (fun prc => prc.2 == r.2) <;> rfl
    have hw := mapWith hwCol id' (range.comp (hp.comp (fst encP encUnary)))
    have hdenProd : ComputableInPolyTime
        (fun q : ((ℕ × ℕ) × List (List ℚ)) × ℕ =>
          let n := q.1.1.2
          let rect := q.1.2.map fun row => (List.range n).map fun j => row.getD j 0
          let st := ratRREFClamped q.1.1.1 n rect
          let w : List ℚ := (List.range n).map fun col =>
            if col == q.2 then 1
            else
              match st.2.1.find? fun prc => prc.2 == col with
              | some (pr, _) => -((st.1.getD pr []).getD q.2 0)
              | none => 0
          w.foldl (fun acc x => acc * (x.den : ℤ)) 1)
        encQ encIntBin := by
      have hdens := mapWith (intBin_natCast.comp (rat_den.comp (snd encBool encRat)))
        (const true) hw
      refine (intBin_prod.comp hdens).of_enc_eq fun q => congrArg encIntBin ?_
      simp only [Function.comp_apply, List.prod_eq_foldl, List.foldl_map]
    have hvec := mapWith
      (intBin_mul' (rat_num.comp (snd encIntBin encRat))
        (intBin_div' (fst encIntBin encRat)
          (intBin_natCast.comp (rat_den.comp (snd encIntBin encRat)))))
      hdenProd hw
    exact (optionSome (encList encIntBin)).comp hvec
  have h := optionElimWith hfindFree (const none) hsome
  refine h.of_enc_eq fun p => congrArg (encOption (encList encIntBin)) ?_
  rw [ratNullVec_eq]
  dsimp only [Function.comp_apply]
  cases hfree : (List.range p.1.2).find? fun c =>
      !((ratRREFClamped p.1.1 p.1.2
        (p.2.map fun row => (List.range p.1.2).map fun j => row.getD j 0)).2.1.any fun prc =>
        prc.2 == c) with
  | none => rfl
  | some c₀ => rfl

end HighLevelLinAlg

/-! ### Polynomial-Time Unimodular Euclidean Reduction (`euclid2Nat`, `euclidUnimodular`) -/

section EuclidStep

attribute [local irreducible] encIntBin encNat encUnary encList encPair encBool

/-- `euclid2NatStep` is computable in polynomial time. -/
theorem computableInPolyTime_euclid2NatStep :
    ComputableInPolyTime (fun p : EuclidNatState × ℕ => euclid2NatStep p.1 p.2)
      (encPair encEuclidNatState encUnary) encEuclidNatState := by
  let encP := encPair encEuclidNatState encUnary
  have hr0 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.1) encP encNat :=
    (fst encNat _).comp (fst encEuclidNatState encUnary)
  have hr1 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.1) encP encNat :=
    (fst encNat _).comp ((snd encNat _).comp (fst encEuclidNatState encUnary))
  have hs0 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.2.1) encP encNat :=
    (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp (fst encEuclidNatState encUnary)))
  have hs1 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.2.2.1) encP encNat :=
    (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
      (fst encEuclidNatState encUnary))))
  have ht0 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.2.2.2.1) encP encNat :=
    (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
      ((snd encNat _).comp (fst encEuclidNatState encUnary)))))
  have ht1 : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.2.2.2.2.1) encP encNat :=
    (fst encNat encBool).comp ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
      ((snd encNat _).comp ((snd encNat _).comp (fst encEuclidNatState encUnary))))))
  have hpar : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.2.2.2.2.2) encP encBool :=
    (snd encNat encBool).comp ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
      ((snd encNat _).comp ((snd encNat _).comp (fst encEuclidNatState encUnary))))))
  have hzero : ComputableInPolyTime (fun p : EuclidNatState × ℕ => p.1.2.1 == 0) encP encBool :=
    (binary_le' hr1 (const 0)).of_enc_eq fun p => congrArg encBool (by cases p.1.2.1 <;> rfl)
  have hq := binary_div' hr0 hr1
  have hr2 := binary_mod' hr0 hr1
  have hstep : ComputableInPolyTime
      (fun p : EuclidNatState × ℕ =>
        (p.1.2.1, p.1.1 % p.1.2.1, p.1.2.2.2.1, p.1.2.2.1 + (p.1.1 / p.1.2.1) * p.1.2.2.2.1,
          p.1.2.2.2.2.2.1, p.1.2.2.2.2.1 + (p.1.1 / p.1.2.1) * p.1.2.2.2.2.2.1,
          !p.1.2.2.2.2.2.2))
      encP encEuclidNatState :=
    hr1.prod (hr2.prod (hs1.prod ((binary_add' hs0 (binary_mul' hq hs1)).prod
      (ht1.prod ((binary_add' ht0 (binary_mul' hq ht1)).prod (bool_not.comp hpar))))))
  exact (hzero.ite (fst encEuclidNatState encUnary) hstep).of_enc_eq fun p =>
    congrArg encEuclidNatState (by
      rcases p with ⟨⟨r0, r1, s0, s1, t0, t1, par⟩, n⟩
      rfl)

end EuclidStep

/-- `euclid2Nat` is computable in polynomial time. -/
theorem computableInPolyTime_euclid2Nat :
    ComputableInPolyTime (fun p : ℕ × ℕ => euclid2Nat p.1 p.2)
      (encPair encNat encNat)
      (encPair encNat (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin)))) := by
  let encP := encPair encNat encNat
  have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encP encNat := fst encNat encNat
  have hb : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encP encNat := snd encNat encNat
  have hfuel : ComputableInPolyTime (fun p : ℕ × ℕ => p.1.size + p.2.size + 2) encP encUnary :=
    unary_add' (unary_add' (binary_size.comp ha) (binary_size.comp hb)) (const 2)
  have hinit : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1, p.2, 1, 0, 0, 1, false))
      encP encEuclidNatState :=
    ha.prod (hb.prod ((const 1).prod ((const 0).prod ((const 0).prod ((const 1).prod
      (const false))))))
  have hfold : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.range (p.1.size + p.2.size + 2)).foldl euclid2NatStep (p.1, p.2, 1, 0, 0, 1, false))
      encP encEuclidNatState := by
    refine foldl' (encA := encUnary) (encB := encEuclidNatState) (encL := encList encUnary)
      (range.comp hfuel) hinit computableInPolyTime_euclid2NatStep
      (B := fun p => 15 * (encP p).length + 30)
      (((PolyBounded.const 15).mul .self).add (.const 30))
      (fun p i hi => by
        rw [List.length_range] at hi
        rw [List.take_range, min_eq_left hi]
        obtain ⟨hr0, hr1, hs0, hs1, ht0, ht1⟩ := euclid2Nat_fold_bound p.1 p.2 i
        have ha_s : p.1.size ≤ (encP p).length := by
          have := length_le_encPair_left encNat encNat p
          rwa [encNat_apply, Nat.size_eq_bits_len] at this
        have hb_s : p.2.size ≤ (encP p).length := by
          have := length_le_encPair_right encNat encNat p
          rwa [encNat_apply, Nat.size_eq_bits_len] at this
        have hmax_ab : (max p.1 p.2).size ≤ (encP p).length := by
          rcases le_total p.1 p.2 with h | h
          · rw [max_eq_right h]; exact hb_s
          · rw [max_eq_left h]; exact ha_s
        have hmax_1a : (max 1 p.1).size ≤ (encP p).length + 1 := by
          rcases le_total 1 p.1 with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; simp
        have hmax_1b : (max 1 p.2).size ≤ (encP p).length + 1 := by
          rcases le_total 1 p.2 with h | h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; simp
        have hr0s := le_trans (Nat.size_le_size hr0) hmax_ab
        have hr1s := le_trans (Nat.size_le_size hr1) hmax_ab
        have hs0s := le_trans (Nat.size_le_size hs0) hmax_1b
        have hs1s := le_trans (Nat.size_le_size hs1) hmax_1b
        have ht0s := le_trans (Nat.size_le_size ht0) hmax_1a
        have ht1s := le_trans (Nat.size_le_size ht1) hmax_1a
        dsimp only [encEuclidNatState]
        simp only [length_encPair, encNat_apply, encBool_apply, List.length_singleton,
          Nat.size_eq_bits_len]
        omega)
  have hr0 := (fst encNat _).comp hfold
  have hs0 := (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hfold))
  have hs1 := (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
    ((snd encNat _).comp hfold)))
  have ht0 := (fst encNat _).comp ((snd encNat _).comp ((snd encNat _).comp
    ((snd encNat _).comp ((snd encNat _).comp hfold))))
  have ht1 := (fst encNat encBool).comp ((snd encNat _).comp ((snd encNat _).comp
    ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hfold)))))
  have hpar := (snd encNat encBool).comp ((snd encNat _).comp ((snd encNat _).comp
    ((snd encNat _).comp ((snd encNat _).comp ((snd encNat _).comp hfold)))))
  have hsgn : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        if ((List.range (p.1.size + p.2.size + 2)).foldl euclid2NatStep
          (p.1, p.2, 1, 0, 0, 1, false)).2.2.2.2.2.2 then (-1 : ℤ) else 1)
      encP encIntBin := hpar.ite (const (-1 : ℤ)) (const (1 : ℤ))
  have hres := hr0.prod
    ((intBin_mul' hsgn (intBin_natCast.comp hs0)).prod
      ((intBin_neg.comp (intBin_mul' hsgn (intBin_natCast.comp ht0))).prod
        ((intBin_neg.comp (intBin_natCast.comp hs1)).prod (intBin_natCast.comp ht1))))
  exact hres.of_enc_eq fun _ => rfl

section EuclidUnimodStep

attribute [local irreducible] encIntBin encNat encUnary encList encPair encBool

/-- `euclid2Int` is computable in polynomial time. -/
theorem computableInPolyTime_euclid2Int :
    ComputableInPolyTime (fun p : ℤ × ℤ => euclid2Int p.1 p.2)
      (encPair encIntBin encIntBin)
      (encPair encIntBin
        (encPair encIntBin (encPair encIntBin (encPair encIntBin encIntBin)))) := by
  let encP := encPair encIntBin encIntBin
  have he := computableInPolyTime_euclid2Nat.comp
    ((intBin_natAbs.comp (fst encIntBin encIntBin)).prod
      (intBin_natAbs.comp (snd encIntBin encIntBin)))
  have hg := intBin_natCast.comp ((fst encNat _).comp he)
  have hs0 := (fst encIntBin _).comp ((snd encNat _).comp he)
  have ht0 := (fst encIntBin _).comp ((snd encIntBin _).comp ((snd encNat _).comp he))
  have hu0 := (fst encIntBin encIntBin).comp ((snd encIntBin _).comp
    ((snd encIntBin _).comp ((snd encNat _).comp he)))
  have hv0 := (snd encIntBin encIntBin).comp ((snd encIntBin _).comp
    ((snd encIntBin _).comp ((snd encNat _).comp he)))
  have hsa : ComputableInPolyTime (fun p : ℤ × ℤ => if p.1 < 0 then (-1 : ℤ) else 1)
      encP encIntBin :=
    ((intBin_isNeg.comp (fst encIntBin encIntBin)).ite (const (-1 : ℤ)) (const (1 : ℤ))).of_enc_eq
      fun p => congrArg encIntBin (by by_cases h : p.1 < 0 <;> simp [h])
  have hsb : ComputableInPolyTime (fun p : ℤ × ℤ => if p.2 < 0 then (-1 : ℤ) else 1)
      encP encIntBin :=
    ((intBin_isNeg.comp (snd encIntBin encIntBin)).ite (const (-1 : ℤ)) (const (1 : ℤ))).of_enc_eq
      fun p => congrArg encIntBin (by by_cases h : p.2 < 0 <;> simp [h])
  have hres := hg.prod ((intBin_mul' hsa hs0).prod ((intBin_mul' hsb ht0).prod
    ((intBin_mul' hsb hu0).prod (intBin_mul' hsa hv0))))
  exact hres.of_enc_eq fun _ => rfl

/-- `euclidUnimodularStep` is computable in polynomial time. -/
theorem computableInPolyTime_euclidUnimodularStep :
    ComputableInPolyTime
      (fun p : (ℕ × UnimodState) × ℕ => euclidUnimodularStep p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnimodState) encUnary) encUnimodState := by
  let encMat := encList (encList encIntBin)
  let encP := encPair (encPair encUnary encUnimodState) encUnary
  have hp : ComputableInPolyTime (fun p : (ℕ × UnimodState) × ℕ => p.1.1) encP encUnary :=
    (fst encUnary encUnimodState).comp (fst _ encUnary)
  have hst : ComputableInPolyTime (fun p : (ℕ × UnimodState) × ℕ => p.1.2) encP encUnimodState :=
    (snd encUnary encUnimodState).comp (fst _ encUnary)
  have hcur := (fst (encList encIntBin) _).comp hst
  have hU := (fst encMat encMat).comp ((snd (encList encIntBin) _).comp hst)
  have hUinv := (snd encMat encMat).comp ((snd (encList encIntBin) _).comp hst)
  have hi : ComputableInPolyTime (fun p : (ℕ × UnimodState) × ℕ => p.2) encP encUnary :=
    snd _ encUnary
  have hpm1 := unary_sub' hp (const 1)
  have ha := listGetDWithInput hcur hpm1 (0 : ℤ)
  have hb := listGetDWithInput hcur hi (0 : ℤ)
  have hzero := bool_and' (intBin_isZero.comp ha) (intBin_isZero.comp hb)
  have he := computableInPolyTime_euclid2Int.comp (ha.prod hb)
  have hg := (fst encIntBin _).comp he
  have hs := (fst encIntBin _).comp ((snd encIntBin _).comp he)
  have ht := (fst encIntBin _).comp ((snd encIntBin _).comp ((snd encIntBin _).comp he))
  have hu := (fst encIntBin encIntBin).comp ((snd encIntBin _).comp
    ((snd encIntBin _).comp ((snd encIntBin _).comp he)))
  have hv := (snd encIntBin encIntBin).comp ((snd encIntBin _).comp
    ((snd encIntBin _).comp ((snd encIntBin _).comp he)))
  have hcur' := mapWith
    ((unary_beq (snd encP encUnary) (hpm1.comp (fst encP encUnary))).ite
      (hg.comp (fst encP encUnary))
      ((unary_beq (snd encP encUnary) (hi.comp (fst encP encUnary))).ite (const (0 : ℤ))
        (listGetDWithInput (hcur.comp (fst encP encUnary)) (snd encP encUnary) 0)))
    id' (range.comp hp)
  have hUrow : ComputableInPolyTime
      (fun q : ((ℕ × UnimodState) × ℕ) × ℕ =>
        let (_, s, t, u, v) := euclid2Int (q.1.1.2.1.getD (q.1.1.1 - 1) 0) (q.1.1.2.1.getD q.1.2 0)
        let row := q.1.1.2.2.1.getD q.2 []
        let up := row.getD (q.1.1.1 - 1) 0
        let ui := row.getD q.1.2 0
        (List.range q.1.1.1).map fun c =>
          if c == q.1.1.1 - 1 then s * up + t * ui
          else if c == q.1.2 then u * up + v * ui
          else row.getD c 0)
      (encPair encP encUnary) (encList encIntBin) := by
    let encQ := encPair encP encUnary
    have hrow := listGetDWithInput (hU.comp (fst encP encUnary)) (snd encP encUnary) []
    have hup := listGetDWithInput hrow (hpm1.comp (fst encP encUnary)) (0 : ℤ)
    have hui := listGetDWithInput hrow (hi.comp (fst encP encUnary)) (0 : ℤ)
    have hv1 := intBin_add'
      (intBin_mul' (hs.comp (fst encP encUnary)) hup)
      (intBin_mul' (ht.comp (fst encP encUnary)) hui)
    have hv2 := intBin_add'
      (intBin_mul' (hu.comp (fst encP encUnary)) hup)
      (intBin_mul' (hv.comp (fst encP encUnary)) hui)
    exact mapWith
      ((unary_beq (snd encQ encUnary)
        (hpm1.comp ((fst encP encUnary).comp (fst encQ encUnary)))).ite
        (hv1.comp (fst encQ encUnary))
        ((unary_beq (snd encQ encUnary)
          (hi.comp ((fst encP encUnary).comp (fst encQ encUnary)))).ite
          (hv2.comp (fst encQ encUnary))
          (listGetDWithInput (hrow.comp (fst encQ encUnary)) (snd encQ encUnary) 0)))
      id' (range.comp (hp.comp (fst encP encUnary)))
  have hU' := mapWith hUrow id' (range.comp hp)
  have hrowP := listGetDWithInput hUinv hpm1 []
  have hrowI := listGetDWithInput hUinv hi []
  have hUinvRow : ComputableInPolyTime
      (fun q : ((ℕ × UnimodState) × ℕ) × ℕ =>
        let (_, s, t, u, v) := euclid2Int (q.1.1.2.1.getD (q.1.1.1 - 1) 0) (q.1.1.2.1.getD q.1.2 0)
        let rowP := q.1.1.2.2.2.getD (q.1.1.1 - 1) []
        let rowI := q.1.1.2.2.2.getD q.1.2 []
        if q.2 == q.1.1.1 - 1 then
          (List.range q.1.1.1).map fun c => v * rowP.getD c 0 - u * rowI.getD c 0
        else if q.2 == q.1.2 then
          (List.range q.1.1.1).map fun c => -t * rowP.getD c 0 + s * rowI.getD c 0
        else
          (List.range q.1.1.1).map fun c => (q.1.1.2.2.2.getD q.2 []).getD c 0)
      (encPair encP encUnary) (encList encIntBin) := by
    let encQ := encPair encP encUnary
    have hc1 := unary_beq (snd encP encUnary) (hpm1.comp (fst encP encUnary))
    have hc2 := unary_beq (snd encP encUnary) (hi.comp (fst encP encUnary))
    have hb1 := mapWith
      (intBin_sub'
        (intBin_mul' (hv.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          (listGetDWithInput (hrowP.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (snd encQ encUnary) 0))
        (intBin_mul' (hu.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          (listGetDWithInput (hrowI.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (snd encQ encUnary) 0)))
      id' (range.comp (hp.comp (fst encP encUnary)))
    have hb2 := mapWith
      (intBin_add'
        (intBin_mul' (intBin_neg.comp (ht.comp ((fst encP encUnary).comp (fst encQ encUnary))))
          (listGetDWithInput (hrowP.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (snd encQ encUnary) 0))
        (intBin_mul' (hs.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          (listGetDWithInput (hrowI.comp ((fst encP encUnary).comp (fst encQ encUnary)))
            (snd encQ encUnary) 0)))
      id' (range.comp (hp.comp (fst encP encUnary)))
    have hb3 := mapWith
      (listGetDWithInput
        (listGetDWithInput (hUinv.comp ((fst encP encUnary).comp (fst encQ encUnary)))
          ((snd encP encUnary).comp (fst encQ encUnary)) [])
        (snd encQ encUnary) 0)
      id' (range.comp (hp.comp (fst encP encUnary)))
    exact hc1.ite hb1 (hc2.ite hb2 hb3)
  have hUinv' := mapWith hUinvRow id' (range.comp hp)
  exact (hzero.ite hst (hcur'.prod (hU'.prod hUinv'))).of_enc_eq fun p =>
    congrArg encUnimodState (by
      rcases p with ⟨⟨n, cur, U, Uinv⟩, i⟩
      rw [euclidUnimodularStep_eq]
      dsimp only [Function.comp_apply]
      have h0 : (decide (cur.getD (n - 1) 0 = 0) && decide (cur.getD i 0 = 0)) =
          ((cur.getD (n - 1) 0 == 0) && (cur.getD i 0 == 0)) := by
        apply Bool.eq_iff_iff.mpr; simp
      simp only [h0])

end EuclidUnimodStep

/-- `euclidUnimodular` is computable in polynomial time. -/
theorem computableInPolyTime_euclidUnimodular :
    ComputableInPolyTime (fun p : ℕ × List ℤ => euclidUnimodular p.1 p.2)
      (encPair encUnary (encList encIntBin))
      (encPair (encList (encList encIntBin))
        (encPair (encList (encList encIntBin)) encIntBin)) := by
  let encP := encPair encUnary (encList encIntBin)
  have hp : ComputableInPolyTime (fun p : ℕ × List ℤ => p.1) encP encUnary :=
    fst encUnary (encList encIntBin)
  have hh : ComputableInPolyTime (fun p : ℕ × List ℤ => p.2) encP (encList encIntBin) :=
    snd encUnary (encList encIntBin)
  have hcur0 := mapWith
    (listGetDWithInput (fst (encList encIntBin) encUnary) (snd (encList encIntBin) encUnary) 0)
    hh (range.comp hp)
  have hidRow : ComputableInPolyTime
      (fun q : ℕ × ℕ => (List.range q.1).map fun c => if q.2 == c then (1 : ℤ) else 0)
      (encPair encUnary encUnary) (encList encIntBin) :=
    mapWith
      ((unary_beq (fst encUnary encUnary) (snd encUnary encUnary)).ite (const (1 : ℤ)) (const 0))
      (snd encUnary encUnary) (range.comp (fst encUnary encUnary))
  have hid := mapWith hidRow hp (range.comp hp)
  have hfold : ComputableInPolyTime
      (fun p : ℕ × List ℤ =>
        let cur0 := (List.range p.1).map fun j => p.2.getD j 0
        let idMat := (List.range p.1).map fun r =>
          (List.range p.1).map fun c => if r == c then (1 : ℤ) else 0
        (List.range (p.1 - 1)).foldl (euclidUnimodularStep p.1) (cur0, idMat, idMat))
      encP encUnimodState := by
    let B (p : ℕ × List ℤ) : ℕ :=
      let L := (encP p).length
      2 * (L * (2 * (L + 2) + 1)) + 1 +
        3 * (L * (2 * (L * (2 * (L * (L + 2) + 2) + 1)) + 1)) + 10
    have hB_pb : PolyBounded (fun p => (encP p).length) B := by
      have hL : PolyBounded (fun p => (encP p).length) (fun p => (encP p).length) := .self
      dsimp only [B]
      refine (((((PolyBounded.const 2).mul (hL.mul (((PolyBounded.const 2).mul
        (hL.add (.const 2))).add (.const 1)))).add (.const 1)).add
        ((PolyBounded.const 3).mul (hL.mul (((PolyBounded.const 2).mul
          (hL.mul (((PolyBounded.const 2).mul
            ((hL.mul (hL.add (.const 2))).add (.const 2))).add (.const 1)))).add (.const 1))))).add
        (.const 10))
    refine foldlWith (encA := encUnary) (encB := encUnimodState) (encL := encList encUnary)
      (encP := encUnary)
      hp (range.comp (unary_sub' hp (const 1))) (hcur0.prod (hid.prod hid))
      computableInPolyTime_euclidUnimodularStep hB_pb ?_
    intro p k hk
    rw [List.length_range] at hk
    rw [List.take_range, min_eq_left hk]
    set L := (encP p).length
    have hL_eq : L = (encPair encUnary (encList encIntBin) p).length := rfl
    have hp_le : p.1 ≤ L := by
      have h1 := length_le_encPair_left encUnary (encList encIntBin) p
      rw [encUnary_apply, List.length_replicate] at h1
      omega
    let H := 2 ^ L
    have hH1 : 1 ≤ H := Nat.one_le_two_pow
    have hh_le : ∀ j : Fin p.1, (p.2.getD j.val 0).natAbs ≤ H := fun j => by
      by_cases hj : j.val < p.2.length
      · rw [List.getD_eq_getElem _ _ hj]
        have h1 := SizedListEncoding.length_elem_le (encA := encIntBin) (encL := encList encIntBin)
          p.2 _ (List.getElem_mem hj)
        have h2 := length_le_encPair_right encUnary (encList encIntBin) p
        rw [length_encIntBin] at h1
        exact le_trans (Nat.le_of_lt (Nat.lt_size_self _))
          (Nat.pow_le_pow_right (by omega) (by omega))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]; simp [H]
    obtain ⟨hcl, hcb, hUl, hUb, hUil, hUib⟩ := euclidUnimodular_fold_bound p.2 hk hH1 hh_le
    set st := (List.range k).foldl (euclidUnimodularStep p.1)
      ((List.range p.1).map fun j => p.2.getD j 0,
       (List.range p.1).map fun r => (List.range p.1).map fun c => if r == c then (1 : ℤ) else 0,
       (List.range p.1).map fun r => (List.range p.1).map fun c => if r == c then (1 : ℤ) else 0)
    have hpow_sz : ∀ {n : ℕ}, n ≤ (2 * H) ^ k → n.size ≤ L * (L + 2) + 1 := fun {n} hn => by
      have h1 : (2 * H) ^ k ≤ 2 ^ (L * (L + 1)) := by
        calc (2 * H) ^ k = (2 ^ (L + 1)) ^ k := by dsimp only [H]; rw [pow_succ']
          _ = 2 ^ ((L + 1) * k) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ ((L + 1) * L) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (by omega))
          _ = 2 ^ (L * (L + 1)) := by rw [mul_comm]
      have h2 := Nat.size_le_size (le_trans hn h1)
      rw [Nat.size_pow] at h2
      have : L * (L + 1) ≤ L * (L + 2) := Nat.mul_le_mul_left L (by omega)
      omega
    have hH_sz : ∀ {n : ℕ}, n ≤ H → n.size ≤ L + 1 := fun {n} hn => by
      have h := Nat.size_le_size hn
      rw [Nat.size_pow] at h; omega
    have hcur_len : (encList encIntBin st.1).length ≤ L * (2 * (L + 2) + 1) := by
      have hall : ∀ x ∈ st.1, (encIntBin x).length ≤ L + 2 := fun x hx => by
        rw [length_encIntBin]; have := hH_sz (hcb x hx); omega
      exact le_trans (length_encList_le encIntBin _ hall) (Nat.mul_le_mul_right _ (by omega))
    have hmat_len : ∀ (M : List (List ℤ)), M.length = p.1 →
        (∀ row ∈ M, row.length = p.1 ∧ ∀ x ∈ row, x.natAbs ≤ (2 * H) ^ k) →
        (encList (encList encIntBin) M).length ≤
          L * (2 * (L * (2 * (L * (L + 2) + 2) + 1)) + 1) := fun M hMl hMb => by
      have hrows : ∀ row ∈ M, (encList encIntBin row).length ≤
          L * (2 * (L * (L + 2) + 2) + 1) := fun row hrm => by
        have ⟨hrl, hrx⟩ := hMb row hrm
        have hxs : ∀ x ∈ row, (encIntBin x).length ≤ L * (L + 2) + 2 := fun x hx => by
          rw [length_encIntBin]; have := hpow_sz (hrx x hx); omega
        exact le_trans (length_encList_le encIntBin row hxs) (Nat.mul_le_mul_right _ (by omega))
      exact le_trans (length_encList_le (encList encIntBin) M hrows)
        (Nat.mul_le_mul_right _ (by omega))
    have hU_len := hmat_len st.2.1 hUl hUb
    have hUi_len := hmat_len st.2.2 hUil hUib
    have hL_def : (encP p).length = L := rfl
    dsimp only [encUnimodState, B]
    simp only [hL_def]
    rw [length_encPair, length_encPair]
    omega
  have hres := ((fst (encList (encList encIntBin)) _).comp
      ((snd (encList encIntBin) _).comp hfold)).prod
    (((snd (encList (encList encIntBin)) _).comp ((snd (encList encIntBin) _).comp hfold)).prod
      (listGetDWithInput ((fst (encList encIntBin) _).comp hfold)
        (unary_sub' hp (const 1)) (0 : ℤ)))
  exact hres.of_enc_eq fun _ => rfl

end

end Papers.arxiv_2312_01804
