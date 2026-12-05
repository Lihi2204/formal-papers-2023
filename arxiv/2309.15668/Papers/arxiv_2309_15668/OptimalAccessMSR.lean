module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghua Li, Maximilien Gadouleau, Jiaojiao
   Wang, Dabin Zheng, "A New Centralized Multi-Node Repair Scheme of MSR codes with
   Error-Correcting Capability", arXiv:2309.15668 (v1), https://arxiv.org/abs/2309.15668.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_15668.DiagonalMSR
public import Papers.arxiv_2309_15668.PermutationBlocks
public import Mathlib.FieldTheory.Finite.GaloisField

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Optimal-Access MSR Codes from Weighted Cyclic-Shift Permutation Blocks

Formalization of the second half of Section IV (*MSR Codes with the UER $(h, d)$-Optimal Access
Property*, `MSR_CEM2.tex:488-693`) of Shenghua Li, Maximilien Gadouleau, Jiaojiao Wang, and Dabin
Zheng, *"A New Centralized Multi-Node Repair Scheme of MSR codes with Error-Correcting Capability"*
(`arXiv:2309.15668v1`), proved under standard Lean axioms:

* **MDS property of Construction 2** (`construction2Code_isMDS`): $(n, k, s^n)$ MDS array code for
  primitive $\gamma \in \mathbb{F}$ with $|\mathbb{F}| \ge n + 1$ and $k \le n$.
* **Coordinate insertion & Lemma 4** (`failedOrderIso`, `availOrderIso`, `insertFailedDigits`,
  `lemma_acph`, `\label{acph}`, Eq. (21) `\label{cna1}`): simultaneous reconstruction of all $h$
  failed nodes from the zero-sum hyperplane access sets $B_{j, h, s}$ (Eq. (22) `\label{Bhs}`).
* **Lemma 5** (`lemma_lnoh`, `\label{lnoh}`, Eqs. (23)–(24) `\label{noh}`, `\label{Ap}`):
  annihilation of failed nodes via $P(x) = \prod_{k \in \mathcal{E}} (x - \gamma^k)$ and
  $A_j^s = \gamma^j I$.
* **Projected sub-code & Theorem 3** (`projNodeVec`, `projSubCode`, `prop_Pbj2_projShiftMatrix`,
  `projSubCode_isMDS`, `theorem_UER2`, Eqs. (25)–(27), `\label{UER2}`): each hyperplane slice
  $b \in \Gamma(h, s)$ yields an $(n - h, d - 2e, s^{n-h})$ MDS array code, giving UER
  $(h, d)$-optimal access.
* **Examples 2 & 3** (`example2_optimal_access` `\label{set2}`, `example3_optimal_access`
  `\label{Exam2}`): $(6, 2, 2^6)$ over $\mathbb{F}_7$ ($e = 0$) and $(15, 4, 2^{15})$ over
  $\mathbb{F}_{2^4}$ ($e = 1$).
-/

public section

namespace Papers.arxiv_2309_15668

open TauCeti
open scoped Matrix

/-! ### MDS property of Construction 2 (`\label{c2}`) -/

/-- Construction 2 (`\label{c2}`) yields an `(n, k, s^n)` MDS array code whenever $\gamma$ is a
primitive element of a finite field `F` with $|\mathbb{F}| \ge n + 1$ and $k \le n$. -/
theorem construction2Code_isMDS {F : Type*} [Field F] [Fintype F] {n k s : ℕ} [NeZero s]
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    (hk : k ≤ n) : IsMDSArrayCode (construction2Code (n := n) (s := s) γ (n - k)) k := by
  change IsMDSArrayCode (blockVandermondeCode (construction2Matrix (s := s) γ) (n - k)) k
  refine isMDSArrayCode_blockVandermondeCode_of_comm ?_ ?_ (by simp; omega)
  · intro i j
    by_cases hij : i = j
    · subst hij; rfl
    · exact shiftMulMatrix_comm hij _ _
  · intro i j hij
    exact isUnit_shiftMulMatrix_sub hij (gamma_pow_ne_zero hγ hn i)
      fun heq ↦ hij (gamma_pow_inj hγ hn heq)

/-! ### Coordinate insertion (`insertFailedDigits`) and Lemma 4 (`\label{acph}`) -/

private lemma shiftBeta_ne_zero {F : Type*} [Semiring F] [NoZeroDivisors F] [Nontrivial F]
    {s : ℕ} {w : F} (hw : w ≠ 0) (u : ZMod s) (t : ℕ) : shiftBeta w u t ≠ 0 := by
  induction t generalizing u with
  | zero => simp
  | succ t ih => exact mul_ne_zero (shiftWeight_ne_zero hw u) (ih (u + 1))

/-- Canonical order-preserving equivalence `Fin h ≃o E` enumerating the $h$ failed node indices
$i_1 < \dots < i_h$ in increasing order. -/
noncomputable def failedOrderIso {n h : ℕ} (E : Set (Fin n)) (hE : E.ncard = h) :
    Fin h ≃o E := by
  classical
  have hEfin : E.toFinset.card = h := by simpa [Set.ncard_eq_toFinset_card'] using hE
  exact (E.toFinset.orderIsoOfFin hEfin).trans
    (Set.orderIsoOfEq (E.toFinset : Set (Fin n)) E (Set.coe_toFinset E))

/-- Canonical order-preserving equivalence `Fin (n - h) ≃o (Set.univ \ E : Set (Fin n))`
enumerating the $n - h$ surviving node indices $[n] \setminus \mathcal{E}$ in increasing order. -/
noncomputable def availOrderIso {n h : ℕ} (E : Set (Fin n)) (hE : E.ncard = h) :
    Fin (n - h) ≃o (Set.univ \ E : Set (Fin n)) := by
  classical
  have hEfin : E.toFinset.card = h := by simpa [Set.ncard_eq_toFinset_card'] using hE
  have hRest : (Finset.univ \ E.toFinset).card = n - h := by simp [Finset.card_sdiff, hEfin]
  exact ((Finset.univ \ E.toFinset).orderIsoOfFin hRest).trans
    (Set.orderIsoOfEq ((Finset.univ \ E.toFinset : Finset (Fin n)) : Set (Fin n))
      (Set.univ \ E) (by ext x; simp))

/-- Coordinate insertion $f_b : \Gamma(h, s) \times \mathbb{Z}_s^{n-h} \to \mathbb{Z}_s^n$
(line 620) placing `b.1 q` at `(failedOrderIso E hE q).1` and `a' j` at
`(availOrderIso E hE j).1`. -/
@[expose]
noncomputable def insertFailedDigits {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) : SubpacketCoord n s :=
  let ιE := failedOrderIso E hE
  let ιRest := availOrderIso E hE
  fun i : Fin n ↦
    @dite _ (i ∈ E) (Classical.propDecidable _)
      (fun hi ↦ b.1 (ιE.symm ⟨i, hi⟩))
      (fun hi ↦ a' (ιRest.symm ⟨i, Set.mem_sdiff_of_mem (Set.mem_univ i) hi⟩))

/-- Unapplied defining equation for `insertFailedDigits`. -/
theorem insertFailedDigits_def {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h) :
    insertFailedDigits (s := s) hE =
      fun (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) (i : Fin n) ↦
        @dite _ (i ∈ E) (Classical.propDecidable _)
          (fun hi ↦ b.1 ((failedOrderIso E hE).symm ⟨i, hi⟩))
          (fun hi ↦ a' ((availOrderIso E hE).symm ⟨i, Set.mem_sdiff_of_mem (Set.mem_univ i) hi⟩)) :=
  rfl

/-- Evaluation of `insertFailedDigits` at a failed-node coordinate `(failedOrderIso E hE q).1`. -/
@[simp]
theorem insertFailedDigits_apply_failed {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) (q : Fin h) :
    insertFailedDigits hE b a' (failedOrderIso E hE q).1 = b.1 q := by
  dsimp only [insertFailedDigits]
  split_ifs with hi
  · exact congrArg b.1 ((failedOrderIso E hE).symm_apply_apply q)
  · exact absurd (failedOrderIso E hE q).2 hi

/-- Evaluation of `insertFailedDigits` at a surviving-node coordinate
`(availOrderIso E hE j).1`. -/
@[simp]
theorem insertFailedDigits_apply_avail {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) (j : Fin (n - h)) :
    insertFailedDigits hE b a' (availOrderIso E hE j).1 = a' j := by
  dsimp only [insertFailedDigits]
  split_ifs with hi
  · exact absurd hi (availOrderIso E hE j).2.2
  · exact congrArg a' ((availOrderIso E hE).symm_apply_apply j)

/-- Restricting `insertFailedDigits hE b a'` to the failed-node positions `failedOrderIso E hE`
recovers `b.1`. -/
theorem insertFailedDigits_restrict_failed {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) :
    (fun q : Fin h ↦ insertFailedDigits hE b a' (failedOrderIso E hE q).1) = b.1 := by
  funext q
  exact insertFailedDigits_apply_failed hE b a' q

/-- The coordinate insertion map `(b, a') ↦ insertFailedDigits hE b a'` is injective. -/
theorem insertFailedDigits_injective {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h) :
    Function.Injective
      (fun p : zeroSumHyperplane h s × SubpacketCoord (n - h) s ↦
        insertFailedDigits hE p.1 p.2) := by
  rintro ⟨b₁, a'₁⟩ ⟨b₂, a'₂⟩ heq
  have hb : b₁ = b₂ := Subtype.ext <| funext fun q ↦ by
    have hq := congrFun heq (failedOrderIso E hE q).1
    simpa only [insertFailedDigits_apply_failed] using hq
  have ha' : a'₁ = a'₂ := funext fun j ↦ by
    have hj := congrFun heq (availOrderIso E hE j).1
    simpa only [insertFailedDigits_apply_avail] using hj
  exact Prod.ext hb ha'

private noncomputable def insertRawDigits {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (v : Fin h → ZMod s) (a' : SubpacketCoord (n - h) s) : SubpacketCoord n s :=
  let ιE := failedOrderIso E hE
  let ιRest := availOrderIso E hE
  fun i : Fin n ↦
    @dite _ (i ∈ E) (Classical.propDecidable _)
      (fun hi ↦ v (ιE.symm ⟨i, hi⟩))
      (fun hi ↦ a' (ιRest.symm ⟨i, Set.mem_sdiff_of_mem (Set.mem_univ i) hi⟩))

private lemma insertRawDigits_self {n s h : ℕ} {E : Set (Fin n)} (hE : E.ncard = h)
    (a : SubpacketCoord n s) :
    insertRawDigits hE (fun q ↦ a (failedOrderIso E hE q).1)
      (fun j ↦ a (availOrderIso E hE j).1) = a := by
  ext i
  dsimp only [insertRawDigits]
  split_ifs with hi
  · exact congrArg a (congrArg Subtype.val ((failedOrderIso E hE).apply_symm_apply ⟨i, hi⟩))
  · exact congrArg a (congrArg Subtype.val ((availOrderIso E hE).apply_symm_apply _))

private lemma replaceDigit_insertFailedDigits_failed {n s h : ℕ} {E : Set (Fin n)}
    (hE : E.ncard = h) (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s)
    (q : Fin h) (u : ZMod s) :
    replaceDigit (insertFailedDigits hE b a') (failedOrderIso E hE q).1 u =
      insertRawDigits hE (replaceDigit b.1 q u) a' := by
  ext i
  by_cases hi : i ∈ E
  · obtain ⟨q', hq'⟩ := (failedOrderIso E hE).surjective ⟨i, hi⟩
    have hi_eq : i = (failedOrderIso E hE q').1 := congrArg Subtype.val hq'.symm
    subst hi_eq
    by_cases hqq' : q' = q
    · subst hqq'; simp [insertRawDigits]
    · have hne : (failedOrderIso E hE q').1 ≠ (failedOrderIso E hE q).1 :=
        fun h ↦ hqq' ((failedOrderIso E hE).injective (Subtype.ext h))
      simp [hne, hqq', insertRawDigits]
  · have hne : i ≠ (failedOrderIso E hE q).1 := fun h ↦ hi (h ▸ (failedOrderIso E hE q).2)
    rw [replaceDigit_of_ne _ _ hne]
    simp [insertFailedDigits, insertRawDigits, hi]

private lemma replaceDigit_insertFailedDigits_avail {n s h : ℕ} {E : Set (Fin n)}
    (hE : E.ncard = h) (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s)
    (j : Fin (n - h)) (u : ZMod s) :
    replaceDigit (insertFailedDigits hE b a') (availOrderIso E hE j).1 u =
      insertFailedDigits hE b (replaceDigit a' j u) := by
  ext i
  by_cases hi : i ∈ E
  · have hne : i ≠ (availOrderIso E hE j).1 := fun h ↦ (availOrderIso E hE j).2.2 (h ▸ hi)
    rw [replaceDigit_of_ne _ _ hne]
    simp [insertFailedDigits, hi]
  · obtain ⟨j', hj'⟩ := (availOrderIso E hE).surjective
      ⟨i, Set.mem_sdiff_of_mem (Set.mem_univ i) hi⟩
    have hi_eq : i = (availOrderIso E hE j').1 := congrArg Subtype.val hj'.symm
    subst hi_eq
    by_cases hjj' : j' = j
    · subst hjj'; simp
    · have hne : (availOrderIso E hE j').1 ≠ (availOrderIso E hE j).1 :=
        fun h ↦ hjj' ((availOrderIso E hE).injective (Subtype.ext h))
      simp [hne, hjj']

/-- **Lemma 4 (`\label{acph}`, Eq. (21) `\label{cna1}`)**: for any $h$-subset `E` of failed nodes
with $h s \le r$, there exists a linear reconstruction map `recoverFailedFromHelpers` recovering
all coordinates of all failed nodes `i : E` for every codeword `c ∈ construction2Code γ r` solely
from the helper access values `B_{j, h, s}` (`j : Fin (n - h)`, Eq. (22) `\label{Bhs}`). -/
theorem lemma_acph {F : Type*} [Field F] [Fintype F] {n r s h : ℕ} [NeZero s]
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    {E : Set (Fin n)} (hE : E.ncard = h) (hhs : h * s ≤ r) :
    ∃ recoverFailedFromHelpers :
        ((j : Fin (n - h)) → zeroSumHyperplane h s → SubpacketCoord (n - h) s → F) →
          (E → SubpacketCoord n s → F),
      ∀ c ∈ construction2Code (n := n) (s := s) γ r, ∀ (i : E) (a : SubpacketCoord n s),
        recoverFailedFromHelpers
          (fun j b a' ↦ c (availOrderIso E hE j).1 (insertFailedDigits hE b a')) i a = c i.1 a := by
  classical
  let ιE := failedOrderIso E hE
  let ιRest := availOrderIso E hE
  let w : Fin h → F := fun q ↦ γ ^ ((ιE q).1.1 + 1)
  let M : zeroSumHyperplane h s → Fin s → Matrix (Fin h) (Fin h) F := fun b p m q ↦
    w q ^ m.1 * shiftBeta (w q) (b.1 q) p.1
  have hM_unit : ∀ b p, IsUnit (M b p) := by
    intro b p
    let d : Fin h → F := fun q ↦ shiftBeta (w q) (b.1 q) p.1
    have hM_fac : M b p = (Matrix.vandermonde w)ᵀ * Matrix.diagonal d := by
      ext m q
      simp [M, d, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.diagonal_apply]
    rw [Matrix.isUnit_iff_isUnit_det, hM_fac, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_vandermonde, Matrix.det_diagonal, isUnit_iff_ne_zero]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q₁ _ ↦
      Finset.prod_ne_zero_iff.mpr fun q₂ hq₂ ↦ sub_ne_zero.mpr fun heq ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun q _ ↦
        shiftBeta_ne_zero (gamma_pow_ne_zero hγ hn (ιE q).1) _ _)
    have hne : q₁ ≠ q₂ := ne_of_lt (Finset.mem_Ioi.mp hq₂)
    exact hne (ιE.injective (Subtype.ext (gamma_pow_inj hγ hn heq.symm)))
  let solveSlice :
      ((j : Fin (n - h)) → zeroSumHyperplane h s → SubpacketCoord (n - h) s → F) →
        zeroSumHyperplane h s → SubpacketCoord (n - h) s → Fin s → Fin h → F :=
    fun helperVals b a' p ↦
      let rhs : Fin h → F := fun m ↦
        - ∑ j : Fin (n - h),
          shiftBeta (γ ^ ((ιRest j).1.1 + 1)) (a' j) (m.1 * s + p.1) *
            helperVals j b (replaceDigit a' j (a' j + (p.1 : ZMod s)))
      (hM_unit b p).unit.inv *ᵥ rhs
  let recover :
      ((j : Fin (n - h)) → zeroSumHyperplane h s → SubpacketCoord (n - h) s → F) →
        (E → SubpacketCoord n s → F) :=
    fun helperVals i a ↦
      let q : Fin h := ιE.symm i
      let v : Fin h → ZMod s := fun r ↦ a (ιE r).1
      let a' : SubpacketCoord (n - h) s := fun j ↦ a (ιRest j).1
      let bt := (lemma_lmAs q v).exists.choose
      let p : Fin s := ⟨bt.2.val, bt.2.val_lt⟩
      solveSlice helperVals bt.1 a' p q
  refine ⟨recover, fun c hc i a ↦ ?_⟩
  have hslice : ∀ (b : zeroSumHyperplane h s) (a' : SubpacketCoord (n - h) s) (p : Fin s)
      (q : Fin h),
      solveSlice (fun j b a' ↦ c (ιRest j).1 (insertFailedDigits hE b a')) b a' p q =
        c (ιE q).1
          (replaceDigit (insertFailedDigits hE b a') (ιE q).1 (b.1 q + (p.1 : ZMod s))) := by
    intro b a' p q
    let a₀ := insertFailedDigits hE b a'
    let x : Fin h → F := fun r ↦ c (ιE r).1 (replaceDigit a₀ (ιE r).1 (b.1 r + (p.1 : ZMod s)))
    have hMx : M b p *ᵥ x =
        fun m : Fin h ↦ - ∑ j : Fin (n - h),
          shiftBeta (γ ^ ((ιRest j).1.1 + 1)) (a' j) (m.1 * s + p.1) *
            c (ιRest j).1
              (insertFailedDigits hE b (replaceDigit a' j (a' j + (p.1 : ZMod s)))) := by
      ext m
      have ht_lt : m.1 * s + p.1 < r := by
        have hm1 : (m.1 + 1) * s ≤ h * s := Nat.mul_le_mul_right s m.isLt
        have hp1 := p.isLt
        nlinarith
      let t : Fin r := ⟨m.1 * s + p.1, ht_lt⟩
      have hpc := (mem_construction2Code_iff γ r c).mp hc t a₀
      have hsplit : (∑ idx : Fin n,
          shiftBeta (γ ^ (idx.1 + 1)) (a₀ idx) t.1 *
            c idx (replaceDigit a₀ idx (a₀ idx + (t.1 : ZMod s)))) =
          (∑ r' : Fin h, M b p m r' * x r') +
            ∑ j : Fin (n - h),
              shiftBeta (γ ^ ((ιRest j).1.1 + 1)) (a' j) (m.1 * s + p.1) *
                c (ιRest j).1
                  (insertFailedDigits hE b (replaceDigit a' j (a' j + (p.1 : ZMod s)))) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E)]
        congr 1
        · rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∈ E))]
          refine (Fintype.sum_equiv (ιE.toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by simp))
            _ _ fun r' ↦ ?_).symm
          have ha₀r : a₀ (ιE r').1 = b.1 r' := insertFailedDigits_apply_failed hE b a' r'
          have htcast : (t.1 : ZMod s) = (p.1 : ZMod s) := by
            simp [t, Nat.cast_add, Nat.cast_mul]
          simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Equiv.subtypeEquivRight_apply]
          simp only [M, w, x, a₀, ha₀r, htcast, t]
          rw [shiftBeta_divMod]
        · rw [← Finset.sum_coe_sort (Finset.univ.filter (· ∉ E))]
          refine (Fintype.sum_equiv
            (ιRest.toEquiv.trans (Equiv.subtypeEquivRight fun _ ↦ by simp))
            _ _ fun j ↦ ?_).symm
          have ha₀j : a₀ (ιRest j).1 = a' j := insertFailedDigits_apply_avail hE b a' j
          have htcast : (t.1 : ZMod s) = (p.1 : ZMod s) := by
            simp [t, Nat.cast_add, Nat.cast_mul]
          simp only [Equiv.trans_apply, OrderIso.coe_toEquiv, Equiv.subtypeEquivRight_apply]
          simp only [a₀, ha₀j, htcast, t]
          rw [replaceDigit_insertFailedDigits_avail]
      rw [hsplit] at hpc
      exact eq_neg_of_add_eq_zero_left hpc
    dsimp only [solveSlice]
    let uM := (hM_unit b p).unit
    have huM : (uM : Matrix (Fin h) (Fin h) F) = M b p := (hM_unit b p).unit_spec
    have hinv : uM.inv * M b p = 1 := by
      calc uM.inv * M b p = uM.inv * (uM : Matrix (Fin h) (Fin h) F) := by rw [huM]
        _ = 1 := uM.inv_val
    rw [← hMx, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  dsimp only [recover]
  set q : Fin h := ιE.symm i
  set v : Fin h → ZMod s := fun r ↦ a (ιE r).1
  set a' : SubpacketCoord (n - h) s := fun j ↦ a (ιRest j).1
  set bt := (lemma_lmAs q v).exists.choose
  have hbt : replaceDigit bt.1.1 q (bt.1.1 q + bt.2) = v := (lemma_lmAs q v).exists.choose_spec
  set p : Fin s := ⟨bt.2.val, bt.2.val_lt⟩
  have hp_cast : (p.1 : ZMod s) = bt.2 := ZMod.natCast_zmod_val bt.2
  rw [hslice bt.1 a' p q, replaceDigit_insertFailedDigits_failed, hp_cast, hbt,
    insertRawDigits_self]
  have hi_eq : (ιE q).1 = i.1 := congrArg Subtype.val (ιE.apply_symm_apply i)
  rw [hi_eq]

/-! ### Lemma 5 (`\label{lnoh}`, Eqs. 23–24 `\label{noh}`, `\label{Ap}`) -/

/-- **Lemma 5 (`\label{lnoh}`, Eq. (23) `\label{noh}`)**: for any $h$-subset `E` of failed nodes
with $h s \le r$ and any $m < r - h s$, multiplying each surviving node's $m$-th parity-check
block by the annihilator factor $\prod_{k \in E} (\gamma^{j+1} - \gamma^{k+1})$ eliminates the
failed nodes: $\sum_{j \notin E} \bigl(\prod_{k \in E} (\gamma^{j+1} - \gamma^{k+1})\bigr)
A_j^m c_j = 0$. -/
theorem lemma_lnoh {F : Type*} [Field F] {n r s h : ℕ} [NeZero s] {γ : F}
    {c : Fin n → SubpacketCoord n s → F} (hc : c ∈ construction2Code (n := n) (s := s) γ r)
    {E : Set (Fin n)} [DecidablePred (· ∈ E)] (hE : E.ncard = h)
    {m : ℕ} (hm : m + h * s < r) :
    ∑ j ∈ Finset.univ.filter (· ∉ E),
      (∏ k : E, (γ ^ (j.1 + 1) - γ ^ (k.1.1 + 1))) •
        ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) = 0 := by
  have hAp : ∀ p ∈ Finset.range (h + 1),
      ∑ j : Fin n, ((γ ^ (j.1 + 1)) ^ p) • ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) = 0 := by
    intro p hp
    have hp_le : p ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have ht_lt : m + p * s < r := by
      have hps : p * s ≤ h * s := Nat.mul_le_mul_right s hp_le
      omega
    let t : Fin r := ⟨m + p * s, ht_lt⟩
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have hpc := (mem_construction2Code_iff γ r c).mp hc t a
    have hterm : ∀ j : Fin n,
        (γ ^ (j.1 + 1)) ^ p * ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) a =
          shiftBeta (γ ^ (j.1 + 1)) (a j) t.1 * c j (replaceDigit a j (a j + (t.1 : ZMod s))) := by
      intro j
      have hpow : (construction2Matrix (s := s) γ j) ^ (m + p * s) =
          ((γ ^ (j.1 + 1)) ^ p) • (construction2Matrix (s := s) γ j ^ m) := by
        rw [pow_add, pow_mul', construction2Matrix_apply, shiftMulMatrix_pow_s,
          smul_pow, one_pow, mul_smul_comm, mul_one]
      have hlhs : ((construction2Matrix (s := s) γ j ^ (m + p * s)) *ᵥ c j) a =
          (γ ^ (j.1 + 1)) ^ p * ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) a := by
        rw [hpow, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      rw [← hlhs, construction2Matrix_apply, shiftMulMatrix_pow_mulVec]
    simp_rw [hterm]
    exact hpc
  let P : Polynomial F := ∏ k : E, (Polynomial.X - Polynomial.C (γ ^ (k.1.1 + 1)))
  have hP_deg : P.natDegree ≤ h := by
    calc P.natDegree
        ≤ ∑ k : E, (Polynomial.X - Polynomial.C (γ ^ (k.1.1 + 1))).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = ∑ _k : E, 1 := by
          refine Finset.sum_congr rfl fun k _ ↦ Polynomial.natDegree_X_sub_C _
      _ = E.ncard := by
          rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Set.fintypeCard_eq_ncard]
      _ = h := hE
  have hP_sum : ∑ j : Fin n,
      P.eval (γ ^ (j.1 + 1)) • ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) = 0 := by
    have hpoly : ∀ x : F, P.eval x = ∑ p ∈ Finset.range (h + 1), P.coeff p * x ^ p := by
      intro x
      change Polynomial.evalRingHom x P = _
      conv_lhs => rw [Polynomial.as_sum_range' P (h + 1) (Nat.lt_succ_of_le hP_deg)]
      rw [map_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [Polynomial.evalRingHom]
    simp_rw [hpoly, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [← Finset.smul_sum, hAp p hp, smul_zero]
  have hP_eval : ∀ j : Fin n,
      P.eval (γ ^ (j.1 + 1)) = ∏ k : E, (γ ^ (j.1 + 1) - γ ^ (k.1.1 + 1)) := by
    intro j
    simp [P, Polynomial.eval_prod]
  have hE_zero : ∑ j ∈ Finset.univ.filter (· ∈ E),
      P.eval (γ ^ (j.1 + 1)) • ((construction2Matrix (s := s) γ j ^ m) *ᵥ c j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjE : j ∈ E := (Finset.mem_filter.mp hj).2
    rw [hP_eval, Finset.prod_eq_zero (Finset.mem_univ (⟨j, hjE⟩ : E)) (sub_self _), zero_smul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ E)] at hP_sum
  rw [hE_zero, zero_add] at hP_sum
  simpa only [hP_eval] using hP_sum

/-! ### Projected sub-code (`projSubCode`, Eqs. 25–27) and Theorem 3 (`\label{UER2}`) -/

/-- Projected surviving-node vector $C_j^{(b, \mathcal{E})} \in \mathbb{F}^{s^{n-h}}$
(line 622, Eq. (25) `\label{n-hc}`) obtained by fixing the $h$ failed-node digits to
$b \in \Gamma(h, s)$. -/
@[expose]
noncomputable def projNodeVec {F : Type*} {n s h : ℕ} (c : Fin n → SubpacketCoord n s → F)
    {E : Set (Fin n)} (hE : E.ncard = h) (b : zeroSumHyperplane h s)
    (j : Fin (n - h)) : SubpacketCoord (n - h) s → F :=
  fun a' ↦ c (availOrderIso E hE j).1 (insertFailedDigits hE b a')

/-- Unapplied defining equation for `projNodeVec`. -/
theorem projNodeVec_def {F : Type*} {n s h : ℕ} (c : Fin n → SubpacketCoord n s → F)
    {E : Set (Fin n)} (hE : E.ncard = h) (b : zeroSumHyperplane h s) :
    projNodeVec c hE b =
      fun (j : Fin (n - h)) (a' : SubpacketCoord (n - h) s) ↦
        c (availOrderIso E hE j).1 (insertFailedDigits hE b a') := rfl

/-- Evaluation of `projNodeVec`. -/
@[simp]
theorem projNodeVec_apply {F : Type*} {n s h : ℕ} (c : Fin n → SubpacketCoord n s → F)
    {E : Set (Fin n)} (hE : E.ncard = h) (b : zeroSumHyperplane h s)
    (j : Fin (n - h)) (a' : SubpacketCoord (n - h) s) :
    projNodeVec c hE b j a' = c (availOrderIso E hE j).1 (insertFailedDigits hE b a') := rfl

/-- Projected shift matrix $B_j$ (Eq. (26) `\label{bj}`) on $\mathbb{Z}_s^{n-h}$ for surviving
node `j : Fin (n - h)` with weight $\gamma^{(\mathrm{availOrderIso}\, E\, hE\, j).1.1 + 1}$. -/
@[expose]
noncomputable def projShiftMatrix {F : Type*} [Field F] {n s h : ℕ} (γ : F) {E : Set (Fin n)}
    (hE : E.ncard = h) (j : Fin (n - h)) :
    Matrix (SubpacketCoord (n - h) s) (SubpacketCoord (n - h) s) F :=
  shiftMulMatrix (s := s) j (γ ^ ((availOrderIso E hE j).1.1 + 1))

/-- Column annihilator weight $\prod_{k \in E} (\gamma^{i_j + 1} - \gamma^{k + 1})$ in
Eq. (27) (`\label{bpch}`). -/
@[expose]
noncomputable def projColWeight {F : Type*} [Field F] {n h : ℕ} (γ : F)
    {E : Set (Fin n)} [Fintype E] (hE : E.ncard = h) (j : Fin (n - h)) : F :=
  ∏ k : E, (γ ^ ((availOrderIso E hE j).1.1 + 1) - γ ^ (k.1.1 + 1))

/-- Projected linear array code $\mathcal{C}_b$ (Eq. (27) `\label{bpch}`) over `Fin (n - h)` with
subpacket coordinates `SubpacketCoord (n - h) s` checked by `projColWeight` and
`projShiftMatrix`. -/
@[expose]
noncomputable def projSubCode {F : Type*} [Field F] {n s h : ℕ} [NeZero s] (γ : F)
    {E : Set (Fin n)} [Fintype E] (hE : E.ncard = h) (r' : ℕ) :
    LinearArrayCode F (Fin (n - h)) (SubpacketCoord (n - h) s) :=
  arrayCheckedBy
    (fun (p : Fin r' × SubpacketCoord (n - h) s)
        (q : Fin (n - h) × SubpacketCoord (n - h) s) ↦
      projColWeight γ hE q.1 * (projShiftMatrix (s := s) γ hE q.1 ^ (p.1 : ℕ)) p.2 q.2)

/-- Membership characterization of `projSubCode` (Eq. (27) `\label{bpch}`). -/
@[simp]
theorem mem_projSubCode_iff {F : Type*} [Field F] {n s h : ℕ} [NeZero s] {γ : F}
    {E : Set (Fin n)} [Fintype E] {hE : E.ncard = h} {r' : ℕ}
    {y : Fin (n - h) → SubpacketCoord (n - h) s → F} :
    y ∈ projSubCode (s := s) γ hE r' ↔
      ∀ m : Fin r',
        ∑ j : Fin (n - h), projColWeight γ hE j • ((projShiftMatrix (s := s) γ hE j ^ m.1) *ᵥ y j) =
          0 := by
  rw [projSubCode, mem_arrayCheckedBy_iff (H :=
      fun (p : Fin r' × SubpacketCoord (n - h) s)
          (q : Fin (n - h) × SubpacketCoord (n - h) s) ↦
        projColWeight γ hE q.1 * (projShiftMatrix (s := s) γ hE q.1 ^ (p.1 : ℕ)) p.2 q.2),
    funext_iff, Prod.forall]
  refine forall_congr' fun m ↦ ?_; rw [funext_iff]; refine forall_congr' fun a' ↦ ?_
  simp only [Matrix.mulVec, dotProduct, arrayFlattenLinearEquiv_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum, mul_assoc]

private lemma projColWeight_ne_zero {F : Type*} [Field F] [Fintype F] {n h : ℕ} {γ : F}
    (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    {E : Set (Fin n)} [Fintype E] (hE : E.ncard = h) (j : Fin (n - h)) :
    projColWeight γ hE j ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr fun heq ↦ ?_
  have hidx : (availOrderIso E hE j).1 = k.1 := gamma_pow_inj hγ hn heq
  exact (availOrderIso E hE j).2.2 (hidx ▸ k.2)

/-- Every hyperplane slice `projNodeVec c hE b` of a codeword `c ∈ construction2Code γ r` belongs
to `projSubCode γ hE r'` whenever `r' + h * s ≤ r` (Eq. (27) `\label{bpch}`). -/
theorem projNodeVec_mem_projSubCode {F : Type*} [Field F] {n r s h : ℕ} [NeZero s] {γ : F}
    {c : Fin n → SubpacketCoord n s → F} (hc : c ∈ construction2Code (n := n) (s := s) γ r)
    {E : Set (Fin n)} [Fintype E] (hE : E.ncard = h) (b : zeroSumHyperplane h s)
    {r' : ℕ} (hr' : r' + h * s ≤ r) :
    projNodeVec c hE b ∈ projSubCode (s := s) γ hE r' := by
  classical
  rw [mem_projSubCode_iff]
  intro m
  have hm : m.1 + h * s < r := by omega
  have hsum := lemma_lnoh hc hE hm
  ext a'
  have ha' := congrFun hsum (insertFailedDigits hE b a')
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ha' ⊢
  rw [← ha', ← Finset.sum_coe_sort (Finset.univ.filter (· ∉ E))]
  let eAvail : Fin (n - h) ≃ {x : Fin n // x ∈ Finset.univ.filter (· ∉ E)} :=
    (availOrderIso E hE).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ by simp)
  refine Fintype.sum_equiv (M := F) eAvail _ _ fun j ↦ ?_
  dsimp only [eAvail, Equiv.trans_apply, OrderIso.coe_toEquiv, Equiv.subtypeEquivRight_apply,
    projColWeight, projShiftMatrix]
  congr 1
  · congr 1; congr 1; exact Subsingleton.elim _ _
  · rw [shiftMulMatrix_pow_mulVec j, construction2Matrix_apply,
      shiftMulMatrix_pow_mulVec (availOrderIso E hE j).1, insertFailedDigits_apply_avail,
      replaceDigit_insertFailedDigits_avail]
    rfl

/-- **Proposition 1 (`\label{Pbj2}`, Appendix A)** stated directly for the projected shift
matrices $B_j = \mathrm{projShiftMatrix}\, \gamma\, hE\, j$ ($j \in \mathrm{Fin}\,(n - h)$) of
Eq. (26) (`\label{bj}`): (i) each $B_j$ is invertible, (ii) $B_{j_1} B_{j_2} = B_{j_2} B_{j_1}$
for $j_1 \neq j_2$, and (iii) $B_{j_1} - B_{j_2}$ is invertible for $j_1 \neq j_2$. -/
theorem prop_Pbj2_projShiftMatrix {F : Type*} [Field F] [Fintype F] {n s h : ℕ} [NeZero s]
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    {E : Set (Fin n)} (hE : E.ncard = h) :
    (∀ j : Fin (n - h), IsUnit (projShiftMatrix (s := s) γ hE j)) ∧
    (∀ {j₁ j₂ : Fin (n - h)}, j₁ ≠ j₂ →
      projShiftMatrix (s := s) γ hE j₁ * projShiftMatrix (s := s) γ hE j₂ =
        projShiftMatrix (s := s) γ hE j₂ * projShiftMatrix (s := s) γ hE j₁) ∧
    (∀ {j₁ j₂ : Fin (n - h)}, j₁ ≠ j₂ →
      IsUnit (projShiftMatrix (s := s) γ hE j₁ - projShiftMatrix (s := s) γ hE j₂)) := by
  refine ⟨fun j ↦ prop_Pbj2.1 j (gamma_pow_ne_zero hγ hn _),
    fun hj ↦ prop_Pbj2.2.1 hj _ _, fun {j₁ j₂} hj ↦ ?_⟩
  have hidx : (availOrderIso E hE j₁).1 ≠ (availOrderIso E hE j₂).1 :=
    fun h ↦ hj ((availOrderIso E hE).injective (Subtype.ext h))
  exact prop_Pbj2.2.2 hj (gamma_pow_ne_zero hγ hn _) fun heq ↦ hidx (gamma_pow_inj hγ hn heq)

/-- The projected sub-code `projSubCode γ hE ((n - h) - (d - 2 * e))` is an
`(n - h, d - 2 * e, s^{n-h})` MDS array code (Theorem 3, Eq. (27) `\label{bpch}`). -/
theorem projSubCode_isMDS {F : Type*} [Field F] [Fintype F] {n d e s h : ℕ} [NeZero s]
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    {E : Set (Fin n)} [Fintype E] (hE : E.ncard = h) (hdh : d + h ≤ n) :
    IsMDSArrayCode (projSubCode (s := s) γ hE ((n - h) - (d - 2 * e))) (d - 2 * e) := by
  let r' := (n - h) - (d - 2 * e)
  have hPbj := prop_Pbj2_projShiftMatrix (s := s) hγ hn hE
  have hBV :
      IsMDSArrayCode (blockVandermondeCode (projShiftMatrix (s := s) γ hE) r') (d - 2 * e) := by
    refine isMDSArrayCode_blockVandermondeCode_of_comm ?_ ?_ (by simp [r']; omega)
    · intro j₁ j₂
      by_cases hj : j₁ = j₂
      · subst hj; rfl
      · exact hPbj.2.1 hj
    · intro j₁ j₂ hj
      exact hPbj.2.2 hj
  let scale : (Fin (n - h) → SubpacketCoord (n - h) s → F) →ₗ[F]
      (Fin (n - h) → SubpacketCoord (n - h) s → F) :=
    { toFun := fun y j ↦ projColWeight γ hE j • y j
      map_add' := fun y₁ y₂ ↦ by
        ext j a'; dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact mul_add _ _ _
      map_smul' := fun c y ↦ by
        ext j a'; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hmem_iff : ∀ y, y ∈ projSubCode (s := s) γ hE r' ↔
      scale y ∈ blockVandermondeCode (projShiftMatrix (s := s) γ hE) r' := by
    intro y
    rw [mem_projSubCode_iff, mem_blockVandermondeCode_iff]
    refine forall_congr' fun m ↦ ?_
    simp [scale, Matrix.mulVec_smul]
  refine ⟨by simp; omega, fun S hS ↦ ?_⟩
  let restProj : projSubCode (s := s) γ hE r' → (S → SubpacketCoord (n - h) s → F) :=
    fun y j ↦ y.1 j.1
  let liftScale : projSubCode (s := s) γ hE r' →
      blockVandermondeCode (projShiftMatrix (s := s) γ hE) r' :=
    fun y ↦ ⟨scale y.1, (hmem_iff y.1).mp y.2⟩
  have hlift_bij : Function.Bijective liftScale := by
    constructor
    · intro y₁ y₂ heq
      apply Subtype.ext; ext j a'
      have hj := congrFun (congrFun (congrArg Subtype.val heq) j) a'
      exact mul_left_cancel₀ (projColWeight_ne_zero hγ hn hE j) hj
    · intro z
      let y₀ : Fin (n - h) → SubpacketCoord (n - h) s → F :=
        fun j ↦ (projColWeight γ hE j)⁻¹ • z.1 j
      have hscale_y₀ : scale y₀ = z.1 := by
        ext j a'
        dsimp only [scale, y₀, Pi.smul_apply, smul_eq_mul]
        exact mul_inv_cancel_left₀ (projColWeight_ne_zero hγ hn hE j) _
      refine ⟨⟨y₀, (hmem_iff y₀).mpr (hscale_y₀ ▸ z.2)⟩, Subtype.ext hscale_y₀⟩
  let scaleS : (S → SubpacketCoord (n - h) s → F) ≃ (S → SubpacketCoord (n - h) s → F) :=
    { toFun := fun v j ↦ projColWeight γ hE j.1 • v j
      invFun := fun v j ↦ (projColWeight γ hE j.1)⁻¹ • v j
      left_inv := fun v ↦ by
        ext j a'; simp [inv_mul_cancel_left₀ (projColWeight_ne_zero hγ hn hE j.1)]
      right_inv := fun v ↦ by
        ext j a'; simp [mul_inv_cancel_left₀ (projColWeight_ne_zero hγ hn hE j.1)] }
  have hcomp : scaleS ∘ restProj =
      (fun z : blockVandermondeCode (projShiftMatrix (s := s) γ hE) r' ↦ fun j : S ↦ z.1 j.1) ∘
        liftScale := by
    ext y j a'; rfl
  have hcomp_bij : Function.Bijective (scaleS ∘ restProj) := by
    rw [hcomp]
    exact (hBV.bijective_restrict hS).comp hlift_bij
  exact (scaleS.bijective.of_comp_iff' restProj).mp hcomp_bij

/-- **Theorem 3 (`\label{UER2}`)**: for $1 \le h$, $k + 2e \le d \le n - h$ (which implies
$h \le n - k$), and $d \equiv k + 2e \pmod{h}$ with $s = (d - 2e - k + h) / h$, Construction 2
over a finite field $\mathbb{F}$ of size $|\mathbb{F}| \ge n + 1$ with primitive element $\gamma$
has the UER $(h, d)$-optimal access property. -/
theorem theorem_UER2 {F : Type*} [Field F] [Fintype F] {n k h d e s : ℕ} [NeZero s]
    {γ : F} (hγ : IsPrimitiveRoot γ (Fintype.card F - 1)) (hn : n + 1 ≤ Fintype.card F)
    (hh : 1 ≤ h) (hkd : k + 2 * e ≤ d) (hdh : d + h ≤ n)
    (hmod : d ≡ k + 2 * e [MOD h]) (hs : s = (d - 2 * e - k + h) / h) :
    HasUEROptimalAccessProperty (construction2Code (n := n) (s := s) γ (n - k)) k h d e := by
  classical
  have hk : k ≤ n := by omega
  have hdiv : h ∣ (d - 2 * e - k + h) := by
    have hdvd : h ∣ (d - (k + 2 * e)) := (Nat.modEq_iff_dvd' hkd).mp hmod.symm
    rw [show d - 2 * e - k + h = (d - (k + 2 * e)) + h by omega]
    exact dvd_add hdvd dvd_rfl
  have hs_mul : h * s = d - 2 * e - k + h := by rw [hs]; exact Nat.mul_div_cancel' hdiv
  refine ⟨construction2Code_isMDS hγ hn hk, hh, hkd, by simpa using hdh, ?_⟩
  intro E R _ hE hR hdisj
  let AccessDom := zeroSumHyperplane h s × SubpacketCoord (n - h) s
  let β₀ : ℕ := Fintype.card AccessDom
  let β : R → ℕ := fun _ ↦ β₀
  have hcardR : Fintype.card R = d := by rwa [Set.fintypeCard_eq_ncard]
  have hβ₀_eq : β₀ = s ^ (h - 1) * s ^ (n - h) := by
    have : NeZero h := ⟨by omega⟩
    dsimp only [β₀, AccessDom]
    rw [Fintype.card_prod, card_zeroSumHyperplane, card_subpacketCoord]
  have hbw : (d - 2 * e - k + h) * (∑ i : R, β i) = d * h * Fintype.card (SubpacketCoord n s) := by
    have hpow : s ^ (h - 1) * s ^ (n - h) * s = s ^ n := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    simp only [β, Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardR, hβ₀_eq,
      card_subpacketCoord, ← hs_mul]
    calc h * s * (d * (s ^ (h - 1) * s ^ (n - h)))
        = d * h * (s ^ (h - 1) * s ^ (n - h) * s) := by ring
      _ = d * h * s ^ n := by rw [hpow]
  refine ⟨β, ⟨hdisj, ?_⟩, hbw⟩
  have hhs_le : h * s ≤ n - k := by omega
  obtain ⟨recoverFailed, hrecoverFailed⟩ := lemma_acph hγ hn hE hhs_le
  let eDom : Fin β₀ ≃ AccessDom := (Fintype.equivFin AccessDom).symm
  let accessIdx : ∀ _ : R, Fin β₀ ↪ SubpacketCoord n s := fun _ ↦
    eDom.toEmbedding.trans ⟨fun p ↦ insertFailedDigits hE p.1 p.2, insertFailedDigits_injective hE⟩
  let ιRest := availOrderIso E hE
  have hr_avail : ∀ r : R, r.1 ∈ (Set.univ \ E : Set (Fin n)) := fun r ↦
    Set.mem_sdiff_of_mem (Set.mem_univ r.1) (Set.disjoint_right.mp hdisj r.2)
  let embR : R ↪ Fin (n - h) :=
    ⟨fun r ↦ ιRest.symm ⟨r.1, hr_avail r⟩, fun r₁ r₂ h ↦ Subtype.ext <| by
      have h' := congrArg (fun j ↦ (ιRest j).1) h
      simpa only [OrderIso.apply_symm_apply] using h'⟩
  let SubR : Set (Fin (n - h)) := Set.range embR
  have hSubR_card : SubR.ncard = d := by
    rw [Set.ncard_range_of_injective embR.injective, Nat.card_eq_fintype_card, hcardR]
  let r' := (n - h) - (d - 2 * e)
  let Cproj := projSubCode (s := s) γ hE r'
  have hProjMDS : IsMDSArrayCode Cproj (d - 2 * e) := projSubCode_isMDS hγ hn hE hdh
  let decodeProj : (∀ _ : R, Fin β₀ → F) → zeroSumHyperplane h s →
      Fin (n - h) → SubpacketCoord (n - h) s → F := fun recv b ↦
    let recvSub : SubR → SubpacketCoord (n - h) s → F := fun x a' ↦
      recv (Classical.choose x.2) (eDom.symm (b, a'))
    if hex : ∃ y ∈ Cproj, {x : SubR | recvSub x ≠ y x.1}.ncard ≤ e then hex.choose else 0
  let recover : (∀ _ : R, Fin β₀ → F) → (E → SubpacketCoord n s → F) := fun recv ↦
    recoverFailed fun j b a' ↦ decodeProj recv b j a'
  refine ⟨accessIdx, recover, fun c hc err herr ↦ ?_⟩
  have hdecode_eq : ∀ b : zeroSumHyperplane h s,
      decodeProj (fun r k ↦ c r.1 (accessIdx r k) + err r k) b = projNodeVec c hE b := by
    intro b
    let recv := fun r k ↦ c r.1 (accessIdx r k) + err r k
    let recvSub : SubR → SubpacketCoord (n - h) s → F := fun x a' ↦
      recv (Classical.choose x.2) (eDom.symm (b, a'))
    let yTrue := projNodeVec c hE b
    have hyTrue_mem : yTrue ∈ Cproj := projNodeVec_mem_projSubCode hc hE b (by omega)
    have herr_sub : {x : SubR | recvSub x ≠ yTrue x.1} ⊆
        (fun r : R ↦ (⟨embR r, ⟨r, rfl⟩⟩ : SubR)) '' {r : R | err r ≠ 0} := by
      intro x hx
      rcases x.2 with ⟨r₀, hr₀⟩
      have hch : Classical.choose x.2 = r₀ :=
        embR.injective ((Classical.choose_spec x.2).trans hr₀.symm)
      refine ⟨r₀, ?_, Subtype.ext hr₀⟩
      intro herr0
      apply hx
      ext a'
      have hidx : accessIdx r₀ (eDom.symm (b, a')) = insertFailedDigits hE b a' := by
        simp [accessIdx]
      have hemb : (ιRest (embR r₀)).1 = r₀.1 := congrArg Subtype.val (ιRest.apply_symm_apply _)
      dsimp only [recvSub, recv, yTrue, projNodeVec]
      rw [hch, hidx, herr0, Pi.zero_apply, add_zero, ← hr₀, hemb]
    have herr_le : {x : SubR | recvSub x ≠ yTrue x.1}.ncard ≤ e := by
      refine (Set.ncard_le_ncard herr_sub (Set.toFinite _)).trans ?_
      exact (Set.ncard_image_le (Set.toFinite _)).trans herr
    have hex : ∃ y ∈ Cproj, {x : SubR | recvSub x ≠ y x.1}.ncard ≤ e :=
      ⟨yTrue, hyTrue_mem, herr_le⟩
    dsimp only [decodeProj]
    split_ifs with h'
    · let Bad : Set SubR :=
        {x : SubR | recvSub x ≠ h'.choose x.1} ∪ {x : SubR | recvSub x ≠ yTrue x.1}
      have hBad_le : Bad.ncard ≤ 2 * e := by
        dsimp only [Bad]
        have hunion := Set.ncard_union_le {x : SubR | recvSub x ≠ h'.choose x.1}
          {x : SubR | recvSub x ≠ yTrue x.1}
        have h1 : {x : SubR | recvSub x ≠ h'.choose x.1}.ncard ≤ e := h'.choose_spec.2
        have h2 : {x : SubR | recvSub x ≠ yTrue x.1}.ncard ≤ e := herr_le
        omega
      have hGood_ge : d - 2 * e ≤ (Set.univ \ Bad : Set SubR).ncard := by
        have hsub : (Set.univ \ Bad : Set SubR).ncard = (Set.univ : Set SubR).ncard - Bad.ncard :=
          Set.ncard_sdiff (Set.subset_univ Bad) (Set.toFinite _)
        have huniv : (Set.univ : Set SubR).ncard = d := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Set.fintypeCard_eq_ncard, hSubR_card]
        omega
      obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Set.exists_subset_card_eq hGood_ge
      let S₁ : Set (Fin (n - h)) := Subtype.val '' S₀
      have hS₁_card : S₁.ncard = d - 2 * e := by
        rw [Set.ncard_image_of_injective _ Subtype.val_injective, hS₀_card]
      have hch_eq : (⟨h'.choose, h'.choose_spec.1⟩ : Cproj) = ⟨yTrue, hyTrue_mem⟩ := by
        refine (hProjMDS.bijective_restrict hS₁_card).1 ?_
        ext ⟨j, hjS₁⟩ a'
        rcases hjS₁ with ⟨x, hxS₀, rfl⟩
        have hxNotBad : x ∉ Bad := by simpa using hS₀_sub hxS₀
        have h1 : recvSub x = h'.choose x.1 := by
          by_contra hne; exact hxNotBad (Or.inl hne)
        have h2 : recvSub x = yTrue x.1 := by
          by_contra hne; exact hxNotBad (Or.inr hne)
        exact congrFun (h1.symm.trans h2) a'
      exact congrArg Subtype.val hch_eq
    · exact absurd hex h'
  have hdec_fn : (fun j b a' ↦
      decodeProj (fun i ↦ (fun k ↦ c i.1 (accessIdx i k)) + err i) b j a') =
      fun j b a' ↦ c (availOrderIso E hE j).1 (insertFailedDigits hE b a') := by
    ext j b a'
    exact congrFun (congrFun (hdecode_eq b) j) a'
  ext i a
  dsimp only [recover]
  rw [hdec_fn]
  exact hrecoverFailed c hc i a

/-! ### Examples 2 & 3 (`\label{set2}`, `\label{Exam2}`) -/

private theorem isPrimitiveRoot_three_zmod7 :
    @IsPrimitiveRoot (ZMod 7) _ (3 : ZMod 7) 6 := by
  rw [IsPrimitiveRoot.iff_def]
  refine ⟨by decide, fun l hl ↦ ?_⟩
  have hmod : (3 : ZMod 7) ^ (l % 6) = 1 := by
    have hdiv := Nat.div_add_mod l 6
    have hpow : (3 : ZMod 7) ^ l = ((3 : ZMod 7) ^ 6) ^ (l / 6) * (3 : ZMod 7) ^ (l % 6) := by
      conv_lhs => rw [← hdiv, pow_add, pow_mul]
    rw [hl, show (3 : ZMod 7) ^ 6 = 1 by decide, one_pow, one_mul] at hpow
    exact hpow.symm
  have hm0 : l % 6 = 0 := by
    have hm : l % 6 = 0 ∨ l % 6 = 1 ∨ l % 6 = 2 ∨ l % 6 = 3 ∨ l % 6 = 4 ∨ l % 6 = 5 := by omega
    rcases hm with h | h | h | h | h | h <;> rw [h] at hmod <;>
      first | exact h | exact absurd hmod (by decide)
  exact Nat.dvd_of_mod_eq_zero hm0

/-- **Example 2** (`\label{set2}`): the $(6, 2, 2^6)$ Construction 2 code over $\mathbb{F}_7$ with
primitive element $\gamma = 3$ has the UER $(2, 4)$-optimal access property ($e = 0$). -/
theorem example2_optimal_access :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    HasUEROptimalAccessProperty (construction2Code (n := 6) (s := 2) (3 : ZMod 7) 4) 2 2 4 0 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 7) = 7 := ZMod.card 7
  exact theorem_UER2 (n := 6) (k := 2) (h := 2) (d := 4) (e := 0) (s := 2)
    (by rw [hcard]; exact isPrimitiveRoot_three_zmod7)
    (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)

/-- **Example 3** (`\label{Exam2}`): there exists a primitive element $\gamma \in \mathbb{F}_{2^4}$
for which the $(15, 4, 2^{15})$ Construction 2 code has the UER $(3, 9)$-optimal access property
tolerating $e = 1$ erroneous helper node. -/
theorem example3_optimal_access :
    ∃ γ : GaloisField 2 4, IsPrimitiveRoot γ 15 ∧
      HasUEROptimalAccessProperty (construction2Code (n := 15) (s := 2) γ 11) 4 3 9 1 := by
  classical
  have : NeZero 4 := ⟨by decide⟩
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 4) = 16 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 4 (by decide)]
    norm_num
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 4)ˣ)
  have hord : orderOf (u : GaloisField 2 4) = 15 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_units,
      Nat.card_eq_fintype_card, hcard]
  have hγ15 : IsPrimitiveRoot (u : GaloisField 2 4) 15 :=
    IsPrimitiveRoot.iff_orderOf.mpr hord
  refine ⟨(u : GaloisField 2 4), hγ15, ?_⟩
  exact theorem_UER2 (n := 15) (k := 4) (h := 3) (d := 9) (e := 1) (s := 2)
    (by rwa [hcard]) (by omega) (by omega) (by omega) (by omega) (by decide) (by omega)

end Papers.arxiv_2309_15668
