module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vittorio Zaccaria, "The propagation game:
   on simulatability, correlation matrices, and probing security", arXiv:2303.00580,
   https://arxiv.org/abs/2303.00580. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00580.DiagramQuot
import Mathlib.Algebra.Ring.Subring.Basic

/-!
# Equational Completeness of `FinProbVect` String Diagrams

This module completes the proof of equational completeness for the `FinProbVect` string-diagram
presentation (`main.tex:316`) by equipping single-output quotient diagrams `DiagramQuot n 1`
with a Boolean ring structure and showing that every morphism reduces to its unique Algebraic
Normal Form (ANF).

## Main results

* `Papers.arxiv_2303_00580.diagramEq_complete`: two `FinProbVect` string diagrams with equal
  correlation matrices (`d₁.eval = d₂.eval`) are provably equivalent in `DiagramEq`.
-/

public section

namespace Papers.arxiv_2303_00580

open CategoryTheory Cslib Cslib.BitString Finset
open scoped BigOperators

/-! ### Boolean Ring Structure on Single-Output Quotient Diagrams `DiagramQuot n 1` -/

private theorem qsound {n m : ℕ} {d₁ d₂ : Diagram n m} (h : DiagramEq d₁ d₂) :
    qmk d₁ = qmk d₂ :=
  DiagramQuot.eq_of_eqv h

private theorem qcomp_eraseN_quot {n m : ℕ} (f : DiagramQuot n m) :
    f.comp (qmk (Diagram.eraseN m)) = qmk (Diagram.eraseN n) := by
  induction f using DiagramQuot.ind with
  | _ d => exact qcomp_eraseN d

private theorem qeq_eraseN {n : ℕ} (f : DiagramQuot n 0) :
    f = qmk (Diagram.eraseN n) := by
  simpa only [Diagram.eraseN_zero, qcomp_id] using qcomp_eraseN_quot f

private def qzero (n : ℕ) : DiagramQuot n 1 := qmk (Diagram.constFalse n)
private def qone (n : ℕ) : DiagramQuot n 1 := qmk (Diagram.constTrue n)
private def qadd {n : ℕ} (a b : DiagramQuot n 1) : DiagramQuot n 1 :=
  (qpair a b).comp (qmk Diagram.xor)
private def qmul {n : ℕ} (a b : DiagramQuot n 1) : DiagramQuot n 1 :=
  (qpair a b).comp (qmk Diagram.and)

private theorem qpair_eraseN_left {n : ℕ} (a : DiagramQuot n 1) :
    qpair (qmk (Diagram.eraseN n)) a = a.comp (qcast (Nat.zero_add 1).symm) := by
  apply qpair_ext
  · rw [qpair_leftProj, ← qcomp_eraseN_quot a, qcomp_assoc]
    congr 1
    exact (qeq_eraseN _).symm
  · rw [qpair_rightProj, qcomp_assoc]
    have hr : (qcast (Nat.zero_add 1).symm).comp (qmk (Diagram.rightProj 0 1)) =
        qmk (Diagram.id 1) := by
      rw [Diagram.rightProj_eq_comp, Diagram.eraseN_zero, qmk_comp, qmk_tensor,
        qid_tensor_id, qid_comp, qcast_inv_left]
    rw [hr, qcomp_id]

private theorem qpair_eraseN_right {n : ℕ} (a : DiagramQuot n 1) :
    qpair a (qmk (Diagram.eraseN n)) = a.comp (qcast (Nat.add_zero 1).symm) := by
  apply qpair_ext
  · rw [qpair_leftProj, qcomp_assoc]
    have hl : (qcast (Nat.add_zero 1).symm).comp (qmk (Diagram.leftProj 1 0)) =
        qmk (Diagram.id 1) := by
      rw [Diagram.leftProj_eq_comp, Diagram.eraseN_zero, qmk_comp, qmk_tensor,
        qid_tensor_id, qid_comp, qcast_inv_left]
    rw [hl, qcomp_id]
  · rw [qpair_rightProj, ← qcomp_eraseN_quot a, qcomp_assoc]
    congr 1
    exact (qeq_eraseN _).symm

private theorem qadd_assoc {n : ℕ} (a b c : DiagramQuot n 1) :
    qadd (qadd a b) c = qadd a (qadd b c) := by
  unfold qadd
  have hL : qpair ((qpair a b).comp (qmk Diagram.xor)) c =
      (qpair (qpair a b) c).comp ((qmk Diagram.xor).tensor (qmk (Diagram.id 1))) := by
    rw [qpair_tensor, qcomp_id]
  have hR : qpair a ((qpair b c).comp (qmk Diagram.xor)) =
      (qpair a (qpair b c)).comp ((qmk (Diagram.id 1)).tensor (qmk Diagram.xor)) := by
    rw [qpair_tensor, qcomp_id]
  have hx := qsound DiagramEq.xor_assoc
  simp only [qmk_comp, qmk_tensor] at hx
  rw [hL, hR, qcomp_assoc, qcomp_assoc, hx, ← qcomp_assoc, qpair_assoc]

private theorem qzero_add {n : ℕ} (a : DiagramQuot n 1) : qadd (qzero n) a = a := by
  unfold qadd qzero
  have h1 : qpair (qmk (Diagram.constFalse n)) a =
      a.comp ((qcast (Nat.zero_add 1).symm).comp
        ((qmk Diagram.falseGate).tensor (qmk (Diagram.id 1)))) := by
    calc
      qpair (qmk (Diagram.constFalse n)) a
        = (qpair (qmk (Diagram.eraseN n)) a).comp
            ((qmk Diagram.falseGate).tensor (qmk (Diagram.id 1))) := by
          rw [qpair_tensor, qcomp_id]; rfl
      _ = _ := by rw [qpair_eraseN_left a, qcomp_assoc]
  have hx := qsound DiagramEq.xor_false_left
  simp only [qmk_comp, qmk_tensor] at hx
  rw [h1, qcomp_assoc, qcomp_assoc, hx, qcomp_id]

private theorem qadd_comm {n : ℕ} (a b : DiagramQuot n 1) : qadd a b = qadd b a := by
  unfold qadd
  have hx := qsound DiagramEq.xor_comm
  rw [qmk_comp] at hx
  conv_lhs => rw [← hx]
  rw [← qcomp_assoc, qpair_swap]

private theorem qadd_zero {n : ℕ} (a : DiagramQuot n 1) : qadd a (qzero n) = a := by
  rw [qadd_comm, qzero_add]

private theorem qadd_self {n : ℕ} (a : DiagramQuot n 1) : qadd a a = qzero n := by
  unfold qadd qzero
  have hdup : qpair a a = a.comp (qmk Diagram.dup) := by
    rw [← qdupN_one, qdup_eq_qpair_id 1, qcomp_qpair, qcomp_id]
  have hx := qsound DiagramEq.xor_self
  simp only [qmk_comp] at hx
  rw [hdup, qcomp_assoc, hx, ← qcomp_assoc, ← qeraseN_one, qcomp_eraseN_quot]
  rfl

private theorem qmul_assoc {n : ℕ} (a b c : DiagramQuot n 1) :
    qmul (qmul a b) c = qmul a (qmul b c) := by
  unfold qmul
  have hL : qpair ((qpair a b).comp (qmk Diagram.and)) c =
      (qpair (qpair a b) c).comp ((qmk Diagram.and).tensor (qmk (Diagram.id 1))) := by
    rw [qpair_tensor, qcomp_id]
  have hR : qpair a ((qpair b c).comp (qmk Diagram.and)) =
      (qpair a (qpair b c)).comp ((qmk (Diagram.id 1)).tensor (qmk Diagram.and)) := by
    rw [qpair_tensor, qcomp_id]
  have ha := qsound DiagramEq.and_assoc
  simp only [qmk_comp, qmk_tensor] at ha
  rw [hL, hR, qcomp_assoc, qcomp_assoc, ha, ← qcomp_assoc, qpair_assoc]

private theorem qone_mul {n : ℕ} (a : DiagramQuot n 1) : qmul (qone n) a = a := by
  unfold qmul qone
  have h1 : qpair (qmk (Diagram.constTrue n)) a =
      a.comp ((qcast (Nat.zero_add 1).symm).comp
        ((qmk Diagram.trueGate).tensor (qmk (Diagram.id 1)))) := by
    calc
      qpair (qmk (Diagram.constTrue n)) a
        = (qpair (qmk (Diagram.eraseN n)) a).comp
            ((qmk Diagram.trueGate).tensor (qmk (Diagram.id 1))) := by
          rw [qpair_tensor, qcomp_id]; rfl
      _ = _ := by rw [qpair_eraseN_left a, qcomp_assoc]
  have ha := qsound DiagramEq.and_true_left
  simp only [qmk_comp, qmk_tensor] at ha
  rw [h1, qcomp_assoc, qcomp_assoc, ha, qcomp_id]

private theorem qmul_comm {n : ℕ} (a b : DiagramQuot n 1) : qmul a b = qmul b a := by
  unfold qmul
  have ha := qsound DiagramEq.and_comm
  rw [qmk_comp] at ha
  conv_lhs => rw [← ha]
  rw [← qcomp_assoc, qpair_swap]

private theorem qmul_one {n : ℕ} (a : DiagramQuot n 1) : qmul a (qone n) = a := by
  rw [qmul_comm, qone_mul]

private theorem qmul_zero {n : ℕ} (a : DiagramQuot n 1) : qmul a (qzero n) = qzero n := by
  unfold qmul qzero
  have ha := qsound DiagramEq.and_false_right
  simp only [qmk_comp, qmk_tensor] at ha
  calc
    (qpair a (qmk (Diagram.constFalse n))).comp (qmk Diagram.and)
      = ((qpair a (qmk (Diagram.eraseN n))).comp
          ((qmk (Diagram.id 1)).tensor (qmk Diagram.falseGate))).comp (qmk Diagram.and) := by
        rw [qpair_tensor, qcomp_id]; rfl
    _ = a.comp ((qcast (Nat.add_zero 1).symm).comp
          (((qmk (Diagram.id 1)).tensor (qmk Diagram.falseGate)).comp (qmk Diagram.and))) := by
        rw [qpair_eraseN_right a, qcomp_assoc, qcomp_assoc]
    _ = a.comp ((qmk Diagram.erase).comp (qmk Diagram.falseGate)) := by
        rw [ha]
    _ = qmk (Diagram.constFalse n) := by
        rw [← qcomp_assoc, ← qeraseN_one, qcomp_eraseN_quot]; rfl

private theorem qzero_mul {n : ℕ} (a : DiagramQuot n 1) : qmul (qzero n) a = qzero n := by
  rw [qmul_comm, qmul_zero]

private theorem qright_distrib {n : ℕ} (a b c : DiagramQuot n 1) :
    qmul (qadd a b) c = qadd (qmul a c) (qmul b c) := by
  unfold qmul qadd
  have hL : qpair ((qpair a b).comp (qmk Diagram.xor)) c =
      (qpair (qpair a b) c).comp ((qmk Diagram.xor).tensor (qmk (Diagram.id 1))) := by
    rw [qpair_tensor, qcomp_id]
  have hR : qpair ((qpair a c).comp (qmk Diagram.and)) ((qpair b c).comp (qmk Diagram.and)) =
      (qpair (qpair a c) (qpair b c)).comp ((qmk Diagram.and).tensor (qmk Diagram.and)) := by
    rw [qpair_tensor]
  have hd := qsound DiagramEq.and_distrib_right
  simp only [qmk_comp, qmk_tensor] at hd
  rw [hL, hR, qcomp_assoc, hd, ← qcomp_assoc, qcomp_assoc (qpair (qpair a c) (qpair b c))]
  congr 1
  have hdup_c : c.comp (qmk Diagram.dup) = qpair c c := by
    rw [← qdupN_one, qdup_eq_qpair_id 1, qcomp_qpair, qcomp_id]
  have hwire4 :
      (qpair (qpair a b) c).comp
        (((qmk (Diagram.id 2)).tensor (qmk Diagram.dup)).comp
          ((qcast (Nat.add_assoc 1 1 2)).comp
            (((qmk (Diagram.id 1)).tensor
              ((qcast (Nat.add_assoc 1 1 1).symm).comp
                ((qmk (Diagram.swap 1 1)).tensor (qmk (Diagram.id 1))))).comp
              (qcast (by omega : 1 + (2 + 1) = 2 + 2))))) =
      qpair (qpair a c) (qpair b c) := by
    rw [← qcomp_assoc, qpair_tensor, qcomp_id, hdup_c, ← qcomp_assoc, qpair_assoc,
      ← qcomp_assoc, qpair_tensor, qcomp_id]
    have hinner :
        (qpair b (qpair c c)).comp
          ((qcast (Nat.add_assoc 1 1 1).symm).comp
            ((qmk (Diagram.swap 1 1)).tensor (qmk (Diagram.id 1)))) =
        qpair (qpair c b) c := by
      rw [← qpair_assoc, qcomp_assoc, ← qcomp_assoc (qcast (Nat.add_assoc 1 1 1)),
        qcast_inv_right, qid_comp, qpair_tensor, qpair_swap, qcomp_id]
    rw [hinner]
    have hcb : qpair (qpair c b) c =
        (qpair c (qpair b c)).comp (qcast (Nat.add_assoc 1 1 1).symm) := by
      rw [← qpair_assoc c b c, qcomp_assoc, qcast_inv_right, qcomp_id]
    calc
      (qpair a (qpair (qpair c b) c)).comp (qcast (by omega : 1 + (2 + 1) = 2 + 2))
        = ((qpair a (qpair c (qpair b c))).comp
            (qcast (by omega : 1 + (1 + 2) = 1 + (2 + 1)))).comp
            (qcast (by omega : 1 + (2 + 1) = 2 + 2)) := by
          congr 1
          rw [hcb, ← qcomp_id a, ← qpair_tensor, qcomp_id]
          congr 1
          rw [← qcast_rfl 1, qcast_tensor]
      _ = (qpair a (qpair c (qpair b c))).comp (qcast (Nat.add_assoc 1 1 2).symm) := by
          rw [qcomp_assoc, qcast_trans]
      _ = qpair (qpair a c) (qpair b c) := by
          rw [← qpair_assoc a c (qpair b c), qcomp_assoc, qcast_inv_right, qcomp_id]
  exact hwire4

private theorem qleft_distrib {n : ℕ} (a b c : DiagramQuot n 1) :
    qmul a (qadd b c) = qadd (qmul a b) (qmul a c) := by
  rw [qmul_comm a _, qmul_comm a b, qmul_comm a c]
  exact qright_distrib b c a

/-- Commutative Boolean ring structure on single-output `DiagramQuot n 1`. -/
private local instance instCommRingDiagramQuot (n : ℕ) : CommRing (DiagramQuot n 1) where
  zero := qzero n
  one := qone n
  add := qadd
  mul := qmul
  neg a := a
  nsmul k a := if Even k then qzero n else a
  nsmul_zero a := by
    change (if Even (0 : ℕ) then qzero n else a) = qzero n
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp only [h0, ↓reduceIte]
  nsmul_succ k a := by
    change (if Even (k + 1) then qzero n else a) = qadd (if Even k then qzero n else a) a
    by_cases h : Even k
    · have h' : ¬ Even (k + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      simp only [h, h', ↓reduceIte]
      exact (qzero_add a).symm
    · have h' : Even (k + 1) := by rw [Nat.even_add_one]; exact h
      simp only [h, h', ↓reduceIte]
      exact (qadd_self a).symm
  zsmul k a := if Even k then qzero n else a
  zsmul_zero' a := by
    change (if Even (0 : ℤ) then qzero n else a) = qzero n
    have h0 : Even (0 : ℤ) := ⟨0, rfl⟩
    simp only [h0, ↓reduceIte]
  zsmul_succ' k a := by
    change (if Even ((k : ℤ) + 1) then qzero n else a) =
      qadd (if Even (k : ℤ) then qzero n else a) a
    by_cases h : Even (k : ℤ)
    · have h' : ¬ Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
      simp only [h, h', ↓reduceIte]
      exact (qzero_add a).symm
    · have h' : Even ((k : ℤ) + 1) := by rw [Int.even_add_one]; exact h
      simp only [h, h', ↓reduceIte]
      exact (qadd_self a).symm
  zsmul_neg' k a := by
    change (if Even (Int.negSucc k) then qzero n else a) =
      (if Even ((k + 1 : ℕ) : ℤ) then qzero n else a)
    have hev : Even (Int.negSucc k) ↔ Even ((k + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq, even_neg]
      push_cast; rfl
    simp only [hev]
  add_assoc := qadd_assoc
  zero_add := qzero_add
  add_zero := qadd_zero
  add_comm := qadd_comm
  neg_add_cancel := qadd_self
  mul_assoc := qmul_assoc
  one_mul := qone_mul
  mul_one := qmul_one
  mul_comm := qmul_comm
  left_distrib := qleft_distrib
  right_distrib := qright_distrib
  zero_mul := qzero_mul
  mul_zero := qmul_zero

private theorem qquot_add_self {n : ℕ} (a : DiagramQuot n 1) : a + a = 0 :=
  qadd_self a

private theorem qquot_mul_self {n : ℕ} (a : DiagramQuot n 1) : a * a = a := by
  change (qpair a a).comp (qmk Diagram.and) = a
  have hdup : qpair a a = a.comp (qmk Diagram.dup) := by
    rw [← qdupN_one, qdup_eq_qpair_id 1, qcomp_qpair, qcomp_id]
  have ha := qsound DiagramEq.and_self
  rw [qmk_comp] at ha
  rw [hdup, qcomp_assoc, ha, qcomp_id]

private def qprecompRingHom {n m : ℕ} (f : DiagramQuot n m) :
    DiagramQuot m 1 →+* DiagramQuot n 1 where
  toFun g := f.comp g
  map_one' := by
    change f.comp (qmk (Diagram.constTrue m)) = qmk (Diagram.constTrue n)
    rw [Diagram.constTrue_eq_comp, Diagram.constTrue_eq_comp,
      qmk_comp, qmk_comp, ← qcomp_assoc, qcomp_eraseN_quot]
  map_mul' a b := by
    change f.comp ((qpair a b).comp (qmk Diagram.and)) =
      (qpair (f.comp a) (f.comp b)).comp (qmk Diagram.and)
    rw [← qcomp_assoc, qcomp_qpair]
  map_zero' := by
    change f.comp (qmk (Diagram.constFalse m)) = qmk (Diagram.constFalse n)
    rw [Diagram.constFalse_eq_comp, Diagram.constFalse_eq_comp,
      qmk_comp, qmk_comp, ← qcomp_assoc, qcomp_eraseN_quot]
  map_add' a b := by
    change f.comp ((qpair a b).comp (qmk Diagram.xor)) =
      (qpair (f.comp a) (f.comp b)).comp (qmk Diagram.xor)
    rw [← qcomp_assoc, qcomp_qpair]

private def qevalRingHom (n : ℕ) : DiagramQuot n 1 →+* (BitString n → Bool) where
  toFun a x := a.evalFun x 0
  map_one' := by funext x; exact Diagram.constTrue_evalFun n x 0
  map_mul' a b := by
    induction a using DiagramQuot.ind with
    | _ da =>
      induction b using DiagramQuot.ind with
      | _ db =>
        funext x
        exact Diagram.combineBin_and_evalFun da db x 0
  map_zero' := by funext x; exact Diagram.constFalse_evalFun n x 0
  map_add' a b := by
    induction a using DiagramQuot.ind with
    | _ da =>
      induction b using DiagramQuot.ind with
      | _ db =>
        funext x
        exact Diagram.combineBin_xor_evalFun da db x 0

/-! ### Coordinate Generation and Algebraic Normal Form in `DiagramQuot n 1` -/

/-- Subring of `DiagramQuot n 1` generated by the `n` coordinate projections `projWire i`. -/
private def qgenSubring (n : ℕ) : Subring (DiagramQuot n 1) :=
  Subring.closure (Set.range fun i : Fin n ↦ qmk (Diagram.projWire i))

private theorem qprojWire_zero_eq_id :
    qmk (Diagram.projWire (0 : Fin 1)) = qmk (Diagram.id 1) := by
  rw [Diagram.projWire_succ]
  simp only [Fin.val_zero, Nat.not_lt_zero, ↓reduceDIte]
  rw [Diagram.rightProj_eq_comp, Diagram.eraseN_zero, qmk_comp, qmk_tensor, qid_tensor_id,
    show qmk (Diagram.cast (Nat.zero_add 1)) = qcast (rfl : 1 = 1) from rfl, qcast_rfl, qcomp_id]

private theorem qprojWire_two_zero :
    qmk (Diagram.projWire (0 : Fin 2)) = qmk (Diagram.leftProj 1 1) := by
  rw [Diagram.projWire_succ]
  simp only [Fin.val_zero, Nat.lt_one_iff, ↓reduceDIte]
  rw [qmk_comp, show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl, qprojWire_zero_eq_id, qcomp_id]

private theorem qprojWire_two_one :
    qmk (Diagram.projWire (1 : Fin 2)) = qmk (Diagram.rightProj 1 1) := by
  rw [Diagram.projWire_succ]
  simp only [Fin.val_one, lt_irrefl, ↓reduceDIte]

private theorem qleftProj_comp_projWire (n m : ℕ) (i : Fin n) :
    (qmk (Diagram.leftProj n m)).comp (qmk (Diagram.projWire i)) =
      qmk (Diagram.projWire (Fin.castAdd m i)) := by
  induction m with
  | zero =>
    rw [Diagram.leftProj_eq_comp, Diagram.eraseN_zero, qmk_comp, qmk_tensor, qid_tensor_id,
      show qmk (Diagram.cast (Nat.add_zero n)) = qcast (rfl : n = n) from rfl, qcast_rfl]
    change ((qmk (Diagram.id n)).comp (qmk (Diagram.id n))).comp (qmk (Diagram.projWire i)) = _
    rw [qcomp_id, qid_comp]
    rfl
  | succ m ih =>
    have hsplit : qmk (Diagram.leftProj n (m + 1)) =
        (qmk (Diagram.leftProj (n + m) 1)).comp (qmk (Diagram.leftProj n m)) := by
      simpa only [qcast_rfl, qid_comp] using qcast_leftProj n m 1
    rw [hsplit, qcomp_assoc, ih]
    have hpw : Diagram.projWire (Fin.castAdd (m + 1) i) =
        (Diagram.leftProj (n + m) 1).comp (Diagram.projWire (Fin.castAdd m i)) := by
      rw [Diagram.projWire_succ (n := n + m)]
      have hlt : (Fin.castAdd (m + 1) i).val < n + m := by dsimp; omega
      simp only [hlt, ↓reduceDIte]
      congr 2
    rw [hpw, qmk_comp]

private theorem qrightProj_comp_projWire (n m : ℕ) (i : Fin m) :
    (qmk (Diagram.rightProj n m)).comp (qmk (Diagram.projWire i)) =
      qmk (Diagram.projWire (Fin.natAdd n i)) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    by_cases hi : i.val < m
    · have hpw : Diagram.projWire i =
          (Diagram.leftProj m 1).comp (Diagram.projWire ⟨i.val, hi⟩) := by
        rw [Diagram.projWire_succ]; simp only [hi, ↓reduceDIte]
      have hpw2 : Diagram.projWire (Fin.natAdd n i) =
          (Diagram.leftProj (n + m) 1).comp (Diagram.projWire (Fin.natAdd n ⟨i.val, hi⟩)) := by
        rw [Diagram.projWire_succ (n := n + m)]
        have hlt : (Fin.natAdd n i).val < n + m := by dsimp; omega
        simp only [hlt, ↓reduceDIte]
        congr 2
      have hcomm :
          (qmk (Diagram.rightProj n (m + 1))).comp (qmk (Diagram.leftProj m 1)) =
          (qmk (Diagram.leftProj (n + m) 1)).comp (qmk (Diagram.rightProj n m)) := by
        simpa only [qcast_rfl, qid_comp] using qcast_rightProj_leftProj n m 1
      rw [hpw, qmk_comp, ← qcomp_assoc, hcomm, qcomp_assoc, ih ⟨i.val, hi⟩, hpw2, qmk_comp]
    · have hlast : i = Fin.last m := Fin.ext (by dsimp [Fin.last]; omega)
      subst hlast
      have hpw : Diagram.projWire (Fin.last m) = Diagram.rightProj m 1 := by
        rw [Diagram.projWire_succ]; simp only [Fin.val_last, lt_irrefl, ↓reduceDIte]
      have hpw2 : Diagram.projWire (Fin.natAdd n (Fin.last m)) = Diagram.rightProj (n + m) 1 := by
        rw [Diagram.projWire_succ (n := n + m)]
        have hnl : ¬ (Fin.natAdd n (Fin.last m)).val < n + m := by dsimp [Fin.last]; omega
        simp only [hnl, ↓reduceDIte]
      rw [hpw, hpw2]
      simpa only [qcast_rfl, qid_comp] using qcast_rightProj_rightProj n m 1

private theorem qmem_genSubring {n m : ℕ} (d : Diagram n m) (i : Fin m) :
    (qmk d).comp (qmk (Diagram.projWire i)) ∈ qgenSubring n := by
  induction d with
  | id n =>
    rw [qid_comp]
    exact Subring.subset_closure ⟨i, rfl⟩
  | cast h =>
    subst h
    rw [show qmk (Diagram.cast rfl) = qcast rfl from rfl, qcast_rfl, qid_comp]
    exact Subring.subset_closure ⟨i, rfl⟩
  | comp d₁ d₂ ih₁ ih₂ =>
    rw [qmk_comp, qcomp_assoc]
    have h2 : (qmk d₂).comp (qmk (Diagram.projWire i)) ∈ qgenSubring _ := ih₂ i
    have hmap : ∀ x ∈ qgenSubring _, qprecompRingHom (qmk d₁) x ∈ qgenSubring _ := by
      intro x hx
      refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩; exact ih₁ j
      · exact (qprecompRingHom (qmk d₁)).map_zero ▸ Subring.zero_mem _
      · exact (qprecompRingHom (qmk d₁)).map_one ▸ Subring.one_mem _
      · intro a b _ _ ha hb
        rw [map_add]; exact Subring.add_mem _ ha hb
      · intro a _ ha
        rw [map_neg]; exact Subring.neg_mem _ ha
      · intro a b _ _ ha hb
        rw [map_mul]; exact Subring.mul_mem _ ha hb
    exact hmap _ h2
  | @tensor n₁ m₁ n₂ m₂ d₁ d₂ ih₁ ih₂ =>
    rw [qmk_tensor]
    by_cases hi : i.val < m₁
    · have hpw : qmk (Diagram.projWire i) =
          (qmk (Diagram.leftProj m₁ m₂)).comp (qmk (Diagram.projWire ⟨i.val, hi⟩)) := by
        rw [qleftProj_comp_projWire]
        congr 2
      have hcomm : ((qmk d₁).tensor (qmk d₂)).comp (qmk (Diagram.leftProj m₁ m₂)) =
          (qmk (Diagram.leftProj n₁ n₂)).comp (qmk d₁) := by
        rw [Diagram.leftProj_eq_comp, Diagram.leftProj_eq_comp, qmk_comp, qmk_tensor,
          qmk_comp, qmk_tensor, ← qcomp_assoc, qtensor_comp, qcomp_id,
          qcomp_eraseN, ← qid_comp (qmk d₁), ← qcomp_id (qmk (Diagram.eraseN n₂)), ← qtensor_comp,
          qcomp_assoc, qtensor_right_unit, ← qcomp_assoc, qcomp_id, qid_comp]
      rw [hpw, ← qcomp_assoc, hcomm, qcomp_assoc]
      have hmap : ∀ x ∈ qgenSubring n₁,
          qprecompRingHom (qmk (Diagram.leftProj n₁ n₂)) x ∈ qgenSubring (n₁ + n₂) := by
        intro x hx
        refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨j, rfl⟩
          change (qmk (Diagram.leftProj n₁ n₂)).comp (qmk (Diagram.projWire j)) ∈ _
          rw [qleftProj_comp_projWire]
          exact Subring.subset_closure ⟨_, rfl⟩
        · rw [map_zero]; exact Subring.zero_mem _
        · rw [map_one]; exact Subring.one_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Subring.add_mem _ ha hb
        · intro a _ ha; rw [map_neg]; exact Subring.neg_mem _ ha
        · intro a b _ _ ha hb; rw [map_mul]; exact Subring.mul_mem _ ha hb
      exact hmap _ (ih₁ ⟨i.val, hi⟩)
    · have hpw : qmk (Diagram.projWire i) =
          (qmk (Diagram.rightProj m₁ m₂)).comp (qmk (Diagram.projWire ⟨i.val - m₁, by omega⟩)) := by
        rw [qrightProj_comp_projWire]
        congr 2; ext; dsimp; omega
      have hcomm : ((qmk d₁).tensor (qmk d₂)).comp (qmk (Diagram.rightProj m₁ m₂)) =
          (qmk (Diagram.rightProj n₁ n₂)).comp (qmk d₂) := by
        rw [Diagram.rightProj_eq_comp, Diagram.rightProj_eq_comp, qmk_comp, qmk_tensor,
          qmk_comp, qmk_tensor, ← qcomp_assoc, qtensor_comp, qcomp_id,
          qcomp_eraseN, ← qid_comp (qmk d₂), ← qcomp_id (qmk (Diagram.eraseN n₁)), ← qtensor_comp,
          qcomp_assoc, qtensor_left_unit, ← qcomp_assoc, qcomp_id, qid_comp]
      rw [hpw, ← qcomp_assoc, hcomm, qcomp_assoc]
      have hmap : ∀ x ∈ qgenSubring n₂,
          qprecompRingHom (qmk (Diagram.rightProj n₁ n₂)) x ∈ qgenSubring (n₁ + n₂) := by
        intro x hx
        refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨j, rfl⟩
          change (qmk (Diagram.rightProj n₁ n₂)).comp (qmk (Diagram.projWire j)) ∈ _
          rw [qrightProj_comp_projWire]
          exact Subring.subset_closure ⟨_, rfl⟩
        · rw [map_zero]; exact Subring.zero_mem _
        · rw [map_one]; exact Subring.one_mem _
        · intro a b _ _ ha hb; rw [map_add]; exact Subring.add_mem _ ha hb
        · intro a _ ha; rw [map_neg]; exact Subring.neg_mem _ ha
        · intro a b _ _ ha hb; rw [map_mul]; exact Subring.mul_mem _ ha hb
      exact hmap _ (ih₂ ⟨i.val - m₁, by omega⟩)
  | swap n m =>
    by_cases hi : i.val < m
    · have hpw : qmk (Diagram.projWire i) =
          (qmk (Diagram.leftProj m n)).comp (qmk (Diagram.projWire ⟨i.val, hi⟩)) := by
        rw [qleftProj_comp_projWire]; congr 2
      have hsw : (qmk (Diagram.swap n m)).comp (qmk (Diagram.leftProj m n)) =
          qmk (Diagram.rightProj n m) := by
        rw [Diagram.leftProj_eq_comp, Diagram.rightProj_eq_comp, qmk_comp, qmk_tensor,
          qmk_comp, qmk_tensor, ← qcomp_assoc, ← qswap_natural,
          qcomp_assoc, qsound (DiagramEq.swap_zero_left m), qcast_trans]
      rw [hpw, ← qcomp_assoc, hsw, qrightProj_comp_projWire]
      exact Subring.subset_closure ⟨_, rfl⟩
    · have hpw : qmk (Diagram.projWire i) =
          (qmk (Diagram.rightProj m n)).comp (qmk (Diagram.projWire ⟨i.val - m, by omega⟩)) := by
        rw [qrightProj_comp_projWire]; congr 2; ext; dsimp; omega
      have hsw : (qmk (Diagram.swap n m)).comp (qmk (Diagram.rightProj m n)) =
          qmk (Diagram.leftProj n m) := by
        rw [Diagram.rightProj_eq_comp, Diagram.leftProj_eq_comp, qmk_comp, qmk_tensor,
          qmk_comp, qmk_tensor, ← qcomp_assoc, ← qswap_natural,
          qcomp_assoc, qsound (DiagramEq.swap_zero_right n), qcast_trans]
      rw [hpw, ← qcomp_assoc, hsw, qleftProj_comp_projWire]
      exact Subring.subset_closure ⟨_, rfl⟩
  | xor =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [qprojWire_zero_eq_id, qcomp_id]
    have hadd : qmk Diagram.xor =
        qmk (Diagram.projWire (0 : Fin 2)) + qmk (Diagram.projWire (1 : Fin 2)) := by
      change qmk Diagram.xor =
        (qpair (qmk (Diagram.projWire (0 : Fin 2))) (qmk (Diagram.projWire (1 : Fin 2)))).comp
          (qmk Diagram.xor)
      have hid2 : qpair (qmk (Diagram.projWire (0 : Fin 2))) (qmk (Diagram.projWire (1 : Fin 2))) =
          qmk (Diagram.id 2) := by
        rw [qprojWire_two_zero, qprojWire_two_one]
        simpa only [qid_comp] using qpair_eta (n := 1) (m := 1) (qmk (Diagram.id 2))
      rw [hid2, qid_comp]
    rw [hadd]
    exact Subring.add_mem _ (Subring.subset_closure ⟨0, rfl⟩) (Subring.subset_closure ⟨1, rfl⟩)
  | and =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [qprojWire_zero_eq_id, qcomp_id]
    have hmul : qmk Diagram.and =
        qmk (Diagram.projWire (0 : Fin 2)) * qmk (Diagram.projWire (1 : Fin 2)) := by
      change qmk Diagram.and =
        (qpair (qmk (Diagram.projWire (0 : Fin 2))) (qmk (Diagram.projWire (1 : Fin 2)))).comp
          (qmk Diagram.and)
      have hid2 : qpair (qmk (Diagram.projWire (0 : Fin 2))) (qmk (Diagram.projWire (1 : Fin 2))) =
          qmk (Diagram.id 2) := by
        rw [qprojWire_two_zero, qprojWire_two_one]
        simpa only [qid_comp] using qpair_eta (n := 1) (m := 1) (qmk (Diagram.id 2))
      rw [hid2, qid_comp]
    rw [hmul]
    exact Subring.mul_mem _ (Subring.subset_closure ⟨0, rfl⟩) (Subring.subset_closure ⟨1, rfl⟩)
  | falseGate =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [qprojWire_zero_eq_id, qcomp_id]
    have hz : qmk Diagram.falseGate = (0 : DiagramQuot 0 1) := by
      change qmk Diagram.falseGate = qmk ((Diagram.id 0).comp Diagram.falseGate)
      rw [qmk_comp, qid_comp]
    rw [hz]
    exact Subring.zero_mem _
  | trueGate =>
    have hi : i = 0 := Fin.ext (by omega)
    subst hi
    rw [qprojWire_zero_eq_id, qcomp_id]
    have ho : qmk Diagram.trueGate = (1 : DiagramQuot 0 1) := by
      change qmk Diagram.trueGate = qmk ((Diagram.id 0).comp Diagram.trueGate)
      rw [qmk_comp, qid_comp]
    rw [ho]
    exact Subring.one_mem _
  | dup =>
    fin_cases i
    · change (qmk Diagram.dup).comp (qmk (Diagram.projWire (0 : Fin 2))) ∈ qgenSubring 1
      rw [qprojWire_two_zero, ← qdupN_one, qdupN_leftProj, ← qprojWire_zero_eq_id]
      exact Subring.subset_closure ⟨0, rfl⟩
    · change (qmk Diagram.dup).comp (qmk (Diagram.projWire (1 : Fin 2))) ∈ qgenSubring 1
      rw [qprojWire_two_one, ← qdupN_one, qdupN_rightProj, ← qprojWire_zero_eq_id]
      exact Subring.subset_closure ⟨0, rfl⟩
  | erase => exact Fin.elim0 i

private def anfQuot (n : ℕ) (c : Finset (Fin n) → Bool) : DiagramQuot n 1 :=
  ∑ S : Finset (Fin n), if c S then ∏ i ∈ S, qmk (Diagram.projWire i) else 0

private theorem anfQuot_add (n : ℕ) (c₁ c₂ : Finset (Fin n) → Bool) :
    anfQuot n c₁ + anfQuot n c₂ = anfQuot n (c₁ + c₂) := by
  unfold anfQuot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  change (if c₁ S then _ else 0) + (if c₂ S then _ else 0) =
    if (c₁ S ^^ c₂ S) then _ else 0
  cases c₁ S <;> cases c₂ S <;> simp [qquot_add_self]

private theorem anfQuot_mul (n : ℕ) (c₁ c₂ : Finset (Fin n) → Bool) :
    anfQuot n c₁ * anfQuot n c₂ =
      anfQuot n (fun U ↦ ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
        if S₁ ∪ S₂ = U then c₁ S₁ * c₂ S₂ else 0) := by
  have hprod_union : ∀ S₁ S₂ : Finset (Fin n),
      (∏ i ∈ S₁, qmk (Diagram.projWire i)) * (∏ j ∈ S₂, qmk (Diagram.projWire j)) =
        ∏ k ∈ S₁ ∪ S₂, qmk (Diagram.projWire k) := by
    intro S₁ S₂
    rw [← Finset.prod_sdiff (Finset.subset_union_left : S₁ ⊆ S₁ ∪ S₂)]
    have hsplit : S₂ = (S₂ ∩ S₁) ∪ ((S₁ ∪ S₂) \ S₁) := by
      ext k; simp
    have hdisj : Disjoint (S₂ ∩ S₁) ((S₁ ∪ S₂) \ S₁) := by
      rw [Finset.disjoint_left]
      intro k h1 h2
      simp only [Finset.mem_inter, Finset.mem_sdiff] at h1 h2
      exact h2.2 h1.2
    conv_lhs => rw [hsplit, Finset.prod_union hdisj]
    have hsub : S₂ ∩ S₁ ⊆ S₁ := Finset.inter_subset_right
    conv_lhs => rw [← Finset.prod_sdiff hsub]
    have hsq : ∀ T : Finset (Fin n),
        (∏ i ∈ T, qmk (Diagram.projWire i)) * (∏ i ∈ T, qmk (Diagram.projWire i)) =
          ∏ i ∈ T, qmk (Diagram.projWire i) := by
      intro T; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ qquot_mul_self _
    calc
      ((∏ i ∈ S₁ \ (S₂ ∩ S₁), qmk (Diagram.projWire i)) *
          (∏ i ∈ S₂ ∩ S₁, qmk (Diagram.projWire i))) *
        ((∏ i ∈ S₂ ∩ S₁, qmk (Diagram.projWire i)) *
          (∏ i ∈ (S₁ ∪ S₂) \ S₁, qmk (Diagram.projWire i)))
        = (∏ i ∈ S₁ \ (S₂ ∩ S₁), qmk (Diagram.projWire i)) *
          ((∏ i ∈ S₂ ∩ S₁, qmk (Diagram.projWire i)) *
            (∏ i ∈ S₂ ∩ S₁, qmk (Diagram.projWire i))) *
          (∏ i ∈ (S₁ ∪ S₂) \ S₁, qmk (Diagram.projWire i)) := by ring
      _ = ((∏ i ∈ S₁ \ (S₂ ∩ S₁), qmk (Diagram.projWire i)) *
            (∏ i ∈ S₂ ∩ S₁, qmk (Diagram.projWire i))) *
          (∏ i ∈ (S₁ ∪ S₂) \ S₁, qmk (Diagram.projWire i)) := by rw [hsq]
      _ = (∏ i ∈ S₁, qmk (Diagram.projWire i)) *
          (∏ i ∈ (S₁ ∪ S₂) \ S₁, qmk (Diagram.projWire i)) := by
          rw [Finset.prod_sdiff hsub]
      _ = (∏ i ∈ (S₁ ∪ S₂) \ S₁, qmk (Diagram.projWire i)) *
          (∏ i ∈ S₁, qmk (Diagram.projWire i)) := mul_comm _ _
  have hbool_sum : ∀ {α : Type} (s : Finset α) (f : α → Bool) (a : DiagramQuot n 1),
      (if (∑ x ∈ s, f x) then a else 0) = ∑ x ∈ s, if f x then a else 0 := by
    intro α s f a
    induction s using Finset.cons_induction with
    | empty => simp
    | cons x s hx ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ← ih]
      change (if (f x ^^ ∑ y ∈ s, f y) then a else 0) =
        (if f x then a else 0) + (if (∑ y ∈ s, f y) then a else 0)
      cases f x <;> cases (∑ y ∈ s, f y) <;> simp [qquot_add_self]
  unfold anfQuot
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  trans ∑ U : Finset (Fin n), ∑ S₁ : Finset (Fin n), ∑ S₂ : Finset (Fin n),
      if S₁ ∪ S₂ = U then
        (if c₁ S₁ then ∏ i ∈ S₁, qmk (Diagram.projWire i) else 0) *
          (if c₂ S₂ then ∏ j ∈ S₂, qmk (Diagram.projWire j) else 0)
      else 0
  · conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    symm
    rw [Finset.sum_eq_single (S₁ ∪ S₂)]
    · simp
    · intro U _ hU; simp [hU.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine Finset.sum_congr rfl fun U _ ↦ ?_
    rw [hbool_sum]
    refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
    rw [hbool_sum]
    refine Finset.sum_congr rfl fun S₂ _ ↦ ?_
    by_cases hU : S₁ ∪ S₂ = U
    · simp only [hU, ↓reduceIte]; rw [← hU]
      cases c₁ S₁ <;> cases c₂ S₂ <;> simp [hprod_union, Bool.mul_eq_and]
    · simp [hU]

private theorem exists_anfQuot_eq {n : ℕ} (a : DiagramQuot n 1) :
    ∃ c : Finset (Fin n) → Bool, a = anfQuot n c := by
  have ha : a ∈ qgenSubring n := by
    induction a using DiagramQuot.ind with
    | _ d =>
      have h := qmem_genSubring d 0
      rwa [qprojWire_zero_eq_id, qcomp_id] at h
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ ha
  · rintro _ ⟨i, rfl⟩
    refine ⟨fun S ↦ decide (S = {i}), ?_⟩
    unfold anfQuot
    rw [Finset.sum_eq_single ({i} : Finset (Fin n))]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  · refine ⟨fun _ ↦ false, ?_⟩
    simp [anfQuot]
  · refine ⟨fun S ↦ decide (S = ∅), ?_⟩
    unfold anfQuot
    rw [Finset.sum_eq_single (∅ : Finset (Fin n))]
    · simp
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨c₁ + c₂, anfQuot_add n c₁ c₂⟩
  · rintro _ _ ⟨c, rfl⟩
    exact ⟨c, rfl⟩
  · rintro _ _ _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
    exact ⟨_, anfQuot_mul n c₁ c₂⟩

private theorem qevalRingHom_anfQuot {n : ℕ} (c : Finset (Fin n) → Bool) :
    qevalRingHom n (anfQuot n c) = anfEval c := by
  funext x
  unfold anfQuot
  rw [anfEval_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  cases hc : c S
  · simp [Bool.mul_eq_and, Bool.zero_eq_false]
  · simp only [↓reduceIte, Bool.mul_eq_and, Bool.true_and, map_prod, Finset.prod_apply]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Diagram.projWire_evalFun i x 0

/-- **Completeness of `FinProbVect` string-diagram reasoning** (`main.tex:316`):
two `FinProbVect` string diagrams representing the same correlation matrix are provably
equivalent under the finite PROP presentation `DiagramEq`. -/
theorem diagramEq_complete {n m : ℕ} {d₁ d₂ : Diagram n m} (h : d₁.eval = d₂.eval) :
    DiagramEq d₁ d₂ := by
  apply DiagramQuot.eqv_of_eq
  apply qprojWire_ext
  intro i
  obtain ⟨c₁, hc₁⟩ := exists_anfQuot_eq ((qmk d₁).comp (qmk (Diagram.projWire i)))
  obtain ⟨c₂, hc₂⟩ := exists_anfQuot_eq ((qmk d₂).comp (qmk (Diagram.projWire i)))
  have hev : anfEval c₁ = anfEval c₂ := by
    rw [← qevalRingHom_anfQuot c₁, ← qevalRingHom_anfQuot c₂, ← hc₁, ← hc₂]
    funext x
    have hf : d₁.evalFun = d₂.evalFun := by
      have := congrArg FinProbVect.Hom.toFun h
      simpa only [Diagram.eval_toFun] using this
    change (d₁.comp (Diagram.projWire i)).evalFun x 0 =
      (d₂.comp (Diagram.projWire i)).evalFun x 0
    rw [Diagram.evalFun_comp, Diagram.evalFun_comp, hf]
  rw [hc₁, hc₂, anfEval_injective hev]

end Papers.arxiv_2303_00580
