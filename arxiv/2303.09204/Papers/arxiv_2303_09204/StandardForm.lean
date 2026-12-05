module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: George Kenison, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "The Membership Problem for Hypergeometric Sequences with
   Quadratic Parameters", arXiv:2303.09204, https://arxiv.org/abs/2303.09204. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09204.Computability

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Standard-Form Reduction and Non-Standard-Form Refutation Certificates

This module formalizes the reduction of instances of the Membership Problem to quasi-standard
form (`u₀ ≠ 0`, `t ≠ 0`, `g` has no positive integer roots, `deg f = deg g`, and
`|lc f| = |lc g|`) from Section 2 (`main.tex:232-239`) as a sound and complete `Primrec₂`
refutation certificate `nonStdCert`.

## Main definitions and results

* `HypergeometricInput.IsQuasiStandard`: Conditions `(S1)`–`(S4)` relaxed to allow
  `lc(g) = -lc(f)` as well as `lc(g) = lc(f)`.
* `nonStdCert`, `primrec₂_nonStdCert`: primitive recursive refutation-certificate verifier for
  all non-quasi-standard instances.
* `nonStdCert_sound`, `nonStdCert_complete`: soundness and completeness of `nonStdCert`.
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial

/-- Quasi-standard form (allows `lc(g) = -lc(f)` as well as `lc(g) = lc(f)`):
`u₀ ≠ 0`, `t ≠ 0`, `g` has no positive integer root, `deg f = deg g`, and `|lc f| = |lc g|`. -/
def HypergeometricInput.IsQuasiStandard (inst : HypergeometricInput) : Prop :=
  inst.u₀ ≠ 0 ∧ inst.t ≠ 0 ∧ (∀ n : ℕ, 0 < n → inst.g.eval (n : ℤ) ≠ 0) ∧
    inst.f.natDegree = inst.g.natDegree ∧
    inst.f.leadingCoeff.natAbs = inst.g.leadingCoeff.natAbs

theorem HypergeometricInput.isQuasiStandard_iff (inst : HypergeometricInput) :
    inst.IsQuasiStandard ↔
      inst.u₀ ≠ 0 ∧ inst.t ≠ 0 ∧ (∀ n : ℕ, 0 < n → inst.g.eval (n : ℤ) ≠ 0) ∧
        inst.f.natDegree = inst.g.natDegree ∧
        inst.f.leadingCoeff.natAbs = inst.g.leadingCoeff.natAbs := Iff.rfl

/-- Combined `Primrec₂` refutation certificate for non-quasi-standard instances:
- tag `0`: `u₀ = 0` and `t ≠ 0`;
- tag `1`: `t = 0`, `u₀ ≠ 0`, `g ≠ 0`, and `g` has no roots in `[1, CauchyBound(g)]`;
- tag `2`: `t ≠ 0`, `n₀ ≥ 1`, `g(n₀) = 0`, and `u_n ≠ t` for all `n < n₀`;
- tag `3`: shrinking tail (`P(X) = f(X+1)^2 - g(X+1)^2` positive after shift by `N₀`,
  `|u_{N₀}| < |t|`, and `u_n ≠ t` for all `n < N₀`);
- tag `4`: growing tail (`P(X) = g(X+1)^2 - f(X+1)^2` positive after shift by `N₀`,
  `|u_{N₀}| > |t|`, and `u_n ≠ t` for all `n < N₀`). -/
noncomputable def nonStdCert (inst : HypergeometricInput) (c : ℕ) : Bool :=
  let tag := c.unpair.1
  let param := c.unpair.2
  let fL := polyToList inst.f
  let gL := polyToList inst.g
  if tag = 0 then
    decide (inst.u₀.num = 0) && decide (inst.t.num ≠ 0)
  else if tag = 1 then
    decide (inst.t.num = 0) && decide (inst.u₀.num ≠ 0) && decide (gL ≠ []) &&
      (List.range (polyListCauchyBound gL)).all
        (fun k ↦ decide (polyListEval gL ((k + 1 : ℕ) : ℤ) ≠ 0))
  else if tag = 2 then
    decide (inst.t.num ≠ 0) && decide (1 ≤ param) &&
      decide (polyListEval gL (param : ℤ) = 0) &&
      (List.range param).all (fun n ↦ !(seqEqTarget inst n))
  else if tag = 3 then
    let f1 := polyListShift fL 1
    let g1 := polyListShift gL 1
    let P := polyListSub (polyListMul f1 f1) (polyListMul g1 g1)
    decide (inst.t.num ≠ 0) &&
      polyListAllNonnegPosConst (polyListShift P param) &&
      decide ((seqNum inst param).natAbs * inst.t.den <
        inst.t.num.natAbs * (seqDen inst param).natAbs) &&
      (List.range param).all (fun n ↦ !(seqEqTarget inst n))
  else if tag = 4 then
    let f1 := polyListShift fL 1
    let g1 := polyListShift gL 1
    let P := polyListSub (polyListMul g1 g1) (polyListMul f1 f1)
    decide (inst.t.num ≠ 0) &&
      polyListAllNonnegPosConst (polyListShift P param) &&
      decide (inst.t.num.natAbs * (seqDen inst param).natAbs <
        (seqNum inst param).natAbs * inst.t.den) &&
      (List.range param).all (fun n ↦ !(seqEqTarget inst n))
  else false

theorem primrec₂_nonStdCert : Primrec₂ nonStdCert := by
  have htag : Primrec (fun p : HypergeometricInput × ℕ ↦ p.2.unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)
  have hpar : Primrec (fun p : HypergeometricInput × ℕ ↦ p.2.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)
  have hfL : Primrec (fun p : HypergeometricInput × ℕ ↦ polyToList p.1.f) :=
    primrec_input_fList.comp Primrec.fst
  have hgL : Primrec (fun p : HypergeometricInput × ℕ ↦ polyToList p.1.g) :=
    primrec_input_gList.comp Primrec.fst
  have hu0 : Primrec (fun p : HypergeometricInput × ℕ ↦ p.1.u₀.num) :=
    primrec_input_u0Num.comp Primrec.fst
  have htnum : Primrec (fun p : HypergeometricInput × ℕ ↦ p.1.t.num) :=
    primrec_input_tNum.comp Primrec.fst
  have htden : Primrec (fun p : HypergeometricInput × ℕ ↦ p.1.t.den) :=
    primrec_input_tDen.comp Primrec.fst
  have hnohit : Primrec (fun p : HypergeometricInput × ℕ ↦
      (List.range p.2.unpair.2).all (fun n ↦ !(seqEqTarget p.1 n))) := by
    have hR : PrimrecRel (fun (n : ℕ) (p : HypergeometricInput × ℕ) ↦
        seqEqTarget p.1 n = false) :=
      Primrec.eq.comp (primrec₂_seqEqTarget.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const false)
    have hpred : PrimrecPred (fun p : HypergeometricInput × ℕ ↦
        ∀ n ∈ List.range p.2.unpair.2, seqEqTarget p.1 n = false) :=
      (PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp hpar) Primrec.id
    exact (PrimrecPred.decide hpred).of_eq fun p ↦ by
      apply Bool.eq_iff_iff.mpr
      simp [List.all_eq_true]
  have hb0 : Primrec (fun p : HypergeometricInput × ℕ ↦
      decide (p.1.u₀.num = 0) && decide (p.1.t.num ≠ 0)) :=
    primrec₂_bool_and.comp (PrimrecPred.decide (Primrec.eq.comp hu0 (Primrec.const (0 : ℤ))))
      (PrimrecPred.decide ((Primrec.eq.comp htnum (Primrec.const (0 : ℤ))).not))
  have hb1 : Primrec (fun p : HypergeometricInput × ℕ ↦
      decide (p.1.t.num = 0) && decide (p.1.u₀.num ≠ 0) && decide (polyToList p.1.g ≠ []) &&
        (List.range (polyListCauchyBound (polyToList p.1.g))).all
          (fun k ↦ decide (polyListEval (polyToList p.1.g) ((k + 1 : ℕ) : ℤ) ≠ 0))) := by
    have hR1 : PrimrecRel (fun (k : ℕ) (p : HypergeometricInput × ℕ) ↦
        polyListEval (polyToList p.1.g) ((k + 1 : ℕ) : ℤ) ≠ 0) :=
      (Primrec.eq.comp
        (primrec₂_polyListEval.comp (hgL.comp Primrec.snd)
          (primrec_int_ofNat.comp (Primrec.succ.comp Primrec.fst)))
        (Primrec.const (0 : ℤ))).not
    have hall1 : Primrec (fun p : HypergeometricInput × ℕ ↦
        (List.range (polyListCauchyBound (polyToList p.1.g))).all
          (fun k ↦ decide (polyListEval (polyToList p.1.g) ((k + 1 : ℕ) : ℤ) ≠ 0))) :=
      (PrimrecPred.decide ((PrimrecRel.forall_mem_list hR1).comp
        (Primrec.list_range.comp (primrec_polyListCauchyBound.comp hgL)) Primrec.id)).of_eq
        fun p ↦ by
          apply Bool.eq_iff_iff.mpr
          simp [List.all_eq_true]
    exact primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (PrimrecPred.decide (Primrec.eq.comp htnum (Primrec.const (0 : ℤ))))
          (PrimrecPred.decide ((Primrec.eq.comp hu0 (Primrec.const (0 : ℤ))).not)))
        (PrimrecPred.decide ((Primrec.eq.comp hgL (Primrec.const ([] : List ℤ))).not)))
      hall1
  have hb2 : Primrec (fun p : HypergeometricInput × ℕ ↦
      decide (p.1.t.num ≠ 0) && decide (1 ≤ p.2.unpair.2) &&
        decide (polyListEval (polyToList p.1.g) (p.2.unpair.2 : ℤ) = 0) &&
        (List.range p.2.unpair.2).all (fun n ↦ !(seqEqTarget p.1 n))) :=
    primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (PrimrecPred.decide ((Primrec.eq.comp htnum (Primrec.const (0 : ℤ))).not))
          (PrimrecPred.decide (Primrec.nat_le.comp (Primrec.const 1) hpar)))
        (PrimrecPred.decide (Primrec.eq.comp
          (primrec₂_polyListEval.comp hgL (primrec_int_ofNat.comp hpar)) (Primrec.const (0 : ℤ)))))
      hnohit
  have hf1 : Primrec (fun p : HypergeometricInput × ℕ ↦ polyListShift (polyToList p.1.f) 1) :=
    primrec₂_polyListShift.comp hfL (Primrec.const 1)
  have hg1 : Primrec (fun p : HypergeometricInput × ℕ ↦ polyListShift (polyToList p.1.g) 1) :=
    primrec₂_polyListShift.comp hgL (Primrec.const 1)
  have hP3 : Primrec (fun p : HypergeometricInput × ℕ ↦
      polyListSub (polyListMul (polyListShift (polyToList p.1.f) 1)
        (polyListShift (polyToList p.1.f) 1))
        (polyListMul (polyListShift (polyToList p.1.g) 1)
          (polyListShift (polyToList p.1.g) 1))) :=
    primrec₂_polyListSub.comp
      (primrec₂_polyListMul.comp hf1 hf1) (primrec₂_polyListMul.comp hg1 hg1)
  have hP4 : Primrec (fun p : HypergeometricInput × ℕ ↦
      polyListSub (polyListMul (polyListShift (polyToList p.1.g) 1)
        (polyListShift (polyToList p.1.g) 1))
        (polyListMul (polyListShift (polyToList p.1.f) 1)
          (polyListShift (polyToList p.1.f) 1))) :=
    primrec₂_polyListSub.comp
      (primrec₂_polyListMul.comp hg1 hg1) (primrec₂_polyListMul.comp hf1 hf1)
  have hsn : Primrec (fun p : HypergeometricInput × ℕ ↦ (seqNum p.1 p.2.unpair.2).natAbs) :=
    primrec_int_natAbs.comp (primrec₂_seqNum.comp Primrec.fst hpar)
  have hsd : Primrec (fun p : HypergeometricInput × ℕ ↦ (seqDen p.1 p.2.unpair.2).natAbs) :=
    primrec_int_natAbs.comp (primrec₂_seqDen.comp Primrec.fst hpar)
  have htn : Primrec (fun p : HypergeometricInput × ℕ ↦ p.1.t.num.natAbs) :=
    primrec_int_natAbs.comp htnum
  have hb3 : Primrec (fun p : HypergeometricInput × ℕ ↦
      decide (p.1.t.num ≠ 0) &&
        polyListAllNonnegPosConst (polyListShift
          (polyListSub (polyListMul (polyListShift (polyToList p.1.f) 1)
            (polyListShift (polyToList p.1.f) 1))
            (polyListMul (polyListShift (polyToList p.1.g) 1)
              (polyListShift (polyToList p.1.g) 1))) p.2.unpair.2) &&
        decide ((seqNum p.1 p.2.unpair.2).natAbs * p.1.t.den <
          p.1.t.num.natAbs * (seqDen p.1 p.2.unpair.2).natAbs) &&
        (List.range p.2.unpair.2).all (fun n ↦ !(seqEqTarget p.1 n))) :=
    primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (PrimrecPred.decide ((Primrec.eq.comp htnum (Primrec.const (0 : ℤ))).not))
          (primrec_polyListAllNonnegPosConst.comp (primrec₂_polyListShift.comp hP3 hpar)))
        (PrimrecPred.decide (Primrec.nat_lt.comp (Primrec.nat_mul.comp hsn htden)
          (Primrec.nat_mul.comp htn hsd))))
      hnohit
  have hb4 : Primrec (fun p : HypergeometricInput × ℕ ↦
      decide (p.1.t.num ≠ 0) &&
        polyListAllNonnegPosConst (polyListShift
          (polyListSub (polyListMul (polyListShift (polyToList p.1.g) 1)
            (polyListShift (polyToList p.1.g) 1))
            (polyListMul (polyListShift (polyToList p.1.f) 1)
              (polyListShift (polyToList p.1.f) 1))) p.2.unpair.2) &&
        decide (p.1.t.num.natAbs * (seqDen p.1 p.2.unpair.2).natAbs <
          (seqNum p.1 p.2.unpair.2).natAbs * p.1.t.den) &&
        (List.range p.2.unpair.2).all (fun n ↦ !(seqEqTarget p.1 n))) :=
    primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (PrimrecPred.decide ((Primrec.eq.comp htnum (Primrec.const (0 : ℤ))).not))
          (primrec_polyListAllNonnegPosConst.comp (primrec₂_polyListShift.comp hP4 hpar)))
        (PrimrecPred.decide (Primrec.nat_lt.comp (Primrec.nat_mul.comp htn hsd)
          (Primrec.nat_mul.comp hsn htden))))
      hnohit
  change Primrec (fun p : HypergeometricInput × ℕ ↦ nonStdCert p.1 p.2)
  unfold nonStdCert
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0)) hb0 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1)) hb1 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 2)) hb2 ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 3)) hb3 ?_
  exact Primrec.ite (Primrec.eq.comp htag (Primrec.const 4)) hb4 (Primrec.const false)

private lemma abs_rat_lt_iff_natAbs {inst : HypergeometricInput} (hv : inst.IsValid) (N : ℕ) :
    |inst.seq N| < |inst.t| ↔
      (seqNum inst N).natAbs * inst.t.den < inst.t.num.natAbs * (seqDen inst N).natAbs := by
  rw [seq_eq_seqNum_div_seqDen, abs_div]
  have ht : inst.t = (inst.t.num : ℚ) / (inst.t.den : ℚ) := (Rat.num_div_den inst.t).symm
  conv_lhs => rw [ht, abs_div]
  have hd1 : (0 : ℚ) < |(seqDen inst N : ℚ)| :=
    abs_pos.mpr (by exact_mod_cast seqDen_ne_zero hv N)
  have hd2 : (0 : ℚ) < |(inst.t.den : ℚ)| :=
    abs_pos.mpr (by exact_mod_cast inst.t.den_nz)
  rw [div_lt_div_iff₀ hd1 hd2]
  have h1 : |(seqNum inst N : ℚ)| = ((seqNum inst N).natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 : |(seqDen inst N : ℚ)| = ((seqDen inst N).natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h3 : |(inst.t.num : ℚ)| = (inst.t.num.natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h4 : |(inst.t.den : ℚ)| = (inst.t.den : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [h1, h2, h3, h4]
  exact_mod_cast Iff.rfl

private lemma abs_rat_gt_iff_natAbs {inst : HypergeometricInput} (hv : inst.IsValid) (N : ℕ) :
    |inst.t| < |inst.seq N| ↔
      inst.t.num.natAbs * (seqDen inst N).natAbs < (seqNum inst N).natAbs * inst.t.den := by
  rw [seq_eq_seqNum_div_seqDen, abs_div]
  have ht : inst.t = (inst.t.num : ℚ) / (inst.t.den : ℚ) := (Rat.num_div_den inst.t).symm
  conv_lhs => rw [ht, abs_div]
  have hd1 : (0 : ℚ) < |(seqDen inst N : ℚ)| :=
    abs_pos.mpr (by exact_mod_cast seqDen_ne_zero hv N)
  have hd2 : (0 : ℚ) < |(inst.t.den : ℚ)| :=
    abs_pos.mpr (by exact_mod_cast inst.t.den_nz)
  rw [div_lt_div_iff₀ hd2 hd1]
  have h1 : |(seqNum inst N : ℚ)| = ((seqNum inst N).natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h2 : |(seqDen inst N : ℚ)| = ((seqDen inst N).natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h3 : |(inst.t.num : ℚ)| = (inst.t.num.natAbs : ℚ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h4 : |(inst.t.den : ℚ)| = (inst.t.den : ℚ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [h1, h2, h3, h4]
  exact_mod_cast Iff.rfl

/-- Soundness of `nonStdCert`: if `nonStdCert inst c = true` on a valid input, then `inst.seq`
never hits `inst.t`. -/
theorem nonStdCert_sound (inst : HypergeometricInput) (c : ℕ) (hv : inst.IsValid)
    (hc : nonStdCert inst c = true) : ¬ inst.HasTarget := by
  rw [inst.hasTarget_iff]
  unfold nonStdCert at hc
  dsimp only at hc
  split_ifs at hc with h0 h1 h2 h3 h4
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    have hu0 : inst.u₀ = 0 := Rat.num_eq_zero.mp hc.1
    have ht0 : inst.t ≠ 0 := fun h ↦ hc.2 (Rat.num_eq_zero.mpr h)
    rintro ⟨n, hn⟩
    rw [inst.seq_eq_mul_prod, hu0, zero_mul] at hn
    exact ht0 hn.symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
    rcases hc with ⟨⟨⟨ht0, hu0⟩, hgne⟩, hall⟩
    have ht : inst.t = 0 := Rat.num_eq_zero.mp ht0
    have hu : inst.u₀ ≠ 0 := fun h ↦ hu0 (Rat.num_eq_zero.mpr h)
    have hgnz : inst.g ≠ 0 := fun h ↦ hgne (polyToList_eq_nil_iff.mpr h)
    have hgpos : ∀ k : ℕ, 1 ≤ k → inst.g.eval (k : ℤ) ≠ 0 := by
      intro k hk hev
      have hle := natAbs_le_polyListCauchyBound_of_eval_eq_zero hgnz hev
      have hlt : k - 1 < polyListCauchyBound (polyToList inst.g) := by
        simp only [Int.natAbs_natCast] at hle; omega
      have hchk := hall (k - 1) (List.mem_range.mpr hlt)
      rw [polyListEval_polyToList, show (k - 1 + 1 : ℕ) = k by omega] at hchk
      exact hchk hev
    rintro ⟨n, hn⟩
    rw [inst.seq_eq_mul_prod, ht] at hn
    have hprod_ne : ∏ k ∈ Finset.Icc 1 n,
        (((inst.g.eval (k : ℤ) : ℤ) : ℚ) / ((inst.f.eval (k : ℤ) : ℤ) : ℚ)) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      exact div_ne_zero (by exact_mod_cast hgpos k hk1) (by exact_mod_cast hv.eval_ne_zero k)
    exact mul_ne_zero hu hprod_ne hn
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨htne, hn0⟩, hroot⟩, hlt⟩
    rw [polyListEval_polyToList] at hroot
    have ht : inst.t ≠ 0 := fun h ↦ htne (Rat.num_eq_zero.mpr h)
    rintro ⟨n, hn⟩
    by_cases h : n < c.unpair.2
    · have hfalse := hlt n (List.mem_range.mpr h)
      have htrue := (seqEqTarget_eq_true_iff hv n).mpr hn
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · have hge : c.unpair.2 ≤ n := by omega
      rw [inst.seq_eq_mul_prod] at hn
      have hmem : c.unpair.2 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hn0, hge⟩
      have hzero : ∏ k ∈ Finset.Icc 1 n,
          (((inst.g.eval (k : ℤ) : ℤ) : ℚ) / ((inst.f.eval (k : ℤ) : ℤ) : ℚ)) = 0 :=
        Finset.prod_eq_zero hmem (by simp [hroot])
      rw [hzero, mul_zero] at hn
      exact ht hn.symm
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨_, hPpos⟩, hlt0⟩, hprev⟩
    set N₀ := c.unpair.2
    have hstep : ∀ n : ℕ, N₀ ≤ n →
        |((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| <
          |((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| := by
      intro n hn
      have hp := eval_pos_of_shifted_pos hPpos hn
      rw [listToPoly_polyListSub, listToPoly_polyListMul, listToPoly_polyListMul,
        listToPoly_polyListShift, listToPoly_polyListShift,
        listToPoly_polyToList, listToPoly_polyToList] at hp
      simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C, Nat.cast_one] at hp
      have hsq : (inst.g.eval ((n + 1 : ℕ) : ℤ)) ^ 2 < (inst.f.eval ((n + 1 : ℕ) : ℤ)) ^ 2 := by
        push_cast; nlinarith
      have hq : ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 <
          ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 := by exact_mod_cast hsq
      exact sq_lt_sq.mp hq
    have hu_lt : |inst.seq N₀| < |inst.t| := (abs_rat_lt_iff_natAbs hv N₀).mpr hlt0
    have hmono : ∀ k : ℕ, |inst.seq (N₀ + k)| ≤ |inst.seq N₀| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, inst.seq_succ, abs_mul, abs_div]
        have hs := hstep (N₀ + k) (by omega)
        have hfpos : (0 : ℚ) < |((inst.f.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| :=
          abs_pos.mpr (by exact_mod_cast hv.eval_ne_zero ((N₀ + k) + 1))
        have hrat : |((inst.g.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
            |((inst.f.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| ≤ 1 :=
          (div_le_one hfpos).mpr hs.le
        calc _ ≤ 1 * |inst.seq (N₀ + k)| := mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
          _ = |inst.seq (N₀ + k)| := one_mul _
          _ ≤ |inst.seq N₀| := ih
    rintro ⟨n, hn⟩
    by_cases h : n < N₀
    · have hfalse := hprev n (List.mem_range.mpr h)
      have htrue := (seqEqTarget_eq_true_iff hv n).mpr hn
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · have hle := hmono (n - N₀)
      rw [show N₀ + (n - N₀) = n by omega, hn] at hle
      linarith
  · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at hc
    rcases hc with ⟨⟨⟨_, hPpos⟩, hgt0⟩, hprev⟩
    set N₀ := c.unpair.2
    have hstep : ∀ n : ℕ, N₀ ≤ n →
        |((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| <
          |((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| := by
      intro n hn
      have hp := eval_pos_of_shifted_pos hPpos hn
      rw [listToPoly_polyListSub, listToPoly_polyListMul, listToPoly_polyListMul,
        listToPoly_polyListShift, listToPoly_polyListShift,
        listToPoly_polyToList, listToPoly_polyToList] at hp
      simp only [eval_sub, eval_mul, eval_comp, eval_add, eval_X, eval_C, Nat.cast_one] at hp
      have hsq : (inst.f.eval ((n + 1 : ℕ) : ℤ)) ^ 2 < (inst.g.eval ((n + 1 : ℕ) : ℤ)) ^ 2 := by
        push_cast; nlinarith
      have hq : ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 <
          ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ^ 2 := by exact_mod_cast hsq
      exact sq_lt_sq.mp hq
    have hu_gt : |inst.t| < |inst.seq N₀| := (abs_rat_gt_iff_natAbs hv N₀).mpr hgt0
    have hmono : ∀ k : ℕ, |inst.seq N₀| ≤ |inst.seq (N₀ + k)| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N₀ + (k + 1) = (N₀ + k) + 1 by omega, inst.seq_succ, abs_mul, abs_div]
        have hs := hstep (N₀ + k) (by omega)
        have hfpos : (0 : ℚ) < |((inst.f.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| :=
          abs_pos.mpr (by exact_mod_cast hv.eval_ne_zero ((N₀ + k) + 1))
        have hrat : 1 ≤ |((inst.g.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
            |((inst.f.eval (((N₀ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| :=
          (one_le_div hfpos).mpr hs.le
        calc |inst.seq N₀|
            ≤ |inst.seq (N₀ + k)| := ih
          _ = 1 * |inst.seq (N₀ + k)| := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
    rintro ⟨n, hn⟩
    by_cases h : n < N₀
    · have hfalse := hprev n (List.mem_range.mpr h)
      have htrue := (seqEqTarget_eq_true_iff hv n).mpr hn
      rw [hfalse] at htrue
      exact Bool.false_ne_true htrue
    · have hle := hmono (n - N₀)
      rw [show N₀ + (n - N₀) = n by omega, hn] at hle
      linarith

private lemma comp_X_add_one_leadingCoeff (p : ℤ[X]) :
    (p.comp (X + 1)).leadingCoeff = p.leadingCoeff ∧
      (p.comp (X + 1)).natDegree = p.natDegree := by
  have hm : (X + (1 : ℤ[X])).Monic := Polynomial.monic_X_add_C 1
  have hd : (X + (1 : ℤ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
  refine ⟨?_, ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [hd]; exact Nat.one_ne_zero), hm.leadingCoeff,
      one_pow, mul_one]
  · rw [Polynomial.natDegree_comp, hd, mul_one]

private lemma leadingCoeff_sq_sub_sq_pos {a b : ℤ[X]} (ha : a ≠ 0)
    (h : b.natDegree < a.natDegree ∨
      (b.natDegree = a.natDegree ∧ b.leadingCoeff.natAbs < a.leadingCoeff.natAbs)) :
    0 < (a * a - b * b).leadingCoeff := by
  have ha2_deg : (a * a).natDegree = 2 * a.natDegree := by
    rw [Polynomial.natDegree_mul ha ha, two_mul]
  have ha2_lc : (a * a).leadingCoeff = a.leadingCoeff ^ 2 := by
    rw [Polynomial.leadingCoeff_mul, sq]
  have ha2_pos : 0 < a.leadingCoeff ^ 2 :=
    sq_pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr ha)
  rcases eq_or_ne b 0 with rfl | hb
  · simpa [ha2_lc] using ha2_pos
  · have hb2_deg : (b * b).natDegree = 2 * b.natDegree := by
      rw [Polynomial.natDegree_mul hb hb, two_mul]
    have hb2_lc : (b * b).leadingCoeff = b.leadingCoeff ^ 2 := by
      rw [Polynomial.leadingCoeff_mul, sq]
    rcases h with hlt | ⟨heq, hlc⟩
    · rw [Polynomial.leadingCoeff_sub_of_degree_lt (Polynomial.degree_lt_degree (by omega)),
        ha2_lc]
      exact ha2_pos
    · have hlt_sq : b.leadingCoeff ^ 2 < a.leadingCoeff ^ 2 := by
        have : (b.leadingCoeff.natAbs : ℤ) ^ 2 < (a.leadingCoeff.natAbs : ℤ) ^ 2 := by
          exact_mod_cast Nat.pow_lt_pow_left hlc (by norm_num : 2 ≠ 0)
        simpa [Int.natAbs_sq] using this
      have hdeg_eq : (a * a).natDegree = (b * b).natDegree := by omega
      have hcoeff : (a * a - b * b).coeff (2 * a.natDegree) =
          a.leadingCoeff ^ 2 - b.leadingCoeff ^ 2 := by
        rw [Polynomial.coeff_sub, ← ha2_deg, ← Polynomial.leadingCoeff, ha2_lc, hdeg_eq,
          ← Polynomial.leadingCoeff, hb2_lc]
      have hne : (a * a - b * b).coeff (2 * a.natDegree) ≠ 0 := by rw [hcoeff]; omega
      have hdeg_sub : (a * a - b * b).natDegree = 2 * a.natDegree := by
        apply le_antisymm
        · exact (Polynomial.natDegree_sub_le _ _).trans (by omega)
        · exact Polynomial.le_natDegree_of_ne_zero hne
      rw [Polynomial.leadingCoeff, hdeg_sub, hcoeff]
      omega

private lemma exists_ratio_lt_of_deg_or_lc {f g : ℤ[X]} (hf : f ≠ 0)
    (h : g.natDegree < f.natDegree ∨
      (g.natDegree = f.natDegree ∧ g.leadingCoeff.natAbs < f.leadingCoeff.natAbs)) :
    ∃ (r : ℚ) (N₁ : ℕ), 0 < r ∧ r < 1 ∧ ∀ n : ℕ, N₁ ≤ n →
      |((g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| ≤
        r * |((f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)| := by
  obtain ⟨p, q, hp0, hpq, hP_pos⟩ : ∃ (p q : ℕ), 0 < p ∧ p < q ∧
      0 < (C (p : ℤ) * (f.comp (X + 1)) * (C (p : ℤ) * (f.comp (X + 1))) -
        C (q : ℤ) * (g.comp (X + 1)) * (C (q : ℤ) * (g.comp (X + 1)))).leadingCoeff := by
    have hf1_ne : f.comp (X + 1) ≠ 0 := by
      intro h0
      have := (comp_X_add_one_leadingCoeff f).1
      rw [h0, Polynomial.leadingCoeff_zero] at this
      exact Polynomial.leadingCoeff_ne_zero.mpr hf this.symm
    rcases h with hlt | ⟨heq, hlc⟩
    · refine ⟨1, 2, by omega, by omega, ?_⟩
      refine leadingCoeff_sq_sub_sq_pos (by simp [hf1_ne]) (Or.inl ?_)
      have h1 : (C ((1 : ℕ) : ℤ) * (f.comp (X + 1))).natDegree = f.natDegree := by
        simp [(comp_X_add_one_leadingCoeff f).2]
      have h2 : (C ((2 : ℕ) : ℤ) * (g.comp (X + 1))).natDegree ≤ g.natDegree := by
        calc (C ((2 : ℕ) : ℤ) * (g.comp (X + 1))).natDegree
            ≤ (C ((2 : ℕ) : ℤ)).natDegree + (g.comp (X + 1)).natDegree :=
              Polynomial.natDegree_mul_le
          _ = g.natDegree := by simp [(comp_X_add_one_leadingCoeff g).2]
      omega
    · set a := f.leadingCoeff.natAbs
      set b := g.leadingCoeff.natAbs
      have ha_pos : 0 < a := Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf)
      refine ⟨a + b, 2 * a, by omega, by omega, ?_⟩
      have hcp : ((a + b : ℕ) : ℤ) ≠ 0 := by omega
      have hcq : ((2 * a : ℕ) : ℤ) ≠ 0 := by omega
      have hpa_ne : C ((a + b : ℕ) : ℤ) * (f.comp (X + 1)) ≠ 0 :=
        mul_ne_zero (Polynomial.C_ne_zero.mpr hcp) hf1_ne
      refine leadingCoeff_sq_sub_sq_pos hpa_ne ?_
      by_cases hg : g = 0
      · have hg0 : g.comp (X + 1) = 0 := by simp [hg]
        rw [hg0, mul_zero]
        by_cases hfd : f.natDegree = 0
        · right
          have h1 : (C ((a + b : ℕ) : ℤ) * (f.comp (X + 1))).natDegree = 0 := by
            rw [Polynomial.natDegree_C_mul hcp, (comp_X_add_one_leadingCoeff f).2, hfd]
          rw [h1, Polynomial.natDegree_zero, Polynomial.leadingCoeff_zero, Int.natAbs_zero]
          exact ⟨rfl, Int.natAbs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hpa_ne)⟩
        · left
          have h1 : (C ((a + b : ℕ) : ℤ) * (f.comp (X + 1))).natDegree = f.natDegree := by
            rw [Polynomial.natDegree_C_mul hcp, (comp_X_add_one_leadingCoeff f).2]
          rw [Polynomial.natDegree_zero]
          omega
      · right
        have hd1 : (C ((a + b : ℕ) : ℤ) * (f.comp (X + 1))).natDegree = f.natDegree := by
          rw [Polynomial.natDegree_C_mul hcp, (comp_X_add_one_leadingCoeff f).2]
        have hd2 : (C ((2 * a : ℕ) : ℤ) * (g.comp (X + 1))).natDegree = g.natDegree := by
          rw [Polynomial.natDegree_C_mul hcq, (comp_X_add_one_leadingCoeff g).2]
        refine ⟨by omega, ?_⟩
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
          Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_C,
          (comp_X_add_one_leadingCoeff f).1, (comp_X_add_one_leadingCoeff g).1,
          Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
        change 2 * a * b < (a + b) * a
        nlinarith
  obtain ⟨N₁, hN₁⟩ := exists_shift_allNonnegPosConst hP_pos
  have hq0 : 0 < q := by omega
  refine ⟨(p : ℚ) / (q : ℚ), N₁, div_pos (by exact_mod_cast hp0) (by exact_mod_cast hq0),
    (div_lt_one (by exact_mod_cast hq0)).mpr (by exact_mod_cast hpq), fun n hn ↦ ?_⟩
  have hev := eval_pos_of_shifted_pos hN₁ hn
  rw [listToPoly_polyToList] at hev
  simp only [eval_sub, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one] at hev
  have hsq : ((q : ℚ) * ((g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)) ^ 2 <
      ((p : ℚ) * ((f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ)) ^ 2 := by
    have : ((q : ℤ) * g.eval ((n + 1 : ℕ) : ℤ)) ^ 2 <
        ((p : ℤ) * f.eval ((n + 1 : ℕ) : ℤ)) ^ 2 := by
      push_cast; nlinarith
    exact_mod_cast this
  have habs := sq_lt_sq.mp hsq
  rw [abs_mul, abs_mul, abs_of_pos (by exact_mod_cast hq0 : (0 : ℚ) < q),
    abs_of_pos (by exact_mod_cast hp0 : (0 : ℚ) < p)] at habs
  have hqpos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq0
  rw [div_mul_eq_mul_div, le_div_iff₀' hqpos]
  linarith

/-- Completeness of `nonStdCert`: every valid input that fails `IsQuasiStandard` and does not hit
its target admits a certificate `c` with `nonStdCert inst c = true`. -/
theorem nonStdCert_complete (inst : HypergeometricInput) (hv : inst.IsValid)
    (hno : ¬ inst.HasTarget) (hns : ¬ inst.IsQuasiStandard) :
    ∃ c : ℕ, nonStdCert inst c = true := by
  have hno_lt : ∀ N : ℕ, (List.range N).all (fun n ↦ !(seqEqTarget inst n)) = true := by
    intro N
    rw [List.all_eq_true]
    intro n _
    rw [Bool.not_eq_true']
    by_contra h
    have htrue : seqEqTarget inst n = true := Bool.eq_true_of_not_eq_false h
    exact hno ((inst.hasTarget_iff).mpr ⟨n, (seqEqTarget_eq_true_iff hv n).mp htrue⟩)
  by_cases hu0 : inst.u₀ = 0
  · refine ⟨Nat.pair 0 0, ?_⟩
    have ht0 : inst.t ≠ 0 := fun h ↦ hno ((inst.hasTarget_iff).mpr ⟨0, by simp [hu0, h]⟩)
    simp [nonStdCert, Nat.unpair_pair, hu0, ht0]
  by_cases ht0 : inst.t = 0
  · refine ⟨Nat.pair 1 0, ?_⟩
    have hgnz : inst.g ≠ 0 := by
      intro hg0
      exact hno ((inst.hasTarget_iff).mpr ⟨1, by simp [hg0, ht0]⟩)
    have hgpos : ∀ k : ℕ, 1 ≤ k → inst.g.eval (k : ℤ) ≠ 0 := by
      intro k hk hev
      apply hno
      rw [inst.hasTarget_iff]
      refine ⟨k, ?_⟩
      rw [inst.seq_eq_mul_prod, ht0]
      have hmem : k ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hk, le_rfl⟩
      rw [Finset.prod_eq_zero hmem (by simp [hev]), mul_zero]
    simp only [nonStdCert, Nat.unpair_pair, Nat.one_ne_zero, ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨Rat.num_eq_zero.mpr ht0, fun h ↦ hu0 (Rat.num_eq_zero.mp h)⟩,
      fun hempty ↦ hgnz (polyToList_eq_nil_iff.mp hempty)⟩, fun k _ ↦ ?_⟩
    rw [polyListEval_polyToList]
    exact hgpos (k + 1) (Nat.succ_pos k)
  by_cases hgroot : ∃ n : ℕ, 0 < n ∧ inst.g.eval (n : ℤ) = 0
  · rcases hgroot with ⟨n₀, hn0, hev⟩
    refine ⟨Nat.pair 2 n₀, ?_⟩
    simp only [nonStdCert, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨fun h ↦ ht0 (Rat.num_eq_zero.mp h), hn0⟩,
      by rw [polyListEval_polyToList]; exact hev⟩, hno_lt n₀⟩
  push Not at hgroot
  have hf_ne : inst.f ≠ 0 := fun h ↦ hv.eval_ne_zero 0 (by simp [h])
  have hg_ne : inst.g ≠ 0 := fun h ↦ hgroot 1 Nat.one_pos (by simp [h])
  have hneq : inst.f.natDegree ≠ inst.g.natDegree ∨
      inst.f.leadingCoeff.natAbs ≠ inst.g.leadingCoeff.natAbs := by
    by_contra h
    push Not at h
    exact hns ((inst.isQuasiStandard_iff).mpr ⟨hu0, ht0, hgroot, h.1, h.2⟩)
  have hcases :
      (inst.g.natDegree < inst.f.natDegree ∨
        (inst.g.natDegree = inst.f.natDegree ∧
          inst.g.leadingCoeff.natAbs < inst.f.leadingCoeff.natAbs)) ∨
      (inst.f.natDegree < inst.g.natDegree ∨
        (inst.f.natDegree = inst.g.natDegree ∧
          inst.f.leadingCoeff.natAbs < inst.g.leadingCoeff.natAbs)) := by
    rcases hneq with hd | hlc
    · rcases lt_or_gt_of_ne hd with hlt | hgt
      · right; left; exact hlt
      · left; left; exact hgt
    · by_cases hd : inst.f.natDegree = inst.g.natDegree
      · rcases lt_or_gt_of_ne hlc with hlt | hgt
        · right; right; exact ⟨hd, hlt⟩
        · left; right; exact ⟨hd.symm, hgt⟩
      · rcases lt_or_gt_of_ne hd with hlt | hgt
        · right; left; exact hlt
        · left; left; exact hgt
  rcases hcases with hshrink | hgrow
  · have hP_pos : 0 < ((inst.f.comp (X + 1)) * (inst.f.comp (X + 1)) -
        (inst.g.comp (X + 1)) * (inst.g.comp (X + 1))).leadingCoeff := by
      have hf1_ne : inst.f.comp (X + 1) ≠ 0 := by
        intro h0
        have := (comp_X_add_one_leadingCoeff inst.f).1
        rw [h0, Polynomial.leadingCoeff_zero] at this
        exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne this.symm
      refine leadingCoeff_sq_sub_sq_pos hf1_ne ?_
      rw [(comp_X_add_one_leadingCoeff inst.f).2, (comp_X_add_one_leadingCoeff inst.g).2,
        (comp_X_add_one_leadingCoeff inst.f).1, (comp_X_add_one_leadingCoeff inst.g).1]
      exact hshrink
    obtain ⟨M₀, hM₀⟩ := exists_shift_allNonnegPosConst hP_pos
    obtain ⟨r, N₁, hr0, hr1, hrat⟩ := exists_ratio_lt_of_deg_or_lc hf_ne hshrink
    let N₂ := max M₀ N₁
    have hpow : ∀ k : ℕ, |inst.seq (N₂ + k)| ≤ r ^ k * |inst.seq N₂| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N₂ + (k + 1) = (N₂ + k) + 1 by omega, inst.seq_succ, abs_mul, abs_div]
        have hstep := hrat (N₂ + k) (by omega)
        have hfpos : (0 : ℚ) < |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| :=
          abs_pos.mpr (by exact_mod_cast hv.eval_ne_zero ((N₂ + k) + 1))
        have hdiv : |((inst.g.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
            |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| ≤ r :=
          (div_le_iff₀ hfpos).mpr hstep
        calc _ ≤ r * |inst.seq (N₂ + k)| := mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)
          _ ≤ r * (r ^ k * |inst.seq N₂|) := mul_le_mul_of_nonneg_left ih hr0.le
          _ = r ^ (k + 1) * |inst.seq N₂| := by rw [pow_succ']; ring
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r ^ k * |inst.seq N₂| < |inst.t| := by
      have htpos : (0 : ℚ) < |inst.t| := abs_pos.mpr ht0
      by_cases huN : |inst.seq N₂| = 0
      · exact ⟨0, by simp [huN, htpos]⟩
      · have huNpos : (0 : ℚ) < |inst.seq N₂| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm huN)
        obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos htpos huNpos) hr1
        exact ⟨k, (lt_div_iff₀ huNpos).mp hk⟩
    set N₀ := N₂ + k
    set f1 := polyListShift (polyToList inst.f) 1
    set g1 := polyListShift (polyToList inst.g) 1
    set P_list := polyListSub (polyListMul f1 f1) (polyListMul g1 g1)
    have hP_eq : listToPoly P_list =
        (inst.f.comp (X + 1)) * (inst.f.comp (X + 1)) -
          (inst.g.comp (X + 1)) * (inst.g.comp (X + 1)) := by
      simp only [P_list, f1, g1, listToPoly_polyListSub, listToPoly_polyListMul,
        listToPoly_polyListShift, listToPoly_polyToList, Nat.cast_one]
      rfl
    have hP_pos_list : polyListAllNonnegPosConst (polyListShift P_list N₀) = true := by
      have hM₀' : polyListAllNonnegPosConst (polyListShift P_list M₀) = true :=
        polyListAllNonnegPosConst_congr
          (by rw [listToPoly_polyListShift, listToPoly_polyListShift, listToPoly_polyToList, hP_eq])
          hM₀
      exact polyListAllNonnegPosConst_shift_mono hM₀' (by omega)
    have hlt_nat : (seqNum inst N₀).natAbs * inst.t.den <
        inst.t.num.natAbs * (seqDen inst N₀).natAbs :=
      (abs_rat_lt_iff_natAbs hv N₀).mp ((hpow k).trans_lt hk)
    refine ⟨Nat.pair 3 N₀, ?_⟩
    simp only [nonStdCert, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      (by decide : (3 : ℕ) ≠ 2), ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨fun h ↦ ht0 (Rat.num_eq_zero.mp h), hP_pos_list⟩, hlt_nat⟩, hno_lt N₀⟩
  · have hP_pos : 0 < ((inst.g.comp (X + 1)) * (inst.g.comp (X + 1)) -
        (inst.f.comp (X + 1)) * (inst.f.comp (X + 1))).leadingCoeff := by
      have hg1_ne : inst.g.comp (X + 1) ≠ 0 := by
        intro h0
        have := (comp_X_add_one_leadingCoeff inst.g).1
        rw [h0, Polynomial.leadingCoeff_zero] at this
        exact Polynomial.leadingCoeff_ne_zero.mpr hg_ne this.symm
      refine leadingCoeff_sq_sub_sq_pos hg1_ne ?_
      rw [(comp_X_add_one_leadingCoeff inst.f).2, (comp_X_add_one_leadingCoeff inst.g).2,
        (comp_X_add_one_leadingCoeff inst.f).1, (comp_X_add_one_leadingCoeff inst.g).1]
      exact hgrow
    obtain ⟨M₀, hM₀⟩ := exists_shift_allNonnegPosConst hP_pos
    obtain ⟨r, N₁, hr0, hr1, hrat⟩ := exists_ratio_lt_of_deg_or_lc hg_ne hgrow
    let N₂ := max M₀ N₁
    have hseq_ne : inst.seq N₂ ≠ 0 := by
      rw [inst.seq_eq_mul_prod]
      refine mul_ne_zero hu0 (Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_)
      have hk1 : 0 < k := (Finset.mem_Icc.mp hk).1
      exact div_ne_zero (by exact_mod_cast hgroot k hk1) (by exact_mod_cast hv.eval_ne_zero k)
    have hpow : ∀ k : ℕ, |inst.seq N₂| ≤ r ^ k * |inst.seq (N₂ + k)| := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show N₂ + (k + 1) = (N₂ + k) + 1 by omega, inst.seq_succ, abs_mul, abs_div]
        have hstep := hrat (N₂ + k) (by omega)
        have hfpos : (0 : ℚ) < |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| :=
          abs_pos.mpr (by exact_mod_cast hv.eval_ne_zero ((N₂ + k) + 1))
        have hmul : |inst.seq (N₂ + k)| ≤
            r * (|((inst.g.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
              |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| * |inst.seq (N₂ + k)|) := by
          have h1 : 1 ≤ r * (|((inst.g.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
              |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)|) := by
            rw [mul_div_assoc', one_le_div hfpos]
            exact hstep
          calc |inst.seq (N₂ + k)| = 1 * |inst.seq (N₂ + k)| := (one_mul _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = _ := by ring
        calc |inst.seq N₂| ≤ r ^ k * |inst.seq (N₂ + k)| := ih
          _ ≤ r ^ k * (r * (|((inst.g.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
              |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| * |inst.seq (N₂ + k)|)) :=
              mul_le_mul_of_nonneg_left hmul (pow_nonneg hr0.le k)
          _ = r ^ (k + 1) * (|((inst.g.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| /
              |((inst.f.eval (((N₂ + k) + 1 : ℕ) : ℤ) : ℤ) : ℚ)| * |inst.seq (N₂ + k)|) := by
              rw [pow_succ']; ring
    obtain ⟨k, hk⟩ : ∃ k : ℕ, |inst.t| < |inst.seq (N₂ + k)| := by
      have huNpos : (0 : ℚ) < |inst.seq N₂| := abs_pos.mpr hseq_ne
      have htpos : (0 : ℚ) < |inst.t| := abs_pos.mpr ht0
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos huNpos htpos) hr1
      refine ⟨k, ?_⟩
      have hpk := hpow k
      have hrk_pos : (0 : ℚ) < r ^ k := pow_pos hr0 k
      have h1 : r ^ k * |inst.t| < |inst.seq N₂| := (lt_div_iff₀ htpos).mp hk
      exact lt_of_mul_lt_mul_left (h1.trans_le hpk) hrk_pos.le
    set N₀ := N₂ + k
    set f1 := polyListShift (polyToList inst.f) 1
    set g1 := polyListShift (polyToList inst.g) 1
    set P_list := polyListSub (polyListMul g1 g1) (polyListMul f1 f1)
    have hP_eq : listToPoly P_list =
        (inst.g.comp (X + 1)) * (inst.g.comp (X + 1)) -
          (inst.f.comp (X + 1)) * (inst.f.comp (X + 1)) := by
      simp only [P_list, f1, g1, listToPoly_polyListSub, listToPoly_polyListMul,
        listToPoly_polyListShift, listToPoly_polyToList, Nat.cast_one]
      rfl
    have hP_pos_list : polyListAllNonnegPosConst (polyListShift P_list N₀) = true := by
      have hM₀' : polyListAllNonnegPosConst (polyListShift P_list M₀) = true :=
        polyListAllNonnegPosConst_congr
          (by rw [listToPoly_polyListShift, listToPoly_polyListShift, listToPoly_polyToList, hP_eq])
          hM₀
      exact polyListAllNonnegPosConst_shift_mono hM₀' (by omega)
    have hgt_nat : inst.t.num.natAbs * (seqDen inst N₀).natAbs <
        (seqNum inst N₀).natAbs * inst.t.den :=
      (abs_rat_gt_iff_natAbs hv N₀).mp hk
    refine ⟨Nat.pair 4 N₀, ?_⟩
    simp only [nonStdCert, Nat.unpair_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
      (by decide : (4 : ℕ) ≠ 2), (by decide : (4 : ℕ) ≠ 3), ↓reduceIte, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨fun h ↦ ht0 (Rat.num_eq_zero.mp h), hP_pos_list⟩, hgt_nat⟩, hno_lt N₀⟩

end Papers.arxiv_2303_09204
