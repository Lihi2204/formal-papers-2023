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

public import Papers.arxiv_2303_09204.Defs
public import Papers.arxiv_2303_09204.Computability
public import Papers.arxiv_2303_09204.StandardForm
public import Papers.arxiv_2303_09204.KroneckerCert
public import Papers.arxiv_2303_09204.QuadResMertens
public import Papers.arxiv_2303_09204.LargePrimeDivisors
public import Papers.arxiv_2303_09204.QuadraticRoots
public import Papers.arxiv_2303_09204.QuadraticValuation

import Mathlib.Computability.Primrec.List
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decidability for Monic Quadratic-Split Hypergeometric Sequences (Theorem 13)

This module completes the decidability proof of Section 5 and Appendix B of
Kenison–Nosan–Shirmohammadi–Worrell (`arXiv:2303.09204`):

- **Balanced rational-function refutation certificate** (`balancedRatFunCert`): a `Primrec₂`
  sound and complete refutation verifier for balanced instances via telescoping integer
  polynomials `P, Q ∈ ℤ[X]` with `u_n = u_0 * P(n) / Q(n)`.
- **Unbalanced quadratic refutation certificate** (`unbalancedQuadCert`): a `Primrec₂` sound and
  complete refutation verifier combining integral root factorizations in `ℤ[θ]`, Kronecker
  non-vanishing certificates (`kroneckerL1Cert`), effective Theorem 5
  (`theo_bigprimespolyT_effective` via `bigPrimesBoundNat`), and `unbalanced_valuation_ne_zero`.
- **Theorem 13 (`theo_decide_quad`, `main.tex:767-773`)**: genuine partial-recursive decidability
  (`IsDecidableOn`) of the Membership Problem for valid recurrences where `f, g ∈ ℤ[X]` are monic
  and split over a quadratic extension `K / ℚ`.

## Main results

* `balancedRatFunCert`, `primrec₂_balancedRatFunCert`, `balancedRatFunCert_sound`,
  `balancedRatFunCert_complete`
* `unbalancedQuadCert`, `primrec₂_unbalancedQuadCert`, `unbalancedQuadCert_sound`,
  `unbalancedQuadCert_complete`
* `theo_decide_quad`: Theorem 13 (`main.tex:767-773`).
-/

public section

namespace Papers.arxiv_2303_09204

open Polynomial QuadraticAlgebra

/-! ### Part 1: Primitive Recursive Polynomial Equality & Balanced Certificate -/

private def quadPolyListEq (l₁ l₂ : List ℤ) : Bool :=
  (List.range (max l₁.length l₂.length)).all
    (fun i ↦ decide (polyListCoeff l₁ i = polyListCoeff l₂ i))

private lemma quadPolyListEq_eq_true_iff (l₁ l₂ : List ℤ) :
    quadPolyListEq l₁ l₂ = true ↔ listToPoly l₁ = listToPoly l₂ := by
  unfold quadPolyListEq
  rw [List.all_eq_true]
  constructor
  · intro hall
    ext k
    by_cases hk : k < max l₁.length l₂.length
    · rw [← polyListCoeff_eq, ← polyListCoeff_eq]
      exact of_decide_eq_true (hall k (List.mem_range.mpr hk))
    · rw [listToPoly_coeff, listToPoly_coeff, List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : l₁.length ≤ k),
        List.getElem?_eq_none (by omega : l₂.length ≤ k)]
  · intro heq k _
    apply decide_eq_true
    rw [polyListCoeff_eq, polyListCoeff_eq, heq]

private lemma primrec₂_quadPolyListEq : Primrec₂ quadPolyListEq := by
  change Primrec (fun p : List ℤ × List ℤ ↦ quadPolyListEq p.1 p.2)
  have hiff : ∀ p : List ℤ × List ℤ,
      (∀ i ∈ List.range (max p.1.length p.2.length),
        polyListCoeff p.1 i = polyListCoeff p.2 i) ↔
      quadPolyListEq p.1 p.2 = true := by
    intro p; unfold quadPolyListEq; rw [List.all_eq_true]; simp
  have hR : PrimrecRel (fun (i : ℕ) (p : List ℤ × List ℤ) ↦
      polyListCoeff p.1 i = polyListCoeff p.2 i) :=
    Primrec.eq.comp
      (primrec₂_polyListCoeff.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
      (primrec₂_polyListCoeff.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
  have hmax : Primrec (fun p : List ℤ × List ℤ ↦ max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hpred : PrimrecPred (fun p : List ℤ × List ℤ ↦ quadPolyListEq p.1 p.2 = true) :=
    ((PrimrecRel.forall_mem_list hR).comp (Primrec.list_range.comp hmax) Primrec.id).of_eq hiff
  exact (PrimrecPred.decide hpred).of_eq fun p ↦ by simp

/-- Check a decoded triple `(P, Q, R) : List ℤ × List ℤ × List ℤ` witnessing a telescoping rational
function `u_n = u₀ * P(n) / Q(n)` that avoids `t` for all `n ∈ ℕ`, where `R` is the canonical
coefficient list of `u₀.num * t.den * P - t.num * u₀.den * Q`. -/
noncomputable def balancedRatFunCheck (inst : HypergeometricInput)
    (pqr : List ℤ × List ℤ × List ℤ) : Bool :=
  let P := pqr.1
  let Q := pqr.2.1
  let R := pqr.2.2
  let f1 := polyListShift (polyToList inst.f) 1
  let g1 := polyListShift (polyToList inst.g) 1
  let P1 := polyListShift P 1
  let Q1 := polyListShift Q 1
  let lhs := polyListMul (polyListMul f1 P1) Q
  let rhs := polyListMul (polyListMul g1 Q1) P
  let Rexp := polyListSub (polyListMul [inst.u₀.num * (inst.t.den : ℤ)] P)
    (polyListMul [inst.t.num * (inst.u₀.den : ℤ)] Q)
  decide (Q.reverse.head? ≠ some (0 : ℤ)) &&
    !(quadPolyListEq Q []) &&
    (List.range (polyListCauchyBound Q + 1)).all (fun n ↦ decide (polyListEval Q (n : ℤ) ≠ 0)) &&
    decide (polyListEval P 0 = polyListEval Q 0) &&
    quadPolyListEq lhs rhs &&
    decide (R.reverse.head? ≠ some (0 : ℤ)) &&
    quadPolyListEq R Rexp &&
    !(quadPolyListEq R []) &&
    (List.range (polyListCauchyBound R + 1)).all (fun n ↦ !(seqEqTarget inst n))

/-- `Primrec₂` refutation certificate for balanced hypergeometric sequences. -/
noncomputable def balancedRatFunCert (inst : HypergeometricInput) (c : ℕ) : Bool :=
  match Encodable.decode (α := List ℤ × List ℤ × List ℤ) c with
  | none => false
  | some pqr => balancedRatFunCheck inst pqr

private lemma primrec₂_balancedRatFunCheck : Primrec₂ balancedRatFunCheck := by
  change Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
    balancedRatFunCheck p.1 p.2)
  have hfL : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      polyToList p.1.f) :=
    primrec_input_fList.comp Primrec.fst
  have hgL : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      polyToList p.1.g) :=
    primrec_input_gList.comp Primrec.fst
  have hP : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hQ : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦ p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hR : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦ p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hf1 := primrec₂_polyListShift.comp hfL (Primrec.const 1)
  have hg1 := primrec₂_polyListShift.comp hgL (Primrec.const 1)
  have hP1 := primrec₂_polyListShift.comp hP (Primrec.const 1)
  have hQ1 := primrec₂_polyListShift.comp hQ (Primrec.const 1)
  have hlhs := primrec₂_polyListMul.comp (primrec₂_polyListMul.comp hf1 hP1) hQ
  have hrhs := primrec₂_polyListMul.comp (primrec₂_polyListMul.comp hg1 hQ1) hP
  have hu0n : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦ p.1.u₀.num) :=
    primrec_input_u0Num.comp Primrec.fst
  have hu0d : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      (p.1.u₀.den : ℤ)) :=
    primrec_int_ofNat.comp (primrec_input_u0Den.comp Primrec.fst)
  have htn : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦ p.1.t.num) :=
    primrec_input_tNum.comp Primrec.fst
  have htd : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      (p.1.t.den : ℤ)) :=
    primrec_int_ofNat.comp (primrec_input_tDen.comp Primrec.fst)
  have hc1 := Primrec.list_cons.comp (primrec₂_int_mul.comp hu0n htd) (Primrec.const ([] : List ℤ))
  have hc2 := Primrec.list_cons.comp (primrec₂_int_mul.comp htn hu0d) (Primrec.const ([] : List ℤ))
  have hRexp := primrec₂_polyListSub.comp (primrec₂_polyListMul.comp hc1 hP)
    (primrec₂_polyListMul.comp hc2 hQ)
  have hQcan := PrimrecPred.decide
    ((Primrec.eq.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp hQ))
      (Primrec.const (some (0 : ℤ)))).not)
  have hnotQ0 : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      !(quadPolyListEq p.2.2.1 [])) :=
    Primrec.not.comp (primrec₂_quadPolyListEq.comp hQ (Primrec.const ([] : List ℤ)))
  have hQnz : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      (List.range (polyListCauchyBound p.2.2.1 + 1)).all
        (fun n ↦ decide (polyListEval p.2.2.1 (n : ℤ) ≠ 0))) := by
    have hRel : PrimrecRel (fun (n : ℕ) (p : HypergeometricInput × (List ℤ × List ℤ × List ℤ)) ↦
        polyListEval p.2.2.1 (n : ℤ) ≠ 0) :=
      (Primrec.eq.comp
        (primrec₂_polyListEval.comp (hQ.comp Primrec.snd) (primrec_int_ofNat.comp Primrec.fst))
        (Primrec.const (0 : ℤ))).not
    have hpred := (PrimrecRel.forall_mem_list hRel).comp
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_polyListCauchyBound.comp hQ)))
      Primrec.id
    exact (PrimrecPred.decide hpred).of_eq fun p ↦ by
      apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  have hPQ0 : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      decide (polyListEval p.2.1 0 = polyListEval p.2.2.1 0)) :=
    PrimrecPred.decide (Primrec.eq.comp
      (primrec₂_polyListEval.comp hP (Primrec.const (0 : ℤ)))
      (primrec₂_polyListEval.comp hQ (Primrec.const (0 : ℤ))))
  have hid := primrec₂_quadPolyListEq.comp hlhs hrhs
  have hRcan := PrimrecPred.decide
    ((Primrec.eq.comp (Primrec.list_head?.comp (Primrec.list_reverse.comp hR))
      (Primrec.const (some (0 : ℤ)))).not)
  have hReq := primrec₂_quadPolyListEq.comp hR hRexp
  have hnotR0 := Primrec.not.comp (primrec₂_quadPolyListEq.comp hR (Primrec.const ([] : List ℤ)))
  have hnohit : Primrec (fun p : HypergeometricInput × (List ℤ × List ℤ × List ℤ) ↦
      (List.range (polyListCauchyBound p.2.2.2 + 1)).all
        (fun n ↦ !(seqEqTarget p.1 n))) := by
    have hRel : PrimrecRel (fun (n : ℕ) (p : HypergeometricInput × (List ℤ × List ℤ × List ℤ)) ↦
        seqEqTarget p.1 n = false) :=
      Primrec.eq.comp (primrec₂_seqEqTarget.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const false)
    have hpred := (PrimrecRel.forall_mem_list hRel).comp
      (Primrec.list_range.comp (Primrec.succ.comp (primrec_polyListCauchyBound.comp hR)))
      Primrec.id
    exact (PrimrecPred.decide hpred).of_eq fun p ↦ by
      apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  unfold balancedRatFunCheck
  exact primrec₂_bool_and.comp
    (primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (primrec₂_bool_and.comp
            (primrec₂_bool_and.comp
              (primrec₂_bool_and.comp
                (primrec₂_bool_and.comp hQcan hnotQ0) hQnz) hPQ0) hid) hRcan) hReq) hnotR0) hnohit

/-- `balancedRatFunCert` is primitive recursive. -/
theorem primrec₂_balancedRatFunCert : Primrec₂ balancedRatFunCert := by
  change Primrec (fun p : HypergeometricInput × ℕ ↦ balancedRatFunCert p.1 p.2)
  unfold balancedRatFunCert
  have hdec : Primrec (fun p : HypergeometricInput × ℕ ↦
      Encodable.decode (α := List ℤ × List ℤ × List ℤ) p.2) :=
    (Primrec.decode (α := List ℤ × List ℤ × List ℤ)).comp Primrec.snd
  exact (Primrec.option_casesOn hdec (Primrec.const false)
    (Primrec.to₂ (primrec₂_balancedRatFunCheck.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd))).of_eq
    fun ⟨inst, c⟩ ↦ by cases Encodable.decode (α := List ℤ × List ℤ × List ℤ) c <;> rfl

/-- Soundness of `balancedRatFunCert`: a verified balanced certificate refutes `inst.HasTarget`. -/
theorem balancedRatFunCert_sound {inst : HypergeometricInput} {c : ℕ}
    (hv : inst.IsValid) (hc : balancedRatFunCert inst c = true) : ¬ inst.HasTarget := by
  unfold balancedRatFunCert at hc
  cases hdec : Encodable.decode (α := List ℤ × List ℤ × List ℤ) c with
  | none => rw [hdec] at hc; exact Bool.noConfusion hc
  | some pqr =>
    rw [hdec] at hc
    rcases pqr with ⟨P, Q, R⟩
    unfold balancedRatFunCheck at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨hQcan, hQ0⟩, hQnz⟩, hPQ0⟩, hid⟩, hRcan⟩, hReq⟩, hR0⟩, hnohit⟩
    have hQ_can : IsCanonicalPolyList Q := by
      rw [isCanonicalPolyList_iff, ← List.head?_reverse]; exact hQcan
    have hR_can : IsCanonicalPolyList R := by
      rw [isCanonicalPolyList_iff, ← List.head?_reverse]; exact hRcan
    have hQ_poly_ne : listToPoly Q ≠ 0 := by
      intro h0
      have : quadPolyListEq Q [] = true := (quadPolyListEq_eq_true_iff Q []).mpr (by simpa using h0)
      rw [this] at hQ0; exact Bool.noConfusion hQ0
    have hR_poly_ne : listToPoly R ≠ 0 := by
      intro h0
      have : quadPolyListEq R [] = true := (quadPolyListEq_eq_true_iff R []).mpr (by simpa using h0)
      rw [this] at hR0; exact Bool.noConfusion hR0
    have hQ_all_nz : ∀ n : ℕ, (listToPoly Q).eval (n : ℤ) ≠ 0 := by
      intro n h0
      have hle : n ≤ polyListCauchyBound Q := by
        have h1 := natAbs_le_polyListCauchyBound_of_eval_eq_zero hQ_poly_ne h0
        rw [polyToList_listToPoly hQ_can] at h1
        simpa using h1
      have hne := hQnz n (List.mem_range.mpr (by omega))
      rw [polyListEval_eq_eval] at hne
      exact hne h0
    have hpoly_id : inst.f.comp (X + 1) * (listToPoly P).comp (X + 1) * listToPoly Q =
        inst.g.comp (X + 1) * (listToPoly Q).comp (X + 1) * listToPoly P := by
      have h := (quadPolyListEq_eq_true_iff _ _).mp hid
      simp only [listToPoly_polyListMul, listToPoly_polyListShift, listToPoly_polyToList] at h
      exact h
    let v : ℕ → ℚ := fun n ↦
      inst.u₀ * ((((listToPoly P).eval (n : ℤ) : ℤ) : ℚ) /
        (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ))
    have hv_eq : v = inst.seq := by
      refine HypergeometricInput.seq_unique hv ?_ ?_
      · simp only [v, Nat.cast_zero]
        have hpe : (listToPoly P).eval 0 = (listToPoly Q).eval 0 := by
          simpa [polyListEval_eq_eval] using hPQ0
        have hqe : (((listToPoly Q).eval 0 : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hQ_all_nz 0
        rw [hpe, div_self hqe, mul_one]
      · intro n
        have hev := congrArg (Polynomial.eval (n : ℤ)) hpoly_id
        simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add,
          Polynomial.eval_X, Polynomial.eval_one] at hev
        have hev_q : ((inst.f.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) *
            (((listToPoly P).eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) *
              (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ) =
            ((inst.g.eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) *
              (((listToPoly Q).eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) *
                (((listToPoly P).eval (n : ℤ) : ℤ) : ℚ) := by
          have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
          rw [this]
          exact_mod_cast hev
        have hq1 : (((listToPoly Q).eval ((n + 1 : ℕ) : ℤ) : ℤ) : ℚ) ≠ 0 := by
          exact_mod_cast hQ_all_nz (n + 1)
        have hq0 : (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ) ≠ 0 := by
          exact_mod_cast hQ_all_nz n
        dsimp only [v]
        field_simp [hq1, hq0]
        linear_combination inst.u₀ * hev_q
    intro htar
    rcases (HypergeometricInput.hasTarget_iff inst).mp htar with ⟨n, hn⟩
    rw [← hv_eq] at hn
    have hqn : (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hQ_all_nz n
    have hu0d : (inst.u₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.u₀.den_nz
    have htd : (inst.t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.t.den_nz
    have hrat : ((inst.u₀.num : ℚ) / (inst.u₀.den : ℚ)) *
        ((((listToPoly P).eval (n : ℤ) : ℤ) : ℚ) / (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ)) =
        (inst.t.num : ℚ) / (inst.t.den : ℚ) := by
      simpa [v, Rat.num_div_den] using hn
    have hR_eval : (listToPoly R).eval (n : ℤ) = 0 := by
      have hR_poly : listToPoly R =
          C (inst.u₀.num * (inst.t.den : ℤ)) * listToPoly P -
            C (inst.t.num * (inst.u₀.den : ℤ)) * listToPoly Q := by
        have h := (quadPolyListEq_eq_true_iff _ _).mp hReq
        simpa [listToPoly_polyListSub, listToPoly_polyListMul, listToPoly_cons,
          listToPoly_nil] using h
      rw [hR_poly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_C]
      have hq : ((inst.u₀.num * (inst.t.den : ℤ) * (listToPoly P).eval (n : ℤ) -
          inst.t.num * (inst.u₀.den : ℤ) * (listToPoly Q).eval (n : ℤ) : ℤ) : ℚ) = 0 := by
        push_cast
        have hmul := congrArg (fun x : ℚ ↦ x * (inst.u₀.den : ℚ) * (inst.t.den : ℚ) *
          (((listToPoly Q).eval (n : ℤ) : ℤ) : ℚ)) hrat
        field_simp [hu0d, htd, hqn] at hmul
        linarith
      exact_mod_cast hq
    have hle : n ≤ polyListCauchyBound R := by
      have h1 := natAbs_le_polyListCauchyBound_of_eval_eq_zero hR_poly_ne hR_eval
      rw [polyToList_listToPoly hR_can] at h1
      simpa using h1
    have hfalse := hnohit n (List.mem_range.mpr (by omega))
    have htrue : seqEqTarget inst n = true := (seqEqTarget_eq_true_iff hv n).mpr (hv_eq ▸ hn)
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse

/-- Completeness of `balancedRatFunCert`: if `P, Q ∈ ℤ[X]` witness the rational-function
representation and `¬ inst.HasTarget`, then `balancedRatFunCert` accepts `encode (P, Q, R)`. -/
theorem balancedRatFunCert_complete {inst : HypergeometricInput}
    (hv : inst.IsValid) (hno : ¬ inst.HasTarget) {P Q : ℤ[X]}
    (hQne : Q ≠ 0) (hQnz : ∀ n : ℕ, Q.eval (n : ℤ) ≠ 0) (hPQ0 : P.eval 0 = Q.eval 0)
    (hid : inst.f.comp (X + 1) * P.comp (X + 1) * Q =
      inst.g.comp (X + 1) * Q.comp (X + 1) * P) :
    ∃ c : ℕ, balancedRatFunCert inst c = true := by
  set Rpoly : ℤ[X] := C (inst.u₀.num * (inst.t.den : ℤ)) * P -
    C (inst.t.num * (inst.u₀.den : ℤ)) * Q
  refine ⟨Encodable.encode (polyToList P, polyToList Q, polyToList Rpoly), ?_⟩
  unfold balancedRatFunCert
  rw [Encodable.encodek]
  unfold balancedRatFunCheck
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
  have hQcan : (polyToList Q).reverse.head? ≠ some (0 : ℤ) := by
    rw [List.head?_reverse]
    exact (isCanonicalPolyList_iff _).mp (isCanonicalPolyList_polyToList Q)
  have hRcan : (polyToList Rpoly).reverse.head? ≠ some (0 : ℤ) := by
    rw [List.head?_reverse]
    exact (isCanonicalPolyList_iff _).mp (isCanonicalPolyList_polyToList Rpoly)
  have hQ0 : quadPolyListEq (polyToList Q) [] = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    have h1 := (quadPolyListEq_eq_true_iff _ _).mp htrue
    rw [listToPoly_polyToList] at h1
    exact hQne (by simpa using h1)
  have hQ_all : ∀ n ∈ List.range (polyListCauchyBound (polyToList Q) + 1),
      polyListEval (polyToList Q) (n : ℤ) ≠ 0 := fun n _ ↦ by
    rw [polyListEval_polyToList]; exact hQnz n
  have hPQ0' : polyListEval (polyToList P) 0 = polyListEval (polyToList Q) 0 := by
    rw [polyListEval_polyToList, polyListEval_polyToList]; exact hPQ0
  have hid' : quadPolyListEq
      (polyListMul (polyListMul (polyListShift (polyToList inst.f) 1)
        (polyListShift (polyToList P) 1)) (polyToList Q))
      (polyListMul (polyListMul (polyListShift (polyToList inst.g) 1)
        (polyListShift (polyToList Q) 1)) (polyToList P)) = true := by
    rw [quadPolyListEq_eq_true_iff]
    simp only [listToPoly_polyListMul, listToPoly_polyListShift, listToPoly_polyToList]
    exact hid
  have hReq : quadPolyListEq (polyToList Rpoly)
      (polyListSub (polyListMul [inst.u₀.num * (inst.t.den : ℤ)] (polyToList P))
        (polyListMul [inst.t.num * (inst.u₀.den : ℤ)] (polyToList Q))) = true := by
    rw [quadPolyListEq_eq_true_iff]
    simp [Rpoly, listToPoly_polyListSub, listToPoly_polyListMul, listToPoly_polyToList,
      listToPoly_cons, listToPoly_nil]
  have hR0 : quadPolyListEq (polyToList Rpoly) [] = false := by
    apply Bool.eq_false_iff.mpr
    intro htrue
    have h1 := (quadPolyListEq_eq_true_iff _ _).mp htrue
    rw [listToPoly_polyToList, listToPoly_nil] at h1
    have hev := congrArg (Polynomial.eval 0) h1
    simp only [Rpoly, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, hPQ0] at hev
    have hdiff : (inst.u₀.num * (inst.t.den : ℤ) - inst.t.num * (inst.u₀.den : ℤ)) * Q.eval 0 =
      0 := by linarith
    have hnum : inst.u₀.num * (inst.t.den : ℤ) = inst.t.num * (inst.u₀.den : ℤ) := by
      rcases mul_eq_zero.mp hdiff with h | h
      · linarith
      · exact absurd h (hQnz 0)
    have hu0t : inst.u₀ = inst.t := by
      rw [← Rat.num_div_den inst.u₀, ← Rat.num_div_den inst.t]
      have hd1 : (inst.u₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.u₀.den_nz
      have hd2 : (inst.t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.t.den_nz
      field_simp [hd1, hd2]
      exact_mod_cast (by linarith : inst.u₀.num * (inst.t.den : ℤ) = (inst.u₀.den : ℤ) * inst.t.num)
    exact hno ((HypergeometricInput.hasTarget_iff inst).mpr ⟨0, by simpa using hu0t⟩)
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hQcan, hQ0⟩, hQ_all⟩, hPQ0'⟩, hid'⟩, hRcan⟩, hReq⟩, hR0⟩, fun n _ ↦ ?_⟩
  apply Bool.eq_false_iff.mpr
  intro htrue
  exact hno ((HypergeometricInput.hasTarget_iff inst).mpr
    ⟨n, (seqEqTarget_eq_true_iff hv n).mp htrue⟩)

/-! ### Part 2: Primitive Recursive Unbalanced Quadratic Certificate -/

private def isNotSquareInt (β : ℤ) : Bool :=
  decide (β < 0) || (List.range (β.natAbs + 1)).all (fun k ↦ decide (k * k ≠ β.natAbs))

private lemma isNotSquareInt_eq_true_iff (β : ℤ) :
    isNotSquareInt β = true ↔ ¬ IsSquare β := by
  unfold isNotSquareInt
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro (hneg | hall) ⟨r, hr⟩
    · have : 0 ≤ r * r := mul_self_nonneg r
      omega
    · have habs : r.natAbs * r.natAbs = β.natAbs := by
        rw [hr, Int.natAbs_mul]
      have hle : r.natAbs ≤ β.natAbs := by
        rw [← habs]; exact Nat.le_mul_self r.natAbs
      exact hall r.natAbs (by omega) habs
  · intro hnsq
    by_cases hneg : β < 0
    · exact Or.inl hneg
    · right
      intro k _ hk
      apply hnsq
      refine ⟨(k : ℤ), ?_⟩
      have hnn : 0 ≤ β := by omega
      have : ((k * k : ℕ) : ℤ) = (β.natAbs : ℤ) := by exact_mod_cast hk
      rw [Int.natAbs_of_nonneg hnn] at this
      push_cast at this
      exact this.symm

private lemma primrec_isNotSquareInt : Primrec isNotSquareInt := by
  unfold isNotSquareInt
  have h1 : Primrec (fun β : ℤ ↦ decide (β < 0)) :=
    PrimrecPred.decide (primrecRel_int_lt.comp Primrec.id (Primrec.const (0 : ℤ)))
  have hR : PrimrecRel (fun (k : ℕ) (β : ℤ) ↦ k * k ≠ β.natAbs) :=
    (Primrec.eq.comp (Primrec.nat_mul.comp Primrec.fst Primrec.fst)
      (primrec_int_natAbs.comp Primrec.snd)).not
  have h2 : Primrec (fun β : ℤ ↦
      (List.range (β.natAbs + 1)).all (fun k ↦ decide (k * k ≠ β.natAbs))) :=
    (PrimrecPred.decide ((PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.succ.comp primrec_int_natAbs)) Primrec.id)).of_eq
      fun β ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  exact primrec₂_bool_or.comp h1 h2

private def quadParamDq (β : ℤ) : ℤ :=
  if intModNat (β - 1) 4 = 0 then (β - 1) / 4 else β

private def quadParamBq (β : ℤ) : ℤ :=
  if intModNat (β - 1) 4 = 0 then -1 else 0

private lemma intModNat_sub_one_four_iff (β : ℤ) :
    intModNat (β - 1) 4 = 0 ↔ β % 4 = 1 := by
  rw [intModNat_eq_zero_iff (by decide : 0 < 4), Int.dvd_iff_emod_eq_zero]
  omega

private lemma quadParamDq_eq (β : ℤ) : quadParamDq β = (quadRingParam β).1 := by
  unfold quadParamDq
  by_cases h : β % 4 = 1
  · have hm := (intModNat_sub_one_four_iff β).mpr h
    simp only [hm, ↓reduceIte, quadRingParam_of_mod_four_eq_one h]
  · have hm : intModNat (β - 1) 4 ≠ 0 := mt (intModNat_sub_one_four_iff β).mp h
    simp only [hm, ↓reduceIte, quadRingParam_of_mod_four_ne_one h]

private lemma quadParamBq_eq (β : ℤ) : quadParamBq β = (quadRingParam β).2 := by
  unfold quadParamBq
  by_cases h : β % 4 = 1
  · have hm := (intModNat_sub_one_four_iff β).mpr h
    simp only [hm, ↓reduceIte, quadRingParam_of_mod_four_eq_one h]
  · have hm : intModNat (β - 1) 4 ≠ 0 := mt (intModNat_sub_one_four_iff β).mp h
    simp only [hm, ↓reduceIte, quadRingParam_of_mod_four_ne_one h]

private lemma primrec_int_ediv4 : Primrec (fun z : ℤ ↦ z / 4) := by
  have h : (fun z : ℤ ↦ z / 4) = fun z ↦
      Int.casesOn (motive := fun _ ↦ ℤ) z
        (fun n ↦ Int.ofNat (n / 4))
        (fun n ↦ Int.negSucc (n / 4)) := by
    funext z; cases z <;> rfl
  rw [h]
  exact primrec_int_casesOn Primrec.id
    (Primrec.to₂ (primrec_int_ofNat.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))))
    (Primrec.to₂ (primrec_int_negSucc.comp (Primrec.nat_div.comp Primrec.snd (Primrec.const 4))))

private lemma primrec_quadParamDq : Primrec quadParamDq := by
  unfold quadParamDq
  have hsub : Primrec (fun β : ℤ ↦ β - 1) :=
    primrec₂_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  exact Primrec.ite
    (Primrec.eq.comp (primrec₂_intModNat.comp hsub (Primrec.const 4)) (Primrec.const 0))
    (primrec_int_ediv4.comp hsub)
    Primrec.id

private lemma primrec_quadParamBq : Primrec quadParamBq := by
  unfold quadParamBq
  have hsub : Primrec (fun β : ℤ ↦ β - 1) :=
    primrec₂_int_sub.comp Primrec.id (Primrec.const (1 : ℤ))
  exact Primrec.ite
    (Primrec.eq.comp (primrec₂_intModNat.comp hsub (Primrec.const 4)) (Primrec.const 0))
    (Primrec.const (-1 : ℤ))
    (Primrec.const (0 : ℤ))

/-- Coefficientwise subtraction of two lists of `ℤ × ℤ` representing polynomials over `ℤ[θ]`. -/
private def quadPairListSub (l₁ l₂ : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  (List.range (max l₁.length l₂.length)).map fun i ↦
    let c₁ := l₁[i]?.getD (0, 0)
    let c₂ := l₂[i]?.getD (0, 0)
    (c₁.1 - c₂.1, c₁.2 - c₂.2)

/-- Multiply a polynomial `p : List (ℤ × ℤ)` (entries `(re, im)`) over `QuadraticAlgebra ℤ dq bq`
by the linear factor `(X - C ⟨b, a⟩)`. -/
private def quadPolyMulLinear (dq bq a b : ℤ) (p : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let shift : List (ℤ × ℤ) := (0, 0) :: p
  let scaled : List (ℤ × ℤ) := p.map fun c ↦
    (b * c.1 + dq * a * c.2, b * c.2 + a * c.1 + bq * a * c.2)
  quadPairListSub shift scaled

/-- Expand `∏_{(a, b) ∈ roots} (X - C ⟨b, a⟩)` as a `List (ℤ × ℤ)` of `(re, im)` coefficients. -/
private def quadPolyFromRoots (β : ℤ) (roots : List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  roots.foldl (fun acc ab ↦ quadPolyMulLinear (quadParamDq β) (quadParamBq β) ab.1 ab.2 acc)
    [((1 : ℤ), (0 : ℤ))]

/-- Verify that `f ∈ ℤ[X]` equals `∏_{(a, b) ∈ roots} (X - C (quadToAlg β (a, b)))` in `ℤ[θ][X]`. -/
private def quadPolyRootsCheck (β : ℤ) (roots : List (ℤ × ℤ)) (fL : List ℤ) : Bool :=
  let res := quadPolyFromRoots β roots
  res.all (fun c ↦ decide (c.2 = 0)) && quadPolyListEq (res.map Prod.fst) fL

private noncomputable def quadListToPoly (β : ℤ) (l : List (ℤ × ℤ)) :
    (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)[X] :=
  l.foldr (fun c acc ↦ C ⟨c.1, c.2⟩ + X * acc) 0

private lemma coeff_quadListToPoly (β : ℤ) (l : List (ℤ × ℤ)) (i : ℕ) :
    (quadListToPoly β l).coeff i =
      let c := l[i]?.getD (0, 0)
      ⟨c.1, c.2⟩ := by
  induction l generalizing i with
  | nil => simp [quadListToPoly]
  | cons a t ih =>
    cases i with
    | zero => simp [quadListToPoly]
    | succ k =>
      simp only [quadListToPoly, List.foldr_cons, Polynomial.coeff_add, Polynomial.coeff_C_succ,
        zero_add, Polynomial.coeff_X_mul, List.getElem?_cons_succ]
      exact ih k

private lemma quadListToPoly_mulLinear (β a b : ℤ) (p : List (ℤ × ℤ)) :
    quadListToPoly β (quadPolyMulLinear (quadParamDq β) (quadParamBq β) a b p) =
      (X - C (quadToAlg β (a, b))) * quadListToPoly β p := by
  have hdq : quadParamDq β = (quadRingParam β).1 := quadParamDq_eq β
  have hbq : quadParamBq β = (quadRingParam β).2 := quadParamBq_eq β
  rw [AddMonoidAlgebra.ext_iff, Finsupp.ext_iff]
  intro i
  rw [coeff_quadListToPoly]
  simp only [quadPolyMulLinear, quadPairListSub, List.getElem?_map]
  have hlen : max (((0, 0) :: p).length)
      (p.map fun c ↦ (b * c.1 + quadParamDq β * a * c.2,
        b * c.2 + a * c.1 + quadParamBq β * a * c.2)).length = p.length + 1 := by
    simp
  by_cases hi : i < p.length + 1
  · have hi' : i < max (((0, 0) :: p).length)
        (p.map fun c ↦ (b * c.1 + quadParamDq β * a * c.2,
          b * c.2 + a * c.1 + quadParamBq β * a * c.2)).length := by omega
    rw [List.getElem?_range hi']
    cases i with
    | zero =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero,
        zero_mul, Polynomial.coeff_C_mul, zero_sub]
      simp only [Option.map_some, Option.getD_some, List.getElem?_cons_zero, coeff_quadListToPoly]
      cases h0 : p[0]? with
      | none => ext <;> simp
      | some c => ext <;> simp [quadToAlg_re, quadToAlg_im, hdq, hbq]
    | succ k =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      simp only [Option.map_some, Option.getD_some, List.getElem?_cons_succ, coeff_quadListToPoly]
      cases hk : p[k]? <;> cases hks : p[k + 1]? <;>
        (ext <;> simp [quadToAlg_re, quadToAlg_im, hdq, hbq])
  · have hnone : (List.range (max (((0, 0) :: p).length)
        (p.map fun c ↦ (b * c.1 + quadParamDq β * a * c.2,
          b * c.2 + a * c.1 + quadParamBq β * a * c.2)).length))[i]? = none :=
      List.getElem?_eq_none (by simp; omega)
    rw [hnone]
    cases i with
    | zero => omega
    | succ k =>
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
      have hk1 : p[k]? = none := List.getElem?_eq_none (by omega)
      have hk2 : p[k + 1]? = none := List.getElem?_eq_none (by omega)
      simp [coeff_quadListToPoly, hk1, hk2]

private lemma quadListToPoly_fromRoots (β : ℤ) (roots : List (ℤ × ℤ)) :
    quadListToPoly β (quadPolyFromRoots β roots) =
      (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod := by
  have haux : ∀ (L : List (ℤ × ℤ)) (acc : List (ℤ × ℤ)),
      quadListToPoly β (L.foldl (fun p ab ↦
        quadPolyMulLinear (quadParamDq β) (quadParamBq β) ab.1 ab.2 p) acc) =
      (L.map fun ab ↦ X - C (quadToAlg β ab)).prod * quadListToPoly β acc := by
    intro L
    induction L with
    | nil => intro acc; simp
    | cons ab rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, quadListToPoly_mulLinear]
      ring
  have h1 : quadListToPoly β [((1 : ℤ), (0 : ℤ))] = 1 := by
    simp [quadListToPoly]
  simpa [quadPolyFromRoots, h1] using haux roots [((1 : ℤ), (0 : ℤ))]

private lemma quadPolyRootsCheck_eq_true_iff (β : ℤ) (roots : List (ℤ × ℤ)) (f : ℤ[X]) :
    quadPolyRootsCheck β roots (polyToList f) = true ↔
      f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
        (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod := by
  unfold quadPolyRootsCheck
  rw [Bool.and_eq_true, List.all_eq_true, quadPolyListEq_eq_true_iff, listToPoly_polyToList,
    ← quadListToPoly_fromRoots]
  set res := quadPolyFromRoots β roots
  constructor
  · rintro ⟨him0, hre⟩
    rw [← hre]
    ext i
    · rw [Polynomial.coeff_map, coeff_quadListToPoly, listToPoly_coeff, List.getD_eq_getElem?_getD,
        List.getElem?_map, eq_intCast, QuadraticAlgebra.re_intCast]
      cases h : res[i]? <;> simp
    · rw [Polynomial.coeff_map, coeff_quadListToPoly, eq_intCast, QuadraticAlgebra.im_intCast]
      cases h : res[i]? with
      | none => simp
      | some c =>
        have hmem : c ∈ res := List.mem_of_getElem? h
        exact (of_decide_eq_true (him0 c hmem)).symm
  · intro heq
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      have hci := congrArg (fun P ↦ (P.coeff i).im) heq
      rw [Polynomial.coeff_map, coeff_quadListToPoly, eq_intCast,
        QuadraticAlgebra.im_intCast] at hci
      simp only [List.getElem?_eq_getElem hi, Option.getD_some] at hci
      exact decide_eq_true hci.symm
    · ext i
      rw [listToPoly_coeff, List.getD_eq_getElem?_getD, List.getElem?_map]
      have hci := congrArg (fun P ↦ (P.coeff i).re) heq
      rw [Polynomial.coeff_map, coeff_quadListToPoly, eq_intCast,
        QuadraticAlgebra.re_intCast] at hci
      cases h : res[i]? with
      | none => simpa [h] using hci.symm
      | some c => simpa [h] using hci.symm

private lemma primrec₂_quadPairListSub : Primrec₂ quadPairListSub := by
  change Primrec (fun p : List (ℤ × ℤ) × List (ℤ × ℤ) ↦ quadPairListSub p.1 p.2)
  unfold quadPairListSub
  have hmax : Primrec (fun p : List (ℤ × ℤ) × List (ℤ × ℤ) ↦ max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)
  have hget : ∀ (sel : List (ℤ × ℤ) × List (ℤ × ℤ) → List (ℤ × ℤ)), Primrec sel →
      Primrec (fun q : (List (ℤ × ℤ) × List (ℤ × ℤ)) × ℕ ↦
        (sel q.1)[q.2]?.getD ((0 : ℤ), (0 : ℤ))) := by
    intro sel hsel
    have hopt : Primrec (fun q : (List (ℤ × ℤ) × List (ℤ × ℤ)) × ℕ ↦ (sel q.1)[q.2]?) :=
      Primrec.list_getElem?.comp (hsel.comp Primrec.fst) Primrec.snd
    exact (Primrec.option_casesOn hopt (Primrec.const ((0 : ℤ), (0 : ℤ)))
      (Primrec.to₂ Primrec.snd)).of_eq fun q ↦ by cases (sel q.1)[q.2]? <;> rfl
  have hc1 := hget Prod.fst Primrec.fst
  have hc2 := hget Prod.snd Primrec.snd
  exact Primrec.list_map (Primrec.list_range.comp hmax)
    (Primrec.to₂ (Primrec.pair
      (primrec₂_int_sub.comp (Primrec.fst.comp hc1) (Primrec.fst.comp hc2))
      (primrec₂_int_sub.comp (Primrec.snd.comp hc1) (Primrec.snd.comp hc2))))

private lemma primrec_quadPolyFromRoots : Primrec₂ quadPolyFromRoots := by
  change Primrec (fun p : ℤ × List (ℤ × ℤ) ↦ quadPolyFromRoots p.1 p.2)
  unfold quadPolyFromRoots
  have hstep : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦
      quadPolyMulLinear (quadParamDq q.1.1) (quadParamBq q.1.1) q.2.2.1 q.2.2.2 q.2.1) := by
    unfold quadPolyMulLinear
    have hdq : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦
        quadParamDq q.1.1) :=
      primrec_quadParamDq.comp (Primrec.fst.comp Primrec.fst)
    have hbq : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦
        quadParamBq q.1.1) :=
      primrec_quadParamBq.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦ q.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hb : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦ q.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have hp : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦ q.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hshift := Primrec.list_cons.comp (Primrec.const ((0 : ℤ), (0 : ℤ))) hp
    have hscaled : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (List (ℤ × ℤ) × (ℤ × ℤ)) ↦
        q.2.1.map fun c ↦
          (q.2.2.2 * c.1 + quadParamDq q.1.1 * q.2.2.1 * c.2,
           q.2.2.2 * c.2 + q.2.2.1 * c.1 + quadParamBq q.1.1 * q.2.2.1 * c.2)) :=
      Primrec.list_map hp (Primrec.to₂ (Primrec.pair
        (primrec₂_int_add.comp
          (primrec₂_int_mul.comp (hb.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (primrec₂_int_mul.comp
            (primrec₂_int_mul.comp (hdq.comp Primrec.fst) (ha.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))
        (primrec₂_int_add.comp
          (primrec₂_int_add.comp
            (primrec₂_int_mul.comp (hb.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
            (primrec₂_int_mul.comp (ha.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)))
          (primrec₂_int_mul.comp
            (primrec₂_int_mul.comp (hbq.comp Primrec.fst) (ha.comp Primrec.fst))
            (Primrec.snd.comp Primrec.snd)))))
    exact primrec₂_quadPairListSub.comp hshift hscaled
  exact Primrec.list_foldl Primrec.snd (Primrec.const ([((1 : ℤ), (0 : ℤ))]))
    (Primrec.to₂ hstep)

private lemma primrec_quadPolyRootsCheck :
    Primrec (fun t : ℤ × List (ℤ × ℤ) × List ℤ ↦ quadPolyRootsCheck t.1 t.2.1 t.2.2) := by
  unfold quadPolyRootsCheck
  have hres : Primrec (fun t : ℤ × List (ℤ × ℤ) × List ℤ ↦ quadPolyFromRoots t.1 t.2.1) :=
    primrec_quadPolyFromRoots.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hR : PrimrecRel (fun (c : ℤ × ℤ) (_ : ℤ × List (ℤ × ℤ) × List ℤ) ↦ c.2 = 0) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (0 : ℤ))
  have hall : Primrec (fun t : ℤ × List (ℤ × ℤ) × List ℤ ↦
      (quadPolyFromRoots t.1 t.2.1).all (fun c ↦ decide (c.2 = 0))) :=
    (PrimrecPred.decide ((PrimrecRel.forall_mem_list hR).comp hres Primrec.id)).of_eq fun t ↦ by
      apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  have hre := primrec₂_quadPolyListEq.comp
    (Primrec.list_map hres (Primrec.to₂ (Primrec.fst.comp Primrec.snd)))
    (Primrec.snd.comp Primrec.snd)
  exact primrec₂_bool_and.comp hall hre

/-- Computable upper bound `M ≥ 1` on `|a|, |b|, |Tr(a θ + b)|, |Nm(a θ + b)|` over `roots`. -/
def quadCoordBound (β : ℤ) (roots : List (ℤ × ℤ)) : ℕ :=
  let dq := quadParamDq β
  let bq := quadParamBq β
  roots.foldl (fun acc ab ↦
    let tr := 2 * ab.2 + bq * ab.1
    let nm := ab.2 * ab.2 + bq * ab.2 * ab.1 - dq * ab.1 * ab.1
    max acc (max (max ab.1.natAbs ab.2.natAbs) (max tr.natAbs nm.natAbs))) 1

private lemma quadCoordBound_spec (β : ℤ) (roots : List (ℤ × ℤ)) :
    1 ≤ quadCoordBound β roots ∧
    ∀ ab ∈ roots, ab.1.natAbs ≤ quadCoordBound β roots ∧
      ab.2.natAbs ≤ quadCoordBound β roots ∧
      (quadToAlg β ab).trace.natAbs ≤ quadCoordBound β roots ∧
      (quadToAlg β ab).norm.natAbs ≤ quadCoordBound β roots := by
  have hdq : quadParamDq β = (quadRingParam β).1 := quadParamDq_eq β
  have hbq : quadParamBq β = (quadRingParam β).2 := quadParamBq_eq β
  have haux : ∀ (L : List (ℤ × ℤ)) (acc : ℕ),
      acc ≤ L.foldl (fun a ab ↦
        let tr := 2 * ab.2 + quadParamBq β * ab.1
        let nm := ab.2 * ab.2 + quadParamBq β * ab.2 * ab.1 - quadParamDq β * ab.1 * ab.1
        max a (max (max ab.1.natAbs ab.2.natAbs) (max tr.natAbs nm.natAbs))) acc ∧
      ∀ ab ∈ L,
        max (max ab.1.natAbs ab.2.natAbs)
          (max (2 * ab.2 + quadParamBq β * ab.1).natAbs
            (ab.2 * ab.2 + quadParamBq β * ab.2 * ab.1 - quadParamDq β * ab.1 * ab.1).natAbs) ≤
        L.foldl (fun a ab ↦
          let tr := 2 * ab.2 + quadParamBq β * ab.1
          let nm := ab.2 * ab.2 + quadParamBq β * ab.2 * ab.1 - quadParamDq β * ab.1 * ab.1
          max a (max (max ab.1.natAbs ab.2.natAbs) (max tr.natAbs nm.natAbs))) acc := by
    intro L
    induction L with
    | nil => intro acc; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
    | cons x xs ih =>
      intro acc
      set m := max (max x.1.natAbs x.2.natAbs)
        (max (2 * x.2 + quadParamBq β * x.1).natAbs
          (x.2 * x.2 + quadParamBq β * x.2 * x.1 - quadParamDq β * x.1 * x.1).natAbs)
      have h1 := ih (max acc m)
      refine ⟨le_trans (le_max_left _ _) h1.1, fun ab hab ↦ ?_⟩
      rcases List.mem_cons.mp hab with rfl | hxs
      · exact le_trans (le_max_right _ _) h1.1
      · exact h1.2 ab hxs
  have h0 := haux roots 1
  refine ⟨h0.1, fun ab hab ↦ ?_⟩
  have hle := h0.2 ab hab
  have htr : (quadToAlg β ab).trace = 2 * ab.2 + quadParamBq β * ab.1 := by
    simp [QuadraticAlgebra.trace_def, quadToAlg_re, quadToAlg_im, hbq]
  have hnm : (quadToAlg β ab).norm =
      ab.2 * ab.2 + quadParamBq β * ab.2 * ab.1 - quadParamDq β * ab.1 * ab.1 := by
    simp [QuadraticAlgebra.norm_def, quadToAlg_re, quadToAlg_im, hdq, hbq]
  rw [htr, hnm]
  exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hle,
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hle,
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hle,
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hle⟩

private lemma primrec₂_quadCoordBound : Primrec₂ quadCoordBound := by
  change Primrec (fun p : ℤ × List (ℤ × ℤ) ↦ quadCoordBound p.1 p.2)
  unfold quadCoordBound
  have hstep : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦
      let tr := 2 * q.2.2.2 + quadParamBq q.1.1 * q.2.2.1
      let nm := q.2.2.2 * q.2.2.2 + quadParamBq q.1.1 * q.2.2.2 * q.2.2.1 -
        quadParamDq q.1.1 * q.2.2.1 * q.2.2.1
      max q.2.1 (max (max q.2.2.1.natAbs q.2.2.2.natAbs) (max tr.natAbs nm.natAbs))) := by
    have hdq : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦ quadParamDq q.1.1) :=
      primrec_quadParamDq.comp (Primrec.fst.comp Primrec.fst)
    have hbq : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦ quadParamBq q.1.1) :=
      primrec_quadParamBq.comp (Primrec.fst.comp Primrec.fst)
    have hacc : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦ q.2.1) :=
      Primrec.fst.comp Primrec.snd
    have ha : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦ q.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
    have hb : Primrec (fun q : (ℤ × List (ℤ × ℤ)) × (ℕ × (ℤ × ℤ)) ↦ q.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
    have htr := primrec₂_int_add.comp
      (primrec₂_int_mul.comp (Primrec.const (2 : ℤ)) hb)
      (primrec₂_int_mul.comp hbq ha)
    have hnm := primrec₂_int_sub.comp
      (primrec₂_int_add.comp
        (primrec₂_int_mul.comp hb hb)
        (primrec₂_int_mul.comp (primrec₂_int_mul.comp hbq hb) ha))
      (primrec₂_int_mul.comp (primrec₂_int_mul.comp hdq ha) ha)
    exact Primrec.nat_max.comp hacc
      (Primrec.nat_max.comp
        (Primrec.nat_max.comp (primrec_int_natAbs.comp ha) (primrec_int_natAbs.comp hb))
        (Primrec.nat_max.comp (primrec_int_natAbs.comp htr) (primrec_int_natAbs.comp hnm)))
  exact Primrec.list_foldl Primrec.snd (Primrec.const 1) (Primrec.to₂ hstep)

private lemma primrec₂_quadOrderLe : Primrec₂ quadOrderLe := by
  change Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ quadOrderLe p.1 p.2)
  have hx1 : Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ p.1.1) := Primrec.fst.comp Primrec.fst
  have hx2 : Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ p.1.2) := Primrec.snd.comp Primrec.fst
  have hy1 : Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ p.2.1) := Primrec.fst.comp Primrec.snd
  have hy2 : Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ p.2.2) := Primrec.snd.comp Primrec.snd
  have hc1 := (primrecRel_int_le.comp hy1 (Primrec.const (0 : ℤ))).and
    (primrecRel_int_lt.comp (Primrec.const (0 : ℤ)) hx1)
  have hc2 := (primrecRel_int_lt.comp (Primrec.const (0 : ℤ)) hx1).and
    (primrecRel_int_lt.comp hx1 hy1)
  have hc3 := (primrecRel_int_lt.comp hx1 hy1).and
    (primrecRel_int_le.comp hy1 (Primrec.const (0 : ℤ)))
  have hc4 := (Primrec.eq.comp hx1 hy1).and (primrecRel_int_lt.comp hx2 hy2)
  have hlt : Primrec (fun p : (ℤ × ℤ) × (ℤ × ℤ) ↦ quadOrderLt p.1 p.2) :=
    (PrimrecPred.decide (hc1.or (hc2.or (hc3.or hc4)))).of_eq fun ⟨x, y⟩ ↦ by
      apply Bool.eq_iff_iff.mpr; simp [quadOrderLt_iff]
  exact (primrec₂_bool_or.comp hlt
    (PrimrecPred.decide (Primrec.eq.comp Primrec.fst Primrec.snd))).of_eq fun ⟨x, y⟩ ↦ by
      apply Bool.eq_iff_iff.mpr; simp [quadOrderLe_iff, quadOrderLt_iff, Prod.ext_iff]
      grind

/-- Computable threshold `B` for the unbalanced quadratic certificate, bounding Theorem 5's
threshold, `4 M (a₀ + 1)`, `(2 a₀ + 1)(3 a₀ + 2)`, and all primes dividing `u₀` or `t`. -/
def quadUnbalThreshold (inst : HypergeometricInput) (β : ℤ) (a₀ M N : ℕ) : ℕ :=
  let c := if intModNat (β - 1) 4 = 0 then 2 else 1
  let d := if intModNat (β - 1) 4 = 0 then 1 else 0
  let p₀ := max (max inst.u₀.num.natAbs inst.u₀.den) (max inst.t.num.natAbs inst.t.den)
  let B₅ := bigPrimesBoundNat β.natAbs c d (3 * M) N 2 2 (a₀ + 1) ((3 * a₀ + 2) ^ 2)
  max (max B₅ (4 * M * (a₀ + 1))) (max ((2 * a₀ + 1) * (3 * a₀ + 2)) p₀)

/-- Decoded witness tuple `(β, N, rootsF, rootsG, a₀, b₀)` for the unbalanced quadratic case. -/
abbrev UnbalQuadWitness := ℤ × ℕ × List (ℤ × ℤ) × List (ℤ × ℤ) × ℕ × ℤ

/-- Check a decoded witness `w = (β, N, rootsF, rootsG, a₀, b₀)` for the unbalanced case. -/
noncomputable def unbalancedQuadCheck (inst : HypergeometricInput) (w : UnbalQuadWitness) : Bool :=
  let β := w.1
  let N := w.2.1
  let rootsF := w.2.2.1
  let rootsG := w.2.2.2.1
  let a₀ := w.2.2.2.2.1
  let b₀ := w.2.2.2.2.2
  let allR := rootsF ++ rootsG
  let M := quadCoordBound β allR
  let B := quadUnbalThreshold inst β a₀ M N
  decide (inst.u₀.num ≠ 0) &&
    decide (inst.t.num ≠ 0) &&
    isNotSquareInt β &&
    kroneckerL1Cert β N &&
    quadPolyRootsCheck β rootsF (polyToList inst.f) &&
    quadPolyRootsCheck β rootsG (polyToList inst.g) &&
    allR.all (fun ab ↦ !(decide (ab.1 = 0) && decide (0 < ab.2))) &&
    decide (1 ≤ a₀) &&
    allR.all (fun ab ↦ !(decide (ab.1 = (a₀ : ℤ))) || decide (ab.2 ≤ b₀)) &&
    decide ((rootsF.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length ≠
      (rootsG.filter (fun ab ↦ quadOrderLe ab ((a₀ : ℤ), b₀))).length) &&
    (List.range (B + 1)).all (fun n ↦ !(seqEqTarget inst n))

/-- `Primrec₂` refutation certificate for unbalanced monic quadratic-split recurrences. -/
noncomputable def unbalancedQuadCert (inst : HypergeometricInput) (c : ℕ) : Bool :=
  match Encodable.decode (α := UnbalQuadWitness) c with
  | none => false
  | some w => unbalancedQuadCheck inst w

private lemma primrec₂_unbalancedQuadCheck : Primrec₂ unbalancedQuadCheck := by
  change Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ unbalancedQuadCheck p.1 p.2)
  have hβ : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hN : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hrf : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hrg : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have ha₀ : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hb₀ : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.2.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  have hallR : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      p.2.2.2.1 ++ p.2.2.2.2.1) :=
    Primrec.list_append.comp hrf hrg
  have hM : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      quadCoordBound p.2.1 (p.2.2.2.1 ++ p.2.2.2.2.1)) :=
    primrec₂_quadCoordBound.comp hβ hallR
  have hB : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      quadUnbalThreshold p.1 p.2.1 p.2.2.2.2.2.1
        (quadCoordBound p.2.1 (p.2.2.2.1 ++ p.2.2.2.2.1)) p.2.2.1) := by
    unfold quadUnbalThreshold
    have hmod := Primrec.eq.comp
      (primrec₂_intModNat.comp (primrec₂_int_sub.comp hβ (Primrec.const (1 : ℤ)))
        (Primrec.const 4))
      (Primrec.const 0)
    have hc := Primrec.ite hmod (Primrec.const 2) (Primrec.const 1)
    have hd := Primrec.ite hmod (Primrec.const 1) (Primrec.const 0)
    have hu0n : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.1.u₀.num) :=
      primrec_input_u0Num.comp Primrec.fst
    have hu0d : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.1.u₀.den) :=
      primrec_input_u0Den.comp Primrec.fst
    have htn : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.1.t.num) :=
      primrec_input_tNum.comp Primrec.fst
    have htd : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ p.1.t.den) :=
      primrec_input_tDen.comp Primrec.fst
    have hp0 := Primrec.nat_max.comp
      (Primrec.nat_max.comp (primrec_int_natAbs.comp hu0n) hu0d)
      (Primrec.nat_max.comp (primrec_int_natAbs.comp htn) htd)
    have h3a2 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) ha₀)
      (Primrec.const 2)
    have hsq3a2 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
        (3 * p.2.2.2.2.2.1 + 2) ^ 2) :=
      (Primrec.nat_mul.comp h3a2 h3a2).of_eq fun _ ↦ by ring
    have hB5 := primrec_bigPrimesBoundNat_comp (primrec_int_natAbs.comp hβ) hc hd
      (Primrec.nat_mul.comp (Primrec.const 3) hM) hN
      (Primrec.const 2) (Primrec.const 2)
      (Primrec.nat_add.comp ha₀ (Primrec.const 1)) hsq3a2
    have h4M := Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 4) hM)
      (Primrec.nat_add.comp ha₀ (Primrec.const 1))
    have h2a1 := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) ha₀)
      (Primrec.const 1)
    exact Primrec.nat_max.comp (Primrec.nat_max.comp hB5 h4M)
      (Primrec.nat_max.comp (Primrec.nat_mul.comp h2a1 h3a2) hp0)
  have hb1 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ decide (p.1.u₀.num ≠ 0)) :=
    PrimrecPred.decide
      ((Primrec.eq.comp (primrec_input_u0Num.comp Primrec.fst) (Primrec.const (0 : ℤ))).not)
  have hb2 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦ decide (p.1.t.num ≠ 0)) :=
    PrimrecPred.decide
      ((Primrec.eq.comp (primrec_input_tNum.comp Primrec.fst) (Primrec.const (0 : ℤ))).not)
  have hb3 := primrec_isNotSquareInt.comp hβ
  have hb4 := primrec₂_kroneckerL1Cert.comp hβ hN
  have hb5 := primrec_quadPolyRootsCheck.comp
    (Primrec.pair hβ (Primrec.pair hrf (primrec_input_fList.comp Primrec.fst)))
  have hb6 := primrec_quadPolyRootsCheck.comp
    (Primrec.pair hβ (Primrec.pair hrg (primrec_input_gList.comp Primrec.fst)))
  have hb7 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      (p.2.2.2.1 ++ p.2.2.2.2.1).all (fun ab ↦ !(decide (ab.1 = 0) && decide (0 < ab.2)))) := by
    have hRel : PrimrecRel (fun (ab : ℤ × ℤ) (_ : HypergeometricInput × UnbalQuadWitness) ↦
        ¬ (ab.1 = 0 ∧ 0 < ab.2)) :=
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const (0 : ℤ))).and
        (primrecRel_int_lt.comp (Primrec.const (0 : ℤ)) (Primrec.snd.comp Primrec.fst))).not
    exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hRel).comp hallR Primrec.id)).of_eq
      fun p ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]; grind
  have hb8 := PrimrecPred.decide (Primrec.nat_le.comp (Primrec.const 1) ha₀)
  have hb9 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      (p.2.2.2.1 ++ p.2.2.2.2.1).all
        (fun ab ↦ !(decide (ab.1 = (p.2.2.2.2.2.1 : ℤ))) || decide (ab.2 ≤ p.2.2.2.2.2.2))) := by
    have hRel : PrimrecRel (fun (ab : ℤ × ℤ) (p : HypergeometricInput × UnbalQuadWitness) ↦
        ¬ (ab.1 = (p.2.2.2.2.2.1 : ℤ)) ∨ ab.2 ≤ p.2.2.2.2.2.2) :=
      ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst)
        (primrec_int_ofNat.comp (ha₀.comp Primrec.snd))).not).or
      (primrecRel_int_le.comp (Primrec.snd.comp Primrec.fst) (hb₀.comp Primrec.snd))
    exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hRel).comp hallR Primrec.id)).of_eq
      fun p ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]; grind
  have hflt : ∀ (sel : HypergeometricInput × UnbalQuadWitness → List (ℤ × ℤ)), Primrec sel →
      Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
        ((sel p).filter (fun ab ↦ quadOrderLe ab ((p.2.2.2.2.2.1 : ℤ),
          p.2.2.2.2.2.2))).length) := by
    intro sel hsel
    have hstep : Primrec (fun q : (HypergeometricInput × UnbalQuadWitness) × (ℕ × (ℤ × ℤ)) ↦
        q.2.1 + if quadOrderLe q.2.2 ((q.1.2.2.2.2.2.1 : ℤ), q.1.2.2.2.2.2.2) = true
          then 1 else 0) :=
      Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.ite
        (Primrec.eq.comp (primrec₂_quadOrderLe.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.pair (primrec_int_ofNat.comp (ha₀.comp Primrec.fst)) (hb₀.comp Primrec.fst)))
          (Primrec.const true)) (Primrec.const 1) (Primrec.const 0))
    refine (Primrec.list_foldl hsel (Primrec.const 0) (Primrec.to₂ hstep)).of_eq fun p ↦ ?_
    have haux : ∀ (L : List (ℤ × ℤ)) (acc : ℕ), L.foldl (fun a ab ↦
        a + if quadOrderLe ab ((p.2.2.2.2.2.1 : ℤ), p.2.2.2.2.2.2) = true then 1 else 0) acc =
        acc + (L.filter (fun ab ↦ quadOrderLe ab ((p.2.2.2.2.2.1 : ℤ), p.2.2.2.2.2.2))).length := by
      intro L; induction L with
      | nil => intro acc; simp
      | cons x xs ih =>
        intro acc; simp only [List.foldl_cons, ih, List.filter_cons]
        cases quadOrderLe x ((p.2.2.2.2.2.1 : ℤ), p.2.2.2.2.2.2) <;> simp; omega
    simpa using haux (sel p) 0
  have hb10 := PrimrecPred.decide
    ((Primrec.eq.comp (hflt _ hrf) (hflt _ hrg)).not)
  have hb11 : Primrec (fun p : HypergeometricInput × UnbalQuadWitness ↦
      (List.range (quadUnbalThreshold p.1 p.2.1 p.2.2.2.2.2.1
        (quadCoordBound p.2.1 (p.2.2.2.1 ++ p.2.2.2.2.1)) p.2.2.1 + 1)).all
        (fun n ↦ !(seqEqTarget p.1 n))) := by
    have hRel : PrimrecRel (fun (n : ℕ) (p : HypergeometricInput × UnbalQuadWitness) ↦
        seqEqTarget p.1 n = false) :=
      Primrec.eq.comp (primrec₂_seqEqTarget.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const false)
    exact (PrimrecPred.decide ((PrimrecRel.forall_mem_list hRel).comp
      (Primrec.list_range.comp (Primrec.succ.comp hB)) Primrec.id)).of_eq
      fun p ↦ by apply Bool.eq_iff_iff.mpr; simp [List.all_eq_true]
  unfold unbalancedQuadCheck
  exact primrec₂_bool_and.comp
    (primrec₂_bool_and.comp
      (primrec₂_bool_and.comp
        (primrec₂_bool_and.comp
          (primrec₂_bool_and.comp
            (primrec₂_bool_and.comp
              (primrec₂_bool_and.comp
                (primrec₂_bool_and.comp
                  (primrec₂_bool_and.comp
                    (primrec₂_bool_and.comp hb1 hb2) hb3) hb4) hb5) hb6) hb7) hb8) hb9)
      hb10) hb11

/-- `unbalancedQuadCert` is primitive recursive. -/
theorem primrec₂_unbalancedQuadCert : Primrec₂ unbalancedQuadCert := by
  change Primrec (fun p : HypergeometricInput × ℕ ↦ unbalancedQuadCert p.1 p.2)
  unfold unbalancedQuadCert
  have hdec : Primrec (fun p : HypergeometricInput × ℕ ↦
      Encodable.decode (α := UnbalQuadWitness) p.2) :=
    (Primrec.decode (α := UnbalQuadWitness)).comp Primrec.snd
  exact (Primrec.option_casesOn hdec (Primrec.const false)
    (Primrec.to₂ (primrec₂_unbalancedQuadCheck.comp (Primrec.fst.comp Primrec.fst)
      Primrec.snd))).of_eq
    fun ⟨inst, c⟩ ↦ by cases Encodable.decode (α := UnbalQuadWitness) c <;> rfl

private lemma seq_ne_target_of_factorization_ne {inst : HypergeometricInput}
    (hv : inst.IsValid) (hu0 : inst.u₀ ≠ 0) (ht : inst.t ≠ 0)
    (hg : ∀ k : ℕ, 0 < k → inst.g.eval (k : ℤ) ≠ 0) {n p : ℕ} (_hp : p.Prime)
    (hp_big : max (max inst.u₀.num.natAbs inst.u₀.den)
      (max inst.t.num.natAbs inst.t.den) < p)
    (hfac_ne : (monicSeq inst.f n).natAbs.factorization p ≠
      (monicSeq inst.g n).natAbs.factorization p) :
    inst.seq n ≠ inst.t := by
  intro heq
  rw [HypergeometricInput.seq_eq_u₀_mul_monicSeq_div] at heq
  have hf_ne : monicSeq inst.f n ≠ 0 := by
    rw [monicSeq_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ hv.eval_ne_zero k
  have hg_ne : monicSeq inst.g n ≠ 0 := by
    rw [monicSeq_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k hk ↦ hg k (Finset.mem_Icc.mp hk).1
  have hfq : (monicSeq inst.f n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hf_ne
  have hu0d : (inst.u₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.u₀.den_nz
  have htd : (inst.t.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr inst.t.den_nz
  rw [← Rat.num_div_den inst.u₀, ← Rat.num_div_den inst.t] at heq
  have hmul_q : ((inst.u₀.num * (inst.t.den : ℤ) * monicSeq inst.g n : ℤ) : ℚ) =
      ((inst.t.num * (inst.u₀.den : ℤ) * monicSeq inst.f n : ℤ) : ℚ) := by
    push_cast
    have h1 := congrArg (fun x : ℚ ↦ x * (inst.u₀.den : ℚ) * (inst.t.den : ℚ) *
      (monicSeq inst.f n : ℚ)) heq
    field_simp [hu0d, htd, hfq] at h1
    linarith
  have hmul_z : inst.u₀.num * (inst.t.den : ℤ) * monicSeq inst.g n =
      inst.t.num * (inst.u₀.den : ℤ) * monicSeq inst.f n := by exact_mod_cast hmul_q
  have hmul_n : inst.u₀.num.natAbs * inst.t.den * (monicSeq inst.g n).natAbs =
      inst.t.num.natAbs * inst.u₀.den * (monicSeq inst.f n).natAbs := by
    have h := congrArg Int.natAbs hmul_z
    simpa [Int.natAbs_mul] using h
  have hu0n_pos : 0 < inst.u₀.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hu0)
  have htn_pos : 0 < inst.t.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ht)
  have hndvd : ∀ m : ℕ, 0 < m → m < p → m.factorization p = 0 := fun m hm hlt ↦
    Nat.factorization_eq_zero_of_not_dvd (fun hd ↦ by have := Nat.le_of_dvd hm hd; omega)
  have hfac := congrArg (fun k : ℕ ↦ k.factorization p) hmul_n
  rw [Nat.factorization_mul (Nat.mul_ne_zero hu0n_pos.ne' inst.t.den_nz)
    (Int.natAbs_ne_zero.mpr hg_ne),
    Nat.factorization_mul hu0n_pos.ne' inst.t.den_nz,
    Nat.factorization_mul (Nat.mul_ne_zero htn_pos.ne' inst.u₀.den_nz)
      (Int.natAbs_ne_zero.mpr hf_ne),
    Nat.factorization_mul htn_pos.ne' inst.u₀.den_nz] at hfac
  simp only [Finsupp.add_apply] at hfac
  rw [hndvd _ hu0n_pos (by omega), hndvd _ inst.t.pos (by omega),
    hndvd _ htn_pos (by omega), hndvd _ inst.u₀.pos (by omega)] at hfac
  omega

private lemma exists_mem_dvd_quadProd {β : ℤ} {a b : ℚ} {c d n p : ℕ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ quadProd (-β) a b c d n) :
    ∃ k ∈ intervalAP a b c d n, p ∣ ((k : ℤ) ^ 2 + (-β)).natAbs := by
  have hp_abs : p ∣ (quadProd (-β) a b c d n).natAbs := Int.natCast_dvd.mp hdvd
  rw [quadProd_natAbs_eq_prod] at hp_abs
  suffices ∀ s : Finset ℕ, p ∣ ∏ k ∈ s, ((k : ℤ) ^ 2 + (-β)).natAbs →
      ∃ k ∈ s, p ∣ ((k : ℤ) ^ 2 + (-β)).natAbs from this _ hp_abs
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro h1
    have h2 := hp.two_le
    exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx]
    intro hmul
    rcases hp.dvd_mul.mp hmul with h1 | h2
    · exact ⟨x, Finset.mem_insert_self x t, h1⟩
    · rcases ih h2 with ⟨k, hk, hkd⟩
      exact ⟨k, Finset.mem_insert_of_mem hk, hkd⟩

/-- Soundness of `unbalancedQuadCert`: any accepted witness refutes `inst.HasTarget`. -/
theorem unbalancedQuadCert_sound {inst : HypergeometricInput} {c : ℕ}
    (hv : inst.IsValid) (hc : unbalancedQuadCert inst c = true) : ¬ inst.HasTarget := by
  unfold unbalancedQuadCert at hc
  cases hdec : Encodable.decode (α := UnbalQuadWitness) c with
  | none => rw [hdec] at hc; exact Bool.noConfusion hc
  | some w =>
    rw [hdec] at hc
    rcases w with ⟨β, N, rootsF, rootsG, a₀, b₀⟩
    unfold unbalancedQuadCheck at hc
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hc
    rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu0_ne, ht_ne⟩, hnsq⟩, hkron⟩, hfacF⟩, hfacG⟩, hnoall⟩,
      ha₀_ge1⟩, hb₀_max⟩, hunbal⟩, hnohit⟩
    have hu0 : inst.u₀ ≠ 0 := Rat.num_ne_zero.mp hu0_ne
    have ht : inst.t ≠ 0 := Rat.num_ne_zero.mp ht_ne
    have hβ : ¬ IsSquare β := (isNotSquareInt_eq_true_iff β).mp hnsq
    have hfacF' := (quadPolyRootsCheck_eq_true_iff β rootsF inst.f).mp hfacF
    have hfacG' := (quadPolyRootsCheck_eq_true_iff β rootsG inst.g).mp hfacG
    have hnoF : ∀ ab ∈ rootsF, ¬ (ab.1 = 0 ∧ 0 < ab.2) := fun ab hab ⟨h1, h2⟩ ↦ by
      have h := hnoall ab (List.mem_append_left _ hab); simp [h1, h2] at h
    have hnoG : ∀ ab ∈ rootsG, ¬ (ab.1 = 0 ∧ 0 < ab.2) := fun ab hab ⟨h1, h2⟩ ↦ by
      have h := hnoall ab (List.mem_append_right _ hab); simp [h1, h2] at h
    have hb₀F : ∀ ab ∈ rootsF, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀ := fun ab hab h1 ↦
      (hb₀_max ab (List.mem_append_left _ hab)).resolve_left (by simp [h1])
    have hb₀G : ∀ ab ∈ rootsG, ab.1 = (a₀ : ℤ) → ab.2 ≤ b₀ := fun ab hab h1 ↦
      (hb₀_max ab (List.mem_append_right _ hab)).resolve_left (by simp [h1])
    set M := quadCoordBound β (rootsF ++ rootsG)
    have hM_spec := quadCoordBound_spec β (rootsF ++ rootsG)
    have hM1 : 1 ≤ M := hM_spec.1
    have hcoordF := fun ab hab ↦ hM_spec.2 ab (List.mem_append_left _ hab)
    have hcoordG := fun ab hab ↦ hM_spec.2 ab (List.mem_append_right _ hab)
    have hg_pos_nz : ∀ k : ℕ, 0 < k → inst.g.eval (k : ℤ) ≠ 0 := by
      intro k hk h0
      set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
      have hmap : (inst.g.map (algebraMap ℤ A)).eval (algebraMap ℤ A (k : ℤ)) = 0 := by
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, h0, map_zero]
      rw [hfacG', Polynomial.eval_list_prod] at hmap
      have : Fact (¬ IsSquare β) := ⟨hβ⟩
      have hK := congrArg (quadIntToRat β) hmap
      rw [map_zero, map_list_prod, List.prod_eq_zero_iff] at hK
      rcases List.mem_map.mp hK with ⟨y, hy, hy0⟩
      rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
      rcases List.mem_map.mp hq with ⟨ab, hab, rfl⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, map_sub] at hy0
      have heq := quadIntToRat_injective β (sub_eq_zero.mp hy0)
      have him := congrArg QuadraticAlgebra.im heq
      have hre := congrArg QuadraticAlgebra.re heq
      simp only [A, eq_intCast, QuadraticAlgebra.re_intCast, QuadraticAlgebra.im_intCast,
        quadToAlg_re, quadToAlg_im, Int.cast_id] at him hre
      exact hnoG ab hab ⟨him.symm, by omega⟩
    set B := quadUnbalThreshold inst β a₀ M N
    intro htar
    rcases (HypergeometricInput.hasTarget_iff inst).mp htar with ⟨n, hseq⟩
    by_cases hn_le : n ≤ B
    · have hfalse := hnohit n (List.mem_range.mpr (by omega))
      have htrue : seqEqTarget inst n = true := (seqEqTarget_eq_true_iff hv n).mpr hseq
      rw [htrue] at hfalse
      exact Bool.noConfusion hfalse
    · push Not at hn_le
      -- n > B: obtain prime p > 3 M n and θ' satisfying (P1)-(P3) via effective Theorem 5!
      have hmod4_iff : intModNat (β - 1) 4 = 0 ↔ β % 4 = 1 :=
        intModNat_sub_one_four_iff β
      have hn_4M : 4 * M * (a₀ + 1) < n :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hn_le
      have hn_a0 : (2 * a₀ + 1) * (3 * a₀ + 2) < n :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hn_le
      have hn_p0 : max (max inst.u₀.num.natAbs inst.u₀.den)
          (max inst.t.num.natAbs inst.t.den) < n :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hn_le
      have hn1 : 1 ≤ n := by nlinarith
      have hnegneg : ¬ IsSquare (-(-β)) := by simpa using hβ
      have hkron' : kroneckerL1Cert (-(-β)) N = true := by simpa using hkron
      -- Extract (p, θ') uniformly across β % 4 = 1 and β % 4 ≠ 1!
      have hex_p_θ : ∃ (p θ' : ℕ), p.Prime ∧ 3 * M * n < p ∧
          (3 * a₀ + 1) * θ' ≤ 3 * n ∧ 3 * n ≤ (3 * a₀ + 2) * θ' ∧
          ((θ' : ZMod p) ^ 2) =
            ((quadRingParam β).1 : ZMod p) + ((quadRingParam β).2 : ZMod p) * (θ' : ZMod p) := by
        by_cases h4 : β % 4 = 1
        · set a : ℚ := (12 : ℚ) / (6 * (a₀ : ℚ) + 3)
          set b : ℚ := (6 : ℚ) / (3 * (a₀ : ℚ) + 1)
          have ha_nn : 0 ≤ a := by positivity
          have ha0_q : (1 : ℚ) ≤ (a₀ : ℚ) := by exact_mod_cast ha₀_ge1
          have hba_eq : b - a = 2 / ((3 * (a₀ : ℚ) + 1) * (2 * (a₀ : ℚ) + 1)) := by
            simp only [a, b]
            field_simp [show (6 * (a₀ : ℚ) + 3) ≠ 0 by linarith,
              show (3 * (a₀ : ℚ) + 1) ≠ 0 by linarith,
              show (2 * (a₀ : ℚ) + 1) ≠ 0 by linarith]
            ring
          have hab : a < b := by
            rw [← sub_pos, hba_eq]; positivity
          have hcb : ⌈b⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
            simp only [b, Nat.cast_ofNat]; rw [div_le_iff₀ (by linarith)]; linarith)
          have hcba : ⌈b - a⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
            have : b - a ≤ b := by linarith
            exact le_trans this (Nat.ceil_le.mp hcb))
          have hcinvb : ⌈(b⁻¹ : ℚ)⌉₊ ≤ a₀ + 1 := Nat.ceil_le.mpr (by
            simp only [b, inv_div]; rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
          have hcinvba : ⌈((b - a)⁻¹ : ℚ)⌉₊ ≤ (3 * a₀ + 2) ^ 2 := Nat.ceil_le.mpr (by
            rw [hba_eq, inv_div, div_le_iff₀ (by norm_num)]
            push_cast; nlinarith)
          have hB_le : bigPrimesThresholdNat (-β) a b 2 1 (3 * M) N ≤ B := by
            have h1 := bigPrimesThresholdNat_le_bigPrimesBoundNat (β := -β) (c := 2) (d := 1)
              (M := 3 * M) (N := N) hcb hcba hcinvb hcinvba
            rw [Int.natAbs_neg] at h1
            have h2 : bigPrimesBoundNat β.natAbs 2 1 (3 * M) N 2 2 (a₀ + 1) ((3 * a₀ + 2) ^ 2) ≤
                B := by
              simp only [B, quadUnbalThreshold, hmod4_iff.mpr h4, ↓reduceIte]
              exact le_trans (le_max_left _ _) (le_max_left _ _)
            exact le_trans h1 h2
          obtain ⟨p, hp, hp_gt, hp_dvd⟩ := theo_bigprimespolyT_effective hnegneg ha_nn hab
            (by decide : 1 ≤ 2) hkron' (lt_of_le_of_lt hB_le hn_le) (d := 1) (M := 3 * M)
          obtain ⟨k₀, hk₀_mem, hk₀_dvd⟩ := exists_mem_dvd_quadProd hp hp_dvd
          rcases (mem_intervalAP_iff (le_trans ha_nn hab.le)).mp hk₀_mem with
            ⟨hlo_q, hhi_q, θ', rfl⟩
          refine ⟨p, θ', hp, hp_gt, ?_, ?_, ?_⟩
          · -- (3 a₀ + 1) * θ' ≤ 3 * n from 2 θ' + 1 ≤ 6 n / (3 a₀ + 1)
            have hmul : ((2 * θ' + 1 : ℕ) : ℚ) * (3 * (a₀ : ℚ) + 1) ≤ 6 * (n : ℚ) := by
              simp only [b] at hhi_q
              rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hhi_q
              exact hhi_q
            have hq : (((3 * a₀ + 1) * θ' : ℕ) : ℚ) ≤ ((3 * n : ℕ) : ℚ) := by
              push_cast at hmul ⊢; nlinarith
            exact_mod_cast hq
          · -- 3 * n ≤ (3 a₀ + 2) * θ' from 12 n / (6 a₀ + 3) ≤ 2 θ' + 1 and n > (2a₀+1)(3a₀+2)
            have hmul : 12 * (n : ℚ) ≤ ((2 * θ' + 1 : ℕ) : ℚ) * (6 * (a₀ : ℚ) + 3) := by
              simp only [a] at hlo_q
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hlo_q
              exact hlo_q
            have hn_big_q : ((2 * a₀ + 1) * (3 * a₀ + 2) : ℚ) < (n : ℚ) := by
              exact_mod_cast hn_a0
            have hnat : ((3 * n : ℕ) : ℚ) ≤ (((3 * a₀ + 2) * θ' : ℕ) : ℚ) := by
              push_cast at hmul hn_big_q ⊢
              nlinarith
            exact_mod_cast hnat
          · -- (P1): p ∣ (2 θ' + 1)^2 - β and p ≠ 2 ⇒ θ'^2 = (β - 1)/4 - θ' in ZMod p
            have : Fact p.Prime := ⟨hp⟩
            have hp_ne2 : (2 : ZMod p) ≠ 0 := by
              intro h0
              have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
              have hle2 := Nat.le_of_dvd (by decide) hd2
              nlinarith
            have h4_ne0 : (4 : ZMod p) ≠ 0 := by
              have : (4 : ZMod p) = 2 * 2 := by norm_num
              rw [this]; exact mul_ne_zero hp_ne2 hp_ne2
            have hz : (p : ℤ) ∣ (((2 * θ' + 1 : ℕ) : ℤ) ^ 2 + (-β)) :=
              Int.natCast_dvd.mpr hk₀_dvd
            have hmod0 : ((((2 * θ' + 1 : ℕ) : ℤ) ^ 2 - β : ℤ) : ZMod p) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz
              simpa [sub_eq_add_neg] using this
            have h4div : (β : ℤ) = 4 * ((β - 1) / 4) + 1 := by omega
            have h4mul : (4 : ZMod p) * ((θ' : ZMod p) ^ 2 + (θ' : ZMod p) -
                (((β - 1) / 4 : ℤ) : ZMod p)) = 0 := by
              have hcast : (β : ZMod p) = 4 * (((β - 1) / 4 : ℤ) : ZMod p) + 1 := by
                have := congrArg (Int.cast : ℤ → ZMod p) h4div
                simpa using this
              push_cast at hmod0
              rw [hcast] at hmod0
              linear_combination hmod0
            have hzero := (mul_eq_zero.mp h4mul).resolve_left h4_ne0
            rw [quadRingParam_of_mod_four_eq_one h4]
            push_cast
            linear_combination hzero
        · set a : ℚ := (3 : ℚ) / (3 * (a₀ : ℚ) + 2)
          set b : ℚ := (3 : ℚ) / (3 * (a₀ : ℚ) + 1)
          have ha_nn : 0 ≤ a := by positivity
          have ha0_q : (1 : ℚ) ≤ (a₀ : ℚ) := by exact_mod_cast ha₀_ge1
          have hba_eq : b - a = 3 / ((3 * (a₀ : ℚ) + 1) * (3 * (a₀ : ℚ) + 2)) := by
            simp only [a, b]
            field_simp [show (3 * (a₀ : ℚ) + 2) ≠ 0 by linarith,
              show (3 * (a₀ : ℚ) + 1) ≠ 0 by linarith]
            ring
          have hab : a < b := by rw [← sub_pos, hba_eq]; positivity
          have hcb : ⌈b⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
            simp only [b, Nat.cast_ofNat]; rw [div_le_iff₀ (by linarith)]; linarith)
          have hcba : ⌈b - a⌉₊ ≤ 2 := Nat.ceil_le.mpr (by
            have : b - a ≤ b := by linarith
            exact le_trans this (Nat.ceil_le.mp hcb))
          have hcinvb : ⌈(b⁻¹ : ℚ)⌉₊ ≤ a₀ + 1 := Nat.ceil_le.mpr (by
            simp only [b, inv_div]; rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
          have hcinvba : ⌈((b - a)⁻¹ : ℚ)⌉₊ ≤ (3 * a₀ + 2) ^ 2 := Nat.ceil_le.mpr (by
            rw [hba_eq, inv_div, div_le_iff₀ (by norm_num)]
            push_cast; nlinarith)
          have hB_le : bigPrimesThresholdNat (-β) a b 1 0 (3 * M) N ≤ B := by
            have h1 := bigPrimesThresholdNat_le_bigPrimesBoundNat (β := -β) (c := 1) (d := 0)
              (M := 3 * M) (N := N) hcb hcba hcinvb hcinvba
            rw [Int.natAbs_neg] at h1
            have h2 : bigPrimesBoundNat β.natAbs 1 0 (3 * M) N 2 2 (a₀ + 1) ((3 * a₀ + 2) ^ 2) ≤
                B := by
              simp only [B, quadUnbalThreshold, mt hmod4_iff.mp h4, ↓reduceIte]
              exact le_trans (le_max_left _ _) (le_max_left _ _)
            exact le_trans h1 h2
          obtain ⟨p, hp, hp_gt, hp_dvd⟩ := theo_bigprimespolyT_effective hnegneg ha_nn hab
            le_rfl hkron' (lt_of_le_of_lt hB_le hn_le) (d := 0) (M := 3 * M)
          obtain ⟨θ', hθ'_mem, hθ'_dvd⟩ := exists_mem_dvd_quadProd hp hp_dvd
          rcases (mem_intervalAP_iff (le_trans ha_nn hab.le)).mp hθ'_mem with
            ⟨hlo_q, hhi_q, _⟩
          refine ⟨p, θ', hp, hp_gt, ?_, ?_, ?_⟩
          · have hmul : (θ' : ℚ) * (3 * (a₀ : ℚ) + 1) ≤ 3 * (n : ℚ) := by
              simp only [b] at hhi_q
              rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at hhi_q
              exact hhi_q
            have hnat : (((3 * a₀ + 1) * θ' : ℕ) : ℚ) ≤ ((3 * n : ℕ) : ℚ) := by
              push_cast; linarith
            exact_mod_cast hnat
          · have hmul : 3 * (n : ℚ) ≤ (θ' : ℚ) * (3 * (a₀ : ℚ) + 2) := by
              simp only [a] at hlo_q
              rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at hlo_q
              exact hlo_q
            have hnat : ((3 * n : ℕ) : ℚ) ≤ (((3 * a₀ + 2) * θ' : ℕ) : ℚ) := by
              push_cast; linarith
            exact_mod_cast hnat
          · have hz : (p : ℤ) ∣ ((θ' : ℤ) ^ 2 + (-β)) := Int.natCast_dvd.mpr hθ'_dvd
            have hmod0 : (((θ' : ℤ) ^ 2 - β : ℤ) : ZMod p) = 0 := by
              have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hz
              simpa [sub_eq_add_neg] using this
            rw [quadRingParam_of_mod_four_ne_one h4]
            push_cast at hmod0 ⊢
            linear_combination hmod0
      obtain ⟨p, θ', hp, hp_gt, hineq1, hineq2, hP1⟩ := hex_p_θ
      have hθ_lo : 3 * M < θ' := by
        have h1 : 3 * (3 * M * (a₀ + 1)) < 3 * n := by nlinarith
        have h2 : (3 * a₀ + 2) * θ' ≤ 3 * (a₀ + 1) * θ' := by nlinarith
        nlinarith
      have hθ_hi : 4 * M * θ' ≤ p := by
        have h1 : 4 * θ' ≤ (3 * a₀ + 1) * θ' := by nlinarith
        have h2 : 4 * M * θ' ≤ 3 * M * n := by nlinarith
        omega
      have hfac_ne := unbalanced_valuation_ne_zero hβ hfacF' hfacG' hnoF hnoG hM1 ha₀_ge1 hn1 hp
        hθ_lo hθ_hi hp_gt hineq1 hineq2 hcoordF hcoordG hb₀F hb₀G hunbal hP1
      have hp_p0 : max (max inst.u₀.num.natAbs inst.u₀.den)
          (max inst.t.num.natAbs inst.t.den) < p := by
        have : n < p := by nlinarith
        omega
      exact seq_ne_target_of_factorization_ne hv hu0 ht hg_pos_nz hp hp_p0 hfac_ne hseq

/-- Completeness of `unbalancedQuadCert`: any valid quasi-standard unbalanced quadratic-split
instance with `¬ inst.HasTarget` admits an accepted `unbalancedQuadCert` witness. -/
theorem unbalancedQuadCert_complete {inst : HypergeometricInput}
    (hv : inst.IsValid) (hqs : inst.IsQuasiStandard) (hno : ¬ inst.HasTarget)
    {β : ℤ} (hβ : ¬ IsSquare β) {rootsF rootsG : List (ℤ × ℤ)}
    (hf : inst.f.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsF.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hg : inst.g.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
      (rootsG.map fun ab ↦ X - C (quadToAlg β ab)).prod)
    (hnoF : ∀ ab ∈ rootsF, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    (hnoG : ∀ ab ∈ rootsG, ¬ (ab.1 = 0 ∧ 0 < ab.2))
    (hlen : rootsF.length = rootsG.length)
    (hunbal : ∃ a : ℤ, ¬ IsClassBalanced rootsF rootsG a) :
    ∃ c : ℕ, unbalancedQuadCert inst c = true := by
  obtain ⟨a₀, b₀, ha₀_ge1, hb₀_max, hcnt_ne⟩ :=
    unbalanced_exists_least_class hβ hf hg hlen hunbal
  obtain ⟨N, hkron⟩ := exists_kroneckerL1Cert (by simpa using hβ : ¬ IsSquare (-(-β)))
  rw [neg_neg] at hkron
  set w : UnbalQuadWitness := (β, N, rootsF, rootsG, a₀, b₀)
  refine ⟨Encodable.encode w, ?_⟩
  unfold unbalancedQuadCert
  rw [Encodable.encodek]
  unfold unbalancedQuadCheck
  simp only [w, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  rcases (HypergeometricInput.isQuasiStandard_iff inst).mp hqs with ⟨hu0, ht, _, _, _⟩
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨Rat.num_ne_zero.mpr hu0, Rat.num_ne_zero.mpr ht⟩,
    (isNotSquareInt_eq_true_iff β).mpr hβ⟩, hkron⟩,
    (quadPolyRootsCheck_eq_true_iff β rootsF inst.f).mpr hf⟩,
    (quadPolyRootsCheck_eq_true_iff β rootsG inst.g).mpr hg⟩,
    fun ab hab ↦ ?_⟩, ha₀_ge1⟩, fun ab hab ↦ ?_⟩, hcnt_ne⟩, fun n _ ↦ ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    rcases List.mem_append.mp hab with hF | hG
    · exact hnoF ab hF htrue
    · exact hnoG ab hG htrue
  · by_cases h1 : ab.1 = (a₀ : ℤ)
    · exact Or.inr (hb₀_max ab hab h1)
    · exact Or.inl (by simp [h1])
  · apply Bool.eq_false_iff.mpr
    intro htrue
    exact hno ((HypergeometricInput.hasTarget_iff inst).mpr
      ⟨n, (seqEqTarget_eq_true_iff hv n).mp htrue⟩)

/-! ### Part 3: Theorem 13 (`theo-decide-quad`) -/

/-- **Theorem 13 (`theo-decide-quad`, `main.tex:767-773`)**: the Membership Problem for valid
hypergeometric recurrences is partial-recursively decidable whenever `f, g ∈ ℤ[X]` are both monic
and split completely over a quadratic extension `K` of `ℚ`. -/
theorem theo_decide_quad :
    IsDecidableOn
      (fun inst : HypergeometricInput ↦ inst.IsValid ∧ IsMonicQuadraticSplit inst.f inst.g)
      HypergeometricInput.HasTarget := by
  let cert : HypergeometricInput → ℕ → Bool := fun inst c ↦
    nonStdCert inst c || balancedRatFunCert inst c || unbalancedQuadCert inst c
  refine isDecidableOn_of_refutation_certificate cert
    (primrec₂_bool_or.comp (primrec₂_bool_or.comp primrec₂_nonStdCert primrec₂_balancedRatFunCert)
      primrec₂_unbalancedQuadCert) ?_ ?_
  · intro inst c hv hc
    simp only [cert, Bool.or_eq_true] at hc
    rcases hc with (h1 | h2) | h3
    · exact nonStdCert_sound inst c hv h1
    · exact balancedRatFunCert_sound hv h2
    · exact unbalancedQuadCert_sound hv h3
  · intro inst hv hquad hno
    by_cases hqs : inst.IsQuasiStandard
    · rcases (isMonicQuadraticSplit_iff inst.f inst.g).mp hquad with
        ⟨hf_monic, hg_monic, K, hK_deg, hf_sp, hg_sp⟩
      rcases (HypergeometricInput.isQuasiStandard_iff inst).mp hqs with
        ⟨_, _, hg_pos_nz, hdeg_eq, _⟩
      obtain ⟨β, hsf, hβ, ⟨e⟩⟩ := exists_quadraticAlgebra_equiv_of_finrank_two K hK_deg
      have : Fact (¬ IsSquare β) := ⟨hβ⟩
      have hmap_e : ∀ h : ℤ[X],
          (h.map (Int.castRingHom K)).map e.toRingHom =
            h.map (Int.castRingHom (QuadraticAlgebra ℚ (β : ℚ) 0)) := by
        intro h; rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
      have hf_sp' : (inst.f.map (Int.castRingHom (QuadraticAlgebra ℚ (β : ℚ) 0))).Splits := by
        rw [← hmap_e inst.f]; exact hf_sp.map e.toRingHom
      have hg_sp' : (inst.g.map (Int.castRingHom (QuadraticAlgebra ℚ (β : ℚ) 0))).Splits := by
        rw [← hmap_e inst.g]; exact hg_sp.map e.toRingHom
      obtain ⟨rootsF, hfacF⟩ := extract_quad_roots hsf hf_monic hf_sp'
      obtain ⟨rootsG, hfacG⟩ := extract_quad_roots hsf hg_monic hg_sp'
      have hno_root : ∀ (h : ℤ[X]) (roots : List (ℤ × ℤ)),
          h.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
            (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod →
          (∀ k : ℕ, 0 < k → h.eval (k : ℤ) ≠ 0) →
          ∀ ab ∈ roots, ¬ (ab.1 = 0 ∧ 0 < ab.2) := by
        intro h roots hfac hnz ab hab ⟨h1, h2⟩
        set A := QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2
        set k : ℕ := ab.2.toNat
        have hk : (k : ℤ) = ab.2 := Int.toNat_of_nonneg (by omega)
        have hkz : quadToAlg β ab = algebraMap ℤ A (k : ℤ) := by
          ext
          · simp [A, quadToAlg_re, eq_intCast, hk]
          · simp [A, quadToAlg_im, h1]
        have hev0 : (h.map (algebraMap ℤ A)).eval (algebraMap ℤ A (k : ℤ)) = 0 := by
          rw [hfac, Polynomial.eval_list_prod]
          refine List.prod_eq_zero (List.mem_map.mpr ⟨X - C (quadToAlg β ab),
            List.mem_map.mpr ⟨ab, hab, rfl⟩, by simp [hkz]⟩)
        rw [Polynomial.eval_map, Polynomial.eval₂_at_apply] at hev0
        have hinj : Function.Injective (algebraMap ℤ A) := fun x y heq ↦ by
          simpa only [A, eq_intCast, QuadraticAlgebra.re_intCast, Int.cast_id] using
            congrArg QuadraticAlgebra.re heq
        exact hnz k (by omega) (hinj (by simpa using hev0))
      have hnoF := hno_root inst.f rootsF hfacF (fun k _ ↦ hv.eval_ne_zero k)
      have hnoG := hno_root inst.g rootsG hfacG hg_pos_nz
      have hdeg_len : ∀ (h : ℤ[X]) (roots : List (ℤ × ℤ)), h.Monic →
          h.map (algebraMap ℤ (QuadraticAlgebra ℤ (quadRingParam β).1 (quadRingParam β).2)) =
            (roots.map fun ab ↦ X - C (quadToAlg β ab)).prod →
          roots.length = h.natDegree := by
        intro h roots hmon hfac
        have hK := congrArg (Polynomial.map (quadIntToRat β)) hfac
        rw [Polynomial.map_map, Polynomial.map_list_prod, List.map_map] at hK
        have hd1 : (h.map ((quadIntToRat β).comp (algebraMap ℤ _))).natDegree = h.natDegree :=
          hmon.natDegree_map _
        have hd2 : ∀ L : List (ℤ × ℤ),
            ((L.map fun ab ↦ (X - C (quadToAlg β ab)).map (quadIntToRat β)).prod).Monic ∧
            ((L.map fun ab ↦ (X - C (quadToAlg β ab)).map (quadIntToRat β)).prod).natDegree =
              L.length := by
          intro L
          induction L with
          | nil => simp [Polynomial.monic_one]
          | cons ab rest ih =>
            simp only [List.map_cons, List.prod_cons, List.length_cons]
            have hm1 : ((X - C (quadToAlg β ab)).map (quadIntToRat β)).Monic := by
              simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
                Polynomial.monic_X_sub_C]
            have hdX : ((X - C (quadToAlg β ab)).map (quadIntToRat β)).natDegree = 1 := by
              simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
            refine ⟨hm1.mul ih.1, ?_⟩
            rw [Polynomial.natDegree_mul hm1.ne_zero ih.1.ne_zero, hdX, ih.2]
            omega
        have hK' : h.map ((quadIntToRat β).comp (algebraMap ℤ _)) =
            (roots.map fun ab ↦ (X - C (quadToAlg β ab)).map (quadIntToRat β)).prod := by
          simpa only [Function.comp_def] using hK
        rw [← (hd2 roots).2, ← hK', hd1]
      have hlen : rootsF.length = rootsG.length := by
        rw [hdeg_len inst.f rootsF hf_monic hfacF, hdeg_len inst.g rootsG hg_monic hfacG, hdeg_eq]
      by_cases hbal : ∀ a : ℤ, IsClassBalanced rootsF rootsG a
      · obtain ⟨P, Q, hQne, hQnz, hPQ0, hid⟩ :=
          balanced_exists_poly_pair hβ hfacF hfacG hnoF hnoG hbal
        obtain ⟨c, hc⟩ := balancedRatFunCert_complete hv hno hQne hQnz hPQ0 hid
        exact ⟨c, by simp [cert, hc]⟩
      · push Not at hbal
        obtain ⟨c, hc⟩ :=
          unbalancedQuadCert_complete hv hqs hno hβ hfacF hfacG hnoF hnoG hlen hbal
        exact ⟨c, by simp [cert, hc]⟩
    · obtain ⟨c, hc⟩ := nonStdCert_complete inst hv hno hqs
      exact ⟨c, by simp [cert, hc]⟩

end Papers.arxiv_2303_09204

