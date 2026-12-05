module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nobutaka Nakazono, "Higher-order
   generalizations of the $A_6^{(1)}$- and $A_4^{(1)}$-surface type $q$-Painlev\'e equations",
   arXiv:2304.03467 (v1), https://arxiv.org/abs/2304.03467v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Higher-Order $q$-Painlev\'e Systems of $A_6^{(1)}$- and $A_4^{(1)}$-Surface Type: Core Definitions

This module establishes the foundational definitions and $N = 1$ reductions for the higher-order
$q$-Painlev\'e systems $q\mathrm{P}^{(2N)}(A_6^{(1)})$ and $q\mathrm{P}^{(2N)}(A_4^{(1)})$
studied in Nakazono (`arXiv:2304.03467v1`), together with a general birational automorphism
constructor on multivariate rational function fields.

## Main declarations

- `Papers.arxiv_2304_03467.RatFun`: multivariate rational function field
  `FractionRing (MvPolynomial ι K)` over a field `K`.
- `Papers.arxiv_2304_03467.mvPolynomial_ne_zero_of_eval_ne_zero`,
  `Papers.arxiv_2304_03467.algebraMap_mvPolynomial_ne_zero`: non-vanishing criteria in
  `MvPolynomial ι K` and `RatFun K ι` via point evaluation.
- `Papers.arxiv_2304_03467.algebraicIndependent_of_ratInv`,
  `Papers.arxiv_2304_03467.algEquivOfRatInv`,
  `Papers.arxiv_2304_03467.algEquivOfRatInv_fractionRingX`,
  `Papers.arxiv_2304_03467.algEquivOfRatInv_algebraMap`,
  `Papers.arxiv_2304_03467.algEquivOfRatInv_symm_fractionRingX`,
  `Papers.arxiv_2304_03467.algEquivOfRatInv_eq_iff`,
  `Papers.arxiv_2304_03467.ratFunAlgEquiv_ext`,
  `Papers.arxiv_2304_03467.algEquivOfRatInvolutive`,
  `Papers.arxiv_2304_03467.algEquivOfRatInvolutive_eq_algEquivOfRatInv`: birational
  $K$-automorphism constructor on `RatFun K ι` from explicit rational inverse formulas, and
  its involutive specialization.
- `Papers.arxiv_2304_03467.IsQP2NA6Step`, `Papers.arxiv_2304_03467.isQP2NA6Step_iff`,
  `Papers.arxiv_2304_03467.IsQP2NA6Solution`,
  `Papers.arxiv_2304_03467.isQP2NA6Solution_iff`,
  `Papers.arxiv_2304_03467.IsQPII`, `Papers.arxiv_2304_03467.isQPII_iff`,
  `Papers.arxiv_2304_03467.qp2NA6_one_iff_qpII`,
  `Papers.arxiv_2304_03467.qp2NA6_one_iff_qpII_of_eq`,
  `Papers.arxiv_2304_03467.qpII_of_qp2NA6_one`,
  `Papers.arxiv_2304_03467.exists_qp2NA6_one_of_qpII`,
  `Papers.arxiv_2304_03467.qp2NA6_one_iff_qpII_ne_zero`,
  `Papers.arxiv_2304_03467.exists_qp2NA6_one_of_qpII_ne_zero`,
  `Papers.arxiv_2304_03467.qp2NA6_one_step_nonvacuous_rat`,
  `Papers.arxiv_2304_03467.qp2NA6_one_nonvacuous_isAlgClosed`: the $2N$-order system
  $q\mathrm{P}^{(2N)}(A_6^{(1)})$, the $A_6^{(1)}$-surface $q\mathrm{P}_{\mathrm{II}}$ equation,
  their global (`F₁ 0 ^ 2 + 1 = 0`) and punctured-domain (`t ≠ 0`) $N = 1$ equivalences, and
  rational and algebraically closed non-vacuity witnesses.
- `Papers.arxiv_2304_03467.cSignPow`, `Papers.arxiv_2304_03467.cSignPow_def`,
  `Papers.arxiv_2304_03467.IsQP2NA4Step`, `Papers.arxiv_2304_03467.isQP2NA4Step_iff`,
  `Papers.arxiv_2304_03467.IsQP2NA4Solution`,
  `Papers.arxiv_2304_03467.isQP2NA4Solution_iff`,
  `Papers.arxiv_2304_03467.IsQPV`, `Papers.arxiv_2304_03467.isQPV_iff`,
  `Papers.arxiv_2304_03467.IsQPVPrinted`, `Papers.arxiv_2304_03467.isQPVPrinted_iff`,
  `Papers.arxiv_2304_03467.qpV_of_qp2NA4_one`,
  `Papers.arxiv_2304_03467.erratum_intro_dPV_printed_false`: the $2N$-order system
  $q\mathrm{P}^{(2N)}(A_4^{(1)})$, the corrected and printed $A_4^{(1)}$-surface
  $q\mathrm{P}_{\mathrm{V}}$ equations, the $N = 1$ reduction theorem, and an explicit
  rational counterexample over `ℚ` to the printed first equation.

## Source correspondence

- `main.tex` (`arXiv:2304.03467v1`, Section 1
  `\label{Introduction}`):
  - `\label{eqn:intro_dP_even}`: `IsQP2NA6Step`, `IsQP2NA6Solution`.
  - `\label{eqn:intro_dPII}`: `IsQPII`, `qp2NA6_one_iff_qpII`, `qpII_of_qp2NA6_one`,
    `exists_qp2NA6_one_of_qpII`, `qp2NA6_one_iff_qpII_of_eq`, `qp2NA6_one_iff_qpII_ne_zero`,
    `exists_qp2NA6_one_of_qpII_ne_zero`, `qp2NA6_one_step_nonvacuous_rat`,
    `qp2NA6_one_nonvacuous_isAlgClosed`.
  - `\label{eqn:intro_dP_odd}`: `cSignPow`, `IsQP2NA4Step`, `IsQP2NA4Solution`.
  - `\label{eqn:intro_dPV}`: `IsQPV`, `IsQPVPrinted`, `qpV_of_qp2NA4_one`,
    `erratum_intro_dPV_printed_false`.

## Formalization notes

- In `arXiv:2304.03467v1` (`main.tex`, Equation
  `\eqref{eqn:intro_dPV}`, first subequation), the second factor in the numerator on the right-hand
  side is printed as $(p a_1^3 a_2^3 c^2 g_1 + 1)$, whereas under the change of variables
  $g_1, g_2$ from $q\mathrm{P}^{(2)}(A_4^{(1)})$ it is $(p a_1^3 a_2^3 c^2 g_2 + 1)$ (consistent
  with the $c \mapsto c^{-1}, g_1 \mapsto g_2, g_2 \mapsto \widetilde{g}_1$ shift symmetry relating
  the two subequations). `IsQPV` formalizes the corrected system (`qpV_of_qp2NA4_one`),
  `IsQPVPrinted` records the printed formula, and `erratum_intro_dPV_printed_false` exhibits an
  explicit rational witness over `ℚ` at $t = 1$ refuting `IsQPVPrinted`.
-/

public section

open PaperLib

namespace Papers.arxiv_2304_03467

section RationalFunctionAutomorphisms

/-- Multivariate rational function field `K(X_i)_{i ∈ ι}` over a field `K`. -/
abbrev RatFun (K ι : Type*) [Field K] :=
  FractionRing (MvPolynomial ι K)

/-- A multivariate polynomial is non-zero if its evaluation at some point `x : ι → K` is
non-zero. -/
lemma mvPolynomial_ne_zero_of_eval_ne_zero {K ι : Type*} [CommSemiring K]
    (P : MvPolynomial ι K) (x : ι → K) (hx : MvPolynomial.eval x P ≠ 0) :
    P ≠ 0 := by
  rintro rfl
  exact hx (map_zero _)

/-- The canonical image of a non-zero multivariate polynomial in `RatFun K ι` is non-zero. -/
lemma algebraMap_mvPolynomial_ne_zero {K ι : Type*} [Field K]
    (P : MvPolynomial ι K) (hP : P ≠ 0) :
    algebraMap (MvPolynomial ι K) (RatFun K ι) P ≠ 0 :=
  (map_ne_zero_iff _
    (IsFractionRing.injective (MvPolynomial ι K) (RatFun K ι))).mpr hP

private lemma adjoin_range_eq_top_of_ratInv {K ι : Type*} [Field K]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    IntermediateField.adjoin K (Set.range Y) = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_fractionRingX_eq_top K ι,
    IntermediateField.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  rw [← hPQ i]
  exact div_mem (MvPolynomial.aeval_mem_adjoin_range Y (P i))
    (MvPolynomial.aeval_mem_adjoin_range Y (Q i))

/-- Any family `Y : ι → RatFun K ι` indexed by a finite type `ι` whose polynomial ratios recover
the canonical generators `MvPolynomial.fractionRingX K ι` is algebraically independent over `K`. -/
lemma algebraicIndependent_of_ratInv {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    AlgebraicIndependent K Y := by
  have htop := adjoin_range_eq_top_of_ratInv Y P Q hPQ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range Y)) (RatFun K ι) := by
    refine ⟨fun f ↦ ?_⟩
    rcases eq_or_ne f 0 with rfl | hf
    · exact isAlgebraic_zero
    · have hmem : f ∈ IntermediateField.adjoin K (Set.range Y) :=
        htop ▸ IntermediateField.mem_top
      obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
      have hs0 : (⟨s, hs⟩ : Algebra.adjoin K (Set.range Y)) ≠ 0 := by
        intro h0
        have hs_eq : s = 0 := congrArg Subtype.val h0
        rw [hs_eq, div_zero] at hf
        exact hf rfl
      refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p ↦ p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_C,
          one_ne_zero, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
        exact hs0 h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change s * (r / s) - r = 0
        rw [mul_div_cancel₀ _ (fun h ↦ hs0 (Subtype.ext h)), sub_self]
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite K Y
    (by rw [MvPolynomial.trdeg_fractionRing, Cardinal.lift_lift])).1

/-- Constructs a `K`-algebra automorphism of `RatFun K ι` sending each canonical generator
`MvPolynomial.fractionRingX K ι i` to `Y i`, given an explicit rational inverse `P i / Q i` in
`Y`. -/
noncomputable def algEquivOfRatInv {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    RatFun K ι ≃ₐ[K] RatFun K ι :=
  let hind := algebraicIndependent_of_ratInv Y P Q hPQ
  let φ := MvPolynomial.fractionRingLiftOfAlgIndep hind
  have hQ0 : ∀ i, Q i ≠ 0 := fun i h ↦ hQ i (by rw [h, map_zero])
  have hsurj : Function.Surjective φ := by
    intro y
    have htop : (⊤ : IntermediateField K (RatFun K ι)) ≤ φ.fieldRange := by
      rw [← MvPolynomial.adjoin_range_fractionRingX_eq_top K ι, IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      refine AlgHom.mem_fieldRange.mpr
        ⟨algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
          algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i), ?_⟩
      exact (MvPolynomial.fractionRingLiftOfAlgIndep_div hind (P i) (hQ0 i)).2.trans (hPQ i)
    exact AlgHom.mem_fieldRange.mp (htop IntermediateField.mem_top)
  AlgEquiv.ofBijective φ ⟨MvPolynomial.fractionRingLiftOfAlgIndep_injective hind, hsurj⟩

lemma algEquivOfRatInv_fractionRingX {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) (i : ι) :
    algEquivOfRatInv Y P Q hQ hPQ (MvPolynomial.fractionRingX K ι i) = Y i :=
  MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX
    (algebraicIndependent_of_ratInv Y P Q hPQ) i

@[simp]
lemma algEquivOfRatInv_algebraMap {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) (R : MvPolynomial ι K) :
    algEquivOfRatInv Y P Q hQ hPQ (algebraMap (MvPolynomial ι K) (RatFun K ι) R) =
      MvPolynomial.aeval Y R :=
  MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap
    (algebraicIndependent_of_ratInv Y P Q hPQ) R

lemma algEquivOfRatInv_symm_fractionRingX {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) (i : ι) :
    (algEquivOfRatInv Y P Q hQ hPQ).symm (MvPolynomial.fractionRingX K ι i) =
      algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
        algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i) := by
  rw [AlgEquiv.symm_apply_eq, map_div₀, algEquivOfRatInv_algebraMap,
    algEquivOfRatInv_algebraMap, hPQ]

/-- Uniqueness characterization of `algEquivOfRatInv`: a `K`-algebra automorphism `φ` of
`RatFun K ι` equals `algEquivOfRatInv Y P Q hQ hPQ` if and only if `φ` agrees with `Y` on
every canonical generator `MvPolynomial.fractionRingX K ι i`. -/
theorem algEquivOfRatInv_eq_iff {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i)
    (φ : RatFun K ι ≃ₐ[K] RatFun K ι) :
    algEquivOfRatInv Y P Q hQ hPQ = φ ↔
      ∀ i : ι, φ (MvPolynomial.fractionRingX K ι i) = Y i := by
  have hiff := MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff
    (algebraicIndependent_of_ratInv Y P Q hPQ) φ.toAlgHom
  refine ⟨fun h ↦ ?_, fun h ↦ AlgEquiv.ext fun x ↦ ?_⟩
  · subst h
    intro i
    exact algEquivOfRatInv_fractionRingX Y P Q hQ hPQ i
  · have h' : φ.toAlgHom = MvPolynomial.fractionRingLiftOfAlgIndep
        (algebraicIndependent_of_ratInv Y P Q hPQ) := hiff.mpr h
    exact (AlgHom.congr_fun h' x).symm

/-- Two `K`-algebra automorphisms of `RatFun K ι` are equal if they agree on every canonical
coordinate generator `MvPolynomial.fractionRingX K ι i`. -/
theorem ratFunAlgEquiv_ext {K ι : Type*} [Field K]
    {φ ψ : RatFun K ι ≃ₐ[K] RatFun K ι}
    (h : ∀ i : ι, φ (MvPolynomial.fractionRingX K ι i) =
      ψ (MvPolynomial.fractionRingX K ι i)) :
    φ = ψ := by
  have h1 : (φ.trans ψ.symm).toAlgHom =
      MvPolynomial.fractionRingLiftOfAlgIndep
        (MvPolynomial.algebraicIndependent_fractionRingX K ι) :=
    (MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff
      (MvPolynomial.algebraicIndependent_fractionRingX K ι)
      (φ.trans ψ.symm).toAlgHom).mpr fun i ↦ by
        rw [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, h i, AlgEquiv.symm_apply_apply]
  rw [MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX_eq_id] at h1
  ext x
  have hx : ψ.symm (φ x) = x := by
    simpa only [AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, AlgHom.id_apply] using
      AlgHom.congr_fun h1 x
  exact (AlgEquiv.symm_apply_eq ψ).mp hx

/-- Constructs an involutive `K`-algebra automorphism of `RatFun K ι` sending each canonical
generator `MvPolynomial.fractionRingX K ι i` to `Y i = P i / Q i` when `P i / Q i` evaluated at
`Y` recovers `MvPolynomial.fractionRingX K ι i`. -/
noncomputable def algEquivOfRatInvolutive {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    RatFun K ι ≃ₐ[K] RatFun K ι :=
  let hind := algebraicIndependent_of_ratInv Y P Q hPQ
  let φ := MvPolynomial.fractionRingLiftOfAlgIndep hind
  have hQ0 : ∀ i, Q i ≠ 0 := fun i h ↦ hQ i (by rw [h, map_zero])
  have h_inv : φ.comp φ = AlgHom.id K (RatFun K ι) := by
    rw [← MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX_eq_id,
      MvPolynomial.eq_fractionRingLiftOfAlgIndep_iff]
    intro i
    simp only [AlgHom.comp_apply]
    rw [MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX hind i, hY i,
      (MvPolynomial.fractionRingLiftOfAlgIndep_div hind (P i) (hQ0 i)).2, hPQ i]
  { φ with
    invFun := φ
    left_inv := fun x ↦ AlgHom.congr_fun h_inv x
    right_inv := fun x ↦ AlgHom.congr_fun h_inv x }

/-- `algEquivOfRatInvolutive` agrees with `algEquivOfRatInv`. -/
lemma algEquivOfRatInvolutive_eq_algEquivOfRatInv {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    algEquivOfRatInvolutive Y P Q hY hQ hPQ = algEquivOfRatInv Y P Q hQ hPQ :=
  AlgEquiv.ext fun _ ↦ rfl

@[simp]
lemma algEquivOfRatInvolutive_algebraMap {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) (R : MvPolynomial ι K) :
    algEquivOfRatInvolutive Y P Q hY hQ hPQ
        (algebraMap (MvPolynomial ι K) (RatFun K ι) R) =
      MvPolynomial.aeval Y R :=
  MvPolynomial.fractionRingLiftOfAlgIndep_algebraMap
    (algebraicIndependent_of_ratInv Y P Q hPQ) R

lemma algEquivOfRatInvolutive_fractionRingX {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) (i : ι) :
    algEquivOfRatInvolutive Y P Q hY hQ hPQ (MvPolynomial.fractionRingX K ι i) = Y i :=
  MvPolynomial.fractionRingLiftOfAlgIndep_fractionRingX
    (algebraicIndependent_of_ratInv Y P Q hPQ) i

@[simp]
lemma algEquivOfRatInvolutive_symm {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    (algEquivOfRatInvolutive Y P Q hY hQ hPQ).symm =
      algEquivOfRatInvolutive Y P Q hY hQ hPQ :=
  AlgEquiv.ext fun _ ↦ rfl

@[simp]
lemma algEquivOfRatInvolutive_mul_self {K ι : Type*} [Field K] [Finite ι]
    (Y : ι → RatFun K ι) (P Q : ι → MvPolynomial ι K)
    (hY : ∀ i, Y i = algebraMap (MvPolynomial ι K) (RatFun K ι) (P i) /
      algebraMap (MvPolynomial ι K) (RatFun K ι) (Q i))
    (hQ : ∀ i, MvPolynomial.aeval Y (Q i) ≠ 0)
    (hPQ : ∀ i, MvPolynomial.aeval Y (P i) / MvPolynomial.aeval Y (Q i) =
      MvPolynomial.fractionRingX K ι i) :
    algEquivOfRatInvolutive Y P Q hY hQ hPQ *
      algEquivOfRatInvolutive Y P Q hY hQ hPQ = 1 := by
  calc
    algEquivOfRatInvolutive Y P Q hY hQ hPQ *
        algEquivOfRatInvolutive Y P Q hY hQ hPQ
      = algEquivOfRatInvolutive Y P Q hY hQ hPQ *
          (algEquivOfRatInvolutive Y P Q hY hQ hPQ).symm := by
        rw [algEquivOfRatInvolutive_symm]
    _ = 1 := mul_inv_cancel _

end RationalFunctionAutomorphisms

section QP2NA6AndQPII

private lemma vecCons_two_apply {α β : Type*} (f g : α → β) (x : α) :
    (fun i : Fin 2 ↦ ![f, g] i x) = ![f x, g x] := by
  funext i
  fin_cases i <;> rfl

private lemma vecCons_two_apply₂ {α β γ : Type*} (f g : α → β → γ) (x : α) (y : β) :
    (fun i : Fin 2 ↦ ![f, g] i x y) = ![f x y, g x y] := by
  funext i
  fin_cases i <;> rfl

private lemma vecCons_zero_apply {α : Type*} (a b : α) (h : 0 < 2) :
    ![a, b] ⟨0, h⟩ = a := rfl

private lemma vecCons_one_apply {α : Type*} (a b : α) (h : 1 < 2) :
    ![a, b] ⟨1, h⟩ = b := rfl

/-- One discrete time-evolution step of the $2N$-order ordinary $q$-difference system
$q\mathrm{P}^{(2N)}(A_6^{(1)})$ relating `F = F(t)` and `Fbar = F(p * t)`. -/
@[expose] def IsQP2NA6Step {K : Type*} [Field K] (N : ℕ) (_p t : K) (a : Fin (2 * N - 1) → K)
    (F Fbar : Fin (2 * N) → K) : Prop :=
  ∀ i : Fin (2 * N),
    Fbar i + (F i)⁻¹ =
      if hi : i.1 + 1 < 2 * N then
        (a ⟨i.1, by omega⟩ ^ (2 * N))⁻¹ * (F ⟨i.1 + 1, hi⟩ + (Fbar ⟨i.1 + 1, hi⟩)⁻¹)
      else
        ((∏ k : Fin (2 * N - 1), a k ^ (k.1 + 1)) * t) / (∏ k : Fin (2 * N), F k)

/-- Unfolding characterization of `IsQP2NA6Step`. -/
lemma isQP2NA6Step_iff {K : Type*} [Field K] (N : ℕ) (p t : K) (a : Fin (2 * N - 1) → K)
    (F Fbar : Fin (2 * N) → K) :
    IsQP2NA6Step N p t a F Fbar ↔
      ∀ i : Fin (2 * N),
        Fbar i + (F i)⁻¹ =
          if hi : i.1 + 1 < 2 * N then
            (a ⟨i.1, by omega⟩ ^ (2 * N))⁻¹ * (F ⟨i.1 + 1, hi⟩ + (Fbar ⟨i.1 + 1, hi⟩)⁻¹)
          else
            ((∏ k : Fin (2 * N - 1), a k ^ (k.1 + 1)) * t) / (∏ k : Fin (2 * N), F k) :=
  Iff.rfl

/-- Global solution predicate for the $2N$-order $q$-difference system
$q\mathrm{P}^{(2N)}(A_6^{(1)})$ with $q$-shift parameter `p` and parameters `a`. -/
@[expose] def IsQP2NA6Solution {K : Type*} [Field K] (N : ℕ) (p : K) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K → K) : Prop :=
  ∀ t : K, IsQP2NA6Step N p t a (fun i ↦ F i t) (fun i ↦ F i (p * t))

/-- Unfolding characterization of `IsQP2NA6Solution`. -/
lemma isQP2NA6Solution_iff {K : Type*} [Field K] (N : ℕ) (p : K) (a : Fin (2 * N - 1) → K)
    (F : Fin (2 * N) → K → K) :
    IsQP2NA6Solution N p a F ↔
      ∀ t : K, IsQP2NA6Step N p t a (fun i ↦ F i t) (fun i ↦ F i (p * t)) :=
  Iff.rfl

/-- The $A_6^{(1)}$-surface $q$-Painlev\'e II equation $q\mathrm{P}_{\mathrm{II}}$ with shift
parameter `p` and parameter `a₁`. -/
@[expose] def IsQPII {K : Type*} [Field K] (p a₁ : K) (F₂ : K → K) : Prop :=
  ∀ t : K,
    (F₂ (p * (p * t)) * F₂ (p * t) + 1) * (F₂ (p * t) * F₂ t + 1) =
      (p * a₁ ^ 3 * t ^ 2 * F₂ (p * t)) / (t - a₁ * F₂ (p * t))

/-- Unfolding characterization of `IsQPII`. -/
lemma isQPII_iff {K : Type*} [Field K] (p a₁ : K) (F₂ : K → K) :
    IsQPII p a₁ F₂ ↔
      ∀ t : K,
        (F₂ (p * (p * t)) * F₂ (p * t) + 1) * (F₂ (p * t) * F₂ t + 1) =
          (p * a₁ ^ 3 * t ^ 2 * F₂ (p * t)) / (t - a₁ * F₂ (p * t)) :=
  Iff.rfl

private lemma qp2NA6_one_step_eqs {K : Type*} [Field K] (p a₁ t F₁ F₂ Fb₁ Fb₂ : K)
    (hstep : IsQP2NA6Step 1 p t ![a₁] ![F₁, F₂] ![Fb₁, Fb₂]) :
    Fb₁ + F₁⁻¹ = (a₁ ^ 2)⁻¹ * (F₂ + Fb₂⁻¹) ∧
      Fb₂ + F₂⁻¹ = (a₁ * t) / (F₁ * F₂) := by
  have h0 := hstep 0
  have h1 := hstep 1
  simp only [Nat.reduceMul, Nat.reduceSub, Fin.val_zero, zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
    Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_one, lt_self_iff_false,
    Fin.prod_univ_one, pow_one, Fin.prod_univ_two, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨h0, h1⟩

private lemma qp2NA6_one_step_rat_iff {K : Type*} [Field K]
    (p a₁ t F₂t F₂pt F₂ppt : K)
    (ha₁ : a₁ ≠ 0) (ht : t ≠ 0) (hF₂pt : F₂pt ≠ 0)
    (hd₂ : F₂pt * F₂ppt + 1 ≠ 0) (hd₃ : t - a₁ * F₂pt ≠ 0) :
    a₁ * (p * t) / (F₂pt * F₂ppt + 1) + (F₂t * F₂pt + 1) / (a₁ * t) =
        (a₁ ^ 2)⁻¹ * (F₂t + F₂pt⁻¹) ↔
      (F₂ppt * F₂pt + 1) * (F₂pt * F₂t + 1) = (p * a₁ ^ 3 * t ^ 2 * F₂pt) / (t - a₁ * F₂pt) := by
  have hat : a₁ * t ≠ 0 := mul_ne_zero ha₁ ht
  have ha2 : a₁ ^ 2 ≠ 0 := pow_ne_zero 2 ha₁
  have h_lhs :
      a₁ * (p * t) / (F₂pt * F₂ppt + 1) + (F₂t * F₂pt + 1) / (a₁ * t) =
        (a₁ ^ 2)⁻¹ * (F₂t + F₂pt⁻¹) ↔
      a₁ ^ 3 * p * t ^ 2 * F₂pt + a₁ * F₂pt * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) =
        t * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) := by
    have hM : a₁ ^ 2 * t * F₂pt * (F₂pt * F₂ppt + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha2 ht) hF₂pt) hd₂
    rw [← mul_right_inj' hM]
    have h1 : a₁ ^ 2 * t * F₂pt * (F₂pt * F₂ppt + 1) *
        (a₁ * (p * t) / (F₂pt * F₂ppt + 1) + (F₂t * F₂pt + 1) / (a₁ * t)) =
        a₁ ^ 3 * p * t ^ 2 * F₂pt + a₁ * F₂pt * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) := by
      have ha_cancel : a₁ ^ 2 * t * ((F₂t * F₂pt + 1) / (a₁ * t)) = a₁ * (F₂t * F₂pt + 1) := by
        rw [show a₁ ^ 2 * t = a₁ * (a₁ * t) by ring, mul_assoc, mul_div_cancel₀ _ hat]
      calc
        a₁ ^ 2 * t * F₂pt * (F₂pt * F₂ppt + 1) *
            (a₁ * (p * t) / (F₂pt * F₂ppt + 1) + (F₂t * F₂pt + 1) / (a₁ * t))
          = a₁ ^ 2 * t * F₂pt * ((F₂pt * F₂ppt + 1) * (a₁ * (p * t) / (F₂pt * F₂ppt + 1))) +
              F₂pt * (F₂pt * F₂ppt + 1) * (a₁ ^ 2 * t * ((F₂t * F₂pt + 1) / (a₁ * t))) := by ring
        _ = a₁ ^ 3 * p * t ^ 2 * F₂pt +
              a₁ * F₂pt * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) := by
            rw [mul_div_cancel₀ _ hd₂, ha_cancel]
            ring
    have h2 : a₁ ^ 2 * t * F₂pt * (F₂pt * F₂ppt + 1) * ((a₁ ^ 2)⁻¹ * (F₂t + F₂pt⁻¹)) =
        t * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) := by
      calc
        a₁ ^ 2 * t * F₂pt * (F₂pt * F₂ppt + 1) * ((a₁ ^ 2)⁻¹ * (F₂t + F₂pt⁻¹))
          = (a₁ ^ 2 * (a₁ ^ 2)⁻¹) * t * (F₂pt * F₂ppt + 1) * (F₂t * F₂pt + F₂pt * F₂pt⁻¹) := by
            ring
        _ = t * (F₂t * F₂pt + 1) * (F₂pt * F₂ppt + 1) := by
            rw [mul_inv_cancel₀ ha2, mul_inv_cancel₀ hF₂pt]
            ring
    rw [h1, h2]
  rw [h_lhs, eq_div_iff hd₃]
  constructor <;> intro h <;> linear_combination -h

/-- For $N = 1$, under non-vanishing denominator conditions, a pair `(F₁, F₂)` solves
$q\mathrm{P}^{(2)}(A_6^{(1)})$ if and only if `F₂` solves $q\mathrm{P}_{\mathrm{II}}$,
`F₁ 0 ^ 2 + 1 = 0`, and `F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)` for all `t ≠ 0`. -/
theorem qp2NA6_one_iff_qpII {K : Type*} [Field K] (p a₁ : K) (F₁ F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₁ : ∀ t, F₁ t ≠ 0) (hF₂ : ∀ t, F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0) :
    IsQP2NA6Solution 1 p ![a₁] ![F₁, F₂] ↔
      IsQPII p a₁ F₂ ∧ F₁ 0 ^ 2 + 1 = 0 ∧
        ∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1) := by
  constructor
  · intro hsol
    have hstep_t : ∀ t, IsQP2NA6Step 1 p t ![a₁]
        ![F₁ t, F₂ t] ![F₁ (p * t), F₂ (p * t)] := by
      intro t
      have ht := hsol t
      rwa [vecCons_two_apply, vecCons_two_apply] at ht
    have hF₁_eq : ∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1) := by
      intro t ht
      have h1 := (qp2NA6_one_step_eqs p a₁ t (F₁ t) (F₂ t) (F₁ (p * t)) (F₂ (p * t))
        (hstep_t t)).2
      rw [eq_div_iff (hden₁ t ht)]
      rw [eq_div_iff (mul_ne_zero (hF₁ t) (hF₂ t))] at h1
      have h2 : F₂ (p * t) * F₂ t + 1 = (F₂ (p * t) + (F₂ t)⁻¹) * F₂ t := by
        rw [add_mul, inv_mul_cancel₀ (hF₂ t)]
      calc
        F₁ t * (F₂ t * F₂ (p * t) + 1)
          = F₁ t * (F₂ (p * t) * F₂ t + 1) := by ring
        _ = (F₂ (p * t) + (F₂ t)⁻¹) * (F₁ t * F₂ t) := by rw [h2]; ring
        _ = a₁ * t := h1
    have h0_eq := (qp2NA6_one_step_eqs p a₁ 0 (F₁ 0) (F₂ 0) (F₁ (p * 0)) (F₂ (p * 0))
      (hstep_t 0)).1
    have h0_rel := (qp2NA6_one_step_eqs p a₁ 0 (F₁ 0) (F₂ 0) (F₁ (p * 0)) (F₂ (p * 0))
      (hstep_t 0)).2
    have hF₁F₂0 : F₁ 0 * F₂ 0 ≠ 0 := mul_ne_zero (hF₁ 0) (hF₂ 0)
    simp only [mul_zero] at h0_eq h0_rel
    rw [eq_div_iff hF₁F₂0] at h0_rel
    replace h0_rel : F₂ 0 + (F₂ 0)⁻¹ = 0 := (mul_eq_zero.mp h0_rel).resolve_right hF₁F₂0
    have hF₁_inv : F₁ 0 + (F₁ 0)⁻¹ = 0 := by
      rw [h0_eq, h0_rel, mul_zero]
    have hF₁0 : F₁ 0 ^ 2 + 1 = 0 := by
      have hmul : (F₁ 0 + (F₁ 0)⁻¹) * F₁ 0 = 0 := by rw [hF₁_inv, zero_mul]
      rw [add_mul, inv_mul_cancel₀ (hF₁ 0), ← sq] at hmul
      exact hmul
    refine ⟨fun t ↦ ?_, hF₁0, hF₁_eq⟩
    rcases eq_or_ne t 0 with rfl | ht
    · have hF₂0 := hF₂ 0
      have hden0 : 0 - a₁ * F₂ 0 ≠ 0 := by
        rw [zero_sub, neg_ne_zero]
        exact mul_ne_zero ha₁ hF₂0
      have hsq : F₂ 0 * F₂ 0 + 1 = 0 := by
        have hmul : (F₂ 0 + (F₂ 0)⁻¹) * F₂ 0 = 0 := by rw [h0_rel, zero_mul]
        rwa [add_mul, inv_mul_cancel₀ hF₂0] at hmul
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      rw [eq_div_iff hden0, hsq, zero_mul, zero_mul]
    · have hpt : p * t ≠ 0 := mul_ne_zero hp ht
      have h0 := (qp2NA6_one_step_eqs p a₁ t (F₁ t) (F₂ t) (F₁ (p * t)) (F₂ (p * t))
        (hstep_t t)).1
      rw [hF₁_eq t ht, hF₁_eq (p * t) hpt, inv_div] at h0
      exact (qp2NA6_one_step_rat_iff p a₁ t (F₂ t) (F₂ (p * t)) (F₂ (p * (p * t)))
        ha₁ ht (hF₂ (p * t)) (hden₁ (p * t) hpt) (hden₂ t ht)).mp h0
  · rintro ⟨hqp2, hF₁0, hF₁_eq⟩ t
    rw [vecCons_two_apply, vecCons_two_apply]
    intro i
    rcases eq_or_ne t 0 with rfl | ht
    · have h0 := hqp2 0
      have hF₂0 := hF₂ 0
      have hden0 : 0 - a₁ * F₂ 0 ≠ 0 := by
        rw [zero_sub, neg_ne_zero]
        exact mul_ne_zero ha₁ hF₂0
      simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h0
      rw [eq_div_iff hden0] at h0
      replace h0 : (F₂ 0 * F₂ 0 + 1) * (F₂ 0 * F₂ 0 + 1) = 0 :=
        (mul_eq_zero.mp h0).resolve_right hden0
      rw [mul_self_eq_zero] at h0
      have hF₂_inv : F₂ 0 + (F₂ 0)⁻¹ = 0 := by
        rw [← mul_right_inj' hF₂0, mul_zero, mul_add, mul_inv_cancel₀ hF₂0]
        exact h0
      have hF₁_inv : F₁ 0 + (F₁ 0)⁻¹ = 0 := by
        rw [← mul_right_inj' (hF₁ 0), mul_zero, mul_add, mul_inv_cancel₀ (hF₁ 0), ← sq]
        exact hF₁0
      fin_cases i
      · simp [Nat.reduceMul, hF₁_inv, hF₂_inv]
      · have hF₁F₂0 : F₁ 0 * F₂ 0 ≠ 0 := mul_ne_zero (hF₁ 0) hF₂0
        simp only [Nat.reduceMul, Nat.reduceSub, lt_self_iff_false, ↓reduceDIte,
          vecCons_one_apply, Fin.prod_univ_one, Fin.val_zero, zero_add, pow_one,
          Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, mul_zero]
        rw [eq_div_iff hF₁F₂0, hF₂_inv, zero_mul]
    · have hpt : p * t ≠ 0 := mul_ne_zero hp ht
      fin_cases i
      · simp only [Nat.reduceMul, Nat.reduceSub, zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
          vecCons_zero_apply, vecCons_one_apply, Matrix.cons_val_fin_one]
        rw [hF₁_eq t ht, hF₁_eq (p * t) hpt, inv_div]
        exact (qp2NA6_one_step_rat_iff p a₁ t (F₂ t) (F₂ (p * t)) (F₂ (p * (p * t)))
          ha₁ ht (hF₂ (p * t)) (hden₁ (p * t) hpt) (hden₂ t ht)).mpr (hqp2 t)
      · simp only [Nat.reduceMul, Nat.reduceSub, lt_self_iff_false, ↓reduceDIte,
          vecCons_one_apply, Fin.prod_univ_one, Fin.val_zero, zero_add,
          pow_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]
        rw [hF₁_eq t ht]
        have hF₂t := hF₂ t
        have hd_t := hden₁ t ht
        field_simp

/-- Forward reduction from $q\mathrm{P}^{(2)}(A_6^{(1)})$ to $q\mathrm{P}_{\mathrm{II}}$. -/
theorem qpII_of_qp2NA6_one {K : Type*} [Field K] (p a₁ : K) (F₁ F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₁ : ∀ t, F₁ t ≠ 0) (hF₂ : ∀ t, F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0)
    (hsol : IsQP2NA6Solution 1 p ![a₁] ![F₁, F₂]) :
    IsQPII p a₁ F₂ :=
  ((qp2NA6_one_iff_qpII p a₁ F₁ F₂ hp ha₁ hF₁ hF₂ hden₁ hden₂).mp hsol).1

/-- Reconstruction of a $q\mathrm{P}^{(2)}(A_6^{(1)})$ solution from a solution `F₂` of
$q\mathrm{P}_{\mathrm{II}}$. -/
theorem exists_qp2NA6_one_of_qpII {K : Type*} [Field K] (p a₁ : K) (F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₂ : ∀ t, F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0)
    (hqp2 : IsQPII p a₁ F₂) :
    ∃ F₁ : K → K, (∀ t, F₁ t ≠ 0) ∧ F₁ 0 ^ 2 + 1 = 0 ∧
      (∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)) ∧
      IsQP2NA6Solution 1 p ![a₁] ![F₁, F₂] := by
  have hF₂0 := hF₂ 0
  have hden0 : 0 - a₁ * F₂ 0 ≠ 0 := by
    rw [zero_sub, neg_ne_zero]
    exact mul_ne_zero ha₁ hF₂0
  have h0 := hqp2 0
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at h0
  rw [eq_div_iff hden0] at h0
  replace h0 : (F₂ 0 * F₂ 0 + 1) * (F₂ 0 * F₂ 0 + 1) = 0 :=
    (mul_eq_zero.mp h0).resolve_right hden0
  rw [mul_self_eq_zero, ← sq] at h0
  classical
  let F₁ : K → K := fun t ↦ if t = 0 then F₂ 0 else a₁ * t / (F₂ t * F₂ (p * t) + 1)
  have hF₁ : ∀ t, F₁ t ≠ 0 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [F₁, ↓reduceIte]
      exact hF₂0
    · simp only [F₁, ht, ↓reduceIte]
      exact div_ne_zero (mul_ne_zero ha₁ ht) (hden₁ t ht)
  have hF₁0 : F₁ 0 ^ 2 + 1 = 0 := by
    simp only [F₁, ↓reduceIte]
    exact h0
  have hF₁_eq : ∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1) := by
    intro t ht
    simp only [F₁, ht, ↓reduceIte]
  exact ⟨F₁, hF₁, hF₁0, hF₁_eq,
    (qp2NA6_one_iff_qpII p a₁ F₁ F₂ hp ha₁ hF₁ hF₂ hden₁ hden₂).mpr ⟨hqp2, hF₁0, hF₁_eq⟩⟩

/-- When `F₁ 0 ^ 2 + 1 = 0` and `F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)` for `t ≠ 0`, the
$N = 1$ system $q\mathrm{P}^{(2)}(A_6^{(1)})$ is equivalent to $q\mathrm{P}_{\mathrm{II}}$ for
`F₂`. -/
theorem qp2NA6_one_iff_qpII_of_eq {K : Type*} [Field K] (p a₁ : K) (F₁ F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₂ : ∀ t, F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0)
    (hF₁0 : F₁ 0 ^ 2 + 1 = 0)
    (hF₁_eq : ∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)) :
    IsQP2NA6Solution 1 p ![a₁] ![F₁, F₂] ↔ IsQPII p a₁ F₂ := by
  have hF₁_zero : F₁ 0 ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 2 ≠ 0), zero_add] at hF₁0
    exact one_ne_zero hF₁0
  have hF₁ : ∀ t, F₁ t ≠ 0 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · exact hF₁_zero
    · rw [hF₁_eq t ht]
      exact div_ne_zero (mul_ne_zero ha₁ ht) (hden₁ t ht)
  rw [qp2NA6_one_iff_qpII p a₁ F₁ F₂ hp ha₁ hF₁ hF₂ hden₁ hden₂]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hF₁0, hF₁_eq⟩⟩

/-- Punctured-domain (`t ≠ 0`) equivalence between the $N = 1$ system
$q\mathrm{P}^{(2)}(A_6^{(1)})$ and the $q\mathrm{P}_{\mathrm{II}}$ equation, requiring no
condition at `t = 0` (and hence valid over fields such as `ℚ` and `ℝ` where `-1` is not a
square). -/
theorem qp2NA6_one_iff_qpII_ne_zero {K : Type*} [Field K] (p a₁ : K) (F₁ F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₁ : ∀ t, t ≠ 0 → F₁ t ≠ 0) (hF₂ : ∀ t, t ≠ 0 → F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0) :
    (∀ t, t ≠ 0 →
        IsQP2NA6Step 1 p t ![a₁] (fun i ↦ ![F₁, F₂] i t) (fun i ↦ ![F₁, F₂] i (p * t))) ↔
      (∀ t, t ≠ 0 →
        (F₂ (p * (p * t)) * F₂ (p * t) + 1) * (F₂ (p * t) * F₂ t + 1) =
          (p * a₁ ^ 3 * t ^ 2 * F₂ (p * t)) / (t - a₁ * F₂ (p * t))) ∧
      (∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)) := by
  constructor
  · intro hsol
    have hstep_t : ∀ t, t ≠ 0 → IsQP2NA6Step 1 p t ![a₁]
        ![F₁ t, F₂ t] ![F₁ (p * t), F₂ (p * t)] := by
      intro t ht
      have hs := hsol t ht
      rwa [vecCons_two_apply, vecCons_two_apply] at hs
    have hF₁_eq : ∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1) := by
      intro t ht
      have h1 := (qp2NA6_one_step_eqs p a₁ t (F₁ t) (F₂ t) (F₁ (p * t)) (F₂ (p * t))
        (hstep_t t ht)).2
      rw [eq_div_iff (hden₁ t ht)]
      rw [eq_div_iff (mul_ne_zero (hF₁ t ht) (hF₂ t ht))] at h1
      have h2 : F₂ (p * t) * F₂ t + 1 = (F₂ (p * t) + (F₂ t)⁻¹) * F₂ t := by
        rw [add_mul, inv_mul_cancel₀ (hF₂ t ht)]
      calc
        F₁ t * (F₂ t * F₂ (p * t) + 1)
          = F₁ t * (F₂ (p * t) * F₂ t + 1) := by ring
        _ = (F₂ (p * t) + (F₂ t)⁻¹) * (F₁ t * F₂ t) := by rw [h2]; ring
        _ = a₁ * t := h1
    refine ⟨fun t ht ↦ ?_, hF₁_eq⟩
    have hpt : p * t ≠ 0 := mul_ne_zero hp ht
    have h0 := (qp2NA6_one_step_eqs p a₁ t (F₁ t) (F₂ t) (F₁ (p * t)) (F₂ (p * t))
      (hstep_t t ht)).1
    rw [hF₁_eq t ht, hF₁_eq (p * t) hpt, inv_div] at h0
    exact (qp2NA6_one_step_rat_iff p a₁ t (F₂ t) (F₂ (p * t)) (F₂ (p * (p * t)))
      ha₁ ht (hF₂ (p * t) hpt) (hden₁ (p * t) hpt) (hden₂ t ht)).mp h0
  · rintro ⟨hqp2, hF₁_eq⟩ t ht
    rw [vecCons_two_apply, vecCons_two_apply]
    intro i
    have hpt : p * t ≠ 0 := mul_ne_zero hp ht
    fin_cases i
    · simp only [Nat.reduceMul, Nat.reduceSub, zero_add, Nat.one_lt_ofNat, ↓reduceDIte,
        vecCons_zero_apply, vecCons_one_apply, Matrix.cons_val_fin_one]
      rw [hF₁_eq t ht, hF₁_eq (p * t) hpt, inv_div]
      exact (qp2NA6_one_step_rat_iff p a₁ t (F₂ t) (F₂ (p * t)) (F₂ (p * (p * t)))
        ha₁ ht (hF₂ (p * t) hpt) (hden₁ (p * t) hpt) (hden₂ t ht)).mpr (hqp2 t ht)
    · simp only [Nat.reduceMul, Nat.reduceSub, lt_self_iff_false, ↓reduceDIte,
        vecCons_one_apply, Fin.prod_univ_one, Fin.val_zero, zero_add,
        pow_one, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [hF₁_eq t ht]
      have hF₂t := hF₂ t ht
      have hd_t := hden₁ t ht
      field_simp

/-- Punctured-domain (`t ≠ 0`) reconstruction of a $q\mathrm{P}^{(2)}(A_6^{(1)})$ solution from
a punctured-domain solution `F₂` of $q\mathrm{P}_{\mathrm{II}}$. -/
theorem exists_qp2NA6_one_of_qpII_ne_zero {K : Type*} [Field K] (p a₁ : K) (F₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0)
    (hF₂ : ∀ t, t ≠ 0 → F₂ t ≠ 0)
    (hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (p * t) + 1 ≠ 0)
    (hden₂ : ∀ t, t ≠ 0 → t - a₁ * F₂ (p * t) ≠ 0)
    (hqp2 : ∀ t, t ≠ 0 →
      (F₂ (p * (p * t)) * F₂ (p * t) + 1) * (F₂ (p * t) * F₂ t + 1) =
        (p * a₁ ^ 3 * t ^ 2 * F₂ (p * t)) / (t - a₁ * F₂ (p * t))) :
    ∃ F₁ : K → K, (∀ t, t ≠ 0 → F₁ t ≠ 0) ∧
      (∀ t, t ≠ 0 → F₁ t = a₁ * t / (F₂ t * F₂ (p * t) + 1)) ∧
      (∀ t, t ≠ 0 →
        IsQP2NA6Step 1 p t ![a₁] (fun i ↦ ![F₁, F₂] i t) (fun i ↦ ![F₁, F₂] i (p * t))) := by
  let F₁ : K → K := fun t ↦ a₁ * t / (F₂ t * F₂ (p * t) + 1)
  have hF₁ : ∀ t, t ≠ 0 → F₁ t ≠ 0 := fun t ht ↦
    div_ne_zero (mul_ne_zero ha₁ ht) (hden₁ t ht)
  refine ⟨F₁, hF₁, fun _ _ ↦ rfl, ?_⟩
  exact (qp2NA6_one_iff_qpII_ne_zero p a₁ F₁ F₂ hp ha₁ hF₁ hF₂ hden₁ hden₂).mpr
    ⟨hqp2, fun _ _ ↦ rfl⟩

/-- Explicit rational non-vacuity witness over `ℚ` for one step of
$q\mathrm{P}^{(2)}(A_6^{(1)})$ and the $q\mathrm{P}_{\mathrm{II}}$ equation with all
denominators non-zero. -/
theorem qp2NA6_one_step_nonvacuous_rat :
    ∃ (p a₁ t F₁t F₁pt F₂t F₂pt F₂ppt : ℚ),
      p ≠ 0 ∧ a₁ ≠ 0 ∧ t ≠ 0 ∧
      F₁t ≠ 0 ∧ F₁pt ≠ 0 ∧ F₂t ≠ 0 ∧ F₂pt ≠ 0 ∧ F₂ppt ≠ 0 ∧
      F₂t * F₂pt + 1 ≠ 0 ∧ F₂pt * F₂ppt + 1 ≠ 0 ∧ t - a₁ * F₂pt ≠ 0 ∧
      IsQP2NA6Step 1 p t ![a₁] ![F₁t, F₂t] ![F₁pt, F₂pt] ∧
      F₁t = a₁ * t / (F₂t * F₂pt + 1) ∧
      F₁pt = a₁ * (p * t) / (F₂pt * F₂ppt + 1) ∧
      (F₂ppt * F₂pt + 1) * (F₂pt * F₂t + 1) =
        (p * a₁ ^ 3 * t ^ 2 * F₂pt) / (t - a₁ * F₂pt) := by
  refine ⟨1 / 2, 1, 3, 1, 1 / 2, 1, 2, 1, ?_⟩
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    by norm_num, by norm_num⟩
  intro i
  fin_cases i <;>
    simp only [Nat.reduceMul, Nat.reduceSub, Fin.val_zero, zero_add,
      Nat.one_lt_ofNat, lt_self_iff_false, ↓reduceDIte, Fin.mk_one, Fin.prod_univ_two,
      Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    norm_num

private lemma exists_root_of_coeff_ne_zero {K : Type*} [Field K] [IsAlgClosed K]
    (P : Polynomial K) (n : ℕ) (hn : n ≠ 0) (hcoeff : P.coeff n ≠ 0) :
    ∃ r : K, P.eval r = 0 := by
  have hdeg : P.degree ≠ 0 := fun h ↦
    hcoeff (Polynomial.coeff_eq_zero_of_degree_lt (by rw [h]; exact WithBot.coe_lt_coe.2 hn.bot_lt))
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hdeg
  exact ⟨r, by simpa [Polynomial.IsRoot] using hr⟩

/-- Global non-vacuity witness over any algebraically closed field `K` (with `p = 1, a₁ = 1`),
exhibiting `(F₁, F₂)` satisfying all non-vanishing conditions, `IsQPII 1 1 F₂`, and
`IsQP2NA6Solution 1 1 ![1] ![F₁, F₂]`. -/
theorem qp2NA6_one_nonvacuous_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    ∃ F₁ F₂ : K → K,
      (∀ t, F₁ t ≠ 0) ∧ (∀ t, F₂ t ≠ 0) ∧
      (∀ t, t ≠ 0 → F₂ t * F₂ (1 * t) + 1 ≠ 0) ∧
      (∀ t, t ≠ 0 → t - 1 * F₂ (1 * t) ≠ 0) ∧
      F₁ 0 ^ 2 + 1 = 0 ∧
      (∀ t, t ≠ 0 → F₁ t = 1 * t / (F₂ t * F₂ (1 * t) + 1)) ∧
      IsQPII 1 1 F₂ ∧
      IsQP2NA6Solution 1 1 ![1] ![F₁, F₂] := by
  classical
  have hex₀ : ∃ r : K, r ^ 2 + 1 = 0 := by
    let P₀ : Polynomial K := Polynomial.X ^ 2 + Polynomial.C 1
    have h2 : P₀.coeff 2 = 1 := by
      simp only [P₀, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      norm_num
    obtain ⟨r, hr⟩ := exists_root_of_coeff_ne_zero P₀ 2 (by decide) (by rw [h2]; exact one_ne_zero)
    exact ⟨r, by simpa [P₀] using hr⟩
  have hex : ∀ t : K, t ≠ 0 → ∃ y : K, (y ^ 2 + 1) ^ 2 * (t - y) - t ^ 2 * y = 0 := by
    intro t _
    let Q : Polynomial K := -(Polynomial.X ^ 5) + Polynomial.C t * Polynomial.X ^ 4 -
      Polynomial.C 2 * Polynomial.X ^ 3 + Polynomial.C (2 * t) * Polynomial.X ^ 2 -
      Polynomial.C (t ^ 2 + 1) * Polynomial.X + Polynomial.C t
    have h5 : Q.coeff 5 = -1 := by
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_neg,
        Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C]
      norm_num
    obtain ⟨y, hy⟩ := exists_root_of_coeff_ne_zero Q 5 (by decide) (by rw [h5]; norm_num)
    refine ⟨y, ?_⟩
    have hQ : Q.eval y = (y ^ 2 + 1) ^ 2 * (t - y) - t ^ 2 * y := by
      simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      ring
    rwa [← hQ]
  let r₀ : K := Classical.choose hex₀
  have hr₀ : r₀ ^ 2 + 1 = 0 := Classical.choose_spec hex₀
  let F₂ : K → K := fun t ↦ if ht : t = 0 then r₀ else Classical.choose (hex t ht)
  have hF₂_zero : F₂ 0 = r₀ := by simp only [F₂, ↓reduceDIte]
  have hF₂_ne : ∀ {t : K}, t ≠ 0 → (F₂ t ^ 2 + 1) ^ 2 * (t - F₂ t) - t ^ 2 * F₂ t = 0 := by
    intro t ht
    simp only [F₂, ht, ↓reduceDIte]
    exact Classical.choose_spec (hex t ht)
  have hF₂ : ∀ t, F₂ t ≠ 0 := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · intro h0
      rw [hF₂_zero] at h0
      rw [h0, zero_pow (by decide : 2 ≠ 0), zero_add] at hr₀
      exact one_ne_zero hr₀
    · intro hy
      have hrt := hF₂_ne ht
      rw [hy] at hrt
      simp only [zero_pow (by decide : 2 ≠ 0), zero_add, one_pow, one_mul, sub_zero,
        mul_zero] at hrt
      exact ht hrt
  have hden₁ : ∀ t, t ≠ 0 → F₂ t * F₂ (1 * t) + 1 ≠ 0 := by
    intro t ht hzero
    rw [one_mul, ← sq] at hzero
    have hrt := hF₂_ne ht
    rw [hzero, zero_pow (by decide : 2 ≠ 0), zero_mul, zero_sub, neg_eq_zero] at hrt
    exact mul_ne_zero (pow_ne_zero 2 ht) (hF₂ t) hrt
  have hden₂ : ∀ t, t ≠ 0 → t - 1 * F₂ (1 * t) ≠ 0 := by
    intro t ht hzero
    rw [one_mul, one_mul] at hzero
    have hrt := hF₂_ne ht
    rw [hzero, mul_zero, zero_sub, neg_eq_zero] at hrt
    exact mul_ne_zero (pow_ne_zero 2 ht) (hF₂ t) hrt
  have hqp2 : IsQPII (1 : K) 1 F₂ := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), zero_mul]
      have hden0 : (0 : K) - 1 * F₂ 0 ≠ 0 := by
        rw [zero_sub, neg_ne_zero, one_mul]
        exact hF₂ 0
      rw [eq_div_iff hden0, hF₂_zero, ← sq r₀, hr₀, zero_mul, zero_mul]
    · rw [one_mul, one_mul, one_pow, mul_one]
      rw [eq_div_iff (by simpa [one_mul] using hden₂ t ht)]
      have hrt := hF₂_ne ht
      linear_combination hrt
  obtain ⟨F₁, hF₁, hF₁0, hF₁_eq, hsol⟩ :=
    exists_qp2NA6_one_of_qpII (1 : K) 1 F₂ one_ne_zero one_ne_zero hF₂ hden₁ hden₂ hqp2
  exact ⟨F₁, F₂, hF₁, hF₂, hden₁, hden₂, hF₁0, hF₁_eq, hqp2, hsol⟩

end QP2NA6AndQPII

section QP2NA4AndQPV

/-- Alternating quadratic parameter power $c^{2(-1)^m}$ encoded by parity of `m : ℕ`. -/
@[expose] def cSignPow {K : Type*} [Field K] (c : K) (m : ℕ) : K :=
  if Even m then c ^ 2 else (c ^ 2)⁻¹

/-- Definitional unfolding of `cSignPow`. -/
lemma cSignPow_def {K : Type*} [Field K] (c : K) (m : ℕ) :
    cSignPow c m = if Even m then c ^ 2 else (c ^ 2)⁻¹ :=
  rfl

@[simp]
lemma cSignPow_of_even {K : Type*} [Field K] (c : K) {m : ℕ} (hm : Even m) :
    cSignPow c m = c ^ 2 := by
  simp [cSignPow, hm]

@[simp]
lemma cSignPow_of_odd {K : Type*} [Field K] (c : K) {m : ℕ} (hm : Odd m) :
    cSignPow c m = (c ^ 2)⁻¹ := by
  simp [cSignPow, Nat.not_even_iff_odd.mpr hm]

lemma cSignPow_zero {K : Type*} [Field K] (c : K) :
    cSignPow c 0 = c ^ 2 := by
  simp [cSignPow]

lemma cSignPow_one {K : Type*} [Field K] (c : K) :
    cSignPow c 1 = (c ^ 2)⁻¹ := by
  simp [cSignPow]

lemma cSignPow_two {K : Type*} [Field K] (c : K) :
    cSignPow c 2 = c ^ 2 := by
  simp [cSignPow]

@[simp]
lemma cSignPow_inv {K : Type*} [Field K] (c : K) (m : ℕ) :
    cSignPow c⁻¹ m = (cSignPow c m)⁻¹ := by
  simp only [cSignPow]
  split_ifs <;> simp [inv_pow]

/-- One discrete time-evolution step of the $2N$-order ordinary $q$-difference system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ relating `(t, c, G)` and `(p * t, c⁻¹, Gbar)`. -/
@[expose] def IsQP2NA4Step {K : Type*} [Field K] (N : ℕ) (_p t c : K) (a : Fin (2 * N) → K)
    (G Gbar : Fin (2 * N) → K) : Prop :=
  ∀ i : Fin (2 * N),
    (a i ^ (2 * N + 1) * (Gbar i * G i - 1)) /
        (a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i) =
      if hi : i.1 + 1 < 2 * N then
        (Gbar ⟨i.1 + 1, hi⟩ * G ⟨i.1 + 1, hi⟩ - 1) /
          (1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) * Gbar ⟨i.1 + 1, hi⟩)
      else
        ((∏ k : Fin (2 * N), a k ^ (k.1 + 1)) * c * t) /
          (∏ k : Fin N, G ⟨2 * k.1, by omega⟩)

/-- Unfolding characterization of `IsQP2NA4Step`. -/
lemma isQP2NA4Step_iff {K : Type*} [Field K] (N : ℕ) (p t c : K) (a : Fin (2 * N) → K)
    (G Gbar : Fin (2 * N) → K) :
    IsQP2NA4Step N p t c a G Gbar ↔
      ∀ i : Fin (2 * N),
        (a i ^ (2 * N + 1) * (Gbar i * G i - 1)) /
            (a i ^ (2 * N + 1) - cSignPow c (i.1 + 1) * G i) =
          if hi : i.1 + 1 < 2 * N then
            (Gbar ⟨i.1 + 1, hi⟩ * G ⟨i.1 + 1, hi⟩ - 1) /
              (1 - a ⟨i.1 + 1, hi⟩ ^ (2 * N + 1) * cSignPow c (i.1 + 1) * Gbar ⟨i.1 + 1, hi⟩)
          else
            ((∏ k : Fin (2 * N), a k ^ (k.1 + 1)) * c * t) /
              (∏ k : Fin N, G ⟨2 * k.1, by omega⟩) :=
  Iff.rfl

/-- Global solution predicate for the $2N$-order $q$-difference system
$q\mathrm{P}^{(2N)}(A_4^{(1)})$ with $q$-shift parameter `p` and parameters `a`. -/
@[expose] def IsQP2NA4Solution {K : Type*} [Field K] (N : ℕ) (p : K) (a : Fin (2 * N) → K)
    (G : Fin (2 * N) → K → K → K) : Prop :=
  ∀ t c : K, IsQP2NA4Step N p t c a (fun i ↦ G i t c) (fun i ↦ G i (p * t) c⁻¹)

/-- Unfolding characterization of `IsQP2NA4Solution`. -/
lemma isQP2NA4Solution_iff {K : Type*} [Field K] (N : ℕ) (p : K) (a : Fin (2 * N) → K)
    (G : Fin (2 * N) → K → K → K) :
    IsQP2NA4Solution N p a G ↔
      ∀ t c : K, IsQP2NA4Step N p t c a (fun i ↦ G i t c) (fun i ↦ G i (p * t) c⁻¹) :=
  Iff.rfl

/-- The $A_4^{(1)}$-surface $q$-Painlev\'e V system $q\mathrm{P}_{\mathrm{V}}$ with corrected
second numerator factor `(p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₂ t + 1)` in the first equation. -/
@[expose] def IsQPV {K : Type*} [Field K] (p a₁ a₂ c : K) (g₁ g₂ : K → K) : Prop :=
  ∀ t : K,
    (g₁ (p * (p * t)) * g₂ t - 1) * (g₁ t * g₂ t - 1) =
      (t ^ 2 * (g₂ t + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) *
          (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₂ t + 1)) /
        (p * a₁ ^ 4 * a₂ * (a₂ * g₂ t - a₁ * c⁻¹ * t)) ∧
    (g₂ (p * (p * t)) * g₁ (p * (p * t)) - 1) * (g₂ t * g₁ (p * (p * t)) - 1) =
      (p ^ 2 * t ^ 2 * (g₁ (p * (p * t)) + p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2) *
          (p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2 * g₁ (p * (p * t)) + 1)) /
        (p * a₁ ^ 4 * a₂ * (a₂ * g₁ (p * (p * t)) - p * a₁ * c * t))

/-- Unfolding characterization of `IsQPV`. -/
lemma isQPV_iff {K : Type*} [Field K] (p a₁ a₂ c : K) (g₁ g₂ : K → K) :
    IsQPV p a₁ a₂ c g₁ g₂ ↔
      ∀ t : K,
        (g₁ (p * (p * t)) * g₂ t - 1) * (g₁ t * g₂ t - 1) =
          (t ^ 2 * (g₂ t + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) *
              (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₂ t + 1)) /
            (p * a₁ ^ 4 * a₂ * (a₂ * g₂ t - a₁ * c⁻¹ * t)) ∧
        (g₂ (p * (p * t)) * g₁ (p * (p * t)) - 1) * (g₂ t * g₁ (p * (p * t)) - 1) =
          (p ^ 2 * t ^ 2 * (g₁ (p * (p * t)) + p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2) *
              (p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2 * g₁ (p * (p * t)) + 1)) /
            (p * a₁ ^ 4 * a₂ * (a₂ * g₁ (p * (p * t)) - p * a₁ * c * t)) :=
  Iff.rfl

/-- The printed $A_4^{(1)}$-surface $q$-Painlev\'e V system in `arXiv:2304.03467v1`, where the
second numerator factor of the first equation is written with `g₁ t` in place of `g₂ t`. -/
@[expose] def IsQPVPrinted {K : Type*} [Field K] (p a₁ a₂ c : K) (g₁ g₂ : K → K) : Prop :=
  ∀ t : K,
    (g₁ (p * (p * t)) * g₂ t - 1) * (g₁ t * g₂ t - 1) =
      (t ^ 2 * (g₂ t + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) *
          (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₁ t + 1)) /
        (p * a₁ ^ 4 * a₂ * (a₂ * g₂ t - a₁ * c⁻¹ * t)) ∧
    (g₂ (p * (p * t)) * g₁ (p * (p * t)) - 1) * (g₂ t * g₁ (p * (p * t)) - 1) =
      (p ^ 2 * t ^ 2 * (g₁ (p * (p * t)) + p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2) *
          (p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2 * g₁ (p * (p * t)) + 1)) /
        (p * a₁ ^ 4 * a₂ * (a₂ * g₁ (p * (p * t)) - p * a₁ * c * t))

/-- Unfolding characterization of `IsQPVPrinted`. -/
lemma isQPVPrinted_iff {K : Type*} [Field K] (p a₁ a₂ c : K) (g₁ g₂ : K → K) :
    IsQPVPrinted p a₁ a₂ c g₁ g₂ ↔
      ∀ t : K,
        (g₁ (p * (p * t)) * g₂ t - 1) * (g₁ t * g₂ t - 1) =
          (t ^ 2 * (g₂ t + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) *
              (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₁ t + 1)) /
            (p * a₁ ^ 4 * a₂ * (a₂ * g₂ t - a₁ * c⁻¹ * t)) ∧
        (g₂ (p * (p * t)) * g₁ (p * (p * t)) - 1) * (g₂ t * g₁ (p * (p * t)) - 1) =
          (p ^ 2 * t ^ 2 * (g₁ (p * (p * t)) + p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2) *
              (p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2 * g₁ (p * (p * t)) + 1)) /
            (p * a₁ ^ 4 * a₂ * (a₂ * g₁ (p * (p * t)) - p * a₁ * c * t)) :=
  Iff.rfl

private lemma qp2NA4_one_step_poly {K : Type*} [Field K]
    (p a₁ a₂ t c G₁ G₂ Gb₁ Gb₂ : K)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc : c ≠ 0) (hG₁ : G₁ ≠ 0)
    (hd₁ : a₁ ^ 3 - (c ^ 2)⁻¹ * G₁ ≠ 0)
    (hd₂ : 1 - a₂ ^ 3 * (c ^ 2)⁻¹ * Gb₂ ≠ 0)
    (hd₃ : a₂ ^ 3 - c ^ 2 * G₂ ≠ 0)
    (hstep : IsQP2NA4Step 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂]) :
    a₂ * G₁ * (Gb₂ * G₂ - 1) = a₁ * c * t * (a₂ ^ 3 - c ^ 2 * G₂) ∧
      c * t * G₂ * (G₁ - a₁ ^ 3 * c ^ 2) +
        a₁ ^ 2 * a₂ * (G₁ + a₁ * a₂ ^ 2 * c * t) * (1 - Gb₁ * G₁) = 0 := by
  have h0 := hstep 0
  have h1 := hstep 1
  simp only [Nat.reduceMul, Nat.reduceAdd, Fin.val_zero, zero_add, cSignPow_one,
    Nat.one_lt_ofNat, ↓reduceDIte, Fin.mk_one, vecCons_zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_one, cSignPow_two, lt_self_iff_false, Fin.prod_univ_two, pow_one,
    Fin.prod_univ_one] at h0 h1
  have heq2 : a₂ * G₁ * (Gb₂ * G₂ - 1) = a₁ * c * t * (a₂ ^ 3 - c ^ 2 * G₂) := by
    rw [div_eq_div_iff hd₃ hG₁] at h1
    apply mul_left_cancel₀ (pow_ne_zero 2 ha₂)
    linear_combination h1
  have heq1 : a₁ ^ 3 * (Gb₁ * G₁ - 1) * (1 - a₂ ^ 3 * (c ^ 2)⁻¹ * Gb₂) =
      (Gb₂ * G₂ - 1) * (a₁ ^ 3 - (c ^ 2)⁻¹ * G₁) := by
    rwa [div_eq_div_iff hd₁ hd₂] at h0
  have hmaster_scaled :
      a₁ * (a₂ ^ 3 - c ^ 2 * G₂) *
        (c * t * G₂ * (G₁ - a₁ ^ 3 * c ^ 2) +
          a₁ ^ 2 * a₂ * (G₁ + a₁ * a₂ ^ 2 * c * t) * (1 - Gb₁ * G₁)) = 0 := by
    have hmul :
        a₁ ^ 3 * a₂ * G₁ * G₂ * (Gb₁ * G₁ - 1) * (c ^ 2 - a₂ ^ 3 * Gb₂) =
          a₂ * G₁ * (Gb₂ * G₂ - 1) * G₂ * (a₁ ^ 3 * c ^ 2 - G₁) := by
      have hc2_inv : c ^ 2 * c⁻¹ ^ 2 = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hc, one_pow]
      calc
        a₁ ^ 3 * a₂ * G₁ * G₂ * (Gb₁ * G₁ - 1) * (c ^ 2 - a₂ ^ 3 * Gb₂)
          = a₂ * G₁ * G₂ * c ^ 2 *
              (a₁ ^ 3 * (Gb₁ * G₁ - 1) * (1 - a₂ ^ 3 * (c ^ 2)⁻¹ * Gb₂)) := by
            linear_combination a₁ ^ 3 * a₂ ^ 4 * G₁ * G₂ * (Gb₁ * G₁ - 1) * Gb₂ * hc2_inv
        _ = a₂ * G₁ * G₂ * c ^ 2 * ((Gb₂ * G₂ - 1) * (a₁ ^ 3 - (c ^ 2)⁻¹ * G₁)) := by
            rw [heq1]
        _ = a₂ * G₁ * (Gb₂ * G₂ - 1) * G₂ * (a₁ ^ 3 * c ^ 2 - G₁) := by
            linear_combination -a₂ * G₁ ^ 2 * G₂ * (Gb₂ * G₂ - 1) * hc2_inv
    linear_combination
      (a₁ ^ 3 * a₂ ^ 3 * (Gb₁ * G₁ - 1) + G₂ * (a₁ ^ 3 * c ^ 2 - G₁)) * heq2 + hmul
  have hmaster :
      c * t * G₂ * (G₁ - a₁ ^ 3 * c ^ 2) +
        a₁ ^ 2 * a₂ * (G₁ + a₁ * a₂ ^ 2 * c * t) * (1 - Gb₁ * G₁) = 0 := by
    rcases mul_eq_zero.mp hmaster_scaled with hleft | hright
    · rcases mul_eq_zero.mp hleft with ha | hd
      · exact False.elim (ha₁ ha)
      · exact False.elim (hd₃ hd)
    · exact hright
  exact ⟨heq2, hmaster⟩

private lemma qp2NA4_one_step_identities {K : Type*} [Field K]
    (p a₁ a₂ t c G₁ G₂ Gb₁ Gb₂ : K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc : c ≠ 0)
    (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0) (hGb₁ : Gb₁ ≠ 0) (hGb₂ : Gb₂ ≠ 0)
    (hd₁ : a₁ ^ 3 - (c ^ 2)⁻¹ * G₁ ≠ 0)
    (hd₂ : 1 - a₂ ^ 3 * (c ^ 2)⁻¹ * Gb₂ ≠ 0)
    (hd₃ : a₂ ^ 3 - c ^ 2 * G₂ ≠ 0)
    (hstep : IsQP2NA4Step 1 p t c ![a₁, a₂] ![G₁, G₂] ![Gb₁, Gb₂]) :
    let g₁ := c ^ 3 * (t + p * a₁ ^ 2 * a₂ * c * G₂) / (p * a₁ ^ 2 * a₂ * G₁)
    let g₂ := (a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂)
    let gb₁ := c⁻¹ ^ 3 * (p * t + p * a₁ ^ 2 * a₂ * c⁻¹ * Gb₂) / (p * a₁ ^ 2 * a₂ * Gb₁)
    let gb₂ := (a₁ * a₂ ^ 2 * c⁻¹ * (p * t) + Gb₁) / (c⁻¹ ^ 4 * Gb₂)
    gb₁ = g₂ ∧
      a₂ * g₂ - a₁ * c⁻¹ * t ≠ 0 ∧
      (gb₂ * g₂ - 1) * (g₁ * g₂ - 1) =
        (t ^ 2 * (g₂ + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) *
            (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₂ + 1)) /
          (p * a₁ ^ 4 * a₂ * (a₂ * g₂ - a₁ * c⁻¹ * t)) := by
  intro g₁ g₂ gb₁ gb₂
  obtain ⟨heq2, hmaster⟩ :=
    qp2NA4_one_step_poly p a₁ a₂ t c G₁ G₂ Gb₁ Gb₂ ha₁ ha₂ hc hG₁ hd₁ hd₂ hd₃ hstep
  have hgb1 : gb₁ = g₂ := by
    have hgb1_simp : gb₁ = (c * t + a₁ ^ 2 * a₂ * Gb₂) / (a₁ ^ 2 * a₂ * c ^ 4 * Gb₁) := by
      dsimp only [gb₁]
      field_simp
    rw [hgb1_simp]
    dsimp only [g₂]
    rw [div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ hG₁
    linear_combination c ^ 4 * (hmaster + a₁ ^ 2 * heq2)
  have hden_eq : a₂ * g₂ - a₁ * c⁻¹ * t = (a₂ * G₁ * Gb₂) / c ^ 4 := by
    dsimp only [g₂]
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 4 hc) hG₂)
    have hmul1 : c ^ 4 * G₂ * (a₂ * ((a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂)) - a₁ * c⁻¹ * t) =
        a₂ * (a₁ * a₂ ^ 2 * c * t + G₁) - a₁ * c ^ 3 * t * G₂ := by
      have hd : c ^ 4 * G₂ ≠ 0 := mul_ne_zero (pow_ne_zero 4 hc) hG₂
      have hc_inv : c ^ 4 * c⁻¹ = c ^ 3 := by
        rw [show c ^ 4 = c ^ 3 * c by ring, mul_assoc, mul_inv_cancel₀ hc, mul_one]
      calc
        c ^ 4 * G₂ * (a₂ * ((a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂)) - a₁ * c⁻¹ * t)
          = a₂ * (c ^ 4 * G₂ * ((a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂))) -
              (c ^ 4 * c⁻¹) * (a₁ * t * G₂) := by ring
        _ = a₂ * (a₁ * a₂ ^ 2 * c * t + G₁) - a₁ * c ^ 3 * t * G₂ := by
            rw [mul_div_cancel₀ _ hd, hc_inv]
            ring
    have hmul2 : c ^ 4 * G₂ * ((a₂ * G₁ * Gb₂) / c ^ 4) = a₂ * G₁ * G₂ * Gb₂ := by
      calc
        c ^ 4 * G₂ * ((a₂ * G₁ * Gb₂) / c ^ 4)
          = G₂ * (c ^ 4 * ((a₂ * G₁ * Gb₂) / c ^ 4)) := by ring
        _ = a₂ * G₁ * G₂ * Gb₂ := by rw [mul_div_cancel₀ _ (pow_ne_zero 4 hc)]; ring
    rw [hmul1, hmul2]
    linear_combination -heq2
  have hden_ne : a₂ * g₂ - a₁ * c⁻¹ * t ≠ 0 := by
    rw [hden_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero ha₂ hG₁) hGb₂) (pow_ne_zero 4 hc)
  have hfac1 : g₁ * g₂ - 1 =
      (t * c ^ 3 / (p * a₁ ^ 2 * a₂ * G₁)) * (g₂ + p * a₁ ^ 3 * a₂ ^ 3 * c⁻¹ ^ 2) := by
    dsimp only [g₁, g₂]
    field_simp
    ring
  have hfac2 : gb₂ * g₂ - 1 =
      (t * c * (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * g₂ + 1)) / (a₁ ^ 2 * a₂ * Gb₂) := by
    have hgb2_simp : gb₂ = c ^ 3 * (p * a₁ * a₂ ^ 2 * t + c * Gb₁) / Gb₂ := by
      dsimp only [gb₂]
      field_simp
    rw [hgb2_simp]
    dsimp only [g₂]
    have h_clear :
        (c ^ 3 * (p * a₁ * a₂ ^ 2 * t + c * Gb₁) / Gb₂) *
          ((a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂)) - 1 =
        (c ^ 3 * (p * a₁ * a₂ ^ 2 * t + c * Gb₁) * (a₁ * a₂ ^ 2 * c * t + G₁) -
          c ^ 4 * Gb₂ * G₂) / (c ^ 4 * Gb₂ * G₂) := by
      field_simp
    have h_rhs :
        t * c * (p * a₁ ^ 3 * a₂ ^ 3 * c ^ 2 * ((a₁ * a₂ ^ 2 * c * t + G₁) / (c ^ 4 * G₂)) + 1) /
          (a₁ ^ 2 * a₂ * Gb₂) =
        (t * c * (p * a₁ ^ 3 * a₂ ^ 3 * (a₁ * a₂ ^ 2 * c * t + G₁) + c ^ 2 * G₂)) /
          (a₁ ^ 2 * a₂ * c ^ 2 * Gb₂ * G₂) := by
      field_simp
    rw [h_clear, h_rhs, div_eq_div_iff (by positivity) (by positivity)]
    apply mul_left_cancel₀ hG₁
    linear_combination -c ^ 6 * Gb₂ * G₂ * (hmaster + a₁ ^ 2 * heq2)
  refine ⟨hgb1, hden_ne, ?_⟩
  rw [hfac2, hfac1, hden_eq]
  field_simp

/-- For $N = 1$, under non-vanishing denominator assumptions, any solution of
$q\mathrm{P}^{(2)}(A_4^{(1)})$ maps under the rational change of variables `(g₁, g₂)` to a
solution of the repaired $A_4^{(1)}$-surface $q\mathrm{P}_{\mathrm{V}}$ system. -/
theorem qpV_of_qp2NA4_one {K : Type*} [Field K] (p a₁ a₂ c : K)
    (G₁ G₂ : K → K → K) (g₁ g₂ : K → K)
    (hp : p ≠ 0) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hc : c ≠ 0)
    (hG₁ : ∀ t d, d = c ∨ d = c⁻¹ → G₁ t d ≠ 0)
    (hG₂ : ∀ t d, d = c ∨ d = c⁻¹ → G₂ t d ≠ 0)
    (hd₁ : ∀ t d, d = c ∨ d = c⁻¹ → a₁ ^ 3 - (d ^ 2)⁻¹ * G₁ t d ≠ 0)
    (hd₂ : ∀ t d, d = c ∨ d = c⁻¹ → 1 - a₂ ^ 3 * (d ^ 2)⁻¹ * G₂ (p * t) d⁻¹ ≠ 0)
    (hd₃ : ∀ t d, d = c ∨ d = c⁻¹ → a₂ ^ 3 - d ^ 2 * G₂ t d ≠ 0)
    (hsol : IsQP2NA4Solution 1 p ![a₁, a₂] ![G₁, G₂])
    (hg₁ : ∀ t, g₁ t = c ^ 3 * (t + p * a₁ ^ 2 * a₂ * c * G₂ t c) /
      (p * a₁ ^ 2 * a₂ * G₁ t c))
    (hg₂ : ∀ t, g₂ t = (a₁ * a₂ ^ 2 * c * t + G₁ t c) / (c ^ 4 * G₂ t c)) :
    IsQPV p a₁ a₂ c g₁ g₂ := by
  intro t
  have hstep1 : IsQP2NA4Step 1 p t c ![a₁, a₂]
      ![G₁ t c, G₂ t c] ![G₁ (p * t) c⁻¹, G₂ (p * t) c⁻¹] := by
    have hs := hsol t c
    rwa [vecCons_two_apply₂, vecCons_two_apply₂] at hs
  have hstep2 : IsQP2NA4Step 1 p (p * t) c⁻¹ ![a₁, a₂]
      ![G₁ (p * t) c⁻¹, G₂ (p * t) c⁻¹]
      ![G₁ (p * (p * t)) (c⁻¹)⁻¹, G₂ (p * (p * t)) (c⁻¹)⁻¹] := by
    have hs := hsol (p * t) c⁻¹
    rwa [vecCons_two_apply₂, vecCons_two_apply₂] at hs
  have hid1 := qp2NA4_one_step_identities p a₁ a₂ t c
    (G₁ t c) (G₂ t c) (G₁ (p * t) c⁻¹) (G₂ (p * t) c⁻¹)
    hp ha₁ ha₂ hc
    (hG₁ t c (.inl rfl)) (hG₂ t c (.inl rfl))
    (hG₁ (p * t) c⁻¹ (.inr rfl)) (hG₂ (p * t) c⁻¹ (.inr rfl))
    (hd₁ t c (.inl rfl)) (hd₂ t c (.inl rfl)) (hd₃ t c (.inl rfl)) hstep1
  have hid2 := qp2NA4_one_step_identities p a₁ a₂ (p * t) c⁻¹
    (G₁ (p * t) c⁻¹) (G₂ (p * t) c⁻¹)
    (G₁ (p * (p * t)) (c⁻¹)⁻¹) (G₂ (p * (p * t)) (c⁻¹)⁻¹)
    hp ha₁ ha₂ (inv_ne_zero hc)
    (hG₁ (p * t) c⁻¹ (.inr rfl)) (hG₂ (p * t) c⁻¹ (.inr rfl))
    (by rw [inv_inv]; exact hG₁ (p * (p * t)) c (.inl rfl))
    (by rw [inv_inv]; exact hG₂ (p * (p * t)) c (.inl rfl))
    (hd₁ (p * t) c⁻¹ (.inr rfl)) (hd₂ (p * t) c⁻¹ (.inr rfl))
    (hd₃ (p * t) c⁻¹ (.inr rfl)) hstep2
  have hg₁_t : g₁ t = c ^ 3 * (t + p * a₁ ^ 2 * a₂ * c * G₂ t c) /
      (p * a₁ ^ 2 * a₂ * G₁ t c) := hg₁ t
  have hg₂_t : g₂ t = (a₁ * a₂ ^ 2 * c * t + G₁ t c) / (c ^ 4 * G₂ t c) := hg₂ t
  have hg₁_ppt : g₁ (p * (p * t)) =
      (c⁻¹)⁻¹ ^ 3 * (p * (p * t) + p * a₁ ^ 2 * a₂ * (c⁻¹)⁻¹ * G₂ (p * (p * t)) (c⁻¹)⁻¹) /
        (p * a₁ ^ 2 * a₂ * G₁ (p * (p * t)) (c⁻¹)⁻¹) := by
    rw [inv_inv, hg₁ (p * (p * t))]
  have hg₂_ppt : g₂ (p * (p * t)) =
      (a₁ * a₂ ^ 2 * (c⁻¹)⁻¹ * (p * (p * t)) + G₁ (p * (p * t)) (c⁻¹)⁻¹) /
        ((c⁻¹)⁻¹ ^ 4 * G₂ (p * (p * t)) (c⁻¹)⁻¹) := by
    rw [inv_inv, hg₂ (p * (p * t))]
  have hlink : g₁ (p * (p * t)) =
      (a₁ * a₂ ^ 2 * c⁻¹ * (p * t) + G₁ (p * t) c⁻¹) / (c⁻¹ ^ 4 * G₂ (p * t) c⁻¹) := by
    rw [hg₁_ppt, hid2.1]
  have hgb1_eq : c⁻¹ ^ 3 * (p * t + p * a₁ ^ 2 * a₂ * c⁻¹ * G₂ (p * t) c⁻¹) /
      (p * a₁ ^ 2 * a₂ * G₁ (p * t) c⁻¹) = g₂ t := by
    rw [hid1.1, hg₂_t]
  refine ⟨?_, ?_⟩
  · have h1 := hid1.2.2
    rw [← hlink, ← hg₁_t, ← hg₂_t] at h1
    exact h1
  · have h2 := hid2.2.2
    rw [← hg₂_ppt, ← hlink, hgb1_eq, inv_inv] at h2
    rw [h2]
    ring

private lemma exists_deg_root {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} (hn : 2 < n)
    (a b c : K) : ∃ u : K, u ^ n + a * u ^ 2 + b * u + c = 0 := by
  let P := Polynomial.X ^ n + Polynomial.C a * Polynomial.X ^ 2 +
    Polynomial.C b * Polynomial.X + Polynomial.C c
  have hP : P.coeff n = 1 := by
    have h2 : n ≠ 2 := by omega
    have h1 : n ≠ 1 := by omega
    have h0 : n ≠ 0 := by omega
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X, Polynomial.coeff_C, eq_false h2, eq_false h1, eq_false h0,
      ↓reduceIte, add_zero]
  obtain ⟨u, hu⟩ := exists_root_of_coeff_ne_zero P n (by omega) (by rw [hP]; exact one_ne_zero)
  exact ⟨u, by simpa [P] using hu⟩

private lemma exists_qp2NA4_self_pair {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (t d : K) (hd : d = 1 ∨ d = -1) : ∃ u : K, u ≠ 0 ∧ 1 - (d ^ 2)⁻¹ * u ≠ 0 ∧
      1 - d ^ 2 * u ≠ 0 ∧ (u * u - 1) / (1 - d ^ 2 * u) = d * t / u := by
  have hd2 : d ^ 2 = 1 := by rcases hd with rfl | rfl <;> norm_num
  have hex : ∃ u : K, u ≠ 0 ∧ 1 - u ≠ 0 ∧ u ^ 2 + u + d * t = 0 := by
    by_cases hs0 : d * t = 0
    · exact ⟨-1, by norm_num, by norm_num, by rw [hs0]; norm_num⟩
    · by_cases hs2 : 1 + 1 + d * t = 0
      · exact ⟨-2, by norm_num, by norm_num, by linear_combination hs2⟩
      · let P : Polynomial K := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C (d * t)
        have hP2 : P.coeff 2 = 1 := by
          simp only [P, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_X,
            Polynomial.coeff_C]; norm_num
        obtain ⟨u, hu⟩ :=
          exists_root_of_coeff_ne_zero P 2 (by decide) (by rw [hP2]; exact one_ne_zero)
        have hu_eq : u ^ 2 + u + d * t = 0 := by simpa [P] using hu
        refine ⟨u, fun h0 ↦ hs0 (by rw [h0] at hu_eq; linear_combination hu_eq),
          fun h1 ↦ hs2 ?_, hu_eq⟩
        rw [show u = 1 by linear_combination -h1] at hu_eq; linear_combination hu_eq
  obtain ⟨u, hu0, hu1, hueq⟩ := hex
  refine ⟨u, hu0, by simpa [hd2] using hu1, by simpa [hd2] using hu1, ?_⟩
  rw [hd2, one_mul, div_eq_div_iff hu1 hu0]; linear_combination (u - 1) * hueq

private lemma exists_qp2NA4_u {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (t d : K) (ht0 : t ≠ 0) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdm1 : d ≠ -1) :
    ∃ u : K, u ≠ 0 ∧ u ≠ d ∧ (u ^ 2 + d * t) ^ 2 + d * (u + t) = 0 := by
  have hd2_ne : d ^ 2 - 1 ≠ 0 := fun h ↦ (sq_eq_one_iff.mp (sub_eq_zero.mp h)).elim hd1 hdm1
  by_cases hdt1 : d * t + 1 = 0
  · obtain ⟨u, hu_eq⟩ := exists_deg_root (by decide : 2 < 3) (0 : K) (-2) d
    exact ⟨u, fun h ↦ hd0 (by rw [h] at hu_eq; linear_combination hu_eq),
      fun h ↦ hd2_ne (mul_left_cancel₀ hd0 (by rw [h] at hu_eq; linear_combination hu_eq)),
      by linear_combination u * hu_eq + (2 * u ^ 2 + d * t) * hdt1⟩
  · by_cases hdt : d + t = 0
    · obtain ⟨u, hu_eq⟩ := exists_deg_root (by decide : 2 < 3) d (-(d ^ 2)) (d - d ^ 3)
      exact ⟨u,
        fun h ↦ hd2_ne (mul_left_cancel₀ hd0 (by rw [h] at hu_eq; linear_combination -hu_eq)),
        fun h ↦ hd0 (by rw [h] at hu_eq; linear_combination hu_eq),
        by linear_combination (u - d) * hu_eq + (2 * u ^ 2 + d * t - d ^ 2) * d * hdt + d * hdt⟩
    · by_cases hd2t : d ^ 2 + d * t + 1 = 0
      · obtain ⟨u, hu_eq⟩ :=
          exists_deg_root (by decide : 2 < 3) d (-(d ^ 2 + 2)) (-(d * (d ^ 2 + 1)))
        have hd2_1 : d ^ 2 + 1 ≠ 0 := fun h ↦
          ht0 ((mul_eq_zero.mp (by linear_combination hd2t - h)).resolve_left hd0)
        refine ⟨u, fun h ↦ hd2_1 ((mul_eq_zero.mp (show d * (d ^ 2 + 1) = 0 by
            rw [h] at hu_eq; linear_combination -hu_eq)).resolve_left hd0),
          fun h ↦ hd0 ((mul_eq_zero.mp (show (3 : K) * d = 0 by
            rw [h] at hu_eq; linear_combination -hu_eq)).resolve_left (by norm_num)),
          by linear_combination (u - d) * hu_eq + (2 * u ^ 2 + d * t - d ^ 2 - 1) * hd2t + hd2t⟩
      · obtain ⟨u, hu_eq⟩ :=
          exists_deg_root (by decide : 2 < 4) (2 * d * t) d ((d * t) ^ 2 + d * t)
        have hu_eq' : (u ^ 2 + d * t) ^ 2 + d * (u + t) = 0 := by linear_combination hu_eq
        refine ⟨u, fun h ↦ ?_, fun h ↦ ?_, hu_eq'⟩
        · rw [h] at hu_eq'
          exact (mul_eq_zero.mp (show d * t * (d * t + 1) = 0 by linear_combination hu_eq')).elim
            (fun hdz ↦ (mul_eq_zero.mp hdz).elim hd0 ht0) hdt1
        · rw [h] at hu_eq'
          exact (mul_eq_zero.mp (show d * (d + t) * (d ^ 2 + d * t + 1) = 0 by
            linear_combination hu_eq')).elim (fun hl ↦ (mul_eq_zero.mp hl).elim hd0 hdt) hd2t

private lemma exists_qp2NA4_generic_pair {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (t d : K) (hd0 : d ≠ 0) (hd1 : d ≠ 1) (hdm1 : d ≠ -1) :
    ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ 1 - (d ^ 2)⁻¹ * x ≠ 0 ∧ 1 - d ^ 2 * y ≠ 0 ∧
      (x * y - 1) / (1 - d ^ 2 * y) = d * t / x ∧
      (y * x - 1) / (1 - (d ^ 2)⁻¹ * x) = d⁻¹ * t / y := by
  have hd2_ne : d ^ 2 - 1 ≠ 0 := fun h ↦ (sq_eq_one_iff.mp (sub_eq_zero.mp h)).elim hd1 hdm1
  rcases eq_or_ne t 0 with rfl | ht0
  · have hinv : (d ^ 2)⁻¹ - 1 ≠ 0 := fun h ↦ hd2_ne (by
      linear_combination -(d ^ 2) * h + mul_inv_cancel₀ (pow_ne_zero 2 hd0))
    exact ⟨1, 1, one_ne_zero, one_ne_zero,
      by simpa using fun h ↦ hinv (by linear_combination -h),
      by simpa using fun h ↦ hd2_ne (by linear_combination -h), by simp, by simp⟩
  · obtain ⟨u, hu0, hud, hu_eq⟩ := exists_qp2NA4_u t d ht0 hd0 hd1 hdm1
    have hut : u ≠ -t := fun h ↦ by
      by_cases hdt : d + t = 0
      · exact hud (by linear_combination h - hdt)
      · rw [h] at hu_eq
        exact (mul_eq_zero.mp (show t ^ 2 * (d + t) ^ 2 = 0 by linear_combination hu_eq)).elim
          (fun ht2 ↦ ht0 (eq_zero_of_pow_eq_zero ht2))
          (fun hdt2 ↦ hdt (eq_zero_of_pow_eq_zero hdt2))
    have hden : u ^ 2 + d * t ≠ 0 := fun h ↦ by
      rw [h, zero_pow (by decide : 2 ≠ 0), zero_add] at hu_eq
      exact hut (eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hu_eq).resolve_left hd0))
    let x : K := d * u; let y : K := (u + t) / (d * (u ^ 2 + d * t))
    have hx0 : x ≠ 0 := mul_ne_zero hd0 hu0
    have hy0 : y ≠ 0 :=
      div_ne_zero (fun h ↦ hut (eq_neg_of_add_eq_zero_left h)) (mul_ne_zero hd0 hden)
    have hdx0 : 1 - (d ^ 2)⁻¹ * x ≠ 0 := by
      rw [show 1 - (d ^ 2)⁻¹ * x = (d - u) / d by dsimp only [x]; field_simp]
      exact div_ne_zero (sub_ne_zero.mpr hud.symm) hd0
    have hdy0 : 1 - d ^ 2 * y ≠ 0 := by
      rw [show 1 - d ^ 2 * y = u * (u - d) / (u ^ 2 + d * t) by dsimp only [y]; field_simp; ring]
      exact div_ne_zero (mul_ne_zero hu0 (sub_ne_zero.mpr hud)) hden
    refine ⟨x, y, hx0, hy0, hdx0, hdy0, ?_, ?_⟩
    · rw [div_eq_div_iff hdy0 hx0]; dsimp only [x, y]; field_simp; ring
    · rw [div_eq_div_iff hdx0 hy0]
      apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hden))
      have hl : d ^ 2 * (u ^ 2 + d * t) ^ 2 * ((y * x - 1) * y) =
          d * t * (u - d) * (u + t) := by dsimp only [x, y]; field_simp [hd0, hden]; ring
      have hr : d ^ 2 * (u ^ 2 + d * t) ^ 2 * (d⁻¹ * t * (1 - (d ^ 2)⁻¹ * x)) =
          t * (d - u) * (u ^ 2 + d * t) ^ 2 := by dsimp only [x]; field_simp [hd0]
      rw [hl, hr]; linear_combination t * (u - d) * hu_eq

private lemma exists_qp2NA4_orbit_fn {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [DecidableEq K] (t : K) (S : Finset K) (hS : ∃ a : K, a ≠ 0 ∧ S = {a, a⁻¹}) :
    ∃ f : K → K, ∀ d ∈ S, f d ≠ 0 ∧ 1 - (d ^ 2)⁻¹ * f d ≠ 0 ∧
      (f d⁻¹ * f d - 1) / (1 - d ^ 2 * f d⁻¹) = d * t / f d := by
  obtain ⟨a, ha0, hS_eq⟩ := hS; subst hS_eq
  by_cases ha1 : a = 1 ∨ a = -1
  · obtain ⟨u, hu0, hu_inv, _, hueq⟩ := exists_qp2NA4_self_pair t a ha1
    refine ⟨fun _ ↦ u, fun d hd ↦ ?_⟩
    have hainv : a⁻¹ = a := by rcases ha1 with rfl | rfl <;> norm_num
    have hda : d = a := by simpa [hainv] using hd
    subst hda; simpa [hainv] using ⟨hu0, hu_inv, hueq⟩
  · push Not at ha1
    obtain ⟨x, y, hx0, hy0, hdx0, hdy0, _, heq2⟩ :=
      exists_qp2NA4_generic_pair t a ha0 ha1.1 ha1.2
    have han : a⁻¹ ≠ a := fun h ↦ (mul_eq_zero.mp (show (a - 1) * (a + 1) = 0 by
      linear_combination -a * h + mul_inv_cancel₀ ha0)).elim
        (fun h1 ↦ ha1.1 (sub_eq_zero.mp h1)) (fun h2 ↦ ha1.2 (eq_neg_of_add_eq_zero_left h2))
    refine ⟨fun z ↦ if z = a then x else y, fun d hd ↦ ?_⟩
    rcases Finset.mem_insert.mp hd with rfl | hmem
    · simp only [↓reduceIte, han]; exact ⟨hx0, hdx0, by rwa [mul_comm y x]⟩
    · have hda : d = a⁻¹ := Finset.mem_singleton.mp hmem
      subst hda; simp only [han, ↓reduceIte, inv_inv, inv_pow]
      exact ⟨hy0, hdy0, by simpa [mul_comm x y] using heq2⟩

/-- Global non-vacuity witness over any algebraically closed field of characteristic zero
(with `p = 1, a₁ = 1, a₂ = 1, c = 2`), jointly inhabiting `IsQP2NA4Solution`, all hypotheses of
`qpV_of_qp2NA4_one`, and `IsQPV`. -/
theorem qp2NA4_one_nonvacuous_isAlgClosed (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ (G₁ G₂ : K → K → K) (g₁ g₂ : K → K),
      (∀ t d, d ≠ 0 → G₁ t d ≠ 0) ∧ (∀ t d, d ≠ 0 → G₂ t d ≠ 0) ∧
      (∀ t d, d ≠ 0 → (1 : K) ^ 3 - (d ^ 2)⁻¹ * G₁ t d ≠ 0) ∧
      (∀ t d, d ≠ 0 → 1 - (1 : K) ^ 3 * (d ^ 2)⁻¹ * G₂ (1 * t) d⁻¹ ≠ 0) ∧
      (∀ t d, d ≠ 0 → (1 : K) ^ 3 - d ^ 2 * G₂ t d ≠ 0) ∧
      IsQP2NA4Solution 1 1 ![1, 1] ![G₁, G₂] ∧
      (∀ t, g₁ t = (2 : K) ^ 3 * (t + 1 * 1 ^ 2 * 1 * 2 * G₂ t 2) /
        (1 * 1 ^ 2 * 1 * G₁ t 2)) ∧
      (∀ t, g₂ t = (1 * 1 ^ 2 * 2 * t + G₁ t 2) / ((2 : K) ^ 4 * G₂ t 2)) ∧
      IsQPV 1 1 1 2 g₁ g₂ := by
  classical
  let orbFn (t : K) (S : Finset K) : K → K :=
    if h : ∃ a : K, a ≠ 0 ∧ S = {a, a⁻¹} then Classical.choose (exists_qp2NA4_orbit_fn t S h)
    else fun _ ↦ 1
  let G₁ : K → K → K := fun t d ↦ if d = 0 then 1 else orbFn t {d, d⁻¹} d
  let G₂ : K → K → K := fun t d ↦ G₁ t d⁻¹
  have hG₁_prop : ∀ t d, d ≠ 0 → G₁ t d ≠ 0 ∧ 1 - (d ^ 2)⁻¹ * G₁ t d ≠ 0 ∧
      (G₂ t d * G₁ t d - 1) / (1 - d ^ 2 * G₂ t d) = d * t / G₁ t d := by
    intro t d hd
    have hex : ∃ a : K, a ≠ 0 ∧ ({d, d⁻¹} : Finset K) = {a, a⁻¹} := ⟨d, hd, rfl⟩
    have hfn : orbFn t {d, d⁻¹} = Classical.choose (exists_qp2NA4_orbit_fn t {d, d⁻¹} hex) := by
      simp only [orbFn, hex, ↓reduceDIte]
    have hG₁d : G₁ t d = orbFn t {d, d⁻¹} d := by simp only [G₁, hd, ↓reduceIte]
    have hG₂d : G₂ t d = orbFn t {d, d⁻¹} d⁻¹ := by
      simp only [G₂, G₁, inv_ne_zero hd, ↓reduceIte, inv_inv, Finset.pair_comm]
    have hspec := Classical.choose_spec (exists_qp2NA4_orbit_fn t {d, d⁻¹} hex) d
      (Finset.mem_insert_self d {d⁻¹})
    rwa [← hfn, ← hG₁d, ← hG₂d] at hspec
  have hG₁_ne : ∀ t d, d ≠ 0 → G₁ t d ≠ 0 := fun t d hd ↦ (hG₁_prop t d hd).1
  have hG₂_ne : ∀ t d, d ≠ 0 → G₂ t d ≠ 0 := fun t d hd ↦ hG₁_ne t d⁻¹ (inv_ne_zero hd)
  have hd₁ : ∀ t d, d ≠ 0 → (1 : K) ^ 3 - (d ^ 2)⁻¹ * G₁ t d ≠ 0 := fun t d hd ↦ by
    simpa only [one_pow] using (hG₁_prop t d hd).2.1
  have hd₂ : ∀ t d, d ≠ 0 → 1 - (1 : K) ^ 3 * (d ^ 2)⁻¹ * G₂ (1 * t) d⁻¹ ≠ 0 := fun t d hd ↦ by
    simpa only [G₂, inv_inv, one_pow, one_mul] using (hG₁_prop t d hd).2.1
  have hd₃ : ∀ t d, d ≠ 0 → (1 : K) ^ 3 - d ^ 2 * G₂ t d ≠ 0 := fun t d hd ↦ by
    simpa only [G₂, inv_pow, inv_inv, one_pow] using (hG₁_prop t d⁻¹ (inv_ne_zero hd)).2.1
  have hsol : IsQP2NA4Solution 1 1 ![1, 1] ![G₁, G₂] := by
    intro t d i
    rcases eq_or_ne d 0 with rfl | hd
    · fin_cases i <;> simp [G₁, G₂, cSignPow]
    · have h0 := (hG₁_prop t d hd).2.2
      fin_cases i
      · simp only [Nat.reduceMul, Nat.reduceAdd, zero_add, cSignPow_one, Nat.one_lt_ofNat,
          ↓reduceDIte, Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, G₂, inv_inv, one_pow, one_mul]
        rw [mul_comm (G₁ t d⁻¹) (G₁ t d)]
      · simp only [Nat.reduceMul, Nat.reduceAdd, Fin.val_one, cSignPow_two, lt_self_iff_false,
          ↓reduceDIte, Fin.prod_univ_two, Fin.prod_univ_one, Fin.val_zero, zero_add, mul_zero,
          Fin.mk_zero, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, pow_one, one_pow, one_mul]
        simp only [G₂] at h0; simp only [G₂, inv_inv]
        rw [mul_comm (G₁ t d) (G₁ t d⁻¹)]; exact h0
  let g₁ : K → K := fun t ↦
    (2 : K) ^ 3 * (t + 1 * 1 ^ 2 * 1 * 2 * G₂ t 2) / (1 * 1 ^ 2 * 1 * G₁ t 2)
  let g₂ : K → K := fun t ↦ (1 * 1 ^ 2 * 2 * t + G₁ t 2) / ((2 : K) ^ 4 * G₂ t 2)
  have h2 : ∀ d : K, d = 2 ∨ d = 2⁻¹ → d ≠ 0 := by rintro d (rfl | rfl) <;> norm_num
  exact ⟨G₁, G₂, g₁, g₂, hG₁_ne, hG₂_ne, hd₁, hd₂, hd₃, hsol, fun _ ↦ rfl, fun _ ↦ rfl,
    qpV_of_qp2NA4_one 1 1 1 2 G₁ G₂ g₁ g₂ one_ne_zero one_ne_zero one_ne_zero (by norm_num)
      (fun t d hd ↦ hG₁_ne t d (h2 d hd)) (fun t d hd ↦ hG₂_ne t d (h2 d hd))
      (fun t d hd ↦ hd₁ t d (h2 d hd)) (fun t d hd ↦ hd₂ t d (h2 d hd))
      (fun t d hd ↦ hd₃ t d (h2 d hd)) hsol (fun _ ↦ rfl) (fun _ ↦ rfl)⟩

private def erratumG₁ (t c : ℚ) : ℚ :=
  if t = 1 ∧ c = 2 then 1
  else if t = 2 ∧ c = 1 / 2 then 2 / 3
  else if t = 4 ∧ c = 2 then 411 / 224
  else 0

private def erratumG₂ (t c : ℚ) : ℚ :=
  if t = 1 ∧ c = 2 then 1
  else if t = 2 ∧ c = 1 / 2 then 5
  else if t = 4 ∧ c = 2 then 97 / 80
  else 0

private def erratumg₁ (t : ℚ) : ℚ :=
  (2 : ℚ) ^ 3 * (t + 2 * 1 ^ 2 * 2 * 2 * erratumG₂ t 2) /
    (2 * 1 ^ 2 * 2 * erratumG₁ t 2)

private def erratumg₂ (t : ℚ) : ℚ :=
  (1 * 2 ^ 2 * 2 * t + erratumG₁ t 2) / ((2 : ℚ) ^ 4 * erratumG₂ t 2)

/-- Explicit rational counterexample over `ℚ` at `t = 1, p = 2, a₁ = 1, a₂ = 2, c = 2` showing
that the printed first equation of `\eqref{eqn:intro_dPV}` in `arXiv:2304.03467v1` fails while
the $q\mathrm{P}^{(2)}(A_4^{(1)})$ step equations and the corrected $q\mathrm{P}_{\mathrm{V}}$
equations both hold with all denominators non-zero. -/
theorem erratum_intro_dPV_printed_false :
    ∃ (G₁ G₂ : ℚ → ℚ → ℚ) (g₁ g₂ : ℚ → ℚ),
      (∀ t, g₁ t = (2 : ℚ) ^ 3 * (t + 2 * 1 ^ 2 * 2 * 2 * G₂ t 2) /
        (2 * 1 ^ 2 * 2 * G₁ t 2)) ∧
      (∀ t, g₂ t = (1 * 2 ^ 2 * 2 * t + G₁ t 2) / ((2 : ℚ) ^ 4 * G₂ t 2)) ∧
      IsQP2NA4Step 1 2 1 2 ![1, 2] ![G₁ 1 2, G₂ 1 2] ![G₁ (2 * 1) (2 : ℚ)⁻¹, G₂ (2 * 1) (2 : ℚ)⁻¹] ∧
      IsQP2NA4Step 1 2 (2 * 1) (2 : ℚ)⁻¹ ![1, 2]
        ![G₁ (2 * 1) (2 : ℚ)⁻¹, G₂ (2 * 1) (2 : ℚ)⁻¹]
        ![G₁ (2 * (2 * 1)) ((2 : ℚ)⁻¹)⁻¹, G₂ (2 * (2 * 1)) ((2 : ℚ)⁻¹)⁻¹] ∧
      (G₁ 1 2 ≠ 0 ∧ G₂ 1 2 ≠ 0 ∧ G₁ 2 (1 / 2) ≠ 0 ∧ G₂ 2 (1 / 2) ≠ 0 ∧
        G₁ 4 2 ≠ 0 ∧ G₂ 4 2 ≠ 0 ∧
        (1 : ℚ) ^ 3 - ((2 : ℚ) ^ 2)⁻¹ * G₁ 1 2 ≠ 0 ∧
        1 - (2 : ℚ) ^ 3 * ((2 : ℚ) ^ 2)⁻¹ * G₂ 2 (1 / 2) ≠ 0 ∧
        (2 : ℚ) ^ 3 - (2 : ℚ) ^ 2 * G₂ 1 2 ≠ 0 ∧
        (1 : ℚ) ^ 3 - (((2 : ℚ)⁻¹) ^ 2)⁻¹ * G₁ 2 (1 / 2) ≠ 0 ∧
        1 - (2 : ℚ) ^ 3 * (((2 : ℚ)⁻¹) ^ 2)⁻¹ * G₂ 4 2 ≠ 0 ∧
        (2 : ℚ) ^ 3 - ((2 : ℚ)⁻¹) ^ 2 * G₂ 2 (1 / 2) ≠ 0 ∧
        (2 : ℚ) * 1 ^ 4 * 2 * (2 * g₂ 1 - 1 * (2 : ℚ)⁻¹ * 1) ≠ 0 ∧
        (2 : ℚ) * 1 ^ 4 * 2 * (2 * g₁ (2 * (2 * 1)) - 2 * 1 * 2 * 1) ≠ 0) ∧
      ((g₁ (2 * (2 * 1)) * g₂ 1 - 1) * (g₁ 1 * g₂ 1 - 1) =
        (1 ^ 2 * (g₂ 1 + 2 * 1 ^ 3 * 2 ^ 3 * (2 : ℚ)⁻¹ ^ 2) *
            (2 * 1 ^ 3 * 2 ^ 3 * 2 ^ 2 * g₂ 1 + 1)) /
          (2 * 1 ^ 4 * 2 * (2 * g₂ 1 - 1 * (2 : ℚ)⁻¹ * 1)) ∧
      (g₂ (2 * (2 * 1)) * g₁ (2 * (2 * 1)) - 1) * (g₂ 1 * g₁ (2 * (2 * 1)) - 1) =
        (2 ^ 2 * 1 ^ 2 * (g₁ (2 * (2 * 1)) + 2 * 1 ^ 3 * 2 ^ 3 * 2 ^ 2) *
            (2 * 1 ^ 3 * 2 ^ 3 * (2 : ℚ)⁻¹ ^ 2 * g₁ (2 * (2 * 1)) + 1)) /
          (2 * 1 ^ 4 * 2 * (2 * g₁ (2 * (2 * 1)) - 2 * 1 * 2 * 1))) ∧
      ¬ IsQPVPrinted 2 1 2 2 g₁ g₂ := by
  refine ⟨erratumG₁, erratumG₂, erratumg₁, erratumg₂, fun _ ↦ rfl, fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;>
      simp only [Nat.reduceMul, Nat.reduceAdd, Fin.val_zero, Fin.val_one, zero_add,
        Nat.one_lt_ofNat, lt_self_iff_false, ↓reduceDIte, Fin.mk_one, cSignPow_one, cSignPow_two,
        Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      norm_num [erratumG₁, erratumG₂]
  · intro i
    fin_cases i <;>
      simp only [Nat.reduceMul, Nat.reduceAdd, Fin.val_zero, Fin.val_one, zero_add,
        Nat.one_lt_ofNat, lt_self_iff_false, ↓reduceDIte, Fin.mk_one, cSignPow_one, cSignPow_two,
        Fin.prod_univ_two, Fin.prod_univ_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] <;>
      norm_num [erratumG₁, erratumG₂]
  · norm_num [erratumG₁, erratumG₂, erratumg₁, erratumg₂]
  · norm_num [erratumG₁, erratumG₂, erratumg₁, erratumg₂]
  · intro h
    have h1 := (h 1).1
    norm_num [erratumG₁, erratumG₂, erratumg₁, erratumg₂] at h1

end QP2NA4AndQPV

end Papers.arxiv_2304_03467
