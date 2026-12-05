module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v1), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder
public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAlgebraic.SignInvariant
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import PaperLib.Analysis.Analytic.Complexification
import PaperLib.RingTheory.Polynomial.ModularResultant
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Analytic.Complexification.Weierstrass
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.Complex.Weierstrass
import TauCeti.Analysis.Polynomial.ContinuityOfRoots.Basic
import TauCeti.Analysis.Polynomial.Monic.RootBound
import TauCeti.Analysis.Polynomial.MultipleRoots.Submanifold
import TauCeti.Analysis.Polynomial.Order
import TauCeti.RingTheory.Polynomial.Monic.OfCoeff
import TauCeti.RingTheory.Polynomial.Resultant.Basic
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Delineability of Varieties for Equational Constraints (Section 5)

Formalization of Section 5 of Davenport, England, McCallum, and Uncu,
*Iterated Resultants and Rational Functions in Real Quantifier Elimination* (`arXiv:2312.16210v1`),
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Refutation of uncorrected Theorem 5.2** (`refute_theorem_5_2_uncorrected`): the original
   McCallum–Brown (2009) Theorem 4.2 omitted `h` from the generalized resultant hypothesis; we
   exhibit an explicit counterexample (`sec52PolyF`, `sec52PolyG`, `sec52PolyH`, `sec52PolyR`)
   satisfying every hypothesis with `IsGeneralizedDiscriminant ![f, g] R` while `h` changes sign on
   the unique analytic section, together with structural lemmas
   (`not_signInvariant_of_independent_R`, `empty_variety_of_rename_inl_mem_span_of_eval_ne_zero`).
2. **Full proof of corrected Theorem 5.3** (`theorem_5_3_signInvariant_on_section`,
   `theorem_5_3_all_sections`): restoring `IsGeneralizedResultant ![f, g] h R`, we formalize the
   complete analytic-algebraic proof via symmetry reduction to `∂f/∂z ≠ 0`, Hensel/implicit
   root extraction `ξ`, Walker's intersection-multiplicity lemma, Weierstrass preparation and
   division (`P = P₁ * u`, `T = P₁ * Q + T*`), root containment, fixed-bound Sylvester resultant
   `R* = res_y(P₁, T*)`, the principal-ideal Rückert Nullstellensatz, McCallum's order-constancy
   propagation lemma, and unique-root identification.
3. **Conjecture 5.4 and unconditional `t = 1` case** (`conjecture_5_4_statement`,
   `conjecture_5_4_fin_one`, `conjecture_5_4_fin_one_of_orderAt_discr_eq`): statement of the
   general `t ≥ 1` equational variety delineability conjecture and unconditional proofs for `t = 1`.

## Source correspondence

* `arXiv:2312.16210v1`, Section 5.1 (`[McCallumBrown2009, Theorem 4.2 with omission]`):
  `Theorem52UncorrectedStatement`, `sec52PolyF`, `sec52PolyG`, `sec52PolyH`, `sec52PolyR`,
  `sec52Section`, `refute_theorem_5_2_uncorrected`, `not_signInvariant_of_independent_R`,
  `empty_variety_of_rename_inl_mem_span_of_eval_ne_zero`.
* `arXiv:2312.16210v1`, Section 5.1–5.2 (`[McCallumBrown2009, Theorem 4.2 corrected]`):
  `theorem_5_3_signInvariant_on_section`, `theorem_5_3_all_sections`.
* `arXiv:2312.16210v1`, Section 5.3 (Conjecture 5.4 and `t = 1` base case):
  `conjecture_5_4_statement`, `conjecture_5_4_fin_one`,
  `conjecture_5_4_fin_one_of_orderAt_discr_eq`.

## Formalization Notes

None. (Section 5.1 explicitly identifies and corrects the omission in McCallum–Brown 2009
Theorem 4.2.)
-/

public section

namespace Papers.arxiv_2312_16210

open AlgebraicGeometry Filter Function Metric Polynomial Set Topology

/-! ### Section 5.1: Refutation of Uncorrected Theorem 5.2 -/

section UncorrectedTheorem52

/-- The uncorrected version of McCallum–Brown (2009) Theorem 4.2 (Theorem 5.2 in
`arXiv:2312.16210v1`), in which `R(x)` is assumed only to be a nonzero order-invariant generalized
discriminant of `f` and `g` (leaving `h` unconstrained apart from positive fiber degree). -/
def Theorem52UncorrectedStatement : Prop :=
  ∀ {d dim : ℕ} (f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ) (R : MvPolynomial (Fin d) ℝ)
    (S : Set (Fin d → ℝ)),
    0 < fiberTotalDegree f →
    0 < fiberTotalDegree g →
    0 < fiberTotalDegree h →
    IsGeneralizedDiscriminant ![f, g] R →
    R ≠ 0 →
    TauCeti.IsAnalyticSubmanifold dim S →
    IsConnected S →
    IsAnalyticVarietyDelineable dim ![f, g] S →
    (∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y) →
    (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) →
    ∀ {θ : (Fin d → ℝ) → (Fin 2 → ℝ)} {m : ℕ},
      TauCeti.AnalyticOnSubmanifold dim θ S →
      (∀ x ∈ S, MvPolynomial.eval (Sum.elim x (θ x)) f = 0 ∧
        MvPolynomial.eval (Sum.elim x (θ x)) g = 0) →
      0 < m →
      (∀ x ∈ S, complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞)) →
      TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x (θ x)) h) S

/-- Counterexample first polynomial `f(x, y, z) = y - z - x`. -/
noncomputable def sec52PolyF : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
  MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0)

/-- Counterexample second polynomial `g(x, y, z) = y + z - x`. -/
noncomputable def sec52PolyG : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
  MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0)

/-- Counterexample unconstrained polynomial `h(x, y, z) = y + z`. -/
noncomputable def sec52PolyH : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
  MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inr 1)

/-- Counterexample generalized discriminant `R(x) = 1`. -/
noncomputable def sec52PolyR : MvPolynomial (Fin 1) ℝ := 1

/-- The unique analytic section `θ(x) = (x, 0)` of `V(sec52PolyF, sec52PolyG)` over `ℝ`. -/
noncomputable def sec52Section : (Fin 1 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0, 0]

theorem sec52PolyF_def : sec52PolyF =
    MvPolynomial.X (Sum.inr 0) - MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0) := by
  rw [sec52PolyF]

theorem sec52PolyG_def : sec52PolyG =
    MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 0) := by
  rw [sec52PolyG]

theorem sec52PolyH_def :
    sec52PolyH = MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inr 1) := by
  rw [sec52PolyH]

theorem sec52PolyR_def : sec52PolyR = 1 := by rw [sec52PolyR]

@[simp] theorem sec52Section_apply (x : Fin 1 → ℝ) : sec52Section x = ![x 0, 0] := by
  rw [sec52Section]

private lemma specializeBase_sub {d t : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin d → S) (f g : MvPolynomial (Fin d ⊕ Fin t) R) :
    specializeBase φ x (f - g) = specializeBase φ x f - specializeBase φ x g := by
  simp only [specializeBase_def, map_sub]

private lemma eval_sec52PolyF (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) sec52PolyF = y 0 - y 1 - x 0 := by
  simp [sec52PolyF]

private lemma eval_sec52PolyG (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) sec52PolyG = y 0 + y 1 - x 0 := by
  simp [sec52PolyG]

private lemma eval_sec52PolyH (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    MvPolynomial.eval (Sum.elim x y) sec52PolyH = y 0 + y 1 := by
  simp [sec52PolyH]

private lemma fiberTotalDegree_sec52_pos {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (hp : MvPolynomial.eval ![0, 0] (specializeBase (RingHom.id ℝ) 0 p) ≠
      MvPolynomial.eval ![1, 0] (specializeBase (RingHom.id ℝ) 0 p)) :
    0 < fiberTotalDegree p := by
  rw [Nat.pos_iff_ne_zero]
  intro hdeg
  have hle : (specializeBase (RingHom.id ℝ) 0 p).totalDegree ≤ 0 :=
    (totalDegree_specializeBase_le (RingHom.id ℝ) 0 p).trans_eq hdeg
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hle)
  apply hp
  rw [hc, MvPolynomial.eval_C, MvPolynomial.eval_C]

private lemma sub_C_eval_zero_mem_span_X {t : ℕ} (p : MvPolynomial (Fin t) ℂ) :
    p - MvPolynomial.C (MvPolynomial.eval 0 p) ∈
      Ideal.span (Set.range (MvPolynomial.X : Fin t → MvPolynomial (Fin t) ℂ)) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p j _ =>
    rw [map_mul, MvPolynomial.eval_X, Pi.zero_apply, mul_zero, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span (Set.mem_range_self j))

private lemma sec52_complexIntersectionMult (x : Fin 1 → ℝ) :
    complexIntersectionMult
      (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![sec52PolyF, sec52PolyG] l))
      (fun i ↦ (sec52Section x i : ℂ)) = 1 := by
  let v : Fin 2 → ℂ := fun i ↦ (sec52Section x i : ℂ)
  let τ : Fin 2 → MvPolynomial (Fin 2) ℂ := fun j ↦ MvPolynomial.X j + MvPolynomial.C (v j)
  let G : Fin 2 → MvPolynomial (Fin 2) ℂ :=
    fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![sec52PolyF, sec52PolyG] l)
  have hv0 : v 0 = (x 0 : ℂ) := by simp [v]
  have hv1 : v 1 = 0 := by simp [v]
  have hG_trans : (fun i : Fin 2 ↦ MvPolynomial.aeval τ (G i)) =
      ![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1] := by
    funext i
    fin_cases i
    · change MvPolynomial.aeval τ (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ))
          sec52PolyF) = MvPolynomial.X 0 - MvPolynomial.X 1
      rw [sec52PolyF_def, specializeBase_sub, specializeBase_sub, specializeBase_X_inr,
        specializeBase_X_inr, specializeBase_X_inl, map_sub, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      simp only [τ, hv0, hv1, map_zero]; ring
    · change MvPolynomial.aeval τ (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ))
          sec52PolyG) = MvPolynomial.X 0 + MvPolynomial.X 1
      rw [sec52PolyG_def, specializeBase_sub, specializeBase_add, specializeBase_X_inr,
        specializeBase_X_inr, specializeBase_X_inl, map_sub, map_add, MvPolynomial.aeval_X,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      simp only [τ, hv0, hv1, map_zero]; ring
  have heq := complexIntersectionMult_translate G 0 v
  rw [zero_add, hG_trans] at heq
  rw [← heq, complexIntersectionMult_def]
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I := Ideal.span (Set.range fun i : Fin 2 ↦
    φ (![MvPolynomial.X 0 - MvPolynomial.X 1, MvPolynomial.X 0 + MvPolynomial.X 1] i))
  have hI : I = IsLocalRing.maximalIdeal Rloc := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt (0 : Fin 2 → ℂ)),
        Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff, not_not]
      fin_cases i <;> simp
    · intro z hz
      refine Localization.induction_on z (fun ⟨p, s⟩ hmem ↦ ?_) hz
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hmem
      change ¬ IsUnit (Localization.mk p s) at hmem
      rw [Localization.mk_eq_mk'_apply, IsLocalization.AtPrime.isUnit_mk'_iff] at hmem
      have hp0 : MvPolynomial.eval 0 p = 0 := by simpa [mem_maximalIdealAt_iff] using hmem
      change Localization.mk p s ∈ I
      rw [Localization.mk_eq_mk'_apply, IsLocalization.mk'_eq_mul_mk'_one]
      refine I.mul_mem_right _ ?_
      have h0 : φ (MvPolynomial.X 0 - MvPolynomial.X 1) ∈ I := Ideal.subset_span ⟨0, rfl⟩
      have h1 : φ (MvPolynomial.X 0 + MvPolynomial.X 1) ∈ I := Ideal.subset_span ⟨1, rfl⟩
      have hhalf : (MvPolynomial.C (2⁻¹ : ℂ) * 2 : MvPolynomial (Fin 2) ℂ) = 1 := by
        rw [show (2 : MvPolynomial (Fin 2) ℂ) = MvPolynomial.C 2 from (map_ofNat _ 2).symm,
          ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
      have hX0 : φ (MvPolynomial.X 0) ∈ I := by
        have h : MvPolynomial.X (0 : Fin 2) = MvPolynomial.C (2⁻¹ : ℂ) *
            ((MvPolynomial.X 0 - MvPolynomial.X 1) + (MvPolynomial.X 0 + MvPolynomial.X 1)) := by
          calc (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) =
                (MvPolynomial.C (2⁻¹ : ℂ) * 2) * MvPolynomial.X 0 := by rw [hhalf, one_mul]
            _ = _ := by ring
        rw [h, map_mul, map_add]; exact I.mul_mem_left _ (I.add_mem h0 h1)
      have hX1 : φ (MvPolynomial.X 1) ∈ I := by
        have h : MvPolynomial.X (1 : Fin 2) = MvPolynomial.C (2⁻¹ : ℂ) *
            ((MvPolynomial.X 0 + MvPolynomial.X 1) - (MvPolynomial.X 0 - MvPolynomial.X 1)) := by
          calc (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ) =
                (MvPolynomial.C (2⁻¹ : ℂ) * 2) * MvPolynomial.X 1 := by rw [hhalf, one_mul]
            _ = _ := by ring
        rw [h, map_mul, map_sub]; exact I.mul_mem_left _ (I.sub_mem h1 h0)
      have hle : Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ)) ≤
          Ideal.comap φ I := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        fin_cases j <;> assumption
      have hsub_mem := sub_C_eval_zero_mem_span_X p
      rw [hp0, map_zero, sub_zero] at hsub_mem
      exact hle hsub_mem
  change Module.length Rloc (Rloc ⧸ I) = 1
  rw [hI]
  have : IsSimpleModule Rloc (Rloc ⧸ IsLocalRing.maximalIdeal Rloc) :=
    isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal Rloc).out
  exact Module.length_eq_one Rloc (Rloc ⧸ IsLocalRing.maximalIdeal Rloc)

/-- Explicit counterexample refuting the uncorrected Theorem 5.2 (under the generalized discriminant
reading `IsGeneralizedDiscriminant ![f, g] R` of the omitted `h`). -/
theorem refute_theorem_5_2_uncorrected : ¬ Theorem52UncorrectedStatement := by
  intro H
  have hS_sub : TauCeti.IsAnalyticSubmanifold 1 (Set.univ : Set (Fin 1 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hf_deg : 0 < fiberTotalDegree sec52PolyF :=
    fiberTotalDegree_sec52_pos sec52PolyF (by simp [sec52PolyF])
  have hg_deg : 0 < fiberTotalDegree sec52PolyG :=
    fiberTotalDegree_sec52_pos sec52PolyG (by simp [sec52PolyG])
  have hh_deg : 0 < fiberTotalDegree sec52PolyH :=
    fiberTotalDegree_sec52_pos sec52PolyH (by simp [sec52PolyH])
  have hR_disc : IsGeneralizedDiscriminant ![sec52PolyF, sec52PolyG] sec52PolyR := by
    rw [isGeneralizedDiscriminant_iff, sec52PolyR]
    have hjac : fiberJacobianDet ![sec52PolyF, sec52PolyG] =
        (2 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) := by
      rw [fiberJacobianDet_two]; simp [sec52PolyF, sec52PolyG]; norm_num
    have hmem : (2 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) ∈
        Ideal.span (Set.range ![sec52PolyF, sec52PolyG] ∪
          {fiberJacobianDet ![sec52PolyF, sec52PolyG]}) :=
      hjac ▸ Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _))
    have h1 : (1 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) = MvPolynomial.C (2⁻¹ : ℝ) * 2 := by
      rw [← map_ofNat (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) 2, ← map_mul]
      norm_num
    simpa [h1] using Ideal.mul_mem_left _ (MvPolynomial.C (2⁻¹ : ℝ)) hmem
  have hR_ne : sec52PolyR ≠ 0 := by simp [sec52PolyR]
  have hR_ord : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ y ∈ (Set.univ : Set (Fin 1 → ℝ)),
      sec52PolyR.orderAt x = sec52PolyR.orderAt y := fun x _ y _ ↦ by simp [sec52PolyR]
  have hreg : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)), ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) sec52PolyF = 0 →
      MvPolynomial.eval (Sum.elim x y) sec52PolyG = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) sec52PolyF) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) sec52PolyF) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) sec52PolyG) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) sec52PolyG) ≠ 0 :=
    fun _ _ _ _ _ ↦ .inl (by simp [sec52PolyF])
  have hθ_an : TauCeti.AnalyticOnSubmanifold 1 sec52Section Set.univ :=
    (show AnalyticOnNhd ℝ sec52Section Set.univ from fun x _ ↦ analyticAt_pi_iff.2 fun i ↦ by
      fin_cases i
      · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt x
      · exact analyticAt_const).analyticOnSubmanifold hS_sub
  have hθ_zero : ∀ x ∈ (Set.univ : Set (Fin 1 → ℝ)),
      MvPolynomial.eval (Sum.elim x (sec52Section x)) sec52PolyF = 0 ∧
      MvPolynomial.eval (Sum.elim x (sec52Section x)) sec52PolyG = 0 := fun x _ ↦ by
    simp [eval_sec52PolyF, eval_sec52PolyG]
  have hdelin : IsAnalyticVarietyDelineable 1 ![sec52PolyF, sec52PolyG] Set.univ := by
    rw [isAnalyticVarietyDelineable_iff]
    refine ⟨1, fun _ ↦ sec52Section, fun _ ↦ 1, fun _ ↦ hθ_an,
      fun i j hij ↦ by fin_cases i; fin_cases j; exact absurd rfl hij, fun x _ y ↦ ?_,
      fun _ ↦ one_pos, fun _ x _ ↦ sec52_complexIntersectionMult x⟩
    constructor
    · intro hl; refine ⟨0, ?_⟩
      have hf0 := hl 0; have hg0 := hl 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eval_sec52PolyF,
        eval_sec52PolyG] at hf0 hg0
      ext i; fin_cases i <;> simp <;> linarith
    · rintro ⟨_, rfl⟩ l; fin_cases l <;> simp [eval_sec52PolyF, eval_sec52PolyG]
  have hsign := H sec52PolyF sec52PolyG sec52PolyH sec52PolyR Set.univ hf_deg hg_deg hh_deg
    hR_disc hR_ne hS_sub isConnected_univ hdelin hR_ord hreg hθ_an hθ_zero one_pos
    (fun x _ ↦ sec52_complexIntersectionMult x)
  rw [TauCeti.signInvariant_def] at hsign
  have hneg := hsign (fun _ ↦ (-1 : ℝ)) (Set.mem_univ _) (fun _ ↦ (1 : ℝ)) (Set.mem_univ _)
  simp only [eval_sec52PolyH, sec52Section_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_zero] at hneg
  rw [sign_neg (by norm_num : (-1 : ℝ) < 0), sign_pos (by norm_num : (0 : ℝ) < 1)] at hneg
  exact absurd hneg (by decide)

/-- Whenever `S` has at least two distinct points and a section `θ` is fixed, *no* constraint on
`(f, g, R, S)` independent of `h` can prevent a positive-fiber-degree polynomial `h` from changing
sign along `θ`. -/
theorem not_signInvariant_of_independent_R {d : ℕ} {S : Set (Fin d → ℝ)}
    {x₁ x₂ : Fin d → ℝ} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hne : x₁ ≠ x₂)
    (θ : (Fin d → ℝ) → (Fin 2 → ℝ)) :
    ∃ h : MvPolynomial (Fin d ⊕ Fin 2) ℝ, 0 < fiberTotalDegree h ∧
      ¬ TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x (θ x)) h) S := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, x₁ i₀ ≠ x₂ i₀ := by
    by_contra! hall; exact hne (funext hall)
  let Δθ : ℝ := (θ x₂ 0 + θ x₂ 1) - (θ x₁ 0 + θ x₁ 1)
  let c : ℝ := (1 - Δθ) / (x₂ i₀ - x₁ i₀)
  let h : MvPolynomial (Fin d ⊕ Fin 2) ℝ :=
    MvPolynomial.C c * (MvPolynomial.X (Sum.inl i₀) - MvPolynomial.C (x₁ i₀)) +
      (MvPolynomial.X (Sum.inr 0) + MvPolynomial.X (Sum.inr 1)) -
      MvPolynomial.C (θ x₁ 0 + θ x₁ 1)
  refine ⟨h, fiberTotalDegree_sec52_pos h (by simp [h]), fun hinv ↦ ?_⟩
  have hdiff : x₂ i₀ - x₁ i₀ ≠ 0 := sub_ne_zero.2 hi₀.symm
  have h1 : MvPolynomial.eval (Sum.elim x₁ (θ x₁)) h = 0 := by simp [h]
  have h2 : MvPolynomial.eval (Sum.elim x₂ (θ x₂)) h = 1 := by
    simp only [h, map_sub, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      Sum.elim_inl, Sum.elim_inr]
    have hc_mul : c * (x₂ i₀ - x₁ i₀) = 1 - Δθ := div_mul_cancel₀ _ hdiff
    dsimp only [Δθ] at hc_mul ⊢
    linear_combination hc_mul
  rw [TauCeti.signInvariant_def] at hinv
  have heq := hinv x₁ hx₁ x₂ hx₂
  rw [h1, h2, sign_zero, sign_pos one_pos] at heq
  exact absurd heq (by decide)

/-- Under the literal reading `MvPolynomial.rename Sum.inl R ∈ Ideal.span {f, g}`, if `R` vanishes
nowhere on `S`, then the variety `V(f, g)` over `S` is empty. -/
theorem empty_variety_of_rename_inl_mem_span_of_eval_ne_zero {d t : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin t) ℝ} {R : MvPolynomial (Fin d) ℝ} {S : Set (Fin d → ℝ)}
    (hR : MvPolynomial.rename Sum.inl R ∈
      Ideal.span ({f, g} : Set (MvPolynomial (Fin d ⊕ Fin t) ℝ)))
    (hR_ne : ∀ x ∈ S, MvPolynomial.eval x R ≠ 0) :
    ∀ x ∈ S, ∀ y : Fin t → ℝ,
      ¬ (MvPolynomial.eval (Sum.elim x y) f = 0 ∧ MvPolynomial.eval (Sum.elim x y) g = 0) := by
  intro x hx y ⟨hf, hg⟩
  have hker : Ideal.span ({f, g} : Set (MvPolynomial (Fin d ⊕ Fin t) ℝ)) ≤
      RingHom.ker (MvPolynomial.eval (Sum.elim x y)) := by
    rw [Ideal.span_le]
    rintro p (rfl | rfl) <;> simp [hf, hg]
  have hmem := hker hR
  rw [RingHom.mem_ker, MvPolynomial.eval_rename, Sum.elim_comp_inl] at hmem
  exact hR_ne x hx hmem

end UncorrectedTheorem52

/-! ### Section 5.2: Full Proof of Corrected Theorem 5.3 -/

section CorrectedTheorem53

private lemma eval₂_ofReal_sumElim {d t : ℕ} (x : Fin d → ℝ) (y : Fin t → ℝ)
    (p : MvPolynomial (Fin d ⊕ Fin t) ℝ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun k ↦ ((Sum.elim x y k : ℝ) : ℂ)) p =
      (MvPolynomial.eval (Sum.elim x y) p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [MvPolynomial.eval₂_mul, hp]

private lemma eval₂_ofReal_two {d : ℕ} (x : Fin d → ℝ) (y : Fin 2 → ℝ)
    (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim (fun i ↦ (x i : ℂ)) ![(y 0 : ℂ), (y 1 : ℂ)])
        p =
      (MvPolynomial.eval (Sum.elim x y) p : ℂ) := by
  have hs : Sum.elim (fun i ↦ (x i : ℂ)) ![(y 0 : ℂ), (y 1 : ℂ)] =
      fun k ↦ ((Sum.elim x y k : ℝ) : ℂ) := by
    ext (i | j)
    · rfl
    · fin_cases j <;> rfl
  rw [hs, eval₂_ofReal_sumElim]

private lemma eval₂_ofReal_pi {d : ℕ} (x : Fin d → ℝ) (p : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) p = (MvPolynomial.eval x p : ℂ) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [MvPolynomial.eval₂_mul, hp]

private lemma eval_specializeBase_ofReal {d t : ℕ} (x : Fin d → ℝ) (y : Fin t → ℝ)
    (p : MvPolynomial (Fin d ⊕ Fin t) ℝ) :
    MvPolynomial.eval (fun i ↦ (y i : ℂ))
        (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) p) =
      (MvPolynomial.eval (Sum.elim x y) p : ℂ) := by
  rw [eval_specializeBase]
  have hs : Sum.elim (fun i ↦ (x i : ℂ)) (fun i ↦ (y i : ℂ)) =
      fun k ↦ ((Sum.elim x y k : ℝ) : ℂ) := by
    ext k; cases k <;> rfl
  rw [hs, eval₂_ofReal_sumElim]

private lemma pderiv_specializeBase {d t : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin d → S) (j : Fin t) (p : MvPolynomial (Fin d ⊕ Fin t) R) :
    MvPolynomial.pderiv j (specializeBase φ x p) =
      specializeBase φ x (MvPolynomial.pderiv (Sum.inr j) p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i => simp [hp]
    | inr l =>
      rw [specializeBase_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, specializeBase_add,
        specializeBase_mul, specializeBase_mul, hp, specializeBase_X_inr]
      by_cases hlj : l = j
      · subst hlj; simp
      · simp [MvPolynomial.pderiv_X_of_ne hlj,
          MvPolynomial.pderiv_X_of_ne (fun h ↦ hlj (Sum.inr.inj h))]

private lemma specializeBase_rename_sumCongr_inr {d t : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (x : Fin d → S) (σ : Fin t ≃ Fin t) (p : MvPolynomial (Fin d ⊕ Fin t) R) :
    specializeBase φ x (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin d)) σ) p) =
      MvPolynomial.rename σ (specializeBase φ x p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => cases k <;> simp [hp]

private lemma eval₂_ofReal_star {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (u : Fin d ⊕ Fin 2 → ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (star u) p =
      star (MvPolynomial.eval₂ (algebraMap ℝ ℂ) u p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [MvPolynomial.eval₂_mul, hp]

private lemma eval₂_ofReal_star_pair {d : ℕ} (q : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (p : (Fin d → ℂ) × ℂ) (z : ℂ) :
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim (star p).1 ![(star p).2, star z]) q =
      star (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim p.1 ![p.2, z]) q) := by
  have hs : Sum.elim (star p).1 ![(star p).2, star z] = star (Sum.elim p.1 ![p.2, z]) := by
    ext (i | j)
    · rfl
    · fin_cases j <;> rfl
  rw [hs, eval₂_ofReal_star]

private lemma analyticAt_eval₂_ofReal {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (q₀ : ((Fin d → ℂ) × ℂ) × ℂ) :
    AnalyticAt ℂ
      (fun q : ((Fin d → ℂ) × ℂ) × ℂ ↦
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1.1 ![q.1.2, q.2]) p) q₀ := by
  have heq : (fun q : ((Fin d → ℂ) × ℂ) × ℂ ↦
        MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1.1 ![q.1.2, q.2]) p) =
      fun q ↦ MvPolynomial.aeval (Sum.elim q.1.1 ![q.1.2, q.2])
        (MvPolynomial.map (algebraMap ℝ ℂ) p) := by
    ext q; rw [MvPolynomial.aeval_eq_eval, MvPolynomial.eval_map]
  rw [heq]
  refine AnalyticAt.aeval_mvPolynomial (fun k ↦ ?_) _
  rcases k with i | j
  · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).analyticAt _).comp
      (analyticAt_fst.comp analyticAt_fst)
  · fin_cases j
    · exact analyticAt_snd.comp analyticAt_fst
    · exact analyticAt_snd

private lemma hasDerivAt_eval₂_ofReal_z {d : ℕ} (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (x : Fin d → ℂ) (y z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim x ![y, w]) p)
      (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim x ![y, z])
        (MvPolynomial.pderiv (Sum.inr 1) p)) z := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [hasDerivAt_const]
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [MvPolynomial.eval₂_add, map_add]
    exact hp₁.add hp₂
  | mul_X p₁ k hp₁ =>
    rcases k with i | j
    · simpa [MvPolynomial.eval₂_mul, MvPolynomial.pderiv_mul, mul_comm] using hp₁.mul_const (x i)
    · by_cases hj : j = 0
      · subst hj
        simpa [MvPolynomial.eval₂_mul, MvPolynomial.pderiv_mul, mul_comm] using hp₁.mul_const y
      · have hj1 : j = 1 := by omega
        subst hj1
        have hm : HasDerivAt
            ((fun w : ℂ ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim x ![y, w]) p₁) * id)
            (MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim x ![y, z])
              (MvPolynomial.pderiv (Sum.inr 1) (p₁ * MvPolynomial.X (Sum.inr 1)))) z := by
          refine (hp₁.mul (hasDerivAt_id z)).congr_deriv ?_
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, MvPolynomial.eval₂_add,
            MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_one,
            MvPolynomial.eval₂_X]
          simp [mul_comm, add_comm]
        exact hm.congr_of_eventuallyEq (.of_forall fun w ↦ by simp)

private lemma continuous_ofRealVec {d : ℕ} :
    Continuous (fun (x : Fin d → ℝ) i ↦ (x i : ℂ)) :=
  continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

private lemma exists_unique_root_of_rootMultiplicity_eq {p : ℂ[X]} {w₀ : ℂ} {m : ℕ}
    (hm : p.Monic) (hdeg : p.natDegree = m) (hrm : p.rootMultiplicity w₀ = m) :
    ∀ w : ℂ, p.eval w = 0 → w = w₀ := by
  intro w hw
  obtain ⟨Q, hQ⟩ := p.pow_rootMultiplicity_dvd w₀
  rw [hrm] at hQ
  have hQ0 : Q ≠ 0 := fun h0 ↦ hm.ne_zero (by rwa [h0, mul_zero] at hQ)
  have hmQ : ((Polynomial.X - Polynomial.C w₀) ^ m).natDegree + Q.natDegree = m := by
    rw [← Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero w₀)) hQ0, ← hQ, hdeg]
  have hpow_deg : ((Polynomial.X - Polynomial.C w₀) ^ m).natDegree = m := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
  obtain ⟨c₀, rfl⟩ := Polynomial.natDegree_eq_zero.1 (by omega : Q.natDegree = 0)
  have hc₀ : c₀ ≠ 0 := by simpa using hQ0
  have hev := congrArg (Polynomial.eval w) hQ
  simp only [hw, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at hev
  rcases mul_eq_zero.1 hev.symm with hpow0 | hc0
  · exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hpow0)
  · exact absurd hc0 hc₀

private lemma analyticOrderAt_G_comp_xi {d m : ℕ} {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {ξ : (Fin d → ℂ) × ℂ → ℂ} {x : Fin d → ℝ} {y : Fin 2 → ℝ} (hm_pos : 0 < m)
    (hmult : complexIntersectionMult
      (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
      (fun i ↦ (y i : ℂ)) = (m : ℕ∞))
    (hfz : MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0)
    (hξ_an : AnalyticAt ℂ (fun w ↦ ξ (fun i ↦ (x i : ℂ), w)) (y 0 : ℂ))
    (hξ_val : ξ (fun i ↦ (x i : ℂ), (y 0 : ℂ)) = (y 1 : ℂ))
    (hFξ : ∀ᶠ w in 𝓝 (y 0 : ℂ),
      MvPolynomial.eval₂ (algebraMap ℝ ℂ)
        (Sum.elim (fun i ↦ (x i : ℂ)) ![w, ξ (fun i ↦ (x i : ℂ), w)]) f = 0) :
    analyticOrderAt (fun w ↦
      MvPolynomial.eval₂ (algebraMap ℝ ℂ)
        (Sum.elim (fun i ↦ (x i : ℂ)) ![w, ξ (fun i ↦ (x i : ℂ), w)]) g) (y 0 : ℂ) =
      (m : ℕ∞) := by
  let xℂ : Fin d → ℂ := fun i ↦ (x i : ℂ)
  let F_x := specializeBase (algebraMap ℝ ℂ) xℂ f
  let G_x := specializeBase (algebraMap ℝ ℂ) xℂ g
  let w_x : Fin 2 → ℂ := fun i ↦ (y i : ℂ)
  have hFG_eq : (fun l ↦ specializeBase (algebraMap ℝ ℂ) xℂ (![f, g] l)) = ![F_x, G_x] := by
    ext l; fin_cases l <;> rfl
  have hm_x : complexIntersectionMult ![F_x, G_x] w_x = (m : ℕ∞) := hFG_eq ▸ hmult
  have hFz_x : MvPolynomial.eval w_x (MvPolynomial.pderiv 1 F_x) ≠ 0 := by
    rw [pderiv_specializeBase, eval_specializeBase_ofReal]
    exact Complex.ofReal_ne_zero.2 hfz
  have hFξ_slice : ∀ᶠ w in 𝓝 (w_x 0), MvPolynomial.eval ![w, ξ (xℂ, w)] F_x = 0 := by
    filter_upwards [hFξ] with w hw
    simpa [F_x, xℂ, eval_specializeBase] using hw
  have hwalk := complexIntersectionMult_pair_eq_analyticOrderAt hm_pos hm_x hFz_x
    hξ_an hξ_val hFξ_slice
  convert hwalk using 2
  ext w
  simp [G_x, xℂ, eval_specializeBase]

private lemma eventually_eval_h_eq_zero_of_pderiv_z_ne_zero
    {d : ℕ} {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {R : MvPolynomial (Fin d) ℝ} {S : Set (Fin d → ℝ)}
    (hR : IsGeneralizedResultant ![f, g] h R)
    (hR_ne : R ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y)
    {θ : (Fin d → ℝ) → (Fin 2 → ℝ)} {m : ℕ}
    (hθ_cont : ContinuousOn θ S)
    (hθ_zero : ∀ x ∈ S,
      MvPolynomial.eval (Sum.elim x (θ x)) f = 0 ∧
      MvPolynomial.eval (Sum.elim x (θ x)) g = 0)
    (hm_pos : 0 < m)
    (hθ_mult : ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞))
    {a : Fin d → ℝ} (ha : a ∈ S)
    (hha : MvPolynomial.eval (Sum.elim a (θ a)) h = 0)
    (hfz : MvPolynomial.eval (Sum.elim a (θ a)) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0) :
    ∀ᶠ x in 𝓝[S] a, MvPolynomial.eval (Sum.elim x (θ x)) h = 0 := by
  let ofRealVec : (Fin d → ℝ) → (Fin d → ℂ) := fun x i ↦ (x i : ℂ)
  let aℂ : Fin d → ℂ := ofRealVec a
  let bℂ : ℂ := (θ a 0 : ℂ)
  let cℂ : ℂ := (θ a 1 : ℂ)
  let Fℂ : ((Fin d → ℂ) × ℂ) × ℂ → ℂ := fun q ↦
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1.1 ![q.1.2, q.2]) f
  let Gℂ : ((Fin d → ℂ) × ℂ) × ℂ → ℂ := fun q ↦
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1.1 ![q.1.2, q.2]) g
  let Hℂ : ((Fin d → ℂ) × ℂ) × ℂ → ℂ := fun q ↦
    MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim q.1.1 ![q.1.2, q.2]) h
  have hF_an : AnalyticAt ℂ Fℂ ((aℂ, bℂ), cℂ) := analyticAt_eval₂_ofReal f ((aℂ, bℂ), cℂ)
  have hFa_zero : Fℂ ((aℂ, bℂ), cℂ) = 0 := by
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim aℂ ![bℂ, cℂ]) f = 0
    rw [eval₂_ofReal_two a (θ a) f, (hθ_zero a ha).1, Complex.ofReal_zero]
  have hF_deriv : deriv (fun z ↦ Fℂ ((aℂ, bℂ), z)) cℂ ≠ 0 := by
    rw [(hasDerivAt_eval₂_ofReal_z f aℂ bℂ cℂ).deriv, eval₂_ofReal_two a (θ a)]
    exact Complex.ofReal_ne_zero.2 hfz
  obtain ⟨ξ, hξ_an, hξ_val, hFξ, hF_iff⟩ :=
    hF_an.exists_analyticAt_eventually_eq_zero_iff hFa_zero hF_deriv
  have ha_star : star (aℂ, bℂ) = (aℂ, bℂ) := by ext i <;> simp [aℂ, bℂ, ofRealVec]
  have hξ_star : ∀ᶠ p in 𝓝 (aℂ, bℂ), ξ (star p) = star (ξ p) := by
    have h1 : ContinuousAt (fun p : (Fin d → ℂ) × ℂ ↦ (star p, star (ξ p))) (aℂ, bℂ) :=
      continuous_star.continuousAt.prodMk (continuous_star.continuousAt.comp hξ_an.continuousAt)
    have htend : Tendsto (fun p : (Fin d → ℂ) × ℂ ↦ (star p, star (ξ p)))
        (𝓝 (aℂ, bℂ)) (𝓝 ((aℂ, bℂ), cℂ)) := by
      simpa [ha_star, hξ_val, cℂ, Complex.conj_ofReal] using h1.tendsto
    filter_upwards [hFξ, htend.eventually hF_iff] with p hp hiff
    exact hiff.1 (by
      dsimp only [Fℂ] at hp ⊢; rw [eval₂_ofReal_star_pair f p (ξ p), hp, star_zero])
  let P : (Fin d → ℂ) × ℂ → ℂ := fun p ↦ Gℂ (p, ξ p)
  have hP_an : AnalyticAt ℂ P (aℂ, bℂ) :=
    (analyticAt_eval₂_ofReal g ((aℂ, bℂ), cℂ)).comp_of_eq
      (analyticAt_id.prod hξ_an) (by simp [hξ_val])
  have hP_star : ∀ᶠ p in 𝓝 (aℂ, bℂ), P (star p) = star (P p) := by
    filter_upwards [hξ_star] with p hp
    dsimp only [P, Gℂ]; rw [hp, eval₂_ofReal_star_pair]
  have hP_ord : analyticOrderAt (fun y ↦ P (aℂ, y)) bℂ = (m : ℕ∞) := by
    have htend : Tendsto (fun y : ℂ ↦ (aℂ, y)) (𝓝 bℂ) (𝓝 (aℂ, bℂ)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    exact analyticOrderAt_G_comp_xi hm_pos (hθ_mult a ha) hfz
      (hξ_an.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hξ_val (htend.eventually hFξ)
  obtain ⟨c, u, hc, hc0, hu, hu0, hprep⟩ := hP_an.exists_weierstrassPreparation hP_ord
  obtain ⟨hc_star, _⟩ := TauCeti.eventually_apply_star_of_weierstrassPreparation
    (by ext i; simp [aℂ, ofRealVec]) (Complex.conj_ofReal _) hP_star hc hc0 hu hu0 hprep
  let T : (Fin d → ℂ) × ℂ → ℂ := fun p ↦ Hℂ (p, ξ p)
  have hT_an : AnalyticAt ℂ T (aℂ, bℂ) :=
    (analyticAt_eval₂_ofReal h ((aℂ, bℂ), cℂ)).comp_of_eq
      (analyticAt_id.prod hξ_an) (by simp [hξ_val])
  have hT_star : ∀ᶠ p in 𝓝 (aℂ, bℂ), T (star p) = star (T p) := by
    filter_upwards [hξ_star] with p hp
    dsimp only [T, Hℂ]; rw [hp, eval₂_ofReal_star_pair]
  obtain ⟨q, r, hq, hr, hdiv⟩ := hT_an.exists_weierstrassDivision_monicOfCoeff hc hc0
  obtain ⟨_, hr_star⟩ := TauCeti.eventually_apply_star_of_weierstrassDivision
    (by ext i; simp [aℂ, ofRealVec]) (Complex.conj_ofReal _) hc hc0 hc_star hT_star hq hr hdiv
  let P₁ : (Fin d → ℂ) → ℂ[X] := fun x ↦ TauCeti.Polynomial.monicOfCoeff (fun i ↦ c i x)
  let Tstar : (Fin d → ℂ) → ℂ[X] :=
    fun x ↦ ∑ i : Fin m, Polynomial.C (r i x) * Polynomial.X ^ (i : ℕ)
  have hTstar_eval (x : Fin d → ℂ) (w : ℂ) :
      (Tstar x).eval w = ∑ i : Fin m, r i x * w ^ (i : ℕ) := by
    simp [Tstar, Polynomial.eval_finsetSum]
  have hTstar_deg (x : Fin d → ℂ) : (Tstar x).natDegree ≤ m - 1 :=
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ ↦
      (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by have := i.isLt; omega)
  let Rstarℂ : (Fin d → ℂ) → ℂ := fun x ↦ (P₁ x).resultant (Tstar x) m (m - 1)
  have hRstar_an : AnalyticAt ℂ Rstarℂ aℂ := by
    let genP : (MvPolynomial (Fin m ⊕ Fin m) ℂ)[X] :=
      TauCeti.Polynomial.monicOfCoeff (fun i ↦ MvPolynomial.X (Sum.inl i))
    let genT : (MvPolynomial (Fin m ⊕ Fin m) ℂ)[X] :=
      ∑ i : Fin m, Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X ^ (i : ℕ)
    let resPoly : MvPolynomial (Fin m ⊕ Fin m) ℂ := genP.resultant genT m (m - 1)
    have hres_eq (x : Fin d → ℂ) :
        Rstarℂ x = MvPolynomial.eval (Sum.elim (fun i ↦ c i x) (fun i ↦ r i x)) resPoly := by
      let ev := MvPolynomial.eval (Sum.elim (fun i ↦ c i x) (fun i ↦ r i x))
      have hmapP : genP.map ev = P₁ x := by
        simp [genP, P₁, TauCeti.Polynomial.map_monicOfCoeff, ev]
      have hmapT : genT.map ev = Tstar x := by simp [genT, Tstar, ev, Polynomial.map_sum]
      dsimp only [Rstarℂ, resPoly]
      rw [← hmapP, ← hmapT, Polynomial.resultant_map_map]
    have hcoord_an : ∀ k : Fin m ⊕ Fin m,
        AnalyticAt ℂ (fun x ↦ Sum.elim (fun i ↦ c i x) (fun i ↦ r i x) k) aℂ := by
      rintro (i | i) <;> [exact hc i; exact hr i]
    exact (AnalyticAt.aeval_mvPolynomial hcoord_an resPoly).congr
      (.of_forall fun x ↦ by simp only [hres_eq, MvPolynomial.aeval_eq_eval])
  have hRstar_star : ∀ᶠ x in 𝓝 aℂ, Rstarℂ (star x) = star (Rstarℂ x) := by
    filter_upwards [Filter.eventually_all.2 hc_star, Filter.eventually_all.2 hr_star] with
      x hcx hrx
    have hmapP : (P₁ x).map (starRingEnd ℂ) = P₁ (star x) := by
      simp [P₁, TauCeti.Polynomial.map_monicOfCoeff, hcx]
    have hmapT : (Tstar x).map (starRingEnd ℂ) = Tstar (star x) := by
      simp [Tstar, Polynomial.map_sum, hrx]
    change Rstarℂ (star x) = starRingEnd ℂ ((P₁ x).resultant (Tstar x) m (m - 1))
    rw [← Polynomial.resultant_map_map, hmapP, hmapT]
  have hRstar_zero_iff (x : Fin d → ℂ) :
      Rstarℂ x = 0 ↔ ∃ w : ℂ, (P₁ x).eval w = 0 ∧ (Tstar x).eval w = 0 := by
    by_cases hT0 : Tstar x = 0
    · have hres0 : Rstarℂ x = 0 := by
        dsimp only [Rstarℂ]
        rw [hT0, Polynomial.resultant_zero_right, zero_pow hm_pos.ne', zero_mul]
      have hdeg : (P₁ x).degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero,
          TauCeti.Polynomial.natDegree_monicOfCoeff]
        exact_mod_cast hm_pos.ne'
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_root (P₁ x) hdeg
      exact ⟨fun _ ↦ ⟨w, hw, by simp [hT0]⟩, fun _ ↦ hres0⟩
    · have hP_monic : (P₁ x).Monic := TauCeti.Polynomial.monic_monicOfCoeff _
      have hP_deg : (P₁ x).natDegree = m := TauCeti.Polynomial.natDegree_monicOfCoeff _
      have hres_eq : Rstarℂ x = (P₁ x).resultant (Tstar x) := by
        dsimp only [Rstarℂ]; nth_rw 1 [← hP_deg]; exact hP_monic.resultant_of_le (hTstar_deg x)
      rw [hres_eq, Polynomial.resultant_eq_zero_iff_exists_isRoot (.inl hP_monic.ne_zero)]; rfl
  have hboth : ∀ᶠ p in 𝓝 (aℂ, bℂ),
      Fℂ (p, ξ p) = 0 ∧ P p = (P₁ p.1).eval (p.2 - bℂ) * u p ∧
      T p = (P₁ p.1).eval (p.2 - bℂ) * q p + (Tstar p.1).eval (p.2 - bℂ) ∧
      AnalyticAt ℂ ξ p ∧ AnalyticAt ℂ u p :=
    hFξ.and (hprep.and ((hdiv.mono fun p hp ↦ by simpa [P₁, hTstar_eval] using hp).and
      (hξ_an.eventually_analyticAt.and hu.eventually_analyticAt)))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hboth
  let C₀ : ℝ := min (δ / 4) 1
  have hC₀_pos : 0 < C₀ := lt_min (by linarith) one_pos
  have hC₀_le : C₀ ≤ 1 := min_le_right _ _
  have hC₀_lt : 2 * C₀ < δ := by have : C₀ ≤ δ / 4 := min_le_left _ _; linarith
  have hci_le (i : Fin m) : ∀ᶠ x in 𝓝 aℂ, ‖c i x‖ ≤ C₀ ^ m := by
    have hmem : closedBall (0 : ℂ) (C₀ ^ m) ∈ 𝓝 (c i aℂ) :=
      (hc0 i).symm ▸ closedBall_mem_nhds 0 (pow_pos hC₀_pos m)
    filter_upwards [(hc i).continuousAt.eventually hmem] with x hx
    exact mem_closedBall_zero_iff.1 hx
  have hsub : ∀ᶠ x in 𝓝 aℂ, Rstarℂ x = 0 → MvPolynomial.eval₂ (algebraMap ℝ ℂ) x R = 0 := by
    filter_upwards [Metric.ball_mem_nhds aℂ hδ_pos, Filter.eventually_all.2 hci_le] with
      x hx_ball hx_c hR0
    obtain ⟨w, hwP, hwT⟩ := (hRstar_zero_iff x).1 hR0
    have hw_bound : ‖w‖ ≤ 2 * C₀ := by
      refine Polynomial.IsRoot.norm_le_two_mul (TauCeti.Polynomial.monic_monicOfCoeff _)
        (fun i hi ↦ ?_) hwP
      rw [TauCeti.Polynomial.natDegree_monicOfCoeff] at hi ⊢
      rw [TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨i, hi⟩]
      exact (hx_c ⟨i, hi⟩).trans (pow_le_pow_of_le_one hC₀_pos.le hC₀_le (Nat.sub_le m i))
    let β : ℂ := bℂ + w
    have hxβ_ball : ((x, β) : (Fin d → ℂ) × ℂ) ∈ ball (aℂ, bℂ) δ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hx_ball, by simpa [β, dist_eq_norm] using hw_bound.trans_lt hC₀_lt⟩
    obtain ⟨hf_val, hP_val, hT_val, -, -⟩ := hδ hxβ_ball
    have hg_val : Gℂ ((x, β), ξ (x, β)) = 0 := by
      change P (x, β) = 0; rw [hP_val, show β - bℂ = w by simp [β], hwP, zero_mul]
    have hh_val : Hℂ ((x, β), ξ (x, β)) = 0 := by
      change T (x, β) = 0; rw [hT_val, show β - bℂ = w by simp [β], hwP, hwT, zero_mul, zero_add]
    have hR_aeval := aeval_eq_zero_of_isGeneralizedResultant hR
      (x := x) (y := ![β, ξ (x, β)]) (fun l ↦ by fin_cases l <;> assumption) hh_val
    simpa [MvPolynomial.aeval_def] using hR_aeval
  let R_ℝ : (Fin d → ℝ) → ℝ := fun x ↦ MvPolynomial.eval x R
  let Rstar_ℝ : (Fin d → ℝ) → ℝ := fun x ↦ (Rstarℂ (ofRealVec x)).re
  let R_ℂ : (Fin d → ℂ) → ℂ := fun z ↦ MvPolynomial.eval₂ (algebraMap ℝ ℂ) z R
  have hR_ℂ_an : AnalyticAt ℂ R_ℂ aℂ := by
    have heq : R_ℂ = fun z ↦ MvPolynomial.eval z (MvPolynomial.map (algebraMap ℝ ℂ) R) := by
      ext z; simp [R_ℂ]
    exact heq ▸ (AnalyticOnNhd.eval_mvPolynomial _) aℂ (Set.mem_univ aℂ)
  have hGr : ∀ᶠ x in 𝓝 a, Rstarℂ (ofRealVec x) = (Rstar_ℝ x : ℂ) := by
    filter_upwards [(continuous_ofRealVec.continuousAt.tendsto).eventually hRstar_star] with x hx
    rw [show star (ofRealVec x) = ofRealVec x by ext i; simp [ofRealVec]] at hx
    exact (Complex.conj_eq_iff_re.1 hx.symm).symm
  obtain ⟨n, R', hn_pos, hR'_an, hpow⟩ := exists_pow_eq_mul_of_zero_subset_real
    ((AnalyticOnNhd.eval_mvPolynomial R) a (Set.mem_univ a))
    (PaperLib.AnalyticGerms.analyticAt_re_comp hRstar_an) hR_ℂ_an hRstar_an
    (.of_forall fun x ↦ eval₂_ofReal_pi x R) hGr hsub
  have hRstar_aℂ : Rstarℂ aℂ = 0 := by
    rw [hRstar_zero_iff]
    refine ⟨0, by simp [P₁, TauCeti.Polynomial.eval_monicOfCoeff, hc0, hm_pos.ne'], ?_⟩
    have hdiv_a := hdiv.self_of_nhds
    have hTa : T (aℂ, bℂ) = 0 := by
      change Hℂ ((aℂ, bℂ), ξ (aℂ, bℂ)) = 0; rw [hξ_val]
      change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim aℂ ![bℂ, cℂ]) h = 0
      rw [eval₂_ofReal_two a (θ a) h, hha, Complex.ofReal_zero]
    have hP₁a : (P₁ aℂ).eval 0 = 0 := by
      simp [P₁, TauCeti.Polynomial.eval_monicOfCoeff, hc0, hm_pos.ne']
    dsimp only at hdiv_a
    rw [hTa, sub_self] at hdiv_a
    rw [hTstar_eval aℂ 0]
    change 0 = (P₁ aℂ).eval 0 * q (aℂ, bℂ) + ∑ i : Fin m, r i aℂ * (0 : ℂ) ^ (i : ℕ) at hdiv_a
    rw [hP₁a, zero_mul, zero_add] at hdiv_a
    exact hdiv_a.symm
  have hRstar_a : Rstar_ℝ a = 0 := Complex.ofReal_eq_zero.1
    ((hGr.self_of_nhds : Rstarℂ aℂ = (Rstar_ℝ a : ℂ)).symm.trans hRstar_aℂ)
  have hRstarℂ_ev_zero : ∀ᶠ x in 𝓝[S] a, Rstarℂ (ofRealVec x) = 0 := by
    have hRstar_ev_zero := eventually_eq_zero_of_pow_eq_mul_of_mvPolynomial_orderAt_eq hR_ne
      hn_pos (PaperLib.AnalyticGerms.analyticAt_re_comp hRstar_an) hR'_an hpow
      (eventually_nhdsWithin_of_forall fun x hx ↦ hR_ord x hx a ha) hRstar_a
    filter_upwards [hRstar_ev_zero, nhdsWithin_le_nhds hGr] with x hx1 hx2
    rw [hx2, show Rstar_ℝ x = 0 from hx1, Complex.ofReal_zero]
  have htend_x : Tendsto (fun x : Fin d → ℝ ↦ (ofRealVec x, (θ x 0 : ℂ)))
      (𝓝[S] a) (𝓝 (aℂ, bℂ)) :=
    (continuous_ofRealVec.continuousWithinAt.prodMk
      (Complex.continuous_ofReal.continuousWithinAt.comp
        ((continuous_apply 0).continuousWithinAt.comp (hθ_cont a ha)
          (mapsTo_univ _ _)) (mapsTo_univ _ _))).tendsto
  have htend_full : Tendsto (fun x : Fin d → ℝ ↦ ((ofRealVec x, (θ x 0 : ℂ)), (θ x 1 : ℂ)))
      (𝓝[S] a) (𝓝 ((aℂ, bℂ), cℂ)) :=
    htend_x.prodMk_nhds (Complex.continuous_ofReal.continuousWithinAt.comp
      ((continuous_apply 1).continuousWithinAt.comp (hθ_cont a ha)
        (mapsTo_univ _ _)) (mapsTo_univ _ _)).tendsto
  have hξ_eq_θ : ∀ᶠ x in 𝓝[S] a, ξ (ofRealVec x, (θ x 0 : ℂ)) = (θ x 1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin, htend_full.eventually hF_iff] with x hx hiff
    refine hiff.1 ?_
    change MvPolynomial.eval₂ (algebraMap ℝ ℂ) (Sum.elim (ofRealVec x) ![(θ x 0 : ℂ), (θ x 1 : ℂ)])
      f = 0
    rw [eval₂_ofReal_two x (θ x) f, (hθ_zero x hx).1, Complex.ofReal_zero]
  have hfz_ev : ∀ᶠ x in 𝓝[S] a,
      MvPolynomial.eval (Sum.elim x (θ x)) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 := by
    have hcont_fz : ContinuousWithinAt
        (fun x : Fin d → ℝ ↦
          MvPolynomial.eval (Sum.elim x (θ x)) (MvPolynomial.pderiv (Sum.inr 1) f)) S a :=
      (MvPolynomial.continuous_eval _).continuousWithinAt.comp (continuousWithinAt_pi.2 fun k ↦ by
        rcases k with i | j
        · exact (continuous_apply i).continuousWithinAt
        · exact (continuous_apply j).continuousWithinAt.comp (hθ_cont a ha) (mapsTo_univ _ _))
        (mapsTo_univ _ _)
    exact hcont_fz.eventually_ne hfz
  filter_upwards [self_mem_nhdsWithin, hRstarℂ_ev_zero,
    htend_x.eventually (ball_mem_nhds (aℂ, bℂ) hδ_pos), hξ_eq_θ, hfz_ev,
    htend_x.eventually (hu.continuousAt.eventually_ne hu0)] with
    x hx hRstar_x hx_ball hξ_x hfz_x hu_x
  let xℂ : Fin d → ℂ := ofRealVec x
  let y₀ : ℂ := (θ x 0 : ℂ)
  let w₀ : ℂ := y₀ - bℂ
  have hy_ball : ∀ᶠ y in 𝓝 y₀, (xℂ, y) ∈ ball (aℂ, bℂ) δ :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually (isOpen_ball.mem_nhds hx_ball)
  have hP_slice_ord : analyticOrderAt (fun y ↦ P (xℂ, y)) y₀ = (m : ℕ∞) :=
    analyticOrderAt_G_comp_xi hm_pos (hθ_mult x hx) hfz_x
      ((hδ hx_ball).2.2.2.1.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl) hξ_x
      (hy_ball.mono fun y hy ↦ (hδ hy).1)
  have hP₁_ord : analyticOrderAt (fun y ↦ (P₁ xℂ).eval (y - bℂ)) y₀ = (m : ℕ∞) := by
    have hu_an : AnalyticAt ℂ (fun y ↦ u (xℂ, y)) y₀ :=
      (hδ hx_ball).2.2.2.2.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hP₁_an : AnalyticAt ℂ (fun y ↦ (P₁ xℂ).eval (y - bℂ)) y₀ :=
      ((AnalyticOnNhd.eval_polynomial (P₁ xℂ)) _ trivial).comp
        (analyticAt_id.fun_sub analyticAt_const)
    have hfac_slice : (fun y ↦ P (xℂ, y)) =ᶠ[𝓝 y₀]
        (fun y ↦ (P₁ xℂ).eval (y - bℂ)) * (fun y ↦ u (xℂ, y)) :=
      hy_ball.mono fun y hy ↦ (hδ hy).2.1
    rw [analyticOrderAt_congr hfac_slice, analyticOrderAt_mul hP₁_an hu_an,
      hu_an.analyticOrderAt_eq_zero.2 hu_x, add_zero] at hP_slice_ord
    exact hP_slice_ord
  have hrm_w₀ : (P₁ xℂ).rootMultiplicity w₀ = m := by
    have htr : AnalyticAt ℂ (fun y : ℂ ↦ y - bℂ) y₀ := analyticAt_id.fun_sub analyticAt_const
    have htr' : deriv (fun y : ℂ ↦ y - bℂ) y₀ ≠ 0 := by
      rw [deriv_sub_const, deriv_id'']; exact one_ne_zero
    change analyticOrderAt ((fun z ↦ (P₁ xℂ).eval z) ∘ (fun y ↦ y - bℂ)) y₀ = (m : ℕ∞) at hP₁_ord
    rw [analyticOrderAt_comp_of_deriv_ne_zero htr htr',
      Polynomial.analyticOrderAt_eval (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero w₀]
      at hP₁_ord
    exact Nat.cast_injective hP₁_ord
  obtain ⟨w, hwP, hwT⟩ := (hRstar_zero_iff xℂ).1 hRstar_x
  have hww₀ : w = w₀ := exists_unique_root_of_rootMultiplicity_eq
    (TauCeti.Polynomial.monic_monicOfCoeff _) (TauCeti.Polynomial.natDegree_monicOfCoeff _) hrm_w₀
    w hwP
  subst hww₀
  have hT_x : T (xℂ, y₀) = 0 := by rw [(hδ hx_ball).2.2.1, hwP, zero_mul, zero_add, hwT]
  dsimp only [T, Hℂ, xℂ, y₀] at hT_x
  rw [hξ_x] at hT_x
  exact Complex.ofReal_injective (by rw [← eval₂_ofReal_two x (θ x) h]; exact hT_x)

private lemma isGeneralizedResultant_rename_swap {d : ℕ}
    {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {R : MvPolynomial (Fin d) ℝ}
    (hR : IsGeneralizedResultant ![f, g] h R) :
    let τ : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 :=
      Equiv.sumCongr (Equiv.refl (Fin d)) (Equiv.swap 0 1)
    IsGeneralizedResultant ![MvPolynomial.rename τ f, MvPolynomial.rename τ g]
      (MvPolynomial.rename τ h) R := by
  intro τ
  rw [isGeneralizedResultant_iff] at hR ⊢
  have hsum : MvPolynomial.rename Sum.inl R =
      MvPolynomial.rename τ (MvPolynomial.rename Sum.inl R) := by
    rw [MvPolynomial.rename_rename]; congr 1
  rw [hsum]
  have hmem := Ideal.mem_map_of_mem (MvPolynomial.rename (R := ℝ) τ).toRingHom hR
  rw [Ideal.map_span] at hmem
  refine Ideal.span_mono (fun p hp ↦ ?_) hmem
  rcases hp with ⟨q, (⟨i, rfl⟩ | rfl), rfl⟩
  · fin_cases i <;> [exact Set.mem_union_left _ ⟨0, rfl⟩; exact Set.mem_union_left _ ⟨1, rfl⟩]
  · exact Set.mem_union_right _ rfl

private lemma isGeneralizedResultant_swap_eqs {d : ℕ}
    {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ} {R : MvPolynomial (Fin d) ℝ}
    (hR : IsGeneralizedResultant ![f, g] h R) :
    IsGeneralizedResultant ![g, f] h R := by
  rw [isGeneralizedResultant_iff] at hR ⊢
  have hrng : Set.range ![g, f] = Set.range ![f, g] := by
    ext p; constructor <;>
    · rintro ⟨i, rfl⟩; fin_cases i <;> [exact ⟨1, rfl⟩; exact ⟨0, rfl⟩]
  rwa [hrng]

private lemma eventually_eval_h_eq_zero_of_rename_swap
    {d : ℕ} {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {R : MvPolynomial (Fin d) ℝ} {S : Set (Fin d → ℝ)}
    (hR : IsGeneralizedResultant ![f, g] h R) (hR_ne : R ≠ 0)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y)
    {θ : (Fin d → ℝ) → (Fin 2 → ℝ)} {m : ℕ} (hθ_cont : ContinuousOn θ S)
    (hθ_zero : ∀ x ∈ S,
      MvPolynomial.eval (Sum.elim x (θ x)) f = 0 ∧
      MvPolynomial.eval (Sum.elim x (θ x)) g = 0)
    (hm_pos : 0 < m)
    (hθ_mult : ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞))
    {a : Fin d → ℝ} (ha : a ∈ S) (hha : MvPolynomial.eval (Sum.elim a (θ a)) h = 0)
    (hfy : MvPolynomial.eval (Sum.elim a (θ a)) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0) :
    ∀ᶠ x in 𝓝[S] a, MvPolynomial.eval (Sum.elim x (θ x)) h = 0 := by
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let τ : Fin d ⊕ Fin 2 ≃ Fin d ⊕ Fin 2 := Equiv.sumCongr (Equiv.refl (Fin d)) σ
  let f' := MvPolynomial.rename τ f
  let g' := MvPolynomial.rename τ g
  let h' := MvPolynomial.rename τ h
  let θ' : (Fin d → ℝ) → (Fin 2 → ℝ) := fun x ↦ θ x ∘ σ
  have heval_τ (p : MvPolynomial (Fin d ⊕ Fin 2) ℝ) (x : Fin d → ℝ) :
      MvPolynomial.eval (Sum.elim x (θ' x)) (MvPolynomial.rename τ p) =
        MvPolynomial.eval (Sum.elim x (θ x)) p := by
    rw [MvPolynomial.eval_rename]
    refine congrArg (fun u ↦ MvPolynomial.eval u p) (funext fun k ↦ ?_)
    rcases k with i | j
    · rfl
    · fin_cases j <;> simp [θ', τ, σ]
  have hθ'_cont : ContinuousOn θ' S :=
    (continuous_pi fun i ↦ continuous_apply (σ i)).continuousOn.comp hθ_cont (mapsTo_univ _ _)
  have hθ'_zero : ∀ x ∈ S,
      MvPolynomial.eval (Sum.elim x (θ' x)) f' = 0 ∧
      MvPolynomial.eval (Sum.elim x (θ' x)) g' = 0 := fun x hx ↦ by
    rw [heval_τ f x, heval_τ g x]; exact hθ_zero x hx
  have hθ'_mult : ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f', g'] l))
        (fun i ↦ (θ' x i : ℂ)) = (m : ℕ∞) := by
    intro x hx
    let G := fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l)
    have hG' : (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f', g'] l)) =
        fun l ↦ MvPolynomial.rename σ (G l) := by
      ext l; fin_cases l <;> simp [G, f', g', τ, specializeBase_rename_sumCongr_inr]
    have hθ_eq : (fun i ↦ (θ' x i : ℂ)) = (fun i ↦ (θ x i : ℂ)) ∘ σ.symm := by
      ext i; simp [θ', σ]
    rw [hG', hθ_eq, complexIntersectionMult_rename_equiv]; exact hθ_mult x hx
  have hf'_z : MvPolynomial.eval (Sum.elim a (θ' a)) (MvPolynomial.pderiv (Sum.inr 1) f') ≠ 0 := by
    have hp : MvPolynomial.pderiv (Sum.inr 1) f' =
        MvPolynomial.rename τ (MvPolynomial.pderiv (Sum.inr 0) f) :=
      MvPolynomial.pderiv_rename τ.injective (Sum.inr 0) f
    rwa [hp, heval_τ]
  have hev := eventually_eval_h_eq_zero_of_pderiv_z_ne_zero
    (isGeneralizedResultant_rename_swap hR) hR_ne hR_ord hθ'_cont hθ'_zero hm_pos hθ'_mult ha
    (by rw [heval_τ]; exact hha) hf'_z
  filter_upwards [hev] with x hx
  rwa [heval_τ] at hx

private lemma swap_eqs_mult {d : ℕ} {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {S : Set (Fin d → ℝ)} {θ : (Fin d → ℝ) → (Fin 2 → ℝ)} {m : ℕ}
    (hθ_mult : ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞)) :
    ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![g, f] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞) := by
  intro x hx
  let G := fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l)
  have hG' : (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![g, f] l)) =
      G ∘ Equiv.swap 0 1 := by
    ext l; fin_cases l <;> rfl
  rw [hG', complexIntersectionMult_comp_equiv]
  exact hθ_mult x hx

/-- **Corrected Theorem 5.3** (`[McCallumBrown2009, Theorem 4.2 corrected]`): if `R(x)` is a
nonzero order-invariant generalized resultant of `f`, `g`, and `h` on a connected analytic
submanifold `S` over which `V(f, g)` is analytic delineable and `f, g, f_y, f_z, g_y, g_z` have no
common zero in `S × ℝ²`, then `h` is sign-invariant on any analytic section `(θ, m)` of `V`. -/
theorem theorem_5_3_signInvariant_on_section
    {d dim : ℕ} {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {R : MvPolynomial (Fin d) ℝ} {S : Set (Fin d → ℝ)}
    (_hf_deg : 0 < fiberTotalDegree f) (_hg_deg : 0 < fiberTotalDegree g)
    (_hh_deg : 0 < fiberTotalDegree h)
    (hR : IsGeneralizedResultant ![f, g] h R) (hR_ne : R ≠ 0)
    (_hS : TauCeti.IsAnalyticSubmanifold dim S) (hS_conn : IsConnected S)
    (_hdelin : IsAnalyticVarietyDelineable dim ![f, g] S)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0)
    {θ : (Fin d → ℝ) → (Fin 2 → ℝ)} {m : ℕ}
    (hθ_an : TauCeti.AnalyticOnSubmanifold dim θ S)
    (hθ_zero : ∀ x ∈ S,
      MvPolynomial.eval (Sum.elim x (θ x)) f = 0 ∧
      MvPolynomial.eval (Sum.elim x (θ x)) g = 0)
    (hm_pos : 0 < m)
    (hθ_mult : ∀ x ∈ S,
      complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
        (fun i ↦ (θ x i : ℂ)) = (m : ℕ∞)) :
    TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x (θ x)) h) S := by
  refine hS_conn.isPreconnected.signInvariant_of_locally fun a ha ↦ ?_
  have hθ_cont : ContinuousOn θ S := hθ_an.continuousOn
  let evalH : (Fin d → ℝ) → ℝ := fun x ↦ MvPolynomial.eval (Sum.elim x (θ x)) h
  have hevalH_cont : ContinuousOn evalH S :=
    (MvPolynomial.continuous_eval h).continuousOn.comp (continuousOn_pi.2 fun k ↦ by
      rcases k with i | j
      · exact (continuous_apply i).continuousOn
      · exact (continuous_apply j).continuousOn.comp hθ_cont (mapsTo_univ _ _))
      (mapsTo_univ _ _)
  have sign_local {P : ℝ → Prop} (hev : ∀ᶠ x in 𝓝[S] a, P (evalH x))
      (hP : ∀ x y, P x → P y → SignType.sign x = SignType.sign y) :
      ∃ U : Set (Fin d → ℝ), IsOpen U ∧ a ∈ U ∧ TauCeti.SignInvariant evalH (S ∩ U) := by
    obtain ⟨V, hVS, hV_open, haV⟩ := _root_.mem_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨V, hV_open, haV, ?_⟩
    rw [TauCeti.signInvariant_def]
    exact fun x hx y hy ↦ hP _ _ (hVS hx.2 hx.1) (hVS hy.2 hy.1)
  by_cases hha : evalH a = 0
  · have hev : ∀ᶠ x in 𝓝[S] a, evalH x = 0 := by
      have hθ_zero' : ∀ x ∈ S,
          MvPolynomial.eval (Sum.elim x (θ x)) g = 0 ∧
          MvPolynomial.eval (Sum.elim x (θ x)) f = 0 := fun x hx ↦ (hθ_zero x hx).symm
      have hθ_mult' := swap_eqs_mult hθ_mult
      rcases hreg a ha (θ a) (hθ_zero a ha).1 (hθ_zero a ha).2 with hfy | hfz | hgy | hgz
      · exact eventually_eval_h_eq_zero_of_rename_swap hR hR_ne hR_ord hθ_cont hθ_zero
          hm_pos hθ_mult ha hha hfy
      · exact eventually_eval_h_eq_zero_of_pderiv_z_ne_zero hR hR_ne hR_ord hθ_cont hθ_zero
          hm_pos hθ_mult ha hha hfz
      · exact eventually_eval_h_eq_zero_of_rename_swap (isGeneralizedResultant_swap_eqs hR)
          hR_ne hR_ord hθ_cont hθ_zero' hm_pos hθ_mult' ha hha hgy
      · exact eventually_eval_h_eq_zero_of_pderiv_z_ne_zero (isGeneralizedResultant_swap_eqs hR)
          hR_ne hR_ord hθ_cont hθ_zero' hm_pos hθ_mult' ha hha hgz
    exact sign_local (P := (· = 0)) hev fun _ _ hx hy ↦ by rw [hx, hy]
  · rcases lt_or_gt_of_ne hha with hneg | hpos
    · exact sign_local (P := (· < 0)) ((hevalH_cont a ha).eventually (Iio_mem_nhds hneg))
        fun _ _ hx hy ↦ by rw [sign_neg hx, sign_neg hy]
    · exact sign_local (P := (0 < ·)) ((hevalH_cont a ha).eventually (Ioi_mem_nhds hpos))
        fun _ _ hx hy ↦ by rw [sign_pos hx, sign_pos hy]

/-- **Corrected Theorem 5.3 (all-sections form)** (`[McCallumBrown2009, Theorem 4.2 corrected]`):
given `IsAnalyticVarietyDelineable dim ![f, g] S`, `h` is sign-invariant on every witnessed
analytic section of `V(f, g)` over `S`. -/
theorem theorem_5_3_all_sections
    {d dim : ℕ} {f g h : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    {R : MvPolynomial (Fin d) ℝ} {S : Set (Fin d → ℝ)}
    (hf_deg : 0 < fiberTotalDegree f) (hg_deg : 0 < fiberTotalDegree g)
    (hh_deg : 0 < fiberTotalDegree h)
    (hR : IsGeneralizedResultant ![f, g] h R) (hR_ne : R ≠ 0)
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hS_conn : IsConnected S)
    (hdelin : IsAnalyticVarietyDelineable dim ![f, g] S)
    (hR_ord : ∀ x ∈ S, ∀ y ∈ S, R.orderAt x = R.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) :
    ∃ (k : ℕ) (θ : Fin k → (Fin d → ℝ) → (Fin 2 → ℝ)) (m : Fin k → ℕ),
      (∀ j, TauCeti.AnalyticOnSubmanifold dim (θ j) S) ∧
      (∀ i j, i ≠ j → ∀ x ∈ S, θ i x ≠ θ j x) ∧
      (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
        (MvPolynomial.eval (Sum.elim x y) f = 0 ∧
         MvPolynomial.eval (Sum.elim x y) g = 0) ↔ ∃ j, θ j x = y) ∧
      (∀ j, 0 < m j) ∧
      (∀ j, ∀ x ∈ S,
        complexIntersectionMult
          (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l))
          (fun i ↦ (θ j x i : ℂ)) = (m j : ℕ∞)) ∧
      (∀ j, TauCeti.SignInvariant (fun x ↦ MvPolynomial.eval (Sum.elim x (θ j x)) h) S) := by
  have hdelin' := hdelin
  rw [isAnalyticVarietyDelineable_iff] at hdelin'
  obtain ⟨k, θ, m, hθ_an, hθ_disj, hθ_loc, hm_pos, hθ_mult⟩ := hdelin'
  refine ⟨k, θ, m, hθ_an, hθ_disj, ?_, hm_pos, hθ_mult, fun j ↦ ?_⟩
  · intro x hx y
    simpa [Fin.forall_fin_two] using hθ_loc x hx y
  · refine theorem_5_3_signInvariant_on_section hf_deg hg_deg hh_deg hR hR_ne hS hS_conn
      hdelin hR_ord hreg (hθ_an j) (fun x hx ↦ ?_) (hm_pos j) (hθ_mult j)
    have h := (hθ_loc x hx (θ j x)).2 ⟨j, rfl⟩
    exact ⟨by simpa using h 0, by simpa using h 1⟩

end CorrectedTheorem53

/-! ### Section 5.3: Conjecture 5.4 and Unconditional `t = 1` Case -/

section Conjecture54

/-- Conjecture 5.4 of `arXiv:2312.16210v1`, equivalent to
`AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`. -/
def conjecture_5_4_statement : Prop := EquationalVarietyDelineabilityConjecture

theorem conjecture_5_4_statement_iff :
    conjecture_5_4_statement ↔ EquationalVarietyDelineabilityConjecture := by
  rw [conjecture_5_4_statement]

private lemma eval_specializeBase_fin_one_ofReal {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin 1) ℝ)
    (x : Fin d → ℝ) (w : Fin 1 → ℂ) :
    MvPolynomial.eval w (specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) f) =
      (((fiberUnivariate f).map (MvPolynomial.eval x)).map (algebraMap ℝ ℂ)).eval (w 0) := by
  rw [specializeBase_ofReal_eq_aeval_fiberUnivariate]
  change (MvPolynomial.aeval w)
    (Polynomial.aeval (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℂ) _) = _
  rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, Polynomial.aeval_def,
    Algebra.algebraMap_self, Polynomial.eval₂_id]

private lemma derivative_map_eval_fiberUnivariate {d : ℕ} (f : MvPolynomial (Fin d ⊕ Fin 1) ℝ)
    (x : Fin d → ℝ) :
    ((fiberUnivariate f).map (MvPolynomial.eval x)).derivative =
      (fiberUnivariate (MvPolynomial.pderiv (Sum.inr 0) f)).map (MvPolynomial.eval x) := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp =>
    cases k with
    | inl i => simp [hp, mul_comm]
    | inr j => rw [Subsingleton.elim j 0]; simp [hp]; ring

private lemma rootMultiplicity_eq_one_of_isRoot_of_derivative_ne_zero {p : ℝ[X]} {t : ℝ}
    (ht : p.IsRoot t) (hder : p.derivative.eval t ≠ 0) :
    p.rootMultiplicity t = 1 := by
  have hp0 : p ≠ 0 := fun h0 ↦
    hder (by rw [h0, Polynomial.derivative_zero, Polynomial.eval_zero])
  obtain ⟨q, hq, _⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 t
  set m := p.rootMultiplicity t
  have hm_pos : 0 < m := (Polynomial.rootMultiplicity_pos hp0).2 ht
  by_contra hm1
  have hm2 : 2 ≤ m := by omega
  have hd : p.derivative = (Polynomial.X - Polynomial.C t) ^ (m - 1) *
      (Polynomial.C (m : ℝ) * q + (Polynomial.X - Polynomial.C t) * q.derivative) := by
    have heq := congrArg Polynomial.derivative hq
    rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at heq
    have hpow : (Polynomial.X - Polynomial.C t) ^ m =
        (Polynomial.X - Polynomial.C t) ^ (m - 1) * (Polynomial.X - Polynomial.C t) := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    rw [heq, hpow]; ring
  have hsub0 : ((Polynomial.X - Polynomial.C t) ^ (m - 1)).eval t = 0 := by
    simp [zero_pow (by omega : m - 1 ≠ 0)]
  exact hder (by rw [hd, Polynomial.eval_mul, hsub0, zero_mul])

private lemma sum_rootMultiplicity_toFinset (p : ℂ[X]) :
    ∑ z ∈ p.roots.toFinset, p.rootMultiplicity z = p.natDegree := by
  have hcard : p.roots.card = ∑ z ∈ p.roots.toFinset, p.roots.count z := by
    rw [← Multiset.toFinset_sum_count_eq p.roots]
  rw [← IsAlgClosed.card_roots_eq_natDegree (p := p), hcard]
  exact Finset.sum_congr rfl fun z _ ↦ (Polynomial.count_roots p).symm

private lemma real_roots_bijOn_of_simple {d N : ℕ} {S : Set (Fin d → ℝ)}
    {F : (Fin d → ℝ) → ℝ[X]}
    (hcoeff : ∀ i x₀, ContinuousAt (fun x : S ↦ (F x.1).coeff i) x₀)
    (hF_ne : ∀ x ∈ S, F x ≠ 0) (hF_deg : ∀ x ∈ S, (F x).natDegree = N)
    (hF_simple : ∀ x ∈ S, ∀ t : ℝ, (F x).IsRoot t → (F x).rootMultiplicity t = 1)
    (x₀ : S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε ≤ δ ∧
      (∀ t₁ ∈ (F x₀.1).roots.toFinset, ∀ t₂ ∈ (F x₀.1).roots.toFinset,
        t₁ < t₂ → 2 * ε < t₂ - t₁) ∧
      ∀ᶠ x in 𝓝 x₀, ∃ e : ℝ → ℝ,
        Set.BijOn e (F x₀.1).roots.toFinset (F x.1).roots.toFinset ∧
        ∀ t ∈ (F x₀.1).roots.toFinset, |e t - t| < ε := by
  classical
  let Fℂ : (Fin d → ℝ) → ℂ[X] := fun x ↦ (F x).map (algebraMap ℝ ℂ)
  obtain ⟨r, hr, hU, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := (Fℂ x₀.1).roots.toFinset)
    (U := fun z : ℂ ↦ if z.im = 0 then Set.univ else {w : ℂ | w.im ≠ 0}) fun z _ ↦ by
      split_ifs with hz
      · exact univ_mem
      · exact (isOpen_ne_fun Complex.continuous_im continuous_const).mem_nhds hz
  let ε : ℝ := min δ (r / 2)
  have hε : 0 < ε := lt_min hδ (half_pos hr)
  have hε_le_r : ε ≤ r / 2 := min_le_right _ _
  have hcoeff_ℂ : ∀ i ≤ N, ContinuousAt (fun x : S ↦ (Fℂ x.1).coeff i) x₀ := fun i _ ↦ by
    dsimp only [Fℂ]; simp only [Polynomial.coeff_map, Complex.coe_algebraMap]
    exact Complex.continuous_ofReal.continuousAt.comp (hcoeff i x₀)
  have hdeg_ℂ : ∀ᶠ x in 𝓝 x₀, (Fℂ x.1).degree = N := Eventually.of_forall fun x ↦ by
    have hne : Fℂ x.1 ≠ 0 :=
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).2 (hF_ne x.1 x.2)
    rw [Polynomial.degree_eq_natDegree hne, Polynomial.natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℝ ℂ), hF_deg x.1 x.2]
  have hrel_ℂ := Polynomial.eventually_rel_roots_norm_sub_lt hcoeff_ℂ hdeg_ℂ hε
  have hmem_real {p : ℝ[X]} (hp : p ≠ 0) {t : ℝ} :
      t ∈ p.roots.toFinset ↔ (t : ℂ) ∈ (p.map (algebraMap ℝ ℂ)).roots := by
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.mem_roots
      ((Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).2 hp),
      Polynomial.IsRoot.def, Polynomial.eval_map]
    change p.eval t = 0 ↔ p.eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ t) = 0
    rw [Polynomial.eval₂_hom]
    exact Complex.ofReal_eq_zero.symm
  refine ⟨ε, hε, min_le_left _ _, fun t₁ ht₁ t₂ ht₂ hlt ↦ ?_, ?_⟩
  · have hd := hsep (t₁ : ℂ) (Multiset.mem_toFinset.2 ((hmem_real (hF_ne x₀.1 x₀.2)).1 ht₁))
      (t₂ : ℂ) (Multiset.mem_toFinset.2 ((hmem_real (hF_ne x₀.1 x₀.2)).1 ht₂))
      (Complex.ofReal_injective.ne hlt.ne)
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (sub_neg.2 hlt), neg_sub] at hd
    linarith
  filter_upwards [hrel_ℂ] with x hx_rel
  have hsep' : ∀ z ∈ (Fℂ x₀.1).roots, ∀ w ∈ (Fℂ x₀.1).roots, z ≠ w → 2 * ε ≤ ‖z - w‖ := by
    intro z hz w hw hzw
    have hd := hsep z (Multiset.mem_toFinset.2 hz) w (Multiset.mem_toFinset.2 hw) hzw
    rw [dist_eq_norm] at hd; linarith
  obtain ⟨hcount, hcover⟩ := (Polynomial.rel_roots_iff_countP_roots_mem_ball hsep').1 hx_rel
  have hFℂx_ne : Fℂ x.1 ≠ 0 :=
    (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).2 (hF_ne x.1 x.2)
  have huniq_ball : ∀ t ∈ (F x₀.1).roots.toFinset,
      ∃! w : ℝ, w ∈ (F x.1).roots.toFinset ∧ |w - t| < ε := by
    intro t ht
    have hcnt1 : (Fℂ x.1).roots.countP (· ∈ ball (t : ℂ) ε) = 1 := by
      rw [hcount (t : ℂ) ((hmem_real (hF_ne x₀.1 x₀.2)).1 ht)]
      dsimp only [Fℂ]; rw [← Complex.coe_algebraMap,
        ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ)]
      exact hF_simple x₀.1 x₀.2 t (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 ht))
    rw [Multiset.countP_eq_card_filter, Multiset.card_eq_one] at hcnt1
    obtain ⟨z, hz_eq⟩ := hcnt1
    have hz_mem : z ∈ (Fℂ x.1).roots.filter (· ∈ ball (t : ℂ) ε) :=
      hz_eq ▸ Multiset.mem_singleton_self z
    rw [Multiset.mem_filter] at hz_mem
    have hconj_mem : starRingEnd ℂ z ∈ (Fℂ x.1).roots.filter (· ∈ ball (t : ℂ) ε) := by
      rw [Multiset.mem_filter]
      refine ⟨(Polynomial.mem_roots hFℂx_ne).2 ?_, ?_⟩
      · have hz_root : (Fℂ x.1).eval z = 0 := (Polynomial.mem_roots hFℂx_ne).1 hz_mem.1
        rw [Polynomial.IsRoot.def]; dsimp only [Fℂ] at hz_root ⊢
        rw [Polynomial.eval_map] at hz_root ⊢
        have hev_conj := congrArg (starRingEnd ℂ) hz_root
        rw [map_zero, Polynomial.hom_eval₂] at hev_conj
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext r; simp
        rwa [hcomp] at hev_conj
      · rw [mem_ball, dist_eq_norm,
          show starRingEnd ℂ z - (t : ℂ) = starRingEnd ℂ (z - (t : ℂ)) by
            rw [map_sub, Complex.conj_ofReal], Complex.norm_conj]
        simpa [dist_eq_norm] using mem_ball.1 hz_mem.2
    rw [hz_eq, Multiset.mem_singleton] at hconj_mem
    have hz_real : (z.re : ℂ) = z := Complex.conj_eq_iff_re.1 hconj_mem
    refine ⟨z.re, ⟨(hmem_real (hF_ne x.1 x.2)).2 (hz_real.symm ▸ hz_mem.1), ?_⟩, ?_⟩
    · have hdist := hz_mem.2
      rwa [mem_ball, dist_eq_norm, ← hz_real, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hdist
    · intro w ⟨hw_mem, hw_dist⟩
      have hwℂ : (w : ℂ) ∈ (Fℂ x.1).roots.filter (· ∈ ball (t : ℂ) ε) := by
        rw [Multiset.mem_filter, mem_ball, dist_eq_norm, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact ⟨(hmem_real (hF_ne x.1 x.2)).1 hw_mem, hw_dist⟩
      rw [hz_eq, Multiset.mem_singleton, ← hz_real] at hwℂ
      exact Complex.ofReal_injective hwℂ
  let e : ℝ → ℝ :=
    fun t ↦ if ht : t ∈ (F x₀.1).roots.toFinset then (huniq_ball t ht).choose else 0
  have he_spec (t : ℝ) (ht : t ∈ (F x₀.1).roots.toFinset) :
      e t ∈ (F x.1).roots.toFinset ∧ |e t - t| < ε := by
    simp only [e, ht, ↓reduceDIte]; exact (huniq_ball t ht).choose_spec.1
  refine ⟨e, ⟨fun t ht ↦ (he_spec t (Finset.mem_coe.1 ht)).1, fun t₁ ht₁ t₂ ht₂ heq ↦ ?_,
    fun w hw ↦ ?_⟩, fun t ht ↦ (he_spec t ht).2⟩
  · by_contra hne
    have ht₁' := Finset.mem_coe.1 ht₁; have ht₂' := Finset.mem_coe.1 ht₂
    have hd := hsep (t₁ : ℂ) (Multiset.mem_toFinset.2 ((hmem_real (hF_ne x₀.1 x₀.2)).1 ht₁'))
      (t₂ : ℂ) (Multiset.mem_toFinset.2 ((hmem_real (hF_ne x₀.1 x₀.2)).1 ht₂'))
      (Complex.ofReal_injective.ne hne)
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
    have h1 := (he_spec t₁ ht₁').2; have h2 := (he_spec t₂ ht₂').2
    rw [heq] at h1
    linarith [abs_sub_le t₁ (e t₂) t₂, abs_sub_comm (e t₂) t₁]
  · have hw' := Finset.mem_coe.1 hw
    obtain ⟨z₀, hz₀, hzw⟩ := hcover (w : ℂ) ((hmem_real (hF_ne x.1 x.2)).1 hw')
    have hz₀_real : z₀.im = 0 := by
      by_contra him
      have hball : (w : ℂ) ∈ closedBall z₀ r := mem_closedBall.2
        (by rw [dist_eq_norm]; exact hzw.le.trans (hε_le_r.trans (half_le_self hr.le)))
      have hmem_U := hU z₀ (Multiset.mem_toFinset.2 hz₀) hball
      simp only [him, ↓reduceIte, Set.mem_ofPred_eq, Complex.ofReal_im] at hmem_U
      exact hmem_U rfl
    have hz₀' : (z₀.re : ℂ) = z₀ := Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 hz₀_real)
    have ht₀ : z₀.re ∈ (F x₀.1).roots.toFinset :=
      (hmem_real (hF_ne x₀.1 x₀.2)).2 (hz₀'.symm ▸ hz₀)
    refine ⟨z₀.re, Finset.mem_coe.2 ht₀, ?_⟩
    have hdist : |w - z₀.re| < ε := by
      rwa [← hz₀', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hzw
    exact ((huniq_ball z₀.re ht₀).unique ⟨hw', hdist⟩ (he_spec z₀.re ht₀)).symm

/-- **Unconditional `t = 1` case of Conjecture 5.4**: when `t = 1`, the hypotheses of
`EquationalVarietyDelineabilityConjecture` imply `IsAnalyticVarietyDelineable dim ![f] S`
unconditionally under standard Lean axioms. -/
theorem conjecture_5_4_fin_one
    {d dim : ℕ}
    (f : MvPolynomial (Fin d ⊕ Fin 1) ℝ)
    (_D : MvPolynomial (Fin d) ℝ) (S : Set (Fin d → ℝ)) (N : ℕ)
    (_hf_deg : 0 < fiberTotalDegree f)
    (_hrel : ∀ i j : Fin 1, i ≠ j → IsRelPrime (![f] i) (![f] j))
    (_hD : IsGeneralizedDiscriminant ![f] _D) (_hD_ne : _D ≠ 0)
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hS_simp : SimplyConnectedSpace S)
    (hmult : HasConstantTotalComplexMultiplicity ![f] S N)
    (_hD_ord : ∀ x ∈ S, ∀ y ∈ S, _D.orderAt x = _D.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 1 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0) :
    IsAnalyticVarietyDelineable dim ![f] S := by
  classical
  rw [hasConstantTotalComplexMultiplicity_iff] at hmult
  let F : (Fin d → ℝ) → ℝ[X] := fun x ↦ (fiberUnivariate f).map (MvPolynomial.eval x)
  let Fℂ : (Fin d → ℝ) → ℂ[X] := fun x ↦ (F x).map (algebraMap ℝ ℂ)
  have hF_ne : ∀ x ∈ S, F x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨W, hW_set, -⟩ := hmult x hx
    have huniv : (↑W : Set (Fin 1 → ℂ)) = Set.univ := by
      rw [hW_set]; ext w
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      intro l
      rw [Subsingleton.elim l 0, Matrix.cons_val_zero, eval_specializeBase_fin_one_ofReal]
      change (Fℂ x).eval (w 0) = 0
      simp [Fℂ, h0]
    exact Set.infinite_univ (huniv ▸ W.finite_toSet)
  have hF_deg : ∀ x ∈ S, (F x).natDegree = N := by
    intro x hx
    obtain ⟨W, hW_set, hW_sum⟩ := hmult x hx
    have hFℂ_ne : Fℂ x ≠ 0 :=
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).2 (hF_ne x hx)
    let e : (Fin 1 → ℂ) ≃ ℂ := ⟨fun w ↦ w 0, fun z _ ↦ z,
      fun w ↦ funext fun i ↦ by rw [Subsingleton.elim i 0], fun _ ↦ rfl⟩
    have hW_bij : Set.BijOn e (↑W : Set (Fin 1 → ℂ)) (↑(Fℂ x).roots.toFinset : Set ℂ) := by
      refine ⟨fun w hw ↦ ?_, fun _ _ _ _ h ↦ e.injective h, fun z hz ↦ ?_⟩
      · have hw' : (Fℂ x).eval (w 0) = 0 := by
          have hw_mem : w ∈ (↑W : Set (Fin 1 → ℂ)) := hw
          rw [hW_set] at hw_mem
          have h0 := hw_mem 0
          rwa [Matrix.cons_val_zero, eval_specializeBase_fin_one_ofReal] at h0
        exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hFℂ_ne).2 hw'))
      · refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
        rw [hW_set]
        intro l
        rw [Subsingleton.elim l 0, Matrix.cons_val_zero, eval_specializeBase_fin_one_ofReal]
        exact (Polynomial.mem_roots hFℂ_ne).1 (Multiset.mem_toFinset.1 (Finset.mem_coe.1 hz))
    have hsum_nat : (∑ w ∈ W, ((Fℂ x).rootMultiplicity (w 0) : ℕ∞)) =
        ((∑ z ∈ (Fℂ x).roots.toFinset, (Fℂ x).rootMultiplicity z : ℕ) : ℕ∞) := by
      rw [Nat.cast_sum]
      refine Finset.sum_bij (fun w _ ↦ e w) (fun w hw ↦ hW_bij.mapsTo hw)
        (fun w₁ hw₁ w₂ hw₂ h ↦ hW_bij.injOn hw₁ hw₂ h) (fun z hz ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨w, hw, hwe⟩ := hW_bij.surjOn hz; exact ⟨w, hw, hwe⟩
    have hmult_eq : ∀ w ∈ W, complexIntersectionMult
        (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f] l)) w =
        ((Fℂ x).rootMultiplicity (w 0) : ℕ∞) := fun w _ ↦ by
      have hG : (fun l : Fin 1 ↦
            specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f] l)) =
          fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) (Fℂ x) := by
        ext l; rw [Subsingleton.elim l 0, Matrix.cons_val_zero,
          specializeBase_ofReal_eq_aeval_fiberUnivariate]
      rw [hG, complexIntersectionMult_fin_one_eq_rootMultiplicity hFℂ_ne]
    rw [Finset.sum_congr rfl hmult_eq, hsum_nat, sum_rootMultiplicity_toFinset] at hW_sum
    have hdeg_ℂ : (Fℂ x).natDegree = N := Nat.cast_injective hW_sum
    rwa [← Polynomial.natDegree_map_eq_of_injective
      (FaithfulSMul.algebraMap_injective ℝ ℂ) (p := F x)]
  have hF_simple : ∀ x ∈ S, ∀ t : ℝ, (F x).IsRoot t → (F x).rootMultiplicity t = 1 := by
    intro x hx t ht
    apply rootMultiplicity_eq_one_of_isRoot_of_derivative_ne_zero ht
    rw [derivative_map_eval_fiberUnivariate, eval_map_eval_fiberUnivariate]
    exact hreg x hx (fun _ ↦ t) (by simpa [F] using ht)
  have hcoeff_cont : ∀ i (x₀ : S), ContinuousAt (fun x : S ↦ (F x.1).coeff i) x₀ := fun i x₀ ↦ by
    dsimp only [F]; simp only [Polynomial.coeff_map]
    exact (MvPolynomial.continuous_eval ((fiberUnivariate f).coeff i)).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hcard_const : IsLocallyConstant (fun x : S ↦ (F x.1).roots.toFinset.card) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x₀
    obtain ⟨_, _, _, _, hev⟩ :=
      real_roots_bijOn_of_simple hcoeff_cont hF_ne hF_deg hF_simple x₀ one_pos
    filter_upwards [hev] with x ⟨e, he, _⟩
    exact (Finset.card_nbij e he.mapsTo he.injOn he.surjOn).symm
  let x₀ : S := Classical.arbitrary S
  let n : ℕ := (F x₀.1).roots.toFinset.card
  have hcount (x : S) : (F x.1).roots.toFinset.card = n :=
    hcard_const.apply_eq_of_preconnectedSpace x x₀
  let r_S (x : S) : Fin n → ℝ := (F x.1).roots.toFinset.orderEmbOfFin (hcount x)
  have hr_mono (x : S) : StrictMono (r_S x) := (Finset.orderEmbOfFin _ _).strictMono
  have hr_range (x : S) : Set.range (r_S x) = (F x.1).roots.toFinset :=
    Finset.range_orderEmbOfFin _ _
  have hr_cont : ∀ j : Fin n, Continuous (fun x : S ↦ r_S x j) := fun j ↦ by
    rw [continuous_iff_continuousAt]; intro xₐ; rw [Metric.continuousAt_iff']; intro δ hδ
    obtain ⟨ε, hε, hε_le, hsep_r, hev⟩ :=
      real_roots_bijOn_of_simple hcoeff_cont hF_ne hF_deg hF_simple xₐ hδ
    filter_upwards [hev] with x ⟨e, he, hed⟩
    have hmem (y : S) (i : Fin n) : r_S y i ∈ (F y.1).roots.toFinset :=
      Finset.mem_coe.1 (hr_range y ▸ Set.mem_range_self i)
    have hmono : StrictMono (fun i ↦ e (r_S xₐ i)) := by
      intro i₁ i₂ hi
      have hd := hsep_r _ (hmem xₐ i₁) _ (hmem xₐ i₂) (hr_mono xₐ hi)
      have h1 := (abs_lt.1 (hed _ (hmem xₐ i₁))).2
      have h2 := (abs_lt.1 (hed _ (hmem xₐ i₂))).1
      linarith
    have heq : (fun i ↦ e (r_S xₐ i)) = r_S x := by
      apply (hmono.range_inj_of_wellFoundedLT (hr_mono x)).1
      rw [← Function.comp_def, Set.range_comp, hr_range xₐ, he.image_eq, hr_range x]
    rw [Real.dist_eq, ← congrFun heq j]
    exact (hed _ (hmem xₐ j)).trans_le hε_le
  let r : Fin n → (Fin d → ℝ) → ℝ := fun j x ↦ if hx : x ∈ S then r_S ⟨x, hx⟩ j else 0
  have hr_eq (j : Fin n) (x : S) : r j x = r_S x j := by simp [r, x.2]
  have hr_an (j : Fin n) : TauCeti.AnalyticOnSubmanifold dim (r j) S := by
    refine hS.analyticOnSubmanifold_of_rootMultiplicity_eq (F := F) (fun i ↦ ?_)
      (fun x hx ↦ ⟨N, Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ (hF_deg y hy).le⟩) ?_
      (fun x hx ↦ ⟨1, one_pos, ?_⟩)
    · have hcoeff_an : AnalyticOnNhd ℝ (fun y : Fin d → ℝ ↦ (F y).coeff i) Set.univ := by
        simpa [F, Polynomial.coeff_map] using
          AnalyticOnNhd.eval_mvPolynomial ((fiberUnivariate f).coeff i)
      exact (hcoeff_an.mono (Set.subset_univ S)).analyticOnSubmanifold hS
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hr_cont j).congr fun x ↦ (hr_eq j x).symm
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [hr_eq j ⟨y, hy⟩]
      exact hF_simple y hy _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1
        (Finset.mem_coe.1 (hr_range ⟨y, hy⟩ ▸ Set.mem_range_self j))))
  let θ : Fin n → (Fin d → ℝ) → (Fin 1 → ℝ) := fun j x _ ↦ r j x
  rw [isAnalyticVarietyDelineable_iff]
  refine ⟨n, θ, fun _ ↦ 1, ?_, ?_, ?_, fun _ ↦ one_pos, ?_⟩
  · intro j; refine TauCeti.analyticOnSubmanifold_iff.2 fun x hx ↦ ?_
    obtain ⟨e, hxe, he, ha⟩ := TauCeti.analyticOnSubmanifold_iff.1 (hr_an j) x hx
    exact ⟨e, hxe, he, AnalyticAt.pi fun _ ↦ ha⟩
  · intro i j hij x hx heq
    exact hij ((hr_mono ⟨x, hx⟩).injective
      (by rw [← hr_eq i ⟨x, hx⟩, ← hr_eq j ⟨x, hx⟩]; exact congrFun heq 0))
  · intro x hx y
    have hy : y = fun _ ↦ y 0 := funext fun l ↦ by rw [Subsingleton.elim l 0]
    have hzero : (∀ l : Fin 1, MvPolynomial.eval (Sum.elim x y) (![f] l) = 0) ↔
        (F x).IsRoot (y 0) := by
      conv_lhs => rw [hy]
      dsimp only [F]
      rw [Fin.forall_fin_one, Matrix.cons_val_zero, Polynomial.IsRoot.def,
        eval_map_eval_fiberUnivariate]
    rw [hzero, ← Polynomial.mem_roots (hF_ne x hx), ← Multiset.mem_toFinset, ← Finset.mem_coe,
      ← hr_range ⟨x, hx⟩]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨j, funext fun l ↦ ?_⟩
      dsimp only [θ]; rw [hr_eq j ⟨x, hx⟩, hj, congrFun hy l]
    · rintro ⟨j, rfl⟩
      exact ⟨j, by simpa [θ] using (hr_eq j ⟨x, hx⟩).symm⟩
  · intro j x hx
    let q_x : ℝ[X] := F x
    have hq_ne : (q_x.map (algebraMap ℝ ℂ)) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (FaithfulSMul.algebraMap_injective ℝ ℂ)).2 (hF_ne x hx)
    have hG : (fun l : Fin 1 ↦
          specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f] l)) =
        fun _ : Fin 1 ↦ Polynomial.aeval (MvPolynomial.X 0) (q_x.map (algebraMap ℝ ℂ)) := by
      ext l
      rw [Subsingleton.elim l 0, Matrix.cons_val_zero,
        specializeBase_ofReal_eq_aeval_fiberUnivariate]
    have hθ0 : (θ j x 0 : ℂ) = algebraMap ℝ ℂ (r j x) := rfl
    rw [hG, complexIntersectionMult_fin_one_eq_rootMultiplicity hq_ne, hθ0,
      ← Polynomial.eq_rootMultiplicity_map (FaithfulSMul.algebraMap_injective ℝ ℂ),
      hr_eq j ⟨x, hx⟩]
    exact congrArg Nat.cast (hF_simple x hx _ (Polynomial.isRoot_of_mem_roots
      (Multiset.mem_toFinset.1 (Finset.mem_coe.1 (hr_range ⟨x, hx⟩ ▸ Set.mem_range_self j)))))

/-- Alternative unconditional `t = 1` variety delineability theorem from discriminant order
invariance (allowing higher-multiplicity real roots), wrapping
`AlgebraicGeometry.isAnalyticVarietyDelineable_fin_one_of_orderAt_discr_eq`. -/
theorem conjecture_5_4_fin_one_of_orderAt_discr_eq {d dim : ℕ}
    {f : MvPolynomial (Fin d ⊕ Fin 1) ℝ} {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hconn : IsPreconnected S)
    (hf : ∀ x ∈ S, (fiberUnivariate f).map (MvPolynomial.eval x) ≠ 0)
    (hdegree : ∀ x ∈ S, ∀ y ∈ S,
      ((fiberUnivariate f).map (MvPolynomial.eval x)).natDegree =
        ((fiberUnivariate f).map (MvPolynomial.eval y)).natDegree)
    (hdiscr : (fiberUnivariate f).discr ≠ 0)
    (horder : ∀ x ∈ S, ∀ y ∈ S,
      (fiberUnivariate f).discr.orderAt x = (fiberUnivariate f).discr.orderAt y) :
    IsAnalyticVarietyDelineable dim ![f] S :=
  isAnalyticVarietyDelineable_fin_one_of_orderAt_discr_eq hS hconn hf hdegree hdiscr horder

end Conjecture54

end Papers.arxiv_2312_16210
