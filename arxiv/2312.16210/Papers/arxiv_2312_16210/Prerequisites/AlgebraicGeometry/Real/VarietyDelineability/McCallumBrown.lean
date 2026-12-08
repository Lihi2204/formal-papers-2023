module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James H. Davenport, Matthew England, Scott
   McCallum, Ali K. Uncu, "Iterated Resultants and Rational Functions in Real Quantifier
   Elimination", arXiv:2312.16210 (v2), https://arxiv.org/abs/2312.16210, DOI:
   https://doi.org/10.1007/s11786-025-00606-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.AnalyticOrder
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.CoveringGlobalization
import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.LocalDelineability
import PaperLib.Analysis.Analytic.Submanifold
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Length
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
import TauCeti.Analysis.Convex.SimplyConnected

/-!
# McCallum–Brown Two-Equation Variety Delineability Theorem

Unconditional formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of the two-equation equational variety delineability theorem of McCallum and Brown
(ISSAC 2009, Theorem 4.1), together with base-case graph-pair delineability, joint-hypothesis
satisfiability, hypothesis-sharpness counterexamples, and the `t = 2` specialization of
`AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`.

## Main declarations

- `AlgebraicGeometry.mcCallumBrown_variety_delineability`:
  McCallum–Brown (2009), Theorem 4.1, proved unconditionally under standard Lean axioms.
- `AlgebraicGeometry.isAnalyticVarietyDelineable_graph_pair`:
  unconditional analytic variety delineability for any explicit polynomial graph pair
  `(y_0 - p(x), y_1 - q(x))` over any `dim`-dimensional real analytic submanifold `S`.
- `AlgebraicGeometry.graph_pair_satisfies_mcCallumBrown_hypotheses`: verifies that all hypotheses
  of `mcCallumBrown_variety_delineability` hold simultaneously for any polynomial graph pair over
  `Set.univ : Set (Fin d → ℝ)`.
- `AlgebraicGeometry.exists_not_isAnalyticVarietyDelineable_circle_monodromy`: sharpness
  counterexample on the unit circle `S^1 ⊂ ℝ^2` showing that dropping `SimplyConnectedSpace S`
  falsifies `IsAnalyticVarietyDelineable` even when every other hypothesis holds.
- `AlgebraicGeometry.exists_not_isAnalyticVarietyDelineable_of_varying_discr`: sharpness
  counterexample on `ℝ` showing that dropping order-invariance of the generalized discriminant `D`
  falsifies `IsAnalyticVarietyDelineable` even when every other hypothesis holds.
- `AlgebraicGeometry.equationalVarietyDelineabilityConjecture_fin_two`:
  the `t = 2` case of `AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`.
-/

public section

open Filter Function Metric Polynomial Set Topology

namespace AlgebraicGeometry

/-! ### 1. McCallum–Brown Equational Variety Delineability Theorem -/

/-- **McCallum–Brown equational variety delineability theorem** (S. McCallum and C. W. Brown,
*On delineability of varieties in CAD-based quantifier elimination with two equational constraints*,
Proceedings of ISSAC 2009, ACM, pp. 71–78, Theorem 4.1; DOI: `10.1145/1576702.1576715`).

Let `f, g ∈ ℝ[x_0, …, x_{d-1}, y_0, y_1]` be relatively prime polynomials of positive fiber total
degree in `(y_0, y_1)`, and let `D ∈ ℝ[x_0, …, x_{d-1}]` be a nonzero generalized discriminant of
`![f, g]`. Let `S ⊆ ℝ^d` be a simply connected `dim`-dimensional real analytic submanifold over
which `![f, g]` has constant finite total complex multiplicity `N`, `D` has constant `orderAt`,
and no real common zero `(x, y) ∈ S × ℝ^2` of `f` and `g` annihilates all four fiber partial
derivatives `∂f/∂y_0, ∂f/∂y_1, ∂g/∂y_0, ∂g/∂y_1`. Then `![f, g]` is analytic variety delineable
over `S`. -/
theorem mcCallumBrown_variety_delineability {d dim N : ℕ}
    {f g : MvPolynomial (Fin d ⊕ Fin 2) ℝ}
    (_hf_deg : 0 < fiberTotalDegree f) (_hg_deg : 0 < fiberTotalDegree g)
    (_hcop : IsRelPrime f g) {D : MvPolynomial (Fin d) ℝ}
    (hD : IsGeneralizedDiscriminant ![f, g] D) (hD_ne : D ≠ 0)
    {S : Set (Fin d → ℝ)} (hS : TauCeti.IsAnalyticSubmanifold dim S)
    (hS_sc : SimplyConnectedSpace S)
    (hN : HasConstantTotalComplexMultiplicity ![f, g] S N)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) :
    IsAnalyticVarietyDelineable dim ![f, g] S :=
  PaperLib.AlgebraicGeometry.isAnalyticVarietyDelineable_of_locally_delineable hS hS_sc
    fun _ hx₀ ↦
      PaperLib.AlgebraicGeometry.exists_local_analyticVarietyDelineable_of_constant_multiplicity
        hD hD_ne hS hN hD_ord hreg hx₀

/-! ### 2. Private Algebraic & Intersection-Multiplicity Helpers -/

section Helpers

private noncomputable def evalVarAsPoly {σ : Type*} [DecidableEq σ] (k : σ) :
    MvPolynomial σ ℝ →+* Polynomial (MvPolynomial σ ℝ) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun i ↦ if i = k then Polynomial.X else Polynomial.C (MvPolynomial.X i))

private lemma evalVarAsPoly_C {σ : Type*} [DecidableEq σ] (k : σ) (r : ℝ) :
    evalVarAsPoly k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  simp [evalVarAsPoly]

private lemma evalVarAsPoly_X {σ : Type*} [DecidableEq σ] (k i : σ) :
    evalVarAsPoly k (MvPolynomial.X i) =
      if i = k then Polynomial.X else Polynomial.C (MvPolynomial.X i) := by
  simp [evalVarAsPoly]

private lemma evalVarAsPoly_eq_C_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ] {k : σ}
    {u : MvPolynomial σ ℝ} (hu : u.degreeOf k = 0) :
    evalVarAsPoly k u = Polynomial.C u := by
  nth_rw 2 [u.as_sum]
  nth_rw 1 [u.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmk : m k = 0 := Nat.eq_zero_of_le_zero (hu ▸ MvPolynomial.le_degreeOf_of_mem_support k hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, evalVarAsPoly_C,
    map_finsuppProd, map_finsuppProd]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  dsimp only
  have hik : i ≠ k := fun h ↦ (Finsupp.mem_support_iff.1 hi) (h ▸ hmk)
  rw [map_pow, map_pow, evalVarAsPoly_X, ite_eq_right_iff.mpr fun h ↦ absurd h hik]

private lemma isRelPrime_of_degreeOf_eq_zero {σ : Type*} [DecidableEq σ]
    {f g : MvPolynomial σ ℝ} (k : σ) (hg_ne : g ≠ 0) (hg_deg : g.degreeOf k = 0)
    (hf_deg : (evalVarAsPoly k f).natDegree = 1)
    (hf_unit : IsUnit (evalVarAsPoly k f).leadingCoeff) :
    IsRelPrime f g := by
  intro u huf hug
  rcases hug with ⟨v, hgv⟩
  have hu_ne : u ≠ 0 := fun h0 ↦ hg_ne (by rw [hgv, h0, zero_mul])
  have hv_ne : v ≠ 0 := fun h0 ↦ hg_ne (by rw [hgv, h0, mul_zero])
  have hu_deg : u.degreeOf k = 0 := by
    have hmul := MvPolynomial.degreeOf_mul_eq (n := k) hu_ne hv_ne
    rw [← hgv, hg_deg] at hmul
    omega
  obtain ⟨q, hfq⟩ := huf
  have hmap := congrArg (evalVarAsPoly k) hfq
  rw [map_mul, evalVarAsPoly_eq_C_of_degreeOf_eq_zero hu_deg] at hmap
  have hq_ne : q ≠ 0 := fun hq0 ↦ by
    have hf0 : evalVarAsPoly k f = 0 := by rw [hmap, hq0, map_zero, mul_zero]
    rw [hf0, Polynomial.natDegree_zero] at hf_deg
    omega
  have hlc := congrArg Polynomial.leadingCoeff hmap
  rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C] at hlc
  exact isUnit_of_mul_isUnit_left (hlc ▸ hf_unit)

private lemma degreeOf_rename_inl_inr {d t : ℕ} (p : MvPolynomial (Fin d) ℝ) (j : Fin t) :
    (MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin t) p).degreeOf (Sum.inr j) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add a b ha hb =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.rename_X]
    have hX : (MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin d ⊕ Fin t) ℝ).degreeOf
        (Sum.inr j) = 0 := MvPolynomial.degreeOf_X_of_ne (by simp)
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega))

private lemma fiberTotalDegree_pos_of_coeff_ne_zero {d t : ℕ}
    {p : MvPolynomial (Fin d ⊕ Fin t) ℝ} {m : Fin t →₀ ℕ} (hm : 0 < m.sum fun _ e ↦ e)
    (hcoeff : (MvPolynomial.sumAlgEquiv ℝ (Fin t) (Fin d)
      (MvPolynomial.rename Sum.swap p)).coeff m ≠ 0) :
    0 < fiberTotalDegree p := by
  rw [fiberTotalDegree_def]
  exact lt_of_lt_of_le hm (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hcoeff))

private lemma fiberTotalDegree_X_inr_sub_rename_inl {d t : ℕ} (j : Fin t)
    (p : MvPolynomial (Fin d) ℝ) :
    fiberTotalDegree (MvPolynomial.X (Sum.inr j) -
      (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin t) ℝ)) = 1 := by
  let S_alg := MvPolynomial.sumAlgEquiv ℝ (Fin t) (Fin d)
  have hp : S_alg (MvPolynomial.rename Sum.swap
      (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin t) ℝ)) = MvPolynomial.C p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [S_alg]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, map_add]
    | mul_X a i ha =>
      rw [map_mul, MvPolynomial.rename_X, map_mul, MvPolynomial.rename_X, Sum.swap_inl,
        map_mul, MvPolynomial.sumAlgEquiv_X_inr, ha, MvPolynomial.C_mul]
  have heq : S_alg (MvPolynomial.rename Sum.swap
      (MvPolynomial.X (Sum.inr j) -
        (MvPolynomial.rename Sum.inl p : MvPolynomial (Fin d ⊕ Fin t) ℝ))) =
      MvPolynomial.X j - MvPolynomial.C p := by
    rw [map_sub, map_sub, MvPolynomial.rename_X, Sum.swap_inr, MvPolynomial.sumAlgEquiv_X_inl, hp]
  rw [fiberTotalDegree_def]
  change (S_alg _).totalDegree = 1
  rw [heq]
  have hle : (MvPolynomial.X j - MvPolynomial.C p : MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)
      ).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
      (by rw [← map_neg, MvPolynomial.totalDegree_C]; exact zero_le_one))
  have hge : 1 ≤ (MvPolynomial.X j - MvPolynomial.C p :
      MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)).totalDegree := by
    have hcoeff : (MvPolynomial.X j - MvPolynomial.C p :
        MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)).coeff (Finsupp.single j 1) ≠ 0 := by
      have hsub : (MvPolynomial.X j - MvPolynomial.C p :
          MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)).coeff (Finsupp.single j 1) =
          (MvPolynomial.X j : MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)).coeff
            (Finsupp.single j 1) -
          (MvPolynomial.C p : MvPolynomial (Fin t) (MvPolynomial (Fin d) ℝ)).coeff
            (Finsupp.single j 1) :=
        map_sub (MvPolynomial.coeffAddMonoidHom (Finsupp.single j 1)) _ _
      rw [hsub, MvPolynomial.coeff_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦
          absurd h.symm (Finsupp.single_ne_zero.2 one_ne_zero)), sub_zero]
      exact one_ne_zero
    simpa using MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hcoeff)
  exact le_antisymm hle hge

private lemma mem_ideal_span_sub_C_of_eval_eq_zero {t : ℕ} (w : Fin t → ℂ)
    {p : MvPolynomial (Fin t) ℂ} (hp : MvPolynomial.eval w p = 0) :
    p ∈ Ideal.span (Set.range fun j : Fin t ↦ MvPolynomial.X j - MvPolynomial.C (w j)) := by
  let J := Ideal.span (Set.range fun j : Fin t ↦ MvPolynomial.X j - MvPolynomial.C (w j))
  have hmod : ∀ q : MvPolynomial (Fin t) ℂ, q - MvPolynomial.C (MvPolynomial.eval w q) ∈ J := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C r => simp [J]
    | add a b ha hb =>
      rw [map_add, MvPolynomial.C_add, show a + b - (MvPolynomial.C (MvPolynomial.eval w a) +
        MvPolynomial.C (MvPolynomial.eval w b)) = (a - MvPolynomial.C (MvPolynomial.eval w a)) +
        (b - MvPolynomial.C (MvPolynomial.eval w b)) by ring]
      exact J.add_mem ha hb
    | mul_X a j ha =>
      rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, MvPolynomial.C_mul,
        show a * MvPolynomial.X j - MvPolynomial.C (MvPolynomial.eval w a) * MvPolynomial.C (w j) =
          a * (MvPolynomial.X j - MvPolynomial.C (w j)) +
          (a - MvPolynomial.C (MvPolynomial.eval w a)) * MvPolynomial.C (w j) by ring]
      exact J.add_mem (J.mul_mem_left a (Ideal.subset_span (Set.mem_range_self j)))
        (J.mul_mem_right _ ha)
  simpa [hp] using hmod p

private lemma span_le_maximalIdeal_of_eval_zero {t ι : ℕ} (w : Fin t → ℂ)
    (G : Fin ι → MvPolynomial (Fin t) ℂ) (hG : ∀ i, MvPolynomial.eval w (G i) = 0) :
    Ideal.span (Set.range fun i ↦
        algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) (G i)) ≤
      IsLocalRing.maximalIdeal (Localization.AtPrime (maximalIdealAt w)) := by
  rw [Ideal.span_le]
  rintro _ ⟨i, rfl⟩
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    IsLocalization.AtPrime.isUnit_to_map_iff _ (maximalIdealAt w),
    Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff, not_not]
  exact hG i

private lemma maximalIdeal_localization_eq_span_sub_C {t : ℕ} (w : Fin t → ℂ) :
    IsLocalRing.maximalIdeal (Localization.AtPrime (maximalIdealAt w)) =
      Ideal.span (Set.range fun j : Fin t ↦
        algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w))
          (MvPolynomial.X j - MvPolynomial.C (w j))) := by
  let Rloc := Localization.AtPrime (maximalIdealAt w)
  let φ := algebraMap (MvPolynomial (Fin t) ℂ) Rloc
  let I := Ideal.span (Set.range fun j : Fin t ↦ φ (MvPolynomial.X j - MvPolynomial.C (w j)))
  refine le_antisymm (fun r hr ↦ ?_) (span_le_maximalIdeal_of_eval_zero w _ fun j ↦ by simp)
  revert hr
  refine Localization.induction_on r fun ⟨p, s⟩ hr' ↦ ?_
  have hp0 : p ∈ maximalIdealAt w := by
    have hmul : φ s.1 * Localization.mk p s ∈ IsLocalRing.maximalIdeal Rloc :=
      (IsLocalRing.maximalIdeal Rloc).mul_mem_left _ hr'
    have hmk : φ s.1 * Localization.mk p s = φ p := by
      rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' Rloc p s
    rw [hmk, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt w),
      Ideal.mem_primeCompl_iff, not_not] at hmul
    exact hmul
  have hp_span := mem_ideal_span_sub_C_of_eval_eq_zero w (mem_maximalIdealAt_iff.1 hp0)
  have hφp : φ p ∈ I := by
    have hmap_le : Ideal.map φ
        (Ideal.span (Set.range fun j : Fin t ↦ MvPolynomial.X j - MvPolynomial.C (w j))) ≤ I := by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact Ideal.subset_span (Set.mem_range_self j)
    exact hmap_le (Ideal.mem_map_of_mem φ hp_span)
  have hs_unit : IsUnit (φ s.1) := IsLocalization.map_units Rloc s
  obtain ⟨u, hu⟩ := hs_unit.exists_left_inv
  have hmk' : Localization.mk p s = u * φ p := hs_unit.mul_left_cancel <| by
    have hmk : φ s.1 * Localization.mk p s = φ p := by
      rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' Rloc p s
    rw [hmk, ← mul_assoc, mul_comm (φ s.1) u, hu, one_mul]
  exact hmk' ▸ I.mul_mem_left u hφp

private lemma maximalIdeal_le_of_sub_C_mem {t : ℕ} {w : Fin t → ℂ}
    {I : Ideal (Localization.AtPrime (maximalIdealAt w))}
    (h : ∀ j : Fin t, algebraMap (MvPolynomial (Fin t) ℂ)
      (Localization.AtPrime (maximalIdealAt w)) (MvPolynomial.X j - MvPolynomial.C (w j)) ∈ I) :
    IsLocalRing.maximalIdeal (Localization.AtPrime (maximalIdealAt w)) ≤ I := by
  rw [maximalIdeal_localization_eq_span_sub_C, Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  exact h j

private lemma complexIntersectionMult_eq_one_of_maximalIdeal {t : ℕ}
    (G : Fin t → MvPolynomial (Fin t) ℂ) (w : Fin t → ℂ)
    (hI : Ideal.span (Set.range fun i ↦
        algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) (G i)) =
      IsLocalRing.maximalIdeal (Localization.AtPrime (maximalIdealAt w))) :
    complexIntersectionMult G w = 1 := by
  let Rloc := Localization.AtPrime (maximalIdealAt w)
  let I := Ideal.span (Set.range fun i ↦ algebraMap (MvPolynomial (Fin t) ℂ) Rloc (G i))
  have hco : IsCoatom I := by
    change I = IsLocalRing.maximalIdeal Rloc at hI
    rw [hI]
    exact (IsLocalRing.maximalIdeal.isMaximal Rloc).out
  have : IsSimpleModule Rloc (Rloc ⧸ I) := isSimpleModule_iff_isCoatom.2 hco
  rw [complexIntersectionMult_def]
  exact Module.length_eq_one Rloc (Rloc ⧸ I)

private lemma complexIntersectionMult_X_sub_C {t : ℕ} (w : Fin t → ℂ) :
    complexIntersectionMult (fun j : Fin t ↦ MvPolynomial.X j - MvPolynomial.C (w j)) w = 1 :=
  complexIntersectionMult_eq_one_of_maximalIdeal _ w
    (maximalIdeal_localization_eq_span_sub_C w).symm

private lemma mem_ideal_of_mul_unit {t : ℕ} (w : Fin t → ℂ)
    {I : Ideal (Localization.AtPrime (maximalIdealAt w))}
    {p u : MvPolynomial (Fin t) ℂ}
    (hpu : algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w))
      (p * u) ∈ I) (hu : MvPolynomial.eval w u ≠ 0) :
    algebraMap (MvPolynomial (Fin t) ℂ) (Localization.AtPrime (maximalIdealAt w)) p ∈ I := by
  have hunit : IsUnit (algebraMap (MvPolynomial (Fin t) ℂ)
      (Localization.AtPrime (maximalIdealAt w)) u) := by
    rw [IsLocalization.AtPrime.isUnit_to_map_iff _ (maximalIdealAt w),
      Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff]
    exact hu
  obtain ⟨a, ha⟩ := hunit.exists_right_inv
  rw [map_mul] at hpu
  have hm := I.mul_mem_right a hpu
  rwa [mul_assoc, ha, mul_one] at hm

private lemma specializeBase_rename_inl {d t : ℕ} (x : Fin d → ℝ) (r : MvPolynomial (Fin d) ℝ) :
    specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ))
      (MvPolynomial.rename Sum.inl r : MvPolynomial (Fin d ⊕ Fin t) ℝ) =
    MvPolynomial.C (MvPolynomial.eval x r : ℂ) := by
  induction r using MvPolynomial.induction_on with
  | C c => simp [specializeBase_C]
  | add a b ha hb => simp [ha, hb]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.rename_X, specializeBase_mul, specializeBase_X_inl, ha,
      MvPolynomial.eval_mul, MvPolynomial.eval_X, Complex.ofReal_mul, MvPolynomial.C_mul]

private lemma pderiv_rename_inl_inr {d : ℕ} (j : Fin 2) (r : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.pderiv (Sum.inr j) (MvPolynomial.rename Sum.inl r :
      MvPolynomial (Fin d ⊕ Fin 2) ℝ) = 0 := by
  induction r using MvPolynomial.induction_on with
  | C c => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | mul_X a i ha =>
    rw [map_mul, MvPolynomial.rename_X, MvPolynomial.pderiv_mul, ha, zero_mul,
      MvPolynomial.pderiv_X_of_ne (by simp), mul_zero, add_zero]

end Helpers

/-! ### 3. Unconditional Graph-Pair Base Case & Joint Hypothesis Witness -/

section GraphPair

/-- **Unconditional graph-pair delineability (standard Lean axioms)**: for any base dimension `d`,
any `dim`-dimensional real analytic submanifold `S ⊆ ℝ^d`, and any polynomials
`p, q ∈ ℝ[x_0, …, x_{d-1}]`, the system `(y_0 - p(x), y_1 - q(x))` is unconditionally analytic
variety delineable over `S` with one section `θ_0(x) = (p(x), q(x))` of constant intersection
multiplicity `1`. -/
theorem isAnalyticVarietyDelineable_graph_pair {d dim : ℕ}
    (p q : MvPolynomial (Fin d) ℝ) {S : Set (Fin d → ℝ)}
    (hS : TauCeti.IsAnalyticSubmanifold dim S) :
    IsAnalyticVarietyDelineable dim
      ![MvPolynomial.X (Sum.inr 0) - MvPolynomial.rename Sum.inl p,
        MvPolynomial.X (Sum.inr 1) - MvPolynomial.rename Sum.inl q] S := by
  let f : MvPolynomial (Fin d ⊕ Fin 2) ℝ :=
    MvPolynomial.X (Sum.inr 0) - MvPolynomial.rename Sum.inl p
  let g : MvPolynomial (Fin d ⊕ Fin 2) ℝ :=
    MvPolynomial.X (Sum.inr 1) - MvPolynomial.rename Sum.inl q
  let θ : Fin 1 → (Fin d → ℝ) → (Fin 2 → ℝ) :=
    fun _ x ↦ ![MvPolynomial.eval x p, MvPolynomial.eval x q]
  let m : Fin 1 → ℕ := fun _ ↦ 1
  rw [isAnalyticVarietyDelineable_iff]
  refine ⟨1, θ, m, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [hS.analyticOnSubmanifold_pi_iff]
    intro i; fin_cases i
    · exact ((AnalyticOnNhd.eval_mvPolynomial p).mono (Set.subset_univ S)).analyticOnSubmanifold hS
    · exact ((AnalyticOnNhd.eval_mvPolynomial q).mono (Set.subset_univ S)).analyticOnSubmanifold hS
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro x _ y
    have hf_ev : MvPolynomial.eval (Sum.elim x y) f = y 0 - MvPolynomial.eval x p := by
      simp [f, MvPolynomial.eval_rename, Sum.elim_comp_inl]
    have hg_ev : MvPolynomial.eval (Sum.elim x y) g = y 1 - MvPolynomial.eval x q := by
      simp [g, MvPolynomial.eval_rename, Sum.elim_comp_inl]
    constructor
    · intro hfg
      refine ⟨0, funext fun i ↦ ?_⟩
      fin_cases i
      · have h0 : MvPolynomial.eval (Sum.elim x y) f = 0 := hfg 0
        rw [hf_ev, sub_eq_zero] at h0
        exact h0.symm
      · have h1 : MvPolynomial.eval (Sum.elim x y) g = 0 := hfg 1
        rw [hg_ev, sub_eq_zero] at h1
        exact h1.symm
    · rintro ⟨_, rfl⟩ l
      fin_cases l
      · simp [θ, MvPolynomial.eval_rename, Sum.elim_comp_inl]
      · simp [θ, MvPolynomial.eval_rename, Sum.elim_comp_inl]
  · intro _; exact Nat.one_pos
  · intro _ x _
    let w : Fin 2 → ℂ := fun i ↦ (θ 0 x i : ℂ)
    have hspec (l : Fin 2) :
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l) =
          MvPolynomial.X l - MvPolynomial.C (w l) := by
      fin_cases l
      · dsimp [f, w, θ]
        rw [specializeBase_def, map_sub, ← specializeBase_def, ← specializeBase_def,
          specializeBase_X_inr, specializeBase_rename_inl]
      · dsimp [g, w, θ]
        rw [specializeBase_def, map_sub, ← specializeBase_def, ← specializeBase_def,
          specializeBase_X_inr, specializeBase_rename_inl]
    change complexIntersectionMult
      (fun l ↦ specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l)) w = (1 : ℕ∞)
    simp_rw [hspec]
    rw [complexIntersectionMult_X_sub_C w]

/-- **Joint satisfiability of all McCallum–Brown hypotheses (standard Lean axioms)**: for any base
dimension `d : ℕ` and any polynomials `p, q ∈ ℝ[x_0, …, x_{d-1}]`, the graph-pair system
`f = y_0 - p(x)`, `g = y_1 - q(x)` over `S = Set.univ : Set (Fin d → ℝ)` with generalized
discriminant `D = 1` simultaneously satisfies every hypothesis of
`AlgebraicGeometry.mcCallumBrown_variety_delineability`, and its conclusion holds
unconditionally. -/
theorem graph_pair_satisfies_mcCallumBrown_hypotheses (d : ℕ) (p q : MvPolynomial (Fin d) ℝ) :
    let f : MvPolynomial (Fin d ⊕ Fin 2) ℝ :=
      MvPolynomial.X (Sum.inr 0) - MvPolynomial.rename Sum.inl p
    let g : MvPolynomial (Fin d ⊕ Fin 2) ℝ :=
      MvPolynomial.X (Sum.inr 1) - MvPolynomial.rename Sum.inl q
    let D : MvPolynomial (Fin d) ℝ := 1
    let S : Set (Fin d → ℝ) := Set.univ
    0 < fiberTotalDegree f ∧
    0 < fiberTotalDegree g ∧
    IsRelPrime f g ∧
    IsGeneralizedDiscriminant ![f, g] D ∧
    D ≠ 0 ∧
    TauCeti.IsAnalyticSubmanifold d S ∧
    SimplyConnectedSpace S ∧
    HasConstantTotalComplexMultiplicity ![f, g] S 1 ∧
    (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) ∧
    (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      MvPolynomial.eval (Sum.elim x y) f = 0 →
      MvPolynomial.eval (Sum.elim x y) g = 0 →
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
      MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) ∧
    IsAnalyticVarietyDelineable d ![f, g] S := by
  intro f g D S
  have hf_deg : 0 < fiberTotalDegree f := by
    rw [show fiberTotalDegree f = 1 from fiberTotalDegree_X_inr_sub_rename_inl 0 p]
    exact Nat.one_pos
  have hg_deg : 0 < fiberTotalDegree g := by
    rw [show fiberTotalDegree g = 1 from fiberTotalDegree_X_inr_sub_rename_inl 1 q]
    exact Nat.one_pos
  have hg_ne : g ≠ 0 := fun hg0 ↦ by
    have h1 := fiberTotalDegree_X_inr_sub_rename_inl (1 : Fin 2) q
    change fiberTotalDegree g = 1 at h1
    rw [hg0, fiberTotalDegree_zero] at h1
    omega
  have hcop : IsRelPrime f g := by
    have hp_ev : evalVarAsPoly (Sum.inr 0) (MvPolynomial.rename Sum.inl p :
        MvPolynomial (Fin d ⊕ Fin 2) ℝ) = Polynomial.C (MvPolynomial.rename Sum.inl p) :=
      evalVarAsPoly_eq_C_of_degreeOf_eq_zero (degreeOf_rename_inl_inr p 0)
    have hf_ev : evalVarAsPoly (Sum.inr 0) f =
        Polynomial.X - Polynomial.C (MvPolynomial.rename Sum.inl p) := by
      change evalVarAsPoly (Sum.inr 0)
          (MvPolynomial.X (Sum.inr 0) - MvPolynomial.rename Sum.inl p) = _
      rw [map_sub, evalVarAsPoly_X, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hp_ev]
    refine isRelPrime_of_degreeOf_eq_zero (Sum.inr 0) hg_ne ?_
      (by rw [hf_ev, Polynomial.natDegree_X_sub_C])
      (by rw [hf_ev, (Polynomial.monic_X_sub_C _).leadingCoeff]; exact isUnit_one)
    have hX : (MvPolynomial.X (Sum.inr 1) : MvPolynomial (Fin d ⊕ Fin 2) ℝ).degreeOf
        (Sum.inr 0) = 0 := MvPolynomial.degreeOf_X_of_ne (by simp)
    have hneg : (-MvPolynomial.rename (Sum.inl : Fin d → Fin d ⊕ Fin 2) q).degreeOf
        (Sum.inr 0) = 0 := by
      rw [MvPolynomial.degreeOf_neg]; exact degreeOf_rename_inl_inr q 0
    dsimp only [g]; rw [sub_eq_add_neg]
    exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hX.le hneg.le))
  have hJ : fiberJacobianDet ![f, g] = 1 := by
    rw [fiberJacobianDet_two]
    have hfy : MvPolynomial.pderiv (Sum.inr 0) f = 1 := by simp [f, pderiv_rename_inl_inr 0 p]
    have hfz : MvPolynomial.pderiv (Sum.inr 1) f = 0 := by
      simp [f, pderiv_rename_inl_inr 1 p,
        MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inr 0 : Fin d ⊕ Fin 2) ≠ Sum.inr 1)]
    have hgy : MvPolynomial.pderiv (Sum.inr 0) g = 0 := by
      simp [g, pderiv_rename_inl_inr 0 q,
        MvPolynomial.pderiv_X_of_ne (by simp : (Sum.inr 1 : Fin d ⊕ Fin 2) ≠ Sum.inr 0)]
    have hgz : MvPolynomial.pderiv (Sum.inr 1) g = 1 := by simp [g, pderiv_rename_inl_inr 1 q]
    rw [hfy, hfz, hgy, hgz]; ring
  have hD : IsGeneralizedDiscriminant ![f, g] D := by
    rw [isGeneralizedDiscriminant_iff, show (MvPolynomial.rename Sum.inl D :
        MvPolynomial (Fin d ⊕ Fin 2) ℝ) = fiberJacobianDet ![f, g] by simp [D, hJ]]
    exact Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _))
  have hS : TauCeti.IsAnalyticSubmanifold d S := isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  have hS_sc : SimplyConnectedSpace S :=
    (convex_univ.isSimplyConnected Set.univ_nonempty).simplyConnectedSpace
  have hN : HasConstantTotalComplexMultiplicity ![f, g] S 1 := by
    rw [hasConstantTotalComplexMultiplicity_iff]
    intro x _
    let w₀ : Fin 2 → ℂ := ![(MvPolynomial.eval x p : ℂ), (MvPolynomial.eval x q : ℂ)]
    have hspec (l : Fin 2) :
        specializeBase (algebraMap ℝ ℂ) (fun i ↦ (x i : ℂ)) (![f, g] l) =
          MvPolynomial.X l - MvPolynomial.C (w₀ l) := by
      fin_cases l
      · dsimp [f, w₀]
        rw [specializeBase_def, map_sub, ← specializeBase_def, ← specializeBase_def,
          specializeBase_X_inr, specializeBase_rename_inl]
      · dsimp [g, w₀]
        rw [specializeBase_def, map_sub, ← specializeBase_def, ← specializeBase_def,
          specializeBase_X_inr, specializeBase_rename_inl]
    refine ⟨{w₀}, ?_, ?_⟩
    · ext w
      simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      simp_rw [hspec]
      exact ⟨fun hw ↦ hw ▸ fun l ↦ by simp,
        fun hw ↦ funext fun l ↦ sub_eq_zero.1 (by simpa using hw l)⟩
    · simp_rw [hspec]; rw [Finset.sum_singleton, complexIntersectionMult_X_sub_C w₀]; rfl
  refine ⟨hf_deg, hg_deg, hcop, hD, one_ne_zero, hS, hS_sc, hN,
    fun _ _ _ _ ↦ by simp [D], fun _ _ _ _ _ ↦ ?_, isAnalyticVarietyDelineable_graph_pair p q hS⟩
  left; simp [f, pderiv_rename_inl_inr 0 p]

end GraphPair

/-! ### 4. Sharpness Counterexamples Under Standard Lean Axioms -/

section SharpnessCounterexamples

private lemma circle_complex_zeros_mult {x : Fin 2 → ℝ} (hx : x 0 ^ 2 + x 1 ^ 2 = 1)
    {w : Fin 2 → ℂ}
    (hw0 : MvPolynomial.eval w (MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
      MvPolynomial.C (x 0 : ℂ)) = 0)
    (hw1 : MvPolynomial.eval w (2 * MvPolynomial.X 0 * MvPolynomial.X 1 -
      MvPolynomial.C (x 1 : ℂ)) = 0) :
    complexIntersectionMult
      ![MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.C (x 0 : ℂ),
        2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (x 1 : ℂ)] w = 1 := by
  let Fx : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.C (x 0 : ℂ)
  let Gx : MvPolynomial (Fin 2) ℂ :=
    2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (x 1 : ℂ)
  let Rloc := Localization.AtPrime (maximalIdealAt w)
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I := Ideal.span (Set.range fun i : Fin 2 ↦ φ (![Fx, Gx] i))
  refine complexIntersectionMult_eq_one_of_maximalIdeal _ w (le_antisymm ?_ ?_)
  · exact span_le_maximalIdeal_of_eval_zero w _ fun i ↦ by fin_cases i <;> assumption
  · let U : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 + MvPolynomial.C Complex.I * MvPolynomial.X 1
    let V : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 - MvPolynomial.C Complex.I * MvPolynomial.X 1
    let u₀ : ℂ := w 0 + Complex.I * w 1
    let v₀ : ℂ := w 0 - Complex.I * w 1
    let ζ : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
    let ζbar : ℂ := (x 0 : ℂ) - Complex.I * (x 1 : ℂ)
    have hζ_prod : ζ * ζbar = 1 := by
      have hxc : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hx
      calc ζ * ζbar = (x 0 : ℂ) ^ 2 - Complex.I ^ 2 * (x 1 : ℂ) ^ 2 := by ring
        _ = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := hxc
    have he0 : w 0 ^ 2 - w 1 ^ 2 - (x 0 : ℂ) = 0 := by simpa [Fx] using hw0
    have he1 : 2 * w 0 * w 1 - (x 1 : ℂ) = 0 := by simpa [Gx] using hw1
    have hu₀_sq : u₀ ^ 2 = ζ := by
      have hI2 := Complex.I_sq
      calc u₀ ^ 2 = (w 0 ^ 2 - w 1 ^ 2) + Complex.I * (2 * w 0 * w 1) +
            (Complex.I ^ 2 + 1) * w 1 ^ 2 := by ring
        _ = ζ := by rw [hI2, sub_eq_zero.1 he0, sub_eq_zero.1 he1]; dsimp [ζ]; ring
    have hv₀_sq : v₀ ^ 2 = ζbar := by
      have hI2 := Complex.I_sq
      calc v₀ ^ 2 = (w 0 ^ 2 - w 1 ^ 2) - Complex.I * (2 * w 0 * w 1) +
            (Complex.I ^ 2 + 1) * w 1 ^ 2 := by ring
        _ = ζbar := by rw [hI2, sub_eq_zero.1 he0, sub_eq_zero.1 he1]; dsimp [ζbar]; ring
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦
      left_ne_zero_of_mul_eq_one hζ_prod (by rw [← hu₀_sq, h0]; norm_num)
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦
      right_ne_zero_of_mul_eq_one hζ_prod (by rw [← hv₀_sq, h0]; norm_num)
    have hI2 : (MvPolynomial.C Complex.I : MvPolynomial (Fin 2) ℂ) ^ 2 = -1 := by
      rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hU_fac : Fx + MvPolynomial.C Complex.I * Gx =
        (U - MvPolynomial.C u₀) * (U + MvPolynomial.C u₀) := by
      have hC_sq : (MvPolynomial.C (σ := Fin 2) u₀) ^ 2 = MvPolynomial.C ζ := by
        rw [← map_pow, hu₀_sq]
      calc Fx + MvPolynomial.C Complex.I * Gx
          = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 +
            2 * MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 1 -
            MvPolynomial.C ζ := by simp only [Fx, Gx, ζ, map_add, map_mul]; ring
        _ = U ^ 2 - (MvPolynomial.C Complex.I ^ 2 + 1) * MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C ζ := by dsimp [U]; ring
        _ = U ^ 2 - MvPolynomial.C u₀ ^ 2 := by rw [hI2, neg_add_cancel, zero_mul, sub_zero, hC_sq]
        _ = (U - MvPolynomial.C u₀) * (U + MvPolynomial.C u₀) := by ring
    have hV_fac : Fx - MvPolynomial.C Complex.I * Gx =
        (V - MvPolynomial.C v₀) * (V + MvPolynomial.C v₀) := by
      have hC_sq : (MvPolynomial.C (σ := Fin 2) v₀) ^ 2 = MvPolynomial.C ζbar := by
        rw [← map_pow, hv₀_sq]
      calc Fx - MvPolynomial.C Complex.I * Gx
          = MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 -
            2 * MvPolynomial.C Complex.I * MvPolynomial.X 0 * MvPolynomial.X 1 -
            MvPolynomial.C ζbar := by simp only [Fx, Gx, ζbar, map_sub, map_mul]; ring
        _ = V ^ 2 - (MvPolynomial.C Complex.I ^ 2 + 1) * MvPolynomial.X 1 ^ 2 -
            MvPolynomial.C ζbar := by dsimp [V]; ring
        _ = V ^ 2 - MvPolynomial.C v₀ ^ 2 := by rw [hI2, neg_add_cancel, zero_mul, sub_zero, hC_sq]
        _ = (V - MvPolynomial.C v₀) * (V + MvPolynomial.C v₀) := by ring
    have hFx_mem : φ Fx ∈ I := Ideal.subset_span (Set.mem_range_self 0)
    have hGx_mem : φ Gx ∈ I := Ideal.subset_span (Set.mem_range_self 1)
    have hU_mem : φ (U - MvPolynomial.C u₀) ∈ I :=
      mem_ideal_of_mul_unit w (p := U - MvPolynomial.C u₀) (u := U + MvPolynomial.C u₀) (by
        rw [← hU_fac, map_add, map_mul]; exact I.add_mem hFx_mem (I.mul_mem_left _ hGx_mem))
        (by simp [U, u₀, show (w 0 + Complex.I * w 1) + (w 0 + Complex.I * w 1) =
          2 * (w 0 + Complex.I * w 1) by ring, hu₀_ne])
    have hV_mem : φ (V - MvPolynomial.C v₀) ∈ I :=
      mem_ideal_of_mul_unit w (p := V - MvPolynomial.C v₀) (u := V + MvPolynomial.C v₀) (by
        rw [← hV_fac, map_sub, map_mul]; exact I.sub_mem hFx_mem (I.mul_mem_left _ hGx_mem))
        (by simp [V, v₀, show (w 0 - Complex.I * w 1) + (w 0 - Complex.I * w 1) =
          2 * (w 0 - Complex.I * w 1) by ring, hv₀_ne])
    have hX0_mem : φ (MvPolynomial.X 0 - MvPolynomial.C (w 0)) ∈ I := by
      have hlin : (MvPolynomial.X 0 - MvPolynomial.C (w 0)) * MvPolynomial.C (2 : ℂ) =
          (U - MvPolynomial.C u₀) + (V - MvPolynomial.C v₀) := by
        dsimp [U, V, u₀, v₀]; simp only [map_add, map_sub, map_mul, map_ofNat]; ring
      exact mem_ideal_of_mul_unit w (by rw [hlin, map_add]; exact I.add_mem hU_mem hV_mem)
        (by simp)
    have hX1_mem : φ (MvPolynomial.X 1 - MvPolynomial.C (w 1)) ∈ I := by
      have hlin : (MvPolynomial.X 1 - MvPolynomial.C (w 1)) * MvPolynomial.C (2 * Complex.I) =
          (U - MvPolynomial.C u₀) - (V - MvPolynomial.C v₀) := by
        dsimp [U, V, u₀, v₀]; simp only [map_add, map_sub, map_mul, map_ofNat]; ring
      exact mem_ideal_of_mul_unit w (by rw [hlin, map_sub]; exact I.sub_mem hU_mem hV_mem)
        (by simp [Complex.I_ne_zero])
    exact maximalIdeal_le_of_sub_C_mem fun j ↦ by fin_cases j <;> assumption

private lemma circle_submanifold :
    TauCeti.IsAnalyticSubmanifold 1 {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} := by
  let F : (Fin 2 → ℝ) → Fin 1 → ℝ := fun x _ ↦ x 0 ^ 2 + x 1 ^ 2
  have hS_eq : {x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} = {x ∈ Set.univ | F x = fun _ ↦ 1} := by
    ext x; simp [F, funext_iff]
  have hsub : TauCeti.IsAnalyticSubmanifold (2 - 1) {x ∈ Set.univ | F x = fun _ ↦ 1} := by
    refine TauCeti.isAnalyticSubmanifold_setOf_eq_of_surjective_fderiv (by decide) isOpen_univ
      ?_ ⟨![1, 0], Set.mem_univ _, by ext; simp [F]⟩ ?_
    · exact fun x _ ↦ AnalyticAt.pi fun _ ↦
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).analyticAt x).pow 2).add
          (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).analyticAt x).pow 2)
    · intro x _ hxF c
      have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := congrFun hxF 0
      let DF : (Fin 2 → ℝ) →L[ℝ] Fin 1 → ℝ := ContinuousLinearMap.pi fun _ ↦
        (2 * x 0) • ContinuousLinearMap.proj 0 + (2 * x 1) • ContinuousLinearMap.proj 1
      have hhas : HasFDerivAt F DF x := by
        rw [hasFDerivAt_pi]; intro _
        have h0 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 0 ^ 2)
            ((2 * x 0) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)) x := by
          simpa [smul_smul, mul_comm] using
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt).pow 2
        have h1 : HasFDerivAt (fun u : Fin 2 → ℝ ↦ u 1 ^ 2)
            ((2 * x 1) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) x := by
          simpa [smul_smul, mul_comm] using
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).pow 2
        exact h0.add h1
      rw [hhas.fderiv]
      refine ⟨(c 0 / 2) • x, ?_⟩
      ext i
      rw [Subsingleton.elim i 0]
      simp only [DF, ContinuousLinearMap.pi_apply, add_apply, smul_apply,
        ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
      calc 2 * x 0 * (c 0 / 2 * x 0) + 2 * x 1 * (c 0 / 2 * x 1)
          = c 0 * (x 0 ^ 2 + x 1 ^ 2) := by ring
        _ = c 0 := by rw [hx1, mul_one]
  rw [← hS_eq] at hsub
  exact hsub

private lemma circle_not_simplyConnected :
    ¬ SimplyConnectedSpace ({x : Fin 2 → ℝ | x 0 ^ 2 + x 1 ^ 2 = 1} : Set (Fin 2 → ℝ)) := by
  let S : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}
  intro hsc
  let toCircle : S → Circle := fun x ↦ ⟨(x.1 0 : ℂ) + Complex.I * (x.1 1 : ℂ), by
    change ((x.1 0 : ℂ) + Complex.I * (x.1 1 : ℂ)) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_eq_sqrt_sq_add_sq]
    have hx1 : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := x.2
    simp [hx1]⟩
  let ofCircle : Circle → S := fun z ↦ ⟨![z.1.re, z.1.im], by
    have hns : Complex.normSq (z : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, z.norm_coe, one_pow]
    rw [Complex.normSq_apply] at hns
    simpa [S, sq] using hns⟩
  let e : S ≃ₜ Circle :=
    { toFun := toCircle, invFun := ofCircle
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ by
        fin_cases i <;> simp [toCircle, ofCircle])
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (Complex.ext (by simp [toCircle, ofCircle])
        (by simp [toCircle, ofCircle]))
      continuous_toFun := Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)).add
          (continuous_const.mul
            (Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
        fin_cases i
        · exact Complex.continuous_re.comp continuous_subtype_val
        · exact Complex.continuous_im.comp continuous_subtype_val) _ }
  have : SimplyConnectedSpace Circle := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hsub : Subsingleton (Multiplicative ℤ) :=
    (Circle.fundamentalGroupMulEquiv (1 : Circle)).toEquiv.symm.subsingleton
  exact absurd (Subsingleton.elim (Multiplicative.ofAdd (0 : ℤ)) (Multiplicative.ofAdd 1))
    (by decide)

/-- **Sharpness of simple connectivity (standard Lean axioms)**: on the unit circle
`S = {x ∈ ℝ^2 | x_0^2 + x_1^2 = 1}`, the system `f = y_0^2 - y_1^2 - x_0`, `g = 2 y_0 y_1 - x_1`
with generalized discriminant `D = 16 (x_0^2 + x_1^2)` satisfies every hypothesis of
`AlgebraicGeometry.mcCallumBrown_variety_delineability` except `SimplyConnectedSpace S` (which
fails), and is not analytic variety delineable over `S` due to square-root monodromy around
`S^1`. -/
theorem exists_not_isAnalyticVarietyDelineable_circle_monodromy :
    ∃ (f g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) (D : MvPolynomial (Fin 2) ℝ)
      (S : Set (Fin 2 → ℝ)),
      0 < fiberTotalDegree f ∧
      0 < fiberTotalDegree g ∧
      IsRelPrime f g ∧
      IsGeneralizedDiscriminant ![f, g] D ∧
      D ≠ 0 ∧
      TauCeti.IsAnalyticSubmanifold 1 S ∧
      HasConstantTotalComplexMultiplicity ![f, g] S 4 ∧
      (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) ∧
      (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
        MvPolynomial.eval (Sum.elim x y) f = 0 →
        MvPolynomial.eval (Sum.elim x y) g = 0 →
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) ∧
      ¬ SimplyConnectedSpace S ∧
      ¬ IsAnalyticVarietyDelineable 1 ![f, g] S := by
  let f : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    MvPolynomial.X (Sum.inr 0) ^ 2 - MvPolynomial.X (Sum.inr 1) ^ 2 - MvPolynomial.X (Sum.inl 0)
  let g : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ :=
    2 * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) - MvPolynomial.X (Sum.inl 1)
  let D : MvPolynomial (Fin 2) ℝ := 16 * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2)
  let S : Set (Fin 2 → ℝ) := {x | x 0 ^ 2 + x 1 ^ 2 = 1}
  refine ⟨f, g, D, S, ?_, ?_, ?_, ?_, ?_, circle_submanifold, ?_, ?_, ?_,
    circle_not_simplyConnected, ?_⟩
  · refine fiberTotalDegree_pos_of_coeff_ne_zero (m := Finsupp.single 0 2) (by simp) ?_
    have heq : MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin 2) (MvPolynomial.rename Sum.swap f) =
        MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.C (MvPolynomial.X 0) := by
      simp [f]
    rw [heq, ← MvPolynomial.coeffAddMonoidHom_apply, map_sub, map_sub,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C]
    have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := Finsupp.single_ne_zero.2 (by decide) |>.symm
    have h1 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single 0 2 := fun h ↦ by
      have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h; simp at this
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h0), sub_zero, sub_zero]
    exact one_ne_zero
  · have hsum : (Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1).sum (fun _ e ↦ e) = 2 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]; simp
    refine fiberTotalDegree_pos_of_coeff_ne_zero
      (m := Finsupp.single 0 1 + Finsupp.single 1 1) (by omega) ?_
    have h2 : (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) = MvPolynomial.C 2 :=
      (map_ofNat MvPolynomial.C 2).symm
    have heq : MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin 2) (MvPolynomial.rename Sum.swap g) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 1)
          (2 : MvPolynomial (Fin 2) ℝ) - MvPolynomial.C (MvPolynomial.X 1) := by
      rw [show g = MvPolynomial.C 2 * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) -
          MvPolynomial.X (Sum.inl 1) by simp [g, ← h2]]
      simp only [map_sub, map_mul, MvPolynomial.rename_X, Sum.swap_inr, Sum.swap_inl,
        MvPolynomial.sumAlgEquiv_X_inl, MvPolynomial.sumAlgEquiv_X_inr]
      rw [show (MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin 2)) ((MvPolynomial.rename Sum.swap)
          (MvPolynomial.C (2 : ℝ))) = MvPolynomial.C 2 by simp [map_ofNat]]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
        (fun _ _ _ ↦ pow_add _ _ _)]
      simp [Finsupp.prod_single_index, mul_assoc, map_ofNat]
    rw [heq, ← MvPolynomial.coeffAddMonoidHom_apply, map_sub, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.coeff_monomial, MvPolynomial.coeff_C,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      have := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) h.symm; simp at this
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), sub_zero]
    exact two_ne_zero
  · have hg_ne : g ≠ 0 := fun hg0 ↦ by
      have hev := congrArg (MvPolynomial.eval (Sum.elim ![0, 1] ![0, 0])) hg0
      simp [g] at hev
    have hf_ev : evalVarAsPoly (Sum.inl 0) f =
        -(Polynomial.X -
          Polynomial.C (MvPolynomial.X (Sum.inr 0) ^ 2 - MvPolynomial.X (Sum.inr 1) ^ 2)) := by
      simp [f, evalVarAsPoly_X]
    refine isRelPrime_of_degreeOf_eq_zero (Sum.inl 0) hg_ne ?_
      (by rw [hf_ev, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C])
      (by rw [hf_ev, Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C _).leadingCoeff]
          exact isUnit_one.neg)
    have h0 : (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inl 0) = 0 := MvPolynomial.degreeOf_X_of_ne (by decide)
    have h1 : (MvPolynomial.X (Sum.inr 1) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inl 0) = 0 := MvPolynomial.degreeOf_X_of_ne (by decide)
    have h2 : (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).degreeOf (Sum.inl 0) = 0 := by
      rw [show (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) = MvPolynomial.C 2 from
        (map_ofNat MvPolynomial.C 2).symm]
      exact MvPolynomial.degreeOf_C _ _
    have hm2 : (2 * MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) :
        MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).degreeOf (Sum.inl 0) = 0 :=
      Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans <|
        Nat.add_le_add ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)) h1.le)
    have hneg : (-MvPolynomial.X (Sum.inl 1) : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inl 0) = 0 := by
      rw [MvPolynomial.degreeOf_neg]; exact MvPolynomial.degreeOf_X_of_ne (by decide)
    dsimp only [g]; rw [sub_eq_add_neg]
    exact Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hm2.le hneg.le))
  · rw [isGeneralizedDiscriminant_iff]
    let y : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
    let z : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
    let J := fiberJacobianDet ![f, g]
    have hJ : J = 4 * (y ^ 2 + z ^ 2) := by
      rw [show J = fiberJacobianDet ![f, g] from rfl, fiberJacobianDet_two]
      have hfy : MvPolynomial.pderiv (Sum.inr 0) f = 2 * y := by
        simp [f, y,
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0)]
      have hfz : MvPolynomial.pderiv (Sum.inr 1) f = -(2 * z) := by
        simp [f, z,
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1)]
      have h2C : (2 : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) = MvPolynomial.C 2 :=
        (map_ofNat MvPolynomial.C 2).symm
      have hgy : MvPolynomial.pderiv (Sum.inr 0) g = 2 * z := by
        simp only [g, z, h2C, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
          zero_add, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0),
          mul_zero, add_zero, sub_zero]
      have hgz : MvPolynomial.pderiv (Sum.inr 1) g = 2 * y := by
        simp only [g, y, h2C, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
          zero_add, MvPolynomial.pderiv_X_self, mul_one,
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1),
          mul_zero, zero_add, sub_zero]
      rw [hfy, hfz, hgy, hgz]; ring
    have hid : (MvPolynomial.rename Sum.inl D : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) =
        16 * (f - 2 * (y ^ 2 - z ^ 2)) * f + 16 * (g - 4 * y * z) * g + J * J := by
      rw [hJ]; simp [D, f, g, y, z, map_ofNat]; ring
    rw [hid]
    let I := Ideal.span (Set.range ![f, g] ∪ {fiberJacobianDet ![f, g]})
    exact I.add_mem (I.add_mem
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self 0))))
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self 1)))))
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _))))
  · intro h0
    have hev := congrArg (MvPolynomial.eval ![1, 0]) h0
    simp [D] at hev
  · rw [hasConstantTotalComplexMultiplicity_iff]
    intro x hx
    have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    let ζ : ℂ := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
    let ζbar : ℂ := (x 0 : ℂ) - Complex.I * (x 1 : ℂ)
    have hζ_prod : ζ * ζbar = 1 := by
      have hxc : (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 = 1 := by exact_mod_cast hx1
      calc ζ * ζbar = (x 0 : ℂ) ^ 2 - Complex.I ^ 2 * (x 1 : ℂ) ^ 2 := by ring
        _ = (x 0 : ℂ) ^ 2 + (x 1 : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
        _ = 1 := hxc
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq ζ two_pos
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq ζbar two_pos
    have hα_ne : α ≠ 0 := fun h0 ↦
      left_ne_zero_of_mul_eq_one hζ_prod (by rw [← hα, h0]; norm_num)
    have hβ_ne : β ≠ 0 := fun h0 ↦
      right_ne_zero_of_mul_eq_one hζ_prod (by rw [← hβ, h0]; norm_num)
    let pt (s₁ s₂ : ℂ) : Fin 2 → ℂ := ![(s₁ + s₂) / 2, (s₁ - s₂) / (2 * Complex.I)]
    let w₁ := pt α β; let w₂ := pt α (-β); let w₃ := pt (-α) β; let w₄ := pt (-α) (-β)
    have hpt_uv (s₁ s₂ : ℂ) :
        pt s₁ s₂ 0 + Complex.I * pt s₁ s₂ 1 = s₁ ∧ pt s₁ s₂ 0 - Complex.I * pt s₁ s₂ 1 = s₂ := by
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_one]
      have h2I : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
      constructor <;> field_simp [h2I] <;> ring
    have hpt_inj (s₁ s₂ t₁ t₂ : ℂ) (h : pt s₁ s₂ = pt t₁ t₂) : s₁ = t₁ ∧ s₂ = t₂ := by
      have hu := congrArg (fun u : Fin 2 → ℂ ↦ u 0 + Complex.I * u 1) h
      have hv := congrArg (fun u : Fin 2 → ℂ ↦ u 0 - Complex.I * u 1) h
      rw [(hpt_uv s₁ s₂).1, (hpt_uv t₁ t₂).1] at hu
      rw [(hpt_uv s₁ s₂).2, (hpt_uv t₁ t₂).2] at hv
      exact ⟨hu, hv⟩
    have hspec (i : Fin 2) :
        specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (![f, g] i) =
          ![MvPolynomial.X 0 ^ 2 - MvPolynomial.X 1 ^ 2 - MvPolynomial.C (x 0 : ℂ),
            2 * MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.C (x 1 : ℂ)] i := by
      fin_cases i
      · simp [f, specializeBase_def]
      · simp [g, specializeBase_def, mul_assoc]
    have hzero_iff (w : Fin 2 → ℂ) :
        (∀ i : Fin 2, MvPolynomial.eval w
          (specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (![f, g] i)) = 0) ↔
        w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄ := by
      simp_rw [hspec, Fin.forall_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_pow, map_mul,
        MvPolynomial.eval_X, MvPolynomial.eval_C, map_ofNat]
      constructor
      · rintro ⟨hw0, hw1⟩
        have hI2 := Complex.I_sq
        have hu_sq : (w 0 + Complex.I * w 1) ^ 2 = α ^ 2 := by
          calc (w 0 + Complex.I * w 1) ^ 2
              = (w 0 ^ 2 - w 1 ^ 2) + Complex.I * (2 * w 0 * w 1) +
                (Complex.I ^ 2 + 1) * w 1 ^ 2 := by ring
            _ = ζ := by rw [hI2, sub_eq_zero.1 hw0, sub_eq_zero.1 hw1]; dsimp [ζ]; ring
            _ = α ^ 2 := hα.symm
        have hv_sq : (w 0 - Complex.I * w 1) ^ 2 = β ^ 2 := by
          calc (w 0 - Complex.I * w 1) ^ 2
              = (w 0 ^ 2 - w 1 ^ 2) - Complex.I * (2 * w 0 * w 1) +
                (Complex.I ^ 2 + 1) * w 1 ^ 2 := by ring
            _ = ζbar := by rw [hI2, sub_eq_zero.1 hw0, sub_eq_zero.1 hw1]; dsimp [ζbar]; ring
            _ = β ^ 2 := hβ.symm
        have hpt_eq (s₁ s₂ : ℂ) (hu : w 0 + Complex.I * w 1 = s₁)
            (hv : w 0 - Complex.I * w 1 = s₂) : w = pt s₁ s₂ := by
          ext j; fin_cases j
          · change w 0 = (s₁ + s₂) / 2; rw [← hu, ← hv]; ring
          · change w 1 = (s₁ - s₂) / (2 * Complex.I); rw [← hu, ← hv]
            field_simp [Complex.I_ne_zero]; ring
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hu_sq with hu | hu <;>
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 hv_sq with hv | hv
        · exact Or.inl (hpt_eq α β hu hv)
        · exact Or.inr (Or.inl (hpt_eq α (-β) hu hv))
        · exact Or.inr (Or.inr (Or.inl (hpt_eq (-α) β hu hv)))
        · exact Or.inr (Or.inr (Or.inr (hpt_eq (-α) (-β) hu hv)))
      · have hchk (s₁ s₂ : ℂ) (hs₁ : s₁ ^ 2 = ζ) (hs₂ : s₂ ^ 2 = ζbar) :
            pt s₁ s₂ 0 ^ 2 - pt s₁ s₂ 1 ^ 2 - (x 0 : ℂ) = 0 ∧
            2 * pt s₁ s₂ 0 * pt s₁ s₂ 1 - (x 1 : ℂ) = 0 := by
          obtain ⟨huv1, huv2⟩ := hpt_uv s₁ s₂
          have hsum : (pt s₁ s₂ 0 ^ 2 - pt s₁ s₂ 1 ^ 2) +
              Complex.I * (2 * pt s₁ s₂ 0 * pt s₁ s₂ 1) = ζ := by
            calc (pt s₁ s₂ 0 ^ 2 - pt s₁ s₂ 1 ^ 2) + Complex.I * (2 * pt s₁ s₂ 0 * pt s₁ s₂ 1)
                = (pt s₁ s₂ 0 + Complex.I * pt s₁ s₂ 1) ^ 2 -
                    (Complex.I ^ 2 + 1) * pt s₁ s₂ 1 ^ 2 := by ring
              _ = ζ := by rw [huv1, hs₁, Complex.I_sq]; ring
          have hdiff : (pt s₁ s₂ 0 ^ 2 - pt s₁ s₂ 1 ^ 2) -
              Complex.I * (2 * pt s₁ s₂ 0 * pt s₁ s₂ 1) = ζbar := by
            calc (pt s₁ s₂ 0 ^ 2 - pt s₁ s₂ 1 ^ 2) - Complex.I * (2 * pt s₁ s₂ 0 * pt s₁ s₂ 1)
                = (pt s₁ s₂ 0 - Complex.I * pt s₁ s₂ 1) ^ 2 -
                    (Complex.I ^ 2 + 1) * pt s₁ s₂ 1 ^ 2 := by ring
              _ = ζbar := by rw [huv2, hs₂, Complex.I_sq]; ring
          exact ⟨sub_eq_zero.2 (mul_left_cancel₀ two_ne_zero (by linear_combination hsum + hdiff)),
            sub_eq_zero.2 (mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
              (by linear_combination hsum - hdiff))⟩
        rintro (rfl | rfl | rfl | rfl)
        · exact hchk α β hα hβ
        · exact hchk α (-β) hα (by rw [neg_sq, hβ])
        · exact hchk (-α) β (by rw [neg_sq, hα]) hβ
        · exact hchk (-α) (-β) (by rw [neg_sq, hα]) (by rw [neg_sq, hβ])
    have hα_neg : α ≠ -α := fun h ↦ hα_ne (by linear_combination h / 2)
    have hβ_neg : β ≠ -β := fun h ↦ hβ_ne (by linear_combination h / 2)
    have h12 : w₁ ≠ w₂ := fun h ↦ hβ_neg (hpt_inj _ _ _ _ h).2
    have h13 : w₁ ≠ w₃ := fun h ↦ hα_neg (hpt_inj _ _ _ _ h).1
    have h14 : w₁ ≠ w₄ := fun h ↦ hα_neg (hpt_inj _ _ _ _ h).1
    have h23 : w₂ ≠ w₃ := fun h ↦ hα_neg (hpt_inj _ _ _ _ h).1
    have h24 : w₂ ≠ w₄ := fun h ↦ hα_neg (hpt_inj _ _ _ _ h).1
    have h34 : w₃ ≠ w₄ := fun h ↦ hβ_neg (hpt_inj _ _ _ _ h).2
    refine ⟨{w₁, w₂, w₃, w₄}, ?_, ?_⟩
    · ext w
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_ofPred_eq]
      exact (hzero_iff w).symm
    · rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
      have hm_one (w : Fin 2 → ℂ) (hw : w = w₁ ∨ w = w₂ ∨ w = w₃ ∨ w = w₄) :
          complexIntersectionMult
            (fun i ↦ specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (![f, g] i)) w = 1 := by
        have hw_ev := (hzero_iff w).2 hw
        simp_rw [hspec] at hw_ev ⊢
        exact circle_complex_zeros_mult hx1 (hw_ev 0) (hw_ev 1)
      rw [hm_one w₁ (Or.inl rfl), hm_one w₂ (Or.inr (Or.inl rfl)),
        hm_one w₃ (Or.inr (Or.inr (Or.inl rfl))), hm_one w₄ (Or.inr (Or.inr (Or.inr rfl)))]
      rfl
  · intro x hx y hy
    have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    have hy1 : y 0 ^ 2 + y 1 ^ 2 = 1 := hy
    rw [MvPolynomial.orderAt_eq_zero_iff.2 (by simp [D, hx1]),
      MvPolynomial.orderAt_eq_zero_iff.2 (by simp [D, hy1])]
  · intro x hx y hf0 hg0
    have hx1 : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
    have hf0' : y 0 ^ 2 - y 1 ^ 2 - x 0 = 0 := by simpa [f] using hf0
    have hg0' : 2 * y 0 * y 1 - x 1 = 0 := by simpa [g] using hg0
    have hsum : (y 0 ^ 2 + y 1 ^ 2) ^ 2 = 1 := by
      linear_combination (y 0 ^ 2 - y 1 ^ 2 + x 0) * hf0' + (2 * y 0 * y 1 + x 1) * hg0' + hx1
    have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra! h0; rw [h0.1, h0.2] at hsum; norm_num at hsum
    rcases hne with hy0 | hy1
    · left
      have hfy : MvPolynomial.pderiv (Sum.inr 0) f = 2 * MvPolynomial.X (Sum.inr 0) := by
        simp [f, MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 1 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 0)]
      rw [hfy]; simp [hy0]
    · right; left
      have hfz : MvPolynomial.pderiv (Sum.inr 1) f = -(2 * MvPolynomial.X (Sum.inr 1)) := by
        simp [f, MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 2 ⊕ Fin 2) ≠ Sum.inr 1)]
      rw [hfz]; simp [hy1]
  · intro hdel
    rw [isAnalyticVarietyDelineable_iff] at hdel
    obtain ⟨k, θ, _, hθ_an, _, hcov, _, _⟩ := hdel
    let x₀ : Fin 2 → ℝ := ![1, 0]; let y₀ : Fin 2 → ℝ := ![1, 0]
    have hx₀ : x₀ ∈ S := by simp [S, x₀]
    have hy₀ : ∀ l : Fin 2, MvPolynomial.eval (Sum.elim x₀ y₀) (![f, g] l) = 0 := fun l ↦ by
      fin_cases l <;> simp [f, g, x₀, y₀]
    obtain ⟨j, hj⟩ := (hcov x₀ hx₀ y₀).1 hy₀
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![Real.cos t, Real.sin t]
    have hγ_mem : ∀ t : ℝ, γ t ∈ S := fun t ↦ by simp [S, γ, Real.cos_sq_add_sin_sq]
    have hγ_cont : Continuous γ :=
      continuous_pi fun i ↦ by
        fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
    let φ : ℝ → ℂ := fun t ↦ (θ j (γ t) 0 : ℂ) + Complex.I * (θ j (γ t) 1 : ℂ)
    have hθγ_cont : Continuous (fun t ↦ θ j (γ t)) :=
      (hθ_an j).continuousOn.comp_continuous hγ_cont hγ_mem
    have hφ_cont : Continuous φ :=
      (Complex.continuous_ofReal.comp ((continuous_apply 0).comp hθγ_cont)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply 1).comp hθγ_cont)))
    have hφ_sq : ∀ t : ℝ, φ t ^ 2 = Complex.exp (Complex.I * t) := fun t ↦ by
      have hzero : ∀ l : Fin 2, MvPolynomial.eval (Sum.elim (γ t) (θ j (γ t))) (![f, g] l) = 0 :=
        (hcov (γ t) (hγ_mem t) (θ j (γ t))).2 ⟨j, rfl⟩
      have hf0 : θ j (γ t) 0 ^ 2 - θ j (γ t) 1 ^ 2 - Real.cos t = 0 := by
        simpa [f, γ] using hzero 0
      have hg0 : 2 * θ j (γ t) 0 * θ j (γ t) 1 - Real.sin t = 0 := by
        simpa [g, γ] using hzero 1
      have hI2 := Complex.I_sq
      calc φ t ^ 2
          = ((θ j (γ t) 0 ^ 2 - θ j (γ t) 1 ^ 2 : ℝ) : ℂ) +
              Complex.I * ((2 * θ j (γ t) 0 * θ j (γ t) 1 : ℝ) : ℂ) +
              (Complex.I ^ 2 + 1) * (θ j (γ t) 1 : ℂ) ^ 2 := by dsimp [φ]; push_cast; ring
        _ = Complex.cos t + Complex.sin t * Complex.I := by
            rw [hI2, sub_eq_zero.1 hf0, sub_eq_zero.1 hg0, Complex.ofReal_cos, Complex.ofReal_sin]
            ring
        _ = Complex.exp (Complex.I * t) := by rw [← Complex.exp_mul_I t, mul_comm]
    let ψ : ℝ → ℂ := fun t ↦ φ t * Complex.exp (-(Complex.I * t / 2))
    have hψ_cont : Continuous ψ := hφ_cont.mul ((Complex.continuous_exp).comp (by fun_prop))
    have hψ_sq : ∀ t : ℝ, ψ t ^ 2 = 1 := fun t ↦ by
      calc ψ t ^ 2
          = φ t ^ 2 * (Complex.exp (-(Complex.I * t / 2))) ^ 2 := by dsimp [ψ]; ring
        _ = Complex.exp (Complex.I * t) * Complex.exp (2 * (-(Complex.I * t / 2))) := by
            rw [hφ_sq t, ← Complex.exp_nat_mul]; ring_nf
        _ = Complex.exp (Complex.I * t + -(Complex.I * t)) := by rw [← Complex.exp_add]; ring_nf
        _ = 1 := by simp
    have hγ0 : γ 0 = x₀ := by ext i; fin_cases i <;> simp [γ, x₀]
    have hγ2π : γ (2 * Real.pi) = x₀ := by ext i; fin_cases i <;> simp [γ, x₀]
    have hψ0 : (ψ 0).re = 1 := by simp [ψ, φ, hγ0, hj, y₀]
    have hψ2π : (ψ (2 * Real.pi)).re = -1 := by
      have hexp : Complex.exp (-(Complex.I * (2 * Real.pi) / 2)) = -1 := by
        rw [show -(Complex.I * (2 * Real.pi) / 2) = -(Real.pi * Complex.I) by ring,
          Complex.exp_neg_pi_mul_I]
      simp [ψ, φ, hγ2π, hj, y₀, hexp]
    have hmem : (0 : ℝ) ∈ Set.Icc (ψ (2 * Real.pi)).re (ψ 0).re := by
      rw [hψ2π, hψ0]; norm_num
    obtain ⟨t₀, _, ht₀⟩ := intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
      (Complex.continuous_re.comp hψ_cont).continuousOn hmem
    dsimp only [Function.comp_def] at ht₀
    rcases sq_eq_one_iff.1 (hψ_sq t₀) with h1 | h1
    · rw [h1, Complex.one_re] at ht₀; norm_num at ht₀
    · rw [h1, Complex.neg_re, Complex.one_re] at ht₀; norm_num at ht₀

private lemma length_sq_zero_x1 :
    complexIntersectionMult ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] (0 : Fin 2 → ℂ) = 2 := by
  let Rloc := Localization.AtPrime (maximalIdealAt (0 : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I := Ideal.span (Set.range fun i : Fin 2 ↦ φ (![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1] i))
  let M := IsLocalRing.maximalIdeal Rloc
  have hM_span : M = Ideal.span (Set.range fun j : Fin 2 ↦ φ (MvPolynomial.X j)) := by
    simpa [Rloc, φ, M] using maximalIdeal_localization_eq_span_sub_C (0 : Fin 2 → ℂ)
  have hM_pair (r : Rloc) (hr : r ∈ M) :
      ∃ a b : Rloc, r = a * φ (MvPolynomial.X 0) + b * φ (MvPolynomial.X 1) := by
    rw [hM_span] at hr
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Rloc).1 hr
    exact ⟨c 0, c 1, Fin.sum_univ_two _⟩
  have hIM : I ≤ M := span_le_maximalIdeal_of_eval_zero 0 _ fun i ↦ by fin_cases i <;> simp
  have hX0_mem_M : φ (MvPolynomial.X 0) ∈ M := by
    rw [hM_span]; exact Ideal.subset_span (Set.mem_range_self 0)
  have hX1_mem_I : φ (MvPolynomial.X 1) ∈ I := Ideal.subset_span (Set.mem_range_self 1)
  have hX0_sq_mem_I : φ (MvPolynomial.X 0 ^ 2) ∈ I := Ideal.subset_span (Set.mem_range_self 0)
  have hX0_nmem_I : φ (MvPolynomial.X 0) ∉ I := by
    intro hmem
    obtain ⟨c, hsum⟩ := (Submodule.mem_span_range_iff_exists_fun Rloc).1 hmem
    rw [Fin.sum_univ_two] at hsum
    obtain ⟨⟨p₀, s₀⟩, hs₀⟩ := IsLocalization.surj (maximalIdealAt (0 : Fin 2 → ℂ)).primeCompl (c 0)
    obtain ⟨⟨p₁, s₁⟩, hs₁⟩ := IsLocalization.surj (maximalIdealAt (0 : Fin 2 → ℂ)).primeCompl (c 1)
    have hmul := congrArg (· * (φ s₀.1 * φ s₁.1)) hsum
    have h_eq : φ (p₀ * s₁.1 * MvPolynomial.X 0 ^ 2 + p₁ * s₀.1 * MvPolynomial.X 1) =
        φ (s₀.1 * s₁.1 * MvPolynomial.X 0) := by
      have hr₀' : c 0 * φ s₀.1 = φ p₀ := hs₀
      have hr₁' : c 1 * φ s₁.1 = φ p₁ := hs₁
      rw [map_add, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
      calc φ p₀ * φ s₁.1 * φ (MvPolynomial.X 0 ^ 2) + φ p₁ * φ s₀.1 * φ (MvPolynomial.X 1)
          = (c 0 * φ s₀.1) * φ s₁.1 * φ (MvPolynomial.X 0 ^ 2) +
            (c 1 * φ s₁.1) * φ s₀.1 * φ (MvPolynomial.X 1) := by rw [hr₀', hr₁']
        _ = (c 0 • φ (MvPolynomial.X 0 ^ 2) + c 1 • φ (MvPolynomial.X 1)) *
            (φ s₀.1 * φ s₁.1) := by simp only [smul_eq_mul]; ring
        _ = φ (MvPolynomial.X 0) * (φ s₀.1 * φ s₁.1) := hmul
        _ = φ s₀.1 * φ s₁.1 * φ (MvPolynomial.X 0) := by ring
    obtain ⟨t, ht⟩ :=
      (IsLocalization.eq_iff_exists (maximalIdealAt (0 : Fin 2 → ℂ)).primeCompl Rloc).1 h_eq
    have hpder := congrArg (fun q : MvPolynomial (Fin 2) ℂ ↦
      MvPolynomial.eval 0 (MvPolynomial.pderiv 0 q)) ht
    have hpow0 : MvPolynomial.eval (0 : Fin 2 → ℂ) (MvPolynomial.pderiv 0 (MvPolynomial.X 0 ^ 2)) =
        0 := by
      rw [show (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ^ 2 =
        MvPolynomial.X 0 * MvPolynomial.X 0 by ring, MvPolynomial.pderiv_mul]
      simp
    simp only [map_mul, map_add, map_zero, map_one, MvPolynomial.pderiv_mul,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),
      map_pow, MvPolynomial.eval_X, Pi.zero_apply, hpow0] at hpder
    have hprod : MvPolynomial.eval 0 t.1 * MvPolynomial.eval 0 s₀.1 * MvPolynomial.eval 0 s₁.1 =
        0 := by linear_combination -hpder
    have ht_ne : MvPolynomial.eval 0 t.1 ≠ 0 := mt mem_maximalIdealAt_iff.2 t.2
    have hs₀_ne : MvPolynomial.eval 0 s₀.1 ≠ 0 := mt mem_maximalIdealAt_iff.2 s₀.2
    have hs₁_ne : MvPolynomial.eval 0 s₁.1 ≠ 0 := mt mem_maximalIdealAt_iff.2 s₁.2
    exact absurd hprod (mul_ne_zero (mul_ne_zero ht_ne hs₀_ne) hs₁_ne)
  let g_lin : (Rloc ⧸ I) →ₗ[Rloc] (Rloc ⧸ M) :=
    { toFun := Ideal.Quotient.factor hIM, map_add' := map_add _,
      map_smul' := fun r q ↦ by obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q; rfl }
  let f₀ : Rloc →ₗ[Rloc] (Rloc ⧸ I) :=
    { toFun := fun r ↦ Ideal.Quotient.mk I (r * φ (MvPolynomial.X 0)),
      map_add' := fun a b ↦ by rw [add_mul, map_add],
      map_smul' := fun r a ↦ by
        change Ideal.Quotient.mk I ((r * a) * φ (MvPolynomial.X 0)) =
          Ideal.Quotient.mk I r * Ideal.Quotient.mk I (a * φ (MvPolynomial.X 0))
        rw [← map_mul, mul_assoc] }
  have hker_f₀ : LinearMap.ker f₀ = M := by
    apply le_antisymm
    · intro r hr
      by_contra hrM
      obtain ⟨u, hu⟩ := (IsLocalRing.notMem_maximalIdeal.1 hrM).exists_left_inv
      rw [LinearMap.mem_ker] at hr
      change Ideal.Quotient.mk I (r * φ (MvPolynomial.X 0)) = 0 at hr
      have hmem := I.mul_mem_left u (Ideal.Quotient.eq_zero_iff_mem.1 hr)
      rw [← mul_assoc, hu, one_mul] at hmem
      exact hX0_nmem_I hmem
    · intro r hr
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk I (r * φ (MvPolynomial.X 0)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      obtain ⟨a, b, rfl⟩ := hM_pair r hr
      rw [add_mul, mul_assoc, mul_assoc, ← map_mul φ (MvPolynomial.X 0), ← sq (MvPolynomial.X 0)]
      exact I.add_mem (I.mul_mem_left a hX0_sq_mem_I)
        (by
          rw [show b * (φ (MvPolynomial.X 1) * φ (MvPolynomial.X 0)) =
              (b * φ (MvPolynomial.X 0)) * φ (MvPolynomial.X 1) by ring]
          exact I.mul_mem_left _ hX1_mem_I)
  let f_lin : (Rloc ⧸ M) →ₗ[Rloc] (Rloc ⧸ I) := M.liftQ f₀ hker_f₀.ge
  have hf_inj : Function.Injective f_lin :=
    LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot M f₀ hker_f₀.ge hker_f₀.le)
  have hexact : Function.Exact f_lin g_lin := fun q ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
    simp only [g_lin, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem]
    refine ⟨fun hrM ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · obtain ⟨a, b, rfl⟩ := hM_pair r hrM
      refine ⟨Ideal.Quotient.mk M a, ?_⟩
      change f_lin (Submodule.Quotient.mk a) = _
      rw [Submodule.liftQ_apply]
      change Ideal.Quotient.mk I (a * φ (MvPolynomial.X 0)) = _
      symm
      rw [Ideal.Quotient.eq, add_comm (a * φ (MvPolynomial.X 0)), add_sub_cancel_right]
      exact I.mul_mem_left b hX1_mem_I
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      change f_lin (Submodule.Quotient.mk a) = Ideal.Quotient.mk I r at hb
      rw [Submodule.liftQ_apply] at hb
      have hsubM : r - a * φ (MvPolynomial.X 0) ∈ M := hIM (Ideal.Quotient.eq.1 hb.symm)
      simpa using M.add_mem hsubM (M.mul_mem_left a hX0_mem_M)
  have hlen1 : Module.length Rloc (Rloc ⧸ M) = 1 := by
    have : IsSimpleModule Rloc (Rloc ⧸ M) :=
      isSimpleModule_iff_isCoatom.2 (IsLocalRing.maximalIdeal.isMaximal Rloc).out
    exact Module.length_eq_one Rloc (Rloc ⧸ M)
  rw [complexIntersectionMult_def]
  change Module.length Rloc (Rloc ⧸ I) = 2
  rw [Module.length_eq_add_of_exact f_lin g_lin hf_inj
    (Ideal.Quotient.factor_surjective hIM) hexact, hlen1]
  rfl

/-- **Sharpness of discriminant order-invariance (standard Lean axioms)**: on `S = Set.univ :
Set (Fin 1 → ℝ)`, the system `f = y_0^2 - x_0`, `g = y_1` with generalized discriminant
`D = 4 x_0` satisfies every hypothesis of `AlgebraicGeometry.mcCallumBrown_variety_delineability`
except order-invariance of `D` (since `D.orderAt 0 = 1 ≠ 0 = D.orderAt 1`), and is not
analytic variety delineable over `S`. -/
theorem exists_not_isAnalyticVarietyDelineable_of_varying_discr :
    ∃ (f g : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) (D : MvPolynomial (Fin 1) ℝ)
      (S : Set (Fin 1 → ℝ)),
      0 < fiberTotalDegree f ∧
      0 < fiberTotalDegree g ∧
      IsRelPrime f g ∧
      IsGeneralizedDiscriminant ![f, g] D ∧
      D ≠ 0 ∧
      TauCeti.IsAnalyticSubmanifold 1 S ∧
      SimplyConnectedSpace S ∧
      HasConstantTotalComplexMultiplicity ![f, g] S 2 ∧
      (∀ x ∈ S, ∀ y : Fin 2 → ℝ,
        MvPolynomial.eval (Sum.elim x y) f = 0 →
        MvPolynomial.eval (Sum.elim x y) g = 0 →
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) f) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) f) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 0) g) ≠ 0 ∨
        MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr 1) g) ≠ 0) ∧
      ¬ (∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y) ∧
      ¬ IsAnalyticVarietyDelineable 1 ![f, g] S := by
  let f : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ :=
    MvPolynomial.X (Sum.inr 0) ^ 2 - MvPolynomial.X (Sum.inl 0)
  let g : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 1)
  let D : MvPolynomial (Fin 1) ℝ := 4 * MvPolynomial.X 0
  let S : Set (Fin 1 → ℝ) := Set.univ
  refine ⟨f, g, D, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fiberTotalDegree_pos_of_coeff_ne_zero (m := Finsupp.single 0 2) (by simp) ?_
    have heq : MvPolynomial.sumAlgEquiv ℝ (Fin 2) (Fin 1) (MvPolynomial.rename Sum.swap f) =
        MvPolynomial.X 0 ^ 2 - MvPolynomial.C (MvPolynomial.X 0) := by simp [f]
    rw [heq, ← MvPolynomial.coeffAddMonoidHom_apply, map_sub, MvPolynomial.coeffAddMonoidHom_apply,
      MvPolynomial.coeffAddMonoidHom_apply, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_C, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finsupp.single_ne_zero.2 (by decide))),
      sub_zero]
    exact one_ne_zero
  · rw [show g = MvPolynomial.X (Sum.inr 1) - (MvPolynomial.rename Sum.inl 0 :
        MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) by simp [g],
      fiberTotalDegree_X_inr_sub_rename_inl]
    exact Nat.one_pos
  · rw [isRelPrime_comm]
    have hf_ne : f ≠ 0 := fun hf0 ↦ by
      have hev := congrArg (MvPolynomial.eval (Sum.elim ![1] ![0, 0])) hf0
      simp [f] at hev
    refine isRelPrime_of_degreeOf_eq_zero (Sum.inr 1) hf_ne ?_
      (by simp [g, evalVarAsPoly_X]) (by simp [g, evalVarAsPoly_X])
    have h0 : (MvPolynomial.X (Sum.inr 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inr 1) = 0 := MvPolynomial.degreeOf_X_of_ne (by decide)
    have hsq : (MvPolynomial.X (Sum.inr 0) ^ 2 : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inr 1) = 0 := by
      rw [sq]; exact Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega))
    have hneg : (-MvPolynomial.X (Sum.inl 0) : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ).degreeOf
        (Sum.inr 1) = 0 := by
      rw [MvPolynomial.degreeOf_neg]; exact MvPolynomial.degreeOf_X_of_ne (by decide)
    dsimp only [f]; rw [sub_eq_add_neg]
    exact Nat.eq_zero_of_le_zero
      ((MvPolynomial.degreeOf_add_le _ _ _).trans (max_le hsq.le hneg.le))
  · rw [isGeneralizedDiscriminant_iff]
    let y : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ := MvPolynomial.X (Sum.inr 0)
    let J := fiberJacobianDet ![f, g]
    have hJ : J = 2 * y := by
      rw [show J = fiberJacobianDet ![f, g] from rfl, fiberJacobianDet_two]
      have hfy : MvPolynomial.pderiv (Sum.inr 0) f = 2 * y := by
        simp [f, y,
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 1 ⊕ Fin 2) ≠ Sum.inr 0)]
      have hfz : MvPolynomial.pderiv (Sum.inr 1) f = 0 := by
        simp [f, MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 0 : Fin 1 ⊕ Fin 2) ≠ Sum.inr 1),
          MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inl 0 : Fin 1 ⊕ Fin 2) ≠ Sum.inr 1)]
      have hgy : MvPolynomial.pderiv (Sum.inr 0) g = 0 := by
        simp [g, MvPolynomial.pderiv_X_of_ne (by decide : (Sum.inr 1 : Fin 1 ⊕ Fin 2) ≠ Sum.inr 0)]
      have hgz : MvPolynomial.pderiv (Sum.inr 1) g = 1 := by simp [g]
      rw [hfy, hfz, hgy, hgz]; ring
    have hid : (MvPolynomial.rename Sum.inl D : MvPolynomial (Fin 1 ⊕ Fin 2) ℝ) =
        (-4) * f + J * J := by rw [hJ]; simp [D, f, y, map_ofNat]; ring
    rw [hid]
    let I := Ideal.span (Set.range ![f, g] ∪ {fiberJacobianDet ![f, g]})
    exact I.add_mem
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_union_left _ (Set.mem_range_self 0))))
      (I.mul_mem_left _ (Ideal.subset_span (Set.mem_union_right _ (Set.mem_singleton _))))
  · intro h0; have hev := congrArg (MvPolynomial.eval ![1]) h0; simp [D] at hev
  · exact isOpen_univ.isAnalyticSubmanifold Set.univ_nonempty
  · exact (convex_univ.isSimplyConnected Set.univ_nonempty).simplyConnectedSpace
  · rw [hasConstantTotalComplexMultiplicity_iff]
    intro x _
    have hspec (i : Fin 2) :
        specializeBase (algebraMap ℝ ℂ) (fun j ↦ (x j : ℂ)) (![f, g] i) =
          ![MvPolynomial.X 0 ^ 2 - MvPolynomial.C (x 0 : ℂ), MvPolynomial.X 1] i := by
      fin_cases i
      · dsimp [f]; rw [specializeBase_def, map_sub, map_pow, ← specializeBase_def,
          ← specializeBase_def, specializeBase_X_inr, specializeBase_X_inl]
      · dsimp [g]; rw [specializeBase_X_inr]
    by_cases hx0 : x 0 = 0
    · refine ⟨{0}, ?_, ?_⟩
      · ext w
        simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        simp_rw [hspec, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_pow,
          MvPolynomial.eval_X, MvPolynomial.eval_C, hx0, Complex.ofReal_zero, sub_zero]
        exact ⟨fun hw ↦ hw ▸ by simp, fun ⟨hw0, hw1⟩ ↦ funext fun i ↦ by
          fin_cases i <;> [exact sq_eq_zero_iff.1 hw0; exact hw1]⟩
      · rw [Finset.sum_singleton]
        simp_rw [hspec, hx0, Complex.ofReal_zero, map_zero, sub_zero]
        exact length_sq_zero_x1
    · obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (x 0 : ℂ) two_pos
      have hα_ne : α ≠ 0 := fun h0 ↦ hx0 (Complex.ofReal_eq_zero.1 (by rw [← hα, h0]; norm_num))
      have hα_neg : α ≠ -α := fun h ↦ hα_ne (by linear_combination h / 2)
      let w₁ : Fin 2 → ℂ := ![α, 0]; let w₂ : Fin 2 → ℂ := ![-α, 0]
      have hw12 : w₁ ≠ w₂ := fun h ↦ hα_neg (congrFun h 0)
      have hmult_simple (s : ℂ) (hs : s ^ 2 = (x 0 : ℂ)) (hs_ne : s ≠ 0) :
          complexIntersectionMult
            ![MvPolynomial.X 0 ^ 2 - MvPolynomial.C (x 0 : ℂ), MvPolynomial.X 1] ![s, 0] = 1 := by
        let w : Fin 2 → ℂ := ![s, 0]
        let φ := algebraMap (MvPolynomial (Fin 2) ℂ) (Localization.AtPrime (maximalIdealAt w))
        let I := Ideal.span (Set.range fun i : Fin 2 ↦
          φ (![MvPolynomial.X 0 ^ 2 - MvPolynomial.C (x 0 : ℂ), MvPolynomial.X 1] i))
        refine complexIntersectionMult_eq_one_of_maximalIdeal _ w (le_antisymm ?_ ?_)
        · exact span_le_maximalIdeal_of_eval_zero w _ fun i ↦ by fin_cases i <;> simp [w, hs]
        · have hfac : (MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C (x 0 : ℂ) :
              MvPolynomial (Fin 2) ℂ) =
              (MvPolynomial.X 0 - MvPolynomial.C s) * (MvPolynomial.X 0 + MvPolynomial.C s) := by
            rw [← hs, map_pow]; ring
          have hX0_mem : φ (MvPolynomial.X 0 - MvPolynomial.C (w 0)) ∈ I := by
            have h0 : φ (MvPolynomial.X (0 : Fin 2) ^ 2 - MvPolynomial.C (x 0 : ℂ)) ∈ I :=
              Ideal.subset_span (Set.mem_range_self 0)
            rw [hfac] at h0
            exact mem_ideal_of_mul_unit w h0 (by simp [w, ← two_mul, hs_ne])
          have hX1_mem : φ (MvPolynomial.X 1 - MvPolynomial.C (w 1)) ∈ I := by
            simpa [w] using (Ideal.subset_span (Set.mem_range_self 1) : φ (MvPolynomial.X 1) ∈ I)
          exact maximalIdeal_le_of_sub_C_mem fun j ↦ by fin_cases j <;> assumption
      refine ⟨{w₁, w₂}, ?_, ?_⟩
      · ext w
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_ofPred_eq]
        simp_rw [hspec, Fin.forall_fin_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sub, map_pow,
          MvPolynomial.eval_X, MvPolynomial.eval_C]
        constructor
        · rintro (rfl | rfl) <;> simp [w₁, w₂, hα]
        · rintro ⟨hw0, hw1⟩
          rw [← hα, sub_eq_zero, sq_eq_sq_iff_eq_or_eq_neg] at hw0
          rcases hw0 with hw0 | hw0
          · left; ext j; fin_cases j <;> simp [w₁, hw0, hw1]
          · right; ext j; fin_cases j <;> simp [w₂, hw0, hw1]
      · rw [Finset.sum_insert (Finset.notMem_singleton.2 hw12), Finset.sum_singleton]
        simp_rw [hspec]
        rw [hmult_simple α hα hα_ne,
          hmult_simple (-α) (by rw [neg_sq, hα]) (neg_ne_zero.2 hα_ne)]
        rfl
  · intro x _ y _ _; right; right; right; simp [g]
  · intro hord
    have h01 := hord 0 (Set.mem_univ _) (fun _ ↦ 1) (Set.mem_univ _)
    have hD0 : D.orderAt (0 : Fin 1 → ℝ) = 1 := by
      rw [show D = MvPolynomial.C 4 * MvPolynomial.X 0 by
          simp [D, (map_ofNat MvPolynomial.C 4).symm],
        MvPolynomial.orderAt_mul, MvPolynomial.orderAt_C_of_ne_zero (by norm_num), zero_add,
        MvPolynomial.orderAt_eq_one_of_eval_pderiv_ne_zero (i := 0) (by simp) (by simp)]
    have hD1 : D.orderAt (fun _ : Fin 1 ↦ (1 : ℝ)) = 0 :=
      MvPolynomial.orderAt_eq_zero_iff.2 (by simp [D])
    rw [hD0, hD1] at h01
    exact absurd h01 (by decide)
  · intro hdel
    rw [isAnalyticVarietyDelineable_iff] at hdel
    obtain ⟨k, θ, _, _, _, hcov, _, _⟩ := hdel
    have hk0 : k = 0 := by
      by_contra hk_ne
      obtain ⟨j⟩ : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk_ne⟩⟩
      let x_neg : Fin 1 → ℝ := fun _ ↦ -1
      have hzero := (hcov x_neg (Set.mem_univ _) (θ j x_neg)).2 ⟨j, rfl⟩
      have hf0 : θ j x_neg 0 ^ 2 - (-1 : ℝ) = 0 := by simpa [f, x_neg] using hzero 0
      nlinarith [sq_nonneg (θ j x_neg 0)]
    subst hk0
    let x_pos : Fin 1 → ℝ := fun _ ↦ 1
    let y_pos : Fin 2 → ℝ := ![1, 0]
    have hzero : ∀ l : Fin 2, MvPolynomial.eval (Sum.elim x_pos y_pos) (![f, g] l) = 0 := fun l ↦ by
      fin_cases l <;> simp [f, g, x_pos, y_pos]
    obtain ⟨j, _⟩ := (hcov x_pos (Set.mem_univ _) y_pos).1 hzero
    exact Fin.elim0 j

end SharpnessCounterexamples

/-! ### 5. Two-Variable Specialization of `EquationalVarietyDelineabilityConjecture` -/

section Corollary

/-- **Two-equation case of `AlgebraicGeometry.EquationalVarietyDelineabilityConjecture`**:
for `t = 2`, every system satisfying the hypotheses of
`AlgebraicGeometry.EquationalVarietyDelineabilityConjecture` is analytic variety delineable
by `AlgebraicGeometry.mcCallumBrown_variety_delineability`. -/
theorem equationalVarietyDelineabilityConjecture_fin_two
    (d dim : ℕ) (F : Fin 2 → MvPolynomial (Fin d ⊕ Fin 2) ℝ)
    (D : MvPolynomial (Fin d) ℝ) (S : Set (Fin d → ℝ)) (N : ℕ)
    (hdeg : ∀ i, 0 < fiberTotalDegree (F i))
    (hcop : ∀ i j, i ≠ j → IsRelPrime (F i) (F j))
    (hD : IsGeneralizedDiscriminant F D) (hD_ne : D ≠ 0)
    (hS : TauCeti.IsAnalyticSubmanifold dim S) (hS_sc : SimplyConnectedSpace S)
    (hN : HasConstantTotalComplexMultiplicity F S N)
    (hD_ord : ∀ x ∈ S, ∀ y ∈ S, D.orderAt x = D.orderAt y)
    (hreg : ∀ x ∈ S, ∀ y : Fin 2 → ℝ,
      (∀ i, MvPolynomial.eval (Sum.elim x y) (F i) = 0) →
      ∃ i j, MvPolynomial.eval (Sum.elim x y) (MvPolynomial.pderiv (Sum.inr j) (F i)) ≠ 0) :
    IsAnalyticVarietyDelineable dim F S := by
  have hF : F = ![F 0, F 1] := by
    ext i; fin_cases i <;> rfl
  rw [hF]
  refine mcCallumBrown_variety_delineability (hdeg 0) (hdeg 1) (hcop 0 1 (by decide))
    (hF ▸ hD) hD_ne hS hS_sc (hF ▸ hN) hD_ord fun x hx y hy0 hy1 ↦ ?_
  obtain ⟨i, j, hij⟩ := hreg x hx y (fun l ↦ by fin_cases l <;> assumption)
  fin_cases i <;> fin_cases j
  · exact Or.inl hij
  · exact Or.inr (Or.inl hij)
  · exact Or.inr (Or.inr (Or.inl hij))
  · exact Or.inr (Or.inr (Or.inr hij))

end Corollary

end AlgebraicGeometry
