module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Calum Robson, "Self-Dual Maxwell Fields
   from Clifford Analysis", arXiv:2308.01736, https://arxiv.org/abs/2308.01736, DOI:
   https://doi.org/10.1007/s00006-024-01368-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2308_01736.CliffordAnalysis

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Even-Sector CCR System and Hestenes Spinors in `Cℓ(3, 1)`

Formalization of Section 3.2 (`The Even Sector`) of C. J. Robson, *Self-Dual Maxwell Fields
from Clifford Analysis* (`arXiv:2308.01736`, *Adv. Appl. Clifford Algebras* (2025) 35:7):

1. **Even-sector Clifford–Cauchy–Riemann (CCR) system in `Cℓ(3, 1)`**: decomposition of
   `IsCliffordCauchyRiemann` on an even multivector field `f₀ + f₂ + B I` into the scalar-bivector
   equation `∂ f₀ = -∂ · f₂` and the bivector-pseudoscalar equation
   `∂ ∧ f₂ = -∂ · (B I)`.
2. **Banach-algebra exponential calculus and Hestenes spinor polar decomposition**: Fréchet
   derivative of `NormedSpace.exp ∘ f` along pointwise-commuting directions
   (`hasFDerivAt_exp_of_commute`), closed-form Euler formula `exp(t • J) = cos t • 1 + sin t • J`
   when `J² = -1` (`exp_smul_of_sq_eq_neg_one`), the Hestenes polar-decomposed spinor
   `ϕ = √ρ exp(I B) exp(θ / 2)` (`hestenesSpinorField`), even-subalgebra membership, explicit
   multiplicative inverse, exact vector derivative `vecDeriv_hestenesSpinorField`, equivalence
   between the massless Dirac equation `∂ ϕ = 0` and the even CCR
   system (`isMonogenic_hestenesSpinorField_iff`, `isMonogenic_hestenesSpinorField_iff_ccr`), and
   the exponential-amplitude parametrization `ρ = exp(a)`
   (`isMonogenic_hestenesSpinorField_exp_amp_iff`).

## Main declarations

- `isCliffordCauchyRiemann_even_three_one_iff`
- `hasFDerivAt_exp_of_commute`, `exp_smul_of_sq_eq_neg_one`
- `hestenesSpinorField`, `hestenesSpinorField_mem_evenOdd_zero`,
  `hestenesSpinorField_mul_inv`, `vecDeriv_hestenesSpinorField`,
  `isMonogenic_hestenesSpinorField_iff`, `isMonogenic_hestenesSpinorField_iff_ccr`,
  `isMonogenic_hestenesSpinorField_exp_amp_iff`

## Source correspondence

- `CliffordMaxwell.tex`, Section 3.2 (lines 398–426):
  `isCliffordCauchyRiemann_even_three_one_iff`, `hestenesSpinorField`,
  `hestenesSpinorField_mem_evenOdd_zero`, `hestenesSpinorField_mul_inv`,
  `vecDeriv_hestenesSpinorField`, `isMonogenic_hestenesSpinorField_iff`,
  `isMonogenic_hestenesSpinorField_iff_ccr`, `isMonogenic_hestenesSpinorField_exp_amp_iff`.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_01736

open CliffordAlgebra TauCeti

/-! ### 1. Even-Sector CCR System in `Cℓ(3, 1)` -/

section EvenSectorCCR

/-- In `Cℓ(3, 1)`, the canonical pseudoscalar `I = e₀ e₁ e₂ e₃` lies in grade `4`. -/
theorem realPseudoscalar_three_one_mem_gradeSubmodule_four :
    realPseudoscalar 3 1 ∈ gradeSubmodule (realCliffordForm 3 1) 4 := by
  have hcard : (Finset.univ : Finset (Fin (3 + 1))).card = 4 := by decide
  simpa only [realPseudoscalar_def, hcard] using
    basis_mem_gradeSubmodule (Q := realCliffordForm 3 1)
      (b := Pi.basisFun ℝ (Fin (3 + 1))) Finset.univ

/-- In `Cℓ(3, 1)`, the pseudoscalar satisfies `I² = -1`. -/
private theorem realPseudoscalar_three_one_sq :
    realPseudoscalar 3 1 * realPseudoscalar 3 1 = -1 := by
  have hexp : ((3 + 1).choose 2 + 1) = 7 := by decide
  rw [realPseudoscalar_sq, hexp]
  norm_num

/-- In `Cℓ(3, 1)`, the inverse pseudoscalar satisfies `I⁻¹ = -I`. -/
private theorem realPseudoscalarInv_three_one :
    realPseudoscalarInv 3 1 = -realPseudoscalar 3 1 := by
  have hexp : ((3 + 1).choose 2 + 1) = 7 := by decide
  rw [realPseudoscalarInv_eq_smul, hexp]
  norm_num

private lemma stdVec_mul_realPseudoscalar_three_one (i : Fin (3 + 1)) :
    stdVec 3 1 i * realPseudoscalar 3 1 = -(realPseudoscalar 3 1 * stdVec 3 1 i) := by
  have h := basis_mul_ι_of_mem (isOrthoᵢ_associated_realCliffordForm 3 1) (Finset.mem_univ i)
  have hcard : (Finset.univ : Finset (Fin (3 + 1))).card - 1 = 3 := by decide
  rw [← realPseudoscalar_def, Pi.basisFun_apply, ← stdVec_def, hcard] at h
  norm_num at h
  exact neg_inj.mp (by simpa using h.symm)

private lemma realPseudoscalar_three_one_mul_prod_map_stdVec (l : List (Fin (3 + 1))) :
    realPseudoscalar 3 1 * (l.map (stdVec 3 1)).prod =
      (-1 : ℝ) ^ l.length • ((l.map (stdVec 3 1)).prod * realPseudoscalar 3 1) := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    have ha : realPseudoscalar 3 1 * stdVec 3 1 a = -(stdVec 3 1 a * realPseudoscalar 3 1) := by
      rw [stdVec_mul_realPseudoscalar_three_one, neg_neg]
    calc realPseudoscalar 3 1 * (stdVec 3 1 a * (tl.map (stdVec 3 1)).prod)
        = (realPseudoscalar 3 1 * stdVec 3 1 a) * (tl.map (stdVec 3 1)).prod := by rw [mul_assoc]
      _ = -(stdVec 3 1 a * (realPseudoscalar 3 1 * (tl.map (stdVec 3 1)).prod)) := by
          rw [ha, neg_mul, mul_assoc]
      _ = -(stdVec 3 1 a *
            ((-1 : ℝ) ^ tl.length • ((tl.map (stdVec 3 1)).prod * realPseudoscalar 3 1))) := by
          rw [ih]
      _ = ((-1 : ℝ) ^ tl.length * -1) •
            (stdVec 3 1 a * (tl.map (stdVec 3 1)).prod * realPseudoscalar 3 1) := by
          rw [mul_smul_comm, ← neg_one_smul ℝ, smul_smul, mul_comm (-1 : ℝ), mul_assoc]

/-- In `Cℓ(3, 1)`, the pseudoscalar `I` commutes with every element of the even subalgebra
`evenOdd (realCliffordForm 3 1) 0`. -/
theorem commute_realPseudoscalar_three_one_of_mem_evenOdd_zero
    {X : CliffordAlgebra (realCliffordForm 3 1)}
    (hX : X ∈ evenOdd (realCliffordForm 3 1) 0) :
    Commute (realPseudoscalar 3 1) X := by
  let b := basis (realCliffordForm 3 1) (Pi.basisFun ℝ (Fin (3 + 1)))
  rw [Commute, SemiconjBy, ← b.sum_repr X, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rcases Nat.even_or_odd s.card with hs | hs
  · rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    have hsort : b s = ((s.sort (· ≤ ·)).map (stdVec 3 1)).prod := by
      dsimp only [b]
      rw [basis_eq_prod_map_sort (isOrthoᵢ_associated_realCliffordForm 3 1), List.map_map]
      refine congrArg List.prod (List.map_congr_left fun i _ ↦ ?_)
      simp [Pi.basisFun_apply, stdVec_def]
    have hlen : (s.sort (· ≤ ·)).length = s.card := Finset.length_sort _
    rw [hsort, realPseudoscalar_three_one_mul_prod_map_stdVec, hlen, hs.neg_one_pow, one_smul]
  · have hg := gradeProj_eq_zero_of_mem_evenOdd_zero hs hX
    have hrepr := congrArg (fun Y ↦ b.repr Y s) hg
    have hgs : b.repr (gradeProj (realCliffordForm 3 1) s.card X) s = b.repr X s := by
      let ev : CliffordAlgebra (realCliffordForm 3 1) →ₗ[ℝ] ℝ :=
        (Finsupp.lapply s).comp b.repr.toLinearMap
      change ev (gradeProj (realCliffordForm 3 1) s.card X) = ev X
      conv_lhs => rw [← b.sum_repr X]
      rw [map_sum, map_sum, Finset.sum_eq_single s]
      · dsimp only [ev, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
        rw [map_smul, gradeProj_basis, LinearEquiv.map_smul, ite_eq_left rfl, Finsupp.smul_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
      · intro t _ hts
        dsimp only [ev, LinearMap.comp_apply, Finsupp.lapply_apply, LinearEquiv.coe_coe]
        rw [map_smul, gradeProj_basis, LinearEquiv.map_smul]
        split_ifs with hcard
        · rw [Finsupp.smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hts), smul_zero]
        · simp
      · intro hnot
        exact absurd (Finset.mem_univ s) hnot
    rw [hgs, map_zero, Finsupp.coe_zero, Pi.zero_apply] at hrepr
    rw [hrepr, zero_smul, mul_zero, zero_mul]

/-- Scalar grade-0 projection of `f₀(x) + f₂(x) + B(x) • I`. -/
theorem gradeProj_evenField_zero
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 0
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) =
      algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) := by
  rw [map_add, map_add, gradeProj_zero_algebraMap,
    gradeProj_eq_zero_of_mem (by decide) (hf₂_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four),
    add_zero, add_zero]

/-- Vector grade-1 projection of `f₀(x) + f₂(x) + B(x) • I`. -/
theorem gradeProj_evenField_one
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 1
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) = 0 := by
  rw [map_add, map_add, gradeProj_succ_algebraMap,
    gradeProj_eq_zero_of_mem (by decide) (hf₂_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four),
    add_zero, add_zero]

/-- Bivector grade-2 projection of `f₀(x) + f₂(x) + B(x) • I`. -/
theorem gradeProj_evenField_two
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 2
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) = f₂ x := by
  rw [map_add, map_add, gradeProj_succ_algebraMap,
    gradeProj_eq_self_of_mem (hf₂_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four),
    zero_add, add_zero]

/-- Trivector grade-3 projection of `f₀(x) + f₂(x) + B(x) • I`. -/
theorem gradeProj_evenField_three
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 3
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) = 0 := by
  rw [map_add, map_add, gradeProj_succ_algebraMap,
    gradeProj_eq_zero_of_mem (by decide) (hf₂_grade x),
    gradeProj_eq_zero_of_mem (by decide)
      (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four),
    add_zero, add_zero]

/-- Pseudoscalar grade-4 projection of `f₀(x) + f₂(x) + B(x) • I`. -/
theorem gradeProj_evenField_four
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    gradeProj (realCliffordForm 3 1) 4
        (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) =
      B x • realPseudoscalar 3 1 := by
  rw [map_add, map_add, gradeProj_succ_algebraMap,
    gradeProj_eq_zero_of_mem (by decide) (hf₂_grade x),
    gradeProj_eq_self_of_mem
      (Submodule.smul_mem _ _ realPseudoscalar_three_one_mem_gradeSubmodule_four),
    add_zero, zero_add]

/-- **Even-Sector CCR Equivalence in `Cℓ(3, 1)`**: for differentiable scalar fields `f₀, B` and a
differentiable bivector field `f₂`, the even multivector field `f₀ + f₂ + B • I` satisfies the
Clifford–Cauchy–Riemann equations if and only if:
1. `∂ f₀ = -∂ · f₂`, and
2. `∂ ∧ f₂ = -∂ · (B • I)`. -/
theorem isCliffordCauchyRiemann_even_three_one_iff
    {f₀ B : (Fin 4 → ℝ) → ℝ}
    {f₂ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hf₀ : Differentiable ℝ f₀) (hf₂ : Differentiable ℝ f₂) (hB : Differentiable ℝ B)
    (hf₂_grade : ∀ x, f₂ x ∈ gradeSubmodule (realCliffordForm 3 1) 2) :
    IsCliffordCauchyRiemann 3 1
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
          f₂ x + B x • realPseudoscalar 3 1) ↔
      (∀ x, vecDeriv 3 1
          (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y)) x =
        -vecDerivDot 3 1 f₂ x) ∧
      (∀ x, vecDerivWedge 3 1 f₂ x =
        -vecDerivDot 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x) := by
  rw [isCliffordCauchyRiemann_iff]
  have hdiff₀ : Differentiable ℝ
      (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x)) :=
    (Algebra.linearMap ℝ
      (CliffordAlgebra (realCliffordForm 3 1))).toContinuousLinearMap.differentiable.comp hf₀
  have hdiffB : Differentiable ℝ (fun x ↦ B x • realPseudoscalar 3 1) :=
    hB.smul_const (realPseudoscalar 3 1)
  have hdiff : Differentiable ℝ
      (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ x) +
        f₂ x + B x • realPseudoscalar 3 1) :=
    (hdiff₀.add hf₂).add hdiffB
  have hg0 : (fun y ↦ gradeProj (realCliffordForm 3 1) 0
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) +
        f₂ y + B y • realPseudoscalar 3 1)) =
      fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) :=
    funext (gradeProj_evenField_zero hf₂_grade)
  have hg1 : (fun y ↦ gradeProj (realCliffordForm 3 1) 1
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) +
        f₂ y + B y • realPseudoscalar 3 1)) = fun _ ↦ 0 :=
    funext (gradeProj_evenField_one hf₂_grade)
  have hg2 : (fun y ↦ gradeProj (realCliffordForm 3 1) 2
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) +
        f₂ y + B y • realPseudoscalar 3 1)) = f₂ :=
    funext (gradeProj_evenField_two hf₂_grade)
  have hg3 : (fun y ↦ gradeProj (realCliffordForm 3 1) 3
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) +
        f₂ y + B y • realPseudoscalar 3 1)) = fun _ ↦ 0 :=
    funext (gradeProj_evenField_three hf₂_grade)
  have hg4 : (fun y ↦ gradeProj (realCliffordForm 3 1) 4
      (algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) (f₀ y) +
        f₂ y + B y • realPseudoscalar 3 1)) =
      fun y ↦ B y • realPseudoscalar 3 1 :=
    funext (gradeProj_evenField_four hf₂_grade)
  refine ⟨fun ⟨_, _, hint, _⟩ ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩,
    fun ⟨he1, he3⟩ ↦ ⟨hdiff, fun x ↦ by rw [hg1, vecDerivDot_const],
      fun i hi0 hilt x ↦ ?_, fun x ↦ by rw [hg3, vecDerivWedge_const]⟩⟩
  · have h1 := hint 1 (by decide) (by decide) x
    simp only [Nat.reduceAdd, Nat.sub_self] at h1
    rw [hg2, hg0, ← vecDeriv_algebraMap_eq_vecDerivWedge (hf₀ x)] at h1
    exact neg_inj.mp (by simpa using h1.symm)
  · have h3 := hint 3 (by decide) (by decide) x
    simp only [Nat.reduceAdd, Nat.reduceSub] at h3
    rw [hg4, hg2] at h3
    exact neg_inj.mp (by simpa using h3.symm)
  · have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · simp only [Nat.reduceAdd, Nat.sub_self]
      rw [hg2, hg0, ← vecDeriv_algebraMap_eq_vecDerivWedge (hf₀ x), he1 x, neg_neg]
    · simp only [Nat.reduceAdd, Nat.reduceSub]
      rw [hg3, hg1, vecDerivDot_const, vecDerivWedge_const, neg_zero]
    · simp only [Nat.reduceAdd, Nat.reduceSub]
      rw [hg4, hg2, he3 x, neg_neg]

end EvenSectorCCR

/-! ### 2. Banach-Algebra Exponential Calculus and Hestenes Spinors -/

section HestenesSpinor

private noncomputable instance instNormedAlgebraRatRealCliffordAlgebra (p q : ℕ) :
    NormedAlgebra ℚ (CliffordAlgebra (realCliffordForm p q)) :=
  NormedAlgebra.restrictScalars ℚ ℝ (CliffordAlgebra (realCliffordForm p q))

private lemma involute_eq_self_of_mem_evenOdd_zero {p q : ℕ}
    {X : CliffordAlgebra (realCliffordForm p q)}
    (hX : X ∈ evenOdd (realCliffordForm p q) 0) : involute X = X := by
  have he := evenPart_eq_self_of_mem hX
  rw [evenPart_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
    AlgHom.toLinearMap_apply] at he
  have h2 : (2 : ℝ) • ((⅟(2 : ℝ)) • (X + involute X)) = (2 : ℝ) • X :=
    congrArg ((2 : ℝ) • ·) he
  rw [smul_smul, mul_invOf_self, one_smul, two_smul] at h2
  exact add_left_cancel h2

private lemma mem_evenOdd_zero_of_involute_eq_self {p q : ℕ}
    {X : CliffordAlgebra (realCliffordForm p q)}
    (hX : involute X = X) : X ∈ evenOdd (realCliffordForm p q) 0 := by
  have he : evenPart (realCliffordForm p q) X = X := by
    rw [evenPart_def, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, hX, ← two_smul ℝ X, smul_smul, invOf_mul_self, one_smul]
  rw [← he]
  exact evenPart_mem_evenOdd_zero X

/-- **Fréchet derivative of `NormedSpace.exp ∘ f` at a commuting point**: in
`CliffordAlgebra (realCliffordForm p q)`, if `HasFDerivAt f f' x` and `f x` commutes with `f y`
for all `y`, then `NormedSpace.exp ∘ f` has Fréchet derivative
`(ContinuousLinearMap.mul ℝ _ (NormedSpace.exp (f x))).comp f'` at `x`. -/
theorem hasFDerivAt_exp_of_commute {p q : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → CliffordAlgebra (realCliffordForm p q)}
    {f' : E →L[ℝ] CliffordAlgebra (realCliffordForm p q)} {x : E}
    (hf : HasFDerivAt f f' x) (hcomm : ∀ y, Commute (f x) (f y)) :
    HasFDerivAt (fun y ↦ NormedSpace.exp (f y))
      ((ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))
        (NormedSpace.exp (f x))).comp f') x := by
  have hsub : HasFDerivAt (fun y ↦ f y - f x) f' x := hf.sub_const (f x)
  have hexp0 : HasFDerivAt
      (NormedSpace.exp :
        CliffordAlgebra (realCliffordForm p q) → CliffordAlgebra (realCliffordForm p q))
      (ContinuousLinearMap.id ℝ (CliffordAlgebra (realCliffordForm p q))) (f x - f x) := by
    rw [sub_self]
    exact hasFDerivAt_exp_zero
  have hcomp : HasFDerivAt (fun y ↦ NormedSpace.exp (f y - f x)) f' x := by
    simpa only [Function.comp_def, ContinuousLinearMap.id_comp] using hexp0.comp x hsub
  let L := ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))
    (NormedSpace.exp (f x))
  have hmul : HasFDerivAt (fun y ↦ L (NormedSpace.exp (f y - f x))) (L.comp f') x :=
    L.hasFDerivAt.comp x hcomp
  have hfun : (fun y ↦ L (NormedSpace.exp (f y - f x))) = fun y ↦ NormedSpace.exp (f y) := by
    ext y
    change NormedSpace.exp (f x) * NormedSpace.exp (f y - f x) = NormedSpace.exp (f y)
    have hc : Commute (f x) (f y - f x) := (hcomm y).sub_right (Commute.refl (f x))
    rw [← NormedSpace.exp_add_of_commute hc, add_sub_cancel]
  rwa [hfun] at hmul

/-- **Closed-form Euler formula in `CliffordAlgebra (realCliffordForm p q)`**: whenever
`J * J = -1`, `NormedSpace.exp (t • J) = Real.cos t • 1 + Real.sin t • J` for every `t : ℝ`. -/
theorem exp_smul_of_sq_eq_neg_one {p q : ℕ}
    {J : CliffordAlgebra (realCliffordForm p q)} (hJ : J * J = -1) (t : ℝ) :
    NormedSpace.exp (t • J) = Real.cos t • 1 + Real.sin t • J := by
  let c : ℝ → CliffordAlgebra (realCliffordForm p q) :=
    fun s ↦ Real.cos s • 1 + Real.sin s • J
  let g : ℝ → CliffordAlgebra (realCliffordForm p q) :=
    fun s ↦ NormedSpace.exp (-s • J) * c s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hexp_eq : (fun u : ℝ ↦ NormedSpace.exp (-u • J)) =
        fun u : ℝ ↦ NormedSpace.exp (u • (-J)) := by
      ext u; rw [neg_smul, smul_neg]
    have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (-u • J))
        (NormedSpace.exp (-s • J) * (-J)) s := by
      rw [hexp_eq]
      simpa only [neg_smul, smul_neg] using hasDerivAt_exp_smul_const (-J) s
    have h2 : HasDerivAt c ((-Real.sin s) • 1 + Real.cos s • J) s :=
      ((Real.hasDerivAt_cos s).smul_const (1 : CliffordAlgebra (realCliffordForm p q))).add
        ((Real.hasDerivAt_sin s).smul_const J)
    have hmul := h1.mul h2
    have hJc : J * c s = (-Real.sin s) • 1 + Real.cos s • J := by
      dsimp only [c]
      rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm, hJ, smul_neg, ← neg_smul,
        add_comm (Real.cos s • J)]
    have hzero : NormedSpace.exp (-s • J) * (-J) * c s +
        NormedSpace.exp (-s • J) * ((-Real.sin s) • 1 + Real.cos s • J) = 0 := by
      calc NormedSpace.exp (-s • J) * (-J) * c s +
            NormedSpace.exp (-s • J) * ((-Real.sin s) • 1 + Real.cos s • J)
          = -(NormedSpace.exp (-s • J) * (J * c s)) +
              NormedSpace.exp (-s • J) * ((-Real.sin s) • 1 + Real.cos s • J) := by
            rw [mul_neg, neg_mul, mul_assoc]
        _ = 0 := by rw [hJc, neg_add_cancel]
    rw [hzero] at hmul
    exact hmul
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  have hgt : NormedSpace.exp (-t • J) * c t = 1 := hg_const.trans (by simp [g, c])
  have hinv : NormedSpace.exp (t • J) * NormedSpace.exp (-t • J) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (((Commute.refl J).smul_left t).smul_right (-t)),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  calc NormedSpace.exp (t • J)
      = NormedSpace.exp (t • J) * (NormedSpace.exp (-t • J) * c t) := by rw [hgt, mul_one]
    _ = (NormedSpace.exp (t • J) * NormedSpace.exp (-t • J)) * c t := by rw [mul_assoc]
    _ = Real.cos t • 1 + Real.sin t • J := by rw [hinv, one_mul]

/-- The **Hestenes polar-decomposed spinor field** in `Cℓ(3, 1)`:
`ϕ(x) = √ρ(x) • (exp(B(x) I) * exp((1 / 2) • θ(x)))`. -/
def hestenesSpinorField (ρ B : (Fin 4 → ℝ) → ℝ)
    (θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1))
    (x : Fin 4 → ℝ) : CliffordAlgebra (realCliffordForm 3 1) :=
  Real.sqrt (ρ x) •
    (NormedSpace.exp (B x • realPseudoscalar 3 1) *
      NormedSpace.exp ((1 / 2 : ℝ) • θ x))

/-- Defining formula for `hestenesSpinorField`. -/
theorem hestenesSpinorField_def (ρ B : (Fin 4 → ℝ) → ℝ)
    (θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1))
    (x : Fin 4 → ℝ) :
    hestenesSpinorField ρ B θ x =
      Real.sqrt (ρ x) •
        (NormedSpace.exp (B x • realPseudoscalar 3 1) *
          NormedSpace.exp ((1 / 2 : ℝ) • θ x)) := by rfl

private def evenSubalgebra (p q : ℕ) : Subalgebra ℝ (CliffordAlgebra (realCliffordForm p q)) where
  carrier := evenOdd (realCliffordForm p q) 0
  mul_mem' ha hb := mem_evenOdd_zero_of_involute_eq_self <| by
    rw [map_mul, involute_eq_self_of_mem_evenOdd_zero ha, involute_eq_self_of_mem_evenOdd_zero hb]
  one_mem' := mem_evenOdd_zero_of_involute_eq_self (map_one _)
  add_mem' ha hb := (evenOdd (realCliffordForm p q) 0).add_mem ha hb
  zero_mem' := (evenOdd (realCliffordForm p q) 0).zero_mem
  algebraMap_mem' r :=
    gradeSubmodule_le_evenOdd_zero (by decide) (algebraMap_mem_gradeSubmodule_zero r)

private lemma exp_mem_evenOdd_zero {p q : ℕ}
    {X : CliffordAlgebra (realCliffordForm p q)}
    (hX : X ∈ evenOdd (realCliffordForm p q) 0) :
    NormedSpace.exp X ∈ evenOdd (realCliffordForm p q) 0 := by
  have hclosed :
      IsClosed ((evenSubalgebra p q : Subalgebra ℝ
        (CliffordAlgebra (realCliffordForm p q))) : Set (CliffordAlgebra (realCliffordForm p q))) :=
    Submodule.isClosed_of_finiteDimensional (evenSubalgebra p q).toSubmodule
  exact NormedSpace.exp_mem (R := ℝ) hclosed hX

/-- When `θ(x)` is a bivector field (`θ(x) ∈ gradeSubmodule 2`), the Hestenes spinor
`hestenesSpinorField ρ B θ x` lies in the even subalgebra `evenOdd (realCliffordForm 3 1) 0`. -/
theorem hestenesSpinorField_mem_evenOdd_zero
    (ρ B : (Fin 4 → ℝ) → ℝ)
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (x : Fin 4 → ℝ) :
    hestenesSpinorField ρ B θ x ∈ evenOdd (realCliffordForm 3 1) 0 := by
  rw [hestenesSpinorField_def]
  have hB_even : B x • realPseudoscalar 3 1 ∈ evenOdd (realCliffordForm 3 1) 0 :=
    Submodule.smul_mem _ _
      (gradeSubmodule_le_evenOdd_zero (by decide)
        realPseudoscalar_three_one_mem_gradeSubmodule_four)
  have hθ_even : (1 / 2 : ℝ) • θ x ∈ evenOdd (realCliffordForm 3 1) 0 :=
    Submodule.smul_mem _ _ (gradeSubmodule_le_evenOdd_zero (by decide) (hθ_grade x))
  exact Submodule.smul_mem _ _
    ((evenSubalgebra 3 1).mul_mem (exp_mem_evenOdd_zero hB_even) (exp_mem_evenOdd_zero hθ_even))

/-- **Explicit Right Inverse of the Hestenes Spinor**: whenever `0 < ρ x`, right multiplication of
`hestenesSpinorField ρ B θ x` by
`(Real.sqrt (ρ x))⁻¹ • (exp(-((1 / 2) • θ x)) * exp(-(B x • I)))` equals `1`. -/
theorem hestenesSpinorField_mul_inv
    (ρ B : (Fin 4 → ℝ) → ℝ)
    (θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1))
    {x : Fin 4 → ℝ} (hρx : 0 < ρ x) :
    hestenesSpinorField ρ B θ x *
      ((Real.sqrt (ρ x))⁻¹ •
        (NormedSpace.exp (-((1 / 2 : ℝ) • θ x)) *
          NormedSpace.exp (-(B x • realPseudoscalar 3 1)))) = 1 := by
  have hsqrt_ne : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr hρx).ne'
  have hθ_inv : NormedSpace.exp ((1 / 2 : ℝ) • θ x) *
      NormedSpace.exp (-((1 / 2 : ℝ) • θ x)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]
  have hB_inv : NormedSpace.exp (B x • realPseudoscalar 3 1) *
      NormedSpace.exp (-(B x • realPseudoscalar 3 1)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)),
      add_neg_cancel, NormedSpace.exp_zero]
  rw [hestenesSpinorField_def, smul_mul_smul_comm, mul_inv_cancel₀ hsqrt_ne, one_smul,
    ← mul_assoc (NormedSpace.exp (B x • realPseudoscalar 3 1) *
      NormedSpace.exp ((1 / 2 : ℝ) • θ x)),
    mul_assoc (NormedSpace.exp (B x • realPseudoscalar 3 1)), hθ_inv, mul_one, hB_inv]

/-- Differentiability of `hestenesSpinorField ρ B θ` at `x` when `0 < ρ x` and `θ` commutes with
`θ x`. -/
theorem differentiableAt_hestenesSpinorField
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    {x : Fin 4 → ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (hB : DifferentiableAt ℝ B x)
    (hθ : DifferentiableAt ℝ θ x) (hρx : 0 < ρ x)
    (hθ_comm : ∀ y, Commute (θ x) (θ y)) :
    DifferentiableAt ℝ (hestenesSpinorField ρ B θ) x := by
  have hsqrt : DifferentiableAt ℝ (fun y ↦ Real.sqrt (ρ y)) x :=
    (hρ.hasFDerivAt.sqrt hρx.ne').differentiableAt
  have hfB : DifferentiableAt ℝ (fun y ↦ B y • realPseudoscalar 3 1) x :=
    hB.smul_const (realPseudoscalar 3 1)
  have hfθ : DifferentiableAt ℝ (fun y ↦ (1 / 2 : ℝ) • θ y) x :=
    hθ.const_smul (1 / 2 : ℝ)
  have hexpB : DifferentiableAt ℝ (fun y ↦ NormedSpace.exp (B y • realPseudoscalar 3 1)) x :=
    (hasFDerivAt_exp_of_commute hfB.hasFDerivAt fun y ↦
      ((Commute.refl (realPseudoscalar 3 1)).smul_left (B x)).smul_right (B y)).differentiableAt
  have hexpθ : DifferentiableAt ℝ (fun y ↦ NormedSpace.exp ((1 / 2 : ℝ) • θ y)) x :=
    (hasFDerivAt_exp_of_commute hfθ.hasFDerivAt fun y ↦
      ((hθ_comm y).smul_left (1 / 2 : ℝ)).smul_right (1 / 2 : ℝ)).differentiableAt
  exact hsqrt.smul (hexpB.mul hexpθ)

private lemma commute_self_fderiv_of_commute {p q : ℕ}
    {f : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    {x : Fin (p + q) → ℝ} (hf : DifferentiableAt ℝ f x)
    (hcomm : ∀ y, Commute (f x) (f y)) (v : Fin (p + q) → ℝ) :
    Commute (f x) (fderiv ℝ f x v) := by
  let L := ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q)) (f x)
  let R := (ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm p q))).flip (f x)
  have hLR : (fun y ↦ L (f y)) = fun y ↦ R (f y) :=
    funext fun y ↦ hcomm y
  have hfdL : fderiv ℝ (fun y ↦ L (f y)) x v = f x * fderiv ℝ f x v := by
    have h : HasFDerivAt (fun y ↦ L (f y)) (L.comp (fderiv ℝ f x)) x :=
      L.hasFDerivAt.comp x hf.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hfdR : fderiv ℝ (fun y ↦ R (f y)) x v = fderiv ℝ f x v * f x := by
    have h : HasFDerivAt (fun y ↦ R (f y)) (R.comp (fderiv ℝ f x)) x :=
      R.hasFDerivAt.comp x hf.hasFDerivAt
    rw [h.fderiv]
    rfl
  rw [Commute, SemiconjBy, ← hfdL, ← hfdR, hLR]

private lemma fderiv_mem_evenOdd_zero {p q : ℕ}
    {f : (Fin (p + q) → ℝ) → CliffordAlgebra (realCliffordForm p q)}
    {x : Fin (p + q) → ℝ} (hf : DifferentiableAt ℝ f x)
    (heven : ∀ y, f y ∈ evenOdd (realCliffordForm p q) 0) (v : Fin (p + q) → ℝ) :
    fderiv ℝ f x v ∈ evenOdd (realCliffordForm p q) 0 := by
  refine mem_evenOdd_zero_of_involute_eq_self ?_
  have hinv : (fun y ↦ involute (f y)) = f :=
    funext fun y ↦ involute_eq_self_of_mem_evenOdd_zero (heven y)
  have hfd := fderiv_linearMap_comp involute.toLinearMap hf v
  dsimp only [AlgHom.toLinearMap_apply] at hfd
  rw [← hfd, hinv]

/-- **Vector Derivative of the Hestenes Spinor Field**:
for `0 < ρ x`, even `θ` with `∀ y, Commute (θ x) (θ y)`,
`∂ ϕ(x) = (∂((1 / 2) ln ρ)(x) + ∂(B I)(x) + ∂((1 / 2) • θ)(x)) * ϕ(x)`. -/
theorem vecDeriv_hestenesSpinorField
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    {x : Fin 4 → ℝ}
    (hρ : DifferentiableAt ℝ ρ x) (hB : DifferentiableAt ℝ B x)
    (hθ : DifferentiableAt ℝ θ x) (hρx : 0 < ρ x)
    (hθ_even : ∀ y, θ y ∈ evenOdd (realCliffordForm 3 1) 0)
    (hθ_comm : ∀ y, Commute (θ x) (θ y)) :
    vecDeriv 3 1 (hestenesSpinorField ρ B θ) x =
      (vecDeriv 3 1 (fun y ↦
          algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
            ((1 / 2 : ℝ) * Real.log (ρ y))) x +
        vecDeriv 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x +
        vecDeriv 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x) *
      hestenesSpinorField ρ B θ x := by
  let fB : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun y ↦ B y • realPseudoscalar 3 1
  let fθ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun y ↦ (1 / 2 : ℝ) • θ y
  let flog : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1) :=
    fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) ((1 / 2 : ℝ) * Real.log (ρ y))
  have hfB_diff : DifferentiableAt ℝ fB x := hB.smul_const (realPseudoscalar 3 1)
  have hfθ_diff : DifferentiableAt ℝ fθ x := hθ.const_smul (1 / 2 : ℝ)
  have hfB_comm : ∀ y, Commute (fB x) (fB y) := fun y ↦
    ((Commute.refl (realPseudoscalar 3 1)).smul_left (B x)).smul_right (B y)
  have hfθ_comm : ∀ y, Commute (fθ x) (fθ y) := fun y ↦
    ((hθ_comm y).smul_left (1 / 2 : ℝ)).smul_right (1 / 2 : ℝ)
  have hexpB_fd := hasFDerivAt_exp_of_commute hfB_diff.hasFDerivAt hfB_comm
  have hexpθ_fd := hasFDerivAt_exp_of_commute hfθ_diff.hasFDerivAt hfθ_comm
  have hsqrt_fd := hρ.hasFDerivAt.sqrt hρx.ne'
  have hlog_fd := (hρ.hasFDerivAt.log hρx.ne').const_smul (1 / 2 : ℝ)
  have hsqrt_ne : Real.sqrt (ρ x) ≠ 0 := (Real.sqrt_pos.mpr hρx).ne'
  have hdir : ∀ i : Fin (3 + 1),
      fderiv ℝ (hestenesSpinorField ρ B θ) x (Pi.single i 1) =
        (fderiv ℝ flog x (Pi.single i 1) +
          fderiv ℝ fB x (Pi.single i 1) +
          fderiv ℝ fθ x (Pi.single i 1)) * hestenesSpinorField ρ B θ x := by
    intro i
    set v : Fin (3 + 1) → ℝ := Pi.single i 1
    have hexp_mul_fd :=
      HasFDerivAt.mul' (a := fun y ↦ NormedSpace.exp (fB y))
        (b := fun y ↦ NormedSpace.exp (fθ y)) hexpB_fd hexpθ_fd
    have hsm_fd := hsqrt_fd.smul hexp_mul_fd
    have h1 : fderiv ℝ (hestenesSpinorField ρ B θ) x v =
        fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x v •
            (NormedSpace.exp (fB x) * NormedSpace.exp (fθ x)) +
          Real.sqrt (ρ x) •
            fderiv ℝ (fun y ↦ NormedSpace.exp (fB y) * NormedSpace.exp (fθ y)) x v := by
      have hexp_v :
          (NormedSpace.exp (fB x) •
              ((ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm 3 1)))
                  (NormedSpace.exp (fθ x)) ∘SL fderiv ℝ fθ x) +
            MulOpposite.op (NormedSpace.exp (fθ x)) •
              ((ContinuousLinearMap.mul ℝ (CliffordAlgebra (realCliffordForm 3 1)))
                  (NormedSpace.exp (fB x)) ∘SL fderiv ℝ fB x)) v =
            fderiv ℝ (fun y ↦ NormedSpace.exp (fB y) * NormedSpace.exp (fθ y)) x v :=
        congrArg (fun L ↦ L v) hexp_mul_fd.fderiv.symm
      change fderiv ℝ ((fun y ↦ Real.sqrt (ρ y)) •
        ((fun y ↦ NormedSpace.exp (fB y)) * fun y ↦ NormedSpace.exp (fθ y))) x v = _
      rw [hsm_fd.fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Pi.mul_apply,
        ← hsqrt_fd.fderiv]
      simp only [add_apply, smul_apply] at hexp_v
      rw [add_comm (Real.sqrt (ρ x) • _), hexp_v]
    have h2 : fderiv ℝ (fun y ↦ NormedSpace.exp (fB y) * NormedSpace.exp (fθ y)) x v =
        fderiv ℝ (fun y ↦ NormedSpace.exp (fB y)) x v * NormedSpace.exp (fθ x) +
          NormedSpace.exp (fB x) * fderiv ℝ (fun y ↦ NormedSpace.exp (fθ y)) x v := by
      change fderiv ℝ ((fun y ↦ NormedSpace.exp (fB y)) * fun y ↦ NormedSpace.exp (fθ y)) x v = _
      rw [hexp_mul_fd.fderiv]
      simp only [add_apply, smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op,
        smul_eq_mul, ← hexpB_fd.fderiv, ← hexpθ_fd.fderiv, add_comm]
    have hfd_sqrt : fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x v =
        (2 * Real.sqrt (ρ x))⁻¹ * fderiv ℝ ρ x v := by
      rw [hsqrt_fd.fderiv]
      simp [smul_eq_mul]
    have hfd_log : fderiv ℝ flog x v =
        algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * ((ρ x)⁻¹ * fderiv ℝ ρ x v)) := by
      let algCLM :=
        (Algebra.linearMap ℝ (CliffordAlgebra (realCliffordForm 3 1))).toContinuousLinearMap
      have hcomp := (algCLM.hasFDerivAt.comp x hlog_fd).fderiv
      have hcomp_v := congrArg (fun L ↦ L v) hcomp
      change fderiv ℝ (⇑algCLM ∘ ((1 / 2 : ℝ) • fun x ↦ Real.log (ρ x))) x v = _
      rw [hcomp_v]
      simp [algCLM, Algebra.smul_def]
    have hfd_expB : fderiv ℝ (fun y ↦ NormedSpace.exp (fB y)) x v =
        fderiv ℝ fB x v * NormedSpace.exp (fB x) := by
      rw [hexpB_fd.fderiv]
      change NormedSpace.exp (fB x) * fderiv ℝ fB x v = fderiv ℝ fB x v * NormedSpace.exp (fB x)
      exact (commute_self_fderiv_of_commute hfB_diff hfB_comm v).exp_left.eq
    have hfd_expθ : fderiv ℝ (fun y ↦ NormedSpace.exp (fθ y)) x v =
        fderiv ℝ fθ x v * NormedSpace.exp (fθ x) := by
      rw [hexpθ_fd.fderiv]
      change NormedSpace.exp (fθ x) * fderiv ℝ fθ x v = fderiv ℝ fθ x v * NormedSpace.exp (fθ x)
      exact (commute_self_fderiv_of_commute hfθ_diff hfθ_comm v).exp_left.eq
    have hfθ_even : ∀ y, fθ y ∈ evenOdd (realCliffordForm 3 1) 0 := fun y ↦
      Submodule.smul_mem _ _ (hθ_even y)
    have hcomm_B_dθ : Commute (NormedSpace.exp (fB x)) (fderiv ℝ fθ x v) :=
      ((commute_realPseudoscalar_three_one_of_mem_evenOdd_zero
        (fderiv_mem_evenOdd_zero hfθ_diff hfθ_even v)).smul_left (B x)).exp_left
    have hterm_log : fderiv ℝ (fun y ↦ Real.sqrt (ρ y)) x v •
          (NormedSpace.exp (fB x) * NormedSpace.exp (fθ x)) =
        fderiv ℝ flog x v * hestenesSpinorField ρ B θ x := by
      rw [hfd_sqrt, hfd_log, hestenesSpinorField_def, mul_smul_comm, ← Algebra.smul_def,
        smul_smul]
      congr 1
      have hsq : Real.sqrt (ρ x) * Real.sqrt (ρ x) = ρ x := Real.mul_self_sqrt hρx.le
      calc (2 * Real.sqrt (ρ x))⁻¹ * fderiv ℝ ρ x v
          = (1 / 2 : ℝ) * ((Real.sqrt (ρ x) * Real.sqrt (ρ x))⁻¹ * fderiv ℝ ρ x v) *
              Real.sqrt (ρ x) := by
            field_simp [hsqrt_ne]
        _ = Real.sqrt (ρ x) * ((1 / 2 : ℝ) * ((ρ x)⁻¹ * fderiv ℝ ρ x v)) := by rw [hsq]; ring
    have hterm_B : Real.sqrt (ρ x) •
          (fderiv ℝ (fun y ↦ NormedSpace.exp (fB y)) x v * NormedSpace.exp (fθ x)) =
        fderiv ℝ fB x v * hestenesSpinorField ρ B θ x := by
      rw [hfd_expB, hestenesSpinorField_def, mul_smul_comm, mul_assoc]
    have hterm_θ : Real.sqrt (ρ x) •
          (NormedSpace.exp (fB x) * fderiv ℝ (fun y ↦ NormedSpace.exp (fθ y)) x v) =
        fderiv ℝ fθ x v * hestenesSpinorField ρ B θ x := by
      rw [hfd_expθ, ← mul_assoc, hcomm_B_dθ.eq, mul_assoc, hestenesSpinorField_def, mul_smul_comm]
    rw [h1, h2, smul_add, hterm_log, hterm_B, hterm_θ, ← add_mul, ← add_mul, add_assoc]
  rw [vecDeriv_def, vecDeriv_def, vecDeriv_def, vecDeriv_def, add_mul, add_mul, Finset.sum_mul,
    Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp only [flog, fB, fθ] at hdir
  rw [hdir i]
  noncomm_ring

/-- **Spinor–CCR Equivalence**: for differentiable `ρ, B, θ` with
`0 < ρ x`, `θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2`, and pairwise commuting `θ x, θ y`,
the Hestenes spinor `ϕ = √ρ exp(I B) exp(θ / 2)` is monogenic (`∂ ϕ = 0`) if and only if
`(1 / 2) ln(ρ) + (1 / 2) • θ + B • I` satisfies `IsCliffordCauchyRiemann 3 1`. -/
theorem isMonogenic_hestenesSpinorField_iff
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hρ : Differentiable ℝ ρ) (hB : Differentiable ℝ B)
    (hθ : Differentiable ℝ θ) (hρ_pos : ∀ x, 0 < ρ x)
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (hθ_comm : ∀ x y, Commute (θ x) (θ y)) :
    IsMonogenic 3 1 (hestenesSpinorField ρ B θ) ↔
      IsCliffordCauchyRiemann 3 1
        (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
          ((1 / 2 : ℝ) * Real.log (ρ x)) +
          (1 / 2 : ℝ) • θ x + B x • realPseudoscalar 3 1) := by
  rw [← isMonogenic_iff_isCliffordCauchyRiemann, isMonogenic_iff, isMonogenic_iff]
  have hlog : Differentiable ℝ (fun x ↦ (1 / 2 : ℝ) * Real.log (ρ x)) := fun x ↦
    (((hρ x).hasFDerivAt.log (hρ_pos x).ne').const_smul (1 / 2 : ℝ)).differentiableAt
  have hdiff_log : Differentiable ℝ
      (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ x))) :=
    (Algebra.linearMap ℝ
      (CliffordAlgebra (realCliffordForm 3 1))).toContinuousLinearMap.differentiable.comp hlog
  have hdiff_θ : Differentiable ℝ (fun x ↦ (1 / 2 : ℝ) • θ x) := fun x ↦
    (hθ x).const_smul (1 / 2 : ℝ)
  have hdiff_B : Differentiable ℝ (fun x ↦ B x • realPseudoscalar 3 1) :=
    hB.smul_const (realPseudoscalar 3 1)
  have hdiff_even : Differentiable ℝ
      (fun x ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ x)) +
        (1 / 2 : ℝ) • θ x + B x • realPseudoscalar 3 1) :=
    (hdiff_log.add hdiff_θ).add hdiff_B
  have hdiff_spinor : Differentiable ℝ (hestenesSpinorField ρ B θ) := fun x ↦
    differentiableAt_hestenesSpinorField (hρ x) (hB x) (hθ x) (hρ_pos x) (hθ_comm x)
  have hθ_even : ∀ y, θ y ∈ evenOdd (realCliffordForm 3 1) 0 := fun y ↦
    gradeSubmodule_le_evenOdd_zero (by decide) (hθ_grade y)
  have hrearr : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
      ((1 / 2 : ℝ) * Real.log (ρ y)) +
      (1 / 2 : ℝ) • θ y + B y • realPseudoscalar 3 1) =
      fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
        ((1 / 2 : ℝ) * Real.log (ρ y)) +
        B y • realPseudoscalar 3 1 + (1 / 2 : ℝ) • θ y := by
    ext y; abel
  refine ⟨fun ⟨_, hmon⟩ ↦ ⟨hdiff_even, fun x ↦ ?_⟩,
    fun ⟨_, hmon⟩ ↦ ⟨hdiff_spinor, fun x ↦ ?_⟩⟩
  · have hx := hmon x
    rw [vecDeriv_hestenesSpinorField (hρ x) (hB x) (hθ x) (hρ_pos x) hθ_even (hθ_comm x),
      ← vecDeriv_add (hdiff_log x) (hdiff_B x),
      ← vecDeriv_add ((hdiff_log x).add (hdiff_B x)) (hdiff_θ x)] at hx
    have hmul := congrArg
      (· * ((Real.sqrt (ρ x))⁻¹ •
        (NormedSpace.exp (-((1 / 2 : ℝ) • θ x)) *
          NormedSpace.exp (-(B x • realPseudoscalar 3 1))))) hx
    rw [zero_mul, mul_assoc, hestenesSpinorField_mul_inv ρ B θ (hρ_pos x), mul_one] at hmul
    rwa [hrearr]
  · have hx := hmon x
    rw [hrearr, vecDeriv_add ((hdiff_log x).add (hdiff_B x)) (hdiff_θ x),
      vecDeriv_add (hdiff_log x) (hdiff_B x)] at hx
    rw [vecDeriv_hestenesSpinorField (hρ x) (hB x) (hθ x) (hρ_pos x) hθ_even (hθ_comm x),
      hx, zero_mul]

/-- **Spinor–Even-CCR System Equivalence**: `hestenesSpinorField ρ B θ` is monogenic (`∂ ϕ = 0`)
if and only if:
1. `∂((1 / 2) ln ρ) = -∂ · ((1 / 2) • θ)`, and
2. `∂ ∧ ((1 / 2) • θ) = -∂ · (B • I)`. -/
theorem isMonogenic_hestenesSpinorField_iff_ccr
    {ρ B : (Fin 4 → ℝ) → ℝ}
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (hρ : Differentiable ℝ ρ) (hB : Differentiable ℝ B)
    (hθ : Differentiable ℝ θ) (hρ_pos : ∀ x, 0 < ρ x)
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (hθ_comm : ∀ x y, Commute (θ x) (θ y)) :
    IsMonogenic 3 1 (hestenesSpinorField ρ B θ) ↔
      (∀ x, vecDeriv 3 1
          (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
            ((1 / 2 : ℝ) * Real.log (ρ y))) x =
        -vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x) ∧
      (∀ x, vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x =
        -vecDerivDot 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x) := by
  have hlog : Differentiable ℝ (fun x ↦ (1 / 2 : ℝ) * Real.log (ρ x)) := fun x ↦
    (((hρ x).hasFDerivAt.log (hρ_pos x).ne').const_smul (1 / 2 : ℝ)).differentiableAt
  have hdiff_θ : Differentiable ℝ (fun x ↦ (1 / 2 : ℝ) • θ x) := fun x ↦
    (hθ x).const_smul (1 / 2 : ℝ)
  rw [isMonogenic_hestenesSpinorField_iff hρ hB hθ hρ_pos hθ_grade hθ_comm,
    isCliffordCauchyRiemann_even_three_one_iff hlog hdiff_θ hB
      fun x ↦ Submodule.smul_mem _ _ (hθ_grade x)]

/-- **Exponential-Amplitude Spinor Parametrization (`ρ(x) = exp(a(x))`)**: writing the amplitude
as `√(exp(a(x))) = exp(a(x) / 2)` gives `f₀(x) = a(x) / 2`, so the spinor is monogenic if and
only if `∂(a / 2) = -∂ · (θ / 2)` and `∂ ∧ (θ / 2) = -∂ · (B I)`. -/
theorem isMonogenic_hestenesSpinorField_exp_amp_iff
    {a B : (Fin 4 → ℝ) → ℝ}
    {θ : (Fin 4 → ℝ) → CliffordAlgebra (realCliffordForm 3 1)}
    (ha : Differentiable ℝ a) (hB : Differentiable ℝ B)
    (hθ : Differentiable ℝ θ)
    (hθ_grade : ∀ x, θ x ∈ gradeSubmodule (realCliffordForm 3 1) 2)
    (hθ_comm : ∀ x y, Commute (θ x) (θ y)) :
    IsMonogenic 3 1 (hestenesSpinorField (fun x ↦ Real.exp (a x)) B θ) ↔
      (∀ x, vecDeriv 3 1
          (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
            ((1 / 2 : ℝ) * a y)) x =
        -vecDerivDot 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x) ∧
      (∀ x, vecDerivWedge 3 1 (fun y ↦ (1 / 2 : ℝ) • θ y) x =
        -vecDerivDot 3 1 (fun y ↦ B y • realPseudoscalar 3 1) x) := by
  have hρ : Differentiable ℝ (fun x ↦ Real.exp (a x)) := Real.differentiable_exp.comp ha
  have hlog_eq : (fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1))
      ((1 / 2 : ℝ) * Real.log (Real.exp (a y)))) =
      fun y ↦ algebraMap ℝ (CliffordAlgebra (realCliffordForm 3 1)) ((1 / 2 : ℝ) * a y) := by
    ext y; rw [Real.log_exp]
  rw [isMonogenic_hestenesSpinorField_iff_ccr hρ hB hθ (fun x ↦ Real.exp_pos _) hθ_grade hθ_comm,
    hlog_eq]

end HestenesSpinor

end Papers.arxiv_2308_01736

end
