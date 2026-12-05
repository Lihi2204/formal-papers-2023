module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Makonzi, "Deformations and
   Simultaneous Resolution of Determinantal Surfaces", arXiv:2309.02982,
   https://arxiv.org/abs/2309.02982, DOI: https://doi.org/10.1093/qmath/haaf044. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import Papers.arxiv_2309_02982.QuiverAlgebras

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.AlgebraTower
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Determinantal Quotient Presentation, Injectivity, Flatness, and Zero Fiber

Formalizes Section 5.1 (`\label{QDetform}`, `\label{R matrix}`, Proposition 5.1, Conjecture 5.2)
and the determinantal surface singularity `R` of Section 1.2 (`arXiv:2309.02982`) over an
arbitrary commutative ring `k` under standard Lean axioms.

Key results:
- `detMatrix`, `detMinorIdeal`, `detQuotientRing`: the `2 × 3` determinantal presentation ring
  `k[w₁, w₂, w₃, v_{s,j}] / ⟨2 × 2 minors⟩`.
- `phiToMathscrR`, `detMinorIdeal_le_ker_phiToMathscrR`: Proposition 5.1 minor vanishing.
- `not_injective_phiToMathscrR`: counterexample showing the unquotiented map `φ : k[w, v] → ℛ`
  is not injective whenever `k` is nontrivial (literal Conjecture 5.2).
- `phiBarToMathscrR_injective`, `detBasis`: injectivity of `φ̄ : detQuotientRing k p →ₐ[k] ℛ`
  and explicit free `VPolyRing k p`-basis when `∀ i, 0 < p i` (repaired Conjecture 5.2).
- `vPolyEquivDeltaPoly`, `ringHomFlat_deltaToDetQuot`, `moduleFree_deltaToDetQuot`: freeness
  and flatness of `detQuotientRing k p` over `DeltaCoordRing k p`.
- `detSurfaceRing`, `detQuotientRing_fiberAtZero_equiv_detSurfaceRing`: fiber over `0 ∈ Δ`
  isomorphic to the Section 1.2 determinantal surface singularity `R`.
-/

namespace Papers.arxiv_2309_02982

universe u

section Helpers
private theorem dVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    dVar k s j = MvPolynomial.X (.inl ⟨s, j⟩) := rfl
private theorem uVar_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ} (s : Fin 3) (j : Fin (p s)) :
    uVar k s j = MvPolynomial.X (.inr ⟨s, j⟩) := rfl
private theorem twoCycle_eq (k : Type u) [CommRing k] {p : Fin 3 → ℕ}
    (s : Fin 3) (j : Fin (p s)) : twoCycle k s j = dVar k s j * uVar k s j := rfl
private theorem downPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    downPoly k p s = ∏ j : Fin (p s), dVar k s j := rfl
private theorem upPoly_eq (k : Type u) [CommRing k] (p : Fin 3 → ℕ) (s : Fin 3) :
    upPoly k p s = ∏ j : Fin (p s), uVar k s j := rfl
private theorem mathscrRMk_canonicalRelPoly_eq_zero (k : Type u) [CommRing k] (p : Fin 3 → ℕ) :
    mathscrRMk k p (canonicalRelPoly k p) = 0 :=
  (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
private theorem sum_fin_sub_local {G : Type*} [AddCommGroup G] :
    ∀ (n : ℕ) (f : ℕ → G), ∑ i : Fin n, (f i.1 - f (i.1 + 1)) = f 0 - f n
  | 0, _ => by simp
  | n + 1, f => by rw [Fin.sum_univ_castSucc]; simp [sum_fin_sub_local n f]
private theorem prod_X_eq_monomial {σ : Type*} {k : Type u} [CommRing k] {ι : Type*}
    (s : Finset ι) (g : ι → σ) :
    (∏ i ∈ s, (MvPolynomial.X (g i) : MvPolynomial σ k)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s' ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, mul_one]
end Helpers

/-! ### Determinantal Presentation Ring -/
@[expose] public section DeterminantalRing
open MvPolynomial
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

/-- Variable index type for the determinantal polynomial ring `k[w₁, w₂, w₃, v_{s,j}]`. -/
abbrev DetPolyVar (p : Fin 3 → ℕ) : Type := Fin 3 ⊕ StarArrow p
/-- Indeterminate `w_{r+1}` in `MvPolynomial (DetPolyVar p) k`. -/
noncomputable def wVar (r : Fin 3) : MvPolynomial (DetPolyVar p) k := X (.inl r)
/-- Indeterminate `v_{s,j}` in `MvPolynomial (DetPolyVar p) k`. -/
noncomputable def vVar (s : Fin 3) (j : Fin (p s)) : MvPolynomial (DetPolyVar p) k :=
  X (.inr ⟨s, j⟩)
/-- Arm product `V_s = ∏_j v_{s,j}` in `MvPolynomial (DetPolyVar p) k`. -/
noncomputable def vArmProd (s : Fin 3) : MvPolynomial (DetPolyVar p) k :=
  ∏ j : Fin (p s), vVar k p s j
/-- The `2 × 3` determinantal matrix in the `w_r` and arm-product `V_s` variables. -/
noncomputable def detMatrix : Matrix (Fin 2) (Fin 3) (MvPolynomial (DetPolyVar p) k) :=
  Matrix.of fun r c => match r, c with
    | 0, 0 => wVar k p 1 | 0, 1 => wVar k p 2 | 0, 2 => vArmProd k p 1
    | 1, 0 => vArmProd k p 0 | 1, 1 => wVar k p 2 + vArmProd k p 2 | 1, 2 => wVar k p 0
/-- The `(0, 1)` minor `w₂ (w₃ + V₃) - w₃ V₁` of `detMatrix k p`. -/
theorem detMatrix_minor_01 : Matrix.det ((detMatrix k p).submatrix id ![0, 1]) =
    wVar k p 1 * (wVar k p 2 + vArmProd k p 2) - wVar k p 2 * vArmProd k p 0 := by
  simp [Matrix.det_fin_two, detMatrix]
/-- The `(0, 2)` minor `w₂ w₁ - V₂ V₁` of `detMatrix k p`. -/
theorem detMatrix_minor_02 : Matrix.det ((detMatrix k p).submatrix id ![0, 2]) =
    wVar k p 1 * wVar k p 0 - vArmProd k p 1 * vArmProd k p 0 := by
  simp [Matrix.det_fin_two, detMatrix]
/-- The `(1, 2)` minor `w₃ w₁ - V₂ (w₃ + V₃)` of `detMatrix k p`. -/
theorem detMatrix_minor_12 : Matrix.det ((detMatrix k p).submatrix id ![1, 2]) =
    wVar k p 2 * wVar k p 0 - vArmProd k p 1 * (wVar k p 2 + vArmProd k p 2) := by
  simp [Matrix.det_fin_two, detMatrix]
/-- Set of all `2 × 2` minors `det (detMatrix.submatrix id ![c₁, c₂])` with `c₁ < c₂`. -/
noncomputable def detMinorSet : Set (MvPolynomial (DetPolyVar p) k) :=
  { f | ∃ c₁ c₂ : Fin 3, c₁ < c₂ ∧ f = Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂]) }
/-- Ideal generated by all `2 × 2` minors of `detMatrix k p`. -/
noncomputable def detMinorIdeal : Ideal (MvPolynomial (DetPolyVar p) k) :=
  Ideal.span (detMinorSet k p)
/-- Determinantal quotient ring `k[w, v] / ⟨2 × 2 minors⟩`. -/
abbrev detQuotientRing : Type u := MvPolynomial (DetPolyVar p) k ⧸ detMinorIdeal k p
/-- Canonical quotient `k`-algebra homomorphism `k[w, v] →ₐ[k] detQuotientRing k p`. -/
noncomputable def detQuotientMk : MvPolynomial (DetPolyVar p) k →ₐ[k] detQuotientRing k p :=
  Ideal.Quotient.mkₐ k (detMinorIdeal k p)
/-- Explicit membership characterization of `detMinorSet k p` as the three `2 × 2` minors. -/
theorem mem_detMinorSet_iff (f : MvPolynomial (DetPolyVar p) k) :
    f ∈ detMinorSet k p ↔
      f = wVar k p 1 * (wVar k p 2 + vArmProd k p 2) - wVar k p 2 * vArmProd k p 0 ∨
      f = wVar k p 1 * wVar k p 0 - vArmProd k p 1 * vArmProd k p 0 ∨
      f = wVar k p 2 * wVar k p 0 - vArmProd k p 1 * (wVar k p 2 + vArmProd k p 2) := by
  constructor
  · rintro ⟨c₁, c₂, hlt, rfl⟩; fin_cases c₁ <;> fin_cases c₂
    all_goals first
      | exact absurd hlt (by decide)
      | exact .inl (detMatrix_minor_01 k p)
      | exact .inr (.inl (detMatrix_minor_02 k p))
      | exact .inr (.inr (detMatrix_minor_12 k p))
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, 1, by decide, (detMatrix_minor_01 k p).symm⟩
    · exact ⟨0, 2, by decide, (detMatrix_minor_02 k p).symm⟩
    · exact ⟨1, 2, by decide, (detMatrix_minor_12 k p).symm⟩
end DeterminantalRing

/-! ### Homomorphism `φ` and Counterexample to Unquotiented Injectivity -/
@[expose] public section PhiHomomorphism
open MvPolynomial
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

/-- Canonical `k`-algebra homomorphism `φ : k[w, v] →ₐ[k] mathscrR k p` sending `w_r` to
cross-arm cycles and `v_{s,j}` to 2-cycles. -/
noncomputable def phiToMathscrR : MvPolynomial (DetPolyVar p) k →ₐ[k] mathscrR k p :=
  aeval fun
    | .inl 0 => mathscrRMk k p (downPoly k p 0 * upPoly k p 1)
    | .inl 1 => mathscrRMk k p (downPoly k p 1 * upPoly k p 0)
    | .inl 2 => mathscrRMk k p (-(downPoly k p 1 * upPoly k p 2))
    | .inr ⟨s, j⟩ => mathscrRMk k p (twoCycle k s j)
/-- Image of `w₁` under `phiToMathscrR`. -/
@[simp] theorem phiToMathscrR_w0 :
    phiToMathscrR k p (wVar k p 0) = mathscrRMk k p (downPoly k p 0 * upPoly k p 1) := by
  simp [phiToMathscrR, wVar]
/-- Image of `w₂` under `phiToMathscrR`. -/
@[simp] theorem phiToMathscrR_w1 :
    phiToMathscrR k p (wVar k p 1) = mathscrRMk k p (downPoly k p 1 * upPoly k p 0) := by
  simp [phiToMathscrR, wVar]
/-- Image of `w₃` under `phiToMathscrR`. -/
@[simp] theorem phiToMathscrR_w2 :
    phiToMathscrR k p (wVar k p 2) = mathscrRMk k p (-(downPoly k p 1 * upPoly k p 2)) := by
  simp [phiToMathscrR, wVar]
/-- Image of `v_{s,j}` under `phiToMathscrR`. -/
@[simp] theorem phiToMathscrR_vVar (s : Fin 3) (j : Fin (p s)) :
    phiToMathscrR k p (vVar k p s j) = mathscrRMk k p (twoCycle k s j) := by
  simp [phiToMathscrR, vVar]
/-- Image of the arm product `V_s` under `phiToMathscrR` equals `D_s U_s + I`. -/
@[simp] theorem phiToMathscrR_vArmProd (s : Fin 3) :
    phiToMathscrR k p (vArmProd k p s) = mathscrRMk k p (downPoly k p s * upPoly k p s) := by
  rw [vArmProd, map_prod]; simp_rw [phiToMathscrR_vVar]; rw [← map_prod]; congr 1
  rw [downPoly_eq, upPoly_eq, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => twoCycle_eq k s j
/-- Every `2 × 2` minor of `detMatrix k p` lies in `ker (phiToMathscrR k p)`. -/
theorem detMinorIdeal_le_ker_phiToMathscrR :
    detMinorIdeal k p ≤ RingHom.ker (phiToMathscrR k p).toRingHom := by
  rw [detMinorIdeal, Ideal.span_le]; intro f hf; change phiToMathscrR k p f = 0
  have hrel := mathscrRMk_canonicalRelPoly_eq_zero k p
  rcases (mem_detMinorSet_iff k p f).mp hf with rfl | rfl | rfl
  · rw [map_sub, map_mul, map_add, map_mul, phiToMathscrR_w1, phiToMathscrR_w2,
      phiToMathscrR_vArmProd, phiToMathscrR_vArmProd, ← map_add, ← map_mul, ← map_mul, ← map_sub]
    have hfac : downPoly k p 1 * upPoly k p 0 *
          (-(downPoly k p 1 * upPoly k p 2) + downPoly k p 2 * upPoly k p 2) -
          -(downPoly k p 1 * upPoly k p 2) * (downPoly k p 0 * upPoly k p 0) =
        canonicalRelPoly k p * (downPoly k p 1 * upPoly k p 0 * upPoly k p 2) := by
      rw [canonicalRelPoly_def]; ring
    rw [hfac, map_mul, hrel, zero_mul]
  · rw [map_sub, map_mul, map_mul, phiToMathscrR_w1, phiToMathscrR_w0, phiToMathscrR_vArmProd,
      phiToMathscrR_vArmProd, ← map_mul, ← map_mul, ← map_sub]
    have hfac : downPoly k p 1 * upPoly k p 0 * (downPoly k p 0 * upPoly k p 1) -
        downPoly k p 1 * upPoly k p 1 * (downPoly k p 0 * upPoly k p 0) = 0 := by ring
    rw [hfac, map_zero]
  · rw [map_sub, map_mul, map_mul, map_add, phiToMathscrR_w2, phiToMathscrR_w0,
      phiToMathscrR_vArmProd, phiToMathscrR_vArmProd, ← map_add, ← map_mul, ← map_mul, ← map_sub]
    have hfac : -(downPoly k p 1 * upPoly k p 2) * (downPoly k p 0 * upPoly k p 1) -
          downPoly k p 1 * upPoly k p 1 *
            (-(downPoly k p 1 * upPoly k p 2) + downPoly k p 2 * upPoly k p 2) =
        -(canonicalRelPoly k p) * (downPoly k p 1 * upPoly k p 1 * upPoly k p 2) := by
      rw [canonicalRelPoly_def]; ring
    rw [hfac, map_mul, map_neg, hrel, neg_zero, zero_mul]
/-- The outer minor `w₂ w₁ - V₂ V₁` is nonzero in `k[w, v]` whenever `k` is nontrivial. -/
theorem outerMinor_ne_zero [Nontrivial k] :
    wVar k p 1 * wVar k p 0 - vArmProd k p 1 * vArmProd k p 0 ≠ 0 := by
  intro h
  let d : DetPolyVar p →₀ ℕ := Finsupp.single (.inl 1) 1 + Finsupp.single (.inl 0) 1
  have hw : wVar k p 1 * wVar k p 0 = monomial d (1 : k) := by
    rw [wVar, wVar, MvPolynomial.X, MvPolynomial.X, monomial_mul_monomial, mul_one]
  have hv : vArmProd k p 1 * vArmProd k p 0 =
      monomial ((∑ j : Fin (p 1), Finsupp.single (.inr ⟨1, j⟩) 1) +
        ∑ j : Fin (p 0), Finsupp.single (.inr ⟨0, j⟩) 1) (1 : k) := by
    rw [vArmProd, vArmProd]; simp only [vVar]
    rw [prod_X_eq_monomial, prod_X_eq_monomial, monomial_mul_monomial, mul_one]
  have hne : ((∑ j : Fin (p 1), Finsupp.single (.inr ⟨1, j⟩) 1) +
      ∑ j : Fin (p 0), Finsupp.single (.inr ⟨0, j⟩) 1) ≠ d := by
    intro heq
    have h0 := congrArg (Finsupp.applyAddHom (Sum.inl 0 : DetPolyVar p) :
      (DetPolyVar p →₀ ℕ) →+ ℕ) heq
    simp [d, map_add, map_sum] at h0
  have hc := congrArg (fun q : MvPolynomial (DetPolyVar p) k => q.coeff d) h
  simp [hw, hv, hne] at hc
/-- Disproof of injectivity for `φ : k[w, v] → ℛ`: whenever `k` is nontrivial,
`phiToMathscrR k p` is not injective. -/
theorem not_injective_phiToMathscrR [Nontrivial k] :
    ¬ Function.Injective (phiToMathscrR k p) := by
  intro hinj
  have hmem : wVar k p 1 * wVar k p 0 - vArmProd k p 1 * vArmProd k p 0 ∈ detMinorIdeal k p :=
    Ideal.subset_span ((mem_detMinorSet_iff k p _).mpr (.inr (.inl rfl)))
  exact outerMinor_ne_zero k p (hinj ((detMinorIdeal_le_ker_phiToMathscrR k p hmem).trans
    (map_zero _).symm))
/-- Disproof of bijectivity for `φ : k[w, v] → ℛ`: whenever `k` is nontrivial,
`phiToMathscrR k p` is not bijective. -/
theorem not_bijective_phiToMathscrR [Nontrivial k] :
    ¬ Function.Bijective (phiToMathscrR k p) :=
  fun hbij => not_injective_phiToMathscrR k p hbij.1
/-- Induced `k`-algebra homomorphism `φ̄ : detQuotientRing k p →ₐ[k] mathscrR k p`. -/
noncomputable def phiBarToMathscrR : detQuotientRing k p →ₐ[k] mathscrR k p :=
  Ideal.Quotient.liftₐ (detMinorIdeal k p) (phiToMathscrR k p)
    fun _ hx => detMinorIdeal_le_ker_phiToMathscrR k p hx
/-- Compatibility of `phiBarToMathscrR` with `detQuotientMk`. -/
@[simp] theorem phiBarToMathscrR_mk (f : MvPolynomial (DetPolyVar p) k) :
    phiBarToMathscrR k p (detQuotientMk k p f) = phiToMathscrR k p f := rfl
end PhiHomomorphism

/-! ### Free `k[v]`-Basis and Injectivity of `φ̄` (Repaired Conjecture 5.2) -/
@[expose] public section VPolyDefs
open MvPolynomial
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

/-- Polynomial ring `k[v_{s,j}]` in the arm-loop variables `StarArrow p`. -/
abbrev VPolyRing : Type u := MvPolynomial (StarArrow p) k
/-- Arm product `V_s = ∏_j v_{s,j}` inside `VPolyRing k p`. -/
noncomputable def vArmProdV (s : Fin 3) : VPolyRing k p := ∏ j : Fin (p s), X ⟨s, j⟩
/-- Canonical `k`-algebra inclusion `VPolyRing k p →ₐ[k] MvPolynomial (DetPolyVar p) k`. -/
noncomputable def vPolyToDetPoly : VPolyRing k p →ₐ[k] MvPolynomial (DetPolyVar p) k :=
  rename Sum.inr
/-- Canonical `k`-algebra homomorphism `VPolyRing k p →ₐ[k] detQuotientRing k p`. -/
noncomputable def vPolyToDetQuot : VPolyRing k p →ₐ[k] detQuotientRing k p :=
  (detQuotientMk k p).comp (vPolyToDetPoly k p)
/-- Index type for the `VPolyRing k p`-basis `{1, w₁^{n+1}, w₂^{n+1}, w₃^{n+1}}`. -/
inductive DetBasisIdx : Type | one | pow (r : Fin 3) (n : ℕ) deriving DecidableEq
/-- The `VPolyRing k p`-basis family `{1, w₁^{n+1}, w₂^{n+1}, w₃^{n+1}}` in `detQuotientRing`. -/
noncomputable def detBasisElem : DetBasisIdx → detQuotientRing k p
  | .one => 1 | .pow r n => (detQuotientMk k p (wVar k p r)) ^ (n + 1)
/-- Multiplicative submonoid generated by `X` and `1 - X` in `Polynomial (VPolyRing k p)`. -/
noncomputable abbrev specSubmonoid : Submonoid (Polynomial (VPolyRing k p)) :=
  Submonoid.closure ({Polynomial.X, 1 - Polynomial.X} : Set (Polynomial (VPolyRing k p)))
/-- Target localization `k[v][z, z⁻¹, (1 - z)⁻¹]` for the specialization homomorphism. -/
abbrev SpecTarget : Type u := Localization (specSubmonoid k p)
/-- `vPolyToDetQuot` sends `vArmProdV k p s` to the image of `vArmProd k p s`. -/
theorem vPolyToDetQuot_vArmProdV (s : Fin 3) :
    vPolyToDetQuot k p (vArmProdV k p s) = detQuotientMk k p (vArmProd k p s) := by
  simp [vPolyToDetQuot, vPolyToDetPoly, vArmProdV, vArmProd, vVar]
end VPolyDefs

public section FreeBasisAndInjectivity
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

private theorem detQuotient_rel_w0_w1 :
    detQuotientMk k p (wVar k p 0) * detQuotientMk k p (wVar k p 1) =
      vPolyToDetQuot k p (vArmProdV k p 0 * vArmProdV k p 1) := by
  have h0 : detQuotientMk k p (wVar k p 1 * wVar k p 0 - vArmProd k p 1 * vArmProd k p 0) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.subset_span ((mem_detMinorSet_iff k p _).mpr (.inr (.inl rfl))))
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at h0
  rw [map_mul, vPolyToDetQuot_vArmProdV, vPolyToDetQuot_vArmProdV]; linear_combination h0

private theorem detQuotient_rel_w0_w2 :
    detQuotientMk k p (wVar k p 0) * detQuotientMk k p (wVar k p 2) =
      vPolyToDetQuot k p (vArmProdV k p 1) * detQuotientMk k p (wVar k p 2) +
        vPolyToDetQuot k p (vArmProdV k p 1 * vArmProdV k p 2) := by
  have h0 : detQuotientMk k p
      (wVar k p 2 * wVar k p 0 - vArmProd k p 1 * (wVar k p 2 + vArmProd k p 2)) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.subset_span ((mem_detMinorSet_iff k p _).mpr (.inr (.inr rfl))))
  rw [map_sub, map_mul, map_mul, map_add, sub_eq_zero] at h0
  rw [map_mul, vPolyToDetQuot_vArmProdV, vPolyToDetQuot_vArmProdV]; linear_combination h0

private theorem detQuotient_rel_w1_w2 :
    detQuotientMk k p (wVar k p 1) * detQuotientMk k p (wVar k p 2) =
      vPolyToDetQuot k p (vArmProdV k p 0) * detQuotientMk k p (wVar k p 2) -
        vPolyToDetQuot k p (vArmProdV k p 2) * detQuotientMk k p (wVar k p 1) := by
  have h0 : detQuotientMk k p
      (wVar k p 1 * (wVar k p 2 + vArmProd k p 2) - wVar k p 2 * vArmProd k p 0) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.subset_span ((mem_detMinorSet_iff k p _).mpr (.inl rfl)))
  rw [map_sub, map_mul, map_add, map_mul, sub_eq_zero] at h0
  rw [vPolyToDetQuot_vArmProdV, vPolyToDetQuot_vArmProdV]; linear_combination h0

private theorem w_pow_mem_span :
    let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
    ∀ N a b c : ℕ, a + b + c = N →
      detQuotientMk k p (wVar k p 0) ^ a * detQuotientMk k p (wVar k p 1) ^ b *
        detQuotientMk k p (wVar k p 2) ^ c ∈
        Submodule.span (VPolyRing k p) (Set.range (detBasisElem k p)) := by
  intro _ N; let S := Submodule.span (VPolyRing k p) (Set.range (detBasisElem k p))
  have hsm : ∀ (f : VPolyRing k p) {x}, x ∈ S → vPolyToDetQuot k p f * x ∈ S :=
    fun f _ hx => S.smul_mem f hx
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro a b c hsum
    match a, b, c with
    | 0, 0, 0 =>
      exact Submodule.subset_span ⟨DetBasisIdx.one, by simp [detBasisElem]⟩
    | n + 1, 0, 0 =>
      exact Submodule.subset_span ⟨DetBasisIdx.pow 0 n, by simp [detBasisElem]⟩
    | 0, n + 1, 0 =>
      exact Submodule.subset_span ⟨DetBasisIdx.pow 1 n, by simp [detBasisElem]⟩
    | 0, 0, n + 1 =>
      exact Submodule.subset_span ⟨DetBasisIdx.pow 2 n, by simp [detBasisElem]⟩
    | a' + 1, b' + 1, c =>
      have hrec := ih _ (by omega) a' b' c rfl
      have heq : detQuotientMk k p (wVar k p 0) ^ (a' + 1) *
            detQuotientMk k p (wVar k p 1) ^ (b' + 1) * detQuotientMk k p (wVar k p 2) ^ c =
          vPolyToDetQuot k p (vArmProdV k p 0 * vArmProdV k p 1) *
            (detQuotientMk k p (wVar k p 0) ^ a' * detQuotientMk k p (wVar k p 1) ^ b' *
              detQuotientMk k p (wVar k p 2) ^ c) := by
        rw [← detQuotient_rel_w0_w1 k p]; ring
      rw [heq]; exact hsm _ hrec
    | a' + 1, 0, c' + 1 =>
      have h1 := ih _ (by omega) a' 0 (c' + 1) rfl
      have h2 := ih _ (by omega) a' 0 c' rfl
      have heq : detQuotientMk k p (wVar k p 0) ^ (a' + 1) *
            detQuotientMk k p (wVar k p 1) ^ 0 * detQuotientMk k p (wVar k p 2) ^ (c' + 1) =
          vPolyToDetQuot k p (vArmProdV k p 1) *
            (detQuotientMk k p (wVar k p 0) ^ a' * detQuotientMk k p (wVar k p 1) ^ 0 *
              detQuotientMk k p (wVar k p 2) ^ (c' + 1)) +
          vPolyToDetQuot k p (vArmProdV k p 1 * vArmProdV k p 2) *
            (detQuotientMk k p (wVar k p 0) ^ a' * detQuotientMk k p (wVar k p 1) ^ 0 *
              detQuotientMk k p (wVar k p 2) ^ c') := by
        linear_combination (detQuotientMk k p (wVar k p 0) ^ a' *
          detQuotientMk k p (wVar k p 2) ^ c') * detQuotient_rel_w0_w2 k p
      rw [heq]; exact S.add_mem (hsm _ h1) (hsm _ h2)
    | 0, b' + 1, c' + 1 =>
      have h1 := ih _ (by omega) 0 b' (c' + 1) rfl
      have h2 := ih _ (by omega) 0 (b' + 1) c' rfl
      have heq : detQuotientMk k p (wVar k p 0) ^ 0 * detQuotientMk k p (wVar k p 1) ^ (b' + 1) *
            detQuotientMk k p (wVar k p 2) ^ (c' + 1) =
          vPolyToDetQuot k p (vArmProdV k p 0) *
            (detQuotientMk k p (wVar k p 0) ^ 0 * detQuotientMk k p (wVar k p 1) ^ b' *
              detQuotientMk k p (wVar k p 2) ^ (c' + 1)) -
          vPolyToDetQuot k p (vArmProdV k p 2) *
            (detQuotientMk k p (wVar k p 0) ^ 0 * detQuotientMk k p (wVar k p 1) ^ (b' + 1) *
              detQuotientMk k p (wVar k p 2) ^ c') := by
        linear_combination (detQuotientMk k p (wVar k p 1) ^ b' *
          detQuotientMk k p (wVar k p 2) ^ c') * detQuotient_rel_w1_w2 k p
      rw [heq]; exact S.sub_mem (hsm _ h1) (hsm _ h2)

/-- The family `detBasisElem k p` spans `detQuotientRing k p` as a `VPolyRing k p`-module. -/
theorem detBasisElem_span_eq_top :
    let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
    Submodule.span (VPolyRing k p) (Set.range (detBasisElem k p)) = ⊤ := by
  intro _; let S := Submodule.span (VPolyRing k p) (Set.range (detBasisElem k p))
  have hmulW : ∀ (r : Fin 3) {x}, x ∈ S → detQuotientMk k p (wVar k p r) * x ∈ S := by
    intro r x hx
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ix iy => by
      rw [mul_add]; exact S.add_mem ix iy) (fun f y _ iy => ?_) hx
    · rintro _ ⟨idx, rfl⟩
      cases idx with
      | one => exact Submodule.subset_span ⟨DetBasisIdx.pow r 0, by simp [detBasisElem]⟩
      | pow r' n =>
        fin_cases r <;> fin_cases r'
        · exact Submodule.subset_span
            ⟨DetBasisIdx.pow 0 (n + 1), by simp [detBasisElem, pow_succ']⟩
        · simpa [detBasisElem] using w_pow_mem_span k p (1 + (n + 1) + 0) 1 (n + 1) 0 rfl
        · simpa [detBasisElem] using w_pow_mem_span k p (1 + 0 + (n + 1)) 1 0 (n + 1) rfl
        · simpa [detBasisElem, mul_comm] using
            w_pow_mem_span k p ((n + 1) + 1 + 0) (n + 1) 1 0 rfl
        · exact Submodule.subset_span
            ⟨DetBasisIdx.pow 1 (n + 1), by simp [detBasisElem, pow_succ']⟩
        · simpa [detBasisElem] using w_pow_mem_span k p (0 + 1 + (n + 1)) 0 1 (n + 1) rfl
        · simpa [detBasisElem, mul_comm] using
            w_pow_mem_span k p ((n + 1) + 0 + 1) (n + 1) 0 1 rfl
        · simpa [detBasisElem, mul_comm] using
            w_pow_mem_span k p (0 + (n + 1) + 1) 0 (n + 1) 1 rfl
        · exact Submodule.subset_span
            ⟨DetBasisIdx.pow 2 (n + 1), by simp [detBasisElem, pow_succ']⟩
    · have hc : detQuotientMk k p (wVar k p r) * (f • y) =
          f • (detQuotientMk k p (wVar k p r) * y) := by simp only [Algebra.smul_def]; ring
      rw [hc]; exact S.smul_mem f iy
  rw [eq_top_iff]; intro x _; refine Quotient.inductionOn x fun f => ?_
  change detQuotientMk k p f ∈ S
  induction f using MvPolynomial.induction_on with
  | C c =>
    have h1 : detQuotientMk k p (MvPolynomial.C c) =
        (MvPolynomial.C c : VPolyRing k p) • (1 : detQuotientRing k p) := by
      rw [Algebra.smul_def, mul_one]
      exact ((detQuotientMk k p).commutes c).trans ((vPolyToDetQuot k p).commutes c).symm
    rw [h1]; exact S.smul_mem _ (Submodule.subset_span (Set.mem_range_self DetBasisIdx.one))
  | add _ _ ihf ihg => rw [map_add]; exact S.add_mem ihf ihg
  | mul_X f v ihf =>
    rw [map_mul]
    cases v with
    | inl r => rw [mul_comm]; exact hmulW r ihf
    | inr a =>
      have hv : detQuotientMk k p f * detQuotientMk k p (MvPolynomial.X (.inr a)) =
          (MvPolynomial.X a : VPolyRing k p) • detQuotientMk k p f := by
        rw [Algebra.smul_def, mul_comm]; congr 1
        exact (congrArg (detQuotientMk k p) (MvPolynomial.rename_X Sum.inr a)).symm
      rw [hv]; exact S.smul_mem _ ihf

private noncomputable abbrev specMap : Polynomial (VPolyRing k p) →+* SpecTarget k p :=
  algebraMap (Polynomial (VPolyRing k p)) (SpecTarget k p)
private noncomputable def specX : specSubmonoid k p :=
  ⟨Polynomial.X, Submonoid.subset_closure (by simp)⟩
private noncomputable def specOneSubX : specSubmonoid k p :=
  ⟨1 - Polynomial.X, Submonoid.subset_closure (by simp)⟩

private theorem mul_X_eq_zero_imp {R : Type u} [CommRing R] {f : Polynomial R}
    (hf : f * Polynomial.X = 0) : f = 0 := by
  ext n; exact (Polynomial.coeff_mul_X f n).symm.trans
    (congrArg (fun g : Polynomial R => g.coeff (n + 1)) hf)

private theorem mul_one_sub_X_eq_zero_imp {R : Type u} [CommRing R] {f : Polynomial R}
    (hf : f * (1 - Polynomial.X) = 0) : f = 0 := by
  by_contra hne
  have hc := congrArg (fun g : Polynomial R => g.coeff (f.natDegree + 1)) hf
  rw [mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_sub,
    Polynomial.coeff_zero, neg_eq_zero] at hc
  exact hne (Polynomial.leadingCoeff_eq_zero.mp hc)

private theorem specMap_injective : Function.Injective (specMap k p) := by
  refine IsLocalization.injective (SpecTarget k p) (M := specSubmonoid k p)
    (Submonoid.closure_le.mpr ?_)
  rintro g (rfl | rfl) <;> rw [SetLike.mem_coe, mem_nonZeroDivisors_iff_right]
  · exact fun _ hf => mul_X_eq_zero_imp hf
  · exact fun _ hf => mul_one_sub_X_eq_zero_imp hf

private theorem specMap_mul_mk (a : Polynomial (VPolyRing k p)) (s : specSubmonoid k p) :
    specMap k p s.1 * Localization.mk a s = specMap k p a := by
  change Localization.mk s.1 1 * Localization.mk a s = Localization.mk a 1
  rw [Localization.mk_mul, one_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

private theorem specMap_X_mul_mk (a : Polynomial (VPolyRing k p)) :
    specMap k p Polynomial.X * Localization.mk a (specX k p) = specMap k p a :=
  specMap_mul_mk k p a (specX k p)

private theorem specMap_one_sub_X_mul_mk (a : Polynomial (VPolyRing k p)) :
    specMap k p (1 - Polynomial.X) * Localization.mk a (specOneSubX k p) = specMap k p a :=
  specMap_mul_mk k p a (specOneSubX k p)

private noncomputable def specEvalRaw : repCoordRing k p →ₐ[k] SpecTarget k p :=
  MvPolynomial.aeval fun
    | .inl ⟨0, j⟩ => if j.1 = 0 then specMap k p Polynomial.X else 1
    | .inl ⟨1, _⟩ => 1
    | .inl ⟨2, j⟩ => if j.1 = 0 then specMap k p (1 - Polynomial.X) else 1
    | .inr ⟨0, j⟩ => if j.1 = 0 then Localization.mk (Polynomial.C (MvPolynomial.X ⟨0, j⟩))
        (specX k p) else specMap k p (Polynomial.C (MvPolynomial.X ⟨0, j⟩))
    | .inr ⟨1, j⟩ => specMap k p (Polynomial.C (MvPolynomial.X ⟨1, j⟩))
    | .inr ⟨2, j⟩ => if j.1 = 0 then Localization.mk (Polynomial.C (MvPolynomial.X ⟨2, j⟩))
        (specOneSubX k p) else specMap k p (Polynomial.C (MvPolynomial.X ⟨2, j⟩))

private theorem specEvalRaw_twoCycle (s : Fin 3) (j : Fin (p s)) :
    specEvalRaw k p (twoCycle k s j) = specMap k p (Polynomial.C (MvPolynomial.X ⟨s, j⟩)) := by
  rw [twoCycle_eq, map_mul, dVar_eq, uVar_eq]; fin_cases s
  · by_cases h0 : j.1 = 0
    · simp only [specEvalRaw, MvPolynomial.aeval_X, h0, ↓reduceIte]; exact specMap_X_mul_mk k p _
    · simp [specEvalRaw, h0]
  · simp [specEvalRaw]
  · by_cases h0 : j.1 = 0
    · simp only [specEvalRaw, MvPolynomial.aeval_X, h0, ↓reduceIte]
      exact specMap_one_sub_X_mul_mk k p _
    · simp [specEvalRaw, h0]

private theorem specEvalRaw_downPoly_0 (hp : ∀ i, 0 < p i) :
    specEvalRaw k p (downPoly k p 0) = specMap k p Polynomial.X := by
  rw [downPoly_eq, map_prod, Finset.prod_eq_single ⟨0, hp 0⟩]
  · simp [dVar_eq, specEvalRaw]
  · intro j _ hj; simp [dVar_eq, specEvalRaw, show j.1 ≠ 0 from fun h => hj (Fin.ext h)]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem specEvalRaw_downPoly_1 : specEvalRaw k p (downPoly k p 1) = 1 := by
  rw [downPoly_eq, map_prod]; exact Finset.prod_eq_one fun _ _ => by simp [dVar_eq, specEvalRaw]

private theorem specEvalRaw_downPoly_2 (hp : ∀ i, 0 < p i) :
    specEvalRaw k p (downPoly k p 2) = specMap k p (1 - Polynomial.X) := by
  rw [downPoly_eq, map_prod, Finset.prod_eq_single ⟨0, hp 2⟩]
  · simp [dVar_eq, specEvalRaw]
  · intro j _ hj; simp [dVar_eq, specEvalRaw, show j.1 ≠ 0 from fun h => hj (Fin.ext h)]
  · exact fun h => absurd (Finset.mem_univ _) h

private theorem specEvalRaw_down_mul_up (s : Fin 3) :
    specEvalRaw k p (downPoly k p s) * specEvalRaw k p (upPoly k p s) =
      specMap k p (Polynomial.C (vArmProdV k p s)) := by
  rw [← map_mul, downPoly_eq, upPoly_eq, ← Finset.prod_mul_distrib, map_prod]
  have h1 : ∀ j : Fin (p s), specEvalRaw k p (dVar k s j * uVar k s j) =
      specMap k p (Polynomial.C (MvPolynomial.X ⟨s, j⟩)) := fun j => by
    rw [← twoCycle_eq]; exact specEvalRaw_twoCycle k p s j
  simp_rw [h1, ← map_prod]; rfl

private theorem specEvalRaw_upPoly_of_down {s : Fin 3} {t : specSubmonoid k p}
    (hd : specEvalRaw k p (downPoly k p s) = specMap k p t.1) :
    specEvalRaw k p (upPoly k p s) = Localization.mk (Polynomial.C (vArmProdV k p s)) t := by
  have h := specEvalRaw_down_mul_up k p s; rw [hd] at h
  have hL : Localization.mk 1 t * specMap k p t.1 = 1 := by
    rw [mul_comm, specMap_mul_mk, map_one]
  have hR : Localization.mk 1 t * specMap k p (Polynomial.C (vArmProdV k p s)) =
      Localization.mk (Polynomial.C (vArmProdV k p s)) t := by
    change Localization.mk 1 t * Localization.mk (Polynomial.C (vArmProdV k p s)) 1 = _
    rw [Localization.mk_mul, one_mul, mul_one]
  have hm := congrArg (Localization.mk 1 t * ·) h; rwa [← mul_assoc, hL, one_mul, hR] at hm

/-- Specialization `k`-algebra homomorphism `mathscrR k p →ₐ[k] k[v][z, z⁻¹, (1 - z)⁻¹]`. -/
noncomputable def specEval (hp : ∀ i, 0 < p i) : mathscrR k p →ₐ[k] SpecTarget k p :=
  Ideal.Quotient.liftₐ (Ideal.span {canonicalRelPoly k p}) (specEvalRaw k p) fun f hf => by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
    change specEvalRaw k p (canonicalRelPoly k p * q) = 0
    rw [map_mul, canonicalRelPoly_def, map_add, map_sub, specEvalRaw_downPoly_0 k p hp,
      specEvalRaw_downPoly_1 k p, specEvalRaw_downPoly_2 k p hp, ← map_one (specMap k p),
      ← map_sub, ← map_add]
    have h0 : (Polynomial.X - 1 + (1 - Polynomial.X) : Polynomial (VPolyRing k p)) = 0 := by ring
    rw [h0, map_zero, zero_mul]

private theorem specEval_mk (hp : ∀ i, 0 < p i) (f : repCoordRing k p) :
    specEval k p hp (mathscrRMk k p f) = specEvalRaw k p f := rfl

private theorem specEval_phiBar_vPoly (hp : ∀ i, 0 < p i) (f : VPolyRing k p) :
    specEval k p hp (phiBarToMathscrR k p (vPolyToDetQuot k p f)) =
      algebraMap (VPolyRing k p) (SpecTarget k p) f := by
  have h : (specEval k p hp).comp ((phiBarToMathscrR k p).comp (vPolyToDetQuot k p)) =
      IsScalarTower.toAlgHom k (VPolyRing k p) (SpecTarget k p) := by
    apply MvPolynomial.algHom_ext; rintro ⟨s, j⟩
    simp only [AlgHom.comp_apply, vPolyToDetQuot, vPolyToDetPoly, MvPolynomial.rename_X,
      phiBarToMathscrR_mk]
    rw [show phiToMathscrR k p (MvPolynomial.X (.inr ⟨s, j⟩)) = mathscrRMk k p (twoCycle k s j)
      from phiToMathscrR_vVar k p s j, specEval_mk, specEvalRaw_twoCycle]; rfl
  exact DFunLike.congr_fun h f

private theorem specEval_phiBar_w0 (hp : ∀ i, 0 < p i) :
    specEval k p hp (phiBarToMathscrR k p (detQuotientMk k p (wVar k p 0))) =
      specMap k p (Polynomial.C (vArmProdV k p 1) * Polynomial.X) := by
  have hu1 : specEvalRaw k p (upPoly k p 1) = specMap k p (Polynomial.C (vArmProdV k p 1)) := by
    have h := specEvalRaw_down_mul_up k p 1; rwa [specEvalRaw_downPoly_1 k p, one_mul] at h
  rw [phiBarToMathscrR_mk, phiToMathscrR_w0, specEval_mk, map_mul,
    specEvalRaw_downPoly_0 k p hp, hu1, map_mul, mul_comm]

private theorem specEval_phiBar_w1 (hp : ∀ i, 0 < p i) :
    specEval k p hp (phiBarToMathscrR k p (detQuotientMk k p (wVar k p 1))) =
      Localization.mk (Polynomial.C (vArmProdV k p 0)) (specX k p) := by
  rw [phiBarToMathscrR_mk, phiToMathscrR_w1, specEval_mk, map_mul, specEvalRaw_downPoly_1 k p,
    one_mul, specEvalRaw_upPoly_of_down k p (t := specX k p) (specEvalRaw_downPoly_0 k p hp)]

private theorem specEval_phiBar_w2 (hp : ∀ i, 0 < p i) :
    specEval k p hp (phiBarToMathscrR k p (detQuotientMk k p (wVar k p 2))) =
      Localization.mk (Polynomial.C (-vArmProdV k p 2)) (specOneSubX k p) := by
  rw [phiBarToMathscrR_mk, phiToMathscrR_w2, specEval_mk, map_neg, map_mul,
    specEvalRaw_downPoly_1 k p, one_mul,
    specEvalRaw_upPoly_of_down k p (t := specOneSubX k p) (specEvalRaw_downPoly_2 k p hp),
    map_neg, Localization.neg_mk]

private theorem mul_vArmProdV_pow_eq_zero {c : VPolyRing k p} {s : Fin 3} {m : ℕ}
    (h : c * vArmProdV k p s ^ m = 0) : c = 0 := by
  rw [vArmProdV, prod_X_eq_monomial, MvPolynomial.monomial_pow, one_pow] at h
  ext d
  have hc := congrArg (fun q : VPolyRing k p =>
    q.coeff (d + m • ∑ j : Fin (p s), Finsupp.single ⟨s, j⟩ 1)) h
  rw [MvPolynomial.coeff_mul_monomial, mul_one] at hc; simpa using hc

private theorem mul_neg_vArmProdV_pow_eq_zero {c : VPolyRing k p} {s : Fin 3} {m : ℕ}
    (h : c * (-vArmProdV k p s) ^ m = 0) : c = 0 := by
  have h' : ((-1 : VPolyRing k p) ^ m * c) * vArmProdV k p s ^ m = 0 := by
    rw [neg_eq_neg_one_mul, mul_pow] at h; linear_combination h
  have h1 := congrArg ((-1 : VPolyRing k p) ^ m * ·) (mul_vArmProdV_pow_eq_zero k p h')
  rw [mul_zero, ← mul_assoc, ← mul_pow] at h1; simpa using h1

private noncomputable def clearedTerm (l : DetBasisIdx →₀ VPolyRing k p) (N M : ℕ) :
    DetBasisIdx → Polynomial (VPolyRing k p)
  | .one => Polynomial.C (l .one) * Polynomial.X ^ N * (1 - Polynomial.X) ^ M
  | .pow 0 n => Polynomial.C (l (.pow 0 n) * vArmProdV k p 1 ^ (n + 1)) *
      Polynomial.X ^ (N + n + 1) * (1 - Polynomial.X) ^ M
  | .pow 1 n => Polynomial.C (l (.pow 1 n) * vArmProdV k p 0 ^ (n + 1)) *
      Polynomial.X ^ (N - (n + 1)) * (1 - Polynomial.X) ^ M
  | .pow 2 n => Polynomial.C (l (.pow 2 n) * (-vArmProdV k p 2) ^ (n + 1)) *
      Polynomial.X ^ N * (1 - Polynomial.X) ^ (M - (n + 1))

private noncomputable def clearedPoly (l : DetBasisIdx →₀ VPolyRing k p) (N M : ℕ) :
    Polynomial (VPolyRing k p) := ∑ i ∈ l.support, clearedTerm k p l N M i

private theorem specMap_clearedPoly (hp : ∀ i, 0 < p i) (l : DetBasisIdx →₀ VPolyRing k p)
    {N M : ℕ} (hN : ∀ n, .pow 1 n ∈ l.support → n + 1 ≤ N)
    (hM : ∀ n, .pow 2 n ∈ l.support → n + 1 ≤ M) :
    specMap k p (clearedPoly k p l N M) =
      specMap k p (Polynomial.X ^ N * (1 - Polynomial.X) ^ M) *
      ∑ i ∈ l.support, algebraMap (VPolyRing k p) (SpecTarget k p) (l i) *
        specEval k p hp (phiBarToMathscrR k p (detBasisElem k p i)) := by
  rw [clearedPoly, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hC : ∀ f : VPolyRing k p, algebraMap (VPolyRing k p) (SpecTarget k p) f =
      specMap k p (Polynomial.C f) := fun _ => rfl
  have hpow : ∀ (a : VPolyRing k p) (t : specSubmonoid k p) (m : ℕ),
      specMap k p (t.1 ^ m) * (Localization.mk (Polynomial.C a) t) ^ m =
        specMap k p (Polynomial.C (a ^ m)) := fun a t m => by
    rw [map_pow, ← mul_pow, specMap_mul_mk, ← map_pow, ← Polynomial.C_pow]
  cases i with
  | one => simp only [clearedTerm, detBasisElem, map_one, mul_one, hC, map_mul]; ring
  | pow r n =>
    fin_cases r
    · change specMap k p (clearedTerm k p l N M (.pow 0 n)) =
        specMap k p (Polynomial.X ^ N * (1 - Polynomial.X) ^ M) *
          (specMap k p (Polynomial.C (l (.pow 0 n))) *
            specEval k p hp (phiBarToMathscrR k p (detBasisElem k p (.pow 0 n))))
      rw [clearedTerm, detBasisElem, map_pow, map_pow, specEval_phiBar_w0 k p hp,
        ← map_pow, ← map_mul, ← map_mul]
      congr 1; rw [mul_pow, ← Polynomial.C_pow, map_mul, pow_add, pow_add]; ring
    · have hsplit : N = (N - (n + 1)) + (n + 1) := (Nat.sub_add_cancel (hN n hi)).symm
      change specMap k p (clearedTerm k p l N M (.pow 1 n)) =
        specMap k p (Polynomial.X ^ N * (1 - Polynomial.X) ^ M) *
          (specMap k p (Polynomial.C (l (.pow 1 n))) *
            specEval k p hp (phiBarToMathscrR k p (detBasisElem k p (.pow 1 n))))
      rw [clearedTerm, detBasisElem, map_pow, map_pow, specEval_phiBar_w1 k p hp]
      conv_rhs => rw [hsplit, pow_add]
      have hr : specMap k p (Polynomial.X ^ (N - (n + 1)) * Polynomial.X ^ (n + 1) *
            (1 - Polynomial.X) ^ M) * (specMap k p (Polynomial.C (l (.pow 1 n))) *
            (Localization.mk (Polynomial.C (vArmProdV k p 0)) (specX k p)) ^ (n + 1)) =
          specMap k p (Polynomial.C (l (.pow 1 n)) * Polynomial.X ^ (N - (n + 1)) *
            (1 - Polynomial.X) ^ M) * (specMap k p ((specX k p).1 ^ (n + 1)) *
            (Localization.mk (Polynomial.C (vArmProdV k p 0)) (specX k p)) ^ (n + 1)) := by
        change _ = specMap k p _ * (specMap k p (Polynomial.X ^ (n + 1)) * _)
        simp only [map_mul]; ring
      rw [hr, hpow, ← map_mul]; congr 1; rw [Polynomial.C_mul]; ring
    · have hsplit : M = (M - (n + 1)) + (n + 1) := (Nat.sub_add_cancel (hM n hi)).symm
      change specMap k p (clearedTerm k p l N M (.pow 2 n)) =
        specMap k p (Polynomial.X ^ N * (1 - Polynomial.X) ^ M) *
          (specMap k p (Polynomial.C (l (.pow 2 n))) *
            specEval k p hp (phiBarToMathscrR k p (detBasisElem k p (.pow 2 n))))
      rw [clearedTerm, detBasisElem, map_pow, map_pow, specEval_phiBar_w2 k p hp]
      conv_rhs => rw [hsplit, pow_add]
      have hr : specMap k p (Polynomial.X ^ N * ((1 - Polynomial.X) ^ (M - (n + 1)) *
            (1 - Polynomial.X) ^ (n + 1))) * (specMap k p (Polynomial.C (l (.pow 2 n))) *
            (Localization.mk (Polynomial.C (-vArmProdV k p 2)) (specOneSubX k p)) ^ (n + 1)) =
          specMap k p (Polynomial.C (l (.pow 2 n)) * Polynomial.X ^ N *
            (1 - Polynomial.X) ^ (M - (n + 1))) * (specMap k p ((specOneSubX k p).1 ^ (n + 1)) *
            (Localization.mk (Polynomial.C (-vArmProdV k p 2)) (specOneSubX k p)) ^ (n + 1)) := by
        change _ = specMap k p _ * (specMap k p ((1 - Polynomial.X) ^ (n + 1)) * _)
        simp only [map_mul]; ring
      rw [hr, hpow, ← map_mul]; congr 1; rw [Polynomial.C_mul]; ring

private theorem clearedPoly_elim_pow1 (l : DetBasisIdx →₀ VPolyRing k p) (M : ℕ) :
    ∀ N, (∀ n, .pow 1 n ∈ l.support → n + 1 ≤ N) → clearedPoly k p l N M = 0 →
      (∀ n, l (.pow 1 n) = 0) ∧ clearedPoly k p l 0 M = 0 := by
  intro N; induction N with
  | zero =>
    intro hN h0; refine ⟨fun n => ?_, h0⟩
    by_contra hne; have := hN n (Finsupp.mem_support_iff.mpr hne); omega
  | succ N ih =>
    intro hN h0
    have hN' : l (.pow 1 N) = 0 := by
      by_contra hne; have hmem := Finsupp.mem_support_iff.mpr hne
      have hev := congrArg (Polynomial.evalRingHom 0) h0
      rw [clearedPoly, map_sum, map_zero, Finset.sum_eq_single (.pow 1 N)] at hev
      · simp only [clearedTerm, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
          Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
          Polynomial.eval_one, Nat.sub_self, pow_zero, sub_zero, one_pow, mul_one] at hev
        exact hne (mul_vArmProdV_pow_eq_zero k p hev)
      · intro i hi hne'
        cases i with
        | one => simp [clearedTerm, zero_pow (Nat.succ_ne_zero N)]
        | pow r n =>
          fin_cases r
          · simp [clearedTerm, zero_pow (by omega : N + 1 + n + 1 ≠ 0)]
          · have := hN n hi; have : n ≠ N := fun h => hne' (by subst h; rfl)
            simp [clearedTerm, zero_pow (by omega : N - n ≠ 0)]
          · simp [clearedTerm, zero_pow (Nat.succ_ne_zero N)]
      · exact fun h => absurd hmem h
    have hleN : ∀ n, .pow 1 n ∈ l.support → n + 1 ≤ N := fun n hn => by
      have := hN n hn; have : n ≠ N := fun h => Finsupp.mem_support_iff.mp hn (h ▸ hN'); omega
    have hfac : clearedPoly k p l (N + 1) M = clearedPoly k p l N M * Polynomial.X := by
      rw [clearedPoly, clearedPoly, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      cases i with
      | one => simp only [clearedTerm, pow_succ]; ring
      | pow r n =>
        fin_cases r
        · have he : N + 1 + n + 1 = (N + n + 1) + 1 := by omega
          simp only [clearedTerm, he, pow_succ]; ring
        · have := hleN n hi; have he : N + 1 - (n + 1) = (N - (n + 1)) + 1 := by omega
          simp only [clearedTerm, he, pow_succ]; ring
        · simp only [clearedTerm, pow_succ]; ring
    rw [hfac] at h0; exact ih hleN (mul_X_eq_zero_imp h0)

private theorem clearedPoly_elim_pow2 (l : DetBasisIdx →₀ VPolyRing k p)
    (h1 : ∀ n, l (.pow 1 n) = 0) :
    ∀ M, (∀ n, .pow 2 n ∈ l.support → n + 1 ≤ M) → clearedPoly k p l 0 M = 0 →
      (∀ n, l (.pow 2 n) = 0) ∧ clearedPoly k p l 0 0 = 0 := by
  intro M; induction M with
  | zero =>
    intro hM h0; refine ⟨fun n => ?_, h0⟩
    by_contra hne; have := hM n (Finsupp.mem_support_iff.mpr hne); omega
  | succ M ih =>
    intro hM h0
    have hM' : l (.pow 2 M) = 0 := by
      by_contra hne; have hmem := Finsupp.mem_support_iff.mpr hne
      have hev := congrArg (Polynomial.evalRingHom 1) h0
      rw [clearedPoly, map_sum, map_zero, Finset.sum_eq_single (.pow 2 M)] at hev
      · simp only [clearedTerm, Polynomial.coe_evalRingHom, Nat.sub_self, pow_zero,
          mul_one, Polynomial.eval_C] at hev
        exact hne (mul_neg_vArmProdV_pow_eq_zero k p hev)
      · intro i hi hne'
        cases i with
        | one => simp [clearedTerm, zero_pow (Nat.succ_ne_zero M)]
        | pow r n =>
          fin_cases r
          · simp [clearedTerm, zero_pow (Nat.succ_ne_zero M)]
          · exact absurd (h1 n) (Finsupp.mem_support_iff.mp hi)
          · have := hM n hi; have : n ≠ M := fun h => hne' (by subst h; rfl)
            simp [clearedTerm, zero_pow (by omega : M - n ≠ 0)]
      · exact fun h => absurd hmem h
    have hleM : ∀ n, .pow 2 n ∈ l.support → n + 1 ≤ M := fun n hn => by
      have := hM n hn; have : n ≠ M := fun h => Finsupp.mem_support_iff.mp hn (h ▸ hM'); omega
    have hfac : clearedPoly k p l 0 (M + 1) = clearedPoly k p l 0 M * (1 - Polynomial.X) := by
      rw [clearedPoly, clearedPoly, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi => ?_
      cases i with
      | one => simp only [clearedTerm, pow_succ]; ring
      | pow r n =>
        fin_cases r
        · simp only [clearedTerm, pow_succ]; ring
        · exact absurd (h1 n) (Finsupp.mem_support_iff.mp hi)
        · have := hleM n hi; have he : M + 1 - (n + 1) = (M - (n + 1)) + 1 := by omega
          simp only [clearedTerm, he, pow_succ]; ring
    rw [hfac] at h0; exact ih hleM (mul_one_sub_X_eq_zero_imp h0)

/-- The specialized family `specEval ∘ phiBarToMathscrR ∘ detBasisElem` is
`VPolyRing k p`-linearly independent when all arm lengths are positive. -/
theorem specEval_comp_phiBar_linearIndependent (hp : ∀ i, 0 < p i) :
    LinearIndependent (VPolyRing k p)
      (fun i => specEval k p hp (phiBarToMathscrR k p (detBasisElem k p i))) := by
  rw [linearIndependent_iff]; intro l hl
  let N := l.support.sup fun | .pow 1 n => n + 1 | _ => 0
  let M := l.support.sup fun | .pow 2 n => n + 1 | _ => 0
  have hN : ∀ n, .pow 1 n ∈ l.support → n + 1 ≤ N := fun n hn =>
    Finset.le_sup (f := fun | .pow 1 n => n + 1 | _ => 0) hn
  have hM : ∀ n, .pow 2 n ∈ l.support → n + 1 ≤ M := fun n hn =>
    Finset.le_sup (f := fun | .pow 2 n => n + 1 | _ => 0) hn
  have hsum : ∑ i ∈ l.support, algebraMap (VPolyRing k p) (SpecTarget k p) (l i) *
      specEval k p hp (phiBarToMathscrR k p (detBasisElem k p i)) = 0 := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def] using hl
  have hcleared : clearedPoly k p l N M = 0 := by
    apply specMap_injective k p
    rw [specMap_clearedPoly k p hp l hN hM, hsum, mul_zero, map_zero]
  obtain ⟨h1, h0M⟩ := clearedPoly_elim_pow1 k p l M N hN hcleared
  obtain ⟨h2, h00⟩ := clearedPoly_elim_pow2 k p l h1 M hM h0M
  apply Finsupp.ext; intro i; rw [Finsupp.zero_apply]
  cases i with
  | one =>
    by_contra hne; have hmem := Finsupp.mem_support_iff.mpr hne
    have hc := congrArg (Polynomial.lcoeff (VPolyRing k p) 0) h00
    rw [clearedPoly, map_sum, map_zero, Finset.sum_eq_single .one] at hc
    · exact hne (by simpa [clearedTerm, Polynomial.lcoeff_apply] using hc)
    · intro j hj hne'
      cases j with
      | one => exact absurd rfl hne'
      | pow r n =>
        fin_cases r
        · simp [clearedTerm, Polynomial.lcoeff_apply]
        · exact absurd (h1 n) (Finsupp.mem_support_iff.mp hj)
        · exact absurd (h2 n) (Finsupp.mem_support_iff.mp hj)
    · exact fun h => absurd hmem h
  | pow r n =>
    fin_cases r
    · by_contra hne; have hmem := Finsupp.mem_support_iff.mpr hne
      have hc := congrArg (Polynomial.lcoeff (VPolyRing k p) (n + 1)) h00
      rw [clearedPoly, map_sum, map_zero, Finset.sum_eq_single (.pow 0 n)] at hc
      · simp only [clearedTerm, Polynomial.lcoeff_apply, zero_add, pow_zero, mul_one,
          Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
        exact hne (mul_vArmProdV_pow_eq_zero k p hc)
      · intro j hj hne'
        cases j with
        | one => simp [clearedTerm, Polynomial.lcoeff_apply]
        | pow r' m =>
          fin_cases r'
          · have hnm : n + 1 ≠ m + 1 := fun h => hne' (by congr 1; omega)
            simp only [clearedTerm, Polynomial.lcoeff_apply, zero_add, pow_zero, mul_one,
              Polynomial.coeff_C_mul_X_pow, hnm, ↓reduceIte]
          · exact absurd (h1 m) (Finsupp.mem_support_iff.mp hj)
          · exact absurd (h2 m) (Finsupp.mem_support_iff.mp hj)
      · exact fun h => absurd hmem h
    · exact h1 n
    · exact h2 n

private noncomputable def specPhiBarLinearMap (hp : ∀ i, 0 < p i) :
    let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
    detQuotientRing k p →ₗ[VPolyRing k p] SpecTarget k p :=
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  { toFun := fun x => specEval k p hp (phiBarToMathscrR k p x)
    map_add' := fun _ _ => by simp
    map_smul' := fun f x => by
      simp only [Algebra.smul_def, RingHom.id_apply]
      change specEval k p hp (phiBarToMathscrR k p (vPolyToDetQuot k p f * x)) = _
      rw [map_mul, map_mul, specEval_phiBar_vPoly k p hp f] }

/-- Explicit `VPolyRing k p`-basis `{1, w₁^{n+1}, w₂^{n+1}, w₃^{n+1}}` of `detQuotientRing k p`
when all arm lengths are positive. -/
noncomputable def detBasis (hp : ∀ i, 0 < p i) :
    let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
    Module.Basis DetBasisIdx (VPolyRing k p) (detQuotientRing k p) :=
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  Module.Basis.mk (LinearIndependent.of_comp (specPhiBarLinearMap k p hp)
    (specEval_comp_phiBar_linearIndependent k p hp)) (detBasisElem_span_eq_top k p).ge

/-- `detBasis k p hp` evaluates on `DetBasisIdx` to `detBasisElem k p`. -/
@[simp] theorem detBasis_apply (hp : ∀ i, 0 < p i) (i : DetBasisIdx) :
    detBasis k p hp i = detBasisElem k p i := by
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  rw [detBasis, Module.Basis.mk_apply]

/-- Injectivity of `φ̄ : detQuotientRing k p →ₐ[k] mathscrR k p` whenever all arm lengths are
positive (`∀ i, 0 < p i`). -/
theorem phiBarToMathscrR_injective (hp : ∀ i, 0 < p i) :
    Function.Injective (phiBarToMathscrR k p) := by
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  have hcomp : Function.Injective (specPhiBarLinearMap k p hp) := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have hrep : x = Finsupp.linearCombination (VPolyRing k p) (detBasisElem k p)
        ((detBasis k p hp).repr x) := by
      rw [show detBasisElem k p = ⇑(detBasis k p hp) from
        funext fun i => (detBasis_apply k p hp i).symm]
      exact ((detBasis k p hp).linearCombination_repr x).symm
    have h0 : Finsupp.linearCombination (VPolyRing k p)
        (fun i => specEval k p hp (phiBarToMathscrR k p (detBasisElem k p i)))
        ((detBasis k p hp).repr x) = 0 := by
      have hmap := congrArg (specPhiBarLinearMap k p hp) hrep
      rw [hx, Finsupp.linearCombination_apply, Finsupp.sum, map_sum] at hmap
      simp_rw [map_smul] at hmap
      rw [Finsupp.linearCombination_apply, Finsupp.sum]
      exact hmap.symm
    have hzero := linearIndependent_iff.mp (specEval_comp_phiBar_linearIndependent k p hp) _ h0
    exact (detBasis k p hp).repr.injective (hzero.trans (map_zero _).symm)
  exact Function.Injective.of_comp hcomp

/-- `detQuotientRing k p` is a free `VPolyRing k p`-module when all arm lengths are positive. -/
theorem moduleFree_vPolyToDetQuot (hp : ∀ i, 0 < p i) :
    let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
    Module.Free (VPolyRing k p) (detQuotientRing k p) :=
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  Module.Free.of_basis (detBasis k p hp)

/-- The canonical ring homomorphism `VPolyRing k p →+* detQuotientRing k p` is flat when all
arm lengths are positive. -/
theorem ringHomFlat_vPolyToDetQuot (hp : ∀ i, 0 < p i) : (vPolyToDetQuot k p).toRingHom.Flat := by
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  have : Module.Free (VPolyRing k p) (detQuotientRing k p) := moduleFree_vPolyToDetQuot k p hp
  exact (RingHom.flat_algebraMap_iff (R := VPolyRing k p) (S := detQuotientRing k p)).mpr
    inferInstance

end FreeBasisAndInjectivity

/-! ### Freeness and Flatness over `DeltaCoordRing k p` -/
@[expose] public section DeltaMaps
open MvPolynomial
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

/-- Canonical `k`-algebra homomorphism `DeltaCoordRing k p →ₐ[k] VPolyRing k p` expressing the
deformation parameters as differences of adjacent 2-cycle variables `v_{s,j}`. -/
noncomputable def deltaToVPoly (hp : ∀ i, 0 < p i) : DeltaCoordRing k p →ₐ[k] VPolyRing k p :=
  aeval fun
    | .arm s i => X ⟨s, ⟨i.1, by omega⟩⟩ - X ⟨s, ⟨i.1 + 1, by omega⟩⟩
    | .a => X ⟨1, ⟨0, hp 1⟩⟩ - X ⟨0, ⟨0, hp 0⟩⟩
    | .b => X ⟨1, ⟨0, hp 1⟩⟩ - X ⟨2, ⟨0, hp 2⟩⟩
@[simp] theorem deltaToVPoly_X_arm (hp : ∀ i, 0 < p i) (s : Fin 3) (i : Fin (p s - 1)) :
    deltaToVPoly k p hp (X (.arm s i)) =
      X ⟨s, ⟨i.1, by omega⟩⟩ - X ⟨s, ⟨i.1 + 1, by omega⟩⟩ := by
  simp [deltaToVPoly]
@[simp] theorem deltaToVPoly_X_a (hp : ∀ i, 0 < p i) :
    deltaToVPoly k p hp (X .a) = X ⟨1, ⟨0, hp 1⟩⟩ - X ⟨0, ⟨0, hp 0⟩⟩ := by
  simp [deltaToVPoly]
@[simp] theorem deltaToVPoly_X_b (hp : ∀ i, 0 < p i) :
    deltaToVPoly k p hp (X .b) = X ⟨1, ⟨0, hp 1⟩⟩ - X ⟨2, ⟨0, hp 2⟩⟩ := by
  simp [deltaToVPoly]
/-- Canonical `k`-algebra homomorphism `DeltaCoordRing k p →ₐ[k] detQuotientRing k p`. -/
noncomputable def deltaToDetQuot (hp : ∀ i, 0 < p i) :
    DeltaCoordRing k p →ₐ[k] detQuotientRing k p :=
  (vPolyToDetQuot k p).comp (deltaToVPoly k p hp)
@[simp] theorem deltaToDetQuot_X_arm (hp : ∀ i, 0 < p i) (s : Fin 3) (i : Fin (p s - 1)) :
    deltaToDetQuot k p hp (X (.arm s i)) =
      detQuotientMk k p (vVar k p s ⟨i.1, by omega⟩) -
        detQuotientMk k p (vVar k p s ⟨i.1 + 1, by omega⟩) := by
  simp [deltaToDetQuot, vPolyToDetQuot, vPolyToDetPoly, vVar]
@[simp] theorem deltaToDetQuot_X_a (hp : ∀ i, 0 < p i) :
    deltaToDetQuot k p hp (X .a) =
      detQuotientMk k p (vVar k p 1 ⟨0, hp 1⟩) -
        detQuotientMk k p (vVar k p 0 ⟨0, hp 0⟩) := by
  simp [deltaToDetQuot, vPolyToDetQuot, vPolyToDetPoly, vVar]
@[simp] theorem deltaToDetQuot_X_b (hp : ∀ i, 0 < p i) :
    deltaToDetQuot k p hp (X .b) =
      detQuotientMk k p (vVar k p 1 ⟨0, hp 1⟩) -
        detQuotientMk k p (vVar k p 2 ⟨0, hp 2⟩) := by
  simp [deltaToDetQuot, vPolyToDetQuot, vPolyToDetPoly, vVar]
end DeltaMaps

public section DeltaFlatness
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

private noncomputable def armTopToDeltaPoly : Fin 3 → Polynomial (DeltaCoordRing k p)
  | 0 => Polynomial.X - Polynomial.C (MvPolynomial.X .a)
  | 1 => Polynomial.X
  | 2 => Polynomial.X - Polynomial.C (MvPolynomial.X .b)

private noncomputable def vPolyToDeltaPoly :
    VPolyRing k p →ₐ[k] Polynomial (DeltaCoordRing k p) :=
  MvPolynomial.aeval fun ⟨s, j⟩ => armTopToDeltaPoly k p s -
    ∑ l : Fin j.1, Polynomial.C (MvPolynomial.X (.arm s ⟨l.1, by omega⟩))

private noncomputable def deltaPolyToVPoly (hp : ∀ i, 0 < p i) :
    Polynomial (DeltaCoordRing k p) →ₐ[k] VPolyRing k p :=
  Polynomial.aevalTower (deltaToVPoly k p hp) (MvPolynomial.X ⟨1, ⟨0, hp 1⟩⟩)

/-- `k`-algebra isomorphism `VPolyRing k p ≃ₐ[k] Polynomial (DeltaCoordRing k p)` identifying
`v_{2,1}` with `X` and intertwining `deltaToVPoly` with `Polynomial.C`. -/
noncomputable def vPolyEquivDeltaPoly (hp : ∀ i, 0 < p i) :
    VPolyRing k p ≃ₐ[k] Polynomial (DeltaCoordRing k p) :=
  AlgEquiv.ofAlgHom (vPolyToDeltaPoly k p) (deltaPolyToVPoly k p hp)
    (by
      have hC : ∀ f : DeltaCoordRing k p,
          vPolyToDeltaPoly k p (deltaToVPoly k p hp f) = Polynomial.C f := by
        intro f; induction f using MvPolynomial.induction_on with
        | C c =>
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes,
            Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
        | add f g ihf ihg => rw [map_add, map_add, map_add, ihf, ihg]
        | mul_X f v ihf =>
          rw [map_mul, map_mul, map_mul, ihf]; congr 1
          cases v with
          | arm s i =>
            simp only [deltaToVPoly, vPolyToDeltaPoly, MvPolynomial.aeval_X, map_sub]
            rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring
          | a => simp [deltaToVPoly, vPolyToDeltaPoly, armTopToDeltaPoly]
          | b => simp [deltaToVPoly, vPolyToDeltaPoly, armTopToDeltaPoly]
      apply AlgHom.ext; intro q
      induction q using Polynomial.induction_on with
      | C a =>
        change vPolyToDeltaPoly k p (deltaPolyToVPoly k p hp (Polynomial.C a)) = Polynomial.C a
        simp [deltaPolyToVPoly, hC a]
      | add p₁ p₂ ih₁ ih₂ =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
      | monomial n a ih =>
        simp only [AlgHom.comp_apply, AlgHom.id_apply, map_mul] at ih ⊢
        rw [pow_succ, map_mul, map_mul, ← mul_assoc, ih, mul_assoc]
        congr 1
        simp [deltaPolyToVPoly, vPolyToDeltaPoly, armTopToDeltaPoly])
    (by
      apply MvPolynomial.algHom_ext; rintro ⟨s, j⟩
      change deltaPolyToVPoly k p hp (vPolyToDeltaPoly k p (MvPolynomial.X ⟨s, j⟩)) = _
      simp only [vPolyToDeltaPoly, MvPolynomial.aeval_X, map_sub, map_sum, deltaPolyToVPoly,
        Polynomial.aevalTower_C]
      have htop : Polynomial.aevalTower (deltaToVPoly k p hp) (MvPolynomial.X ⟨1, ⟨0, hp 1⟩⟩)
          (armTopToDeltaPoly k p s) = MvPolynomial.X ⟨s, ⟨0, hp s⟩⟩ := by
        fin_cases s <;> simp [armTopToDeltaPoly, deltaToVPoly]
      rw [htop]
      let f : ℕ → VPolyRing k p := fun m => if h : m < p s then MvPolynomial.X ⟨s, ⟨m, h⟩⟩ else 0
      have hsum : ∑ l : Fin j.1, deltaToVPoly k p hp (MvPolynomial.X (.arm s ⟨l.1, by omega⟩)) =
          ∑ l : Fin j.1, (f l.1 - f (l.1 + 1)) := Finset.sum_congr rfl fun l _ => by
        simp [deltaToVPoly, f, show l.1 < p s by omega, show l.1 + 1 < p s by omega]
      rw [hsum, sum_fin_sub_local j.1 f]; simp [f, hp s, j.isLt])

/-- `(vPolyEquivDeltaPoly k p hp).symm` sends `Polynomial.C f` to `deltaToVPoly k p hp f`. -/
@[simp] theorem vPolyEquivDeltaPoly_symm_C (hp : ∀ i, 0 < p i) (f : DeltaCoordRing k p) :
    (vPolyEquivDeltaPoly k p hp).symm (Polynomial.C f) = deltaToVPoly k p hp f := by
  simp [vPolyEquivDeltaPoly, deltaPolyToVPoly]

/-- `vPolyEquivDeltaPoly` intertwines `deltaToVPoly` with `Polynomial.C`. -/
@[simp] theorem vPolyEquivDeltaPoly_deltaToVPoly (hp : ∀ i, 0 < p i) (f : DeltaCoordRing k p) :
    vPolyEquivDeltaPoly k p hp (deltaToVPoly k p hp f) = Polynomial.C f := by
  rw [← vPolyEquivDeltaPoly_symm_C k p hp f, AlgEquiv.apply_symm_apply]

/-- `VPolyRing k p` admits an explicit `ℕ`-indexed basis over `DeltaCoordRing k p`. -/
noncomputable def vPolyDeltaBasis (hp : ∀ i, 0 < p i) :
    let _ := (deltaToVPoly k p hp).toRingHom.toAlgebra
    Module.Basis ℕ (DeltaCoordRing k p) (VPolyRing k p) :=
  let _ := (deltaToVPoly k p hp).toRingHom.toAlgebra
  let e : Polynomial (DeltaCoordRing k p) ≃ₗ[DeltaCoordRing k p] VPolyRing k p :=
    { toFun := (vPolyEquivDeltaPoly k p hp).symm
      invFun := vPolyEquivDeltaPoly k p hp
      left_inv := (vPolyEquivDeltaPoly k p hp).right_inv
      right_inv := (vPolyEquivDeltaPoly k p hp).left_inv
      map_add' := map_add _
      map_smul' := fun r q => by
        rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply]
        change (vPolyEquivDeltaPoly k p hp).symm (Polynomial.C r * q) =
          deltaToVPoly k p hp r * (vPolyEquivDeltaPoly k p hp).symm q
        rw [map_mul, vPolyEquivDeltaPoly_symm_C] }
  (Polynomial.basisMonomials (DeltaCoordRing k p)).map e

/-- The ring homomorphism `deltaToVPoly k p hp` is flat when all arm lengths are positive. -/
theorem ringHomFlat_deltaToVPoly (hp : ∀ i, 0 < p i) : (deltaToVPoly k p hp).toRingHom.Flat := by
  let _ := (deltaToVPoly k p hp).toRingHom.toAlgebra
  have : Module.Free (DeltaCoordRing k p) (VPolyRing k p) :=
    Module.Free.of_basis (vPolyDeltaBasis k p hp)
  exact (RingHom.flat_algebraMap_iff (R := DeltaCoordRing k p) (S := VPolyRing k p)).mpr
    inferInstance

/-- The ring homomorphism `deltaToDetQuot k p hp` is flat when all arm lengths are positive. -/
theorem ringHomFlat_deltaToDetQuot (hp : ∀ i, 0 < p i) :
    (deltaToDetQuot k p hp).toRingHom.Flat :=
  (ringHomFlat_deltaToVPoly k p hp).comp (ringHomFlat_vPolyToDetQuot k p hp)

/-- Explicit `(ℕ × DetBasisIdx)`-indexed basis of `detQuotientRing k p` over `DeltaCoordRing k p`
when all arm lengths are positive. -/
noncomputable def detDeltaBasis (hp : ∀ i, 0 < p i) :
    let _ := (deltaToDetQuot k p hp).toRingHom.toAlgebra
    Module.Basis (ℕ × DetBasisIdx) (DeltaCoordRing k p) (detQuotientRing k p) :=
  let _ := (deltaToVPoly k p hp).toRingHom.toAlgebra
  let _ := (vPolyToDetQuot k p).toRingHom.toAlgebra
  let _ := (deltaToDetQuot k p hp).toRingHom.toAlgebra
  let _ : IsScalarTower (DeltaCoordRing k p) (VPolyRing k p) (detQuotientRing k p) :=
    IsScalarTower.of_algebraMap_eq' rfl
  (vPolyDeltaBasis k p hp).smulTower (detBasis k p hp)

/-- `detQuotientRing k p` is a free `DeltaCoordRing k p`-module when all arm lengths are
positive. -/
theorem moduleFree_deltaToDetQuot (hp : ∀ i, 0 < p i) :
    let _ := (deltaToDetQuot k p hp).toRingHom.toAlgebra
    Module.Free (DeltaCoordRing k p) (detQuotientRing k p) :=
  let _ := (deltaToDetQuot k p hp).toRingHom.toAlgebra
  Module.Free.of_basis (detDeltaBasis k p hp)

end DeltaFlatness

/-! ### Section 1.2 Determinantal Surface Singularity `R` (Fiber over `0 ∈ Δ`) -/
@[expose] public section DeterminantalSurfaceDefs
open MvPolynomial
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

/-- The `2 × 3` matrix defining the determinantal surface singularity `R` in variables
`0 = v, 1 = w₁, 2 = w₂, 3 = w₃`. -/
noncomputable def detSurfaceMatrix : Matrix (Fin 2) (Fin 3) (MvPolynomial (Fin 4) k) :=
  Matrix.of fun r c => match r, c with
    | 0, 0 => X 2 | 0, 1 => X 3 | 0, 2 => X 0 ^ p 1
    | 1, 0 => X 0 ^ p 0 | 1, 1 => X 3 + X 0 ^ p 2 | 1, 2 => X 1
/-- Set of all `2 × 2` minors of `detSurfaceMatrix k p`. -/
noncomputable def detSurfaceMinorSet : Set (MvPolynomial (Fin 4) k) :=
  { f | ∃ c₁ c₂ : Fin 3, c₁ < c₂ ∧
      f = Matrix.det ((detSurfaceMatrix k p).submatrix id ![c₁, c₂]) }
/-- Defining ideal of the determinantal surface singularity `R` in `k[v, w₁, w₂, w₃]`. -/
noncomputable def detSurfaceIdeal : Ideal (MvPolynomial (Fin 4) k) :=
  Ideal.span (detSurfaceMinorSet k p)
/-- Coordinate ring `R = k[v, w₁, w₂, w₃] / ⟨2 × 2 minors⟩` of the determinantal surface
singularity. -/
abbrev detSurfaceRing : Type u := MvPolynomial (Fin 4) k ⧸ detSurfaceIdeal k p
end DeterminantalSurfaceDefs

public section DeterminantalSurfaceFiber
variable (k : Type u) [CommRing k] (p : Fin 3 → ℕ)

private noncomputable abbrev fiberZeroIdeal (hp : ∀ i, 0 < p i) : Ideal (detQuotientRing k p) :=
  Ideal.map (deltaToDetQuot k p hp).toRingHom
    (RingHom.ker (deltaEvalHom k (0 : DeformParams k p)).toRingHom)

private noncomputable def detPolyToSurfacePoly :
    MvPolynomial (DetPolyVar p) k →ₐ[k] MvPolynomial (Fin 4) k :=
  MvPolynomial.aeval fun
    | .inl 0 => MvPolynomial.X 1 | .inl 1 => MvPolynomial.X 2
    | .inl 2 => MvPolynomial.X 3 | .inr _ => MvPolynomial.X 0

private theorem detPolyToSurfacePoly_vArmProd (s : Fin 3) :
    detPolyToSurfacePoly k p (vArmProd k p s) = MvPolynomial.X 0 ^ p s := by
  simp [detPolyToSurfacePoly, vArmProd, vVar]

private theorem detPolyToSurfacePoly_matrix (r : Fin 2) (c : Fin 3) :
    detPolyToSurfacePoly k p (detMatrix k p r c) = detSurfaceMatrix k p r c := by
  fin_cases r <;> fin_cases c
  all_goals simp only [detMatrix, detSurfaceMatrix, Matrix.of_apply, map_add,
    detPolyToSurfacePoly_vArmProd]
  all_goals simp [detPolyToSurfacePoly, wVar]

private theorem detPolyToSurfacePoly_minor_mem (f : MvPolynomial (DetPolyVar p) k)
    (hf : f ∈ detMinorIdeal k p) : detPolyToSurfacePoly k p f ∈ detSurfaceIdeal k p := by
  have hle : detMinorIdeal k p ≤
      Ideal.comap (detPolyToSurfacePoly k p).toRingHom (detSurfaceIdeal k p) := by
    rw [detMinorIdeal, Ideal.span_le]; rintro _ ⟨c₁, c₂, hlt, rfl⟩
    change detPolyToSurfacePoly k p (Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂])) ∈
      detSurfaceIdeal k p
    have hdet : detPolyToSurfacePoly k p (Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂])) =
        Matrix.det ((detSurfaceMatrix k p).submatrix id ![c₁, c₂]) := by
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, map_sub, map_mul,
        detPolyToSurfacePoly_matrix]
    rw [hdet]; exact Ideal.subset_span ⟨c₁, c₂, hlt, rfl⟩
  exact hle hf

private theorem detPolyToSurfacePoly_deltaToVPoly (hp : ∀ i, 0 < p i) (f : DeltaCoordRing k p) :
    detPolyToSurfacePoly k p (vPolyToDetPoly k p (deltaToVPoly k p hp f)) =
      MvPolynomial.C (deltaEvalHom k (0 : DeformParams k p) f) := by
  have hhom : (detPolyToSurfacePoly k p).comp ((vPolyToDetPoly k p).comp (deltaToVPoly k p hp)) =
      (Algebra.ofId k (MvPolynomial (Fin 4) k)).comp (deltaEvalHom k (0 : DeformParams k p)) := by
    apply MvPolynomial.algHom_ext; intro v
    have h0 : deltaEvalHom k (0 : DeformParams k p) (MvPolynomial.X v) = 0 := by
      cases v <;> exact MvPolynomial.aeval_X _ _
    cases v with
    | arm s i => simp [detPolyToSurfacePoly, vPolyToDetPoly, deltaToVPoly, h0]
    | a => simp [detPolyToSurfacePoly, vPolyToDetPoly, deltaToVPoly, h0]
    | b => simp [detPolyToSurfacePoly, vPolyToDetPoly, deltaToVPoly, h0]
  exact DFunLike.congr_fun hhom f

private theorem vVar_eq_in_fiberAtZero (hp : ∀ i, 0 < p i) (s : Fin 3) (j : Fin (p s)) :
    Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp) (detQuotientMk k p (vVar k p s j)) =
      Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp)
        (detQuotientMk k p (vVar k p 1 ⟨0, hp 1⟩)) := by
  have hXzero : ∀ v : DeltaFreeVar p,
      Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp) (deltaToDetQuot k p hp (MvPolynomial.X v)) =
        0 := fun v => by
    have hmem : MvPolynomial.X v ∈
        RingHom.ker (deltaEvalHom k (0 : DeformParams k p)).toRingHom := by
      change deltaEvalHom k (0 : DeformParams k p) (MvPolynomial.X v) = 0
      cases v <;> exact MvPolynomial.aeval_X _ _
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_map_of_mem _ hmem)
  have harm : ∀ (n : ℕ) (hn : n < p s),
      Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp) (detQuotientMk k p (vVar k p s ⟨n, hn⟩)) =
        Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp)
          (detQuotientMk k p (vVar k p s ⟨0, hp s⟩)) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; have hstep := hXzero (.arm s ⟨n, by omega⟩)
      simp only [deltaToDetQuot, AlgHom.comp_apply, deltaToVPoly, MvPolynomial.aeval_X, map_sub,
        vPolyToDetQuot, vPolyToDetPoly, MvPolynomial.rename_X, sub_eq_zero] at hstep
      exact hstep.symm.trans (ih (by omega))
  have htop : Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp)
        (detQuotientMk k p (vVar k p s ⟨0, hp s⟩)) =
      Ideal.Quotient.mkₐ k (fiberZeroIdeal k p hp)
        (detQuotientMk k p (vVar k p 1 ⟨0, hp 1⟩)) := by
    fin_cases s
    · have ha := hXzero .a
      simp only [deltaToDetQuot, AlgHom.comp_apply, deltaToVPoly, MvPolynomial.aeval_X, map_sub,
        vPolyToDetQuot, vPolyToDetPoly, MvPolynomial.rename_X, sub_eq_zero] at ha
      exact ha.symm
    · rfl
    · have hb := hXzero .b
      simp only [deltaToDetQuot, AlgHom.comp_apply, deltaToVPoly, MvPolynomial.aeval_X, map_sub,
        vPolyToDetQuot, vPolyToDetPoly, MvPolynomial.rename_X, sub_eq_zero] at hb
      exact hb.symm
  exact (harm j.1 j.isLt).trans htop

/-- The fiber of `detQuotientRing k p` above `0 ∈ Δ` is `k`-algebra isomorphic to the
determinantal surface singularity `detSurfaceRing k p`. -/
noncomputable def detQuotientRing_fiberAtZero_equiv_detSurfaceRing (hp : ∀ i, 0 < p i) :
    (detQuotientRing k p ⧸
      Ideal.map (deltaToDetQuot k p hp).toRingHom
        (RingHom.ker (deltaEvalHom k (0 : DeformParams k p)).toRingHom)) ≃ₐ[k]
      detSurfaceRing k p :=
  let J₀ := fiberZeroIdeal k p hp
  let π := (Ideal.Quotient.mkₐ k J₀).comp (detQuotientMk k p)
  let toSurfFromDet : detQuotientRing k p →ₐ[k] detSurfaceRing k p :=
    Ideal.Quotient.liftₐ (detMinorIdeal k p)
      ((Ideal.Quotient.mkₐ k (detSurfaceIdeal k p)).comp (detPolyToSurfacePoly k p))
      fun f hf => (Ideal.Quotient.eq_zero_iff_mem).mpr (detPolyToSurfacePoly_minor_mem k p f hf)
  let fwd : (detQuotientRing k p ⧸ J₀) →ₐ[k] detSurfaceRing k p :=
    Ideal.Quotient.liftₐ J₀ toSurfFromDet fun x hx => by
      change x ∈ RingHom.ker toSurfFromDet.toRingHom
      refine (Ideal.map_le_iff_le_comap.mpr ?_) hx; intro f hf
      change Ideal.Quotient.mkₐ k (detSurfaceIdeal k p)
        (detPolyToSurfacePoly k p (vPolyToDetPoly k p (deltaToVPoly k p hp f))) = 0
      rw [detPolyToSurfacePoly_deltaToVPoly k p hp f,
        show deltaEvalHom k (0 : DeformParams k p) f = 0 from hf, map_zero, map_zero]
  let surfPolyToFiber : MvPolynomial (Fin 4) k →ₐ[k] (detQuotientRing k p ⧸ J₀) :=
    MvPolynomial.aeval fun
      | 0 => π (vVar k p 1 ⟨0, hp 1⟩)
      | 1 => π (wVar k p 0) | 2 => π (wVar k p 1) | 3 => π (wVar k p 2)
  let bwd : detSurfaceRing k p →ₐ[k] (detQuotientRing k p ⧸ J₀) :=
    Ideal.Quotient.liftₐ (detSurfaceIdeal k p) surfPolyToFiber fun f hf => by
      change f ∈ RingHom.ker surfPolyToFiber.toRingHom
      refine (Ideal.span_le.mpr ?_) hf; rintro _ ⟨c₁, c₂, hlt, rfl⟩
      change surfPolyToFiber (Matrix.det ((detSurfaceMatrix k p).submatrix id ![c₁, c₂])) = 0
      have hv : ∀ s : Fin 3, surfPolyToFiber (MvPolynomial.X 0 ^ p s) = π (vArmProd k p s) :=
        fun s => by
          rw [vArmProd, map_prod, map_pow]
          have h1 : ∀ j : Fin (p s), π (vVar k p s j) = surfPolyToFiber (MvPolynomial.X 0) :=
            fun j => by
              rw [show π (vVar k p s j) = Ideal.Quotient.mkₐ k J₀ (detQuotientMk k p
                (vVar k p s j)) from rfl, vVar_eq_in_fiberAtZero k p hp s j]
              simp [surfPolyToFiber, π]; rfl
          simp [h1]
      have hmat : ∀ r c, surfPolyToFiber (detSurfaceMatrix k p r c) = π (detMatrix k p r c) := by
        intro r c; fin_cases r <;> fin_cases c
        all_goals simp only [detSurfaceMatrix, detMatrix, Matrix.of_apply, map_add, hv]
        all_goals simp [surfPolyToFiber]
      simp only [Matrix.det_fin_two, Matrix.submatrix_apply, id_eq, map_sub, map_mul, hmat]
      rw [← map_mul, ← map_mul, ← map_sub]
      have hdet : detMatrix k p 0 (![c₁, c₂] 0) * detMatrix k p 1 (![c₁, c₂] 1) -
          detMatrix k p 0 (![c₁, c₂] 1) * detMatrix k p 1 (![c₁, c₂] 0) =
          Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂]) := by
        simp [Matrix.det_fin_two]
      rw [hdet]
      change Ideal.Quotient.mkₐ k J₀
        (detQuotientMk k p (Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂]))) = 0
      rw [show detQuotientMk k p (Matrix.det ((detMatrix k p).submatrix id ![c₁, c₂])) = 0 from
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span ⟨c₁, c₂, hlt, rfl⟩), map_zero]
  have hfwd : ∀ f, fwd (π f) =
      Ideal.Quotient.mkₐ k (detSurfaceIdeal k p) (detPolyToSurfacePoly k p f) := fun _ => rfl
  have hbwd : ∀ g, bwd (Ideal.Quotient.mkₐ k (detSurfaceIdeal k p) g) = surfPolyToFiber g :=
    fun _ => rfl
  AlgEquiv.ofAlgHom fwd bwd
    (by
      apply Ideal.Quotient.algHom_ext; apply MvPolynomial.algHom_ext; intro i
      change fwd (bwd (Ideal.Quotient.mkₐ k (detSurfaceIdeal k p) (MvPolynomial.X i))) =
        Ideal.Quotient.mkₐ k (detSurfaceIdeal k p) (MvPolynomial.X i)
      rw [hbwd]
      fin_cases i
      · simp only [surfPolyToFiber, Fin.zero_eta, MvPolynomial.aeval_X]
        rw [hfwd]; simp [detPolyToSurfacePoly, vVar]
      · simp only [surfPolyToFiber, Fin.mk_one, MvPolynomial.aeval_X]
        rw [hfwd]; simp [detPolyToSurfacePoly, wVar]
      · simp only [surfPolyToFiber, Fin.reduceFinMk, MvPolynomial.aeval_X]
        rw [hfwd]; simp [detPolyToSurfacePoly, wVar]
      · simp only [surfPolyToFiber, Fin.reduceFinMk, MvPolynomial.aeval_X]
        rw [hfwd]; simp [detPolyToSurfacePoly, wVar])
    (by
      apply Ideal.Quotient.algHom_ext; apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext; intro x
      change bwd (fwd (π (MvPolynomial.X x))) = π (MvPolynomial.X x)
      rw [hfwd, hbwd]
      rcases x with r | ⟨s, j⟩
      · fin_cases r
        · simp [detPolyToSurfacePoly, surfPolyToFiber, wVar]
        · simp [detPolyToSurfacePoly, surfPolyToFiber, wVar]
        · simp [detPolyToSurfacePoly, surfPolyToFiber, wVar]
      · simp only [detPolyToSurfacePoly, MvPolynomial.aeval_X, surfPolyToFiber]
        exact (vVar_eq_in_fiberAtZero k p hp s j).symm)

end DeterminantalSurfaceFiber

end Papers.arxiv_2309_02982
