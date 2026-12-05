module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mordant, "A note on the
   semistability of singular projective hypersurfaces", arXiv:2312.09774,
   https://arxiv.org/abs/2312.09774, DOI: https://doi.org/10.1007/s00209-024-03472-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.BrillNoetherModuli.BlockHilbertMumford
public import PaperLib.AlgebraicGeometry.GIT.HilbertMumford
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.MvPolynomial.LinearSubst

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort

/-!
# $\alpha$-Degree, Coordinate Weight Sorting, and GIT Orbit Definitions

This module formalizes Definition 2.1, coordinate weight sorting, and the GIT (semi)stability
definitions and necessity direction of Proposition 2.2 from Thomas Mordant, *A note on the
semistability of singular projective hypersurfaces* (`arXiv:2312.09774`):

1. **$\alpha$-degree of monomials and nonzero polynomials**:
   `alphaMonomialDeg` and `alphaDeg`, bridged directly to `AlgebraicGeometry.mumfordMaxWeight`,
   together with coordinate-permutation sorting so that $\alpha_0 \le \dots \le \alpha_N$.
2. **GIT semistability and stability under $\mathrm{SL}_{N+1}(k)$**:
   `slOrbit`, `slOrbitClosure`, `slStabilizer`, `IsGITSemistable`, `IsGITStable`, and the
   one-parameter subgroup necessity theorems `IsGITSemistable.forall_alphaDeg_nonneg` and
   `IsGITStable.forall_alphaDeg_pos`.

## Main declarations

* `Papers.arxiv_2312_09774.alphaMonomialDeg`, `Papers.arxiv_2312_09774.alphaDeg`,
  `Papers.arxiv_2312_09774.alphaDeg_eq_mumfordMaxWeight`,
  `Papers.arxiv_2312_09774.le_alphaDeg_of_coeff_ne_zero`,
  `Papers.arxiv_2312_09774.exists_coeff_ne_zero_alphaDeg_eq`,
  `Papers.arxiv_2312_09774.exists_monotone_alphaDeg_eq`.
* `Papers.arxiv_2312_09774.slOrbit`, `Papers.arxiv_2312_09774.slOrbitClosure`,
  `Papers.arxiv_2312_09774.slStabilizer`, `Papers.arxiv_2312_09774.IsGITSemistable`,
  `Papers.arxiv_2312_09774.IsGITStable`.
* `Papers.arxiv_2312_09774.IsGITSemistable.forall_alphaDeg_nonneg`,
  `Papers.arxiv_2312_09774.IsGITStable.forall_alphaDeg_pos`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{secHM}`:
  * `\label{alpha degree}`: `alphaMonomialDeg`, `alphaDeg`, `alphaDeg_eq_mumfordMaxWeight`.
  * `\label{degree and HM}` (necessity direction):
    `IsGITSemistable.forall_alphaDeg_nonneg`, `IsGITStable.forall_alphaDeg_pos`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. $\alpha$-Degree of Monomials and Nonzero Polynomials -/

section AlphaDegree

variable {N : ℕ}

/-- The $\alpha$-degree $\deg_\alpha X^m = \sum_{i=0}^N m_i \alpha_i$ of a monomial exponent
`m : Fin (N + 1) →₀ ℕ` with respect to an integer weight vector `α : Fin (N + 1) → ℤ`. -/
def alphaMonomialDeg (α : Fin (N + 1) → ℤ) (m : Fin (N + 1) →₀ ℕ) : ℤ :=
  ∑ i : Fin (N + 1), (m i : ℤ) * α i

/-- Definitional unfolding of `alphaMonomialDeg`. -/
theorem alphaMonomialDeg_def (α : Fin (N + 1) → ℤ) (m : Fin (N + 1) →₀ ℕ) :
    alphaMonomialDeg α m = ∑ i : Fin (N + 1), (m i : ℤ) * α i := rfl

@[simp, grind =]
theorem alphaMonomialDeg_zero (α : Fin (N + 1) → ℤ) :
    alphaMonomialDeg α 0 = 0 := by
  simp [alphaMonomialDeg]

@[simp, grind =]
theorem alphaMonomialDeg_single (α : Fin (N + 1) → ℤ) (i : Fin (N + 1)) (a : ℕ) :
    alphaMonomialDeg α (Finsupp.single i a) = (a : ℤ) * α i := by
  classical
  simp [alphaMonomialDeg, Finsupp.single_apply]

@[simp, grind =]
theorem alphaMonomialDeg_add (α : Fin (N + 1) → ℤ) (m₁ m₂ : Fin (N + 1) →₀ ℕ) :
    alphaMonomialDeg α (m₁ + m₂) = alphaMonomialDeg α m₁ + alphaMonomialDeg α m₂ := by
  simp only [alphaMonomialDeg, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul,
    Finset.sum_add_distrib]

/-- Permuting the variables in `m` along `σ` matches permuting the weight vector `α`. -/
theorem alphaMonomialDeg_equivMapDomain (α : Fin (N + 1) → ℤ) (σ : Equiv.Perm (Fin (N + 1)))
    (m : Fin (N + 1) →₀ ℕ) :
    alphaMonomialDeg α (m.equivMapDomain σ) = alphaMonomialDeg (α ∘ σ) m := by
  simp only [alphaMonomialDeg, Finsupp.equivMapDomain_apply, Function.comp_apply]
  refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
  simp

/-- The $\alpha$-degree $\deg_\alpha F = \max_{\lambda_m \ne 0} \deg_\alpha X^m$ of a nonzero
polynomial `F : MvPolynomial (Fin (N + 1)) k`, defined via `AlgebraicGeometry.mumfordMaxWeight`. -/
def alphaDeg {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0) : ℤ :=
  AlgebraicGeometry.mumfordMaxWeight (fun m β ↦ alphaMonomialDeg β m) F.support
    (MvPolynomial.support_nonempty.mpr hF) α

/-- `alphaDeg` coincides with `AlgebraicGeometry.mumfordMaxWeight` on `F.support`. -/
theorem alphaDeg_eq_mumfordMaxWeight {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0) :
    alphaDeg α F hF =
      AlgebraicGeometry.mumfordMaxWeight (fun m β ↦ alphaMonomialDeg β m) F.support
        (MvPolynomial.support_nonempty.mpr hF) α := rfl

/-- Every monomial appearing in `F` with nonzero coefficient has $\alpha$-degree at most
`alphaDeg α F hF`. -/
theorem le_alphaDeg_of_coeff_ne_zero {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F ≠ 0) {m : Fin (N + 1) →₀ ℕ}
    (hm : F.coeff m ≠ 0) :
    alphaMonomialDeg α m ≤ alphaDeg α F hF :=
  AlgebraicGeometry.le_mumfordMaxWeight_of_mem (fun m β ↦ alphaMonomialDeg β m) _ α
    (MvPolynomial.mem_support_iff.mpr hm)

/-- Some monomial appearing in `F` with nonzero coefficient attains `alphaDeg α F hF`. -/
theorem exists_coeff_ne_zero_alphaDeg_eq {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0) :
    ∃ m : Fin (N + 1) →₀ ℕ, F.coeff m ≠ 0 ∧ alphaDeg α F hF = alphaMonomialDeg α m := by
  obtain ⟨m, hm, heq⟩ :=
    AlgebraicGeometry.exists_mem_mumfordMaxWeight_eq (fun m β ↦ alphaMonomialDeg β m) F.support
      (MvPolynomial.support_nonempty.mpr hF) α
  exact ⟨m, MvPolynomial.mem_support_iff.mp hm, heq⟩

/-- Upper-bound characterization of `alphaDeg α F hF`. -/
theorem alphaDeg_le_iff {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0) {c : ℤ} :
    alphaDeg α F hF ≤ c ↔ ∀ m : Fin (N + 1) →₀ ℕ, F.coeff m ≠ 0 → alphaMonomialDeg α m ≤ c := by
  rw [alphaDeg_eq_mumfordMaxWeight, AlgebraicGeometry.mumfordMaxWeight_le_iff]
  simp only [MvPolynomial.mem_support_iff]

/-- Strict lower-bound characterization of `alphaDeg α F hF`. -/
theorem lt_alphaDeg_iff {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) (hF : F ≠ 0) {c : ℤ} :
    c < alphaDeg α F hF ↔ ∃ m : Fin (N + 1) →₀ ℕ, F.coeff m ≠ 0 ∧ c < alphaMonomialDeg α m := by
  rw [alphaDeg_eq_mumfordMaxWeight, AlgebraicGeometry.lt_mumfordMaxWeight_iff]
  simp only [MvPolynomial.mem_support_iff]

/-- Proof-irrelevance for `alphaDeg` with respect to `hF : F ≠ 0`. -/
theorem alphaDeg_congr {k : Type*} [CommSemiring k] (α : Fin (N + 1) → ℤ)
    {F : MvPolynomial (Fin (N + 1)) k} (hF₁ hF₂ : F ≠ 0) :
    alphaDeg α F hF₁ = alphaDeg α F hF₂ := rfl

end AlphaDegree

/-! ### 2. Linear Coordinate Substitutions and Weight Sorting -/

section LinearActionAndSorting

variable {N : ℕ}

/-- Linear substitution of a nonzero polynomial by an invertible matrix remains nonzero. -/
theorem linearSubst_ne_zero {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) {F : MvPolynomial (Fin (N + 1)) k} (hF : F ≠ 0) :
    MvPolynomial.linearSubst g.val F ≠ 0 := by
  intro hzero
  apply hF
  have hcomp : MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.linearSubst g.val F) = F := by
    rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
    have hmul : g.val * g⁻¹.val = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  rw [hzero, map_zero] at hcomp
  exact hcomp.symm

/-- The permutation matrix `permGL k σ : GL (Fin (N + 1)) k` with `(permGL k σ).val i j = 1`
iff `σ i = j`. -/
def permGL (k : Type*) [CommRing k] (σ : Equiv.Perm (Fin (N + 1))) : GL (Fin (N + 1)) k where
  val := Matrix.of fun i j ↦ if σ i = j then 1 else 0
  inv := Matrix.of fun i j ↦ if σ⁻¹ i = j then 1 else 0
  val_inv := by
    classical
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  inv_val := by
    classical
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · intro x _ hx
      rw [ite_eq_right hx.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

@[simp]
theorem permGL_val_apply (k : Type*) [CommRing k] (σ : Equiv.Perm (Fin (N + 1)))
    (i j : Fin (N + 1)) :
    (permGL k σ).val i j = if σ i = j then 1 else 0 := rfl

/-- Applying `linearSubst (permGL k σ).val` reindexes variables via `MvPolynomial.rename σ`. -/
theorem linearSubst_permGL {k : Type*} [CommRing k] (σ : Equiv.Perm (Fin (N + 1)))
    (F : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.linearSubst (permGL k σ).val F = MvPolynomial.rename σ F := by
  classical
  suffices MvPolynomial.linearSubst (permGL k σ).val = MvPolynomial.rename σ from
    AlgHom.congr_fun this F
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.linearSubst_X, MvPolynomial.rename_X]
  simp only [permGL_val_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Reindexing variables by `σ` changes `alphaDeg α` to `alphaDeg (α ∘ σ)`. -/
theorem alphaDeg_rename {k : Type*} [CommRing k] (α : Fin (N + 1) → ℤ)
    (σ : Equiv.Perm (Fin (N + 1))) {F : MvPolynomial (Fin (N + 1)) k} (hF : F ≠ 0) :
    alphaDeg α (MvPolynomial.rename σ F)
      (fun h ↦ hF (MvPolynomial.rename_injective σ σ.injective (h.trans (map_zero _).symm))) =
      alphaDeg (α ∘ σ) F hF := by
  classical
  refine le_antisymm ?_ ?_
  · rw [alphaDeg_le_iff]
    intro m hm
    have hnot : ¬ ∀ m₀ : Fin (N + 1) →₀ ℕ, m₀.mapDomain σ = m → F.coeff m₀ = 0 := by
      intro hall
      exact hm (MvPolynomial.coeff_rename_eq_zero σ F m hall)
    push Not at hnot
    obtain ⟨m₀, rfl, hm₀⟩ := hnot
    rw [← Finsupp.equivMapDomain_eq_mapDomain, alphaMonomialDeg_equivMapDomain]
    exact le_alphaDeg_of_coeff_ne_zero (α ∘ σ) hF hm₀
  · rw [alphaDeg_le_iff]
    intro m hm
    have hcoeff : (MvPolynomial.rename σ F).coeff (m.equivMapDomain σ) ≠ 0 := by
      rw [Finsupp.equivMapDomain_eq_mapDomain, MvPolynomial.coeff_rename_mapDomain σ σ.injective]
      exact hm
    rw [← alphaMonomialDeg_equivMapDomain]
    exact le_alphaDeg_of_coeff_ne_zero α _ hcoeff

/-- Sorting weights in nondecreasing order: for any `α : Fin (N + 1) → ℤ` and `g : GL`, there
exists `g' : GL` and `α'` with `Monotone α'`, `α' ≠ 0` when `α ≠ 0`, `∑ i, α' i = ∑ i, α i`,
and matching `alphaDeg`. -/
theorem exists_monotone_alphaDeg_eq {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (F : MvPolynomial (Fin (N + 1)) k) :
    ∃ (g' : GL (Fin (N + 1)) k) (α' : Fin (N + 1) → ℤ),
      Monotone α' ∧ (α ≠ 0 → α' ≠ 0) ∧ (∑ i, α' i = ∑ i, α i) ∧
      ∀ (hg : MvPolynomial.linearSubst g.val F ≠ 0)
        (hg' : MvPolynomial.linearSubst g'.val F ≠ 0),
        alphaDeg α' (MvPolynomial.linearSubst g'.val F) hg' =
          alphaDeg α (MvPolynomial.linearSubst g.val F) hg := by
  let σ : Equiv.Perm (Fin (N + 1)) := Tuple.sort α
  refine ⟨g * permGL k σ.symm, α ∘ σ, Tuple.monotone_sort α, ?_, ?_, ?_⟩
  · intro hα hα'
    apply hα
    ext i
    have hi := congrFun hα' (σ.symm i)
    simpa using hi
  · exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
  · intro hg hg'
    have hcomp : MvPolynomial.linearSubst (g * permGL k σ.symm).val F =
        MvPolynomial.rename σ.symm (MvPolynomial.linearSubst g.val F) := by
      rw [Matrix.GeneralLinearGroup.coe_mul, MvPolynomial.linearSubst_mul, AlgHom.comp_apply,
        linearSubst_permGL]
    have h1 := alphaDeg_rename (α ∘ σ) σ.symm hg
    have hα_eq : (α ∘ σ) ∘ σ.symm = α := by
      ext i; simp
    rw [hα_eq] at h1
    simp_rw [hcomp]
    exact h1

end LinearActionAndSorting

/-! ### 3. GIT (Semi)Stability under $\mathrm{SL}_{N+1}(k)$ and Necessity Direction -/

section HilbertMumford

variable {N : ℕ}

/-- Monomial index subtype for degree-`d` homogeneous forms in `N + 1` variables. -/
abbrev HomMonomial (N d : ℕ) : Type :=
  { m : Fin (N + 1) →₀ ℕ // m.degree = d }

/-- Coordinate vector of coefficients of degree-`d` monomials of `F`. -/
def homCoeffVec {k : Type*} [CommSemiring k] (d : ℕ) (F : MvPolynomial (Fin (N + 1)) k) :
    HomMonomial N d → k :=
  fun m ↦ F.coeff m.1

/-- Definitional unfolding of `homCoeffVec`. -/
theorem homCoeffVec_def {k : Type*} [CommSemiring k] (d : ℕ) (F : MvPolynomial (Fin (N + 1)) k)
    (m : HomMonomial N d) :
    homCoeffVec d F m = F.coeff m.1 := rfl

/-- Two homogeneous polynomials of degree `d` with the same `homCoeffVec` are equal. -/
theorem eq_of_homCoeffVec_eq {k : Type*} [CommSemiring k] {d : ℕ}
    {F G : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hG : G.IsHomogeneous d)
    (h : homCoeffVec d F = homCoeffVec d G) : F = G := by
  ext m
  by_cases hm : m.degree = d
  · exact congrFun h ⟨m, hm⟩
  · rw [hF.coeff_eq_zero hm, hG.coeff_eq_zero hm]

/-- The $\mathrm{SL}_{N+1}(k)$-orbit of `F` under linear change of variables `linearSubst h.val F`.
-/
def slOrbit {k : Type*} [CommRing k] (F : MvPolynomial (Fin (N + 1)) k) :
    Set (MvPolynomial (Fin (N + 1)) k) :=
  { G | ∃ h : GL (Fin (N + 1)) k, h.val.det = 1 ∧ MvPolynomial.linearSubst h.val F = G }

/-- The Zariski closure of `slOrbit F` inside the space of degree-`d` homogeneous forms. -/
def slOrbitClosure {k : Type*} [CommRing k] (d : ℕ) (F : MvPolynomial (Fin (N + 1)) k) :
    Set (MvPolynomial (Fin (N + 1)) k) :=
  { G | G.IsHomogeneous d ∧
    ∀ P : MvPolynomial (HomMonomial N d) k,
      (∀ H ∈ slOrbit F, MvPolynomial.eval (homCoeffVec d H) P = 0) →
      MvPolynomial.eval (homCoeffVec d G) P = 0 }

/-- The stabilizer subgroup of `F` inside $\mathrm{SL}_{N+1}(k)$. -/
def slStabilizer {k : Type*} [CommRing k] (F : MvPolynomial (Fin (N + 1)) k) :
    Set (GL (Fin (N + 1)) k) :=
  { h | h.val.det = 1 ∧ MvPolynomial.linearSubst h.val F = F }

/-- A nonzero homogeneous polynomial `F` of degree `d` is **GIT semistable** under
$\mathrm{SL}_{N+1}(k)$ if `0` does not lie in the Zariski closure of its
$\mathrm{SL}_{N+1}(k)$-orbit. -/
def IsGITSemistable {k : Type*} [CommRing k] (d : ℕ) (F : MvPolynomial (Fin (N + 1)) k) : Prop :=
  F.IsHomogeneous d ∧ F ≠ 0 ∧ (0 : MvPolynomial (Fin (N + 1)) k) ∉ slOrbitClosure d F

/-- A nonzero homogeneous polynomial `F` of degree `d` is **GIT stable** under
$\mathrm{SL}_{N+1}(k)$ if its $\mathrm{SL}_{N+1}(k)$-orbit is Zariski-closed in the space of
degree-`d` forms and its $\mathrm{SL}_{N+1}(k)$-stabilizer is finite. -/
def IsGITStable {k : Type*} [CommRing k] (d : ℕ) (F : MvPolynomial (Fin (N + 1)) k) : Prop :=
  F.IsHomogeneous d ∧ F ≠ 0 ∧
    (∀ G ∈ slOrbitClosure d F, G ∈ slOrbit F) ∧ (slStabilizer F).Finite

/-- Every GIT stable form is GIT semistable. -/
theorem IsGITStable.isGITSemistable {k : Type*} [CommRing k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (h : IsGITStable d F) : IsGITSemistable d F := by
  refine ⟨h.1, h.2.1, fun h0 ↦ ?_⟩
  obtain ⟨g, _, hg⟩ := h.2.2.1 0 h0
  exact linearSubst_ne_zero g h.2.1 hg

section ForwardHM

open TauCeti.AlgebraicGeometry.KempfFlag

private noncomputable def onePSConjugate {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (s : kˣ) : GL (Fin (N + 1)) k :=
  g * glDiagonal (fun i ↦ s ^ (-α i)) * g⁻¹

private theorem det_onePSConjugate {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (hsum : ∑ i, α i = 0) (s : kˣ) :
    (onePSConjugate g α s).val.det = 1 := by
  have hdiag : (glDiagonal (fun i : Fin (N + 1) ↦ s ^ (-α i))).val.det = 1 := by
    rw [glDiagonal_val, Matrix.det_diagonal]
    have hprod : (∏ i : Fin (N + 1), (((s ^ (-α i) : kˣ) : k))) = 1 := by
      have hzpow : ∀ (T : Finset (Fin (N + 1))),
          (∏ i ∈ T, (((s ^ (-α i) : kˣ) : k))) = (((s ^ (∑ i ∈ T, (-α i)) : kˣ) : k)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add, Units.val_mul]
      rw [hzpow Finset.univ, Finset.sum_neg_distrib, hsum, neg_zero, zpow_zero, Units.val_one]
    exact hprod
  simp only [onePSConjugate, Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul, hdiag, mul_one]
  rw [mul_comm (g.val.det), ← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul,
    inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]

private theorem linearSubst_onePSConjugate {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (s : kˣ)
    (F : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.linearSubst (onePSConjugate g α s).val F =
      MvPolynomial.linearSubst g⁻¹.val
        (MvPolynomial.linearSubst (glDiagonal (fun i ↦ s ^ (-α i))).val
          (MvPolynomial.linearSubst g.val F)) := by
  simp only [onePSConjugate, Matrix.GeneralLinearGroup.coe_mul, MvPolynomial.linearSubst_mul,
    AlgHom.comp_apply]

/-- Applying a diagonal matrix `glDiagonal t` scales each monomial `X^m` by `∏ i, t_i^{m_i}`. -/
theorem linearSubst_glDiagonal_apply {k : Type*} [CommRing k]
    (t : Fin (N + 1) → kˣ) (F : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.linearSubst (glDiagonal t).val F =
      ∑ m ∈ F.support,
        MvPolynomial.C (F.coeff m * ∏ i : Fin (N + 1), ((t i ^ m i : kˣ) : k)) *
          MvPolynomial.monomial m 1 := by
  classical
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmon : MvPolynomial.monomial m (F.coeff m) =
      MvPolynomial.C (F.coeff m) * MvPolynomial.monomial m 1 := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [hmon, map_mul, MvPolynomial.linearSubst_eq_aeval, MvPolynomial.aeval_C,
    MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, map_one, one_mul,
    map_prod]
  have hX : ∀ i : Fin (N + 1),
      MvPolynomial.aeval (fun i ↦ ∑ j, MvPolynomial.C ((glDiagonal t).val i j) * MvPolynomial.X j)
        ((MvPolynomial.X i : MvPolynomial (Fin (N + 1)) k) ^ m i) =
      MvPolynomial.C (((t i ^ m i : kˣ) : k)) * MvPolynomial.X i ^ m i := by
    intro i
    rw [map_pow, MvPolynomial.aeval_X, glDiagonal_val]
    have hsum_i : ∑ j : Fin (N + 1), MvPolynomial.C (Matrix.diagonal (fun l ↦ (t l : k)) i j) *
        MvPolynomial.X j = MvPolynomial.C ((t i : k)) * MvPolynomial.X i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum_i, mul_pow, ← map_pow, Units.val_pow_eq_pow_val]
  simp_rw [hX]
  have hprodX :
      (∏ i : Fin (N + 1), MvPolynomial.C (((t i ^ m i : kˣ) : k)) * MvPolynomial.X i ^ m i) =
      MvPolynomial.C (∏ i : Fin (N + 1), (((t i ^ m i : kˣ) : k))) *
        ∏ i : Fin (N + 1), MvPolynomial.X i ^ m i := by
    rw [Finset.prod_mul_distrib, map_prod]
  rw [map_one, one_mul, hprodX, ← mul_assoc, MvPolynomial.algebraMap_eq, ← map_mul]

private noncomputable def arcPoly {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (F' : MvPolynomial (Fin (N + 1)) k) (s : k) :
    MvPolynomial (Fin (N + 1)) k :=
  MvPolynomial.linearSubst g⁻¹.val
    (∑ m ∈ F'.support,
      MvPolynomial.C (F'.coeff m * s ^ (-alphaMonomialDeg α m).toNat) *
        MvPolynomial.monomial m 1)

private theorem arcPoly_isHomogeneous {k : Type*} [CommRing k] {d : ℕ}
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    {F' : MvPolynomial (Fin (N + 1)) k} (hF' : F'.IsHomogeneous d) (s : k) :
    (arcPoly g α F' s).IsHomogeneous d := by
  refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_).linearSubst g⁻¹.val
  have hm_deg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hF' (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.C_mul_monomial]
  exact MvPolynomial.isHomogeneous_monomial _ hm_deg

private theorem arcPoly_units_eq {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F ≠ 0)
    (hc : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF) ≤ 0)
    (s : kˣ) :
    arcPoly g α (MvPolynomial.linearSubst g.val F) (s : k) =
      MvPolynomial.linearSubst (onePSConjugate g α s).val F := by
  set F' := MvPolynomial.linearSubst g.val F
  rw [arcPoly, linearSubst_onePSConjugate, linearSubst_glDiagonal_apply]
  congr 1
  change ∑ m ∈ F'.support,
      MvPolynomial.C (F'.coeff m * (s : k) ^ (-alphaMonomialDeg α m).toNat) *
        MvPolynomial.monomial m 1 =
    ∑ m ∈ F'.support,
      MvPolynomial.C (F'.coeff m * ∏ i : Fin (N + 1), (((s ^ (-α i)) ^ m i : kˣ) : k)) *
        MvPolynomial.monomial m 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hle : alphaMonomialDeg α m ≤ 0 :=
    (le_alphaDeg_of_coeff_ne_zero α (linearSubst_ne_zero g hF)
      (MvPolynomial.mem_support_iff.mp hm)).trans hc
  have hnonneg : 0 ≤ -alphaMonomialDeg α m := neg_nonneg.mpr hle
  have hexp : ((s : k) ^ (-alphaMonomialDeg α m).toNat) =
      ∏ i : Fin (N + 1), (((s ^ (-α i)) ^ m i : kˣ) : k) := by
    have hprod : (∏ i : Fin (N + 1), (s ^ (-α i)) ^ m i : kˣ) =
        s ^ (-alphaMonomialDeg α m) := by
      have hzpow : ∀ (T : Finset (Fin (N + 1))),
          (∏ i ∈ T, (s ^ (-α i)) ^ m i : kˣ) = s ^ (∑ i ∈ T, (m i : ℤ) * (-α i)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_natCast, ← zpow_mul,
            mul_comm (m a : ℤ), zpow_add]
      rw [hzpow Finset.univ, alphaMonomialDeg]
      congr 1
      simp [Finset.sum_neg_distrib]
    have hval := congrArg (Units.coeHom k) hprod
    simp only [map_prod, Units.coeHom_apply] at hval
    rw [hval, ← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg hnonneg]
  rw [hexp]

private theorem arcPoly_zero_mem_slOrbitClosure {k : Type*} [Field k] [Infinite k] {d : ℕ}
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (hsum : ∑ i, α i = 0)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hc : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ≤ 0) :
    arcPoly g α (MvPolynomial.linearSubst g.val F) 0 ∈ slOrbitClosure d F := by
  classical
  set F' := MvPolynomial.linearSubst g.val F
  refine ⟨arcPoly_isHomogeneous g α (hF.linearSubst g.val) 0, fun P hP ↦ ?_⟩
  let polyCoeff : HomMonomial N d → Polynomial k := fun m ↦
    ∑ j ∈ F'.support,
      Polynomial.C ((MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.monomial j 1)).coeff m.1 *
        F'.coeff j) * Polynomial.X ^ (-alphaMonomialDeg α j).toNat
  have heval_coeff : ∀ (s : k) (m : HomMonomial N d),
      homCoeffVec d (arcPoly g α F' s) m = (polyCoeff m).eval s := by
    intro s m
    change (MvPolynomial.linearSubst g⁻¹.val
      (∑ j ∈ F'.support,
        MvPolynomial.C (F'.coeff j * s ^ (-alphaMonomialDeg α j).toNat) *
          MvPolynomial.monomial j 1)).coeff m.1 = Polynomial.evalRingHom s (polyCoeff m)
    dsimp only [polyCoeff]
    simp only [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmon : MvPolynomial.monomial j (F'.coeff j * s ^ (-alphaMonomialDeg α j).toNat) =
        MvPolynomial.C (F'.coeff j * s ^ (-alphaMonomialDeg α j).toNat) *
          MvPolynomial.monomial j 1 := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [MvPolynomial.C_mul_monomial, mul_one, hmon, map_mul, MvPolynomial.algHom_C,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      MvPolynomial.coeff_smul, smul_eq_mul]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    ring
  let Q : Polynomial k := MvPolynomial.eval polyCoeff (MvPolynomial.map Polynomial.C P)
  have hQ_eval : ∀ s : k, Q.eval s = MvPolynomial.eval (homCoeffVec d (arcPoly g α F' s)) P := by
    intro s
    have hcomp : ((Polynomial.evalRingHom s).comp (MvPolynomial.eval polyCoeff)).comp
        (MvPolynomial.map Polynomial.C) =
        MvPolynomial.eval (homCoeffVec d (arcPoly g α F' s)) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun m ↦ ?_)
      simp [heval_coeff s m]
    exact RingHom.congr_fun hcomp P
  have hQ_zero_ne : ∀ s : k, s ≠ 0 → Q.eval s = 0 := by
    intro s hs
    rw [hQ_eval s]
    let u : kˣ := Units.mk0 s hs
    have hu_eq : arcPoly g α F' s = MvPolynomial.linearSubst (onePSConjugate g α u).val F := by
      simpa [u] using arcPoly_units_eq g α hF0 hc u
    rw [hu_eq]
    exact hP _ ⟨onePSConjugate g α u, det_onePSConjugate g α hsum u, rfl⟩
  have hQ_eq_zero : Q = 0 := by
    by_contra hQ0
    have hinf : ({ s : k | s ≠ 0 } : Set k).Infinite := by
      have heq : ({ s : k | s ≠ 0 } : Set k) = Set.univ \ {0} := by
        ext s; simp
      rw [heq]
      exact (Set.infinite_univ (α := k)).sdiff (Set.finite_singleton 0)
    have hsub : { s : k | s ≠ 0 } ⊆ (Q.roots.toFinset : Set k) := fun s hs ↦
      Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ0).mpr
        (hQ_zero_ne s hs)))
    exact hinf (Q.roots.toFinset.finite_toSet.subset hsub)
  rw [← hQ_eval 0, hQ_eq_zero, Polynomial.eval_zero]

/-- Necessity direction of Proposition 2.2 for semistability:
if `F` is GIT semistable under $\mathrm{SL}_{N+1}(k)$, then $\deg_\alpha(F \circ g) \ge 0$ for all
$g \in \mathrm{GL}_{N+1}(k)$ and all $\alpha \in \mathbb{Z}^{N+1} \setminus \{0\}$ with
$\sum_i \alpha_i = 0$. -/
theorem IsGITSemistable.forall_alphaDeg_nonneg {k : Type*} [Field k] [Infinite k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hss : IsGITSemistable d F)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (_hα : α ≠ 0) (hsum : ∑ i, α i = 0) :
    0 ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hss.2.1) := by
  by_contra hlt
  push Not at hlt
  have hmem := arcPoly_zero_mem_slOrbitClosure g α hsum hss.1 hss.2.1 (by omega)
  have harc0 : arcPoly g α (MvPolynomial.linearSubst g.val F) 0 = 0 := by
    rw [arcPoly]
    suffices hsum0 : ∑ m ∈ (MvPolynomial.linearSubst g.val F).support,
        MvPolynomial.C ((MvPolynomial.linearSubst g.val F).coeff m *
          (0 : k) ^ (-alphaMonomialDeg α m).toNat) * MvPolynomial.monomial m 1 = 0 by
      rw [hsum0, map_zero]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm_lt : alphaMonomialDeg α m < 0 :=
      (le_alphaDeg_of_coeff_ne_zero α (linearSubst_ne_zero g hss.2.1)
        (MvPolynomial.mem_support_iff.mp hm)).trans_lt hlt
    have hpos : 0 < (-alphaMonomialDeg α m).toNat := by omega
    rw [zero_pow hpos.ne', mul_zero, map_zero, zero_mul]
  rw [harc0] at hmem
  exact hss.2.2 hmem

/-- Necessity direction of Proposition 2.2 for stability:
if `F` is GIT stable under $\mathrm{SL}_{N+1}(k)$, then $\deg_\alpha(F \circ g) > 0$ for all
$g \in \mathrm{GL}_{N+1}(k)$ and all $\alpha \in \mathbb{Z}^{N+1} \setminus \{0\}$ with
$\sum_i \alpha_i = 0$. -/
theorem IsGITStable.forall_alphaDeg_pos {k : Type*} [Field k] [Infinite k] {d : ℕ}
    {F : MvPolynomial (Fin (N + 1)) k} (hst : IsGITStable d F)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ) (hα : α ≠ 0) (hsum : ∑ i, α i = 0) :
    0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hst.2.1) := by
  classical
  by_contra hle
  push Not at hle
  rcases hle.lt_or_eq with hlt | heq0
  · exact not_lt_of_ge (hst.isGITSemistable.forall_alphaDeg_nonneg g α hα hsum) hlt
  · set F' := MvPolynomial.linearSubst g.val F
    set G₀ := arcPoly g α F' 0
    have hG₀_mem : G₀ ∈ slOrbitClosure d F :=
      arcPoly_zero_mem_slOrbitClosure g α hsum hst.1 hst.2.1 heq0.le
    obtain ⟨h₀, hh₀_det, hh₀_eq⟩ := hst.2.2.1 G₀ hG₀_mem
    have hG₀_fix : ∀ u : kˣ, MvPolynomial.linearSubst (onePSConjugate g α u).val G₀ = G₀ := by
      intro u
      have hsub : MvPolynomial.linearSubst g.val G₀ =
          ∑ m ∈ F'.support,
            MvPolynomial.C (F'.coeff m * (0 : k) ^ (-alphaMonomialDeg α m).toNat) *
              MvPolynomial.monomial m 1 := by
        dsimp [G₀, arcPoly]
        rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
        have hmul : g⁻¹.val * g.val = 1 := by
          rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one]
        rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
      rw [linearSubst_onePSConjugate, hsub, linearSubst_glDiagonal_apply]
      dsimp [G₀, arcPoly]
      congr 1
      let P₀ : MvPolynomial (Fin (N + 1)) k := ∑ m ∈ F'.support,
        MvPolynomial.C (F'.coeff m * (0 : k) ^ (-alphaMonomialDeg α m).toNat) *
          MvPolynomial.monomial m 1
      change ∑ m ∈ P₀.support,
          MvPolynomial.C (P₀.coeff m * ∏ i : Fin (N + 1), (((u ^ (-α i)) ^ m i : kˣ) : k)) *
            MvPolynomial.monomial m 1 = P₀
      have hsupp : P₀.support ⊆ F'.support := by
        intro m hm
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hm
        by_contra hnot
        apply hm
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hne : j ≠ m := fun h ↦ hnot (h ▸ hj)
        rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne]
      rw [Finset.sum_subset hsupp fun m _ hnot ↦ by
        rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul, map_zero, zero_mul]]
      have hP₀_eq : P₀ = ∑ m ∈ F'.support,
          MvPolynomial.C (F'.coeff m * (0 : k) ^ (-alphaMonomialDeg α m).toNat) *
            MvPolynomial.monomial m 1 := rfl
      conv_rhs => rw [hP₀_eq]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_le : alphaMonomialDeg α m ≤ 0 :=
        (le_alphaDeg_of_coeff_ne_zero α (linearSubst_ne_zero g hst.2.1)
          (MvPolynomial.mem_support_iff.mp hm)).trans heq0.le
      by_cases hm0 : alphaMonomialDeg α m = 0
      · have hprod : (∏ i : Fin (N + 1), (((u ^ (-α i)) ^ m i : kˣ) : k)) = 1 := by
          have hzpow : ∀ (T : Finset (Fin (N + 1))),
              (∏ i ∈ T, (u ^ (-α i)) ^ m i : kˣ) = u ^ (∑ i ∈ T, (m i : ℤ) * (-α i)) := by
            intro T
            induction T using Finset.induction_on with
            | empty => simp
            | insert a T ha ih =>
              rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← zpow_natCast, ← zpow_mul,
                mul_comm (m a : ℤ), zpow_add]
          have heq1 : (∏ i : Fin (N + 1), (u ^ (-α i)) ^ m i : kˣ) = 1 := by
            rw [hzpow Finset.univ]
            have hsum_neg : ∑ i : Fin (N + 1), (m i : ℤ) * (-α i) = 0 := by
              have h1 : ∑ i : Fin (N + 1), (m i : ℤ) * (-α i) = -alphaMonomialDeg α m := by
                simp [alphaMonomialDeg, Finset.sum_neg_distrib]
              rw [h1, hm0, neg_zero]
            rw [hsum_neg, zpow_zero]
          have hval := congrArg (Units.coeHom k) heq1
          simpa [map_prod, Units.coeHom_apply] using hval
        have hcoeff_eq : P₀.coeff m = F'.coeff m := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_single m]
          · simp [hm0]
          · intro j _ hjm
            rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hjm]
          · intro hnot
            exact absurd hm hnot
        rw [hcoeff_eq, hprod, mul_one, hm0, neg_zero, Int.toNat_zero, pow_zero, mul_one]
      · have hpos : 0 < (-alphaMonomialDeg α m).toNat := by omega
        have hcoeff_zero : P₀.coeff m = 0 := by
          rw [MvPolynomial.coeff_sum, Finset.sum_eq_zero]
          intro j _
          by_cases hjm : j = m
          · subst hjm
            rw [zero_pow hpos.ne', mul_zero, map_zero, zero_mul]
            rfl
          · rw [MvPolynomial.C_mul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hjm]
        rw [hcoeff_zero, zero_mul, map_zero, zero_mul, zero_pow hpos.ne', mul_zero,
          map_zero, zero_mul]
    have hstab_mem : ∀ u : kˣ, h₀ * onePSConjugate g α u * h₀⁻¹ ∈ slStabilizer F := by
      intro u
      refine ⟨?_, ?_⟩
      · simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.det_mul,
          det_onePSConjugate g α hsum u, mul_one]
        rw [mul_comm (h₀.val.det), ← Matrix.det_mul, ← Matrix.GeneralLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.det_one]
      · rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
          MvPolynomial.linearSubst_mul, MvPolynomial.linearSubst_mul,
          AlgHom.comp_apply, AlgHom.comp_apply, hh₀_eq, hG₀_fix u,
          ← hh₀_eq, ← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul,
          ← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.GeneralLinearGroup.coe_one, MvPolynomial.linearSubst_one, AlgHom.id_apply]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hα
    let proj : GL (Fin (N + 1)) k → k := fun h ↦
      ((g⁻¹ * h₀⁻¹ * h * h₀ * g).val i₀ i₀)
    have hproj_apply : ∀ u : kˣ,
        proj (h₀ * onePSConjugate g α u * h₀⁻¹) = ((u ^ (-α i₀) : kˣ) : k) := by
      intro u
      have hconj : g⁻¹ * h₀⁻¹ * (h₀ * onePSConjugate g α u * h₀⁻¹) * h₀ * g =
          glDiagonal (fun i ↦ u ^ (-α i)) := by
        dsimp [onePSConjugate]
        group
      dsimp only [proj]
      rw [hconj]
      simp [glDiagonal_val]
    have hfin_vals : (Set.range fun u : kˣ ↦ ((u ^ (-α i₀) : kˣ) : k)).Finite := by
      have hsub : (Set.range fun u : kˣ ↦ ((u ^ (-α i₀) : kˣ) : k)) ⊆
          proj '' slStabilizer F := by
        rintro _ ⟨u, rfl⟩
        exact ⟨_, hstab_mem u, hproj_apply u⟩
      exact (hst.2.2.2.image proj).subset hsub
    let n : ℕ := (-α i₀).natAbs
    have hn_pos : 0 < n := Int.natAbs_pos.mpr (neg_ne_zero.mpr hi₀)
    have hpow_fin : (Set.range fun s : k ↦ s ^ n).Finite := by
      refine (hfin_vals.union (Set.finite_singleton 0)).subset ?_
      rintro _ ⟨s, rfl⟩
      by_cases hs : s = 0
      · subst hs; right; simp [zero_pow hn_pos.ne']
      · left
        rcases le_or_gt 0 (-α i₀) with hge | hlt'
        · refine ⟨Units.mk0 s hs, ?_⟩
          have heq_int : (-α i₀) = (n : ℤ) := (Int.natAbs_of_nonneg hge).symm
          dsimp only
          rw [heq_int, zpow_natCast]
          rfl
        · refine ⟨(Units.mk0 s hs)⁻¹, ?_⟩
          have heq_int : (-α i₀) = -(n : ℤ) := by
            have := Int.ofNat_natAbs_of_nonpos hlt'.le
            omega
          dsimp only
          rw [heq_int, zpow_neg, inv_zpow, inv_inv, zpow_natCast]
          rfl
    have h_univ_fin : (Set.univ : Set k).Finite := by
      have hmaps : Set.univ ⊆ ⋃ c ∈ (Set.range fun s : k ↦ s ^ n), { s : k | s ^ n = c } := by
        intro s _
        exact Set.mem_biUnion ⟨s, rfl⟩ rfl
      refine (hpow_fin.biUnion fun c _ ↦ ?_).subset hmaps
      let P_c : Polynomial k := Polynomial.X ^ n - Polynomial.C c
      have hP_ne : P_c ≠ 0 := by
        intro h0
        have hdeg := congrArg Polynomial.natDegree h0
        rw [Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
        omega
      refine P_c.roots.toFinset.finite_toSet.subset fun s hs ↦ ?_
      rw [Set.mem_ofPred_eq] at hs
      refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_ne).mpr ?_))
      simp [P_c, hs]
    exact Set.infinite_univ h_univ_fin

end ForwardHM

end HilbertMumford

end Papers.arxiv_2312_09774
