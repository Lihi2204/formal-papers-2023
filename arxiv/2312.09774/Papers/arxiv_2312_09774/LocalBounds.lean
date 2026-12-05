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

public import Papers.arxiv_2312_09774.AlphaDegree
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import PaperLib.AlgebraicGeometry.ProjectiveSpace.RepresentationMatrix
import Mathlib.Algebra.MvPolynomial.Division

/-!
# Local Multiplicity and Tangent Cone Lower Bounds on $\alpha$-Degree

This module formalizes Section 2.2 of Thomas Mordant, *A note on the
semistability of singular projective hypersurfaces* (`arXiv:2312.09774`):

1. **Affine charts, order at the origin, multiplicity, and initial forms**:
   `pointOfLastCoord`, `exists_gl_pointOfLastCoord_eq`, `chartPolyAt`, `polyOrderAtZero`,
   `multiplicityAt`, `maxMultiplicity`, and `initialFormAt`.
2. **Intrinsic projective tangent cone predicates**:
   `IsHyperplaneSupport` and `IsConeOverHyperplaneHypersurface`, their $\mathrm{GL}$-invariance,
   and the $\mathbb{P}^1_k$ unique-point characterization when $N = 2$ over an algebraically
   closed field.
3. **Local lower bounds on $\deg_\alpha(F_H \circ g)$**:
   all four parts of Proposition 2.3 (`alphaDeg_ge_of_notMem_projectiveZeroSet`,
   `alphaDeg_ge_of_multiplicityAt`, `alphaDeg_ge_of_not_isHyperplaneSupport`, and
   `alphaDeg_ge_of_not_isConeOverHyperplane`).

## Main declarations

* `Papers.arxiv_2312_09774.pointOfLastCoord`,
  `Papers.arxiv_2312_09774.exists_gl_pointOfLastCoord_eq`,
  `Papers.arxiv_2312_09774.chartPolyAt`, `Papers.arxiv_2312_09774.polyOrderAtZero`,
  `Papers.arxiv_2312_09774.multiplicityAt`, `Papers.arxiv_2312_09774.maxMultiplicity`,
  `Papers.arxiv_2312_09774.initialFormAt`.
* `Papers.arxiv_2312_09774.IsHyperplaneSupport`,
  `Papers.arxiv_2312_09774.IsConeOverHyperplaneHypersurface`,
  `Papers.arxiv_2312_09774.isConeOverHyperplaneHypersurface_fin_two_iff_subsingleton`.
* `Papers.arxiv_2312_09774.alphaDeg_ge_of_notMem_projectiveZeroSet`,
  `Papers.arxiv_2312_09774.alphaDeg_ge_of_multiplicityAt`,
  `Papers.arxiv_2312_09774.alphaDeg_ge_of_not_isHyperplaneSupport`,
  `Papers.arxiv_2312_09774.alphaDeg_ge_of_not_isConeOverHyperplane`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{secHM}`:
  * `\label{alpha deg loc}` (1): `alphaDeg_ge_of_notMem_projectiveZeroSet`.
  * `\label{alpha deg loc}` (2): `alphaDeg_ge_of_multiplicityAt`.
  * `\label{alpha deg loc}` (3): `alphaDeg_ge_of_not_isHyperplaneSupport`.
  * `\label{alpha deg loc}` (4): `alphaDeg_ge_of_not_isConeOverHyperplane`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. Affine Chart Polynomials, Order at the Origin, and Multiplicity -/

section ChartAndMultiplicity

variable {N : ℕ}

private lemma degree_eq_univ_sum {n : ℕ} (s : Fin n →₀ ℕ) : s.degree = ∑ j : Fin n, s j := by
  rw [Finsupp.degree_eq_sum]

private theorem gl_linearSubst_ne_zero {n : ℕ} {k : Type*} [CommRing k]
    (g : GL (Fin n) k) {F : MvPolynomial (Fin n) k} (hF : F ≠ 0) :
    MvPolynomial.linearSubst g.val F ≠ 0 := by
  intro hzero; apply hF
  have hcomp : MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.linearSubst g.val F) = F := by
    rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
    have hmul : g.val * g⁻¹.val = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  rw [hzero, map_zero] at hcomp; exact hcomp.symm

/-- The projective point $P = g([0 : \dots : 0 : 1]) \in \mathbb{P}^N_k$ determined by the last
column of `g : GL (Fin (N + 1)) k`. -/
def pointOfLastCoord {k : Type*} [Field k] (g : GL (Fin (N + 1)) k) :
    Projectivization k (Fin (N + 1) → k) :=
  Projectivization.mk k (fun i ↦ g.val i (Fin.last N)) (fun h0 ↦ by
    let eLast : Fin (N + 1) → k := Pi.single (Fin.last N) (1 : k)
    have he0 : eLast = 0 := by
      have hmul : g.val *ᵥ eLast = 0 := by
        ext i; simpa [eLast, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 i
      have hinv : g⁻¹.val *ᵥ (g.val *ᵥ eLast) = eLast := by
        rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
      rw [← hinv, hmul, Matrix.mulVec_zero]
    have hlast : eLast (Fin.last N) = (1 : k) :=
      Pi.single_eq_same (M := fun _ ↦ k) (Fin.last N) (1 : k)
    rw [he0, Pi.zero_apply] at hlast; exact one_ne_zero hlast.symm)

/-- Definitional unfolding lemma for `pointOfLastCoord`. -/
theorem pointOfLastCoord_def {k : Type*} [Field k] (g : GL (Fin (N + 1)) k) :
    pointOfLastCoord g = Projectivization.mk k (fun i ↦ g.val i (Fin.last N)) (fun h0 ↦ by
      let eLast : Fin (N + 1) → k := Pi.single (Fin.last N) (1 : k)
      have he0 : eLast = 0 := by
        have hmul : g.val *ᵥ eLast = 0 := by
          ext i; simpa [eLast, Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun h0 i
        have hinv : g⁻¹.val *ᵥ (g.val *ᵥ eLast) = eLast := by
          rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
        rw [← hinv, hmul, Matrix.mulVec_zero]
      have hlast : eLast (Fin.last N) = (1 : k) :=
        Pi.single_eq_same (M := fun _ ↦ k) (Fin.last N) (1 : k)
      rw [he0, Pi.zero_apply] at hlast; exact one_ne_zero hlast.symm) := rfl

private noncomputable def linearEquivOfLastColNeZero {k : Type*} [Field k]
    (w : Fin (N + 1) → k) (hw : w (Fin.last N) ≠ 0) :
    (Fin (N + 1) → k) ≃ₗ[k] (Fin (N + 1) → k) where
  toFun x := (fun r ↦ if r = Fin.last N then 0 else x r) + x (Fin.last N) • w
  map_add' x y := by ext r; by_cases hr : r = Fin.last N <;> simp [hr, add_mul]; ring
  map_smul' a x := by ext r; by_cases hr : r = Fin.last N <;> simp [hr, smul_eq_mul] <;> ring
  invFun y r :=
    if r = Fin.last N then (w (Fin.last N))⁻¹ * y (Fin.last N)
    else y r - (w (Fin.last N))⁻¹ * y (Fin.last N) * w r
  left_inv x := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte, zero_add]
    by_cases hr : r = Fin.last N
    · subst hr; simp only [↓reduceIte]; field_simp
    · simp only [hr, ↓reduceIte]; field_simp; ring
  right_inv y := by
    ext r; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ↓reduceIte]
    by_cases hr : r = Fin.last N
    · subst hr; simp only [↓reduceIte, zero_add]; field_simp
    · simp only [hr, ↓reduceIte]; ring

/-- Every point $P \in \mathbb{P}^N_k$ is of the form $g([0 : \dots : 0 : 1])$ for some
`g : GL (Fin (N + 1)) k`. -/
theorem exists_gl_pointOfLastCoord_eq {k : Type*} [Field k]
    (P : Projectivization k (Fin (N + 1) → k)) :
    ∃ g : GL (Fin (N + 1)) k, pointOfLastCoord g = P := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp P.rep_ne_zero
  let σ : Equiv.Perm (Fin (N + 1)) := Equiv.swap (Fin.last N) i₀
  have hw : (P.rep ∘ σ) (Fin.last N) ≠ 0 := by simpa [σ] using hi₀
  let e := linearEquivOfLastColNeZero (P.rep ∘ σ) hw
  let g₀ : GL (Fin (N + 1)) k :=
    Matrix.GeneralLinearGroup.toLin.symm (LinearMap.GeneralLinearGroup.ofLinearEquiv e)
  have hg₀_apply : ∀ x : Fin (N + 1) → k, g₀.val *ᵥ x = e x := fun x ↦
    LinearMap.congr_fun (congrArg Units.val (Matrix.GeneralLinearGroup.toLin.apply_symm_apply _)) x
  refine ⟨permGL k σ⁻¹ * g₀, ?_⟩
  have hg₀_col : ∀ l : Fin (N + 1), g₀.val l (Fin.last N) = (P.rep ∘ σ) l := by
    intro l
    have hmul := congrFun (hg₀_apply (Pi.single (Fin.last N) (1 : k) : Fin (N + 1) → k)) l
    have hlhs : (g₀.val *ᵥ (Pi.single (Fin.last N) (1 : k) : Fin (N + 1) → k)) l =
        g₀.val l (Fin.last N) := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hrhs : e (Pi.single (Fin.last N) (1 : k) : Fin (N + 1) → k) l = (P.rep ∘ σ) l := by
      dsimp [e, linearEquivOfLastColNeZero]; by_cases hln : l = Fin.last N <;> simp [hln]
    rwa [hlhs, hrhs] at hmul
  have hcol : (fun i ↦ (permGL k σ⁻¹ * g₀).val i (Fin.last N)) = P.rep := by
    ext i; simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, permGL_val_apply,
      hg₀_col, Function.comp_apply]
    rw [Finset.sum_eq_single (σ⁻¹ i)]
    · simp [σ]
    · intro l _ hl; rw [ite_eq_right (Ne.symm hl), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [pointOfLastCoord, hcol, Projectivization.mk_rep]

/-- The affine chart polynomial $f(x_0, \dots, x_{N-1}) = (F \circ g)(x_0, \dots, x_{N-1}, 1)$
obtained by dehomogenizing `MvPolynomial.linearSubst g.val F` at the last coordinate. -/
noncomputable def chartPolyAt {k : Type*} [CommSemiring k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin N) k :=
  TauCeti.dehomogenize (Fin.last N) (MvPolynomial.linearSubst g.val F)

/-- Definitional unfolding of `chartPolyAt`. -/
theorem chartPolyAt_def {k : Type*} [CommSemiring k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) :
    chartPolyAt g F = TauCeti.dehomogenize (Fin.last N) (MvPolynomial.linearSubst g.val F) := rfl

private theorem chartPolyAt_zero {k : Type*} [CommSemiring k] (g : GL (Fin (N + 1)) k) :
    chartPolyAt g 0 = 0 := by simp [chartPolyAt]

private theorem chartPolyAt_ne_zero {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) : chartPolyAt g F ≠ 0 := by
  intro h0; apply linearSubst_ne_zero g hF0
  exact TauCeti.dehomogenize_injOn (Fin.last N) d (hF.linearSubst g.val)
    (MvPolynomial.isHomogeneous_zero _ k d) (h0.trans (map_zero _).symm)

private theorem totalDegree_chartPolyAt_le {d : ℕ} {k : Type*} [CommRing k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (g : GL (Fin (N + 1)) k) : (chartPolyAt g F).totalDegree ≤ d :=
  (TauCeti.totalDegree_dehomogenize_le _ _).trans (hF.linearSubst g.val).totalDegree_le

private theorem eval_zero_chartPolyAt_eq_zero_iff {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (g : GL (Fin (N + 1)) k) :
    MvPolynomial.eval 0 (chartPolyAt g F) = 0 ↔
      pointOfLastCoord g ∈ F.projectiveZeroSet k := by
  rw [chartPolyAt_def, TauCeti.eval_dehomogenize, MvPolynomial.eval_linearSubst]
  have hvec : g.val *ᵥ (Fin.last N).insertNth 1 (0 : Fin N → k) =
      fun i ↦ g.val i (Fin.last N) := by
    ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succAbove _ (Fin.last N),
      Fin.insertNth_apply_same, mul_one, Fin.insertNth_apply_succAbove, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, add_zero]
  rw [hvec, ← MvPolynomial.aeval_eq_eval]; exact (hF.mem_projectiveZeroSet_mk_iff _).symm

/-- The order of vanishing of a polynomial `f : MvPolynomial (Fin N) k` at the origin $0 \in k^N$,
defined as the minimum total degree of a monomial with nonzero coefficient (and `0` if `f = 0`). -/
def polyOrderAtZero {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin N) k) : ℕ :=
  if h : f.support.Nonempty then (f.support.image Finsupp.degree).min' (h.image _) else 0

@[simp]
theorem polyOrderAtZero_zero {k : Type*} [CommSemiring k] :
    polyOrderAtZero (0 : MvPolynomial (Fin N) k) = 0 := by simp [polyOrderAtZero]

/-- Every monomial appearing in `f` with nonzero coefficient has degree at least
`polyOrderAtZero f`. -/
theorem polyOrderAtZero_le_degree_of_coeff_ne_zero {k : Type*} [CommSemiring k]
    {f : MvPolynomial (Fin N) k} {m : Fin N →₀ ℕ} (hm : f.coeff m ≠ 0) :
    polyOrderAtZero f ≤ m.degree := by
  have hsupp : m ∈ f.support := MvPolynomial.mem_support_iff.mpr hm
  have hne : f.support.Nonempty := ⟨m, hsupp⟩
  simp only [polyOrderAtZero, hne, ↓reduceDIte]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hsupp)

/-- Any monomial of degree strictly less than `polyOrderAtZero f` has coefficient zero in `f`. -/
theorem coeff_eq_zero_of_degree_lt_polyOrderAtZero {k : Type*} [CommSemiring k]
    {f : MvPolynomial (Fin N) k} {m : Fin N →₀ ℕ} (hm : m.degree < polyOrderAtZero f) :
    f.coeff m = 0 :=
  not_ne_iff.mp fun hc ↦ not_lt_of_ge (polyOrderAtZero_le_degree_of_coeff_ne_zero hc) hm

/-- Every nonzero polynomial admits a monomial with nonzero coefficient attaining
`polyOrderAtZero f`. -/
theorem exists_coeff_ne_zero_degree_eq_polyOrderAtZero {k : Type*} [CommSemiring k]
    {f : MvPolynomial (Fin N) k} (hf : f ≠ 0) :
    ∃ m : Fin N →₀ ℕ, f.coeff m ≠ 0 ∧ m.degree = polyOrderAtZero f := by
  have hne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  obtain ⟨m, hm, hdeg⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hne.image Finsupp.degree))
  refine ⟨m, MvPolynomial.mem_support_iff.mp hm, ?_⟩
  simp only [polyOrderAtZero, hne, ↓reduceDIte]; exact hdeg

/-- `polyOrderAtZero f = 0` holds if and only if `f = 0` or `f` has nonzero constant term. -/
theorem polyOrderAtZero_eq_zero_iff {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin N) k) :
    polyOrderAtZero f = 0 ↔ f = 0 ∨ f.coeff 0 ≠ 0 := by
  constructor
  · intro h0; by_cases hf : f = 0
    · exact Or.inl hf
    · right; obtain ⟨m, hm, hdeg⟩ := exists_coeff_ne_zero_degree_eq_polyOrderAtZero hf
      rw [h0, degree_eq_univ_sum] at hdeg
      have hm0 : m = 0 := by
        ext i
        have hle : m i ≤ ∑ j : Fin N, m j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
      rwa [hm0] at hm
  · rintro (rfl | hc)
    · exact polyOrderAtZero_zero
    · have hle := polyOrderAtZero_le_degree_of_coeff_ne_zero hc
      rw [degree_eq_univ_sum] at hle; simpa using hle

/-- `polyOrderAtZero f` never exceeds the total degree `f.totalDegree`. -/
theorem polyOrderAtZero_le_totalDegree {k : Type*} [CommSemiring k] (f : MvPolynomial (Fin N) k) :
    polyOrderAtZero f ≤ f.totalDegree := by
  by_cases hf : f = 0
  · simp [hf]
  · obtain ⟨m, hm, hdeg⟩ := exists_coeff_ne_zero_degree_eq_polyOrderAtZero hf
    rw [← hdeg]; exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hm)

private theorem polyOrderAtZero_le_of_pointOfLastCoord_eq {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {g₁ g₂ : GL (Fin (N + 1)) k} (heq : pointOfLastCoord g₁ = pointOfLastCoord g₂) :
    polyOrderAtZero (chartPolyAt g₁ F) ≤ polyOrderAtZero (chartPolyAt g₂ F) := by
  classical
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff k _ _ _ _).mp heq.symm
  let h : GL (Fin (N + 1)) k := g₁⁻¹ * g₂
  have hh_col : ∀ i : Fin (N + 1), h.val i (Fin.last N) =
      if i = Fin.last N then (c : k) else 0 := by
    intro i
    have hmul : g₁.val *ᵥ (fun j ↦ h.val j (Fin.last N)) =
        (c : k) • (fun j ↦ g₁.val j (Fin.last N)) := by
      ext r
      have hr : (g₁.val * h.val) r (Fin.last N) = g₂.val r (Fin.last N) := by
        rw [← Matrix.GeneralLinearGroup.coe_mul]; simp [h]
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul,
        Units.smul_def] using hr.trans (congrFun hc r).symm
    have hinv : g₁⁻¹.val *ᵥ (g₁.val *ᵥ (fun j ↦ h.val j (Fin.last N))) =
        fun j ↦ h.val j (Fin.last N) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
    have h1 := congrFun hinv i
    rw [hmul] at h1; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    have hdiag : ∑ l : Fin (N + 1), g₁⁻¹.val i l * g₁.val l (Fin.last N) =
        if i = Fin.last N then 1 else 0 := by
      have hid : (g₁⁻¹.val * g₁.val) i (Fin.last N) = (1 : Matrix _ _ k) i (Fin.last N) := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
      simpa [Matrix.mul_apply, Matrix.one_apply] using hid
    have hsum_c : ∑ l : Fin (N + 1), g₁⁻¹.val i l * ((c : k) * g₁.val l (Fin.last N)) =
        (c : k) * ∑ l : Fin (N + 1), g₁⁻¹.val i l * g₁.val l (Fin.last N) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum_c, hdiag] at h1; split_ifs at h1 ⊢ <;> simp_all
  let F₁ := MvPolynomial.linearSubst g₁.val F
  have hF₁ : F₁.IsHomogeneous d := hF.linearSubst g₁.val
  have hF₂ : chartPolyAt g₂ F =
      TauCeti.dehomogenize (Fin.last N) (MvPolynomial.linearSubst h.val F₁) := by
    simp only [chartPolyAt_def]; congr 1
    have hgh : g₂.val = g₁.val * h.val := by rw [← Matrix.GeneralLinearGroup.coe_mul]; simp [h]
    rw [hgh, MvPolynomial.linearSubst_mul, AlgHom.comp_apply]
  obtain ⟨m₂, hm₂_coeff, hm₂_deg⟩ :=
    exists_coeff_ne_zero_degree_eq_polyOrderAtZero (chartPolyAt_ne_zero hF hF0 g₂)
  rw [← hm₂_deg]; rw [hF₂] at hm₂_coeff; conv_lhs at hm₂_coeff => rw [F₁.as_sum]
  rw [map_sum, map_sum, MvPolynomial.coeff_sum] at hm₂_coeff
  obtain ⟨m, hm_supp, hm_term⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm₂_coeff
  let s : Fin N →₀ ℕ := Finsupp.equivFunOnFinite.symm (m ∘ (Fin.last N).succAbove)
  have hm_deg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]; exact hF₁ (MvPolynomial.mem_support_iff.mp hm_supp)
  have hs_coeff : (chartPolyAt g₁ F).coeff s ≠ 0 := by
    rw [chartPolyAt_def, TauCeti.coeff_dehomogenize_of_isHomogeneous hF₁ (Fin.last N) hm_deg]
    exact MvPolynomial.mem_support_iff.mp hm_supp
  refine (polyOrderAtZero_le_degree_of_coeff_ne_zero hs_coeff).trans ?_
  let Q_rest : MvPolynomial (Fin N) k := MvPolynomial.C (F₁.coeff m) *
    (TauCeti.dehomogenize (Fin.last N)
      (MvPolynomial.linearSubst h.val (MvPolynomial.X (Fin.last N)))) ^ (m (Fin.last N))
  let L : Fin N → MvPolynomial (Fin N) k := fun j ↦ TauCeti.dehomogenize (Fin.last N)
    (MvPolynomial.linearSubst h.val (MvPolynomial.X ((Fin.last N).succAbove j)))
  have hL_hom : ∀ j : Fin N, (L j).IsHomogeneous 1 := by
    intro j; dsimp only [L]; rw [MvPolynomial.linearSubst_X, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ ↦ ?_
    rw [map_mul, MvPolynomial.algHom_C, TauCeti.dehomogenize_X]
    refine Fin.succAboveCases (Fin.last N) ?_ (fun i ↦ ?_) l
    · simp [hh_col, (Fin.castSucc_lt_last j).ne, MvPolynomial.isHomogeneous_zero]
    · simp only [Fin.insertNth_apply_succAbove, MvPolynomial.algebraMap_eq]
      exact MvPolynomial.isHomogeneous_C_mul_X _ _
  have hprod_hom : (∏ j : Fin N, L j ^ s j).IsHomogeneous s.degree := by
    have hdeg_s : s.degree = ∑ j : Fin N, 1 * s j := by simp [degree_eq_univ_sum]
    rw [hdeg_s]
    exact MvPolynomial.IsHomogeneous.prod Finset.univ _ _ fun j _ ↦ (hL_hom j).pow (s j)
  have hterm_eq : TauCeti.dehomogenize (Fin.last N)
      (MvPolynomial.linearSubst h.val (MvPolynomial.monomial m (F₁.coeff m))) =
      Q_rest * ∏ j : Fin N, L j ^ s j := by
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.algHom_C, AlgHom.commutes,
      Finsupp.prod_fintype _ _ (by simp), map_prod, map_prod,
      Fin.prod_univ_succAbove _ (Fin.last N)]
    simp only [← MvPolynomial.algebraMap_eq, map_pow, Q_rest, L, s,
      Finsupp.equivFunOnFinite_symm_apply_apply, Function.comp_apply, mul_assoc]
  rw [hterm_eq, MvPolynomial.coeff_mul] at hm_term
  obtain ⟨⟨a, b⟩, hab_antidiag, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm_term
  have hb_coeff : (∏ j : Fin N, L j ^ s j).coeff b ≠ 0 := right_ne_zero_of_mul hab_ne
  have hb_deg : b.degree = s.degree := by
    have h1 : (Finsupp.weight fun _ : Fin N ↦ 1) b = s.degree := hprod_hom hb_coeff
    exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one b).trans h1
  rw [← Finset.mem_antidiagonal.mp hab_antidiag, map_add, hb_deg]; exact Nat.le_add_left _ _

/-- The multiplicity $\delta_P = \mathrm{mult}_P(H)$ of the projective hypersurface `F = 0` at a
point `P : Projectivization k (Fin (N + 1) → k)`, computed in any affine chart centered at `P`. -/
noncomputable def multiplicityAt {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) (P : Projectivization k (Fin (N + 1) → k)) : ℕ :=
  polyOrderAtZero (chartPolyAt (Classical.choose (exists_gl_pointOfLastCoord_eq P)) F)

/-- For any `g : GL (Fin (N + 1)) k` with `pointOfLastCoord g = P`, `multiplicityAt F P` equals
`polyOrderAtZero (chartPolyAt g F)`. -/
theorem multiplicityAt_eq_polyOrderAtZero_chartPolyAt {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    {g : GL (Fin (N + 1)) k} {P : Projectivization k (Fin (N + 1) → k)}
    (hgP : pointOfLastCoord g = P) :
    multiplicityAt F P = polyOrderAtZero (chartPolyAt g F) := by
  by_cases hF0 : F = 0
  · subst hF0; simp [multiplicityAt, chartPolyAt_zero]
  have hspec : pointOfLastCoord (Classical.choose (exists_gl_pointOfLastCoord_eq P)) = P :=
    Classical.choose_spec (exists_gl_pointOfLastCoord_eq P)
  rw [multiplicityAt]
  exact le_antisymm
    (polyOrderAtZero_le_of_pointOfLastCoord_eq hF hF0 (hspec.trans hgP.symm))
    (polyOrderAtZero_le_of_pointOfLastCoord_eq hF hF0 (hgP.trans hspec.symm))

/-- A point `P` has multiplicity `0` in `F = 0` if and only if `P ∉ F.projectiveZeroSet k`. -/
theorem multiplicityAt_eq_zero_iff_notMem {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (P : Projectivization k (Fin (N + 1) → k)) :
    multiplicityAt F P = 0 ↔ P ∉ F.projectiveZeroSet k := by
  obtain ⟨g, rfl⟩ := exists_gl_pointOfLastCoord_eq P
  rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl, polyOrderAtZero_eq_zero_iff,
    or_iff_right (chartPolyAt_ne_zero hF hF0 g), ← MvPolynomial.constantCoeff_eq,
    ← MvPolynomial.eval_zero, not_iff_not]
  exact eval_zero_chartPolyAt_eq_zero_iff hF g

/-- At any point `P ∈ F.projectiveZeroSet k`, `1 ≤ multiplicityAt F P ≤ d`. -/
theorem one_le_multiplicityAt_and_le_deg {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {P : Projectivization k (Fin (N + 1) → k)} (hP : P ∈ F.projectiveZeroSet k) :
    1 ≤ multiplicityAt F P ∧ multiplicityAt F P ≤ d := by
  refine ⟨?_, ?_⟩
  · have hne : multiplicityAt F P ≠ 0 :=
      mt (multiplicityAt_eq_zero_iff_notMem hF hF0 P).mp (not_not.mpr hP)
    omega
  · obtain ⟨g, rfl⟩ := exists_gl_pointOfLastCoord_eq P
    rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl]
    exact (polyOrderAtZero_le_totalDegree _).trans (totalDegree_chartPolyAt_le hF g)

/-- The maximal multiplicity $\delta = \max_{P \in H(k)} \mathrm{mult}_P(H)$ of `F = 0`. -/
noncomputable def maxMultiplicity {k : Type*} [Field k] (F : MvPolynomial (Fin (N + 1)) k) : ℕ :=
  sSup (Set.range fun P : F.projectiveZeroSet k ↦ multiplicityAt F P.1)

/-- Over an algebraically closed field with `1 ≤ N` and `1 ≤ d`, the projective zero set of any
homogeneous polynomial of degree `d` is nonempty. -/
theorem projectiveZeroSet_nonempty_of_isAlgClosed {d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) :
    (F.projectiveZeroSet k).Nonempty := by
  have : Nontrivial (Fin (N + 1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  exact hF.projectiveZeroSet_nonempty (by omega)

/-- For any `P ∈ F.projectiveZeroSet k`, `multiplicityAt F P ≤ maxMultiplicity F`. -/
theorem multiplicityAt_le_maxMultiplicity {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {P : Projectivization k (Fin (N + 1) → k)} (hP : P ∈ F.projectiveZeroSet k) :
    multiplicityAt F P ≤ maxMultiplicity F := by
  refine le_csSup ⟨d, ?_⟩ ⟨⟨P, hP⟩, rfl⟩
  rintro _ ⟨Q, rfl⟩; exact (one_le_multiplicityAt_and_le_deg hF hF0 Q.2).2

/-- Over an algebraically closed field with `1 ≤ N` and `1 ≤ d`, `1 ≤ maxMultiplicity F`. -/
theorem one_le_maxMultiplicity {d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) : 1 ≤ maxMultiplicity F := by
  obtain ⟨P, hP⟩ := projectiveZeroSet_nonempty_of_isAlgClosed hN hd hF
  exact (one_le_multiplicityAt_and_le_deg hF hF0 hP).1.trans
    (multiplicityAt_le_maxMultiplicity hF hF0 hP)

/-- For any nonzero homogeneous polynomial `F` of degree `d`, `maxMultiplicity F ≤ d`. -/
theorem maxMultiplicity_le_deg {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0) :
    maxMultiplicity F ≤ d := by
  refine csSup_le' ?_
  rintro _ ⟨Q, rfl⟩; exact (one_le_multiplicityAt_and_le_deg hF hF0 Q.2).2

/-- The initial form $f_{\delta_P}$ of `chartPolyAt g F` at the origin, defining the projective
tangent cone $\mathbb{P}(C_P H) \subset \mathbb{P}^{N-1}_k$. -/
noncomputable def initialFormAt {k : Type*} [CommSemiring k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) : MvPolynomial (Fin N) k :=
  MvPolynomial.homogeneousComponent (polyOrderAtZero (chartPolyAt g F)) (chartPolyAt g F)

/-- Definitional unfolding lemma for `initialFormAt`. -/
theorem initialFormAt_def {k : Type*} [CommSemiring k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) :
    initialFormAt g F =
      MvPolynomial.homogeneousComponent (polyOrderAtZero (chartPolyAt g F)) (chartPolyAt g F) := rfl

private theorem initialFormAt_isHomogeneous {k : Type*} [CommSemiring k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) :
    (initialFormAt g F).IsHomogeneous (polyOrderAtZero (chartPolyAt g F)) :=
  MvPolynomial.homogeneousComponent_isHomogeneous _ _

private theorem initialFormAt_ne_zero {d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) : initialFormAt g F ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ :=
    exists_coeff_ne_zero_degree_eq_polyOrderAtZero (chartPolyAt_ne_zero hF hF0 g)
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin N) k ↦ p.coeff m) h0
  rw [initialFormAt, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg,
    AddMonoidAlgebra.coeff_zero] at hc
  exact hm hc

end ChartAndMultiplicity

/-! ### 2. Intrinsic Projective Tangent Cone Predicates -/

section TangentConePredicates

/-- A homogeneous polynomial `Q : MvPolynomial (Fin n) k` has hyperplane support in
$\mathbb{P}^{n-1}_k$ if its projective zero set coincides with that of a nonzero linear form. -/
def IsHyperplaneSupport {n : ℕ} {k : Type*} [Field k] (Q : MvPolynomial (Fin n) k) : Prop :=
  ∃ L : MvPolynomial (Fin n) k,
    L.IsHomogeneous 1 ∧ L ≠ 0 ∧ Q.projectiveZeroSet k = L.projectiveZeroSet k

/-- `IsHyperplaneSupport` is invariant under $\mathrm{GL}_n(k)$ coordinate changes. -/
theorem isHyperplaneSupport_linearSubst_iff {n : ℕ} {k : Type*} [Field k]
    (h : GL (Fin n) k) (Q : MvPolynomial (Fin n) k) :
    IsHyperplaneSupport (MvPolynomial.linearSubst h.val Q) ↔ IsHyperplaneSupport Q := by
  have hf : ∀ (g : GL (Fin n) k) (P : MvPolynomial (Fin n) k),
      IsHyperplaneSupport P → IsHyperplaneSupport (MvPolynomial.linearSubst g.val P) := by
    rintro g P ⟨L, hL_hom, hL0, hLP⟩
    refine ⟨MvPolynomial.linearSubst g.val L, hL_hom.linearSubst g.val,
      gl_linearSubst_ne_zero g hL0, ?_⟩
    ext x
    have hiff : ∀ R : MvPolynomial (Fin n) k,
        x ∈ (MvPolynomial.linearSubst g.val R).projectiveZeroSet k ↔
          MvPolynomial.generalLinearProjectivizationEquiv k g x ∈ R.projectiveZeroSet k := fun R ↦
      ⟨fun hx ↦ (MvPolynomial.projectiveZeroSetLinearSubstEquiv k g R ⟨x, hx⟩).2, fun hx ↦ by
        convert ((MvPolynomial.projectiveZeroSetLinearSubstEquiv k g R).symm ⟨_, hx⟩).2; simp⟩
    rw [hiff P, hiff L, hLP]
  refine ⟨fun h1 ↦ ?_, hf h Q⟩
  have hinv : MvPolynomial.linearSubst h⁻¹.val (MvPolynomial.linearSubst h.val Q) = Q := by
    rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
    have hmul : h.val * h⁻¹.val = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
  rw [← hinv]; exact hf h⁻¹ _ h1

private theorem not_isHyperplaneSupport_imp_exists_coeff_ne_zero {N d : ℕ} {k : Type*} [Field k]
    (hN : 2 ≤ N) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {g : GL (Fin (N + 1)) k} (hP : pointOfLastCoord g ∈ F.projectiveZeroSet k)
    (hnot : ¬ IsHyperplaneSupport (initialFormAt g F)) :
    ∃ s : Fin N →₀ ℕ, (initialFormAt g F).coeff s ≠ 0 ∧
      s.degree = multiplicityAt F (pointOfLastCoord g) ∧
      ∃ j : Fin N, 1 ≤ j.val ∧ 1 ≤ s j := by
  classical
  have hδ_eq : multiplicityAt F (pointOfLastCoord g) = polyOrderAtZero (chartPolyAt g F) :=
    multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl
  have hδ_pos : 1 ≤ polyOrderAtZero (chartPolyAt g F) := by
    rw [← hδ_eq]; exact (one_le_multiplicityAt_and_le_deg hF hF0 hP).1
  let j₀ : Fin N := ⟨0, by omega⟩
  have hnot_mon : ¬ ∀ s : Fin N →₀ ℕ, (initialFormAt g F).coeff s ≠ 0 →
      ∀ j : Fin N, j ≠ j₀ → s j = 0 := by
    intro hall; apply hnot
    let δ := polyOrderAtZero (chartPolyAt g F)
    let c := (initialFormAt g F).coeff (Finsupp.single j₀ δ)
    have hinit_eq : initialFormAt g F = MvPolynomial.C c * MvPolynomial.X j₀ ^ δ := by
      ext s
      by_cases hs : s = Finsupp.single j₀ δ
      · subst hs; simp [c, MvPolynomial.C_mul_X_pow_eq_monomial]
      · rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right (Ne.symm hs)]
        by_contra hsc; apply hs
        have hdeg_s : s.degree = δ := by
          rw [Finsupp.degree_eq_weight_one]; exact initialFormAt_isHomogeneous g F hsc
        ext j; by_cases hjj : j = j₀
        · subst hjj
          have hsum_s : s.degree = s j₀ := by
            rw [degree_eq_univ_sum, Finset.sum_eq_single j₀]
            · intro l _ hlj; exact hall s hsc l hlj
            · intro h; exact absurd (Finset.mem_univ _) h
          simp [← hsum_s, hdeg_s]
        · simp [hjj, hall s hsc j hjj]
    have hc0 : c ≠ 0 := fun hc0 ↦ initialFormAt_ne_zero hF hF0 g
      (by rw [hinit_eq, hc0, map_zero, zero_mul])
    refine ⟨MvPolynomial.X j₀, MvPolynomial.isHomogeneous_X k j₀, MvPolynomial.X_ne_zero j₀, ?_⟩
    ext x
    rw [(initialFormAt_isHomogeneous g F).mem_projectiveZeroSet_iff_aeval_rep,
      (MvPolynomial.isHomogeneous_X k j₀).mem_projectiveZeroSet_iff_aeval_rep,
      hinit_eq, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero, or_iff_right hc0,
      pow_eq_zero_iff (by omega)]
  push Not at hnot_mon
  obtain ⟨s, hsc, j₁, hj₁_ne, hsj₁⟩ := hnot_mon
  have hdeg_s : s.degree = multiplicityAt F (pointOfLastCoord g) := by
    rw [hδ_eq, Finsupp.degree_eq_weight_one]; exact initialFormAt_isHomogeneous g F hsc
  have hval_ne : j₁.val ≠ 0 := fun hv ↦ hj₁_ne (Fin.ext hv)
  exact ⟨s, hsc, hdeg_s, j₁, by omega, Nat.one_le_iff_ne_zero.mpr hsj₁⟩

/-- A homogeneous polynomial `Q : MvPolynomial (Fin (n + 1)) k` defines a cone over a hypersurface
in a projective hyperplane of $\mathbb{P}^n_k$ if, after some linear change of coordinates
$h \in \mathrm{GL}_{n+1}(k)$, `Q` is independent of the last variable $x_n$. -/
def IsConeOverHyperplaneHypersurface {n : ℕ} {k : Type*} [CommRing k]
    (Q : MvPolynomial (Fin (n + 1)) k) : Prop :=
  ∃ h : GL (Fin (n + 1)) k, ∀ m : Fin (n + 1) →₀ ℕ,
    (MvPolynomial.linearSubst h.val Q).coeff m ≠ 0 → m (Fin.last n) = 0

/-- `IsConeOverHyperplaneHypersurface` is invariant under $\mathrm{GL}_{n+1}(k)$ coordinate
changes. -/
theorem isConeOverHyperplaneHypersurface_linearSubst_iff {n : ℕ} {k : Type*} [CommRing k]
    (g : GL (Fin (n + 1)) k) (Q : MvPolynomial (Fin (n + 1)) k) :
    IsConeOverHyperplaneHypersurface (MvPolynomial.linearSubst g.val Q) ↔
      IsConeOverHyperplaneHypersurface Q := by
  constructor
  · rintro ⟨h, hh⟩; refine ⟨g * h, fun m hm ↦ hh m ?_⟩
    rwa [Matrix.GeneralLinearGroup.coe_mul, MvPolynomial.linearSubst_mul, AlgHom.comp_apply] at hm
  · rintro ⟨h, hh⟩; refine ⟨g⁻¹ * h, fun m hm ↦ hh m ?_⟩
    have hcomp : MvPolynomial.linearSubst (g⁻¹ * h).val (MvPolynomial.linearSubst g.val Q) =
        MvPolynomial.linearSubst h.val Q := by
      rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul,
        ← Matrix.GeneralLinearGroup.coe_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [hcomp] at hm

/-- When $N = 2$ ($n = 1$) over an algebraically closed field, a nonzero homogeneous binary form
defines a cone over a hyperplane hypersurface in $\mathbb{P}^1_k$ if and only if its projective
zero set consists of a single point (`Set.Subsingleton`). -/
theorem isConeOverHyperplaneHypersurface_fin_two_iff_subsingleton {d : ℕ} {k : Type*}
    [Field k] [IsAlgClosed k] {Q : MvPolynomial (Fin 2) k}
    (hQ : Q.IsHomogeneous d) (hQ0 : Q ≠ 0) (hd : 1 ≤ d) :
    IsConeOverHyperplaneHypersurface Q ↔ Set.Subsingleton (Q.projectiveZeroSet k) := by
  constructor
  · rintro ⟨h, hh⟩
    let Q' := MvPolynomial.linearSubst h.val Q
    have hQ' : Q'.IsHomogeneous d := hQ.linearSubst h.val
    have hQ'0 : Q' ≠ 0 := gl_linearSubst_ne_zero h hQ0
    let c := Q'.coeff (Finsupp.single 0 d)
    have hQ'_eq : Q' = MvPolynomial.C c * MvPolynomial.X 0 ^ d := by
      ext m; by_cases hm : m = Finsupp.single 0 d
      · subst hm; simp [c, MvPolynomial.C_mul_X_pow_eq_monomial]
      · rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.coeff_monomial,
          ite_eq_right (Ne.symm hm)]
        by_contra hmc; apply hm
        have hm1 : m 1 = 0 := hh m hmc
        have hm_deg : m.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hQ' hmc
        ext i; fin_cases i
        · have hsum : m.degree = m 0 + m 1 := by simp [degree_eq_univ_sum, Fin.sum_univ_two]
          simp only [Fin.zero_eta, Finsupp.single_eq_same]; omega
        · simp [hm1]
    have hc0 : c ≠ 0 := fun hc0 ↦ hQ'0 (by rw [hQ'_eq, hc0, map_zero, zero_mul])
    have hsub' : Set.Subsingleton (Q'.projectiveZeroSet k) := by
      intro x hx y hy
      rw [hQ'.mem_projectiveZeroSet_iff_aeval_rep, hQ'_eq, map_mul, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
        mul_eq_zero, or_iff_right hc0, pow_eq_zero_iff (by omega)] at hx hy
      have hx1 : x.rep 1 ≠ 0 := fun h1 ↦ x.rep_ne_zero
        (_root_.funext fun i ↦ by fin_cases i <;> simp [hx, h1])
      have hy1 : y.rep 1 ≠ 0 := fun h1 ↦ y.rep_ne_zero
        (_root_.funext fun i ↦ by fin_cases i <;> simp [hy, h1])
      rw [← x.mk_rep, ← y.mk_rep,
        Projectivization.mk_eq_mk_iff k x.rep y.rep x.rep_ne_zero y.rep_ne_zero]
      refine ⟨Units.mk0 (x.rep 1 / y.rep 1) (div_ne_zero hx1 hy1), _root_.funext fun i ↦ ?_⟩
      fin_cases i <;> simp [hx, hy, Units.smul_def, div_mul_cancel₀ _ hy1]
    intro x hx y hy
    let e := MvPolynomial.projectiveZeroSetLinearSubstEquiv k h Q
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext
      (hsub' (e.symm ⟨x, hx⟩).2 (e.symm ⟨y, hy⟩).2)))
  · intro hsub
    obtain ⟨P₀, hP₀⟩ := projectiveZeroSet_nonempty_of_isAlgClosed (N := 1) le_rfl hd hQ
    obtain ⟨g, rfl⟩ := exists_gl_pointOfLastCoord_eq P₀
    let Q' := MvPolynomial.linearSubst g.val Q
    have hQ' : Q'.IsHomogeneous d := hQ.linearSubst g.val
    have hQ'0 : Q' ≠ 0 := gl_linearSubst_ne_zero g hQ0
    let pLast : Projectivization k (Fin 2 → k) :=
      Projectivization.mk k (Pi.single (Fin.last 1) 1) (Function.ne_iff.mpr ⟨Fin.last 1, by simp⟩)
    have hgp : MvPolynomial.generalLinearProjectivizationEquiv k g pLast = pointOfLastCoord g := by
      rw [MvPolynomial.generalLinearProjectivizationEquiv_mk]
      congr 1; ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hQ'_zero : Q'.projectiveZeroSet k =
        (MvPolynomial.X (R := k) (0 : Fin 2)).projectiveZeroSet k := by
      ext x
      have hx_iff : x ∈ Q'.projectiveZeroSet k ↔
          MvPolynomial.generalLinearProjectivizationEquiv k g x ∈ Q.projectiveZeroSet k :=
        ⟨fun hx ↦ (MvPolynomial.projectiveZeroSetLinearSubstEquiv k g Q ⟨x, hx⟩).2, fun hx ↦ by
          convert ((MvPolynomial.projectiveZeroSetLinearSubstEquiv k g Q).symm ⟨_, hx⟩).2; simp⟩
      rw [hx_iff, (MvPolynomial.isHomogeneous_X k (0 : Fin 2)).mem_projectiveZeroSet_iff_aeval_rep,
        MvPolynomial.aeval_X]
      refine ⟨fun hx ↦ ?_, fun hx0 ↦ ?_⟩
      · have hxp : x = pLast := (MvPolynomial.generalLinearProjectivizationEquiv k g).injective
          ((hsub hx hP₀).trans hgp.symm)
        rw [← x.mk_rep] at hxp
        obtain ⟨u, hu⟩ := (Projectivization.mk_eq_mk_iff
          k x.rep (Pi.single (Fin.last 1) 1) x.rep_ne_zero _).mp hxp
        simpa [Units.smul_def, Pi.single_apply] using (congrFun hu 0).symm
      · have hx1 : x.rep 1 ≠ 0 := fun h1 ↦ x.rep_ne_zero
          (_root_.funext fun i ↦ by fin_cases i <;> simp [hx0, h1])
        have hxp : x = pLast := by
          rw [← x.mk_rep,
            Projectivization.mk_eq_mk_iff k x.rep (Pi.single (Fin.last 1) 1) x.rep_ne_zero _]
          refine ⟨Units.mk0 (x.rep 1) hx1, _root_.funext fun i ↦ ?_⟩
          fin_cases i
          · simp [hx0]
          · simp [Units.smul_def]
        rw [hxp, hgp]; exact hP₀
    have hX0_irr : Irreducible (MvPolynomial.X (R := k) (0 : Fin 2)) :=
      MvPolynomial.prime_X.irreducible
    obtain ⟨r, _, u, hu⟩ :=
      ((MvPolynomial.isHomogeneous_X k (0 : Fin 2)).projectiveZeroSet_eq_iff_associated_pow
        hX0_irr hQ' hQ'0).mp hQ'_zero
    have hu' : Q' = MvPolynomial.X (R := k) (0 : Fin 2) ^ r *
        (↑u⁻¹ : MvPolynomial (Fin 2) k) := by
      calc Q' = Q' * ↑u * ↑u⁻¹ := by
            rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = MvPolynomial.X (R := k) (0 : Fin 2) ^ r * ↑u⁻¹ := by rw [hu]
    have hc : (↑u⁻¹ : MvPolynomial (Fin 2) k) =
        MvPolynomial.C ((↑u⁻¹ : MvPolynomial (Fin 2) k).coeff 0) := by
      have hnil := (MvPolynomial.isUnit_iff.mp (u⁻¹).isUnit).2
      ext m
      by_cases hm0 : m = 0
      · subst hm0; simp
      · rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hm0)]
        exact isNilpotent_iff_eq_zero.mp (hnil m hm0)
    refine ⟨g, fun m hm ↦ ?_⟩
    change Q'.coeff m ≠ 0 at hm
    rw [hu', hc, mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hmr
    · rw [← hmr]; simp
    · exact absurd rfl hm

private theorem not_isConeOverHyperplane_imp_exists_coeff_ne_zero {N d : ℕ} {k : Type*} [Field k]
    (hN : 2 ≤ N) {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d)
    (g : GL (Fin (N + 1)) k)
    (hnot : ¬ IsConeOverHyperplaneHypersurface
      (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F))) :
    ∃ s : Fin N →₀ ℕ, (initialFormAt g F).coeff s ≠ 0 ∧
      s.degree = multiplicityAt F (pointOfLastCoord g) ∧ 1 ≤ s ⟨N - 1, by omega⟩ := by
  classical
  let e : Fin N ≃ Fin ((N - 1) + 1) := finCongr (by omega)
  have hnot1 : ¬ ∀ m : Fin ((N - 1) + 1) →₀ ℕ,
      (MvPolynomial.rename e (initialFormAt g F)).coeff m ≠ 0 → m (Fin.last (N - 1)) = 0 := by
    intro hall; apply hnot
    refine ⟨1, fun m hm ↦ hall m ?_⟩
    simpa [Matrix.GeneralLinearGroup.coe_one, MvPolynomial.linearSubst_one] using hm
  push Not at hnot1
  obtain ⟨m, hm_coeff, hm_last⟩ := hnot1
  let s : Fin N →₀ ℕ := m.equivMapDomain e.symm
  have hs_coeff : (initialFormAt g F).coeff s ≠ 0 := by
    have hs_map : s.mapDomain e = m := by ext i; simp [s, Finsupp.mapDomain_equiv_apply]
    rwa [← hs_map, MvPolynomial.coeff_rename_mapDomain e e.injective] at hm_coeff
  have hdeg_s : s.degree = multiplicityAt F (pointOfLastCoord g) := by
    rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl, Finsupp.degree_eq_weight_one]
    exact initialFormAt_isHomogeneous g F hs_coeff
  have hs_last : s ⟨N - 1, by omega⟩ = m (Fin.last (N - 1)) := by
    have he_val : e ⟨N - 1, by omega⟩ = Fin.last (N - 1) := by ext; rfl
    rw [← he_val]; simp [s]
  exact ⟨s, hs_coeff, hdeg_s, by omega⟩

end TangentConePredicates

/-! ### 3. Local Lower Bounds on $\deg_\alpha(F_H \circ g)$ (Proposition 2.3) -/

section LocalBoundsProp23

variable {N d : ℕ}

private theorem one_le_of_ne_zero_of_sum_eq_zero {α : Fin (N + 1) → ℤ}
    (hα : α ≠ 0) (hsum : ∑ i, α i = 0) : 1 ≤ N := by
  by_contra hN0; obtain rfl : N = 0 := Nat.eq_zero_of_not_pos hN0
  apply hα; ext i; fin_cases i; simpa using hsum

private theorem sum_fin_succ_split_one (hN : 1 ≤ N) (α : Fin (N + 1) → ℤ) :
    ∑ i : Fin (N + 1), α i =
      α 0 + (∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i) + α (Fin.last N) := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert 0 (insert (Fin.last N) (Finset.Ico (1 : Fin (N + 1)) (Fin.last N))) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Ico, Fin.le_def,
      Fin.lt_def, Fin.val_zero, h1, Fin.val_last, Fin.ext_iff, true_iff]; omega
  rw [huniv, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Ico, Fin.le_def,
    Fin.val_zero, h1, Fin.ext_iff, Fin.val_last]; omega),
    Finset.sum_insert (by simp only [Finset.mem_Ico, Fin.lt_def]; omega)]
  ring

private theorem sum_fin_succ_split_two_bot (hN : 2 ≤ N) (α : Fin (N + 1) → ℤ) :
    ∑ i : Fin (N + 1), α i =
      α 0 + α 1 + (∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i) + α (Fin.last N) := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < N + 1)]
  have hico : Finset.Ico (1 : Fin (N + 1)) (Fin.last N) =
      insert 1 (Finset.Ico (2 : Fin (N + 1)) (Fin.last N)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def,
      h1, h2, Fin.val_last, Fin.ext_iff]; omega
  rw [sum_fin_succ_split_one (by omega), hico,
    Finset.sum_insert (by simp only [Finset.mem_Ico, Fin.le_def, h1, h2]; omega)]
  ring

private theorem sum_fin_succ_split_two_top (hN : 2 ≤ N) (α : Fin (N + 1) → ℤ) :
    ∑ i : Fin (N + 1), α i =
      α 0 + (∑ i ∈ Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩, α i) +
        α ⟨N - 1, by omega⟩ + α (Fin.last N) := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have hico : Finset.Ico (1 : Fin (N + 1)) (Fin.last N) =
      insert ⟨N - 1, by omega⟩
        (Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def,
      h1, Fin.val_last, Fin.ext_iff]; omega
  rw [sum_fin_succ_split_one (by omega), hico,
    Finset.sum_insert (by simp only [Finset.mem_Ico, Fin.lt_def]; omega)]
  ring

private theorem alphaDeg_ge_of_chartPolyAt_coeff_ne_zero {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    {s : Fin N →₀ ℕ} (hs_coeff : (chartPolyAt g F).coeff s ≠ 0) (hs_deg : s.degree ≤ d)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    (∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j)) +
      ((d : ℤ) - (s.degree : ℤ)) * α (Fin.last N) ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := by
  classical
  let m : Fin (N + 1) →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm ((Fin.last N).insertNth (d - s.degree) s)
  have hm_deg : m.degree = d := by
    rw [degree_eq_univ_sum, Fin.sum_univ_succAbove _ (Fin.last N)]
    simp only [m, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, ← degree_eq_univ_sum]; omega
  have hm_coeff : (MvPolynomial.linearSubst g.val F).coeff m ≠ 0 := by
    have hdehom := TauCeti.coeff_dehomogenize_of_isHomogeneous (hF.linearSubst g.val)
      (Fin.last N) hm_deg
    have hcomp : Finsupp.equivFunOnFinite.symm (m ∘ (Fin.last N).succAbove) = s := by
      ext j; simp [m]
    rw [hcomp, ← chartPolyAt_def] at hdehom; rwa [← hdehom]
  have hle := le_alphaDeg_of_coeff_ne_zero α hgF hm_coeff
  have hmon : alphaMonomialDeg α m =
      (∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j)) +
        ((d : ℤ) - (s.degree : ℤ)) * α (Fin.last N) := by
    rw [alphaMonomialDeg_def, Fin.sum_univ_succAbove _ (Fin.last N), add_comm]
    simp only [m, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, Nat.cast_sub hs_deg]
  rwa [hmon] at hle

private theorem sum_monomial_weight_ge_of_one_le {α : Fin (N + 1) → ℤ}
    (hmono : Monotone α) {s : Fin N →₀ ℕ} {δ : ℕ} (hs_deg : s.degree = δ)
    {j₀ : Fin N} (hsj₀ : 1 ≤ s j₀) :
    ((δ : ℤ) - 1) * α 0 + α ((Fin.last N).succAbove j₀) ≤
      ∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j) := by
  classical
  let s' : Fin N →₀ ℕ := s - Finsupp.single j₀ 1
  have hs_decomp : ∀ j : Fin N, (s j : ℤ) = (s' j : ℤ) + if j = j₀ then 1 else 0 := by
    intro j; by_cases hjj : j = j₀
    · subst hjj; simp only [s', Finsupp.tsub_apply, Finsupp.single_eq_same, ↓reduceIte]; omega
    · simp [s', hjj]
  have hs'_deg : (∑ j : Fin N, (s' j : ℤ)) = (δ : ℤ) - 1 := by
    have hsum_all : ∑ j : Fin N, (s j : ℤ) = (δ : ℤ) := by
      rw [← Nat.cast_sum, ← degree_eq_univ_sum, hs_deg]
    simp_rw [hs_decomp, Finset.sum_add_distrib] at hsum_all
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsum_all; omega
  have hrewrite : ∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j) =
      (∑ j : Fin N, (s' j : ℤ) * α ((Fin.last N).succAbove j)) + α ((Fin.last N).succAbove j₀) := by
    simp_rw [hs_decomp, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hrewrite, ← hs'_deg, Finset.sum_mul]
  refine add_le_add_left (Finset.sum_le_sum fun j _ ↦ ?_) (α ((Fin.last N).succAbove j₀))
  exact mul_le_mul_of_nonneg_left (hmono (Fin.zero_le _)) (Nat.cast_nonneg _)

/-- **Proposition 2.3 (1)**: if $P = g([0:\dots:0:1]) \notin H$, then
$\deg_\alpha(F_H \circ g) \ge d\,\alpha_N > 0$. -/
theorem alphaDeg_ge_of_notMem_projectiveZeroSet {k : Type*} [Field k] (hd : 1 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (hP : pointOfLastCoord g ∉ F.projectiveZeroSet k)
    (α : Fin (N + 1) → ℤ) (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    (d : ℤ) * α (Fin.last N) ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) hgF ∧
      0 < (d : ℤ) * α (Fin.last N) := by
  have hs0 : (chartPolyAt g F).coeff 0 ≠ 0 := by
    rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
    exact mt (eval_zero_chartPolyAt_eq_zero_iff hF g).mp hP
  have hge := alphaDeg_ge_of_chartPolyAt_coeff_ne_zero hF hF0 g α hs0 (by simp) hgF
  rw [degree_eq_univ_sum] at hge
  simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
    zero_add] at hge
  refine ⟨hge, ?_⟩
  have hlast_pos : 0 < α (Fin.last N) := by
    by_contra hle; push Not at hle
    have hall0 : ∀ i ∈ Finset.univ, α i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos fun i _ ↦ (hmono (Fin.le_last i)).trans hle).mp hsum
    exact hα (funext fun i ↦ hall0 i (Finset.mem_univ i))
  exact mul_pos (Nat.cast_pos.mpr (Nat.succ_le_iff.mp hd)) hlast_pos

/-- **Proposition 2.3 (2)**: if $P = g([0:\dots:0:1]) \in H$ has
multiplicity $\delta_P$, then
$\deg_\alpha(F_H \circ g) \ge (d - 2\delta_P)\alpha_N - \delta_P \sum_{i=1}^{N-1} \alpha_i$. -/
theorem alphaDeg_ge_of_multiplicityAt {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (hP : pointOfLastCoord g ∈ F.projectiveZeroSet k)
    (α : Fin (N + 1) → ℤ) (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) -
      (multiplicityAt F (pointOfLastCoord g) : ℤ) *
        ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := by
  have hN1 : 1 ≤ N := one_le_of_ne_zero_of_sum_eq_zero hα hsum
  obtain ⟨s, hs_coeff, hs_deg⟩ :=
    exists_coeff_ne_zero_degree_eq_polyOrderAtZero (chartPolyAt_ne_zero hF hF0 g)
  rw [← multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hs_deg
  have hge := alphaDeg_ge_of_chartPolyAt_coeff_ne_zero hF hF0 g α hs_coeff
    (hs_deg ▸ (one_le_multiplicityAt_and_le_deg hF hF0 hP).2) hgF
  have hsum_s : (multiplicityAt F (pointOfLastCoord g) : ℤ) * α 0 ≤
      ∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j) := by
    have hdeg_sum : (multiplicityAt F (pointOfLastCoord g) : ℤ) = ∑ j : Fin N, (s j : ℤ) := by
      rw [← Nat.cast_sum, ← degree_eq_univ_sum, hs_deg]
    rw [hdeg_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact hmono (Fin.zero_le _)
  have hsplit := sum_fin_succ_split_one hN1 α; rw [hsum] at hsplit; rw [hs_deg] at hge
  calc ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) -
        (multiplicityAt F (pointOfLastCoord g) : ℤ) *
          ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i
      = (multiplicityAt F (pointOfLastCoord g) : ℤ) * α 0 +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by
        linear_combination (multiplicityAt F (pointOfLastCoord g) : ℤ) * hsplit
    _ ≤ (∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j)) +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by gcongr
    _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := hge

/-- **Proposition 2.3 (3)**: if $N \ge 2$, $P = g([0:\dots:0:1]) \in H$,
and the support of $\mathbb{P}(C_P H)$ is not a hyperplane in $\mathbb{P}(T_P \mathbb{P}^N_k)$,
then $\deg_\alpha(F_H \circ g) \ge (d - 2\delta_P + 1)\alpha_N - (\delta_P - 2)\alpha_1 -
(\delta_P - 1)\sum_{i=2}^{N-1} \alpha_i$. -/
theorem alphaDeg_ge_of_not_isHyperplaneSupport {k : Type*} [Field k] (hN : 2 ≤ N)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (hP : pointOfLastCoord g ∈ F.projectiveZeroSet k)
    (hcone : ¬ IsHyperplaneSupport (initialFormAt g F))
    (α : Fin (N + 1) → ℤ) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ) + 1) * α (Fin.last N) -
      ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 2) * α 1 -
      ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) *
        ∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := by
  obtain ⟨s, hs_init, hs_deg, j₁, hj₁_val, hsj₁⟩ :=
    not_isHyperplaneSupport_imp_exists_coeff_ne_zero hN hF hF0 hP hcone
  have hdeg_ord : s.degree = polyOrderAtZero (chartPolyAt g F) :=
    hs_deg.trans (multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl)
  have hs_coeff : (chartPolyAt g F).coeff s ≠ 0 := by
    rw [initialFormAt, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_ord] at hs_init
    exact hs_init
  have hge := alphaDeg_ge_of_chartPolyAt_coeff_ne_zero hF hF0 g α hs_coeff
    (hs_deg ▸ (one_le_multiplicityAt_and_le_deg hF hF0 hP).2) hgF
  have hj₁_le : α 1 ≤ α ((Fin.last N).succAbove j₁) := by
    have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
    refine hmono (Fin.le_def.mpr ?_); rw [h1, Fin.succAbove_last, Fin.val_castSucc]; exact hj₁_val
  have hsum_s := (add_le_add_right hj₁_le _).trans
    (sum_monomial_weight_ge_of_one_le hmono hs_deg hsj₁)
  have hsplit := sum_fin_succ_split_two_bot hN α; rw [hsum] at hsplit; rw [hs_deg] at hge
  calc ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ) + 1) * α (Fin.last N) -
        ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 2) * α 1 -
        ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) *
          ∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i
      = ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) * α 0 + α 1 +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by
        linear_combination ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) * hsplit
    _ ≤ (∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j)) +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by gcongr
    _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := hge

/-- **Proposition 2.3 (4)**: if $N \ge 2$, $P = g([0:\dots:0:1]) \in H$,
and $\mathbb{P}(C_P H)$ is not the cone over a hypersurface in a hyperplane of
$\mathbb{P}(T_P \mathbb{P}^N_k)$, then $\deg_\alpha(F_H \circ g) \ge (d - 2\delta_P + 1)\alpha_N -
(\delta_P - 1)\sum_{i=1}^{N-2} \alpha_i - (\delta_P - 2)\alpha_{N-1}$. -/
theorem alphaDeg_ge_of_not_isConeOverHyperplane {k : Type*} [Field k] (hN : 2 ≤ N)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) (hP : pointOfLastCoord g ∈ F.projectiveZeroSet k)
    (hcone : ¬ IsConeOverHyperplaneHypersurface
      (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (α : Fin (N + 1) → ℤ) (hmono : Monotone α) (hsum : ∑ i, α i = 0)
    (hgF : MvPolynomial.linearSubst g.val F ≠ 0 := linearSubst_ne_zero g hF0) :
    ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ) + 1) * α (Fin.last N) -
      ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) *
        ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩, α i -
      ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 2) * α ⟨N - 1, by omega⟩ ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := by
  obtain ⟨s, hs_init, hs_deg, hslast⟩ :=
    not_isConeOverHyperplane_imp_exists_coeff_ne_zero hN hF g hcone
  have hdeg_ord : s.degree = polyOrderAtZero (chartPolyAt g F) :=
    hs_deg.trans (multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl)
  have hs_coeff : (chartPolyAt g F).coeff s ≠ 0 := by
    rw [initialFormAt, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg_ord] at hs_init
    exact hs_init
  have hge := alphaDeg_ge_of_chartPolyAt_coeff_ne_zero hF hF0 g α hs_coeff
    (hs_deg ▸ (one_le_multiplicityAt_and_le_deg hF hF0 hP).2) hgF
  let j_last : Fin N := ⟨N - 1, by omega⟩
  have hlast_eq : (Fin.last N).succAbove j_last = ⟨N - 1, by omega⟩ := by
    ext; simp [j_last, Fin.succAbove_last]
  have hsum_s := sum_monomial_weight_ge_of_one_le hmono hs_deg hslast
  rw [hlast_eq] at hsum_s
  have hsplit := sum_fin_succ_split_two_top hN α; rw [hsum] at hsplit; rw [hs_deg] at hge
  calc ((d : ℤ) - 2 * (multiplicityAt F (pointOfLastCoord g) : ℤ) + 1) * α (Fin.last N) -
        ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) *
          ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) ⟨N - 1, by omega⟩, α i -
        ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 2) * α ⟨N - 1, by omega⟩
      = ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) * α 0 + α ⟨N - 1, by omega⟩ +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by
        linear_combination ((multiplicityAt F (pointOfLastCoord g) : ℤ) - 1) * hsplit
    _ ≤ (∑ j : Fin N, (s j : ℤ) * α ((Fin.last N).succAbove j)) +
          ((d : ℤ) - (multiplicityAt F (pointOfLastCoord g) : ℤ)) * α (Fin.last N) := by gcongr
    _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) hgF := hge

end LocalBoundsProp23

end Papers.arxiv_2312_09774
