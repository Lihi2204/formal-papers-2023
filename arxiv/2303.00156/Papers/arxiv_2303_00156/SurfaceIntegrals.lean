module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v1), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Function.Jacobian
public import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.MeasureTheory.Function.AreaFormula.Integral
public import Papers.arxiv_2303_00156.LorentzGroup

import Mathlib.Tactic.FinCases

/-!
# Euclidean Surface Integrals in $\mathbb{R}^4$

Formalizes the Euclidean surface area theory from Appendix B of Adrian P. C. Lim, *An unitary
representation of inhomogeneous $\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$*
(`arXiv:2303.00156v1`), under standard Lean axioms:

- Definition `d.r.1`: Euclidean $2 \times 2$ Jacobian matrices $J_{ab}^\sigma$, $|J_{ab}^\sigma|$,
  matrix ratios $W_{ab}^{cd}$, and area-projection densities $\rho_\sigma^{ab}$ (Eq. `e.ri.1`).
- Corollary `c.w.4` & Lemma `l.i.1`: the Euclidean surface area integral $\int_S d\rho$, its
  orthogonal invariance via $\Lambda^2 \mathbb{R}^4$ (Eqs. `e.j.1`, `e.j.2`, `e.j.4`), its
  identification with $2$-dimensional Euclidean Hausdorff measure `μHE[2] (σ '' unitSquare)`,
  reparametrization invariance, and evaluation on affine planar rectangles.
-/

public section

namespace Papers.arxiv_2303_00156

open MeasureTheory
open scoped Matrix RealInnerProductSpace

/-! ### Unit Square Parameter Domain and Partial Derivatives -/

/-- Unit square parameter domain $I^2 = [0, 1]^2 \subset \mathbb{R}^2$. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 }

theorem unitSquare_def :
    unitSquare = { p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 } := by rfl

@[simp] theorem mem_unitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ unitSquare ↔ p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 ∈ Set.Icc (0 : ℝ) 1 := by rfl

theorem measurableSet_unitSquare : MeasurableSet unitSquare := by
  have h0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

theorem isCompact_unitSquare : IsCompact unitSquare := by
  let e : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm
  have himg : unitSquare = e '' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext p; constructor
    · intro hp
      refine ⟨p.ofLp, fun i _ ↦ ?_, e.apply_symm_apply p⟩
      fin_cases i
      · exact hp.1
      · exact hp.2
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv 0 (Set.mem_univ 0), hv 1 (Set.mem_univ 1)⟩
  rw [himg]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image e.continuous

theorem volume_unitSquare : MeasureTheory.volume unitSquare = 1 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : unitSquare = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    ext p
    simp only [mem_unitSquare_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_true_left, e, MeasurableEquiv.toLp_symm_apply]
    exact ⟨fun h i ↦ by fin_cases i <;> [exact h.1; exact h.2], fun h ↦ ⟨h 0, h 1⟩⟩
  rw [hpre, he.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  rw [MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc]

/-- Open unit square parameter domain $(0, 1)^2 \subset \mathbb{R}^2$. -/
def openUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1 }

theorem openUnitSquare_def :
    openUnitSquare = { p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1 } := by rfl

@[simp] theorem mem_openUnitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ openUnitSquare ↔ p 0 ∈ Set.Ioo (0 : ℝ) 1 ∧ p 1 ∈ Set.Ioo (0 : ℝ) 1 := by rfl

theorem measurableSet_openUnitSquare : MeasurableSet openUnitSquare := by
  have h0 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Ioo).inter (h1 measurableSet_Ioo)

theorem nonempty_openUnitSquare : openUnitSquare.Nonempty := by
  refine ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], ?_⟩
  rw [mem_openUnitSquare_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Set.mem_Ioo]
  constructor <;> norm_num

theorem openUnitSquare_subset_unitSquare : openUnitSquare ⊆ unitSquare := by
  intro p hp
  rw [mem_openUnitSquare_iff] at hp
  rw [mem_unitSquare_iff]
  exact ⟨Set.Ioo_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- First parameter partial derivative
$\sigma'(s, t) = \partial_s \sigma(s, t) \in \mathbb{R}^4$. -/
noncomputable def paramD1 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  fderiv ℝ σ p (EuclideanSpace.single 0 1)

/-- Second parameter partial derivative
$\dot{\sigma}(s, t) = \partial_t \sigma(s, t) \in \mathbb{R}^4$. -/
noncomputable def paramD2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  fderiv ℝ σ p (EuclideanSpace.single 1 1)

theorem paramD1_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD1 σ p = fderiv ℝ σ p (EuclideanSpace.single 0 1) := by rfl

theorem paramD2_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD2 σ p = fderiv ℝ σ p (EuclideanSpace.single 1 1) := by rfl

theorem paramD1_comp_clm {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {p : EuclideanSpace ℝ (Fin 2)} (L : Spacetime →L[ℝ] Spacetime)
    (hσ : DifferentiableAt ℝ σ p) :
    paramD1 (fun x ↦ L (σ x)) p = L (paramD1 σ p) := by
  simp only [paramD1_def]
  rw [show (fun x ↦ L (σ x)) = L ∘ σ from rfl, fderiv_comp p L.differentiableAt hσ]
  simp

theorem paramD2_comp_clm {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {p : EuclideanSpace ℝ (Fin 2)} (L : Spacetime →L[ℝ] Spacetime)
    (hσ : DifferentiableAt ℝ σ p) :
    paramD2 (fun x ↦ L (σ x)) p = L (paramD2 σ p) := by
  simp only [paramD2_def]
  rw [show (fun x ↦ L (σ x)) = L ∘ σ from rfl, fderiv_comp p L.differentiableAt hσ]
  simp

private theorem fderiv_comp_cle (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (L : Spacetime ≃L[ℝ] Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun x ↦ L (σ x)) p = L.toContinuousLinearMap.comp (fderiv ℝ σ p) := by
  rcases Classical.em (DifferentiableAt ℝ σ p) with hσ | hσ
  · rw [show (fun x ↦ L (σ x)) = L.toContinuousLinearMap ∘ σ from rfl,
      fderiv_comp p L.toContinuousLinearMap.differentiableAt hσ]
    exact congrArg (fun f ↦ ContinuousLinearMap.comp f (fderiv ℝ σ p))
      L.toContinuousLinearMap.fderiv
  · have hn : ¬ DifferentiableAt ℝ (fun x ↦ L (σ x)) p := by
      intro hL
      have hback : DifferentiableAt ℝ (fun x ↦ L.symm (L (σ x))) p :=
        L.symm.toContinuousLinearMap.differentiableAt.comp p hL
      simp only [ContinuousLinearEquiv.symm_apply_apply] at hback
      exact hσ hback
    rw [fderiv_zero_of_not_differentiableAt hσ, fderiv_zero_of_not_differentiableAt hn,
      ContinuousLinearMap.comp_zero]

theorem paramD1_comp_cle (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (L : Spacetime ≃L[ℝ] Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD1 (fun x ↦ L (σ x)) p = L (paramD1 σ p) := by
  simp only [paramD1_def, fderiv_comp_cle, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem paramD2_comp_cle (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (L : Spacetime ≃L[ℝ] Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD2 (fun x ↦ L (σ x)) p = L (paramD2 σ p) := by
  simp only [paramD2_def, fderiv_comp_cle, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe]

theorem paramD1_add_const (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a : Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    paramD1 (fun x ↦ σ x + a) p = paramD1 σ p := by
  simp only [paramD1_def, fderiv_add_const]

theorem paramD2_add_const (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a : Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    paramD2 (fun x ↦ σ x + a) p = paramD2 σ p := by
  simp only [paramD2_def, fderiv_add_const]

/-! ### Euclidean $2 \times 2$ Jacobians and $\rho_\sigma^{ab}$ (Definition `d.r.1`) -/

/-- Two-by-two coordinate Jacobian matrix $J_{ab}^\sigma(p)$ with rows for coordinates $a, b$ and
columns $\sigma'(p), \dot{\sigma}(p)$. -/
noncomputable def jacobian2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![paramD1 σ p a, paramD2 σ p a], ![paramD1 σ p b, paramD2 σ p b]]

theorem jacobian2_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    jacobian2 σ a b p =
      Matrix.of ![![paramD1 σ p a, paramD2 σ p a],
        ![paramD1 σ p b, paramD2 σ p b]] := by rfl

@[simp] theorem jacobian2_apply (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    jacobian2 σ a b p i j = ![paramD1 σ p, paramD2 σ p] j (![a, b] i) := by
  fin_cases i <;> fin_cases j <;> simp [jacobian2_def]

theorem det_jacobian2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (jacobian2 σ a b p).det = paramD1 σ p a * paramD2 σ p b - paramD2 σ p a * paramD1 σ p b := by
  simp [Matrix.det_fin_two]

/-- Absolute Jacobian determinant $|J_{ab}^\sigma(p)| = |\det J_{ab}^\sigma(p)|$. -/
noncomputable def absDetJacobian2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  |(jacobian2 σ a b p).det|

theorem absDetJacobian2_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    absDetJacobian2 σ a b p = |(jacobian2 σ a b p).det| := by rfl

theorem absDetJacobian2_nonneg (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ absDetJacobian2 σ a b p :=
  abs_nonneg _

theorem absDetJacobian2_eq_sqrt_sq (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    absDetJacobian2 σ a b p = Real.sqrt ((jacobian2 σ a b p).det ^ 2) :=
  (Real.sqrt_sq_eq_abs _).symm

/-- Jacobian matrix ratio $W_{ab}^{cd}(p) := J_{cd}^\sigma(p) (J_{ab}^\sigma(p))^{-1}$. -/
noncomputable def jacobianRatio (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  jacobian2 σ c d p * (jacobian2 σ a b p)⁻¹

theorem jacobianRatio_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    jacobianRatio σ a b c d p = jacobian2 σ c d p * (jacobian2 σ a b p)⁻¹ := by rfl

theorem jacobianRatio_inv_eq {σ : EuclideanSpace ℝ (Fin 2) → Spacetime} {a b c d : Fin 4}
    {p : EuclideanSpace ℝ (Fin 2)} (hab : (jacobian2 σ a b p).det ≠ 0)
    (hcd : (jacobian2 σ c d p).det ≠ 0) :
    jacobianRatio σ c d a b p = (jacobianRatio σ a b c d p)⁻¹ := by
  let : Invertible (jacobian2 σ a b p) :=
    Matrix.invertibleOfIsUnitDet (jacobian2 σ a b p) (isUnit_iff_ne_zero.mpr hab)
  let : Invertible (jacobian2 σ c d p) :=
    Matrix.invertibleOfIsUnitDet (jacobian2 σ c d p) (isUnit_iff_ne_zero.mpr hcd)
  rw [jacobianRatio_def, jacobianRatio_def, Matrix.mul_inv_rev, Matrix.inv_inv_of_invertible]

/-- Ordered complementary coordinate pair `(c, d)` with `c < d` for any `a, b : Fin 4`. -/
def complementPair (a b : Fin 4) : Fin 4 × Fin 4 :=
  match min a b, max a b with
  | 0, 1 => (2, 3)
  | 0, 2 => (1, 3)
  | 0, 3 => (1, 2)
  | 1, 2 => (0, 3)
  | 1, 3 => (0, 2)
  | _, _ => (0, 1)

theorem complementPair_lt (a b : Fin 4) : (complementPair a b).1 < (complementPair a b).2 := by
  fin_cases a <;> fin_cases b <;> decide

theorem complementPair_nodup {a b : Fin 4} (hab : a ≠ b) :
    [a, b, (complementPair a b).1, (complementPair a b).2].Nodup := by
  fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

/-- The $6$-element finset of ordered pairs `(a, b) : Fin 4 × Fin 4` with `a < b`. -/
def orderedPairs4 : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun q ↦ q.1 < q.2

theorem orderedPairs4_def :
    orderedPairs4 = Finset.univ.filter fun q : Fin 4 × Fin 4 ↦ q.1 < q.2 := by rfl

@[simp] theorem mem_orderedPairs4_iff (q : Fin 4 × Fin 4) : q ∈ orderedPairs4 ↔ q.1 < q.2 := by
  simp [orderedPairs4_def]

theorem sum_orderedPairs4 {M : Type*} [AddCommMonoid M] (f : Fin 4 → Fin 4 → M) :
    ∑ q ∈ orderedPairs4, f q.1 q.2 =
      f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  rw [orderedPairs4_def, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  simp only [add_assoc]

/-- Euclidean surface projection density $\rho_\sigma^{ab}(p)$ from Eq. `e.ri.1`. -/
noncomputable def rhoSigma (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  absDetJacobian2 σ a b p /
    Real.sqrt (((jacobian2 σ a b p)ᵀ * jacobian2 σ a b p +
      (jacobian2 σ c d p)ᵀ * jacobian2 σ c d p).det)

theorem rhoSigma_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    rhoSigma σ a b c d p =
      absDetJacobian2 σ a b p /
        Real.sqrt (((jacobian2 σ a b p)ᵀ * jacobian2 σ a b p +
          (jacobian2 σ c d p)ᵀ * jacobian2 σ c d p).det) := by rfl

theorem rhoSigma_nonneg (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b c d : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rhoSigma σ a b c d p :=
  div_nonneg (absDetJacobian2_nonneg σ a b p) (Real.sqrt_nonneg _)

private theorem sum_fin4_of_nodup {a b c d : Fin 4} (h : [a, b, c, d].Nodup)
    (f : Fin 4 → ℝ) : f a + f b + f c + f d = ∑ k : Fin 4, f k := by
  have hfin : [a, b, c, d].toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [List.toFinset_card_of_nodup h]
    simp
  rw [← hfin, List.sum_toFinset _ h]
  simp [add_assoc]

/-- Eqs. `e.j.1` and `e.j.2`: for distinct $a, b, c, d \in \{0, 1, 2, 3\}$,
$J_{ab}^{\sigma, T} J_{ab}^\sigma + J_{cd}^{\sigma, T} J_{cd}^\sigma$ equals the $2 \times 2$
Euclidean Gram matrix of $(\sigma', \dot{\sigma})$. -/
theorem jacobian2_gram_identity (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) {a b c d : Fin 4}
    (h : [a, b, c, d].Nodup) (p : EuclideanSpace ℝ (Fin 2)) :
    (jacobian2 σ a b p)ᵀ * jacobian2 σ a b p + (jacobian2 σ c d p)ᵀ * jacobian2 σ c d p =
      Matrix.gram ℝ ![paramD1 σ p, paramD2 σ p] := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    jacobian2_apply, Matrix.gram_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_four]
  have heq := sum_fin4_of_nodup h fun k ↦
    ![paramD1 σ p, paramD2 σ p] i k * ![paramD1 σ p, paramD2 σ p] j k
  simp only [Fin.sum_univ_four] at heq
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    linarith [heq]

private theorem inner_stdBasis_left (v : Spacetime) (k : Fin 4) : ⟪v, stdBasis k⟫ = v k := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, stdBasis_apply]

/-- Eq. in Lemma `l.i.1`:
$\det J_{ab}^\sigma = \langle \sigma' \wedge \dot{\sigma}, e_a \wedge e_b \rangle_2$. -/
theorem det_jacobian2_eq_inner_wedge (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (jacobian2 σ a b p).det =
      ⟪exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p],
        exteriorPower.ιMulti ℝ 2 ![stdBasis a, stdBasis b]⟫ := by
  rw [det_jacobian2, exteriorPower.inner_ιMulti_two, inner_stdBasis_left, inner_stdBasis_left,
    inner_stdBasis_left, inner_stdBasis_left]
  ring

/-- Positivity of $\det(1 + W^T W)$ for any $2 \times 2$ real matrix $W$. -/
theorem det_one_add_transpose_mul_pos (W : Matrix (Fin 2) (Fin 2) ℝ) :
    0 < (1 + Wᵀ * W).det := by
  have hid : (1 + Wᵀ * W).det = 1 + W 0 0 ^ 2 + W 0 1 ^ 2 + W 1 0 ^ 2 + W 1 1 ^ 2 +
      (W 0 0 * W 1 1 - W 0 1 * W 1 0) ^ 2 := by
    simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero,
      zero_ne_one]
    ring
  rw [hid]
  positivity

/-- Eq. `e.ri.1`: whenever $\det J_{ab}^\sigma(p) \neq 0$,
$\rho_\sigma^{ab}(p) = \left(\det\left[1 + W_{ab}^{cd, T} W_{ab}^{cd}\right]\right)^{-1/2}$. -/
theorem rhoSigma_eq_inv_sqrt_det_one_add {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {a b c d : Fin 4} {p : EuclideanSpace ℝ (Fin 2)} (hdet : (jacobian2 σ a b p).det ≠ 0) :
    rhoSigma σ a b c d p =
      let W := jacobianRatio σ a b c d p
      (Real.sqrt ((1 + Wᵀ * W).det))⁻¹ := by
  dsimp only
  set J₁ := jacobian2 σ a b p
  set J₂ := jacobian2 σ c d p
  set W := jacobianRatio σ a b c d p
  let : Invertible J₁ := Matrix.invertibleOfIsUnitDet J₁ (isUnit_iff_ne_zero.mpr hdet)
  have hW : W = J₂ * J₁⁻¹ := jacobianRatio_def σ a b c d p
  have hmul : J₁⁻¹ * J₁ = 1 := Matrix.inv_mul_of_invertible J₁
  have hfact : J₁ᵀ * J₁ + J₂ᵀ * J₂ = J₁ᵀ * (1 + Wᵀ * W) * J₁ := by
    rw [hW, Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]
    congr 1
    calc J₂ᵀ * J₂ = (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * (J₂ᵀ * J₂) * 1 := by simp
      _ = (J₁⁻¹ * J₁)ᵀ * (J₂ᵀ * J₂) * (J₁⁻¹ * J₁) := by rw [hmul]
      _ = J₁ᵀ * ((J₁⁻¹)ᵀ * (J₂ᵀ * J₂) * J₁⁻¹) * J₁ := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = J₁ᵀ * ((J₁⁻¹)ᵀ * J₂ᵀ * (J₂ * J₁⁻¹)) * J₁ := by simp only [Matrix.mul_assoc]
  have hdet_eq : (J₁ᵀ * J₁ + J₂ᵀ * J₂).det = J₁.det ^ 2 * (1 + Wᵀ * W).det := by
    rw [hfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    ring
  rw [rhoSigma_def, hdet_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    absDetJacobian2_def]
  have habs : |J₁.det| ≠ 0 := abs_ne_zero.mpr hdet
  rw [show (jacobian2 σ a b p).det = J₁.det from rfl, div_eq_mul_inv, mul_inv, mul_left_comm,
    ← mul_assoc, inv_mul_cancel₀ habs, one_mul]

/-! ### Euclidean Surface Area Integral (Corollary `c.w.4` & Lemma `l.i.1`) -/

/-- Euclidean surface area density $\|\sigma'(p) \wedge \dot{\sigma}(p)\|_2$. -/
noncomputable def euclidSurfaceDensity (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p]‖

theorem euclidSurfaceDensity_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity σ p = ‖exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p]‖ := by rfl

theorem euclidSurfaceDensity_nonneg (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ euclidSurfaceDensity σ p :=
  norm_nonneg _

theorem euclidSurfaceDensity_sq (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity σ p ^ 2 = (Matrix.gram ℝ ![paramD1 σ p, paramD2 σ p]).det := by
  rw [euclidSurfaceDensity_def, exteriorPower.norm_ιMulti_sq]

theorem euclidSurfaceDensity_eq_normDet (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity σ p = (fderiv ℝ σ p).normDet := by
  have hsq : euclidSurfaceDensity σ p ^ 2 = ((fderiv ℝ σ p).normDet) ^ 2 := by
    have hg := LinearMap.normDet_sq_eq_det_gram (fderiv ℝ σ p).toLinearMap
      (EuclideanSpace.basisFun (Fin 2) ℝ)
    have hfun : (fun i : Fin 2 ↦
        (fderiv ℝ σ p).toLinearMap (EuclideanSpace.basisFun (Fin 2) ℝ i)) =
        ![paramD1 σ p, paramD2 σ p] := by
      ext i k
      fin_cases i <;> simp [paramD1_def, paramD2_def]
    rw [hfun] at hg
    have hg' : ((fderiv ℝ σ p).normDet) ^ 2 =
        (Matrix.gram ℝ ![paramD1 σ p, paramD2 σ p]).det := by
      simpa using hg
    rw [euclidSurfaceDensity_sq, hg']
  exact (sq_eq_sq₀ (euclidSurfaceDensity_nonneg σ p) (LinearMap.normDet_nonneg _)).mp hsq

/-- Sum of squared $2 \times 2$ Jacobian determinants equals the squared wedge norm
$\|\sigma' \wedge \dot{\sigma}\|_2^2$. -/
theorem sum_det_jacobian2_sq (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ q ∈ orderedPairs4, (jacobian2 σ q.1 q.2 p).det ^ 2 = euclidSurfaceDensity σ p ^ 2 := by
  have hb := (EuclideanSpace.basisFun (Fin 4) ℝ).norm_sq_eq_sum_sq_inner_ιMulti_two
    (exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p])
  have hstd : ∀ k : Fin 4, EuclideanSpace.basisFun (Fin 4) ℝ k = stdBasis k := fun k ↦ by
    simp [stdBasis_def]
  simp only [hstd, ← det_jacobian2_eq_inner_wedge] at hb
  rw [euclidSurfaceDensity_def, hb, sum_orderedPairs4 (fun a b ↦ (jacobian2 σ a b p).det ^ 2)]

/-- Pointwise identity in Eq. `e.j.4`:
$\sum_{0 \le a < b \le 3} \rho_\sigma^{ab}(p) |J_{ab}^\sigma(p)| =
\|\sigma'(p) \wedge \dot{\sigma}(p)\|_2$. -/
theorem sum_rhoSigma_mul_absDetJacobian2 (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ∑ q ∈ orderedPairs4,
      rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        absDetJacobian2 σ q.1 q.2 p = euclidSurfaceDensity σ p := by
  have hgram : ∀ q ∈ orderedPairs4,
      ((jacobian2 σ q.1 q.2 p)ᵀ * jacobian2 σ q.1 q.2 p +
        (jacobian2 σ (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p)ᵀ *
          jacobian2 σ (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p).det =
        euclidSurfaceDensity σ p ^ 2 := by
    intro q hq
    rw [mem_orderedPairs4_iff] at hq
    rw [jacobian2_gram_identity σ (complementPair_nodup hq.ne) p, euclidSurfaceDensity_sq]
  have hterm : ∀ q ∈ orderedPairs4,
      rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        absDetJacobian2 σ q.1 q.2 p =
      (jacobian2 σ q.1 q.2 p).det ^ 2 / euclidSurfaceDensity σ p := by
    intro q hq
    rw [rhoSigma_def, hgram q hq, Real.sqrt_sq (euclidSurfaceDensity_nonneg σ p),
      absDetJacobian2_def, div_mul_eq_mul_div, ← sq, sq_abs]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, sum_det_jacobian2_sq]
  by_cases h0 : euclidSurfaceDensity σ p = 0
  · simp [h0]
  · rw [sq, mul_div_cancel_right₀ _ h0]

/-- Euclidean surface area integral $\int_S d\rho$ from Corollary `c.w.4`. -/
noncomputable def surfaceAreaIntegral (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) : ℝ :=
  ∑ q ∈ orderedPairs4, ∫ p in unitSquare,
    rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
      absDetJacobian2 σ q.1 q.2 p

theorem surfaceAreaIntegral_def (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) :
    surfaceAreaIntegral σ =
      ∑ q ∈ orderedPairs4, ∫ p in unitSquare,
        rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
          absDetJacobian2 σ q.1 q.2 p := by rfl

private theorem measurable_euclidTerm (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4) :
    Measurable fun p ↦
      rhoSigma σ a b (complementPair a b).1 (complementPair a b).2 p *
        absDetJacobian2 σ a b p := by
  have hm_fderiv : Measurable (fderiv ℝ σ) := measurable_fderiv ℝ σ
  have hm_d1 : Measurable (paramD1 σ) :=
    (ContinuousLinearMap.apply ℝ Spacetime (EuclideanSpace.single 0 1)).continuous.measurable.comp
      hm_fderiv
  have hm_d2 : Measurable (paramD2 σ) :=
    (ContinuousLinearMap.apply ℝ Spacetime (EuclideanSpace.single 1 1)).continuous.measurable.comp
      hm_fderiv
  have hm_coord : ∀ k : Fin 4, Measurable fun p ↦ paramD1 σ p k := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hm_d1
  have hm_coord2 : ∀ k : Fin 4, Measurable fun p ↦ paramD2 σ p k := fun k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hm_d2
  have hm_det : ∀ c d : Fin 4, Measurable fun p ↦ (jacobian2 σ c d p).det := fun c d ↦ by
    simp only [det_jacobian2]
    exact ((hm_coord c).mul (hm_coord2 d)).sub ((hm_coord2 c).mul (hm_coord d))
  have hm_abs : Measurable fun p ↦ absDetJacobian2 σ a b p :=
    continuous_abs.measurable.comp (hm_det a b)
  have hm_entry : ∀ c d i j, Measurable fun p ↦ jacobian2 σ c d p i j := fun c d i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [hm_coord, hm_coord2]
  have hm_gij : ∀ i j : Fin 2, Measurable fun p ↦
      ((jacobian2 σ a b p)ᵀ * jacobian2 σ a b p +
        (jacobian2 σ (complementPair a b).1 (complementPair a b).2 p)ᵀ *
          jacobian2 σ (complementPair a b).1 (complementPair a b).2 p) i j := fun i j ↦ by
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
    exact (((hm_entry a b 0 i).mul (hm_entry a b 0 j)).add
      ((hm_entry a b 1 i).mul (hm_entry a b 1 j))).add
      (((hm_entry _ _ 0 i).mul (hm_entry _ _ 0 j)).add
        ((hm_entry _ _ 1 i).mul (hm_entry _ _ 1 j)))
  have hm_gram : Measurable fun p ↦
      ((jacobian2 σ a b p)ᵀ * jacobian2 σ a b p +
        (jacobian2 σ (complementPair a b).1 (complementPair a b).2 p)ᵀ *
          jacobian2 σ (complementPair a b).1 (complementPair a b).2 p).det := by
    simp only [Matrix.det_fin_two]
    exact ((hm_gij 0 0).mul (hm_gij 1 1)).sub ((hm_gij 0 1).mul (hm_gij 1 0))
  exact (hm_abs.div (Real.continuous_sqrt.measurable.comp hm_gram)).mul hm_abs

private theorem euclidTerm_nonneg (σ : EuclideanSpace ℝ (Fin 2) → Spacetime) (a b : Fin 4)
    (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ rhoSigma σ a b (complementPair a b).1 (complementPair a b).2 p *
      absDetJacobian2 σ a b p :=
  mul_nonneg (rhoSigma_nonneg σ a b (complementPair a b).1 (complementPair a b).2 p)
    (absDetJacobian2_nonneg σ a b p)

private theorem euclidTerm_norm_le_density (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    {q : Fin 4 × Fin 4} (hq : q ∈ orderedPairs4) (p : EuclideanSpace ℝ (Fin 2)) :
    ‖rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        absDetJacobian2 σ q.1 q.2 p‖ ≤
      euclidSurfaceDensity σ p := by
  rw [Real.norm_of_nonneg (euclidTerm_nonneg σ q.1 q.2 p),
    ← sum_rhoSigma_mul_absDetJacobian2 σ p]
  let g : Fin 4 × Fin 4 → ℝ := fun r ↦
    rhoSigma σ r.1 r.2 (complementPair r.1 r.2).1 (complementPair r.1 r.2).2 p *
      absDetJacobian2 σ r.1 r.2 p
  exact Finset.single_le_sum (f := g) (fun r _ ↦ euclidTerm_nonneg σ r.1 r.2 p) hq

private theorem integrableOn_euclidTerms {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hint : IntegrableOn (euclidSurfaceDensity σ) unitSquare) :
    ∀ q ∈ orderedPairs4, IntegrableOn (fun p ↦
      rhoSigma σ q.1 q.2 (complementPair q.1 q.2).1 (complementPair q.1 q.2).2 p *
        absDetJacobian2 σ q.1 q.2 p) unitSquare := by
  intro q hq
  exact hint.mono' (measurable_euclidTerm σ q.1 q.2).aestronglyMeasurable
    (Filter.Eventually.of_forall (euclidTerm_norm_le_density σ hq))

theorem surfaceAreaIntegral_eq_integral_euclidSurfaceDensity
    {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hint : IntegrableOn (euclidSurfaceDensity σ) unitSquare) :
    surfaceAreaIntegral σ = ∫ p in unitSquare, euclidSurfaceDensity σ p := by
  rw [surfaceAreaIntegral_def, ← MeasureTheory.integral_finsetSum orderedPairs4
    (integrableOn_euclidTerms hint)]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  exact sum_rhoSigma_mul_absDetJacobian2 σ p

/-- Pointwise orthogonal invariance of `euclidSurfaceDensity`. -/
theorem euclidSurfaceDensity_orthogonal_invariant (σ : EuclideanSpace ℝ (Fin 2) → Spacetime)
    (U : Spacetime ≃ₗᵢ[ℝ] Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity (fun x ↦ U (σ x)) p = euclidSurfaceDensity σ p := by
  have hU : (fun x ↦ U (σ x)) = fun x ↦ U.toContinuousLinearEquiv (σ x) := rfl
  rw [euclidSurfaceDensity_def, euclidSurfaceDensity_def, hU,
    paramD1_comp_cle σ U.toContinuousLinearEquiv p,
    paramD2_comp_cle σ U.toContinuousLinearEquiv p,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have hmap : exteriorPower.ιMulti ℝ 2
      ![U.toContinuousLinearEquiv (paramD1 σ p), U.toContinuousLinearEquiv (paramD2 σ p)] =
      exteriorPower.map 2 U.toLinearIsometry.toLinearMap
        (exteriorPower.ιMulti ℝ 2 ![paramD1 σ p, paramD2 σ p]) := by
    rw [exteriorPower.map_apply_ιMulti]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hmap, exteriorPower.inner_map_map U.toLinearIsometry]

/-- Lemma `l.i.1`: $\int_S d\rho$ is invariant under $4 \times 4$ orthogonal transformations. -/
theorem surfaceAreaIntegral_orthogonal_invariant {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (U : Spacetime ≃ₗᵢ[ℝ] Spacetime) (hint : IntegrableOn (euclidSurfaceDensity σ) unitSquare) :
    surfaceAreaIntegral (fun x ↦ U (σ x)) = surfaceAreaIntegral σ := by
  have heq : euclidSurfaceDensity (fun x ↦ U (σ x)) = euclidSurfaceDensity σ :=
    funext (euclidSurfaceDensity_orthogonal_invariant σ U)
  have hintU : IntegrableOn (euclidSurfaceDensity (fun x ↦ U (σ x))) unitSquare :=
    heq ▸ hint
  rw [surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hintU,
    surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare fun p _ ↦ ?_
  exact euclidSurfaceDensity_orthogonal_invariant σ U p

/-- Corollary `c.w.4`: for an injective regular parametrization $\sigma$ of finite $2$-dimensional
Hausdorff measure, $\int_S d\rho = \mu_{\mathrm{HE}}^2(\sigma([0, 1]^2))$. -/
theorem surfaceAreaIntegral_eq_hausdorffMeasure {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    (hd : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ p)
    (hinj : ∀ p ∈ unitSquare, Function.Injective (fderiv ℝ σ p))
    (hf : Set.InjOn σ unitSquare) (hfin : μHE[2] (σ '' unitSquare) ≠ ⊤) :
    surfaceAreaIntegral σ = (μHE[2] (σ '' unitSquare)).toReal := by
  have hint_img : IntegrableOn (fun _ : Spacetime ↦ (1 : ℝ)) (σ '' unitSquare) μHE[2] :=
    integrableOn_const hfin
  have hint_dom : IntegrableOn (euclidSurfaceDensity σ) unitSquare := by
    have hiff := (TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
      measurableSet_unitSquare hd hinj hf (fun _ : Spacetime ↦ (1 : ℝ))).mp
    have hnorm := hiff (by simpa using hint_img)
    simpa [← euclidSurfaceDensity_eq_normDet] using hnorm
  rw [surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint_dom]
  have harea := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
    measurableSet_unitSquare hd hinj hf (fun _ : Spacetime ↦ (1 : ℝ))
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, mul_one, ← euclidSurfaceDensity_eq_normDet]
    at harea
  rw [← harea, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-! ### Reparametrization Invariance and Affine Planar Rectangles -/

theorem fderiv_affinePlanar (a v₁ v₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) p =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₁ +
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₂ := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] Spacetime :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight v₁ +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight v₂
  have hfun : (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) =
      fun q ↦ L q + a := by
    ext q i
    simp [L]
    ring
  rw [hfun, fderiv_add_const, ContinuousLinearMap.fderiv]

theorem paramD1_affinePlanar (a v₁ v₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD1 (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) p = v₁ := by
  rw [paramD1_def, fderiv_affinePlanar]
  simp [EuclideanSpace.single]

theorem paramD2_affinePlanar (a v₁ v₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    paramD2 (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) p = v₂ := by
  rw [paramD2_def, fderiv_affinePlanar]
  simp [EuclideanSpace.single]

theorem euclidSurfaceDensity_affinePlanar (a v₁ v₂ : Spacetime)
    (p : EuclideanSpace ℝ (Fin 2)) :
    euclidSurfaceDensity (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) p =
      ‖exteriorPower.ιMulti ℝ 2 ![v₁, v₂]‖ := by
  rw [euclidSurfaceDensity_def, paramD1_affinePlanar, paramD2_affinePlanar]

theorem surfaceAreaIntegral_affinePlanar (a v₁ v₂ : Spacetime) :
    surfaceAreaIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂) =
      ‖exteriorPower.ιMulti ℝ 2 ![v₁, v₂]‖ := by
  have hint : IntegrableOn
      (euclidSurfaceDensity (fun q : EuclideanSpace ℝ (Fin 2) ↦ a + q 0 • v₁ + q 1 • v₂))
      unitSquare := by
    have hconst : euclidSurfaceDensity (fun q ↦ a + q 0 • v₁ + q 1 • v₂) =
        fun _ ↦ ‖exteriorPower.ιMulti ℝ 2 ![v₁, v₂]‖ :=
      funext (euclidSurfaceDensity_affinePlanar a v₁ v₂)
    rw [hconst]
    exact integrableOn_const (by rw [volume_unitSquare]; simp)
  rw [surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint]
  simp only [euclidSurfaceDensity_affinePlanar, MeasureTheory.setIntegral_const, Measure.real,
    volume_unitSquare, ENNReal.toReal_one, one_smul]

/-- Remark after Corollary `c.w.4`: the Euclidean surface area integral of a rectangle in the
coordinate $x^i$-$x^j$ plane ($i \neq j$) spanned by $b_1 e_i$ and $b_2 e_j$
equals $|b_1| |b_2|$. -/
theorem surfaceAreaIntegral_coordPlaneRect (a : Spacetime) {i j : Fin 4} (hij : i ≠ j)
    (b₁ b₂ : ℝ) :
    surfaceAreaIntegral (fun q : EuclideanSpace ℝ (Fin 2) ↦
        a + q 0 • (b₁ • stdBasis i) + q 1 • (b₂ • stdBasis j)) =
      |b₁| * |b₂| := by
  rw [surfaceAreaIntegral_affinePlanar]
  have hsq : ‖exteriorPower.ιMulti ℝ 2 ![b₁ • stdBasis i, b₂ • stdBasis j]‖ ^ 2 =
      (|b₁| * |b₂|) ^ 2 := by
    rw [exteriorPower.norm_ιMulti_sq, Matrix.det_fin_two]
    simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one, real_inner_smul_left,
      real_inner_smul_right, inner_stdBasis_left, stdBasis_apply]
    simp only [hij, hij.symm, ↓reduceIte, mul_zero, sub_zero, mul_one]
    rw [mul_pow, sq_abs, sq_abs]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp hsq

/-- Reparametrization invariance of Euclidean surface area density under composition with
$\varphi : \mathbb{R}^2 \to \mathbb{R}^2$. -/
theorem euclidSurfaceDensity_comp {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : EuclideanSpace ℝ (Fin 2)}
    (hφ : DifferentiableAt ℝ φ p) (hσ : DifferentiableAt ℝ σ (φ p)) :
    euclidSurfaceDensity (σ ∘ φ) p =
      |(fderiv ℝ φ p).det| * euclidSurfaceDensity σ (φ p) := by
  rw [euclidSurfaceDensity_eq_normDet, euclidSurfaceDensity_eq_normDet]
  have hcomp : (fderiv ℝ (σ ∘ φ) p).toLinearMap =
      (fderiv ℝ σ (φ p)).toLinearMap.comp (fderiv ℝ φ p).toLinearMap := by
    rw [fderiv_comp p hσ hφ]
    rfl
  rw [hcomp, LinearMap.normDet_comp_of_finrank_eq _ _ rfl, LinearMap.normDet_eq_abs_det]
  exact mul_comm _ _

/-- Weighted reparametrization invariance for Euclidean surface density integrals under regular
reparametrizations $\varphi$ of $[0, 1]^2$. -/
theorem setIntegral_euclidSurfaceDensity_reparam {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (h : Spacetime → E) (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p)) :
    (∫ p in unitSquare, euclidSurfaceDensity (σ ∘ φ) p • h ((σ ∘ φ) p)) =
      ∫ p in unitSquare, euclidSurfaceDensity σ p • h (σ p) := by
  have hf' : ∀ p ∈ unitSquare, HasFDerivWithinAt φ (fderiv ℝ φ p) unitSquare p :=
    fun p hp ↦ (hφ p hp).hasFDerivAt.hasFDerivWithinAt
  have heq : Set.EqOn (fun p ↦ euclidSurfaceDensity (σ ∘ φ) p • h ((σ ∘ φ) p))
      (fun p ↦ |(fderiv ℝ φ p).det| • (euclidSurfaceDensity σ (φ p) • h (σ (φ p))))
      unitSquare := by
    intro p hp
    dsimp only [Function.comp_apply]
    rw [euclidSurfaceDensity_comp (hφ p hp) (hσ p hp), smul_smul]
  conv_rhs =>
    rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
      measurableSet_unitSquare hf' hinj (fun q ↦ euclidSurfaceDensity σ q • h (σ q))]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_unitSquare heq

/-- Remark after Corollary `c.w.4`: $\int_S d\rho$ is invariant under regular diffeomorphic
reparametrizations $\varphi$ of $[0, 1]^2$. -/
theorem surfaceAreaIntegral_reparam {σ : EuclideanSpace ℝ (Fin 2) → Spacetime}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hinj : Set.InjOn φ unitSquare) (himg : φ '' unitSquare = unitSquare)
    (hφ : ∀ p ∈ unitSquare, DifferentiableAt ℝ φ p)
    (hσ : ∀ p ∈ unitSquare, DifferentiableAt ℝ σ (φ p))
    (hint : IntegrableOn (euclidSurfaceDensity σ) unitSquare) :
    surfaceAreaIntegral (σ ∘ φ) = surfaceAreaIntegral σ := by
  have hf' : ∀ p ∈ unitSquare, HasFDerivWithinAt φ (fderiv ℝ φ p) unitSquare p :=
    fun p hp ↦ (hφ p hp).hasFDerivAt.hasFDerivWithinAt
  have heq : Set.EqOn (euclidSurfaceDensity (σ ∘ φ))
      (fun p ↦ |(fderiv ℝ φ p).det| • euclidSurfaceDensity σ (φ p)) unitSquare := by
    intro p hp
    simpa [smul_eq_mul] using euclidSurfaceDensity_comp (hφ p hp) (hσ p hp)
  have hint_pull : IntegrableOn
      (fun p ↦ |(fderiv ℝ φ p).det| • euclidSurfaceDensity σ (φ p)) unitSquare := by
    have hint_img : IntegrableOn (euclidSurfaceDensity σ) (φ '' unitSquare) := by
      rw [himg]; exact hint
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      measurableSet_unitSquare hf' hinj (euclidSurfaceDensity σ)).mp hint_img
  have hint_comp : IntegrableOn (euclidSurfaceDensity (σ ∘ φ)) unitSquare :=
    hint_pull.congr_fun heq.symm measurableSet_unitSquare
  rw [surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint_comp,
    surfaceAreaIntegral_eq_integral_euclidSurfaceDensity hint]
  simpa only [smul_eq_mul, mul_one] using
    setIntegral_euclidSurfaceDensity_reparam (fun _ : Spacetime ↦ (1 : ℝ)) hinj himg hφ hσ

end Papers.arxiv_2303_00156
