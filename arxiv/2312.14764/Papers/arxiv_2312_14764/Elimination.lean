module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Scantamburlo, Giovanni F. Gronchi,
   Giulio Baù, "Orbit determination from one position vector and a very short arc of optical
   observations", arXiv:2312.14764 (v1), https://arxiv.org/abs/2312.14764. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2312_14764.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Variable Elimination, Redundancy, and Resultant Reduction

Section 4 and Appendix A of E. Scantamburlo, G. F. Gronchi, and G. Baù, *Orbit determination
from one position vector and a very short arc of optical observations* (`arXiv:2312.14764v1`).

## Main declarations

- `det_angmom_proj_basis`, `det_lenz_proj_basis`, `span_q1_q2_q3_eq_span_c_diff`,
  `odIdeal_eq_span_q1_to_q7`, `satisfiesReducedSystem_iff_aeval_q1_to_q7`: projected generators.
- `JVal`, `JPoly`, `c₁Val_eq_linear`, `c₂Val_eq_poly`, `c₁Val_sub_c₂Val_eq`: Sec. 4.1 expansions.
- `MixedObservation.Q1_100`–`Q3_000`, `q1Poly_eq`–`q3Poly_eq`, `h1Poly`–`h3Poly`, `h7Poly`,
  `q1Tilde`–`q3Tilde`, `q7Tilde`, `angMomSub`, `span_q1_q2_q3_eq_span_q1Tilde_q2Tilde_q3Tilde`:
  Sec. 4.2 linear elimination.
- `muL_diff_dot_D₁_of_c_eq`–`muL_diff_dot_r₁_cross_erho₂_of_c_eq`,
  `q4Poly_sub_reduced_mem_span_c_diff`–`q6Poly_sub_reduced_mem_span_c_diff`: Appendix A lemma.
- `q4Poly_mem_span_q1_q2_q3_q6`, `q4Tilde_eq_mul_q6Tilde`, `odIdeal_eq_span_polysys`: Prop. 1.
- `elimAlgHom`, `q5Tilde`, `p6Poly`, `odIdeal_eq_span_elim`, `a1Poly`, `a0Poly`, `P6_20`,
  `b1Poly`, `b0Poly`, `q5Tilde_eq`, `p6Poly_eq`, `univariatePoly`, `natDegree_univariatePoly_le`,
  `natDegree_univariatePoly_eq_eight`, `resultant_eq_neg_univariatePoly`: Sec. 4.4 reduction.

## Source correspondence

Corresponds to `OD_mixed.tex` (`arXiv:2312.14764v1`):
- Sec. 4 (`OD_mixed.tex:364-393`, eqs. `redsys`, `qgenerators`): `det_angmom_proj_basis`,
  `det_lenz_proj_basis`, `span_q1_q2_q3_eq_span_c_diff`, `odIdeal_eq_span_q1_to_q7`,
  `satisfiesReducedSystem_iff_aeval_q1_to_q7`.
- Sec. 4.1 (`OD_mixed.tex:397-425`, eqs. `angmomdiff`, `JJ`): `JVal`, `JPoly`, `c₁Val_eq_linear`,
  `c₂Val_eq_poly`, `c₁Val_sub_c₂Val_eq`.
- Sec. 4.2 (`OD_mixed.tex:428-565`, eqs. `xi1_explicit`, `rhodot1`, `rhodot2`):
  `MixedObservation.Q1_100`–`Q3_000`, `Q1_100_eq`, `Q1_010_eq`, `D₁_eq_zero_iff`,
  `Q1_100_and_Q1_010_eq_zero_iff`, `q1Poly_eq`–`q3Poly_eq`, `h1Poly`–`h3Poly`, `xi1Elim`,
  `rhoDot1Elim`, `rhoDot2Elim`, `q1Tilde`–`q3Tilde`, `q4Tilde`, `q6Tilde`, `h7Poly`, `z2Elim`,
  `q7Tilde`, `angMomSub`, `q5Tilde`, `p6Poly`.
- Appendix A (`app:q5q6`, `OD_mixed.tex:1453-1507`): `muL_diff_dot_D₁_of_c_eq`,
  `muL_diff_dot_D₂_of_c_eq`, `muL_diff_dot_r₁_cross_erho₂_of_c_eq`,
  `q4Poly_sub_reduced_mem_span_c_diff`, `q5Poly_sub_reduced_mem_span_c_diff`,
  `q6Poly_sub_reduced_mem_span_c_diff`.
- Sec. 4.3 (`prop:redundant`, `OD_mixed.tex:573-644`, Proposition 1, eqs. `q4q6dep`, `polysys`):
  `angmom_proj_cross_identity_mem_span_c_diff`, `q4Poly_mem_span_q1_q2_q3_q6`,
  `q4Tilde_eq_mul_q6Tilde`, `odIdeal_eq_span_polysys`.
- Sec. 4.4 (`OD_mixed.tex:648-685, 732-776`): `elimAlgHom`, `odIdeal_eq_span_elim`, `a1Poly`,
  `a0Poly`, `P6_20`, `b1Poly`, `b0Poly`, `natDegree_{a1,a0,b1,b0}Poly_le`, `q5Tilde_eq`,
  `p6Poly_eq`, `univariatePoly`, `natDegree_univariatePoly_le`,
  `natDegree_univariatePoly_eq_eight`, `resultant_eq_neg_univariatePoly`,
  `resultant_eq_neg_univariatePoly_of_ne_zero`.

## Formalization notes

- `OD_mixed.tex:451` gives `(\mathbf{G}_2 - \mathbf{P}_1) \cdot \mathbf{W}_{12}` for
  `Q^{(1)}_{000}`; here `Q1_000 = (obs.P₁ - obs.G₂) ⬝ᵥ obs.W₁₂`.
- `OD_mixed.tex:436` writes `-|\mathbf{W}_{12}|^2 \dot{\rho}_2` in `\mathfrak{q}_2`, inverting
  `\eqref{rhodot2}` (`OD_mixed.tex:508-509`); here `q2Poly_eq` has `+|\mathbf{W}_{12}|^2
  \dot{\rho}_2` and `rhoDot2Elim = -h2Poly` has the repaired sign.
-/

namespace Papers.arxiv_2312_14764

open MvPolynomial
open scoped Matrix

public section

private lemma vec6_0 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varRhoDot1 = a := rfl
private lemma vec6_1 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varRhoDot2 = b := rfl
private lemma vec6_2 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varXi1 = c := rfl
private lemma vec6_3 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varZ2 = d := rfl
private lemma vec6_4 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varZeta1 = e := rfl
private lemma vec6_5 {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] varRho2 = f := rfl

/-! ### 1. Basis Reconstruction and Ideal Equivalence (`OD_mixed.tex:364-393`) -/

/-- Cofactor / Cramer reconstruction in `R³`. -/
lemma triple_product_smul_eq {R : Type*} [CommRing R] (u₁ u₂ u₃ v : Fin 3 → R) :
    (u₁ ⬝ᵥ (u₂ ⨯₃ u₃)) • v =
      (v ⬝ᵥ u₁) • (u₂ ⨯₃ u₃) + (v ⬝ᵥ u₂) • (u₃ ⨯₃ u₁) + (v ⬝ᵥ u₃) • (u₁ ⨯₃ u₂) := by
  ext i; fin_cases i <;> simp [dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

/-- Over any `ℝ`-algebra `R`, a 3-vector vanishes iff its projections onto a real basis vanish. -/
lemma vec_eq_zero_iff_dot_basis_eq_zero {R : Type*} [CommRing R] [Algebra ℝ R]
    {u₁ u₂ u₃ : Fin 3 → ℝ} (hdet : u₁ ⬝ᵥ (u₂ ⨯₃ u₃) ≠ 0) (v : Fin 3 → R) :
    v = 0 ↔ v ⬝ᵥ liftVec u₁ = 0 ∧ v ⬝ᵥ liftVec u₂ = 0 ∧ v ⬝ᵥ liftVec u₃ = 0 := by
  refine ⟨fun h ↦ by simp [h], fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  have h := triple_product_smul_eq (liftVec (R := R) u₁) (liftVec u₂) (liftVec u₃) v
  rw [liftVec_crossProduct, liftVec_dotProduct, h1, h2, h3] at h
  simpa [smul_smul, ← map_mul, inv_mul_cancel₀ hdet] using
    congr_arg (fun w ↦ algebraMap ℝ R (u₁ ⬝ᵥ (u₂ ⨯₃ u₃))⁻¹ • w) h

/-- Over `MvPolynomial (Fin 6) ℝ`, the ideal of components of `v` equals the ideal of its
projections onto any real basis. -/
lemma span_range_eq_span_dot_basis {u₁ u₂ u₃ : Fin 3 → ℝ} (hdet : u₁ ⬝ᵥ (u₂ ⨯₃ u₃) ≠ 0)
    (v : Fin 3 → MvPolynomial (Fin 6) ℝ) :
    Ideal.span (Set.range v) =
      Ideal.span ({v ⬝ᵥ liftVec u₁, v ⬝ᵥ liftVec u₂, v ⬝ᵥ liftVec u₃} :
        Set (MvPolynomial (Fin 6) ℝ)) := by
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨i, rfl⟩
    have hi := congr_fun (triple_product_smul_eq (liftVec (R := MvPolynomial (Fin 6) ℝ) u₁)
      (liftVec u₂) (liftVec u₃) v) i
    have hi' : v i = C (u₁ ⬝ᵥ (u₂ ⨯₃ u₃))⁻¹ * ((v ⬝ᵥ liftVec u₁) * C ((u₂ ⨯₃ u₃) i) +
        (v ⬝ᵥ liftVec u₂) * C ((u₃ ⨯₃ u₁) i) + (v ⬝ᵥ liftVec u₃) * C ((u₁ ⨯₃ u₂) i)) := by
      rw [liftVec_crossProduct, liftVec_crossProduct, liftVec_crossProduct,
        liftVec_dotProduct] at hi
      have h0 : C (u₁ ⬝ᵥ (u₂ ⨯₃ u₃)) * v i = (v ⬝ᵥ liftVec u₁) * C ((u₂ ⨯₃ u₃) i) +
          (v ⬝ᵥ liftVec u₂) * C ((u₃ ⨯₃ u₁) i) + (v ⬝ᵥ liftVec u₃) * C ((u₁ ⨯₃ u₂) i) := by
        simpa [MvPolynomial.algebraMap_eq] using hi
      rw [← h0, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet, map_one, one_mul]
    rw [hi']
    exact Ideal.mul_mem_left _ _ (Ideal.add_mem _ (Ideal.add_mem _
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
      (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))))
  · rintro p (rfl | rfl | rfl) <;>
      simp only [dotProduct, Fin.sum_univ_three] <;>
      exact Ideal.add_mem _ (Ideal.add_mem _
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨2, rfl⟩))

/-- Triple product of the angular-momentum projection basis. -/
lemma det_angmom_proj_basis (obs : MixedObservation) :
    obs.W₁₂ ⬝ᵥ ((obs.D₁ ⨯₃ obs.W₁₂) ⨯₃ (obs.D₂ ⨯₃ obs.W₁₂)) = (obs.W₁₂ ⬝ᵥ obs.W₁₂) ^ 2 := by
  rw [obs.W₁₂_def]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

/-- Triple product of the Laplace–Lenz projection basis. -/
lemma det_lenz_proj_basis (obs : MixedObservation) :
    (obs.D₁ ⨯₃ obs.D₂) ⬝ᵥ (obs.r₁ ⨯₃ obs.erho₂) =
      -(obs.r₁ ⬝ᵥ obs.D₂) * (obs.D₁ ⬝ᵥ obs.erho₂) := by
  rw [cross_dot_cross, dotProduct_comm obs.D₁ obs.r₁, obs.r₁_dot_D₁, zero_mul, zero_sub,
    dotProduct_comm obs.D₂ obs.r₁]; ring

/-- `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0` and `\mathbf{D}_1 \cdot \hat{\mathbf{e}}_2^\rho
\neq 0` imply `\mathbf{W}_{12} \neq \mathbf{0}`. -/
lemma W₁₂_ne_zero_of_proj_ne_zero (obs : MixedObservation)
    (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD1e2 : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0) : obs.W₁₂ ≠ 0 := by
  intro hW; have h := det_lenz_proj_basis obs
  rw [← obs.W₁₂_def, hW, zero_dotProduct] at h
  exact (mul_ne_zero (neg_ne_zero.mpr hr1D2) hD1e2) h.symm

/-- `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0` and `\mathbf{D}_1 \neq \mathbf{0}` imply
`\mathbf{W}_{12} \neq \mathbf{0}`. -/
lemma W₁₂_ne_zero_of_D₁_ne_zero (obs : MixedObservation)
    (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD₁ : obs.D₁ ≠ 0) : obs.W₁₂ ≠ 0 := by
  intro hW
  have h : obs.r₁ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂) = -(obs.D₁ ⬝ᵥ obs.D₁) * (obs.r₁ ⬝ᵥ obs.D₂) := by
    rw [obs.W₁₂_def, cross_cross_eq_smul_sub_smul', dotProduct_sub, dotProduct_smul,
      dotProduct_smul, obs.r₁_dot_D₁]; simp [smul_eq_mul]
  rw [hW, map_zero, dotProduct_zero] at h
  exact (mul_ne_zero (neg_ne_zero.mpr ((dotProduct_self_eq_zero_iff obs.D₁).not.mpr hD₁)) hr1D2)
    h.symm

/-- When `\mathbf{W}_{12} \neq \mathbf{0}`, `\langle \mathfrak{q}_1, \mathfrak{q}_2, \mathfrak{q}_3
\rangle = \langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
theorem span_q1_q2_q3_eq_span_c_diff (obs : MixedObservation) (hW : obs.W₁₂ ≠ 0) :
    Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) =
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  have hdet : obs.W₁₂ ⬝ᵥ ((obs.D₁ ⨯₃ obs.W₁₂) ⨯₃ (obs.D₂ ⨯₃ obs.W₁₂)) ≠ 0 := by
    rw [det_angmom_proj_basis]
    exact pow_ne_zero 2 ((dotProduct_self_eq_zero_iff obs.W₁₂).not.mpr hW)
  rw [q1Poly_def, q2Poly_def, q3Poly_def]
  exact (span_range_eq_span_dot_basis hdet (c₁Poly obs - c₂Poly obs)).symm

/-- Under `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0` and
`\mathbf{D}_1 \cdot \hat{\mathbf{e}}_2^\rho \neq 0`, `odIdeal obs` is generated by
`\mathfrak{q}_1, \dots, \mathfrak{q}_7`. -/
theorem odIdeal_eq_span_q1_to_q7 (obs : MixedObservation)
    (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD1e2 : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0) :
    odIdeal obs = Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs,
      q4Poly obs, q5Poly obs, q6Poly obs, q7Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
  have hdetL : obs.D₁ ⬝ᵥ (obs.D₂ ⨯₃ (obs.r₁ ⨯₃ obs.erho₂)) ≠ 0 := by
    rw [← triple_product_permutation, dotProduct_comm, det_lenz_proj_basis]
    exact mul_ne_zero (neg_ne_zero.mpr hr1D2) hD1e2
  have hc := (span_q1_q2_q3_eq_span_c_diff obs (W₁₂_ne_zero_of_proj_ne_zero obs hr1D2 hD1e2)).symm
  have hL : Ideal.span (Set.range fun i : Fin 3 ↦ muL₁Poly obs i - muL₂TildePoly obs i) =
      Ideal.span ({q4Poly obs, q5Poly obs, q6Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
    rw [q4Poly_def, q5Poly_def, q6Poly_def]
    exact span_range_eq_span_dot_basis hdetL (muL₁Poly obs - muL₂TildePoly obs)
  rw [odIdeal_def, Ideal.span_union, Ideal.span_union, hc, hL, ← q7Poly_def,
    ← Ideal.span_union, ← Ideal.span_union]
  congr 1; ext p; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

/-- Pointwise equivalence over any `ℝ`-algebra `R` between the 7-equation reduced system and
`\mathfrak{q}_1 = \dots = \mathfrak{q}_7 = 0`. -/
theorem satisfiesReducedSystem_iff_aeval_q1_to_q7 {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD1e2 : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0)
    (x : Fin 6 → R) :
    SatisfiesReducedSystem obs x ↔
      aeval x (q1Poly obs) = 0 ∧ aeval x (q2Poly obs) = 0 ∧ aeval x (q3Poly obs) = 0 ∧
      aeval x (q4Poly obs) = 0 ∧ aeval x (q5Poly obs) = 0 ∧ aeval x (q6Poly obs) = 0 ∧
      aeval x (q7Poly obs) = 0 := by
  rw [satisfiesReducedSystem_iff_forall_aeval_odIdeal, odIdeal_eq_span_q1_to_q7 obs hr1D2 hD1e2]
  refine ⟨fun h ↦ ⟨h _ (Ideal.subset_span (by simp)), h _ (Ideal.subset_span (by simp)),
      h _ (Ideal.subset_span (by simp)), h _ (Ideal.subset_span (by simp)),
      h _ (Ideal.subset_span (by simp)), h _ (Ideal.subset_span (by simp)),
      h _ (Ideal.subset_span (by simp))⟩, fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ p hp ↦
    (Ideal.span_le (I := RingHom.ker (aeval x).toRingHom)).mpr (by
      rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        simp [RingHom.mem_ker, h1, h2, h3, h4, h5, h6, h7]) hp⟩

/-! ### 2. Section 4.1: Angular Momentum Expansion -/

/-- The `\dot{\rho}_1, \dot{\rho}_2`-free vector `\mathbf{J}(\xi_1, \zeta_1, \rho_2)`. -/
noncomputable def JVal {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) : Fin 3 → R :=
  x varXi1 • liftVec obs.N₁ + x varZeta1 • liftVec obs.O₁ -
    x varRho2 ^ 2 • liftVec obs.E₂ - x varRho2 • liftVec obs.F₂ + liftVec (obs.P₁ - obs.G₂)

lemma JVal_def {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation) (x : Fin 6 → R) :
    JVal obs x = x varXi1 • liftVec obs.N₁ + x varZeta1 • liftVec obs.O₁ -
      x varRho2 ^ 2 • liftVec obs.E₂ - x varRho2 • liftVec obs.F₂ +
      liftVec (obs.P₁ - obs.G₂) := by rfl

/-- Polynomial version of `\mathbf{J}(\xi_1, \zeta_1, \rho_2)`. -/
noncomputable def JPoly (obs : MixedObservation) : Fin 3 → MvPolynomial (Fin 6) ℝ := JVal obs X

lemma JPoly_def (obs : MixedObservation) : JPoly obs = JVal obs X := by rfl

/-- Linear expansion `\mathbf{c}_1 = \mathbf{D}_1 \dot{\rho}_1 + \mathbf{N}_1 \xi_1 +
\mathbf{O}_1 \zeta_1 + \mathbf{P}_1`. -/
theorem c₁Val_eq_linear {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) :
    c₁Val obs x = x varRhoDot1 • liftVec obs.D₁ + x varXi1 • liftVec obs.N₁ +
      x varZeta1 • liftVec obs.O₁ + liftVec obs.P₁ := by
  rw [c₁Val_def, angularMomentum_def, r₁Val_def, v₁Val_def, map_add, map_add, map_add,
    map_smul, map_smul, map_smul, liftVec_crossProduct, liftVec_crossProduct,
    liftVec_crossProduct, liftVec_crossProduct, ← obs.D₁_eq_r₁_cross_erho₁,
    ← obs.N₁_def, ← obs.O₁_def, ← obs.P₁_def]; abel

/-- Polynomial expansion `\mathbf{c}_2 = \mathbf{D}_2 \dot{\rho}_2 + \mathbf{E}_2 \rho_2^2 +
\mathbf{F}_2 \rho_2 + \mathbf{G}_2`. -/
theorem c₂Val_eq_poly {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) :
    c₂Val obs x = x varRhoDot2 • liftVec obs.D₂ + x varRho2 ^ 2 • liftVec obs.E₂ +
      x varRho2 • liftVec obs.F₂ + liftVec obs.G₂ := by
  have hF : obs.q₂ ⨯₃ obs.eperp₂ + obs.erho₂ ⨯₃ obs.qdot₂ = obs.F₂ := by
    rw [obs.F₂_def, obs.eperp₂_def, perpRate_def, map_add, map_smul, map_smul,
      obs.ealpha₂_def, obs.edelta₂_def]
  rw [c₂Val_def, angularMomentum_def, r₂Val_def, v₂Val_def]
  simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self, smul_zero,
    add_zero, liftVec_crossProduct, ← obs.G₂_def, ← obs.D₂_def, ← obs.E₂_eq_erho₂_cross_eperp₂,
    smul_smul, ← sq, ← hF, liftVec_add, smul_add]; abel

/-- Angular momentum difference `\mathbf{c}_1 - \mathbf{c}_2 = \mathbf{D}_1 \dot{\rho}_1 -
\mathbf{D}_2 \dot{\rho}_2 + \mathbf{J}(\xi_1, \zeta_1, \rho_2)`. -/
theorem c₁Val_sub_c₂Val_eq {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    (x : Fin 6 → R) :
    c₁Val obs x - c₂Val obs x =
      x varRhoDot1 • liftVec obs.D₁ - x varRhoDot2 • liftVec obs.D₂ + JVal obs x := by
  rw [c₁Val_eq_linear, c₂Val_eq_poly, JVal, liftVec_sub]; abel

/-! ### 3. Section 4.2: Variable Elimination -/

private lemma cross_dot_cross_cross (r u v d : Fin 3 → ℝ) :
    (r ⨯₃ u) ⬝ᵥ ((r ⨯₃ v) ⨯₃ d) = (r ⬝ᵥ (u ⨯₃ v)) * (r ⬝ᵥ d) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

namespace MixedObservation

/-- Coefficient `Q^{(1)}_{100} = \mathbf{N}_1 \cdot \mathbf{W}_{12}`. -/
noncomputable def Q1_100 (obs : MixedObservation) : ℝ := obs.N₁ ⬝ᵥ obs.W₁₂
/-- Coefficient `Q^{(1)}_{010} = \mathbf{O}_1 \cdot \mathbf{W}_{12}`. -/
noncomputable def Q1_010 (obs : MixedObservation) : ℝ := obs.O₁ ⬝ᵥ obs.W₁₂
/-- Coefficient `Q^{(1)}_{002} = -\mathbf{E}_2 \cdot \mathbf{W}_{12}`. -/
noncomputable def Q1_002 (obs : MixedObservation) : ℝ := -(obs.E₂ ⬝ᵥ obs.W₁₂)
/-- Coefficient `Q^{(1)}_{001} = -\mathbf{F}_2 \cdot \mathbf{W}_{12}`. -/
noncomputable def Q1_001 (obs : MixedObservation) : ℝ := -(obs.F₂ ⬝ᵥ obs.W₁₂)
/-- Coefficient `Q^{(1)}_{000} = (\mathbf{P}_1 - \mathbf{G}_2) \cdot \mathbf{W}_{12}`. -/
noncomputable def Q1_000 (obs : MixedObservation) : ℝ := (obs.P₁ - obs.G₂) ⬝ᵥ obs.W₁₂

/-- Coefficient `Q^{(2)}_{100} = \mathbf{N}_1 \cdot (\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def Q2_100 (obs : MixedObservation) : ℝ := obs.N₁ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂)
/-- Coefficient `Q^{(2)}_{010} = \mathbf{O}_1 \cdot (\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def Q2_010 (obs : MixedObservation) : ℝ := obs.O₁ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂)
/-- Coefficient `Q^{(2)}_{002} = -\mathbf{E}_2 \cdot (\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def Q2_002 (obs : MixedObservation) : ℝ := -(obs.E₂ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂))
/-- Coefficient `Q^{(2)}_{001} = -\mathbf{F}_2 \cdot (\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def Q2_001 (obs : MixedObservation) : ℝ := -(obs.F₂ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂))
/-- Coefficient `Q^{(2)}_{000} = (\mathbf{P}_1 - \mathbf{G}_2) \cdot
(\mathbf{D}_1 \times \mathbf{W}_{12})`. -/
noncomputable def Q2_000 (obs : MixedObservation) : ℝ := (obs.P₁ - obs.G₂) ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂)

/-- Coefficient `Q^{(3)}_{100} = \mathbf{N}_1 \cdot (\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def Q3_100 (obs : MixedObservation) : ℝ := obs.N₁ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂)
/-- Coefficient `Q^{(3)}_{010} = \mathbf{O}_1 \cdot (\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def Q3_010 (obs : MixedObservation) : ℝ := obs.O₁ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂)
/-- Coefficient `Q^{(3)}_{002} = -\mathbf{E}_2 \cdot (\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def Q3_002 (obs : MixedObservation) : ℝ := -(obs.E₂ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂))
/-- Coefficient `Q^{(3)}_{001} = -\mathbf{F}_2 \cdot (\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def Q3_001 (obs : MixedObservation) : ℝ := -(obs.F₂ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂))
/-- Coefficient `Q^{(3)}_{000} = (\mathbf{P}_1 - \mathbf{G}_2) \cdot
(\mathbf{D}_2 \times \mathbf{W}_{12})`. -/
noncomputable def Q3_000 (obs : MixedObservation) : ℝ := (obs.P₁ - obs.G₂) ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂)

lemma Q1_100_def (obs : MixedObservation) : obs.Q1_100 = obs.N₁ ⬝ᵥ obs.W₁₂ := by rfl
lemma Q1_010_def (obs : MixedObservation) : obs.Q1_010 = obs.O₁ ⬝ᵥ obs.W₁₂ := by rfl
lemma Q1_002_def (obs : MixedObservation) : obs.Q1_002 = -(obs.E₂ ⬝ᵥ obs.W₁₂) := by rfl
lemma Q1_001_def (obs : MixedObservation) : obs.Q1_001 = -(obs.F₂ ⬝ᵥ obs.W₁₂) := by rfl
lemma Q1_000_def (obs : MixedObservation) : obs.Q1_000 = (obs.P₁ - obs.G₂) ⬝ᵥ obs.W₁₂ := by rfl
lemma Q2_100_def (obs : MixedObservation) : obs.Q2_100 = obs.N₁ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂) := by rfl
lemma Q2_010_def (obs : MixedObservation) : obs.Q2_010 = obs.O₁ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂) := by rfl
lemma Q2_002_def (obs : MixedObservation) : obs.Q2_002 = -(obs.E₂ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂)) := by rfl
lemma Q2_001_def (obs : MixedObservation) : obs.Q2_001 = -(obs.F₂ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂)) := by rfl
lemma Q2_000_def (obs : MixedObservation) :
    obs.Q2_000 = (obs.P₁ - obs.G₂) ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂) := by rfl
lemma Q3_100_def (obs : MixedObservation) : obs.Q3_100 = obs.N₁ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂) := by rfl
lemma Q3_010_def (obs : MixedObservation) : obs.Q3_010 = obs.O₁ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂) := by rfl
lemma Q3_002_def (obs : MixedObservation) : obs.Q3_002 = -(obs.E₂ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂)) := by rfl
lemma Q3_001_def (obs : MixedObservation) : obs.Q3_001 = -(obs.F₂ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂)) := by rfl
lemma Q3_000_def (obs : MixedObservation) :
    obs.Q3_000 = (obs.P₁ - obs.G₂) ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂) := by rfl

/-- Factorization `Q^{(1)}_{100} = -(\mathbf{r}_1 \cdot \hat{\mathbf{e}}_1^\delta)
(\mathbf{r}_1 \cdot \mathbf{D}_2)`. -/
theorem Q1_100_eq (obs : MixedObservation) :
    obs.Q1_100 = -(obs.r₁ ⬝ᵥ obs.edelta₁) * (obs.r₁ ⬝ᵥ obs.D₂) := by
  rw [Q1_100, obs.W₁₂_def, obs.N₁_def, obs.D₁_eq_r₁_cross_erho₁, cross_dot_cross_cross,
    obs.ealpha₁_def, obs.erho₁_def, eastUnit_cross_lineOfSight, ← obs.edelta₁_def, dotProduct_neg]

/-- Factorization `Q^{(1)}_{010} = (\mathbf{r}_1 \cdot \hat{\mathbf{e}}_1^\alpha)
(\mathbf{r}_1 \cdot \mathbf{D}_2)`. -/
theorem Q1_010_eq (obs : MixedObservation) :
    obs.Q1_010 = (obs.r₁ ⬝ᵥ obs.ealpha₁) * (obs.r₁ ⬝ᵥ obs.D₂) := by
  rw [Q1_010, obs.W₁₂_def, obs.O₁_def, obs.D₁_eq_r₁_cross_erho₁, cross_dot_cross_cross,
    obs.edelta₁_def, obs.erho₁_def, northUnit_cross_lineOfSight, ← obs.ealpha₁_def]

/-- `\mathbf{D}_1 = \mathbf{0} \iff \mathbf{r}_1 \cdot \hat{\mathbf{e}}_1^\alpha = 0 \wedge
\mathbf{r}_1 \cdot \hat{\mathbf{e}}_1^\delta = 0`. -/
theorem D₁_eq_zero_iff (obs : MixedObservation) :
    obs.D₁ = 0 ↔ obs.r₁ ⬝ᵥ obs.ealpha₁ = 0 ∧ obs.r₁ ⬝ᵥ obs.edelta₁ = 0 := by
  have hdet : obs.erho₁ ⬝ᵥ (obs.ealpha₁ ⨯₃ obs.edelta₁) ≠ 0 := by
    rw [obs.erho₁_def, obs.ealpha₁_def, obs.edelta₁_def, eastUnit_cross_northUnit,
      lineOfSight_dot_self]; exact one_ne_zero
  have hiff := vec_eq_zero_iff_dot_basis_eq_zero (R := ℝ) hdet obs.D₁
  simp only [liftVec_real] at hiff
  rw [hiff, show obs.D₁ ⬝ᵥ obs.erho₁ = 0 by rw [obs.D₁_eq_r₁_cross_erho₁, dotProduct_comm,
      dot_cross_self],
    show obs.D₁ ⬝ᵥ obs.ealpha₁ = obs.r₁ ⬝ᵥ obs.edelta₁ by
      rw [obs.D₁_eq_r₁_cross_erho₁, dotProduct_comm, triple_product_permutation,
        obs.erho₁_def, obs.ealpha₁_def, lineOfSight_cross_eastUnit, ← obs.edelta₁_def],
    show obs.D₁ ⬝ᵥ obs.edelta₁ = -(obs.r₁ ⬝ᵥ obs.ealpha₁) by
      rw [obs.D₁_eq_r₁_cross_erho₁, dotProduct_comm, triple_product_permutation,
        obs.erho₁_def, obs.edelta₁_def, lineOfSight_cross_northUnit, ← obs.ealpha₁_def,
        dotProduct_neg]]
  simp [and_comm]

/-- Vanishing criterion for both `Q^{(1)}_{100}` and `Q^{(1)}_{010}`. -/
theorem Q1_100_and_Q1_010_eq_zero_iff (obs : MixedObservation) :
    obs.Q1_100 = 0 ∧ obs.Q1_010 = 0 ↔ obs.r₁ ⬝ᵥ obs.D₂ = 0 ∨ obs.D₁ = 0 := by
  rw [obs.Q1_100_eq, obs.Q1_010_eq, obs.D₁_eq_zero_iff, mul_eq_zero, mul_eq_zero, neg_eq_zero]
  tauto

/-- Nonvanishing of `Q^{(1)}_{100}` implies `\mathbf{W}_{12} \neq \mathbf{0}`. -/
lemma W₁₂_ne_zero_of_Q1_100_ne_zero (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    obs.W₁₂ ≠ 0 := fun hW ↦ hQ (by rw [Q1_100, hW, dotProduct_zero])

/-- Nonvanishing of `Q^{(1)}_{100}` implies `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0`. -/
lemma r₁_dot_D₂_ne_zero_of_Q1_100_ne_zero (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    obs.r₁ ⬝ᵥ obs.D₂ ≠ 0 := fun h ↦ hQ (by rw [obs.Q1_100_eq, h, mul_zero])

end MixedObservation

private lemma c_diff_dot_liftVec (obs : MixedObservation) (u : Fin 3 → ℝ) :
    (c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec u =
      C (obs.D₁ ⬝ᵥ u) * X varRhoDot1 - C (obs.D₂ ⬝ᵥ u) * X varRhoDot2 +
      C (obs.N₁ ⬝ᵥ u) * X varXi1 + C (obs.O₁ ⬝ᵥ u) * X varZeta1 +
      C (-(obs.E₂ ⬝ᵥ u)) * X varRho2 ^ 2 + C (-(obs.F₂ ⬝ᵥ u)) * X varRho2 +
      C ((obs.P₁ - obs.G₂) ⬝ᵥ u) := by
  rw [c₁Poly_def, c₂Poly_def, c₁Val_sub_c₂Val_eq, JVal]
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul, liftVec_dotProduct,
    MvPolynomial.algebraMap_eq, map_neg]; ring

/-- Polynomial expansion of `\mathfrak{q}_1`. -/
theorem q1Poly_eq (obs : MixedObservation) :
    q1Poly obs = C obs.Q1_100 * X varXi1 + C obs.Q1_010 * X varZeta1 +
      C obs.Q1_002 * X varRho2 ^ 2 + C obs.Q1_001 * X varRho2 + C obs.Q1_000 := by
  rw [q1Poly_def, c_diff_dot_liftVec, show obs.D₁ ⬝ᵥ obs.W₁₂ = 0 by rw [obs.W₁₂_def,
    dot_self_cross], show obs.D₂ ⬝ᵥ obs.W₁₂ = 0 by rw [obs.W₁₂_def, dot_cross_self]]
  simp [MixedObservation.Q1_100, MixedObservation.Q1_010, MixedObservation.Q1_002,
    MixedObservation.Q1_001, MixedObservation.Q1_000]

/-- Polynomial expansion of `\mathfrak{q}_2` with leading term
`+|\mathbf{W}_{12}|^2 \dot{\rho}_2`. -/
theorem q2Poly_eq (obs : MixedObservation) :
    q2Poly obs = C (obs.W₁₂ ⬝ᵥ obs.W₁₂) * X varRhoDot2 +
      C obs.Q2_100 * X varXi1 + C obs.Q2_010 * X varZeta1 +
      C obs.Q2_002 * X varRho2 ^ 2 + C obs.Q2_001 * X varRho2 + C obs.Q2_000 := by
  have h2 : obs.D₂ ⬝ᵥ (obs.D₁ ⨯₃ obs.W₁₂) = -(obs.W₁₂ ⬝ᵥ obs.W₁₂) := by
    rw [obs.W₁₂_def]; simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [q2Poly_def, c_diff_dot_liftVec, dot_self_cross, h2]
  simp only [map_zero, zero_mul, map_neg, neg_mul, sub_neg_eq_add, MixedObservation.Q2_100,
    MixedObservation.Q2_010, MixedObservation.Q2_002, MixedObservation.Q2_001,
    MixedObservation.Q2_000]; ring

/-- Polynomial expansion of `\mathfrak{q}_3`. -/
theorem q3Poly_eq (obs : MixedObservation) :
    q3Poly obs = C (obs.W₁₂ ⬝ᵥ obs.W₁₂) * X varRhoDot1 +
      C obs.Q3_100 * X varXi1 + C obs.Q3_010 * X varZeta1 +
      C obs.Q3_002 * X varRho2 ^ 2 + C obs.Q3_001 * X varRho2 + C obs.Q3_000 := by
  have h1 : obs.D₁ ⬝ᵥ (obs.D₂ ⨯₃ obs.W₁₂) = obs.W₁₂ ⬝ᵥ obs.W₁₂ := by
    rw [obs.W₁₂_def]; simp only [dotProduct, Fin.sum_univ_three, cross_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rw [q3Poly_def, c_diff_dot_liftVec, h1, dot_self_cross]
  simp only [map_zero, zero_mul, sub_zero, MixedObservation.Q3_100, MixedObservation.Q3_010,
    MixedObservation.Q3_002, MixedObservation.Q3_001, MixedObservation.Q3_000]

/-- Coefficient of `\zeta_1` in `h_1`. -/
noncomputable def h1ZetaCoeff (obs : MixedObservation) : ℝ := obs.Q1_010 / obs.Q1_100
/-- Coefficient of `\zeta_1` in `h_2`. -/
noncomputable def h2ZetaCoeff (obs : MixedObservation) : ℝ :=
  (obs.Q2_010 * obs.Q1_100 - obs.Q1_010 * obs.Q2_100) / ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100)
/-- Coefficient of `\zeta_1` in `h_3`. -/
noncomputable def h3ZetaCoeff (obs : MixedObservation) : ℝ :=
  (obs.Q3_010 * obs.Q1_100 - obs.Q1_010 * obs.Q3_100) / ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100)

/-- Quadratic `\rho_2`-part of `h_1`. -/
noncomputable def h1RhoPoly (obs : MixedObservation) : Polynomial ℝ :=
  Polynomial.C (obs.Q1_002 / obs.Q1_100) * Polynomial.X ^ 2 +
    Polynomial.C (obs.Q1_001 / obs.Q1_100) * Polynomial.X + Polynomial.C (obs.Q1_000 / obs.Q1_100)

/-- Quadratic `\rho_2`-part of `h_2`. -/
noncomputable def h2RhoPoly (obs : MixedObservation) : Polynomial ℝ :=
  let d := (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100
  Polynomial.C ((obs.Q2_002 * obs.Q1_100 - obs.Q1_002 * obs.Q2_100) / d) * Polynomial.X ^ 2 +
    Polynomial.C ((obs.Q2_001 * obs.Q1_100 - obs.Q1_001 * obs.Q2_100) / d) * Polynomial.X +
    Polynomial.C ((obs.Q2_000 * obs.Q1_100 - obs.Q1_000 * obs.Q2_100) / d)

/-- Quadratic `\rho_2`-part of `h_3`. -/
noncomputable def h3RhoPoly (obs : MixedObservation) : Polynomial ℝ :=
  let d := (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100
  Polynomial.C ((obs.Q3_002 * obs.Q1_100 - obs.Q1_002 * obs.Q3_100) / d) * Polynomial.X ^ 2 +
    Polynomial.C ((obs.Q3_001 * obs.Q1_100 - obs.Q1_001 * obs.Q3_100) / d) * Polynomial.X +
    Polynomial.C ((obs.Q3_000 * obs.Q1_100 - obs.Q1_000 * obs.Q3_100) / d)

/-- Bivariate polynomial `h_1(\zeta_1, \rho_2)` in `\tilde{\mathfrak{q}}_1 = \xi_1 + h_1`. -/
noncomputable def h1Poly (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  C (h1ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h1RhoPoly obs)
/-- Bivariate polynomial `h_2(\zeta_1, \rho_2)` in `\tilde{\mathfrak{q}}_2 = \dot{\rho}_2 + h_2`. -/
noncomputable def h2Poly (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  C (h2ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h2RhoPoly obs)
/-- Bivariate polynomial `h_3(\zeta_1, \rho_2)` in `\tilde{\mathfrak{q}}_3 = \dot{\rho}_1 + h_3`. -/
noncomputable def h3Poly (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  C (h3ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h3RhoPoly obs)

/-- Eliminated expression for `\xi_1(\zeta_1, \rho_2)`. -/
noncomputable def xi1Elim (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ := -h1Poly obs
/-- Eliminated expression for `\dot{\rho}_2(\zeta_1, \rho_2)` (with leading minus sign). -/
noncomputable def rhoDot2Elim (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ := -h2Poly obs
/-- Eliminated expression for `\dot{\rho}_1(\zeta_1, \rho_2)`. -/
noncomputable def rhoDot1Elim (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ := -h3Poly obs

/-- Monic eliminated generator `\tilde{\mathfrak{q}}_1 = \xi_1 + h_1(\zeta_1, \rho_2)`. -/
noncomputable def q1Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  X varXi1 + rename ![varZeta1, varRho2] (h1Poly obs)
/-- Monic eliminated generator `\tilde{\mathfrak{q}}_2 = \dot{\rho}_2 + h_2(\zeta_1, \rho_2)`. -/
noncomputable def q2Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  X varRhoDot2 + rename ![varZeta1, varRho2] (h2Poly obs)
/-- Monic eliminated generator `\tilde{\mathfrak{q}}_3 = \dot{\rho}_1 + h_3(\zeta_1, \rho_2)`. -/
noncomputable def q3Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  X varRhoDot1 + rename ![varZeta1, varRho2] (h3Poly obs)

lemma h1ZetaCoeff_def (obs : MixedObservation) : h1ZetaCoeff obs = obs.Q1_010 / obs.Q1_100 := by rfl
lemma h2ZetaCoeff_def (obs : MixedObservation) : h2ZetaCoeff obs =
    (obs.Q2_010 * obs.Q1_100 - obs.Q1_010 * obs.Q2_100) / ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100) := by
  rfl
lemma h3ZetaCoeff_def (obs : MixedObservation) : h3ZetaCoeff obs =
    (obs.Q3_010 * obs.Q1_100 - obs.Q1_010 * obs.Q3_100) / ((obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100) := by
  rfl
lemma h1RhoPoly_def (obs : MixedObservation) : h1RhoPoly obs =
    Polynomial.C (obs.Q1_002 / obs.Q1_100) * Polynomial.X ^ 2 +
      Polynomial.C (obs.Q1_001 / obs.Q1_100) * Polynomial.X +
      Polynomial.C (obs.Q1_000 / obs.Q1_100) := by rfl
lemma h2RhoPoly_def (obs : MixedObservation) : h2RhoPoly obs =
    let d := (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100
    Polynomial.C ((obs.Q2_002 * obs.Q1_100 - obs.Q1_002 * obs.Q2_100) / d) * Polynomial.X ^ 2 +
      Polynomial.C ((obs.Q2_001 * obs.Q1_100 - obs.Q1_001 * obs.Q2_100) / d) * Polynomial.X +
      Polynomial.C ((obs.Q2_000 * obs.Q1_100 - obs.Q1_000 * obs.Q2_100) / d) := by rfl
lemma h3RhoPoly_def (obs : MixedObservation) : h3RhoPoly obs =
    let d := (obs.W₁₂ ⬝ᵥ obs.W₁₂) * obs.Q1_100
    Polynomial.C ((obs.Q3_002 * obs.Q1_100 - obs.Q1_002 * obs.Q3_100) / d) * Polynomial.X ^ 2 +
      Polynomial.C ((obs.Q3_001 * obs.Q1_100 - obs.Q1_001 * obs.Q3_100) / d) * Polynomial.X +
      Polynomial.C ((obs.Q3_000 * obs.Q1_100 - obs.Q1_000 * obs.Q3_100) / d) := by rfl
lemma h1Poly_def (obs : MixedObservation) :
    h1Poly obs = C (h1ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h1RhoPoly obs) := by
  rfl
lemma h2Poly_def (obs : MixedObservation) :
    h2Poly obs = C (h2ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h2RhoPoly obs) := by
  rfl
lemma h3Poly_def (obs : MixedObservation) :
    h3Poly obs = C (h3ZetaCoeff obs) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (h3RhoPoly obs) := by
  rfl
lemma xi1Elim_def (obs : MixedObservation) : xi1Elim obs = -h1Poly obs := by rfl
lemma rhoDot2Elim_def (obs : MixedObservation) : rhoDot2Elim obs = -h2Poly obs := by rfl
lemma rhoDot1Elim_def (obs : MixedObservation) : rhoDot1Elim obs = -h3Poly obs := by rfl
lemma q1Tilde_def (obs : MixedObservation) :
    q1Tilde obs = X varXi1 + rename ![varZeta1, varRho2] (h1Poly obs) := by rfl
lemma q2Tilde_def (obs : MixedObservation) :
    q2Tilde obs = X varRhoDot2 + rename ![varZeta1, varRho2] (h2Poly obs) := by rfl
lemma q3Tilde_def (obs : MixedObservation) :
    q3Tilde obs = X varRhoDot1 + rename ![varZeta1, varRho2] (h3Poly obs) := by rfl

private lemma rename_aeval_X1_quad (a b c : ℝ) :
    rename ![varZeta1, varRho2] (Polynomial.aeval (X (1 : Fin 2))
      (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c)) =
    C a * X varRho2 ^ 2 + C b * X varRho2 + C c := by
  simp only [map_add, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq, rename_C, rename_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Relation `\mathfrak{q}_1 = Q^{(1)}_{100} \tilde{\mathfrak{q}}_1`. -/
lemma q1Poly_eq_mul_q1Tilde (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    q1Poly obs = C obs.Q1_100 * q1Tilde obs := by
  rw [q1Poly_eq, q1Tilde, h1Poly, h1ZetaCoeff, h1RhoPoly, map_add, map_mul, rename_C, rename_X,
    Matrix.cons_val_zero, rename_aeval_X1_quad]
  simp only [mul_add, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hQ]; ring

private lemma q_elim_comb (obs : MixedObservation) (hW : obs.W₁₂ ≠ 0) (hQ : obs.Q1_100 ≠ 0)
    (v : Fin 6) (c100 c010 c002 c001 c000 : ℝ) :
    let w := obs.W₁₂ ⬝ᵥ obs.W₁₂; let d := w * obs.Q1_100
    C w * (X v + rename ![varZeta1, varRho2]
      (C ((c010 * obs.Q1_100 - obs.Q1_010 * c100) / d) * X 0 +
      Polynomial.aeval (X (1 : Fin 2))
        (Polynomial.C ((c002 * obs.Q1_100 - obs.Q1_002 * c100) / d) * Polynomial.X ^ 2 +
          Polynomial.C ((c001 * obs.Q1_100 - obs.Q1_001 * c100) / d) * Polynomial.X +
          Polynomial.C ((c000 * obs.Q1_100 - obs.Q1_000 * c100) / d)))) +
      C c100 * q1Tilde obs =
    C w * X v + C c100 * X varXi1 + C c010 * X varZeta1 +
      C c002 * X varRho2 ^ 2 + C c001 * X varRho2 + C c000 := by
  intro w d; have hw : w ≠ 0 := (dotProduct_self_eq_zero_iff obs.W₁₂).not.mpr hW
  have hc : ∀ a b : ℝ,
      (C w * C ((a * obs.Q1_100 - b * c100) / d) + C c100 * C (b / obs.Q1_100) :
        MvPolynomial (Fin 6) ℝ) = C a := fun a b ↦ by
    rw [← map_mul, ← map_mul, ← map_add]; congr 1; dsimp only [d]; field_simp [hw, hQ]; ring
  rw [q1Tilde, h1Poly, h1ZetaCoeff, h1RhoPoly, map_add, map_mul, rename_C, rename_X,
    Matrix.cons_val_zero, rename_aeval_X1_quad, map_add, map_mul, rename_C, rename_X,
    Matrix.cons_val_zero, rename_aeval_X1_quad]
  linear_combination hc c010 obs.Q1_010 * X varZeta1 + hc c002 obs.Q1_002 * X varRho2 ^ 2 +
    hc c001 obs.Q1_001 * X varRho2 + hc c000 obs.Q1_000

/-- Equivalence of `\langle \mathfrak{q}_1, \mathfrak{q}_2, \mathfrak{q}_3 \rangle` and
`\langle \tilde{\mathfrak{q}}_1, \tilde{\mathfrak{q}}_2, \tilde{\mathfrak{q}}_3 \rangle`. -/
theorem span_q1_q2_q3_eq_span_q1Tilde_q2Tilde_q3Tilde (obs : MixedObservation)
    (hW : obs.W₁₂ ≠ 0) (hQ : obs.Q1_100 ≠ 0) :
    Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) =
      Ideal.span ({q1Tilde obs, q2Tilde obs, q3Tilde obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
  have hw : obs.W₁₂ ⬝ᵥ obs.W₁₂ ≠ 0 := (dotProduct_self_eq_zero_iff obs.W₁₂).not.mpr hW
  have h1 := q1Poly_eq_mul_q1Tilde obs hQ
  have h2 : q2Poly obs = C (obs.W₁₂ ⬝ᵥ obs.W₁₂) * q2Tilde obs + C obs.Q2_100 * q1Tilde obs := by
    rw [q2Poly_eq, q2Tilde, h2Poly, h2ZetaCoeff, h2RhoPoly]
    exact (q_elim_comb obs hW hQ varRhoDot2 obs.Q2_100 obs.Q2_010 obs.Q2_002 obs.Q2_001 _).symm
  have h3 : q3Poly obs = C (obs.W₁₂ ⬝ᵥ obs.W₁₂) * q3Tilde obs + C obs.Q3_100 * q1Tilde obs := by
    rw [q3Poly_eq, q3Tilde, h3Poly, h3ZetaCoeff, h3RhoPoly]
    exact (q_elim_comb obs hW hQ varRhoDot1 obs.Q3_100 obs.Q3_010 obs.Q3_002 obs.Q3_001 _).symm
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro p (rfl | rfl | rfl)
    · rw [h1]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    · rw [h2]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    · rw [h3]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
  · have hq1 : q1Tilde obs ∈ Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs} :
        Set (MvPolynomial (Fin 6) ℝ)) := by
      rw [show q1Tilde obs = C obs.Q1_100⁻¹ * q1Poly obs by
        rw [h1, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hQ, map_one, one_mul]]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hinv : ∀ {a b : MvPolynomial (Fin 6) ℝ} {c : ℝ},
        a = C (obs.W₁₂ ⬝ᵥ obs.W₁₂) * b + C c * q1Tilde obs →
        a ∈ Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) →
        b ∈ Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
      intro a b c hab ha
      rw [show b = C (obs.W₁₂ ⬝ᵥ obs.W₁₂)⁻¹ * (a - C c * q1Tilde obs) by
        rw [hab, add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hw, map_one,
          one_mul]]
      exact Ideal.mul_mem_left _ _ (Ideal.sub_mem _ ha (Ideal.mul_mem_left _ _ hq1))
    rintro p (rfl | rfl | rfl)
    · exact hq1
    · exact hinv h2 (Ideal.subset_span (by simp))
    · exact hinv h3 (Ideal.subset_span (by simp))

private lemma sub_algHom_mem_of_X_sub_mem {J : Ideal (MvPolynomial (Fin 6) ℝ)}
    (φ : MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 6) ℝ)
    (hX : ∀ i : Fin 6, X i - φ (X i) ∈ J) (p : MvPolynomial (Fin 6) ℝ) : p - φ p ∈ J :=
  Ideal.Quotient.eq.mp (AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦
    Ideal.Quotient.eq.mpr (by simpa [neg_sub] using J.neg_mem (hX i)) :
    (Ideal.Quotient.mkₐ ℝ J).comp φ = Ideal.Quotient.mkₐ ℝ J) p).symm

private lemma algHom_eq_zero_of_mem_span_c_diff {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) (φ : MvPolynomial (Fin 6) ℝ →ₐ[ℝ] R)
    (h1 : φ (q1Tilde obs) = 0) (h2 : φ (q2Tilde obs) = 0) (h3 : φ (q3Tilde obs) = 0)
    {p : MvPolynomial (Fin 6) ℝ}
    (hp : p ∈ Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i)) : φ p = 0 := by
  have hW := obs.W₁₂_ne_zero_of_Q1_100_ne_zero hQ
  rw [← span_q1_q2_q3_eq_span_c_diff obs hW,
    span_q1_q2_q3_eq_span_q1Tilde_q2Tilde_q3Tilde obs hW hQ] at hp
  exact (Ideal.span_le (I := RingHom.ker φ.toRingHom)).mpr (by
    rintro q (rfl | rfl | rfl) <;> simp [RingHom.mem_ker, h1, h2, h3]) hp

/-- Substitution endomorphism eliminating `\dot{\rho}_1, \dot{\rho}_2, \xi_1` while fixing
`z_2, \zeta_1, \rho_2`. -/
noncomputable def angMomSub (obs : MixedObservation) :
    MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 6) ℝ :=
  aeval ![-rename ![varZeta1, varRho2] (h3Poly obs),
    -rename ![varZeta1, varRho2] (h2Poly obs),
    -rename ![varZeta1, varRho2] (h1Poly obs), X varZ2, X varZeta1, X varRho2]

lemma angMomSub_def (obs : MixedObservation) : angMomSub obs =
    aeval ![-rename ![varZeta1, varRho2] (h3Poly obs),
      -rename ![varZeta1, varRho2] (h2Poly obs),
      -rename ![varZeta1, varRho2] (h1Poly obs), X varZ2, X varZeta1, X varRho2] := by rfl

/-- Every polynomial differs from its `angMomSub` image by an element of
`\langle \tilde{\mathfrak{q}}_1, \tilde{\mathfrak{q}}_2, \tilde{\mathfrak{q}}_3 \rangle`. -/
lemma sub_angMomSub_mem_span_qTilde (obs : MixedObservation) (p : MvPolynomial (Fin 6) ℝ) :
    p - angMomSub obs p ∈
      Ideal.span ({q1Tilde obs, q2Tilde obs, q3Tilde obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
  refine sub_algHom_mem_of_X_sub_mem (angMomSub obs) (fun i ↦ ?_) p
  fin_cases i
  · change X varRhoDot1 - _ ∈ _; exact Ideal.subset_span (by simp [angMomSub, q3Tilde])
  · change X varRhoDot2 - _ ∈ _; exact Ideal.subset_span (by simp [angMomSub, q2Tilde])
  · change X varXi1 - _ ∈ _; exact Ideal.subset_span (by simp [angMomSub, q1Tilde, vec6_2])
  · change X varZ2 - _ ∈ _; simp [angMomSub, vec6_3]
  · change X varZeta1 - _ ∈ _; simp [angMomSub, vec6_4]
  · change X varRho2 - _ ∈ _; simp [angMomSub, vec6_5]

/-- Eliminated generator `\tilde{\mathfrak{q}}_4`. -/
noncomputable def q4Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  angMomSub obs (q4Poly obs)
/-- Eliminated generator `\tilde{\mathfrak{q}}_6`. -/
noncomputable def q6Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  angMomSub obs (q6Poly obs)
/-- Bivariate polynomial `h_7(\zeta_1, \rho_2)` in `\tilde{\mathfrak{q}}_7 = z_2 + h_7`. -/
noncomputable def h7Poly (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, 0, X 0, X 1] (q7Poly obs)
/-- Eliminated expression `z_2 = -h_7(\zeta_1, \rho_2)`. -/
noncomputable def z2Elim (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ := -h7Poly obs
/-- Monic eliminated generator `\tilde{\mathfrak{q}}_7 = z_2 + h_7(\zeta_1, \rho_2)`. -/
noncomputable def q7Tilde (obs : MixedObservation) : MvPolynomial (Fin 6) ℝ :=
  X varZ2 + rename ![varZeta1, varRho2] (h7Poly obs)

lemma q4Tilde_def (obs : MixedObservation) : q4Tilde obs = angMomSub obs (q4Poly obs) := by rfl
lemma q6Tilde_def (obs : MixedObservation) : q6Tilde obs = angMomSub obs (q6Poly obs) := by rfl
lemma h7Poly_def (obs : MixedObservation) :
    h7Poly obs = aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, 0, X 0, X 1] (q7Poly obs) := by rfl
lemma z2Elim_def (obs : MixedObservation) : z2Elim obs = -h7Poly obs := by rfl
lemma q7Tilde_def (obs : MixedObservation) :
    q7Tilde obs = X varZ2 + rename ![varZeta1, varRho2] (h7Poly obs) := by rfl

/-- Substituting `\dot{\rho}_1, \dot{\rho}_2, \xi_1` into `\mathfrak{q}_7` yields
`\tilde{\mathfrak{q}}_7 = z_2 + h_7(\zeta_1, \rho_2)`. -/
lemma angMomSub_q7Poly (obs : MixedObservation) : angMomSub obs (q7Poly obs) = q7Tilde obs := by
  let ψ : MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, 0, X 0, X 1]
  have hv : ∀ i : Fin 3, angMomSub obs (v₁Val obs X i) =
      rename ![varZeta1, varRho2] (ψ (v₁Val obs X i)) ∧
      angMomSub obs (v₂Val obs X i) = rename ![varZeta1, varRho2] (ψ (v₂Val obs X i)) := fun i ↦ by
    constructor
    · simp only [v₁Val_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, map_add,
        map_mul, map_neg, AlgHom.commutes, angMomSub, ψ, aeval_X, vec6_0, vec6_2, vec6_4]
      simp only [rename_X, Matrix.cons_val_zero]
    · simp only [v₂Val_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, map_add,
        map_mul, map_neg, AlgHom.commutes, angMomSub, ψ, aeval_X, vec6_1, vec6_5]
      simp only [rename_X, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [q7Tilde, h7Poly, q7Poly_def, E₁Poly_def, E₂TildePoly_def, E₁Val_def, E₂TildeVal_def,
    auxEnergy_def, auxEnergy_def]
  change angMomSub obs _ = X varZ2 + rename ![varZeta1, varRho2] (ψ _)
  simp only [dotProduct, Fin.sum_univ_three, map_sub, map_add, map_mul, AlgHom.commutes,
    fun i ↦ (hv i).1, fun i ↦ (hv i).2,
    show angMomSub obs (X varZ2) = X varZ2 by rw [angMomSub, aeval_X, vec6_3],
    show ψ (X varZ2) = 0 by rw [aeval_X, vec6_3], sub_zero]; ring


/-! ### 4. Appendix A Lemma (`app:q5q6`, `OD_mixed.tex:1453-1507`) -/

private lemma cross_angmom_dot_cross {R : Type*} [CommRing R] (r u v w : Fin 3 → R) :
    (u ⨯₃ (r ⨯₃ v)) ⬝ᵥ (r ⨯₃ w) = ((r ⨯₃ v) ⬝ᵥ w) * (r ⬝ᵥ u) := by
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]; ring

private lemma muL_diff_eq {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    muL₁Val obs x - muL₂TildeVal obs x =
      (v₁Val obs x ⨯₃ c₁Val obs x - v₂Val obs x ⨯₃ c₂Val obs x) -
        algebraMap ℝ R obs.muDivNormR₁ • r₁Val obs + x varZ2 • r₂Val obs x := by
  rw [muL₁Val_def, muL₂TildeVal_def, scaledLaplaceLenz_eq_cross, scaledLaplaceLenz_eq_cross,
    ← c₁Val_def, ← c₂Val_def]; abel

private lemma r₂Val_cross_erho₂ {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    r₂Val obs x ⨯₃ liftVec obs.erho₂ = liftVec obs.D₂ := by
  rw [r₂Val_def, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, cross_self,
    smul_zero, add_zero, liftVec_crossProduct, ← obs.D₂_def]

private lemma cross_sub_split {R : Type*} [CommRing R] (v₁ c₁ v₂ c₂ : Fin 3 → R) :
    v₁ ⨯₃ c₁ - v₂ ⨯₃ c₂ = (v₁ - v₂) ⨯₃ c₁ + v₂ ⨯₃ (c₁ - c₂) ∧
      v₁ ⨯₃ c₁ - v₂ ⨯₃ c₂ = (v₁ - v₂) ⨯₃ c₂ + v₁ ⨯₃ (c₁ - c₂) :=
  ⟨by rw [map_sub, LinearMap.sub_apply, map_sub]; abel,
   by rw [map_sub, LinearMap.sub_apply, map_sub]; abel⟩

private lemma muL_diff_dot_D₁_exact {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec obs.D₁ =
      (c₁Val obs x ⬝ᵥ liftVec obs.erho₁) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) +
        (r₂Val obs x ⬝ᵥ liftVec obs.D₁) * x varZ2 +
        (v₂Val obs x ⨯₃ (c₁Val obs x - c₂Val obs x)) ⬝ᵥ liftVec obs.D₁ := by
  have hD1 : liftVec (R := R) obs.D₁ = r₁Val obs ⨯₃ liftVec obs.erho₁ := by
    rw [r₁Val_def, liftVec_crossProduct, ← obs.D₁_eq_r₁_cross_erho₁]
  rw [muL_diff_eq, (cross_sub_split _ _ _ _).1, add_dotProduct, sub_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, show r₁Val obs ⬝ᵥ liftVec (R := R) obs.D₁ = 0 by
      rw [r₁Val_def, liftVec_dotProduct, obs.r₁_dot_D₁, map_zero], smul_zero, sub_zero, smul_eq_mul,
    show ((v₁Val obs x - v₂Val obs x) ⨯₃ c₁Val obs x) ⬝ᵥ liftVec obs.D₁ =
      (c₁Val obs x ⬝ᵥ liftVec obs.erho₁) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) by
      rw [hD1, c₁Val_def, angularMomentum_def, cross_angmom_dot_cross]]; ring

private lemma muL_diff_dot_D₂_exact {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec obs.D₂ =
      (c₂Val obs x ⬝ᵥ liftVec obs.erho₂) * (r₂Val obs x ⬝ᵥ (v₁Val obs x - v₂Val obs x)) -
        algebraMap ℝ R ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁) +
        (v₁Val obs x ⨯₃ (c₁Val obs x - c₂Val obs x)) ⬝ᵥ liftVec obs.D₂ := by
  rw [muL_diff_eq, (cross_sub_split _ _ _ _).2, add_dotProduct, sub_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, show r₂Val obs x ⬝ᵥ liftVec (R := R) obs.D₂ = 0 by
      rw [← r₂Val_cross_erho₂ obs x, dot_self_cross], smul_zero, add_zero, smul_eq_mul, r₁Val_def,
    liftVec_dotProduct, map_mul, show ((v₁Val obs x - v₂Val obs x) ⨯₃ c₂Val obs x) ⬝ᵥ
      liftVec obs.D₂ = (c₂Val obs x ⬝ᵥ liftVec obs.erho₂) *
        (r₂Val obs x ⬝ᵥ (v₁Val obs x - v₂Val obs x)) by
      rw [← r₂Val_cross_erho₂ obs x, c₂Val_def, angularMomentum_def, cross_angmom_dot_cross]]; ring

private lemma muL_diff_dot_r₁_cross_erho₂_exact {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) (x : Fin 6 → R) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂) =
      (c₂Val obs x ⬝ᵥ liftVec obs.erho₂) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) -
        algebraMap ℝ R (obs.r₁ ⬝ᵥ obs.D₂) * x varZ2 +
        ((c₁Val obs x - c₂Val obs x) ⬝ᵥ liftVec obs.erho₂) *
          (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) +
        (v₂Val obs x ⨯₃ (c₁Val obs x - c₂Val obs x)) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂) := by
  have hr2u : r₂Val obs x ⬝ᵥ liftVec (R := R) (obs.r₁ ⨯₃ obs.erho₂) =
      -algebraMap ℝ R (obs.r₁ ⬝ᵥ obs.D₂) := by
    rw [r₂Val_def, add_dotProduct, smul_dotProduct, liftVec_dotProduct, liftVec_dotProduct,
      dot_cross_self, map_zero, smul_zero, add_zero, triple_product_permutation,
      ← cross_anticomm obs.q₂ obs.erho₂, ← obs.D₂_def, dotProduct_neg, map_neg]
  rw [muL_diff_eq, (cross_sub_split _ _ _ _).1, add_dotProduct, sub_dotProduct, add_dotProduct,
    smul_dotProduct, smul_dotProduct, show r₁Val obs ⬝ᵥ liftVec (R := R) (obs.r₁ ⨯₃ obs.erho₂) = 0
      by rw [r₁Val_def, liftVec_dotProduct, dot_self_cross, map_zero], smul_zero, sub_zero, hr2u,
    show ((v₁Val obs x - v₂Val obs x) ⨯₃ c₁Val obs x) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂) =
      (c₁Val obs x ⬝ᵥ liftVec obs.erho₂) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) by
      rw [← liftVec_crossProduct, ← r₁Val_def, c₁Val_def, angularMomentum_def,
        cross_angmom_dot_cross], sub_dotProduct, smul_eq_mul]; ring

/-- Pointwise formula for `(\mu \mathbf{L}_1 - \mu \tilde{\mathbf{L}}_2) \cdot \mathbf{D}_1`
when `\mathbf{c}_1 = \mathbf{c}_2`. -/
theorem muL_diff_dot_D₁_of_c_eq {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    {x : Fin 6 → R} (hc : c₁Val obs x = c₂Val obs x) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec obs.D₁ =
      (c₁Val obs x ⬝ᵥ liftVec obs.erho₁) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) +
        (r₂Val obs x ⬝ᵥ liftVec obs.D₁) * x varZ2 := by
  rw [muL_diff_dot_D₁_exact, hc, sub_self, map_zero, zero_dotProduct, add_zero]

/-- Pointwise formula for `(\mu \mathbf{L}_1 - \mu \tilde{\mathbf{L}}_2) \cdot \mathbf{D}_2`
when `\mathbf{c}_1 = \mathbf{c}_2`. -/
theorem muL_diff_dot_D₂_of_c_eq {R : Type*} [CommRing R] [Algebra ℝ R] (obs : MixedObservation)
    {x : Fin 6 → R} (hc : c₁Val obs x = c₂Val obs x) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec obs.D₂ =
      (c₂Val obs x ⬝ᵥ liftVec obs.erho₂) * (r₂Val obs x ⬝ᵥ (v₁Val obs x - v₂Val obs x)) -
        algebraMap ℝ R ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁) := by
  rw [muL_diff_dot_D₂_exact, hc, sub_self, map_zero, zero_dotProduct, add_zero]

/-- Pointwise formula for `(\mu \mathbf{L}_1 - \mu \tilde{\mathbf{L}}_2) \cdot
(\mathbf{r}_1 \times \hat{\boldsymbol{\rho}}_2)` when `\mathbf{c}_1 = \mathbf{c}_2`. -/
theorem muL_diff_dot_r₁_cross_erho₂_of_c_eq {R : Type*} [CommRing R] [Algebra ℝ R]
    (obs : MixedObservation) {x : Fin 6 → R} (hc : c₁Val obs x = c₂Val obs x) :
    (muL₁Val obs x - muL₂TildeVal obs x) ⬝ᵥ liftVec (obs.r₁ ⨯₃ obs.erho₂) =
      (c₂Val obs x ⬝ᵥ liftVec obs.erho₂) * (r₁Val obs ⬝ᵥ (v₁Val obs x - v₂Val obs x)) -
        algebraMap ℝ R (obs.r₁ ⬝ᵥ obs.D₂) * x varZ2 := by
  rw [muL_diff_dot_r₁_cross_erho₂_exact, hc, sub_self, zero_dotProduct, zero_mul, add_zero,
    map_zero, zero_dotProduct, add_zero]

private lemma dot_c_diff_mem_span (obs : MixedObservation) (w : Fin 3 → MvPolynomial (Fin 6) ℝ) :
    (c₁Poly obs - c₂Poly obs) ⬝ᵥ w ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨1, rfl⟩)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨2, rfl⟩))

private lemma cross_c_diff_dot_mem_span (obs : MixedObservation)
    (v w : Fin 3 → MvPolynomial (Fin 6) ℝ) :
    (v ⨯₃ (c₁Poly obs - c₂Poly obs)) ⬝ᵥ w ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  rw [show (v ⨯₃ (c₁Poly obs - c₂Poly obs)) ⬝ᵥ w = (c₁Poly obs - c₂Poly obs) ⬝ᵥ (w ⨯₃ v) by
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring]
  exact dot_c_diff_mem_span obs (w ⨯₃ v)

/-- Reduction of `\mathfrak{q}_4` modulo `\langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
theorem q4Poly_sub_reduced_mem_span_c_diff (obs : MixedObservation) :
    q4Poly obs - ((c₁Poly obs ⬝ᵥ liftVec obs.erho₁) *
        (r₁Val obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) + (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * X varZ2) ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  have h := muL_diff_dot_D₁_exact obs (X : Fin 6 → MvPolynomial (Fin 6) ℝ)
  rw [← muL₁Poly_def, ← muL₂TildePoly_def, ← q4Poly_def, ← c₁Poly_def, ← c₂Poly_def,
    ← r₂Poly_def] at h
  rw [h, add_sub_cancel_left]; exact cross_c_diff_dot_mem_span obs _ _

/-- Reduction of `\mathfrak{q}_5` modulo `\langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
theorem q5Poly_sub_reduced_mem_span_c_diff (obs : MixedObservation) :
    q5Poly obs - ((c₂Poly obs ⬝ᵥ liftVec obs.erho₂) *
        (r₂Poly obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) -
        C ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁)) ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  have h := muL_diff_dot_D₂_exact obs (X : Fin 6 → MvPolynomial (Fin 6) ℝ)
  rw [← muL₁Poly_def, ← muL₂TildePoly_def, ← q5Poly_def, ← c₁Poly_def, ← c₂Poly_def,
    ← r₂Poly_def, MvPolynomial.algebraMap_eq] at h
  rw [h, add_sub_cancel_left]; exact cross_c_diff_dot_mem_span obs _ _

/-- Reduction of `\mathfrak{q}_6` modulo `\langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
theorem q6Poly_sub_reduced_mem_span_c_diff (obs : MixedObservation) :
    q6Poly obs - ((c₂Poly obs ⬝ᵥ liftVec obs.erho₂) *
        (r₁Val obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) - C (obs.r₁ ⬝ᵥ obs.D₂) * X varZ2) ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  have h := muL_diff_dot_r₁_cross_erho₂_exact obs (X : Fin 6 → MvPolynomial (Fin 6) ℝ)
  rw [← muL₁Poly_def, ← muL₂TildePoly_def, ← q6Poly_def, ← c₁Poly_def, ← c₂Poly_def,
    MvPolynomial.algebraMap_eq] at h
  rw [h, add_assoc, add_sub_cancel_left]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (dot_c_diff_mem_span obs _))
    (cross_c_diff_dot_mem_span obs _ _)

/-! ### 5. Redundancy of `\mathfrak{q}_4` -/

/-- Cross-product relation modulo `\langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
lemma angmom_proj_cross_identity_mem_span_c_diff (obs : MixedObservation) :
    (c₁Poly obs ⬝ᵥ liftVec obs.erho₁) * C (obs.r₁ ⬝ᵥ obs.D₂) +
      (c₂Poly obs ⬝ᵥ liftVec obs.erho₂) * (r₂Poly obs ⬝ᵥ liftVec obs.D₁) ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  set R₁₂ : Fin 3 → MvPolynomial (Fin 6) ℝ := r₁Val obs ⨯₃ r₂Poly obs
  have hr2D1 : r₂Poly obs ⬝ᵥ liftVec obs.D₁ = -(R₁₂ ⬝ᵥ liftVec obs.erho₁) := by
    rw [obs.D₁_eq_r₁_cross_erho₁, ← liftVec_crossProduct, ← r₁Val_def]
    simp only [R₁₂, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hr1D2 : C (obs.r₁ ⬝ᵥ obs.D₂) = R₁₂ ⬝ᵥ liftVec obs.erho₂ := by
    rw [← MvPolynomial.algebraMap_eq, ← liftVec_dotProduct, ← r₁Val_def, ← r₂Val_cross_erho₂ obs X,
      ← r₂Poly_def]
    simp only [R₁₂, dotProduct, Fin.sum_univ_three, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]; ring
  have hlag : (c₁Poly obs ⬝ᵥ liftVec obs.erho₁) * (R₁₂ ⬝ᵥ liftVec obs.erho₂) -
      (c₁Poly obs ⬝ᵥ liftVec obs.erho₂) * (R₁₂ ⬝ᵥ liftVec obs.erho₁) =
      ((c₁Poly obs - c₂Poly obs) ⬝ᵥ r₂Poly obs) *
        (r₁Val obs ⬝ᵥ (liftVec obs.erho₁ ⨯₃ liftVec obs.erho₂)) := by
    rw [← cross_dot_cross, cross_cross_eq_smul_sub_smul', show r₁Val obs ⬝ᵥ c₁Poly obs = 0 by
        rw [c₁Poly_def, c₁Val_def, angularMomentum_def, dot_self_cross], zero_smul, sub_zero,
      smul_dotProduct, smul_eq_mul, sub_dotProduct, show c₂Poly obs ⬝ᵥ r₂Poly obs = 0 by
        rw [c₂Poly_def, c₂Val_def, angularMomentum_def, r₂Poly_def, dotProduct_comm,
          dot_self_cross], sub_zero]
  rw [show (c₁Poly obs ⬝ᵥ liftVec obs.erho₁) * C (obs.r₁ ⬝ᵥ obs.D₂) +
      (c₂Poly obs ⬝ᵥ liftVec obs.erho₂) * (r₂Poly obs ⬝ᵥ liftVec obs.D₁) =
      ((c₁Poly obs - c₂Poly obs) ⬝ᵥ r₂Poly obs) *
        (r₁Val obs ⬝ᵥ (liftVec obs.erho₁ ⨯₃ liftVec obs.erho₂)) +
      ((c₁Poly obs - c₂Poly obs) ⬝ᵥ liftVec obs.erho₂) * (R₁₂ ⬝ᵥ liftVec obs.erho₁) by
    rw [hr2D1, hr1D2, ← hlag, sub_dotProduct]; ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (dot_c_diff_mem_span obs _))
    (Ideal.mul_mem_right _ _ (dot_c_diff_mem_span obs _))

/-- Linear relation `(\mathbf{r}_1 \cdot \mathbf{D}_2) \mathfrak{q}_4 + (\mathbf{r}_2 \cdot
\mathbf{D}_1) \mathfrak{q}_6 \in \langle \mathbf{c}_1 - \mathbf{c}_2 \rangle`. -/
lemma q4Poly_q6Poly_linear_comb_mem_span_c_diff (obs : MixedObservation) :
    C (obs.r₁ ⬝ᵥ obs.D₂) * q4Poly obs + (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * q6Poly obs ∈
      Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i) := by
  rw [show C (obs.r₁ ⬝ᵥ obs.D₂) * q4Poly obs + (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * q6Poly obs =
      C (obs.r₁ ⬝ᵥ obs.D₂) * (q4Poly obs - ((c₁Poly obs ⬝ᵥ liftVec obs.erho₁) *
          (r₁Val obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) + (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * X varZ2)) +
      (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * (q6Poly obs - ((c₂Poly obs ⬝ᵥ liftVec obs.erho₂) *
          (r₁Val obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) - C (obs.r₁ ⬝ᵥ obs.D₂) * X varZ2)) +
      ((c₁Poly obs ⬝ᵥ liftVec obs.erho₁) * C (obs.r₁ ⬝ᵥ obs.D₂) +
        (c₂Poly obs ⬝ᵥ liftVec obs.erho₂) * (r₂Poly obs ⬝ᵥ liftVec obs.D₁)) *
        (r₁Val obs ⬝ᵥ (v₁Val obs X - v₂Val obs X)) by ring]
  exact Ideal.add_mem _ (Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (q4Poly_sub_reduced_mem_span_c_diff obs))
    (Ideal.mul_mem_left _ _ (q6Poly_sub_reduced_mem_span_c_diff obs)))
    (Ideal.mul_mem_right _ _ (angmom_proj_cross_identity_mem_span_c_diff obs))

/-- Redundancy of `\mathfrak{q}_4`: if `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0`, then
`\mathfrak{q}_4` belongs to the ideal generated by `\mathfrak{q}_1, \mathfrak{q}_2, \mathfrak{q}_3,
\mathfrak{q}_6`. -/
theorem q4Poly_mem_span_q1_q2_q3_q6 (obs : MixedObservation) (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) :
    q4Poly obs ∈ Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs, q6Poly obs} :
      Set (MvPolynomial (Fin 6) ℝ)) := by
  by_cases hD₁ : obs.D₁ = 0
  · rw [q4Poly_def, hD₁, show liftVec (R := MvPolynomial (Fin 6) ℝ) 0 = 0 by ext i; simp,
      dotProduct_zero]; exact Ideal.zero_mem _
  · have hcomb := q4Poly_q6Poly_linear_comb_mem_span_c_diff obs
    rw [← span_q1_q2_q3_eq_span_c_diff obs (W₁₂_ne_zero_of_D₁_ne_zero obs hr1D2 hD₁)] at hcomb
    have hcomb' := Ideal.span_mono (t := ({q1Poly obs, q2Poly obs, q3Poly obs, q6Poly obs} :
      Set (MvPolynomial (Fin 6) ℝ))) (fun p hp ↦ by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp ⊢; tauto) hcomb
    rw [show q4Poly obs = C (obs.r₁ ⬝ᵥ obs.D₂)⁻¹ *
        ((C (obs.r₁ ⬝ᵥ obs.D₂) * q4Poly obs + (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * q6Poly obs) -
          (r₂Poly obs ⬝ᵥ liftVec obs.D₁) * q6Poly obs) by
      rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hr1D2, map_one, one_mul]]
    exact Ideal.mul_mem_left _ _
      (Ideal.sub_mem _ hcomb' (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))

/-- Eliminated divisibility relation `\tilde{\mathfrak{q}}_4 = -\frac{\mathbf{r}_2 \cdot
\mathbf{D}_1}{\mathbf{r}_1 \cdot \mathbf{D}_2} \tilde{\mathfrak{q}}_6`. -/
theorem q4Tilde_eq_mul_q6Tilde (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    q4Tilde obs = -((r₂Poly obs ⬝ᵥ liftVec obs.D₁) * C (obs.r₁ ⬝ᵥ obs.D₂)⁻¹) * q6Tilde obs := by
  have hr1D2 := obs.r₁_dot_D₂_ne_zero_of_Q1_100_ne_zero hQ
  have hcomp : ∀ q : MvPolynomial (Fin 2) ℝ,
      angMomSub obs (rename ![varZeta1, varRho2] q) = rename ![varZeta1, varRho2] q :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i : Fin 2 ↦ by
      fin_cases i <;> simp only [AlgHom.comp_apply, rename_X, angMomSub, aeval_X] <;> rfl :
      (angMomSub obs).comp (rename ![varZeta1, varRho2]) = rename ![varZeta1, varRho2])
  have hzero := algHom_eq_zero_of_mem_span_c_diff obs hQ (angMomSub obs)
    (by rw [q1Tilde, map_add, hcomp, angMomSub, aeval_X, vec6_2, neg_add_cancel])
    (by rw [q2Tilde, map_add, hcomp, angMomSub, aeval_X, vec6_1, neg_add_cancel])
    (by rw [q3Tilde, map_add, hcomp, angMomSub, aeval_X, vec6_0, neg_add_cancel])
    (q4Poly_q6Poly_linear_comb_mem_span_c_diff obs)
  have hr2 : angMomSub obs (r₂Poly obs ⬝ᵥ liftVec obs.D₁) = r₂Poly obs ⬝ᵥ liftVec obs.D₁ := by
    simp only [dotProduct, Fin.sum_univ_three, map_add, map_mul, r₂Poly_def, r₂Val_def,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, AlgHom.commutes, angMomSub,
      aeval_X, vec6_5]
  rw [map_add, map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, hr2, ← q4Tilde, ← q6Tilde] at hzero
  have h2 := congr_arg (C (obs.r₁ ⬝ᵥ obs.D₂)⁻¹ * ·)
    (show C (obs.r₁ ⬝ᵥ obs.D₂) * q4Tilde obs = -(r₂Poly obs ⬝ᵥ liftVec obs.D₁) * q6Tilde obs by
      linear_combination hzero)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr1D2, map_one, one_mul] at h2; rw [h2]; ring

/-- Dropping `\mathfrak{q}_4` preserves `odIdeal obs` under `\mathbf{r}_1 \cdot \mathbf{D}_2 \neq 0`
and `\mathbf{D}_1 \cdot \hat{\mathbf{e}}_2^\rho \neq 0`. -/
theorem odIdeal_eq_span_polysys (obs : MixedObservation)
    (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD1e2 : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0) :
    odIdeal obs = Ideal.span ({q1Poly obs, q2Poly obs, q3Poly obs,
      q5Poly obs, q6Poly obs, q7Poly obs} : Set (MvPolynomial (Fin 6) ℝ)) := by
  rw [odIdeal_eq_span_q1_to_q7 obs hr1D2 hD1e2]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono fun q hq ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)
  rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.span_mono (fun q hq ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq ⊢; tauto)
      (q4Poly_mem_span_q1_q2_q3_q6 obs hr1D2)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)
  · exact Ideal.subset_span (by simp)

/-! ### 6. Section 4.4: Bivariate Reduction, Univariate Polynomial, and Resultant -/

/-- Algebra homomorphism eliminating `\dot{\rho}_1, \dot{\rho}_2, \xi_1, z_2` into
`MvPolynomial (Fin 2) ℝ` (`0 ↦ \zeta_1`, `1 ↦ \rho_2`). -/
noncomputable def elimAlgHom (obs : MixedObservation) :
    MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, -h7Poly obs, X 0, X 1]

lemma elimAlgHom_def (obs : MixedObservation) : elimAlgHom obs =
    aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, -h7Poly obs, X 0, X 1] := by rfl

/-- Every polynomial differs from its lifted `elimAlgHom` image by an element of
`\langle \tilde{\mathfrak{q}}_1, \tilde{\mathfrak{q}}_2, \tilde{\mathfrak{q}}_3,
\tilde{\mathfrak{q}}_7 \rangle`. -/
lemma sub_rename_elimAlgHom_mem (obs : MixedObservation) (p : MvPolynomial (Fin 6) ℝ) :
    p - rename ![varZeta1, varRho2] (elimAlgHom obs p) ∈
      Ideal.span ({q1Tilde obs, q2Tilde obs, q3Tilde obs, q7Tilde obs} :
        Set (MvPolynomial (Fin 6) ℝ)) := by
  refine sub_algHom_mem_of_X_sub_mem ((rename ![varZeta1, varRho2]).comp (elimAlgHom obs))
    (fun i ↦ ?_) p
  fin_cases i
  · change X varRhoDot1 - _ ∈ _; exact Ideal.subset_span (by simp [elimAlgHom, q3Tilde])
  · change X varRhoDot2 - _ ∈ _; exact Ideal.subset_span (by simp [elimAlgHom, q2Tilde])
  · change X varXi1 - _ ∈ _; exact Ideal.subset_span (by simp [elimAlgHom, q1Tilde, vec6_2])
  · change X varZ2 - _ ∈ _; exact Ideal.subset_span (by simp [elimAlgHom, q7Tilde, vec6_3])
  · change X varZeta1 - _ ∈ _; simp [elimAlgHom, vec6_4]
  · change X varRho2 - _ ∈ _; simp [elimAlgHom, vec6_5]

/-- Reduced bivariate polynomial `\tilde{\mathfrak{q}}_5(\zeta_1, \rho_2)`. -/
noncomputable def q5Tilde (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  elimAlgHom obs (q5Poly obs)
/-- Reduced bivariate polynomial `\mathfrak{p}_6(\zeta_1, \rho_2)`. -/
noncomputable def p6Poly (obs : MixedObservation) : MvPolynomial (Fin 2) ℝ :=
  elimAlgHom obs (q6Poly obs)

lemma q5Tilde_def (obs : MixedObservation) : q5Tilde obs = elimAlgHom obs (q5Poly obs) := by rfl
lemma p6Poly_def (obs : MixedObservation) : p6Poly obs = elimAlgHom obs (q6Poly obs) := by rfl

private lemma sup_span_singleton_eq {R : Type*} [CommRing R] {J : Ideal R} {a b : R}
    (h : a - b ∈ J) : J ⊔ Ideal.span {a} = J ⊔ Ideal.span {b} := by
  refine le_antisymm
    (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
    (sup_le le_sup_left (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_)))
  · rw [← sub_add_cancel a b]
    exact Ideal.add_mem _ (Ideal.mem_sup_left h) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  · rw [show b = a - (a - b) by ring]
    exact Ideal.sub_mem _ (Ideal.mem_sup_right (Ideal.subset_span rfl)) (Ideal.mem_sup_left h)

/-- Triangular elimination decomposition of `odIdeal obs`. -/
theorem odIdeal_eq_span_elim (obs : MixedObservation)
    (hr1D2 : obs.r₁ ⬝ᵥ obs.D₂ ≠ 0) (hD1e2 : obs.D₁ ⬝ᵥ obs.erho₂ ≠ 0) (hQ : obs.Q1_100 ≠ 0) :
    odIdeal obs =
      Ideal.span ({q1Tilde obs, q2Tilde obs, q3Tilde obs, q7Tilde obs} :
          Set (MvPolynomial (Fin 6) ℝ)) ⊔
        (Ideal.span ({q5Tilde obs, p6Poly obs} : Set (MvPolynomial (Fin 2) ℝ))).map
          (MvPolynomial.rename ![varZeta1, varRho2]).toRingHom := by
  have hW := W₁₂_ne_zero_of_proj_ne_zero obs hr1D2 hD1e2
  have hsplit : ({q1Poly obs, q2Poly obs, q3Poly obs, q5Poly obs, q6Poly obs, q7Poly obs} :
      Set (MvPolynomial (Fin 6) ℝ)) =
      (({q1Poly obs, q2Poly obs, q3Poly obs} ∪ {q7Poly obs}) ∪ {q5Poly obs}) ∪ {q6Poly obs} := by
    ext p; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h7 : Ideal.span ({q1Tilde obs, q2Tilde obs, q3Tilde obs} : Set (MvPolynomial (Fin 6) ℝ)) ⊔
      Ideal.span {q7Poly obs} =
      Ideal.span {q1Tilde obs, q2Tilde obs, q3Tilde obs, q7Tilde obs} := by
    rw [sup_span_singleton_eq (b := q7Tilde obs)
        (by rw [← angMomSub_q7Poly obs]; exact sub_angMomSub_mem_span_qTilde obs _),
      ← Ideal.span_union]
    congr 1; ext p; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have himg : (Ideal.span ({q5Tilde obs, p6Poly obs} : Set (MvPolynomial (Fin 2) ℝ))).map
      (MvPolynomial.rename ![varZeta1, varRho2]).toRingHom =
      Ideal.span {rename ![varZeta1, varRho2] (q5Tilde obs)} ⊔
      Ideal.span {rename ![varZeta1, varRho2] (p6Poly obs)} := by
    rw [Ideal.map_span, show (MvPolynomial.rename ![varZeta1, varRho2]).toRingHom ''
        {q5Tilde obs, p6Poly obs} =
        {rename ![varZeta1, varRho2] (q5Tilde obs)} ∪
          {rename ![varZeta1, varRho2] (p6Poly obs)} by ext p; simp; tauto, Ideal.span_union]
  rw [odIdeal_eq_span_polysys obs hr1D2 hD1e2, hsplit, Ideal.span_union, Ideal.span_union,
    Ideal.span_union, span_q1_q2_q3_eq_span_q1Tilde_q2Tilde_q3Tilde obs hW hQ, h7,
    sup_span_singleton_eq (sub_rename_elimAlgHom_mem obs (q5Poly obs)), ← q5Tilde,
    sup_assoc, sup_comm (Ideal.span {rename ![varZeta1, varRho2] (q5Tilde obs)}), ← sup_assoc,
    sup_span_singleton_eq (sub_rename_elimAlgHom_mem obs (q6Poly obs)), ← p6Poly,
    sup_assoc, sup_comm (Ideal.span {rename ![varZeta1, varRho2] (p6Poly obs)}), himg]

/-- Constant `\zeta_1`-direction vector of the eliminated velocity `\dot{\mathbf{r}}_1`. -/
noncomputable def v₁ZetaVec (obs : MixedObservation) : Fin 3 → ℝ :=
  (-h3ZetaCoeff obs) • obs.erho₁ + (-h1ZetaCoeff obs) • obs.ealpha₁ + obs.edelta₁
/-- Constant `\zeta_1`-direction vector of the eliminated velocity `\dot{\mathbf{r}}_2`. -/
noncomputable def v₂ZetaVec (obs : MixedObservation) : Fin 3 → ℝ := (-h2ZetaCoeff obs) • obs.erho₂
/-- Quadratic-in-`\rho_2` part of the eliminated velocity `\dot{\mathbf{r}}_1`. -/
noncomputable def v₁RhoVec (obs : MixedObservation) : Fin 3 → Polynomial ℝ :=
  liftVec obs.qdot₁ + (-h3RhoPoly obs) • liftVec obs.erho₁ + (-h1RhoPoly obs) • liftVec obs.ealpha₁
/-- Quadratic-in-`\rho_2` part of the eliminated velocity `\dot{\mathbf{r}}_2`. -/
noncomputable def v₂RhoVec (obs : MixedObservation) : Fin 3 → Polynomial ℝ :=
  liftVec obs.qdot₂ + (-h2RhoPoly obs) • liftVec obs.erho₂ +
    (Polynomial.X : Polynomial ℝ) • liftVec obs.eperp₂
/-- Position `\mathbf{r}_2(\rho_2)` in `Polynomial ℝ`. -/
noncomputable def r₂RhoVec (obs : MixedObservation) : Fin 3 → Polynomial ℝ :=
  liftVec obs.q₂ + (Polynomial.X : Polynomial ℝ) • liftVec obs.erho₂
/-- Linear polynomial `\mathbf{c}_2 \cdot \hat{\mathbf{e}}_2^\rho`. -/
noncomputable def c2DotErho2Poly (obs : MixedObservation) : Polynomial ℝ :=
  Polynomial.C (obs.F₂ ⬝ᵥ obs.erho₂) * Polynomial.X + Polynomial.C (obs.G₂ ⬝ᵥ obs.erho₂)

/-- Coefficient `a_1(\rho_2)` of `\zeta_1` in `\tilde{\mathfrak{q}}_5`. -/
noncomputable def a1Poly (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ liftVec (v₁ZetaVec obs - v₂ZetaVec obs))
/-- Constant-in-`\zeta_1` term `a_0(\rho_2)` in `\tilde{\mathfrak{q}}_5`. -/
noncomputable def a0Poly (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ (v₁RhoVec obs - v₂RhoVec obs)) -
    Polynomial.C ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁)
/-- Leading `\zeta_1^2` scalar `P^{(6)}_{20}` in `\mathfrak{p}_6`. -/
noncomputable def P6_20 (obs : MixedObservation) : ℝ :=
  (obs.r₁ ⬝ᵥ obs.D₂) *
    ((1 / 2) * (v₁ZetaVec obs ⬝ᵥ v₁ZetaVec obs - v₂ZetaVec obs ⬝ᵥ v₂ZetaVec obs))
/-- Coefficient `b_1(\rho_2)` of `\zeta_1` in `\mathfrak{p}_6`. -/
noncomputable def b1Poly (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * Polynomial.C (obs.r₁ ⬝ᵥ (v₁ZetaVec obs - v₂ZetaVec obs)) +
    Polynomial.C (obs.r₁ ⬝ᵥ obs.D₂) *
      (liftVec (v₁ZetaVec obs) ⬝ᵥ v₁RhoVec obs - liftVec (v₂ZetaVec obs) ⬝ᵥ v₂RhoVec obs)
/-- Constant-in-`\zeta_1` term `b_0(\rho_2)` in `\mathfrak{p}_6`. -/
noncomputable def b0Poly (obs : MixedObservation) : Polynomial ℝ :=
  c2DotErho2Poly obs * (liftVec obs.r₁ ⬝ᵥ (v₁RhoVec obs - v₂RhoVec obs)) +
    Polynomial.C (obs.r₁ ⬝ᵥ obs.D₂) *
      (Polynomial.C (1 / 2) * (v₁RhoVec obs ⬝ᵥ v₁RhoVec obs - v₂RhoVec obs ⬝ᵥ v₂RhoVec obs) -
        Polynomial.C obs.muDivNormR₁)

lemma v₁ZetaVec_def (obs : MixedObservation) : v₁ZetaVec obs =
    (-h3ZetaCoeff obs) • obs.erho₁ + (-h1ZetaCoeff obs) • obs.ealpha₁ + obs.edelta₁ := by rfl
lemma v₂ZetaVec_def (obs : MixedObservation) :
    v₂ZetaVec obs = (-h2ZetaCoeff obs) • obs.erho₂ := by rfl
lemma v₁RhoVec_def (obs : MixedObservation) : v₁RhoVec obs =
    liftVec obs.qdot₁ + (-h3RhoPoly obs) • liftVec obs.erho₁ +
      (-h1RhoPoly obs) • liftVec obs.ealpha₁ := by rfl
lemma v₂RhoVec_def (obs : MixedObservation) : v₂RhoVec obs =
    liftVec obs.qdot₂ + (-h2RhoPoly obs) • liftVec obs.erho₂ +
      (Polynomial.X : Polynomial ℝ) • liftVec obs.eperp₂ := by rfl
lemma r₂RhoVec_def (obs : MixedObservation) :
    r₂RhoVec obs = liftVec obs.q₂ + (Polynomial.X : Polynomial ℝ) • liftVec obs.erho₂ := by rfl
lemma c2DotErho2Poly_def (obs : MixedObservation) : c2DotErho2Poly obs =
    Polynomial.C (obs.F₂ ⬝ᵥ obs.erho₂) * Polynomial.X + Polynomial.C (obs.G₂ ⬝ᵥ obs.erho₂) := by
  rfl
lemma a1Poly_def (obs : MixedObservation) : a1Poly obs =
    c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ liftVec (v₁ZetaVec obs - v₂ZetaVec obs)) := by rfl
lemma a0Poly_def (obs : MixedObservation) : a0Poly obs =
    c2DotErho2Poly obs * (r₂RhoVec obs ⬝ᵥ (v₁RhoVec obs - v₂RhoVec obs)) -
      Polynomial.C ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁) := by rfl
lemma P6_20_def (obs : MixedObservation) : P6_20 obs =
    (obs.r₁ ⬝ᵥ obs.D₂) *
      ((1 / 2) * (v₁ZetaVec obs ⬝ᵥ v₁ZetaVec obs - v₂ZetaVec obs ⬝ᵥ v₂ZetaVec obs)) := by rfl
lemma b1Poly_def (obs : MixedObservation) : b1Poly obs =
    c2DotErho2Poly obs * Polynomial.C (obs.r₁ ⬝ᵥ (v₁ZetaVec obs - v₂ZetaVec obs)) +
      Polynomial.C (obs.r₁ ⬝ᵥ obs.D₂) *
        (liftVec (v₁ZetaVec obs) ⬝ᵥ v₁RhoVec obs - liftVec (v₂ZetaVec obs) ⬝ᵥ v₂RhoVec obs) := by
  rfl
lemma b0Poly_def (obs : MixedObservation) : b0Poly obs =
    c2DotErho2Poly obs * (liftVec obs.r₁ ⬝ᵥ (v₁RhoVec obs - v₂RhoVec obs)) +
      Polynomial.C (obs.r₁ ⬝ᵥ obs.D₂) *
        (Polynomial.C (1 / 2) * (v₁RhoVec obs ⬝ᵥ v₁RhoVec obs - v₂RhoVec obs ⬝ᵥ v₂RhoVec obs) -
          Polynomial.C obs.muDivNormR₁) := by rfl

private lemma nd_add {p q : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p + q).natDegree ≤ n := (Polynomial.natDegree_add_le p q).trans (max_le hp hq)
private lemma nd_sub {p q : Polynomial ℝ} {n : ℕ} (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) :
    (p - q).natDegree ≤ n := (Polynomial.natDegree_sub_le p q).trans (max_le hp hq)
private lemma nd_mul {p q : Polynomial ℝ} {m n : ℕ} (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p * q).natDegree ≤ m + n := Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp hq)
private lemma nd_C (a : ℝ) (n : ℕ) : (Polynomial.C a).natDegree ≤ n := by simp
private lemma nd_lift (v : Fin 3 → ℝ) (i : Fin 3) :
    (liftVec (R := Polynomial ℝ) v i).natDegree ≤ 0 := by
  simp [liftVec_apply, Polynomial.algebraMap_eq]
private lemma nd_dot {u v : Fin 3 → Polynomial ℝ} {d₁ d₂ : ℕ}
    (hu : ∀ i, (u i).natDegree ≤ d₁) (hv : ∀ i, (v i).natDegree ≤ d₂) :
    (u ⬝ᵥ v).natDegree ≤ d₁ + d₂ := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact nd_add (nd_add (nd_mul (hu 0) (hv 0)) (nd_mul (hu 1) (hv 1))) (nd_mul (hu 2) (hv 2))
private lemma nd_c2 (obs : MixedObservation) : (c2DotErho2Poly obs).natDegree ≤ 1 :=
  nd_add (Polynomial.natDegree_mul_le.trans (by simp)) (nd_C _ 1)
private lemma nd_r₂ (obs : MixedObservation) (i : Fin 3) : (r₂RhoVec obs i).natDegree ≤ 1 :=
  nd_add ((nd_lift _ i).trans (by decide)) (Polynomial.natDegree_mul_le.trans (by simp))
private lemma nd_quad (a b c : ℝ) :
    (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).natDegree
      ≤ 2 :=
  nd_add (nd_add (Polynomial.natDegree_mul_le.trans (by simp))
    (Polynomial.natDegree_mul_le.trans (by simp))) (nd_C c 2)
private lemma nd_v₁ (obs : MixedObservation) (i : Fin 3) : (v₁RhoVec obs i).natDegree ≤ 2 := by
  simp only [v₁RhoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  exact nd_add (nd_add ((nd_lift _ i).trans (by decide))
    (by rw [Polynomial.natDegree_neg]; exact nd_mul (nd_quad _ _ _) (nd_lift _ i)))
    (by rw [Polynomial.natDegree_neg]; exact nd_mul (nd_quad _ _ _) (nd_lift _ i))
private lemma nd_v₂ (obs : MixedObservation) (i : Fin 3) : (v₂RhoVec obs i).natDegree ≤ 2 := by
  simp only [v₂RhoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_mul]
  exact nd_add (nd_add ((nd_lift _ i).trans (by decide))
    (by rw [Polynomial.natDegree_neg]; exact nd_mul (nd_quad _ _ _) (nd_lift _ i)))
    (Polynomial.natDegree_mul_le.trans (by simp [liftVec_apply, Polynomial.algebraMap_eq]))

/-- Degree bound `\deg a_1(\rho_2) \le 2`. -/
theorem natDegree_a1Poly_le (obs : MixedObservation) : (a1Poly obs).natDegree ≤ 2 :=
  nd_mul (nd_c2 obs) (nd_dot (nd_r₂ obs) (nd_lift _))

/-- Degree bound `\deg a_0(\rho_2) \le 4`. -/
theorem natDegree_a0Poly_le (obs : MixedObservation) : (a0Poly obs).natDegree ≤ 4 :=
  nd_sub (nd_mul (nd_c2 obs)
    (nd_dot (nd_r₂ obs) fun i ↦ nd_sub (nd_v₁ obs i) (nd_v₂ obs i))) (nd_C _ 4)

/-- Degree bound `\deg b_1(\rho_2) \le 2`. -/
theorem natDegree_b1Poly_le (obs : MixedObservation) : (b1Poly obs).natDegree ≤ 2 :=
  nd_add ((nd_mul (nd_c2 obs) (nd_C _ 0)).trans (by decide))
    (nd_mul (nd_C _ 0) (nd_sub (nd_dot (nd_lift _) (nd_v₁ obs)) (nd_dot (nd_lift _) (nd_v₂ obs))))

/-- Degree bound `\deg b_0(\rho_2) \le 4`. -/
theorem natDegree_b0Poly_le (obs : MixedObservation) : (b0Poly obs).natDegree ≤ 4 :=
  nd_add ((nd_mul (nd_c2 obs)
      (nd_dot (nd_lift _) fun i ↦ nd_sub (nd_v₁ obs i) (nd_v₂ obs i))).trans (by decide))
    (nd_mul (nd_C _ 0) (nd_sub (nd_mul (nd_C _ 0)
      (nd_sub (nd_dot (nd_v₁ obs) (nd_v₁ obs)) (nd_dot (nd_v₂ obs) (nd_v₂ obs)))) (nd_C _ 4)))

private lemma aeval_C_eq {σ τ : Type*} (v : σ → MvPolynomial τ ℝ) (r : ℝ) :
    aeval v (C r) = C r := by rw [aeval_C]; rfl

private lemma elimAlgHom_v₁ (obs : MixedObservation) (i : Fin 3) :
    elimAlgHom obs (v₁Val obs X i) =
      C (v₁ZetaVec obs i) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (v₁RhoVec obs i) := by
  simp only [v₁Val_def, v₁ZetaVec, v₁RhoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    liftVec_apply, map_add, map_mul, map_neg, elimAlgHom, aeval_X, vec6_0, vec6_2, vec6_4,
    h1Poly, h3Poly, MvPolynomial.algebraMap_eq, aeval_C_eq, Polynomial.algebraMap_eq,
    Polynomial.aeval_C]; ring

private lemma elimAlgHom_v₂ (obs : MixedObservation) (i : Fin 3) :
    elimAlgHom obs (v₂Val obs X i) =
      C (v₂ZetaVec obs i) * X 0 + Polynomial.aeval (X (1 : Fin 2)) (v₂RhoVec obs i) := by
  simp only [v₂Val_def, v₂ZetaVec, v₂RhoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    liftVec_apply, map_add, map_mul, map_neg, elimAlgHom, aeval_X, vec6_1, vec6_5, h2Poly,
    MvPolynomial.algebraMap_eq, aeval_C_eq, Polynomial.algebraMap_eq, Polynomial.aeval_C,
    Polynomial.aeval_X]; ring

private lemma elimAlgHom_r₂ (obs : MixedObservation) (i : Fin 3) :
    elimAlgHom obs (r₂Poly obs i) = Polynomial.aeval (X (1 : Fin 2)) (r₂RhoVec obs i) := by
  simp only [r₂Poly_def, r₂Val_def, r₂RhoVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    liftVec_apply, map_add, map_mul, elimAlgHom, aeval_X, vec6_5, MvPolynomial.algebraMap_eq,
    aeval_C_eq, Polynomial.algebraMap_eq, Polynomial.aeval_C, Polynomial.aeval_X]

private lemma elimAlgHom_c₂_dot_erho₂ (obs : MixedObservation) :
    elimAlgHom obs (c₂Poly obs ⬝ᵥ liftVec obs.erho₂) =
      Polynomial.aeval (X (1 : Fin 2)) (c2DotErho2Poly obs) := by
  have hc2 : c₂Poly obs ⬝ᵥ liftVec obs.erho₂ =
      C (obs.F₂ ⬝ᵥ obs.erho₂) * X varRho2 + C (obs.G₂ ⬝ᵥ obs.erho₂) := by
    rw [c₂Poly_def, c₂Val_eq_poly]
    simp only [add_dotProduct, smul_dotProduct, liftVec_dotProduct,
      show obs.D₂ ⬝ᵥ obs.erho₂ = 0 by rw [obs.D₂_def, dotProduct_comm, dot_cross_self],
      show obs.E₂ ⬝ᵥ obs.erho₂ = 0 by
        rw [obs.E₂_eq_erho₂_cross_eperp₂, dotProduct_comm, dot_self_cross],
      map_zero, smul_eq_mul, MvPolynomial.algebraMap_eq]; ring
  rw [hc2, c2DotErho2Poly, elimAlgHom]
  simp only [map_add, map_mul, aeval_C_eq, aeval_X, vec6_5, Polynomial.aeval_C, Polynomial.aeval_X,
    MvPolynomial.algebraMap_eq]

private lemma elimAlgHom_zero_c_diff (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0)
    {p : MvPolynomial (Fin 6) ℝ}
    (hp : p ∈ Ideal.span (Set.range fun i : Fin 3 ↦ c₁Poly obs i - c₂Poly obs i)) :
    elimAlgHom obs p = 0 := by
  have hcomp : ∀ q : MvPolynomial (Fin 2) ℝ,
      elimAlgHom obs (rename ![varZeta1, varRho2] q) = q :=
    AlgHom.congr_fun (MvPolynomial.algHom_ext fun i : Fin 2 ↦ by
      fin_cases i <;>
        simp only [AlgHom.comp_apply, rename_X, AlgHom.id_apply, elimAlgHom, aeval_X] <;> rfl :
      (elimAlgHom obs).comp (rename ![varZeta1, varRho2]) = AlgHom.id ℝ _)
  exact algHom_eq_zero_of_mem_span_c_diff obs hQ (elimAlgHom obs)
    (by rw [q1Tilde, map_add, hcomp, elimAlgHom, aeval_X, vec6_2, neg_add_cancel])
    (by rw [q2Tilde, map_add, hcomp, elimAlgHom, aeval_X, vec6_1, neg_add_cancel])
    (by rw [q3Tilde, map_add, hcomp, elimAlgHom, aeval_X, vec6_0, neg_add_cancel]) hp

/-- Linear-in-`\zeta_1` decomposition
`\tilde{\mathfrak{q}}_5 = a_1(\rho_2)\zeta_1 + a_0(\rho_2)`. -/
theorem q5Tilde_eq (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    q5Tilde obs =
      Polynomial.aeval (X (1 : Fin 2)) (a1Poly obs) * X 0 +
        Polynomial.aeval (X (1 : Fin 2)) (a0Poly obs) := by
  have hzero := elimAlgHom_zero_c_diff obs hQ (q5Poly_sub_reduced_mem_span_c_diff obs)
  rw [map_sub, ← q5Tilde, sub_eq_zero] at hzero
  rw [hzero, map_sub, map_mul, show elimAlgHom obs (C ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁)) =
      C ((obs.r₁ ⬝ᵥ obs.D₂) * obs.muDivNormR₁) by rw [elimAlgHom, aeval_C_eq],
    elimAlgHom_c₂_dot_erho₂, a1Poly, a0Poly]
  simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, map_add, map_sub, map_mul,
    elimAlgHom_r₂, elimAlgHom_v₁, elimAlgHom_v₂, liftVec_apply, Polynomial.algebraMap_eq,
    MvPolynomial.algebraMap_eq, Polynomial.aeval_C]; ring

/-- Quadratic-in-`\zeta_1` decomposition `\mathfrak{p}_6 = P^{(6)}_{20}\zeta_1^2 +
b_1(\rho_2)\zeta_1 + b_0(\rho_2)`. -/
theorem p6Poly_eq (obs : MixedObservation) (hQ : obs.Q1_100 ≠ 0) :
    p6Poly obs =
      C (P6_20 obs) * X 0 ^ 2 +
        Polynomial.aeval (X (1 : Fin 2)) (b1Poly obs) * X 0 +
        Polynomial.aeval (X (1 : Fin 2)) (b0Poly obs) := by
  have hzero := elimAlgHom_zero_c_diff obs hQ (q6Poly_sub_reduced_mem_span_c_diff obs)
  rw [map_sub, ← p6Poly, sub_eq_zero] at hzero
  let ψ : MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
    aeval ![-h3Poly obs, -h2Poly obs, -h1Poly obs, 0, X 0, X 1]
  have hv₁ : ∀ i : Fin 3, ψ (v₁Val obs X i) = elimAlgHom obs (v₁Val obs X i) := fun i ↦ by
    simp only [v₁Val_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, map_add,
      map_mul, AlgHom.commutes, ψ, elimAlgHom, aeval_X, vec6_0, vec6_2, vec6_4]
  have hv₂ : ∀ i : Fin 3, ψ (v₂Val obs X i) = elimAlgHom obs (v₂Val obs X i) := fun i ↦ by
    simp only [v₂Val_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, liftVec_apply, map_add,
      map_mul, AlgHom.commutes, ψ, elimAlgHom, aeval_X, vec6_1, vec6_5]
  have h2 : (2 : MvPolynomial (Fin 2) ℝ) * C (1 / 2) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hh7 : h7Poly obs =
      C ((1 / 2) * (v₁ZetaVec obs ⬝ᵥ v₁ZetaVec obs - v₂ZetaVec obs ⬝ᵥ v₂ZetaVec obs)) * X 0 ^ 2 +
      Polynomial.aeval (X (1 : Fin 2))
        (liftVec (v₁ZetaVec obs) ⬝ᵥ v₁RhoVec obs - liftVec (v₂ZetaVec obs) ⬝ᵥ v₂RhoVec obs) * X 0 +
      Polynomial.aeval (X (1 : Fin 2)) (Polynomial.C (1 / 2) *
        (v₁RhoVec obs ⬝ᵥ v₁RhoVec obs - v₂RhoVec obs ⬝ᵥ v₂RhoVec obs) -
        Polynomial.C obs.muDivNormR₁) := by
    rw [h7Poly, q7Poly_def, E₁Poly_def, E₂TildePoly_def, E₁Val_def, E₂TildeVal_def,
      auxEnergy_def, auxEnergy_def]
    change ψ _ = _
    simp only [dotProduct, Fin.sum_univ_three, map_add, map_sub, map_mul,
      hv₁, hv₂, elimAlgHom_v₁, elimAlgHom_v₂, show ψ (X varZ2) = 0 by rw [aeval_X, vec6_3],
      liftVec_apply, Polynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, Polynomial.aeval_C,
      show ∀ r : ℝ, ψ (C r) = C r from aeval_C_eq _]
    linear_combination
      (C (v₁ZetaVec obs 0) * Polynomial.aeval (X 1) (v₁RhoVec obs 0) +
       C (v₁ZetaVec obs 1) * Polynomial.aeval (X 1) (v₁RhoVec obs 1) +
       C (v₁ZetaVec obs 2) * Polynomial.aeval (X 1) (v₁RhoVec obs 2) -
       C (v₂ZetaVec obs 0) * Polynomial.aeval (X 1) (v₂RhoVec obs 0) -
       C (v₂ZetaVec obs 1) * Polynomial.aeval (X 1) (v₂RhoVec obs 1) -
       C (v₂ZetaVec obs 2) * Polynomial.aeval (X 1) (v₂RhoVec obs 2)) * X 0 * h2
  rw [hzero, map_sub, map_mul, map_mul, show elimAlgHom obs (C (obs.r₁ ⬝ᵥ obs.D₂)) =
      C (obs.r₁ ⬝ᵥ obs.D₂) by rw [elimAlgHom, aeval_C_eq],
    show elimAlgHom obs (X varZ2) = -h7Poly obs by rw [elimAlgHom, aeval_X, vec6_3],
    elimAlgHom_c₂_dot_erho₂, hh7, P6_20, b1Poly, b0Poly]
  simp only [r₁Val_def, dotProduct, Fin.sum_univ_three, Pi.sub_apply, map_add, map_sub, map_mul,
    elimAlgHom_v₁, elimAlgHom_v₂, liftVec_apply, Polynomial.algebraMap_eq,
    MvPolynomial.algebraMap_eq, Polynomial.aeval_C,
    show ∀ r : ℝ, elimAlgHom obs (C r) = C r from aeval_C_eq _]; ring

/-- The degree-8 univariate polynomial `\mathfrak{v}(\rho_2)`. -/
noncomputable def univariatePoly (obs : MixedObservation) : Polynomial ℝ :=
  a1Poly obs * a0Poly obs * b1Poly obs - Polynomial.C (P6_20 obs) * a0Poly obs ^ 2 -
    b0Poly obs * a1Poly obs ^ 2

lemma univariatePoly_def (obs : MixedObservation) : univariatePoly obs =
    a1Poly obs * a0Poly obs * b1Poly obs - Polynomial.C (P6_20 obs) * a0Poly obs ^ 2 -
      b0Poly obs * a1Poly obs ^ 2 := by rfl

/-- Degree bound `\deg \mathfrak{v}(\rho_2) \le 8`. -/
theorem natDegree_univariatePoly_le (obs : MixedObservation) :
    (univariatePoly obs).natDegree ≤ 8 :=
  nd_sub (nd_sub
    (nd_mul (nd_mul (natDegree_a1Poly_le obs) (natDegree_a0Poly_le obs)) (natDegree_b1Poly_le obs))
    (nd_mul (nd_C _ 0) (Polynomial.natDegree_pow_le.trans
      (Nat.mul_le_mul_left 2 (natDegree_a0Poly_le obs)))))
    (nd_mul (natDegree_b0Poly_le obs) (Polynomial.natDegree_pow_le.trans
      (Nat.mul_le_mul_left 2 (natDegree_a1Poly_le obs))))

/-- When the degree-8 coefficient of `\mathfrak{v}` is nonzero, `\deg \mathfrak{v} = 8`. -/
theorem natDegree_univariatePoly_eq_eight (obs : MixedObservation)
    (h8 : (univariatePoly obs).coeff 8 ≠ 0) : (univariatePoly obs).natDegree = 8 :=
  le_antisymm (natDegree_univariatePoly_le obs) (Polynomial.le_natDegree_of_ne_zero h8)

/-- Bivariate `\tilde{\mathfrak{q}}_5` viewed in `(Polynomial ℝ)[X]` (`X = \zeta_1`). -/
noncomputable def q5BivPoly (obs : MixedObservation) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (a1Poly obs) * Polynomial.X + Polynomial.C (a0Poly obs)
/-- Bivariate `\mathfrak{p}_6` viewed in `(Polynomial ℝ)[X]` (`X = \zeta_1`). -/
noncomputable def p6BivPoly (obs : MixedObservation) : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C (P6_20 obs)) * Polynomial.X ^ 2 +
    Polynomial.C (b1Poly obs) * Polynomial.X + Polynomial.C (b0Poly obs)

lemma q5BivPoly_def (obs : MixedObservation) :
    q5BivPoly obs = Polynomial.C (a1Poly obs) * Polynomial.X + Polynomial.C (a0Poly obs) := by rfl
lemma p6BivPoly_def (obs : MixedObservation) : p6BivPoly obs =
    Polynomial.C (Polynomial.C (P6_20 obs)) * Polynomial.X ^ 2 +
      Polynomial.C (b1Poly obs) * Polynomial.X + Polynomial.C (b0Poly obs) := by rfl

/-- Explicit `(1, 2)` Sylvester resultant over any commutative ring `R`. -/
lemma resultant_linear_quadratic {R : Type*} [CommRing R] (a₁ a₀ c b₁ b₀ : R) :
    Polynomial.resultant (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀) 1 2 =
      -(a₁ * a₀ * b₁ - c * a₀ ^ 2 - b₀ * a₁ ^ 2) := by
  have hM : (Polynomial.sylvester (Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀)
      (Polynomial.C c * Polynomial.X ^ 2 + Polynomial.C b₁ * Polynomial.X + Polynomial.C b₀)
      1 2 : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![b₀, a₀, 0], ![b₁, a₁, a₀], ![c, 0, a₁]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Polynomial.sylvester, Fin.addCases, Polynomial.coeff_X]
  rw [Polynomial.resultant, congr_arg Matrix.det hM, Matrix.det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- The `(1, 2)` Sylvester resultant of `\tilde{\mathfrak{q}}_5` and `\mathfrak{p}_6` in `\zeta_1`
equals `-\mathfrak{v}(\rho_2)`. -/
theorem resultant_eq_neg_univariatePoly (obs : MixedObservation) :
    Polynomial.resultant (q5BivPoly obs) (p6BivPoly obs) 1 2 = -univariatePoly obs :=
  resultant_linear_quadratic (a1Poly obs) (a0Poly obs) (Polynomial.C (P6_20 obs))
    (b1Poly obs) (b0Poly obs)

/-- When `a_1 \neq 0` and `P^{(6)}_{20} \neq 0`, the default-degree Mathlib resultant equals
`-\mathfrak{v}(\rho_2)`. -/
theorem resultant_eq_neg_univariatePoly_of_ne_zero (obs : MixedObservation)
    (ha1 : a1Poly obs ≠ 0) (hc : P6_20 obs ≠ 0) :
    Polynomial.resultant (q5BivPoly obs) (p6BivPoly obs) = -univariatePoly obs := by
  have hd1 : (q5BivPoly obs).natDegree = 1 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_mul_le.trans (by simp)) (by simp)))
      (Polynomial.le_natDegree_of_ne_zero (by simp [q5BivPoly, ha1]))
  have hd2 : (p6BivPoly obs).natDegree = 2 :=
    le_antisymm ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        (Polynomial.natDegree_mul_le.trans (by simp))
        (Polynomial.natDegree_mul_le.trans (by simp)))) (by simp)))
      (Polynomial.le_natDegree_of_ne_zero (by simp [p6BivPoly, Polynomial.C_ne_zero.mpr hc]))
  rw [← resultant_eq_neg_univariatePoly obs, ← hd1, ← hd2]

end

end Papers.arxiv_2312_14764
