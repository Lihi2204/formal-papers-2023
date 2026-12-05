module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2308_03049.DirectionCone
public import PaperLib.NumberTheory.DiophantineApproximation.DisplacementVectors.QuadDirichlet

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Shear GL(3, ℝ) Normalization, Elliptical Cylinders, and the Domain $B_2$

This module formalizes the geometric shear normalization in $\mathrm{GL}_3(\mathbb{R})$,
elliptical-cylinder reparameterization and genuine Lebesgue volumes, and the star-shaped open
parameter domain $B_2$ used in the inductive construction of displacement vectors in $\mathbb{R}^2$.

## Main declarations

- **Linear projections & ellipsoid**: `proj23Linear`, `toCyl`, `lowerRightBlock`,
  `diagQuadEllipsoid`, `isDefinite_diagQuadEllipsoid` (plus `_def`/`_apply`/`_sq` API).
- **Shear $\mathrm{GL}_3(\mathbb{R})$ normalization & `(G.1)`–`(G.11)`**:
  `diagQuad_proj23_map_sub`, `diagQuad_proj23_inv_sub`, `diagQuad_scaled_sub_shearGL`,
  `approxCylinder_subset_diagQuad`, `approxCylinder_diagQuad_eq_preimage_shearGL`,
  `not_mem_interior_approxCylinder_of_shearGL`, `exists_shearGL_of_isIntLatticeBasis3`.
- **Cylinders, `f2Map`, and Lebesgue volume**: `unitBallArea`,
  `volume_diagQuadEllipsoid_closedBall`, `volume_approxCylinder_diagQuad`, `pi1Cylinder`,
  `pi2Cylinder`, `f2Map`, `infApproxCylinder`, `pi2InfCylinder`, `pi1Cylinder_f2Map_eq`,
  `f2Map_fst_eq`, `volume_pi2Cylinder`, `volume_pi1Cylinder_f2Map`, `volume_pi2Cylinder_div`,
  `volume_pi1Cylinder_f2Map_div`, `mul_fst_mem_pi2InfCylinder`.
- **Domain $B_2$**: `b2Set`, `fPoly`, `fPoly_smul`, `mem_b2Set_iff_fPoly_pos`, `isOpen_b2Set`,
  `neg_mem_b2Set_iff`, `smul_mem_b2Set_of_mem_closure`, `shear_mem_b2Set`,
  `pi2InfCylinder_shear_image`, `frontierPointB2`, `frontierPointB2_mem_frontier_b2Set`.
- **Concrete witnesses**: `b2Set_concrete_witness`, `exists_shearGL_concrete_witness`.

## Source correspondence

- `main.tex`, lines 528–770: projection $\varphi$ (`proj23Linear`),
  planes $V, V'$ and lattices $\Gamma, \Gamma'$, Lemma `\label{Proposition5}` (`(G.1)`–`(G.11)`).
- `main.tex`, lines 777–872: $\Pi_{1,@}$ (`pi1Cylinder`),
  $\Pi_{2,@}$ (`pi2Cylinder`), $f_2$ (`f2Map`), Lemma `\label{Lemma2}` (`pi1Cylinder_f2Map_eq`),
  Lemma `\label{Lemma3}` (`f2Map_fst_eq`, `volume_pi1Cylinder_f2Map`, `volume_pi2Cylinder`),
  infinite cylinders $\widehat{\Pi}_@$ (`infApproxCylinder`) and $\widehat{\Pi}_{2,@}$
  (`pi2InfCylinder`).
- `main.tex`, lines 874–1136: domain $B_2$ (`b2Set`),
  axis inclusion (`mul_fst_mem_pi2InfCylinder`), Lemma `\label{Lemma 4}` (`neg_mem_b2Set_iff`,
  `smul_mem_b2Set_of_mem_closure`), openness (`isOpen_b2Set`), Lemma `\label{Lemma5}`
  (`shear_mem_b2Set`, `pi2InfCylinder_shear_image`), Lemma `\label{Lemma6}`
  (`frontierPointB2`, `frontierPointB2_mem_frontier_b2Set`).

-/

@[expose] public section

open Filter Matrix MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Linear Projections and Diagonal Ellipsoid Seminorms -/

section ProjectionsAndEllipsoid

/-- Linear projection $\varphi : \mathbb{R}^3 \to \mathbb{R}^2$ onto the last two coordinates. -/
def proj23Linear : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun w := ![w 1, w 2]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' r x := by ext i; fin_cases i <;> simp

/-- Definitional unfolding of `proj23Linear`. -/
theorem proj23Linear_def : ⇑proj23Linear = fun w : Fin 3 → ℝ ↦ ![w 1, w 2] := rfl

/-- Pointwise evaluation formula for `proj23Linear`. -/
@[simp, grind =]
theorem proj23Linear_apply (w : Fin 3 → ℝ) : proj23Linear w = ![w 1, w 2] := rfl

/-- Linear equivalence $\mathbb{R}^3 \simeq \mathbb{R} \times \mathbb{R}^2$ splitting off the
first coordinate. -/
def toCyl : (Fin 3 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 2 → ℝ) where
  toFun w := (w 0, ![w 1, w 2])
  invFun z := ![z.1, z.2 0, z.2 1]
  left_inv w := by ext i; fin_cases i <;> rfl
  right_inv z := Prod.ext rfl (by ext i; fin_cases i <;> rfl)
  map_add' _ _ := Prod.ext rfl (by ext i; fin_cases i <;> simp)
  map_smul' _ _ := Prod.ext rfl (by ext i; fin_cases i <;> simp)

/-- Definitional unfolding of `toCyl`. -/
theorem toCyl_def : ⇑toCyl = fun w : Fin 3 → ℝ ↦ (w 0, ![w 1, w 2]) := rfl

/-- Forward evaluation of `toCyl`. -/
@[simp, grind =] theorem toCyl_apply (w : Fin 3 → ℝ) : toCyl w = (w 0, ![w 1, w 2]) := rfl

/-- Inverse evaluation of `toCyl`. -/
@[simp, grind =]
theorem toCyl_symm_apply (z : ℝ × (Fin 2 → ℝ)) : toCyl.symm z = ![z.1, z.2 0, z.2 1] := rfl

/-- Projecting `toCyl.symm z` onto the last two coordinates recovers `z.2`. -/
theorem proj23Linear_toCyl_symm (z : ℝ × (Fin 2 → ℝ)) :
    proj23Linear (toCyl.symm z) = z.2 := by ext i; fin_cases i <;> rfl

/-- Lower-right $2 \times 2$ block of a $3 \times 3$ matrix. -/
def lowerRightBlock (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  A.submatrix Fin.succ Fin.succ

/-- Definitional unfolding of `lowerRightBlock`. -/
theorem lowerRightBlock_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    lowerRightBlock A = A.submatrix Fin.succ Fin.succ := rfl

/-- Entrywise evaluation of `lowerRightBlock`. -/
@[simp, grind =] theorem lowerRightBlock_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 2) :
    lowerRightBlock A i j = A i.succ j.succ := rfl

/-- Diagonal ellipsoid seminorm $u \mapsto \sqrt{u_0^2 + c u_1^2}$ on `Fin 2 → ℝ` for `0 ≤ c`. -/
noncomputable def diagQuadEllipsoid (c : ℝ) (hc : 0 ≤ c) : Seminorm ℝ (Fin 2 → ℝ) :=
  TauCeti.diagQuadSeminorm 1 c zero_le_one hc

/-- Definitional unfolding of `diagQuadEllipsoid`. -/
theorem diagQuadEllipsoid_def (c : ℝ) (hc : 0 ≤ c) :
    diagQuadEllipsoid c hc = TauCeti.diagQuadSeminorm 1 c zero_le_one hc := rfl

/-- Pointwise evaluation formula for `diagQuadEllipsoid`. -/
@[simp, grind =] theorem diagQuadEllipsoid_apply (c : ℝ) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc u = Real.sqrt (u 0 ^ 2 + c * u 1 ^ 2) := by
  rw [diagQuadEllipsoid_def, TauCeti.diagQuadSeminorm_apply, one_mul]

/-- Squared evaluation formula for `diagQuadEllipsoid`. -/
theorem diagQuadEllipsoid_sq (c : ℝ) (hc : 0 ≤ c) (u : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc u ^ 2 = u 0 ^ 2 + c * u 1 ^ 2 := by
  rw [diagQuadEllipsoid_def, TauCeti.diagQuadSeminorm_sq, one_mul]

/-- For `0 < c`, `diagQuadEllipsoid c hc.le` is a definite seminorm on `Fin 2 → ℝ`. -/
theorem isDefinite_diagQuadEllipsoid {c : ℝ} (hc : 0 < c) :
    (diagQuadEllipsoid c hc.le).IsDefinite := TauCeti.isDefinite_diagQuadSeminorm one_pos hc

end ProjectionsAndEllipsoid

/-! ### Section 2: Shear GL(3, ℝ) Normalization and Cylinder Preimages -/

section ShearGL

private lemma mulVec_row_zero_eq {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A 0 = ![1, 0, 0])
    (x : Fin 3 → ℝ) : (A.mulVec x) 0 = x 0 := by
  have h0 := congr_fun hA 0; have h1 := congr_fun hA 1; have h2 := congr_fun hA 2
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at *; simp [h0, h1, h2]

private lemma proj23Linear_mulVec_zero_fst (A : Matrix (Fin 3) (Fin 3) ℝ) (u : Fin 2 → ℝ) :
    proj23Linear (A.mulVec (toCyl.symm (0, u))) = (lowerRightBlock A).mulVec u := by
  ext i; fin_cases i <;>
    simp [proj23Linear_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma gl_inv_row_zero {G : GL (Fin 3) ℝ} (hG1 : G.1 0 = ![1, 0, 0]) :
    G⁻¹.1 0 = ![1, 0, 0] := by
  have hmul : G.1 * G⁻¹.1 = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have h0 : G.1 0 0 = 1 := congr_fun hG1 0
  have h1 : G.1 0 1 = 0 := congr_fun hG1 1
  have h2 : G.1 0 2 = 0 := congr_fun hG1 2
  ext j
  have hrow := congr_fun (congr_fun hmul 0) j
  simp only [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, one_mul, zero_mul, add_zero,
    Matrix.one_apply] at hrow
  fin_cases j <;> simpa using hrow

private lemma lowerRightBlock_mul_inv_eq_one {G : GL (Fin 3) ℝ} (hG1 : G.1 0 = ![1, 0, 0]) :
    lowerRightBlock G.1 * lowerRightBlock G⁻¹.1 = 1 := by
  have hmul : G.1 * G⁻¹.1 = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  have hinv := gl_inv_row_zero hG1
  ext i j
  have hij := congr_fun (congr_fun hmul i.succ) j.succ
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hij
  fin_cases i <;> fin_cases j <;> simpa [Matrix.mul_apply, Fin.sum_univ_two, lowerRightBlock_apply,
    Matrix.one_apply, congr_fun hinv 1, congr_fun hinv 2] using hij

private lemma diagQuadEllipsoid_lowerRightBlock_inv {c : ℝ} (hc : 0 ≤ c) {G : GL (Fin 3) ℝ}
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    (u : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc ((lowerRightBlock G⁻¹.1).mulVec u) = diagQuadEllipsoid c hc u := by
  have h1 := hG2 ((lowerRightBlock G⁻¹.1).mulVec u)
  rw [Matrix.mulVec_mulVec, lowerRightBlock_mul_inv_eq_one hG1, Matrix.one_mulVec] at h1
  exact h1.symm

/-- For any `G : GL (Fin 3) ℝ` whose lower-right $2 \times 2$ block preserves `diagQuadEllipsoid`,
`G` preserves `diagQuadEllipsoid` differences of the last two coordinates at equal first
coordinate `α`. -/
theorem diagQuad_proj23_map_sub {c : ℝ} (hc : 0 ≤ c) {G : GL (Fin 3) ℝ}
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    (α : ℝ) (u t : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc
      (proj23Linear (G.1.mulVec (toCyl.symm (α, u))) -
        proj23Linear (G.1.mulVec (toCyl.symm (α, t)))) =
      diagQuadEllipsoid c hc (u - t) := by
  have hdiff : toCyl.symm (α, u) - toCyl.symm (α, t) = toCyl.symm (0, u - t) := by
    ext i; fin_cases i <;> simp
  rw [← map_sub, ← Matrix.mulVec_sub, hdiff, proj23Linear_mulVec_zero_fst, hG2]

/-- Under top row `![1, 0, 0]` and lower-right `diagQuadEllipsoid` invariance of `G`, `G⁻¹`
also preserves `diagQuadEllipsoid` differences of the last two coordinates at equal first
coordinate `α`. -/
theorem diagQuad_proj23_inv_sub {c : ℝ} (hc : 0 ≤ c) {G : GL (Fin 3) ℝ}
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    (α : ℝ) (u t : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc
      (proj23Linear (G⁻¹.1.mulVec (toCyl.symm (α, u))) -
        proj23Linear (G⁻¹.1.mulVec (toCyl.symm (α, t)))) =
      diagQuadEllipsoid c hc (u - t) :=
  diagQuad_proj23_map_sub hc (diagQuadEllipsoid_lowerRightBlock_inv hc hG1 hG2) α u t

/-- Scaled approximation error identity under a `diagQuadEllipsoid`-isometric lower-right block:
$\|q_0 \widetilde{v} - \widetilde{p}_0\|_@ = \|q_0 v - p_0\|_@$. -/
theorem diagQuad_scaled_sub_shearGL {c : ℝ} (hc : 0 ≤ c) {G : GL (Fin 3) ℝ}
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    (q₀ : ℝ) (v p₀ : Fin 2 → ℝ) :
    diagQuadEllipsoid c hc
      (q₀ • proj23Linear (G.1.mulVec (toCyl.symm (1, v))) -
        proj23Linear (G.1.mulVec (toCyl.symm (q₀, p₀)))) =
      diagQuadEllipsoid c hc (q₀ • v - p₀) := by
  have hsmul : q₀ • toCyl.symm (1, v) = toCyl.symm (q₀, q₀ • v) := by
    ext i; fin_cases i <;> simp
  rw [← map_smul, ← Matrix.mulVec_smul, hsmul]
  exact diagQuad_proj23_map_sub hc hG2 q₀ (q₀ • v) p₀

/-- If `N` satisfies `‖u‖_@ ≤ N u ≤ D * ‖u‖_@` for all `u`, then `TauCeti.approxCylinder N v E
(N ψ)` is contained in `TauCeti.approxCylinder (diagQuadEllipsoid c hc) v E (D * ‖ψ‖_@)`. -/
theorem approxCylinder_subset_diagQuad {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ} (hc : 0 ≤ c)
    (h_lower : ∀ u : Fin 2 → ℝ, diagQuadEllipsoid c hc u ≤ N u)
    (h_upper : ∀ u : Fin 2 → ℝ, N u ≤ D * diagQuadEllipsoid c hc u)
    (v ψ : Fin 2 → ℝ) (E : ℝ) :
    TauCeti.approxCylinder N v E (N ψ) ⊆
      TauCeti.approxCylinder (diagQuadEllipsoid c hc) v E (D * diagQuadEllipsoid c hc ψ) := by
  intro z hz
  rw [TauCeti.mem_approxCylinder_iff] at hz ⊢
  exact ⟨hz.1, hz.2.1, (h_lower _).trans (hz.2.2.trans (h_upper ψ))⟩

/-- Under top row `![1, 0, 0]` and lower-right `diagQuadEllipsoid` invariance of `G`, the
ellipsoid cylinder around `v` equals the `G`-preimage of the ellipsoid cylinder around
`proj23Linear (G *ᵥ (1, v))`. -/
theorem approxCylinder_diagQuad_eq_preimage_shearGL {c : ℝ} (hc : 0 ≤ c) {G : GL (Fin 3) ℝ}
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    (v : Fin 2 → ℝ) (E R : ℝ) :
    TauCeti.approxCylinder (diagQuadEllipsoid c hc) v E R =
      (fun z : ℝ × (Fin 2 → ℝ) ↦ toCyl (G.1.mulVec (toCyl.symm z))) ⁻¹'
        TauCeti.approxCylinder (diagQuadEllipsoid c hc)
          (proj23Linear (G.1.mulVec (toCyl.symm (1, v)))) E R := by
  ext z
  simp only [Set.mem_preimage, TauCeti.mem_approxCylinder_iff, toCyl_apply]
  have hfst : (G.1.mulVec (toCyl.symm z)) 0 = z.1 := by
    rw [mulVec_row_zero_eq hG1, toCyl_symm_apply]; rfl
  have hproj : proj23Linear (G.1.mulVec (toCyl.symm z)) =
      ![(G.1.mulVec (toCyl.symm z)) 1, (G.1.mulVec (toCyl.symm z)) 2] := rfl
  have hsmul : z.1 • proj23Linear (G.1.mulVec (toCyl.symm (1, v))) =
      proj23Linear (G.1.mulVec (toCyl.symm (z.1, z.1 • v))) := by
    rw [← map_smul, ← Matrix.mulVec_smul]
    congr 2; ext i; fin_cases i <;> simp
  rw [hfst, ← hproj, hsmul, diagQuad_proj23_map_sub hc hG2 z.1 (z.1 • v) z.2]

private noncomputable def shearCylHomeomorph (G : GL (Fin 3) ℝ) :
    (ℝ × (Fin 2 → ℝ)) ≃ₜ (ℝ × (Fin 2 → ℝ)) :=
  let L : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin 2 → ℝ)) :=
    toCyl.symm.trans ((Matrix.GeneralLinearGroup.toLin G).toLinearEquiv.trans toCyl)
  L.toContinuousLinearEquiv.toHomeomorph

/-- Contrapositive interior criterion: if `u` lies outside the interior of the sheared ellipsoid
cylinder, then `G⁻¹ *ᵥ u` lies outside the interior of `TauCeti.approxCylinder N v E (N ψ)`. -/
theorem not_mem_interior_approxCylinder_of_shearGL {N : Seminorm ℝ (Fin 2 → ℝ)} {c D : ℝ}
    (hc : 0 ≤ c)
    (h_lower : ∀ u : Fin 2 → ℝ, diagQuadEllipsoid c hc u ≤ N u)
    (h_upper : ∀ u : Fin 2 → ℝ, N u ≤ D * diagQuadEllipsoid c hc u)
    {G : GL (Fin 3) ℝ} (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc u)
    {v ψ : Fin 2 → ℝ} {E : ℝ} {u : Fin 3 → ℝ}
    (hu : toCyl u ∉ interior (TauCeti.approxCylinder (diagQuadEllipsoid c hc)
      (proj23Linear (G.1.mulVec (toCyl.symm (1, v)))) E (D * diagQuadEllipsoid c hc ψ))) :
    toCyl (G⁻¹.1.mulVec u) ∉ interior (TauCeti.approxCylinder N v E (N ψ)) := by
  intro hmem
  have hsub := interior_mono (approxCylinder_subset_diagQuad hc h_lower h_upper v ψ E) hmem
  rw [approxCylinder_diagQuad_eq_preimage_shearGL hc hG1 hG2] at hsub
  change toCyl (G⁻¹.1.mulVec u) ∈
    interior ((shearCylHomeomorph G) ⁻¹'
      TauCeti.approxCylinder (diagQuadEllipsoid c hc)
        (proj23Linear (G.1.mulVec (toCyl.symm (1, v)))) E
        (D * diagQuadEllipsoid c hc ψ)) at hsub
  rw [← (shearCylHomeomorph G).preimage_interior, Set.mem_preimage] at hsub
  have heq : shearCylHomeomorph G (toCyl (G⁻¹.1.mulVec u)) = toCyl u := by
    change toCyl (G.1.mulVec (toCyl.symm (toCyl (G⁻¹.1.mulVec u)))) = toCyl u
    rw [toCyl.symm_apply_apply, Matrix.mulVec_mulVec, ← Matrix.GeneralLinearGroup.coe_mul,
      mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one, Matrix.one_mulVec]
  exact hu (heq ▸ hsub)

private lemma det_matrix_of_fin3_real (a b d : Fin 3 → ℝ) :
    (Matrix.of ![a, b, d]).det =
      a 0 * b 1 * d 2 - a 0 * b 2 * d 1 - a 1 * b 0 * d 2 +
        a 1 * b 2 * d 0 + a 2 * b 0 * d 1 - a 2 * b 1 * d 0 := by
  rw [Matrix.det_fin_three]; simp [Matrix.of_apply]

private lemma covolume_parallelogram_finTwo {q₁ q₂₀ L : ℝ} (hq₁ : 0 < q₁) (hL : 0 < L) :
    MeasureTheory.volume
      {u : Fin 2 → ℝ | ∃ α β : ℝ, α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
        u = ![α * q₁ + β * q₂₀, β * L]} = ENNReal.ofReal (q₁ * L) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => q₁ | 0, 1 => q₂₀ | 1, 0 => 0 | 1, 1 => L
  let Q : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ico (0 : ℝ) 1
  have hset : {u : Fin 2 → ℝ | ∃ α β : ℝ, α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
      u = ![α * q₁ + β * q₂₀, β * L]} = Matrix.mulVecLin M '' Q := by
    ext u; constructor
    · rintro ⟨α, β, hα, hβ, rfl⟩
      refine ⟨![α, β], fun i _ ↦ by fin_cases i <;> assumption, ?_⟩
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨p 0, p 1, hp 0 trivial, hp 1 trivial, ?_⟩
      ext i; fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have hQ_vol : MeasureTheory.volume Q = 1 := by
    dsimp [Q]; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
  have hM_det : LinearMap.det (Matrix.mulVecLin M) = q₁ * L := by
    rw [← LinearMap.det_toMatrix' (Matrix.mulVecLin M)]
    have hmat : LinearMap.toMatrix' (Matrix.mulVecLin M) = M := by ext i j; simp
    rw [hmat, Matrix.det_fin_two]; simp [M]
  rw [hset, MeasureTheory.Measure.addHaar_image_linearMap, hQ_vol, mul_one, hM_det,
    abs_of_pos (mul_pos hq₁ hL)]

private lemma shearGL_stage1
    (w₁ w₂ w₃ : Fin 3 → ℤ) (hbas : IsIntLatticeBasis3 w₁ w₂ w₃) (hq1 : 0 < w₁ 0)
    {c : ℝ} (hc : 0 < c) :
    ∃ (G₀ : Matrix (Fin 3) (Fin 3) ℝ) (L : ℝ) (z₂ : Matrix (Fin 2) (Fin 2) ℝ),
      0 < L ∧ G₀.det = 1 ∧ G₀ 0 = ![1, 0, 0] ∧
      G₀.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0] ∧
      G₀.mulVec (fun j ↦ (w₂ j : ℝ)) = ![(w₂ 0 : ℝ), L, 0] ∧
      lowerRightBlock G₀ = z₂ ∧
      (∀ u : Fin 2 → ℝ,
        diagQuadEllipsoid c hc.le (z₂.mulVec u) = diagQuadEllipsoid c hc.le u) := by
  let q₁ : ℝ := (w₁ 0 : ℝ)
  have hq₁_ne : q₁ ≠ 0 := (Int.cast_pos.mpr hq1).ne'
  let w₁R : Fin 3 → ℝ := fun j ↦ (w₁ j : ℝ)
  let w₂R : Fin 3 → ℝ := fun j ↦ (w₂ j : ℝ)
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 | 1, 0 => -w₁R 1 / q₁ | 1, 1 => 1 | 2, 0 => -w₁R 2 / q₁ | 2, 2 => 1 | _, _ => 0
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_three]; simp [A]
  have hAw₁ : A.mulVec w₁R = ![q₁, 0, 0] := by
    ext i; fin_cases i <;>
      simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_three, q₁, w₁R, div_mul_cancel₀ _ hq₁_ne]
  let Aw₂ : Fin 3 → ℝ := A.mulVec w₂R
  let u₀ : Fin 2 → ℝ := proj23Linear Aw₂
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu0
    have hAw₂ : A.mulVec w₂R = ![w₂R 0, 0, 0] := by
      have h0 : Aw₂ 0 = w₂R 0 := by simp [Aw₂, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      have h1 : Aw₂ 1 = 0 := by simpa [u₀] using congr_fun hu0 0
      have h2 : Aw₂ 2 = 0 := by simpa [u₀] using congr_fun hu0 1
      ext i; fin_cases i <;> simp [Aw₂] at * <;> simp [h0, h1, h2]
    have hcomb : A.mulVec ((w₂R 0) • w₁R + (-q₁) • w₂R) = 0 := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hAw₁, hAw₂]
      ext i; fin_cases i <;> simp; ring
    have hzero : (w₂R 0) • w₁R + (-q₁) • w₂R = 0 := by
      have hA_unit : IsUnit A.det := Ne.isUnit (by rw [hAdet]; exact one_ne_zero)
      calc (w₂R 0) • w₁R + (-q₁) • w₂R
          = (A⁻¹ * A).mulVec ((w₂R 0) • w₁R + (-q₁) • w₂R) := by
              rw [Matrix.nonsing_inv_mul A hA_unit, Matrix.one_mulVec]
        _ = A⁻¹.mulVec (A.mulVec ((w₂R 0) • w₁R + (-q₁) • w₂R)) :=
              (Matrix.mulVec_mulVec _ A⁻¹ A).symm
        _ = 0 := by rw [hcomb, Matrix.mulVec_zero]
    have h1 := Fintype.linearIndependent_iff.mp hbas.linearIndependent_real ![w₂R 0, -q₁, 0]
      (by simpa [Fin.sum_univ_three, w₁R, w₂R] using hzero) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    exact hq₁_ne (neg_eq_zero.mp h1)
  let L : ℝ := diagQuadEllipsoid c hc.le u₀
  have hL_pos : 0 < L := (isDefinite_diagQuadEllipsoid hc).pos_of_ne_zero hu₀_ne
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hL_sq : L ^ 2 = u₀ 0 ^ 2 + c * u₀ 1 ^ 2 := diagQuadEllipsoid_sq c hc.le u₀
  let z₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => u₀ 0 / L | 0, 1 => c * u₀ 1 / L | 1, 0 => -u₀ 1 / L | 1, 1 => u₀ 0 / L
  have hz₂_det : z₂.det = 1 := by
    rw [Matrix.det_fin_two]; simp only [z₂, Matrix.of_apply]; field_simp [hL_ne]; rw [hL_sq]; ring
  have hz₂_iso : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc.le (z₂.mulVec u) = diagQuadEllipsoid c hc.le u := by
    intro u; rw [diagQuadEllipsoid_apply, diagQuadEllipsoid_apply]; congr 1
    have h0 : (z₂.mulVec u) 0 = (u₀ 0 * u 0 + c * u₀ 1 * u 1) / L := by
      simp [z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    have h1 : (z₂.mulVec u) 1 = (-u₀ 1 * u 0 + u₀ 0 * u 1) / L := by
      simp [z₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
    rw [h0, h1]; field_simp [hL_ne]; rw [hL_sq]; ring
  have hz₂_u₀ : z₂.mulVec u₀ = ![L, 0] := by
    ext i; fin_cases i
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, z₂]; field_simp [hL_ne]; rw [hL_sq]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, z₂]; ring
  let Z : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 | 1, 1 => z₂ 0 0 | 1, 2 => z₂ 0 1 | 2, 1 => z₂ 1 0 | 2, 2 => z₂ 1 1 | _, _ => 0
  have hZ_det : Z.det = 1 := by
    rw [Matrix.det_fin_three]; simpa [Z, Matrix.det_fin_two] using hz₂_det
  let G₀ : Matrix (Fin 3) (Fin 3) ℝ := Z * A
  have hG₀_det : G₀.det = 1 := by rw [Matrix.det_mul, hZ_det, hAdet, mul_one]
  have hG₀_row0 : G₀ 0 = ![1, 0, 0] := by
    ext j; fin_cases j <;> simp [G₀, Z, A, Matrix.mul_apply, Fin.sum_univ_three]
  have hG₀_w₁ : G₀.mulVec w₁R = ![q₁, 0, 0] := by
    dsimp [G₀]; rw [← Matrix.mulVec_mulVec, hAw₁]
    ext i; fin_cases i <;> simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hG₀_w₂ : G₀.mulVec w₂R = ![w₂R 0, L, 0] := by
    have hAw₂0 : Aw₂ 0 = w₂R 0 := by simp [Aw₂, A, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hZ0 : (Z.mulVec Aw₂) 0 = w₂R 0 := by
      simp [Z, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hAw₂0]
    have hZ1 : (Z.mulVec Aw₂) 1 = (z₂.mulVec u₀) 0 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [Z, show Aw₂ 1 = u₀ 0 from rfl, show Aw₂ 2 = u₀ 1 from rfl,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hZ2 : (Z.mulVec Aw₂) 2 = (z₂.mulVec u₀) 1 := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      simp [Z, show Aw₂ 1 = u₀ 0 from rfl, show Aw₂ 2 = u₀ 1 from rfl,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hz₂_u₀] at hZ1 hZ2; dsimp [G₀]; rw [← Matrix.mulVec_mulVec]
    change Z.mulVec Aw₂ = ![w₂R 0, L, 0]; ext i; fin_cases i <;> simp [hZ0, hZ1, hZ2]
  have hlrb : lowerRightBlock G₀ = z₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [G₀, Z, A, Matrix.mul_apply, Fin.sum_univ_three]
  exact ⟨G₀, L, z₂, hL_pos, hG₀_det, hG₀_row0, hG₀_w₁, hG₀_w₂, hlrb, hz₂_iso⟩

private lemma shearGL_lattice_slices (w₁ w₂ w₃ : Fin 3 → ℤ)
    (hbas : IsIntLatticeBasis3 w₁ w₂ w₃) (G : GL (Fin 3) ℝ) (L : ℝ) (σ : ℤ)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG_w₂ : G.1.mulVec (fun j ↦ (w₂ j : ℝ)) = ![(w₂ 0 : ℝ), L, 0]) :
    G.1.mulVec '' ((Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]} ∧
    G.1.mulVec '' (((fun v ↦ v + (σ : ℝ) • fun j ↦ (w₃ j : ℝ)) '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      (fun u ↦ u + (σ : ℝ) • G.1.mulVec (fun j ↦ (w₃ j : ℝ))) ''
        (G.1.mulVec '' ((Submodule.span ℝ
          ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
          Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ)))) := by
  let w₁R : Fin 3 → ℝ := fun j ↦ (w₁ j : ℝ)
  let w₂R : Fin 3 → ℝ := fun j ↦ (w₂ j : ℝ)
  let w₃R : Fin 3 → ℝ := fun j ↦ (w₃ j : ℝ)
  let V : Set (Fin 3 → ℝ) := (Submodule.span ℝ ({w₁R, w₂R} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))
  refine ⟨?_, ?_⟩
  · have hspan_eq :
        Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![w₁, w₂] i j : ℝ))) =
          Submodule.span ℝ ({w₁R, w₂R} : Set (Fin 3 → ℝ)) := by
      congr 1; ext v; simp [w₁R, w₂R, Set.mem_range, Fin.exists_fin_two, eq_comm]
    ext u; constructor
    · rintro ⟨_, ⟨hxV, ⟨z0, rfl⟩⟩, rfl⟩
      have hxV' : (fun j ↦ (z0 j : ℝ)) ∈
          Submodule.span ℝ (Set.range (fun i : Fin 2 ↦ fun j ↦ (![w₁, w₂] i j : ℝ))) := by
        rw [hspan_eq]; exact hxV
      have hz_int := hbas.isPrimitivePair3.mem_span_int_of_mem_span_real hxV'
      rw [Submodule.mem_span_range_iff_exists_fun] at hz_int
      rcases hz_int with ⟨c, hc_eq⟩
      have hz_sum : z0 = c 0 • w₁ + c 1 • w₂ := by simpa [Fin.sum_univ_two] using hc_eq.symm
      have hzR : (fun j ↦ (z0 j : ℝ)) = (c 0 : ℝ) • w₁R + (c 1 : ℝ) • w₂R := by
        ext j; simp [w₁R, w₂R, congr_fun hz_sum j]
      refine ⟨c 0, c 1, ?_⟩
      dsimp only; rw [hzR, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hG_w₁, hG_w₂]
      ext j; fin_cases j <;> simp
    · rintro ⟨s, i, rfl⟩
      refine ⟨(s : ℝ) • w₁R + (i : ℝ) • w₂R, ⟨Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))),
        ⟨s • w₁ + i • w₂, by ext j; simp [w₁R, w₂R]⟩⟩, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hG_w₁, hG_w₂]
      ext j; fin_cases j <;> simp
  · ext u; constructor
    · rintro ⟨_, ⟨⟨v, hv, rfl⟩, ⟨z0, hz⟩⟩, rfl⟩
      refine ⟨G.1.mulVec v, ⟨v, ⟨hv, ⟨z0 - σ • w₃, ?_⟩⟩, rfl⟩,
        by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
      ext j; have hj := congr_fun hz j
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_mul,
        Pi.add_apply] at hj ⊢; linarith
    · rintro ⟨_, ⟨v, ⟨hv, ⟨z0, hz⟩⟩, rfl⟩, rfl⟩
      refine ⟨v + (σ : ℝ) • w₃R, ⟨⟨v, hv, rfl⟩, ⟨z0 + σ • w₃, ?_⟩⟩,
        by rw [Matrix.mulVec_add, Matrix.mulVec_smul]⟩
      ext j; have hj := congr_fun hz j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        w₃R] at hj ⊢; linarith

/-- Given a $\mathbb{Z}^3$-basis `(w₁, w₂, w₃)` with `0 < w₁ 0`, `0 < c`, and `σ ∈ {1, -1}`,
there exist `G ∈ GL (Fin 3) ℝ` and `H, L > 0` satisfying the shear normalization properties:
top row `![1, 0, 0]`, `diagQuadEllipsoid`-isometric lower-right block, normalized images of
`w₁`, `w₂`, `span_ℝ{w₁, w₂}`, and `span_ℝ{w₁, w₂} + σ • w₃`, integer-plane spacing `H`,
covolume identity `w₁ 0 * L * H = 1` with 2D fundamental-parallelogram Lebesgue volume
`ENNReal.ofReal ((w₁ 0 : ℝ) * L)`, and lattice coset descriptions for `Γ` and `Γ'`. -/
theorem exists_shearGL_of_isIntLatticeBasis3
    (w₁ w₂ w₃ : Fin 3 → ℤ) (hbas : IsIntLatticeBasis3 w₁ w₂ w₃) (hq1 : 0 < w₁ 0)
    {c : ℝ} (hc : 0 < c) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ (G : GL (Fin 3) ℝ) (H L : ℝ), 0 < H ∧ 0 < L ∧
      G.1 0 = ![1, 0, 0] ∧
      (∀ u : Fin 2 → ℝ,
        diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
          diagQuadEllipsoid c hc.le u) ∧
      G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0] ∧
      G.1.mulVec '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) =
        {u : Fin 3 → ℝ | u 2 = 0} ∧
      G.1.mulVec '' ((fun v ↦ v + (σ : ℝ) • fun j ↦ (w₃ j : ℝ)) '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) =
        {u : Fin 3 → ℝ | u 2 = H} ∧
      G.1.mulVec (fun j ↦ (w₂ j : ℝ)) = ![(w₂ 0 : ℝ), L, 0] ∧
      (∀ z : Fin 3 → ℤ, ∃ k : ℤ,
        G.1.mulVec (fun j ↦ (z j : ℝ)) 2 = (k : ℝ) * H) ∧
      (∀ t : ℝ, 0 < t → t < 1 →
        Disjoint {u : Fin 3 → ℝ | u 2 = t * H}
          (Set.range (fun z : Fin 3 → ℤ ↦ G.1.mulVec (fun j ↦ (z j : ℝ))))) ∧
      (w₁ 0 : ℝ) * L * H = 1 ∧
      MeasureTheory.volume
        {u : Fin 2 → ℝ | ∃ α β : ℝ, α ∈ Set.Ico 0 1 ∧ β ∈ Set.Ico 0 1 ∧
          u = ![α * (w₁ 0 : ℝ) + β * (w₂ 0 : ℝ), β * L]} =
        ENNReal.ofReal ((w₁ 0 : ℝ) * L) ∧
      G.1.mulVec '' ((Submodule.span ℝ
          ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
          Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
        {u : Fin 3 → ℝ | ∃ s i : ℤ,
          u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]} ∧
      G.1.mulVec '' (((fun v ↦ v + (σ : ℝ) • fun j ↦ (w₃ j : ℝ)) '' (Submodule.span ℝ
          ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))) ∩
          Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
        (fun u ↦ u + (σ : ℝ) • G.1.mulVec (fun j ↦ (w₃ j : ℝ))) ''
          (G.1.mulVec '' ((Submodule.span ℝ
            ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
            Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ)))) := by
  let q₁ : ℝ := (w₁ 0 : ℝ)
  have hq₁_pos : 0 < q₁ := Int.cast_pos.mpr hq1
  have hq₁_ne : q₁ ≠ 0 := hq₁_pos.ne'
  let w₁R : Fin 3 → ℝ := fun j ↦ (w₁ j : ℝ)
  let w₂R : Fin 3 → ℝ := fun j ↦ (w₂ j : ℝ)
  let w₃R : Fin 3 → ℝ := fun j ↦ (w₃ j : ℝ)
  obtain ⟨G₀, L, z₂, hL_pos, hG₀_det, hG₀_row0, hG₀_w₁, hG₀_w₂, hlrb₀, hz₂_iso⟩ :=
    shearGL_stage1 w₁ w₂ w₃ hbas hq1 hc
  have hL_ne : L ≠ 0 := hL_pos.ne'
  let H₀ : ℝ := (G₀.mulVec ((σ : ℝ) • w₃R)) 2
  have hdet_abs : |q₁ * L * H₀| = 1 := by
    have hmat_det : (Matrix.of ![G₀.mulVec w₁R, G₀.mulVec w₂R, G₀.mulVec ((σ : ℝ) • w₃R)]).det =
        q₁ * L * H₀ := by
      dsimp [q₁, H₀]; rw [hG₀_w₁, hG₀_w₂, det_matrix_of_fin3_real]; simp
    have hmat_eq : Matrix.of ![G₀.mulVec w₁R, G₀.mulVec w₂R, G₀.mulVec ((σ : ℝ) • w₃R)] =
        Matrix.of ![w₁R, w₂R, (σ : ℝ) • w₃R] * G₀ᵀ := by
      ext i j; fin_cases i <;>
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm]
    rw [← hmat_det, hmat_eq, Matrix.det_mul, Matrix.det_transpose, hG₀_det, mul_one]
    have hbasR : |(Matrix.of ![w₁R, w₂R, w₃R]).det| = 1 := by
      have hcast : (Matrix.of ![w₁R, w₂R, w₃R]).det = ((Matrix.of ![w₁, w₂, w₃]).det : ℝ) := by
        rw [det_matrix_of_fin3_real, Matrix.det_fin_three]; push_cast; rfl
      rw [hcast, ← Int.cast_abs]; exact_mod_cast hbas
    have hσ_abs : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> norm_num
    have hrow_det : (Matrix.of ![w₁R, w₂R, (σ : ℝ) • w₃R]).det =
        (σ : ℝ) * (Matrix.of ![w₁R, w₂R, w₃R]).det := by
      simp only [det_matrix_of_fin3_real, Pi.smul_apply, smul_eq_mul]; ring
    rw [hrow_det, abs_mul, hσ_abs, one_mul, hbasR]
  have hH₀_ne : H₀ ≠ 0 := fun h0 ↦ by simp [h0] at hdet_abs
  let sgn : ℝ := if 0 < H₀ then 1 else -1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by dsimp [sgn]; split_ifs <;> norm_num
  let K : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, sgn]
  let Gmat : Matrix (Fin 3) (Fin 3) ℝ := K * G₀
  have hGmat_det : Gmat.det ≠ 0 := by
    rw [Matrix.det_mul, show K.det = sgn by simp [K, Matrix.det_diagonal, Fin.prod_univ_three],
      hG₀_det, mul_one]; exact hsgn_ne
  let G : GL (Fin 3) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero Gmat hGmat_det
  let H : ℝ := sgn * H₀
  have hH_pos : 0 < H := by
    dsimp [H, sgn]; split_ifs with hpos
    · simpa using hpos
    · linarith [lt_of_le_of_ne (not_lt.mp hpos) hH₀_ne]
  have hG1 : G.1 0 = ![1, 0, 0] := by
    ext j; fin_cases j <;> simp [G, Gmat, K, hG₀_row0, Matrix.mul_apply, Fin.sum_univ_three]
  have hG2 : ∀ u : Fin 2 → ℝ,
      diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) = diagQuadEllipsoid c hc.le u := by
    intro u
    have hlrb : lowerRightBlock G.1 = Matrix.diagonal ![1, sgn] * z₂ := by
      rw [← hlrb₀]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Gmat, K, Matrix.mul_apply, Fin.sum_univ_three]
    rw [hlrb, ← Matrix.mulVec_mulVec, ← hz₂_iso u, diagQuadEllipsoid_apply, diagQuadEllipsoid_apply]
    simp [Matrix.mulVec_diagonal, mul_pow, hsgn_sq]
  have hG_w₁ : G.1.mulVec w₁R = ![(w₁ 0 : ℝ), 0, 0] := by
    change (K * G₀).mulVec w₁R = ![q₁, 0, 0]; rw [← Matrix.mulVec_mulVec, hG₀_w₁]
    ext i; fin_cases i <;> simp [K, Matrix.mulVec_diagonal, q₁]
  have hG_w₂ : G.1.mulVec w₂R = ![(w₂ 0 : ℝ), L, 0] := by
    change (K * G₀).mulVec w₂R = ![w₂R 0, L, 0]; rw [← Matrix.mulVec_mulVec, hG₀_w₂]
    ext i; fin_cases i <;> simp [K, Matrix.mulVec_diagonal, w₂R]
  have hG_w₃_2 : (G.1.mulVec ((σ : ℝ) • w₃R)) 2 = H := by
    change ((K * G₀).mulVec ((σ : ℝ) • w₃R)) 2 = sgn * H₀
    rw [← Matrix.mulVec_mulVec]; simp [K, Matrix.mulVec_diagonal, H₀]
  have hqLH : (w₁ 0 : ℝ) * L * H = 1 := by
    have hprod_pos : 0 < q₁ * L * H := mul_pos (mul_pos hq₁_pos hL_pos) hH_pos
    have hprod_abs : |q₁ * L * H| = 1 := by
      rw [show q₁ * L * H = sgn * (q₁ * L * H₀) by dsimp [H]; ring, abs_mul,
        show |sgn| = 1 by dsimp [sgn]; split_ifs <;> norm_num, one_mul, hdet_abs]
    rwa [abs_of_pos hprod_pos] at hprod_abs
  let V : Set (Fin 3 → ℝ) := (Submodule.span ℝ ({w₁R, w₂R} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ))
  have hG4 : G.1.mulVec '' V = {u : Fin 3 → ℝ | u 2 = 0} := by
    ext u; constructor
    · rintro ⟨v, hv, rfl⟩
      rcases Submodule.mem_span_pair.mp hv with ⟨a, b, rfl⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hG_w₁, hG_w₂]; simp
    · intro hu2; change u 2 = 0 at hu2
      let b : ℝ := u 1 / L; let a : ℝ := (u 0 - b * (w₂ 0 : ℝ)) / q₁
      refine ⟨a • w₁R + b • w₂R, Submodule.mem_span_pair.mpr ⟨a, b, rfl⟩, ?_⟩
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hG_w₁, hG_w₂]
      ext i; fin_cases i <;> simp [a, b, q₁, div_mul_cancel₀ _ hq₁_ne, div_mul_cancel₀ _ hL_ne, hu2]
  have hG5 : G.1.mulVec '' ((fun v ↦ v + (σ : ℝ) • w₃R) '' V) = {u : Fin 3 → ℝ | u 2 = H} := by
    ext u; constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv0 : (G.1.mulVec v) 2 = 0 := by
        change G.1.mulVec v ∈ {w : Fin 3 → ℝ | w 2 = 0}; rw [← hG4]; exact ⟨v, hv, rfl⟩
      rw [Matrix.mulVec_add]; simp [hv0, hG_w₃_2]
    · intro hu2
      change u 2 = H at hu2
      rcases (show u - G.1.mulVec ((σ : ℝ) • w₃R) ∈ G.1.mulVec '' V by
        rw [hG4]; simp [hu2, hG_w₃_2]) with ⟨v, hv, hv_eq⟩
      exact ⟨v + (σ : ℝ) • w₃R, ⟨v, hv, rfl⟩, by rw [Matrix.mulVec_add, hv_eq, sub_add_cancel]⟩
  have hG7a : ∀ z : Fin 3 → ℤ, ∃ k : ℤ, G.1.mulVec (fun j ↦ (z j : ℝ)) 2 = (k : ℝ) * H := by
    intro z; obtain ⟨c, hc_eq, _⟩ := hbas.exists_unique_coords z
    have hzR : (fun j ↦ (z j : ℝ)) =
        (c 0 : ℝ) • w₁R + (c 1 : ℝ) • w₂R + ((σ * c 2 : ℤ) : ℝ) • ((σ : ℝ) • w₃R) := by
      ext j
      have hjR : (c 0 : ℝ) * (w₁ j : ℝ) + (c 1 : ℝ) * (w₂ j : ℝ) + (c 2 : ℝ) * (w₃ j : ℝ) =
          (z j : ℝ) := by exact_mod_cast congr_fun hc_eq j
      have hσR : ((σ * c 2 : ℤ) : ℝ) * ((σ : ℝ) * (w₃ j : ℝ)) = (c 2 : ℝ) * (w₃ j : ℝ) := by
        push_cast; rcases hσ with rfl | rfl <;> norm_num
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁R, w₂R, w₃R]; linarith
    refine ⟨σ * c 2, ?_⟩
    rw [hzR, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_smul]; simp [hG_w₁, hG_w₂, hG_w₃_2]
  have hG7b : ∀ t : ℝ, 0 < t → t < 1 →
      Disjoint {u : Fin 3 → ℝ | u 2 = t * H}
        (Set.range (fun z : Fin 3 → ℤ ↦ G.1.mulVec (fun j ↦ (z j : ℝ)))) := by
    intro t ht0 ht1; rw [Set.disjoint_left]; rintro u hu ⟨z, rfl⟩
    obtain ⟨k, hk⟩ := hG7a z
    have hteq : t = (k : ℝ) := mul_right_cancel₀ hH_pos.ne' (hu.symm.trans hk)
    have hk0 : (0 : ℤ) < k := Int.cast_pos.mp (hteq ▸ ht0)
    have hk1 : k < 1 := Int.cast_lt.mp (by simpa using hteq ▸ ht1); omega
  obtain ⟨hGamma, hGamma'⟩ := shearGL_lattice_slices w₁ w₂ w₃ hbas G L σ hG_w₁ hG_w₂
  exact ⟨G, H, L, hH_pos, hL_pos, hG1, hG2, hG_w₁, hG4, hG5, hG_w₂, hG7a, hG7b, hqLH,
    covolume_parallelogram_finTwo hq₁_pos hL_pos, hGamma, hGamma'⟩

end ShearGL

/-! ### Section 3: Elliptical Cylinders, `f2Map`, and Lebesgue Volume -/

section CylindersAndVolume

/-- Two-dimensional Lebesgue area $\mathbb{B}_c := \pi / \sqrt{c}$ of the closed unit ball of
`diagQuadEllipsoid c hc` (`0 < c`). -/
noncomputable def unitBallArea (c : ℝ) : ℝ := Real.pi / Real.sqrt c

/-- Definitional unfolding of `unitBallArea`. -/
theorem unitBallArea_def (c : ℝ) : unitBallArea c = Real.pi / Real.sqrt c := rfl

/-- Genuine 2D Lebesgue volume of `{w | diagQuadEllipsoid c hc.le w ≤ R}` for `0 < c`, `0 ≤ R`. -/
theorem volume_diagQuadEllipsoid_closedBall {c : ℝ} (hc : 0 < c) {R : ℝ} (hR : 0 ≤ R) :
    MeasureTheory.volume {w : Fin 2 → ℝ | diagQuadEllipsoid c hc.le w ≤ R} =
      ENNReal.ofReal (unitBallArea c * R ^ 2) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => 1 | 1, 1 => Real.sqrt c | _, _ => 0
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.mulVecLin M
  have hT_det : LinearMap.det T = Real.sqrt c := by
    rw [← LinearMap.det_toMatrix' T]
    have hmat : LinearMap.toMatrix' T = M := by ext i j; simp [T]
    rw [hmat, Matrix.det_fin_two]; simp [M]
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hset : {w : Fin 2 → ℝ | diagQuadEllipsoid c hc.le w ≤ R} =
      T ⁻¹' (WithLp.toLp 2 ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      diagQuadEllipsoid_apply]
    have hnorm : ‖WithLp.toLp 2 (T w)‖ = Real.sqrt (w 0 ^ 2 + c * w 1 ^ 2) := by
      rw [PiLp.norm_eq_of_L2]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have h0 : T w 0 = w 0 := by simp [T, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : T w 1 = Real.sqrt c * w 1 := by
        simp [T, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1, mul_pow, Real.sq_sqrt hc.le]
    rw [hnorm]
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap _ (hT_det ▸ hsqrt_pos.ne'),
    (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
      measurableSet_closedBall.nullMeasurableSet,
    EuclideanSpace.volume_closedBall_fin_two, hT_det, abs_of_pos (inv_pos.mpr hsqrt_pos),
    ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hsqrt_pos.le)]
  congr 1; rw [unitBallArea_def]; ring

private lemma continuous_diagQuadEllipsoid {c : ℝ} (hc : 0 ≤ c) :
    Continuous (diagQuadEllipsoid c hc) := by
  have hfun : (fun u : Fin 2 → ℝ ↦ diagQuadEllipsoid c hc u) =
      fun u ↦ Real.sqrt (u 0 ^ 2 + c * u 1 ^ 2) := funext (diagQuadEllipsoid_apply c hc)
  change Continuous (fun u : Fin 2 → ℝ ↦ diagQuadEllipsoid c hc u); rw [hfun]; fun_prop

/-- Genuine 3D Lebesgue volume of `TauCeti.approxCylinder (diagQuadEllipsoid c hc.le) u E R` for
`0 < c`, `0 ≤ R`. -/
theorem volume_approxCylinder_diagQuad {c : ℝ} (hc : 0 < c) (u : Fin 2 → ℝ) (E : ℝ) {R : ℝ}
    (hR : 0 ≤ R) :
    MeasureTheory.volume (TauCeti.approxCylinder (diagQuadEllipsoid c hc.le) u E R) =
      ENNReal.ofReal (E * unitBallArea c * R ^ 2) := by
  let S : Set (ℝ × (Fin 2 → ℝ)) := TauCeti.approxCylinder (diagQuadEllipsoid c hc.le) u E R
  have hS_closed : IsClosed S := by
    have hcont : Continuous (fun z : ℝ × (Fin 2 → ℝ) ↦
        diagQuadEllipsoid c hc.le (z.1 • u - z.2)) :=
      (continuous_diagQuadEllipsoid hc.le).comp
        ((continuous_fst.smul continuous_const).sub continuous_snd)
    rw [show S = {z : ℝ × (Fin 2 → ℝ) | 0 ≤ z.1} ∩ {z | z.1 ≤ E} ∩
        {z | diagQuadEllipsoid c hc.le (z.1 • u - z.2) ≤ R} by ext z; simp [S, and_assoc]]
    exact ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_fst continuous_const)).inter (isClosed_le hcont continuous_const)
  rw [MeasureTheory.Measure.volume_eq_prod,
    MeasureTheory.Measure.prod_apply hS_closed.measurableSet]
  let B : Set (Fin 2 → ℝ) := {w : Fin 2 → ℝ | diagQuadEllipsoid c hc.le w ≤ R}
  have hfiber : ∀ α : ℝ, MeasureTheory.volume (Prod.mk α ⁻¹' S) =
      Set.indicator (Set.Icc 0 E) (fun _ ↦ MeasureTheory.volume B) α := by
    intro α; by_cases hα : α ∈ Set.Icc 0 E
    · rw [Set.indicator_of_mem hα]
      have hpre : Prod.mk α ⁻¹' S = (fun y : Fin 2 → ℝ ↦ y + -(α • u)) ⁻¹' B := by
        ext y; simp only [Set.mem_preimage, S, TauCeti.mem_approxCylinder_iff, B, Set.mem_ofPred_eq,
          hα.1, hα.2, true_and, ← sub_eq_add_neg]
        rw [show α • u - y = -(y - α • u) by abel, map_neg_eq_map]
      rw [hpre, MeasureTheory.measure_preimage_add_right]
    · rw [Set.indicator_of_notMem hα]
      have hpre : Prod.mk α ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_preimage, S, TauCeti.mem_approxCylinder_iff,
          Set.mem_empty_iff_false, iff_false]
        exact fun ⟨h0, h1, _⟩ ↦ hα ⟨h0, h1⟩
      rw [hpre, MeasureTheory.measure_empty]
  simp_rw [hfiber]
  rw [MeasureTheory.lintegral_indicator measurableSet_Icc, MeasureTheory.lintegral_const,
    MeasureTheory.Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    volume_diagQuadEllipsoid_closedBall hc hR,
    ← ENNReal.ofReal_mul (mul_nonneg (by rw [unitBallArea_def]; positivity) (sq_nonneg R))]
  congr 1; ring

/-- First cylinder parameterization $\Pi_{1,@}[z]$ for `z = (x, ![y, H]) : ℝ × (Fin 2 → ℝ)`. -/
noncomputable def pi1Cylinder (c D q : ℝ) (hc : 0 ≤ c) (z : ℝ × (Fin 2 → ℝ)) :
    Set (ℝ × (Fin 2 → ℝ)) :=
  TauCeti.approxCylinder (diagQuadEllipsoid c hc) (z.1⁻¹ • z.2) |z.1|
    (D * q * diagQuadEllipsoid c hc z.2 / |z.1|)

/-- Definitional unfolding of `pi1Cylinder`. -/
theorem pi1Cylinder_def (c D q : ℝ) (hc : 0 ≤ c) (z : ℝ × (Fin 2 → ℝ)) :
    pi1Cylinder c D q hc z =
      TauCeti.approxCylinder (diagQuadEllipsoid c hc) (z.1⁻¹ • z.2) |z.1|
        (D * q * diagQuadEllipsoid c hc z.2 / |z.1|) := rfl

/-- Membership characterization for `pi1Cylinder`. -/
@[simp, grind =]
theorem mem_pi1Cylinder_iff (c D q : ℝ) (hc : 0 ≤ c) (z w : ℝ × (Fin 2 → ℝ)) :
    w ∈ pi1Cylinder c D q hc z ↔
      0 ≤ w.1 ∧ w.1 ≤ |z.1| ∧
        diagQuadEllipsoid c hc (w.1 • (z.1⁻¹ • z.2) - w.2) ≤
          D * q * diagQuadEllipsoid c hc z.2 / |z.1| := Iff.rfl

/-- Second cylinder parameterization $\Pi_{2,@}[p]$ for `p = (x, y) : ℝ × ℝ`. -/
noncomputable def pi2Cylinder (c D q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    Set (ℝ × (Fin 2 → ℝ)) :=
  let theta := diagQuadEllipsoid c hc ![p.1, q]
  TauCeti.approxCylinder (diagQuadEllipsoid c hc)
    ![p.1 * p.2 / theta ^ 2, q * p.2 / theta ^ 2]
    (H * theta ^ 2 / (q * |p.2|)) (D * q * |p.2| / theta)

/-- Definitional unfolding of `pi2Cylinder`. -/
theorem pi2Cylinder_def (c D q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    pi2Cylinder c D q H hc p =
      TauCeti.approxCylinder (diagQuadEllipsoid c hc)
        ![p.1 * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2,
          q * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2]
        (H * diagQuadEllipsoid c hc ![p.1, q] ^ 2 / (q * |p.2|))
        (D * q * |p.2| / diagQuadEllipsoid c hc ![p.1, q]) := rfl

/-- Membership characterization for `pi2Cylinder`. -/
@[simp, grind =]
theorem mem_pi2Cylinder_iff (c D q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) (w : ℝ × (Fin 2 → ℝ)) :
    w ∈ pi2Cylinder c D q H hc p ↔
      0 ≤ w.1 ∧ w.1 ≤ H * diagQuadEllipsoid c hc ![p.1, q] ^ 2 / (q * |p.2|) ∧
        diagQuadEllipsoid c hc
          (w.1 • ![p.1 * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2,
            q * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2] - w.2) ≤
          D * q * |p.2| / diagQuadEllipsoid c hc ![p.1, q] := Iff.rfl

/-- Reparameterization map $f_2 : \mathbb{R}^2 \to \mathbb{R} \times \mathbb{R}^2$ sending
`(x, y)` to `(H * (x² + c q²) / (q y), ![H x / q, H])`. -/
noncomputable def f2Map (c q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) : ℝ × (Fin 2 → ℝ) :=
  (H * diagQuadEllipsoid c hc ![p.1, q] ^ 2 / (q * p.2), ![H * p.1 / q, H])

/-- Definitional unfolding of `f2Map`. -/
theorem f2Map_def (c q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    f2Map c q H hc p =
      (H * diagQuadEllipsoid c hc ![p.1, q] ^ 2 / (q * p.2), ![H * p.1 / q, H]) := rfl

/-- Pointwise evaluation formula for `f2Map`. -/
@[simp, grind =]
theorem f2Map_apply (c q H : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    f2Map c q H hc p =
      (H * diagQuadEllipsoid c hc ![p.1, q] ^ 2 / (q * p.2), ![H * p.1 / q, H]) := rfl

/-- Infinite approximation cylinder $\widehat{\Pi}_N(u, R)$ with unrestricted first coordinate. -/
def infApproxCylinder {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (R : ℝ) :
    Set (ℝ × (Fin d → ℝ)) :=
  {z : ℝ × (Fin d → ℝ) | N (z.1 • u - z.2) ≤ R}

/-- Definitional unfolding of `infApproxCylinder`. -/
theorem infApproxCylinder_def {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (R : ℝ) :
    infApproxCylinder N u R = {z : ℝ × (Fin d → ℝ) | N (z.1 • u - z.2) ≤ R} := rfl

/-- Membership characterization for `infApproxCylinder`. -/
@[simp, grind =]
theorem mem_infApproxCylinder_iff {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) (u : Fin d → ℝ) (R : ℝ)
    (z : ℝ × (Fin d → ℝ)) :
    z ∈ infApproxCylinder N u R ↔ N (z.1 • u - z.2) ≤ R := Iff.rfl

/-- Infinite second cylinder parameterization $\widehat{\Pi}_{2,@}[p]$ for `p = (x, y) : ℝ × ℝ`. -/
noncomputable def pi2InfCylinder (c D q : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    Set (ℝ × (Fin 2 → ℝ)) :=
  let theta := diagQuadEllipsoid c hc ![p.1, q]
  infApproxCylinder (diagQuadEllipsoid c hc)
    ![p.1 * p.2 / theta ^ 2, q * p.2 / theta ^ 2] (D * q * |p.2| / theta)

/-- Definitional unfolding of `pi2InfCylinder`. -/
theorem pi2InfCylinder_def (c D q : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    pi2InfCylinder c D q hc p =
      infApproxCylinder (diagQuadEllipsoid c hc)
        ![p.1 * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2,
          q * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2]
        (D * q * |p.2| / diagQuadEllipsoid c hc ![p.1, q]) := rfl

/-- Membership characterization for `pi2InfCylinder`. -/
@[simp, grind =]
theorem mem_pi2InfCylinder_iff (c D q : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) (z : ℝ × (Fin 2 → ℝ)) :
    z ∈ pi2InfCylinder c D q hc p ↔
      diagQuadEllipsoid c hc
        (z.1 • ![p.1 * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2,
          q * p.2 / diagQuadEllipsoid c hc ![p.1, q] ^ 2] - z.2) ≤
        D * q * |p.2| / diagQuadEllipsoid c hc ![p.1, q] := Iff.rfl

private lemma theta_pos {c q x : ℝ} (hc : 0 < c) (hq : 0 < q) :
    0 < diagQuadEllipsoid c hc.le ![x, q] := by
  rw [diagQuadEllipsoid_apply]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg x) (mul_pos hc (sq_pos_of_pos hq)))

/-- Equivalence $\Pi_{1,@}[f_2(x, y)] = \Pi_{2,@}[x, y]$ for `y ≠ 0`, `0 < c`, `0 < q`, `0 < H`.
-/
theorem pi1Cylinder_f2Map_eq {c D q H x y : ℝ} (hy : y ≠ 0) (hc : 0 < c) (hq : 0 < q)
    (hH : 0 < H) :
    pi1Cylinder c D q hc.le (f2Map c q H hc.le (x, y)) = pi2Cylinder c D q H hc.le (x, y) := by
  let θ := diagQuadEllipsoid c hc.le ![x, q]
  have hθ_pos : 0 < θ := theta_pos hc hq
  have hθ_ne : θ ≠ 0 := hθ_pos.ne'
  have hx'_abs : |H * θ ^ 2 / (q * y)| = H * θ ^ 2 / (q * |y|) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hH, abs_of_pos (sq_pos_of_pos hθ_pos), abs_of_pos hq]
  have hdir : (H * θ ^ 2 / (q * y))⁻¹ • (![H * x / q, H] : Fin 2 → ℝ) =
      ![x * y / θ ^ 2, q * y / θ ^ 2] := by
    ext i; fin_cases i <;>
      · simp [Pi.smul_apply, smul_eq_mul]; field_simp [hy, hq.ne', hH.ne', hθ_ne]
  have hnorm_y' : diagQuadEllipsoid c hc.le ![H * x / q, H] = (H / q) * θ := by
    dsimp [θ]; rw [diagQuadEllipsoid_apply, diagQuadEllipsoid_apply]
    have hsq : (H * x / q) ^ 2 + c * H ^ 2 = (H / q) ^ 2 * (x ^ 2 + c * q ^ 2) := by
      field_simp [hq.ne']
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hH.le hq.le)]
  have hrad : D * q * diagQuadEllipsoid c hc.le ![H * x / q, H] / |H * θ ^ 2 / (q * y)| =
      D * q * |y| / θ := by
    rw [hnorm_y', hx'_abs]; field_simp [hy, hq.ne', hH.ne', hθ_ne]
  rw [pi1Cylinder_def, pi2Cylinder_def, f2Map_apply]
  dsimp only; rw [hdir, hrad, hx'_abs]

/-- First-coordinate inversion identity for `f2Map`:
$(f_2(x, y))_0 = q \|(f_2(x, y))_1\|_@^2 / (y H)$. -/
theorem f2Map_fst_eq {c q H x y : ℝ} (hc : 0 ≤ c) (hy : y ≠ 0) (hq : 0 < q) (hH : 0 < H) :
    (f2Map c q H hc (x, y)).1 =
      q * diagQuadEllipsoid c hc (f2Map c q H hc (x, y)).2 ^ 2 / (y * H) := by
  simp only [f2Map_apply, diagQuadEllipsoid_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hy, hq.ne', hH.ne']

/-- Genuine 3D Lebesgue volume of `pi2Cylinder`: $D^2 H q \mathbb{B}_c |y|$. -/
theorem volume_pi2Cylinder {c D q H x y : ℝ} (hy : y ≠ 0) (hc : 0 < c) (hq : 0 < q)
    (hH : 0 < H) (hD : 0 ≤ D) :
    MeasureTheory.volume (pi2Cylinder c D q H hc.le (x, y)) =
      ENNReal.ofReal (D ^ 2 * H * q * unitBallArea c * |y|) := by
  let θ := diagQuadEllipsoid c hc.le ![x, q]
  have hθ_pos : 0 < θ := theta_pos hc hq
  have hy_pos : 0 < |y| := abs_pos.mpr hy
  rw [pi2Cylinder_def]
  change MeasureTheory.volume (TauCeti.approxCylinder (diagQuadEllipsoid c hc.le) _
      (H * θ ^ 2 / (q * |y|)) (D * q * |y| / θ)) = _
  rw [volume_approxCylinder_diagQuad hc _ _ (by positivity)]
  congr 1; field_simp [hq.ne', hy_pos.ne', hθ_pos.ne']

/-- Genuine 3D Lebesgue volume of `pi1Cylinder` at `f2Map (x, y)`: $D^2 H q \mathbb{B}_c |y|$. -/
theorem volume_pi1Cylinder_f2Map {c D q H x y : ℝ} (hy : y ≠ 0) (hc : 0 < c) (hq : 0 < q)
    (hH : 0 < H) (hD : 0 ≤ D) :
    MeasureTheory.volume (pi1Cylinder c D q hc.le (f2Map c q H hc.le (x, y))) =
      ENNReal.ofReal (D ^ 2 * H * q * unitBallArea c * |y|) := by
  rw [pi1Cylinder_f2Map_eq hy hc hq hH]
  exact volume_pi2Cylinder hy hc hq hH hD

/-- Covolume-normalized Lebesgue volume of `pi2Cylinder` when `q * L * H = 1`:
$D^2 \mathbb{B}_c |y| / L$. -/
theorem volume_pi2Cylinder_div {c D q H L x y : ℝ} (hy : y ≠ 0) (hc : 0 < c) (hq : 0 < q)
    (hH : 0 < H) (hD : 0 ≤ D) (hL_eq : q * L * H = 1) :
    MeasureTheory.volume (pi2Cylinder c D q H hc.le (x, y)) =
      ENNReal.ofReal (D ^ 2 * unitBallArea c * |y| / L) := by
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hL_eq
  rw [volume_pi2Cylinder hy hc hq hH hD]
  congr 1; field_simp [hL_ne]
  calc D ^ 2 * H * q * unitBallArea c * L
      = D ^ 2 * unitBallArea c * (q * L * H) := by ring
    _ = D ^ 2 * unitBallArea c := by rw [hL_eq, mul_one]

/-- Covolume-normalized Lebesgue volume of `pi1Cylinder` at `f2Map (x, y)` when `q * L * H = 1`:
$D^2 \mathbb{B}_c |y| / L$. -/
theorem volume_pi1Cylinder_f2Map_div {c D q H L x y : ℝ} (hy : y ≠ 0) (hc : 0 < c) (hq : 0 < q)
    (hH : 0 < H) (hD : 0 ≤ D) (hL_eq : q * L * H = 1) :
    MeasureTheory.volume (pi1Cylinder c D q hc.le (f2Map c q H hc.le (x, y))) =
      ENNReal.ofReal (D ^ 2 * unitBallArea c * |y| / L) := by
  rw [pi1Cylinder_f2Map_eq hy hc hq hH]
  exact volume_pi2Cylinder_div hy hc hq hH hD hL_eq

/-- For every integer `s` with `|(s : ℝ)| ≤ D`, `(s * q, 0)` belongs to `pi2InfCylinder`. -/
theorem mul_fst_mem_pi2InfCylinder {c D q : ℝ} (hc : 0 < c) (hq : 0 < q) {s : ℤ}
    (hs : |(s : ℝ)| ≤ D) (x y : ℝ) :
    ((s : ℝ) * q, (0 : Fin 2 → ℝ)) ∈ pi2InfCylinder c D q hc.le (x, y) := by
  rw [mem_pi2InfCylinder_iff]
  dsimp only
  let θ := diagQuadEllipsoid c hc.le ![x, q]
  have hθ_pos : 0 < θ := theta_pos hc hq
  have hvec : ((s : ℝ) * q) • ![x * y / θ ^ 2, q * y / θ ^ 2] - (0 : Fin 2 → ℝ) =
      ((s : ℝ) * q * y / θ ^ 2) • ![x, q] := by
    ext i; fin_cases i <;> simp <;> ring
  change diagQuadEllipsoid c hc.le (((s : ℝ) * q) • ![x * y / θ ^ 2, q * y / θ ^ 2] - 0) ≤
      D * q * |y| / θ
  rw [hvec, map_smul_eq_mul, Real.norm_eq_abs, abs_div, abs_mul, abs_mul,
    abs_of_pos (sq_pos_of_pos hθ_pos), abs_of_pos hq]
  have hcalc : |(s : ℝ)| * q * |y| / θ ^ 2 * θ = |(s : ℝ)| * (q * |y| / θ) := by
    field_simp [hθ_pos.ne']
  rw [hcalc]
  calc |(s : ℝ)| * (q * |y| / θ)
      ≤ D * (q * |y| / θ) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = D * q * |y| / θ := by ring

end CylindersAndVolume

/-! ### Section 4: The Star-Shaped Open Domain $B_2$ -/

section DomainB2

/-- Parameter domain $B_2 := \{ (x, y) \in \mathbb{R}^2 \mid \widehat{\Pi}_{2,@}[x, y] \cap
G(\Gamma) \subset \mathbb{Z} \cdot (q, 0, 0) \}$. -/
def b2Set (c D q q₂ L : ℝ) (hc : 0 ≤ c) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | ∀ s i : ℤ,
    ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) ∈ pi2InfCylinder c D q hc p →
    ∃ k : ℤ, ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) = ((k : ℝ) * q, 0)}

/-- Definitional unfolding of `b2Set`. -/
theorem b2Set_def (c D q q₂ L : ℝ) (hc : 0 ≤ c) :
    b2Set c D q q₂ L hc =
      {p : ℝ × ℝ | ∀ s i : ℤ,
        ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) ∈ pi2InfCylinder c D q hc p →
        ∃ k : ℤ, ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) = ((k : ℝ) * q, 0)} := rfl

/-- Membership characterization for `b2Set`. -/
@[simp, grind =]
theorem mem_b2Set_iff (c D q q₂ L : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    p ∈ b2Set c D q q₂ L hc ↔
      ∀ s i : ℤ,
        ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) ∈ pi2InfCylinder c D q hc p →
        ∃ k : ℤ, ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) = ((k : ℝ) * q, 0) := Iff.rfl

/-- Quadratic form $F_{x,y}(s, i)$ governing membership of lattice points `(s q + i q₂, ![i L, 0])`
in `pi2InfCylinder c D q hc (x, y)`. -/
def fPoly (c D q q₂ L x y : ℝ) (s i : ℤ) : ℝ :=
  (((s : ℝ) * q + (i : ℝ) * q₂) ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 +
    ((i : ℝ) * L) ^ 2 * x ^ 2 -
    2 * ((i : ℝ) * L) * ((s : ℝ) * q + (i : ℝ) * q₂) * x * y +
    c * ((i : ℝ) * L * q) ^ 2

/-- Definitional unfolding of `fPoly`. -/
theorem fPoly_def (c D q q₂ L x y : ℝ) (s i : ℤ) :
    fPoly c D q q₂ L x y s i =
      (((s : ℝ) * q + (i : ℝ) * q₂) ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 +
        ((i : ℝ) * L) ^ 2 * x ^ 2 -
        2 * ((i : ℝ) * L) * ((s : ℝ) * q + (i : ℝ) * q₂) * x * y +
        c * ((i : ℝ) * L * q) ^ 2 := rfl

/-- Exact radial scaling identity for `fPoly`:
$F_{t x, t y}(s, i) = t^2 F_{x, y}(s, i) + (1 - t^2) c (i L q)^2$. -/
theorem fPoly_smul (c D q q₂ L t x y : ℝ) (s i : ℤ) :
    fPoly c D q q₂ L (t * x) (t * y) s i =
      t ^ 2 * fPoly c D q q₂ L x y s i + (1 - t ^ 2) * (c * ((i : ℝ) * L * q) ^ 2) := by
  simp only [fPoly_def]; ring

private lemma mem_pi2InfCylinder_slice_iff {c D q : ℝ} (hc : 0 < c) (hq : 0 < q) (hD : 0 ≤ D)
    (x y β ζ : ℝ) :
    (β, ![ζ, 0]) ∈ pi2InfCylinder c D q hc.le (x, y) ↔
      (β ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 + ζ ^ 2 * x ^ 2 - 2 * ζ * β * x * y + c * (ζ * q) ^ 2 ≤
        0 := by
  let θ := diagQuadEllipsoid c hc.le ![x, q]
  have hθ_pos : 0 < θ := theta_pos hc hq
  have hθ_sq : θ ^ 2 = x ^ 2 + c * q ^ 2 := diagQuadEllipsoid_sq c hc.le ![x, q]
  rw [mem_pi2InfCylinder_iff]
  have hnorm : diagQuadEllipsoid c hc.le (β • ![x * y / θ ^ 2, q * y / θ ^ 2] - ![ζ, 0]) =
      Real.sqrt ((β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2) / θ ^ 2 := by
    rw [diagQuadEllipsoid_apply]
    have h0 : (β • ![x * y / θ ^ 2, q * y / θ ^ 2] - ![ζ, 0]) 0 =
        (β * x * y - ζ * θ ^ 2) / θ ^ 2 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      field_simp [hθ_pos.ne']
    have h1 : (β • ![x * y / θ ^ 2, q * y / θ ^ 2] - ![ζ, 0]) 1 = (β * q * y) / θ ^ 2 := by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
        Matrix.cons_val_zero, sub_zero]; ring
    rw [h0, h1, div_pow, div_pow, mul_div_assoc', ← add_div,
      Real.sqrt_div (by positivity), Real.sqrt_sq (sq_nonneg θ)]
  have hmul : (Real.sqrt ((β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2) / θ ^ 2 ≤
      D * q * |y| / θ) ↔
      Real.sqrt ((β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2) ≤ D * q * |y| * θ := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hθ_pos) hθ_pos]
    constructor <;> intro h
    · exact le_of_mul_le_mul_right (by
        calc Real.sqrt ((β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2) * θ
            ≤ D * q * |y| * θ ^ 2 := h
          _ = (D * q * |y| * θ) * θ := by ring) hθ_pos
    · calc Real.sqrt ((β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2) * θ
          ≤ (D * q * |y| * θ) * θ := mul_le_mul_of_nonneg_right h hθ_pos.le
        _ = D * q * |y| * θ ^ 2 := by ring
  change diagQuadEllipsoid c hc.le (β • ![x * y / θ ^ 2, q * y / θ ^ 2] - ![ζ, 0]) ≤
      D * q * |y| / θ ↔ _
  rw [hnorm, hmul, Real.sqrt_le_left (by positivity)]
  have hid : (β * x * y - ζ * θ ^ 2) ^ 2 + c * (β * q * y) ^ 2 - (D * q * |y| * θ) ^ 2 =
      θ ^ 2 * ((β ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 + ζ ^ 2 * x ^ 2 - 2 * ζ * β * x * y +
        c * (ζ * q) ^ 2) := by
    have hD2 : (D * q * |y| * θ) ^ 2 = D ^ 2 * q ^ 2 * y ^ 2 * θ ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]
    rw [hD2, hθ_sq]; ring
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right (by linarith) (sq_pos_of_pos hθ_pos),
    fun h ↦ by have hle := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg θ) h; linarith⟩

/-- Unconditional quadratic-polynomial characterization of `b2Set`, valid for all `(x, y) ∈ ℝ²`,
including `y = 0` and `s q + i q₂ = 0`. -/
theorem mem_b2Set_iff_fPoly_pos {c D q q₂ L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L)
    (hD : 0 ≤ D) (x y : ℝ) :
    (x, y) ∈ b2Set c D q q₂ L hc.le ↔
      ∀ s i : ℤ, i ≠ 0 → 0 < fPoly c D q q₂ L x y s i := by
  rw [mem_b2Set_iff]
  have hspan_iff (s i : ℤ) :
      (∃ k : ℤ, ((s : ℝ) * q + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) = ((k : ℝ) * q, 0)) ↔
        i = 0 := by
    constructor
    · rintro ⟨k, hk⟩
      have hsnd := congr_fun (congrArg Prod.snd hk) 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at hsnd
      exact Int.cast_injective (α := ℝ) (by simpa using (mul_eq_zero.mp hsnd).resolve_right hL.ne')
    · rintro rfl
      exact ⟨s, Prod.ext (by simp) (by ext j; fin_cases j <;> simp)⟩
  simp_rw [hspan_iff, mem_pi2InfCylinder_slice_iff hc hq hD, fPoly_def]
  exact ⟨fun h s i hi ↦ not_le.mp fun hle ↦ hi (h s i hle),
    fun h s i hle ↦ by_contra fun hi ↦ not_lt.mpr hle (h s i hi)⟩

private lemma fPoly_eq_sq_add {c D q q₂ L x y : ℝ} (s i : ℤ) :
    fPoly c D q q₂ L x y s i =
      (((s : ℝ) * q + (i : ℝ) * q₂) * y - (i : ℝ) * L * x) ^ 2 +
        c * ((i : ℝ) * L * q) ^ 2 - D ^ 2 * q ^ 2 * y ^ 2 := by
  simp only [fPoly_def]; ring

private lemma continuous_fPoly (c D q q₂ L : ℝ) (s i : ℤ) :
    Continuous (fun p : ℝ × ℝ ↦ fPoly c D q q₂ L p.1 p.2 s i) := by
  have hfun : (fun p : ℝ × ℝ ↦ fPoly c D q q₂ L p.1 p.2 s i) =
      fun p ↦ (((s : ℝ) * q + (i : ℝ) * q₂) ^ 2 - D ^ 2 * q ^ 2) * p.2 ^ 2 +
        ((i : ℝ) * L) ^ 2 * p.1 ^ 2 -
        2 * ((i : ℝ) * L) * ((s : ℝ) * q + (i : ℝ) * q₂) * p.1 * p.2 +
        c * ((i : ℝ) * L * q) ^ 2 := rfl
  rw [hfun]; fun_prop

/-- `b2Set` is an open subset of `ℝ × ℝ` for `0 < c`, `0 < q`, `0 < L`, `0 ≤ D`. -/
theorem isOpen_b2Set {c D q q₂ L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L) (hD : 0 ≤ D) :
    IsOpen (b2Set c D q q₂ L hc.le) := by
  rw [Metric.isOpen_iff]
  rintro ⟨x, y⟩ hxy
  rw [mem_b2Set_iff_fPoly_pos hc hq hL hD] at hxy
  by_cases hy : y = 0
  · subst hy
    let δ : ℝ := Real.sqrt c * L / (D + 1)
    refine ⟨δ, by positivity, ?_⟩
    rintro ⟨x', y'⟩ hdist
    rw [mem_b2Set_iff_fPoly_pos hc hq hL hD]
    intro s i hi
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] at hdist
    have hy'_abs : |y'| < δ := by simpa using hdist.2
    have h1 : |y'| * (D + 1) < Real.sqrt c * L := by
      simpa [δ] using (lt_div_iff₀ (by positivity : (0 : ℝ) < D + 1)).mp hy'_abs
    have hsq := pow_lt_pow_left₀ (show D * |y'| < Real.sqrt c * L by nlinarith [abs_nonneg y'])
      (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt hc.le] at hsq
    have hi_ge : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
      exact_mod_cast (by nlinarith [Int.one_le_abs hi, sq_abs i] : (1 : ℤ) ≤ i ^ 2)
    have hclq : c * L ^ 2 * q ^ 2 ≤ c * ((i : ℝ) * L * q) ^ 2 := by
      calc c * L ^ 2 * q ^ 2 = (c * L ^ 2 * q ^ 2) * 1 := (mul_one _).symm
        _ ≤ (c * L ^ 2 * q ^ 2) * (i : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hi_ge (by positivity)
        _ = c * ((i : ℝ) * L * q) ^ 2 := by ring
    have hq2 : D ^ 2 * q ^ 2 * y' ^ 2 < c * L ^ 2 * q ^ 2 := by nlinarith [sq_pos_of_pos hq]
    rw [fPoly_eq_sq_add]
    linarith [sq_nonneg (((s : ℝ) * q + (i : ℝ) * q₂) * y' - (i : ℝ) * L * x')]
  · have hy_pos : 0 < |y| := abs_pos.mpr hy
    let δ₀ : ℝ := min 1 (|y| / 2)
    have hδ₀ : 0 < δ₀ := lt_min one_pos (half_pos hy_pos)
    let I₀ : ℤ := ⌊D * (|y| + 1) / (Real.sqrt c * L)⌋ + 1
    have hI₀_ge : (1 : ℤ) ≤ I₀ := by
      have : 0 ≤ D * (|y| + 1) / (Real.sqrt c * L) := by positivity
      dsimp [I₀]; linarith [Int.floor_nonneg.mpr this]
    let B₀ : ℝ := ((I₀ : ℝ) * L * (|x| + 1) + D * q * (3 / 2 * |y|)) / (|y| / 2)
    let S₀ : ℤ := ⌊(B₀ + (I₀ : ℝ) * |q₂|) / q⌋ + 1
    have hS₀_nn : (0 : ℤ) ≤ S₀ := by
      have : 0 ≤ (B₀ + (I₀ : ℝ) * |q₂|) / q := by positivity
      dsimp [S₀]; linarith [Int.floor_nonneg.mpr this]
    let idxI : Finset ℤ := (Finset.Icc (-I₀) I₀).erase 0
    let idxS : Finset ℤ := Finset.Icc (-S₀) S₀
    let idx : Finset (ℤ × ℤ) := idxS ×ˢ idxI
    have hpair_open : ∀ p : ℤ × ℤ, ∃ rp > 0, p ∈ idx →
        ∀ z ∈ Metric.ball (x, y) rp, 0 < fPoly c D q q₂ L z.1 z.2 p.1 p.2 := by
      rintro ⟨s, i⟩
      by_cases hp : (s, i) ∈ idx
      · have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
        have hpos_val : 0 < (fun p : ℝ × ℝ ↦ fPoly c D q q₂ L p.1 p.2 s i) (x, y) := hxy s i hi0
        obtain ⟨rp, hrp, hball⟩ := Metric.mem_nhds_iff.mp
          ((continuous_fPoly c D q q₂ L s i).continuousAt.eventually (lt_mem_nhds hpos_val))
        exact ⟨rp, hrp, fun _ ↦ hball⟩
      · exact ⟨1, one_pos, fun h ↦ absurd h hp⟩
    choose rp hrp_pos hrp_ball using hpair_open
    have hp0 : (0, (1 : ℤ)) ∈ idx := Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨by linarith, hS₀_nn⟩,
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_Icc.mpr ⟨by linarith, hI₀_ge⟩⟩⟩
    let δ : ℝ := idx.inf' ⟨(0, 1), hp0⟩ (fun p ↦ min δ₀ (rp p))
    refine ⟨δ, (Finset.lt_inf'_iff _).mpr fun p _ ↦ lt_min hδ₀ (hrp_pos p), ?_⟩
    rintro ⟨x', y'⟩ hdist
    have hδ_le_δ₀ : δ ≤ δ₀ := (Finset.inf'_le _ hp0).trans (min_le_left _ _)
    have hdist_xy : |x' - x| < δ ∧ |y' - y| < δ := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, max_lt_iff] using hdist
    have hx'_lt : |x'| ≤ |x| + 1 := by
      have := (hdist_xy.1.trans_le hδ_le_δ₀).trans_le (min_le_left _ _)
      linarith [abs_sub_abs_le_abs_sub x' x]
    have hy'_hi1 : |y'| ≤ |y| + 1 := by
      have := (hdist_xy.2.trans_le hδ_le_δ₀).trans_le (min_le_left _ _)
      linarith [abs_sub_abs_le_abs_sub y' y]
    have hy'_half : |y - y'| < |y| / 2 := by
      rw [abs_sub_comm]; exact (hdist_xy.2.trans_le hδ_le_δ₀).trans_le (min_le_right _ _)
    have hy'_lo : |y| / 2 ≤ |y'| := by linarith [abs_sub_abs_le_abs_sub y y']
    have hy'_hi : |y'| ≤ 3 / 2 * |y| := by
      rw [abs_sub_comm] at hy'_half; linarith [abs_sub_abs_le_abs_sub y' y]
    rw [mem_b2Set_iff_fPoly_pos hc hq hL hD]
    intro s i hi
    by_cases hi_bdd : i ∈ idxI
    · by_cases hs_bdd : s ∈ idxS
      · have hp_mem : (s, i) ∈ idx := Finset.mem_product.mpr ⟨hs_bdd, hi_bdd⟩
        exact hrp_ball (s, i) hp_mem (x', y') (Metric.mem_ball.mpr
          ((Metric.mem_ball.mp hdist).trans_le
            ((Finset.inf'_le _ hp_mem).trans (min_le_right _ _))))
      · have hi_abs : |(i : ℝ)| ≤ (I₀ : ℝ) := by
          exact_mod_cast abs_le.mpr (Finset.mem_Icc.mp (Finset.mem_erase.mp hi_bdd).2)
        have hs_gt : (S₀ : ℝ) < |(s : ℝ)| := by
          simp only [idxS, Finset.mem_Icc, not_and_or, not_le] at hs_bdd
          rcases hs_bdd with h | h
          · have hlt : (S₀ : ℝ) < -(s : ℝ) := by exact_mod_cast (by omega : S₀ < -s)
            exact hlt.trans_le (neg_le_abs _)
          · exact (show (S₀ : ℝ) < s from by exact_mod_cast h).trans_le (le_abs_self _)
        have hβ_gt : B₀ < |(s : ℝ) * q + (i : ℝ) * q₂| := by
          have hS₀_gt : (B₀ + (I₀ : ℝ) * |q₂|) / q < (S₀ : ℝ) := by
            dsimp [S₀]; push_cast; exact Int.lt_floor_add_one _
          have hsq_gt : B₀ + (I₀ : ℝ) * |q₂| < |(s : ℝ)| * q :=
            (div_lt_iff₀ hq).mp (hS₀_gt.trans hs_gt)
          have hiq₂ : |(i : ℝ) * q₂| ≤ (I₀ : ℝ) * |q₂| := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right hi_abs (abs_nonneg _)
          have htri := abs_sub_abs_le_abs_sub ((s : ℝ) * q) (-((i : ℝ) * q₂))
          rw [sub_neg_eq_add, abs_mul, abs_of_pos hq, abs_neg] at htri
          linarith
        have hB_mul : (I₀ : ℝ) * L * (|x| + 1) + D * q * (3 / 2 * |y|) <
            |(s : ℝ) * q + (i : ℝ) * q₂| * (|y| / 2) := by
          have h1 := mul_lt_mul_of_pos_right hβ_gt (half_pos hy_pos)
          rwa [div_mul_cancel₀ _ (half_pos hy_pos).ne'] at h1
        have hterm1 : |(s : ℝ) * q + (i : ℝ) * q₂| * (|y| / 2) ≤
            |((s : ℝ) * q + (i : ℝ) * q₂) * y'| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy'_lo (abs_nonneg _)
        have hterm2 : |(i : ℝ) * L * x'| ≤ (I₀ : ℝ) * L * (|x| + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos hL]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hi_abs hL.le) hx'_lt (abs_nonneg _)
            (by positivity)
        have hterm3 : D * q * |y'| ≤ D * q * (3 / 2 * |y|) :=
          mul_le_mul_of_nonneg_left hy'_hi (by positivity)
        have hmain : D * q * |y'| < |((s : ℝ) * q + (i : ℝ) * q₂) * y' - (i : ℝ) * L * x'| := by
          linarith [abs_sub_abs_le_abs_sub (((s : ℝ) * q + (i : ℝ) * q₂) * y')
            ((i : ℝ) * L * x')]
        have hsq_gt := pow_lt_pow_left₀ hmain (by positivity) (by norm_num : 2 ≠ 0)
        rw [mul_pow, mul_pow, sq_abs, sq_abs] at hsq_gt
        have hc_pos : 0 < c * ((i : ℝ) * L * q) ^ 2 := by
          have : (i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi; positivity
        rw [fPoly_eq_sq_add]; linarith
    · have hi_gt : (I₀ : ℝ) < |(i : ℝ)| := by
        simp only [idxI, Finset.mem_erase, Finset.mem_Icc, not_and_or, not_le] at hi_bdd
        rcases hi_bdd with h | h | h
        · exact absurd hi h
        · have hlt : (I₀ : ℝ) < -(i : ℝ) := by exact_mod_cast (by omega : I₀ < -i)
          exact hlt.trans_le (neg_le_abs _)
        · exact (show (I₀ : ℝ) < i from by exact_mod_cast h).trans_le (le_abs_self _)
      have h1 : D * (|y| + 1) < Real.sqrt c * L * (I₀ : ℝ) := by
        have hI₀_gt : D * (|y| + 1) / (Real.sqrt c * L) < (I₀ : ℝ) := by
          dsimp [I₀]; push_cast; exact Int.lt_floor_add_one _
        have := (div_lt_iff₀ (by positivity : 0 < Real.sqrt c * L)).mp hI₀_gt
        linarith [mul_comm (Real.sqrt c * L) (I₀ : ℝ)]
      have h2 : Real.sqrt c * L * (I₀ : ℝ) < Real.sqrt c * L * |(i : ℝ)| :=
        mul_lt_mul_of_pos_left hi_gt (by positivity)
      have h3 : D * |y'| ≤ D * (|y| + 1) := mul_le_mul_of_nonneg_left hy'_hi1 hD
      have hmul_q : D * q * |y'| < Real.sqrt c * (|(i : ℝ)| * L * q) := by
        have := mul_lt_mul_of_pos_right (by linarith : D * |y'| < Real.sqrt c * L * |(i : ℝ)|) hq
        linarith
      have hpow := pow_lt_pow_left₀ hmul_q (by positivity) (by norm_num : 2 ≠ 0)
      rw [mul_pow, mul_pow, sq_abs, mul_pow, Real.sq_sqrt hc.le, mul_pow, mul_pow, sq_abs] at hpow
      rw [fPoly_eq_sq_add]
      linarith [sq_nonneg (((s : ℝ) * q + (i : ℝ) * q₂) * y' - (i : ℝ) * L * x')]

/-- Central symmetry of `b2Set`: `-p ∈ b2Set ↔ p ∈ b2Set`. -/
theorem neg_mem_b2Set_iff (c D q q₂ L : ℝ) (hc : 0 ≤ c) (p : ℝ × ℝ) :
    -p ∈ b2Set c D q q₂ L hc ↔ p ∈ b2Set c D q q₂ L hc := by
  have hneg_mem (u : ℝ × ℝ) : -u ∈ b2Set c D q q₂ L hc → u ∈ b2Set c D q q₂ L hc := by
    intro hu s i hmem
    have hθ_eq : diagQuadEllipsoid c hc ![(-u).1, q] = diagQuadEllipsoid c hc ![u.1, q] := by
      rw [diagQuadEllipsoid_apply, diagQuadEllipsoid_apply]; simp [Prod.fst_neg]
    have hmem_neg : ((-s : ℤ) * q + (-i : ℤ) * q₂, ![((-i : ℤ) : ℝ) * L, 0]) ∈
        pi2InfCylinder c D q hc (-u) := by
      rw [mem_pi2InfCylinder_iff] at hmem ⊢; rw [hθ_eq]
      let v : Fin 2 → ℝ := ((s : ℝ) * q + (i : ℝ) * q₂) •
        ![u.1 * u.2 / diagQuadEllipsoid c hc ![u.1, q] ^ 2,
          q * u.2 / diagQuadEllipsoid c hc ![u.1, q] ^ 2] - ![(i : ℝ) * L, 0]
      have hv_eq : (((-s : ℤ) : ℝ) * q + ((-i : ℤ) : ℝ) * q₂) •
            ![(-u).1 * (-u).2 / diagQuadEllipsoid c hc ![u.1, q] ^ 2,
              q * (-u).2 / diagQuadEllipsoid c hc ![u.1, q] ^ 2] -
            ![((-i : ℤ) : ℝ) * L, 0] = ![-v 0, v 1] := by
        ext k; fin_cases k <;> simp [v, Prod.fst_neg, Prod.snd_neg] <;> ring
      have hnorm_flip : diagQuadEllipsoid c hc ![-v 0, v 1] = diagQuadEllipsoid c hc v := by
        rw [diagQuadEllipsoid_apply, diagQuadEllipsoid_apply]; simp
      rw [hv_eq, hnorm_flip, show |(-u).2| = |u.2| by simp]; exact hmem
    obtain ⟨k, hk⟩ := hu (-s) (-i) hmem_neg
    refine ⟨-k, ?_⟩
    have h1 := congrArg Prod.fst hk; have h2 := congr_fun (congrArg Prod.snd hk) 0
    simp only [Int.cast_neg, neg_mul, Matrix.cons_val_zero, Pi.zero_apply] at h1 h2
    refine Prod.ext (by simp only [Int.cast_neg, neg_mul]; linarith) ?_
    ext j; fin_cases j
    · exact show (i : ℝ) * L = 0 by linarith
    · rfl
  exact ⟨fun hp ↦ hneg_mem p hp, fun hp ↦ hneg_mem (-p) (by simpa using hp)⟩

private lemma smul_mem_b2Set_of_forall_fPoly_nonneg {c D q q₂ L : ℝ} (hc : 0 < c) (hq : 0 < q)
    (hL : 0 < L) (hD : 0 ≤ D) {x y : ℝ}
    (hpoly : ∀ s i : ℤ, i ≠ 0 → 0 ≤ fPoly c D q q₂ L x y s i)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) :
    (t * x, t * y) ∈ b2Set c D q q₂ L hc.le := by
  rw [mem_b2Set_iff_fPoly_pos hc hq hL hD]; intro s i hi; rw [fPoly_smul]
  have ht_sq : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
  have h1 : 0 ≤ t ^ 2 * fPoly c D q q₂ L x y s i := mul_nonneg (sq_nonneg t) (hpoly s i hi)
  have h2 : 0 < (1 - t ^ 2) * (c * ((i : ℝ) * L * q) ^ 2) := by
    have : (i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi; positivity
  linarith

/-- Star-shapedness from closure: if `p ∈ closure (b2Set ...)` and `-1 < t < 1`, then
`t • p ∈ b2Set ...`. -/
theorem smul_mem_b2Set_of_mem_closure {c D q q₂ L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L)
    (hD : 0 ≤ D) {p : ℝ × ℝ} (hp : p ∈ closure (b2Set c D q q₂ L hc.le))
    {t : ℝ} (ht : t ∈ Set.Ioo (-1) 1) :
    t • p ∈ b2Set c D q q₂ L hc.le := by
  have hpoly : ∀ s i : ℤ, i ≠ 0 → 0 ≤ fPoly c D q q₂ L p.1 p.2 s i := fun s i hi ↦
    (IsClosed.closure_subset_iff
      (isClosed_le continuous_const (continuous_fPoly c D q q₂ L s i))).mpr
      (fun u hu ↦ ((mem_b2Set_iff_fPoly_pos hc hq hL hD u.1 u.2).mp hu s i hi).le) hp
  exact smul_mem_b2Set_of_forall_fPoly_nonneg hc hq hL hD hpoly ht

/-- Horizontal shear invariance of `b2Set`: `(x, y) ∈ b2Set` implies
`(x + k * q * y / L, y) ∈ b2Set` for all `k : ℤ`. -/
theorem shear_mem_b2Set {c D q q₂ L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L) (hD : 0 ≤ D)
    {x y : ℝ} (hxy : (x, y) ∈ b2Set c D q q₂ L hc.le) (k : ℤ) :
    (x + (k : ℝ) * q * y / L, y) ∈ b2Set c D q q₂ L hc.le := by
  rw [mem_b2Set_iff_fPoly_pos hc hq hL hD] at hxy ⊢; intro s i hi
  have hid : fPoly c D q q₂ L (x + (k : ℝ) * q * y / L) y s i =
      fPoly c D q q₂ L x y (s - i * k) i := by
    rw [fPoly_eq_sq_add, fPoly_eq_sq_add]
    rw [show ((s : ℝ) * q + (i : ℝ) * q₂) * y - (i : ℝ) * L * (x + (k : ℝ) * q * y / L) =
        (((s - i * k : ℤ) : ℝ) * q + (i : ℝ) * q₂) * y - (i : ℝ) * L * x by
      push_cast; field_simp [hL.ne']; ring]
  rw [hid]; exact hxy (s - i * k) i hi

/-- Horizontal shear bijection `(β, ζ) ↦ (β + k * q / L * ζ, ζ)` fixes the first-coordinate axis
and maps `pi2InfCylinder (x, y) ∩ {z | z.2 1 = 0}` onto
`pi2InfCylinder (x + k * q * y / L, y) ∩ {z | z.2 1 = 0}`. -/
theorem pi2InfCylinder_shear_image {c D q L : ℝ} (hc : 0 < c) (hq : 0 < q) (hL : 0 < L)
    (hD : 0 ≤ D) (k : ℤ) (x y : ℝ) :
    let T : ℝ × (Fin 2 → ℝ) → ℝ × (Fin 2 → ℝ) :=
      fun z ↦ (z.1 + (k : ℝ) * q / L * z.2 0, z.2)
    Function.Bijective T ∧
      (∀ s : ℝ, T (s * q, 0) = (s * q, 0)) ∧
      T '' (pi2InfCylinder c D q hc.le (x, y) ∩ {z | z.2 1 = 0}) =
        pi2InfCylinder c D q hc.le (x + (k : ℝ) * q * y / L, y) ∩ {z | z.2 1 = 0} := by
  intro T
  have hbij : Function.Bijective T := by
    refine ⟨fun a b hab ↦ ?_,
      fun b ↦ ⟨(b.1 - (k : ℝ) * q / L * b.2 0, b.2), Prod.ext (by ring) rfl⟩⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp hab
    exact Prod.ext (by dsimp [T] at h1; rw [h2] at h1; linarith) h2
  have hpoly_eq (β ζ : ℝ) :
      ((β + (k : ℝ) * q / L * ζ) ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 +
          ζ ^ 2 * (x + (k : ℝ) * q * y / L) ^ 2 -
          2 * ζ * (β + (k : ℝ) * q / L * ζ) * (x + (k : ℝ) * q * y / L) * y +
          c * (ζ * q) ^ 2 =
        (β ^ 2 - D ^ 2 * q ^ 2) * y ^ 2 + ζ ^ 2 * x ^ 2 - 2 * ζ * β * x * y +
          c * (ζ * q) ^ 2 := by
    field_simp [hL.ne']; ring
  have himg : T '' (pi2InfCylinder c D q hc.le (x, y) ∩ {z | z.2 1 = 0}) =
      pi2InfCylinder c D q hc.le (x + (k : ℝ) * q * y / L, y) ∩ {z | z.2 1 = 0} := by
    ext w; constructor
    · rintro ⟨z, ⟨hz_cyl, hz1⟩, rfl⟩
      have hz_eq : z.2 = ![z.2 0, 0] := by ext j; fin_cases j <;> [rfl; exact hz1]
      have hquad := (mem_pi2InfCylinder_slice_iff hc hq hD x y z.1 (z.2 0)).mp
        (by rw [← hz_eq]; exact hz_cyl)
      rw [← hpoly_eq z.1 (z.2 0)] at hquad
      have hT := (mem_pi2InfCylinder_slice_iff hc hq hD (x + (k : ℝ) * q * y / L) y
        (z.1 + (k : ℝ) * q / L * z.2 0) (z.2 0)).mpr hquad
      exact ⟨by rw [← hz_eq] at hT; exact hT, hz1⟩
    · rintro ⟨hw_cyl, hw1⟩
      have hw_eq : w.2 = ![w.2 0, 0] := by ext j; fin_cases j <;> [rfl; exact hw1]
      let β₀ : ℝ := w.1 - (k : ℝ) * q / L * w.2 0
      have hw_cyl' : (β₀ + (k : ℝ) * q / L * w.2 0, ![w.2 0, 0]) ∈
          pi2InfCylinder c D q hc.le (x + (k : ℝ) * q * y / L, y) := by
        rw [← hw_eq]; convert hw_cyl using 2; simp [β₀]
      have hquad := (mem_pi2InfCylinder_slice_iff hc hq hD (x + (k : ℝ) * q * y / L) y
        (β₀ + (k : ℝ) * q / L * w.2 0) (w.2 0)).mp hw_cyl'
      rw [hpoly_eq β₀ (w.2 0)] at hquad
      have hpre := (mem_pi2InfCylinder_slice_iff hc hq hD x y β₀ (w.2 0)).mpr hquad
      exact ⟨(β₀, w.2), ⟨by rw [← hw_eq] at hpre; exact hpre, hw1⟩,
        Prod.ext (by simp [T, β₀]) rfl⟩
  exact ⟨hbij, fun s ↦ by simp [T], himg⟩

/-- Distinguished boundary point $\sqrt{\frac{4c}{4D^2 - 1}} (q_2 + q / 2, L)$ of `b2Set`. -/
noncomputable def frontierPointB2 (c D q q₂ L : ℝ) : ℝ × ℝ :=
  Real.sqrt (4 * c / (4 * D ^ 2 - 1)) • (q₂ + q / 2, L)

/-- Definitional unfolding of `frontierPointB2`. -/
theorem frontierPointB2_def (c D q q₂ L : ℝ) :
    frontierPointB2 c D q q₂ L = Real.sqrt (4 * c / (4 * D ^ 2 - 1)) • (q₂ + q / 2, L) := rfl

/-- For `0 < c`, `1 ≤ D`, `0 < q`, `0 < L`, `frontierPointB2 c D q q₂ L` lies on the topological
frontier of `b2Set c D q q₂ L hc.le`. -/
theorem frontierPointB2_mem_frontier_b2Set {c D q q₂ L : ℝ} (hc : 0 < c) (hD : 1 ≤ D)
    (hq : 0 < q) (hL : 0 < L) :
    frontierPointB2 c D q q₂ L ∈ frontier (b2Set c D q q₂ L hc.le) := by
  have h4D : 0 < 4 * D ^ 2 - 1 := by nlinarith
  let r₀ : ℝ := Real.sqrt (4 * c / (4 * D ^ 2 - 1))
  have hr₀_sq : r₀ ^ 2 = 4 * c / (4 * D ^ 2 - 1) := Real.sq_sqrt (by positivity)
  have hf_eq (s i : ℤ) :
      fPoly c D q q₂ L (r₀ * (q₂ + q / 2)) (r₀ * L) s i =
        c * L ^ 2 * q ^ 2 / (4 * D ^ 2 - 1) *
          (4 * ((s : ℝ) ^ 2 - (s : ℝ) * (i : ℝ) + D ^ 2 * (i : ℝ) ^ 2 - D ^ 2)) := by
    rw [fPoly_eq_sq_add]
    have h1 : ((s : ℝ) * q + (i : ℝ) * q₂) * (r₀ * L) - (i : ℝ) * L * (r₀ * (q₂ + q / 2)) =
        r₀ * L * q * ((s : ℝ) - (i : ℝ) / 2) := by ring
    rw [h1, mul_pow, mul_pow, mul_pow, hr₀_sq]; field_simp [h4D.ne']; ring
  have hquad_nonneg (s i : ℤ) (hi : i ≠ 0) :
      0 ≤ 4 * ((s : ℝ) ^ 2 - (s : ℝ) * (i : ℝ) + D ^ 2 * (i : ℝ) ^ 2 - D ^ 2) := by
    have hid : 4 * ((s : ℝ) ^ 2 - (s : ℝ) * (i : ℝ) + D ^ 2 * (i : ℝ) ^ 2 - D ^ 2) =
        (2 * (s : ℝ) - (i : ℝ)) ^ 2 + (4 * D ^ 2 - 1) * ((i : ℝ) ^ 2 - 1) - 1 := by ring
    rcases (by omega : i = 1 ∨ i = -1 ∨ (i ≤ -2 ∨ 2 ≤ i)) with rfl | rfl | hi2
    · have hreal : (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) - 1) := by
        exact_mod_cast (by rcases le_or_gt s 0 with h | h <;>
          [exact mul_nonneg_of_nonpos_of_nonpos h (by omega);
            exact mul_nonneg (by omega) (by omega)] : (0 : ℤ) ≤ s * (s - 1))
      calc 0 ≤ 4 * ((s : ℝ) * ((s : ℝ) - 1)) := mul_nonneg (by norm_num) hreal
        _ = 4 * ((s : ℝ) ^ 2 - (s : ℝ) * ((1 : ℤ) : ℝ) + D ^ 2 * ((1 : ℤ) : ℝ) ^ 2 - D ^ 2) := by
            push_cast; ring
    · have hreal : (0 : ℝ) ≤ (s : ℝ) * ((s : ℝ) + 1) := by
        exact_mod_cast (by rcases le_or_gt s (-1) with h | h <;>
          [exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega);
            exact mul_nonneg (by omega) (by omega)] : (0 : ℤ) ≤ s * (s + 1))
      calc 0 ≤ 4 * ((s : ℝ) * ((s : ℝ) + 1)) := mul_nonneg (by norm_num) hreal
        _ = 4 * ((s : ℝ) ^ 2 - (s : ℝ) * ((-1 : ℤ) : ℝ) + D ^ 2 * ((-1 : ℤ) : ℝ) ^ 2 - D ^ 2) := by
            push_cast; ring
    · have hi_sq : (4 : ℝ) ≤ (i : ℝ) ^ 2 := by
        exact_mod_cast (by rcases hi2 with h | h <;> nlinarith : (4 : ℤ) ≤ i ^ 2)
      rw [hid]; nlinarith [sq_nonneg (2 * (s : ℝ) - (i : ℝ))]
  have hpoly_nn : ∀ s i : ℤ, i ≠ 0 → 0 ≤ fPoly c D q q₂ L (r₀ * (q₂ + q / 2)) (r₀ * L) s i :=
    fun s i hi ↦ by rw [hf_eq s i]; exact mul_nonneg (by positivity) (hquad_nonneg s i hi)
  have hclosure : frontierPointB2 c D q q₂ L ∈ closure (b2Set c D q q₂ L hc.le) := by
    let seq : ℕ → ℝ × ℝ := fun n ↦ (1 - (1 : ℝ) / ((n : ℝ) + 2)) • frontierPointB2 c D q q₂ L
    have hmem : ∀ n : ℕ, seq n ∈ b2Set c D q q₂ L hc.le := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hn_lt : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one hn_pos).mpr (by linarith)
      have hxy := smul_mem_b2Set_of_forall_fPoly_nonneg hc hq hL (by positivity) hpoly_nn
        (t := 1 - (1 : ℝ) / ((n : ℝ) + 2)) ⟨by linarith, by linarith [one_div_pos.mpr hn_pos]⟩
      convert hxy using 1; ext <;> simp [seq, frontierPointB2_def, r₀]
    have htend : Tendsto seq atTop (𝓝 (frontierPointB2 c D q q₂ L)) := by
      have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 : Tendsto (fun n : ℕ ↦ 1 - (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hs := h1.smul (tendsto_const_nhds (x := frontierPointB2 c D q q₂ L))
      rwa [one_smul] at hs
    exact mem_closure_of_tendsto htend (Eventually.of_forall hmem)
  have hnot_mem : frontierPointB2 c D q q₂ L ∉ b2Set c D q q₂ L hc.le := by
    intro hmem
    have hpos : 0 < fPoly c D q q₂ L (r₀ * (q₂ + q / 2)) (r₀ * L) 1 1 :=
      (mem_b2Set_iff_fPoly_pos hc hq hL (by positivity) _ _).mp hmem 1 1 one_ne_zero
    have hzero : fPoly c D q q₂ L (r₀ * (q₂ + q / 2)) (r₀ * L) 1 1 = 0 := by rw [hf_eq 1 1]; simp
    linarith
  rw [frontier, (isOpen_b2Set hc hq hL (by positivity)).interior_eq]
  exact ⟨hclosure, hnot_mem⟩

end DomainB2

/-! ### Section 5: Concrete `[Nontrivial]` Witnesses -/

section ConcreteWitnesses

/-- Concrete domain witness at `(c, D, q, q₂, L) = (1, √2, 1, 0, 1)`: `(0, 0)` lies in `b2Set`,
`frontierPointB2` lies on `frontier b2Set`, and `2 • frontierPointB2` lies outside
`closure b2Set`. -/
theorem b2Set_concrete_witness :
    let B := b2Set 1 (Real.sqrt 2) 1 0 1 zero_le_one
    let p₀ := frontierPointB2 1 (Real.sqrt 2) 1 0 1
    (0, 0) ∈ B ∧ p₀ ∈ frontier B ∧ (2 : ℝ) • p₀ ∉ closure B := by
  intro B p₀
  have hD : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hp₀_fr : p₀ ∈ frontier B := frontierPointB2_mem_frontier_b2Set one_pos hD one_pos one_pos
  have h0_mem : (0, 0) ∈ B := by
    have h := smul_mem_b2Set_of_mem_closure one_pos one_pos one_pos (by positivity)
      (frontier_subset_closure hp₀_fr) (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)
    rwa [zero_smul] at h
  have h2_not : (2 : ℝ) • p₀ ∉ closure B := by
    intro hmem
    have hsub : B ⊆ {u : ℝ × ℝ | 0 ≤ fPoly 1 (Real.sqrt 2) 1 0 1 u.1 u.2 1 1} :=
      fun u hu ↦ ((mem_b2Set_iff_fPoly_pos one_pos one_pos one_pos (Real.sqrt_nonneg 2)
        u.1 u.2).mp hu 1 1 one_ne_zero).le
    have h2_nn : 0 ≤ fPoly 1 (Real.sqrt 2) 1 0 1 (2 * p₀.1) (2 * p₀.2) 1 1 :=
      (IsClosed.closure_subset_iff
        (isClosed_le continuous_const (continuous_fPoly 1 (Real.sqrt 2) 1 0 1 1 1))).mpr hsub hmem
    have hp₀_zero : fPoly 1 (Real.sqrt 2) 1 0 1 p₀.1 p₀.2 1 1 = 0 := by
      let r₀ : ℝ := Real.sqrt (4 * 1 / (4 * Real.sqrt 2 ^ 2 - 1))
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr₀_sq : r₀ ^ 2 = 4 / 7 := by
        dsimp [r₀]; rw [hsq2, Real.sq_sqrt (by norm_num)]; norm_num
      have hp1 : p₀.1 = r₀ * (1 / 2) := by simp [p₀, frontierPointB2_def, r₀]
      have hp2 : p₀.2 = r₀ := by simp [p₀, frontierPointB2_def, r₀]
      rw [hp1, hp2, fPoly_def]; push_cast; rw [hsq2]
      calc (((1 * 1 + 1 * 0) ^ 2 - 2 * 1 ^ 2) * r₀ ^ 2 + (1 * 1) ^ 2 * (r₀ * (1 / 2)) ^ 2 -
              2 * (1 * 1) * (1 * 1 + 1 * 0) * (r₀ * (1 / 2)) * r₀ + 1 * (1 * 1 * 1) ^ 2)
          = 1 - (7 / 4) * r₀ ^ 2 := by ring
        _ = 0 := by rw [hr₀_sq]; norm_num
    rw [fPoly_smul, hp₀_zero] at h2_nn; norm_num at h2_nn
  exact ⟨h0_mem, hp₀_fr, h2_not⟩

/-- Concrete non-diagonal $\mathbb{Z}^3$-basis witness for `exists_shearGL_of_isIntLatticeBasis3`
and `volume_pi1Cylinder_f2Map_div` at `w₁ = ![2, 1, 1]`, `w₂ = ![1, 1, 0]`, `w₃ = ![0, 1, 0]`,
`c = 2`, `σ = -1`. -/
theorem exists_shearGL_concrete_witness :
    let w₁ : Fin 3 → ℤ := ![2, 1, 1]
    let w₂ : Fin 3 → ℤ := ![1, 1, 0]
    let w₃ : Fin 3 → ℤ := ![0, 1, 0]
    IsIntLatticeBasis3 w₁ w₂ w₃ ∧
      ∃ (G : GL (Fin 3) ℝ) (H L : ℝ), 0 < H ∧ 0 < L ∧
        G.1 0 = ![1, 0, 0] ∧
        G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![2, 0, 0] ∧
        (2 : ℝ) * L * H = 1 ∧
        MeasureTheory.volume
          (pi1Cylinder 2 (Real.sqrt 2) 2 (by norm_num)
            (f2Map 2 2 H (by norm_num) (1, 1))) =
          ENNReal.ofReal (2 * unitBallArea 2 / L) := by
  intro w₁ w₂ w₃
  have hbas : IsIntLatticeBasis3 w₁ w₂ w₃ := by
    rw [isIntLatticeBasis3_iff, Matrix.det_fin_three]; norm_num [w₁, w₂, w₃]
  obtain ⟨G, H, L, hH, hL, hG1, _, hGw₁, _, _, _, _, _, hqLH, _, _, _⟩ :=
    exists_shearGL_of_isIntLatticeBasis3 w₁ w₂ w₃ hbas (by norm_num [w₁])
      (by norm_num : (0 : ℝ) < 2) (-1) (Or.inr rfl)
  refine ⟨hbas, G, H, L, hH, hL, hG1, by simpa [w₁] using hGw₁,
    by simpa [w₁] using hqLH, ?_⟩
  have hvol := volume_pi1Cylinder_f2Map_div (c := (2 : ℝ)) (D := Real.sqrt 2) (q := (2 : ℝ))
    (H := H) (L := L) (x := (1 : ℝ)) (y := (1 : ℝ)) one_ne_zero (by norm_num) (by norm_num) hH
    (Real.sqrt_nonneg 2) (by simpa [w₁] using hqLH)
  simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using hvol

end ConcreteWitnesses

end Papers.arxiv_2308_03049
