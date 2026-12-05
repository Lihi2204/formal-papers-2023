module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert I McLachlan, "Runge--Kutta methods
   determined from extended phase space methods for Hamiltonian systems", arXiv:2308.06516,
   https://arxiv.org/abs/2308.06516. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.Dual
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.SeparableSplitting
public import PaperLib.NumericalAnalysis.TimeIntegration.SymmetricComposition

/-!
# Pihajoki's Extended Phase Space System and Duplicated Vector Fields

Formalization of Sections 1 and 2 setup (`extendedrk.tex` equations (1)–(2), lines 55–128) of
Robert I McLachlan, *"Runge--Kutta methods determined from extended phase space methods for
Hamiltonian systems"*, `arXiv:2308.06516v1`.

We connect Pihajoki's extended Hamiltonian system $\hat{H}(q, x, p, y) = H(x, p) + H(q, y)$ with
extended symplectic form $\hat{\omega} = dq \wedge dp + dx \wedge dy$ on $(E \times E) \times
(E \times E)$ to the affine-equivariant duplicated differential equation $\dot{z} = f(\hat{z})$,
$\dot{\hat{z}} = f(z)$ on $E \times E$ via the coordinate permutation $(q, x, p, y) \mapsto
((q, y), (x, p))$. We establish:
1. Exact identification of the splitting flows $\exp(t X_{\hat{H}_A})$, $\exp(t X_{\hat{H}_B})$,
   and symmetric leapfrog integrator $\Phi_h$ with `SeparableSplitting.driftStep`,
   `SeparableSplitting.kickStep`, and `SeparableSplitting.splittingStep`;
2. Joint $C^\infty$ smoothness, swap equivariance, exact time-symmetry ($\Phi_{-h} \circ \Phi_h =
   \mathrm{id}$), and global smooth local order $2$ of $\Phi_h$ for the duplicated vector field;
3. Preservation of the doubled symplectic form
   $\hat{\Omega}((u_1, v_1), (u_2, v_2)) = \Omega(u_1, v_2) + \Omega(v_1, u_2)$
   (corresponding to $dz \wedge J d\hat{z}$) by the duplicated vector field, its shear flows,
   $\Phi_h$, and arbitrary multi-stage compositions $\prod_{i=1}^s \Phi_{\alpha_i h}$, together
   with orthogonality of diagonal and anti-diagonal tangent subspaces.

## Main declarations

- `Papers.arxiv_2308_06516.hamiltonianVectorField`,
  `Papers.arxiv_2308_06516.extendedPhaseFlowA`,
  `Papers.arxiv_2308_06516.extendedPhaseFlowB`,
  `Papers.arxiv_2308_06516.extendedPhaseLeapfrog`,
  `Papers.arxiv_2308_06516.phaseToDuplicated`: Pihajoki's extended phase space splitting flows
  on `(E × E) × (E × E)` and linear coordinate equivalence to `(E × E) × (E × E)` in `(z, \hat{z})`
  variables.
- `Papers.arxiv_2308_06516.duplicatedVectorField`,
  `Papers.arxiv_2308_06516.duplicatedFlowA`,
  `Papers.arxiv_2308_06516.duplicatedFlowB`,
  `Papers.arxiv_2308_06516.duplicatedLeapfrog`,
  `Papers.arxiv_2308_06516.phaseToDuplicated_extendedPhaseLeapfrog`,
  `Papers.arxiv_2308_06516.duplicatedLeapfrog_swap_conj`,
  `Papers.arxiv_2308_06516.duplicatedLeapfrog_neg_self`,
  `Papers.arxiv_2308_06516.hasSmoothLocalOrderFor_duplicatedLeapfrog`: duplicated vector field,
  shear flows, symmetric leapfrog integrator, swap conjugation to KDK leapfrog, time-symmetry, and
  second-order accuracy.
- `Papers.arxiv_2308_06516.doubledSymplecticForm`,
  `Papers.arxiv_2308_06516.doubledSymplecticForm_diag_diag`,
  `Papers.arxiv_2308_06516.doubledSymplecticForm_diag_anti`,
  `Papers.arxiv_2308_06516.infinitesimally_symplectic_duplicatedVectorField`,
  `Papers.arxiv_2308_06516.doubledSymplecticForm_fderiv_duplicatedLeapfrog`,
  `Papers.arxiv_2308_06516.eventually_doubledSymplecticForm_fderiv_composeStep`: doubled
  symplectic structure and exact symplecticity of the extended leapfrog and its compositions.

## Source correspondence

- `arXiv:2308.06516v1` (`extendedrk.tex`, Sections 1–2):
  - Equations (1)–(2) and splitting flows (lines 55–84, 112–120): `hamiltonianVectorField`,
    `extendedPhaseFlowA`, `extendedPhaseFlowB`, `extendedPhaseLeapfrog`, `phaseToDuplicated`,
    `duplicatedVectorField`, `duplicatedFlowA`, `duplicatedFlowB`, `duplicatedLeapfrog`,
    `phaseToDuplicated_extendedPhaseLeapfrog`, `hasSmoothLocalOrderFor_duplicatedLeapfrog`,
    `doubledSymplecticForm`, `doubledSymplecticForm_fderiv_duplicatedLeapfrog`.
-/

@[expose] public section

open scoped ContDiff Topology

namespace Papers.arxiv_2308_06516

/-! ### Extended Phase Space Hamiltonian Flows and Coordinate Equivalence -/

section ExtendedPhaseSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Canonical Hamiltonian vector field `X_H(q, p) = (∇_p H(q, p), -∇_q H(q, p))` associated with
a smooth Hamiltonian `H : E × E → ℝ` via the Riesz representation `InnerProductSpace.toDual ℝ E`. -/
noncomputable def hamiltonianVectorField (H : E × E → ℝ) (qp : E × E) : E × E :=
  ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun p ↦ H (qp.1, p)) qp.2),
    -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun q ↦ H (q, qp.2)) qp.1)))

/-- Definitional unfolding of `hamiltonianVectorField`. -/
lemma hamiltonianVectorField_def (H : E × E → ℝ) (qp : E × E) :
    hamiltonianVectorField H qp =
      ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun p ↦ H (qp.1, p)) qp.2),
        -((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun q ↦ H (q, qp.2)) qp.1))) := rfl

/-- Exact flow `exp(t X_{\hat{H}_A})` of the first extended Hamiltonian
`\hat{H}_A(q, x, p, y) = H(x, p)` on `(E × E) × (E × E)` (`extendedrk.tex` lines 74–79). -/
noncomputable def extendedPhaseFlowA (H : E × E → ℝ) (t : ℝ)
    (ζ : (E × E) × (E × E)) : (E × E) × (E × E) :=
  let q := ζ.1.1
  let x := ζ.1.2
  let p := ζ.2.1
  let y := ζ.2.2
  let v := hamiltonianVectorField H (x, p)
  ((q + t • v.1, x), (p, y + t • v.2))

/-- Exact flow `exp(t X_{\hat{H}_B})` of the second extended Hamiltonian
`\hat{H}_B(q, x, p, y) = H(q, y)` on `(E × E) × (E × E)`. -/
noncomputable def extendedPhaseFlowB (H : E × E → ℝ) (t : ℝ)
    (ζ : (E × E) × (E × E)) : (E × E) × (E × E) :=
  let q := ζ.1.1
  let x := ζ.1.2
  let p := ζ.2.1
  let y := ζ.2.2
  let v := hamiltonianVectorField H (q, y)
  ((q, x + t • v.1), (p + t • v.2, y))

/-- Symmetric Strang-type extended phase space leapfrog integrator
`\Phi_h = \exp(\frac{1}{2} h X_{\hat{H}_A}) \circ \exp(h X_{\hat{H}_B}) \circ
\exp(\frac{1}{2} h X_{\hat{H}_A})` (`extendedrk.tex` line 82). -/
noncomputable def extendedPhaseLeapfrog (H : E × E → ℝ) (h : ℝ)
    (ζ : (E × E) × (E × E)) : (E × E) × (E × E) :=
  extendedPhaseFlowA H ((1 / 2 : ℝ) * h)
    (extendedPhaseFlowB H h (extendedPhaseFlowA H ((1 / 2 : ℝ) * h) ζ))

end ExtendedPhaseSpace

section PhaseToDuplicated

/-- Linear coordinate isomorphism `(q, x, p, y) ≃ₗ[ℝ] ((q, y), (x, p))` identifying Pihajoki's
extended phase space coordinates `(q, x, p, y)` with duplicated variables `(z, \hat{z})`
(`extendedrk.tex` line 120). -/
def phaseToDuplicated (E : Type*) [AddCommGroup E] [Module ℝ E] :
    ((E × E) × (E × E)) ≃ₗ[ℝ] ((E × E) × (E × E)) where
  toFun ζ := ((ζ.1.1, ζ.2.2), (ζ.1.2, ζ.2.1))
  invFun w := ((w.1.1, w.2.1), (w.2.2, w.1.2))
  left_inv ζ := by rcases ζ with ⟨⟨q, x⟩, ⟨p, y⟩⟩; rfl
  right_inv w := by rcases w with ⟨⟨q, y⟩, ⟨x, p⟩⟩; rfl
  map_add' ζ₁ ζ₂ := rfl
  map_smul' c ζ := rfl

/-- Evaluation of `phaseToDuplicated`. -/
@[simp, grind =] lemma phaseToDuplicated_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q x p y : E) :
    phaseToDuplicated E ((q, x), (p, y)) = ((q, y), (x, p)) := rfl

/-- Inverse evaluation of `phaseToDuplicated`. -/
@[simp, grind =] lemma phaseToDuplicated_symm_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (q y x p : E) :
    (phaseToDuplicated E).symm ((q, y), (x, p)) = ((q, x), (p, y)) := rfl

end PhaseToDuplicated

/-! ### Duplicated ODE System and Symmetric Leapfrog Integrator -/

section DuplicatedSystem
variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

/-- Duplicated vector field `(z, \hat{z}) \mapsto (f(\hat{z}), f(z))` on `Z × Z` associated with
`f : Z → Z` (`extendedrk.tex` equation (2), lines 113–118). -/
def duplicatedVectorField (f : Z → Z) (w : Z × Z) : Z × Z :=
  (f w.2, f w.1)

omit [AddCommGroup Z] [Module ℝ Z] in
/-- Definitional unfolding of `duplicatedVectorField`. -/
lemma duplicatedVectorField_def (f : Z → Z) (w : Z × Z) :
    duplicatedVectorField f w = (f w.2, f w.1) := rfl

omit [AddCommGroup Z] [Module ℝ Z] in
/-- Evaluation of `duplicatedVectorField`. -/
@[simp, grind =] lemma duplicatedVectorField_apply (f : Z → Z) (z zHat : Z) :
    duplicatedVectorField f (z, zHat) = (f zHat, f z) := rfl

/-- Exact flow of the first split subsystem `(\dot{z}, \dot{\hat{z}}) = (f(\hat{z}), 0)`,
coinciding with `SeparableSplitting.kickStep f`. -/
def duplicatedFlowA (f : Z → Z) (t : ℝ) (w : Z × Z) : Z × Z :=
  SeparableSplitting.kickStep f t w

/-- Definitional unfolding of `duplicatedFlowA`. -/
lemma duplicatedFlowA_def (f : Z → Z) (t : ℝ) (w : Z × Z) :
    duplicatedFlowA f t w = SeparableSplitting.kickStep f t w := rfl

/-- Evaluation of `duplicatedFlowA`. -/
@[simp, grind =] lemma duplicatedFlowA_apply (f : Z → Z) (t : ℝ) (z zHat : Z) :
    duplicatedFlowA f t (z, zHat) = (z + t • f zHat, zHat) :=
  SeparableSplitting.kickStep_def f t (z, zHat)

/-- Exact flow of the second split subsystem `(\dot{z}, \dot{\hat{z}}) = (0, f(z))`,
coinciding with `SeparableSplitting.driftStep f`. -/
def duplicatedFlowB (f : Z → Z) (t : ℝ) (w : Z × Z) : Z × Z :=
  SeparableSplitting.driftStep f t w

/-- Definitional unfolding of `duplicatedFlowB`. -/
lemma duplicatedFlowB_def (f : Z → Z) (t : ℝ) (w : Z × Z) :
    duplicatedFlowB f t w = SeparableSplitting.driftStep f t w := rfl

/-- Evaluation of `duplicatedFlowB`. -/
@[simp, grind =] lemma duplicatedFlowB_apply (f : Z → Z) (t : ℝ) (z zHat : Z) :
    duplicatedFlowB f t (z, zHat) = (z, zHat + t • f z) :=
  SeparableSplitting.driftStep_def f t (z, zHat)

/-- Symmetric leapfrog integrator `\Phi_h = \exp(\frac{1}{2} h X_A) \circ \exp(h X_B) \circ
\exp(\frac{1}{2} h X_A)` on the duplicated space `Z × Z` (`extendedrk.tex` lines 122–126). -/
noncomputable def duplicatedLeapfrog (f : Z → Z) (h : ℝ) (w : Z × Z) : Z × Z :=
  duplicatedFlowA f ((1 / 2 : ℝ) * h)
    (duplicatedFlowB f h (duplicatedFlowA f ((1 / 2 : ℝ) * h) w))

/-- Definitional unfolding of `duplicatedLeapfrog`. -/
lemma duplicatedLeapfrog_def (f : Z → Z) (h : ℝ) (w : Z × Z) :
    duplicatedLeapfrog f h w =
      duplicatedFlowA f ((1 / 2 : ℝ) * h)
        (duplicatedFlowB f h (duplicatedFlowA f ((1 / 2 : ℝ) * h) w)) := rfl

/-- `duplicatedLeapfrog f h` equals `SeparableSplitting.splittingStep f f leapfrogKDKWeights h`. -/
theorem duplicatedLeapfrog_eq_splittingStep (f : Z → Z) (h : ℝ) (w : Z × Z) :
    duplicatedLeapfrog f h w =
      SeparableSplitting.splittingStep f f SeparableSplitting.leapfrogKDKWeights h w := by
  rcases w with ⟨z, zHat⟩
  ext <;> simp [duplicatedLeapfrog, duplicatedFlowA_apply, duplicatedFlowB_apply,
    SeparableSplitting.splittingStep_leapfrogKDK]

/-- At step size `h = 0`, `duplicatedLeapfrog f 0` is the identity on `Z × Z`. -/
@[simp, grind =] theorem duplicatedLeapfrog_zero (f : Z → Z) (w : Z × Z) :
    duplicatedLeapfrog f 0 w = w := by
  rcases w with ⟨z, zHat⟩
  ext <;> simp [duplicatedLeapfrog, duplicatedFlowA_apply, duplicatedFlowB_apply]

/-- Exact time-symmetry of `duplicatedLeapfrog`: `\Phi_{-h} (\Phi_h(w)) = w`. -/
theorem duplicatedLeapfrog_neg_self (f : Z → Z) (h : ℝ) (w : Z × Z) :
    duplicatedLeapfrog f (-h) (duplicatedLeapfrog f h w) = w := by
  rcases w with ⟨z, zHat⟩
  ext <;> simp [duplicatedLeapfrog, duplicatedFlowA_apply, duplicatedFlowB_apply]

/-- Conjugating `duplicatedLeapfrog f h` by `Prod.swap` yields the DKD leapfrog integrator
`SeparableSplitting.splittingStep f f SeparableSplitting.leapfrogDKDWeights h`. -/
theorem duplicatedLeapfrog_swap_conj (f : Z → Z) (h : ℝ) (w : Z × Z) :
    Prod.swap (duplicatedLeapfrog f h (Prod.swap w)) =
      SeparableSplitting.splittingStep f f SeparableSplitting.leapfrogDKDWeights h w := by
  rcases w with ⟨z, zHat⟩
  ext <;> simp [duplicatedLeapfrog, duplicatedFlowA_apply, duplicatedFlowB_apply,
    SeparableSplitting.splittingStep_leapfrogDKD]

/-- Under `phaseToDuplicated`, Pihajoki's extended phase space leapfrog `extendedPhaseLeapfrog H h`
is conjugate to `duplicatedLeapfrog (hamiltonianVectorField H) h` (`extendedrk.tex` line 120). -/
theorem phaseToDuplicated_extendedPhaseLeapfrog
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (H : E × E → ℝ) (h : ℝ) (ζ : (E × E) × (E × E)) :
    phaseToDuplicated E (extendedPhaseLeapfrog H h ζ) =
      duplicatedLeapfrog (hamiltonianVectorField H) h (phaseToDuplicated E ζ) := by
  rcases ζ with ⟨⟨q, x⟩, ⟨p, y⟩⟩
  ext <;> simp [extendedPhaseLeapfrog, extendedPhaseFlowA, extendedPhaseFlowB,
    duplicatedLeapfrog, duplicatedFlowA_apply, duplicatedFlowB_apply,
    phaseToDuplicated, hamiltonianVectorField]

end DuplicatedSystem

/-! ### Smoothness and Second-Order Accuracy of Duplicated Leapfrog -/

section DuplicatedOrder
variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Joint $C^\infty$ smoothness of `duplicatedLeapfrog f` on `ℝ × (Z × Z)` whenever `f` is
$C^\infty$. -/
theorem contDiff_duplicatedLeapfrog {f : Z → Z} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Function.uncurry (duplicatedLeapfrog f)) := by
  have hA : ContDiff ℝ ∞ (fun p : ℝ × (Z × Z) ↦ duplicatedFlowA f p.1 p.2) :=
    ((contDiff_fst.comp contDiff_snd).add
      (contDiff_fst.smul (hf.comp (contDiff_snd.comp contDiff_snd)))).prodMk
      (contDiff_snd.comp contDiff_snd)
  have hB : ContDiff ℝ ∞ (fun p : ℝ × (Z × Z) ↦ duplicatedFlowB f p.1 p.2) :=
    (contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).add
        (contDiff_fst.smul (hf.comp (contDiff_fst.comp contDiff_snd))))
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (Z × Z) ↦
      duplicatedFlowA f ((1 / 2 : ℝ) * p.1) p.2) :=
    hA.comp ((contDiff_const.mul contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (Z × Z) ↦
      duplicatedFlowB f p.1 (duplicatedFlowA f ((1 / 2 : ℝ) * p.1) p.2)) :=
    hB.comp (contDiff_fst.prodMk h1)
  exact h1.comp (contDiff_fst.prodMk h2)

/-- **Second-Order Accuracy of Duplicated Leapfrog**: whenever `f : Z → Z` is $C^\infty$,
`duplicatedLeapfrog f` has global smooth local order `2` for `duplicatedVectorField f`. -/
theorem hasSmoothLocalOrderFor_duplicatedLeapfrog {f : Z → Z} (hf : ContDiff ℝ ∞ f) :
    SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) 2
      (duplicatedLeapfrog f) := by
  suffices hord1 : SymmetricComposition.HasSmoothLocalOrderFor (duplicatedVectorField f) 1
      (duplicatedLeapfrog f) from
    SymmetricComposition.HasSmoothLocalOrderFor.even_order_of_symmetric (n := 0)
      (contDiff_duplicatedLeapfrog hf) (duplicatedLeapfrog_zero f)
      (duplicatedLeapfrog_neg_self f) hord1
  intro w₀ w hw_cd hw0 hw_ode
  obtain ⟨u, hu_nhds, hu_cd⟩ := hw_cd
  obtain ⟨r_cd, hrcd_pos, hrcd_sub⟩ := Metric.eventually_nhds_iff.mp hu_nhds
  let R : ℝ := r_cd / 2
  have hR_pos : 0 < R := half_pos hrcd_pos
  let χ : ContDiffBump (0 : ℝ) := ⟨R / 2, R, half_pos hR_pos, half_lt_self hR_pos⟩
  let wGlob : ℝ → Z × Z := fun t ↦ χ.toFun t • w t
  have hwGlob_cd : ContDiff ℝ ∞ wGlob := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : dist t 0 ≤ R
    · have ht_cd : dist t 0 < r_cd := ht.trans_lt (half_lt_self hrcd_pos)
      exact (χ.contDiff.contDiffAt).smul
        ((hu_cd.mono fun x hx ↦ hrcd_sub hx).contDiffAt (Metric.isOpen_ball.mem_nhds ht_cd))
    · have hev0 : wGlob =ᶠ[𝓝 t] 0 := by
        have hopen : IsOpen {x : ℝ | R < dist x 0} :=
          isOpen_lt continuous_const (continuous_id.dist continuous_const)
        filter_upwards [hopen.mem_nhds (not_le.mp ht)] with x hx
        simp [wGlob, χ.zero_of_le_dist hx.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev0
  have hwGlob_eq : wGlob =ᶠ[𝓝 (0 : ℝ)] w := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hR_pos)] with t ht
    have h1 : χ.toFun t = 1 :=
      χ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (Metric.mem_ball.mp ht).le)
    simp [wGlob, h1]
  have hwGlob0 : wGlob 0 = w₀ := by rw [hwGlob_eq.self_of_nhds, hw0]
  have hwGlob1 : deriv wGlob 0 = duplicatedVectorField f w₀ := by
    rw [hwGlob_eq.deriv_eq, hw_ode.self_of_nhds, hw0]
  let Φ₀ : ℝ → Z × Z := fun h ↦ duplicatedLeapfrog f h w₀
  have hΦ₀_cd : ContDiff ℝ ∞ Φ₀ :=
    (contDiff_duplicatedLeapfrog hf).comp (contDiff_id.prodMk contDiff_const)
  have hΦ1 : deriv Φ₀ 0 = duplicatedVectorField f w₀ := by
    let z₁ : ℝ → Z := fun h ↦ w₀.1 + ((1 / 2 : ℝ) * h) • f w₀.2
    let z₂ : ℝ → Z := fun h ↦ w₀.2 + h • f (z₁ h)
    have hdz₁ : HasDerivAt z₁ ((1 / 2 : ℝ) • f w₀.2) 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ (1 / 2 : ℝ) * h) (1 / 2 : ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
      simpa [z₁] using (h1.smul_const (f w₀.2)).const_add w₀.1
    have hfz₁ : HasDerivAt (fun h : ℝ ↦ f (z₁ h))
        (fderiv ℝ f w₀.1 ((1 / 2 : ℝ) • f w₀.2)) 0 := by
      have hz₁0 : z₁ 0 = w₀.1 := by simp [z₁]
      simpa [hz₁0, Function.comp_def] using
        ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdz₁
    have hdz₂ : HasDerivAt z₂ (f w₀.1) 0 := by
      have hsm := (hasDerivAt_id (0 : ℝ)).smul hfz₁
      have hz₁0 : z₁ 0 = w₀.1 := by simp [z₁]
      simpa [z₂, hz₁0] using hsm.const_add w₀.2
    have hfz₂ : HasDerivAt (fun h : ℝ ↦ f (z₂ h)) (fderiv ℝ f w₀.2 (f w₀.1)) 0 := by
      have hz₂0 : z₂ 0 = w₀.2 := by simp [z₂]
      simpa [hz₂0, Function.comp_def] using
        ((hf.differentiable (by simp)).differentiableAt).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdz₂
    have hhalf : HasDerivAt (fun h : ℝ ↦ (1 / 2 : ℝ) * h) (1 / 2 : ℝ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 / 2 : ℝ)
    have hsm2 : HasDerivAt (fun h : ℝ ↦ ((1 / 2 : ℝ) * h) • f (z₂ h))
        ((1 / 2 : ℝ) • f w₀.2) 0 := by
      have hz₂0 : z₂ 0 = w₀.2 := by simp [z₂]
      convert hhalf.smul hfz₂ using 1
      simp [hz₂0]
    have htot : HasDerivAt Φ₀ ((1 / 2 : ℝ) • f w₀.2 + (1 / 2 : ℝ) • f w₀.2, f w₀.1) 0 :=
      (hdz₁.add hsm2).prodMk hdz₂
    rw [htot.deriv]
    ext <;> simp [duplicatedVectorField]
    module
  let g : ℝ → Z × Z := fun h ↦ Φ₀ h - wGlob h
  have hg_cd : ContDiff ℝ ∞ g := hΦ₀_cd.sub hwGlob_cd
  have hbig : Asymptotics.IsBigO (𝓝 (0 : ℝ)) g (fun h ↦ h ^ (1 + 1)) := by
    refine SymmetricComposition.isBigO_of_iteratedDeriv_eq_zero hg_cd (m := 1) fun k hk ↦ ?_
    interval_cases k
    · simp [g, Φ₀, hwGlob0]
    · rw [iteratedDeriv_one]
      have hd : HasDerivAt g (deriv Φ₀ 0 - deriv wGlob 0) 0 :=
        ((hΦ₀_cd.differentiable (by simp)).differentiableAt.hasDerivAt).sub
          ((hwGlob_cd.differentiable (by simp)).differentiableAt.hasDerivAt)
      rw [hd.deriv, hΦ1, hwGlob1, sub_self]
  exact hbig.congr' (hwGlob_eq.mono fun h hh ↦ by simp [g, Φ₀, hh]) Filter.EventuallyEq.rfl

end DuplicatedOrder

/-! ### Doubled Symplectic Form and Preservation Under Extended Flows -/

section DoubledSymplectic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Doubled bilinear form `\hat{\Omega}((u₁, v₁), (u₂, v₂)) = \Omega(u₁, v₂) + \Omega(v₁, u₂)` on
`E × E` corresponding to `dz \wedge J d\hat{z}` (`extendedrk.tex` line 120). -/
noncomputable def doubledSymplecticForm (Ω : E →L[ℝ] E →L[ℝ] ℝ) :
    (E × E) →L[ℝ] (E × E) →L[ℝ] ℝ :=
  ((Ω.comp (ContinuousLinearMap.fst ℝ E E)).flip.comp (ContinuousLinearMap.snd ℝ E E)).flip +
    ((Ω.comp (ContinuousLinearMap.snd ℝ E E)).flip.comp (ContinuousLinearMap.fst ℝ E E)).flip

/-- Evaluation formula for `doubledSymplecticForm`. -/
@[simp, grind =] lemma doubledSymplecticForm_apply (Ω : E →L[ℝ] E →L[ℝ] ℝ) (w₁ w₂ : E × E) :
    doubledSymplecticForm Ω w₁ w₂ = Ω w₁.1 w₂.2 + Ω w₁.2 w₂.1 := by
  simp [doubledSymplecticForm]

/-- On diagonal tangent vectors `(ξ, ξ)` and `(η, η)`, `doubledSymplecticForm Ω` equals
`2 * Ω ξ η`. -/
theorem doubledSymplecticForm_diag_diag (Ω : E →L[ℝ] E →L[ℝ] ℝ) (ξ η : E) :
    doubledSymplecticForm Ω (ξ, ξ) (η, η) = 2 * Ω ξ η := by
  simp [two_mul]

/-- Diagonal vectors `(ξ, ξ)` and anti-diagonal vectors `(η, -η)` are orthogonal under
`doubledSymplecticForm Ω`. -/
theorem doubledSymplecticForm_diag_anti (Ω : E →L[ℝ] E →L[ℝ] ℝ) (ξ η : E) :
    doubledSymplecticForm Ω (ξ, ξ) (η, -η) = 0 := by
  simp only [doubledSymplecticForm_apply, map_neg]
  linarith

/-- Anti-diagonal vectors `(ξ, -ξ)` and diagonal vectors `(η, η)` are orthogonal under
`doubledSymplecticForm Ω`. -/
theorem doubledSymplecticForm_anti_diag (Ω : E →L[ℝ] E →L[ℝ] ℝ) (ξ η : E) :
    doubledSymplecticForm Ω (ξ, -ξ) (η, η) = 0 := by
  simp only [doubledSymplecticForm_apply, map_neg, neg_apply]
  linarith

/-- If `f : E → E` is infinitesimally `Ω`-symplectic on an open set `U`, then
`duplicatedVectorField f` is infinitesimally `doubledSymplecticForm Ω`-symplectic on `U ×ˢ U`
(`extendedrk.tex` line 120). -/
theorem infinitesimally_symplectic_duplicatedVectorField {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    {w : E × E} (hw : w ∈ U ×ˢ U) (ξ η : E × E) :
    doubledSymplecticForm Ω (fderiv ℝ (duplicatedVectorField f) w ξ) η +
      doubledSymplecticForm Ω ξ (fderiv ℝ (duplicatedVectorField f) w η) = 0 := by
  have hdf : HasFDerivAt (duplicatedVectorField f)
      (ContinuousLinearMap.prod
        ((fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ E E))
        ((fderiv ℝ f w.1).comp (ContinuousLinearMap.fst ℝ E E))) w := by
    have h1 : HasFDerivAt (fun p : E × E ↦ f p.2)
        ((fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ E E)) w :=
      (hf.differentiableAt (hU.mem_nhds hw.2)).hasFDerivAt.comp w hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : E × E ↦ f p.1)
        ((fderiv ℝ f w.1).comp (ContinuousLinearMap.fst ℝ E E)) w :=
      (hf.differentiableAt (hU.mem_nhds hw.1)).hasFDerivAt.comp w hasFDerivAt_fst
    exact h1.prodMk h2
  rw [hdf.fderiv]
  simp only [doubledSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst']
  have h1 := hsymp w.2 hw.2 ξ.2 η.2
  have h2 := hsymp w.1 hw.1 ξ.1 η.1
  linarith

/-- The shear flow `duplicatedFlowA f t` preserves `doubledSymplecticForm Ω` whenever `f` is
infinitesimally `Ω`-symplectic at `w.2`. -/
theorem doubledSymplecticForm_fderiv_duplicatedFlowA {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    (t : ℝ) {w : E × E} (hw2 : w.2 ∈ U) (ξ η : E × E) :
    doubledSymplecticForm Ω (fderiv ℝ (duplicatedFlowA f t) w ξ)
      (fderiv ℝ (duplicatedFlowA f t) w η) = doubledSymplecticForm Ω ξ η := by
  have hdf : HasFDerivAt (duplicatedFlowA f t)
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ E E +
          t • ((fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ E E)))
        (ContinuousLinearMap.snd ℝ E E)) w := by
    have h1 : HasFDerivAt (fun p : E × E ↦ p.1 + t • f p.2)
        (ContinuousLinearMap.fst ℝ E E +
          t • ((fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ E E))) w :=
      hasFDerivAt_fst.add
        (((hf.differentiableAt (hU.mem_nhds hw2)).hasFDerivAt.comp w hasFDerivAt_snd).const_smul t)
    convert h1.prodMk hasFDerivAt_snd using 1
    ext ⟨a, b⟩ <;> simp [duplicatedFlowA_apply]
  rw [hdf.fderiv]
  simp only [doubledSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    add_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_add, map_smul,
    smul_eq_mul]
  have h0 := hsymp w.2 hw2 ξ.2 η.2
  linear_combination t * h0

/-- The shear flow `duplicatedFlowB f t` preserves `doubledSymplecticForm Ω` whenever `f` is
infinitesimally `Ω`-symplectic at `w.1`. -/
theorem doubledSymplecticForm_fderiv_duplicatedFlowB {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    (t : ℝ) {w : E × E} (hw1 : w.1 ∈ U) (ξ η : E × E) :
    doubledSymplecticForm Ω (fderiv ℝ (duplicatedFlowB f t) w ξ)
      (fderiv ℝ (duplicatedFlowB f t) w η) = doubledSymplecticForm Ω ξ η := by
  have hdf : HasFDerivAt (duplicatedFlowB f t)
      (ContinuousLinearMap.prod
        (ContinuousLinearMap.fst ℝ E E)
        (ContinuousLinearMap.snd ℝ E E +
          t • ((fderiv ℝ f w.1).comp (ContinuousLinearMap.fst ℝ E E)))) w := by
    have h2 : HasFDerivAt (fun p : E × E ↦ p.2 + t • f p.1)
        (ContinuousLinearMap.snd ℝ E E +
          t • ((fderiv ℝ f w.1).comp (ContinuousLinearMap.fst ℝ E E))) w :=
      hasFDerivAt_snd.add
        (((hf.differentiableAt (hU.mem_nhds hw1)).hasFDerivAt.comp w hasFDerivAt_fst).const_smul t)
    convert hasFDerivAt_fst.prodMk h2 using 1
    ext ⟨a, b⟩ <;> simp [duplicatedFlowB_apply]
  rw [hdf.fderiv]
  simp only [doubledSymplecticForm_apply, ContinuousLinearMap.prod_apply,
    add_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', map_add, map_smul,
    smul_eq_mul]
  have h0 := hsymp w.1 hw1 ξ.1 η.1
  linear_combination t * h0

/-- The symmetric leapfrog integrator `duplicatedLeapfrog f h` preserves `doubledSymplecticForm Ω`
whenever `f` is infinitesimally `Ω`-symplectic on `U` and the intermediate stage states lie in `U`
(`extendedrk.tex` line 83). -/
theorem doubledSymplecticForm_fderiv_duplicatedLeapfrog {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : DifferentiableOn ℝ f U)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    (h : ℝ) {w : E × E} (hw2 : w.2 ∈ U)
    (hw1' : (duplicatedFlowA f ((1 / 2 : ℝ) * h) w).1 ∈ U)
    (hw2' : (duplicatedFlowB f h (duplicatedFlowA f ((1 / 2 : ℝ) * h) w)).2 ∈ U)
    (ξ η : E × E) :
    doubledSymplecticForm Ω (fderiv ℝ (duplicatedLeapfrog f h) w ξ)
      (fderiv ℝ (duplicatedLeapfrog f h) w η) = doubledSymplecticForm Ω ξ η := by
  let w₁ := duplicatedFlowA f ((1 / 2 : ℝ) * h) w
  let w₂ := duplicatedFlowB f h w₁
  have hd1 : DifferentiableAt ℝ (duplicatedFlowA f ((1 / 2 : ℝ) * h)) w := by
    convert (differentiableAt_fst.add
      (((hf.differentiableAt (hU.mem_nhds hw2)).comp w differentiableAt_snd).const_smul
        ((1 / 2 : ℝ) * h))).prodMk differentiableAt_snd using 1
    ext ⟨a, b⟩ <;> simp [duplicatedFlowA_apply]
  have hd2 : DifferentiableAt ℝ (duplicatedFlowB f h) w₁ := by
    convert differentiableAt_fst.prodMk (differentiableAt_snd.add
      (((hf.differentiableAt (hU.mem_nhds hw1')).comp w₁
        differentiableAt_fst).const_smul h)) using 1
    ext ⟨a, b⟩ <;> simp [duplicatedFlowB_apply]
  have hd3 : DifferentiableAt ℝ (duplicatedFlowA f ((1 / 2 : ℝ) * h)) w₂ := by
    convert (differentiableAt_fst.add
      (((hf.differentiableAt (hU.mem_nhds hw2')).comp w₂ differentiableAt_snd).const_smul
        ((1 / 2 : ℝ) * h))).prodMk differentiableAt_snd using 1
    ext ⟨a, b⟩ <;> simp [duplicatedFlowA_apply]
  have hcomp12 : HasFDerivAt
      (fun x ↦ duplicatedFlowB f h (duplicatedFlowA f ((1 / 2 : ℝ) * h) x))
      ((fderiv ℝ (duplicatedFlowB f h) w₁).comp
        (fderiv ℝ (duplicatedFlowA f ((1 / 2 : ℝ) * h)) w)) w :=
    hd2.hasFDerivAt.comp w hd1.hasFDerivAt
  have hcomp123 : HasFDerivAt (duplicatedLeapfrog f h)
      ((fderiv ℝ (duplicatedFlowA f ((1 / 2 : ℝ) * h)) w₂).comp
        ((fderiv ℝ (duplicatedFlowB f h) w₁).comp
          (fderiv ℝ (duplicatedFlowA f ((1 / 2 : ℝ) * h)) w))) w :=
    hd3.hasFDerivAt.comp w hcomp12
  rw [hcomp123.fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  rw [doubledSymplecticForm_fderiv_duplicatedFlowA hU hf hsymp ((1 / 2 : ℝ) * h) hw2',
    doubledSymplecticForm_fderiv_duplicatedFlowB hU hf hsymp h hw1',
    doubledSymplecticForm_fderiv_duplicatedFlowA hU hf hsymp ((1 / 2 : ℝ) * h) hw2]

/-- Any multi-stage composition `SymmetricComposition.composeStep (duplicatedLeapfrog f) γ h`
preserves `doubledSymplecticForm Ω` on a neighborhood of any point `(z₀, z₀)` with `z₀ ∈ U`
for sufficiently small `h` near `0`. -/
theorem eventually_doubledSymplecticForm_fderiv_composeStep {Ω : E →L[ℝ] E →L[ℝ] ℝ}
    {U : Set E} (hU : IsOpen U) {f : E → E} (hf : ContDiff ℝ ∞ f)
    (hsymp : ∀ y ∈ U, ∀ ξ η : E, Ω (fderiv ℝ f y ξ) η + Ω ξ (fderiv ℝ f y η) = 0)
    (γ : List ℝ) {z₀ : E} (hz₀ : z₀ ∈ U) :
    ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∀ ξ η : E × E,
      doubledSymplecticForm Ω
        (fderiv ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) γ h) (z₀, z₀) ξ)
        (fderiv ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) γ h) (z₀, z₀) η) =
        doubledSymplecticForm Ω ξ η := by
  have hΦ_cd := contDiff_duplicatedLeapfrog hf
  have hf_diff : DifferentiableOn ℝ f U := (hf.differentiable (by simp)).differentiableOn
  suffices hgen : ∀ (l : List ℝ) (w : ℝ → E × E),
      ContinuousAt w 0 → (w 0).1 ∈ U → (w 0).2 ∈ U →
      ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), ∀ ξ η : E × E,
        doubledSymplecticForm Ω
          (fderiv ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) l h) (w h) ξ)
          (fderiv ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) l h) (w h) η) =
          doubledSymplecticForm Ω ξ η from
    hgen γ (fun _ ↦ (z₀, z₀)) continuousAt_const hz₀ hz₀
  intro l
  induction l with
  | nil =>
    intro w _ _ _
    refine Filter.Eventually.of_forall fun h ξ η ↦ ?_
    have hid : SymmetricComposition.composeStep (duplicatedLeapfrog f) [] h = id := by
      funext y; exact SymmetricComposition.composeStep_nil _ _ _
    rw [hid, fderiv_id]
    simp
  | cons c l ih =>
    intro w hw_cont hw₁ hw₂
    let wNext : ℝ → E × E := fun h ↦ duplicatedLeapfrog f (c * h) (w h)
    have hwNext_cont : ContinuousAt wNext 0 :=
      (hΦ_cd.continuous.continuousAt).comp ((continuousAt_const.mul continuousAt_id).prodMk hw_cont)
    have hwNext0 : wNext 0 = w 0 := by simp [wNext]
    have hwA_U : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
        (duplicatedFlowA f ((1 / 2 : ℝ) * (c * h)) (w h)).1 ∈ U := by
      have hc : ContinuousAt (fun h : ℝ ↦
          (w h).1 + ((1 / 2 : ℝ) * (c * h)) • f (w h).2) 0 :=
        (continuous_fst.continuousAt.comp hw_cont).add
          (((continuousAt_const.mul (continuousAt_const.mul continuousAt_id))).smul
            (hf.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hw_cont)))
      have hev := hc.tendsto.eventually (hU.mem_nhds (by simpa using hw₁))
      filter_upwards [hev] with h hh
      rcases hwh : w h with ⟨z, zHat⟩
      simpa [duplicatedFlowA_apply, hwh] using hh
    have hwB_U : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ),
        (duplicatedFlowB f (c * h) (duplicatedFlowA f ((1 / 2 : ℝ) * (c * h)) (w h))).2 ∈ U := by
      have hc : ContinuousAt (fun h : ℝ ↦
          (w h).2 + (c * h) • f ((w h).1 + ((1 / 2 : ℝ) * (c * h)) • f (w h).2)) 0 :=
        (continuous_snd.continuousAt.comp hw_cont).add
          ((continuousAt_const.mul continuousAt_id).smul
            (hf.continuous.continuousAt.comp ((continuous_fst.continuousAt.comp hw_cont).add
              (((continuousAt_const.mul (continuousAt_const.mul continuousAt_id))).smul
                (hf.continuous.continuousAt.comp (continuous_snd.continuousAt.comp hw_cont))))))
      have hev := hc.tendsto.eventually (hU.mem_nhds (by simpa using hw₂))
      filter_upwards [hev] with h hh
      rcases hwh : w h with ⟨z, zHat⟩
      simpa [duplicatedFlowB_apply, duplicatedFlowA_apply, hwh] using hh
    have hw_U2 : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), (w h).2 ∈ U :=
      (continuous_snd.continuousAt.comp hw_cont).tendsto.eventually (hU.mem_nhds hw₂)
    have h_ih := ih wNext hwNext_cont (by simpa [hwNext0] using hw₁) (by simpa [hwNext0] using hw₂)
    have hΦ_diff : ∀ (h : ℝ) (x : E × E), DifferentiableAt ℝ (duplicatedLeapfrog f (c * h)) x :=
      fun h x ↦ ((hΦ_cd.differentiable (by simp)).differentiableAt).comp x
        ((differentiableAt_const (c * h)).prodMk differentiableAt_id)
    have hl_diff : ∀ (l' : List ℝ) (h : ℝ) (x : E × E),
        DifferentiableAt ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) l' h) x := by
      intro l'
      induction l' with
      | nil =>
        intro h x
        have hid : SymmetricComposition.composeStep (duplicatedLeapfrog f) [] h = id := by
          funext y; exact SymmetricComposition.composeStep_nil _ _ _
        rw [hid]
        exact differentiableAt_id
      | cons a l' ihl' =>
        intro h x
        have hstep : DifferentiableAt ℝ (duplicatedLeapfrog f (a * h)) x :=
          ((hΦ_cd.differentiable (by simp)).differentiableAt).comp x
            ((differentiableAt_const (a * h)).prodMk differentiableAt_id)
        have hrec := ihl' h (duplicatedLeapfrog f (a * h) x)
        have hcomp_eq : SymmetricComposition.composeStep (duplicatedLeapfrog f) (a :: l') h =
            SymmetricComposition.composeStep (duplicatedLeapfrog f) l' h ∘
              duplicatedLeapfrog f (a * h) := by
          funext y; exact SymmetricComposition.composeStep_cons _ _ _ _ _
        rw [hcomp_eq]
        exact hrec.comp x hstep
    filter_upwards [hw_U2, hwA_U, hwB_U, h_ih] with h h2 hA hB h_rec ξ η
    have hcomp : HasFDerivAt
        (SymmetricComposition.composeStep (duplicatedLeapfrog f) (c :: l) h)
        ((fderiv ℝ (SymmetricComposition.composeStep (duplicatedLeapfrog f) l h) (wNext h)).comp
          (fderiv ℝ (duplicatedLeapfrog f (c * h)) (w h))) (w h) := by
      have hcomp_eq : SymmetricComposition.composeStep (duplicatedLeapfrog f) (c :: l) h =
          SymmetricComposition.composeStep (duplicatedLeapfrog f) l h ∘
            duplicatedLeapfrog f (c * h) := by
        funext y; exact SymmetricComposition.composeStep_cons _ _ _ _ _
      rw [hcomp_eq]
      exact (hl_diff l h (wNext h)).hasFDerivAt.comp (w h) (hΦ_diff h (w h)).hasFDerivAt
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    rw [h_rec]
    exact doubledSymplecticForm_fderiv_duplicatedLeapfrog hU hf_diff hsymp (c * h) h2 hA hB ξ η

end DoubledSymplectic

end Papers.arxiv_2308_06516
