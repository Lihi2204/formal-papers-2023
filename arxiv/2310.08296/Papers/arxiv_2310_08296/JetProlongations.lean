module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Johannes G. Borgqvist, Fredrik Ohlsson,
Xingjian Zhou, Ruth E. Baker, "Construction of integrable generalised travelling wave models and
analytical solutions using Lie symmetries", arXiv:2310.08296 (v1),
https://arxiv.org/abs/2310.08296. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2310_08296.PlanarLieAlgebra

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# First and Second Jet Prolongations on `Manifold.PointVectorField 1`

This module formalizes first- and second-order jet prolongations `prolongedEta1`,
`prolongedEta2`, `prolongation1`, and `prolongation2` directly via the canonical `PaperLib`
prolongation API `Manifold.PointVectorField.{prolong1Coeff, prolong2Coeff, prolong1Action,
prolong2Action}`, together with coordinate-sum expansions, equivalence with
`Manifold.IsSecondOrderOdeSymmetryOn`, the linearised symmetry condition
`SatisfiesLinearisedSymmetry`, and closed-form prolonged infinitesimals of $X_z = \partial_z$
and $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$ from Sections 2 and 2.1 (lines 116–165)
and Supplementary Material Section 1 (lines 480–484) of Borgqvist, Ohlsson, Zhou, and Baker
(`arXiv:2310.08296v1`).

## Main declarations

* `Papers.«arxiv-2310.08296».prolongedEta1`, `Papers.«arxiv-2310.08296».prolongedEta2`:
  first and second prolonged infinitesimals $\eta^{(1)}(z, u, u_z)$ and
  $\eta^{(2)}(z, u, u_z, u_{zz})$ defined directly from `Manifold.PointVectorField.prolong1Coeff`
  and `prolong2Coeff`.
* `Papers.«arxiv-2310.08296».prolongation1`, `Papers.«arxiv-2310.08296».prolongation2`:
  first and second prolongation operators $X^{(1)}$ and $X^{(2)}$ defined directly from
  `Manifold.PointVectorField.prolong1Action` and `prolong2Action`.
* `Papers.«arxiv-2310.08296».prolongedEta1_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongedEta2_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongation1_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongation2_eq_coord_sum`: partial-derivative coordinate
  expansions matching Eqs. `eq:prolonged`, `eq:eta_1`, `eq:eta_2`.
* `Papers.«arxiv-2310.08296».isSecondOrderOdeSymmetryOn_iff_satisfiesLinearisedSymmetry`,
  `Papers.«arxiv-2310.08296».IsDifferentialInvariant2`,
  `Papers.«arxiv-2310.08296».SatisfiesLinearisedSymmetry`,
  `Papers.«arxiv-2310.08296».prolongation2_sub_comp_eq_zero`,
  `Papers.«arxiv-2310.08296».satisfiesLinearisedSymmetry_sub_comp`: bridge to
  `Manifold.IsSecondOrderOdeSymmetryOn` and invariance of ODEs built from differential invariants.
* `Papers.«arxiv-2310.08296».generalisedEta1`, `Papers.«arxiv-2310.08296».generalisedEta2`,
  `Papers.«arxiv-2310.08296».prolongedEta1_generalisedGenerator`,
  `Papers.«arxiv-2310.08296».prolongedEta2_generalisedGenerator`: closed forms for $X_G^{(1)}$
  and $X_G^{(2)}$ matching Eqs. `eq:eta_1_general` and `eq:eta_2_general`.

## Source correspondence

* Section 2, Eqs. `eq:lin_sym_general`, `eq:prolonged`, `eq:eta_1`, `eq:eta_2`:
  `Papers.«arxiv-2310.08296».prolongedEta1`, `Papers.«arxiv-2310.08296».prolongedEta2`,
  `Papers.«arxiv-2310.08296».prolongation1`, `Papers.«arxiv-2310.08296».prolongation2`,
  `Papers.«arxiv-2310.08296».prolongedEta1_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongedEta2_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongation1_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».prolongation2_eq_coord_sum`,
  `Papers.«arxiv-2310.08296».SatisfiesLinearisedSymmetry`,
  `Papers.«arxiv-2310.08296».isSecondOrderOdeSymmetryOn_iff_satisfiesLinearisedSymmetry`.
* Section 2.1, Eq. `eq:differential_invariant`:
  `Papers.«arxiv-2310.08296».IsDifferentialInvariant2`,
  `Papers.«arxiv-2310.08296».prolongation2_sub_comp_eq_zero`,
  `Papers.«arxiv-2310.08296».satisfiesLinearisedSymmetry_sub_comp`.
* Supplementary Material Section 1, Eqs. `eq:eta_1_general`, `eq:eta_2_general`:
  `Papers.«arxiv-2310.08296».generalisedEta1`, `Papers.«arxiv-2310.08296».generalisedEta2`,
  `Papers.«arxiv-2310.08296».prolongedEta1_generalisedGenerator`,
  `Papers.«arxiv-2310.08296».prolongedEta2_generalisedGenerator`.
-/

public section

namespace Papers.arxiv_2310_08296

/-! ### First and Second Prolonged Infinitesimals and Prolongation Operators -/

private noncomputable def proj0CLM' : ℝ × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin 1 → ℝ)).prod
    ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin 1 → ℝ)))

private noncomputable def proj1CLM : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))).prod
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))).prod
      ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ))))))

private noncomputable def proj2CLM :
    ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).prod
    (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ
            ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))).prod
      (((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
            ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
              (ContinuousLinearMap.snd ℝ ℝ
                ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))))).prod
        ((ContinuousLinearMap.proj (R := ℝ) (0 : Fin 1)).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
            ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
              (ContinuousLinearMap.snd ℝ ℝ
                ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))))))

private noncomputable def lift1 (I : ℝ → ℝ → ℝ → ℝ) : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  fun q ↦ I q.1 (q.2.1 0) (q.2.2 0)

private noncomputable def lift2 (I : ℝ → ℝ → ℝ → ℝ → ℝ) :
    ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) → ℝ :=
  fun q ↦ I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)

/-- The first prolonged infinitesimal $\eta^{(1)}(z, u, u_z)$ of a planar point vector field
$X \in \mathrm{Manifold.PointVectorField}\ 1$, defined directly via
`Manifold.PointVectorField.prolong1Coeff`. -/
noncomputable def prolongedEta1 (X : Manifold.PointVectorField 1) (z u uz : ℝ) : ℝ :=
  X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) 0

theorem prolongedEta1_def (X : Manifold.PointVectorField 1) (z u uz : ℝ) :
    prolongedEta1 X z u uz = X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) 0 := by rfl

@[simp, grind =]
theorem prolongedEta1_zero (z u uz : ℝ) : prolongedEta1 0 z u uz = 0 := by
  simp [prolongedEta1_def]

@[simp, grind =]
theorem prolongedEta1_smul (c : ℝ) (X : Manifold.PointVectorField 1) (z u uz : ℝ) :
    prolongedEta1 (c • X) z u uz = c * prolongedEta1 X z u uz := by
  simp [prolongedEta1_def]

/-- The second prolonged infinitesimal $\eta^{(2)}(z, u, u_z, u_{zz})$ of a planar point vector
field $X \in \mathrm{Manifold.PointVectorField}\ 1$, defined directly via
`Manifold.PointVectorField.prolong2Coeff`. -/
noncomputable def prolongedEta2 (X : Manifold.PointVectorField 1) (z u uz uzz : ℝ) : ℝ :=
  X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz) 0

theorem prolongedEta2_def (X : Manifold.PointVectorField 1) (z u uz uzz : ℝ) :
    prolongedEta2 X z u uz uzz =
      X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz) 0 := by rfl

@[simp, grind =]
theorem prolongedEta2_zero (z u uz uzz : ℝ) : prolongedEta2 0 z u uz uzz = 0 := by
  simp [prolongedEta2_def]

@[simp, grind =]
theorem prolongedEta2_smul (c : ℝ) (X : Manifold.PointVectorField 1) (z u uz uzz : ℝ) :
    prolongedEta2 (c • X) z u uz uzz = c * prolongedEta2 X z u uz uzz := by
  simp [prolongedEta2_def]

/-- First prolongation operator $X^{(1)}(I)$ on 1-jet functions
$I : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, defined directly via
`Manifold.PointVectorField.prolong1Action`. -/
noncomputable def prolongation1 (X : Manifold.PointVectorField 1) (I : ℝ → ℝ → ℝ → ℝ)
    (z u uz : ℝ) : ℝ :=
  X.prolong1Action (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ I q.1 (q.2.1 0) (q.2.2 0))
    z (fun _ ↦ u) (fun _ ↦ uz)

theorem prolongation1_def (X : Manifold.PointVectorField 1) (I : ℝ → ℝ → ℝ → ℝ) (z u uz : ℝ) :
    prolongation1 X I z u uz =
      X.prolong1Action (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ I q.1 (q.2.1 0) (q.2.2 0))
        z (fun _ ↦ u) (fun _ ↦ uz) := by rfl

@[simp, grind =]
theorem prolongation1_zero (I : ℝ → ℝ → ℝ → ℝ) (z u uz : ℝ) :
    prolongation1 0 I z u uz = 0 := by
  simp [prolongation1_def]

@[simp]
theorem prolongation1_const (X : Manifold.PointVectorField 1) (c z u uz : ℝ) :
    prolongation1 X (fun _ _ _ ↦ c) z u uz = 0 := by
  simp [prolongation1_def]

@[simp, grind =]
theorem prolongation1_smul_left (c : ℝ) (X : Manifold.PointVectorField 1)
    (I : ℝ → ℝ → ℝ → ℝ) (z u uz : ℝ) :
    prolongation1 (c • X) I z u uz = c * prolongation1 X I z u uz := by
  simp [prolongation1_def]

/-- Second prolongation operator $X^{(2)}(I)$ on 2-jet functions
$I : \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R} \to \mathbb{R}$, defined directly
via `Manifold.PointVectorField.prolong2Action`. -/
noncomputable def prolongation2 (X : Manifold.PointVectorField 1)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ) : ℝ :=
  X.prolong2Action
    (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0))
    z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz)

theorem prolongation2_def (X : Manifold.PointVectorField 1) (I : ℝ → ℝ → ℝ → ℝ → ℝ)
    (z u uz uzz : ℝ) :
    prolongation2 X I z u uz uzz =
      X.prolong2Action
        (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0))
        z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz) := by rfl

@[simp, grind =]
theorem prolongation2_zero (I : ℝ → ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ) :
    prolongation2 0 I z u uz uzz = 0 := by
  have hc1 : (0 : Manifold.PointVectorField 1).prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) = 0 :=
    funext fun _ ↦ Manifold.PointVectorField.prolong1Coeff_zero ..
  have hc2 : (0 : Manifold.PointVectorField 1).prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz)
      (fun _ ↦ uzz) = 0 :=
    funext fun _ ↦ Manifold.PointVectorField.prolong2Coeff_zero ..
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def,
    Manifold.PointVectorField.zero_xi, Manifold.PointVectorField.zero_eta, hc1, hc2]
  exact map_zero _

@[simp]
theorem prolongation2_const (X : Manifold.PointVectorField 1) (c z u uz uzz : ℝ) :
    prolongation2 X (fun _ _ _ _ ↦ c) z u uz uzz = 0 := by
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def]
  simp

@[simp, grind =]
theorem prolongation2_smul_left (c : ℝ) (X : Manifold.PointVectorField 1)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ) :
    prolongation2 (c • X) I z u uz uzz = c * prolongation2 X I z u uz uzz := by
  have hc1 : (c • X).prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) =
      c • X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz) :=
    funext fun ν ↦ Manifold.PointVectorField.prolong1Coeff_smul c X z _ _ ν
  have hc2 : (c • X).prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz) =
      c • X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz) :=
    funext fun ν ↦ Manifold.PointVectorField.prolong2Coeff_smul c X z _ _ _ ν
  rw [prolongation2_def, prolongation2_def, Manifold.PointVectorField.prolong2Action_def,
    Manifold.PointVectorField.prolong2Action_def, Manifold.PointVectorField.smul_xi,
    Manifold.PointVectorField.smul_eta, hc1, hc2]
  exact (map_smul _ c (X.xi z _, X.eta z _, X.prolong1Coeff z _ _,
    X.prolong2Coeff z _ _ _)).trans rfl

theorem prolongation2_smul_right (X : Manifold.PointVectorField 1) (c : ℝ)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ) :
    prolongation2 X (fun z' u' uz' uzz' ↦ c * I z' u' uz' uzz') z u uz uzz =
      c * prolongation2 X I z u uz uzz := by
  let g := fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
    I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)
  let p := (z, (fun _ : Fin 1 ↦ u), (fun _ : Fin 1 ↦ uz), (fun _ : Fin 1 ↦ uzz))
  let v := (X.xi z (fun _ ↦ u), X.eta z (fun _ ↦ u),
    X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz),
    X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz))
  rw [prolongation2_def, prolongation2_def, Manifold.PointVectorField.prolong2Action_def,
    Manifold.PointVectorField.prolong2Action_def]
  change fderiv ℝ (fun q ↦ c * g q) p v = c * fderiv ℝ g p v
  by_cases hc : c = 0
  · subst hc; simp
  · by_cases hg : DifferentiableAt ℝ g p
    · rw [(hg.hasFDerivAt.const_mul c).fderiv]
      simp [smul_apply, smul_eq_mul]
    · have hcg : ¬ DifferentiableAt ℝ (fun q ↦ c * g q) p := by
        intro h
        have heq : g = fun q ↦ c⁻¹ * (c * g q) := by
          ext q; field_simp
        exact hg (by rw [heq]; exact h.const_mul c⁻¹)
      rw [fderiv_zero_of_not_differentiableAt hcg, fderiv_zero_of_not_differentiableAt hg]
      simp

/-! ### Coordinate Expansions of Prolonged Infinitesimals and Actions -/

/-- Partial-derivative formula $\eta^{(1)} = \eta_z + (\eta_u - \xi_z)u_z - \xi_u u_z^2$
(Eq. `eq:eta_1`) for differentiable coefficients $\xi, \eta$. -/
theorem prolongedEta1_eq_coord_sum (X : Manifold.PointVectorField 1) {z u uz : ℝ}
    (hxi : DifferentiableAt ℝ (Function.uncurry (planarXi X)) (z, u))
    (heta : DifferentiableAt ℝ (Function.uncurry (planarEta X)) (z, u)) :
    prolongedEta1 X z u uz =
      deriv (fun z' ↦ planarEta X z' u) z +
        (deriv (fun u' ↦ planarEta X z u') u - deriv (fun z' ↦ planarXi X z' u) z) * uz -
        deriv (fun u' ↦ planarXi X z u') u * uz ^ 2 := by
  have hxi_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) =
      fun p ↦ Function.uncurry (planarXi X) (proj0CLM' p) := by
    ext p; exact xi_eq_planarXi X p.1 p.2
  have heta_eq : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) =
      fun p ↦ Function.uncurry (planarEta X) (proj0CLM' p) := by
    ext p; exact eta_eq_planarEta X p.1 p.2 0
  have hxi' : DifferentiableAt ℝ (fun p ↦ X.xi p.1 p.2) (z, fun _ ↦ u) := by
    rw [hxi_eq]; exact hxi.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.differentiableAt
  have heta' : DifferentiableAt ℝ (fun p ↦ X.eta p.1 p.2 0) (z, fun _ ↦ u) := by
    rw [heta_eq]; exact heta.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.differentiableAt
  rw [prolongedEta1_def, X.prolong1Coeff_eq_coord_sum 0 hxi' heta', Fin.sum_univ_one,
    Fin.sum_univ_one, Manifold.paramPartial_def, Manifold.statePartial_def,
    Manifold.paramPartial_def, Manifold.statePartial_def]
  have hzu1 : (fun τ : ℝ ↦ X.eta z ((fun _ ↦ u) + τ • Pi.single 0 1) 0) =
      fun τ ↦ planarEta X z (τ + u) := by
    ext τ
    rw [eta_eq_planarEta]
    simp [add_comm]
  have hzu2 : (fun τ : ℝ ↦ X.xi z ((fun _ ↦ u) + τ • Pi.single 0 1)) =
      fun τ ↦ planarXi X z (τ + u) := by
    ext τ
    rw [xi_eq_planarXi]
    simp [add_comm]
  have hzz1 : (fun s' ↦ X.eta s' (fun _ ↦ u) 0) = fun z' ↦ planarEta X z' u := by
    ext z'; exact eta_eq_planarEta X z' (fun _ ↦ u) 0
  have hzz2 : (fun s' ↦ X.xi s' (fun _ ↦ u)) = fun z' ↦ planarXi X z' u := by
    ext z'; exact xi_eq_planarXi X z' (fun _ ↦ u)
  rw [hzu1, hzu2, hzz1, hzz2, deriv_comp_add_const (fun u' ↦ planarEta X z u') u 0,
    deriv_comp_add_const (fun u' ↦ planarXi X z u') u 0, zero_add]
  ring

private lemma fderiv_lift_coord_sum {f : ℝ × ℝ → ℝ} {z u : ℝ}
    (hf : DifferentiableAt ℝ f (z, u)) (δz δu : ℝ) :
    fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' p)) (z, fun _ ↦ u) (δz, fun _ ↦ δu) =
      deriv (fun z' ↦ f (z', u)) z * δz + deriv (fun u' ↦ f (z, u')) u * δu := by
  have hF : DifferentiableAt ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' p)) (z, fun _ ↦ u) :=
    hf.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.differentiableAt
  rw [Manifold.fderiv_eq_coord_sum (F := fun p ↦ f (proj0CLM' p)) hF, Fin.sum_univ_one,
    Manifold.paramPartial_def, Manifold.statePartial_def]
  simp only [proj0CLM', ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
  rw [deriv_comp_const_add (fun u' ↦ f (z, u')) u 0]
  simp only [add_zero]

private lemma fderiv_snd_lift_coord_sum {f : ℝ × ℝ → ℝ} {z u : ℝ}
    (hf : ContDiffAt ℝ 2 f (z, u)) (uz : ℝ) :
    fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' p)))
      (z, fun _ ↦ u) (1, fun _ ↦ uz) (1, fun _ ↦ uz) =
      deriv (deriv (fun z' ↦ f (z', u))) z +
        2 * deriv (fun z' ↦ deriv (fun u' ↦ f (z', u')) u) z * uz +
        deriv (deriv (fun u' ↦ f (z, u'))) u * uz ^ 2 := by
  have hF : ContDiffAt ℝ 2 (fun p : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' p)) (z, fun _ ↦ u) :=
    hf.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.contDiff.contDiffAt
  let D2 := fderiv ℝ (fderiv ℝ (fun p : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' p))) (z, fun _ ↦ u)
  have hsym : D2 (1, (0 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ)) =
      D2 (0, (1 : Fin 1 → ℝ)) (1, (0 : Fin 1 → ℝ)) :=
    hF.isSymmSndFDerivAt (by norm_num) (1, (0 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ))
  have hsplit : ((1 : ℝ), fun _ : Fin 1 ↦ uz) =
      ((1 : ℝ), (0 : Fin 1 → ℝ)) + uz • ((0 : ℝ), (1 : Fin 1 → ℝ)) := by
    ext i <;> simp
  have hD2_exp :
      D2 (1, fun _ ↦ uz) (1, fun _ ↦ uz) =
        D2 (1, (0 : Fin 1 → ℝ)) (1, (0 : Fin 1 → ℝ)) +
          2 * D2 (1, (0 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ)) * uz +
          D2 (0, (1 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ)) * uz ^ 2 := by
    rw [hsplit]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]
    ring
  have hF_ev : ∀ᶠ p : ℝ × (Fin 1 → ℝ) in nhds (z, fun _ ↦ u),
      ContDiffAt ℝ 2 (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q)) p :=
    hF.eventually (by norm_num)
  have hD1_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))) (z, fun _ ↦ u) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hD2_zz : D2 (1, (0 : Fin 1 → ℝ)) (1, (0 : Fin 1 → ℝ)) =
      deriv (deriv (fun z' ↦ f (z', u))) z := by
    have hz_line : HasDerivAt (fun z' : ℝ ↦ (z', fun _ : Fin 1 ↦ u))
        ((1 : ℝ), (0 : Fin 1 → ℝ)) z :=
      HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (fun _ : Fin 1 ↦ u))
    have h1 : HasDerivAt
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q)) (z', fun _ ↦ u))
        (D2 (1, (0 : Fin 1 → ℝ))) z := by
      simpa [Function.comp_def] using hD1_diff.hasFDerivAt.comp_hasDerivAt z hz_line
    have h2 : HasDerivAt
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z', fun _ ↦ u) (1, (0 : Fin 1 → ℝ)))
        (D2 (1, (0 : Fin 1 → ℝ)) (1, (0 : Fin 1 → ℝ))) z := by
      simpa using h1.clm_apply (hasDerivAt_const z ((1 : ℝ), (0 : Fin 1 → ℝ)))
    have hev : (fun z' : ℝ ↦ deriv (fun w' : ℝ ↦ f (w', u)) z') =ᶠ[nhds z]
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z', fun _ ↦ u) (1, (0 : Fin 1 → ℝ))) := by
      have htend : Filter.Tendsto (fun z' : ℝ ↦ (z', fun _ : Fin 1 ↦ u))
          (nhds z) (nhds (z, fun _ : Fin 1 ↦ u)) :=
        Continuous.tendsto (continuous_id.prodMk continuous_const) z
      filter_upwards [htend.eventually hF_ev] with z' hz'
      have hz_line' : HasDerivAt (fun w' : ℝ ↦ (w', fun _ : Fin 1 ↦ u))
          ((1 : ℝ), (0 : Fin 1 → ℝ)) z' :=
        HasFDerivAtFilter.prodMk (hasDerivAt_id z') (hasDerivAt_const z' (fun _ : Fin 1 ↦ u))
      have hd : HasDerivAt (fun w' : ℝ ↦ f (w', u))
          (fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
            (z', fun _ ↦ u) (1, (0 : Fin 1 → ℝ))) z' := by
        simpa [proj0CLM', Function.comp_def] using
          (hz'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt z' hz_line'
      exact hd.deriv
    rw [hev.deriv_eq, h2.deriv]
  have hD2_zu : D2 (1, (0 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ)) =
      deriv (fun z' ↦ deriv (fun u' ↦ f (z', u')) u) z := by
    have hz_line : HasDerivAt (fun z' : ℝ ↦ (z', fun _ : Fin 1 ↦ u))
        ((1 : ℝ), (0 : Fin 1 → ℝ)) z :=
      HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (fun _ : Fin 1 ↦ u))
    have h1 : HasDerivAt
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q)) (z', fun _ ↦ u))
        (D2 (1, (0 : Fin 1 → ℝ))) z := by
      simpa [Function.comp_def] using hD1_diff.hasFDerivAt.comp_hasDerivAt z hz_line
    have h2 : HasDerivAt
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z', fun _ ↦ u) (0, (1 : Fin 1 → ℝ)))
        (D2 (1, (0 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ))) z := by
      simpa using h1.clm_apply (hasDerivAt_const z ((0 : ℝ), (1 : Fin 1 → ℝ)))
    have hev : (fun z' : ℝ ↦ deriv (fun u' : ℝ ↦ f (z', u')) u) =ᶠ[nhds z]
        (fun z' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z', fun _ ↦ u) (0, (1 : Fin 1 → ℝ))) := by
      have htend : Filter.Tendsto (fun z' : ℝ ↦ (z', fun _ : Fin 1 ↦ u))
          (nhds z) (nhds (z, fun _ : Fin 1 ↦ u)) :=
        Continuous.tendsto (continuous_id.prodMk continuous_const) z
      filter_upwards [htend.eventually hF_ev] with z' hz'
      have hu_line : HasDerivAt (fun u' : ℝ ↦ (z', fun _ : Fin 1 ↦ u'))
          ((0 : ℝ), (1 : Fin 1 → ℝ)) u := by
        have hsmul : HasDerivAt (fun u' : ℝ ↦ u' • (1 : Fin 1 → ℝ)) (1 : Fin 1 → ℝ) u := by
          simpa using (hasDerivAt_id u).smul_const (1 : Fin 1 → ℝ)
        have hfn : (fun u' : ℝ ↦ (z', u' • (1 : Fin 1 → ℝ))) =
            (fun u' : ℝ ↦ (z', fun _ : Fin 1 ↦ u')) := by
          ext u' i <;> simp
        rw [← hfn]
        exact HasFDerivAtFilter.prodMk (hasDerivAt_const u z') hsmul
      have hd : HasDerivAt (fun u' : ℝ ↦ f (z', u'))
          (fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
            (z', fun _ ↦ u) (0, (1 : Fin 1 → ℝ))) u := by
        simpa [proj0CLM', Function.comp_def] using
          (hz'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u hu_line
      exact hd.deriv
    rw [hev.deriv_eq, h2.deriv]
  have hD2_uu : D2 (0, (1 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ)) =
      deriv (deriv (fun u' ↦ f (z, u'))) u := by
    have hu_line0 : HasDerivAt (fun u' : ℝ ↦ (z, fun _ : Fin 1 ↦ u'))
        ((0 : ℝ), (1 : Fin 1 → ℝ)) u := by
      have hsmul : HasDerivAt (fun u' : ℝ ↦ u' • (1 : Fin 1 → ℝ)) (1 : Fin 1 → ℝ) u := by
        simpa using (hasDerivAt_id u).smul_const (1 : Fin 1 → ℝ)
      have hfn : (fun u' : ℝ ↦ (z, u' • (1 : Fin 1 → ℝ))) =
          (fun u' : ℝ ↦ (z, fun _ : Fin 1 ↦ u')) := by
        ext u' i <;> simp
      rw [← hfn]
      exact HasFDerivAtFilter.prodMk (hasDerivAt_const u z) hsmul
    have h1 : HasDerivAt
        (fun u' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q)) (z, fun _ ↦ u'))
        (D2 (0, (1 : Fin 1 → ℝ))) u := by
      simpa [Function.comp_def] using hD1_diff.hasFDerivAt.comp_hasDerivAt u hu_line0
    have h2 : HasDerivAt
        (fun u' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z, fun _ ↦ u') (0, (1 : Fin 1 → ℝ)))
        (D2 (0, (1 : Fin 1 → ℝ)) (0, (1 : Fin 1 → ℝ))) u := by
      simpa using h1.clm_apply (hasDerivAt_const u ((0 : ℝ), (1 : Fin 1 → ℝ)))
    have hev : (fun u' : ℝ ↦ deriv (fun w' : ℝ ↦ f (z, w')) u') =ᶠ[nhds u]
        (fun u' : ℝ ↦ fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
          (z, fun _ ↦ u') (0, (1 : Fin 1 → ℝ))) := by
      have htend : Filter.Tendsto (fun u' : ℝ ↦ (z, fun _ : Fin 1 ↦ u'))
          (nhds u) (nhds (z, fun _ : Fin 1 ↦ u)) :=
        Continuous.tendsto (continuous_const.prodMk (continuous_pi fun _ ↦ continuous_id)) u
      filter_upwards [htend.eventually hF_ev] with u' hu'
      have hu_line' : HasDerivAt (fun w' : ℝ ↦ (z, fun _ : Fin 1 ↦ w'))
          ((0 : ℝ), (1 : Fin 1 → ℝ)) u' := by
        have hsmul : HasDerivAt (fun w' : ℝ ↦ w' • (1 : Fin 1 → ℝ)) (1 : Fin 1 → ℝ) u' := by
          simpa using (hasDerivAt_id u').smul_const (1 : Fin 1 → ℝ)
        have hfn : (fun w' : ℝ ↦ (z, w' • (1 : Fin 1 → ℝ))) =
            (fun w' : ℝ ↦ (z, fun _ : Fin 1 ↦ w')) := by
          ext w' i <;> simp
        rw [← hfn]
        exact HasFDerivAtFilter.prodMk (hasDerivAt_const u' z) hsmul
      have hd : HasDerivAt (fun w' : ℝ ↦ f (z, w'))
          (fderiv ℝ (fun q : ℝ × (Fin 1 → ℝ) ↦ f (proj0CLM' q))
            (z, fun _ ↦ u') (0, (1 : Fin 1 → ℝ))) u' := by
        simpa [proj0CLM', Function.comp_def] using
          (hu'.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt u' hu_line'
      exact hd.deriv
    rw [hev.deriv_eq, h2.deriv]
  rw [hD2_exp, hD2_zz, hD2_zu, hD2_uu]

/-- Partial-derivative formula for $\eta^{(2)}(z, u, u_z, u_{zz})$ (Eq. `eq:eta_2`) when $\xi$ and
$\eta$ are $C^2$ at $(z, u)$. -/
theorem prolongedEta2_eq_coord_sum (X : Manifold.PointVectorField 1) {z u uz uzz : ℝ}
    (hxi : ContDiffAt ℝ 2 (Function.uncurry (planarXi X)) (z, u))
    (heta : ContDiffAt ℝ 2 (Function.uncurry (planarEta X)) (z, u)) :
    prolongedEta2 X z u uz uzz =
      deriv (deriv (fun z' ↦ planarEta X z' u)) z +
        (2 * deriv (fun z' ↦ deriv (fun u' ↦ planarEta X z' u') u) z -
          deriv (deriv (fun z' ↦ planarXi X z' u)) z) * uz +
        (deriv (deriv (fun u' ↦ planarEta X z u')) u -
          2 * deriv (fun z' ↦ deriv (fun u' ↦ planarXi X z' u') u) z) * uz ^ 2 -
        deriv (deriv (fun u' ↦ planarXi X z u')) u * uz ^ 3 +
        (deriv (fun u' ↦ planarEta X z u') u - 2 * deriv (fun z' ↦ planarXi X z' u) z -
          3 * deriv (fun u' ↦ planarXi X z u') u * uz) * uzz := by
  have hxi_f : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.xi p.1 p.2) =
      fun p ↦ Function.uncurry (planarXi X) (proj0CLM' p) := by
    ext p; exact xi_eq_planarXi X p.1 p.2
  have heta_f : (fun p : ℝ × (Fin 1 → ℝ) ↦ X.eta p.1 p.2 0) =
      fun p ↦ Function.uncurry (planarEta X) (proj0CLM' p) := by
    ext p; exact eta_eq_planarEta X p.1 p.2 0
  have hxi' : ContDiffAt ℝ 2 (fun p ↦ X.xi p.1 p.2) (z, fun _ ↦ u) := by
    rw [hxi_f]; exact hxi.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.contDiff.contDiffAt
  have heta' : ContDiffAt ℝ 2 (fun p ↦ X.eta p.1 p.2 0) (z, fun _ ↦ u) := by
    rw [heta_f]; exact heta.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.contDiff.contDiffAt
  rw [prolongedEta2_def, X.prolong2Coeff_eq_of_contDiffAt 0 hxi' heta', hxi_f, heta_f,
    fderiv_snd_lift_coord_sum heta uz, fderiv_snd_lift_coord_sum hxi uz,
    fderiv_lift_coord_sum (heta.differentiableAt (by norm_num)) 0 uzz,
    fderiv_lift_coord_sum (hxi.differentiableAt (by norm_num)) 0 uzz,
    fderiv_lift_coord_sum (hxi.differentiableAt (by norm_num)) 1 uz]
  simp only [Function.uncurry]
  ring

/-- Partial-derivative formula $X^{(1)}(I) = \xi I_z + \eta I_u + \eta^{(1)} I_{u_z}$ for
differentiable 1-jet functions $I$. -/
theorem prolongation1_eq_coord_sum (X : Manifold.PointVectorField 1) {I : ℝ → ℝ → ℝ → ℝ}
    {z u uz : ℝ}
    (hI : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ I q.1 q.2.1 q.2.2) (z, u, uz)) :
    prolongation1 X I z u uz =
      planarXi X z u * deriv (fun z' ↦ I z' u uz) z +
        planarEta X z u * deriv (fun u' ↦ I z u' uz) u +
        prolongedEta1 X z u uz * deriv (fun uz' ↦ I z u uz') uz := by
  let gI : ℝ × ℝ × ℝ → ℝ := fun q ↦ I q.1 q.2.1 q.2.2
  have hfn : (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ I q.1 (q.2.1 0) (q.2.2 0)) =
      gI ∘ proj1CLM := rfl
  have hproj_val : proj1CLM (z, fun _ : Fin 1 ↦ u, fun _ : Fin 1 ↦ uz) = (z, u, uz) := rfl
  have hproj_dir :
      proj1CLM (X.xi z (fun _ ↦ u), X.eta z (fun _ ↦ u),
        X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz)) =
      (planarXi X z u, planarEta X z u, prolongedEta1 X z u uz) := by
    simp [proj1CLM, planarXi_def, planarEta_def, prolongedEta1_def]
  rw [prolongation1_def, Manifold.PointVectorField.prolong1Action_def, hfn,
    fderiv_comp (z, fun _ : Fin 1 ↦ u, fun _ : Fin 1 ↦ uz) hI proj1CLM.differentiableAt,
    proj1CLM.fderiv, ContinuousLinearMap.comp_apply, hproj_val, hproj_dir]
  let L := fderiv ℝ gI (z, u, uz)
  have hL : HasFDerivAt gI L (z, u, uz) := hI.hasFDerivAt
  have hline_z : HasDerivAt (fun z' : ℝ ↦ (z', u, uz)) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz))
  have hline_u : HasDerivAt (fun u' : ℝ ↦ (z, u', uz)) ((0 : ℝ), (1 : ℝ), (0 : ℝ)) u :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const u z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id u) (hasDerivAt_const u uz))
  have hline_uz : HasDerivAt (fun uz' : ℝ ↦ (z, u, uz')) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) uz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uz z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uz u) (hasDerivAt_id uz))
  have hdz : deriv (fun z' ↦ I z' u uz) z = L (1, 0, 0) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt z hline_z :
      HasDerivAt (fun z' ↦ I z' u uz) (L (1, 0, 0)) z).deriv
  have hdu : deriv (fun u' ↦ I z u' uz) u = L (0, 1, 0) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt u hline_u :
      HasDerivAt (fun u' ↦ I z u' uz) (L (0, 1, 0)) u).deriv
  have hduz : deriv (fun uz' ↦ I z u uz') uz = L (0, 0, 1) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt uz hline_uz :
      HasDerivAt (fun uz' ↦ I z u uz') (L (0, 0, 1)) uz).deriv
  have hvec : (planarXi X z u, planarEta X z u, prolongedEta1 X z u uz) =
      planarXi X z u • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
        planarEta X z u • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        prolongedEta1 X z u uz • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdz, hdu, hduz]
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-- Partial-derivative formula
$X^{(2)}(I) = \xi I_z + \eta I_u + \eta^{(1)} I_{u_z} + \eta^{(2)} I_{u_{zz}}$ for
differentiable 2-jet functions $I$. -/
theorem prolongation2_eq_coord_sum (X : Manifold.PointVectorField 1) {I : ℝ → ℝ → ℝ → ℝ → ℝ}
    {z u uz uzz : ℝ}
    (hI : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ I q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz)) :
    prolongation2 X I z u uz uzz =
      planarXi X z u * deriv (fun z' ↦ I z' u uz uzz) z +
        planarEta X z u * deriv (fun u' ↦ I z u' uz uzz) u +
        prolongedEta1 X z u uz * deriv (fun uz' ↦ I z u uz' uzz) uz +
        prolongedEta2 X z u uz uzz * deriv (fun uzz' ↦ I z u uz uzz') uzz := by
  let gI : ℝ × ℝ × ℝ × ℝ → ℝ := fun q ↦ I q.1 q.2.1 q.2.2.1 q.2.2.2
  have hfn : (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
      I q.1 (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)) = gI ∘ proj2CLM := rfl
  have hproj_val : proj2CLM (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz) = (z, u, uz, uzz) := rfl
  have hproj_dir :
      proj2CLM (X.xi z (fun _ ↦ u), X.eta z (fun _ ↦ u),
        X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz),
        X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz)) =
      (planarXi X z u, planarEta X z u, prolongedEta1 X z u uz,
        prolongedEta2 X z u uz uzz) := by
    simp [proj2CLM, planarXi_def, planarEta_def, prolongedEta1_def, prolongedEta2_def]
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def, hfn,
    fderiv_comp (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz) hI proj2CLM.differentiableAt,
    proj2CLM.fderiv, ContinuousLinearMap.comp_apply, hproj_val, hproj_dir]
  let L := fderiv ℝ gI (z, u, uz, uzz)
  have hL : HasFDerivAt gI L (z, u, uz, uzz) := hI.hasFDerivAt
  have hline_z : HasDerivAt (fun z' : ℝ ↦ (z', u, uz, uzz))
      ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) z :=
    HasFDerivAtFilter.prodMk (hasDerivAt_id z) (hasDerivAt_const z (u, uz, uzz))
  have hline_u : HasDerivAt (fun u' : ℝ ↦ (z, u', uz, uzz))
      ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) u :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const u z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_id u) (hasDerivAt_const u (uz, uzz)))
  have hline_uz : HasDerivAt (fun uz' : ℝ ↦ (z, u, uz', uzz))
      ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) uz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uz z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uz u)
        (HasFDerivAtFilter.prodMk (hasDerivAt_id uz) (hasDerivAt_const uz uzz)))
  have hline_uzz : HasDerivAt (fun uzz' : ℝ ↦ (z, u, uz, uzz'))
      ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) uzz :=
    HasFDerivAtFilter.prodMk (hasDerivAt_const uzz z)
      (HasFDerivAtFilter.prodMk (hasDerivAt_const uzz u)
        (HasFDerivAtFilter.prodMk (hasDerivAt_const uzz uz) (hasDerivAt_id uzz)))
  have hdz : deriv (fun z' ↦ I z' u uz uzz) z = L (1, 0, 0, 0) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt z hline_z :
      HasDerivAt (fun z' ↦ I z' u uz uzz) (L (1, 0, 0, 0)) z).deriv
  have hdu : deriv (fun u' ↦ I z u' uz uzz) u = L (0, 1, 0, 0) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt u hline_u :
      HasDerivAt (fun u' ↦ I z u' uz uzz) (L (0, 1, 0, 0)) u).deriv
  have hduz : deriv (fun uz' ↦ I z u uz' uzz) uz = L (0, 0, 1, 0) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt uz hline_uz :
      HasDerivAt (fun uz' ↦ I z u uz' uzz) (L (0, 0, 1, 0)) uz).deriv
  have hduzz : deriv (fun uzz' ↦ I z u uz uzz') uzz = L (0, 0, 0, 1) :=
    (by simpa [gI, Function.comp_def] using hL.comp_hasDerivAt uzz hline_uzz :
      HasDerivAt (fun uzz' ↦ I z u uz uzz') (L (0, 0, 0, 1)) uzz).deriv
  have hvec :
      (planarXi X z u, planarEta X z u, prolongedEta1 X z u uz, prolongedEta2 X z u uz uzz) =
        planarXi X z u • ((1 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ)) +
          planarEta X z u • ((0 : ℝ), (1 : ℝ), (0 : ℝ), (0 : ℝ)) +
          prolongedEta1 X z u uz • ((0 : ℝ), (0 : ℝ), (1 : ℝ), (0 : ℝ)) +
          prolongedEta2 X z u uz uzz • ((0 : ℝ), (0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hdz, hdu, hduz, hduzz]
  conv_lhs => rw [hvec]
  simp only [map_add, map_smul, smul_eq_mul]
  ring

/-! ### Invariants, Linearised Symmetry Condition, and `Manifold.IsSecondOrderOdeSymmetryOn` -/

/-- A function $I(z, u, u_z, u_{zz})$ on second-order jet space is a second-order differential
invariant of $X$ on a domain $S \subseteq \mathbb{R}^4$ if $X^{(2)}(I) = 0$ on $S$. -/
def IsDifferentialInvariant2 (X : Manifold.PointVectorField 1) (I : ℝ → ℝ → ℝ → ℝ → ℝ)
    (S : Set (ℝ × ℝ × ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, prolongation2 X I p.1 p.2.1 p.2.2.1 p.2.2.2 = 0

theorem isDifferentialInvariant2_def (X : Manifold.PointVectorField 1)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsDifferentialInvariant2 X I S =
      (∀ p ∈ S, prolongation2 X I p.1 p.2.1 p.2.2.1 p.2.2.2 = 0) := by rfl

@[simp, grind =]
theorem isDifferentialInvariant2_iff (X : Manifold.PointVectorField 1)
    (I : ℝ → ℝ → ℝ → ℝ → ℝ) (S : Set (ℝ × ℝ × ℝ × ℝ)) :
    IsDifferentialInvariant2 X I S ↔
      ∀ p ∈ S, prolongation2 X I p.1 p.2.1 p.2.2.1 p.2.2.2 = 0 := by rfl

/-- The linearised symmetry condition $X^{(2)}(\Delta)|_{\Delta = 0} = 0$ for a second-order
ordinary differential equation $\Delta(z, u, u_z, u_{zz}) = 0$. -/
def SatisfiesLinearisedSymmetry (X : Manifold.PointVectorField 1)
    (Δ : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ z u uz uzz, Δ z u uz uzz = 0 → prolongation2 X Δ z u uz uzz = 0

theorem satisfiesLinearisedSymmetry_def (X : Manifold.PointVectorField 1)
    (Δ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLinearisedSymmetry X Δ =
      (∀ z u uz uzz, Δ z u uz uzz = 0 → prolongation2 X Δ z u uz uzz = 0) := by rfl

@[simp, grind =]
theorem satisfiesLinearisedSymmetry_iff (X : Manifold.PointVectorField 1)
    (Δ : ℝ → ℝ → ℝ → ℝ → ℝ) :
    SatisfiesLinearisedSymmetry X Δ ↔
      ∀ z u uz uzz, Δ z u uz uzz = 0 → prolongation2 X Δ z u uz uzz = 0 := by rfl

/-- On any subset $U \subseteq \mathbb{R}$, a planar generator $X \in \mathrm{PointVectorField}\ 1$
is an on-shell second-order ODE symmetry (`Manifold.IsSecondOrderOdeSymmetryOn`) of
$u_{zz} = \Phi(z, u, u_z)$ if and only if $X^{(2)}(u_{zz} - \Phi(z, u, u_z)) = 0$ on-shell,
derived directly via `Manifold.isSecondOrderOdeSymmetryOn_iff_prolong2Action`. -/
theorem isSecondOrderOdeSymmetryOn_iff_satisfiesLinearisedSymmetry
    (U : Set ℝ) (X : Manifold.PointVectorField 1) (Φ : ℝ → ℝ → ℝ → ℝ)
    (hΦ : ∀ z : ℝ, ∀ u ∈ U, ∀ uz : ℝ,
      DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ Φ q.1 q.2.1 q.2.2) (z, u, uz)) :
    Manifold.IsSecondOrderOdeSymmetryOn {x : Fin 1 → ℝ | x 0 ∈ U} X
        (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ fun _ : Fin 1 ↦ Φ q.1 (q.2.1 0) (q.2.2 0)) ↔
      ∀ z : ℝ, ∀ u ∈ U, ∀ uz : ℝ,
        prolongation2 X (fun z' u' uz' uzz' ↦ uzz' - Φ z' u' uz') z u uz (Φ z u uz) = 0 := by
  let F : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) → (Fin 1 → ℝ) :=
    fun q _ ↦ Φ q.1 (q.2.1 0) (q.2.2 0)
  have hF : ∀ s : ℝ, ∀ x ∈ {x : Fin 1 → ℝ | x 0 ∈ U}, ∀ v : Fin 1 → ℝ,
      DifferentiableAt ℝ F (s, x, v) := by
    intro s x hx v
    rw [differentiableAt_pi]
    intro _
    exact (hΦ s (x 0) hx (v 0)).comp (s, x, v) proj1CLM.differentiableAt
  rw [Manifold.isSecondOrderOdeSymmetryOn_iff_prolong2Action hF]
  constructor
  · intro h z u hu uz
    simpa [prolongation2_def, F] using h z (fun _ ↦ u) hu (fun _ ↦ uz) 0
  · intro h z x hx v α
    rw [Fin.eq_zero α]
    have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    have hv_eq : v = fun _ ↦ v 0 := funext fun i ↦ by rw [Fin.eq_zero i]
    conv_lhs =>
      rw [hx_eq, hv_eq]
    simpa [prolongation2_def, F] using h z (x 0) hx (v 0)

/-- Any second-order differential operator of the form
$\Delta(z, u, u_z, u_{zz}) = w(z, u, u_z, u_{zz}) - F(r(z, u), v(z, u, u_z))$ built from
jointly differentiable invariants $r$, $v$, $w$ of $X$ is annihilated by the second prolongation
$X^{(2)}$. -/
theorem prolongation2_sub_comp_eq_zero (X : Manifold.PointVectorField 1)
    (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (z u uz uzz : ℝ)
    (hF : DifferentiableAt ℝ (Function.uncurry F) (r z u, v z u uz))
    (hr : DifferentiableAt ℝ (Function.uncurry r) (z, u))
    (hv : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) (z, u, uz))
    (hw : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz))
    (hr_inv : planarAct X r z u = 0)
    (hv_inv : prolongation1 X v z u uz = 0)
    (hw_inv : prolongation2 X w z u uz uzz = 0) :
    prolongation2 X (fun z' u' uz' uzz' ↦ w z' u' uz' uzz' - F (r z' u') (v z' u' uz'))
      z u uz uzz = 0 := by
  let p₂ : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz)
  let ξ := (X.xi z (fun _ ↦ u), X.eta z (fun _ ↦ u),
    X.prolong1Coeff z (fun _ ↦ u) (fun _ ↦ uz),
    X.prolong2Coeff z (fun _ ↦ u) (fun _ ↦ uz) (fun _ ↦ uzz))
  let proj20 : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ × (Fin 1 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).prod
      ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
        (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))
  let proj21 : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) →L[ℝ]
      ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))).prod
      (((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
          (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ)))).prod
        ((ContinuousLinearMap.fst ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).comp
          ((ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) ((Fin 1 → ℝ) × (Fin 1 → ℝ))).comp
            (ContinuousLinearMap.snd ℝ ℝ ((Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ))))))
  let R₀ : ℝ × (Fin 1 → ℝ) → ℝ := fun p ↦ r p.1 (p.2 0)
  let R := R₀ ∘ proj20
  let V := (lift1 v) ∘ proj21
  let W := lift2 w
  have hR₀ : DifferentiableAt ℝ R₀ (z, fun _ ↦ u) := by
    change DifferentiableAt ℝ (Function.uncurry r ∘ proj0CLM') (z, fun _ ↦ u)
    exact hr.comp (z, fun _ : Fin 1 ↦ u) proj0CLM'.differentiableAt
  have hV₁ : DifferentiableAt ℝ (lift1 v) (z, fun _ ↦ u, fun _ ↦ uz) := by
    change DifferentiableAt ℝ ((fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2) ∘ proj1CLM)
      (z, fun _ ↦ u, fun _ ↦ uz)
    exact hv.comp (z, fun _ : Fin 1 ↦ u, fun _ : Fin 1 ↦ uz) proj1CLM.differentiableAt
  have hW : DifferentiableAt ℝ W p₂ := by
    change DifferentiableAt ℝ
      ((fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ proj2CLM) p₂
    exact hw.comp p₂ proj2CLM.differentiableAt
  have hR : DifferentiableAt ℝ R p₂ := hR₀.comp p₂ proj20.differentiableAt
  have hV : DifferentiableAt ℝ V p₂ := hV₁.comp p₂ proj21.differentiableAt
  have hFRV : HasFDerivAt (fun q ↦ Function.uncurry F (R q, V q))
      ((fderiv ℝ (Function.uncurry F) (r z u, v z u uz)).comp
        ((fderiv ℝ R p₂).prod (fderiv ℝ V p₂))) p₂ := by
    change HasFDerivAt (Function.uncurry F ∘ fun q ↦ (R q, V q)) _ p₂
    exact hF.hasFDerivAt.comp p₂ (hR.hasFDerivAt.prodMk hV.hasFDerivAt)
  have hR_ξ : fderiv ℝ R p₂ ξ = 0 := by
    rw [fderiv_comp p₂ hR₀ proj20.differentiableAt, proj20.fderiv,
      ContinuousLinearMap.comp_apply]
    rw [planarAct_def, Manifold.PointVectorField.actionBase_def] at hr_inv
    exact hr_inv
  have hV_ξ : fderiv ℝ V p₂ ξ = 0 := by
    rw [fderiv_comp p₂ hV₁ proj21.differentiableAt, proj21.fderiv,
      ContinuousLinearMap.comp_apply]
    rw [prolongation1_def, Manifold.PointVectorField.prolong1Action_def] at hv_inv
    exact hv_inv
  have hW_ξ : fderiv ℝ W p₂ ξ = 0 := by
    rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def] at hw_inv
    exact hw_inv
  rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def]
  change fderiv ℝ (fun q ↦ W q - Function.uncurry F (R q, V q)) p₂ ξ = 0
  rw [fderiv_fun_sub hW hFRV.differentiableAt, sub_apply, hW_ξ,
    hFRV.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hR_ξ, hV_ξ]
  change 0 - fderiv ℝ (Function.uncurry F) (r z u, v z u uz) (0 : ℝ × ℝ) = 0
  rw [map_zero, sub_self]

/-- Any second-order differential operator
$\Delta(z, u, u_z, u_{zz}) = w(z, u, u_z, u_{zz}) - F(r(z, u), v(z, u, u_z))$ built from
everywhere-differentiable invariants $r$, $v$, $w$ of $X$ and a differentiable function $F$
satisfies the linearised symmetry condition $X^{(2)}(\Delta)|_{\Delta = 0} = 0$. -/
theorem satisfiesLinearisedSymmetry_sub_comp (X : Manifold.PointVectorField 1)
    (r : ℝ → ℝ → ℝ) (v : ℝ → ℝ → ℝ → ℝ) (w : ℝ → ℝ → ℝ → ℝ → ℝ) (F : ℝ → ℝ → ℝ)
    (hF : Differentiable ℝ (Function.uncurry F))
    (hr : Differentiable ℝ (Function.uncurry r))
    (hv : Differentiable ℝ (fun q : ℝ × ℝ × ℝ ↦ v q.1 q.2.1 q.2.2))
    (hw : Differentiable ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ w q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hr_inv : ∀ z u, planarAct X r z u = 0)
    (hv_inv : ∀ z u uz, prolongation1 X v z u uz = 0)
    (hw_inv : ∀ z u uz uzz, prolongation2 X w z u uz uzz = 0) :
    SatisfiesLinearisedSymmetry X
      (fun z' u' uz' uzz' ↦ w z' u' uz' uzz' - F (r z' u') (v z' u' uz')) := by
  intro z u uz uzz _
  exact prolongation2_sub_comp_eq_zero X r v w F z u uz uzz
    (hF (r z u, v z u uz)) (hr (z, u)) (hv (z, u, uz)) (hw (z, u, uz, uzz))
    (hr_inv z u) (hv_inv z u uz) (hw_inv z u uz uzz)

/-! ### Prolongations of $X_z = \partial_z$ and $X_G = -K\exp(pz)\partial_z + u\exp(pz)\partial_u$
-/

@[simp, grind =]
theorem prolongedEta1_translationGenerator (z u uz : ℝ) :
    prolongedEta1 translationGenerator z u uz = 0 := by
  rw [prolongedEta1_def, translationGenerator_def]
  simp

@[simp, grind =]
theorem prolongedEta2_translationGenerator (z u uz uzz : ℝ) :
    prolongedEta2 translationGenerator z u uz uzz = 0 := by
  rw [prolongedEta2_def, translationGenerator_def]
  simp

theorem prolongation1_translationGenerator {I : ℝ → ℝ → ℝ → ℝ} {z u uz : ℝ}
    (hI : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ I q.1 q.2.1 q.2.2) (z, u, uz)) :
    prolongation1 translationGenerator I z u uz = deriv (fun z' ↦ I z' u uz) z := by
  rw [prolongation1_eq_coord_sum translationGenerator hI, planarXi_translationGenerator,
    planarEta_translationGenerator, prolongedEta1_translationGenerator]
  ring

theorem prolongation2_translationGenerator {I : ℝ → ℝ → ℝ → ℝ → ℝ} {z u uz uzz : ℝ}
    (hI : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ I q.1 q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz)) :
    prolongation2 translationGenerator I z u uz uzz = deriv (fun z' ↦ I z' u uz uzz) z := by
  rw [prolongation2_eq_coord_sum translationGenerator hI, planarXi_translationGenerator,
    planarEta_translationGenerator, prolongedEta1_translationGenerator,
    prolongedEta2_translationGenerator]
  ring

/-- Any $z$-independent 1-jet function $I(u, u_z)$ is annihilated unconditionally by
$X_z^{(1)}$. -/
@[simp]
theorem prolongation1_translationGenerator_indep_z (I : ℝ → ℝ → ℝ) (z u uz : ℝ) :
    prolongation1 translationGenerator (fun _ u' uz' ↦ I u' uz') z u uz = 0 := by
  by_cases h : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ ↦ I q.2.1 q.2.2) (z, u, uz)
  · rw [prolongation1_translationGenerator h]
    simp
  · have h' : ¬ DifferentiableAt ℝ
        (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ I (q.2.1 0) (q.2.2 0))
        (z, fun _ ↦ u, fun _ ↦ uz) := by
      intro hd
      let inj : ℝ × ℝ × ℝ →L[ℝ] ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.smulRight
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
              (1 : Fin 1 → ℝ)).prod
            (ContinuousLinearMap.smulRight
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
              (1 : Fin 1 → ℝ)))
      have hc : (fun q : ℝ × ℝ × ℝ ↦ I q.2.1 q.2.2) =
          (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ I (q.2.1 0) (q.2.2 0)) ∘ inj := by
        ext q; simp [inj]
      have hinj : inj (z, u, uz) = (z, fun _ ↦ u, fun _ ↦ uz) := by
        ext <;> simp [inj]
      rw [hc] at h
      rw [← hinj] at hd
      exact h (hd.comp (z, u, uz) inj.differentiableAt)
    rw [prolongation1_def, Manifold.PointVectorField.prolong1Action_def,
      fderiv_zero_of_not_differentiableAt h']
    rfl

/-- Any $z$-independent 2-jet function $I(u, u_z, u_{zz})$ is annihilated unconditionally by
$X_z^{(2)}$. -/
@[simp]
theorem prolongation2_translationGenerator_indep_z (I : ℝ → ℝ → ℝ → ℝ) (z u uz uzz : ℝ) :
    prolongation2 translationGenerator (fun _ u' uz' uzz' ↦ I u' uz' uzz') z u uz uzz = 0 := by
  by_cases h : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ × ℝ ↦ I q.2.1 q.2.2.1 q.2.2.2)
      (z, u, uz, uzz)
  · rw [prolongation2_translationGenerator h]
    simp
  · have h' : ¬ DifferentiableAt ℝ
        (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
          I (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0))
        (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz) := by
      intro hd
      let s1 := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ))
      let r1 := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))
      let inj : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
        s1.prod
          ((ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) |>.comp r1)
              (1 : Fin 1 → ℝ)).prod
            ((ContinuousLinearMap.smulRight
                ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp r1))
                (1 : Fin 1 → ℝ)).prod
              (ContinuousLinearMap.smulRight
                ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
                  ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp r1))
                (1 : Fin 1 → ℝ))))
      have hc : (fun q : ℝ × ℝ × ℝ × ℝ ↦ I q.2.1 q.2.2.1 q.2.2.2) =
          (fun q : ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
            I (q.2.1 0) (q.2.2.1 0) (q.2.2.2 0)) ∘ inj := by
        ext q; simp [inj, s1, r1]
      have hinj : inj (z, u, uz, uzz) = (z, fun _ ↦ u, fun _ ↦ uz, fun _ ↦ uzz) := by
        ext <;> simp [inj, s1, r1]
      rw [hc] at h
      rw [← hinj] at hd
      exact h (hd.comp (z, u, uz, uzz) inj.differentiableAt)
    rw [prolongation2_def, Manifold.PointVectorField.prolong2Action_def,
      fderiv_zero_of_not_differentiableAt h']
    rfl

private lemma hasDerivAt_exp_const_mul' (p z : ℝ) :
    HasDerivAt (fun z' ↦ Real.exp (p * z')) (p * Real.exp (p * z)) z := by
  have hlin : HasDerivAt (fun z' ↦ p * z') p z := by
    simpa using (hasDerivAt_id z).const_mul p
  have hexp := hlin.exp
  rw [mul_comm] at hexp
  exact hexp

private lemma deriv_exp_const_mul' (p z : ℝ) :
    deriv (fun z' ↦ Real.exp (p * z')) z = p * Real.exp (p * z) :=
  (hasDerivAt_exp_const_mul' p z).deriv

/-- Closed-form first prolonged infinitesimal
$\eta^{(1)}(z, u, u_z) = (p u + u_z (Kp + 1))\exp(pz)$ of the generalised generator $X_G$. -/
noncomputable def generalisedEta1 (K p z u uz : ℝ) : ℝ :=
  (p * u + uz * (K * p + 1)) * Real.exp (p * z)

theorem generalisedEta1_def (K p z u uz : ℝ) :
    generalisedEta1 K p z u uz = (p * u + uz * (K * p + 1)) * Real.exp (p * z) := by rfl

/-- Closed-form second prolonged infinitesimal
$\eta^{(2)}(z, u, u_z, u_{zz}) = (p^2 u + p u_z (Kp + 2) + u_{zz}(2Kp + 1))\exp(pz)$
of the generalised generator $X_G$. -/
noncomputable def generalisedEta2 (K p z u uz uzz : ℝ) : ℝ :=
  (p ^ 2 * u + p * uz * (K * p + 2) + uzz * (2 * K * p + 1)) * Real.exp (p * z)

theorem generalisedEta2_def (K p z u uz uzz : ℝ) :
    generalisedEta2 K p z u uz uzz =
      (p ^ 2 * u + p * uz * (K * p + 2) + uzz * (2 * K * p + 1)) * Real.exp (p * z) := by rfl

private lemma contDiffAt_generalisedXi (K p z u : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (planarXi (generalisedGenerator K p))) (z, u) := by
  have hfn : Function.uncurry (planarXi (generalisedGenerator K p)) =
      fun q : ℝ × ℝ ↦ -K * Real.exp (p * q.1) := by
    ext q; simp [Function.uncurry, generalisedXi_def]
  rw [hfn]
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp)).contDiffAt

private lemma contDiffAt_generalisedEta (K p z u : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (planarEta (generalisedGenerator K p))) (z, u) := by
  have hfn : Function.uncurry (planarEta (generalisedGenerator K p)) =
      fun q : ℝ × ℝ ↦ q.2 * Real.exp (p * q.1) := by
    ext q; simp [Function.uncurry, generalisedEta_def]
  rw [hfn]
  exact (contDiff_snd.mul ((contDiff_const.mul contDiff_fst).exp)).contDiffAt

private lemma deriv_generalisedEta_z (p z u : ℝ) :
    deriv (fun z' ↦ generalisedEta p z' u) z = p * u * Real.exp (p * z) := by
  have hd := (hasDerivAt_exp_const_mul' p z).const_mul u
  have hfn : (fun z' ↦ generalisedEta p z' u) = fun z' ↦ u * Real.exp (p * z') := by
    ext z'; rw [generalisedEta_def]
  rw [hfn, hd.deriv]
  ring

private lemma deriv_generalisedEta_u (p z u : ℝ) :
    deriv (fun u' ↦ generalisedEta p z u') u = Real.exp (p * z) := by
  have hd := (hasDerivAt_id u).mul_const (Real.exp (p * z))
  have hfn : (fun u' ↦ generalisedEta p z u') = fun u' ↦ id u' * Real.exp (p * z) := by
    ext u'; rw [generalisedEta_def]; rfl
  rw [hfn, hd.deriv]
  ring

/-- The first prolonged infinitesimal of `generalisedGenerator K p` equals `generalisedEta1 K p`. -/
@[simp, grind =]
theorem prolongedEta1_generalisedGenerator (K p z u uz : ℝ) :
    prolongedEta1 (generalisedGenerator K p) z u uz = generalisedEta1 K p z u uz := by
  rw [prolongedEta1_eq_coord_sum (generalisedGenerator K p)
    ((contDiffAt_generalisedXi K p z u).differentiableAt (by norm_num))
    ((contDiffAt_generalisedEta K p z u).differentiableAt (by norm_num))]
  simp only [planarEta_generalisedGenerator, planarXi_generalisedGenerator, deriv_generalisedEta_z,
    deriv_generalisedEta_u, deriv_generalisedXi, deriv_const]
  rw [generalisedXi_def, generalisedEta1_def]
  ring

/-- The second prolonged infinitesimal of `generalisedGenerator K p` equals
`generalisedEta2 K p`. -/
@[simp, grind =]
theorem prolongedEta2_generalisedGenerator (K p z u uz uzz : ℝ) :
    prolongedEta2 (generalisedGenerator K p) z u uz uzz = generalisedEta2 K p z u uz uzz := by
  rw [prolongedEta2_eq_coord_sum (generalisedGenerator K p)
    (contDiffAt_generalisedXi K p z u) (contDiffAt_generalisedEta K p z u)]
  have h_eta_zz :
      deriv (deriv (fun z' ↦ planarEta (generalisedGenerator K p) z' u)) z =
        p ^ 2 * u * Real.exp (p * z) := by
    have h1 : deriv (fun z' ↦ planarEta (generalisedGenerator K p) z' u) =
        fun z' ↦ (p * u) * Real.exp (p * z') := by
      ext z'; simp [deriv_generalisedEta_z]
    rw [h1]
    have hd := (hasDerivAt_exp_const_mul' p z).const_mul (p * u)
    rw [hd.deriv]
    ring
  have h_eta_zu :
      deriv (fun z' ↦ deriv (fun u' ↦ planarEta (generalisedGenerator K p) z' u') u) z =
        p * Real.exp (p * z) := by
    have h1 : (fun z' ↦ deriv (fun u' ↦ planarEta (generalisedGenerator K p) z' u') u) =
        fun z' ↦ Real.exp (p * z') := by
      ext z'; simp [deriv_generalisedEta_u]
    rw [h1]
    exact deriv_exp_const_mul' p z
  have h_xi_zz :
      deriv (deriv (fun z' ↦ planarXi (generalisedGenerator K p) z' u)) z =
        -K * p ^ 2 * Real.exp (p * z) := by
    have h1 : deriv (fun z' ↦ planarXi (generalisedGenerator K p) z' u) =
        fun z' ↦ (-K * p) * Real.exp (p * z') := by
      ext z'; simp [generalisedXi_def, deriv_exp_const_mul']; ring
    rw [h1]
    have hd := (hasDerivAt_exp_const_mul' p z).const_mul (-K * p)
    rw [hd.deriv]
    ring
  have h_eta_uu :
      deriv (deriv (fun u' ↦ planarEta (generalisedGenerator K p) z u')) u = 0 := by
    have h1 : deriv (fun u' ↦ planarEta (generalisedGenerator K p) z u') =
        fun _ ↦ Real.exp (p * z) := by
      ext u'; simp [deriv_generalisedEta_u]
    rw [h1, deriv_const]
  have h_xi_zu :
      deriv (fun z' ↦ deriv (fun u' ↦ planarXi (generalisedGenerator K p) z' u') u) z = 0 := by
    simp
  have h_xi_uu :
      deriv (deriv (fun u' ↦ planarXi (generalisedGenerator K p) z u')) u = 0 := by
    simp
  rw [h_eta_zz, h_eta_zu, h_xi_zz, h_eta_uu, h_xi_zu, h_xi_uu]
  simp only [planarEta_generalisedGenerator, planarXi_generalisedGenerator, deriv_generalisedEta_u,
    deriv_generalisedXi, deriv_const]
  rw [generalisedXi_def, generalisedEta2_def]
  ring

end Papers.arxiv_2310_08296
