module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Blanes, Fernando Casas, Cesáreo
   González, Mechthild Thalhammer, "Generalization of splitting methods based on modified
   potentials to nonlinear evolution equations of parabolic and Schr\"odinger type",
   arXiv:2310.08969, https://arxiv.org/abs/2310.08969. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08969.FirstCommutators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring

/-!
# Nonlinear Iterated Commutators for Gross--Pitaevskii and Parabolic Equations

This module formalizes Section 4 (`\eqref{eq:G2Parabolic}`, `\eqref{eq:G2GPE}`, and the
associated Gâteaux derivatives of first commutators) of Blanes, Casas, González, and Thalhammer
(`arXiv:2310.08969`) on finite-dimensional real inner product spaces `E` under standard Lean
axioms, building on `FirstCommutators`.

## Main declarations

* `tildeG₂Parabolic` (`tildeG₂Parabolic_def`), `iteratedCommutatorParabolic`
  (`iteratedCommutatorParabolic_def`), `gateauxFirstCommutatorParabolic`
  (`gateauxFirstCommutatorParabolic_def`), `hasDerivAt_firstCommutatorParabolic`, and
  `iteratedCommutator_parabolic`: derivation of the second iterated commutator
  $G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$ for the real parabolic equation
  (`\eqref{eq:G2Parabolic}`).
* `tildeG₂₁` (`tildeG₂₁_def`), `tildeG₂₂` (`tildeG₂₂_def`), `iteratedCommutatorGPE`
  (`iteratedCommutatorGPE_def`), `gateauxFirstCommutatorGPE` (`gateauxFirstCommutatorGPE_def`),
  `hasDerivAt_firstCommutatorGPE`, and `iteratedCommutator_gpe`: derivation of the second iterated
  commutator $G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$ for the Gross--Pitaevskii equation
  (`\eqref{eq:G2GPE}`).
* `iteratedCommutatorParabolic_zero` and `iteratedCommutatorGPE_zero`: recovery of the linear
  potential double commutator at $\vartheta = 0$.

## Source correspondence

* Section 4, `\eqref{eq:G2Parabolic}` and `\eqref{eq:G2GPE}` (lines 506–527 of
  `DoubleCommmutator_GPE_Parabolic_October2023.tex`): second iterated commutators $G_2(v)$ for
  the parabolic and Gross--Pitaevskii equations, intermediate scalar quantities $\widetilde{G}_2$,
  $\widetilde{G}_{21}$, $\widetilde{G}_{22}$, and the linear limit $\vartheta = 0$.

## Formalization Notes

* None in the sections formalized here.
-/

public section

namespace Papers.arxiv_2310_08969

open scoped ContDiff
open InnerProductSpace Laplacian

section GateauxHelpers

private lemma hasDerivAt_ofReal_zero (a₀ a₁ a₂ a₃ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ a₀ + ε * a₁ + ε ^ 2 * a₂ + ε ^ 3 * a₃) a₁ 0 := by
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 0 := hasDerivAt_const 0 a₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε * a₁) a₁ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const a₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * a₂) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).mul_const a₂)
  have h3 : HasDerivAt (fun ε : ℝ ↦ ε ^ 3 * a₃) 0 0 := by
    simpa using ((hasDerivAt_pow 3 (0 : ℝ)).mul_const a₃)
  simpa using ((h0.fun_add h1).fun_add h2).fun_add h3

private lemma hasDerivAt_complex_poly_zero (a₀ a₁ a₂ a₃ : ℂ) :
    HasDerivAt
      (fun ε : ℝ ↦ a₀ + (ε : ℂ) * a₁ + (ε : ℂ) ^ 2 * a₂ + (ε : ℂ) ^ 3 * a₃) a₁ 0 := by
  have hε : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ)) 1 0 := by
    have h : HasDerivAt (fun s : ℝ ↦ Complex.ofRealCLM s) (Complex.ofRealCLM 1) 0 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa using h
  have h0 : HasDerivAt (fun _ : ℝ ↦ a₀) 0 0 := hasDerivAt_const 0 a₀
  have h1 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) * a₁) a₁ 0 := by
    simpa using hε.mul_const a₁
  have h2 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 2 * a₂) 0 0 := by
    simpa using (hε.pow 2).mul_const a₂
  have h3 : HasDerivAt (fun ε : ℝ ↦ (ε : ℂ) ^ 3 * a₃) 0 0 := by
    simpa using (hε.pow 3).mul_const a₃
  simpa using ((h0.fun_add h1).fun_add h2).fun_add h3

end GateauxHelpers

section IteratedCommutatorParabolicSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Auxiliary scalar factor $\widetilde{G}_2(v)$ in `\eqref{eq:G2Parabolic}` (lines 512–514):
$$\widetilde{G}_2(v) = -\Delta V \, v^2 + 6 (\nabla V)^{\mathsf{T}} (\nabla v) \, v
  + 6 (V + 2 \vartheta v^2) (\nabla v)^{\mathsf{T}} (\nabla v).$$ -/
noncomputable def tildeG₂Parabolic (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  -Δ V x * (v x) ^ 2 + 6 * gradPair V v x * v x +
    6 * (V x + 2 * ϑ * (v x) ^ 2) * gradPair v v x

/-- Definitional unfolding of `tildeG₂Parabolic`. -/
theorem tildeG₂Parabolic_def (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) :
    tildeG₂Parabolic V ϑ v x =
      -Δ V x * (v x) ^ 2 + 6 * gradPair V v x * v x +
        6 * (V x + 2 * ϑ * (v x) ^ 2) * gradPair v v x := by
  unfold tildeG₂Parabolic; rfl

/-- Second iterated commutator $G_2(v)$ for the parabolic equation (`\eqref{eq:G2Parabolic}`,
line 511):
$$G_2(v) = 2 \big((\nabla V)^{\mathsf{T}} (\nabla V) + \vartheta \widetilde{G}_2(v)\big) v.$$ -/
noncomputable def iteratedCommutatorParabolic (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) : ℝ :=
  2 * (gradPair V V x + ϑ * tildeG₂Parabolic V ϑ v x) * v x

/-- Definitional unfolding of `iteratedCommutatorParabolic`. -/
theorem iteratedCommutatorParabolic_def (V : E → ℝ) (ϑ : ℝ) (v : E → ℝ) (x : E) :
    iteratedCommutatorParabolic V ϑ v x =
      2 * (gradPair V V x + ϑ * tildeG₂Parabolic V ϑ v x) * v x := by
  unfold iteratedCommutatorParabolic; rfl

/-- Gâteaux directional derivative $G_1'(v) w$ of `firstCommutatorParabolic` along `w`. -/
noncomputable def gateauxFirstCommutatorParabolic
    (V : E → ℝ) (ϑ : ℝ) (v w : E → ℝ) (x : E) : ℝ :=
  -Δ V x * w x - 2 * gradPair V w x -
    6 * ϑ * (2 * gradPair v w x * v x + gradPair v v x * w x)

/-- Definitional unfolding of `gateauxFirstCommutatorParabolic`. -/
theorem gateauxFirstCommutatorParabolic_def
    (V : E → ℝ) (ϑ : ℝ) (v w : E → ℝ) (x : E) :
    gateauxFirstCommutatorParabolic V ϑ v w x =
      -Δ V x * w x - 2 * gradPair V w x -
        6 * ϑ * (2 * gradPair v w x * v x + gradPair v v x * w x) := by
  unfold gateauxFirstCommutatorParabolic; rfl

/-- Exact Gâteaux derivative of `firstCommutatorParabolic` along `w` at $\varepsilon = 0$. -/
theorem hasDerivAt_firstCommutatorParabolic (V : E → ℝ) (ϑ : ℝ) {v w : E → ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ firstCommutatorParabolic V ϑ (fun y ↦ v y + ε * w y) x)
      (gateauxFirstCommutatorParabolic V ϑ v w x) 0 := by
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hw1 : DifferentiableAt ℝ w x := hw.differentiable (by norm_num) x
  have heq : (fun ε : ℝ ↦ firstCommutatorParabolic V ϑ (fun y ↦ v y + ε * w y) x) =
      fun ε : ℝ ↦ firstCommutatorParabolic V ϑ v x +
        ε * gateauxFirstCommutatorParabolic V ϑ v w x +
        ε ^ 2 * (-6 * ϑ * (gradPair w w x * v x + 2 * gradPair v w x * w x)) +
        ε ^ 3 * (-6 * ϑ * gradPair w w x * w x) := by
    ext ε
    have hVw : gradPair V (fun y ↦ v y + ε * w y) x =
        gradPair V v x + ε * gradPair V w x := by
      rw [gradPair_add_right V hv1 (hw1.const_mul ε),
        gradPair_const_mul_right V ε hw1]
    have hvw : gradPair (fun y ↦ v y + ε * w y) (fun y ↦ v y + ε * w y) x =
        gradPair v v x + 2 * ε * gradPair v w x + ε ^ 2 * gradPair w w x := by
      rw [gradPair_add_left hv1 (hw1.const_mul ε),
        gradPair_add_right v hv1 (hw1.const_mul ε),
        gradPair_add_right (fun y ↦ ε * w y) hv1 (hw1.const_mul ε),
        gradPair_const_mul_left ε hw1,
        gradPair_const_mul_right v ε hw1,
        gradPair_const_mul_right (fun y ↦ ε * w y) ε hw1,
        gradPair_const_mul_left ε hw1,
        gradPair_comm w v]
      ring
    simp only [firstCommutatorParabolic_def, gateauxFirstCommutatorParabolic_def, hVw, hvw]
    ring
  rw [heq]
  exact hasDerivAt_ofReal_zero _ _ _ _

/-- Derivation of the second iterated commutator `\eqref{eq:G2Parabolic}`
$G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$ for the parabolic equation (lines 509–516). -/
theorem iteratedCommutator_parabolic {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℝ} (hv : ContDiff ℝ 2 v) (x : E) :
    gateauxParabolicOpF₂ V ϑ v (firstCommutatorParabolic V ϑ v) x -
      gateauxFirstCommutatorParabolic V ϑ v (parabolicOpF₂ V ϑ v) x =
      iteratedCommutatorParabolic V ϑ v x := by
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by norm_num) x
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hv2 : DifferentiableAt ℝ (fun y ↦ (v y) ^ 2) x := hv1.pow 2
  have hv3 : DifferentiableAt ℝ (fun y ↦ (v y) ^ 3) x := hv1.pow 3
  have hVv : DifferentiableAt ℝ (fun y ↦ V y * v y) x := hV1.fun_mul hv1
  have hF2_fun : parabolicOpF₂ V ϑ v = fun y ↦ V y * v y + ϑ * (v y) ^ 3 := by
    ext y
    simp only [parabolicOpF₂_def]
    ring
  have hgp_v3 : ∀ u : E → ℝ, gradPair u (fun y ↦ (v y) ^ 3) x =
      3 * (v x) ^ 2 * gradPair u v x := by
    intro u
    have hcube : (fun y ↦ (v y) ^ 3) = fun y ↦ (v y) ^ 2 * v y := by
      ext y
      ring
    have hsq : (fun y ↦ (v y) ^ 2) = fun y ↦ v y * v y := by
      ext y
      ring
    rw [hcube, gradPair_mul_right u hv2 hv1, hsq, gradPair_mul_right u hv1 hv1]
    ring
  have hgp_VF2 : gradPair V (parabolicOpF₂ V ϑ v) x =
      (V x + 3 * ϑ * (v x) ^ 2) * gradPair V v x + gradPair V V x * v x := by
    rw [hF2_fun, gradPair_add_right V hVv (hv3.const_mul ϑ),
      gradPair_mul_right V hV1 hv1, gradPair_const_mul_right V ϑ hv3, hgp_v3 V]
    ring
  have hgp_vF2 : gradPair v (parabolicOpF₂ V ϑ v) x =
      (V x + 3 * ϑ * (v x) ^ 2) * gradPair v v x + gradPair V v x * v x := by
    rw [hF2_fun, gradPair_add_right v hVv (hv3.const_mul ϑ),
      gradPair_mul_right v hV1 hv1, gradPair_comm v V,
      gradPair_const_mul_right v ϑ hv3, hgp_v3 v]
    ring
  simp only [gateauxParabolicOpF₂_def, firstCommutatorParabolic_def,
    gateauxFirstCommutatorParabolic_def, iteratedCommutatorParabolic_def, tildeG₂Parabolic_def]
  rw [hgp_VF2, hgp_vF2]
  simp only [parabolicOpF₂_def]
  ring

/-- Linear potential limit $\vartheta = 0$ of `iteratedCommutatorParabolic` (line 526). -/
theorem iteratedCommutatorParabolic_zero (V : E → ℝ) (v : E → ℝ) (x : E) :
    iteratedCommutatorParabolic V 0 v x = 2 * gradPair V V x * v x := by
  simp [iteratedCommutatorParabolic_def]

end IteratedCommutatorParabolicSection

section IteratedCommutatorGPESection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- First auxiliary real scalar $\widetilde{G}_{21}(v) = |v|^2 \Delta V$
in `\eqref{eq:G2GPE}` (line 522). -/
noncomputable def tildeG₂₁ (V : E → ℝ) (v : E → ℂ) (x : E) : ℝ :=
  Complex.normSq (v x) * Δ V x

/-- Definitional unfolding of `tildeG₂₁`. -/
theorem tildeG₂₁_def (V : E → ℝ) (v : E → ℂ) (x : E) :
    tildeG₂₁ V v x = Complex.normSq (v x) * Δ V x := by
  unfold tildeG₂₁; rfl

/-- Second auxiliary real scalar $\widetilde{G}_{22}(v)$ in `\eqref{eq:G2GPE}` (line 523):
$$\widetilde{G}_{22}(v)
  = |v|^2 \big(2 \Re(\bar{v} \Delta v) + 3 (\nabla \bar{v})^{\mathsf{T}} (\nabla v)\big)
  + \Re\big(\bar{v}^2 (\nabla v)^{\mathsf{T}} (\nabla v)\big).$$ -/
noncomputable def tildeG₂₂ (v : E → ℂ) (x : E) : ℝ :=
  Complex.normSq (v x) *
      (2 * (star (v x) * Δ v x).re + 3 * (gradPair (fun y ↦ star (v y)) v x).re) +
    ((star (v x)) ^ 2 * gradPair v v x).re

/-- Definitional unfolding of `tildeG₂₂`. -/
theorem tildeG₂₂_def (v : E → ℂ) (x : E) :
    tildeG₂₂ v x =
      Complex.normSq (v x) *
          (2 * (star (v x) * Δ v x).re + 3 * (gradPair (fun y ↦ star (v y)) v x).re) +
        ((star (v x)) ^ 2 * gradPair v v x).re := by
  unfold tildeG₂₂; rfl

/-- Second iterated commutator $G_2(v)$ for the Gross--Pitaevskii equation (`\eqref{eq:G2GPE}`,
line 521):
$$G_2(v) = -2 \mathrm{i} \Big((\nabla V)^{\mathsf{T}} (\nabla V)
  - 2 \vartheta \big(\widetilde{G}_{21}(v) + \vartheta \widetilde{G}_{22}(v)\big)\Big) v.$$ -/
noncomputable def iteratedCommutatorGPE (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) : ℂ :=
  -2 * Complex.I *
    ((gradPair (𝕜 := ℝ) V V x : ℂ) -
      2 * (ϑ : ℂ) * ((tildeG₂₁ V v x : ℂ) + (ϑ : ℂ) * (tildeG₂₂ v x : ℂ))) *
    v x

/-- Definitional unfolding of `iteratedCommutatorGPE`. -/
theorem iteratedCommutatorGPE_def (V : E → ℝ) (ϑ : ℝ) (v : E → ℂ) (x : E) :
    iteratedCommutatorGPE V ϑ v x =
      -2 * Complex.I *
        ((gradPair (𝕜 := ℝ) V V x : ℂ) -
          2 * (ϑ : ℂ) * ((tildeG₂₁ V v x : ℂ) + (ϑ : ℂ) * (tildeG₂₂ v x : ℂ))) *
        v x := by
  unfold iteratedCommutatorGPE; rfl

/-- Gâteaux directional derivative $G_1'(v) w$ of `firstCommutatorGPE` along `w`. -/
noncomputable def gateauxFirstCommutatorGPE
    (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) : ℂ :=
  -(Δ V x : ℂ) * w x - 2 * gradPair (fun y ↦ (V y : ℂ)) w x -
    2 * (ϑ : ℂ) *
      (Δ (fun y ↦ star (w y)) x * (v x) ^ 2 +
        2 * Δ (fun y ↦ star (v y)) x * v x * w x +
        2 * gradPair v w x * star (v x) +
        gradPair v v x * star (w x) +
        2 * (gradPair v (fun y ↦ star (w y)) x + gradPair w (fun y ↦ star (v y)) x) * v x +
        2 * gradPair v (fun y ↦ star (v y)) x * w x)

/-- Definitional unfolding of `gateauxFirstCommutatorGPE`. -/
theorem gateauxFirstCommutatorGPE_def
    (V : E → ℝ) (ϑ : ℝ) (v w : E → ℂ) (x : E) :
    gateauxFirstCommutatorGPE V ϑ v w x =
      -(Δ V x : ℂ) * w x - 2 * gradPair (fun y ↦ (V y : ℂ)) w x -
        2 * (ϑ : ℂ) *
          (Δ (fun y ↦ star (w y)) x * (v x) ^ 2 +
            2 * Δ (fun y ↦ star (v y)) x * v x * w x +
            2 * gradPair v w x * star (v x) +
            gradPair v v x * star (w x) +
            2 * (gradPair v (fun y ↦ star (w y)) x + gradPair w (fun y ↦ star (v y)) x) * v x +
            2 * gradPair v (fun y ↦ star (v y)) x * w x) := by
  unfold gateauxFirstCommutatorGPE; rfl

/-- Exact Gâteaux derivative of `firstCommutatorGPE` along `w` at $\varepsilon = 0$. -/
theorem hasDerivAt_firstCommutatorGPE (V : E → ℝ) (ϑ : ℝ) {v w : E → ℂ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (x : E) :
    HasDerivAt (fun ε : ℝ ↦ firstCommutatorGPE V ϑ (fun y ↦ v y + (ε : ℂ) * w y) x)
      (gateauxFirstCommutatorGPE V ϑ v w x) 0 := by
  let Vℂ : E → ℂ := fun y ↦ (V y : ℂ)
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hw1 : DifferentiableAt ℝ w x := hw.differentiable (by norm_num) x
  have hvstar : ContDiff ℝ 2 (fun y ↦ star (v y)) := by
    change ContDiff ℝ 2 (Complex.conjCLE ∘ v)
    exact Complex.conjCLE.contDiff.comp hv
  have hwstar : ContDiff ℝ 2 (fun y ↦ star (w y)) := by
    change ContDiff ℝ 2 (Complex.conjCLE ∘ w)
    exact Complex.conjCLE.contDiff.comp hw
  have hvstar1 : DifferentiableAt ℝ (fun y ↦ star (v y)) x :=
    hvstar.differentiable (by norm_num) x
  have hwstar1 : DifferentiableAt ℝ (fun y ↦ star (w y)) x :=
    hwstar.differentiable (by norm_num) x
  let a₂ : ℂ := -2 * (ϑ : ℂ) *
    (2 * Δ (fun y ↦ star (w y)) x * v x * w x + Δ (fun y ↦ star (v y)) x * (w x) ^ 2 +
      gradPair w w x * star (v x) + 2 * gradPair v w x * star (w x) +
      2 * gradPair w (fun y ↦ star (w y)) x * v x +
      2 * (gradPair v (fun y ↦ star (w y)) x + gradPair w (fun y ↦ star (v y)) x) * w x)
  let a₃ : ℂ := -2 * (ϑ : ℂ) *
    (Δ (fun y ↦ star (w y)) x * (w x) ^ 2 + gradPair w w x * star (w x) +
      2 * gradPair w (fun y ↦ star (w y)) x * w x)
  have heq : (fun ε : ℝ ↦ firstCommutatorGPE V ϑ (fun y ↦ v y + (ε : ℂ) * w y) x) =
      fun ε : ℝ ↦ firstCommutatorGPE V ϑ v x +
        (ε : ℂ) * gateauxFirstCommutatorGPE V ϑ v w x +
        (ε : ℂ) ^ 2 * a₂ + (ε : ℂ) ^ 3 * a₃ := by
    ext ε
    have hstar_fun : (fun y ↦ star (v y + (ε : ℂ) * w y)) =
        fun y ↦ star (v y) + (ε : ℂ) * star (w y) := by
      ext y
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    have hlap_star : Δ (fun y ↦ star (v y + (ε : ℂ) * w y)) x =
        Δ (fun y ↦ star (v y)) x + (ε : ℂ) * Δ (fun y ↦ star (w y)) x := by
      have h1 : ContDiffAt ℝ 2 (fun y ↦ star (v y)) x := hvstar.contDiffAt
      have h2 : ContDiffAt ℝ 2 (fun y ↦ star (w y)) x := hwstar.contDiffAt
      have h2s : ContDiffAt ℝ 2 ((ε : ℂ) • (fun y ↦ star (w y))) x := h2.const_smul (ε : ℂ)
      have hadd := h1.laplacian_add h2s (x := x)
      have hsmul := InnerProductSpace.laplacian_smul (ε : ℂ) h2 (x := x)
      rw [hstar_fun]
      change Δ ((fun y ↦ star (v y)) + (ε : ℂ) • (fun y ↦ star (w y))) x =
        Δ (fun y ↦ star (v y)) x + (ε : ℂ) * Δ (fun y ↦ star (w y)) x
      rw [hadd, hsmul, smul_eq_mul]
    have hVw : gradPair Vℂ (fun y ↦ v y + (ε : ℂ) * w y) x =
        gradPair Vℂ v x + (ε : ℂ) * gradPair Vℂ w x := by
      rw [gradPair_add_right Vℂ hv1 (hw1.const_mul (ε : ℂ)),
        gradPair_const_mul_right Vℂ (ε : ℂ) hw1]
    have hvv : gradPair (fun y ↦ v y + (ε : ℂ) * w y) (fun y ↦ v y + (ε : ℂ) * w y) x =
        gradPair v v x + 2 * (ε : ℂ) * gradPair v w x + (ε : ℂ) ^ 2 * gradPair w w x := by
      rw [gradPair_add_left hv1 (hw1.const_mul (ε : ℂ)),
        gradPair_add_right v hv1 (hw1.const_mul (ε : ℂ)),
        gradPair_add_right (fun y ↦ (ε : ℂ) * w y) hv1 (hw1.const_mul (ε : ℂ)),
        gradPair_const_mul_left (ε : ℂ) hw1,
        gradPair_const_mul_right v (ε : ℂ) hw1,
        gradPair_const_mul_right (fun y ↦ (ε : ℂ) * w y) (ε : ℂ) hw1,
        gradPair_const_mul_left (ε : ℂ) hw1,
        gradPair_comm w v]
      ring
    have hvvstar : gradPair (fun y ↦ v y + (ε : ℂ) * w y)
        (fun y ↦ star (v y + (ε : ℂ) * w y)) x =
        gradPair v (fun y ↦ star (v y)) x +
          (ε : ℂ) * (gradPair v (fun y ↦ star (w y)) x + gradPair w (fun y ↦ star (v y)) x) +
          (ε : ℂ) ^ 2 * gradPair w (fun y ↦ star (w y)) x := by
      rw [hstar_fun,
        gradPair_add_left hv1 (hw1.const_mul (ε : ℂ)),
        gradPair_add_right v hvstar1 (hwstar1.const_mul (ε : ℂ)),
        gradPair_add_right (fun y ↦ (ε : ℂ) * w y) hvstar1 (hwstar1.const_mul (ε : ℂ)),
        gradPair_const_mul_left (ε : ℂ) hw1,
        gradPair_const_mul_right v (ε : ℂ) hwstar1,
        gradPair_const_mul_right (fun y ↦ (ε : ℂ) * w y) (ε : ℂ) hwstar1,
        gradPair_const_mul_left (ε : ℂ) hw1]
      ring
    simp only [firstCommutatorGPE_def, gateauxFirstCommutatorGPE_def, a₂, a₃]
    change -(Δ V x : ℂ) * (v x + (ε : ℂ) * w x) -
        2 * gradPair Vℂ (fun y ↦ v y + (ε : ℂ) * w y) x -
        2 * (ϑ : ℂ) * (Δ (fun y ↦ star (v y + (ε : ℂ) * w y)) x * (v x + (ε : ℂ) * w x) ^ 2 +
          gradPair (fun y ↦ v y + (ε : ℂ) * w y) (fun y ↦ v y + (ε : ℂ) * w y) x *
            star (v x + (ε : ℂ) * w x) +
          2 * gradPair (fun y ↦ v y + (ε : ℂ) * w y)
            (fun y ↦ star (v y + (ε : ℂ) * w y)) x * (v x + (ε : ℂ) * w x)) = _
    rw [hlap_star, hVw, hvv, hvvstar]
    simp only [star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    dsimp [Vℂ]
    ring
  rw [heq]
  exact hasDerivAt_complex_poly_zero _ _ _ _

private lemma complex_two_mul_ofReal_re (z : ℂ) : 2 * (z.re : ℂ) = z + star z := by
  apply Complex.ext
  · simp [two_mul]
  · simp

/-- Derivation of the second iterated commutator `\eqref{eq:G2GPE}`
$G_2(v) = F_2'(v) G_1(v) - G_1'(v) F_2(v)$ for the Gross--Pitaevskii equation (lines 519–525). -/
theorem iteratedCommutator_gpe {V : E → ℝ} (hV : ContDiff ℝ 2 V) (ϑ : ℝ)
    {v : E → ℂ} (hv : ContDiff ℝ 2 v) (x : E) :
    gateauxOpF₂ Complex.I V ϑ v (firstCommutatorGPE V ϑ v) x -
      gateauxFirstCommutatorGPE V ϑ v (gpeParabolicOpF₂ Complex.I V ϑ v) x =
      iteratedCommutatorGPE V ϑ v x := by
  let Vℂ : E → ℂ := fun y ↦ (V y : ℂ)
  let vstar : E → ℂ := fun y ↦ star (v y)
  have hV1 : DifferentiableAt ℝ V x := hV.differentiable (by norm_num) x
  have hVℂ : ContDiff ℝ 2 Vℂ := by
    change ContDiff ℝ 2 (Complex.ofRealCLM ∘ V)
    exact Complex.ofRealCLM.contDiff.comp hV
  have hVℂ1 : DifferentiableAt ℝ Vℂ x := hVℂ.differentiable (by norm_num) x
  have hv1 : DifferentiableAt ℝ v x := hv.differentiable (by norm_num) x
  have hvstar : ContDiff ℝ 2 vstar := by
    change ContDiff ℝ 2 (Complex.conjCLE ∘ v)
    exact Complex.conjCLE.contDiff.comp hv
  have hvstar1 : DifferentiableAt ℝ vstar x := hvstar.differentiable (by norm_num) x
  have hv2 : DifferentiableAt ℝ (fun y ↦ (v y) ^ 2) x := hv1.pow 2
  have hvstar2 : DifferentiableAt ℝ (fun y ↦ (vstar y) ^ 2) x := hvstar1.pow 2
  let w : E → ℂ := gpeParabolicOpF₂ Complex.I V ϑ v
  have hw_fun : w = fun y ↦ -Complex.I * (Vℂ y * v y + (ϑ : ℂ) * ((v y) ^ 2 * vstar y)) := by
    ext y
    simp [w, gpeParabolicOpF₂_def, Vℂ, vstar]
  have hwstar_fun : (fun y ↦ star (w y)) =
      fun y ↦ Complex.I * (Vℂ y * vstar y + (ϑ : ℂ) * ((vstar y) ^ 2 * v y)) := by
    ext y
    simp only [w, gpeParabolicOpF₂_def, Vℂ, vstar, star_mul, star_add, star_pow,
      Complex.star_def, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal,
      Complex.conj_conj]
    ring
  have hlap_wstar : Δ (fun y ↦ star (w y)) x =
      Complex.I *
        ((Δ V x : ℂ) * vstar x + 2 * gradPair Vℂ vstar x + Vℂ x * Δ vstar x +
          (ϑ : ℂ) * (2 * Δ vstar x * v x * vstar x + Δ v x * (vstar x) ^ 2 +
            2 * gradPair vstar vstar x * v x + 4 * gradPair vstar v x * vstar x)) := by
    let g1 : E → ℂ := fun y ↦ Vℂ y * vstar y
    let g2 : E → ℂ := fun y ↦ (vstar y) ^ 2 * v y
    have h1 : ContDiffAt ℝ 2 g1 x := (hVℂ.mul hvstar).contDiffAt
    have h2 : ContDiffAt ℝ 2 g2 x := ((hvstar.pow 2).mul hv).contDiffAt
    have h2s : ContDiffAt ℝ 2 ((ϑ : ℂ) • g2) x := h2.const_smul (ϑ : ℂ)
    have hsmul0 : Δ (Complex.I • (g1 + (ϑ : ℂ) • g2)) x =
        Complex.I • Δ (g1 + (ϑ : ℂ) • g2) x :=
      InnerProductSpace.laplacian_smul Complex.I (h1.add h2s) (x := x)
    have hadd := h1.laplacian_add h2s (x := x)
    have hsmul1 := InnerProductSpace.laplacian_smul (ϑ : ℂ) h2 (x := x)
    have hstar_eq : (fun y ↦ star (w y)) = Complex.I • (g1 + (ϑ : ℂ) • g2) := by
      ext y
      rw [congr_fun hwstar_fun y]
      simp [g1, g2, smul_eq_mul]
    rw [hstar_eq, hsmul0, smul_eq_mul, hadd, hsmul1, smul_eq_mul]
    dsimp [g1, g2]
    have hVlap : Δ Vℂ x = (Δ V x : ℂ) := laplacian_ofReal hV x
    have hsq_eq : (fun y ↦ vstar y ^ 2 * v y) = fun y ↦ (vstar y * vstar y) * v y := by
      ext y
      simp [sq]
    rw [laplacian_mul hVℂ hvstar x, hsq_eq,
      laplacian_mul (hvstar.mul hvstar) hv x, laplacian_mul hvstar hvstar x,
      gradPair_mul_left hvstar1 hvstar1 v, hVlap]
    ring
  have hgp_cub : ∀ u : E → ℂ, gradPair u (fun y ↦ (v y) ^ 2 * vstar y) x =
      2 * v x * vstar x * gradPair u v x + (v x) ^ 2 * gradPair u vstar x := by
    intro u
    have hsq : (fun y ↦ (v y) ^ 2) = fun y ↦ v y * v y := by
      ext y
      ring
    rw [gradPair_mul_right u hv2 hvstar1, hsq, gradPair_mul_right u hv1 hv1]
    ring
  have hgp_cub_star : ∀ u : E → ℂ, gradPair u (fun y ↦ (vstar y) ^ 2 * v y) x =
      2 * vstar x * v x * gradPair u vstar x + (vstar x) ^ 2 * gradPair u v x := by
    intro u
    have hsq : (fun y ↦ (vstar y) ^ 2) = fun y ↦ vstar y * vstar y := by
      ext y
      ring
    rw [gradPair_mul_right u hvstar2 hv1, hsq, gradPair_mul_right u hvstar1 hvstar1]
    ring
  have hgp_w : ∀ u : E → ℂ, gradPair u w x =
      -Complex.I * (Vℂ x * gradPair u v x + v x * gradPair u Vℂ x +
        (ϑ : ℂ) * (2 * v x * vstar x * gradPair u v x + (v x) ^ 2 * gradPair u vstar x)) := by
    intro u
    have hVv : DifferentiableAt ℝ (fun y ↦ Vℂ y * v y) x := hVℂ1.fun_mul hv1
    have hcub : DifferentiableAt ℝ (fun y ↦ (v y) ^ 2 * vstar y) x := hv2.fun_mul hvstar1
    have hdiff : DifferentiableAt ℝ
        (fun y ↦ Vℂ y * v y + (ϑ : ℂ) * ((v y) ^ 2 * vstar y)) x :=
      hVv.fun_add (hcub.const_mul (ϑ : ℂ))
    rw [hw_fun, gradPair_const_mul_right u (-Complex.I) hdiff,
      gradPair_add_right u hVv (hcub.const_mul (ϑ : ℂ)),
      gradPair_mul_right u hVℂ1 hv1,
      gradPair_const_mul_right u (ϑ : ℂ) hcub,
      hgp_cub u]
  have hgp_wstar : ∀ u : E → ℂ, gradPair u (fun y ↦ star (w y)) x =
      Complex.I * (Vℂ x * gradPair u vstar x + vstar x * gradPair u Vℂ x +
        (ϑ : ℂ) * (2 * vstar x * v x * gradPair u vstar x + (vstar x) ^ 2 * gradPair u v x)) := by
    intro u
    have hVv : DifferentiableAt ℝ (fun y ↦ Vℂ y * vstar y) x := hVℂ1.fun_mul hvstar1
    have hcub : DifferentiableAt ℝ (fun y ↦ (vstar y) ^ 2 * v y) x := hvstar2.fun_mul hv1
    have hdiff : DifferentiableAt ℝ
        (fun y ↦ Vℂ y * vstar y + (ϑ : ℂ) * ((vstar y) ^ 2 * v y)) x :=
      hVv.fun_add (hcub.const_mul (ϑ : ℂ))
    rw [hwstar_fun, gradPair_const_mul_right u Complex.I hdiff,
      gradPair_add_right u hVv (hcub.const_mul (ϑ : ℂ)),
      gradPair_mul_right u hVℂ1 hvstar1,
      gradPair_const_mul_right u (ϑ : ℂ) hcub,
      hgp_cub_star u]
  have hgp_star_star : gradPair vstar vstar x = star (gradPair v v x) :=
    gradPair_star_star hv1 hv1
  have hgp_v_vstar_star : star (gradPair v vstar x) = gradPair vstar v x := by
    have h := gradPair_star_star hv1 hvstar1
    have hvss : (fun y ↦ star (vstar y)) = v := by
      ext y
      simp [vstar]
    rw [hvss] at h
    exact h.symm
  have hgp_Vvstar_star : star (gradPair Vℂ v x) = gradPair Vℂ vstar x := by
    have h := gradPair_star_star hVℂ1 hv1
    have hVss : (fun y ↦ star (Vℂ y)) = Vℂ := by
      ext y
      simp [Vℂ]
    rw [hVss] at h
    exact h.symm
  have hnormSq_v : (Complex.normSq (v x) : ℂ) = v x * vstar x := by
    simp only [vstar, RCLike.star_def, Complex.mul_conj]
  have hre1 : 2 * ((vstar x * Δ v x).re : ℂ) = vstar x * Δ v x + v x * Δ vstar x := by
    rw [complex_two_mul_ofReal_re]
    simp only [vstar, star_mul, laplacian_star, star_star]
    ring
  have hre2 : ((gradPair vstar v x).re : ℂ) = gradPair v vstar x := by
    have h2 := complex_two_mul_ofReal_re (gradPair vstar v x)
    have hstar : star (gradPair vstar v x) = gradPair v vstar x := by
      rw [← hgp_v_vstar_star, star_star]
    rw [hstar] at h2
    conv_rhs at h2 => rw [gradPair_comm vstar v]
    calc
      ((gradPair vstar v x).re : ℂ) = (2 * ((gradPair vstar v x).re : ℂ)) / 2 := by ring
      _ = (gradPair v vstar x + gradPair v vstar x) / 2 := by rw [h2]
      _ = gradPair v vstar x := by ring
  have hre3 : 2 * (((vstar x) ^ 2 * gradPair v v x).re : ℂ) =
      (vstar x) ^ 2 * gradPair v v x + (v x) ^ 2 * star (gradPair v v x) := by
    rw [complex_two_mul_ofReal_re]
    simp only [vstar, star_mul, star_pow, star_star]
    ring
  have hVV : gradPair Vℂ Vℂ x = (gradPair (𝕜 := ℝ) V V x : ℂ) := by
    dsimp [Vℂ]
    exact gradPair_ofReal_ofReal hV1 hV1
  have htilde22 : 2 * ((tildeG₂₂ v x : ℝ) : ℂ) =
      2 * (v x * vstar x) * (vstar x * Δ v x + v x * Δ vstar x + 3 * gradPair v vstar x) +
        ((vstar x) ^ 2 * gradPair v v x + (v x) ^ 2 * star (gradPair v v x)) := by
    simp only [tildeG₂₂_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    change 2 * ((Complex.normSq (v x) : ℂ) *
        (2 * ((vstar x * Δ v x).re : ℂ) + 3 * ((gradPair vstar v x).re : ℂ)) +
      (((vstar x) ^ 2 * gradPair v v x).re : ℂ)) = _
    rw [mul_add, hnormSq_v, hre1, hre2, hre3]
    ring
  have hrhs : iteratedCommutatorGPE V ϑ v x =
      -2 * Complex.I * (gradPair Vℂ Vℂ x - 2 * (ϑ : ℂ) * (v x * vstar x * (Δ V x : ℂ)) -
        (ϑ : ℂ) ^ 2 * (2 * ((tildeG₂₂ v x : ℝ) : ℂ))) * v x := by
    simp only [iteratedCommutatorGPE_def, tildeG₂₁_def, hVV, hnormSq_v, Complex.ofReal_mul]
    ring
  rw [hrhs, htilde22]
  simp only [gateauxOpF₂_def, firstCommutatorGPE_def, gateauxFirstCommutatorGPE_def]
  change star Complex.I * ((Vℂ x) * (-(Δ V x : ℂ) * v x - 2 * gradPair Vℂ v x -
      2 * (ϑ : ℂ) * (Δ vstar x * (v x) ^ 2 + gradPair v v x * vstar x +
        2 * gradPair v vstar x * v x)) +
      2 * (ϑ : ℂ) * vstar x * v x * (-(Δ V x : ℂ) * v x - 2 * gradPair Vℂ v x -
        2 * (ϑ : ℂ) * (Δ vstar x * (v x) ^ 2 + gradPair v v x * vstar x +
          2 * gradPair v vstar x * v x)) +
      (ϑ : ℂ) * (v x) ^ 2 * star (-(Δ V x : ℂ) * v x - 2 * gradPair Vℂ v x -
        2 * (ϑ : ℂ) * (Δ vstar x * (v x) ^ 2 + gradPair v v x * vstar x +
          2 * gradPair v vstar x * v x))) -
    (-(Δ V x : ℂ) * w x - 2 * gradPair Vℂ w x -
      2 * (ϑ : ℂ) * (Δ (fun y ↦ star (w y)) x * (v x) ^ 2 +
        2 * Δ vstar x * v x * w x +
        2 * gradPair v w x * vstar x +
        gradPair v v x * star (w x) +
        2 * (gradPair v (fun y ↦ star (w y)) x + gradPair w vstar x) * v x +
        2 * gradPair v vstar x * w x)) = _
  rw [hlap_wstar, gradPair_comm w vstar, hgp_w Vℂ, hgp_w v, hgp_wstar v, hgp_w vstar,
    gradPair_comm v Vℂ, gradPair_comm vstar Vℂ, gradPair_comm vstar v, hgp_star_star]
  have hw_eval : w x = -Complex.I * (Vℂ x * v x + (ϑ : ℂ) * ((v x) ^ 2 * vstar x)) := by
    rw [hw_fun]
  rw [hw_eval]
  have hstar_vstar : star (vstar x) = v x := star_star (v x)
  have hstar_Vℂ : star (Vℂ x) = Vℂ x := by simp [Vℂ]
  have hstar_v : star (v x) = vstar x := rfl
  have hstarI : star Complex.I = -Complex.I := by apply Complex.ext <;> simp
  have hlap_vstar_star : star (Δ vstar x) = Δ v x := by
    simp only [vstar, laplacian_star, star_star]
  rw [hstarI]
  simp only [star_sub, star_add, star_mul, star_neg, star_pow, star_ofNat,
    hstar_vstar, hstar_Vℂ, hstar_v, hlap_vstar_star, hgp_Vvstar_star, hgp_v_vstar_star,
    Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
  rw [gradPair_comm vstar v]
  ring

/-- Linear potential limit $\vartheta = 0$ of `iteratedCommutatorGPE` (line 526). -/
theorem iteratedCommutatorGPE_zero (V : E → ℝ) (v : E → ℂ) (x : E) :
    iteratedCommutatorGPE V 0 v x = -2 * Complex.I * (gradPair (𝕜 := ℝ) V V x : ℂ) * v x := by
  simp [iteratedCommutatorGPE_def]

end IteratedCommutatorGPESection

end Papers.arxiv_2310_08969
