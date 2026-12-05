module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth L. Mansfield, "On discrete
   analogues of potential vorticity for variational shallow water systems", arXiv:2304.10913,
   https://arxiv.org/abs/2304.10913v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# $(p+1)$-Dimensional Conservation, $(2+1)$-Dimensional Noether Identity, and Particle Relabelling

Formalization of Remark 2.1, Example 2.4, and the
particle relabelling invariance and invariant spatial operators from
Section 2.1 of Elizabeth L. Mansfield, *On discrete analogues of potential vorticity for variational
shallow water systems* (`arXiv:2304.10913`):

1. **General $(p+1)$-dimensional box conservation law (Remark 2.1, lines 198–219)**:
   Integrating $\partial_t A_0 + \mathrm{div}\,\mathbf{A} = 0$ over a rectangular spatial box
   $[l, u] \subset \mathbb{R}^p$ via differentiation under the integral sign and the divergence
   theorem yields
   $\frac{\mathrm{d}}{\mathrm{d}t}\int_{[l,u]} A_0 + \sum_i \text{(boundary face fluxes)} = 0$.
2. **$(2+1)$-dimensional Noether identity (`\label{SWWone}`,
   lines 223–247)**:
   First-order jet partials on $(a, b, t, x, y, x_a, x_b, x_t, y_a, y_b, y_t)$, Euler–Lagrange
   operators $E^x, E^y$, characteristics $Q^x, Q^y$, conserved flux $(A^a, A^b, A^t)$, derivation
   of the repaired infinitesimal criterion (including $+ L(D_a \xi + D_b \tau + D_t \chi)$) from a
   one-parameter transformation family, Noether's identity via Clairaut symmetry of mixed partials,
   and conservation on solutions.
3. **Particle relabelling invariance and invariant operators (`\label{invDiffOps}`,
   lines 266–278)**:
   Invariance of $\Delta = x_a y_b - x_b y_a$ under area-preserving coordinate relabelling
   $A_a B_b - A_b B_a = 1$, chain-rule compatibility of the invariant spatial operators
   $\partial_x^{\mathrm{inv}}$ and $\partial_y^{\mathrm{inv}}$, and non-commutation with
   $\partial_t$ witnessed on an explicit time-dependent flow.

## Main declarations

* `Papers.arxiv_2304_10913.p_dim_stokes_conservation`.
* `Papers.arxiv_2304_10913.eulerLagrange3DX`, `Papers.arxiv_2304_10913.eulerLagrange3DY`,
  `Papers.arxiv_2304_10913.noetherCrit3D`,
  `Papers.arxiv_2304_10913.hasDerivAt_prolongation3D_at_zero`,
  `Papers.arxiv_2304_10913.hasDerivAt_oneParam_lag3D_at_zero`,
  `Papers.arxiv_2304_10913.noether_identity_3D`,
  `Papers.arxiv_2304_10913.noether_conservation_3D`.
* `Papers.arxiv_2304_10913.jacDelta`,
  `Papers.arxiv_2304_10913.jacDelta_relabelling_invariant`,
  `Papers.arxiv_2304_10913.invDerivX`, `Papers.arxiv_2304_10913.invDerivY`,
  `Papers.arxiv_2304_10913.invDeriv_comp`,
  `Papers.arxiv_2304_10913.invDeriv_relabelling_invariant`,
  `Papers.arxiv_2304_10913.commutator_dt_invDerivX`,
  `Papers.arxiv_2304_10913.commutator_dt_invDerivY`.

## Source correspondence

* `PotVortPrePr-FEMv2.tex`:
  * Lines 198–219 (Remark 2.1): `p_dim_stokes_conservation`, `p_dim_stokes_conservation_witness`.
  * Lines 223–247: `hasDerivAt_prolongation3D_at_zero`,
    `hasDerivAt_oneParam_lag3D_at_zero`, `noether_identity_3D`, `noether_conservation_3D`,
    `noether_conservation_3D_wave_witness`.
  * Lines 266–278: `jacDelta`, `jacDelta_relabelling_invariant`,
    `invDerivX`, `invDerivY`, `invDeriv_comp`, `invDeriv_relabelling_invariant`,
    `commutator_dt_invDerivX`, `commutator_dt_invDerivY`,
    `commutator_dt_invDeriv_nonzero_witness`.

## Formalization Notes

* Lines 227–228 (`PotVortPrePr-FEMv2.tex`): the infinitesimal criterion omits the volume-form
  divergence term $+ L (D_a \xi + D_b \tau + D_t \chi)$, which is required for the rearrangement
  into Equation. Restored in `noetherCrit3D`; a formal counterexample
  appears in `Papers/arxiv_2304_10913/Errata.lean`.
-/

public section

namespace Papers.arxiv_2304_10913

open Filter MeasureTheory Real Set Topology

/-! ### 1. General $(p+1)$-Dimensional Box Conservation Law (Remark 2.1, L198–219) -/

section BoxConservation

/-- **General $(p+1)$-dimensional Stokes/divergence conservation law on a rectangular box**
(Remark 2.1, L198–219): on `EuclideanSpace ℝ (Fin (n + 1))` over the spatial box `Set.Icc l u`,
if `∂_t A₀ + ∑ i, ∂_{x_i} A_i = 0` pointwise on `Set.Icc l u` at time `t₀`, then the time
derivative of `∫ z in Set.Icc l u, A₀ t z` plus the net outward boundary flux across the `2(n+1)`
faces of `[l, u]` vanishes. -/
theorem p_dim_stokes_conservation {n : ℕ}
    {A0 : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ}
    {A : ℝ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    {l u : EuclideanSpace ℝ (Fin (n + 1))} {t₀ : ℝ}
    {U : Set ℝ} {V : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hle : l ≤ u) (hU_open : IsOpen U) (ht₀U : t₀ ∈ U)
    (hV_open : IsOpen V) (hIccV : Icc l u ⊆ V)
    (hA0 : ContDiffOn ℝ 1 A0.uncurry (U ×ˢ Icc l u))
    (hA : ContDiffOn ℝ 1 (A t₀) V)
    (hpde : ∀ z ∈ Icc l u,
      deriv (fun t ↦ A0 t z) t₀ +
        ∑ i : Fin (n + 1), fderiv ℝ (A t₀) z (EuclideanSpace.single i 1) i = 0) :
    let e := EuclideanSpace.equiv (Fin (n + 1)) ℝ
    deriv (fun t ↦ ∫ z in Icc l u, A0 t z) t₀ +
      ∑ i : Fin (n + 1),
        ((∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A t₀ (e.symm (i.insertNth (e u i) y)) i) -
          ∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A t₀ (e.symm (i.insertNth (e l i) y)) i) = 0 := by
  intro e
  have hpre : e ⁻¹' Icc (e l) (e u) = Icc l u := by ext z; rfl
  have hcomp : IsCompact (Icc l u) := by
    rw [← hpre]; exact e.toHomeomorph.isCompact_preimage.mpr isCompact_Icc
  have hfderiv_int : HasFDerivAt (fun t ↦ ∫ z in Icc l u, A0 t z)
      (∫ z in Icc l u, fderiv ℝ (fun s ↦ A0 s z) t₀) t₀ :=
    hasFDerivAt_integral_of_contDiffOn (hU_open.mem_nhds ht₀U) hcomp
      hcomp.measure_lt_top.ne Subset.rfl hA0
  have hderiv_int : deriv (fun t ↦ ∫ z in Icc l u, A0 t z) t₀ =
      ∫ z in Icc l u, deriv (fun t ↦ A0 t z) t₀ := by
    rw [← fderiv_apply_one_eq_deriv, hfderiv_int.fderiv, ContinuousLinearMap.integral_apply]
    · simp
    · exact ((hA0.fderiv_left hU_open (n := 0)).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨ht₀U, hz⟩).integrableOn_compact hcomp
  let f : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun i z ↦ A t₀ z i
  let f' : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) →
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    fun i z ↦ (EuclideanSpace.proj i).comp (fderiv ℝ (A t₀) z)
  have hf_cont : ∀ i, ContinuousOn (f i) (Icc l u) := fun i ↦
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hA.continuousOn.mono hIccV)
  have hf_deriv : ∀ z ∈ interior (Icc l u) \ (∅ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ i, HasFDerivAt (f i) (f' i z) z := by
    intro z hz i
    have hzV : z ∈ V := hIccV (interior_subset hz.1)
    exact (EuclideanSpace.proj i).hasFDerivAt.comp z
      ((hA.differentiableOn one_ne_zero z hzV).differentiableAt (hV_open.mem_nhds hzV)).hasFDerivAt
  let divA : EuclideanSpace ℝ (Fin (n + 1)) → ℝ :=
    fun z ↦ ∑ i : Fin (n + 1), fderiv ℝ (A t₀) z (EuclideanSpace.single i 1) i
  have hdivA_cont : ContinuousOn divA (Icc l u) := by
    have h1 : ContinuousOn (fderiv ℝ (A t₀)) V := hA.continuousOn_fderiv_of_isOpen hV_open le_rfl
    have hterm : ∀ i : Fin (n + 1),
        ContinuousOn (fun z ↦ fderiv ℝ (A t₀) z (EuclideanSpace.single i 1) i) (Icc l u) := fun i ↦
      ((EuclideanSpace.proj i).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (n + 1)))
          (EuclideanSpace.single i 1)).continuous.comp_continuousOn h1)).mono hIccV
    fun_prop
  have hdivA_int : IntegrableOn divA (Icc l u) := hdivA_cont.integrableOn_compact hcomp
  have hdiv_thm := integral_divergence_of_hasFDerivAt_off_countable_of_equiv e
    (fun _ _ ↦ Iff.rfl) (PiLp.volume_preserving_ofLp (Fin (n + 1)))
    f f' ∅ countable_empty l u hle hf_cont hf_deriv divA (fun _ ↦ rfl) hdivA_int
  have hdtA0_int : IntegrableOn (fun z ↦ deriv (fun t ↦ A0 t z) t₀) (Icc l u) :=
    hdivA_int.neg.congr_fun (fun z hz ↦ by have h := hpde z hz; dsimp [divA]; linarith)
      measurableSet_Icc
  rw [hderiv_int, ← hdiv_thm, ← integral_add hdtA0_int hdivA_int,
    setIntegral_congr_fun measurableSet_Icc (fun z hz ↦ hpde z hz)]
  simp

/-- **Joint Non-Vacuity Witness for `p_dim_stokes_conservation`** (Remark 2.1, L198–219):
on the 2D spatial box `[0, 1]^2` at `t₀ = 0` with `A₀(t, z) = t * (z 0 + z 1)` and
`A(t, z) = (-(z 0)^2 / 2, -(z 1)^2 / 2)`, `∂_t A₀ + div A = 0` holds pointwise, the time
derivative of the box integral equals `1`, and the net outward boundary flux equals `-1`. -/
theorem p_dim_stokes_conservation_witness :
    let l : EuclideanSpace ℝ (Fin 2) := 0
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let A0 : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun t z ↦ t * (z 0 + z 1)
    let A : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ z ↦ WithLp.toLp 2 ![-(z 0 ^ 2 / 2), -(z 1 ^ 2 / 2)]
    let e := EuclideanSpace.equiv (Fin 2) ℝ
    (∀ z ∈ Icc l u, deriv (fun t ↦ A0 t z) 0 +
      ∑ i : Fin 2, fderiv ℝ (A 0) z (EuclideanSpace.single i 1) i = 0) ∧
    deriv (fun t ↦ ∫ z in Icc l u, A0 t z) 0 +
      ∑ i : Fin 2,
        ((∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A 0 (e.symm (i.insertNth (e u i) y)) i) -
          ∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A 0 (e.symm (i.insertNth (e l i) y)) i) = 0 ∧
    deriv (fun t ↦ ∫ z in Icc l u, A0 t z) 0 = 1 ∧
    ∑ i : Fin 2,
      ((∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
          A 0 (e.symm (i.insertNth (e u i) y)) i) -
        ∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
          A 0 (e.symm (i.insertNth (e l i) y)) i) = -1 := by
  intro l u A0 A e
  have hle : l ≤ u := fun i ↦ by fin_cases i <;> simp [l, u]
  have hA0_sm : ContDiff ℝ 1 A0.uncurry := by
    have heq : A0.uncurry = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        p.1 * ((EuclideanSpace.proj (0 : Fin 2) p.2) +
          EuclideanSpace.proj (1 : Fin 2) p.2) := rfl
    rw [heq]
    exact contDiff_fst.mul
      (((EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd).add
        ((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd))
  have hA_eq : A 0 = fun z : EuclideanSpace ℝ (Fin 2) ↦
      (-(z 0 ^ 2 / 2)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-(z 1 ^ 2 / 2)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [A]
  have hA_sm : ContDiff ℝ 1 (A 0) := by
    rw [hA_eq]
    have h0 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 0 ^ 2 / 2)) :=
      (((EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).div_const 2).neg
    have h1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(z 1 ^ 2 / 2)) :=
      (((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2).div_const 2).neg
    exact (h0.smul contDiff_const).add (h1.smul contDiff_const)
  have hA_fd : ∀ z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (A 0)
        (((-(z 0) • (EuclideanSpace.proj (0 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))) +
          ((-(z 1) • (EuclideanSpace.proj (1 : Fin 2) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).smulRight
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))) z := fun z ↦ by
    have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -(w 0 ^ 2 / 2))
        (-(z 0) • (EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
          (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
        (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      have hr := ((hp0.pow 2).mul_const (2 : ℝ)⁻¹).neg
      refine (hr.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [two_smul, smul_eq_mul]; ring
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ -(w 1 ^ 2 / 2))
        (-(z 1) • (EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) z := by
      have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
          (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) z :=
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt
      have hr := ((hp1.pow 2).mul_const (2 : ℝ)⁻¹).neg
      refine (hr.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        simp [div_eq_mul_inv])).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [two_smul, smul_eq_mul]; ring
    have hs := (hd0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (hd1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [hA_eq, Pi.add_apply])
  have hpde : ∀ z ∈ Icc l u, deriv (fun t ↦ A0 t z) 0 +
      ∑ i : Fin 2, fderiv ℝ (A 0) z (EuclideanSpace.single i 1) i = 0 := fun z _ ↦ by
    have hdt : deriv (fun t ↦ A0 t z) 0 = z 0 + z 1 := by
      have hd : HasDerivAt (fun t ↦ t * (z 0 + z 1)) (1 * (z 0 + z 1)) 0 :=
        (hasDerivAt_id (0 : ℝ)).mul_const (z 0 + z 1)
      exact hd.deriv.trans (one_mul _)
    rw [hdt, (hA_fd z).fderiv, Fin.sum_univ_two]
    simp [add_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single]
    ring
  have hstokes := p_dim_stokes_conservation hle isOpen_univ (mem_univ 0) isOpen_univ
    (subset_univ _) hA0_sm.contDiffOn hA_sm.contDiffOn hpde
  have hflux : ∑ i : Fin 2,
      ((∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
          A 0 (e.symm (i.insertNth (e u i) y)) i) -
        ∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
          A 0 (e.symm (i.insertNth (e l i) y)) i) = -1 := by
    have hvol : ∀ i : Fin 2,
        volume (Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove)) = 1 := fun i ↦ by
      have hpi : Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove) =
          Set.univ.pi fun _ : Fin 1 ↦ Icc (0 : ℝ) 1 := by
        ext y; simp only [Set.mem_Icc, Set.mem_univ_pi]
        constructor
        · intro ⟨h1, h2⟩ j
          have hj0 := h1 j; have hj1 := h2 j
          fin_cases i <;> fin_cases j <;> simp_all [l, u, e]
        · intro h
          refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
            (have h' := h j; fin_cases i <;> fin_cases j <;> simp_all [l, u, e])
      rw [hpi, MeasureTheory.volume_pi_pi]
      simp [Real.volume_Icc]
    have htop : ∀ (i : Fin 2) (y : Fin 1 → ℝ),
        A 0 (e.symm (i.insertNth (e u i) y)) i = -(1 / 2 : ℝ) := fun i y ↦ by
      fin_cases i <;> simp [A, u, e, Fin.insertNth]
    have hbot : ∀ (i : Fin 2) (y : Fin 1 → ℝ),
        A 0 (e.symm (i.insertNth (e l i) y)) i = 0 := fun i y ↦ by
      fin_cases i <;> simp [A, l, e, Fin.insertNth]
    have hterm : ∀ i : Fin 2,
        ((∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A 0 (e.symm (i.insertNth (e u i) y)) i) -
          ∫ y in Icc (e l ∘ i.succAbove) (e u ∘ i.succAbove),
            A 0 (e.symm (i.insertNth (e l i) y)) i) = -(1 / 2 : ℝ) := fun i ↦ by
      rw [setIntegral_congr_fun measurableSet_Icc (fun y _ ↦ htop i y),
        setIntegral_congr_fun measurableSet_Icc (fun y _ ↦ hbot i y),
        setIntegral_const, setIntegral_const, Measure.real, hvol i]
      simp
    rw [Fin.sum_univ_two, hterm 0, hterm 1]
    norm_num
  dsimp only [e] at hstokes hflux ⊢
  exact ⟨hpde, hstokes, by linarith, hflux⟩

end BoxConservation

/-! ### 2. $(2+1)$-Dimensional Noether Identity -/

section Noether3D

/-- Directional derivative `D_v f(p)` on `(a, b, t) : ℝ × ℝ × ℝ`. -/
noncomputable def dirDeriv3D (f : ℝ × ℝ × ℝ → ℝ) (v p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p v
/-- Partial derivative `∂f/∂a` on `(a, b, t) : ℝ × ℝ × ℝ`. -/
noncomputable def pdA (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (1, 0, 0)
/-- Partial derivative `∂f/∂b` on `(a, b, t) : ℝ × ℝ × ℝ`. -/
noncomputable def pdB (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 1, 0)
/-- Partial derivative `∂f/∂t` on `(a, b, t) : ℝ × ℝ × ℝ`. -/
noncomputable def pdT (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ := fderiv ℝ f p (0, 0, 1)

lemma dirDeriv3D_def (f : ℝ × ℝ × ℝ → ℝ) (v p : ℝ × ℝ × ℝ) :
    dirDeriv3D f v p = fderiv ℝ f p v := by rfl
lemma pdA_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : pdA f p = fderiv ℝ f p (1, 0, 0) := by rfl
lemma pdB_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : pdB f p = fderiv ℝ f p (0, 1, 0) := by rfl
lemma pdT_def (f : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : pdT f p = fderiv ℝ f p (0, 0, 1) := by rfl

lemma hasFDerivAt_dirDeriv3D {f : ℝ × ℝ × ℝ → ℝ} (v : ℝ × ℝ × ℝ) {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) :
    HasFDerivAt (dirDeriv3D f v)
      ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ f) p)) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
    ((hf.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero).hasFDerivAt

lemma diffAt_dirDeriv3D {f : ℝ × ℝ × ℝ → ℝ} (v : ℝ × ℝ × ℝ) {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) : DifferentiableAt ℝ (dirDeriv3D f v) p :=
  (hasFDerivAt_dirDeriv3D v hf).differentiableAt

lemma contDiffAt_dirDeriv3D {n : ℕ} {f : ℝ × ℝ × ℝ → ℝ} (v : ℝ × ℝ × ℝ) {p : ℝ × ℝ × ℝ}
    (hf : ContDiffAt ℝ (n + 1 : ℕ) f p) : ContDiffAt ℝ n (dirDeriv3D f v) p :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp p (hf.fderiv_right (by norm_cast))

lemma dirDeriv3D_comm {f : ℝ × ℝ × ℝ → ℝ} {v w p : ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    dirDeriv3D (dirDeriv3D f w) v p = dirDeriv3D (dirDeriv3D f v) w p := by
  rw [dirDeriv3D_def, (hasFDerivAt_dirDeriv3D w hf).fderiv,
    dirDeriv3D_def, (hasFDerivAt_dirDeriv3D v hf).fderiv]
  exact (hf.isSymmSndFDerivAt (by simp)) v w

lemma pdA_comm_pdB {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    pdA (pdB f) p = pdB (pdA f) p := dirDeriv3D_comm hf
lemma pdA_comm_pdT {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    pdA (pdT f) p = pdT (pdA f) p := dirDeriv3D_comm hf
lemma pdB_comm_pdT {f : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    pdB (pdT f) p = pdT (pdB f) p := dirDeriv3D_comm hf

lemma dirDeriv3D_eq_of_hasFDerivAt {f : ℝ × ℝ × ℝ → ℝ} {f' : ℝ × ℝ × ℝ →L[ℝ] ℝ} {v p : ℝ × ℝ × ℝ}
    (hf : HasFDerivAt f f' p) : dirDeriv3D f v p = f' v := by
  rw [dirDeriv3D_def, hf.fderiv]

lemma dirDeriv3D_neg {f : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f p) :
    dirDeriv3D (fun q ↦ -f q) v p = -dirDeriv3D f v p := by
  refine (dirDeriv3D_eq_of_hasFDerivAt hf.hasFDerivAt.neg).trans ?_
  rw [neg_apply, dirDeriv3D_def]

lemma dirDeriv3D_add {f g : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv3D (fun q ↦ f q + g q) v p = dirDeriv3D f v p + dirDeriv3D g v p := by
  refine (dirDeriv3D_eq_of_hasFDerivAt (hf.hasFDerivAt.add hg.hasFDerivAt)).trans ?_
  rw [add_apply, dirDeriv3D_def, dirDeriv3D_def]

lemma dirDeriv3D_sub {f g : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv3D (fun q ↦ f q - g q) v p = dirDeriv3D f v p - dirDeriv3D g v p := by
  refine (dirDeriv3D_eq_of_hasFDerivAt (hf.hasFDerivAt.sub hg.hasFDerivAt)).trans ?_
  rw [sub_apply, dirDeriv3D_def, dirDeriv3D_def]

lemma dirDeriv3D_mul {f g : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dirDeriv3D (fun q ↦ f q * g q) v p = dirDeriv3D f v p * g p + f p * dirDeriv3D g v p := by
  refine (dirDeriv3D_eq_of_hasFDerivAt (hf.hasFDerivAt.mul hg.hasFDerivAt)).trans ?_
  simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]
  ring

/-- First-order 3D shallow-water Lagrangian jet argument type:
`((a, b, t), (x, y), (x_a, x_b, x_t), (y_a, y_b, y_t))`. -/
abbrev Jet3DSpace := (ℝ × ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)

/-- Partial derivative `∂L/∂a` of a first-order 3D Lagrangian. -/
noncomputable def swPartialA (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((1, 0, 0), (0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂b` of a first-order 3D Lagrangian. -/
noncomputable def swPartialB (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 1, 0), (0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂t` of a first-order 3D Lagrangian. -/
noncomputable def swPartialT (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 1), (0, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x` of a first-order 3D Lagrangian. -/
noncomputable def swPartialX (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (1, 0), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂y` of a first-order 3D Lagrangian. -/
noncomputable def swPartialY (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 1), (0, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_a` of a first-order 3D Lagrangian. -/
noncomputable def swPartialXa (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (1, 0, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_b` of a first-order 3D Lagrangian. -/
noncomputable def swPartialXb (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 1, 0), (0, 0, 0))
/-- Partial derivative `∂L/∂x_t` of a first-order 3D Lagrangian. -/
noncomputable def swPartialXt (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 1), (0, 0, 0))
/-- Partial derivative `∂L/∂y_a` of a first-order 3D Lagrangian. -/
noncomputable def swPartialYa (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (1, 0, 0))
/-- Partial derivative `∂L/∂y_b` of a first-order 3D Lagrangian. -/
noncomputable def swPartialYb (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (0, 1, 0))
/-- Partial derivative `∂L/∂y_t` of a first-order 3D Lagrangian. -/
noncomputable def swPartialYt (L : Jet3DSpace → ℝ) (q : Jet3DSpace) : ℝ :=
  fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (0, 0, 1))
/-- First-order jet evaluation `j¹(x, y)(a, b, t)`. -/
noncomputable def jet3D (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : Jet3DSpace :=
  (p, (x p, y p), (pdA x p, pdB x p, pdT x p), (pdA y p, pdB y p, pdT y p))

lemma swPartialA_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialA L q = fderiv ℝ L q ((1, 0, 0), (0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialB_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialB L q = fderiv ℝ L q ((0, 1, 0), (0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialT_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialT L q = fderiv ℝ L q ((0, 0, 1), (0, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialX_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialX L q = fderiv ℝ L q ((0, 0, 0), (1, 0), (0, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialY_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialY L q = fderiv ℝ L q ((0, 0, 0), (0, 1), (0, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialXa_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialXa L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (1, 0, 0), (0, 0, 0)) := by rfl
lemma swPartialXb_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialXb L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 1, 0), (0, 0, 0)) := by rfl
lemma swPartialXt_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialXt L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 1), (0, 0, 0)) := by rfl
lemma swPartialYa_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialYa L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (1, 0, 0)) := by rfl
lemma swPartialYb_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialYb L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (0, 1, 0)) := by rfl
lemma swPartialYt_def (L : Jet3DSpace → ℝ) (q : Jet3DSpace) :
    swPartialYt L q = fderiv ℝ L q ((0, 0, 0), (0, 0), (0, 0, 0), (0, 0, 1)) := by rfl
lemma jet3D_def (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jet3D x y p = (p, (x p, y p), (pdA x p, pdB x p, pdT x p), (pdA y p, pdB y p, pdT y p)) := by
  rfl

/-- Euler–Lagrange operator `E^x(L)` with respect to `x`. -/
noncomputable def eulerLagrange3DX (L : Jet3DSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  swPartialX L (jet3D x y p) - pdA (fun q ↦ swPartialXa L (jet3D x y q)) p -
    pdB (fun q ↦ swPartialXb L (jet3D x y q)) p - pdT (fun q ↦ swPartialXt L (jet3D x y q)) p

/-- Euler–Lagrange operator `E^y(L)` with respect to `y`. -/
noncomputable def eulerLagrange3DY (L : Jet3DSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  swPartialY L (jet3D x y p) - pdA (fun q ↦ swPartialYa L (jet3D x y q)) p -
    pdB (fun q ↦ swPartialYb L (jet3D x y q)) p - pdT (fun q ↦ swPartialYt L (jet3D x y q)) p

/-- Characteristic `Q^x = φ^x - x_a ξ - x_b τ - x_t χ`. -/
noncomputable def char3DX (ξ τ χ φx x : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  φx p - pdA x p * ξ p - pdB x p * τ p - pdT x p * χ p

/-- Characteristic `Q^y = φ^y - y_a ξ - y_b τ - y_t χ`. -/
noncomputable def char3DY (ξ τ χ φy y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  φy p - pdA y p * ξ p - pdB y p * τ p - pdT y p * χ p

/-- Conserved flux component `A^a = L ξ + L_{xa} Q^x + L_{ya} Q^y`. -/
noncomputable def flux3DA (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  L (jet3D x y p) * ξ p + swPartialXa L (jet3D x y p) * char3DX ξ τ χ φx x p +
    swPartialYa L (jet3D x y p) * char3DY ξ τ χ φy y p

/-- Conserved flux component `A^b = L τ + L_{xb} Q^x + L_{yb} Q^y`. -/
noncomputable def flux3DB (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  L (jet3D x y p) * τ p + swPartialXb L (jet3D x y p) * char3DX ξ τ χ φx x p +
    swPartialYb L (jet3D x y p) * char3DY ξ τ χ φy y p

/-- Conserved density/flux component `A^t = L χ + L_{xt} Q^x + L_{yt} Q^y`. -/
noncomputable def flux3DT (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  L (jet3D x y p) * χ p + swPartialXt L (jet3D x y p) * char3DX ξ τ χ φx x p +
    swPartialYt L (jet3D x y p) * char3DY ξ τ χ φy y p

/-- Repaired $(2+1)$-dimensional infinitesimal criterion of invariance, restoring the
volume-form divergence term `+ L * (D_a ξ + D_b τ + D_t χ)` omitted in L227–228. -/
noncomputable def noetherCrit3D (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × ℝ) : ℝ :=
  swPartialA L (jet3D x y p) * ξ p + swPartialB L (jet3D x y p) * τ p +
    swPartialT L (jet3D x y p) * χ p + swPartialX L (jet3D x y p) * φx p +
    swPartialY L (jet3D x y p) * φy p +
    swPartialXa L (jet3D x y p) *
      (pdA φx p - pdA x p * pdA ξ p - pdB x p * pdA τ p - pdT x p * pdA χ p) +
    swPartialXb L (jet3D x y p) *
      (pdB φx p - pdA x p * pdB ξ p - pdB x p * pdB τ p - pdT x p * pdB χ p) +
    swPartialXt L (jet3D x y p) *
      (pdT φx p - pdA x p * pdT ξ p - pdB x p * pdT τ p - pdT x p * pdT χ p) +
    swPartialYa L (jet3D x y p) *
      (pdA φy p - pdA y p * pdA ξ p - pdB y p * pdA τ p - pdT y p * pdA χ p) +
    swPartialYb L (jet3D x y p) *
      (pdB φy p - pdA y p * pdB ξ p - pdB y p * pdB τ p - pdT y p * pdB χ p) +
    swPartialYt L (jet3D x y p) *
      (pdT φy p - pdA y p * pdT ξ p - pdB y p * pdT τ p - pdT y p * pdT χ p) +
    L (jet3D x y p) * (pdA ξ p + pdB τ p + pdT χ p)

lemma eulerLagrange3DX_def (L : Jet3DSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3DX L x y p = swPartialX L (jet3D x y p) -
      pdA (fun q ↦ swPartialXa L (jet3D x y q)) p -
      pdB (fun q ↦ swPartialXb L (jet3D x y q)) p -
      pdT (fun q ↦ swPartialXt L (jet3D x y q)) p := by rfl
lemma eulerLagrange3DY_def (L : Jet3DSpace → ℝ) (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    eulerLagrange3DY L x y p = swPartialY L (jet3D x y p) -
      pdA (fun q ↦ swPartialYa L (jet3D x y q)) p -
      pdB (fun q ↦ swPartialYb L (jet3D x y q)) p -
      pdT (fun q ↦ swPartialYt L (jet3D x y q)) p := by rfl
lemma char3DX_def (ξ τ χ φx x : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    char3DX ξ τ χ φx x p = φx p - pdA x p * ξ p - pdB x p * τ p - pdT x p * χ p := by rfl
lemma char3DY_def (ξ τ χ φy y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    char3DY ξ τ χ φy y p = φy p - pdA y p * ξ p - pdB y p * τ p - pdT y p * χ p := by rfl
lemma flux3DA_def (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    flux3DA L ξ τ χ φx φy x y p = L (jet3D x y p) * ξ p +
      swPartialXa L (jet3D x y p) * char3DX ξ τ χ φx x p +
      swPartialYa L (jet3D x y p) * char3DY ξ τ χ φy y p := by rfl
lemma flux3DB_def (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    flux3DB L ξ τ χ φx φy x y p = L (jet3D x y p) * τ p +
      swPartialXb L (jet3D x y p) * char3DX ξ τ χ φx x p +
      swPartialYb L (jet3D x y p) * char3DY ξ τ χ φy y p := by rfl
lemma flux3DT_def (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    flux3DT L ξ τ χ φx φy x y p = L (jet3D x y p) * χ p +
      swPartialXt L (jet3D x y p) * char3DX ξ τ χ φx x p +
      swPartialYt L (jet3D x y p) * char3DY ξ τ χ φy y p := by rfl
lemma noetherCrit3D_def (L : Jet3DSpace → ℝ) (ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    noetherCrit3D L ξ τ χ φx φy x y p =
      swPartialA L (jet3D x y p) * ξ p + swPartialB L (jet3D x y p) * τ p +
      swPartialT L (jet3D x y p) * χ p + swPartialX L (jet3D x y p) * φx p +
      swPartialY L (jet3D x y p) * φy p +
      swPartialXa L (jet3D x y p) *
        (pdA φx p - pdA x p * pdA ξ p - pdB x p * pdA τ p - pdT x p * pdA χ p) +
      swPartialXb L (jet3D x y p) *
        (pdB φx p - pdA x p * pdB ξ p - pdB x p * pdB τ p - pdT x p * pdB χ p) +
      swPartialXt L (jet3D x y p) *
        (pdT φx p - pdA x p * pdT ξ p - pdB x p * pdT τ p - pdT x p * pdT χ p) +
      swPartialYa L (jet3D x y p) *
        (pdA φy p - pdA y p * pdA ξ p - pdB y p * pdA τ p - pdT y p * pdA χ p) +
      swPartialYb L (jet3D x y p) *
        (pdB φy p - pdA y p * pdB ξ p - pdB y p * pdB τ p - pdT y p * pdB χ p) +
      swPartialYt L (jet3D x y p) *
        (pdT φy p - pdA y p * pdT ξ p - pdB y p * pdT τ p - pdT y p * pdT χ p) +
      L (jet3D x y p) * (pdA ξ p + pdB τ p + pdT χ p) := by rfl

lemma hasFDerivAt_projA (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
  hasFDerivAt_fst
lemma hasFDerivAt_projB (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))
lemma hasFDerivAt_projT (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ × ℝ ↦ q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).comp p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ))

private lemma id_dirDeriv_a (v p : ℝ × ℝ × ℝ) : dirDeriv3D (fun q ↦ q.1) v p = v.1 := by
  simp [dirDeriv3D_def, (hasFDerivAt_projA p).fderiv]
private lemma id_dirDeriv_b (v p : ℝ × ℝ × ℝ) : dirDeriv3D (fun q ↦ q.2.1) v p = v.2.1 := by
  simp [dirDeriv3D_def, (hasFDerivAt_projB p).fderiv]
private lemma id_dirDeriv_t (v p : ℝ × ℝ × ℝ) : dirDeriv3D (fun q ↦ q.2.2) v p = v.2.2 := by
  simp [dirDeriv3D_def, (hasFDerivAt_projT p).fderiv]

private lemma fderiv_jet3D_apply (L : Jet3DSpace → ℝ) (q w : Jet3DSpace) :
    fderiv ℝ L q w =
      swPartialA L q * w.1.1 + swPartialB L q * w.1.2.1 + swPartialT L q * w.1.2.2 +
      swPartialX L q * w.2.1.1 + swPartialY L q * w.2.1.2 +
      swPartialXa L q * w.2.2.1.1 + swPartialXb L q * w.2.2.1.2.1 +
      swPartialXt L q * w.2.2.1.2.2 + swPartialYa L q * w.2.2.2.1 +
      swPartialYb L q * w.2.2.2.2.1 + swPartialYt L q * w.2.2.2.2.2 := by
  have hw : w = w.1.1 • ((1, 0, 0), (0, 0), (0, 0, 0), (0, 0, 0)) +
      w.1.2.1 • ((0, 1, 0), (0, 0), (0, 0, 0), (0, 0, 0)) +
      w.1.2.2 • ((0, 0, 1), (0, 0), (0, 0, 0), (0, 0, 0)) +
      w.2.1.1 • ((0, 0, 0), (1, 0), (0, 0, 0), (0, 0, 0)) +
      w.2.1.2 • ((0, 0, 0), (0, 1), (0, 0, 0), (0, 0, 0)) +
      w.2.2.1.1 • ((0, 0, 0), (0, 0), (1, 0, 0), (0, 0, 0)) +
      w.2.2.1.2.1 • ((0, 0, 0), (0, 0), (0, 1, 0), (0, 0, 0)) +
      w.2.2.1.2.2 • ((0, 0, 0), (0, 0), (0, 0, 1), (0, 0, 0)) +
      w.2.2.2.1 • ((0, 0, 0), (0, 0), (0, 0, 0), (1, 0, 0)) +
      w.2.2.2.2.1 • ((0, 0, 0), (0, 0), (0, 0, 0), (0, 1, 0)) +
      w.2.2.2.2.2 • ((0, 0, 0), (0, 0), (0, 0, 0), (0, 0, 1)) := by ext <;> simp
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul, swPartialA_def, swPartialB_def, swPartialT_def,
    swPartialX_def, swPartialY_def, swPartialXa_def, swPartialXb_def, swPartialXt_def,
    swPartialYa_def, swPartialYb_def, swPartialYt_def]
  ring

private lemma hasDerivAt_prolongation_dir_at_zero {u : ℝ × ℝ × ℝ → ℝ}
    {aTilde bTilde tTilde uTilde : ℝ → ℝ × ℝ × ℝ → ℝ} {uaTilde ubTilde utTilde : ℝ → ℝ}
    {ξ τ χ φ : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (ha0 : ∀ q, aTilde 0 q = q.1) (hb0 : ∀ q, bTilde 0 q = q.2.1)
    (ht0 : ∀ q, tTilde 0 q = q.2.2)
    (hua0 : uaTilde 0 = pdA u p) (hub0 : ubTilde 0 = pdB u p) (hut0 : utTilde 0 = pdT u p)
    (hchain : ∀ ε, dirDeriv3D (aTilde ε) v p * uaTilde ε +
      dirDeriv3D (bTilde ε) v p * ubTilde ε + dirDeriv3D (tTilde ε) v p * utTilde ε =
      dirDeriv3D (uTilde ε) v p)
    (hda : HasDerivAt (fun ε ↦ dirDeriv3D (aTilde ε) v p) (dirDeriv3D ξ v p) 0)
    (hdb : HasDerivAt (fun ε ↦ dirDeriv3D (bTilde ε) v p) (dirDeriv3D τ v p) 0)
    (hdt : HasDerivAt (fun ε ↦ dirDeriv3D (tTilde ε) v p) (dirDeriv3D χ v p) 0)
    (hdu : HasDerivAt (fun ε ↦ dirDeriv3D (uTilde ε) v p) (dirDeriv3D φ v p) 0)
    (hua_d : DifferentiableAt ℝ uaTilde 0) (hub_d : DifferentiableAt ℝ ubTilde 0)
    (hut_d : DifferentiableAt ℝ utTilde 0) :
    v.1 * deriv uaTilde 0 + v.2.1 * deriv ubTilde 0 + v.2.2 * deriv utTilde 0 =
      dirDeriv3D φ v p - pdA u p * dirDeriv3D ξ v p -
        pdB u p * dirDeriv3D τ v p - pdT u p * dirDeriv3D χ v p := by
  have h1 := ((hda.mul hua_d.hasDerivAt).add (hdb.mul hub_d.hasDerivAt)).add
    (hdt.mul hut_d.hasDerivAt)
  have hchain_fn : ((fun ε ↦ dirDeriv3D (aTilde ε) v p) * uaTilde +
      (fun ε ↦ dirDeriv3D (bTilde ε) v p) * ubTilde +
      (fun ε ↦ dirDeriv3D (tTilde ε) v p) * utTilde) =
      fun ε ↦ dirDeriv3D (uTilde ε) v p := funext hchain
  have h1' : HasDerivAt (fun ε ↦ dirDeriv3D (uTilde ε) v p) _ 0 := hchain_fn ▸ h1
  have heq := h1'.unique hdu
  rw [show aTilde 0 = fun q ↦ q.1 from funext ha0, show bTilde 0 = fun q ↦ q.2.1 from funext hb0,
    show tTilde 0 = fun q ↦ q.2.2 from funext ht0,
    id_dirDeriv_a, id_dirDeriv_b, id_dirDeriv_t, hua0, hub0, hut0] at heq
  linarith

/-- **3D First-Order Prolongation Infinitesimals** (L230–235): differentiating the chain-rule
definitions of `x̃_a, x̃_b, x̃_t, ỹ_a, ỹ_b, ỹ_t` at `ε = 0` yields the 6 prolonged
infinitesimals `φ^x_{[a]}, φ^x_{[b]}, φ^x_{[t]}, φ^y_{[a]}, φ^y_{[b]}, φ^y_{[t]}`. -/
theorem hasDerivAt_prolongation3D_at_zero {x y : ℝ × ℝ × ℝ → ℝ}
    {aTilde bTilde tTilde xTilde yTilde : ℝ → ℝ × ℝ × ℝ → ℝ}
    {xaTilde xbTilde xtTilde yaTilde ybTilde ytTilde : ℝ → ℝ}
    {ξ τ χ φx φy : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (ha0 : ∀ q, aTilde 0 q = q.1) (hb0 : ∀ q, bTilde 0 q = q.2.1)
    (ht0 : ∀ q, tTilde 0 q = q.2.2)
    (hxa0 : xaTilde 0 = pdA x p) (hxb0 : xbTilde 0 = pdB x p) (hxt0 : xtTilde 0 = pdT x p)
    (hya0 : yaTilde 0 = pdA y p) (hyb0 : ybTilde 0 = pdB y p) (hyt0 : ytTilde 0 = pdT y p)
    (hchainX : ∀ ε v, dirDeriv3D (aTilde ε) v p * xaTilde ε +
      dirDeriv3D (bTilde ε) v p * xbTilde ε + dirDeriv3D (tTilde ε) v p * xtTilde ε =
      dirDeriv3D (xTilde ε) v p)
    (hchainY : ∀ ε v, dirDeriv3D (aTilde ε) v p * yaTilde ε +
      dirDeriv3D (bTilde ε) v p * ybTilde ε + dirDeriv3D (tTilde ε) v p * ytTilde ε =
      dirDeriv3D (yTilde ε) v p)
    (hda : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (aTilde ε) v p) (dirDeriv3D ξ v p) 0)
    (hdb : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (bTilde ε) v p) (dirDeriv3D τ v p) 0)
    (hdt : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (tTilde ε) v p) (dirDeriv3D χ v p) 0)
    (hdx : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (xTilde ε) v p) (dirDeriv3D φx v p) 0)
    (hdy : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (yTilde ε) v p) (dirDeriv3D φy v p) 0)
    (hxa_d : DifferentiableAt ℝ xaTilde 0) (hxb_d : DifferentiableAt ℝ xbTilde 0)
    (hxt_d : DifferentiableAt ℝ xtTilde 0) (hya_d : DifferentiableAt ℝ yaTilde 0)
    (hyb_d : DifferentiableAt ℝ ybTilde 0) (hyt_d : DifferentiableAt ℝ ytTilde 0) :
    HasDerivAt xaTilde (pdA φx p - pdA x p * pdA ξ p - pdB x p * pdA τ p - pdT x p * pdA χ p) 0 ∧
    HasDerivAt xbTilde (pdB φx p - pdA x p * pdB ξ p - pdB x p * pdB τ p - pdT x p * pdB χ p) 0 ∧
    HasDerivAt xtTilde (pdT φx p - pdA x p * pdT ξ p - pdB x p * pdT τ p - pdT x p * pdT χ p) 0 ∧
    HasDerivAt yaTilde (pdA φy p - pdA y p * pdA ξ p - pdB y p * pdA τ p - pdT y p * pdA χ p) 0 ∧
    HasDerivAt ybTilde (pdB φy p - pdA y p * pdB ξ p - pdB y p * pdB τ p - pdT y p * pdB χ p) 0 ∧
    HasDerivAt ytTilde
      (pdT φy p - pdA y p * pdT ξ p - pdB y p * pdT τ p - pdT y p * pdT χ p) 0 := by
  have hxa := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hxa0 hxb0 hxt0
    (fun ε ↦ hchainX ε (1, 0, 0)) (hda _) (hdb _) (hdt _) (hdx _) hxa_d hxb_d hxt_d
  have hxb := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hxa0 hxb0 hxt0
    (fun ε ↦ hchainX ε (0, 1, 0)) (hda _) (hdb _) (hdt _) (hdx _) hxa_d hxb_d hxt_d
  have hxt := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hxa0 hxb0 hxt0
    (fun ε ↦ hchainX ε (0, 0, 1)) (hda _) (hdb _) (hdt _) (hdx _) hxa_d hxb_d hxt_d
  have hya := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hya0 hyb0 hyt0
    (fun ε ↦ hchainY ε (1, 0, 0)) (hda _) (hdb _) (hdt _) (hdy _) hya_d hyb_d hyt_d
  have hyb := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hya0 hyb0 hyt0
    (fun ε ↦ hchainY ε (0, 1, 0)) (hda _) (hdb _) (hdt _) (hdy _) hya_d hyb_d hyt_d
  have hyt := hasDerivAt_prolongation_dir_at_zero ha0 hb0 ht0 hya0 hyb0 hyt0
    (fun ε ↦ hchainY ε (0, 0, 1)) (hda _) (hdb _) (hdt _) (hdy _) hya_d hyb_d hyt_d
  simp only [one_mul, zero_mul, add_zero, zero_add] at hxa hxb hxt hya hyb hyt
  exact ⟨hxa ▸ hxa_d.hasDerivAt, hxb ▸ hxb_d.hasDerivAt, hxt ▸ hxt_d.hasDerivAt,
    hya ▸ hya_d.hasDerivAt, hyb ▸ hyb_d.hasDerivAt, hyt ▸ hyt_d.hasDerivAt⟩

/-- Volume Jacobian determinant `∂(ã, b̃, t̃)/∂(a, b, t)`. -/
noncomputable def jac3D (aT bT tT : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdA aT p * (pdB bT p * pdT tT p - pdT bT p * pdB tT p) -
    pdB aT p * (pdA bT p * pdT tT p - pdT bT p * pdA tT p) +
    pdT aT p * (pdA bT p * pdB tT p - pdB bT p * pdA tT p)

lemma jac3D_def (aT bT tT : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jac3D aT bT tT p = pdA aT p * (pdB bT p * pdT tT p - pdT bT p * pdB tT p) -
      pdB aT p * (pdA bT p * pdT tT p - pdT bT p * pdA tT p) +
      pdT aT p * (pdA bT p * pdB tT p - pdB bT p * pdA tT p) := by rfl

private lemma jac3D_id_values {aT bT tT : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (ha0 : ∀ q, aT q = q.1) (hb0 : ∀ q, bT q = q.2.1) (ht0 : ∀ q, tT q = q.2.2) :
    pdA aT p = 1 ∧ pdB aT p = 0 ∧ pdT aT p = 0 ∧ pdA bT p = 0 ∧ pdB bT p = 1 ∧
    pdT bT p = 0 ∧ pdA tT p = 0 ∧ pdB tT p = 0 ∧ pdT tT p = 1 := by
  have ha' : aT = fun q ↦ q.1 := funext ha0
  have hb' : bT = fun q ↦ q.2.1 := funext hb0
  have ht' : tT = fun q ↦ q.2.2 := funext ht0
  subst ha'; subst hb'; subst ht'
  exact ⟨id_dirDeriv_a _ _, id_dirDeriv_a _ _, id_dirDeriv_a _ _, id_dirDeriv_b _ _,
    id_dirDeriv_b _ _, id_dirDeriv_b _ _, id_dirDeriv_t _ _, id_dirDeriv_t _ _, id_dirDeriv_t _ _⟩

private lemma hasDerivAt_jac3D_at_zero
    {aTilde bTilde tTilde : ℝ → ℝ × ℝ × ℝ → ℝ} {ξ τ χ : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (ha0 : ∀ q, aTilde 0 q = q.1) (hb0 : ∀ q, bTilde 0 q = q.2.1) (ht0 : ∀ q, tTilde 0 q = q.2.2)
    (hda : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (aTilde ε) v p) (dirDeriv3D ξ v p) 0)
    (hdb : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (bTilde ε) v p) (dirDeriv3D τ v p) 0)
    (hdt : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (tTilde ε) v p) (dirDeriv3D χ v p) 0) :
    HasDerivAt (fun ε ↦ jac3D (aTilde ε) (bTilde ε) (tTilde ε) p)
      (pdA ξ p + pdB τ p + pdT χ p) 0 := by
  have h1 := ((hda (1, 0, 0)).mul
      (((hdb (0, 1, 0)).mul (hdt (0, 0, 1))).sub ((hdb (0, 0, 1)).mul (hdt (0, 1, 0))))).sub
    ((hda (0, 1, 0)).mul
      (((hdb (1, 0, 0)).mul (hdt (0, 0, 1))).sub ((hdb (0, 0, 1)).mul (hdt (1, 0, 0)))))
  refine (h1.add ((hda (0, 0, 1)).mul
    (((hdb (1, 0, 0)).mul (hdt (0, 1, 0))).sub
      ((hdb (0, 1, 0)).mul (hdt (1, 0, 0)))))).congr_deriv ?_
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := jac3D_id_values ha0 hb0 ht0 (p := p)
  simp only [Pi.mul_apply, Pi.sub_apply, ← pdA_def, ← pdB_def, ← pdT_def,
    h11, h12, h13, h21, h22, h23, h31, h32, h33, dirDeriv3D_def]
  ring

/-- **Derivation of the Repaired 3D Infinitesimal Criterion at `ε = 0`**:
differentiating `L(ã, b̃, t̃, x̃, ỹ, x̃_a, x̃_b, x̃_t, ỹ_a, ỹ_b, ỹ_t) * det J` at `ε = 0` yields
`noetherCrit3D` including the volume-form divergence term `+ L * (D_a ξ + D_b τ + D_t χ)`. -/
theorem hasDerivAt_oneParam_lag3D_at_zero {L : Jet3DSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ}
    {aTilde bTilde tTilde xTilde yTilde : ℝ → ℝ × ℝ × ℝ → ℝ}
    {xaTilde xbTilde xtTilde yaTilde ybTilde ytTilde : ℝ → ℝ}
    {ξ τ χ φx φy : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hL : DifferentiableAt ℝ L (jet3D x y p))
    (ha0 : ∀ q, aTilde 0 q = q.1) (hb0 : ∀ q, bTilde 0 q = q.2.1)
    (ht0 : ∀ q, tTilde 0 q = q.2.2) (hx0 : ∀ q, xTilde 0 q = x q) (hy0 : ∀ q, yTilde 0 q = y q)
    (hxa0 : xaTilde 0 = pdA x p) (hxb0 : xbTilde 0 = pdB x p) (hxt0 : xtTilde 0 = pdT x p)
    (hya0 : yaTilde 0 = pdA y p) (hyb0 : ybTilde 0 = pdB y p) (hyt0 : ytTilde 0 = pdT y p)
    (hξ : HasDerivAt (fun ε ↦ aTilde ε p) (ξ p) 0) (hτ : HasDerivAt (fun ε ↦ bTilde ε p) (τ p) 0)
    (hχ : HasDerivAt (fun ε ↦ tTilde ε p) (χ p) 0)
    (hφx : HasDerivAt (fun ε ↦ xTilde ε p) (φx p) 0)
    (hφy : HasDerivAt (fun ε ↦ yTilde ε p) (φy p) 0)
    (hchainX : ∀ ε v, dirDeriv3D (aTilde ε) v p * xaTilde ε +
      dirDeriv3D (bTilde ε) v p * xbTilde ε + dirDeriv3D (tTilde ε) v p * xtTilde ε =
      dirDeriv3D (xTilde ε) v p)
    (hchainY : ∀ ε v, dirDeriv3D (aTilde ε) v p * yaTilde ε +
      dirDeriv3D (bTilde ε) v p * ybTilde ε + dirDeriv3D (tTilde ε) v p * ytTilde ε =
      dirDeriv3D (yTilde ε) v p)
    (hda : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (aTilde ε) v p) (dirDeriv3D ξ v p) 0)
    (hdb : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (bTilde ε) v p) (dirDeriv3D τ v p) 0)
    (hdt : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (tTilde ε) v p) (dirDeriv3D χ v p) 0)
    (hdx : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (xTilde ε) v p) (dirDeriv3D φx v p) 0)
    (hdy : ∀ v, HasDerivAt (fun ε ↦ dirDeriv3D (yTilde ε) v p) (dirDeriv3D φy v p) 0)
    (hxa_d : DifferentiableAt ℝ xaTilde 0) (hxb_d : DifferentiableAt ℝ xbTilde 0)
    (hxt_d : DifferentiableAt ℝ xtTilde 0) (hya_d : DifferentiableAt ℝ yaTilde 0)
    (hyb_d : DifferentiableAt ℝ ybTilde 0) (hyt_d : DifferentiableAt ℝ ytTilde 0) :
    HasDerivAt (fun ε ↦ L ((aTilde ε p, bTilde ε p, tTilde ε p), (xTilde ε p, yTilde ε p),
      (xaTilde ε, xbTilde ε, xtTilde ε), (yaTilde ε, ybTilde ε, ytTilde ε)) *
      jac3D (aTilde ε) (bTilde ε) (tTilde ε) p) (noetherCrit3D L ξ τ χ φx φy x y p) 0 := by
  obtain ⟨hpxa, hpxb, hpxt, hpya, hpyb, hpyt⟩ :=
    hasDerivAt_prolongation3D_at_zero ha0 hb0 ht0
      hxa0 hxb0 hxt0 hya0 hyb0 hyt0 hchainX hchainY hda hdb hdt hdx hdy
      hxa_d hxb_d hxt_d hya_d hyb_d hyt_d
  have harg := (hξ.prodMk (hτ.prodMk hχ)).prodMk ((hφx.prodMk hφy).prodMk
    ((hpxa.prodMk (hpxb.prodMk hpxt)).prodMk (hpya.prodMk (hpyb.prodMk hpyt))))
  have hpt : ((aTilde 0 p, bTilde 0 p, tTilde 0 p), (xTilde 0 p, yTilde 0 p),
      (xaTilde 0, xbTilde 0, xtTilde 0), (yaTilde 0, ybTilde 0, ytTilde 0)) = jet3D x y p := by
    simp [jet3D_def, ha0, hb0, ht0, hx0, hy0, hxa0, hxb0, hxt0, hya0, hyb0, hyt0]
  have hL' : HasFDerivAt L (fderiv ℝ L (jet3D x y p))
      ((aTilde 0 p, bTilde 0 p, tTilde 0 p), (xTilde 0 p, yTilde 0 p),
        (xaTilde 0, xbTilde 0, xtTilde 0), (yaTilde 0, ybTilde 0, ytTilde 0)) :=
    hpt.symm ▸ hL.hasFDerivAt
  refine ((hL'.comp_hasDerivAt 0 harg).mul
    (hasDerivAt_jac3D_at_zero ha0 hb0 ht0 hda hdb hdt)).congr_deriv ?_
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := jac3D_id_values ha0 hb0 ht0 (p := p)
  have hjac0 : jac3D (aTilde 0) (bTilde 0) (tTilde 0) p = 1 := by
    simp [jac3D_def, h11, h12, h13, h21, h22, h23, h31, h32, h33]
  simp only [hpt, hjac0, mul_one, fderiv_jet3D_apply, noetherCrit3D_def,
    pdA_def, pdB_def, pdT_def]

/-- Chain rule for `L(j¹(x, y)(a, b, t))` along an arbitrary direction `v` on `ℝ × ℝ × ℝ`. -/
lemma dirDeriv3D_lag_comp {L : Jet3DSpace → ℝ} {x y : ℝ × ℝ × ℝ → ℝ} {v p : ℝ × ℝ × ℝ}
    (hL : DifferentiableAt ℝ L (jet3D x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) :
    dirDeriv3D (fun q ↦ L (jet3D x y q)) v p =
      swPartialA L (jet3D x y p) * v.1 + swPartialB L (jet3D x y p) * v.2.1 +
      swPartialT L (jet3D x y p) * v.2.2 + swPartialX L (jet3D x y p) * dirDeriv3D x v p +
      swPartialY L (jet3D x y p) * dirDeriv3D y v p +
      swPartialXa L (jet3D x y p) * dirDeriv3D (pdA x) v p +
      swPartialXb L (jet3D x y p) * dirDeriv3D (pdB x) v p +
      swPartialXt L (jet3D x y p) * dirDeriv3D (pdT x) v p +
      swPartialYa L (jet3D x y p) * dirDeriv3D (pdA y) v p +
      swPartialYb L (jet3D x y p) * dirDeriv3D (pdB y) v p +
      swPartialYt L (jet3D x y p) * dirDeriv3D (pdT y) v p := by
  have hjet := (hasFDerivAt_id p).prodMk
    (((hx.differentiableAt (by decide)).hasFDerivAt.prodMk
      (hy.differentiableAt (by decide)).hasFDerivAt).prodMk
      (((diffAt_dirDeriv3D (1, 0, 0) hx).hasFDerivAt.prodMk
        ((diffAt_dirDeriv3D (0, 1, 0) hx).hasFDerivAt.prodMk
          (diffAt_dirDeriv3D (0, 0, 1) hx).hasFDerivAt)).prodMk
        ((diffAt_dirDeriv3D (1, 0, 0) hy).hasFDerivAt.prodMk
          ((diffAt_dirDeriv3D (0, 1, 0) hy).hasFDerivAt.prodMk
            (diffAt_dirDeriv3D (0, 0, 1) hy).hasFDerivAt))))
  refine (dirDeriv3D_eq_of_hasFDerivAt (hL.hasFDerivAt.comp p hjet)).trans ?_
  rw [ContinuousLinearMap.comp_apply]
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ← dirDeriv3D_def]
  unfold pdA pdB pdT dirDeriv3D
  rw [fderiv_jet3D_apply]

/-- **$(2+1)$-Dimensional Smooth Noether Identity**:
`noetherCrit3D L ξ τ χ φx φy x y p = E^x Q^x + E^y Q^y + D_a A^a + D_b A^b + D_t A^t`. -/
theorem noether_identity_3D {L : Jet3DSpace → ℝ} {ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : DifferentiableAt ℝ L (jet3D x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hξ : DifferentiableAt ℝ ξ p) (hτ : DifferentiableAt ℝ τ p) (hχ : DifferentiableAt ℝ χ p)
    (hφx : DifferentiableAt ℝ φx p) (hφy : DifferentiableAt ℝ φy p)
    (hpxa : DifferentiableAt ℝ (fun q ↦ swPartialXa L (jet3D x y q)) p)
    (hpxb : DifferentiableAt ℝ (fun q ↦ swPartialXb L (jet3D x y q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ swPartialXt L (jet3D x y q)) p)
    (hpya : DifferentiableAt ℝ (fun q ↦ swPartialYa L (jet3D x y q)) p)
    (hpyb : DifferentiableAt ℝ (fun q ↦ swPartialYb L (jet3D x y q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ swPartialYt L (jet3D x y q)) p) :
    noetherCrit3D L ξ τ χ φx φy x y p =
      eulerLagrange3DX L x y p * char3DX ξ τ χ φx x p +
      eulerLagrange3DY L x y p * char3DY ξ τ χ φy y p +
      pdA (flux3DA L ξ τ χ φx φy x y) p + pdB (flux3DB L ξ τ χ φx φy x y) p +
      pdT (flux3DT L ξ τ χ φx φy x y) p := by
  have hx1 := hx.differentiableAt (by decide)
  have hy1 := hy.differentiableAt (by decide)
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx
  have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hxt := diffAt_dirDeriv3D (0, 0, 1) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy
  have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hyt := diffAt_dirDeriv3D (0, 0, 1) hy
  have hLj_d : DifferentiableAt ℝ (fun q ↦ L (jet3D x y q)) p := hL.comp p
    (differentiableAt_id.prodMk ((hx1.prodMk hy1).prodMk
      ((hxa.prodMk (hxb.prodMk hxt)).prodMk (hya.prodMk (hyb.prodMk hyt)))))
  have hQx_d : DifferentiableAt ℝ (char3DX ξ τ χ φx x) p :=
    ((hφx.sub (hxa.mul hξ)).sub (hxb.mul hτ)).sub (hxt.mul hχ)
  have hQy_d : DifferentiableAt ℝ (char3DY ξ τ χ φy y) p :=
    ((hφy.sub (hya.mul hξ)).sub (hyb.mul hτ)).sub (hyt.mul hχ)
  have hQx_dir : ∀ v, dirDeriv3D (char3DX ξ τ χ φx x) v p = dirDeriv3D φx v p -
      (dirDeriv3D (pdA x) v p * ξ p + pdA x p * dirDeriv3D ξ v p) -
      (dirDeriv3D (pdB x) v p * τ p + pdB x p * dirDeriv3D τ v p) -
      (dirDeriv3D (pdT x) v p * χ p + pdT x p * dirDeriv3D χ v p) := fun v ↦ by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      (((hφx.hasFDerivAt.sub (hxa.hasFDerivAt.mul hξ.hasFDerivAt)).sub
        (hxb.hasFDerivAt.mul hτ.hasFDerivAt)).sub (hxt.hasFDerivAt.mul hχ.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]
    unfold pdA pdB pdT dirDeriv3D; ring
  have hQy_dir : ∀ v, dirDeriv3D (char3DY ξ τ χ φy y) v p = dirDeriv3D φy v p -
      (dirDeriv3D (pdA y) v p * ξ p + pdA y p * dirDeriv3D ξ v p) -
      (dirDeriv3D (pdB y) v p * τ p + pdB y p * dirDeriv3D τ v p) -
      (dirDeriv3D (pdT y) v p * χ p + pdT y p * dirDeriv3D χ v p) := fun v ↦ by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      (((hφy.hasFDerivAt.sub (hya.hasFDerivAt.mul hξ.hasFDerivAt)).sub
        (hyb.hasFDerivAt.mul hτ.hasFDerivAt)).sub (hyt.hasFDerivAt.mul hχ.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]
    unfold pdA pdB pdT dirDeriv3D; ring
  have hflux : ∀ (g px py : ℝ × ℝ × ℝ → ℝ) (hg : DifferentiableAt ℝ g p)
      (hpx : DifferentiableAt ℝ px p) (hpy : DifferentiableAt ℝ py p) (v : ℝ × ℝ × ℝ),
      dirDeriv3D (fun q ↦ L (jet3D x y q) * g q + px q * char3DX ξ τ χ φx x q +
        py q * char3DY ξ τ χ φy y q) v p =
      dirDeriv3D (fun q ↦ L (jet3D x y q)) v p * g p + L (jet3D x y p) * dirDeriv3D g v p +
      (dirDeriv3D px v p * char3DX ξ τ χ φx x p + px p * dirDeriv3D (char3DX ξ τ χ φx x) v p) +
      (dirDeriv3D py v p * char3DY ξ τ χ φy y p + py p * dirDeriv3D (char3DY ξ τ χ φy y) v p) :=
    fun g px py hg hpx hpy v ↦ by
      refine (dirDeriv3D_eq_of_hasFDerivAt
        (((hLj_d.hasFDerivAt.mul hg.hasFDerivAt).add
          (hpx.hasFDerivAt.mul hQx_d.hasFDerivAt)).add
          (hpy.hasFDerivAt.mul hQy_d.hasFDerivAt))).trans ?_
      simp only [add_apply, smul_apply, smul_eq_mul, dirDeriv3D_def]; ring
  have hfa : pdA (flux3DA L ξ τ χ φx φy x y) p = _ := hflux ξ _ _ hξ hpxa hpya (1, 0, 0)
  have hfb : pdB (flux3DB L ξ τ χ φx φy x y) p = _ := hflux τ _ _ hτ hpxb hpyb (0, 1, 0)
  have hft : pdT (flux3DT L ξ τ χ φx φy x y) p = _ := hflux χ _ _ hχ hpxt hpyt (0, 0, 1)
  have hpdAx : pdA x = dirDeriv3D x (1, 0, 0) := rfl
  have hpdBx : pdB x = dirDeriv3D x (0, 1, 0) := rfl
  have hpdTx : pdT x = dirDeriv3D x (0, 0, 1) := rfl
  have hpdAy : pdA y = dirDeriv3D y (1, 0, 0) := rfl
  have hpdBy : pdB y = dirDeriv3D y (0, 1, 0) := rfl
  have hpdTy : pdT y = dirDeriv3D y (0, 0, 1) := rfl
  rw [hfa, hfb, hft]
  simp only [dirDeriv3D_lag_comp hL hx hy, hQx_dir, hQy_dir,
    hpdAx, hpdBx, hpdTx, hpdAy, hpdBy, hpdTy]
  rw [dirDeriv3D_comm (v := (1, 0, 0)) (w := (0, 1, 0)) hx,
    dirDeriv3D_comm (v := (1, 0, 0)) (w := (0, 0, 1)) hx,
    dirDeriv3D_comm (v := (0, 1, 0)) (w := (0, 0, 1)) hx,
    dirDeriv3D_comm (v := (1, 0, 0)) (w := (0, 1, 0)) hy,
    dirDeriv3D_comm (v := (1, 0, 0)) (w := (0, 0, 1)) hy,
    dirDeriv3D_comm (v := (0, 1, 0)) (w := (0, 0, 1)) hy]
  unfold noetherCrit3D eulerLagrange3DX eulerLagrange3DY char3DX char3DY
    pdA pdB pdT dirDeriv3D
  ring

/-- **$(2+1)$-Dimensional Noether Conservation Law**: when the infinitesimal criterion and both
Euler–Lagrange equations vanish, `D_a A^a + D_b A^b + D_t A^t = 0`. -/
theorem noether_conservation_3D {L : Jet3DSpace → ℝ} {ξ τ χ φx φy x y : ℝ × ℝ × ℝ → ℝ}
    {p : ℝ × ℝ × ℝ} (hL : DifferentiableAt ℝ L (jet3D x y p))
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p)
    (hξ : DifferentiableAt ℝ ξ p) (hτ : DifferentiableAt ℝ τ p) (hχ : DifferentiableAt ℝ χ p)
    (hφx : DifferentiableAt ℝ φx p) (hφy : DifferentiableAt ℝ φy p)
    (hpxa : DifferentiableAt ℝ (fun q ↦ swPartialXa L (jet3D x y q)) p)
    (hpxb : DifferentiableAt ℝ (fun q ↦ swPartialXb L (jet3D x y q)) p)
    (hpxt : DifferentiableAt ℝ (fun q ↦ swPartialXt L (jet3D x y q)) p)
    (hpya : DifferentiableAt ℝ (fun q ↦ swPartialYa L (jet3D x y q)) p)
    (hpyb : DifferentiableAt ℝ (fun q ↦ swPartialYb L (jet3D x y q)) p)
    (hpyt : DifferentiableAt ℝ (fun q ↦ swPartialYt L (jet3D x y q)) p)
    (hcrit : noetherCrit3D L ξ τ χ φx φy x y p = 0)
    (hELx : eulerLagrange3DX L x y p = 0) (hELy : eulerLagrange3DY L x y p = 0) :
    pdA (flux3DA L ξ τ χ φx φy x y) p + pdB (flux3DB L ξ τ χ φx φy x y) p +
      pdT (flux3DT L ξ τ χ φx φy x y) p = 0 := by
  have hid := noether_identity_3D hL hx hy hξ hτ hχ hφx hφy hpxa hpxb hpxt hpya hpyb hpyt
  rw [hcrit, hELx, hELy, zero_mul, zero_mul, zero_add, zero_add] at hid
  exact hid.symm

/-- **Joint Non-Vacuity Witness for `noether_conservation_3D`**: for the 2-component
`(2+1)`-dimensional wave Lagrangian
`L = ((x_t^2 - x_a^2 - x_b^2) + (y_t^2 - y_a^2 - y_b^2)) / 2` under spatial `a`-translation
symmetry `(ξ, τ, χ, φ^x, φ^y) = (1, 0, 0, 0, 0)`, the exact coupled traveling wave
`x(a,b,t) = cos(3a + 4b - 5t)`, `y(a,b,t) = sin(3a + 4b - 5t)` satisfies `noetherCrit3D = 0`,
`E^x = 0`, `E^y = 0`, `D_a A^a + D_b A^b + D_t A^t = 0` everywhere, and nonzero conserved
density `flux3DT L ξ 0 0 0 0 x y (0, 0, 0) = 15 ≠ 0`. -/
theorem noether_conservation_3D_wave_witness (p : ℝ × ℝ × ℝ) :
    let L : Jet3DSpace → ℝ := fun q ↦
      ((q.2.2.1.2.2 ^ 2 - q.2.2.1.1 ^ 2 - q.2.2.1.2.1 ^ 2) +
       (q.2.2.2.2.2 ^ 2 - q.2.2.2.1 ^ 2 - q.2.2.2.2.1 ^ 2)) / 2
    let ξ : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let z : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 0
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.cos (3 * q.1 + 4 * q.2.1 - 5 * q.2.2)
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ Real.sin (3 * q.1 + 4 * q.2.1 - 5 * q.2.2)
    noetherCrit3D L ξ z z z z x y p = 0 ∧
    eulerLagrange3DX L x y p = 0 ∧
    eulerLagrange3DY L x y p = 0 ∧
    pdA (flux3DA L ξ z z z z x y) p + pdB (flux3DB L ξ z z z z x y) p +
      pdT (flux3DT L ξ z z z z x y) p = 0 ∧
    flux3DT L ξ z z z z x y (0, 0, 0) = 15 := by
  intro L ξ z x y
  let θ : ℝ × ℝ × ℝ → ℝ := fun q ↦ 3 * q.1 + 4 * q.2.1 - 5 * q.2.2
  let Lθ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
    (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) +
      (4 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) -
      (5 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
  have hθ_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt θ Lθ q := fun q ↦ by
    have hr := (((hasFDerivAt_projA q).const_mul 3).add
      ((hasFDerivAt_projB q).const_mul 4)).sub ((hasFDerivAt_projT q).const_mul 5)
    exact (hr.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
      simp only [θ, Pi.sub_apply, Pi.add_apply])).congr_fderiv rfl
  have hx_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt x ((-Real.sin (θ q)) • Lθ) q := fun q ↦
    HasDerivAt.comp_hasFDerivAt q (h₂ := Real.cos) (Real.hasDerivAt_cos (θ q)) (hθ_fd q)
  have hy_fd : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt y ((Real.cos (θ q)) • Lθ) q := fun q ↦
    HasDerivAt.comp_hasFDerivAt q (h₂ := Real.sin) (Real.hasDerivAt_sin (θ q)) (hθ_fd q)
  have hxa : pdA x = fun q ↦ -3 * Real.sin (θ q) := funext fun q ↦ by
    simp [pdA_def, (hx_fd q).fderiv, Lθ]; ring
  have hxb : pdB x = fun q ↦ -4 * Real.sin (θ q) := funext fun q ↦ by
    simp [pdB_def, (hx_fd q).fderiv, Lθ]; ring
  have hxt : pdT x = fun q ↦ 5 * Real.sin (θ q) := funext fun q ↦ by
    simp [pdT_def, (hx_fd q).fderiv, Lθ]; ring
  have hya : pdA y = fun q ↦ 3 * Real.cos (θ q) := funext fun q ↦ by
    simp [pdA_def, (hy_fd q).fderiv, Lθ]; ring
  have hyb : pdB y = fun q ↦ 4 * Real.cos (θ q) := funext fun q ↦ by
    simp [pdB_def, (hy_fd q).fderiv, Lθ]; ring
  have hyt : pdT y = fun q ↦ -5 * Real.cos (θ q) := funext fun q ↦ by
    simp [pdT_def, (hy_fd q).fderiv, Lθ]; ring
  have hL_fd : ∀ q : Jet3DSpace, HasFDerivAt L _ q := fun q ↦ by
    have hd := hasFDerivAt_snd (𝕜 := ℝ) (p := q)
    have hdp := hasFDerivAt_snd.comp q hd
    have hdx := hasFDerivAt_fst.comp q hdp
    have hdy := hasFDerivAt_snd.comp q hdp
    have hxa_q := hasFDerivAt_fst.comp q hdx
    have hxb_q := hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hdx)
    have hxt_q := hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdx)
    have hya_q := hasFDerivAt_fst.comp q hdy
    have hyb_q := hasFDerivAt_fst.comp q (hasFDerivAt_snd.comp q hdy)
    have hyt_q := hasFDerivAt_snd.comp q (hasFDerivAt_snd.comp q hdy)
    exact (((((hxt_q.pow 2).sub (hxa_q.pow 2)).sub (hxb_q.pow 2)).add
        (((hyt_q.pow 2).sub (hya_q.pow 2)).sub (hyb_q.pow 2))).mul_const
          ((2 : ℝ)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ by simp [L, div_eq_mul_inv])
  have hLp : ∀ q : Jet3DSpace,
      swPartialA L q = 0 ∧ swPartialB L q = 0 ∧ swPartialT L q = 0 ∧
      swPartialX L q = 0 ∧ swPartialY L q = 0 ∧
      swPartialXa L q = -q.2.2.1.1 ∧ swPartialXb L q = -q.2.2.1.2.1 ∧
      swPartialXt L q = q.2.2.1.2.2 ∧ swPartialYa L q = -q.2.2.2.1 ∧
      swPartialYb L q = -q.2.2.2.2.1 ∧ swPartialYt L q = q.2.2.2.2.2 := fun q ↦ by
    have hfd := (hL_fd q).fderiv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (first | rw [swPartialA_def, hfd] | rw [swPartialB_def, hfd] | rw [swPartialT_def, hfd] |
        rw [swPartialX_def, hfd] | rw [swPartialY_def, hfd] | rw [swPartialXa_def, hfd] |
        rw [swPartialXb_def, hfd] | rw [swPartialXt_def, hfd] | rw [swPartialYa_def, hfd] |
        rw [swPartialYb_def, hfd] | rw [swPartialYt_def, hfd]) <;>
      simp [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul]
  have hcrit : ∀ q, noetherCrit3D L ξ z z z z x y q = 0 := fun q ↦ by
    simp only [noetherCrit3D_def, (hLp _).1, (hLp _).2.1, (hLp _).2.2.1,
      (hLp _).2.2.2.1, (hLp _).2.2.2.2.1, ξ, z, fderiv_const_apply, pdA_def, pdB_def, pdT_def]
    simp
  have hsin_fd : ∀ (c : ℝ) (q : ℝ × ℝ × ℝ),
      fderiv ℝ (fun s ↦ c * Real.sin (θ s)) q = (c * Real.cos (θ q)) • Lθ := fun c q ↦ by
    have hd : HasFDerivAt (fun s ↦ c * Real.sin (θ s)) (c • Real.cos (θ q) • Lθ) q :=
      ((Real.hasDerivAt_sin (θ q)).comp_hasFDerivAt q (hθ_fd q)).const_mul c
    rw [hd.fderiv, ← smul_smul]
  have hcos_fd : ∀ (c : ℝ) (q : ℝ × ℝ × ℝ),
      fderiv ℝ (fun s ↦ c * Real.cos (θ s)) q = (-c * Real.sin (θ q)) • Lθ := fun c q ↦ by
    have hd : HasFDerivAt (fun s ↦ c * Real.cos (θ s)) (c • (-Real.sin (θ q)) • Lθ) q :=
      ((Real.hasDerivAt_cos (θ q)).comp_hasFDerivAt q (hθ_fd q)).const_mul c
    rw [hd.fderiv]; exact ContinuousLinearMap.ext fun v ↦ by simp; ring
  have hxaa : ∀ q, pdA (fun s ↦ swPartialXa L (jet3D x y s)) q = 9 * Real.cos (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialXa L (jet3D x y s)) = fun s ↦ 3 * Real.sin (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.1, jet3D_def, congrFun hxa s]; ring
    rw [hfn, pdA_def, hsin_fd]; simp [Lθ]; ring
  have hxbb : ∀ q, pdB (fun s ↦ swPartialXb L (jet3D x y s)) q = 16 * Real.cos (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialXb L (jet3D x y s)) = fun s ↦ 4 * Real.sin (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.2.1, jet3D_def, congrFun hxb s]; ring
    rw [hfn, pdB_def, hsin_fd]; simp [Lθ]; ring
  have hxtt : ∀ q, pdT (fun s ↦ swPartialXt L (jet3D x y s)) q = -25 * Real.cos (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialXt L (jet3D x y s)) = fun s ↦ 5 * Real.sin (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.2.2.1, jet3D_def, congrFun hxt s]
    rw [hfn, pdT_def, hsin_fd]; simp [Lθ]; ring
  have hyaa : ∀ q, pdA (fun s ↦ swPartialYa L (jet3D x y s)) q = 9 * Real.sin (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialYa L (jet3D x y s)) = fun s ↦ -3 * Real.cos (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.2.2.2.1, jet3D_def, congrFun hya s]; ring
    rw [hfn, pdA_def, hcos_fd]; simp [Lθ]; ring
  have hybb : ∀ q, pdB (fun s ↦ swPartialYb L (jet3D x y s)) q = 16 * Real.sin (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialYb L (jet3D x y s)) = fun s ↦ -4 * Real.cos (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.2.2.2.2.1, jet3D_def, congrFun hyb s]; ring
    rw [hfn, pdB_def, hcos_fd]; simp [Lθ]; ring
  have hytt : ∀ q, pdT (fun s ↦ swPartialYt L (jet3D x y s)) q = -25 * Real.sin (θ q) := fun q ↦ by
    have hfn : (fun s ↦ swPartialYt L (jet3D x y s)) = fun s ↦ -5 * Real.cos (θ s) :=
      funext fun s ↦ by rw [(hLp _).2.2.2.2.2.2.2.2.2.2, jet3D_def, congrFun hyt s]
    rw [hfn, pdT_def, hcos_fd]; simp [Lθ]; ring
  have hELx : eulerLagrange3DX L x y p = 0 := by
    rw [eulerLagrange3DX_def, (hLp _).2.2.2.1, hxaa, hxbb, hxtt]; ring
  have hELy : eulerLagrange3DY L x y p = 0 := by
    rw [eulerLagrange3DY_def, (hLp _).2.2.2.2.1, hyaa, hybb, hytt]; ring
  have hx2 : ContDiffAt ℝ 2 x p := by dsimp [x]; fun_prop
  have hy2 : ContDiffAt ℝ 2 y p := by dsimp [y]; fun_prop
  have hdiff_c : ∀ f : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ f p →
      DifferentiableAt ℝ (fun q ↦ -(f q)) p := fun _ h ↦ h.neg
  have hpd_d : DifferentiableAt ℝ (fun s ↦ -pdA x s) p ∧
      DifferentiableAt ℝ (fun s ↦ -pdB x s) p ∧
      DifferentiableAt ℝ (pdT x) p ∧
      DifferentiableAt ℝ (fun s ↦ -pdA y s) p ∧
      DifferentiableAt ℝ (fun s ↦ -pdB y s) p ∧
      DifferentiableAt ℝ (pdT y) p := by
    rw [hxa, hxb, hxt, hya, hyb, hyt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [θ] <;> fun_prop
  have hcons := noether_conservation_3D (hL_fd _).differentiableAt hx2 hy2
    (differentiableAt_const _) (differentiableAt_const _) (differentiableAt_const _)
    (differentiableAt_const _) (differentiableAt_const _)
    (by convert hpd_d.1 using 1; ext s; rw [(hLp _).2.2.2.2.2.1, jet3D_def])
    (by convert hpd_d.2.1 using 1; ext s; rw [(hLp _).2.2.2.2.2.2.1, jet3D_def])
    (by convert hpd_d.2.2.1 using 1; ext s; rw [(hLp _).2.2.2.2.2.2.2.1, jet3D_def])
    (by convert hpd_d.2.2.2.1 using 1; ext s; rw [(hLp _).2.2.2.2.2.2.2.2.1, jet3D_def])
    (by convert hpd_d.2.2.2.2.1 using 1; ext s; rw [(hLp _).2.2.2.2.2.2.2.2.2.1, jet3D_def])
    (by convert hpd_d.2.2.2.2.2 using 1; ext s; rw [(hLp _).2.2.2.2.2.2.2.2.2.2, jet3D_def])
    (hcrit p) hELx hELy
  have hflux0 : flux3DT L ξ z z z z x y (0, 0, 0) = 15 := by
    simp only [flux3DT_def, char3DX_def, char3DY_def, (hLp _).2.2.2.2.2.2.2.1,
      (hLp _).2.2.2.2.2.2.2.2.2.2, jet3D_def, ξ, z, congrFun hxt _, congrFun hyt _,
      congrFun hxa _, congrFun hya _, θ]
    norm_num
  exact ⟨hcrit p, hELx, hELy, hcons, hflux0⟩

end Noether3D

/-! ### 3. Particle Relabelling Invariance & Invariant Operators -/

section ParticleRelabelling

/-- Spatial Jacobian determinant `Δ = x_a y_b - x_b y_a`. -/
noncomputable def jacDelta (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  pdA x p * pdB y p - pdB x p * pdA y p

lemma jacDelta_def (x y : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    jacDelta x y p = pdA x p * pdB y p - pdB x p * pdA y p := by rfl

/-- **Particle Relabelling Invariance of `Δ`, `x_t`, and `y_t`** (L268–273):
under an area-preserving label transformation `(a, b) ↦ (A(a, b), B(a, b))` with
`A_a B_b - A_b B_a = 1`, the pulled-back flow `x̃(a,b,t) = x(A(a,b), B(a,b), t)`,
`ỹ(a,b,t) = y(A(a,b), B(a,b), t)` satisfies `Δ(x̃, ỹ)(a,b,t) = Δ(x, y)(A(a,b), B(a,b), t)`,
`x̃_t = x_t`, and `ỹ_t = y_t`. -/
theorem jacDelta_relabelling_invariant {x y : ℝ × ℝ × ℝ → ℝ} {A B : ℝ × ℝ → ℝ} {a b t : ℝ}
    (hx : DifferentiableAt ℝ x (A (a, b), B (a, b), t))
    (hy : DifferentiableAt ℝ y (A (a, b), B (a, b), t))
    (hA : DifferentiableAt ℝ A (a, b)) (hB : DifferentiableAt ℝ B (a, b))
    (harea : fderiv ℝ A (a, b) (1, 0) * fderiv ℝ B (a, b) (0, 1) -
      fderiv ℝ A (a, b) (0, 1) * fderiv ℝ B (a, b) (1, 0) = 1) :
    let xTilde : ℝ × ℝ × ℝ → ℝ := fun q ↦ x (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
    let yTilde : ℝ × ℝ × ℝ → ℝ := fun q ↦ y (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
    jacDelta xTilde yTilde (a, b, t) = jacDelta x y (A (a, b), B (a, b), t) ∧
    pdT xTilde (a, b, t) = pdT x (A (a, b), B (a, b), t) ∧
    pdT yTilde (a, b, t) = pdT y (A (a, b), B (a, b), t) := by
  intro xTilde yTilde
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
  have hproj := (hasFDerivAt_projA (a, b, t)).prodMk (hasFDerivAt_projB (a, b, t))
  have hψ := (hA.hasFDerivAt.comp (a, b, t) hproj).prodMk
    ((hB.hasFDerivAt.comp (a, b, t) hproj).prodMk (hasFDerivAt_projT (a, b, t)))
  have hchain : ∀ (u : ℝ × ℝ × ℝ → ℝ) (hu : DifferentiableAt ℝ u (ψ (a, b, t))) v,
      dirDeriv3D (fun q ↦ u (ψ q)) v (a, b, t) =
        pdA u (ψ (a, b, t)) * fderiv ℝ A (a, b) (v.1, v.2.1) +
        pdB u (ψ (a, b, t)) * fderiv ℝ B (a, b) (v.1, v.2.1) +
        pdT u (ψ (a, b, t)) * v.2.2 := by
    intro u hu v
    change (fderiv ℝ (u ∘ ψ) (a, b, t)) v = _
    rw [(hu.hasFDerivAt.comp (a, b, t) hψ).fderiv, ContinuousLinearMap.comp_apply]
    set w : ℝ × ℝ × ℝ := (fderiv ℝ A (a, b) (v.1, v.2.1), fderiv ℝ B (a, b) (v.1, v.2.1), v.2.2)
    have hw : w = w.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + w.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
    change fderiv ℝ u (ψ (a, b, t)) w = _
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [pdA_def, pdB_def, pdT_def, w]; ring
  have hxa : pdA xTilde (a, b, t) = _ := hchain x hx (1, 0, 0)
  have hxb : pdB xTilde (a, b, t) = _ := hchain x hx (0, 1, 0)
  have hxt : pdT xTilde (a, b, t) = _ := hchain x hx (0, 0, 1)
  have hya : pdA yTilde (a, b, t) = _ := hchain y hy (1, 0, 0)
  have hyb : pdB yTilde (a, b, t) = _ := hchain y hy (0, 1, 0)
  have hyt : pdT yTilde (a, b, t) = _ := hchain y hy (0, 0, 1)
  simp only [Prod.mk_zero_zero, map_zero, mul_zero, add_zero, zero_add, mul_one, ψ]
    at hxa hxb hxt hya hyb hyt
  refine ⟨?_, hxt, hyt⟩
  simp only [jacDelta_def, hxa, hxb, hya, hyb]
  linear_combination (pdA x (A (a, b), B (a, b), t) * pdB y (A (a, b), B (a, b), t) -
    pdB x (A (a, b), B (a, b), t) * pdA y (A (a, b), B (a, b), t)) * harea

/-- Particle-relabelling invariant spatial derivative `∂_x^{inv} F = (y_b F_a - y_a F_b) / Δ`
(`\label{invDiffOps}`, L277). -/
noncomputable def invDerivX (x y F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (pdB y p * pdA F p - pdA y p * pdB F p) / jacDelta x y p

/-- Particle-relabelling invariant spatial derivative `∂_y^{inv} F = (-x_b F_a + x_a F_b) / Δ`
(`\label{invDiffOps}`, L277). -/
noncomputable def invDerivY (x y F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  (-pdB x p * pdA F p + pdA x p * pdB F p) / jacDelta x y p

lemma invDerivX_def (x y F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    invDerivX x y F p = (pdB y p * pdA F p - pdA y p * pdB F p) / jacDelta x y p := by rfl
lemma invDerivY_def (x y F : ℝ × ℝ × ℝ → ℝ) (p : ℝ × ℝ × ℝ) :
    invDerivY x y F p = (-pdB x p * pdA F p + pdA x p * pdB F p) / jacDelta x y p := by rfl

/-- Chain-rule compatibility of `invDerivX` and `invDerivY`: for `F(a,b,t) = f(x(a,b,t), y(a,b,t))`
with `Δ ≠ 0`, `∂_x^{inv} F = ∂f/∂x` and `∂_y^{inv} F = ∂f/∂y`. -/
theorem invDeriv_comp {x y : ℝ × ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (x p, y p)) (hx : DifferentiableAt ℝ x p)
    (hy : DifferentiableAt ℝ y p) (hΔ : jacDelta x y p ≠ 0) :
    invDerivX x y (fun q ↦ f (x q, y q)) p = fderiv ℝ f (x p, y p) (1, 0) ∧
    invDerivY x y (fun q ↦ f (x q, y q)) p = fderiv ℝ f (x p, y p) (0, 1) := by
  have hcomp := hf.hasFDerivAt.comp p (hx.hasFDerivAt.prodMk hy.hasFDerivAt)
  have hdir : ∀ v, dirDeriv3D (fun q ↦ f (x q, y q)) v p =
      fderiv ℝ f (x p, y p) (1, 0) * dirDeriv3D x v p +
      fderiv ℝ f (x p, y p) (0, 1) * dirDeriv3D y v p := by
    intro v
    change (fderiv ℝ (f ∘ fun q ↦ (x q, y q)) p) v = _
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    set w : ℝ × ℝ := (dirDeriv3D x v p, dirDeriv3D y v p)
    have hw : w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    change fderiv ℝ f (x p, y p) w = _
    rw [hw, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; simp only [w]; ring
  have hFa := hdir (1, 0, 0); have hFb := hdir (0, 1, 0)
  simp only [dirDeriv3D_def, ← pdA_def, ← pdB_def] at hFa hFb
  have hΔ' : pdA x p * pdB y p - pdB x p * pdA y p ≠ 0 := hΔ
  have hΔ'' : pdB y p * pdA x p - pdA y p * pdB x p ≠ 0 := by
    intro h; apply hΔ'; linear_combination h
  refine ⟨?_, ?_⟩
  · simp only [invDerivX_def, jacDelta_def, hFa, hFb]; field_simp [hΔ', hΔ'']; ring
  · simp only [invDerivY_def, jacDelta_def, hFa, hFb]; field_simp [hΔ', hΔ'']; ring

/-- **Particle Relabelling Invariance of `∂_x^{inv}` and `∂_y^{inv}`** (`\label{invDiffOps}`,
L275–277): under an area-preserving label transformation `(a, b) ↦ (A(a, b), B(a, b))` with
`A_a B_b - A_b B_a = 1`, the invariant spatial derivatives of `F̃(a,b,t) = F(A(a,b), B(a,b), t)`
with respect to `(x̃, ỹ)` equal those of `F` with respect to `(x, y)` evaluated at
`(A(a, b), B(a, b), t)`. -/
theorem invDeriv_relabelling_invariant {x y F : ℝ × ℝ × ℝ → ℝ} {A B : ℝ × ℝ → ℝ}
    {a b t : ℝ}
    (hx : DifferentiableAt ℝ x (A (a, b), B (a, b), t))
    (hy : DifferentiableAt ℝ y (A (a, b), B (a, b), t))
    (hF : DifferentiableAt ℝ F (A (a, b), B (a, b), t))
    (hA : DifferentiableAt ℝ A (a, b)) (hB : DifferentiableAt ℝ B (a, b))
    (harea : fderiv ℝ A (a, b) (1, 0) * fderiv ℝ B (a, b) (0, 1) -
      fderiv ℝ A (a, b) (0, 1) * fderiv ℝ B (a, b) (1, 0) = 1) :
    let xTilde : ℝ × ℝ × ℝ → ℝ := fun q ↦ x (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
    let yTilde : ℝ × ℝ × ℝ → ℝ := fun q ↦ y (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
    let FTilde : ℝ × ℝ × ℝ → ℝ := fun q ↦ F (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
    invDerivX xTilde yTilde FTilde (a, b, t) = invDerivX x y F (A (a, b), B (a, b), t) ∧
    invDerivY xTilde yTilde FTilde (a, b, t) = invDerivY x y F (A (a, b), B (a, b), t) := by
  intro xTilde yTilde FTilde
  let ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q ↦ (A (q.1, q.2.1), B (q.1, q.2.1), q.2.2)
  have hproj := (hasFDerivAt_projA (a, b, t)).prodMk (hasFDerivAt_projB (a, b, t))
  have hψ := (hA.hasFDerivAt.comp (a, b, t) hproj).prodMk
    ((hB.hasFDerivAt.comp (a, b, t) hproj).prodMk (hasFDerivAt_projT (a, b, t)))
  have hchain : ∀ (u : ℝ × ℝ × ℝ → ℝ) (hu : DifferentiableAt ℝ u (ψ (a, b, t))) v,
      dirDeriv3D (fun q ↦ u (ψ q)) v (a, b, t) =
        pdA u (ψ (a, b, t)) * fderiv ℝ A (a, b) (v.1, v.2.1) +
        pdB u (ψ (a, b, t)) * fderiv ℝ B (a, b) (v.1, v.2.1) +
        pdT u (ψ (a, b, t)) * v.2.2 := by
    intro u hu v
    change (fderiv ℝ (u ∘ ψ) (a, b, t)) v = _
    rw [(hu.hasFDerivAt.comp (a, b, t) hψ).fderiv, ContinuousLinearMap.comp_apply]
    set w : ℝ × ℝ × ℝ := (fderiv ℝ A (a, b) (v.1, v.2.1), fderiv ℝ B (a, b) (v.1, v.2.1), v.2.2)
    have hw : w = w.1 • ((1, 0, 0) : ℝ × ℝ × ℝ) + w.2.1 • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        w.2.2 • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
    change fderiv ℝ u (ψ (a, b, t)) w = _
    rw [hw, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [pdA_def, pdB_def, pdT_def, w]; ring
  have hxa : pdA xTilde (a, b, t) = _ := hchain x hx (1, 0, 0)
  have hxb : pdB xTilde (a, b, t) = _ := hchain x hx (0, 1, 0)
  have hya : pdA yTilde (a, b, t) = _ := hchain y hy (1, 0, 0)
  have hyb : pdB yTilde (a, b, t) = _ := hchain y hy (0, 1, 0)
  have hFa : pdA FTilde (a, b, t) = _ := hchain F hF (1, 0, 0)
  have hFb : pdB FTilde (a, b, t) = _ := hchain F hF (0, 1, 0)
  simp only [mul_zero, add_zero, ψ] at hxa hxb hya hyb hFa hFb
  have hΔ_eq := (jacDelta_relabelling_invariant hx hy hA hB harea).1
  refine ⟨?_, ?_⟩
  · simp only [invDerivX_def]
    rw [show jacDelta xTilde yTilde (a, b, t) = jacDelta x y (A (a, b), B (a, b), t) from hΔ_eq]
    congr 1
    rw [hya, hyb, hFa, hFb]
    linear_combination (pdB y (A (a, b), B (a, b), t) * pdA F (A (a, b), B (a, b), t) -
      pdA y (A (a, b), B (a, b), t) * pdB F (A (a, b), B (a, b), t)) * harea
  · simp only [invDerivY_def]
    rw [show jacDelta xTilde yTilde (a, b, t) = jacDelta x y (A (a, b), B (a, b), t) from hΔ_eq]
    congr 1
    rw [hxa, hxb, hFa, hFb]
    linear_combination (pdA x (A (a, b), B (a, b), t) * pdB F (A (a, b), B (a, b), t) -
      pdB x (A (a, b), B (a, b), t) * pdA F (A (a, b), B (a, b), t)) * harea

/-- **Commutator `[∂_t, ∂_x^{inv}] F`** (L278): explicit non-vanishing formula for
`∂_t(∂_x^{inv} F) - ∂_x^{inv}(∂_t F)`. -/
theorem commutator_dt_invDerivX {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hF : ContDiffAt ℝ 2 F p)
    (hΔ : jacDelta x y p ≠ 0) :
    pdT (invDerivX x y F) p - invDerivX x y (pdT F) p =
      ((pdT (pdB y) p * pdA F p - pdT (pdA y) p * pdB F p) * jacDelta x y p -
        (pdB y p * pdA F p - pdA y p * pdB F p) * pdT (jacDelta x y) p) / jacDelta x y p ^ 2 := by
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx; have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy; have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hFa := diffAt_dirDeriv3D (1, 0, 0) hF; have hFb := diffAt_dirDeriv3D (0, 1, 0) hF
  have hinv := (hasDerivAt_inv hΔ).comp_hasFDerivAt p
    ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))
  have hprod := (((hyb.hasFDerivAt.mul hFa.hasFDerivAt).sub
    (hya.hasFDerivAt.mul hFb.hasFDerivAt)).mul hinv).fderiv
  have heq : invDerivX x y F =
      (dirDeriv3D y (0, 1, 0) * dirDeriv3D F (1, 0, 0) -
        dirDeriv3D y (1, 0, 0) * dirDeriv3D F (0, 1, 0)) * ((fun z : ℝ ↦ z⁻¹) ∘ jacDelta x y) :=
    funext fun _ ↦ div_eq_mul_inv _ _
  have hFt1 : pdT (dirDeriv3D F (1, 0, 0)) p = pdA (pdT F) p := (pdA_comm_pdT hF).symm
  have hFt2 : pdT (dirDeriv3D F (0, 1, 0)) p = pdB (pdT F) p := (pdB_comm_pdT hF).symm
  have hΔ_t : pdT (jacDelta x y) p =
      pdT (pdA x) p * pdB y p + pdA x p * pdT (pdB y) p -
        (pdT (pdB x) p * pdA y p + pdB x p * pdT (pdA y) p) := by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    unfold pdA pdB pdT dirDeriv3D; ring
  rw [pdT_def, congrArg (fun g ↦ fderiv ℝ g p) heq, hprod]
  simp only [add_apply, sub_apply, Pi.mul_apply, Pi.sub_apply, smul_apply, smul_eq_mul,
    Function.comp_apply, ← pdT_def, invDerivX_def]
  rw [hFt1, hFt2, hΔ_t]
  field_simp [hΔ]
  unfold jacDelta pdA pdB pdT dirDeriv3D; ring

/-- **Commutator `[∂_t, ∂_y^{inv}] F`** (L278): explicit non-vanishing formula for
`∂_t(∂_y^{inv} F) - ∂_y^{inv}(∂_t F)`. -/
theorem commutator_dt_invDerivY {x y F : ℝ × ℝ × ℝ → ℝ} {p : ℝ × ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 2 y p) (hF : ContDiffAt ℝ 2 F p)
    (hΔ : jacDelta x y p ≠ 0) :
    pdT (invDerivY x y F) p - invDerivY x y (pdT F) p =
      ((-pdT (pdB x) p * pdA F p + pdT (pdA x) p * pdB F p) * jacDelta x y p -
        (-pdB x p * pdA F p + pdA x p * pdB F p) * pdT (jacDelta x y) p) / jacDelta x y p ^ 2 := by
  have hxa := diffAt_dirDeriv3D (1, 0, 0) hx; have hxb := diffAt_dirDeriv3D (0, 1, 0) hx
  have hya := diffAt_dirDeriv3D (1, 0, 0) hy; have hyb := diffAt_dirDeriv3D (0, 1, 0) hy
  have hFa := diffAt_dirDeriv3D (1, 0, 0) hF; have hFb := diffAt_dirDeriv3D (0, 1, 0) hF
  have hinv := (hasDerivAt_inv hΔ).comp_hasFDerivAt p
    ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))
  have hprod := ((((hxb.hasFDerivAt.neg).mul hFa.hasFDerivAt).add
    (hxa.hasFDerivAt.mul hFb.hasFDerivAt)).mul hinv).fderiv
  have heq : invDerivY x y F =
      (-dirDeriv3D x (0, 1, 0) * dirDeriv3D F (1, 0, 0) +
        dirDeriv3D x (1, 0, 0) * dirDeriv3D F (0, 1, 0)) * ((fun z : ℝ ↦ z⁻¹) ∘ jacDelta x y) :=
    funext fun _ ↦ div_eq_mul_inv _ _
  have hFt1 : pdT (dirDeriv3D F (1, 0, 0)) p = pdA (pdT F) p := (pdA_comm_pdT hF).symm
  have hFt2 : pdT (dirDeriv3D F (0, 1, 0)) p = pdB (pdT F) p := (pdB_comm_pdT hF).symm
  have hΔ_t : pdT (jacDelta x y) p =
      pdT (pdA x) p * pdB y p + pdA x p * pdT (pdB y) p -
        (pdT (pdB x) p * pdA y p + pdB x p * pdT (pdA y) p) := by
    refine (dirDeriv3D_eq_of_hasFDerivAt
      ((hxa.hasFDerivAt.mul hyb.hasFDerivAt).sub (hxb.hasFDerivAt.mul hya.hasFDerivAt))).trans ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    unfold pdA pdB pdT dirDeriv3D; ring
  rw [pdT_def, congrArg (fun g ↦ fderiv ℝ g p) heq, hprod]
  simp only [add_apply, sub_apply, neg_apply, Pi.neg_apply, Pi.mul_apply, Pi.add_apply,
    smul_apply, smul_eq_mul, Function.comp_apply, ← pdT_def, invDerivY_def]
  rw [hFt1, hFt2, hΔ_t]
  field_simp [hΔ]
  unfold jacDelta pdA pdB pdT dirDeriv3D; ring

/-- Non-zero witness for `[∂_t, ∂_x^{inv}] ≠ 0` and `[∂_t, ∂_y^{inv}] ≠ 0` (L278):
on `x(a,b,t) = a * exp t`, `y(a,b,t) = b * exp (-t)`, `F(a,b,t) = a + b`, we have `Δ = 1 ≠ 0`,
`[∂_t, ∂_x^{inv}] F (0,0,0) = -1 ≠ 0`, and `[∂_t, ∂_y^{inv}] F (0,0,0) = 1 ≠ 0`. -/
theorem commutator_dt_invDeriv_nonzero_witness :
    let x : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 * Real.exp q.2.2
    let y : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.2.1 * Real.exp (-q.2.2)
    let F : ℝ × ℝ × ℝ → ℝ := fun q ↦ q.1 + q.2.1
    pdT (invDerivX x y F) (0, 0, 0) - invDerivX x y (pdT F) (0, 0, 0) = -1 ∧
    pdT (invDerivY x y F) (0, 0, 0) - invDerivY x y (pdT F) (0, 0, 0) = 1 := by
  intro x y F
  have hexp_pos : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.exp r.2.2)
      (Real.exp q.2.2 •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp t) (Real.exp q.2.2) q.2.2 :=
      Real.hasDerivAt_exp q.2.2
    exact h1.comp_hasFDerivAt q (hasFDerivAt_projT q)
  have hexp_neg : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun r : ℝ × ℝ × ℝ ↦ Real.exp (-r.2.2))
      ((-Real.exp (-q.2.2)) •
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) q := by
    intro q
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-q.2.2)) q.2.2 := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-q.2.2)).comp q.2.2 (hasDerivAt_neg q.2.2)
    exact h1.comp_hasFDerivAt q (hasFDerivAt_projT q)
  have hx_fd : ∀ q, HasFDerivAt x _ q := fun q ↦ (hasFDerivAt_projA q).mul (hexp_pos q)
  have hy_fd : ∀ q, HasFDerivAt y _ q := fun q ↦ (hasFDerivAt_projB q).mul (hexp_neg q)
  have hF_fd : ∀ q, HasFDerivAt F _ q := fun q ↦ (hasFDerivAt_projA q).add (hasFDerivAt_projB q)
  have hxa : ∀ q, pdA x q = Real.exp q.2.2 := fun q ↦ by simp [pdA_def, (hx_fd q).fderiv]
  have hxb : ∀ q, pdB x q = 0 := fun q ↦ by simp [pdB_def, (hx_fd q).fderiv]
  have hya : ∀ q, pdA y q = 0 := fun q ↦ by simp [pdA_def, (hy_fd q).fderiv]
  have hyb : ∀ q, pdB y q = Real.exp (-q.2.2) := fun q ↦ by simp [pdB_def, (hy_fd q).fderiv]
  have hFa : ∀ q, pdA F q = 1 := fun q ↦ by simp [pdA_def, (hF_fd q).fderiv]
  have hFb : ∀ q, pdB F q = 1 := fun q ↦ by simp [pdB_def, (hF_fd q).fderiv]
  have hFt : ∀ q, pdT F q = 0 := fun q ↦ by simp [pdT_def, (hF_fd q).fderiv]
  have hΔ : ∀ q, jacDelta x y q = 1 := fun q ↦ by
    simp [jacDelta_def, hxa, hxb, hya, hyb, ← Real.exp_add]
  have hinvX_fun : invDerivX x y F = fun q ↦ Real.exp (-q.2.2) := by
    ext q; simp [invDerivX_def, hyb, hya, hFa, hFb, hΔ]
  have hinvY_fun : invDerivY x y F = fun q ↦ Real.exp q.2.2 := by
    ext q; simp [invDerivY_def, hxb, hxa, hFa, hFb, hΔ]
  have hFt_fun : pdT F = fun _ ↦ 0 := funext hFt
  have hinvX_dt : invDerivX x y (pdT F) (0, 0, 0) = 0 := by
    simp [invDerivX_def, hFt_fun, pdA_def, pdB_def]
  have hinvY_dt : invDerivY x y (pdT F) (0, 0, 0) = 0 := by
    simp [invDerivY_def, hFt_fun, pdA_def, pdB_def]
  have hdt_invX : pdT (invDerivX x y F) (0, 0, 0) = -1 := by
    rw [hinvX_fun]; simp [pdT_def, (hexp_neg (0, 0, 0)).fderiv]
  have hdt_invY : pdT (invDerivY x y F) (0, 0, 0) = 1 := by
    rw [hinvY_fun]; simp [pdT_def, (hexp_pos (0, 0, 0)).fderiv]
  rw [hdt_invX, hinvX_dt, hdt_invY, hinvY_dt]; norm_num

end ParticleRelabelling

end Papers.arxiv_2304_10913
