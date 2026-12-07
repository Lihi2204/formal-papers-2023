module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Valenzuela, "Quantization of
   counterexamples to Dirac's conjecture", arXiv:2306.03080 (v2),
   https://arxiv.org/abs/2306.03080. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03080.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Total Hamiltonian Dynamics and Least-Action Variational Principle

Formalizes the Legendre-transform bridge, canonical orthonormal-coordinate Poisson brackets, total
Hamiltonian equations of motion `df/dt = {f, H_T}`, and both forward and converse total
Hamiltonian least-action principles from Section 2 of Mauricio Valenzuela, *Quantization of
counterexamples to Dirac's conjecture* (`arXiv:2306.03080v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2306_03080.canonicalEnergy_eq_legendreHamiltonian_of_path`,
  `Papers.arxiv_2306_03080.canonicalEnergy_eq_legendreHamiltonian`,
  `Papers.arxiv_2306_03080.hamiltonianVectorField_canonical_eq`: equivalence between the
  canonical energy and Legendre Hamiltonian on the primary constraint surface.
* `Papers.arxiv_2306_03080.stdSymplecticForm_poissonBracket_eq_sum_orthonormal`: coordinate
  expression of the canonical Poisson bracket in an orthonormal basis.
* `Papers.arxiv_2306_03080.hamiltonianVectorField_totalHamiltonian`,
  `Papers.arxiv_2306_03080.poissonBracket_totalHamiltonian_left`,
  `Papers.arxiv_2306_03080.hasDerivAt_comp_of_isTotalHamiltonianTraj`: total Hamiltonian
  vector fields, split brackets, and observable evolution.
* `Papers.arxiv_2306_03080.hasDerivAt_totalHamiltonianAction`,
  `Papers.arxiv_2306_03080.hasDerivAt_totalHamiltonianAction_of_isTotalHamiltonianTraj`,
  `Papers.arxiv_2306_03080.isTotalHamiltonianTraj_of_stationaryAction`: first variation and
  forward/converse least-action equivalence.

## Source correspondence

`main.tex` (Section 2, `arXiv:2306.03080v2`):
* Eq. (1) (`main.tex:144–146`) and lines 148–156: `canonicalEnergy_eq_legendreHamiltonian_of_path`,
  `canonicalEnergy_eq_legendreHamiltonian`, `hamiltonianVectorField_canonical_eq`,
  `stdSymplecticForm_poissonBracket_eq_sum_orthonormal`.
* Eqs. (3)–(5) (`main.tex:161–173`) and lines 188–191: `totalHamiltonian_eq_on_surface`,
  `hamiltonianVectorField_totalHamiltonian`, `poissonBracket_totalHamiltonian_left`,
  `hasDerivAt_totalHamiltonianAction_of_isTotalHamiltonianTraj`,
  `isTotalHamiltonianTraj_of_stationaryAction`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2306_03080

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti
open scoped ContDiff Gradient InnerProductSpace Interval Topology

/-! ### Legendre Transform and Orthonormal Poisson Bracket Coordinates -/

section Legendre

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along a differentiable path `γ` in the velocity fiber from `w (linearLegendreMap L (q, v))`
to `v`, whenever `w` is a right inverse of `linearLegendreMap L` on the primary constraint
surface, `legendreHamiltonian L w` at `linearLegendreMap L (q, v)` equals
`canonicalEnergy L q v`. -/
theorem canonicalEnergy_eq_legendreHamiltonian_of_path {L : E × E → ℝ}
    {c₀ : ι → E × StrongDual ℝ E → ℝ} {w : E × StrongDual ℝ E → E} {q v : E}
    (hc : PrimaryConstrained c₀ (linearLegendreMap L (q, v)))
    (hp : ∀ z', PrimaryConstrained c₀ z' → fderiv ℝ (fun u ↦ L (z'.1, u)) (w z') = z'.2)
    {γ γ' : ℝ → E} (hγ0 : γ 0 = w (linearLegendreMap L (q, v))) (hγ1 : γ 1 = v)
    (hγ_cont : ContinuousOn γ (Icc 0 1))
    (hγ_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun u ↦ L (q, u)) (γ t))
    (hfiber : ∀ t ∈ Ioo (0 : ℝ) 1,
      fderiv ℝ (fun u ↦ L (q, u)) (γ t) =
        fderiv ℝ (fun u ↦ L (q, u)) (w (linearLegendreMap L (q, v)))) :
    legendreHamiltonian L w (linearLegendreMap L (q, v)) = canonicalEnergy L q v := by
  let z := linearLegendreMap L (q, v)
  have hpw : fderiv ℝ (fun u ↦ L (q, u)) (w z) = z.2 := by
    simpa [z, linearLegendreMap_fst] using hp z hc
  let g : ℝ → ℝ := fun t ↦ z.2 (γ t) - L (q, γ t)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    refine (z.2.continuous.comp_continuousOn hγ_cont).sub ?_
    intro t ht
    exact (hL t ht).continuousAt.comp_continuousWithinAt (hγ_cont t ht)
  have hg_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt g 0 t := by
    intro t ht
    have htIcc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have h1 : HasDerivAt (fun s ↦ z.2 (γ s)) (z.2 (γ' t)) t :=
      z.2.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    have h2 : HasDerivAt (fun s ↦ L (q, γ s))
        (fderiv ℝ (fun u ↦ L (q, u)) (γ t) (γ' t)) t :=
      (hL t htIcc).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t ht)
    have hf : fderiv ℝ (fun u ↦ L (q, u)) (γ t) = z.2 := (hfiber t ht).trans hpw
    exact (h1.sub h2).congr_deriv (by simp [hf])
  let h : ℝ → ℝ := fun t ↦ g t - t * (g 1 - g 0)
  have hh_cont : ContinuousOn h (Icc 0 1) :=
    hg_cont.sub (continuousOn_id.mul continuousOn_const)
  have hh_eq : h 0 = h 1 := by simp [h]
  have hh_deriv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-(g 1 - g 0)) t := fun t ht ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ s * (g 1 - g 0)) (g 1 - g 0) t := by
      simpa using (hasDerivAt_id t).mul_const (g 1 - g 0)
    exact (hg_deriv t ht).sub hd |>.congr_deriv (by ring)
  obtain ⟨c, _, hc0⟩ := exists_hasDerivAt_eq_zero zero_lt_one hh_cont hh_eq hh_deriv
  have hg_eq : g 0 = g 1 := by linarith
  simpa [g, z, hγ0, hγ1, legendreHamiltonian_apply, canonicalEnergy_apply, linearLegendreMap_fst,
    linearLegendreMap_snd] using hg_eq

/-- Along the Legendre image of `(q, v)` lying on the primary constraint surface, whenever `w`
is a right inverse of `linearLegendreMap L` on the constraint surface (`∂_v L(q, w(q, p)) = p`)
and the velocity segment from `w (linearLegendreMap L (q, v))` to `v` stays in the Legendre
fiber, `legendreHamiltonian L w` equals `canonicalEnergy L q v`. -/
theorem canonicalEnergy_eq_legendreHamiltonian {L : E × E → ℝ}
    {c₀ : ι → E × StrongDual ℝ E → ℝ} {w : E × StrongDual ℝ E → E} {q v : E}
    (hc : PrimaryConstrained c₀ (linearLegendreMap L (q, v)))
    (hp : ∀ z', PrimaryConstrained c₀ z' → fderiv ℝ (fun u ↦ L (z'.1, u)) (w z') = z'.2)
    (hL : ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (fun u ↦ L (q, u))
        ((1 - t) • w (linearLegendreMap L (q, v)) + t • v))
    (hfiber : ∀ t ∈ Ioo (0 : ℝ) 1,
      fderiv ℝ (fun u ↦ L (q, u)) ((1 - t) • w (linearLegendreMap L (q, v)) + t • v) =
        fderiv ℝ (fun u ↦ L (q, u)) (w (linearLegendreMap L (q, v)))) :
    legendreHamiltonian L w (linearLegendreMap L (q, v)) = canonicalEnergy L q v := by
  let v₀ := w (linearLegendreMap L (q, v))
  let γ : ℝ → E := fun t ↦ (1 - t) • v₀ + t • v
  have hγ_deriv : ∀ t, HasDerivAt γ (v - v₀) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • v₀) ((-1 : ℝ) • v₀) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const v₀ |>.congr_deriv
        (by simp)
    have h2 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t :=
      (hasDerivAt_id t).smul_const v
    exact (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  exact canonicalEnergy_eq_legendreHamiltonian_of_path hc hp
    (by simp [γ, v₀]) (by simp [γ])
    (Continuous.continuousOn (continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt))
    (fun t _ ↦ hγ_deriv t) hL hfiber

/-- On the primary constraint surface, if `w` solves `∂_v L = p` along the surface, then the
Hamiltonian vector field of `legendreHamiltonian L w` reproduces `(w, ∂_q L)`. -/
theorem hamiltonianVectorField_canonical_eq [FiniteDimensional ℝ E] {L : E × E → ℝ}
    {c₀ : ι → E × StrongDual ℝ E → ℝ} {w : E × StrongDual ℝ E → E} {z : E × StrongDual ℝ E}
    (hc : PrimaryConstrained c₀ z) (hw : DifferentiableAt ℝ w z)
    (hL : DifferentiableAt ℝ L (z.1, w z))
    (hp : ∀ z', PrimaryConstrained c₀ z' → fderiv ℝ (fun v ↦ L (z'.1, v)) (w z') = z'.2) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (legendreHamiltonian L w) z = (w z, fderiv ℝ (fun q ↦ L (q, w z)) z.1) :=
  hamiltonianVectorField_legendreHamiltonian hw hL (hp z hc)

end Legendre

section PoissonCoords

variable {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype ι]

/-- In any orthonormal basis `b` of a finite-dimensional inner product space `V`, the Poisson
bracket on `V × V` with `stdSymplecticForm` takes the canonical coordinate sum form
`∑ s, (∂F/∂qˢ ∂G/∂pₛ - ∂F/∂pₛ ∂G/∂qˢ)`. -/
theorem stdSymplecticForm_poissonBracket_eq_sum_orthonormal (b : OrthonormalBasis ι ℝ V)
    {F G : V × V → ℝ} {x : V × V} (hF : DifferentiableAt ℝ F x)
    (hG : DifferentiableAt ℝ G x) :
    (stdSymplecticForm (V := V)).poissonBracket F G x =
      ∑ s, (fderiv ℝ (fun q ↦ F (q, x.2)) x.1 (b s) *
          fderiv ℝ (fun p ↦ G (x.1, p)) x.2 (b s) -
        fderiv ℝ (fun p ↦ F (x.1, p)) x.2 (b s) *
          fderiv ℝ (fun q ↦ G (q, x.2)) x.1 (b s)) := by
  have hasGradSplit : ∀ {H : V × V → ℝ}, DifferentiableAt ℝ H x →
      HasFDerivAt H
        ((innerSL ℝ (∇ (fun q ↦ H (q, x.2)) x.1)).coprod
          (innerSL ℝ (∇ (fun p ↦ H (x.1, p)) x.2))) x := by
    intro H hH
    refine hH.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hH v]
    simp [coprod_apply, innerSL_apply_apply, inner_gradient_left]
  rw [stdSymplecticForm_poissonBracket (hasGradSplit hF) (hasGradSplit hG)]
  have h1 : ⟪∇ (fun q ↦ F (q, x.2)) x.1, ∇ (fun p ↦ G (x.1, p)) x.2⟫_ℝ =
      ∑ s, fderiv ℝ (fun q ↦ F (q, x.2)) x.1 (b s) *
        fderiv ℝ (fun p ↦ G (x.1, p)) x.2 (b s) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have ha : ⟪∇ (fun q ↦ F (q, x.2)) x.1, b s⟫_ℝ =
        fderiv ℝ (fun q ↦ F (q, x.2)) x.1 (b s) := inner_gradient_left
    have hb : ⟪b s, ∇ (fun p ↦ G (x.1, p)) x.2⟫_ℝ =
        fderiv ℝ (fun p ↦ G (x.1, p)) x.2 (b s) := by
      rw [real_inner_comm]; exact inner_gradient_left
    rw [ha, hb]
  have h2 : ⟪∇ (fun p ↦ F (x.1, p)) x.2, ∇ (fun q ↦ G (q, x.2)) x.1⟫_ℝ =
      ∑ s, fderiv ℝ (fun p ↦ F (x.1, p)) x.2 (b s) *
        fderiv ℝ (fun q ↦ G (q, x.2)) x.1 (b s) := by
    rw [← b.sum_inner_mul_inner]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have ha : ⟪∇ (fun p ↦ F (x.1, p)) x.2, b s⟫_ℝ =
        fderiv ℝ (fun p ↦ F (x.1, p)) x.2 (b s) := inner_gradient_left
    have hb : ⟪b s, ∇ (fun q ↦ G (q, x.2)) x.1⟫_ℝ =
        fderiv ℝ (fun q ↦ G (q, x.2)) x.1 (b s) := by
      rw [real_inner_comm]; exact inner_gradient_left
    rw [ha, hb]
  rw [h1, h2, ← Finset.sum_sub_distrib]

end PoissonCoords

/-! ### Total Hamiltonian and Equations of Motion -/

section TotalHamiltonian

variable {V ι : Type*} [Fintype ι]

/-- On the primary constraint surface, the total Hamiltonian coincides with `H_C`. -/
theorem totalHamiltonian_eq_on_surface {H_C : V → ℝ} {c₀ : ι → V → ℝ} (μ : ι → ℝ) {x : V}
    (hx : PrimaryConstrained c₀ x) :
    totalHamiltonian H_C c₀ μ x = H_C x := by
  simp [totalHamiltonian_apply, (primaryConstrained_iff c₀ x).1 hx]

variable [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Derivative of the total Hamiltonian `H_T = H_C + ∑ i, μ i * c₀ i`. -/
theorem hasFDerivAt_totalHamiltonian {H_C : V → ℝ} {c₀ : ι → V → ℝ} (μ : ι → ℝ)
    {H_C' : V →L[ℝ] ℝ} {c₀' : ι → V →L[ℝ] ℝ} {x : V} (hH : HasFDerivAt H_C H_C' x)
    (hc : ∀ i, HasFDerivAt (c₀ i) (c₀' i) x) :
    HasFDerivAt (totalHamiltonian H_C c₀ μ) (H_C' + ∑ i, μ i • c₀' i) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i, μ i * c₀ i y) (∑ i, μ i • c₀' i) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hc i).const_mul (μ i)
  simpa only [totalHamiltonian_def] using hH.fun_add hsum

theorem differentiableAt_totalHamiltonian {H_C : V → ℝ} {c₀ : ι → V → ℝ} (μ : ι → ℝ) {x : V}
    (hH : DifferentiableAt ℝ H_C x) (hc : ∀ i, DifferentiableAt ℝ (c₀ i) x) :
    DifferentiableAt ℝ (totalHamiltonian H_C c₀ μ) x :=
  (hasFDerivAt_totalHamiltonian μ hH.hasFDerivAt fun i ↦ (hc i).hasFDerivAt).differentiableAt

variable [FiniteDimensional ℝ V]

/-- The Hamiltonian vector field of the total Hamiltonian splits as
`X_{H_T} = X_{H_C} + ∑ i, μ i • X_{c₀ i}`. -/
theorem hamiltonianVectorField_totalHamiltonian (σ : SymplecticForm V) {H_C : V → ℝ}
    {c₀ : ι → V → ℝ} (μ : ι → ℝ) {x : V} (hH : DifferentiableAt ℝ H_C x)
    (hc : ∀ i, DifferentiableAt ℝ (c₀ i) x) :
    σ.hamiltonianVectorField (totalHamiltonian H_C c₀ μ) x =
      σ.hamiltonianVectorField H_C x + ∑ i, μ i • σ.hamiltonianVectorField (c₀ i) x := by
  rw [eq_comm, SymplecticForm.eq_hamiltonianVectorField_iff,
    (hasFDerivAt_totalHamiltonian μ hH.hasFDerivAt fun i ↦ (hc i).hasFDerivAt).fderiv]
  intro v
  simp [map_add, map_sum, map_smul, smul_eq_mul]

/-- The Poisson bracket `{f, H_T}` splits linearly over `H_C` and the primary constraints
`c₀ i`. -/
theorem poissonBracket_totalHamiltonian_left (σ : SymplecticForm V) (f H_C : V → ℝ)
    (c₀ : ι → V → ℝ) (μ : ι → ℝ) {x : V} (hH : DifferentiableAt ℝ H_C x)
    (hc : ∀ i, DifferentiableAt ℝ (c₀ i) x) :
    σ.poissonBracket f (totalHamiltonian H_C c₀ μ) x =
      σ.poissonBracket f H_C x + ∑ i, μ i * σ.poissonBracket f (c₀ i) x := by
  simp only [SymplecticForm.poissonBracket_eq_fderiv,
    hamiltonianVectorField_totalHamiltonian σ μ hH hc, map_add, map_sum, map_smul, smul_eq_mul]

/-- The Poisson bracket `{H_T, f}` splits linearly over `H_C` and the primary constraints
`c₀ i`. -/
theorem poissonBracket_totalHamiltonian_right (σ : SymplecticForm V) (H_C : V → ℝ)
    (c₀ : ι → V → ℝ) (μ : ι → ℝ) (f : V → ℝ) {x : V} (hH : DifferentiableAt ℝ H_C x)
    (hc : ∀ i, DifferentiableAt ℝ (c₀ i) x) :
    σ.poissonBracket (totalHamiltonian H_C c₀ μ) f x =
      σ.poissonBracket H_C f x + ∑ i, μ i * σ.poissonBracket (c₀ i) f x := by
  rw [← σ.neg_poissonBracket (totalHamiltonian H_C c₀ μ) f,
    poissonBracket_totalHamiltonian_left σ f H_C c₀ μ hH hc, neg_add, ← Finset.sum_neg_distrib,
    σ.neg_poissonBracket]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_neg, σ.neg_poissonBracket]

/-- **Observable evolution**: along a total Hamiltonian trajectory, any observable `f`
differentiable at `γ t` satisfies `d/dt (f ∘ γ) t = {f, H_T}(γ t)`. -/
theorem hasDerivAt_comp_of_isTotalHamiltonianTraj {σ : SymplecticForm V} {H_C : V → ℝ}
    {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V} (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ)
    {f : V → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (γ t)) :
    HasDerivAt (f ∘ γ) (σ.poissonBracket f (totalHamiltonian H_C c₀ (μ t)) (γ t)) t := by
  rw [SymplecticForm.poissonBracket_eq_fderiv]
  exact hf.hasFDerivAt.comp_hasDerivAt t (hγ.hasDerivAt t)

/-- **Split observable evolution**: along a total Hamiltonian trajectory,
`d/dt (f ∘ γ) t = {f, H_C}(γ t) + ∑ i, μ t i * {f, c₀ i}(γ t)`. -/
theorem hasDerivAt_comp_split_of_isTotalHamiltonianTraj {σ : SymplecticForm V} {H_C : V → ℝ}
    {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V} (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ)
    {f : V → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (γ t))
    (hH : DifferentiableAt ℝ H_C (γ t)) (hc : ∀ i, DifferentiableAt ℝ (c₀ i) (γ t)) :
    HasDerivAt (f ∘ γ)
      (σ.poissonBracket f H_C (γ t) + ∑ i, μ t i * σ.poissonBracket f (c₀ i) (γ t)) t := by
  rw [← poissonBracket_totalHamiltonian_left σ f H_C c₀ (μ t) hH hc]
  exact hasDerivAt_comp_of_isTotalHamiltonianTraj hγ hf

/-- Primary consistency condition along a total Hamiltonian trajectory: `{c₀ i, H_T}(γ t) = 0`. -/
theorem primary_poissonBracket_eq_zero_of_isTotalHamiltonianTraj {σ : SymplecticForm V}
    {H_C : V → ℝ} {c₀ : ι → V → ℝ} {μ : ℝ → ι → ℝ} {γ : ℝ → V}
    (hγ : IsTotalHamiltonianTraj σ H_C c₀ μ γ) (t : ℝ) (i : ι)
    (hc : DifferentiableAt ℝ (c₀ i) (γ t)) :
    σ.poissonBracket (c₀ i) (totalHamiltonian H_C c₀ (μ t)) (γ t) = 0 := by
  have hd := hasDerivAt_comp_of_isTotalHamiltonianTraj hγ hc
  have hconst : c₀ i ∘ γ = fun _ ↦ (0 : ℝ) := funext fun s ↦ hγ.primary_eq_zero s i
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const t (0 : ℝ))

end TotalHamiltonian

/-! ### Hamiltonian Least-Action Variational Principle -/

section ActionPrinciple

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

private lemma continuousAt_finset_sum' {α β ι' : Type*} [TopologicalSpace α]
    [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β] (s : Finset ι') {f : ι' → α → β}
    {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x ↦ ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **First variation formula for the total Hamiltonian action.** For a smooth family
`(Q, P, M)` with `Q` `C²` and `P, M` `C¹` near `{0} × [a, b]`, and `H_C, c₀ i` `C¹` along the
central curve `(Q 0, P 0)`, the derivative at `s = 0` of `totalHamiltonianAction` equals the
endpoint term `p(b)(δq(b)) - p(a)(δq(a))` plus the integral of the symplectic residual and
primary constraint multiplier variations. -/
theorem hasDerivAt_totalHamiltonianAction {H_C : E × StrongDual ℝ E → ℝ}
    {c₀ : ι → E × StrongDual ℝ E → ℝ} {Q : ℝ → ℝ → E} {P : ℝ → ℝ → StrongDual ℝ E}
    {M : ℝ → ℝ → ι → ℝ} {a b : ℝ}
    (hQ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hP : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry P) (0, t))
    (hM : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry M) (0, t))
    (hH : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 H_C (Q 0 t, P 0 t))
    (hc : ∀ i, ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (c₀ i) (Q 0 t, P 0 t)) :
    HasDerivAt (fun s ↦ totalHamiltonianAction H_C c₀ (Q s) (P s) (M s) a b)
      (P 0 b (deriv (fun s ↦ Q s b) 0) - P 0 a (deriv (fun s ↦ Q s a) 0) +
        ∫ t in a..b,
          (strongDualCotangentSymplecticForm (deriv (Q 0) t, deriv (P 0) t)
              (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
            fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
              (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
            ∑ i, deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t))) 0 := by
  let G : ℝ × ℝ → ℝ := fun z ↦
    uncurry P z (fderiv ℝ (uncurry Q) z (0, 1)) -
      totalHamiltonian H_C c₀ (uncurry M z) (uncurry Q z, uncurry P z)
  have hQapp : ∀ {s t : ℝ}, DifferentiableAt ℝ (uncurry Q) (s, t) →
      fderiv ℝ (uncurry Q) (s, t) (0, 1) = deriv (Q s) t := fun h ↦
    (hasDerivAt_slice_right h).deriv.symm
  have hGc : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 G (0, t) := by
    intro t ht
    have hQv : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ (uncurry Q) z (0, 1)) (0, t) :=
      ((hQ t ht).fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
    have h1 : ContDiffAt ℝ 1 (fun z ↦ uncurry P z (fderiv ℝ (uncurry Q) z (0, 1))) (0, t) :=
      (hP t ht).clm_apply hQv
    have hQP : ContDiffAt ℝ 1 (fun z ↦ (uncurry Q z, uncurry P z)) (0, t) :=
      ((hQ t ht).of_le one_le_two).prodMk (hP t ht)
    have h2 : ContDiffAt ℝ 1 (fun z ↦ H_C (uncurry Q z, uncurry P z)) (0, t) :=
      (hH t ht).comp (0, t) hQP
    have h3 : ContDiffAt ℝ 1 (fun z ↦ ∑ i, uncurry M z i * c₀ i (uncurry Q z, uncurry P z))
        (0, t) :=
      ContDiffAt.sum fun i _ ↦ ((contDiffAt_pi.1 (hM t ht) i).mul
        ((hc i t ht).comp (0, t) hQP))
    exact (h1.sub (h2.add h3)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp only [G, totalHamiltonian_apply])
  have hWo : IsOpen {z : ℝ × ℝ | ContDiffAt ℝ 1 G z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨-, hGderiv⟩ := hasDerivAt_intervalIntegral_of_contDiffOn hWo
    (fun z hz ↦ (hz : ContDiffAt ℝ 1 G z).contDiffWithinAt) (x₀ := 0)
    (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hGc t ht)
  have hVo : IsOpen {z : ℝ × ℝ | ContDiffAt ℝ 2 (uncurry Q) z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨U, V, hUo, -, h0U, hV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_uIcc hVo (by rintro ⟨s, t⟩ ⟨hs, ht⟩; obtain rfl : s = 0 := hs; exact hQ t ht)
  have haction : (fun s ↦ totalHamiltonianAction H_C c₀ (Q s) (P s) (M s) a b) =ᶠ[𝓝 0]
      fun s ↦ ∫ t in a..b, G (s, t) := by
    filter_upwards [hUo.mem_nhds (h0U rfl)] with s hs
    rw [totalHamiltonianAction_def]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have hst : ContDiffAt ℝ 2 (uncurry Q) (s, t) := hUV ⟨hs, hV ht⟩
    simp only [G, hQapp (hst.differentiableAt two_ne_zero), uncurry_apply_pair]
  have hderivPt : ∀ t ∈ uIcc a b, fderiv ℝ G (0, t) (1, 0) =
      deriv (fun s ↦ P s t) 0 (deriv (Q 0) t) + P 0 t (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) -
        fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
          (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
        ∑ i, deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t) := by
    intro t ht
    have hQs : HasDerivAt (fun s ↦ Q s t) (deriv (fun s ↦ Q s t) 0) 0 :=
      (show HasDerivAt (fun s ↦ Q s t) (fderiv ℝ (uncurry Q) (0, t) (1, 0)) 0 from
        (((hQ t ht).differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt.hasDerivAt
    have hPs : HasDerivAt (fun s ↦ P s t) (deriv (fun s ↦ P s t) 0) 0 :=
      (show HasDerivAt (fun s ↦ P s t) (fderiv ℝ (uncurry P) (0, t) (1, 0)) 0 from
        (((hP t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt.hasDerivAt
    have hMs : ∀ i, HasDerivAt (fun s ↦ M s t i) (deriv (fun s ↦ M s t i) 0) 0 := fun i ↦
      (show HasDerivAt (fun s ↦ M s t i) (fderiv ℝ (fun z ↦ uncurry M z i) (0, t) (1, 0)) 0 from
        (((contDiffAt_pi.1 (hM t ht) i).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt
          0 ((hasDerivAt_id' (0 : ℝ)).prodMk
            (hasDerivAt_const (0 : ℝ) t))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)).differentiableAt.hasDerivAt
    have hQv : HasDerivAt (fun s ↦ fderiv ℝ (uncurry Q) (s, t) (0, 1))
        (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t) 0 := by
      have hD := ((hQ t ht).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hΦ := hasDerivAt_fderiv_apply_fst hD ((0 : ℝ), (1 : ℝ))
      rwa [← deriv_deriv_slice_left (hQ t ht) (by simp)] at hΦ
    have h1 : HasDerivAt (fun s ↦ P s t (fderiv ℝ (uncurry Q) (s, t) (0, 1)))
        (deriv (fun s ↦ P s t) 0 (deriv (Q 0) t) +
          P 0 t (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) 0 := by
      have hc := hPs.clm_apply hQv
      rwa [hQapp ((hQ t ht).differentiableAt two_ne_zero)] at hc
    have hHT : HasDerivAt (fun s ↦ totalHamiltonian H_C c₀ (M s t) (Q s t, P s t))
        (fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
            (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) +
          ∑ i, deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t)) 0 := by
      have hH' := ((hH t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        (hQs.prodMk hPs)
      have hc' : HasDerivAt (fun s ↦ ∑ i, M s t i * c₀ i (Q s t, P s t))
          (∑ i, (deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t) +
            M 0 t i * fderiv ℝ (c₀ i) (Q 0 t, P 0 t)
              (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0))) 0 :=
        HasDerivAt.fun_sum fun i _ ↦ (hMs i).mul
          (((hc i t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
            (hQs.prodMk hPs))
      have hsum := hH'.add hc'
      have hfd := (hasFDerivAt_totalHamiltonian (M 0 t)
        ((hH t ht).differentiableAt one_ne_zero).hasFDerivAt
        fun i ↦ ((hc i t ht).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
      · simp [totalHamiltonian_apply]
      · simp only [hfd, add_apply, sum_apply, smul_apply, smul_eq_mul, Finset.sum_add_distrib]
        ring
    have hG0 : HasDerivAt (fun s ↦ G (s, t)) (fderiv ℝ G (0, t) (1, 0)) 0 :=
      (((hGc t ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) t))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hG1 : HasDerivAt (fun s ↦ G (s, t)) _ 0 := h1.sub hHT
    rw [hG0.unique hG1]
    ring
  have hp0 : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (P 0) t := fun t ht ↦
    (hP t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
  have hδq : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (fun r ↦ deriv (fun s ↦ Q s r) 0) t := fun t ht ↦
    contDiffAt_deriv_slice_left (n := 1) (hQ t ht)
  have hFTC : ∀ t ∈ uIcc a b, HasDerivAt (fun r ↦ P 0 r (deriv (fun s ↦ Q s r) 0))
      (deriv (P 0) t (deriv (fun s ↦ Q s t) 0) +
        P 0 t (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) t := fun t ht ↦
    ((hp0 t ht).differentiableAt one_ne_zero).hasDerivAt.clm_apply
      ((hδq t ht).differentiableAt one_ne_zero).hasDerivAt
  have hintFTC : IntervalIntegrable (fun t ↦
      deriv (P 0) t (deriv (fun s ↦ Q s t) 0) +
        P 0 t (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) volume a b :=
    ContinuousOn.intervalIntegrable fun t ht ↦
      ((((hp0 t ht).derivWithin (m := 0) (by norm_num)).continuousAt.clm_apply
        (hδq t ht).continuousAt).add
        ((hp0 t ht).continuousAt.clm_apply
          ((hδq t ht).derivWithin (m := 0) (by norm_num)).continuousAt)).continuousWithinAt
  have hintRes : IntervalIntegrable (fun t ↦
      strongDualCotangentSymplecticForm (deriv (Q 0) t, deriv (P 0) t)
          (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
        fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
          (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
        ∑ i, deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t)) volume a b := by
    have hq0 : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (Q 0) t := fun t ht ↦
      (hQ t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt
    have hδp : ∀ t ∈ uIcc a b, ContDiffAt ℝ 0 (fun r ↦ deriv (fun s ↦ P s r) 0) t := fun t ht ↦
      contDiffAt_deriv_slice_left (n := 0) (hP t ht)
    have hδM : ∀ i, ∀ t ∈ uIcc a b, ContDiffAt ℝ 0 (fun r ↦ deriv (fun s ↦ M s r i) 0) t :=
      fun i t ht ↦ contDiffAt_deriv_slice_left (n := 0) (contDiffAt_pi.1 (hM t ht) i)
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hq'c : ContinuousAt (deriv (Q 0)) t :=
      ((hq0 t ht).derivWithin (m := 1) (by norm_num)).continuousAt
    have hp'c : ContinuousAt (deriv (P 0)) t :=
      ((hp0 t ht).derivWithin (m := 0) (by norm_num)).continuousAt
    have hsymp : ContinuousAt (fun r ↦ strongDualCotangentSymplecticForm
        (deriv (Q 0) r, deriv (P 0) r)
        (deriv (fun s ↦ Q s r) 0, deriv (fun s ↦ P s r) 0)) t := by
      simp only [strongDualCotangentSymplecticForm_apply]
      exact ((hδp t ht).continuousAt.clm_apply hq'c).sub (hp'c.clm_apply (hδq t ht).continuousAt)
    have hQPt : ContinuousAt (fun r ↦ (Q 0 r, P 0 r)) t :=
      ((hq0 t ht).of_le one_le_two).continuousAt.prodMk (hp0 t ht).continuousAt
    have hMc : ContinuousAt (M 0) t :=
      ((hM t ht).comp t (contDiff_prodMk_right (0 : ℝ)).contDiffAt).continuousAt
    have hfHT : ContinuousAt (fun r ↦ fderiv ℝ (totalHamiltonian H_C c₀ (M 0 r))
        (Q 0 r, P 0 r) (deriv (fun s ↦ Q s r) 0, deriv (fun s ↦ P s r) 0)) t := by
      have hfdH : ContinuousAt (fun r ↦ fderiv ℝ H_C (Q 0 r, P 0 r)) t :=
        ((hH t ht).fderiv_right (m := 0) le_rfl).continuousAt.comp
          (f := fun r ↦ (Q 0 r, P 0 r)) hQPt
      have hfdc : ∀ i, ContinuousAt (fun r ↦ fderiv ℝ (c₀ i) (Q 0 r, P 0 r)) t := fun i ↦
        ((hc i t ht).fderiv_right (m := 0) le_rfl).continuousAt.comp
          (f := fun r ↦ (Q 0 r, P 0 r)) hQPt
      have hcongr : (fun r ↦ fderiv ℝ (totalHamiltonian H_C c₀ (M 0 r)) (Q 0 r, P 0 r)
            (deriv (fun s ↦ Q s r) 0, deriv (fun s ↦ P s r) 0)) =ᶠ[𝓝 t]
          fun r ↦ fderiv ℝ H_C (Q 0 r, P 0 r)
              (deriv (fun s ↦ Q s r) 0, deriv (fun s ↦ P s r) 0) +
            ∑ i, M 0 r i * fderiv ℝ (c₀ i) (Q 0 r, P 0 r)
              (deriv (fun s ↦ Q s r) 0, deriv (fun s ↦ P s r) 0) := by
        have hnhdsH : ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 1 H_C (Q 0 r, P 0 r) :=
          hQPt.eventually ((hH t ht).eventually (by simp))
        have hnhdsc : ∀ i, ∀ᶠ r in 𝓝 t, ContDiffAt ℝ 1 (c₀ i) (Q 0 r, P 0 r) := fun i ↦
          hQPt.eventually ((hc i t ht).eventually (by simp))
        filter_upwards [hnhdsH, Filter.eventually_all.2 hnhdsc] with r hrH hrc
        rw [(hasFDerivAt_totalHamiltonian (M 0 r) (hrH.differentiableAt one_ne_zero).hasFDerivAt
          fun i ↦ ((hrc i).differentiableAt one_ne_zero).hasFDerivAt).fderiv]
        simp
      refine ContinuousAt.congr ?_ hcongr.symm
      exact (hfdH.clm_apply ((hδq t ht).continuousAt.prodMk (hδp t ht).continuousAt)).add
        (continuousAt_finset_sum' _ fun i _ ↦
          ((continuousAt_pi.1 hMc i).mul
            ((hfdc i).clm_apply ((hδq t ht).continuousAt.prodMk (hδp t ht).continuousAt))))
    have hcM : ContinuousAt (fun r ↦ ∑ i, deriv (fun s ↦ M s r i) 0 * c₀ i (Q 0 r, P 0 r)) t :=
      continuousAt_finset_sum' _ fun i _ ↦
        (hδM i t ht).continuousAt.mul
          (((hc i t ht).continuousAt).comp (f := fun r ↦ (Q 0 r, P 0 r)) hQPt)
    exact ((hsymp.sub hfHT).sub hcM).continuousWithinAt
  refine (hGderiv.congr_of_eventuallyEq haction).congr_deriv ?_
  have heq : (∫ t in a..b, fderiv ℝ G (0, t) (1, 0)) =
      ∫ t in a..b,
        ((deriv (P 0) t (deriv (fun s ↦ Q s t) 0) +
            P 0 t (deriv (fun r ↦ deriv (fun s ↦ Q s r) 0) t)) +
          (strongDualCotangentSymplecticForm (deriv (Q 0) t, deriv (P 0) t)
              (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
            fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
              (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) -
            ∑ i, deriv (fun s ↦ M s t i) 0 * c₀ i (Q 0 t, P 0 t))) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [hderivPt t ht, strongDualCotangentSymplecticForm_apply]
    ring
  rw [heq, intervalIntegral.integral_add hintFTC hintRes,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC hintFTC]

/-- **Forward Hamiltonian least-action principle**: along a total Hamiltonian trajectory `(q, p)`
with multipliers `μ`, any fixed-endpoint variation `(Q, P, M)` leaves `totalHamiltonianAction`
stationary at `s = 0`. -/
theorem hasDerivAt_totalHamiltonianAction_of_isTotalHamiltonianTraj
    {H_C : E × StrongDual ℝ E → ℝ} {c₀ : ι → E × StrongDual ℝ E → ℝ}
    {q : ℝ → E} {p : ℝ → StrongDual ℝ E} {μ : ℝ → ι → ℝ}
    {Q : ℝ → ℝ → E} {P : ℝ → ℝ → StrongDual ℝ E} {M : ℝ → ℝ → ι → ℝ} {a b : ℝ}
    [FiniteDimensional ℝ E]
    (hγ : IsTotalHamiltonianTraj strongDualCotangentSymplecticForm H_C c₀ μ (fun t ↦ (q t, p t)))
    (hQ0 : Q 0 = q) (hP0 : P 0 = p) (hM0 : M 0 = μ)
    (hQa : (fun s ↦ Q s a) =ᶠ[𝓝 0] fun _ ↦ q a)
    (hQb : (fun s ↦ Q s b) =ᶠ[𝓝 0] fun _ ↦ q b)
    (hQ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t))
    (hP : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry P) (0, t))
    (hM : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry M) (0, t))
    (hH : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 H_C (q t, p t))
    (hc : ∀ i, ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (c₀ i) (q t, p t)) :
    HasDerivAt (fun s ↦ totalHamiltonianAction H_C c₀ (Q s) (P s) (M s) a b) 0 0 := by
  subst hQ0; subst hP0; subst hM0
  refine (hasDerivAt_totalHamiltonianAction hQ hP hM hH hc).congr_deriv ?_
  rw [hQa.deriv_eq, hQb.deriv_eq]
  simp only [deriv_const', map_zero, sub_self, zero_add]
  refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  have ht := hγ.hasDerivAt t
  have hqd : HasDerivAt (Q 0) (deriv (Q 0) t) t := ht.differentiableAt.fst.hasDerivAt
  have hpd : HasDerivAt (P 0) (deriv (P 0) t) t := ht.differentiableAt.snd.hasDerivAt
  have hprod : (deriv (Q 0) t, deriv (P 0) t) =
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t) :=
    (hqd.prodMk hpd).unique ht
  have h_app : (strongDualCotangentSymplecticForm (V := E)).toBilinForm
        ((strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t))
        (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) =
      fderiv ℝ (totalHamiltonian H_C c₀ (M 0 t)) (Q 0 t, P 0 t)
        (deriv (fun s ↦ Q s t) 0, deriv (fun s ↦ P s t) 0) :=
    SymplecticForm.apply_hamiltonianVectorField _ _ _ _
  rw [hprod, h_app]
  simp [hγ.primary_eq_zero t]

/-- **Converse Hamiltonian least-action principle**: if `(q, p, μ)` is stationary for
`totalHamiltonianAction` under all `C²/C¹/C¹` fixed-endpoint variations on every interval `[a, b]`,
then `(q, p)` is a `IsTotalHamiltonianTraj` of `(strongDualCotangentSymplecticForm, H_C, c₀, μ)`. -/
theorem isTotalHamiltonianTraj_of_stationaryAction [FiniteDimensional ℝ E]
    {H_C : E × StrongDual ℝ E → ℝ} {c₀ : ι → E × StrongDual ℝ E → ℝ}
    {q : ℝ → E} {p : ℝ → StrongDual ℝ E} {μ : ℝ → ι → ℝ}
    (hq : ∀ t, ContDiffAt ℝ 2 q t) (hp : ∀ t, ContDiffAt ℝ 1 p t)
    (hμ : ∀ t, ContDiffAt ℝ 1 μ t)
    (hH : ∀ t, ContDiffAt ℝ 1 H_C (q t, p t))
    (hc : ∀ i t, ContDiffAt ℝ 1 (c₀ i) (q t, p t))
    (hstat : ∀ (a b : ℝ) (Q : ℝ → ℝ → E) (P : ℝ → ℝ → StrongDual ℝ E) (M : ℝ → ℝ → ι → ℝ),
      Q 0 = q → P 0 = p → M 0 = μ →
      (∀ᶠ s in 𝓝 0, Q s a = q a) → (∀ᶠ s in 𝓝 0, Q s b = q b) →
      (∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t)) →
      (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry P) (0, t)) →
      (∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry M) (0, t)) →
      HasDerivAt (fun s ↦ totalHamiltonianAction H_C c₀ (Q s) (P s) (M s) a b) 0 0) :
    IsTotalHamiltonianTraj strongDualCotangentSymplecticForm H_C c₀ μ (fun t ↦ (q t, p t)) := by
  classical
  have hloc (t₀ : ℝ) :
      (∀ i, c₀ i (q t₀, p t₀) = 0) ∧
      (∀ η : StrongDual ℝ E, η (deriv q t₀) =
        fderiv ℝ (totalHamiltonian H_C c₀ (μ t₀)) (q t₀, p t₀) (0, η)) ∧
      (∀ v : E, -deriv p t₀ v =
        fderiv ℝ (totalHamiltonian H_C c₀ (μ t₀)) (q t₀, p t₀) (v, 0)) := by
    set a := t₀ - 1
    set b := t₀ + 1
    have ht₀ : t₀ ∈ uIoo a b := by
      rw [uIoo_of_le (by linarith)]
      exact ⟨by linarith, by linarith⟩
    have hfd_cont : ContinuousOn (fun t ↦ fderiv ℝ (totalHamiltonian H_C c₀ (μ t)) (q t, p t))
        (uIoo a b) := by
      intro t _
      have hQPt : ContinuousAt (fun r ↦ (q r, p r)) t :=
        ((hq t).of_le one_le_two).continuousAt.prodMk (hp t).continuousAt
      have hcongr : (fun r ↦ fderiv ℝ (totalHamiltonian H_C c₀ (μ r)) (q r, p r)) =ᶠ[𝓝 t]
          fun r ↦ fderiv ℝ H_C (q r, p r) + ∑ i, μ r i • fderiv ℝ (c₀ i) (q r, p r) := by
        filter_upwards [hQPt.eventually ((hH t).eventually (by simp)),
          Filter.eventually_all.2 fun i ↦ hQPt.eventually ((hc i t).eventually (by simp))] with
            r hrH hrc
        exact (hasFDerivAt_totalHamiltonian (μ r) (hrH.differentiableAt one_ne_zero).hasFDerivAt
          fun i ↦ ((hrc i).differentiableAt one_ne_zero).hasFDerivAt).fderiv
      refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hcongr.symm)
      exact (((hH t).fderiv_right (m := 0) le_rfl).continuousAt.comp
          (f := fun r ↦ (q r, p r)) hQPt).add
        (continuousAt_finset_sum' _ fun i _ ↦
          ((continuousAt_pi.1 (hμ t).continuousAt i).smul
            (((hc i t).fderiv_right (m := 0) le_rfl).continuousAt.comp
              (f := fun r ↦ (q r, p r)) hQPt)))
    have hvanish : ∀ (g : ℝ → ℝ), ContinuousOn g (uIoo a b) →
        (∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ uIoo a b →
          ∫ t in a..b, ψ t * g t = 0) →
        g t₀ = 0 := by
      intro g hg htest
      have htest' : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ uIoo a b →
          ∫ t, ψ t • g t = 0 := by
        intro ψ hψ hcψ hψU
        have h1 : ∫ t in a..b, ψ t * g t = 0 := htest ψ hψ hcψ hψU
        have h2 := intervalIntegral.abs_integral_eq_abs_integral_uIoc (fun t ↦ ψ t • g t)
          (a := a) (b := b) (μ := volume)
        simp only [smul_eq_mul] at h2 ⊢
        rw [h1, abs_zero, eq_comm, abs_eq_zero] at h2
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_, h2]
        rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Ioo_subset_Ioc_self (hψU h)), zero_mul]
      have hae := (isOpen_Ioo : IsOpen (uIoo a b)).ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hg.locallyIntegrableOn measurableSet_Ioo) htest'
      exact Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioo).mpr hae) isOpen_Ioo
        hg continuousOn_const ht₀
    refine ⟨fun i ↦ ?_, fun η ↦ ?_, fun v ↦ ?_⟩
    · refine hvanish (fun t ↦ c₀ i (q t, p t)) (fun t _ ↦
        ((hc i t).continuousAt.comp (f := fun r ↦ (q r, p r))
          (((hq t).of_le one_le_two).continuousAt.prodMk
            (hp t).continuousAt)).continuousWithinAt)
        fun ψ hψ _ hψU ↦ ?_
      let M : ℝ → ℝ → ι → ℝ := fun s t j ↦ μ t j + if j = i then s * ψ t else 0
      have hM : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry M) (0, t) := by
        intro t _
        have hμ0 : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ μ z.2) ((0 : ℝ), t) :=
          (hμ t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ))
        refine contDiffAt_pi.2 fun j ↦ ?_
        by_cases hj : j = i
        · have heq : (fun z : ℝ × ℝ ↦ uncurry M z j) = fun z ↦ μ z.2 j + z.1 * ψ z.2 := by
            funext ⟨s, t⟩; simp [M, hj]
          rw [heq]
          exact (contDiffAt_pi.1 hμ0 j).add
            (contDiffAt_fst.mul ((hψ.of_le (by simp)).contDiffAt.comp ((0 : ℝ), t)
              (contDiffAt_snd (E := ℝ) (F := ℝ))))
        · have heq : (fun z : ℝ × ℝ ↦ uncurry M z j) = fun z ↦ μ z.2 j := by
            funext ⟨s, t⟩; simp [M, hj]
          rw [heq]
          exact contDiffAt_pi.1 hμ0 j
      have h0 := hstat a b (fun _ ↦ q) (fun _ ↦ p) M rfl rfl (by ext t j; simp [M])
        (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
        (fun t _ ↦ ((hq t).of_le le_rfl).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
        (fun t _ ↦ (hp t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ))) hM
      have h1 := hasDerivAt_totalHamiltonianAction
        (H_C := H_C) (c₀ := c₀) (Q := fun _ ↦ q) (P := fun _ ↦ p) (M := M)
        (fun t _ ↦ ((hq t).of_le le_rfl).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
        (fun t _ ↦ (hp t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ))) hM
        (fun t _ ↦ hH t) (fun j t _ ↦ hc j t)
      have heq := h0.unique h1
      simp only [deriv_const', map_zero, sub_self, zero_add,
        strongDualCotangentSymplecticForm_apply, zero_apply, M] at heq
      have hsum : ∀ t, (∑ j, deriv (fun s ↦ μ t j + if j = i then s * ψ t else 0) 0 *
          c₀ j (q t, p t)) = ψ t * c₀ i (q t, p t) := by
        intro t
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte]
          have hd : HasDerivAt (fun s : ℝ ↦ μ t i + s * ψ t) (ψ t) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ψ t)).const_add (μ t i)
          rw [hd.deriv]
        · intro j _ hj
          simp [hj]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      simp only [hsum, Prod.mk_zero_zero, map_zero, neg_zero, zero_sub] at heq
      simpa [intervalIntegral.integral_neg, neg_eq_zero] using heq.symm
    · rw [← sub_eq_zero]
      refine hvanish (fun t ↦ η (deriv q t) -
          fderiv ℝ (totalHamiltonian H_C c₀ (μ t)) (q t, p t) (0, η)) ?_
        fun ψ hψ _ hψU ↦ ?_
      · intro t ht
        have hq' := (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ η) t).clm_apply
          (((hq t).derivWithin (m := 1) (by norm_num)).continuousAt)
        exact (hq'.sub ((hfd_cont t ht).continuousAt
          (isOpen_Ioo.mem_nhds ht) |>.clm_apply continuousAt_const)).continuousWithinAt
      · let P : ℝ → ℝ → StrongDual ℝ E := fun s t ↦ p t + s • (ψ t • η)
        have hP : ∀ t ∈ uIcc a b, ContDiffAt ℝ 1 (uncurry P) (0, t) := fun t _ ↦
          ((hp t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ))).add (contDiffAt_fst.smul
            (((hψ.of_le (by simp)).contDiffAt.comp ((0 : ℝ), t)
              (contDiffAt_snd (E := ℝ) (F := ℝ))).smul contDiffAt_const))
        have h0 := hstat a b (fun _ ↦ q) P (fun _ ↦ μ) rfl (by ext t; simp [P]) rfl
          (.of_forall fun _ ↦ rfl) (.of_forall fun _ ↦ rfl)
          (fun t _ ↦ ((hq t).of_le le_rfl).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          hP (fun t _ ↦ (hμ t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
        have h1 := hasDerivAt_totalHamiltonianAction
          (H_C := H_C) (c₀ := c₀) (Q := fun _ ↦ q) (P := P) (M := fun _ ↦ μ)
          (fun t _ ↦ ((hq t).of_le le_rfl).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          hP (fun t _ ↦ (hμ t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          (fun t _ ↦ by simpa [P] using hH t) (fun i t _ ↦ by simpa [P] using hc i t)
        have heq := h0.unique h1
        have hdP : ∀ t, deriv (fun s ↦ P s t) 0 = ψ t • η := fun t ↦ by
          have hd : HasDerivAt (fun (s : ℝ) ↦ p t + s • (ψ t • η)) (ψ t • η) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (ψ t • η)).const_add (p t))
          exact hd.deriv
        have hP0 : ∀ t, P 0 t = p t := fun t ↦ by simp [P]
        simp only [deriv_const', map_zero, sub_self, zero_add, hdP,
          strongDualCotangentSymplecticForm_apply, hP0, zero_mul, Finset.sum_const_zero,
          sub_zero] at heq
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans heq.symm
        rw [show ((0 : E), ψ t • η) = ψ t • ((0 : E), η) by simp [Prod.smul_mk],
          map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        ring
    · rw [← sub_eq_zero]
      refine hvanish (fun t ↦ -deriv p t v -
          fderiv ℝ (totalHamiltonian H_C c₀ (μ t)) (q t, p t) (v, 0)) ?_
        fun ψ hψ _ hψU ↦ ?_
      · intro t ht
        have hp' := ((((hp t).derivWithin (m := 0) (by norm_num)).continuousAt.clm_apply
          (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ v) t)).neg)
        exact (hp'.sub ((hfd_cont t ht).continuousAt
          (isOpen_Ioo.mem_nhds ht) |>.clm_apply continuousAt_const)).continuousWithinAt
      · have hψ0 : ∀ t ∉ uIoo a b, ψ t = 0 := fun t ht ↦
          image_eq_zero_of_notMem_tsupport fun h ↦ ht (hψU h)
        let Q : ℝ → ℝ → E := fun s t ↦ q t + s • (ψ t • v)
        have hQ : ∀ t ∈ uIcc a b, ContDiffAt ℝ 2 (uncurry Q) (0, t) := fun t _ ↦
          ((hq t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ))).add (contDiffAt_fst.smul
            (((hψ.of_le (by simp)).contDiffAt.comp ((0 : ℝ), t)
              (contDiffAt_snd (E := ℝ) (F := ℝ))).smul contDiffAt_const))
        have h0 := hstat a b Q (fun _ ↦ p) (fun _ ↦ μ) (by ext t; simp [Q]) rfl rfl
          (.of_forall fun s ↦ by simp [Q, hψ0 a left_notMem_uIoo])
          (.of_forall fun s ↦ by simp [Q, hψ0 b right_notMem_uIoo])
          hQ (fun t _ ↦ (hp t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          (fun t _ ↦ (hμ t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
        have h1 := hasDerivAt_totalHamiltonianAction
          (H_C := H_C) (c₀ := c₀) (Q := Q) (P := fun _ ↦ p) (M := fun _ ↦ μ)
          hQ (fun t _ ↦ (hp t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          (fun t _ ↦ (hμ t).comp ((0 : ℝ), t) (contDiffAt_snd (E := ℝ) (F := ℝ)))
          (fun t _ ↦ by simpa [Q] using hH t) (fun i t _ ↦ by simpa [Q] using hc i t)
        have heq := h0.unique h1
        have hdQ : ∀ t, deriv (fun s ↦ Q s t) 0 = ψ t • v := fun t ↦ by
          have hd : HasDerivAt (fun (s : ℝ) ↦ q t + s • (ψ t • v)) (ψ t • v) 0 := by
            simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (ψ t • v)).const_add (q t))
          exact hd.deriv
        have hQ0 : ∀ t, Q 0 t = q t := fun t ↦ by simp [Q]
        simp only [deriv_const', hdQ, hψ0 a left_notMem_uIoo, hψ0 b right_notMem_uIoo,
          zero_smul, map_zero, sub_self, zero_add, strongDualCotangentSymplecticForm_apply,
          zero_apply, zero_sub, hQ0, zero_mul, Finset.sum_const_zero, sub_zero] at heq
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).trans heq.symm
        rw [show (ψ t • v, (0 : StrongDual ℝ E)) = ψ t • (v, (0 : StrongDual ℝ E)) by
            simp [Prod.smul_mk],
          map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        ring
  refine ⟨fun t ↦ ?_, fun t i ↦ (hloc t).1 i⟩
  have hqd : HasDerivAt q (deriv q t) t :=
    ((hq t).differentiableAt two_ne_zero).hasDerivAt
  have hpd : HasDerivAt p (deriv p t) t :=
    ((hp t).differentiableAt one_ne_zero).hasDerivAt
  have hpair : HasDerivAt (fun s ↦ (q s, p s)) (deriv q t, deriv p t) t := hqd.prodMk hpd
  have hvf : (deriv q t, deriv p t) =
      (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (totalHamiltonian H_C c₀ (μ t)) (q t, p t) := by
    rw [SymplecticForm.eq_hamiltonianVectorField_iff]
    rintro ⟨v, η⟩
    dsimp only
    have hsymp : (strongDualCotangentSymplecticForm (V := E)).toBilinForm
        (deriv q t, deriv p t) (v, η) = η (deriv q t) - deriv p t v :=
      strongDualCotangentSymplecticForm_apply (deriv q t, deriv p t) (v, η)
    rw [hsymp, sub_eq_add_neg, (hloc t).2.1 η, (hloc t).2.2 v,
      show (v, η) = (v, (0 : StrongDual ℝ E)) + ((0 : E), η) by ext <;> simp, map_add]
    ring
  rwa [← hvf]

end ActionPrinciple

end

end Papers.arxiv_2306_03080
