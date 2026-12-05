module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Cherniha, "Comments on the paper
   \"Solutions of Multitime Reaction-Diffusion PDE\"", arXiv:2302.12608,
   https://arxiv.org/abs/2302.12608v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12608/README.md.
-/

public import Papers.arxiv_2302_12608.Characteristics

import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Method of Differential Constraints and Moving-Frame Reductions

This module formalizes the core structural theorems of Section 1 of
`arXiv:2302.12608`:

1. **Moving-frame spatial-shift equivalence**: for any differentiable
   shift $c(\tau)$ solving $\sum_{i=1}^m \partial_{\tau^i} c(\tau) = k$, the profile
   $u(\tau, x) = \phi(\tau, x + c(\tau))$ solves the canonical reaction-diffusion PDE
   if and only if $\phi$ solves the convective reaction-diffusion PDE. In
   particular, choosing $c(\tau) = k v(\tau) + P_1(\tau)$ yields Proposition 1 and
   its converse, while $c(\tau) = k \tau^m$ yields the moving-frame rewrite.
2. **Method of differential constraints (`\label{8}`–`\label{11}`)**: imposing the linear
   constraint $\sum_{i=1}^m \partial_{\tau^i} \tilde{u} = 0$ on reduces the PDE
   to an ordinary differential equation in $y = x + k\tau^m$ parameterized by the
   characteristic invariants $\omega_j = \tau^m - \tau^j$, producing exact solutions
   $u(\tau, x) = \psi(\omega_1, \dots, \omega_{m-1}, x + k\tau^m)$ and plane-wave
   solutions for $m = 1$.
3. **General solution representation**: combining the general solutions of the linear
   constraints reduces Proposition 1 to
   $u(\tau, x) = \phi(\tau, x + k\tau^m + P(\omega_1, \dots, \omega_{m-1}))$.

## Main declarations

* `Papers.arxiv_2302_12608.IsConvectiveRDSolOn.comp_spatialShift`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_comp_spatialShift_iff`: general moving-frame
  equivalence between and.
* `Papers.arxiv_2302_12608.isCanonicalRDSolOn_propositionOne`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_propositionOne_iff`: Proposition 1
  and Cherniha's two-way equivalence.
* `Papers.arxiv_2302_12608.isCanonicalRDSolOn_movingFrame_iff`: moving-frame equivalence
  $u(\tau, x) = \tilde{u}(\tau, x + k\tau^m)$.
* `Papers.arxiv_2302_12608.isConvectiveRDSolOn_of_reductionODE`,
  `Papers.arxiv_2302_12608.isConvectiveRDSolOn_of_reductionODE_iff`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_methodOfConstraints`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_methodOfConstraints_iff`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_travelingWave_one`: method of differential
  constraints (`\label{8}`–`\label{11}`), two-way ODE characterizations, and $m = 1$ traveling
  waves.
* `Papers.arxiv_2302_12608.isCanonicalRDSolOn_generalizedShift`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_generalizedShift_iff`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_propositionOne_to_generalizedShift`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_propositionTwo_to_generalizedShift`,
  `Papers.arxiv_2302_12608.isCanonicalRDSolOn_travelingWave_one_shifted`: general representation
  and its two-way equivalence, reductions of Proposition 1 and Proposition 2 to, and $m = 1$
  shifted plane-wave reduction.

## Source correspondence

* Source file: `main.tex`.
* `\label{6}`: `isCanonicalRDSolOn_propositionOne`, `isCanonicalRDSolOn_propositionOne_iff`.
* `\label{7}`: `isCanonicalRDSolOn_movingFrame_iff`.
* `\label{8}`, `\label{10}`: `isConvectiveRDSolOn_of_reductionODE`,
  `isConvectiveRDSolOn_of_reductionODE_iff`.
* `\label{11}`: `isCanonicalRDSolOn_methodOfConstraints`,
  `isCanonicalRDSolOn_methodOfConstraints_iff`, `isCanonicalRDSolOn_travelingWave_one`.
* `\label{12}`: `isCanonicalRDSolOn_generalizedShift`,
  `isCanonicalRDSolOn_generalizedShift_iff`,
  `isCanonicalRDSolOn_propositionOne_to_generalizedShift`,
  `isCanonicalRDSolOn_propositionTwo_to_generalizedShift`,
  `isCanonicalRDSolOn_travelingWave_one_shifted`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_12608

open Set Filter Topology TauCeti

/-! ### Moving-frame spatial-shift equivalence -/

section SpatialShiftEquivalence

variable {m n : ℕ} {μ k : ℝ} {f : CoordinateSpace n → ℝ}
  {U V : Set (CoordinateSpace m)} {Ω : Set (CoordinateSpace m × ℝ)}
  {φ : CoordinateSpace m → ℝ → ℝ} {c v P₁ : CoordinateSpace m → ℝ}

/-- For any differentiable shift `c` satisfying $\sum_{i=1}^m \partial_{\tau^i} c(\tau) = k$ on
`U`, pulling back a convective reaction-diffusion solution $\phi$ along
$(\tau, x) \mapsto (\tau, x + c(\tau))$ produces a canonical reaction-diffusion solution. -/
theorem IsConvectiveRDSolOn.comp_spatialShift (hφ : IsConvectiveRDSolOn n μ k f Ω φ)
    (hc_diff : ∀ τ ∈ U, DifferentiableAt ℝ c τ)
    (hc_op : ∀ τ ∈ U, canonicalMultitimeOp c τ = k) :
    IsCanonicalRDSolOn n μ f {p | p.1 ∈ U ∧ (p.1, p.2 + c p.1) ∈ Ω}
      (fun τ x ↦ φ τ (x + c τ)) := by
  refine isCanonicalRDSolOn_iff.mpr fun ⟨τ, x⟩ ⟨hτ, hmem⟩ ↦ ?_
  obtain ⟨hφ_diff, hφ_cd, hφ_pde⟩ := isConvectiveRDSolOn_iff.mp hφ (τ, x + c τ) hmem
  obtain ⟨hu_diff, hu_op⟩ := canonicalMultitimeOp_comp_spatialShift hφ_diff (hc_diff τ hτ)
  have hu_cd : ContDiffAt ℝ n (fun x' ↦ φ τ (x' + c τ)) x :=
    hφ_cd.comp x (contDiffAt_id.add contDiffAt_const)
  have hjet : spatialJet n (fun x' ↦ φ τ (x' + c τ)) x = spatialJet n (φ τ) (x + c τ) :=
    spatialJet_comp_add_right n (φ τ) (c τ) x
  have hiter : iteratedDeriv n (fun x' ↦ φ τ (x' + c τ)) x = iteratedDeriv n (φ τ) (x + c τ) :=
    congrFun (iteratedDeriv_comp_add_const n (φ τ) (c τ)) x
  refine ⟨hu_diff, hu_cd, ?_⟩
  rw [hu_op, hc_op τ hτ, hφ_pde, hiter, hjet]
  ring

/-- Two-way equivalence: for any differentiable shift `c` with
$\sum_{i=1}^m \partial_{\tau^i} c(\tau) = k$ on `U`, $u(\tau, x) = \phi(\tau, x + c(\tau))$ solves
the canonical PDE on `{p | p.1 ∈ U ∧ (p.1, p.2 + c p.1) ∈ Ω}` if and only if $\phi$
solves the convective PDE on `{q | q.1 ∈ U ∧ q ∈ Ω}`. -/
theorem isCanonicalRDSolOn_comp_spatialShift_iff
    (hc_diff : ∀ τ ∈ U, DifferentiableAt ℝ c τ)
    (hc_op : ∀ τ ∈ U, canonicalMultitimeOp c τ = k) :
    IsCanonicalRDSolOn n μ f {p | p.1 ∈ U ∧ (p.1, p.2 + c p.1) ∈ Ω}
        (fun τ x ↦ φ τ (x + c τ)) ↔
      IsConvectiveRDSolOn n μ k f {q | q.1 ∈ U ∧ q ∈ Ω} φ := by
  refine ⟨fun hu ↦ isConvectiveRDSolOn_iff.mpr fun ⟨τ, y⟩ ⟨hτ, hq⟩ ↦ ?_,
    fun hφ ↦ ?_⟩
  · set x : ℝ := y - c τ
    have hxy : x + c τ = y := sub_add_cancel y (c τ)
    obtain ⟨hu_diff, hu_cd, hu_pde⟩ :=
      isCanonicalRDSolOn_iff.mp hu (τ, x) ⟨hτ, by simpa [hxy] using hq⟩
    have hφ_diff : DifferentiableAt ℝ (Function.uncurry φ) (τ, y) := by
      have hback : DifferentiableAt ℝ (fun q : CoordinateSpace m × ℝ ↦ (q.1, q.2 - c q.1)) (τ, y) :=
        differentiableAt_fst.prodMk
          (differentiableAt_snd.sub ((hc_diff τ hτ).comp (τ, y) differentiableAt_fst))
      have hcomp : DifferentiableAt ℝ
          (Function.uncurry fun τ' y' ↦ φ τ' ((y' - c τ') + c τ')) (τ, y) := by
        change DifferentiableAt ℝ
          ((Function.uncurry fun τ' x' ↦ φ τ' (x' + c τ')) ∘
            fun q : CoordinateSpace m × ℝ ↦ (q.1, q.2 - c q.1)) (τ, y)
        exact hu_diff.comp (τ, y) hback
      simpa only [Function.uncurry, sub_add_cancel] using hcomp
    have hφ_cd : ContDiffAt ℝ n (φ τ) y := by
      have hcomp : ContDiffAt ℝ n ((fun x' ↦ φ τ (x' + c τ)) ∘ fun y' ↦ y' - c τ) y :=
        hu_cd.comp y (contDiffAt_id.sub contDiffAt_const)
      simpa only [Function.comp_def, sub_add_cancel] using hcomp
    have hφ_diff_x : DifferentiableAt ℝ (Function.uncurry φ) (τ, x + c τ) := by
      rwa [hxy]
    obtain ⟨_, hu_op⟩ := canonicalMultitimeOp_comp_spatialShift hφ_diff_x (hc_diff τ hτ)
    have hiter : iteratedDeriv n (fun x' ↦ φ τ (x' + c τ)) x = iteratedDeriv n (φ τ) y := by
      rw [iteratedDeriv_comp_add_const]; dsimp only; rw [hxy]
    have hjet : spatialJet n (fun x' ↦ φ τ (x' + c τ)) x = spatialJet n (φ τ) y := by
      rw [spatialJet_comp_add_right, hxy]
    refine ⟨hφ_diff, hφ_cd, ?_⟩
    rw [hu_op, hc_op τ hτ, hxy, hiter, hjet] at hu_pde
    linarith
  · have hdom : {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + c p.1) ∈ Ω} =
        {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + c p.1) ∈ {q | q.1 ∈ U ∧ q ∈ Ω}} := by
      ext p; simp
    rw [hdom]
    exact hφ.comp_spatialShift hc_diff hc_op

private lemma differentiableAt_linearShift {τ : CoordinateSpace m}
    (hv : DifferentiableAt ℝ v τ) (hP₁ : DifferentiableAt ℝ P₁ τ) :
    DifferentiableAt ℝ (fun τ' ↦ k * v τ' + P₁ τ') τ :=
  (hv.const_mul k).add hP₁

private lemma canonicalMultitimeOp_linearShift {τ : CoordinateSpace m}
    (hv_diff : DifferentiableAt ℝ v τ) (hv_op : canonicalMultitimeOp v τ = 1)
    (hP₁_diff : DifferentiableAt ℝ P₁ τ) (hP₁_op : canonicalMultitimeOp P₁ τ = 0) :
    canonicalMultitimeOp (fun τ' ↦ k * v τ' + P₁ τ') τ = k := by
  rw [canonicalMultitimeOp_add (hv_diff.const_mul k) hP₁_diff,
    canonicalMultitimeOp_const_mul, hv_op, hP₁_op, mul_one, add_zero]

/-- Proposition 1: if $\phi(\tau, x)$, $P_1(\tau)$, and $v(\tau)$ solve,, and, respectively, then
$u(\tau, x) = \phi(\tau, x + k v(\tau) + P_1(\tau))$ solves the canonical reaction-diffusion PDE. -/
theorem isCanonicalRDSolOn_propositionOne (hφ : IsConvectiveRDSolOn n μ k f Ω φ)
    (hv : IsUnitTransportSolOn U v) (hP₁ : IsHomogTransportSolOn U P₁) :
    IsCanonicalRDSolOn n μ f {p | p.1 ∈ U ∧ (p.1, p.2 + k * v p.1 + P₁ p.1) ∈ Ω}
      (fun τ x ↦ φ τ (x + k * v τ + P₁ τ)) := by
  have heq : {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + k * v p.1 + P₁ p.1) ∈ Ω} =
      {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + (k * v p.1 + P₁ p.1)) ∈ Ω} := by
    ext p; simp [add_assoc]
  rw [heq]
  simpa only [add_assoc] using hφ.comp_spatialShift
    (fun τ hτ ↦ differentiableAt_linearShift
      (isUnitTransportSolOn_iff.mp hv τ hτ).1 (isHomogTransportSolOn_iff.mp hP₁ τ hτ).1)
    (fun τ hτ ↦ canonicalMultitimeOp_linearShift
      (isUnitTransportSolOn_iff.mp hv τ hτ).1 (isUnitTransportSolOn_iff.mp hv τ hτ).2
      (isHomogTransportSolOn_iff.mp hP₁ τ hτ).1 (isHomogTransportSolOn_iff.mp hP₁ τ hτ).2)

/-- Cherniha's two-way equivalence for Proposition 1: given solutions $v$ of and $P_1$ of on `U`,
$u(\tau, x) = \phi(\tau, x + k v(\tau) + P_1(\tau))$ solves if and only if $\phi$
solves. -/
theorem isCanonicalRDSolOn_propositionOne_iff
    (hv : IsUnitTransportSolOn U v) (hP₁ : IsHomogTransportSolOn U P₁) :
    IsCanonicalRDSolOn n μ f {p | p.1 ∈ U ∧ (p.1, p.2 + k * v p.1 + P₁ p.1) ∈ Ω}
        (fun τ x ↦ φ τ (x + k * v τ + P₁ τ)) ↔
      IsConvectiveRDSolOn n μ k f {q | q.1 ∈ U ∧ q ∈ Ω} φ := by
  have heq : {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + k * v p.1 + P₁ p.1) ∈ Ω} =
      {p : CoordinateSpace m × ℝ | p.1 ∈ U ∧ (p.1, p.2 + (k * v p.1 + P₁ p.1)) ∈ Ω} := by
    ext p; simp [add_assoc]
  rw [heq]
  simpa only [add_assoc] using isCanonicalRDSolOn_comp_spatialShift_iff
    (fun τ hτ ↦ differentiableAt_linearShift
      (isUnitTransportSolOn_iff.mp hv τ hτ).1 (isHomogTransportSolOn_iff.mp hP₁ τ hτ).1)
    (fun τ hτ ↦ canonicalMultitimeOp_linearShift
      (isUnitTransportSolOn_iff.mp hv τ hτ).1 (isUnitTransportSolOn_iff.mp hv τ hτ).2
      (isHomogTransportSolOn_iff.mp hP₁ τ hτ).1 (isHomogTransportSolOn_iff.mp hP₁ τ hτ).2)

/-- Moving-frame equivalence: for $m \ge 1$,
$u(\tau, x) = \tilde{u}(\tau, x + k\tau^m)$ solves on
`{p | (p.1, p.2 + k * lastTime p.1) ∈ Ω}` if and only if $\tilde{u}$ solves the convective PDE
on `Ω`. -/
theorem isCanonicalRDSolOn_movingFrame_iff [NeZero m] :
    IsCanonicalRDSolOn n μ f {p | (p.1, p.2 + k * lastTime p.1) ∈ Ω}
        (fun τ x ↦ φ τ (x + k * lastTime τ)) ↔
      IsConvectiveRDSolOn n μ k f Ω φ := by
  have hiff := isCanonicalRDSolOn_comp_spatialShift_iff
    (n := n) (μ := μ) (f := f) (φ := φ) (U := Set.univ) (Ω := Ω) (k := k)
    (c := fun τ ↦ k * lastTime τ)
    (fun τ _ ↦ differentiable_lastTime.const_mul k τ)
    (fun τ _ ↦ by
      rw [canonicalMultitimeOp_const_mul, canonicalMultitimeOp_lastTime, mul_one])
  simpa using hiff

end SpatialShiftEquivalence

/-! ### Method of differential constraints (`\label{8}`–`\label{11}`) and general shift -/

section MethodOfDifferentialConstraints

variable {m n : ℕ} {μ k : ℝ} {f : CoordinateSpace n → ℝ}
  {W : Set (CoordinateSpace (m - 1) × ℝ)} {V : Set (CoordinateSpace (m - 1))}
  {Ω : Set (CoordinateSpace m × ℝ)} {S : Set ℝ}
  {ψ : CoordinateSpace (m - 1) → ℝ → ℝ} {φ : CoordinateSpace m → ℝ → ℝ}
  {P : CoordinateSpace (m - 1) → ℝ} {Y : ℝ → ℝ}

/-- Method of differential constraints (`\label{8}`–`\label{10}`): if $\psi(\omega, y)$ is jointly
differentiable on `W` and for each fixed $\omega = (\omega_1, \dots, \omega_{m-1})$ the profile
$y \mapsto \psi(\omega, y)$ solves the reduced ODE, then
$\tilde{u}(\tau, y) = \psi(\omega_1, \dots, \omega_{m-1}, y)$ satisfies the homogeneous transport
constraint $\sum_{i=1}^m \partial_{\tau^i} \tilde{u} = 0$ for each fixed $y$ and
solves the convective reaction-diffusion PDE. -/
theorem isConvectiveRDSolOn_of_reductionODE [NeZero m]
    (hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q)
    (hψ_ode : ∀ ω : CoordinateSpace (m - 1), IsReductionODESolOn n μ k f {y | (ω, y) ∈ W} (ψ ω)) :
    (∀ y : ℝ, IsHomogTransportSolOn {τ | (charCoords τ, y) ∈ W}
        (fun τ ↦ ψ (charCoords τ) y)) ∧
      IsConvectiveRDSolOn n μ k f {p | (charCoords p.1, p.2) ∈ W}
        (fun τ y ↦ ψ (charCoords τ) y) := by
  have hu_diff : ∀ p ∈ {p : CoordinateSpace m × ℝ | (charCoords p.1, p.2) ∈ W},
      DifferentiableAt ℝ (Function.uncurry fun τ y ↦ ψ (charCoords τ) y) p := by
    rintro ⟨τ, y⟩ hp
    change DifferentiableAt ℝ
      (Function.uncurry ψ ∘ fun q : CoordinateSpace m × ℝ ↦ (charCoords q.1, q.2)) (τ, y)
    exact (hψ_diff (charCoords τ, y) hp).comp (τ, y)
      ((differentiable_charCoords.comp differentiable_fst (τ, y)).prodMk differentiableAt_snd)
  have hu_op : ∀ p ∈ {p : CoordinateSpace m × ℝ | (charCoords p.1, p.2) ∈ W},
      canonicalMultitimeOp (fun τ' ↦ ψ (charCoords τ') p.2) p.1 = 0 := by
    rintro ⟨τ, y⟩ hp
    exact canonicalMultitimeOp_comp_charCoords
      (differentiableAt_fst_of_uncurry (hψ_diff (charCoords τ, y) hp))
  refine ⟨fun y ↦ isHomogTransportSolOn_iff.mpr fun τ hτ ↦ ?_,
    isConvectiveRDSolOn_iff.mpr fun p hp ↦ ?_⟩
  · exact ⟨differentiableAt_fst_of_uncurry (hu_diff (τ, y) hτ), hu_op (τ, y) hτ⟩
  · obtain ⟨_, hode_cd, hode_eq⟩ := isReductionODESolOn_iff.mp (hψ_ode (charCoords p.1)) p.2 hp
    refine ⟨hu_diff p hp, hode_cd, ?_⟩
    rw [hu_op p hp]
    linarith

/-- Two-way characterization of the method of differential constraints: for $m \ge 1$ and jointly
differentiable $\psi(\omega, y)$ on `W`, the characteristic ansatz
$\tilde{u}(\tau, y) = \psi(\omega_1, \dots, \omega_{m-1}, y)$ solves the convective
reaction-diffusion PDE on `{p | (charCoords p.1, p.2) ∈ W}` if and only if for every parameter
$\omega \in \mathbb{R}^{m-1}$, the profile $y \mapsto \psi(\omega, y)$ solves the reduced ODE on
`{y | (ω, y) ∈ W}`. -/
theorem isConvectiveRDSolOn_of_reductionODE_iff [NeZero m]
    (hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q) :
    IsConvectiveRDSolOn n μ k f {p | (charCoords p.1, p.2) ∈ W}
        (fun τ y ↦ ψ (charCoords τ) y) ↔
      ∀ ω : CoordinateSpace (m - 1), IsReductionODESolOn n μ k f {y | (ω, y) ∈ W} (ψ ω) := by
  refine ⟨fun hu ω ↦ isReductionODESolOn_iff.mpr fun y hy ↦ ?_,
    fun hψ_ode ↦ (isConvectiveRDSolOn_of_reductionODE hψ_diff hψ_ode).2⟩
  have hmem : (charLift ω, y) ∈ {p : CoordinateSpace m × ℝ | (charCoords p.1, p.2) ∈ W} := by
    simpa [charCoords_charLift] using hy
  obtain ⟨_, hu_cd, hu_pde⟩ := isConvectiveRDSolOn_iff.mp hu (charLift ω, y) hmem
  have hop : canonicalMultitimeOp (fun τ' ↦ ψ (charCoords τ') y) (charLift ω) = 0 :=
    canonicalMultitimeOp_comp_charCoords (ψ := fun ω' ↦ ψ ω' y) (τ := charLift ω)
      (by simpa [charCoords_charLift] using differentiableAt_fst_of_uncurry (hψ_diff (ω, y) hy))
  rw [charCoords_charLift] at hu_cd hu_pde
  rw [hop] at hu_pde
  exact ⟨differentiableAt_snd_of_uncurry (hψ_diff (ω, y) hy), hu_cd, hu_pde.symm⟩

/-- Method of differential constraints: if $\psi(\omega_1, \dots, \omega_{m-1}, y)$
is jointly differentiable on `W` and solves the reduced ODE in $y$ for each fixed
$\omega$, then $u(\tau, x) = \psi(\omega_1, \dots, \omega_{m-1}, x + k\tau^m)$ is an exact classical
solution of the canonical multitime reaction-diffusion PDE. -/
theorem isCanonicalRDSolOn_methodOfConstraints [NeZero m]
    (hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q)
    (hψ_ode : ∀ ω : CoordinateSpace (m - 1), IsReductionODESolOn n μ k f {y | (ω, y) ∈ W} (ψ ω)) :
    IsCanonicalRDSolOn n μ f {p | (charCoords p.1, p.2 + k * lastTime p.1) ∈ W}
      (fun τ x ↦ ψ (charCoords τ) (x + k * lastTime τ)) :=
  (isCanonicalRDSolOn_movingFrame_iff.mpr
    (isConvectiveRDSolOn_of_reductionODE hψ_diff hψ_ode).2)

/-- Two-way characterization of the method of differential constraints in canonical form: for
$m \ge 1$ and jointly differentiable $\psi(\omega, y)$ on `W`,
$u(\tau, x) = \psi(\omega_1, \dots, \omega_{m-1}, x + k\tau^m)$ solves the canonical multitime
reaction-diffusion PDE on `{p | (charCoords p.1, p.2 + k * lastTime p.1) ∈ W}` if and only if for
every $\omega \in \mathbb{R}^{m-1}$, the profile $y \mapsto \psi(\omega, y)$ solves the reduced ODE
on `{y | (ω, y) ∈ W}`. -/
theorem isCanonicalRDSolOn_methodOfConstraints_iff [NeZero m]
    (hψ_diff : ∀ q ∈ W, DifferentiableAt ℝ (Function.uncurry ψ) q) :
    IsCanonicalRDSolOn n μ f {p | (charCoords p.1, p.2 + k * lastTime p.1) ∈ W}
        (fun τ x ↦ ψ (charCoords τ) (x + k * lastTime τ)) ↔
      ∀ ω : CoordinateSpace (m - 1), IsReductionODESolOn n μ k f {y | (ω, y) ∈ W} (ψ ω) :=
  isCanonicalRDSolOn_movingFrame_iff.trans (isConvectiveRDSolOn_of_reductionODE_iff hψ_diff)

/-- Plane-wave / traveling-wave reduction ($m = 1$): if $Y(y)$ solves the reduced
ordinary differential equation on `S`, then $u(\tau, x) = Y(x + k\tau^1)$ solves the
1-time reaction-diffusion PDE. -/
theorem isCanonicalRDSolOn_travelingWave_one
    (hY : IsReductionODESolOn n μ k f S Y) :
    IsCanonicalRDSolOn n μ f {p : CoordinateSpace 1 × ℝ | p.2 + k * p.1 0 ∈ S}
      (fun τ x ↦ Y (x + k * τ 0)) := by
  have hψ_diff : ∀ q ∈ {q : CoordinateSpace 0 × ℝ | q.2 ∈ S},
      DifferentiableAt ℝ (Function.uncurry fun (_ : CoordinateSpace 0) y ↦ Y y) q := by
    rintro ⟨ω, y⟩ hy
    obtain ⟨hYd, _, _⟩ := isReductionODESolOn_iff.mp hY y hy
    change DifferentiableAt ℝ (Y ∘ Prod.snd) (ω, y)
    exact hYd.comp (ω, y) differentiableAt_snd
  have hψ_ode : ∀ ω : CoordinateSpace 0,
      IsReductionODESolOn n μ k f {y | (ω, y) ∈ {q : CoordinateSpace 0 × ℝ | q.2 ∈ S}} Y :=
    fun _ ↦ hY
  simpa [lastTime_def] using
    isCanonicalRDSolOn_methodOfConstraints (m := 1) hψ_diff hψ_ode

/-- General representation combining Proposition 1 with the general solutions of the linear
differential constraints: for $m \ge 1$, if $\phi$ solves the convective PDE on `Ω` and
$P(\omega_1, \dots, \omega_{m-1})$ is differentiable on `V`, then
$u(\tau, x) = \phi(\tau, x + k\tau^m + P(\omega_1, \dots, \omega_{m-1}))$ solves the canonical
reaction-diffusion PDE. -/
theorem isCanonicalRDSolOn_generalizedShift [NeZero m]
    (hφ : IsConvectiveRDSolOn n μ k f Ω φ)
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsCanonicalRDSolOn n μ f
      {p | charCoords p.1 ∈ V ∧ (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω}
      (fun τ x ↦ φ τ (x + k * lastTime τ + P (charCoords τ))) := by
  have heq :
      {p : CoordinateSpace m × ℝ |
        charCoords p.1 ∈ V ∧ (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω} =
      {p : CoordinateSpace m × ℝ |
        p.1 ∈ {τ | charCoords τ ∈ V} ∧
          (p.1, p.2 + (k * lastTime p.1 + P (charCoords p.1))) ∈ Ω} := by
    ext p; simp [add_assoc]
  rw [heq]
  simpa only [add_assoc] using hφ.comp_spatialShift
    (U := {τ | charCoords τ ∈ V})
    (c := fun τ ↦ k * lastTime τ + P (charCoords τ))
    (fun τ hτ ↦ (differentiable_lastTime.const_mul k τ).add
      ((hP (charCoords τ) hτ).comp τ (differentiable_charCoords τ)))
    (fun τ hτ ↦ by
      have hP_diff : DifferentiableAt ℝ (fun s ↦ P (charCoords s)) τ :=
        (hP (charCoords τ) hτ).comp τ (differentiable_charCoords τ)
      rw [canonicalMultitimeOp_add (differentiable_lastTime.const_mul k τ) hP_diff,
        canonicalMultitimeOp_const_mul, canonicalMultitimeOp_lastTime,
        canonicalMultitimeOp_comp_charCoords (hP (charCoords τ) hτ), mul_one, add_zero])

/-- Two-way equivalence for the general shift representation: for $m \ge 1$ and any function
$P(\omega_1, \dots, \omega_{m-1})$ differentiable on `V`,
$u(\tau, x) = \phi(\tau, x + k\tau^m + P(\omega_1, \dots, \omega_{m-1}))$ solves the canonical
reaction-diffusion PDE on
`{p | charCoords p.1 ∈ V ∧ (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω}` if and only if
$\phi$ solves the convective PDE on `{q | charCoords q.1 ∈ V ∧ q ∈ Ω}`. -/
theorem isCanonicalRDSolOn_generalizedShift_iff [NeZero m]
    (hP : ∀ ω ∈ V, DifferentiableAt ℝ P ω) :
    IsCanonicalRDSolOn n μ f
        {p | charCoords p.1 ∈ V ∧ (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω}
        (fun τ x ↦ φ τ (x + k * lastTime τ + P (charCoords τ))) ↔
      IsConvectiveRDSolOn n μ k f {q | charCoords q.1 ∈ V ∧ q ∈ Ω} φ := by
  have heq :
      {p : CoordinateSpace m × ℝ |
        charCoords p.1 ∈ V ∧ (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω} =
      {p : CoordinateSpace m × ℝ |
        p.1 ∈ {τ | charCoords τ ∈ V} ∧
          (p.1, p.2 + (k * lastTime p.1 + P (charCoords p.1))) ∈ Ω} := by
    ext p; simp [add_assoc]
  rw [heq]
  simpa only [add_assoc, Set.mem_ofPred_eq] using isCanonicalRDSolOn_comp_spatialShift_iff
    (n := n) (μ := μ) (f := f) (φ := φ) (Ω := Ω) (k := k)
    (U := {τ | charCoords τ ∈ V})
    (c := fun τ ↦ k * lastTime τ + P (charCoords τ))
    (fun τ hτ ↦ (differentiable_lastTime.const_mul k τ).add
      ((hP (charCoords τ) hτ).comp τ (differentiable_charCoords τ)))
    (fun τ hτ ↦ by
      have hP_diff : DifferentiableAt ℝ (fun s ↦ P (charCoords s)) τ :=
        (hP (charCoords τ) hτ).comp τ (differentiable_charCoords τ)
      rw [canonicalMultitimeOp_add (differentiable_lastTime.const_mul k τ) hP_diff,
        canonicalMultitimeOp_const_mul, canonicalMultitimeOp_lastTime,
        canonicalMultitimeOp_comp_charCoords (hP (charCoords τ) hτ), mul_one, add_zero])

/-- Reduction of Proposition 1 to via the general solutions of the
linear transport constraints and: for $m \ge 1$, any global classical
solutions $v$ of and $P_1$ of determine a differentiable function
$P(\omega_1, \dots, \omega_{m-1})$ such that
$\phi(\tau, x + k v(\tau) + P_1(\tau)) = \phi(\tau, x + k\tau^m + P(\omega_1, \dots,
\omega_{m-1}))$,
and every convective solution $\phi$ produces a canonical reaction-diffusion
solution in the form. -/
theorem isCanonicalRDSolOn_propositionOne_to_generalizedShift [NeZero m]
    {v P₁ : CoordinateSpace m → ℝ}
    (hv : IsUnitTransportSol v) (hP₁ : IsHomogTransportSol P₁) :
    ∃ P : CoordinateSpace (m - 1) → ℝ, Differentiable ℝ P ∧
      (∀ τ x, φ τ (x + k * v τ + P₁ τ) = φ τ (x + k * lastTime τ + P (charCoords τ))) ∧
      (IsConvectiveRDSolOn n μ k f Ω φ →
        IsCanonicalRDSolOn n μ f
          {p | (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω}
          (fun τ x ↦ φ τ (x + k * lastTime τ + P (charCoords τ)))) := by
  obtain ⟨ψᵥ, hψᵥ, hv_eq⟩ := isUnitTransportSol_iff_exists_charCoords.mp hv
  obtain ⟨ψ₁, hψ₁, hP₁_eq⟩ := isHomogTransportSol_iff_exists_charCoords.mp hP₁
  refine ⟨fun ω ↦ k * ψᵥ ω + ψ₁ ω, (hψᵥ.const_mul k).add hψ₁, fun τ x ↦ ?_, fun hφ ↦ ?_⟩
  · have hvτ := congrFun hv_eq τ
    have hP₁τ := congrFun hP₁_eq τ
    rw [hvτ, hP₁τ]
    congr 1
    ring
  · simpa using isCanonicalRDSolOn_generalizedShift (V := Set.univ) hφ
      (fun ω _ ↦ ((hψᵥ.const_mul k).add hψ₁) ω)

/-- Reduction of Proposition 2 to the general shift representation
via the general solutions of the linear transport constraints and: for
$m \ge 1$, any global classical solution $v$ of, family $(P_0, \dots, P_r)$ of
global classical solutions of, and parameters $\alpha_1, \dots, \alpha_r \in
\mathbb{R}$ determine a single differentiable function $P(\omega_1, \dots, \omega_{m-1})$ such that
$\phi(\tau, x + k v(\tau) + P_0(\tau) + \sum_{s=1}^r \alpha_s P_s(\tau)) =
\phi(\tau, x + k\tau^m + P(\omega_1, \dots, \omega_{m-1}))$, and every convective solution $\phi$
produces a canonical reaction-diffusion solution in the form. -/
theorem isCanonicalRDSolOn_propositionTwo_to_generalizedShift [NeZero m] {r : ℕ}
    {v : CoordinateSpace m → ℝ} {P₀ : Fin (r + 1) → CoordinateSpace m → ℝ}
    (hv : IsUnitTransportSol v) (hP₀ : ∀ j : Fin (r + 1), IsHomogTransportSol (P₀ j))
    (α : Fin r → ℝ) :
    ∃ P : CoordinateSpace (m - 1) → ℝ, Differentiable ℝ P ∧
      (∀ τ x,
        φ τ (x + k * v τ + P₀ 0 τ + ∑ s : Fin r, α s * P₀ s.succ τ) =
          φ τ (x + k * lastTime τ + P (charCoords τ))) ∧
      (IsConvectiveRDSolOn n μ k f Ω φ →
        IsCanonicalRDSolOn n μ f
          {p | (p.1, p.2 + k * lastTime p.1 + P (charCoords p.1)) ∈ Ω}
          (fun τ x ↦ φ τ (x + k * lastTime τ + P (charCoords τ)))) := by
  obtain ⟨ψᵥ, hψᵥ, hv_eq⟩ := isUnitTransportSol_iff_exists_charCoords.mp hv
  choose ψ₀ hψ₀_diff hP₀_eq using fun j ↦ isHomogTransportSol_iff_exists_charCoords.mp (hP₀ j)
  let P : CoordinateSpace (m - 1) → ℝ :=
    fun ω ↦ k * ψᵥ ω + ψ₀ 0 ω + ∑ s : Fin r, α s * ψ₀ s.succ ω
  have hP_diff : Differentiable ℝ P :=
    ((hψᵥ.const_mul k).add (hψ₀_diff 0)).add
      (Differentiable.fun_sum fun s _ ↦ (hψ₀_diff s.succ).const_mul (α s))
  refine ⟨P, hP_diff, fun τ x ↦ ?_, fun hφ ↦ ?_⟩
  · have hvτ : v τ = lastTime τ + ψᵥ (charCoords τ) := congrFun hv_eq τ
    have h0τ : P₀ 0 τ = ψ₀ 0 (charCoords τ) := congrFun (hP₀_eq 0) τ
    have hsτ : ∀ s : Fin r, P₀ s.succ τ = ψ₀ s.succ (charCoords τ) :=
      fun s ↦ congrFun (hP₀_eq s.succ) τ
    simp only [P, hvτ, h0τ, hsτ]
    congr 1
    ring
  · simpa using isCanonicalRDSolOn_generalizedShift (V := Set.univ) hφ (fun ω _ ↦ hP_diff ω)

/-- Shifted plane-wave specialization of for $m = 1$ with $\tau$-independent profile
$\Phi$: if $\Phi$ solves the reduced ODE on `S`, then for any phase shift $c_0$,
$u(\tau, x) = \Phi(x + k\tau^1 + c_0)$ solves the 1-time reaction-diffusion PDE. -/
theorem isCanonicalRDSolOn_travelingWave_one_shifted {Φ : ℝ → ℝ} (c₀ : ℝ)
    (hΦ : IsReductionODESolOn n μ k f S Φ) :
    IsCanonicalRDSolOn n μ f {p : CoordinateSpace 1 × ℝ | p.2 + k * p.1 0 + c₀ ∈ S}
      (fun τ x ↦ Φ (x + k * τ 0 + c₀)) := by
  have hY : IsReductionODESolOn n μ k f {y | y + c₀ ∈ S} (fun y ↦ Φ (y + c₀)) := by
    refine isReductionODESolOn_iff.mpr fun y hy ↦ ?_
    obtain ⟨hΦd, hΦcd, hΦeq⟩ := isReductionODESolOn_iff.mp hΦ (y + c₀) hy
    refine ⟨hΦd.comp y (differentiableAt_id.add (differentiableAt_const c₀)),
      hΦcd.comp y (contDiffAt_id.add contDiffAt_const), ?_⟩
    rw [iteratedDeriv_comp_add_const,
      show deriv (fun z ↦ Φ (z + c₀)) y = deriv Φ (y + c₀) from by
        simpa using congrFun (iteratedDeriv_comp_add_const 1 Φ c₀) y,
      spatialJet_comp_add_right]
    exact hΦeq
  simpa [add_assoc] using isCanonicalRDSolOn_travelingWave_one hY

end MethodOfDifferentialConstraints

end Papers.arxiv_2302_12608
