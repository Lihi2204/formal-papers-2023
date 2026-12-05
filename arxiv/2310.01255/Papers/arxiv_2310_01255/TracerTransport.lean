module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Brown, Thomas M. Bendall, Ian Boutle,
   Thomas Melvin, Ben Shipway, "Physics-Dynamics-Chemistry Coupling Across Different Meshes in
   LFRic-Atmosphere: Formulation and Idealised Tests", arXiv:2310.01255,
   https://arxiv.org/abs/2310.01255. Original paper copyright (c) 2023 the author(s) and Crown
   Copyright, Met Office, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2310_01255.DiscreteDivergence
public import Papers.arxiv_2310_01255.ScalarAndWindOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conservative and Consistent Tracer Transport Across Nested Meshes

This module formalizes pointwise tracer mixing-ratio conversions, two-time-level conservative
transport steps for fine dry density and coarse tracer density, global mass conservation
(Property 3), constant mixing ratio preservation (Property 4, including vertically-shifted meshes),
and a joint non-vacuity instantiation on a closed periodic two-cell $2 \times 2$ subdivided mesh,
from Sections 3 and 4.4 of Brown, Bendall, Boutle, Melvin, and Shipway (`arXiv:2310.01255`), using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2310_01255.tracerDensityOfMixingRatio`,
  `Papers.arxiv_2310_01255.tracerMixingRatioOfDensity`,
  `Papers.arxiv_2310_01255.tracerMass_eq_mixingRatio_mass`: Pointwise conversions between coarse
  tracer density and mixing ratio and total coarse tracer mass identity.
- `Papers.arxiv_2310_01255.dryDensityStep`, `Papers.arxiv_2310_01255.tracerDensityStep`,
  `Papers.arxiv_2310_01255.tracerMixingRatioStep`: Two-time-level conservative transport updates.
- `Papers.arxiv_2310_01255.dryDensityStep_global_mass_conservation`,
  `Papers.arxiv_2310_01255.tracerDensityStep_global_mass_conservation`,
  `Papers.arxiv_2310_01255.tracerDensityStep_global_mass_conservation_of_mixingRatio`: Global
  conservation of fine dry mass and coarse tracer mass on a closed mesh (Property 3).
- `Papers.arxiv_2310_01255.tracerMixingRatioStep_const_preservation`,
  `Papers.arxiv_2310_01255.nestedMesh_tracerMixingRatioStep_const_preservation`,
  `Papers.arxiv_2310_01255.shiftedMesh_tracerMixingRatioStep_const_preservation`: Preservation of
  constant tracer mixing ratios under Requirements 3 and 4 (Property 4), including on a
  vertically-shifted coarse mesh (`Fin (N_k + 1)`).
- `Papers.arxiv_2310_01255.closedNestedTwoCellMesh_conservation_and_const_inst`: Joint
  non-vacuity witness on a closed periodic two-cell $2 \times 2$ nested mesh.

## Source correspondence

- Section 3, Properties 3 and 4
  (`\ref{prop:chemical conservation}`, `\ref{prop:chemical consistency}`).
- Section 4.4, Eqs. (`\ref{eqn:tracers two-step}`),
  (`\ref{eqns:tracers conversions}`), Requirements 3–4 (`\ref{req:flux op}`,
  `\ref{req:consistent transport}`), and shifted-mesh extension (`main.tex:656`).

## Formalization Notes

None in these sections.
-/

public section

namespace Papers.arxiv_2310_01255

section TracerConversionsAndStep

variable {ι κ φ φ_f : Type*}

/-- Pointwise conversion from coarse tracer mixing ratio $\overline{a}_Y$ to coarse tracer
density $\overline{\rho}_Y = \overline{a}_Y \times \mathcal{A}_\rho[\rho_d]$
(, Eq. `\ref{eqns:tracers conversions}`, left). -/
@[expose]
noncomputable def tracerDensityOfMixingRatio {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (aY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) : ι → κ → ℝ :=
  fun i k => aY i k * densityRestriction Vc Vf rhoD i k

theorem tracerDensityOfMixingRatio_def {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (tracerDensityOfMixingRatio Vc Vf :
      (ι → κ → ℝ) → (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ)) =
      fun aY rhoD i k => aY i k * densityRestriction Vc Vf rhoD i k := rfl

@[simp]
theorem tracerDensityOfMixingRatio_apply {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (aY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) :
    tracerDensityOfMixingRatio Vc Vf aY rhoD i k =
      aY i k * densityRestriction Vc Vf rhoD i k := rfl

/-- Pointwise conversion from coarse tracer density $\overline{\rho}_Y$ to coarse tracer mixing
ratio $\overline{a}_Y = \overline{\rho}_Y / \mathcal{A}_\rho[\rho_d]$
(, Eq. `\ref{eqns:tracers conversions}`, right). -/
@[expose]
noncomputable def tracerMixingRatioOfDensity {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (rhoY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) : ι → κ → ℝ :=
  fun i k => rhoY i k / densityRestriction Vc Vf rhoD i k

theorem tracerMixingRatioOfDensity_def {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ) :
    (tracerMixingRatioOfDensity Vc Vf :
      (ι → κ → ℝ) → (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ)) =
      fun rhoY rhoD i k => rhoY i k / densityRestriction Vc Vf rhoD i k := rfl

@[simp]
theorem tracerMixingRatioOfDensity_apply {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (rhoY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (i : ι) (k : κ) :
    tracerMixingRatioOfDensity Vc Vf rhoY rhoD i k =
      rhoY i k / densityRestriction Vc Vf rhoD i k := rfl

/-- Round-trip recovery of mixing ratio from tracer density when restricted dry density is
nonzero. -/
theorem tracerMixingRatioOfDensity_tracerDensityOfMixingRatio {N_j : ℕ}
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (aY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) {i : ι} {k : κ}
    (hRho : densityRestriction Vc Vf rhoD i k ≠ 0) :
    tracerMixingRatioOfDensity Vc Vf
      (tracerDensityOfMixingRatio Vc Vf aY rhoD) rhoD i k = aY i k := by
  simp only [tracerMixingRatioOfDensity_apply, tracerDensityOfMixingRatio_apply]
  exact mul_div_cancel_right₀ (aY i k) hRho

/-- Round-trip recovery of tracer density from mixing ratio when restricted dry density is
nonzero. -/
theorem tracerDensityOfMixingRatio_tracerMixingRatioOfDensity {N_j : ℕ}
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    (rhoY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) {i : ι} {k : κ}
    (hRho : densityRestriction Vc Vf rhoD i k ≠ 0) :
    tracerDensityOfMixingRatio Vc Vf
      (tracerMixingRatioOfDensity Vc Vf rhoY rhoD) rhoD i k = rhoY i k := by
  simp only [tracerDensityOfMixingRatio_apply, tracerMixingRatioOfDensity_apply]
  exact div_mul_cancel₀ (rhoY i k) hRho

/-- Coarse tracer mass identity (, Eq. (33) at `main.tex:609`):
$\sum_{i,k} \overline{\rho}_Y|_i^k V_i^k = \sum_{i,k} \overline{a}_Y|_i^k \sum_j \rho_d|_{i,j}^k
\widehat{V}_{i,j}^k$. -/
theorem tracerMass_eq_mixingRatio_mass [Fintype ι] [Fintype κ] {N_j : ℕ}
    {Vc : ι → κ → ℝ} (Vf : ι → κ → Fin N_j → ℝ)
    (aY : ι → κ → ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (hVc : ∀ i k, Vc i k ≠ 0) :
    ∑ i : ι, ∑ k : κ, tracerDensityOfMixingRatio Vc Vf aY rhoD i k * Vc i k =
      ∑ i : ι, ∑ k : κ, aY i k * (∑ j : Fin N_j, rhoD i k j * Vf i k j) := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  simp only [tracerDensityOfMixingRatio_apply, mul_assoc]
  rw [densityRestriction_local_mass_conservation Vf rhoD (hVc i k)]

/-- Two-time-level conservative update for fine dry density
$\rho_d^{n+1} = \rho_d^n - \Delta t \, \bm{\nabla}\cdot\bm{F}_d$
(, Eq. `\ref{eqn:tracers two-step}`, left). -/
@[expose]
noncomputable def dryDensityStep [Fintype φ_f] {N_j : ℕ}
    (Vf : ι → κ → Fin N_j → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ)
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ)
    (Fd : ι → κ → Fin N_j → φ_f → ℝ) : ι → κ → Fin N_j → ℝ :=
  fun i k j => rhoD i k j - dt * discreteDiv (Vf i k) (Af i k) (Fd i k) j

theorem dryDensityStep_def [Fintype φ_f] {N_j : ℕ}
    (Vf : ι → κ → Fin N_j → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ) :
    (dryDensityStep Vf Af :
      ℝ → (ι → κ → Fin N_j → ℝ) → (ι → κ → Fin N_j → φ_f → ℝ) →
        (ι → κ → Fin N_j → ℝ)) =
      fun dt rhoD Fd i k j => rhoD i k j - dt * discreteDiv (Vf i k) (Af i k) (Fd i k) j := rfl

@[simp]
theorem dryDensityStep_apply [Fintype φ_f] {N_j : ℕ}
    (Vf : ι → κ → Fin N_j → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ)
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ)
    (Fd : ι → κ → Fin N_j → φ_f → ℝ) (i : ι) (k : κ) (j : Fin N_j) :
    dryDensityStep Vf Af dt rhoD Fd i k j =
      rhoD i k j - dt * discreteDiv (Vf i k) (Af i k) (Fd i k) j := rfl

/-- Two-time-level conservative update for coarse tracer density
$\overline{\rho}_Y^{n+1} = \overline{\rho}_Y^n - \Delta t \,
\overline{\bm{\nabla}}\cdot\mathcal{F}[\overline{a}_Y^n, \overline{\bm{F}}_d]$
(, Eq. `\ref{eqn:tracers two-step}`, right). -/
@[expose]
noncomputable def tracerDensityStep [Fintype φ]
    (Vc : ι → κ → ℝ) (Ac : ι → κ → φ → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoY : ι → κ → ℝ) (aY : ι → κ → ℝ)
    (Fbar : ι → κ → φ → ℝ) : ι → κ → ℝ :=
  fun i k =>
    rhoY i k -
      dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
        (fun ik : ι × κ => fluxOp aY Fbar ik.1 ik.2) (i, k)

theorem tracerDensityStep_def [Fintype φ]
    (Vc : ι → κ → ℝ) (Ac : ι → κ → φ → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ)) :
    (tracerDensityStep Vc Ac fluxOp :
      ℝ → (ι → κ → ℝ) → (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → ℝ)) =
      fun dt rhoY aY Fbar i k =>
        rhoY i k -
          dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
            (fun ik : ι × κ => fluxOp aY Fbar ik.1 ik.2) (i, k) := rfl

@[simp]
theorem tracerDensityStep_apply [Fintype φ]
    (Vc : ι → κ → ℝ) (Ac : ι → κ → φ → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoY : ι → κ → ℝ) (aY : ι → κ → ℝ)
    (Fbar : ι → κ → φ → ℝ) (i : ι) (k : κ) :
    tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar i k =
      rhoY i k -
        dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
          (fun ik : ι × κ => fluxOp aY Fbar ik.1 ik.2) (i, k) := rfl

/-- Updated coarse tracer mixing ratio $\overline{a}_Y^{n+1} = \overline{\rho}_Y^{n+1} /
\mathcal{A}_\rho[\rho_d^{n+1}]$ (, lines 642–644). -/
@[expose]
noncomputable def tracerMixingRatioStep [Fintype φ] [Fintype φ_f] {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (rhoY : ι → κ → ℝ)
    (aY : ι → κ → ℝ) (Fd : ι → κ → Fin N_j → φ_f → ℝ)
    (Fbar : ι → κ → φ → ℝ) : ι → κ → ℝ :=
  tracerMixingRatioOfDensity Vc Vf
    (tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar)
    (dryDensityStep Vf Af dt rhoD Fd)

theorem tracerMixingRatioStep_def [Fintype φ] [Fintype φ_f] {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ)) :
    (tracerMixingRatioStep Vc Vf Ac Af fluxOp :
      ℝ → (ι → κ → Fin N_j → ℝ) → (ι → κ → ℝ) → (ι → κ → ℝ) →
        (ι → κ → Fin N_j → φ_f → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → ℝ)) =
      fun dt rhoD rhoY aY Fd Fbar =>
        tracerMixingRatioOfDensity Vc Vf
          (tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar)
          (dryDensityStep Vf Af dt rhoD Fd) := rfl

@[simp]
theorem tracerMixingRatioStep_apply [Fintype φ] [Fintype φ_f] {N_j : ℕ}
    (Vc : ι → κ → ℝ) (Vf : ι → κ → Fin N_j → ℝ)
    (Ac : ι → κ → φ → ℝ) (Af : ι → κ → Fin N_j → φ_f → ℝ)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (rhoY : ι → κ → ℝ)
    (aY : ι → κ → ℝ) (Fd : ι → κ → Fin N_j → φ_f → ℝ)
    (Fbar : ι → κ → φ → ℝ) (i : ι) (k : κ) :
    tracerMixingRatioStep Vc Vf Ac Af fluxOp dt rhoD rhoY aY Fd Fbar i k =
      tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar i k /
        densityRestriction Vc Vf (dryDensityStep Vf Af dt rhoD Fd) i k := rfl

/-- Conservation of global fine dry mass under `dryDensityStep` on a closed fine mesh
(, Eq. `\ref{eqn:tracers two-step}`, left):
$\sum_{i,k,j} \rho_d^{n+1}|_{i,j}^k \widehat{V}_{i,j}^k =
\sum_{i,k,j} \rho_d^n|_{i,j}^k \widehat{V}_{i,j}^k$. -/
theorem dryDensityStep_global_mass_conservation
    [Fintype ι] [Fintype κ] [Fintype φ_f] {N_j : ℕ}
    (pairing : ClosedMeshPairing (ι × κ × Fin N_j) φ_f)
    {Vf : ι → κ → Fin N_j → ℝ} (hVf : ∀ i k j, Vf i k j ≠ 0)
    {Af : ι → κ → Fin N_j → φ_f → ℝ}
    (hAf : ∀ cf : (ι × κ × Fin N_j) × φ_f,
      Af (pairing.twin cf).1.1 (pairing.twin cf).1.2.1
          (pairing.twin cf).1.2.2 (pairing.twin cf).2 =
        Af cf.1.1 cf.1.2.1 cf.1.2.2 cf.2)
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (Fd : ι → κ → Fin N_j → φ_f → ℝ)
    (hFd : ∀ cf : (ι × κ × Fin N_j) × φ_f,
      Fd (pairing.twin cf).1.1 (pairing.twin cf).1.2.1
          (pairing.twin cf).1.2.2 (pairing.twin cf).2 =
        -Fd cf.1.1 cf.1.2.1 cf.1.2.2 cf.2) :
    ∑ i : ι, ∑ k : κ, ∑ j : Fin N_j, dryDensityStep Vf Af dt rhoD Fd i k j * Vf i k j =
      ∑ i : ι, ∑ k : κ, ∑ j : Fin N_j, rhoD i k j * Vf i k j := by
  have hexpand :
      ∑ i : ι, ∑ k : κ, ∑ j : Fin N_j, dryDensityStep Vf Af dt rhoD Fd i k j * Vf i k j =
        (∑ i : ι, ∑ k : κ, ∑ j : Fin N_j, rhoD i k j * Vf i k j) -
          dt * ∑ ikj : ι × κ × Fin N_j,
            discreteDiv (fun p : ι × κ × Fin N_j => Vf p.1 p.2.1 p.2.2)
              (fun p : ι × κ × Fin N_j => Af p.1 p.2.1 p.2.2)
              (fun p : ι × κ × Fin N_j => Fd p.1 p.2.1 p.2.2) ikj *
              Vf ikj.1 ikj.2.1 ikj.2.2 := by
    simp only [dryDensityStep_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    congr 2
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Fintype.sum_prod_type]
    simp only [discreteDiv_apply]
  have hdiv0 :
      ∑ ikj : ι × κ × Fin N_j,
        discreteDiv (fun p : ι × κ × Fin N_j => Vf p.1 p.2.1 p.2.2)
          (fun p : ι × κ × Fin N_j => Af p.1 p.2.1 p.2.2)
          (fun p : ι × κ × Fin N_j => Fd p.1 p.2.1 p.2.2) ikj *
          Vf ikj.1 ikj.2.1 ikj.2.2 = 0 :=
    sum_discreteDiv_mul_volume_eq_zero pairing (fun p => hVf p.1 p.2.1 p.2.2) hAf hFd
  rw [hexpand, hdiv0, mul_zero, sub_zero]

/-- Property 3 (`\ref{prop:chemical conservation}`, Sections 3 and 4.4): on a closed coarse mesh,
the two-time-level conservative update `tracerDensityStep` conserves global tracer mass
$\sum_{i,k} \overline{\rho}_Y|_i^k V_i^k$. -/
theorem tracerDensityStep_global_mass_conservation [Fintype ι] [Fintype κ] [Fintype φ]
    (pairing : ClosedMeshPairing (ι × κ) φ)
    {Vc : ι → κ → ℝ} (hVc : ∀ i k, Vc i k ≠ 0)
    {Ac : ι → κ → φ → ℝ}
    (hAc : ∀ cf : (ι × κ) × φ,
      Ac (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        Ac cf.1.1 cf.1.2 cf.2)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoY : ι → κ → ℝ) (aY : ι → κ → ℝ) (Fbar : ι → κ → φ → ℝ)
    (hFlux : ∀ cf : (ι × κ) × φ,
      fluxOp aY Fbar (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        -fluxOp aY Fbar cf.1.1 cf.1.2 cf.2) :
    ∑ i : ι, ∑ k : κ, tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar i k * Vc i k =
      ∑ i : ι, ∑ k : κ, rhoY i k * Vc i k := by
  have hexpand :
      ∑ i : ι, ∑ k : κ, tracerDensityStep Vc Ac fluxOp dt rhoY aY Fbar i k * Vc i k =
        (∑ i : ι, ∑ k : κ, rhoY i k * Vc i k) -
          dt * ∑ ik : ι × κ,
            discreteDiv (fun p : ι × κ => Vc p.1 p.2) (fun p : ι × κ => Ac p.1 p.2)
              (fun p : ι × κ => fluxOp aY Fbar p.1 p.2) ik * Vc ik.1 ik.2 := by
    simp only [tracerDensityStep_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc,
      ← Finset.mul_sum]
    congr 1
    rw [Fintype.sum_prod_type]
  have hdiv0 :
      ∑ ik : ι × κ,
        discreteDiv (fun p : ι × κ => Vc p.1 p.2) (fun p : ι × κ => Ac p.1 p.2)
          (fun p : ι × κ => fluxOp aY Fbar p.1 p.2) ik * Vc ik.1 ik.2 = 0 :=
    sum_discreteDiv_mul_volume_eq_zero pairing (fun ik => hVc ik.1 ik.2) hAc hFlux
  rw [hexpand, hdiv0, mul_zero, sub_zero]

/-- Property 3 (`\ref{prop:chemical conservation}`, Eq. (10) at `main.tex:372` and Eq. (33) at
`main.tex:609`) expressed directly in terms of $\overline{a}_Y \mathcal{A}_\rho[\rho_d]$: when
$\overline{\rho}_Y = \overline{a}_Y \mathcal{A}_\rho[\rho_d]$, total coarse tracer mass
$\sum_{i,k} \overline{a}_Y|_i^k \mathcal{A}_\rho[\rho_d]|_i^k V_i^k$ is conserved. -/
theorem tracerDensityStep_global_mass_conservation_of_mixingRatio
    [Fintype ι] [Fintype κ] [Fintype φ] {N_j : ℕ}
    (pairing : ClosedMeshPairing (ι × κ) φ)
    {Vc : ι → κ → ℝ} (Vf : ι → κ → Fin N_j → ℝ) (hVc : ∀ i k, Vc i k ≠ 0)
    {Ac : ι → κ → φ → ℝ}
    (hAc : ∀ cf : (ι × κ) × φ,
      Ac (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        Ac cf.1.1 cf.1.2 cf.2)
    (fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ))
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (aY : ι → κ → ℝ) (Fbar : ι → κ → φ → ℝ)
    (hFlux : ∀ cf : (ι × κ) × φ,
      fluxOp aY Fbar (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        -fluxOp aY Fbar cf.1.1 cf.1.2 cf.2) :
    ∑ i : ι, ∑ k : κ,
      tracerDensityStep Vc Ac fluxOp dt
        (tracerDensityOfMixingRatio Vc Vf aY rhoD) aY Fbar i k * Vc i k =
      ∑ i : ι, ∑ k : κ, aY i k * densityRestriction Vc Vf rhoD i k * Vc i k :=
  tracerDensityStep_global_mass_conservation pairing hVc hAc fluxOp dt
    (tracerDensityOfMixingRatio Vc Vf aY rhoD) aY Fbar hFlux

/-- Property 4 (`\ref{prop:chemical consistency}`, Section 3 and Section 4.4 lines 642–653):
if the coarse tracer density is initialised from a constant mixing ratio $\overline{a}_Y^n = C$
via Eq. (`\ref{eqns:tracers conversions}`), the flux operator satisfies Requirement 3
($\mathcal{F}[C, \overline{\bm{F}}_d] = C \overline{\bm{F}}_d$), and the restriction and
divergence operators satisfy Requirement 4
($\mathcal{A}_\rho[\bm{\nabla}\cdot\bm{F}_d] = \overline{\bm{\nabla}}\cdot\overline{\bm{F}}_d$),
then the updated mixing ratio $\overline{a}_Y^{n+1}$ equals $C$ wherever
$\mathcal{A}_\rho[\rho_d^{n+1}] \neq 0$. -/
theorem tracerMixingRatioStep_const_preservation [Fintype φ] [Fintype φ_f] {N_j : ℕ}
    {Vc : ι → κ → ℝ} {Vf : ι → κ → Fin N_j → ℝ}
    {Ac : ι → κ → φ → ℝ} {Af : ι → κ → Fin N_j → φ_f → ℝ}
    {fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ)}
    (dt : ℝ) (rhoD : ι → κ → Fin N_j → ℝ) (rhoY : ι → κ → ℝ)
    (Fd : ι → κ → Fin N_j → φ_f → ℝ) (Fbar : ι → κ → φ → ℝ) (C : ℝ)
    (hRhoY : rhoY = tracerDensityOfMixingRatio Vc Vf (fun _ _ => C) rhoD)
    (hReq3 : fluxOp (fun _ _ => C) Fbar = C • Fbar)
    (hReq4 : ∀ i' k', densityRestriction Vc Vf
      (fun i'' k'' j => discreteDiv (Vf i'' k'') (Af i'' k'') (Fd i'' k'') j) i' k' =
        discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
          (fun ik : ι × κ => Fbar ik.1 ik.2) (i', k'))
    {i : ι} {k : κ}
    (hDenom : densityRestriction Vc Vf (dryDensityStep Vf Af dt rhoD Fd) i k ≠ 0) :
    tracerMixingRatioStep Vc Vf Ac Af fluxOp dt rhoD rhoY (fun _ _ => C) Fd Fbar i k = C := by
  simp only [tracerMixingRatioStep_apply, tracerDensityStep_apply]
  have hdiv_smul :
      discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
        (fun ik : ι × κ => fluxOp (fun _ _ => C) Fbar ik.1 ik.2) (i, k) =
        C * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
          (fun ik : ι × κ => Fbar ik.1 ik.2) (i, k) := by
    have hfn :
        (fun ik : ι × κ => fluxOp (fun _ _ => C) Fbar ik.1 ik.2) =
          C • (fun ik : ι × κ => Fbar ik.1 ik.2) := by
      ext ik f
      simp [hReq3]
    rw [hfn, map_smul, Pi.smul_apply, smul_eq_mul]
  have hnum :
      rhoY i k -
        dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
          (fun ik : ι × κ => fluxOp (fun _ _ => C) Fbar ik.1 ik.2) (i, k) =
        C * (densityRestriction Vc Vf rhoD i k -
          dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
            (fun ik : ι × κ => Fbar ik.1 ik.2) (i, k)) := by
    rw [hRhoY, tracerDensityOfMixingRatio_apply, hdiv_smul]
    ring
  have hstep_vec :
      dryDensityStep Vf Af dt rhoD Fd =
        rhoD - dt • (fun i' k' j => discreteDiv (Vf i' k') (Af i' k') (Fd i' k') j) := by
    ext i' k' j'
    simp [dryDensityStep_apply, smul_eq_mul]
  have hden :
      densityRestriction Vc Vf (dryDensityStep Vf Af dt rhoD Fd) i k =
        densityRestriction Vc Vf rhoD i k -
          dt * discreteDiv (fun ik : ι × κ => Vc ik.1 ik.2) (fun ik : ι × κ => Ac ik.1 ik.2)
            (fun ik : ι × κ => Fbar ik.1 ik.2) (i, k) := by
    rw [hstep_vec, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, hReq4 i k]
  rw [hden] at hDenom ⊢
  rw [hnum, mul_div_cancel_right₀ C hDenom]

/-- End-to-end consistent tracer transport on a `NestedMeshFaces` hierarchy: combining
Requirement 4 (`densityRestriction_fineDiv_eq_coarseDiv_windRestriction`) with Requirement 3
(`hReq3`) preserves any constant mixing ratio `C` across a time step. -/
theorem nestedMesh_tracerMixingRatioStep_const_preservation [Fintype φ] [Fintype φ_f]
    (mesh : NestedMeshFaces ι κ φ φ_f)
    {fluxOp : (ι → κ → ℝ) → (ι → κ → φ → ℝ) → (ι → κ → φ → ℝ)}
    (dt : ℝ) (rhoD : ι → κ → Fin mesh.N_j → ℝ) (rhoY : ι → κ → ℝ)
    (uExt : (i : ι) → (k : κ) → (f : φ) → Fin (mesh.N_g i k f) → ℝ)
    (uInt : (i : ι) → (k : κ) → mesh.ι_int i k → ℝ) (C : ℝ)
    (hVf : ∀ i k j, mesh.Vf i k j ≠ 0)
    (hAc : ∀ i k f, mesh.Ac i k f ≠ 0)
    (hRhoY : rhoY = tracerDensityOfMixingRatio mesh.Vc mesh.Vf (fun _ _ => C) rhoD)
    (hReq3 : fluxOp (fun _ _ => C)
      (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) =
        C • windRestrictionDep mesh.Ac mesh.Af (uExt, uInt))
    {i : ι} {k : κ}
    (hDenom : densityRestriction mesh.Vc mesh.Vf
      (dryDensityStep mesh.Vf (assembledFineArea mesh) dt rhoD
        (assembledFineFlux mesh uExt uInt)) i k ≠ 0) :
    tracerMixingRatioStep mesh.Vc mesh.Vf mesh.Ac (assembledFineArea mesh) fluxOp
      dt rhoD rhoY (fun _ _ => C) (assembledFineFlux mesh uExt uInt)
      (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) i k = C :=
  tracerMixingRatioStep_const_preservation dt rhoD rhoY
    (assembledFineFlux mesh uExt uInt)
    (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) C hRhoY hReq3
    (densityRestriction_fineDiv_eq_coarseDiv_windRestriction mesh uExt uInt hVf hAc)
    hDenom

/-- Extension of constant mixing ratio preservation (Property 4, ,
`main.tex:656`) to tracers in $\overline{\mathbb{V}}_\theta$ on a vertically-shifted coarse mesh
with `N_k + 1` vertical levels (`κ = Fin (N_k + 1)`), obtained by restricting
$\widetilde{\rho}_d$ and $\widetilde{\bm{F}}_d$ to the shifted mesh. -/
theorem shiftedMesh_tracerMixingRatioStep_const_preservation [Fintype φ] [Fintype φ_f] {N_k : ℕ}
    (mesh : NestedMeshFaces ι (Fin (N_k + 1)) φ φ_f)
    {fluxOp : (ι → Fin (N_k + 1) → ℝ) → (ι → Fin (N_k + 1) → φ → ℝ) →
      (ι → Fin (N_k + 1) → φ → ℝ)}
    (dt : ℝ) (rhoDTilde : ι → Fin (N_k + 1) → Fin mesh.N_j → ℝ)
    (rhoYTilde : ι → Fin (N_k + 1) → ℝ)
    (uExtTilde : (i : ι) → (k : Fin (N_k + 1)) → (f : φ) → Fin (mesh.N_g i k f) → ℝ)
    (uIntTilde : (i : ι) → (k : Fin (N_k + 1)) → mesh.ι_int i k → ℝ) (C : ℝ)
    (hVf : ∀ i k j, mesh.Vf i k j ≠ 0)
    (hAc : ∀ i k f, mesh.Ac i k f ≠ 0)
    (hRhoY : rhoYTilde = tracerDensityOfMixingRatio mesh.Vc mesh.Vf (fun _ _ => C) rhoDTilde)
    (hReq3 : fluxOp (fun _ _ => C)
      (windRestrictionDep mesh.Ac mesh.Af (uExtTilde, uIntTilde)) =
        C • windRestrictionDep mesh.Ac mesh.Af (uExtTilde, uIntTilde))
    {i : ι} {k : Fin (N_k + 1)}
    (hDenom : densityRestriction mesh.Vc mesh.Vf
      (dryDensityStep mesh.Vf (assembledFineArea mesh) dt rhoDTilde
        (assembledFineFlux mesh uExtTilde uIntTilde)) i k ≠ 0) :
    tracerMixingRatioStep mesh.Vc mesh.Vf mesh.Ac (assembledFineArea mesh) fluxOp
      dt rhoDTilde rhoYTilde (fun _ _ => C) (assembledFineFlux mesh uExtTilde uIntTilde)
      (windRestrictionDep mesh.Ac mesh.Af (uExtTilde, uIntTilde)) i k = C :=
  nestedMesh_tracerMixingRatioStep_const_preservation mesh dt rhoDTilde rhoYTilde uExtTilde
    uIntTilde C hVf hAc hRhoY hReq3 hDenom

/-- Joint non-vacuity witness on a closed periodic two-cell $2 \times 2$ subdivided mesh
(`ι = Fin 2`, `κ = Unit`, `φ = Fin 4`, `N_j = 4`, `N_g = 2`): simultaneously verifies
`ClosedMeshPairing`, `NestedMeshFaces`, positive dry density `0 < rhoD`, nonzero exterior/interior
fine fluxes `uExt, uInt`, small positive time step `0 < dt` with `hDenom ≠ 0`, Requirement 3,
paired flux antisymmetry, global tracer mass conservation (Property 3), and constant mixing ratio
preservation (Property 4). -/
theorem closedNestedTwoCellMesh_conservation_and_const_inst :
    ∃ (pairing : ClosedMeshPairing (Fin 2 × Unit) (Fin 4))
      (mesh : NestedMeshFaces (Fin 2) Unit (Fin 4) (Fin 4))
      (fluxOp : (Fin 2 → Unit → ℝ) → (Fin 2 → Unit → Fin 4 → ℝ) →
        (Fin 2 → Unit → Fin 4 → ℝ))
      (dt : ℝ) (rhoD : Fin 2 → Unit → Fin mesh.N_j → ℝ) (aY : Fin 2 → Unit → ℝ)
      (uExt : (i : Fin 2) → (k : Unit) → (f : Fin 4) → Fin (mesh.N_g i k f) → ℝ)
      (uInt : (i : Fin 2) → (k : Unit) → mesh.ι_int i k → ℝ),
      0 < dt ∧ (∀ i k j, 0 < rhoD i k j) ∧
      (∀ i k f g, uExt i k f g ≠ 0) ∧ (∀ i k e, uInt i k e ≠ 0) ∧ aY 0 () ≠ aY 1 () ∧
      (∀ i k j, mesh.Vf i k j ≠ 0) ∧ (∀ i k f, mesh.Ac i k f ≠ 0) ∧
      (∀ cf : (Fin 2 × Unit) × Fin 4,
        mesh.Ac (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
          mesh.Ac cf.1.1 cf.1.2 cf.2) ∧
      (∀ (aY' : Fin 2 → Unit → ℝ) (cf : (Fin 2 × Unit) × Fin 4),
        fluxOp aY' (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt))
            (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
          -fluxOp aY' (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt))
            cf.1.1 cf.1.2 cf.2) ∧
      (∀ (C : ℝ) (Fbar : Fin 2 → Unit → Fin 4 → ℝ), fluxOp (fun _ _ => C) Fbar = C • Fbar) ∧
      (∀ i k, densityRestriction mesh.Vc mesh.Vf
        (dryDensityStep mesh.Vf (assembledFineArea mesh) dt rhoD
          (assembledFineFlux mesh uExt uInt)) i k ≠ 0) ∧
      (∑ i : Fin 2, ∑ k : Unit,
        tracerDensityStep mesh.Vc mesh.Ac fluxOp dt
          (tracerDensityOfMixingRatio mesh.Vc mesh.Vf aY rhoD) aY
          (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) i k * mesh.Vc i k =
        ∑ i : Fin 2, ∑ k : Unit,
          aY i k * densityRestriction mesh.Vc mesh.Vf rhoD i k * mesh.Vc i k) ∧
      (∀ (C : ℝ) (i : Fin 2) (k : Unit),
        tracerMixingRatioStep mesh.Vc mesh.Vf mesh.Ac (assembledFineArea mesh) fluxOp
          dt rhoD (tracerDensityOfMixingRatio mesh.Vc mesh.Vf (fun _ _ => C) rhoD)
          (fun _ _ => C) (assembledFineFlux mesh uExt uInt)
          (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) i k = C) := by
  let pairing : ClosedMeshPairing (Fin 2 × Unit) (Fin 4) :=
    { twin := fun cf => ((cf.1.1 + 1, cf.1.2), cf.2 + 2)
      twin_involutive := by intro ⟨⟨i, k⟩, f⟩; fin_cases i <;> fin_cases f <;> rfl
      twin_ne := by intro ⟨⟨i, k⟩, f⟩; fin_cases i <;> fin_cases k <;> fin_cases f <;> decide }
  let mesh : NestedMeshFaces (Fin 2) Unit (Fin 4) (Fin 4) :=
    { N_j := unitSquareTwoByTwoMesh.N_j
      hNj := unitSquareTwoByTwoMesh.hNj
      N_g := fun _ _ f => unitSquareTwoByTwoMesh.N_g () () f
      hNg := fun _ _ f => unitSquareTwoByTwoMesh.hNg () () f
      ι_int := fun _ _ => ULift (unitSquareTwoByTwoMesh.ι_int () ())
      instFintypeInt := fun _ _ =>
        @Fintype.ofEquiv _ _ (unitSquareTwoByTwoMesh.instFintypeInt () ()) Equiv.ulift.symm
      Vc := fun _ _ => 1
      Vf := fun _ _ _ => 1 / 4
      Ac := fun _ _ _ => 1
      Af := fun _ _ _ _ => 1 / 2
      Aint := fun _ _ _ => 1 / 2
      faceEquiv := fun _ _ =>
        (unitSquareTwoByTwoMesh.faceEquiv () ()).trans
          (Equiv.sumCongr (Equiv.refl _) (Equiv.prodCongr Equiv.ulift.symm (Equiv.refl _))) }
  let fluxOp : (Fin 2 → Unit → ℝ) → (Fin 2 → Unit → Fin 4 → ℝ) →
      (Fin 2 → Unit → Fin 4 → ℝ) :=
    fun aY Fbar i k f => (2⁻¹ * (aY i k + aY (i + 1) k)) * Fbar i k f
  let u0 : Fin 4 → Fin 2 → ℝ := fun f g =>
    (if f = 0 then 2 else if f = 1 then 1 else -1) + (if g = 0 then 1 / 2 else -(1 / 2))
  let gFin (f : Fin 4) (g : Fin (mesh.N_g 0 () f)) : Fin 2 :=
    finCongr (unitSquareTwoByTwoMesh_N_g () () f) g
  let uExt : (i : Fin 2) → (k : Unit) → (f : Fin 4) → Fin (mesh.N_g i k f) → ℝ :=
    fun i _ f g => if i = 0 then u0 f (gFin f g) else -u0 (f + 2) (gFin f g)
  let uInt : (i : Fin 2) → (k : Unit) → mesh.ι_int i k → ℝ :=
    fun i _ _ => (i : ℝ) + 1
  let rhoD : Fin 2 → Unit → Fin mesh.N_j → ℝ := fun i _ j => (i : ℝ) + (j : ℝ) + 2
  let aY : Fin 2 → Unit → ℝ := fun i _ => if i = 0 then 3 else 5
  let dt : ℝ := 1 / 2
  have hVf : ∀ i k j, mesh.Vf i k j ≠ 0 := fun _ _ _ => by dsimp only [mesh]; norm_num
  have hAc : ∀ i k f, mesh.Ac i k f ≠ 0 := fun _ _ _ => by dsimp only [mesh]; norm_num
  have hAc_pair : ∀ cf : (Fin 2 × Unit) × Fin 4,
      mesh.Ac (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        mesh.Ac cf.1.1 cf.1.2 cf.2 := fun _ => rfl
  have hu0_ne : ∀ f g, u0 f g ≠ 0 := fun f g => by fin_cases f <;> fin_cases g <;> norm_num [u0]
  have hFbar_val : ∀ i k f,
      windRestrictionDep mesh.Ac mesh.Af (uExt, uInt) i k f =
        2⁻¹ * (uExt i k f ((finCongr (unitSquareTwoByTwoMesh_N_g () () f)).symm 0) +
          uExt i k f ((finCongr (unitSquareTwoByTwoMesh_N_g () () f)).symm 1)) := by
    intro i k f
    rw [windRestrictionDep_apply]
    have hAc1 : mesh.Ac i k f = 1 := rfl
    have hAf1 : ∀ g, mesh.Af i k f g = 1 / 2 := fun _ => rfl
    simp_rw [hAc1, hAf1]
    rw [← Equiv.sum_comp (finCongr (unitSquareTwoByTwoMesh_N_g () () f)).symm]
    simp only [Fin.sum_univ_two]
    ring
  have hFbar_anti : ∀ cf : (Fin 2 × Unit) × Fin 4,
      windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)
          (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        -windRestrictionDep mesh.Ac mesh.Af (uExt, uInt) cf.1.1 cf.1.2 cf.2 := by
    intro ⟨⟨i, k⟩, f⟩
    dsimp only [pairing]
    rw [hFbar_val, hFbar_val]
    fin_cases i <;> fin_cases k <;> fin_cases f <;>
      simp only [uExt, gFin, Equiv.apply_symm_apply] <;> norm_num [u0]
  have hFlux : ∀ (aY' : Fin 2 → Unit → ℝ) (cf : (Fin 2 × Unit) × Fin 4),
      fluxOp aY' (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt))
          (pairing.twin cf).1.1 (pairing.twin cf).1.2 (pairing.twin cf).2 =
        -fluxOp aY' (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) cf.1.1 cf.1.2 cf.2 := by
    intro aY' ⟨⟨i, k⟩, f⟩
    have hi2 : i + 1 + 1 = i := by fin_cases i <;> rfl
    have hanti := hFbar_anti ⟨⟨i, k⟩, f⟩
    dsimp only [fluxOp, pairing] at hanti ⊢
    rw [hi2, hanti]
    ring
  have hReq3 : ∀ (C : ℝ) (Fbar : Fin 2 → Unit → Fin 4 → ℝ),
      fluxOp (fun _ _ => C) Fbar = C • Fbar := by
    intro C Fbar; ext i k f; simp only [fluxOp, Pi.smul_apply, smul_eq_mul]; ring
  have hDenom : ∀ i k, densityRestriction mesh.Vc mesh.Vf
      (dryDensityStep mesh.Vf (assembledFineArea mesh) dt rhoD
        (assembledFineFlux mesh uExt uInt)) i k ≠ 0 := by
    intro i k
    have hstep : dryDensityStep mesh.Vf (assembledFineArea mesh) dt rhoD
        (assembledFineFlux mesh uExt uInt) =
        rhoD - dt • (fun i' k' j => discreteDiv (mesh.Vf i' k') (assembledFineArea mesh i' k')
          (assembledFineFlux mesh uExt uInt i' k') j) := by
      ext i' k' j'; simp [dryDensityStep_apply, smul_eq_mul]
    rw [hstep, map_sub, map_smul, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, densityRestriction_fineDiv_eq_coarseDiv_windRestriction mesh uExt uInt hVf hAc]
    simp only [densityRestriction_apply, discreteDiv_apply]
    have hVc1 : mesh.Vc i k = 1 := rfl
    have hVf1 : ∀ j, mesh.Vf i k j = 1 / 4 := fun _ => rfl
    have hAc1 : ∀ f, mesh.Ac i k f = 1 := fun _ => rfl
    simp_rw [hVc1, hVf1, hAc1, hFbar_val]
    rw [← Equiv.sum_comp (finCongr unitSquareTwoByTwoMesh_N_j).symm]
    fin_cases i <;> fin_cases k <;>
      simp only [Fin.sum_univ_four, rhoD, uExt, gFin, Equiv.apply_symm_apply, dt] <;>
      norm_num [u0]
  refine ⟨pairing, mesh, fluxOp, dt, rhoD, aY, uExt, uInt, by norm_num [dt],
    fun i _ j => by dsimp only [rhoD]; positivity,
    fun i _ f g => by
      dsimp only [uExt]
      split_ifs
      · exact hu0_ne f (gFin f g)
      · exact neg_ne_zero.mpr (hu0_ne (f + 2) (gFin f g)),
    fun i _ _ => by dsimp only [uInt]; positivity,
    by norm_num [aY], hVf, hAc, hAc_pair, hFlux, hReq3, hDenom,
    tracerDensityStep_global_mass_conservation_of_mixingRatio pairing mesh.Vf
      (fun _ _ => by dsimp only [mesh]; norm_num) hAc_pair fluxOp dt rhoD aY
      (windRestrictionDep mesh.Ac mesh.Af (uExt, uInt)) (hFlux aY),
    fun C i k => nestedMesh_tracerMixingRatioStep_const_preservation mesh dt rhoD
      (tracerDensityOfMixingRatio mesh.Vc mesh.Vf (fun _ _ => C) rhoD) uExt uInt C hVf hAc rfl
      (hReq3 C _) (hDenom i k)⟩

end TracerConversionsAndStep

end Papers.arxiv_2310_01255
