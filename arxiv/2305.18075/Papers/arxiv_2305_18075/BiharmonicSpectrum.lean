module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Lotoreichik, "Improved inequalities between Dirichlet and Neumann eigenvalues of the
biharmonic operator", arXiv:2305.18075v1, https://arxiv.org/abs/2305.18075, published in Proc. Amer.
Math. Soc. (2024), https://doi.org/10.1090/proc/16749. Original paper copyright (c) 2023 Vladimir
Lotoreichik (arXiv preprint, 2023; published in Proc. Amer. Math. Soc., 2024), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2305_18075/README.md. -/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2305_18075.H2Space
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

import PaperLib.Analysis.Spectral.CompactCoercive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.MetricSpace.Bounded
import Papers.arxiv_2305_18075.UniqueContinuation
import TauCeti.Analysis.Normed.Operator.Compact.Ehrling
import TauCeti.Analysis.Sobolev.LipschitzDomain.RellichKondrachov
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.RellichKondrachov
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.Analysis.Sobolev.Wkp.Compactness
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Dirichlet and Neumann Biharmonic Spectra, Min-Max Attainment, and Neumann Kernel

This module formalizes the spectral-discreteness, min-max attainment, and Neumann kernel results of
Sections 1 and 2.1 of Vladimir Lotoreichik, *Improved inequalities between Dirichlet and Neumann
eigenvalues of the biharmonic operator* (`arXiv:2305.18075`, Proc. Amer. Math. Soc. 2024), building
on the variational eigenvalue definitions and `ProvenzanoBiharmonicConjecture` from
`PaperLib.Analysis.PDE.BiharmonicSpectrum`:

* Rellich–Kondrachov compactness of `W^{1,2}(\Omega) \to L^2(\Omega)` and
  `W^{k+1,2}(\Omega) \to W^{k,2}(\Omega)` on bounded Lipschitz domains in `\mathbb{R}^d`
  (`d \ge 1`), and of `H^2_0(\Omega) \to L^2(\Omega)` on arbitrary bounded open sets.
* Coercivity of the shifted biharmonic forms `h[u] + \|u\|^2_{L^2}` on `H^2_0(\Omega)` and, via
  Ehrling's inequality, on `H^2(\Omega)` for bounded Lipschitz domains.
* Discrete variational spectral theorems producing `L^2(\Omega)`-orthonormal eigenbases, strict
  positivity `0 < \lambda_k` of Dirichlet eigenvalues (using unique continuation for `H^2_0(\Omega)`
  Laplacian eigenfunctions), monotonicity, divergence to `+\infty`, and the min-max attaining
  subspace `exists_dirichletBiharmonic_subspace_le`.
* Characterization of the kernel of the Neumann biharmonic form on bounded connected domains:
  `biharmonicForm \Omega u = 0 \iff u \in \mathrm{span}\{1, x_0, \dots, x_{d-1}\}`, yielding
  `\mu_0 = \dots = \mu_d = 0 < \mu_{d+1}` (`0`-indexed).

## Main declarations

* Rellich–Kondrachov & coercivity:
  `Papers.arxiv_2305_18075.isCompactOperator_w1p_valueL_of_isLipschitzDomain`,
  `Papers.arxiv_2305_18075.isCompactOperator_wkp_lowerOrderL_of_isLipschitzDomain`,
  `Papers.arxiv_2305_18075.isCompactOperator_wkp_valueL_two_of_isLipschitzDomain`,
  `Papers.arxiv_2305_18075.isCompactOperator_wkp0_valueL_two`,
  `Papers.arxiv_2305_18075.exists_coercive_biharmonicForm_add_norm_sq_wkp0`,
  `Papers.arxiv_2305_18075.exists_coercive_biharmonicForm_add_norm_sq_of_isLipschitzDomain`.
* Discrete spectrum & min-max:
  `Papers.arxiv_2305_18075.exists_dirichletBiharmonic_hilbertBasis`,
  `Papers.arxiv_2305_18075.dirichletBiharmonicEigenvalue_pos`,
  `Papers.arxiv_2305_18075.monotone_dirichletBiharmonicEigenvalue`,
  `Papers.arxiv_2305_18075.tendsto_dirichletBiharmonicEigenvalue_atTop`,
  `Papers.arxiv_2305_18075.exists_dirichletBiharmonic_subspace_le`,
  `Papers.arxiv_2305_18075.exists_neumannBiharmonic_hilbertBasis`,
  `Papers.arxiv_2305_18075.monotone_neumannBiharmonicEigenvalue`,
  `Papers.arxiv_2305_18075.tendsto_neumannBiharmonicEigenvalue_atTop`.
* Neumann kernel & low eigenvalues:
  `Papers.arxiv_2305_18075.coordMode`,
  `Papers.arxiv_2305_18075.affineMode`, `Papers.arxiv_2305_18075.affineSubspace`,
  `Papers.arxiv_2305_18075.linearIndependent_affineModes`,
  `Papers.arxiv_2305_18075.finrank_affineSubspace`,
  `Papers.arxiv_2305_18075.biharmonicForm_eq_zero_iff_mem_affineSubspace`,
  `Papers.arxiv_2305_18075.forall_biharmonicBilin_eq_zero_iff_mem_affineSubspace`,
  `Papers.arxiv_2305_18075.neumannBiharmonicEigenvalue_eq_zero_of_le`,
  `Papers.arxiv_2305_18075.neumannBiharmonicEigenvalue_succ_pos`.

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`, Sections 1 and 2.1):
  * Equation (1.3): `TauCeti.PDE.Biharmonic.ProvenzanoBiharmonicConjecture`
    (re-exported from `PaperLib.Analysis.PDE.BiharmonicSpectrum`).
  * Equation (2.3): `TauCeti.PDE.Biharmonic.dirichletBiharmonicEigenvalue`
    (from `PaperLib.Analysis.PDE.BiharmonicSpectrum`),
    `Papers.arxiv_2305_18075.exists_dirichletBiharmonic_hilbertBasis`.
  * Equation (2.4): `TauCeti.PDE.Biharmonic.neumannBiharmonicEigenvalue`
    (from `PaperLib.Analysis.PDE.BiharmonicSpectrum`),
    `Papers.arxiv_2305_18075.exists_neumannBiharmonic_hilbertBasis`.
  * Equation (2.5): `Papers.arxiv_2305_18075.exists_dirichletBiharmonic_subspace_le`.
  * Remark 2.2: `Papers.arxiv_2305_18075.linearIndependent_affineModes`,
    `Papers.arxiv_2305_18075.finrank_affineSubspace`,
    `Papers.arxiv_2305_18075.biharmonicForm_eq_zero_iff_mem_affineSubspace`,
    `Papers.arxiv_2305_18075.forall_biharmonicBilin_eq_zero_iff_mem_affineSubspace`,
    `Papers.arxiv_2305_18075.neumannBiharmonicEigenvalue_eq_zero_of_le`,
    `Papers.arxiv_2305_18075.neumannBiharmonicEigenvalue_succ_pos`,
    `Papers.arxiv_2305_18075.dirichletBiharmonicEigenvalue_pos`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti TauCeti.PDE.Biharmonic
open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section 1: Rellich–Kondrachov Compactness on Euclidean Domains -/

section RellichKondrachov

/-- **Rellich–Kondrachov on bounded Lipschitz domains in `ℝ^d`** (`d ≥ 1`): the canonical value
embedding `W^{1,2}(Ω) → L²(Ω)` is a compact operator. -/
theorem isCompactOperator_w1p_valueL_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)) := by
  let e := euclideanSplitEquiv hd
  let g : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    e.toAffineIsometryEquiv
  let M := WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))
  let Ω' : Opens M := Opens.comap ⟨g.symm, g.symm.continuous⟩ Ω
  have hΩ'Ω : (Ω' : Set M) = g.symm ⁻¹' (Ω : Set _) := rfl
  have hΩ'_img : (Ω' : Set M) = g '' (Ω : Set _) := by
    rw [hΩ'Ω]
    exact (g.toEquiv.image_eq_preimage_symm (Ω : Set _)).symm
  have hLip' : (Ω' : Set M).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) := by
    rw [hΩ'_img]
    exact hLip.image g
  have hb' : IsBounded (Ω' : Set M) := by
    rw [hΩ'_img]
    exact g.lipschitzWith.isBounded_image hb
  have hcompact' : IsCompact (frontier (Ω' : Set M)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb'.closure.subset frontier_subset_closure)
  obtain ⟨L, hLipWith⟩ := hLip'.exists_isLipschitzDomainWith hcompact'
  have hK' : IsCompactOperator (W1p.valueL (mu := volume) (Omega := Ω') (p := 2)) :=
    W1p.isCompactOperator_valueL_of_isLipschitzDomainWith hLipWith hb'
  have hΩΩ' : (Ω : Set (EuclideanSpace ℝ (Fin d))) = e ⁻¹' (Ω' : Set M) := by
    ext x
    rw [hΩ'Ω, Set.mem_preimage, Set.mem_preimage]
    change x ∈ (Ω : Set _) ↔ g.symm (g x) ∈ (Ω : Set _)
    rw [g.symm_apply_apply]
  have hmp : MeasurePreserving e
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (volume.restrict (Ω' : Set M)) := by
    rw [hΩΩ']
    exact e.measurePreserving.restrict_preimage Ω'.isOpen.measurableSet
  let T₁ : W1p volume Ω 2 →L[ℝ] W1p volume Ω' 2 := W1p.compAffineIsometryEquivL g.symm hΩ'Ω
  let T₂ : Lp ℝ 2 (volume.restrict (Ω' : Set M)) →L[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e hmp).toContinuousLinearMap
  have hfactor : W1p.valueL (mu := volume) (Omega := Ω) (p := 2) =
      (T₂.comp (W1p.valueL (mu := volume) (Omega := Ω') (p := 2))).comp T₁ := by
    refine ContinuousLinearMap.ext fun u ↦ Lp.ext ?_
    simp only [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    filter_upwards [Lp.coeFn_compMeasurePreserving (W1p.value (T₁ u)) hmp,
      hmp.quasiMeasurePreserving.ae (W1p.value_compAffineIsometryEquivL_ae g.symm hΩ'Ω u)]
      with x h1 h2
    change W1p.value u x = (Lp.compMeasurePreserving e hmp (W1p.value (T₁ u)) : _ → ℝ) x
    rw [h1, Function.comp_apply]
    change W1p.value u x =
      W1p.value (W1p.compAffineIsometryEquivL g.symm hΩ'Ω u) (e x)
    rw [h2]
    change W1p.value u x = W1p.value u (g.symm (g x))
    rw [g.symm_apply_apply]
  rw [hfactor]
  exact (hK'.clm_comp T₂).comp_clm T₁

/-- **Higher-order Rellich–Kondrachov on bounded Lipschitz domains in `ℝ^d`** (`d ≥ 1`):
forgetting the highest derivative `W^{k+1,2}(Ω) → W^{k,2}(Ω)` is a compact operator. -/
theorem isCompactOperator_wkp_lowerOrderL_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) (k : ℕ) :
    IsCompactOperator (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) k) :=
  Wkp.isCompactOperator_lowerOrderL_of_isCompactOperator_valueL
    (isCompactOperator_w1p_valueL_of_isLipschitzDomain hd hb hLip) k

/-- On a bounded Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 1`), the value embedding
`H²(Ω) → L²(Ω)` is a compact operator. -/
theorem isCompactOperator_wkp_valueL_two_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    IsCompactOperator (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2) := by
  have hcomp : Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2 =
      (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 1).comp
        (Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1) := by
    ext u
    rw [ContinuousLinearMap.comp_apply, Wkp.valueL_apply, Wkp.valueL_apply, Wkp.lowerOrderL_apply,
      Wkp.value_succ]
  rw [hcomp]
  exact (isCompactOperator_wkp_lowerOrderL_of_isLipschitzDomain hd hb hLip 1).clm_comp
    (Wkp.valueL 1)

private def wkp0ToW1p0 {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Wkp0 volume Ω 2 2 →L[ℝ] W1p0 volume Ω 2 :=
  ((Wkp.firstOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp
    (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL).codRestrict
    (w1p0Submodule volume Ω 2).toSubmodule fun u ↦ by
      rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Wkp.firstOrderL_apply,
        Wkp.firstOrder_one, ← wkp0Submodule_one]
      exact Wkp.lowerOrder_mem_wkp0Submodule 1 u.2

/-- **Rellich–Kondrachov on `H²₀(Ω)`**: for any bounded open set `Ω ⊂ ℝ^d` (without boundary
regularity), the value embedding `H²₀(Ω) → L²(Ω)` is a compact operator. -/
theorem isCompactOperator_wkp0_valueL_two {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator
      ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
        (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL) := by
  have hfactor :
      (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
          (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL =
        (W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (wkp0ToW1p0 Ω) := by
    refine ContinuousLinearMap.ext fun u ↦ ?_
    have hL :
        ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
          (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL) u =
          Wkp.value 2 (u : Wkp volume Ω 2 2) :=
      Wkp.valueL_apply 2 (u : Wkp volume Ω 2 2)
    have hR :
        ((W1p0.valueL (mu := volume) (Omega := Ω) (p := 2)).comp (wkp0ToW1p0 Ω)) u =
          W1p.value ((wkp0ToW1p0 Ω u : W1p0 volume Ω 2) : W1p volume Ω 2) :=
      W1p0.valueL_apply (wkp0ToW1p0 Ω u)
    have hcoe : ((wkp0ToW1p0 Ω u : W1p0 volume Ω 2) : W1p volume Ω 2) =
        Wkp.firstOrder 1 (u : Wkp volume Ω 2 2) :=
      Wkp.firstOrderL_apply 1 (u : Wkp volume Ω 2 2)
    rw [hL, hR, hcoe, Wkp.value_firstOrder]
  rw [hfactor]
  exact (W1p0.isCompactOperator_valueL (by norm_num) hb).comp_clm (wkp0ToW1p0 Ω)

end RellichKondrachov

/-! ### Section 2: Coercivity of Shifted Biharmonic Forms -/

section Coercivity

/-- Coercivity of the shifted biharmonic form on `H²₀(Ω)` for every open `Ω ⊂ ℝ^d`, directly
from the `H²₀` gradient interpolation inequality. -/
theorem exists_coercive_biharmonicForm_add_norm_sq_wkp0 {d : ℕ}
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ u : H20Hilbert Ω,
        γ * ‖u‖ ^ 2 ≤
          biharmonicForm Ω (u : H2Hilbert Ω).toWkp +
            ‖Wkp.value 2 (u : H2Hilbert Ω).toWkp‖ ^ 2 := by
  let γ : ℝ := 2 / (3 + (d : ℝ))
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun u ↦ ?_⟩
  have hnorm : ‖u‖ ^ 2 =
      ‖Wkp.value 2 (u : H2Hilbert Ω).toWkp‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 (u : H2Hilbert Ω).toWkp)‖ ^ 2 +
        biharmonicForm Ω (u : H2Hilbert Ω).toWkp :=
    H2Hilbert.norm_sq_eq (u : H2Hilbert Ω)
  have hgrad :=
    norm_gradient_sq_le_of_mem_wkp0Submodule ((mem_h20Submodule_iff Ω (u : H2Hilbert Ω)).mp u.2)
  have hform_nn : 0 ≤ biharmonicForm Ω (u : H2Hilbert Ω).toWkp :=
    biharmonicForm_nonneg Ω _
  have hval_nn : 0 ≤ ‖Wkp.value 2 (u : H2Hilbert Ω).toWkp‖ ^ 2 := sq_nonneg _
  have hd_nn : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbound : ‖u‖ ^ 2 ≤
      ((3 + (d : ℝ)) / 2) *
        (biharmonicForm Ω (u : H2Hilbert Ω).toWkp +
          ‖Wkp.value 2 (u : H2Hilbert Ω).toWkp‖ ^ 2) := by nlinarith
  exact (mul_le_mul_of_nonneg_left hbound hγ_pos.le).trans_eq (by dsimp only [γ]; field_simp)

/-- **Coercivity of the shifted Neumann biharmonic form via Ehrling's inequality**: on any bounded
Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 1`), `biharmonicForm Ω u + ‖u‖²_{L²(Ω)} ≥ γ ‖u‖²_{H²(Ω)}`. -/
theorem exists_coercive_biharmonicForm_add_norm_sq_of_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ u : H2Hilbert Ω,
        γ * ‖u‖ ^ 2 ≤ biharmonicForm Ω u.toWkp + ‖Wkp.value 2 u.toWkp‖ ^ 2 := by
  let i : H2Hilbert Ω →ₗ[ℝ] Wkp volume Ω 2 1 :=
    ((Wkp.lowerOrderL (mu := volume) (Omega := Ω) (p := 2) 1).comp
      (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap).toLinearMap
  let j : Wkp volume Ω 2 1 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 1
  have hi : IsCompactOperator i := by
    have hK := (isCompactOperator_wkp_lowerOrderL_of_isLipschitzDomain hd hb hLip 1).comp_clm
      (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap
    simpa [i] using hK
  have hj : Function.Injective j := fun u v h ↦
    Wkp.ext 1 ((Wkp.valueL_apply 1 u).symm.trans (h.trans (Wkp.valueL_apply 1 v)))
  obtain ⟨C, hC_nn, hEhr⟩ :=
    hi.exists_norm_le_mul_norm_add_mul_norm hj (by norm_num : (0 : ℝ) < 1 / 2)
  let γ : ℝ := 1 / (2 * (1 + 2 * C ^ 2))
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun u ↦ ?_⟩
  have hi_eq : i u = Wkp.lowerOrder 1 u.toWkp := by
    change Wkp.lowerOrderL 1 ((H2Hilbert.toWkpCLE Ω) u) = Wkp.lowerOrder 1 u.toWkp
    rw [H2Hilbert.toWkpCLE_apply, Wkp.lowerOrderL_apply]
  have hgrad_le_i : ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ≤ ‖i u‖ := by
    rw [hi_eq, ← Wkp.iteratedGradient_zero]
    exact Wkp.norm_iteratedGradient_le 0 (Wkp.lowerOrder 1 u.toWkp)
  have hji_eq : j (i u) = Wkp.value 2 u.toWkp := by
    change Wkp.valueL 1 (i u) = Wkp.value 2 u.toWkp
    rw [hi_eq, Wkp.valueL_apply, ← Wkp.value_succ 1 u.toWkp]
  have hEhr_u : ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ≤
      (1 / 2 : ℝ) * ‖u‖ + C * ‖Wkp.value 2 u.toWkp‖ := by
    have h := hEhr u
    rw [hji_eq] at h
    exact hgrad_le_i.trans h
  have hgrad_sq : ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖u‖ ^ 2 + 2 * C ^ 2 * ‖Wkp.value 2 u.toWkp‖ ^ 2 := by
    have h1 : ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ^ 2 ≤
        ((1 / 2 : ℝ) * ‖u‖ + C * ‖Wkp.value 2 u.toWkp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hEhr_u 2
    have h2 : ((1 / 2 : ℝ) * ‖u‖ + C * ‖Wkp.value 2 u.toWkp‖) ^ 2 ≤
        2 * ((1 / 2 : ℝ) * ‖u‖) ^ 2 + 2 * (C * ‖Wkp.value 2 u.toWkp‖) ^ 2 := by
      nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖u‖ - C * ‖Wkp.value 2 u.toWkp‖)]
    linarith
  have hnorm : ‖u‖ ^ 2 =
      ‖Wkp.value 2 u.toWkp‖ ^ 2 +
        ‖W1p.gradient (Wkp.lowerOrder 1 u.toWkp)‖ ^ 2 +
        biharmonicForm Ω u.toWkp :=
    H2Hilbert.norm_sq_eq u
  have hhalf : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      biharmonicForm Ω u.toWkp + (1 + 2 * C ^ 2) * ‖Wkp.value 2 u.toWkp‖ ^ 2 := by
    linarith
  have hform_nn : 0 ≤ biharmonicForm Ω u.toWkp := biharmonicForm_nonneg Ω _
  have hC2_ge : 1 ≤ 1 + 2 * C ^ 2 := by linarith [sq_nonneg C]
  have hstep : (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤
      (1 + 2 * C ^ 2) * (biharmonicForm Ω u.toWkp + ‖Wkp.value 2 u.toWkp‖ ^ 2) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (1 + 2 * C ^ 2)⁻¹)
  refine le_of_eq_of_le (by dsimp only [γ]; field_simp) (hmul.trans_eq (by field_simp))

end Coercivity

/-! ### Section 3: Discrete Spectrum, Eigenbases, and Min-Max Attainment -/

section DiscreteSpectrum

private lemma nontrivial_euclideanSpace_of_one_le {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  refine ⟨⟨0, EuclideanSpace.single ⟨0, hd⟩ 1, fun h ↦ ?_⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) h
  simp at h0

private def neumannShiftedBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H2Hilbert Ω →L[ℝ] H2Hilbert Ω →L[ℝ] ℝ :=
  (∑ i : Fin d, ∑ j : Fin d,
    (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
      ((partialDeriv2L Ω i j).comp (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap)
      ((partialDeriv2L Ω i j).comp (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap)) +
  (innerSL ℝ (E := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))).bilinearComp
    ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
      (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap)
    ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
      (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap)

private lemma toWkpCLE_toCLM_apply {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : H2Hilbert Ω) :
    (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap u = u.toWkp :=
  H2Hilbert.toWkpCLE_apply u

private lemma neumannShiftedBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : H2Hilbert Ω) :
    neumannShiftedBilin Ω u v =
      biharmonicBilin Ω u.toWkp v.toWkp + biharmonicL2Bilin Ω u.toWkp v.toWkp := by
  let L2 := Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
  let toW := (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap
  rw [neumannShiftedBilin, add_apply, add_apply]
  have hsum : ((∑ i : Fin d, ∑ j : Fin d, (innerSL ℝ (E := L2)).bilinearComp
      ((partialDeriv2L Ω i j).comp toW) ((partialDeriv2L Ω i j).comp toW)) u) v =
      biharmonicBilin Ω u.toWkp v.toWkp := by
    rw [biharmonicBilin_apply, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    dsimp only [toW]
    rw [toWkpCLE_toCLM_apply, toWkpCLE_toCLM_apply, partialDeriv2L_apply, partialDeriv2L_apply]
  have hval : (((innerSL ℝ (E := L2)).bilinearComp
      ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp toW)
      ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp toW)) u) v =
      biharmonicL2Bilin Ω u.toWkp v.toWkp := by
    rw [ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, biharmonicL2Bilin_apply]
    dsimp only [toW]
    rw [toWkpCLE_toCLM_apply, toWkpCLE_toCLM_apply, Wkp.valueL_apply, Wkp.valueL_apply]
  rw [hsum, hval]

private lemma neumannShiftedBilin_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : H2Hilbert Ω) :
    neumannShiftedBilin Ω u v = neumannShiftedBilin Ω v u := by
  rw [neumannShiftedBilin_apply, neumannShiftedBilin_apply, biharmonicBilin_comm Ω u.toWkp v.toWkp,
    (biharmonicL2Bilin_symm Ω).eq u.toWkp v.toWkp]

private def dirichletShiftedBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H20Hilbert Ω →L[ℝ] H20Hilbert Ω →L[ℝ] ℝ :=
  (neumannShiftedBilin Ω).bilinearComp
    (h20Submodule Ω).toSubmodule.subtypeL
    (h20Submodule Ω).toSubmodule.subtypeL

private lemma dirichletShiftedBilin_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : H20Hilbert Ω) :
    dirichletShiftedBilin Ω u v =
      biharmonicBilin Ω (u : H2Hilbert Ω).toWkp (v : H2Hilbert Ω).toWkp +
        biharmonicL2Bilin Ω (u : H2Hilbert Ω).toWkp (v : H2Hilbert Ω).toWkp := by
  simp only [dirichletShiftedBilin, ContinuousLinearMap.bilinearComp_apply,
    Submodule.subtypeL_apply, neumannShiftedBilin_apply]

private lemma dirichletShiftedBilin_symm {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u v : H20Hilbert Ω) :
    dirichletShiftedBilin Ω u v = dirichletShiftedBilin Ω v u := by
  rw [dirichletShiftedBilin_apply, dirichletShiftedBilin_apply,
    biharmonicBilin_comm Ω (u : H2Hilbert Ω).toWkp (v : H2Hilbert Ω).toWkp,
    (biharmonicL2Bilin_symm Ω).eq (u : H2Hilbert Ω).toWkp (v : H2Hilbert Ω).toWkp]

private lemma isCoercive_dirichletShiftedBilin {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    IsCoercive (dirichletShiftedBilin Ω) := by
  obtain ⟨γ, hγ, hcoerc⟩ := exists_coercive_biharmonicForm_add_norm_sq_wkp0 Ω
  refine ⟨γ, hγ, fun u ↦ ?_⟩
  rw [dirichletShiftedBilin_apply, ← biharmonicForm_def, biharmonicL2Bilin_self, mul_assoc, ← sq]
  exact hcoerc u

private lemma isCoercive_neumannShiftedBilin {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    IsCoercive (neumannShiftedBilin Ω) := by
  obtain ⟨γ, hγ, hcoerc⟩ :=
    exists_coercive_biharmonicForm_add_norm_sq_of_isLipschitzDomain hd hb hLip
  refine ⟨γ, hγ, fun u ↦ ?_⟩
  rw [neumannShiftedBilin_apply, ← biharmonicForm_def, biharmonicL2Bilin_self, mul_assoc, ← sq]
  exact hcoerc u

private def h2ValueL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H2Hilbert Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
    (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap

private lemma h2ValueL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : H2Hilbert Ω) :
    h2ValueL Ω u = Wkp.value 2 u.toWkp := by
  rw [h2ValueL, ContinuousLinearMap.comp_apply]
  change Wkp.valueL 2 ((H2Hilbert.toWkpCLE Ω) u) = Wkp.value 2 u.toWkp
  rw [H2Hilbert.toWkpCLE_apply, Wkp.valueL_apply]

private def h20ValueL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    H20Hilbert Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  (h2ValueL Ω).comp (h20Submodule Ω).toSubmodule.subtypeL

private lemma h20ValueL_apply {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) (u : H20Hilbert Ω) :
    h20ValueL Ω u = Wkp.value 2 (u : H2Hilbert Ω).toWkp := by
  rw [h20ValueL, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, h2ValueL_apply]

private lemma denseRange_h20ValueL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    DenseRange (h20ValueL Ω) := by
  have hcoe : (LinearMap.range (h20ValueL Ω : H20Hilbert Ω →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
      Set (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) =
      Set.range (h20ValueL Ω) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  rw [DenseRange, ← hcoe, Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro f hf
  apply Lp.ext
  have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), f x = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (Lp.locallyIntegrableOn f (by simp)) fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    let uWkp : Wkp volume Ω 2 2 := Wkp.ofTestFunctionₗ 2 φ
    let uH2 : H2Hilbert Ω := (H2Hilbert.toWkpCLE Ω).symm uWkp
    have hu_mem : uH2 ∈ h20Submodule Ω := by
      rw [mem_h20Submodule_iff]
      change ((H2Hilbert.toWkpCLE Ω).symm uWkp).toWkp ∈ wkp0Submodule volume Ω 2 2
      rw [H2Hilbert.toWkpCLE_symm_apply, H2Hilbert.toWkp_ofWkp]
      exact Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φ
    let u : H20Hilbert Ω := ⟨uH2, hu_mem⟩
    have hinner : ⟪h20ValueL Ω u, f⟫_ℝ = 0 := hf _ ⟨u, rfl⟩
    have hJu : h20ValueL Ω u = testFunctionLp 2 φ := by
      rw [h20ValueL_apply]
      change Wkp.value 2 ((H2Hilbert.toWkpCLE Ω).symm uWkp).toWkp = testFunctionLp 2 φ
      rw [H2Hilbert.toWkpCLE_symm_apply, H2Hilbert.toWkp_ofWkp]
      exact Wkp.value_ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ
    rw [hJu, L2.inner_def] at hinner
    calc
      ∫ x, g x • f x = ∫ x in (Ω : Set _), g x • f x := by
        rw [← integral_indicator Ω.isOpen.measurableSet]
        congr 1
        symm
        apply Set.indicator_eq_self.2
        exact (Function.support_smul_subset_left g fun x ↦ f x).trans
          ((subset_tsupport g).trans hgs)
      _ = 0 := by
        rw [← hinner]
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
        rw [hx]
        exact mul_comm _ _
  exact Filter.EventuallyEq.trans hzero
    (Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))).symm

private lemma isCompactOperator_h20ValueL {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (h20ValueL Ω) := by
  let toWkp0 : H20Hilbert Ω →L[ℝ] Wkp0 volume Ω 2 2 :=
    ((H2Hilbert.toWkpCLE Ω).toContinuousLinearMap.comp
      (h20Submodule Ω).toSubmodule.subtypeL).codRestrict
      (wkp0Submodule volume Ω 2 2).toSubmodule fun u ↦ u.2
  have hfactor : h20ValueL Ω =
      ((Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
        (wkp0Submodule volume Ω 2 2).toSubmodule.subtypeL).comp toWkp0 :=
    ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hfactor]
  exact (isCompactOperator_wkp0_valueL_two hb).comp_clm toWkp0

private lemma orthonormal_inner_eq_ite {ι H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : ι → H} (hb : Orthonormal ℝ b)
    (i j : ι) : ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h; simp [hb.1 i]
  · simp [h, hb.2 h]

private theorem mul_norm_value_sq_le_biharmonicForm_of_ortho {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V : Submodule ℝ (Wkp volume Ω 2 2)}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → Wkp volume Ω 2 2}
    (hmem : ∀ j, eigvec j ∈ V)
    (hmono : Monotone μ)
    (hval : ∀ j, Wkp.value 2 (eigvec j) = basis j)
    (heig : ∀ j, ∀ v ∈ V, biharmonicBilin Ω (eigvec j) v = μ j * biharmonicL2Bilin Ω (eigvec j) v)
    (k : ℕ) {v : Wkp volume Ω 2 2} (hv : v ∈ V)
    (hortho : ∀ i < k, ⟪basis i, Wkp.value 2 v⟫_ℝ = 0) :
    μ k * ‖Wkp.value 2 v‖ ^ 2 ≤ biharmonicForm Ω v := by
  let c : ℕ → ℝ := fun j ↦ basis.repr (Wkp.value 2 v) j
  have hc_eq (j : ℕ) : c j = ⟪basis j, Wkp.value 2 v⟫_ℝ := basis.repr_apply_apply (Wkp.value 2 v) j
  have hgram (N : ℕ) : ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 ≤ biharmonicForm Ω v := by
    let sN : Wkp volume Ω 2 2 := ∑ j ∈ Finset.range N, c j • eigvec j
    have hnn : 0 ≤ biharmonicBilin Ω (v - sN) (v - sN) := biharmonicForm_nonneg Ω (v - sN)
    have hae (i j : ℕ) :
        biharmonicBilin Ω (eigvec i) (eigvec j) = if i = j then μ i else 0 := by
      rw [heig i (eigvec j) (hmem j), biharmonicL2Bilin_apply, hval i, hval j,
        orthonormal_inner_eq_ite basis.orthonormal i j]
      split_ifs <;> ring
    have hsNv : biharmonicBilin Ω sN v = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [heig j v hv, biharmonicL2Bilin_apply, hval j, ← hc_eq j]
      ring
    have hvsN : biharmonicBilin Ω v sN = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      rw [biharmonicBilin_comm Ω v sN, hsNv]
    have hsNsN : biharmonicBilin Ω sN sN = ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [sN, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hae]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hinner : (∑ x ∈ Finset.range N, c x * if x = j then μ x else 0) = c j * μ j := by
        rw [Finset.sum_eq_single j (fun x _ hxj ↦ by simp [hxj]) (fun h ↦ (h hj).elim)]
        simp
      rw [hinner]
      ring
    have hexp : biharmonicBilin Ω (v - sN) (v - sN) =
        biharmonicForm Ω v - ∑ j ∈ Finset.range N, μ j * (c j) ^ 2 := by
      simp only [map_sub, LinearMap.sub_apply, hsNv, hvsN, hsNsN]
      rw [← biharmonicForm_def Ω v]
      ring
    linarith
  have hpartial (N : ℕ) : μ k * ∑ j ∈ Finset.range N, (c j) ^ 2 ≤ biharmonicForm Ω v := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (hgram N)
    by_cases hjk : j < k
    · have hcj : c j = 0 := by rw [hc_eq, hortho j hjk]
      simp [hcj]
    · exact mul_le_mul_of_nonneg_right (hmono (not_lt.mp hjk)) (sq_nonneg _)
  have hparseval : HasSum (fun j : ℕ ↦ (c j) ^ 2) (‖Wkp.value 2 v‖ ^ 2) := by
    have h := lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (Wkp.value 2 v))
    rw [ENNReal.toReal_ofNat, Real.rpow_two, basis.repr.norm_map] at h
    exact h.congr_fun fun j ↦ by simp [c, Real.norm_eq_abs, sq_abs]
  exact le_of_tendsto (hparseval.tendsto_sum_nat.const_mul (μ k)) (Eventually.of_forall hpartial)

private theorem courantFischer_biharmonic_eq_of_hilbertBasis {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {V : Submodule ℝ (Wkp volume Ω 2 2)}
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))}
    {μ : ℕ → ℝ} {eigvec : ℕ → Wkp volume Ω 2 2}
    (hmem : ∀ j, eigvec j ∈ V)
    (hmono : Monotone μ)
    (hval : ∀ j, Wkp.value 2 (eigvec j) = basis j)
    (heig : ∀ j, ∀ v ∈ V, biharmonicBilin Ω (eigvec j) v = μ j * biharmonicL2Bilin Ω (eigvec j) v)
    (k : ℕ) :
    (biharmonicBilin Ω).courantFischer (biharmonicL2Bilin Ω) V k = μ k := by
  have hortho (i j : ℕ) :
      biharmonicL2Bilin Ω (eigvec i) (eigvec j) = if i = j then 1 else 0 := by
    rw [biharmonicL2Bilin_apply, hval i, hval j, orthonormal_inner_eq_ite basis.orthonormal i j]
  refine LinearMap.BilinForm.courantFischer_eq_eigenvalue_of_b_orthonormal
    ((biharmonicL2Bilin_isPosDefOn_top Ω).mono le_top)
    (e := fun i : Fin (k + 1) ↦ eigvec i.1)
    (μ := fun i : Fin (k + 1) ↦ μ i.1) (fun _ _ hij ↦ hmono hij)
    (fun i ↦ ⟨hmem i.1, heig i.1⟩)
    (fun i j ↦ by simpa [Fin.ext_iff] using hortho i.1 j.1)
    (fun v hvV hv ↦ ?_)
  rw [biharmonicL2Bilin_self, ← biharmonicForm_def]
  exact mul_norm_value_sq_le_biharmonicForm_of_ortho hmem hmono hval heig k hvV fun i hi ↦ by
    have h := hv ⟨i, hi⟩
    rwa [biharmonicL2Bilin_apply, hval] at h

private lemma trace_eq_sum_inner_single {d : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d)) (T : _ →ₗ[ℝ] _) =
      ∑ i : Fin d, ⟪T (EuclideanSpace.single i (1 : ℝ)), EuclideanSpace.single i (1 : ℝ)⟫_ℝ := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin d) ℝ).toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
  simp

/-- **Discrete Dirichlet biharmonic spectrum and orthonormal eigenbasis**: on any nonempty bounded
open set `Ω ⊂ ℝ^d` (`d ≥ 1`), there exist an `L²(Ω)`-orthonormal Hilbert basis `basis`, a strictly
positive monotone divergent eigenvalue sequence `lam`, and `H²₀(Ω)` eigenfunctions `eigvec` whose
values are `basis` and whose eigenvalues coincide with `dirichletBiharmonicEigenvalue Ω`. -/
theorem exists_dirichletBiharmonic_hilbertBasis {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (lam : ℕ → ℝ) (eigvec : ℕ → Wkp0 volume Ω 2 2),
      (∀ k, 0 < lam k) ∧
      Monotone lam ∧
      Tendsto lam atTop atTop ∧
      (∀ k, Wkp.value 2 (eigvec k : Wkp volume Ω 2 2) = basis k) ∧
      (∀ (k : ℕ) (v : Wkp0 volume Ω 2 2),
        biharmonicBilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
          lam k * biharmonicL2Bilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)) ∧
      ∀ k, lam k = dirichletBiharmonicEigenvalue Ω k := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hinf :
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Ω.isOpen hne
  obtain ⟨basis, kappa, eigvecH, _, hmono_k, htend_k, hvalH, heigH, -⟩ :=
    (isCoercive_dirichletShiftedBilin Ω).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      (isCompactOperator_h20ValueL hb) (denseRange_h20ValueL Ω) (dirichletShiftedBilin_symm Ω) hinf
  let lam : ℕ → ℝ := fun k ↦ kappa k - 1
  let eigvec : ℕ → Wkp0 volume Ω 2 2 := fun k ↦ ⟨(eigvecH k : H2Hilbert Ω).toWkp, (eigvecH k).2⟩
  have hval (k : ℕ) : Wkp.value 2 (eigvec k : Wkp volume Ω 2 2) = basis k := by
    simpa only [eigvec, ← h20ValueL_apply] using hvalH k
  have heig : ∀ (k : ℕ) (v : Wkp0 volume Ω 2 2),
      biharmonicBilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
        lam k * biharmonicL2Bilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) := by
    intro k v
    let vH : H20Hilbert Ω := ⟨H2Hilbert.ofWkp (v : Wkp volume Ω 2 2), v.2⟩
    have h := heigH k vH
    rw [dirichletShiftedBilin_apply, h20ValueL_apply, h20ValueL_apply] at h
    change biharmonicBilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) +
        biharmonicL2Bilin Ω (eigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
      kappa k * ⟪Wkp.value 2 (eigvec k : Wkp volume Ω 2 2), Wkp.value 2 (v : Wkp volume Ω 2 2)⟫_ℝ
      at h
    rw [← biharmonicL2Bilin_apply] at h
    dsimp only [lam]
    linarith
  have hnn : ∀ k, 0 ≤ lam k := fun k ↦ by
    have h := heig k (eigvec k)
    rw [← biharmonicForm_def, biharmonicL2Bilin_self, hval k, basis.orthonormal.1 k, one_pow,
      mul_one] at h
    exact h ▸ biharmonicForm_nonneg Ω _
  have hpos : ∀ k, 0 < lam k := fun k ↦ by
    refine lt_of_le_of_ne (hnn k) (fun hzero ↦ ?_)
    have hform0 : biharmonicForm Ω (eigvec k : Wkp volume Ω 2 2) = 0 := by
      have h := heig k (eigvec k)
      rw [← biharmonicForm_def, biharmonicL2Bilin_self, hval k, basis.orthonormal.1 k, one_pow,
        mul_one, ← hzero] at h
      exact h
    rw [biharmonicForm_eq_sum_norm_sq] at hform0
    have hp2_0 : ∀ i j : Fin d, partialDeriv2 Ω i j (eigvec k : Wkp volume Ω 2 2) = 0 := by
      intro i j
      have hsq : ‖partialDeriv2 Ω i j (eigvec k : Wkp volume Ω 2 2)‖ ^ 2 = 0 := by
        have hi : ∑ m : Fin d, ‖partialDeriv2 Ω i m (eigvec k : Wkp volume Ω 2 2)‖ ^ 2 = 0 :=
          Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            |>.mp hform0 i (Finset.mem_univ i)
        exact Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)
          |>.mp hi j (Finset.mem_univ j)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have htrace0 :
        (fun x ↦ -LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
          (Wkp.iteratedGradient 1 (eigvec k : Wkp volume Ω 2 2) x)) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
          fun x ↦ 0 * Wkp.value 2 (eigvec k : Wkp volume Ω 2 2) x := by
      have hdiag : ∀ i : Fin d,
          (fun x ↦ ⟪Wkp.iteratedGradient 1 (eigvec k : Wkp volume Ω 2 2) x
              (EuclideanSpace.single i (1 : ℝ)),
            EuclideanSpace.single i (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := fun i ↦ by
        have h0 := (Lp.ext_iff.mp (hp2_0 i i)).trans (Lp.coeFn_zero ℝ 2 _)
        exact (partialDeriv2_ae_eq Ω i i (eigvec k : Wkp volume Ω 2 2)).symm.trans h0
      filter_upwards [ae_all_iff.mpr hdiag] with x hx
      rw [zero_mul, neg_eq_zero]
      change LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        ((Wkp.iteratedGradient 1 (eigvec k : Wkp volume Ω 2 2) x : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = 0
      rw [trace_eq_sum_inner_single]
      exact Finset.sum_eq_zero fun i _ ↦ hx i
    have hueq0 := eq_zero_of_mem_wkp0Submodule_neg_laplacian_eq_euclidean hd hb 0 (eigvec k).2
      htrace0
    have hval0 : basis k = 0 := by
      rw [← hval k, hueq0, ← Wkp.valueL_apply, map_zero]
    have hnorm1 := basis.orthonormal.1 k
    rw [hval0, norm_zero] at hnorm1
    exact one_ne_zero hnorm1.symm
  have hmono : Monotone lam := fun i j hij ↦ sub_le_sub_right (hmono_k hij) 1
  have htend : Tendsto lam atTop atTop := htend_k.atTop_add tendsto_const_nhds
  have hcf : ∀ k, dirichletBiharmonicEigenvalue Ω k = lam k := fun k ↦ by
    rw [dirichletBiharmonicEigenvalue_def]
    exact courantFischer_biharmonic_eq_of_hilbertBasis (fun j ↦ (eigvec j).2) hmono hval
      (fun j v hv ↦ heig j ⟨v, hv⟩) k
  exact ⟨basis, lam, eigvec, hpos, hmono, htend, hval, heig, fun k ↦ (hcf k).symm⟩

/-- Every variational Dirichlet biharmonic eigenvalue is strictly positive on a nonempty bounded
open set `Ω ⊂ ℝ^d` (`d ≥ 1`). -/
theorem dirichletBiharmonicEigenvalue_pos {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    0 < dirichletBiharmonicEigenvalue Ω k := by
  obtain ⟨_, lam, _, hpos, _, _, _, _, hcf⟩ := exists_dirichletBiharmonic_hilbertBasis hd hne hb
  rw [← hcf k]
  exact hpos k

/-- Variational Dirichlet biharmonic eigenvalues are nondecreasing on nonempty bounded open sets
`Ω ⊂ ℝ^d` (`d ≥ 1`). -/
theorem monotone_dirichletBiharmonicEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Monotone (dirichletBiharmonicEigenvalue Ω) := by
  obtain ⟨_, lam, _, _, hmono, _, _, _, hcf⟩ := exists_dirichletBiharmonic_hilbertBasis hd hne hb
  intro i j hij
  rw [← hcf i, ← hcf j]
  exact hmono hij

/-- Variational Dirichlet biharmonic eigenvalues diverge to `+∞` on nonempty bounded open sets
`Ω ⊂ ℝ^d` (`d ≥ 1`). -/
theorem tendsto_dirichletBiharmonicEigenvalue_atTop {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Tendsto (dirichletBiharmonicEigenvalue Ω) atTop atTop := by
  obtain ⟨_, lam, _, _, _, htend, _, _, hcf⟩ := exists_dirichletBiharmonic_hilbertBasis hd hne hb
  exact htend.congr hcf

/-- **Attaining min-max subspace**: on a nonempty bounded open set `Ω ⊂ ℝ^d` (`d ≥ 1`), for every
`k : ℕ` there exists a `(k + 1)`-dimensional subspace `L ≤ H²₀(Ω)` on which
`biharmonicForm Ω u ≤ dirichletBiharmonicEigenvalue Ω k * ‖u‖²_{L²(Ω)}`. -/
theorem exists_dirichletBiharmonic_subspace_le {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    ∃ L : Submodule ℝ (Wkp volume Ω 2 2),
      L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule ∧
      Module.Finite ℝ L ∧
      Module.finrank ℝ L = k + 1 ∧
      ∀ u ∈ L, biharmonicForm Ω u ≤ dirichletBiharmonicEigenvalue Ω k * ‖Wkp.value 2 u‖ ^ 2 := by
  obtain ⟨basis, lam, eigvec, _, hmono, _, hval, heig, hcf⟩ :=
    exists_dirichletBiharmonic_hilbertBasis hd hne hb
  let e : Fin (k + 1) → Wkp volume Ω 2 2 := fun i ↦ (eigvec i.1 : Wkp volume Ω 2 2)
  let L : Submodule ℝ (Wkp volume Ω 2 2) := Submodule.span ℝ (Set.range e)
  have hsub : L ≤ (wkp0Submodule volume Ω 2 2).toSubmodule :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (eigvec i.1).2)
  have hortho (i j : Fin (k + 1)) :
      biharmonicL2Bilin Ω (e i) (e j) = if i = j then 1 else 0 := by
    rw [biharmonicL2Bilin_apply, hval i.1, hval j.1, orthonormal_inner_eq_ite basis.orthonormal]
    simp [Fin.ext_iff]
  have hli : LinearIndependent ℝ e :=
    LinearMap.BilinForm.linearIndependent_of_b_orthonormal (biharmonicL2Bilin Ω) hortho
  have hfin : Module.Finite ℝ L := Module.Finite.span_of_finite ℝ (Set.finite_range e)
  have hdim : Module.finrank ℝ L = k + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨L, hsub, hfin, hdim, fun u hu ↦ ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have he_eig : ∀ i : Fin (k + 1),
      e i ∈ (biharmonicBilin Ω).genEigenspace (biharmonicL2Bilin Ω)
        (wkp0Submodule volume Ω 2 2).toSubmodule (lam i.1) :=
    fun i ↦ ⟨(eigvec i.1).2, fun v hv ↦ heig i.1 ⟨v, hv⟩⟩
  rw [biharmonicForm_def, ← biharmonicL2Bilin_self,
    LinearMap.BilinForm.apply_sum_smul_of_b_orthonormal_eigenvecs he_eig hortho c,
    LinearMap.BilinForm.b_apply_sum_smul_of_b_orthonormal hortho c, Finset.mul_sum, ← hcf k]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : lam i.1 ≤ lam k := hmono (Fin.is_le i)
  nlinarith [sq_nonneg (c i)]

/-- **Discrete Neumann biharmonic spectrum and orthonormal eigenbasis**: on any nonempty bounded
Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 1`), there exist an `L²(Ω)`-orthonormal Hilbert basis `basis`,
a non-negative monotone divergent eigenvalue sequence `μ`, and `H²(Ω)` eigenfunctions `eigvec`
whose values are `basis` and whose eigenvalues coincide with `neumannBiharmonicEigenvalue Ω`. -/
theorem exists_neumannBiharmonic_hilbertBasis {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (μ : ℕ → ℝ) (eigvec : ℕ → Wkp volume Ω 2 2),
      (∀ k, 0 ≤ μ k) ∧
      Monotone μ ∧
      Tendsto μ atTop atTop ∧
      (∀ k, Wkp.value 2 (eigvec k) = basis k) ∧
      (∀ (k : ℕ) (v : Wkp volume Ω 2 2),
        biharmonicBilin Ω (eigvec k) v = μ k * biharmonicL2Bilin Ω (eigvec k) v) ∧
      ∀ k, μ k = neumannBiharmonicEigenvalue Ω k := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_of_one_le hd
  have hinf :
      ¬ FiniteDimensional ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
    L2.not_finiteDimensional_restrict_of_isOpen (𝕜 := ℝ) volume Ω.isOpen hne
  have hK : IsCompactOperator (h2ValueL Ω) := by
    have heq : h2ValueL Ω =
        (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2).comp
          (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap := rfl
    rw [heq]
    exact (isCompactOperator_wkp_valueL_two_of_isLipschitzDomain hd hb hLip).comp_clm
      (H2Hilbert.toWkpCLE Ω).toContinuousLinearMap
  have hdense : DenseRange (h2ValueL Ω) := by
    refine (denseRange_h20ValueL Ω).mono ?_
    rintro _ ⟨u, rfl⟩
    exact ⟨(u : H2Hilbert Ω), rfl⟩
  obtain ⟨basis, kappa, eigvecH, _, hmono_k, htend_k, hvalH, heigH, -⟩ :=
    (isCoercive_neumannShiftedBilin hd hb hLip).exists_hilbertBasis_nat_forall_apply_eq_smul_inner
      hK hdense (neumannShiftedBilin_symm Ω) hinf
  let μ : ℕ → ℝ := fun k ↦ kappa k - 1
  let eigvec : ℕ → Wkp volume Ω 2 2 := fun k ↦ (eigvecH k).toWkp
  have hval (k : ℕ) : Wkp.value 2 (eigvec k) = basis k := by
    simpa only [eigvec, ← h2ValueL_apply] using hvalH k
  have heig : ∀ (k : ℕ) (v : Wkp volume Ω 2 2),
      biharmonicBilin Ω (eigvec k) v = μ k * biharmonicL2Bilin Ω (eigvec k) v := by
    intro k v
    have h := heigH k (H2Hilbert.ofWkp v)
    rw [neumannShiftedBilin_apply, h2ValueL_apply, h2ValueL_apply, H2Hilbert.toWkp_ofWkp] at h
    rw [← biharmonicL2Bilin_apply] at h
    dsimp only [μ, eigvec]
    linarith
  have hnn : ∀ k, 0 ≤ μ k := fun k ↦ by
    have h := heig k (eigvec k)
    rw [← biharmonicForm_def, biharmonicL2Bilin_self, hval k, basis.orthonormal.1 k, one_pow,
      mul_one] at h
    exact h ▸ biharmonicForm_nonneg Ω _
  have hmono : Monotone μ := fun i j hij ↦ sub_le_sub_right (hmono_k hij) 1
  have htend : Tendsto μ atTop atTop := htend_k.atTop_add tendsto_const_nhds
  have hcf : ∀ k, neumannBiharmonicEigenvalue Ω k = μ k := fun k ↦ by
    rw [neumannBiharmonicEigenvalue_def]
    exact courantFischer_biharmonic_eq_of_hilbertBasis (fun _ ↦ trivial) hmono hval
      (fun j v _ ↦ heig j v) k
  exact ⟨basis, μ, eigvec, hnn, hmono, htend, hval, heig, fun k ↦ (hcf k).symm⟩

/-- Variational Neumann biharmonic eigenvalues are nondecreasing on nonempty bounded Lipschitz
domains `Ω ⊂ ℝ^d` (`d ≥ 1`). -/
theorem monotone_neumannBiharmonicEigenvalue {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    Monotone (neumannBiharmonicEigenvalue Ω) := by
  obtain ⟨_, μ, _, _, hmono, _, _, _, hcf⟩ := exists_neumannBiharmonic_hilbertBasis hd hne hb hLip
  intro i j hij
  rw [← hcf i, ← hcf j]
  exact hmono hij

/-- Variational Neumann biharmonic eigenvalues diverge to `+∞` on nonempty bounded Lipschitz
domains `Ω ⊂ ℝ^d` (`d ≥ 1`). -/
theorem tendsto_neumannBiharmonicEigenvalue_atTop {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    Tendsto (neumannBiharmonicEigenvalue Ω) atTop atTop := by
  obtain ⟨_, μ, _, _, _, htend, _, _, hcf⟩ := exists_neumannBiharmonic_hilbertBasis hd hne hb hLip
  exact htend.congr hcf

end DiscreteSpectrum

/-! ### Section 4: Kernel of the Neumann Form and Low Eigenvalues -/

section NeumannKernel

/-- Coordinate linear mode `x ↦ x j` in `H²(Ω)` on a bounded open set `Ω ⊂ ℝ^d`. -/
def coordMode {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) : Wkp volume Ω 2 2 :=
  ofContDiff hb (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

/-- The `(d + 1)`-element affine basis family `[1, x_0, ..., x_{d-1}]` in `H²(Ω)`. -/
def affineMode {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Fin (d + 1) → Wkp volume Ω 2 2 :=
  Fin.cases (constMode hb) (coordMode hb)

/-- The subspace of affine functions `span {1, x_0, ..., x_{d-1}} ⊆ H²(Ω)` on a bounded open
set `Ω ⊂ ℝ^d`. -/
def affineSubspace {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) : Submodule ℝ (Wkp volume Ω 2 2) :=
  Submodule.span ℝ (Set.range (affineMode hb))

theorem coordMode_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    coordMode hb j = ofContDiff hb (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff :=
  rfl

theorem affineMode_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    affineMode hb = Fin.cases (constMode hb) (coordMode hb) :=
  rfl

theorem affineSubspace_def {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    affineSubspace hb = Submodule.span ℝ (Set.range (affineMode hb)) :=
  rfl

@[simp, grind =]
theorem affineMode_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    affineMode hb 0 = constMode hb :=
  rfl

@[simp, grind =]
theorem affineMode_succ {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    affineMode hb j.succ = coordMode hb j :=
  rfl

/-- The constant mode `constMode hb` belongs to `affineSubspace hb`. -/
theorem constMode_mem_affineSubspace {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    constMode hb ∈ affineSubspace hb :=
  Submodule.subset_span ⟨0, affineMode_zero hb⟩

/-- Every coordinate mode `coordMode hb j` belongs to `affineSubspace hb`. -/
theorem coordMode_mem_affineSubspace {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (j : Fin d) :
    coordMode hb j ∈ affineSubspace hb :=
  Submodule.subset_span ⟨j.succ, affineMode_succ hb j⟩

/-- On any nonempty bounded open set `Ω ⊂ ℝ^d`, the affine modes `{1, x_0, ..., x_{d-1}}` are
linearly independent in `H²(Ω)`. -/
theorem linearIndependent_affineModes {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    LinearIndependent ℝ (affineMode hb) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hval0 : Wkp.value 2 (∑ i : Fin (d + 1), c i • affineMode hb i) = 0 := by
    rw [hc, ← Wkp.valueL_apply, map_zero]
  have hae : (fun x : EuclideanSpace ℝ (Fin d) ↦ c 0 + ∑ j : Fin d, c j.succ * x j) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] 0 := by
    have hsum_ae := Wkp.value_finsetSum_ae (mu := volume) (Omega := Ω) (p := 2) 2
      Finset.univ (fun i : Fin (d + 1) ↦ c i • affineMode hb i)
    have hsmul_ae : ∀ i : Fin (d + 1),
        (Wkp.value 2 (c i • affineMode hb i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ c i * Wkp.value 2 (affineMode hb i) x := fun i ↦ by
      rw [Wkp.value_smul]
      exact (Lp.coeFn_smul (c i) (Wkp.value 2 (affineMode hb i))).mono fun x hx ↦ hx
    have hconst_ae := value_constMode_ae hb
    have hcoord_ae : ∀ j : Fin d,
        (Wkp.value 2 (coordMode hb j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ x j := fun j ↦
      value_ofContDiff_ae hb (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
    have h0 : (Wkp.value 2 (∑ i : Fin (d + 1), c i • affineMode hb i) :
        EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
      rw [hval0]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    filter_upwards [hsum_ae, ae_all_iff.mpr hsmul_ae, hconst_ae, ae_all_iff.mpr hcoord_ae, h0]
      with x hxsum hxsmul hxconst hxcoord hx0
    simp only [Pi.zero_apply] at hx0
    have heval : ∑ i : Fin (d + 1), c i * Wkp.value 2 (affineMode hb i) x = 0 := by
      rw [← hx0, hxsum]
      refine Finset.sum_congr rfl fun i _ ↦ (hxsmul i).symm
    rw [Fin.sum_univ_succ] at heval
    simp only [affineMode_zero, affineMode_succ] at heval
    rw [hxconst, mul_one] at heval
    change c 0 + ∑ j : Fin d, c j.succ * x j = 0
    rw [← heval]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hxcoord j]
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      c 0 + ∑ j : Fin d, c j.succ * x j) :=
    continuous_const.add
      (continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous)
  have hon : EqOn (fun x : EuclideanSpace ℝ (Fin d) ↦ c 0 + ∑ j : Fin d, c j.succ * x j)
      (fun _ ↦ 0) (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Measure.eqOn_open_of_ae_eq hae Ω.isOpen hcont.continuousOn continuousOn_const
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  have hcj : ∀ j : Fin d, c j.succ = 0 := fun j ↦ by
    let t : ℝ := r / 2
    have ht_pos : 0 < t := half_pos hr_pos
    let y : EuclideanSpace ℝ (Fin d) := x₀ + t • EuclideanSpace.single j (1 : ℝ)
    have hy_mem : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
      apply hr_ball
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
        ht_pos.le]
      have h1 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
      rw [h1, mul_one]
      exact half_lt_self hr_pos
    have hx₀_eq : c 0 + ∑ k : Fin d, c k.succ * x₀ k = 0 := hon hx₀
    have hy_eq : c 0 + ∑ k : Fin d, c k.succ * y k = 0 := hon hy_mem
    have hy_coord : ∀ k : Fin d, y k = x₀ k + if k = j then t else 0 := fun k ↦ by
      simp [y, eq_comm]
    have hdiff : (c 0 + ∑ k : Fin d, c k.succ * y k) -
        (c 0 + ∑ k : Fin d, c k.succ * x₀ k) = c j.succ * t := by
      have hsum_diff : ∑ k : Fin d, c k.succ * y k - ∑ k : Fin d, c k.succ * x₀ k =
          ∑ k : Fin d, c k.succ * (if k = j then t else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hy_coord k]
        ring
      have hsingle : (∑ k : Fin d, c k.succ * (if k = j then t else 0)) = c j.succ * t := by
        rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj])
          (fun h ↦ (h (Finset.mem_univ j)).elim)]
        simp
      linarith
    have hmul0 : c j.succ * t = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_right ht_pos.ne'
  have hc0 : c 0 = 0 := by
    have hx₀_eq : c 0 + ∑ k : Fin d, c k.succ * x₀ k = 0 := hon hx₀
    simp only [hcj, zero_mul, Finset.sum_const_zero, add_zero] at hx₀_eq
    exact hx₀_eq
  intro i
  refine Fin.cases hc0 (fun j ↦ hcj j) i

/-- On any nonempty bounded open set `Ω ⊂ ℝ^d`, the affine subspace `affineSubspace hb` has
dimension `d + 1`. -/
theorem finrank_affineSubspace {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Module.finrank ℝ (affineSubspace hb) = d + 1 := by
  rw [affineSubspace_def, finrank_span_eq_card (linearIndependent_affineModes hne hb),
    Fintype.card_fin]

private lemma partialDeriv2_eq_zero_of_biharmonicForm_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : Wkp volume Ω 2 2}
    (hu : biharmonicForm Ω u = 0) (i j : Fin d) :
    partialDeriv2 Ω i j u = 0 := by
  rw [biharmonicForm_eq_sum_norm_sq] at hu
  have hi : ∑ m : Fin d, ‖partialDeriv2 Ω i m u‖ ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      |>.mp hu i (Finset.mem_univ i)
  have hij : ‖partialDeriv2 Ω i j u‖ ^ 2 = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)

private lemma iteratedGradient_eq_zero_of_biharmonicForm_eq_zero {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {u : Wkp volume Ω 2 2}
    (hu : biharmonicForm Ω u = 0) :
    Wkp.iteratedGradient 1 u = 0 := by
  apply Lp.ext
  have hp2 : ∀ i j : Fin d,
      (fun x ↦ ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i (1 : ℝ)),
          EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := fun i j ↦ by
    have h0 : (partialDeriv2 Ω i j u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] 0 := by
      rw [partialDeriv2_eq_zero_of_biharmonicForm_eq_zero hu i j]
      exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
    exact (partialDeriv2_ae_eq Ω i j u).symm.trans h0
  filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hp2 i j,
    Lp.coeFn_zero (IteratedGradient (EuclideanSpace ℝ (Fin d)) 1) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hzero
  rw [hzero, Pi.zero_apply]
  apply ContinuousLinearMap.ext
  intro v
  rw [zero_apply]
  ext j
  rw [PiLp.zero_apply]
  have hj : (Wkp.iteratedGradient 1 u x v) j =
      ⟪Wkp.iteratedGradient 1 u x v, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [hj]
  have hv : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  rw [hv, map_sum, sum_inner]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  have hxij : ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i (1 : ℝ)),
      EuclideanSpace.single j (1 : ℝ)⟫_ℝ = 0 := hx i j
  rw [hxij, mul_zero]

private lemma biharmonicForm_coordMode {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : Fin d) :
    biharmonicForm Ω (coordMode hb k) = 0 := by
  rw [biharmonicForm_eq_sum_norm_sq]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have h0 : partialDeriv2 Ω i j (coordMode hb k) = 0 := by
    apply Lp.ext
    rw [coordMode_def]
    refine (partialDeriv2_ofContDiff_ae hb (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff i j).trans ?_
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hx
    rw [hx, Pi.zero_apply]
    have hclm : PaperLib.Analysis.PDE.partialDeriv j
        (fun y : EuclideanSpace ℝ (Fin d) ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) y) =
        fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single j 1) := by
      funext y
      exact PaperLib.Analysis.PDE.partialDeriv_clm (EuclideanSpace.proj (𝕜 := ℝ) k) j y
    change PaperLib.Analysis.PDE.partialDeriv i
      (PaperLib.Analysis.PDE.partialDeriv j (fun y ↦ (EuclideanSpace.proj (𝕜 := ℝ) k) y)) x = 0
    rw [hclm, PaperLib.Analysis.PDE.partialDeriv_const]
  rw [h0, norm_zero, sq, mul_zero]

private lemma biharmonicForm_eq_zero_of_mem_affineSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ affineSubspace hb) :
    biharmonicForm Ω u = 0 := by
  let K : Submodule ℝ (Wkp volume Ω 2 2) :=
    { carrier := {w : Wkp volume Ω 2 2 | ∀ i j : Fin d, partialDeriv2 Ω i j w = 0}
      add_mem' := fun {a b} ha hb i j ↦ by rw [partialDeriv2_add, ha i j, hb i j, add_zero]
      zero_mem' := fun i j ↦ partialDeriv2_zero Ω i j
      smul_mem' := fun c {a} ha i j ↦ by rw [partialDeriv2_smul, ha i j, smul_zero] }
  have hsub : affineSubspace hb ≤ K := by
    rw [affineSubspace_def, Submodule.span_le]
    rintro _ ⟨m, rfl⟩ i j
    refine partialDeriv2_eq_zero_of_biharmonicForm_eq_zero ?_ i j
    refine Fin.cases (biharmonicForm_constMode hb) (fun k ↦ biharmonicForm_coordMode hb k) m
  have huK : ∀ i j : Fin d, partialDeriv2 Ω i j u = 0 := hsub hu
  rw [biharmonicForm_eq_sum_norm_sq]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  rw [huK i j, norm_zero, sq, mul_zero]

/-- **Kernel characterization of the Neumann biharmonic form**: on a bounded connected open set
`Ω ⊂ ℝ^d`, `biharmonicForm Ω u = 0` if and only if `u` lies in the affine subspace
`span {1, x_0, ..., x_{d-1}}`. -/
theorem biharmonicForm_eq_zero_iff_mem_affineSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : Wkp volume Ω 2 2) :
    biharmonicForm Ω u = 0 ↔ u ∈ affineSubspace hb := by
  refine ⟨fun hu ↦ ?_, biharmonicForm_eq_zero_of_mem_affineSubspace hb⟩
  have hhess : Wkp.iteratedGradient 1 u = 0 :=
    iteratedGradient_eq_zero_of_biharmonicForm_eq_zero hu
  have hgrad_const : ∀ j : Fin d, ∃ c : ℝ,
      (fun x ↦ W1p.gradient (Wkp.lowerOrder 1 u) x j) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun _ ↦ c := by
    intro j
    obtain ⟨dj, hdj_val, hdj_grad⟩ :=
      Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq u
        (EuclideanSpace.single j (1 : ℝ))
    have hdj_grad0 : W1p.gradient dj = 0 := by
      apply Lp.ext
      have hcoord : ∀ i : Fin d,
          (fun x ↦ W1p.gradient dj x i) =ᵐ[volume.restrict (Ω : Set _)] 0 := fun i ↦ by
        have h1 : (fun x ↦ W1p.gradient dj x i) =ᵐ[volume.restrict (Ω : Set _)]
            fun x ↦ ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
          filter_upwards [hdj_grad (EuclideanSpace.single i (1 : ℝ))] with x hx
          simpa only [EuclideanSpace.inner_single_right, one_mul, conj_trivial] using hx
        have h2 : (fun x ↦ ⟪Wkp.iteratedGradient 1 u x (EuclideanSpace.single i (1 : ℝ)),
              EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =ᵐ[volume.restrict (Ω : Set _)] 0 := by
          have h0 : (Wkp.iteratedGradient 1 u :
              EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
              =ᵐ[volume.restrict (Ω : Set _)] 0 := by
            rw [hhess]
            exact Lp.coeFn_zero _ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
          filter_upwards [h0] with x hx
          simp [hx]
        exact h1.trans h2
      filter_upwards [ae_all_iff.mpr hcoord,
        Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx hzero
      rw [hzero, Pi.zero_apply]
      ext i
      exact hx i
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn hdj_grad0
    refine ⟨c, ?_⟩
    have hweak_u : HasWeakLineDerivOn volume Ω (Wkp.value 2 u)
        (fun x ↦ W1p.gradient (Wkp.lowerOrder 1 u) x j) (EuclideanSpace.single j (1 : ℝ)) := by
      have h1 := (W1p.hasWeakFDerivOn (Wkp.lowerOrder 1 u)).hasWeakLineDerivOn
        (EuclideanSpace.single j (1 : ℝ))
      rw [Wkp.value_lowerOrder_one] at h1
      refine h1.congr_ae_deriv ?_
      filter_upwards with x
      simp [EuclideanSpace.inner_single_right]
    have hae_eq := hdj_val.ae_eq hweak_u
    exact hae_eq.symm.trans hc
  choose c hc using hgrad_const
  let v : Wkp volume Ω 2 2 := ∑ j : Fin d, c j • coordMode hb j
  have hv_mem : v ∈ affineSubspace hb :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (coordMode_mem_affineSubspace hb j)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := ∑ j : Fin d, c j • EuclideanSpace.proj (𝕜 := ℝ) j
  have hL_apply : ∀ x : EuclideanSpace ℝ (Fin d), L x = ∑ j : Fin d, c j * x j := fun x ↦ by
    simp [L, smul_eq_mul]
  have hf_cd : ContDiff ℝ 1 (L : EuclideanSpace ℝ (Fin d) → ℝ) := L.contDiff
  have hv_val_ae : (Wkp.value 1 (Wkp.lowerOrder 1 v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] (L : EuclideanSpace ℝ (Fin d) → ℝ) := by
    rw [← Wkp.value_succ 1 v]
    have hsum_ae := Wkp.value_finsetSum_ae (mu := volume) (Omega := Ω) (p := 2) 2
      Finset.univ (fun j : Fin d ↦ c j • coordMode hb j)
    have hsmul_ae : ∀ j : Fin d,
        (Wkp.value 2 (c j • coordMode hb j) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ c j * x j := fun j ↦ by
      rw [Wkp.value_smul]
      filter_upwards [Lp.coeFn_smul (c j) (Wkp.value 2 (coordMode hb j)),
        value_ofContDiff_ae hb (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff] with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, coordMode_def, hx2]
      rfl
    filter_upwards [hsum_ae, ae_all_iff.mpr hsmul_ae] with x hxs hxsm
    rw [hxs, hL_apply x]
    exact Finset.sum_congr rfl fun j _ ↦ hxsm j
  have hv_grad_ae :
      (W1p.gradient (Wkp.lowerOrder 1 v) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] gradient (L : _ → ℝ) := by
    rw [← Wkp.iteratedGradient_zero]
    filter_upwards [Wkp.iteratedGradient_ae_eq_of_contDiffOn 0 (Wkp.lowerOrder 1 v)
      hf_cd.contDiffOn hv_val_ae] with x hx
    simpa only [iteratedGradientChain_zero] using hx
  have hf_grad : ∀ x j, gradient (L : EuclideanSpace ℝ (Fin d) → ℝ) x j = c j := fun x j ↦ by
    have h1 : gradient (L : EuclideanSpace ℝ (Fin d) → ℝ) x j =
        ⟪gradient (L : EuclideanSpace ℝ (Fin d) → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
      rw [EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    rw [h1, inner_gradient_left, L.fderiv, hL_apply]
    simp [eq_comm]
  have huv_grad0 : W1p.gradient (Wkp.lowerOrder 1 (u - v)) = 0 := by
    apply Lp.ext
    rw [← Wkp.firstOrder_one (u - v), ← Wkp.firstOrderL_apply, map_sub, Wkp.firstOrderL_apply,
      Wkp.firstOrderL_apply, W1p.gradient_sub, Wkp.firstOrder_one u, Wkp.firstOrder_one v]
    filter_upwards [Lp.coeFn_sub (W1p.gradient (Wkp.lowerOrder 1 u))
        (W1p.gradient (Wkp.lowerOrder 1 v)),
      ae_all_iff.mpr hc, hv_grad_ae,
      Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))]
      with x hxsub hxuc hxv hzero
    rw [hxsub, hzero, Pi.sub_apply, Pi.zero_apply]
    ext j
    rw [PiLp.sub_apply, PiLp.zero_apply, hxv, hf_grad x j, hxuc j, sub_self]
  obtain ⟨c₀, hc₀⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn huv_grad0
  have huv_eq : u - v = c₀ • constMode hb := by
    apply Wkp.ext 2
    apply Lp.ext
    have hc₀' : (Wkp.value 2 (u - v) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set _)] fun _ ↦ c₀ := by
      rwa [← Wkp.value_lowerOrder_one]
    have hconst_ae :
        (Wkp.value 2 (constMode hb) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)] fun _ ↦ (1 : ℝ) :=
      value_ofContDiff_ae hb
        (contDiff_const : ContDiff ℝ 2 fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
    filter_upwards [hc₀',
      (Wkp.value_smul 2 c₀ (constMode hb)).symm ▸ Lp.coeFn_smul c₀ (Wkp.value 2 (constMode hb)),
      hconst_ae] with x hx1 hx2 hx3
    rw [hx1, hx2, Pi.smul_apply, smul_eq_mul, hx3, mul_one]
  have hu_eq : u = c₀ • constMode hb + v := eq_add_of_sub_eq huv_eq
  rw [hu_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (constMode_mem_affineSubspace hb)) hv_mem

/-- **Operator kernel characterization of the Neumann biharmonic form**: on a bounded connected
open set `Ω ⊂ ℝ^d`, `biharmonicBilin Ω u v = 0` for all `v ∈ H²(Ω)` if and only if `u` lies in
the affine subspace `span {1, x_0, ..., x_{d-1}}`. -/
theorem forall_biharmonicBilin_eq_zero_iff_mem_affineSubspace {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (u : Wkp volume Ω 2 2) :
    (∀ v : Wkp volume Ω 2 2, biharmonicBilin Ω u v = 0) ↔ u ∈ affineSubspace hb := by
  refine ⟨fun h ↦ (biharmonicForm_eq_zero_iff_mem_affineSubspace hb hconn u).mp ?_, fun hu v ↦ ?_⟩
  · rw [biharmonicForm_def]
    exact h u
  · have hform : biharmonicForm Ω u = 0 := biharmonicForm_eq_zero_of_mem_affineSubspace hb hu
    rw [biharmonicBilin_apply]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    rw [partialDeriv2_eq_zero_of_biharmonicForm_eq_zero hform i j, inner_zero_left]

/-- On a nonempty bounded open set `Ω ⊂ ℝ^d`, the first `d + 1` Neumann biharmonic eigenvalues
(`0`-indexed `k ≤ d`) vanish. -/
theorem neumannBiharmonicEigenvalue_eq_zero_of_le {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) {k : ℕ} (hk : k ≤ d) :
    neumannBiharmonicEigenvalue Ω k = 0 := by
  refine le_antisymm ?_ (neumannBiharmonicEigenvalue_nonneg Ω k)
  have hfin_aff : Module.Finite ℝ (affineSubspace hb) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hdim_aff : Module.finrank ℝ (affineSubspace hb) = d + 1 :=
    finrank_affineSubspace hne hb
  obtain ⟨W, hW_sub, hW_fin, hW_dim⟩ :=
    @LinearMap.BilinForm.exists_submodule_le_finrank_eq _ _ _ (affineSubspace hb) hfin_aff (k + 1)
      (by omega)
  have : Module.Finite ℝ W := hW_fin
  refine neumannBiharmonicEigenvalue_le_of_finrank hW_dim fun u hu ↦ ?_
  rw [biharmonicForm_eq_zero_of_mem_affineSubspace hb (hW_sub hu), zero_mul]

/-- On a nonempty bounded connected Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 1`), the `(d + 2)`-th
Neumann biharmonic eigenvalue (`0`-indexed `k = d + 1`) is strictly positive. -/
theorem neumannBiharmonicEigenvalue_succ_pos {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    0 < neumannBiharmonicEigenvalue Ω (d + 1) := by
  refine lt_of_le_of_ne (neumannBiharmonicEigenvalue_nonneg Ω (d + 1)) fun hzero ↦ ?_
  obtain ⟨basis, μ, eigvec, hnn, hmono, _, hval, heig, hμ⟩ :=
    exists_neumannBiharmonic_hilbertBasis hd hne hb hLip
  have hμ_last : μ (d + 1) = 0 := by rw [hμ (d + 1), ← hzero]
  have hmem_aff : ∀ i : Fin (d + 2), eigvec i.1 ∈ affineSubspace hb := fun i ↦ by
    have hμi0 : μ i.1 = 0 :=
      le_antisymm ((hmono (Nat.le_of_lt_succ i.2)).trans hμ_last.le) (hnn i.1)
    have hform0 : biharmonicForm Ω (eigvec i.1) = 0 := by
      rw [biharmonicForm_def, heig i.1 (eigvec i.1), hμi0, zero_mul]
    exact (biharmonicForm_eq_zero_iff_mem_affineSubspace hb hconn (eigvec i.1)).mp hform0
  have hortho (i j : Fin (d + 2)) :
      biharmonicL2Bilin Ω (eigvec i.1) (eigvec j.1) = if i = j then 1 else 0 := by
    rw [biharmonicL2Bilin_apply, hval i.1, hval j.1, orthonormal_inner_eq_ite basis.orthonormal]
    simp [Fin.ext_iff]
  have hli : LinearIndependent ℝ (fun i : Fin (d + 2) ↦ (⟨eigvec i.1, hmem_aff i⟩ :
      affineSubspace hb)) := by
    have hli_amb : LinearIndependent ℝ (fun i : Fin (d + 2) ↦ eigvec i.1) :=
      LinearMap.BilinForm.linearIndependent_of_b_orthonormal (biharmonicL2Bilin Ω) hortho
    exact LinearIndependent.of_comp (affineSubspace hb).subtype hli_amb
  have hfin_aff : Module.Finite ℝ (affineSubspace hb) :=
    Module.Finite.span_of_finite ℝ (Set.finite_range _)
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_affineSubspace hne hb] at hle
  omega

end NeumannKernel

end Papers.arxiv_2305_18075

end
