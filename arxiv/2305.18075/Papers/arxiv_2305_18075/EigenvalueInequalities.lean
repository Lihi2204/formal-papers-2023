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

public import PaperLib.Analysis.PDE.Biharmonic
public import Papers.arxiv_2305_18075.BiharmonicSpectrum
public import Papers.arxiv_2305_18075.H2Space
public import Papers.arxiv_2305_18075.SymmetricTrialModes
public import Papers.arxiv_2305_18075.TrialModes
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Zero

import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Basic
import TauCeti.Analysis.Sobolev.Wkp.Classical

/-!
# Main Eigenvalue Inequalities, Strong Formulations, and Domain Witnesses

This module completes the formalization of Vladimir Lotoreichik, *Improved inequalities between
Dirichlet and Neumann eigenvalues of the biharmonic operator* (`arXiv:2305.18075v1`, Proc. Amer.
Math. Soc. 2024), establishing:

* **Strong and distributional eigenpair formulations (Remark 2.1, Equations (2.1)–(2.2))**: weak
  Dirichlet eigenfunctions `u ∈ H²₀(Ω)` are characterized by the distributional equation
  `Δ² u = λ u` against compactly supported smooth test functions, and any `C⁴` weak Dirichlet or
  Neumann eigenfunction satisfies `PaperLib.Analysis.PDE.biharmonic f x = λ * f x` pointwise
  throughout `Ω`.
* **Low-eigenvalue strict inequality (Remark 2.2)**: `μ_{d+1} = 0 < λ₁` (`0`-indexed
  `neumannBiharmonic_dim_lt_dirichlet_zero`).
* **Theorem 1.1 (Section 3)**:
  `neumannBiharmonicEigenvalue Ω (k + d) ≤ dirichletBiharmonicEigenvalue Ω k` for all `k : ℕ`
  on any nonempty bounded open `Ω ⊂ ℝ^d` with `d ≥ 2` (hence in particular for all `d ≥ 3`),
  together with the discrete orthonormal eigenbasis formulation
  `exists_biharmonic_eigenbases_add_dim_le` on bounded Lipschitz domains (`d ≥ 3`).
* **Theorem 1.2 (Section 4)**:
  `neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k` for all `k : ℕ`
  on any nonempty bounded open `Ω ⊂ ℝ^d` (`d ≥ 2`) symmetric with respect to the coordinate
  hyperplanes `{x_l = 0}` for `l ∈ {2, ..., d}` (`IsReflectionSymmetric`),
  alongside the discrete orthonormal eigenbasis theorem
  `exists_eigenbases_add_dim_succ_le_of_symmetric`.
* **Intended-domain joint non-vacuity witnesses**: explicit verification of all geometric and
  analytic hypotheses simultaneously on centered open Euclidean balls `Metric.ball 0 r` and
  non-centered reflection-symmetric open rectangular boxes `symmetricOpenBox`.

## Main declarations

* `Papers.arxiv_2305_18075.IsDirichletBiharmonicEigenpair`,
  `Papers.arxiv_2305_18075.IsNeumannBiharmonicEigenpair`,
  `Papers.arxiv_2305_18075.isDirichletBiharmonicEigenpair_iff_distributional`,
  `Papers.arxiv_2305_18075.biharmonic_eq_mul_on_of_contDiff_eigenpair`.
* `Papers.arxiv_2305_18075.neumannBiharmonic_dim_lt_dirichlet_zero`.
* `Papers.arxiv_2305_18075.neumannBiharmonic_add_dim_le_dirichlet`,
  `Papers.arxiv_2305_18075.exists_biharmonic_eigenbases_add_dim_le`.
* `Papers.arxiv_2305_18075.neumannBiharmonic_add_dim_succ_le_of_symmetric`,
  `Papers.arxiv_2305_18075.exists_eigenbases_add_dim_succ_le_of_symmetric`.
* `Papers.arxiv_2305_18075.ball_isLipschitzDomain`,
  `Papers.arxiv_2305_18075.ball_biharmonic_eigenvalue_inequalities`,
  `Papers.arxiv_2305_18075.symmetricOpenBox`,
  `Papers.arxiv_2305_18075.symmetricOpenBox_biharmonic_eigenvalue_inequalities`,
  `Papers.arxiv_2305_18075.witness_asymmetricFirstCoord_box_planar`.

## Source correspondence

* `arXiv:2305.18075v1` (`ineq_biLap_final.tex`):
  * Remark 2.1, Equations (2.1)–(2.2):
    `IsDirichletBiharmonicEigenpair`, `IsNeumannBiharmonicEigenpair`,
    `isDirichletBiharmonicEigenpair_iff_distributional`,
    `biharmonic_eq_mul_on_of_contDiff_eigenpair`.
  * Remark 2.2: `neumannBiharmonic_dim_lt_dirichlet_zero`.
  * Theorem 1.1, Section 3:
    `neumannBiharmonic_add_dim_le_dirichlet`,
    `exists_biharmonic_eigenbases_add_dim_le`.
  * Theorem 1.2, Section 4:
    `neumannBiharmonic_add_dim_succ_le_of_symmetric`,
    `exists_eigenbases_add_dim_succ_le_of_symmetric`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_18075

open TauCeti TauCeti.PDE.Biharmonic
open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions RealInnerProductSpace Topology

/-! ### Strong and Distributional Spectral Formulations (Remark 2.1) -/

section StrongFormulation

variable {d : ℕ}

/-- Weak Dirichlet biharmonic eigenpair predicate (`u ≠ 0` in `H²₀(Ω)` and
`biharmonicBilin Ω u v = lam * ⟪u, v⟫_{L²}` for all `v ∈ H²₀(Ω)`). -/
def IsDirichletBiharmonicEigenpair (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (u : Wkp0 volume Ω 2 2) : Prop :=
  u ≠ 0 ∧ ∀ v : Wkp0 volume Ω 2 2,
    biharmonicBilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
      lam * biharmonicL2Bilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)

theorem isDirichletBiharmonicEigenpair_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (u : Wkp0 volume Ω 2 2) :
    IsDirichletBiharmonicEigenpair Ω lam u =
      (u ≠ 0 ∧ ∀ v : Wkp0 volume Ω 2 2,
        biharmonicBilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
          lam * biharmonicL2Bilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)) :=
  rfl

@[simp, grind =]
theorem isDirichletBiharmonicEigenpair_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (lam : ℝ)
    (u : Wkp0 volume Ω 2 2) :
    IsDirichletBiharmonicEigenpair Ω lam u ↔
      u ≠ 0 ∧ ∀ v : Wkp0 volume Ω 2 2,
        biharmonicBilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
          lam * biharmonicL2Bilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) :=
  Iff.rfl

/-- Weak Neumann biharmonic eigenpair predicate (`u ≠ 0` in `H²(Ω)` and
`biharmonicBilin Ω u v = μ * ⟪u, v⟫_{L²}` for all `v ∈ H²(Ω)`). -/
def IsNeumannBiharmonicEigenpair (Ω : Opens (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (u : Wkp volume Ω 2 2) : Prop :=
  u ≠ 0 ∧ ∀ v : Wkp volume Ω 2 2, biharmonicBilin Ω u v = μ * biharmonicL2Bilin Ω u v

theorem isNeumannBiharmonicEigenpair_def (Ω : Opens (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (u : Wkp volume Ω 2 2) :
    IsNeumannBiharmonicEigenpair Ω μ u =
      (u ≠ 0 ∧ ∀ v : Wkp volume Ω 2 2, biharmonicBilin Ω u v = μ * biharmonicL2Bilin Ω u v) :=
  rfl

@[simp, grind =]
theorem isNeumannBiharmonicEigenpair_iff (Ω : Opens (EuclideanSpace ℝ (Fin d))) (μ : ℝ)
    (u : Wkp volume Ω 2 2) :
    IsNeumannBiharmonicEigenpair Ω μ u ↔
      u ≠ 0 ∧ ∀ v : Wkp volume Ω 2 2, biharmonicBilin Ω u v = μ * biharmonicL2Bilin Ω u v :=
  Iff.rfl

private theorem ofTestFunctionₗ_eq_ofContDiff {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (φ : 𝓓(Ω, ℝ)) :
    Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ =
      ofContDiff hb (φ.contDiff.of_le (by simp)) := by
  refine eq_ofContDiff_of_value_ae hb (φ.contDiff.of_le (by simp)) ?_
  rw [Wkp.value_ofTestFunctionₗ]
  exact testFunctionLp_apply_ae (mu := volume) 2 φ

/-- Pairing `u ∈ H²₀(Ω)` against a smooth compactly supported test function `φ : 𝓓(Ω, ℝ)`
under the biharmonic bilinear form equals `∫_Ω u * Δ² φ`. -/
theorem biharmonicBilin_of_mem_wkp0Submodule_testFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {u : Wkp volume Ω 2 2} (hu : u ∈ wkp0Submodule volume Ω 2 2) (φ : 𝓓(Ω, ℝ)) :
    biharmonicBilin Ω u (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value 2 u x * PaperLib.Analysis.PDE.biharmonic (φ : EuclideanSpace ℝ (Fin d) → ℝ) x :=
  by
  have hφ4 : ContDiff ℝ 4 (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    φ.contDiff.of_le (by simp : (4 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  have htest : Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ =
      ofContDiff hb (hφ4.of_le (by norm_num)) :=
    ofTestFunctionₗ_eq_ofContDiff hb φ
  rw [htest]
  exact biharmonicBilin_of_mem_wkp0Submodule_ofContDiff hb hu hφ4

private theorem biharmonicL2Bilin_of_testFunction {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (u : Wkp volume Ω 2 2) (φ : 𝓓(Ω, ℝ)) :
    biharmonicL2Bilin Ω u (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value 2 u x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [biharmonicL2Bilin_apply, Wkp.value_ofTestFunctionₗ, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 φ] with x hx
  rw [hx, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real, mul_comm]

/-- Equivalence between the weak Dirichlet eigenvalue equation on `H²₀(Ω)` and the distributional
equation `Δ² u = λ u` tested against `𝓓(Ω, ℝ)`. -/
theorem forall_mem_wkp0Submodule_biharmonicBilin_eq_iff_forall_testFunction
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam : ℝ) (u : Wkp0 volume Ω 2 2) :
    (∀ v : Wkp0 volume Ω 2 2,
      biharmonicBilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
        lam * biharmonicL2Bilin Ω (u : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)) ↔
    ∀ φ : 𝓓(Ω, ℝ),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        Wkp.value 2 (u : Wkp volume Ω 2 2) x *
          PaperLib.Analysis.PDE.biharmonic (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
        lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Wkp.value 2 (u : Wkp volume Ω 2 2) x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  refine ⟨fun h φ ↦ ?_, fun h v ↦ ?_⟩
  · let vφ : Wkp0 volume Ω 2 2 :=
      ⟨Wkp.ofTestFunctionₗ 2 φ, Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φ⟩
    have hv := h vφ
    rw [biharmonicBilin_of_mem_wkp0Submodule_testFunction hb u.2 φ,
      biharmonicL2Bilin_of_testFunction] at hv
    exact hv
  · let Ψ : Wkp volume Ω 2 2 →L[ℝ] ℝ :=
      (∑ i : Fin d, ∑ j : Fin d,
        (innerSL ℝ (partialDeriv2 Ω i j (u : Wkp volume Ω 2 2))).comp (partialDeriv2L Ω i j)) -
      lam • ((innerSL ℝ (Wkp.value 2 (u : Wkp volume Ω 2 2))).comp
        (Wkp.valueL (mu := volume) (Omega := Ω) (p := 2) 2))
    have hΨ_eval : ∀ w : Wkp volume Ω 2 2,
        Ψ w = biharmonicBilin Ω (u : Wkp volume Ω 2 2) w -
          lam * biharmonicL2Bilin Ω (u : Wkp volume Ω 2 2) w := fun w ↦ by
      simp only [Ψ, sub_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, smul_eq_mul]
      rw [biharmonicBilin_apply, biharmonicL2Bilin_apply, Wkp.valueL_apply]
      congr 1
    have hmem : (v : Wkp volume Ω 2 2) ∈ Ψ.ker := by
      refine wkp0Submodule_subset_of_isClosed 2 Ψ.isClosed_ker (fun φ ↦ ?_) v.2
      change Ψ (Wkp.ofTestFunctionₗ 2 φ) = 0
      rw [hΨ_eval, biharmonicBilin_of_mem_wkp0Submodule_testFunction hb u.2 φ,
        biharmonicL2Bilin_of_testFunction, sub_eq_zero]
      exact h φ
    exact sub_eq_zero.mp ((hΨ_eval (v : Wkp volume Ω 2 2)).symm.trans hmem)

/-- Distributional characterization of `IsDirichletBiharmonicEigenpair`. -/
theorem isDirichletBiharmonicEigenpair_iff_distributional
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (lam : ℝ) (u : Wkp0 volume Ω 2 2) :
    IsDirichletBiharmonicEigenpair Ω lam u ↔
      u ≠ 0 ∧ ∀ φ : 𝓓(Ω, ℝ),
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
          Wkp.value 2 (u : Wkp volume Ω 2 2) x *
            PaperLib.Analysis.PDE.biharmonic (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
          lam * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
            Wkp.value 2 (u : Wkp volume Ω 2 2) x * (φ : EuclideanSpace ℝ (Fin d) → ℝ) x := by
  rw [isDirichletBiharmonicEigenpair_def,
    forall_mem_wkp0Submodule_biharmonicBilin_eq_iff_forall_testFunction hb lam u]

private lemma continuous_biharmonic_of_contDiff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 4 f) : Continuous (PaperLib.Analysis.PDE.biharmonic f) := by
  have hsum : PaperLib.Analysis.PDE.biharmonic f = fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, PaperLib.Analysis.PDE.partialDeriv i
        (PaperLib.Analysis.PDE.partialDeriv i
          (PaperLib.Analysis.PDE.partialDeriv j (PaperLib.Analysis.PDE.partialDeriv j f))) x := by
    funext x
    rw [PaperLib.Analysis.PDE.biharmonic_eq_sum_fourthGrad hf.contDiffAt]
    simp_rw [PaperLib.Analysis.PDE.fourthGrad_apply]
  rw [hsum]
  refine continuous_finsetSum Finset.univ fun i _ ↦ ?_
  refine continuous_finsetSum Finset.univ fun j _ ↦ ?_
  exact (contDiff_partialDeriv (m := 0)
    (contDiff_partialDeriv (m := 1)
      (contDiff_partialDeriv (m := 2)
        (contDiff_partialDeriv (m := 3) hf (by norm_num) j)
        (by norm_num) j)
      (by norm_num) i)
    (by norm_num) i).continuous

/-- **Strong PDE identity for smooth eigenfunctions**: if `f : ℝ^d → ℝ` is `C⁴` and satisfies the
weak biharmonic eigenvalue identity against all test functions `𝓓(Ω, ℝ)`, then
`Δ² f x = μ * f x` for every `x ∈ Ω`. -/
theorem biharmonic_eq_mul_on_of_contDiff_eigenpair
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 4 f) (μ : ℝ)
    (heig : ∀ φ : 𝓓(Ω, ℝ),
      biharmonicBilin Ω (ofContDiff hb (hf.of_le (by norm_num)))
          (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ) =
        μ * biharmonicL2Bilin Ω (ofContDiff hb (hf.of_le (by norm_num)))
          (Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ)) :
    ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))),
      PaperLib.Analysis.PDE.biharmonic f x = μ * f x := by
  let f₂ := ofContDiff hb (hf.of_le (by norm_num))
  have hbih_cont : Continuous (PaperLib.Analysis.PDE.biharmonic f) :=
    continuous_biharmonic_of_contDiff hf
  have hae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      PaperLib.Analysis.PDE.biharmonic f x - μ * f x = 0 := by
    rw [ae_restrict_iff' Ω.isOpen.measurableSet]
    have hloc : LocallyIntegrableOn
        (fun x ↦ PaperLib.Analysis.PDE.biharmonic f x - μ * f x) Ω volume :=
      (hbih_cont.sub (continuous_const.mul hf.continuous)).locallyIntegrable.locallyIntegrableOn _
    refine Ω.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ ?_
    let φ : 𝓓(Ω, ℝ) := ⟨g, hg, hgc, hgs⟩
    let uφ : Wkp volume Ω 2 2 := Wkp.ofTestFunctionₗ 2 φ
    have hweak := heig φ
    change biharmonicBilin Ω f₂ uφ = μ * biharmonicL2Bilin Ω f₂ uφ at hweak
    rw [biharmonicBilin_comm Ω f₂,
      biharmonicBilin_of_mem_wkp0Submodule_ofContDiff hb (Wkp.ofTestFunctionₗ_mem_wkp0Submodule 2 φ)
        hf] at hweak
    have hvφ : (Wkp.value 2 uφ : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))]
        (φ : EuclideanSpace ℝ (Fin d) → ℝ) := by
      rw [show uφ = Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ from rfl,
        Wkp.value_ofTestFunctionₗ]
      exact testFunctionLp_apply_ae (mu := volume) 2 φ
    have hLHS : ∫ x in (Ω : Set _),
          Wkp.value 2 uφ x * PaperLib.Analysis.PDE.biharmonic f x =
        ∫ x in (Ω : Set _), g x * PaperLib.Analysis.PDE.biharmonic f x := by
      refine integral_congr_ae ?_
      filter_upwards [hvφ] with x hx
      rw [hx]
      rfl
    have hRHS : μ * biharmonicL2Bilin Ω f₂ uφ =
        ∫ x in (Ω : Set _), g x * (μ * f x) := by
      rw [show uφ = Wkp.ofTestFunctionₗ (mu := volume) (Omega := Ω) (p := 2) 2 φ from rfl,
        biharmonicL2Bilin_of_testFunction, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [value_ofContDiff_ae hb (hf.of_le (by norm_num))] with x hx
      change μ * (Wkp.value 2 f₂ x * g x) = g x * (μ * f x)
      rw [hx]
      ring
    rw [hLHS, hRHS] at hweak
    have hint1 : IntegrableOn (fun x ↦ g x * PaperLib.Analysis.PDE.biharmonic f x) Ω volume :=
      ((hg.continuous.mul hbih_cont).integrable_of_hasCompactSupport
        hgc.mul_right).integrableOn
    have hint2 : IntegrableOn (fun x ↦ g x * (μ * f x)) Ω volume :=
      ((hg.continuous.mul (continuous_const.mul hf.continuous)).integrable_of_hasCompactSupport
        hgc.mul_right).integrableOn
    have hset : ∫ x in (Ω : Set _), g x * (PaperLib.Analysis.PDE.biharmonic f x - μ * f x) = 0 := by
      simp_rw [mul_sub]
      rw [integral_sub hint1 hint2, hweak, sub_self]
    have hind : ∫ x, g x • (PaperLib.Analysis.PDE.biharmonic f x - μ * f x) =
        ∫ x in (Ω : Set _), g x * (PaperLib.Analysis.PDE.biharmonic f x - μ * f x) := by
      simp_rw [smul_eq_mul]
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
      intro x hx
      have hx' : x ∉ tsupport g := fun hmem ↦ hx (hgs hmem)
      simp [image_eq_zero_of_notMem_tsupport hx']
    exact hind.trans hset
  have hon := Measure.eqOn_open_of_ae_eq hae Ω.isOpen
    (hbih_cont.sub (continuous_const.mul hf.continuous)).continuousOn continuousOn_const
  intro x hx
  exact sub_eq_zero.mp (hon hx)

end StrongFormulation

/-! ### Main Theorems: Strict Low-Eigenvalue Bound, General Comparison, and Symmetric Comparison -/

section MainInequalities

/-- On any nonempty bounded open set `Ω ⊂ ℝ^d` (`1 ≤ d`), the `(d + 1)`-th Neumann biharmonic
eigenvalue (`0`-indexed `d`) is strictly smaller than the first Dirichlet biharmonic eigenvalue
(`0`-indexed `0`), since `μ_d = 0 < λ_0`. -/
theorem neumannBiharmonic_dim_lt_dirichlet_zero {d : ℕ} (hd : 1 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    neumannBiharmonicEigenvalue Ω d < dirichletBiharmonicEigenvalue Ω 0 := by
  rw [neumannBiharmonicEigenvalue_eq_zero_of_le hne hb le_rfl]
  exact dirichletBiharmonicEigenvalue_pos hd hne hb 0

/-- **General Dirichlet–Neumann eigenvalue inequality**: for `2 ≤ d` and any nonempty bounded open
set `Ω ⊂ ℝ^d`, `neumannBiharmonicEigenvalue Ω (k + d) ≤ dirichletBiharmonicEigenvalue Ω k` for
all `k : ℕ` (corresponding to `μ_{k+d} ≤ λ_k` in `1`-indexed notation, covering both `d ≥ 3` and
`d = 2`). -/
theorem neumannBiharmonic_add_dim_le_dirichlet {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    neumannBiharmonicEigenvalue Ω (k + d) ≤ dirichletBiharmonicEigenvalue Ω k := by
  obtain ⟨L, hL_le, hL_fin, hL_dim, hL_bound⟩ :=
    exists_dirichletBiharmonic_subspace_le (by omega) hne hb k
  have hlam : 0 < dirichletBiharmonicEigenvalue Ω k :=
    dirichletBiharmonicEigenvalue_pos (by omega) hne hb k
  obtain ⟨M, hM_fin, hM_dim, hM_bound⟩ :=
    exists_trialSubspace_add_dim hd hb hne hlam L hL_fin hL_le hL_bound
  have : Module.Finite ℝ M := hM_fin
  exact neumannBiharmonicEigenvalue_le_of_finrank (by rw [hM_dim, hL_dim]; omega) hM_bound

/-- **Discrete-eigenbasis Dirichlet–Neumann inequality (`d ≥ 3`)**: on any nonempty bounded
Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 3`), there exist `L²(Ω)`-orthonormal Dirichlet and Neumann
biharmonic eigenbases with eigenvalue sequences `lam, μ : ℕ → ℝ` satisfying `μ (k + d) ≤ lam k`
for every `k : ℕ`. -/
theorem exists_biharmonic_eigenbases_add_dim_le {d : ℕ} (hd : 3 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1)))) :
    ∃ (dbasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (lam : ℕ → ℝ) (deigvec : ℕ → Wkp0 volume Ω 2 2)
      (nbasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (μ : ℕ → ℝ) (neigvec : ℕ → Wkp volume Ω 2 2),
      (∀ k, 0 < lam k) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ k, Wkp.value 2 (deigvec k : Wkp volume Ω 2 2) = dbasis k) ∧
      (∀ k (v : Wkp0 volume Ω 2 2),
        biharmonicBilin Ω (deigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
          lam k * biharmonicL2Bilin Ω (deigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)) ∧
      (∀ k, 0 ≤ μ k) ∧ Monotone μ ∧ Tendsto μ atTop atTop ∧
      (∀ k, Wkp.value 2 (neigvec k) = nbasis k) ∧
      (∀ k (v : Wkp volume Ω 2 2),
        biharmonicBilin Ω (neigvec k) v = μ k * biharmonicL2Bilin Ω (neigvec k) v) ∧
      ∀ k : ℕ, μ (k + d) ≤ lam k := by
  obtain ⟨dbasis, lam, deigvec, hlam_pos, hlam_mono, hlam_tend, hd_val, hd_eig, hd_cf⟩ :=
    exists_dirichletBiharmonic_hilbertBasis (by omega) hne hb
  obtain ⟨nbasis, μ, neigvec, hμ_nn, hμ_mono, hμ_tend, hn_val, hn_eig, hn_cf⟩ :=
    exists_neumannBiharmonic_hilbertBasis (by omega) hne hb hLip
  refine ⟨dbasis, lam, deigvec, nbasis, μ, neigvec, hlam_pos, hlam_mono, hlam_tend, hd_val, hd_eig,
    hμ_nn, hμ_mono, hμ_tend, hn_val, hn_eig, fun k ↦ ?_⟩
  rw [hn_cf (k + d), hd_cf k]
  exact neumannBiharmonic_add_dim_le_dirichlet (by omega) hne hb k

/-- **Reflection-symmetric Dirichlet–Neumann inequality**: let `d ≥ 2` and let `Ω ⊂ ℝ^d` be a
nonempty bounded open set symmetric with respect to every coordinate hyperplane `{x : x_l = 0}` for
`l ∈ {2, ..., d}` (`IsReflectionSymmetric`). Then
`neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k` for all `k : ℕ`
(corresponding to `μ_{k+d+1} ≤ λ_k` in `1`-indexed notation). -/
theorem neumannBiharmonic_add_dim_succ_le_of_symmetric
    {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k := by
  obtain ⟨L, hL_le, hL_fin, hL_dim, hL_bound⟩ :=
    exists_dirichletBiharmonic_subspace_le (by omega) hne hb k
  have hlam : 0 < dirichletBiharmonicEigenvalue Ω k :=
    dirichletBiharmonicEigenvalue_pos (by omega) hne hb k
  obtain ⟨K, hK_fin, hK_dim, hK_bound⟩ :=
    exists_trialSubspace_add_dim_succ_of_isReflectionSymmetric hd hb hne hsym hlam L hL_fin
      hL_le hL_bound
  have : Module.Finite ℝ K := hK_fin
  refine neumannBiharmonicEigenvalue_le_of_finrank ?_ hK_bound
  rw [hK_dim, hL_dim]
  omega

/-- **Discrete-eigenbasis inequality for reflection-symmetric domains**: on any nonempty bounded
Lipschitz domain `Ω ⊂ ℝ^d` (`d ≥ 2`) with `IsReflectionSymmetric (Ω : Set _)`, there exist
`L²(Ω)`-orthonormal Dirichlet and Neumann biharmonic eigenbases with eigenvalue sequences
`lam, μ : ℕ → ℝ` satisfying `μ (k + d + 1) ≤ lam k` for every `k : ℕ`. -/
theorem exists_eigenbases_add_dim_succ_le_of_symmetric
    {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))))
    (hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (dbasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (lam : ℕ → ℝ) (deigvec : ℕ → Wkp0 volume Ω 2 2)
      (nbasis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
      (μ : ℕ → ℝ) (neigvec : ℕ → Wkp volume Ω 2 2),
      (∀ k, 0 < lam k) ∧ Monotone lam ∧ Tendsto lam atTop atTop ∧
      (∀ k, Wkp.value 2 (deigvec k : Wkp volume Ω 2 2) = dbasis k) ∧
      (∀ k (v : Wkp0 volume Ω 2 2),
        biharmonicBilin Ω (deigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2) =
          lam k * biharmonicL2Bilin Ω (deigvec k : Wkp volume Ω 2 2) (v : Wkp volume Ω 2 2)) ∧
      (∀ k, 0 ≤ μ k) ∧ Monotone μ ∧ Tendsto μ atTop atTop ∧
      (∀ k, Wkp.value 2 (neigvec k) = nbasis k) ∧
      (∀ k (v : Wkp volume Ω 2 2),
        biharmonicBilin Ω (neigvec k) v = μ k * biharmonicL2Bilin Ω (neigvec k) v) ∧
      ∀ k : ℕ, μ (k + d + 1) ≤ lam k := by
  obtain ⟨dbasis, lam, deigvec, hlam_pos, hlam_mono, hlam_tend, hd_val, hd_eig, hd_cf⟩ :=
    exists_dirichletBiharmonic_hilbertBasis (by omega) hne hb
  obtain ⟨nbasis, μ, neigvec, hμ_nn, hμ_mono, hμ_tend, hn_val, hn_eig, hn_cf⟩ :=
    exists_neumannBiharmonic_hilbertBasis (by omega) hne hb hLip
  refine ⟨dbasis, lam, deigvec, nbasis, μ, neigvec, hlam_pos, hlam_mono, hlam_tend, hd_val, hd_eig,
    hμ_nn, hμ_mono, hμ_tend, hn_val, hn_eig, fun k ↦ ?_⟩
  rw [hn_cf (k + d + 1), hd_cf k]
  exact neumannBiharmonic_add_dim_succ_le_of_symmetric hd hne hb hsym k

end MainInequalities

/-! ### Intended-Domain Joint Non-Vacuity Witnesses (Balls and Symmetric Boxes) -/

section ConcreteWitnesses

/-- Every open Euclidean ball `Metric.ball c r` (`0 < r`, `1 ≤ d`) in `EuclideanSpace ℝ (Fin d)` is
a Lipschitz domain modelled on `EuclideanSpace ℝ (Fin (d - 1))`. -/
theorem ball_isLipschitzDomain {d : ℕ} (hd : 1 ≤ d)
    (c : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    (Metric.ball c r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
    (euclideanSplitEquiv hd).toAffineIsometryEquiv
  have hball : (Metric.ball (e c) r).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) :=
    (TauCeti.isLipschitzDomainWith_ball (e c) hr zero_lt_one).isLipschitzDomain
  have himg : e '' Metric.ball c r = Metric.ball (e c) r := by
    ext z
    simp only [mem_image, mem_ball]
    refine ⟨?_, fun hz ↦ ⟨e.symm z, ?_, e.apply_symm_apply z⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [e.dist_map]
    · rw [← e.dist_map, e.apply_symm_apply]
      exact hz
  exact (Set.isLipschitzDomain_image_iff e).mp (himg.symm ▸ hball)

/-- **Concrete radial intended-domain witness**: for `d ≥ 2` and `r > 0`, the open centered ball
`Ω = B(0, r) ⊂ ℝ^d` is nonempty, bounded, connected, Lipschitz, and reflection-symmetric, and
satisfies both the `(k + d)` and `(k + d + 1)` Dirichlet–Neumann eigenvalue inequalities. -/
theorem ball_biharmonic_eigenvalue_inequalities {d : ℕ} (hd : 2 ≤ d) {r : ℝ} (hr : 0 < r) :
    let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) ∧
    IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    (∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + d) ≤ dirichletBiharmonicEigenvalue Ω k) ∧
    (∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + d + 1) ≤ dirichletBiharmonicEigenvalue Ω k) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin d)) := ⟨Metric.ball 0 r, Metric.isOpen_ball⟩
  have hne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty := ⟨0, Metric.mem_ball_self hr⟩
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) := Metric.isBounded_ball
  have hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (convex_ball (0 : EuclideanSpace ℝ (Fin d)) r).isPreconnected
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))) :=
    ball_isLipschitzDomain (by omega) 0 hr
  have hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    isReflectionSymmetric_ball_zero r
  exact ⟨hne, hb, hconn, hLip, hsym,
    neumannBiharmonic_add_dim_le_dirichlet hd hne hb,
    neumannBiharmonic_add_dim_succ_le_of_symmetric hd hne hb hsym⟩

/-- Openness of the coordinate-box carrier of `symmetricOpenBox`. -/
theorem isOpen_symmetricOpenBoxSet {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (r : Fin d → ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin d) |
      a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
      ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l} := by
  have h0 : IsOpen {x : EuclideanSpace ℝ (Fin d) |
      a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b} :=
    isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) ⟨0, by omega⟩)
  have hrest : IsOpen (⋂ l : {l : Fin d // l.1 ≠ 0},
      {x : EuclideanSpace ℝ (Fin d) | -(r l.1) < x l.1 ∧ x l.1 < r l.1}) :=
    isOpen_iInter_of_finite fun l ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) l.1)
  have heq : {x : EuclideanSpace ℝ (Fin d) |
      a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
      ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l} =
      {x : EuclideanSpace ℝ (Fin d) | a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b} ∩
        ⋂ l : {l : Fin d // l.1 ≠ 0},
          {x : EuclideanSpace ℝ (Fin d) | -(r l.1) < x l.1 ∧ x l.1 < r l.1} := by
    ext x
    simp [mem_iInter, and_assoc]
  rw [heq]
  exact h0.inter hrest

/-- An open rectangular box `(a, b) × ∏_{l ≠ 0} (-r_l, r_l)` in `EuclideanSpace ℝ (Fin d)`
(`2 ≤ d`), symmetric across all hyperplanes `{x_l = 0}` for `l ≠ 0` (without requiring symmetry
in `x_0`). -/
def symmetricOpenBox {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (r : Fin d → ℝ) :
    Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨{x : EuclideanSpace ℝ (Fin d) |
      a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
      ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l},
    isOpen_symmetricOpenBoxSet hd a b r⟩

theorem symmetricOpenBox_def {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (r : Fin d → ℝ) :
    symmetricOpenBox hd a b r =
      ⟨{x : EuclideanSpace ℝ (Fin d) |
          a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
          ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l},
        isOpen_symmetricOpenBoxSet hd a b r⟩ :=
  rfl

@[simp, grind =]
theorem coe_symmetricOpenBox {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (r : Fin d → ℝ) :
    (symmetricOpenBox hd a b r : Set (EuclideanSpace ℝ (Fin d))) =
      {x : EuclideanSpace ℝ (Fin d) |
        a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
        ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l} :=
  rfl

@[simp, grind =]
theorem mem_symmetricOpenBox_iff {d : ℕ} (hd : 2 ≤ d) (a b : ℝ) (r : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ symmetricOpenBox hd a b r ↔
      a < x ⟨0, by omega⟩ ∧ x ⟨0, by omega⟩ < b ∧
      ∀ l : Fin d, l.1 ≠ 0 → -(r l) < x l ∧ x l < r l :=
  Iff.rfl

/-- Every nondegenerate `symmetricOpenBox` (`a < b`, `∀ l, l.1 ≠ 0 → 0 < r l`) is nonempty,
bounded, convex (hence preconnected), a Lipschitz domain, and reflection-symmetric. -/
theorem symmetricOpenBox_properties {d : ℕ} (hd : 2 ≤ d) {a b : ℝ} (hab : a < b)
    {r : Fin d → ℝ} (hr : ∀ l : Fin d, l.1 ≠ 0 → 0 < r l) :
    let Ω := symmetricOpenBox hd a b r
    (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin d))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain (EuclideanSpace ℝ (Fin (d - 1))) ∧
    IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let Ω := symmetricOpenBox hd a b r
  let x₀ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun j : Fin d ↦ if j.1 = 0 then (a + b) / 2 else 0
  have hx₀ : x₀ ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [SetLike.mem_coe, mem_symmetricOpenBox_iff]
    refine ⟨?_, ?_, fun l hl ↦ ?_⟩
    · change a < (a + b) / 2; linarith
    · change (a + b) / 2 < b; linarith
    · change -(r l) < (if l.1 = 0 then (a + b) / 2 else 0) ∧
        (if l.1 = 0 then (a + b) / 2 else 0) < r l
      rw [ite_eq_right hl]
      exact ⟨neg_lt_zero.mpr (hr l hl), hr l hl⟩
  let R₀ : ℝ := max (max |a| |b|) (Finset.univ.sup' Finset.univ_nonempty fun l : Fin d ↦ |r l|) + 1
  have hR₀_pos : 0 < R₀ := by
    have h1 : 0 ≤ max |a| |b| := le_max_of_le_left (abs_nonneg a)
    have h2 : 0 ≤ max (max |a| |b|)
        (Finset.univ.sup' Finset.univ_nonempty fun l : Fin d ↦ |r l|) := le_max_of_le_left h1
    linarith
  have hsub_ball : (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆
      Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (√(d : ℝ) * R₀) := by
    intro x hx
    rw [SetLike.mem_coe, mem_symmetricOpenBox_iff] at hx
    rw [Metric.mem_ball, dist_zero_right]
    have hcoord : ∀ j : Fin d, |x j| < R₀ := fun j ↦ by
      by_cases hj : j.1 = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        have hlt : |x j| ≤ max |a| |b| := by
          rw [hj0, abs_le]
          exact ⟨le_trans (neg_le_neg (le_max_left |a| |b|)) (neg_abs_le a |>.trans hx.1.le),
            le_trans hx.2.1.le ((le_abs_self b).trans (le_max_right |a| |b|))⟩
        linarith [le_max_left (max |a| |b|)
          (Finset.univ.sup' Finset.univ_nonempty fun l : Fin d ↦ |r l|)]
      · have hrl : -(r j) < x j ∧ x j < r j := hx.2.2 j hj
        have hlt : |x j| ≤ |r j| := by
          rw [abs_le]
          exact ⟨le_trans (neg_le_neg (le_abs_self (r j))) hrl.1.le,
            le_trans hrl.2.le (le_abs_self (r j))⟩
        have hsup : |r j| ≤ Finset.univ.sup' Finset.univ_nonempty fun l : Fin d ↦ |r l| :=
          Finset.le_sup' (fun l : Fin d ↦ |r l|) (Finset.mem_univ j)
        linarith [le_max_right (max |a| |b|)
          (Finset.univ.sup' Finset.univ_nonempty fun l : Fin d ↦ |r l|)]
    have hsq : ‖x‖ ^ 2 < (√(d : ℝ) * R₀) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc
        ∑ i : Fin d, (x i) ^ 2 < ∑ _i : Fin d, R₀ ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
          rw [← sq_abs]
          exact sq_lt_sq' (by linarith [abs_nonneg (x i), hcoord i]) (hcoord i)
        _ = (d : ℝ) * R₀ ^ 2 := by simp
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (Real.sqrt_nonneg _) hR₀_pos.le) hsq
  have hb : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.isBounded_ball.subset hsub_ball
  have hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro x hx y hy u v hu hv huv
    rw [SetLike.mem_coe, mem_symmetricOpenBox_iff] at hx hy ⊢
    refine ⟨?_, ?_, fun l hl ↦ ?_⟩
    · change a < u * x ⟨0, by omega⟩ + v * y ⟨0, by omega⟩
      have hmin : a = u * a + v * a := by rw [← add_mul, huv, one_mul]
      rw [hmin]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [zero_add] at huv; subst huv; simpa using hy.1
      · rcases eq_or_lt_of_le hv with rfl | hv_pos
        · rw [add_zero] at huv; subst huv; simpa using hx.1
        · exact add_lt_add (mul_lt_mul_of_pos_left hx.1 hu_pos)
            (mul_lt_mul_of_pos_left hy.1 hv_pos)
    · change u * x ⟨0, by omega⟩ + v * y ⟨0, by omega⟩ < b
      have hmax : b = u * b + v * b := by rw [← add_mul, huv, one_mul]
      rw [hmax]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [zero_add] at huv; subst huv; simpa using hy.2.1
      · rcases eq_or_lt_of_le hv with rfl | hv_pos
        · rw [add_zero] at huv; subst huv; simpa using hx.2.1
        · exact add_lt_add (mul_lt_mul_of_pos_left hx.2.1 hu_pos)
            (mul_lt_mul_of_pos_left hy.2.1 hv_pos)
    · change -(r l) < u * x l + v * y l ∧ u * x l + v * y l < r l
      have hmin : -(r l) = u * -(r l) + v * -(r l) := by rw [← add_mul, huv, one_mul]
      have hmax : r l = u * r l + v * r l := by rw [← add_mul, huv, one_mul]
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · rw [zero_add] at huv; subst huv; simpa using hy.2.2 l hl
      · rcases eq_or_lt_of_le hv with rfl | hv_pos
        · rw [add_zero] at huv; subst huv; simpa using hx.2.2 l hl
        · exact ⟨hmin ▸ add_lt_add (mul_lt_mul_of_pos_left (hx.2.2 l hl).1 hu_pos)
              (mul_lt_mul_of_pos_left (hy.2.2 l hl).1 hv_pos),
            hmax ▸ add_lt_add (mul_lt_mul_of_pos_left (hx.2.2 l hl).2 hu_pos)
              (mul_lt_mul_of_pos_left (hy.2.2 l hl).2 hv_pos)⟩
  have hLip : (Ω : Set (EuclideanSpace ℝ (Fin d))).IsLipschitzDomain
      (EuclideanSpace ℝ (Fin (d - 1))) :=
    hconv.isLipschitzDomain_of_affineIsometryEquiv Ω.isOpen
      (euclideanSplitEquiv (by omega : 1 ≤ d)).toAffineIsometryEquiv
  have hsym : IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro l hl
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_symmetricOpenBox_iff] at hy ⊢
      have h0l : (⟨0, by omega⟩ : Fin d) ≠ l := fun h ↦ hl (congrArg Fin.val h).symm
      refine ⟨?_, ?_, fun m hm ↦ ?_⟩
      · simpa [TauCeti.PDE.coordReflect_apply, h0l] using hy.1
      · simpa [TauCeti.PDE.coordReflect_apply, h0l] using hy.2.1
      · by_cases hml : m = l
        · subst hml
          simpa [TauCeti.PDE.coordReflect_apply] using
            And.intro (neg_lt_neg (hy.2.2 m hm).2) (neg_lt.mp (hy.2.2 m hm).1)
        · simpa [TauCeti.PDE.coordReflect_apply, hml] using hy.2.2 m hm
    · intro hx
      refine ⟨TauCeti.PDE.coordReflect l x, ?_, TauCeti.PDE.coordReflect_coordReflect l x⟩
      rw [SetLike.mem_coe, mem_symmetricOpenBox_iff] at hx ⊢
      have h0l : (⟨0, by omega⟩ : Fin d) ≠ l := fun h ↦ hl (congrArg Fin.val h).symm
      refine ⟨?_, ?_, fun m hm ↦ ?_⟩
      · simpa [TauCeti.PDE.coordReflect_apply, h0l] using hx.1
      · simpa [TauCeti.PDE.coordReflect_apply, h0l] using hx.2.1
      · by_cases hml : m = l
        · subst hml
          simpa [TauCeti.PDE.coordReflect_apply] using
            And.intro (neg_lt_neg (hx.2.2 m hm).2) (neg_lt.mp (hx.2.2 m hm).1)
        · simpa [TauCeti.PDE.coordReflect_apply, hml] using hx.2.2 m hm
  exact ⟨⟨x₀, hx₀⟩, hb, hconv, hconv.isPreconnected, hLip, hsym⟩

/-- **Non-radial asymmetric-in-`x₀` concrete witness**: on the planar open rectangle
`(1, 3) × (-2, 2) ⊂ ℝ²` (which is convex, bounded, connected, Lipschitz, symmetric across
`{x₁ = 0}`, and NOT symmetric across `{x₀ = 0}`), the reflection-symmetric eigenvalue inequality
`μ_{k+3} ≤ λ_k` holds for all `k : ℕ`. -/
theorem witness_asymmetricFirstCoord_box_planar :
    let Ω := symmetricOpenBox (d := 2) le_rfl 1 3 (fun _ ↦ 2)
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin 2))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 1)) ∧
    IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    TauCeti.PDE.coordReflect (0 : Fin 2) '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠
      (Ω : Set (EuclideanSpace ℝ (Fin 2))) ∧
    (∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + 3) ≤ dirichletBiharmonicEigenvalue Ω k) := by
  let Ω := symmetricOpenBox (d := 2) le_rfl 1 3 (fun _ ↦ 2)
  obtain ⟨hne, hb, _, hconn, hLip, hsym⟩ :=
    symmetricOpenBox_properties (d := 2) le_rfl (by norm_num : (1 : ℝ) < 3)
      (fun _ _ ↦ by norm_num : ∀ l : Fin 2, l.1 ≠ 0 → (0 : ℝ) < 2)
  have hnot_sym0 :
      TauCeti.PDE.coordReflect (0 : Fin 2) '' (Ω : Set (EuclideanSpace ℝ (Fin 2))) ≠
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro heq
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun j : Fin 2 ↦ if j = 0 then (2 : ℝ) else 0
    have hp : p ∈ (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [SetLike.mem_coe, mem_symmetricOpenBox_iff]
      refine ⟨by norm_num [p], by norm_num [p], fun l hl ↦ ?_⟩
      have hl1 : l = 1 := Fin.ext (by omega)
      subst hl1
      norm_num [p]
    have hmem : TauCeti.PDE.coordReflect (0 : Fin 2) p ∈
        (Ω : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [← heq]
      exact ⟨p, hp, rfl⟩
    rw [SetLike.mem_coe, mem_symmetricOpenBox_iff] at hmem
    have hlt : (1 : ℝ) < TauCeti.PDE.coordReflect (0 : Fin 2) p ⟨0, by decide⟩ := hmem.1
    simp [p, TauCeti.PDE.coordReflect_apply] at hlt
    linarith
  exact ⟨hne, hb, hconn, hLip, hsym, hnot_sym0, fun k ↦
    neumannBiharmonic_add_dim_succ_le_of_symmetric (d := 2) le_rfl hne hb hsym k⟩

/-- **3D non-radial intended-domain witness**: on `(1, 3) × (-2, 2) × (-2, 2) ⊂ ℝ³`, all
hypotheses of both general and reflection-symmetric eigenvalue inequalities hold simultaneously,
yielding `μ_{k+3} ≤ λ_k` and `μ_{k+4} ≤ λ_k` (`0`-indexed) for all `k : ℕ`. -/
theorem symmetricOpenBox_biharmonic_eigenvalue_inequalities :
    let Ω := symmetricOpenBox (d := 3) (by decide) 1 3 (fun _ ↦ 2)
    (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty ∧
    IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
    IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (Ω : Set (EuclideanSpace ℝ (Fin 3))).IsLipschitzDomain (EuclideanSpace ℝ (Fin 2)) ∧
    IsReflectionSymmetric (Ω : Set (EuclideanSpace ℝ (Fin 3))) ∧
    (∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + 3) ≤ dirichletBiharmonicEigenvalue Ω k) ∧
    (∀ k : ℕ, neumannBiharmonicEigenvalue Ω (k + 4) ≤ dirichletBiharmonicEigenvalue Ω k) := by
  let Ω := symmetricOpenBox (d := 3) (by decide) 1 3 (fun _ ↦ 2)
  obtain ⟨hne, hb, _, hconn, hLip, hsym⟩ :=
    symmetricOpenBox_properties (d := 3) (by decide) (by norm_num : (1 : ℝ) < 3)
      (fun _ _ ↦ by norm_num : ∀ l : Fin 3, l.1 ≠ 0 → (0 : ℝ) < 2)
  exact ⟨hne, hb, hconn, hLip, hsym,
    fun k ↦ neumannBiharmonic_add_dim_le_dirichlet (d := 3) (by decide) hne hb k,
    fun k ↦ neumannBiharmonic_add_dim_succ_le_of_symmetric (d := 3) (by decide) hne hb hsym k⟩

end ConcreteWitnesses

end Papers.arxiv_2305_18075

end
