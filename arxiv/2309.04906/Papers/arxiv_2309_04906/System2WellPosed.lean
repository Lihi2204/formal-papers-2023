module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fredy M. Sobrado Suárez, Lesly D. Barbosa
   Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes, "Stability and
   Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic
   Effects and Intermediate Damping", arXiv:2309.04906 (v1), https://arxiv.org/abs/2309.04906.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04906.PhaseSpace2
public import Papers.arxiv_2309_04906.SemigroupTools

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Well-Posedness of System 02 on $\mathbb{H}_2$

This module formalizes the unbounded generator $\mathbb{B}_2$ of System 02 on the Hilbert phase
space `PhaseSpace2 P` (`arXiv:2309.04906v1`, Section 3.1) on its sharp coupled maximal domain
`opB2Domain P`, proves finite-mode density, energy dissipativity `\eqref{disipative2}`,
`0 ∈ ρ(opB2 P)` via complex Lax–Milgram on the closed mechanical subspace `mechanicalSubspace2 P`
together with weak-to-$H^2$ elliptic regularity, and constructs the unique complex-linear
contraction $C_0$-semigroup `semigroup2 P` along with mild and higher classical regularity under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.04906».MemOpB2Domain`, `opB2Domain`,
  `theta_mem_h1Zero_of_mem_opB2Domain`
* `Papers.«arxiv-2309.04906».opB2LinearMap`, `opB2`, `opB2_eq_termwise_of_mem`
* `Papers.«arxiv-2309.04906».dense_opB2_domain`, `re_inner_opB2_eq`, `dissipative_opB2`
* `Papers.«arxiv-2309.04906».mechanicalSubspace2`, `zero_mem_resolventSet_opB2`
* `Papers.«arxiv-2309.04906».semigroup2`, `semigroup2_isComplexLinear`,
  `semigroup2_complexGenerator`, `system2_mild_and_classical_regularity`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.1, lines 660–766: operator
  $\mathbb{B}_2$ (`\eqref{operadorAgamma2}`), energy dissipation `\eqref{disipative2}`, variational
  problem `\eqref{44Ramos}`–`\eqref{46Ramos}`, $0 \in \rho(\mathbb{B}_2)$, and semigroup
  generation with mild and classical regularity.

## Formalization notes

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 3.1, lines 690–693 (`\eqref{dominioB2}`)
  and lines 751–763: the stated separate domain conditions $\theta \in \mathfrak{D}(A)$ and
  $(\varphi, \psi, y, z) \in (\mathfrak{D}(A) \cap \mathfrak{D}(A^{\beta_1})) \times
  \mathfrak{D}(A) \times (\mathfrak{D}(A) \cap \mathfrak{D}(A^{\beta_2})) \times
  (\mathfrak{D}(A) \cap \mathfrak{D}(A^{\beta_3}))$ form a proper dense core of the true
  closed maximal generator domain when $\beta_i > 1/2$ or $\delta \ne 0$, since solving
  $-\mathbb{B}_2 U = F$ for $F \in \mathbb{H}_2$ yields only coupled regularity
  $\kappa_1 \varphi + \gamma_1 A^{\beta_1 - 1} u, b_1 \psi - \delta \theta, \dots \in
  \mathfrak{D}(A)$. `opB2Domain` formalizes the exact coupled maximal domain and
  `opB2_eq_termwise_of_mem` recovers `\eqref{operadorAgamma2}` on the uncoupled core.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap NNReal Real

namespace Papers.arxiv_2309_04906

open TauCeti.Semigroups

/-! ### 1. Fractional $H_0^1$ Preservation and Weak-to-$H^2$ Elliptic Regularity -/

section Helpers

private lemma fracNegPowCLM_mem_h1Zero_of_nonpos {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u : h1ZeroSubmodule l) :
    fracNegPowCLM l hl hσ (u : L2Interval l) ∈ h1ZeroSubmodule l := by
  have hu_shift : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2 + σ) :=
    fracSubmodule_mono hl (by linarith) ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)
  refine (fracSubmodule_half_eq_h1Zero l hl).le ?_
  rwa [fracNegPowCLM_apply, fracPowLinear_mem_fracSubmodule_iff hl]

private lemma norm_weakDeriv_fracNegPow_le_of_nonpos {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ ≤ 0)
    (u : h1ZeroSubmodule l) :
    ‖weakDeriv l hl ⟨fracNegPowCLM l hl hσ (u : L2Interval l),
        fracNegPowCLM_mem_h1Zero_of_nonpos hl hσ u⟩‖ ≤
      ((Real.pi / l) ^ 2) ^ σ * ‖weakDeriv l hl u‖ := by
  have hu_half := (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have hu_shift : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2 + σ) :=
    fracSubmodule_mono hl (by linarith) hu_half
  have hmem_w := (fracSubmodule_half_eq_h1Zero l hl).ge
    (fracNegPowCLM_mem_h1Zero_of_nonpos hl hσ u)
  have hu_neg : (u : L2Interval l) ∈ fracSubmodule l hl σ :=
    (fracSubmodule_eq_top_of_nonpos l hl hσ).symm ▸ Submodule.mem_top
  have hcomp : fracPowLinear l hl (1 / 2) ⟨fracNegPowCLM l hl hσ (u : L2Interval l), hmem_w⟩ =
      fracPowLinear l hl (1 / 2 + σ) ⟨(u : L2Interval l), hu_shift⟩ := by
    simpa only [fracNegPowCLM_apply] using fracPowLinear_comp hl (u : L2Interval l) hu_neg hu_shift
  rw [← norm_fracPow_half_eq_norm_weakDeriv hl hmem_w (fracNegPowCLM_mem_h1Zero_of_nonpos hl hσ u),
    hcomp, ← norm_fracPow_half_eq_norm_weakDeriv hl hu_half u.2]
  simpa only [add_sub_cancel_left] using
    norm_fracPow_le_of_le hl (by linarith : 1 / 2 + σ ≤ 1 / 2) ⟨(u : L2Interval l), hu_half⟩

private lemma inner_weakDeriv_fracNegPow_self {l : ℝ} (hl : 0 < l) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) (u : h1ZeroSubmodule l) :
    ⟪weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) (u : L2Interval l),
        fracNegPowCLM_mem_h1Zero_of_nonpos hl (sub_nonpos.mpr hβ.2) u⟩,
      weakDeriv l hl u⟫_ℂ =
      ((‖fracPowLinear l hl (β / 2) ⟨(u : L2Interval l),
        fracSubmodule_mono hl (by linarith [hβ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩‖ ^ 2 : ℝ) : ℂ) := by
  have hu_half := (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have hu_shift : (u : L2Interval l) ∈ fracSubmodule l hl (1 / 2 + (β - 1)) :=
    fracSubmodule_mono hl (by linarith [hβ.2]) hu_half
  have hu_βhalf : (u : L2Interval l) ∈ fracSubmodule l hl (β / 2) :=
    fracSubmodule_mono hl (by linarith [hβ.2]) hu_half
  have hu_neg : (u : L2Interval l) ∈ fracSubmodule l hl (β - 1) :=
    (fracSubmodule_eq_top_of_nonpos l hl (sub_nonpos.mpr hβ.2)).symm ▸ Submodule.mem_top
  have hmem_w := (fracSubmodule_half_eq_h1Zero l hl).ge
    (fracNegPowCLM_mem_h1Zero_of_nonpos hl (sub_nonpos.mpr hβ.2) u)
  rw [← inner_fracPow_half_eq_inner_weakDeriv hl hmem_w hu_half
    (fracNegPowCLM_mem_h1Zero_of_nonpos hl (sub_nonpos.mpr hβ.2) u) u.2]
  have hcomp : fracPowLinear l hl (1 / 2)
        ⟨fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) (u : L2Interval l), hmem_w⟩ =
      fracPowLinear l hl (1 / 2 + (β - 1)) ⟨(u : L2Interval l), hu_shift⟩ := by
    simpa only [fracNegPowCLM_apply] using fracPowLinear_comp hl (u : L2Interval l) hu_neg hu_shift
  rw [hcomp, inner_fracPow_eq_inner_fracPow_of_add_eq hl
    (by ring : 1 / 2 + (β - 1) + 1 / 2 = β / 2 + β / 2) hu_shift hu_half hu_βhalf hu_βhalf]
  simp

private lemma h2Dirichlet_elliptic_regularity {l : ℝ} (hl : 0 < l)
    (w : h1ZeroSubmodule l) (g : L2Interval l)
    (hw : ∀ v : h1ZeroSubmodule l, ⟪weakDeriv l hl w, weakDeriv l hl v⟫_ℂ =
      ⟪g, (v : L2Interval l)⟫_ℂ) :
    ∃ hw2 : (w : L2Interval l) ∈ h2DirichletSubmodule l,
      dirichletLaplacian l hl (⟨(w : L2Interval l), hw2⟩ : h2DirichletSubmodule l) = g := by
  let w₀ : L2Interval l := fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) g
  have hw₀_h2 : w₀ ∈ h2DirichletSubmodule l := by
    rw [← fracSubmodule_one_eq_h2Dirichlet l hl]
    exact fracNegPowCLM_mem_fracSubmodule hl (by norm_num) (by norm_num) g
  let w₀₂ : h2DirichletSubmodule l := ⟨w₀, hw₀_h2⟩
  have hw₀_lap : dirichletLaplacian l hl w₀₂ = g := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [sineBasis_repr_dirichletLaplacian hl w₀₂,
      sineBasis_repr_fracNegPowCLM l hl (by norm_num) g, Real.rpow_neg_one, ← mul_assoc,
      ← Complex.ofReal_mul, mul_inv_cancel₀ (dirichletEigval_pos hl k).ne', Complex.ofReal_one,
      one_mul]
  let w₀_h1 : h1ZeroSubmodule l := ⟨w₀, h2DirichletSubmodule_le_h1ZeroSubmodule l hw₀_h2⟩
  have hdiff_zero : ‖weakDeriv l hl (w - w₀_h1)‖ = 0 := by
    rw [← sq_eq_zero_iff, ← Complex.ofReal_inj, Complex.ofReal_zero]
    calc ((‖weakDeriv l hl (w - w₀_h1)‖ ^ 2 : ℝ) : ℂ)
        = ⟪weakDeriv l hl (w - w₀_h1), weakDeriv l hl (w - w₀_h1)⟫_ℂ := by simp
      _ = 0 := by
          rw [map_sub, inner_sub_left, ← map_sub (weakDeriv l hl) w w₀_h1, hw (w - w₀_h1),
            ← inner_dirichletLaplacian_left hl w₀₂ (w - w₀_h1), hw₀_lap, sub_self]
  have hpo := norm_le_poincare hl (w - w₀_h1)
  rw [hdiff_zero, mul_zero] at hpo
  have hw_eq : (w : L2Interval l) = w₀ := sub_eq_zero.mp (norm_le_zero_iff.mp hpo)
  have hw2 : (w : L2Interval l) ∈ h2DirichletSubmodule l := hw_eq.symm ▸ hw₀_h2
  refine ⟨hw2, ?_⟩
  change dirichletLaplacianLinearMap l hl (⟨(w : L2Interval l), hw2⟩ : h2DirichletSubmodule l) = g
  rw [show (⟨(w : L2Interval l), hw2⟩ : h2DirichletSubmodule l) = w₀₂ from Subtype.ext hw_eq]
  exact hw₀_lap

private lemma dirichletLaplacian_injective {l : ℝ} (hl : 0 < l)
    {u₁ u₂ : h2DirichletSubmodule l}
    (h : dirichletLaplacian l hl u₁ = dirichletLaplacian l hl u₂) : u₁ = u₂ := by
  let d : h2DirichletSubmodule l := u₁ - u₂
  let d1 : h1ZeroSubmodule l := ⟨(d : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l d.2⟩
  have hd_lap : dirichletLaplacian l hl d = 0 := by
    change dirichletLaplacianLinearMap l hl (u₁ - u₂) = 0; rw [map_sub]; exact sub_eq_zero.mpr h
  have hinner : ((‖weakDeriv l hl d1‖ ^ 2 : ℝ) : ℂ) = 0 := by
    calc ((‖weakDeriv l hl d1‖ ^ 2 : ℝ) : ℂ)
        = ⟪weakDeriv l hl d1, weakDeriv l hl d1⟫_ℂ := by simp
      _ = ⟪dirichletLaplacian l hl d, (d1 : L2Interval l)⟫_ℂ :=
          (inner_dirichletLaplacian_left hl d d1).symm
      _ = 0 := by rw [hd_lap, inner_zero_left]
  have hpo := norm_le_poincare hl d1
  rw [sq_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp hinner), mul_zero] at hpo
  exact sub_eq_zero.mp (Subtype.ext (norm_le_zero_iff.mp hpo))

private lemma inner_dirichletLaplacian_coupled_add {l : ℝ} (hl : 0 < l) {a b : ℝ}
    (x y z : h1ZeroSubmodule l) (u : h2DirichletSubmodule l)
    (hu : (u : L2Interval l) = (a : ℂ) • (x : L2Interval l) + (b : ℂ) • (y : L2Interval l)) :
    ⟪dirichletLaplacian l hl u, (z : L2Interval l)⟫_ℂ =
      (a : ℂ) * ⟪weakDeriv l hl x, weakDeriv l hl z⟫_ℂ +
      (b : ℂ) * ⟪weakDeriv l hl y, weakDeriv l hl z⟫_ℂ := by
  rw [inner_dirichletLaplacian_left hl u z,
    show (⟨(u : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l u.2⟩ :
      h1ZeroSubmodule l) = (a : ℂ) • x + (b : ℂ) • y from Subtype.ext hu,
    map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal]

private lemma dirichletLaplacian_coupled_add {l : ℝ} (hl : 0 < l) {a b : ℝ}
    (x y u : h2DirichletSubmodule l)
    (hu : (u : L2Interval l) = (a : ℂ) • (x : L2Interval l) + (b : ℂ) • (y : L2Interval l)) :
    dirichletLaplacianLinearMap l hl u =
      (a : ℂ) • dirichletLaplacianLinearMap l hl x +
        (b : ℂ) • dirichletLaplacianLinearMap l hl y := by
  rw [show u = (a : ℂ) • x + (b : ℂ) • y from Subtype.ext hu, map_add, map_smul, map_smul]

private lemma coe_pos_ne_zero {r : ℝ} (hr : 0 < r) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr.ne'

end Helpers

/-! ### 2. Coupled Maximal Domain $\mathfrak{D}(\mathbb{B}_2)$ and Operator $\mathbb{B}_2$ -/

section OperatorB2

/-- Sharp coupled maximal domain predicate for $\mathbb{B}_2$ on `PhaseSpace2 P`:
`(u, v, s, w) ∈ [H_0^1(0, l)]^4` and the five damped/coupled combinations
`κ₁ φ + γ₁ A^{β₁ - 1} u`, `b₁ ψ - δ θ`, `κ₂ y + γ₂ A^{β₂ - 1} s`,
`b₂ z + γ₃ A^{β₃ - 1} w`, and `K θ + δ v` belong to $\mathfrak{D}(A)$. -/
def MemOpB2Domain (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) : Prop :=
  (U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
      U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l) ∧
    (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
    (P.b₁ : ℂ) • (U.ψ : L2Interval P.l) - (P.δ : ℂ) • U.θ ∈ h2DirichletSubmodule P.l ∧
    (P.κ₂ : ℂ) • (U.y : L2Interval P.l) + (P.γ₂ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U.s ∈ h2DirichletSubmodule P.l ∧
    (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
    (P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v ∈ h2DirichletSubmodule P.l

/-- Definitional unfolding of `MemOpB2Domain`. -/
theorem memOpB2Domain_def (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) :
    MemOpB2Domain P U =
      ((U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
          U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l) ∧
        (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
        (P.b₁ : ℂ) • (U.ψ : L2Interval P.l) - (P.δ : ℂ) • U.θ ∈ h2DirichletSubmodule P.l ∧
        (P.κ₂ : ℂ) • (U.y : L2Interval P.l) + (P.γ₂ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U.s ∈ h2DirichletSubmodule P.l ∧
        (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
        (P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v ∈ h2DirichletSubmodule P.l) := by rfl

/-- Logical equivalence for `MemOpB2Domain`. -/
@[simp, grind =]
theorem memOpB2Domain_iff (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) :
    MemOpB2Domain P U ↔
      (U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
          U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l) ∧
        (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
        (P.b₁ : ℂ) • (U.ψ : L2Interval P.l) - (P.δ : ℂ) • U.θ ∈ h2DirichletSubmodule P.l ∧
        (P.κ₂ : ℂ) • (U.y : L2Interval P.l) + (P.γ₂ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U.s ∈ h2DirichletSubmodule P.l ∧
        (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
        (P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v ∈ h2DirichletSubmodule P.l := by rfl

private lemma memOpB2Domain_zero (P : NanotubeSystem2Coeffs) :
    MemOpB2Domain P (0 : PhaseSpace2 P) := by
  rw [memOpB2Domain_iff]
  simp only [PhaseSpace2.zero_u, PhaseSpace2.zero_v, PhaseSpace2.zero_s, PhaseSpace2.zero_w,
    PhaseSpace2.zero_φ, PhaseSpace2.zero_ψ, PhaseSpace2.zero_y, PhaseSpace2.zero_z,
    PhaseSpace2.zero_θ, ZeroMemClass.coe_zero, map_zero, smul_zero, add_zero, sub_zero,
    Submodule.zero_mem, and_self]

private lemma memOpB2Domain_add {P : NanotubeSystem2Coeffs} {U V : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) (hV : MemOpB2Domain P V) :
    MemOpB2Domain P (U + V) := by
  rw [memOpB2Domain_iff] at hU hV ⊢
  have hadd : ∀ {x₁ y₁ x₂ y₂ : L2Interval P.l},
      x₁ + y₁ ∈ h2DirichletSubmodule P.l → x₂ + y₂ ∈ h2DirichletSubmodule P.l →
      (x₁ + x₂) + (y₁ + y₂) ∈ h2DirichletSubmodule P.l := fun {x₁ y₁ x₂ y₂} h1 h2 ↦ by
    rw [show (x₁ + x₂) + (y₁ + y₂) = (x₁ + y₁) + (x₂ + y₂) by abel]
    exact Submodule.add_mem _ h1 h2
  refine ⟨⟨Submodule.add_mem _ hU.1.1 hV.1.1, Submodule.add_mem _ hU.1.2.1 hV.1.2.1,
      Submodule.add_mem _ hU.1.2.2.1 hV.1.2.2.1, Submodule.add_mem _ hU.1.2.2.2 hV.1.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PhaseSpace2.add_φ, PhaseSpace2.add_u, Submodule.coe_add, map_add, smul_add] using
      hadd hU.2.1 hV.2.1
  · have heq : (P.b₁ : ℂ) • ((U + V).ψ : L2Interval P.l) - (P.δ : ℂ) • (U + V).θ =
        ((P.b₁ : ℂ) • (U.ψ : L2Interval P.l) - (P.δ : ℂ) • U.θ) +
        ((P.b₁ : ℂ) • (V.ψ : L2Interval P.l) - (P.δ : ℂ) • V.θ) := by
      simp only [PhaseSpace2.add_ψ, PhaseSpace2.add_θ, Submodule.coe_add, smul_add]; abel
    rw [heq]; exact Submodule.add_mem _ hU.2.2.1 hV.2.2.1
  · simpa only [PhaseSpace2.add_y, PhaseSpace2.add_s, Submodule.coe_add, map_add, smul_add] using
      hadd hU.2.2.2.1 hV.2.2.2.1
  · simpa only [PhaseSpace2.add_z, PhaseSpace2.add_w, Submodule.coe_add, map_add, smul_add] using
      hadd hU.2.2.2.2.1 hV.2.2.2.2.1
  · simpa only [PhaseSpace2.add_θ, PhaseSpace2.add_v, smul_add] using
      hadd hU.2.2.2.2.2 hV.2.2.2.2.2

private lemma memOpB2Domain_smul {P : NanotubeSystem2Coeffs} (c : ℂ) {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) : MemOpB2Domain P (c • U) := by
  rw [memOpB2Domain_iff] at hU ⊢
  refine ⟨⟨Submodule.smul_mem _ c hU.1.1, Submodule.smul_mem _ c hU.1.2.1,
      Submodule.smul_mem _ c hU.1.2.2.1, Submodule.smul_mem _ c hU.1.2.2.2⟩,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [PhaseSpace2.smul_φ, PhaseSpace2.smul_u, Submodule.coe_smul, map_smul, smul_add,
      smul_comm c] using Submodule.smul_mem _ c hU.2.1
  · simpa only [PhaseSpace2.smul_ψ, PhaseSpace2.smul_θ, Submodule.coe_smul, smul_sub,
      smul_comm c] using Submodule.smul_mem _ c hU.2.2.1
  · simpa only [PhaseSpace2.smul_y, PhaseSpace2.smul_s, Submodule.coe_smul, map_smul, smul_add,
      smul_comm c] using Submodule.smul_mem _ c hU.2.2.2.1
  · simpa only [PhaseSpace2.smul_z, PhaseSpace2.smul_w, Submodule.coe_smul, map_smul, smul_add,
      smul_comm c] using Submodule.smul_mem _ c hU.2.2.2.2.1
  · simpa only [PhaseSpace2.smul_θ, PhaseSpace2.smul_v, smul_add, smul_comm c] using
      Submodule.smul_mem _ c hU.2.2.2.2.2

/-- Coupled maximal domain $\mathfrak{D}(\mathbb{B}_2) \subset \mathbb{H}_2$ as a complex
submodule. -/
def opB2Domain (P : NanotubeSystem2Coeffs) : Submodule ℂ (PhaseSpace2 P) where
  carrier := {U | MemOpB2Domain P U}
  zero_mem' := memOpB2Domain_zero P
  add_mem' hU hV := memOpB2Domain_add hU hV
  smul_mem' c _ hU := memOpB2Domain_smul c hU

/-- Definitional carrier of `opB2Domain P`. -/
theorem opB2Domain_def (P : NanotubeSystem2Coeffs) :
    (opB2Domain P : Set (PhaseSpace2 P)) = {U | MemOpB2Domain P U} := by rfl

/-- Membership characterization for `opB2Domain P`. -/
@[simp, grind =]
theorem mem_opB2Domain_iff (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) :
    U ∈ opB2Domain P ↔ MemOpB2Domain P U := by rfl

/-- Component accessor: `U.u ∈ h1ZeroSubmodule P.l` for `U ∈ opB2Domain P`. -/
theorem MemOpB2Domain.u_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) : U.u ∈ h1ZeroSubmodule P.l := hU.1.1

/-- Component accessor: `U.v ∈ h1ZeroSubmodule P.l` for `U ∈ opB2Domain P`. -/
theorem MemOpB2Domain.v_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) : U.v ∈ h1ZeroSubmodule P.l := hU.1.2.1

/-- Component accessor: `U.s ∈ h1ZeroSubmodule P.l` for `U ∈ opB2Domain P`. -/
theorem MemOpB2Domain.s_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) : U.s ∈ h1ZeroSubmodule P.l := hU.1.2.2.1

/-- Component accessor: `U.w ∈ h1ZeroSubmodule P.l` for `U ∈ opB2Domain P`. -/
theorem MemOpB2Domain.w_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) : U.w ∈ h1ZeroSubmodule P.l := hU.1.2.2.2

/-- Coupled regularity accessor for `(U.φ, U.u)`. -/
theorem MemOpB2Domain.phi_coupled_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) :
    (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) +
      (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U.u ∈
        h2DirichletSubmodule P.l := hU.2.1

/-- Coupled regularity accessor for `(U.ψ, U.θ)`. -/
theorem MemOpB2Domain.psi_coupled_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) :
    (P.b₁ : ℂ) • (U.ψ : L2Interval P.l) - (P.δ : ℂ) • U.θ ∈ h2DirichletSubmodule P.l := hU.2.2.1

/-- Coupled regularity accessor for `(U.y, U.s)`. -/
theorem MemOpB2Domain.y_coupled_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) :
    (P.κ₂ : ℂ) • (U.y : L2Interval P.l) +
      (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U.s ∈
        h2DirichletSubmodule P.l := hU.2.2.2.1

/-- Coupled regularity accessor for `(U.z, U.w)`. -/
theorem MemOpB2Domain.z_coupled_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) :
    (P.b₂ : ℂ) • (U.z : L2Interval P.l) +
      (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) U.w ∈
        h2DirichletSubmodule P.l := hU.2.2.2.2.1

/-- Coupled regularity accessor for `(U.θ, U.v)`. -/
theorem MemOpB2Domain.theta_coupled_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : MemOpB2Domain P U) :
    (P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v ∈ h2DirichletSubmodule P.l := hU.2.2.2.2.2

/-- Every state in `opB2Domain P` satisfies $\theta \in H_0^1(0, l; \mathbb{C})$ because
`K θ + δ v ∈ D(A) ⊆ H_0^1`, `v ∈ H_0^1`, and `K > 0`. -/
theorem theta_mem_h1Zero_of_mem_opB2Domain {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hU : U ∈ opB2Domain P) : U.θ ∈ h1ZeroSubmodule P.l := by
  have hmem := (mem_opB2Domain_iff P U).mp hU
  have h1 : (P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v ∈ h1ZeroSubmodule P.l :=
    h2DirichletSubmodule_le_h1ZeroSubmodule P.l hmem.theta_coupled_mem
  have h2 : (P.K : ℂ) • U.θ ∈ h1ZeroSubmodule P.l := by
    have hsub : (P.K : ℂ) • U.θ =
        ((P.K : ℂ) • U.θ + (P.δ : ℂ) • U.v) - (P.δ : ℂ) • U.v := by abel
    rw [hsub]
    exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ hmem.v_mem)
  have hK : (P.K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hK.ne'
  have heq : U.θ = (P.K : ℂ)⁻¹ • ((P.K : ℂ) • U.θ) := by
    rw [smul_smul, inv_mul_cancel₀ hK, one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ h2

private def opB2Fun (P : NanotubeSystem2Coeffs) (U : opB2Domain P) : PhaseSpace2 P :=
  let h := (mem_opB2Domain_iff P U.1).mp U.2
  { φ := ⟨U.1.u, h.u_mem⟩
    u := -(P.ρ₁⁻¹ : ℂ) •
        dirichletLaplacian P.l P.hl (⟨_, h.phi_coupled_mem⟩ : h2DirichletSubmodule P.l) -
      (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ +
      (P.jmath / P.ρ₁ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l))
    ψ := ⟨U.1.v, h.v_mem⟩
    v := -(P.ρ₂⁻¹ : ℂ) •
        dirichletLaplacian P.l P.hl (⟨_, h.psi_coupled_mem⟩ : h2DirichletSubmodule P.l) +
      (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l))
    y := ⟨U.1.s, h.s_mem⟩
    s := -(P.ρ₃⁻¹ : ℂ) •
        dirichletLaplacian P.l P.hl (⟨_, h.y_coupled_mem⟩ : h2DirichletSubmodule P.l) -
      (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.1.z -
      (P.jmath / P.ρ₃ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l))
    z := ⟨U.1.w, h.w_mem⟩
    w := -(P.ρ₄⁻¹ : ℂ) •
        dirichletLaplacian P.l P.hl (⟨_, h.z_coupled_mem⟩ : h2DirichletSubmodule P.l) +
      (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l))
    θ := -(P.ρ₅⁻¹ : ℂ) •
      dirichletLaplacian P.l P.hl (⟨_, h.theta_coupled_mem⟩ : h2DirichletSubmodule P.l) }

/-- Linear action of $\mathbb{B}_2$ on `opB2Domain P`. -/
def opB2LinearMap (P : NanotubeSystem2Coeffs) : opB2Domain P →ₗ[ℂ] PhaseSpace2 P where
  toFun := opB2Fun P
  map_add' U V := by
    have hD_add : ∀ {a b c : L2Interval P.l} (ha : a ∈ h2DirichletSubmodule P.l)
        (hb : b ∈ h2DirichletSubmodule P.l) (hc : c ∈ h2DirichletSubmodule P.l), c = a + b →
        dirichletLaplacian P.l P.hl (⟨c, hc⟩ : h2DirichletSubmodule P.l) =
          dirichletLaplacian P.l P.hl (⟨a, ha⟩ : h2DirichletSubmodule P.l) +
            dirichletLaplacian P.l P.hl (⟨b, hb⟩ : h2DirichletSubmodule P.l) :=
      fun {a b c} ha hb hc hcab ↦ by
        change dirichletLaplacianLinearMap P.l P.hl _ = _
        rw [show (⟨c, hc⟩ : h2DirichletSubmodule P.l) = ⟨a, ha⟩ + ⟨b, hb⟩ from Subtype.ext hcab,
          map_add]; rfl
    have hU := (mem_opB2Domain_iff P U.1).mp U.2
    have hV := (mem_opB2Domain_iff P V.1).mp V.2
    ext : 1 <;> dsimp only [opB2Fun, PhaseSpace2.add_φ, PhaseSpace2.add_u, PhaseSpace2.add_ψ,
      PhaseSpace2.add_v, PhaseSpace2.add_y, PhaseSpace2.add_s, PhaseSpace2.add_z,
      PhaseSpace2.add_w, PhaseSpace2.add_θ]
    · rfl
    · rw [hD_add hU.phi_coupled_mem hV.phi_coupled_mem _ (by
        simp only [Submodule.coe_add, PhaseSpace2.add_φ, PhaseSpace2.add_u, map_add, smul_add]
        abel)]
      simp only [Submodule.coe_add, PhaseSpace2.add_φ, PhaseSpace2.add_ψ, PhaseSpace2.add_y,
        map_add]; module
    · rfl
    · rw [hD_add hU.psi_coupled_mem hV.psi_coupled_mem _
        (by simp only [Submodule.coe_add, PhaseSpace2.add_ψ, PhaseSpace2.add_θ]; module)]
      simp only [Submodule.coe_add, PhaseSpace2.add_φ, PhaseSpace2.add_ψ, map_add]; module
    · rfl
    · rw [hD_add hU.y_coupled_mem hV.y_coupled_mem _ (by
        simp only [Submodule.coe_add, PhaseSpace2.add_y, PhaseSpace2.add_s, map_add, smul_add]
        abel)]
      simp only [Submodule.coe_add, PhaseSpace2.add_φ, PhaseSpace2.add_y, PhaseSpace2.add_z,
        map_add]; module
    · rfl
    · rw [hD_add hU.z_coupled_mem hV.z_coupled_mem _ (by
        simp only [Submodule.coe_add, PhaseSpace2.add_z, PhaseSpace2.add_w, map_add, smul_add]
        abel)]
      simp only [Submodule.coe_add, PhaseSpace2.add_y, PhaseSpace2.add_z, map_add]; module
    · rw [hD_add hU.theta_coupled_mem hV.theta_coupled_mem _
        (by simp only [Submodule.coe_add, PhaseSpace2.add_θ, PhaseSpace2.add_v, smul_add]; abel),
        smul_add]
  map_smul' c U := by
    have hD_smul : ∀ {a b : L2Interval P.l} (ha : a ∈ h2DirichletSubmodule P.l)
        (hb : b ∈ h2DirichletSubmodule P.l), b = c • a →
        dirichletLaplacian P.l P.hl (⟨b, hb⟩ : h2DirichletSubmodule P.l) =
          c • dirichletLaplacian P.l P.hl (⟨a, ha⟩ : h2DirichletSubmodule P.l) :=
      fun {a b} ha hb hba ↦ by
        change dirichletLaplacianLinearMap P.l P.hl _ = _
        rw [show (⟨b, hb⟩ : h2DirichletSubmodule P.l) = c • ⟨a, ha⟩ from Subtype.ext hba,
          map_smul]; rfl
    have hU := (mem_opB2Domain_iff P U.1).mp U.2
    simp only [RingHom.id_apply]
    ext : 1 <;> dsimp only [opB2Fun, PhaseSpace2.smul_φ, PhaseSpace2.smul_u, PhaseSpace2.smul_ψ,
      PhaseSpace2.smul_v, PhaseSpace2.smul_y, PhaseSpace2.smul_s, PhaseSpace2.smul_z,
      PhaseSpace2.smul_w, PhaseSpace2.smul_θ]
    · rfl
    · rw [hD_smul hU.phi_coupled_mem _ (by simp only [SetLike.val_smul, PhaseSpace2.smul_φ,
        PhaseSpace2.smul_u, map_smul, smul_add, smul_comm c])]
      simp only [SetLike.val_smul, PhaseSpace2.smul_φ, PhaseSpace2.smul_ψ, PhaseSpace2.smul_y,
        map_smul]; module
    · rfl
    · rw [hD_smul hU.psi_coupled_mem _ (by simp only [SetLike.val_smul, PhaseSpace2.smul_ψ,
        PhaseSpace2.smul_θ, smul_sub, smul_comm c])]
      simp only [SetLike.val_smul, PhaseSpace2.smul_φ, PhaseSpace2.smul_ψ, map_smul]; module
    · rfl
    · rw [hD_smul hU.y_coupled_mem _ (by simp only [SetLike.val_smul, PhaseSpace2.smul_y,
        PhaseSpace2.smul_s, map_smul, smul_add, smul_comm c])]
      simp only [SetLike.val_smul, PhaseSpace2.smul_φ, PhaseSpace2.smul_y, PhaseSpace2.smul_z,
        map_smul]; module
    · rfl
    · rw [hD_smul hU.z_coupled_mem _ (by simp only [SetLike.val_smul, PhaseSpace2.smul_z,
        PhaseSpace2.smul_w, map_smul, smul_add, smul_comm c])]
      simp only [SetLike.val_smul, PhaseSpace2.smul_y, PhaseSpace2.smul_z, map_smul]; module
    · rw [hD_smul hU.theta_coupled_mem _ (by simp only [SetLike.val_smul, PhaseSpace2.smul_θ,
        PhaseSpace2.smul_v, smul_add, smul_comm c]), smul_comm c]

/-- Unbounded generator $\mathbb{B}_2 : \mathfrak{D}(\mathbb{B}_2) \subset \mathbb{H}_2 \to
\mathbb{H}_2$ of System 02 (`\eqref{operadorAgamma2}`). -/
@[expose] def opB2 (P : NanotubeSystem2Coeffs) : PhaseSpace2 P →ₗ.[ℂ] PhaseSpace2 P where
  domain := opB2Domain P
  toFun := opB2LinearMap P

/-- Domain of `opB2 P`. -/
@[simp]
theorem opB2_domain (P : NanotubeSystem2Coeffs) : (opB2 P).domain = opB2Domain P := by rfl

/-- Application formula for `opB2 P`. -/
@[simp]
theorem opB2_apply (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    opB2 P U = opB2LinearMap P U := by rfl

/-- First component of `opB2 P U`. -/
theorem opB2_φ (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    ((opB2 P U).φ : L2Interval P.l) = U.1.u := by rfl

/-- Second component of `opB2 P U`. -/
theorem opB2_u (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    (opB2 P U).u =
      -(P.ρ₁⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
          (⟨_, ((mem_opB2Domain_iff P U.1).mp U.2).phi_coupled_mem⟩ : h2DirichletSubmodule P.l) -
        (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ +
        (P.jmath / P.ρ₁ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) := by rfl

/-- Third component of `opB2 P U`. -/
theorem opB2_ψ (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    ((opB2 P U).ψ : L2Interval P.l) = U.1.v := by rfl

/-- Fourth component of `opB2 P U`. -/
theorem opB2_v (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    (opB2 P U).v =
      -(P.ρ₂⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
          (⟨_, ((mem_opB2Domain_iff P U.1).mp U.2).psi_coupled_mem⟩ : h2DirichletSubmodule P.l) +
        (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)) := by rfl

/-- Fifth component of `opB2 P U`. -/
theorem opB2_y (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    ((opB2 P U).y : L2Interval P.l) = U.1.s := by rfl

/-- Sixth component of `opB2 P U`. -/
theorem opB2_s (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    (opB2 P U).s =
      -(P.ρ₃⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
          (⟨_, ((mem_opB2Domain_iff P U.1).mp U.2).y_coupled_mem⟩ : h2DirichletSubmodule P.l) -
        (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.1.z -
        (P.jmath / P.ρ₃ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) := by rfl

/-- Seventh component of `opB2 P U`. -/
theorem opB2_z (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    ((opB2 P U).z : L2Interval P.l) = U.1.w := by rfl

/-- Eighth component of `opB2 P U`. -/
theorem opB2_w (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    (opB2 P U).w =
      -(P.ρ₄⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
          (⟨_, ((mem_opB2Domain_iff P U.1).mp U.2).z_coupled_mem⟩ : h2DirichletSubmodule P.l) +
        (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)) := by rfl

/-- Ninth component of `opB2 P U`. -/
theorem opB2_θ (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    (opB2 P U).θ =
      -(P.ρ₅⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
        (⟨_, ((mem_opB2Domain_iff P U.1).mp U.2).theta_coupled_mem⟩ :
          h2DirichletSubmodule P.l) := by rfl

private lemma dirichletLaplacian_fracNegPow_sub_one {l : ℝ} (hl : 0 < l) {β : ℝ}
    (hβ : β ∈ Set.Icc 0 1) {u : L2Interval l} (hu : u ∈ fracSubmodule l hl β) :
    ∃ hmem : fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) u ∈ h2DirichletSubmodule l,
      dirichletLaplacianLinearMap l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) u, hmem⟩ =
        fracPowLinear l hl β ⟨u, hu⟩ := by
  have hmem : fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) u ∈ h2DirichletSubmodule l := by
    rw [← fracSubmodule_one_eq_h2Dirichlet l hl, fracNegPowCLM_apply,
      fracPowLinear_mem_fracSubmodule_iff hl]
    rwa [show (1 : ℝ) + (β - 1) = β by ring]
  refine ⟨hmem, ?_⟩
  have hmem1 : fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) u ∈ fracSubmodule l hl 1 :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).ge hmem
  have h1 := fracPow_one_eq_dirichletLaplacian hl hmem1 hmem
  change fracPowLinear l hl 1 ⟨_, hmem1⟩ = dirichletLaplacianLinearMap l hl ⟨_, hmem⟩ at h1
  rw [← h1]
  have hu0 : u ∈ fracSubmodule l hl (β - 1) :=
    (fracSubmodule_eq_top_of_nonpos l hl (sub_nonpos.mpr hβ.2)).symm ▸ Submodule.mem_top
  have h12 : u ∈ fracSubmodule l hl (1 + (β - 1)) := by rwa [show (1 : ℝ) + (β - 1) = β by ring]
  have hcomp : fracPowLinear l hl 1
        ⟨fracPowLinear l hl (β - 1) ⟨u, hu0⟩,
          (fracPowLinear_mem_fracSubmodule_iff hl ⟨u, hu0⟩).mpr h12⟩ =
      fracPowLinear l hl (1 + (β - 1)) ⟨u, h12⟩ :=
    fracPowLinear_comp hl u hu0 h12
  have heq_sub : (⟨fracNegPowCLM l hl (sub_nonpos.mpr hβ.2) u, hmem1⟩ : fracSubmodule l hl 1) =
      ⟨fracPowLinear l hl (β - 1) ⟨u, hu0⟩,
        (fracPowLinear_mem_fracSubmodule_iff hl ⟨u, hu0⟩).mpr h12⟩ :=
    Subtype.ext (fracNegPowCLM_apply l hl (sub_nonpos.mpr hβ.2) u)
  rw [heq_sub, hcomp]
  have harg : (1 : ℝ) + (β - 1) = β := by ring
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  simp [harg]

/-- Every state in the uncoupled smooth core `(φ, ψ, y, z, θ, v) ∈ [D(A)]^6` with
`(u, s, w) ∈ [H_0^1]^3 ∩ (D(A^{β₁}) × D(A^{β₂}) × D(A^{β₃}))` lies in `opB2Domain P`, and
`opB2 P` agrees termwise with `\eqref{operadorAgamma2}`. -/
theorem opB2_eq_termwise_of_mem {P : NanotubeSystem2Coeffs} {U : PhaseSpace2 P}
    (hu_h1 : U.u ∈ h1ZeroSubmodule P.l) (hv_h1 : U.v ∈ h1ZeroSubmodule P.l)
    (hs_h1 : U.s ∈ h1ZeroSubmodule P.l) (hw_h1 : U.w ∈ h1ZeroSubmodule P.l)
    (hφ : (U.φ : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hψ : (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hy : (U.y : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hz : (U.z : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hθ : U.θ ∈ h2DirichletSubmodule P.l) (hv2 : U.v ∈ h2DirichletSubmodule P.l)
    (hu_β : U.u ∈ fracSubmodule P.l P.hl P.β₁)
    (hs_β : U.s ∈ fracSubmodule P.l P.hl P.β₂)
    (hw_β : U.w ∈ fracSubmodule P.l P.hl P.β₃) :
    ∃ hU : U ∈ opB2Domain P,
      (opB2 P ⟨U, hU⟩).u =
          -(P.κ₁ / P.ρ₁ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hφ⟩ -
            (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.ψ +
            (P.jmath / P.ρ₁ : ℂ) • ((U.y : L2Interval P.l) - U.φ) -
            (P.γ₁ / P.ρ₁ : ℂ) • fracPowLinear P.l P.hl P.β₁ ⟨U.u, hu_β⟩ ∧
        (opB2 P ⟨U, hU⟩).v =
          -(P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hψ⟩ +
            (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.φ - U.ψ) +
            (P.δ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hθ⟩ ∧
        (opB2 P ⟨U, hU⟩).s =
          -(P.κ₂ / P.ρ₃ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hy⟩ -
            (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.z -
            (P.jmath / P.ρ₃ : ℂ) • ((U.y : L2Interval P.l) - U.φ) -
            (P.γ₂ / P.ρ₃ : ℂ) • fracPowLinear P.l P.hl P.β₂ ⟨U.s, hs_β⟩ ∧
        (opB2 P ⟨U, hU⟩).w =
          -(P.b₂ / P.ρ₄ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hz⟩ +
            (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.y - U.z) -
            (P.γ₃ / P.ρ₄ : ℂ) • fracPowLinear P.l P.hl P.β₃ ⟨U.w, hw_β⟩ ∧
        (opB2 P ⟨U, hU⟩).θ =
          -(P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hθ⟩ -
            (P.δ / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hv2⟩ := by
  obtain ⟨hu_neg, hAu⟩ := dirichletLaplacian_fracNegPow_sub_one P.hl P.hβ₁ hu_β
  obtain ⟨hs_neg, hAs⟩ := dirichletLaplacian_fracNegPow_sub_one P.hl P.hβ₂ hs_β
  obtain ⟨hw_neg, hAw⟩ := dirichletLaplacian_fracNegPow_sub_one P.hl P.hβ₃ hw_β
  have hU : U ∈ opB2Domain P := (mem_opB2Domain_iff P U).mpr
    ⟨⟨hu_h1, hv_h1, hs_h1, hw_h1⟩,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hu_neg),
      Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.smul_mem _ _ hθ),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hs_neg),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hz) (Submodule.smul_mem _ _ hw_neg),
      Submodule.add_mem _ (Submodule.smul_mem _ _ hθ) (Submodule.smul_mem _ _ hv2)⟩
  let Udom : opB2Domain P := ⟨U, hU⟩
  let hm := (mem_opB2Domain_iff P U).mp hU
  refine ⟨hU, ?_, ?_, ?_, ?_, ?_⟩
  · change (opB2LinearMap P Udom).u = -(P.κ₁ / P.ρ₁ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
      ⟨_, hφ⟩ - (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.ψ +
      (P.jmath / P.ρ₁ : ℂ) • ((U.y : L2Interval P.l) - U.φ) -
      (P.γ₁ / P.ρ₁ : ℂ) • fracPowLinear P.l P.hl P.β₁ ⟨U.u, hu_β⟩
    rw [show (opB2LinearMap P Udom).u = -(P.ρ₁⁻¹ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
        ⟨_, hm.phi_coupled_mem⟩ - (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.ψ +
        (P.jmath / P.ρ₁ : ℂ) • ((U.y : L2Interval P.l) - U.φ) from rfl,
      dirichletLaplacian_coupled_add P.hl ⟨_, hφ⟩ ⟨_, hu_neg⟩ ⟨_, hm.phi_coupled_mem⟩ rfl, hAu]
    simp only [smul_add, smul_smul, div_eq_mul_inv]; module
  · change (opB2LinearMap P Udom).v = -(P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
      ⟨_, hψ⟩ + (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.φ - U.ψ) +
      (P.δ / P.ρ₂ : ℂ) • dirichletLaplacianLinearMap P.l P.hl ⟨_, hθ⟩
    rw [show (opB2LinearMap P Udom).v = -(P.ρ₂⁻¹ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
        ⟨_, hm.psi_coupled_mem⟩ + (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.φ - U.ψ) from rfl,
      dirichletLaplacian_coupled_add P.hl ⟨_, hψ⟩ ⟨_, hθ⟩ (a := P.b₁) (b := -P.δ)
        ⟨_, hm.psi_coupled_mem⟩ (by simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg])]
    simp only [Complex.ofReal_neg, smul_add, smul_smul, div_eq_mul_inv, neg_mul]; module
  · change (opB2LinearMap P Udom).s = -(P.κ₂ / P.ρ₃ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
      ⟨_, hy⟩ - (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.z -
      (P.jmath / P.ρ₃ : ℂ) • ((U.y : L2Interval P.l) - U.φ) -
      (P.γ₂ / P.ρ₃ : ℂ) • fracPowLinear P.l P.hl P.β₂ ⟨U.s, hs_β⟩
    rw [show (opB2LinearMap P Udom).s = -(P.ρ₃⁻¹ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
        ⟨_, hm.y_coupled_mem⟩ - (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.z -
        (P.jmath / P.ρ₃ : ℂ) • ((U.y : L2Interval P.l) - U.φ) from rfl,
      dirichletLaplacian_coupled_add P.hl ⟨_, hy⟩ ⟨_, hs_neg⟩ ⟨_, hm.y_coupled_mem⟩ rfl, hAs]
    simp only [smul_add, smul_smul, div_eq_mul_inv]; module
  · change (opB2LinearMap P Udom).w = -(P.b₂ / P.ρ₄ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
      ⟨_, hz⟩ + (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.y - U.z) -
      (P.γ₃ / P.ρ₄ : ℂ) • fracPowLinear P.l P.hl P.β₃ ⟨U.w, hw_β⟩
    rw [show (opB2LinearMap P Udom).w = -(P.ρ₄⁻¹ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
        ⟨_, hm.z_coupled_mem⟩ + (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.y - U.z) from rfl,
      dirichletLaplacian_coupled_add P.hl ⟨_, hz⟩ ⟨_, hw_neg⟩ ⟨_, hm.z_coupled_mem⟩ rfl, hAw]
    simp only [smul_add, smul_smul, div_eq_mul_inv]; module
  · change (opB2LinearMap P Udom).θ = -(P.K / P.ρ₅ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
      ⟨_, hθ⟩ - (P.δ / P.ρ₅ : ℂ) • dirichletLaplacianLinearMap P.l P.hl ⟨_, hv2⟩
    rw [show (opB2LinearMap P Udom).θ = -(P.ρ₅⁻¹ : ℂ) • dirichletLaplacianLinearMap P.l P.hl
        ⟨_, hm.theta_coupled_mem⟩ from rfl,
      dirichletLaplacian_coupled_add P.hl ⟨_, hθ⟩ ⟨_, hv2⟩ ⟨_, hm.theta_coupled_mem⟩ rfl]
    simp only [smul_add, smul_smul, div_eq_mul_inv]; module

end OperatorB2

/-! ### 3. Density, Dissipativity, `0 ∈ ρ(B₂)` via Lax–Milgram, and Semigroup Well-Posedness -/

section WellPosedness2

/-- Density of `opB2Domain P` in `PhaseSpace2 P` via finite Fourier sine modes. -/
theorem dense_opB2_domain (P : NanotubeSystem2Coeffs) :
    Dense (opB2Domain P : Set (PhaseSpace2 P)) := by
  refine PhaseSpace2.dense_phaseSpace2_finiteModes.mono fun U hU ↦ ?_
  rcases hU with ⟨hφ, hu, hψ, hv, hy, hs, hz, hw, hθ⟩
  have hfin_h1 := finiteSineModes_le_h1Zero P.l P.hl
  have hfin_h2 := finiteSineModes_le_h2Dirichlet P.l P.hl
  have hU_mem := opB2_eq_termwise_of_mem
    (hfin_h1 hu) (hfin_h1 hv) (hfin_h1 hs) (hfin_h1 hw)
    (hfin_h2 hφ) (hfin_h2 hψ) (hfin_h2 hy) (hfin_h2 hz) (hfin_h2 hθ) (hfin_h2 hv)
    (finiteSineModes_le_fracSubmodule P.l P.hl P.β₁ hu)
    (finiteSineModes_le_fracSubmodule P.l P.hl P.β₂ hs)
    (finiteSineModes_le_fracSubmodule P.l P.hl P.β₃ hw)
  exact hU_mem.choose

/-- Exact energy dissipation identity `\eqref{disipative2}` on `opB2Domain P`:
`Re ⟪opB2 P U, U⟫_ℂ = -(γ₁ ‖A^{β₁/2} u‖² + γ₂ ‖A^{β₂/2} s‖² + γ₃ ‖A^{β₃/2} w‖² +
K ‖∂_x θ‖²)`. -/
theorem re_inner_opB2_eq (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    RCLike.re ⟪opB2 P U, (U : PhaseSpace2 P)⟫_ℂ =
      -(P.γ₁ * ‖fracPowLinear P.l P.hl (P.β₁ / 2) ⟨U.1.u,
            fracSubmodule_mono P.hl (by linarith [P.hβ₁.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
                ((mem_opB2Domain_iff P U.1).mp U.2).u_mem)⟩‖ ^ 2 +
          P.γ₂ * ‖fracPowLinear P.l P.hl (P.β₂ / 2) ⟨U.1.s,
            fracSubmodule_mono P.hl (by linarith [P.hβ₂.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
                ((mem_opB2Domain_iff P U.1).mp U.2).s_mem)⟩‖ ^ 2 +
          P.γ₃ * ‖fracPowLinear P.l P.hl (P.β₃ / 2) ⟨U.1.w,
            fracSubmodule_mono P.hl (by linarith [P.hβ₃.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
                ((mem_opB2Domain_iff P U.1).mp U.2).w_mem)⟩‖ ^ 2 +
          P.K * ‖weakDeriv P.l P.hl ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩‖ ^ 2) := by
  have hmem := (mem_opB2Domain_iff P U.1).mp U.2
  let u₁ : h1ZeroSubmodule P.l := ⟨U.1.u, hmem.u_mem⟩
  let v₁ : h1ZeroSubmodule P.l := ⟨U.1.v, hmem.v_mem⟩
  let s₁ : h1ZeroSubmodule P.l := ⟨U.1.s, hmem.s_mem⟩
  let w₁ : h1ZeroSubmodule P.l := ⟨U.1.w, hmem.w_mem⟩
  let θ₁ : h1ZeroSubmodule P.l := ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩
  let u_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₁.2) u₁⟩
  let s_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₂.2) s₁⟩
  let w_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₃.2) w₁⟩
  set n1 : ℝ := ‖fracPowLinear P.l P.hl (P.β₁ / 2) ⟨U.1.u, fracSubmodule_mono P.hl
    (by linarith [P.hβ₁.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hmem.u_mem)⟩‖ ^ 2
  set n2 : ℝ := ‖fracPowLinear P.l P.hl (P.β₂ / 2) ⟨U.1.s, fracSubmodule_mono P.hl
    (by linarith [P.hβ₂.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hmem.s_mem)⟩‖ ^ 2
  set n3 : ℝ := ‖fracPowLinear P.l P.hl (P.β₃ / 2) ⟨U.1.w, fracSubmodule_mono P.hl
    (by linarith [P.hβ₃.2]) ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge hmem.w_mem)⟩‖ ^ 2
  have hre_skew : ∀ (c : ℝ) (x y : L2Interval P.l),
      ((c : ℂ) * ⟪x, y⟫_ℂ - (c : ℂ) * ⟪y, x⟫_ℂ).re = 0 := fun c x y ↦ by
    rw [← inner_conj_symm x y, Complex.sub_re, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]; ring
  have hL1 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.phi_coupled_mem⟩ : h2DirichletSubmodule P.l),
      U.1.u⟫_ℂ = (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ, weakDeriv P.l P.hl u₁⟫_ℂ +
        (P.γ₁ : ℂ) * (n1 : ℂ) := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.φ u_neg u₁ ⟨_, hmem.phi_coupled_mem⟩ rfl,
      inner_weakDeriv_fracNegPow_self P.hl P.hβ₁ u₁]
  have hL2 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.psi_coupled_mem⟩ : h2DirichletSubmodule P.l),
      U.1.v⟫_ℂ = (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl v₁⟫_ℂ -
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.ψ θ₁ v₁ ⟨_, hmem.psi_coupled_mem⟩
      (a := P.b₁) (b := -P.δ) (by simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]; rfl),
      Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg]
  have hL3 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.y_coupled_mem⟩ : h2DirichletSubmodule P.l),
      U.1.s⟫_ℂ = (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y, weakDeriv P.l P.hl s₁⟫_ℂ +
        (P.γ₂ : ℂ) * (n2 : ℂ) := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.y s_neg s₁ ⟨_, hmem.y_coupled_mem⟩ rfl,
      inner_weakDeriv_fracNegPow_self P.hl P.hβ₂ s₁]
  have hL4 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.z_coupled_mem⟩ : h2DirichletSubmodule P.l),
      U.1.w⟫_ℂ = (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl w₁⟫_ℂ +
        (P.γ₃ : ℂ) * (n3 : ℂ) := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.z w_neg w₁ ⟨_, hmem.z_coupled_mem⟩ rfl,
      inner_weakDeriv_fracNegPow_self P.hl P.hβ₃ w₁]
  have hL5 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.theta_coupled_mem⟩ : h2DirichletSubmodule P.l),
      U.1.θ⟫_ℂ = (P.K : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) +
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl v₁, weakDeriv P.l P.hl θ₁⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl θ₁ v₁ θ₁ ⟨_, hmem.theta_coupled_mem⟩ rfl]; simp
  have hψu := inner_weakDeriv_left P.hl U.1.ψ u₁
  have hzw := inner_weakDeriv_left P.hl U.1.z s₁
  have hs1 : (P.ρ₁ : ℂ) * ⟪(opB2 P U).u, U.1.u⟫_ℂ =
      -(P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l),
          weakDeriv P.l P.hl u₁⟫_ℂ -
        (P.γ₁ : ℂ) * (n1 : ℂ) +
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.u⟫_ℂ := by
    rw [opB2_u]; simp only [inner_add_left, inner_sub_left, inner_smul_left, map_neg, map_div₀,
      map_inv₀, Complex.conj_ofReal]; rw [hL1, hψu]; field_simp [coe_pos_ne_zero P.hρ₁]; ring
  have hs2 : (P.ρ₂ : ℂ) * ⟪(opB2 P U).v, U.1.v⟫_ℂ =
      -(P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl v₁⟫_ℂ +
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ +
        (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l), U.1.v⟫_ℂ := by
    rw [opB2_v]; simp only [inner_add_left, inner_smul_left, map_neg, map_div₀, map_inv₀,
      Complex.conj_ofReal]; rw [hL2]; field_simp [coe_pos_ne_zero P.hρ₂]; ring
  have hs3 : (P.ρ₃ : ℂ) * ⟪(opB2 P U).s, U.1.s⟫_ℂ =
      -(P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l),
          weakDeriv P.l P.hl s₁⟫_ℂ -
        (P.γ₂ : ℂ) * (n2 : ℂ) -
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.s⟫_ℂ := by
    rw [opB2_s]; simp only [inner_sub_left, inner_smul_left, map_neg, map_div₀, map_inv₀,
      Complex.conj_ofReal]; rw [hL3, hzw]; field_simp [coe_pos_ne_zero P.hρ₃]; ring
  have hs4 : (P.ρ₄ : ℂ) * ⟪(opB2 P U).w, U.1.w⟫_ℂ =
      -(P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl w₁⟫_ℂ -
        (P.γ₃ : ℂ) * (n3 : ℂ) +
        (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l), U.1.w⟫_ℂ := by
    rw [opB2_w]; simp only [inner_add_left, inner_smul_left, map_neg, map_div₀, map_inv₀,
      Complex.conj_ofReal]; rw [hL4]; field_simp [coe_pos_ne_zero P.hρ₄]; ring
  have hs5 : (P.ρ₅ : ℂ) * ⟪(opB2 P U).θ, U.1.θ⟫_ℂ =
      -(P.K : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ) -
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl v₁, weakDeriv P.l P.hl θ₁⟫_ℂ := by
    rw [opB2_θ]; simp only [inner_smul_left, map_neg, map_inv₀, Complex.conj_ofReal]
    rw [hL5]; field_simp [coe_pos_ne_zero P.hρ₅]; ring
  have hsub_r : ∀ (k : ℝ) (a b c : L2Interval P.l),
      -(k : ℂ) * ⟪a, b⟫_ℂ + (k : ℂ) * ⟪a, c⟫_ℂ = -(k : ℂ) * ⟪a, b - c⟫_ℂ := fun k a b c ↦ by
    rw [inner_sub_right]; ring
  have hk1 := hsub_r P.κ₁ (weakDeriv P.l P.hl U.1.φ - U.1.ψ) (weakDeriv P.l P.hl u₁) v₁
  have hk2 := hsub_r P.κ₂ (weakDeriv P.l P.hl U.1.y - U.1.z) (weakDeriv P.l P.hl s₁) w₁
  have hj1 : (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - U.1.φ, U.1.u⟫_ℂ -
      (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - U.1.φ, U.1.s⟫_ℂ =
      -(P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - U.1.φ, (s₁ : L2Interval P.l) - u₁⟫_ℂ := by
    change (P.jmath : ℂ) * ⟪_, (u₁ : L2Interval P.l)⟫_ℂ -
      (P.jmath : ℂ) * ⟪_, (s₁ : L2Interval P.l)⟫_ℂ = _
    rw [inner_sub_right]; ring
  have hre_total : ⟪opB2 P U, (U : PhaseSpace2 P)⟫_ℂ =
      (((P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl v₁, weakDeriv P.l P.hl U.1.ψ⟫_ℂ -
          (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl v₁⟫_ℂ) +
        ((P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl w₁, weakDeriv P.l P.hl U.1.z⟫_ℂ -
          (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl w₁⟫_ℂ) +
        ((P.δ : ℂ) * ⟪weakDeriv P.l P.hl θ₁, weakDeriv P.l P.hl v₁⟫_ℂ -
          (P.δ : ℂ) * ⟪weakDeriv P.l P.hl v₁, weakDeriv P.l P.hl θ₁⟫_ℂ) +
        ((P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl u₁ - (v₁ : L2Interval P.l),
            weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l)⟫_ℂ -
          (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l),
            weakDeriv P.l P.hl u₁ - (v₁ : L2Interval P.l)⟫_ℂ) +
        ((P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl s₁ - (w₁ : L2Interval P.l),
            weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l)⟫_ℂ -
          (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l),
            weakDeriv P.l P.hl s₁ - (w₁ : L2Interval P.l)⟫_ℂ) +
        ((P.jmath : ℂ) * ⟪(s₁ : L2Interval P.l) - (u₁ : L2Interval P.l),
            (U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)⟫_ℂ -
          (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
            (s₁ : L2Interval P.l) - (u₁ : L2Interval P.l)⟫_ℂ)) -
      ((P.γ₁ : ℂ) * (n1 : ℂ) + (P.γ₂ : ℂ) * (n2 : ℂ) + (P.γ₃ : ℂ) * (n3 : ℂ) +
        (P.K : ℂ) * ((‖weakDeriv P.l P.hl θ₁‖ ^ 2 : ℝ) : ℂ)) := by
    rw [PhaseSpace2.inner_eq, hs1, hs2, hs3, hs4, hs5, show (opB2 P U).φ = u₁ from rfl,
      show (opB2 P U).ψ = v₁ from rfl, show (opB2 P U).y = s₁ from rfl,
      show (opB2 P U).z = w₁ from rfl]
    linear_combination hk1 + hk2 + hj1
  rw [hre_total, RCLike.re_to_complex, Complex.sub_re, Complex.add_re, Complex.add_re,
    Complex.add_re, Complex.add_re, Complex.add_re, hre_skew P.b₁ _ _, hre_skew P.b₂ _ _,
    hre_skew P.δ _ _, hre_skew P.κ₁ _ _, hre_skew P.κ₂ _ _, hre_skew P.jmath _ _]
  simp only [add_zero, zero_sub, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, neg_inj]
  rfl

/-- Dissipativity of `opB2 P` on `opB2Domain P`. -/
theorem dissipative_opB2 (P : NanotubeSystem2Coeffs) (U : opB2Domain P) :
    RCLike.re ⟪opB2 P U, (U : PhaseSpace2 P)⟫_ℂ ≤ 0 := by
  rw [re_inner_opB2_eq]
  exact neg_nonpos.mpr <|
    add_nonneg (add_nonneg (add_nonneg (mul_nonneg P.hγ₁.le (sq_nonneg _))
      (mul_nonneg P.hγ₂.le (sq_nonneg _))) (mul_nonneg P.hγ₃.le (sq_nonneg _)))
      (mul_nonneg P.hK.le (sq_nonneg _))

/-- Closed mechanical subspace of `PhaseSpace2 P` consisting of states with vanishing velocities
and temperature `(u, v, s, w, θ) = 0`. -/
def mechanicalSubspace2 (P : NanotubeSystem2Coeffs) : Submodule ℂ (PhaseSpace2 P) where
  carrier := {X : PhaseSpace2 P | X.u = 0 ∧ X.v = 0 ∧ X.s = 0 ∧ X.w = 0 ∧ X.θ = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  add_mem' ha hb := by
    simp [ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.1, hb.2.2.1, ha.2.2.2.1, hb.2.2.2.1,
      ha.2.2.2.2, hb.2.2.2.2]
  smul_mem' _ _ ha := by simp [ha.1, ha.2.1, ha.2.2.1, ha.2.2.2.1, ha.2.2.2.2]

/-- Definitional carrier of `mechanicalSubspace2 P`. -/
theorem mechanicalSubspace2_def (P : NanotubeSystem2Coeffs) :
    (mechanicalSubspace2 P : Set (PhaseSpace2 P)) =
      {X : PhaseSpace2 P | X.u = 0 ∧ X.v = 0 ∧ X.s = 0 ∧ X.w = 0 ∧ X.θ = 0} := by
  rfl

/-- Membership characterization for `mechanicalSubspace2 P`. -/
@[simp, grind =]
theorem mem_mechanicalSubspace2_iff (P : NanotubeSystem2Coeffs) (X : PhaseSpace2 P) :
    X ∈ mechanicalSubspace2 P ↔ X.u = 0 ∧ X.v = 0 ∧ X.s = 0 ∧ X.w = 0 ∧ X.θ = 0 := by
  rfl

private lemma isClosed_mechanicalSubspace2 (P : NanotubeSystem2Coeffs) :
    IsClosed (mechanicalSubspace2 P : Set (PhaseSpace2 P)) := by
  have hc : ∀ (f : PhaseSpace2 P →ₗ[ℂ] L2Interval P.l) (C : ℝ),
      (∀ X, ‖f X‖ ≤ C * ‖X‖) → Continuous f := fun f C hC ↦ (f.mkContinuous C hC).continuous
  refine (isClosed_eq (hc ⟨⟨PhaseSpace2.u, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _
    PhaseSpace2.norm_u_le) continuous_const).inter <|
    (isClosed_eq (hc ⟨⟨PhaseSpace2.v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _
      PhaseSpace2.norm_v_le) continuous_const).inter <|
    (isClosed_eq (hc ⟨⟨PhaseSpace2.s, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _
      PhaseSpace2.norm_s_le) continuous_const).inter <|
    (isClosed_eq (hc ⟨⟨PhaseSpace2.w, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _
      PhaseSpace2.norm_w_le) continuous_const).inter
    (isClosed_eq (hc ⟨⟨PhaseSpace2.θ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ _
      PhaseSpace2.norm_theta_le) continuous_const)

private lemma neg_opB2_injective (P : NanotubeSystem2Coeffs) :
    Function.Injective (fun U : (opB2 P).domain ↦ -opB2 P U) := by
  intro U₁ U₂ hneg
  suffices hsub : U₁ - U₂ = 0 from sub_eq_zero.mp hsub
  let U : opB2Domain P := U₁ - U₂
  have h0 : opB2 P U = 0 := by
    change opB2 P (U₁ - U₂) = 0; rw [(opB2 P).map_sub, sub_eq_zero]; exact neg_inj.mp hneg
  have hmem := (mem_opB2Domain_iff P U.1).mp U.2
  have hu : U.1.u = 0 := by
    simpa only [opB2_φ, PhaseSpace2.zero_φ, ZeroMemClass.coe_zero] using
      congrArg (fun X : PhaseSpace2 P ↦ (X.φ : L2Interval P.l)) h0
  have hv : U.1.v = 0 := by
    simpa only [opB2_ψ, PhaseSpace2.zero_ψ, ZeroMemClass.coe_zero] using
      congrArg (fun X : PhaseSpace2 P ↦ (X.ψ : L2Interval P.l)) h0
  have hs : U.1.s = 0 := by
    simpa only [opB2_y, PhaseSpace2.zero_y, ZeroMemClass.coe_zero] using
      congrArg (fun X : PhaseSpace2 P ↦ (X.y : L2Interval P.l)) h0
  have hw : U.1.w = 0 := by
    simpa only [opB2_z, PhaseSpace2.zero_z, ZeroMemClass.coe_zero] using
      congrArg (fun X : PhaseSpace2 P ↦ (X.z : L2Interval P.l)) h0
  have hθ_lap : dirichletLaplacian P.l P.hl
      (⟨_, hmem.theta_coupled_mem⟩ : h2DirichletSubmodule P.l) = 0 := by
    have hθ0 := congrArg PhaseSpace2.θ h0
    change (opB2 P U).θ = 0 at hθ0
    rw [opB2_θ] at hθ0
    exact (smul_eq_zero.mp hθ0).resolve_left
      (neg_ne_zero.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr P.hρ₅.ne')))
  have hθ_coup : (P.K : ℂ) • U.1.θ + (P.δ : ℂ) • U.1.v = 0 :=
    congrArg Subtype.val
      (dirichletLaplacian_injective P.hl (hθ_lap.trans (dirichletLaplacian P.l P.hl).map_zero.symm))
  have hθ : U.1.θ = 0 := by
    rw [hv, smul_zero, add_zero] at hθ_coup
    exact (smul_eq_zero.mp hθ_coup).resolve_left (Complex.ofReal_ne_zero.mpr P.hK.ne')
  let u_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₁.2) ⟨U.1.u, hmem.u_mem⟩⟩
  let s_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₂.2) ⟨U.1.s, hmem.s_mem⟩⟩
  let w_neg : h1ZeroSubmodule P.l :=
    ⟨_, fracNegPowCLM_mem_h1Zero_of_nonpos P.hl (sub_nonpos.mpr P.hβ₃.2) ⟨U.1.w, hmem.w_mem⟩⟩
  let θ₁ : h1ZeroSubmodule P.l := ⟨U.1.θ, theta_mem_h1Zero_of_mem_opB2Domain U.2⟩
  have hu0 : u_neg = 0 := Subtype.ext (by dsimp [u_neg]; rw [hu, map_zero])
  have hs0 : s_neg = 0 := Subtype.ext (by dsimp [s_neg]; rw [hs, map_zero])
  have hw0 : w_neg = 0 := Subtype.ext (by dsimp [w_neg]; rw [hw, map_zero])
  have hθ0 : θ₁ = 0 := Subtype.ext hθ
  have hp1 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.phi_coupled_mem⟩ : h2DirichletSubmodule P.l),
      (U.1.φ : L2Interval P.l)⟫_ℂ =
      (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ, weakDeriv P.l P.hl U.1.φ⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.φ u_neg U.1.φ ⟨_, hmem.phi_coupled_mem⟩ rfl,
      hu0, map_zero, inner_zero_left, mul_zero, add_zero]
  have hp2 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.psi_coupled_mem⟩ : h2DirichletSubmodule P.l),
      (U.1.ψ : L2Interval P.l)⟫_ℂ =
      (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl U.1.ψ⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.ψ θ₁ U.1.ψ ⟨_, hmem.psi_coupled_mem⟩
      (a := P.b₁) (b := -P.δ) (by simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]; rfl),
      hθ0, map_zero, inner_zero_left, mul_zero, add_zero]
  have hp3 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.y_coupled_mem⟩ : h2DirichletSubmodule P.l),
      (U.1.y : L2Interval P.l)⟫_ℂ =
      (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y, weakDeriv P.l P.hl U.1.y⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.y s_neg U.1.y ⟨_, hmem.y_coupled_mem⟩ rfl,
      hs0, map_zero, inner_zero_left, mul_zero, add_zero]
  have hp4 : ⟪dirichletLaplacian P.l P.hl (⟨_, hmem.z_coupled_mem⟩ : h2DirichletSubmodule P.l),
      (U.1.z : L2Interval P.l)⟫_ℂ =
      (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl U.1.z⟫_ℂ := by
    rw [inner_dirichletLaplacian_coupled_add P.hl U.1.z w_neg U.1.z ⟨_, hmem.z_coupled_mem⟩ rfl,
      hw0, map_zero, inner_zero_left, mul_zero, add_zero]
  have he1 : -(P.ρ₁ : ℂ) * ⟪(opB2 P U).u, (U.1.φ : L2Interval P.l)⟫_ℂ = 0 := by
    rw [congrArg PhaseSpace2.u h0, PhaseSpace2.zero_u, inner_zero_left, mul_zero]
  have he2 : -(P.ρ₂ : ℂ) * ⟪(opB2 P U).v, (U.1.ψ : L2Interval P.l)⟫_ℂ = 0 := by
    rw [congrArg PhaseSpace2.v h0, PhaseSpace2.zero_v, inner_zero_left, mul_zero]
  have he3 : -(P.ρ₃ : ℂ) * ⟪(opB2 P U).s, (U.1.y : L2Interval P.l)⟫_ℂ = 0 := by
    rw [congrArg PhaseSpace2.s h0, PhaseSpace2.zero_s, inner_zero_left, mul_zero]
  have he4 : -(P.ρ₄ : ℂ) * ⟪(opB2 P U).w, (U.1.z : L2Interval P.l)⟫_ℂ = 0 := by
    rw [congrArg PhaseSpace2.w h0, PhaseSpace2.zero_w, inner_zero_left, mul_zero]
  rw [opB2_u, inner_add_left, inner_sub_left] at he1
  simp only [inner_smul_left, map_neg, map_inv₀, map_div₀, Complex.conj_ofReal, hp1,
    inner_weakDeriv_left P.hl U.1.ψ U.1.φ] at he1
  rw [opB2_v, inner_add_left] at he2
  simp only [inner_smul_left, map_neg, map_inv₀, map_div₀, Complex.conj_ofReal, hp2] at he2
  rw [opB2_s, inner_sub_left, inner_sub_left] at he3
  simp only [inner_smul_left, map_neg, map_inv₀, map_div₀, Complex.conj_ofReal, hp3,
    inner_weakDeriv_left P.hl U.1.z U.1.y] at he3
  rw [opB2_w, inner_add_left] at he4
  simp only [inner_smul_left, map_neg, map_inv₀, map_div₀, Complex.conj_ofReal, hp4] at he4
  have hre : ‖(U : PhaseSpace2 P)‖ ^ 2 = 0 := by
    have hnorm_c : ((‖(U : PhaseSpace2 P)‖ ^ 2 : ℝ) : ℂ) = 0 := by
      have hid : ((‖(U : PhaseSpace2 P)‖ ^ 2 : ℝ) : ℂ) =
          ⟪(U : PhaseSpace2 P), (U : PhaseSpace2 P)⟫_ℂ := by simp
      rw [hid, PhaseSpace2.inner_eq, hu, hv, hs, hw, hθ]
      simp only [inner_zero_left, mul_zero, zero_add, add_zero]
      have ha : ∀ (k : ℝ) (x y : L2Interval P.l),
          (k : ℂ) * ⟪x - y, x - y⟫_ℂ = ((k : ℂ) * ⟪x, x⟫_ℂ - (k : ℂ) * ⟪y, x⟫_ℂ) -
            (k : ℂ) * ⟪x - y, y⟫_ℂ := fun k x y ↦ by rw [inner_sub_right, inner_sub_left]; ring
      rw [ha P.κ₁ _ _, ha P.κ₂ _ _, ha P.jmath _ _]
      have hja : (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l), (U.1.y : L2Interval P.l)⟫_ℂ -
          (P.jmath : ℂ) * ⟪(U.1.φ : L2Interval P.l), (U.1.y : L2Interval P.l)⟫_ℂ =
          (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l),
            (U.1.y : L2Interval P.l)⟫_ℂ := by rw [inner_sub_left]; ring
      field_simp [coe_pos_ne_zero P.hρ₁, coe_pos_ne_zero P.hρ₂, coe_pos_ne_zero P.hρ₃,
        coe_pos_ne_zero P.hρ₄] at he1 he2 he3 he4
      linear_combination he1 + he2 + he3 + he4 + hja
    exact Complex.ofReal_eq_zero.mp hnorm_c
  exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp hre))

private lemma exists_neg_opB2_eq (P : NanotubeSystem2Coeffs) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ F : PhaseSpace2 P,
      ∃ U : (opB2 P).domain, -opB2 P U = F ∧ ‖(U : PhaseSpace2 P)‖ ≤ M * ‖F‖ := by
  have : CompleteSpace (mechanicalSubspace2 P) := (isClosed_mechanicalSubspace2 P).completeSpace_coe
  let B : mechanicalSubspace2 P →L⋆[ℂ] mechanicalSubspace2 P →L[ℂ] ℂ := innerSL ℂ
  have hcoerc : IsCoerciveSesquilinear B 1 :=
    (isCoerciveSesquilinear_iff B 1).mpr ⟨zero_lt_one, fun V ↦ by
      rw [one_mul, innerSL_apply_apply, inner_self_eq_norm_sq]⟩
  let piL : ℝ := P.l / Real.pi
  let cu := (Real.sqrt P.ρ₁)⁻¹; let cv := (Real.sqrt P.ρ₂)⁻¹; let cs := (Real.sqrt P.ρ₃)⁻¹
  let cw := (Real.sqrt P.ρ₄)⁻¹; let cθ := (Real.sqrt P.ρ₅)⁻¹
  let cdψ := (Real.sqrt P.b₁)⁻¹; let cdz := (Real.sqrt P.b₂)⁻¹
  let cdφ := (Real.sqrt P.κ₁)⁻¹ + piL * cdψ; let cdy := (Real.sqrt P.κ₂)⁻¹ + piL * cdz
  let cψ := piL * cdψ; let cz := piL * cdz; let cφ := piL * cdφ; let cy := piL * cdy
  let cp₁ := ((Real.pi / P.l) ^ 2) ^ (P.β₁ - 1) * cdφ
  let cp₂ := ((Real.pi / P.l) ^ 2) ^ (P.β₂ - 1) * cdy
  let cp₃ := ((Real.pi / P.l) ^ 2) ^ (P.β₃ - 1) * cdz
  let Mℓ : ℝ := ‖(P.ρ₁ : ℂ)‖ * cu * cφ + ‖(P.γ₁ : ℂ)‖ * cp₁ * cdφ +
    ‖(P.ρ₂ : ℂ)‖ * cv * cψ + ‖(P.δ * P.ρ₅ / P.K : ℂ)‖ * cθ * cψ +
    ‖(P.δ ^ 2 / P.K : ℂ)‖ * cdψ * cdψ + ‖(P.ρ₃ : ℂ)‖ * cs * cy +
    ‖(P.γ₂ : ℂ)‖ * cp₂ * cdy + ‖(P.ρ₄ : ℂ)‖ * cw * cz + ‖(P.γ₃ : ℂ)‖ * cp₃ * cdz
  let cwθ : ℝ := ((Real.pi / P.l) ^ 2) ^ (-1 : ℝ) * P.ρ₅ * cθ
  let cθ₀ : ℝ := P.K⁻¹ * (cwθ + P.δ * cψ)
  let Mvel : ℝ := Real.sqrt (P.ρ₁ * cφ ^ 2 + P.ρ₂ * cψ ^ 2 + P.ρ₃ * cy ^ 2 +
    P.ρ₄ * cz ^ 2 + P.ρ₅ * cθ₀ ^ 2)
  have hMℓ : 0 ≤ Mℓ := by have hpi : 0 ≤ piL := (div_pos P.hl Real.pi_pos).le; positivity
  refine ⟨Mℓ + Mvel, add_nonneg hMℓ (Real.sqrt_nonneg _), fun F ↦ ?_⟩
  let p₁ := fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) (F.φ : L2Interval P.l)
  let p₂ := fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) (F.y : L2Interval P.l)
  let p₃ := fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) (F.z : L2Interval P.l)
  have hp₁ : p₁ ∈ h1ZeroSubmodule P.l := fracNegPowCLM_mem_h1Zero_of_nonpos P.hl _ F.φ
  have hp₂ : p₂ ∈ h1ZeroSubmodule P.l := fracNegPowCLM_mem_h1Zero_of_nonpos P.hl _ F.y
  have hp₃ : p₃ ∈ h1ZeroSubmodule P.l := fracNegPowCLM_mem_h1Zero_of_nonpos P.hl _ F.z
  let ℓ₀ : mechanicalSubspace2 P →ₗ[ℂ] ℂ :=
    { toFun := fun V ↦
        (P.ρ₁ : ℂ) * ⟪F.u, (V.1.φ : L2Interval P.l)⟫_ℂ +
        (P.γ₁ : ℂ) * ⟪weakDeriv P.l P.hl ⟨p₁, hp₁⟩, weakDeriv P.l P.hl V.1.φ⟫_ℂ +
        (P.ρ₂ : ℂ) * ⟪F.v, (V.1.ψ : L2Interval P.l)⟫_ℂ +
        (P.δ * P.ρ₅ / P.K : ℂ) * ⟪F.θ, (V.1.ψ : L2Interval P.l)⟫_ℂ +
        (P.δ ^ 2 / P.K : ℂ) * ⟪weakDeriv P.l P.hl F.ψ, weakDeriv P.l P.hl V.1.ψ⟫_ℂ +
        (P.ρ₃ : ℂ) * ⟪F.s, (V.1.y : L2Interval P.l)⟫_ℂ +
        (P.γ₂ : ℂ) * ⟪weakDeriv P.l P.hl ⟨p₂, hp₂⟩, weakDeriv P.l P.hl V.1.y⟫_ℂ +
        (P.ρ₄ : ℂ) * ⟪F.w, (V.1.z : L2Interval P.l)⟫_ℂ +
        (P.γ₃ : ℂ) * ⟪weakDeriv P.l P.hl ⟨p₃, hp₃⟩, weakDeriv P.l P.hl V.1.z⟫_ℂ
      map_add' := fun V W ↦ by
        simp only [Submodule.coe_add, PhaseSpace2.add_φ, PhaseSpace2.add_ψ, PhaseSpace2.add_y,
          PhaseSpace2.add_z, map_add, inner_add_right, mul_add]
        ring
      map_smul' := fun c V ↦ by
        simp only [SetLike.val_smul, PhaseSpace2.smul_φ, PhaseSpace2.smul_ψ, PhaseSpace2.smul_y,
          PhaseSpace2.smul_z, map_smul, inner_smul_right, RingHom.id_apply]
        ring }
  have hℓ_bd : ∀ V : mechanicalSubspace2 P, ‖ℓ₀ V‖ ≤ (Mℓ * ‖F‖) * ‖V‖ := fun V ↦ by
    have htm : ∀ (a : ℂ) {x y : L2Interval P.l} {cx cy : ℝ},
        ‖x‖ ≤ cx * ‖F‖ → ‖y‖ ≤ cy * ‖V.1‖ → ‖a * ⟪x, y⟫_ℂ‖ ≤ ‖a‖ * cx * cy * ‖F‖ * ‖V‖ :=
      fun a x y cx cy hx hy ↦ by
        have hVnorm : ‖V.1‖ = ‖V‖ := rfl
        calc ‖a * ⟪x, y⟫_ℂ‖ = ‖a‖ * ‖⟪x, y⟫_ℂ‖ := norm_mul _ _
          _ ≤ ‖a‖ * (‖x‖ * ‖y‖) :=
              mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
          _ ≤ ‖a‖ * ((cx * ‖F‖) * (cy * ‖V.1‖)) := mul_le_mul_of_nonneg_left
              (mul_le_mul hx hy (norm_nonneg _) (le_trans (norm_nonneg _) hx)) (norm_nonneg _)
          _ = ‖a‖ * cx * cy * ‖F‖ * ‖V‖ := by rw [hVnorm]; ring
    have hp1_bd : ‖weakDeriv P.l P.hl ⟨p₁, hp₁⟩‖ ≤ cp₁ * ‖F‖ :=
      (norm_weakDeriv_fracNegPow_le_of_nonpos P.hl _ F.φ).trans <| by
        simpa [cp₁, mul_assoc] using mul_le_mul_of_nonneg_left (PhaseSpace2.norm_weakDeriv_phi_le F)
          (Real.rpow_nonneg (sq_nonneg _) _)
    have hp2_bd : ‖weakDeriv P.l P.hl ⟨p₂, hp₂⟩‖ ≤ cp₂ * ‖F‖ :=
      (norm_weakDeriv_fracNegPow_le_of_nonpos P.hl _ F.y).trans <| by
        simpa [cp₂, mul_assoc] using mul_le_mul_of_nonneg_left (PhaseSpace2.norm_weakDeriv_y_le F)
          (Real.rpow_nonneg (sq_nonneg _) _)
    have hp3_bd : ‖weakDeriv P.l P.hl ⟨p₃, hp₃⟩‖ ≤ cp₃ * ‖F‖ :=
      (norm_weakDeriv_fracNegPow_le_of_nonpos P.hl _ F.z).trans <| by
        simpa [cp₃, mul_assoc] using mul_le_mul_of_nonneg_left (PhaseSpace2.norm_weakDeriv_z_le F)
          (Real.rpow_nonneg (sq_nonneg _) _)
    have h1 := htm (P.ρ₁ : ℂ) (PhaseSpace2.norm_u_le F) (PhaseSpace2.norm_phi_le V.1)
    have h2 := htm (P.γ₁ : ℂ) hp1_bd (PhaseSpace2.norm_weakDeriv_phi_le V.1)
    have h3 := htm (P.ρ₂ : ℂ) (PhaseSpace2.norm_v_le F) (PhaseSpace2.norm_psi_le V.1)
    have h4 :=
      htm (P.δ * P.ρ₅ / P.K : ℂ) (PhaseSpace2.norm_theta_le F) (PhaseSpace2.norm_psi_le V.1)
    have h5 := htm (P.δ ^ 2 / P.K : ℂ) (PhaseSpace2.norm_weakDeriv_psi_le F)
      (PhaseSpace2.norm_weakDeriv_psi_le V.1)
    have h6 := htm (P.ρ₃ : ℂ) (PhaseSpace2.norm_s_le F) (PhaseSpace2.norm_y_le V.1)
    have h7 := htm (P.γ₂ : ℂ) hp2_bd (PhaseSpace2.norm_weakDeriv_y_le V.1)
    have h8 := htm (P.ρ₄ : ℂ) (PhaseSpace2.norm_w_le F) (PhaseSpace2.norm_z_le V.1)
    have h9 := htm (P.γ₃ : ℂ) hp3_bd (PhaseSpace2.norm_weakDeriv_z_le V.1)
    have hadd9 : ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : ℂ,
        ‖a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈ + a₉‖ ≤
          ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ + ‖a₇‖ + ‖a₈‖ + ‖a₉‖ :=
      fun a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ ↦ by
        linarith [norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇ + a₈) a₉,
          norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆ + a₇) a₈,
          norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅ + a₆) a₇,
          norm_add_le (a₁ + a₂ + a₃ + a₄ + a₅) a₆, norm_add_le (a₁ + a₂ + a₃ + a₄) a₅,
          norm_add_le (a₁ + a₂ + a₃) a₄, norm_add_le (a₁ + a₂) a₃, norm_add_le a₁ a₂]
    calc ‖ℓ₀ V‖ ≤ _ := hadd9 _ _ _ _ _ _ _ _ _
      _ ≤ (Mℓ * ‖F‖) * ‖V‖ := by dsimp only [Mℓ]; linarith
  let ℓ : StrongDual ℂ (mechanicalSubspace2 P) := ℓ₀.mkContinuous (Mℓ * ‖F‖) hℓ_bd
  obtain ⟨U_mech, ⟨hU_var, hU_bd⟩, _⟩ := existsUnique_of_isCoerciveSesquilinear hcoerc ℓ
  have hℓ_norm : ‖U_mech‖ ≤ Mℓ * ‖F‖ :=
    hU_bd.trans <| by
      rw [inv_one, one_mul]
      exact LinearMap.mkContinuous_norm_le ℓ₀ (mul_nonneg hMℓ (norm_nonneg _)) hℓ_bd
  let wθ : L2Interval P.l := fracNegPowCLM P.l P.hl (by norm_num : (-1 : ℝ) ≤ 0) ((P.ρ₅ : ℂ) • F.θ)
  have hwθ_h2 : wθ ∈ h2DirichletSubmodule P.l := by
    dsimp only [wθ]
    rw [← fracSubmodule_one_eq_h2Dirichlet P.l P.hl, fracNegPowCLM_apply,
      fracPowLinear_mem_fracSubmodule_iff P.hl, show (1 : ℝ) + (-1 : ℝ) = 0 by norm_num,
      fracSubmodule_eq_top_of_nonpos _ _ le_rfl]
    exact Submodule.mem_top
  have hwθ_lap : dirichletLaplacian P.l P.hl (⟨wθ, hwθ_h2⟩ : h2DirichletSubmodule P.l) =
      (P.ρ₅ : ℂ) • F.θ := by
    refine (sineBasis P.l P.hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [sineBasis_repr_dirichletLaplacian P.hl ⟨wθ, hwθ_h2⟩ k]
    dsimp only [wθ]
    rw [sineBasis_repr_fracNegPowCLM P.l P.hl _ ((P.ρ₅ : ℂ) • F.θ) k, Real.rpow_neg_one,
      ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (dirichletEigval_pos P.hl k).ne',
      Complex.ofReal_one, one_mul]
  let wθ_h1 : h1ZeroSubmodule P.l := ⟨wθ, h2DirichletSubmodule_le_h1ZeroSubmodule P.l hwθ_h2⟩
  let θ₀ : L2Interval P.l := (P.K⁻¹ : ℂ) • (wθ + (P.δ : ℂ) • (F.ψ : L2Interval P.l))
  have hθ₀_h1 : θ₀ ∈ h1ZeroSubmodule P.l :=
    Submodule.smul_mem _ _ (Submodule.add_mem _ wθ_h1.2 (Submodule.smul_mem _ _ F.ψ.2))
  have hθ_coup : (P.K : ℂ) • θ₀ + (P.δ : ℂ) • (-(F.ψ : L2Interval P.l)) = wθ := by
    have hK : (P.K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hK.ne'
    dsimp only [θ₀]; rw [smul_smul, mul_inv_cancel₀ hK, one_smul, smul_neg]; abel
  have hθ_mem2 : (P.K : ℂ) • θ₀ + (P.δ : ℂ) • (-(F.ψ : L2Interval P.l)) ∈
      h2DirichletSubmodule P.l := hθ_coup ▸ hwθ_h2
  let hm := (mem_mechanicalSubspace2_iff P U_mech.1).mp U_mech.2
  let wφ : h1ZeroSubmodule P.l := (P.κ₁ : ℂ) • U_mech.1.φ - (P.γ₁ : ℂ) • ⟨p₁, hp₁⟩
  let wψ : h1ZeroSubmodule P.l := (P.b₁ : ℂ) • U_mech.1.ψ - (P.δ : ℂ) • ⟨θ₀, hθ₀_h1⟩
  let wy : h1ZeroSubmodule P.l := (P.κ₂ : ℂ) • U_mech.1.y - (P.γ₂ : ℂ) • ⟨p₂, hp₂⟩
  let wz : h1ZeroSubmodule P.l := (P.b₂ : ℂ) • U_mech.1.z - (P.γ₃ : ℂ) • ⟨p₃, hp₃⟩
  have hvar_φ : ∀ v : h1ZeroSubmodule P.l, ⟪weakDeriv P.l P.hl wφ, weakDeriv P.l P.hl v⟫_ℂ =
      ⟪-(P.κ₁ : ℂ) • weakDeriv P.l P.hl U_mech.1.ψ +
          (P.jmath : ℂ) • ((U_mech.1.y : L2Interval P.l) - U_mech.1.φ) + (P.ρ₁ : ℂ) • F.u,
        (v : L2Interval P.l)⟫_ℂ := fun v ↦ by
    have hv := hU_var ⟨⟨v, 0, 0, 0, 0, 0, 0, 0, 0⟩, by simp⟩
    simp only [B, innerSL_apply_apply, Submodule.coe_inner, PhaseSpace2.inner_eq, hm.1, hm.2.1,
      hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, inner_zero_right, mul_zero, zero_add, add_zero,
      ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_neg_right, ℓ,
      LinearMap.mkContinuous_apply, ℓ₀, LinearMap.coe_mk, AddHom.coe_mk] at hv
    rw [inner_sub_left, show ⟪(U_mech.1.ψ : L2Interval P.l), weakDeriv P.l P.hl v⟫_ℂ =
      -⟪weakDeriv P.l P.hl U_mech.1.ψ, (v : L2Interval P.l)⟫_ℂ from
      by rw [inner_weakDeriv_left P.hl U_mech.1.ψ v, neg_neg]] at hv
    have hw : weakDeriv P.l P.hl wφ = (P.κ₁ : ℂ) • weakDeriv P.l P.hl U_mech.1.φ -
        (P.γ₁ : ℂ) • weakDeriv P.l P.hl ⟨p₁, hp₁⟩ := by
      dsimp only [wφ]; rw [map_sub, map_smul, map_smul]
    rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_add_left,
      inner_smul_left, inner_smul_left, inner_smul_left, map_neg]
    simp_rw [Complex.conj_ofReal]; linear_combination hv
  have hvar_ψ : ∀ v : h1ZeroSubmodule P.l, ⟪weakDeriv P.l P.hl wψ, weakDeriv P.l P.hl v⟫_ℂ =
      ⟪(P.κ₁ : ℂ) • (weakDeriv P.l P.hl U_mech.1.φ - U_mech.1.ψ) + (P.ρ₂ : ℂ) • F.v,
        (v : L2Interval P.l)⟫_ℂ := fun v ↦ by
    have hv := hU_var ⟨⟨0, 0, v, 0, 0, 0, 0, 0, 0⟩, by simp⟩
    simp only [B, innerSL_apply_apply, Submodule.coe_inner, PhaseSpace2.inner_eq, hm.1, hm.2.1,
      hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, inner_zero_right, mul_zero, zero_add, add_zero,
      ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_neg_right, ℓ,
      LinearMap.mkContinuous_apply, ℓ₀, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hwθ_pair : ⟪weakDeriv P.l P.hl wθ_h1, weakDeriv P.l P.hl v⟫_ℂ =
        (P.ρ₅ : ℂ) * ⟪F.θ, (v : L2Interval P.l)⟫_ℂ := by
      rw [← inner_dirichletLaplacian_left P.hl ⟨wθ, hwθ_h2⟩ v, hwθ_lap, inner_smul_left,
        Complex.conj_ofReal]
    have hθ₀_wd : weakDeriv P.l P.hl ⟨θ₀, hθ₀_h1⟩ =
        (P.K⁻¹ : ℂ) • (weakDeriv P.l P.hl wθ_h1 + (P.δ : ℂ) • weakDeriv P.l P.hl F.ψ) := by
      have heq : (⟨θ₀, hθ₀_h1⟩ : h1ZeroSubmodule P.l) = (P.K⁻¹ : ℂ) • (wθ_h1 + (P.δ : ℂ) • F.ψ) :=
        Subtype.ext rfl
      rw [heq, map_smul, map_add, map_smul]
    have hw : weakDeriv P.l P.hl wψ = (P.b₁ : ℂ) • weakDeriv P.l P.hl U_mech.1.ψ -
        (P.δ : ℂ) • weakDeriv P.l P.hl ⟨θ₀, hθ₀_h1⟩ := by
      dsimp only [wψ]; rw [map_sub, map_smul, map_smul]
    rw [hw, hθ₀_wd, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
      inner_add_left, inner_smul_left, map_inv₀]
    simp_rw [Complex.conj_ofReal]
    rw [hwθ_pair, inner_add_left, inner_smul_left, inner_smul_left]
    simp_rw [Complex.conj_ofReal]
    have hm1 : (P.δ : ℂ) * ((P.K : ℂ)⁻¹ * ((P.ρ₅ : ℂ) * ⟪F.θ, (v : L2Interval P.l)⟫_ℂ)) =
        (P.δ * P.ρ₅ / P.K : ℂ) * ⟪F.θ, (v : L2Interval P.l)⟫_ℂ := by ring
    have hm2 : (P.δ : ℂ) * ((P.K : ℂ)⁻¹ * ((P.δ : ℂ) *
        ⟪weakDeriv P.l P.hl F.ψ, weakDeriv P.l P.hl v⟫_ℂ)) =
        (P.δ ^ 2 / P.K : ℂ) * ⟪weakDeriv P.l P.hl F.ψ, weakDeriv P.l P.hl v⟫_ℂ := by
      ring
    linear_combination hv - hm1 - hm2
  have hvar_y : ∀ v : h1ZeroSubmodule P.l, ⟪weakDeriv P.l P.hl wy, weakDeriv P.l P.hl v⟫_ℂ =
      ⟪-(P.κ₂ : ℂ) • weakDeriv P.l P.hl U_mech.1.z -
          (P.jmath : ℂ) • ((U_mech.1.y : L2Interval P.l) - U_mech.1.φ) + (P.ρ₃ : ℂ) • F.s,
        (v : L2Interval P.l)⟫_ℂ := fun v ↦ by
    have hv := hU_var ⟨⟨0, 0, 0, 0, v, 0, 0, 0, 0⟩, by simp⟩
    simp only [B, innerSL_apply_apply, Submodule.coe_inner, PhaseSpace2.inner_eq, hm.1, hm.2.1,
      hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, inner_zero_right, mul_zero, zero_add, add_zero,
      ZeroMemClass.coe_zero, map_zero, sub_zero, ℓ, LinearMap.mkContinuous_apply, ℓ₀,
      LinearMap.coe_mk, AddHom.coe_mk] at hv
    rw [inner_sub_left, show ⟪(U_mech.1.z : L2Interval P.l), weakDeriv P.l P.hl v⟫_ℂ =
      -⟪weakDeriv P.l P.hl U_mech.1.z, (v : L2Interval P.l)⟫_ℂ from
      by rw [inner_weakDeriv_left P.hl U_mech.1.z v, neg_neg]] at hv
    have hw : weakDeriv P.l P.hl wy = (P.κ₂ : ℂ) • weakDeriv P.l P.hl U_mech.1.y -
        (P.γ₂ : ℂ) • weakDeriv P.l P.hl ⟨p₂, hp₂⟩ := by
      dsimp only [wy]; rw [map_sub, map_smul, map_smul]
    rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_sub_left,
      inner_smul_left, inner_smul_left, inner_smul_left, map_neg]
    simp_rw [Complex.conj_ofReal]; linear_combination hv
  have hvar_z : ∀ v : h1ZeroSubmodule P.l, ⟪weakDeriv P.l P.hl wz, weakDeriv P.l P.hl v⟫_ℂ =
      ⟪(P.κ₂ : ℂ) • (weakDeriv P.l P.hl U_mech.1.y - U_mech.1.z) + (P.ρ₄ : ℂ) • F.w,
        (v : L2Interval P.l)⟫_ℂ := fun v ↦ by
    have hv := hU_var ⟨⟨0, 0, 0, 0, 0, 0, v, 0, 0⟩, by simp⟩
    simp only [B, innerSL_apply_apply, Submodule.coe_inner, PhaseSpace2.inner_eq, hm.1, hm.2.1,
      hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2, inner_zero_right, mul_zero, zero_add, add_zero,
      ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_neg_right, ℓ,
      LinearMap.mkContinuous_apply, ℓ₀, LinearMap.coe_mk, AddHom.coe_mk] at hv
    have hw : weakDeriv P.l P.hl wz = (P.b₂ : ℂ) • weakDeriv P.l P.hl U_mech.1.z -
        (P.γ₃ : ℂ) • weakDeriv P.l P.hl ⟨p₃, hp₃⟩ := by
      dsimp only [wz]; rw [map_sub, map_smul, map_smul]
    rw [hw, inner_sub_left, inner_smul_left, inner_smul_left, inner_add_left, inner_smul_left,
      inner_smul_left]
    simp_rw [Complex.conj_ofReal]; linear_combination hv
  obtain ⟨hwφ2, hAwφ⟩ := h2Dirichlet_elliptic_regularity P.hl wφ _ hvar_φ
  obtain ⟨hwψ2, hAwψ⟩ := h2Dirichlet_elliptic_regularity P.hl wψ _ hvar_ψ
  obtain ⟨hwy2, hAwy⟩ := h2Dirichlet_elliptic_regularity P.hl wy _ hvar_y
  obtain ⟨hwz2, hAwz⟩ := h2Dirichlet_elliptic_regularity P.hl wz _ hvar_z
  let U₀ : PhaseSpace2 P := ⟨U_mech.1.φ, -(F.φ : L2Interval P.l), U_mech.1.ψ,
    -(F.ψ : L2Interval P.l), U_mech.1.y, -(F.y : L2Interval P.l), U_mech.1.z,
    -(F.z : L2Interval P.l), θ₀⟩
  have hcφ : (P.κ₁ : ℂ) • (U₀.φ : L2Interval P.l) +
      (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₁.2) U₀.u = wφ := by
    dsimp only [U₀, wφ]; simp only [map_neg, smul_neg, sub_eq_add_neg]; rfl
  have hcψ : (P.b₁ : ℂ) • (U₀.ψ : L2Interval P.l) - (P.δ : ℂ) • U₀.θ = wψ := rfl
  have hcy : (P.κ₂ : ℂ) • (U₀.y : L2Interval P.l) +
      (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₂.2) U₀.s = wy := by
    dsimp only [U₀, wy]; simp only [map_neg, smul_neg, sub_eq_add_neg]; rfl
  have hcz : (P.b₂ : ℂ) • (U₀.z : L2Interval P.l) +
      (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hβ₃.2) U₀.w = wz := by
    dsimp only [U₀, wz]; simp only [map_neg, smul_neg, sub_eq_add_neg]; rfl
  have hU₀_mem : U₀ ∈ opB2Domain P := (mem_opB2Domain_iff P U₀).mpr
    ⟨⟨Submodule.neg_mem _ F.φ.2, Submodule.neg_mem _ F.ψ.2, Submodule.neg_mem _ F.y.2,
      Submodule.neg_mem _ F.z.2⟩, hcφ ▸ hwφ2, hcψ ▸ hwψ2, hcy ▸ hwy2, hcz ▸ hwz2, hθ_mem2⟩
  let U_dom : opB2Domain P := ⟨U₀, hU₀_mem⟩
  refine ⟨U_dom, ?_, ?_⟩
  · have hD_congr : ∀ {a b : L2Interval P.l} (ha : a ∈ h2DirichletSubmodule P.l)
        (hb : b ∈ h2DirichletSubmodule P.l), a = b →
        dirichletLaplacian P.l P.hl (⟨a, ha⟩ : h2DirichletSubmodule P.l) =
          dirichletLaplacian P.l P.hl (⟨b, hb⟩ : h2DirichletSubmodule P.l) :=
      fun ha hb hab ↦ congrArg (dirichletLaplacianLinearMap P.l P.hl) (Subtype.ext hab)
    ext : 1
    · exact neg_neg _
    · change -(opB2 P U_dom).u = F.u; rw [opB2_u, hD_congr _ hwφ2 hcφ, hAwφ]
      simp only [U_dom, U₀, smul_add, smul_smul, div_eq_mul_inv]
      field_simp [coe_pos_ne_zero P.hρ₁]; module
    · exact neg_neg _
    · change -(opB2 P U_dom).v = F.v; rw [opB2_v, hD_congr _ hwψ2 hcψ, hAwψ]
      simp only [U_dom, U₀, smul_add, smul_smul, div_eq_mul_inv]
      field_simp [coe_pos_ne_zero P.hρ₂]; module
    · exact neg_neg _
    · change -(opB2 P U_dom).s = F.s; rw [opB2_s, hD_congr _ hwy2 hcy, hAwy]
      simp only [U_dom, U₀, smul_add, smul_sub, smul_smul, div_eq_mul_inv]
      field_simp [coe_pos_ne_zero P.hρ₃]; module
    · exact neg_neg _
    · change -(opB2 P U_dom).w = F.w; rw [opB2_w, hD_congr _ hwz2 hcz, hAwz]
      simp only [U_dom, U₀, smul_add, smul_smul, div_eq_mul_inv]
      field_simp [coe_pos_ne_zero P.hρ₄]; module
    · change -(opB2 P U_dom).θ = F.θ
      rw [opB2_θ, hD_congr _ hwθ_h2 hθ_coup, hwθ_lap, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ (coe_pos_ne_zero P.hρ₅), one_smul]
  · let Uvel : PhaseSpace2 P := ⟨0, -(F.φ : L2Interval P.l), 0, -(F.ψ : L2Interval P.l),
      0, -(F.y : L2Interval P.l), 0, -(F.z : L2Interval P.l), θ₀⟩
    have hsplit : U₀ = U_mech.1 + Uvel := by
      ext : 1 <;> simp [U₀, Uvel, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]
    have hwθ_bd : ‖wθ‖ ≤ cwθ * ‖F‖ := by
      calc ‖wθ‖ ≤ ‖fracNegPowCLM P.l P.hl (by norm_num : (-1 : ℝ) ≤ 0)‖ *
            ‖(P.ρ₅ : ℂ) • F.θ‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((Real.pi / P.l) ^ 2) ^ (-1 : ℝ) * (P.ρ₅ * (cθ * ‖F‖)) := by
            refine mul_le_mul (norm_fracNegPowCLM_le P.l P.hl (by norm_num : (-1 : ℝ) ≤ 0)) ?_
              (norm_nonneg _) (Real.rpow_nonneg (sq_nonneg _) _)
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg P.hρ₅.le]
            exact mul_le_mul_of_nonneg_left (PhaseSpace2.norm_theta_le F) P.hρ₅.le
        _ = cwθ * ‖F‖ := by dsimp only [cwθ]; ring
    have hθ₀_bd : ‖θ₀‖ ≤ cθ₀ * ‖F‖ := by
      calc ‖θ₀‖ = P.K⁻¹ * ‖wθ + (P.δ : ℂ) • (F.ψ : L2Interval P.l)‖ := by
            dsimp only [θ₀]
            rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg P.hK.le]
        _ ≤ P.K⁻¹ * (‖wθ‖ + P.δ * ‖(F.ψ : L2Interval P.l)‖) := by
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (inv_nonneg.mpr P.hK.le)
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg P.hδ.le]
        _ ≤ P.K⁻¹ * (cwθ * ‖F‖ + P.δ * (cψ * ‖F‖)) := mul_le_mul_of_nonneg_left
            (add_le_add hwθ_bd (mul_le_mul_of_nonneg_left (PhaseSpace2.norm_psi_le F) P.hδ.le))
            (inv_nonneg.mpr P.hK.le)
        _ = cθ₀ * ‖F‖ := by dsimp only [cθ₀]; ring
    have hUvel_bd : ‖Uvel‖ ≤ Mvel * ‖F‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [PhaseSpace2.norm_sq_eq Uvel, mul_pow, Real.sq_sqrt (by positivity [P.hρ₁.le, P.hρ₂.le,
        P.hρ₃.le, P.hρ₄.le, P.hρ₅.le])]
      dsimp only [Uvel]
      simp only [map_zero, norm_zero, ZeroMemClass.coe_zero, sub_zero, norm_neg, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
      have hsq : ∀ {a c : ℝ} {x : L2Interval P.l}, 0 ≤ a → ‖x‖ ≤ c * ‖F‖ →
          a * ‖x‖ ^ 2 ≤ a * c ^ 2 * ‖F‖ ^ 2 := fun {a c} {x} ha hx ↦ by
        have h1 : ‖x‖ ^ 2 ≤ (c * ‖F‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (le_trans (norm_nonneg _) hx)).mpr hx
        linarith [mul_le_mul_of_nonneg_left h1 ha, show (c * ‖F‖) ^ 2 = c ^ 2 * ‖F‖ ^ 2 by ring]
      linarith [hsq P.hρ₁.le (PhaseSpace2.norm_phi_le F), hsq P.hρ₂.le (PhaseSpace2.norm_psi_le F),
        hsq P.hρ₃.le (PhaseSpace2.norm_y_le F), hsq P.hρ₄.le (PhaseSpace2.norm_z_le F),
        hsq P.hρ₅.le hθ₀_bd]
    calc ‖(U_dom : PhaseSpace2 P)‖ = ‖U_mech.1 + Uvel‖ := by rw [← hsplit]
      _ ≤ ‖U_mech.1‖ + ‖Uvel‖ := norm_add_le _ _
      _ ≤ Mℓ * ‖F‖ + Mvel * ‖F‖ := add_le_add hℓ_norm hUvel_bd
      _ = (Mℓ + Mvel) * ‖F‖ := by ring

/-- Zero belongs to the resolvent set of `opB2 P` (`0 ∈ ρ(B₂)`). -/
theorem zero_mem_resolventSet_opB2 (P : NanotubeSystem2Coeffs) :
    (0 : ℂ) ∈ (opB2 P).resolventSet := by
  obtain ⟨M, _, hEx⟩ := exists_neg_opB2_eq P
  have huniq : ∀ {U₁ U₂ : (opB2 P).domain}, -opB2 P U₁ = -opB2 P U₂ → U₁ = U₂ :=
    fun h ↦ neg_opB2_injective P h
  let R₀ : PhaseSpace2 P → PhaseSpace2 P := fun F ↦ ((hEx F).choose : PhaseSpace2 P)
  have hR₀_eq : ∀ F, -opB2 P (hEx F).choose = F := fun F ↦ (hEx F).choose_spec.1
  let Rlin : PhaseSpace2 P →ₗ[ℂ] PhaseSpace2 P :=
    { toFun := R₀
      map_add' := fun F₁ F₂ ↦ congrArg Subtype.val <| huniq
        (U₁ := (hEx (F₁ + F₂)).choose) (U₂ := (hEx F₁).choose + (hEx F₂).choose)
        (by rw [hR₀_eq, (opB2 P).map_add, neg_add, hR₀_eq, hR₀_eq])
      map_smul' := fun c F ↦ congrArg Subtype.val <| huniq
        (U₁ := (hEx (c • F)).choose) (U₂ := c • (hEx F).choose)
        (by rw [hR₀_eq, (opB2 P).map_smul, ← smul_neg, hR₀_eq]) }
  let R : PhaseSpace2 P →L[ℂ] PhaseSpace2 P := Rlin.mkContinuous M fun F ↦ (hEx F).choose_spec.2
  refine LinearPMap.IsResolventAt.mem_resolventSet (R := R)
    ⟨fun F ↦ (hEx F).choose.2, fun F ↦ ?_, fun U ↦ ?_⟩
  · change (0 : ℂ) • R F - opB2 P ⟨R F, (hEx F).choose.2⟩ = F
    rw [zero_smul, zero_sub,
      show (⟨R F, (hEx F).choose.2⟩ : (opB2 P).domain) = (hEx F).choose from Subtype.ext rfl]
    exact hR₀_eq F
  · change R ((0 : ℂ) • (U : PhaseSpace2 P) - opB2 P U) = (U : PhaseSpace2 P)
    rw [zero_smul, zero_sub]
    exact congrArg Subtype.val (huniq (hR₀_eq (-opB2 P U)))

/-- Unique complex-linear contraction $C_0$-semigroup `S₂(t)` generated by `opB2 P` on
`PhaseSpace2 P`. -/
def semigroup2 (P : NanotubeSystem2Coeffs) : ContractionSemigroup (PhaseSpace2 P) :=
  (tLiuZ_real (opB2 P) (dense_opB2_domain P) (dissipative_opB2 P)
    (zero_mem_resolventSet_opB2 P)).choose

/-- Real generator identification `(semigroup2 P).generator = (opB2 P).restrictScalars ℝ`. -/
theorem semigroup2_generator_restrictScalars (P : NanotubeSystem2Coeffs) :
    (semigroup2 P).toStronglyContinuousSemigroup.generator = (opB2 P).restrictScalars ℝ :=
  (tLiuZ_real (opB2 P) (dense_opB2_domain P) (dissipative_opB2 P)
    (zero_mem_resolventSet_opB2 P)).choose_spec.1

/-- `semigroup2 P` is a complex-linear $C_0$-semigroup on `PhaseSpace2 P`. -/
theorem semigroup2_isComplexLinear (P : NanotubeSystem2Coeffs) :
    (semigroup2 P).toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_of_generator_eq_restrictScalars _
    (semigroup2_generator_restrictScalars P)

/-- Complex generator identification `(semigroup2 P).complexGenerator = opB2 P`. -/
theorem semigroup2_complexGenerator (P : NanotubeSystem2Coeffs) :
    (semigroup2 P).toStronglyContinuousSemigroup.complexGenerator
      (semigroup2_isComplexLinear P) = opB2 P :=
  StronglyContinuousSemigroup.complexGenerator_eq_of_generator_eq_restrictScalars _ _
    (semigroup2_generator_restrictScalars P)

/-- Mild well-posedness, classical solvability, and higher regularity for System 02: every
initial datum `U₀ : PhaseSpace2 P` yields a unique mild solution in `C([0, ∞), H₂)`, and every
`U₀ ∈ (opB2 P).domainPow k` yields a `C^{k - j}([0, ∞), D(B₂^j))` orbit for all `j ≤ k` that
is a classical solution when `1 ≤ k`. -/
theorem system2_mild_and_classical_regularity (P : NanotubeSystem2Coeffs) :
    (∀ U₀ : PhaseSpace2 P,
      IsMildSolution (semigroup2 P).toStronglyContinuousSemigroup.generator U₀
          (fun t : ℝ ↦ (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀) ∧
        ContinuousOn
          (fun t : ℝ ↦ (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀)
          (Set.Ici 0) ∧
        ∀ V : ℝ → PhaseSpace2 P,
          IsMildSolution (semigroup2 P).toStronglyContinuousSemigroup.generator U₀ V →
            Set.EqOn V
              (fun t : ℝ ↦ (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀)
              (Set.Ici 0)) ∧
      (∀ (k : ℕ) (U₀ : PhaseSpace2 P), U₀ ∈ (opB2 P).domainPow k →
        (∀ t : ℝ, 0 ≤ t → ∀ j ≤ k,
          (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀ ∈
            (opB2 P).domainPow j) ∧
        (∀ j ≤ k, ∀ r ≤ j, ∀ (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
          (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀ ∈
            (opB2 P).domainPow r),
          ContDiffOn ℝ ((k - j : ℕ) : WithTop ℕ∞)
            (fun t : ℝ ↦ if ht : t ∈ Set.Ici (0 : ℝ) then
              (opB2 P).pow r
                ⟨(semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀,
                  by rw [LinearPMap.pow_domain]; exact hmem t ht⟩ else 0)
            (Set.Ici 0)) ∧
        (1 ≤ k →
          IsClassicalSolution (semigroup2 P).toStronglyContinuousSemigroup.generator U₀
            (fun t : ℝ ↦ (semigroup2 P).toStronglyContinuousSemigroup.realOperator t U₀))) := by
  refine ⟨fun U₀ ↦ cauchyProblem_mild_unique _ U₀, fun k U₀ hU₀ ↦ ?_⟩
  obtain ⟨hdom, hsmooth⟩ := cauchyProblem_classical_higher_regularity_complex
    (semigroup2 P).toStronglyContinuousSemigroup (semigroup2_generator_restrictScalars P) hU₀
  have hU₀_real : U₀ ∈ (semigroup2 P).toStronglyContinuousSemigroup.generator.domainPow k := by
    rw [semigroup2_generator_restrictScalars P]
    exact (mem_domainPow_restrictScalars_iff (opB2 P) k U₀).mpr hU₀
  exact ⟨hdom, hsmooth, (cauchyProblem_classical_higher_regularity _ hU₀_real).2.2⟩

end WellPosedness2

end Papers.arxiv_2309_04906
