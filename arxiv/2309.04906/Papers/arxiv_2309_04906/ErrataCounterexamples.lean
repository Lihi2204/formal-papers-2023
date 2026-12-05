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

public import Papers.arxiv_2309_04906.System1WellPosed
public import Papers.arxiv_2309_04906.System2WellPosed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Genuine-Carrier Counterexamples to Source Discrepancies (`arXiv:2309.04906v1`)

This module formalizes four genuine-carrier counterexamples disproving the literal statements of
four discrepancies in `DWCNTsFredy.tex` (`arXiv:2309.04906v1`) under standard Lean axioms:

1. **Erratum 1 (`DWCNTsFredy.tex:389, 682, 686`)**:
   * `paperNormSq1_ne_norm_sq` and `paperNormSq2_ne_norm_sq` refute the literal norm-squared
     formulas `\eqref{NORM}` and `\eqref{NORM2}` where $\rho_3$ and $\rho_4$ are swapped.
   * `wrong_system2_inner_breaks_dissipativity` constructs a genuine domain element
     $U \in \mathfrak{D}(\mathbb{B}_2)$ for $\delta = 2$ where the literal L682 inner product
     (carrying $\rho_5 \delta \langle \theta_1, \theta_2 \rangle$) yields
     $\mathrm{Re}\langle \mathbb{B}_2 U, U \rangle_{\mathrm{L682}} > 0$, breaking dissipativity.
2. **Erratum 2 (`DWCNTsFredy.tex:393–397, 690–694`)**:
   * `naive_decoupled_domain2_not_surjective` exhibits $F \in \mathbb{H}_2$ whose unique
     $-\mathbb{B}_2 U = F$ solution (guaranteed by `zero_mem_resolventSet_opB2`) cannot satisfy
     the separate condition $\theta \in \mathfrak{D}(A)$ of `\eqref{dominioB2}`.
   * `naive_decoupled_domain1_not_surjective` exhibits $F \in \mathbb{H}_1$ at $\tau_1 = 1$ whose
     unique $-\mathbb{B}_1 U = F$ solution (guaranteed by `zero_mem_resolventSet_opB1`) cannot
     satisfy $\varphi \in \mathfrak{D}(A)$ from `\eqref{dominioB}`.
   * `h3_inter_h1Zero_not_h2_laplacian` shows that $\theta(x) = x^2(1 - x)$ lies in
     $C^\infty(\mathbb{R}) \cap H_0^1(0, 1) \subseteq H^3(0, 1) \cap H_0^1(0, 1)$ and
     $\mathfrak{D}(A)$, yet $A\theta \notin H_0^1(0, 1)$ and $\theta \notin \mathfrak{D}(A^{3/2})$.
3. **Erratum 3 (`DWCNTsFredy.tex:1315, 1364`)**:
   * `norm_fracNegPow_half_weakDeriv_lt_of_first_mode` proves that for the first Dirichlet sine
     mode $\psi = e_0$, $\|A^{-1/2} \psi_x\| \le \frac{1}{2} \|\psi\| < \|\psi\|$, refuting the
     claimed identity $\|A^{-1/2} \psi_x\| = \|\psi\|$.
4. **Erratum 4 (`DWCNTsFredy.tex:1440`)**:
   * `paper_eq01ParaA12z_false` proves that the literal estimate `\eqref{Eq01ParaA12z}` (written
     with $\beta_2$ in place of $\beta_3$) fails along a single-mode family $U_k$ whenever
     $\beta_2 = 1$ and $\beta_3 = 0$.

## Main declarations

* `Papers.«arxiv-2309.04906».paperNormSq1`, `paperNormSq1_ne_norm_sq_of_ne`,
  `paperNormSq1_ne_norm_sq`
* `Papers.«arxiv-2309.04906».paperNormSq2`, `paperNormSq2_ne_norm_sq_of_ne`,
  `paperNormSq2_ne_norm_sq`
* `Papers.«arxiv-2309.04906».wrongInner2`, `wrong_system2_inner_breaks_dissipativity`
* `Papers.«arxiv-2309.04906».naive_decoupled_domain2_not_surjective`
* `Papers.«arxiv-2309.04906».naive_decoupled_domain1_not_surjective`
* `Papers.«arxiv-2309.04906».cubicBoundaryFun`, `cubicBoundaryL2`,
  `h3_inter_h1Zero_not_h2_laplacian`, `cubicBoundaryL2_not_mem_three_halves`
* `Papers.«arxiv-2309.04906».norm_fracNegPow_half_weakDeriv_le_half_of_first_mode`,
  `norm_fracNegPow_half_weakDeriv_lt_of_first_mode`
* `Papers.«arxiv-2309.04906».erratum4Coeffs`, `paper_eq01ParaA12z_false_of_coeffs`,
  `paper_eq01ParaA12z_false`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), lines 389, 393–397, 682, 686, 690–694, 1315, 1364,
  and 1440.

## Formalization notes

* Formal counterexamples witnessing all four source discrepancies listed above.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology intervalIntegral
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real

namespace Papers.arxiv_2309_04906

/-! ### 1. Shared Parameter Witnesses and Spectral Helpers -/

section Helpers

private def mkCoeffs1 (ρ₃ ρ₄ τ₁ : ℝ) (hρ₃ : 0 < ρ₃) (hρ₄ : 0 < ρ₄)
    (hτ₁ : τ₁ ∈ Set.Icc 0 1) : NanotubeSystem1Coeffs where
  l := 1
  ρ₁ := 1
  ρ₂ := 1
  ρ₃ := ρ₃
  ρ₄ := ρ₄
  ρ₅ := 1
  κ₁ := 1
  κ₂ := 1
  b₁ := 1
  b₂ := 1
  jmath := 1
  γ₁ := 1
  γ₂ := 1
  γ₃ := 1
  K := 1
  δ := 1
  hl := zero_lt_one
  hρ₁ := zero_lt_one
  hρ₂ := zero_lt_one
  hρ₃ := hρ₃
  hρ₄ := hρ₄
  hρ₅ := zero_lt_one
  hκ₁ := zero_lt_one
  hκ₂ := zero_lt_one
  hb₁ := zero_lt_one
  hb₂ := zero_lt_one
  hjmath := zero_lt_one
  hγ₁ := zero_lt_one
  hγ₂ := zero_lt_one
  hγ₃ := zero_lt_one
  hK := zero_lt_one
  hδ := zero_lt_one
  β := 1
  τ₁ := τ₁
  τ₂ := 1 / 2
  τ₃ := 1 / 2
  hβ := zero_lt_one
  hτ₁ := hτ₁
  hτ₂ := ⟨by norm_num, by norm_num⟩
  hτ₃ := ⟨by norm_num, by norm_num⟩

private def mkCoeffs2 (ρ₃ ρ₄ δ β₁ β₂ β₃ : ℝ) (hρ₃ : 0 < ρ₃) (hρ₄ : 0 < ρ₄) (hδ : 0 < δ)
    (hβ₁ : β₁ ∈ Set.Icc 0 1) (hβ₂ : β₂ ∈ Set.Icc 0 1) (hβ₃ : β₃ ∈ Set.Icc 0 1) :
    NanotubeSystem2Coeffs where
  l := 1
  ρ₁ := 1
  ρ₂ := 1
  ρ₃ := ρ₃
  ρ₄ := ρ₄
  ρ₅ := 1
  κ₁ := 1
  κ₂ := 1
  b₁ := 1
  b₂ := 1
  jmath := 1
  γ₁ := 1
  γ₂ := 1
  γ₃ := 1
  K := 1
  δ := δ
  hl := zero_lt_one
  hρ₁ := zero_lt_one
  hρ₂ := zero_lt_one
  hρ₃ := hρ₃
  hρ₄ := hρ₄
  hρ₅ := zero_lt_one
  hκ₁ := zero_lt_one
  hκ₂ := zero_lt_one
  hb₁ := zero_lt_one
  hb₂ := zero_lt_one
  hjmath := zero_lt_one
  hγ₁ := zero_lt_one
  hγ₂ := zero_lt_one
  hγ₃ := zero_lt_one
  hK := zero_lt_one
  hδ := hδ
  β₁ := β₁
  β₂ := β₂
  β₃ := β₃
  hβ₁ := hβ₁
  hβ₂ := hβ₂
  hβ₃ := hβ₃

private lemma norm_sineBasis_eq_one {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ‖sineBasis l hl k‖ = 1 :=
  (sineBasis l hl).orthonormal.norm_eq_one k

private lemma inner_sineBasis_self {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ⟪sineBasis l hl k, sineBasis l hl k⟫_ℂ = 1 := by
  have h : ⟪sineBasis l hl k, sineBasis l hl k⟫_ℂ = ((‖sineBasis l hl k‖ ^ 2 : ℝ) : ℂ) := by simp
  rw [h, norm_sineBasis_eq_one hl k]
  simp

private lemma norm_weakDeriv_sineBasis_sq {l : ℝ} (hl : 0 < l) (k : ℕ) :
    ‖weakDeriv l hl ⟨sineBasis l hl k, sineBasis_mem_h1ZeroSubmodule hl k⟩‖ ^ 2 =
      dirichletEigval l k := by
  rw [norm_weakDeriv_sq_eq_tsum hl]
  have hterm : (fun j : ℕ ↦
      dirichletEigval l j * ‖(sineBasis l hl).repr (sineBasis l hl k) j‖ ^ 2) =
      fun j : ℕ ↦ if j = k then dirichletEigval l k else 0 := by
    ext j
    rw [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  change ∑' j : ℕ, dirichletEigval l j *
      ‖(sineBasis l hl).repr (sineBasis l hl k) j‖ ^ 2 = dirichletEigval l k
  rw [hterm, tsum_ite_eq]

private lemma exists_h1Zero_not_h2Dirichlet {l : ℝ} (hl : 0 < l) :
    ∃ f : h1ZeroSubmodule l, (f : L2Interval l) ∉ h2DirichletSubmodule l := by
  let c : ℕ → ℂ := fun k ↦ ((1 / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ)
  have hc_norm_sq : ∀ k : ℕ, ‖c k‖ ^ 2 = 1 / ((k : ℝ) + 1) ^ 4 := fun k ↦ by
    have hpos : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by positivity
    rw [Complex.norm_real, Real.norm_of_nonneg hpos]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  have hp2 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    refine h.congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hp4 : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 4 := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 4))
    refine h.congr fun k ↦ ?_
    simp [Nat.cast_add, Nat.cast_one]
  have hc_lp : Memℓp c 2 := by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
    exact hp4.congr fun k ↦ by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hc_norm_sq]
  let f₀ : L2Interval l := (sineBasis l hl).repr.symm ⟨c, hc_lp⟩
  have hf₀_repr : ∀ k : ℕ, (sineBasis l hl).repr f₀ k = c k := fun k ↦ by
    change ((sineBasis l hl).repr ((sineBasis l hl).repr.symm ⟨c, hc_lp⟩)) k = c k
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hf₀_h1 : f₀ ∈ h1ZeroSubmodule l := by
    rw [mem_h1ZeroSubmodule_iff_summable hl f₀]
    refine (hp2.mul_left ((Real.pi / l) ^ 2)).congr fun k ↦ ?_
    rw [hf₀_repr, hc_norm_sq, dirichletEigval_apply]
    have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hk]
  have hf₀_not_h2 : f₀ ∉ h2DirichletSubmodule l := by
    rw [mem_h2DirichletSubmodule_iff_summable hl f₀]
    have hconst : (fun k : ℕ ↦ dirichletEigval l k ^ 2 * ‖(sineBasis l hl).repr f₀ k‖ ^ 2) =
        fun _ : ℕ ↦ (Real.pi / l) ^ 4 := by
      ext k
      rw [hf₀_repr, hc_norm_sq, dirichletEigval_apply]
      have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk]
    rw [hconst, summable_const_iff]
    exact pow_ne_zero 4 (div_pos Real.pi_pos hl).ne'
  exact ⟨⟨f₀, hf₀_h1⟩, hf₀_not_h2⟩

private lemma dirichletLaplacian_eq_zero_of_eq {l : ℝ} (hl : 0 < l)
    {x : L2Interval l} (hx : x ∈ h2DirichletSubmodule l) (hx0 : x = 0) :
    dirichletLaplacian l hl ⟨x, hx⟩ = 0 := by
  change dirichletLaplacianLinearMap l hl ⟨x, hx⟩ = 0
  rw [show (⟨x, hx⟩ : h2DirichletSubmodule l) = 0 from Subtype.ext hx0, map_zero]

private lemma fracPowLinear_eq_zero_of_eq {l : ℝ} (hl : 0 < l) {σ : ℝ}
    {x : L2Interval l} (hx : x ∈ fracSubmodule l hl σ) (hx0 : x = 0) :
    fracPowLinear l hl σ ⟨x, hx⟩ = 0 := by
  rw [show (⟨x, hx⟩ : fracSubmodule l hl σ) = 0 from Subtype.ext hx0, map_zero]

end Helpers

/-! ### 2. Erratum 1 (`DWCNTsFredy.tex:389, 682, 686`): Norms & Inner Product -/

section Erratum1

/-- Literal `\eqref{NORM}` energy norm-squared formula (`DWCNTsFredy.tex:389`), in which the
weights `\rho_3` and `\rho_4` are swapped on `\|w\|^2` and `\|s\|^2`. -/
def paperNormSq1 (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) : ℝ :=
  P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
    P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
    P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
    P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
    P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
    P.thermalWeight * ‖weakDeriv P.l P.hl U.θ‖ ^ 2

/-- Definitional unfolding of `paperNormSq1`. -/
theorem paperNormSq1_def (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    paperNormSq1 P U =
      P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
        P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
        P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
        P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
        P.thermalWeight * ‖weakDeriv P.l P.hl U.θ‖ ^ 2 := by rfl

/-- Evaluation rule for `paperNormSq1`. -/
@[simp, grind =]
theorem paperNormSq1_apply (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    paperNormSq1 P U =
      P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
        P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
        P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
        P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
        P.thermalWeight * ‖weakDeriv P.l P.hl U.θ‖ ^ 2 := by rfl

/-- Literal `\eqref{NORM2}` energy norm-squared formula (`DWCNTsFredy.tex:686`), in which the
weights `\rho_3` and `\rho_4` are swapped on `\|w\|^2` and `\|s\|^2`. -/
def paperNormSq2 (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) : ℝ :=
  P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
    P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
    P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
    P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
    P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
    P.ρ₅ * ‖U.θ‖ ^ 2

/-- Definitional unfolding of `paperNormSq2`. -/
theorem paperNormSq2_def (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) :
    paperNormSq2 P U =
      P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
        P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
        P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
        P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
        P.ρ₅ * ‖U.θ‖ ^ 2 := by rfl

/-- Evaluation rule for `paperNormSq2`. -/
@[simp, grind =]
theorem paperNormSq2_apply (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P) :
    paperNormSq2 P U =
      P.ρ₁ * ‖U.u‖ ^ 2 + P.ρ₂ * ‖U.v‖ ^ 2 + P.ρ₃ * ‖U.w‖ ^ 2 + P.ρ₄ * ‖U.s‖ ^ 2 +
        P.b₁ * ‖weakDeriv P.l P.hl U.ψ‖ ^ 2 + P.b₂ * ‖weakDeriv P.l P.hl U.z‖ ^ 2 +
        P.κ₁ * ‖weakDeriv P.l P.hl U.φ - (U.ψ : L2Interval P.l)‖ ^ 2 +
        P.κ₂ * ‖weakDeriv P.l P.hl U.y - (U.z : L2Interval P.l)‖ ^ 2 +
        P.jmath * ‖(U.y : L2Interval P.l) - (U.φ : L2Interval P.l)‖ ^ 2 +
        P.ρ₅ * ‖U.θ‖ ^ 2 := by rfl

/-- Whenever `\rho_3 \neq \rho_4`, literal `\eqref{NORM}` disagrees with `‖U‖^2` on the pure
second-tube velocity mode `s = e_0`. -/
theorem paperNormSq1_ne_norm_sq_of_ne {P : NanotubeSystem1Coeffs} (hρ : P.ρ₃ ≠ P.ρ₄) :
    ∃ U : PhaseSpace1 P, paperNormSq1 P U ≠ ‖U‖ ^ 2 := by
  let U : PhaseSpace1 P := ⟨0, 0, 0, 0, 0, sineBasis P.l P.hl 0, 0, 0, 0⟩
  refine ⟨U, ?_⟩
  rw [paperNormSq1_apply, PhaseSpace1.norm_sq_eq]
  dsimp only [U]
  simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
    norm_sineBasis_eq_one P.hl 0, one_pow, mul_one]
  exact hρ.symm

/-- Counterexample refuting the literal norm-squared formula `\eqref{NORM}` (`DWCNTsFredy.tex:389`),
exhibiting concrete `P` (`\rho_3 = 1, \rho_4 = 2`) and `U \in \mathbb{H}_1` with
`paperNormSq1 P U \neq ‖U‖^2`. -/
theorem paperNormSq1_ne_norm_sq :
    ∃ (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P), paperNormSq1 P U ≠ ‖U‖ ^ 2 := by
  let P := mkCoeffs1 1 2 (1 / 2) zero_lt_one (by norm_num) ⟨by norm_num, by norm_num⟩
  obtain ⟨U, hU⟩ := paperNormSq1_ne_norm_sq_of_ne (P := P) (by norm_num : (1 : ℝ) ≠ 2)
  exact ⟨P, U, hU⟩

/-- Whenever `\rho_3 \neq \rho_4`, literal `\eqref{NORM2}` disagrees with `‖U‖^2` on the pure
second-tube velocity mode `s = e_0`. -/
theorem paperNormSq2_ne_norm_sq_of_ne {P : NanotubeSystem2Coeffs} (hρ : P.ρ₃ ≠ P.ρ₄) :
    ∃ U : PhaseSpace2 P, paperNormSq2 P U ≠ ‖U‖ ^ 2 := by
  let U : PhaseSpace2 P := ⟨0, 0, 0, 0, 0, sineBasis P.l P.hl 0, 0, 0, 0⟩
  refine ⟨U, ?_⟩
  rw [paperNormSq2_apply, PhaseSpace2.norm_sq_eq]
  dsimp only [U]
  simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add,
    norm_sineBasis_eq_one P.hl 0, one_pow, mul_one]
  exact hρ.symm

/-- Counterexample refuting the literal norm-squared formula `\eqref{NORM2}`
(`DWCNTsFredy.tex:686`), exhibiting concrete `P` (`\rho_3 = 1, \rho_4 = 2`) and
`U \in \mathbb{H}_2` with `paperNormSq2 P U \neq ‖U‖^2`. -/
theorem paperNormSq2_ne_norm_sq :
    ∃ (P : NanotubeSystem2Coeffs) (U : PhaseSpace2 P), paperNormSq2 P U ≠ ‖U‖ ^ 2 := by
  let P := mkCoeffs2 1 2 1 (1 / 2) (1 / 2) (1 / 2) zero_lt_one (by norm_num) zero_lt_one
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  obtain ⟨U, hU⟩ := paperNormSq2_ne_norm_sq_of_ne (P := P) (by norm_num : (1 : ℝ) ≠ 2)
  exact ⟨P, U, hU⟩

/-- Literal inner-product formula from `DWCNTsFredy.tex:682` carrying `\rho_5 \delta` on
`\langle \theta_1, \theta_2 \rangle` instead of `\rho_5` (with the `v_1, v_1` typo corrected to
`v_1, v_2`). -/
def wrongInner2 (P : NanotubeSystem2Coeffs) (U₁ U₂ : PhaseSpace2 P) : ℂ :=
  (P.ρ₁ : ℂ) * ⟪U₁.u, U₂.u⟫_ℂ + (P.ρ₂ : ℂ) * ⟪U₁.v, U₂.v⟫_ℂ +
    (P.ρ₃ : ℂ) * ⟪U₁.s, U₂.s⟫_ℂ + (P.ρ₄ : ℂ) * ⟪U₁.w, U₂.w⟫_ℂ +
    (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.ψ, weakDeriv P.l P.hl U₂.ψ⟫_ℂ +
    (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.z, weakDeriv P.l P.hl U₂.z⟫_ℂ +
    (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.φ - (U₁.ψ : L2Interval P.l),
      weakDeriv P.l P.hl U₂.φ - (U₂.ψ : L2Interval P.l)⟫_ℂ +
    (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.y - (U₁.z : L2Interval P.l),
      weakDeriv P.l P.hl U₂.y - (U₂.z : L2Interval P.l)⟫_ℂ +
    (P.jmath : ℂ) * ⟪(U₁.y : L2Interval P.l) - (U₁.φ : L2Interval P.l),
      (U₂.y : L2Interval P.l) - (U₂.φ : L2Interval P.l)⟫_ℂ +
    (P.ρ₅ * P.δ : ℂ) * ⟪U₁.θ, U₂.θ⟫_ℂ

/-- Definitional unfolding of `wrongInner2`. -/
theorem wrongInner2_def (P : NanotubeSystem2Coeffs) (U₁ U₂ : PhaseSpace2 P) :
    wrongInner2 P U₁ U₂ =
      (P.ρ₁ : ℂ) * ⟪U₁.u, U₂.u⟫_ℂ + (P.ρ₂ : ℂ) * ⟪U₁.v, U₂.v⟫_ℂ +
        (P.ρ₃ : ℂ) * ⟪U₁.s, U₂.s⟫_ℂ + (P.ρ₄ : ℂ) * ⟪U₁.w, U₂.w⟫_ℂ +
        (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.ψ, weakDeriv P.l P.hl U₂.ψ⟫_ℂ +
        (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.z, weakDeriv P.l P.hl U₂.z⟫_ℂ +
        (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.φ - (U₁.ψ : L2Interval P.l),
          weakDeriv P.l P.hl U₂.φ - (U₂.ψ : L2Interval P.l)⟫_ℂ +
        (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.y - (U₁.z : L2Interval P.l),
          weakDeriv P.l P.hl U₂.y - (U₂.z : L2Interval P.l)⟫_ℂ +
        (P.jmath : ℂ) * ⟪(U₁.y : L2Interval P.l) - (U₁.φ : L2Interval P.l),
          (U₂.y : L2Interval P.l) - (U₂.φ : L2Interval P.l)⟫_ℂ +
        (P.ρ₅ * P.δ : ℂ) * ⟪U₁.θ, U₂.θ⟫_ℂ := by rfl

/-- Evaluation rule for `wrongInner2`. -/
@[simp, grind =]
theorem wrongInner2_apply (P : NanotubeSystem2Coeffs) (U₁ U₂ : PhaseSpace2 P) :
    wrongInner2 P U₁ U₂ =
      (P.ρ₁ : ℂ) * ⟪U₁.u, U₂.u⟫_ℂ + (P.ρ₂ : ℂ) * ⟪U₁.v, U₂.v⟫_ℂ +
        (P.ρ₃ : ℂ) * ⟪U₁.s, U₂.s⟫_ℂ + (P.ρ₄ : ℂ) * ⟪U₁.w, U₂.w⟫_ℂ +
        (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.ψ, weakDeriv P.l P.hl U₂.ψ⟫_ℂ +
        (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.z, weakDeriv P.l P.hl U₂.z⟫_ℂ +
        (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U₁.φ - (U₁.ψ : L2Interval P.l),
          weakDeriv P.l P.hl U₂.φ - (U₂.ψ : L2Interval P.l)⟫_ℂ +
        (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U₁.y - (U₁.z : L2Interval P.l),
          weakDeriv P.l P.hl U₂.y - (U₂.z : L2Interval P.l)⟫_ℂ +
        (P.jmath : ℂ) * ⟪(U₁.y : L2Interval P.l) - (U₁.φ : L2Interval P.l),
          (U₂.y : L2Interval P.l) - (U₂.φ : L2Interval P.l)⟫_ℂ +
        (P.ρ₅ * P.δ : ℂ) * ⟪U₁.θ, U₂.θ⟫_ℂ := by rfl

private lemma wrongInner2_eq_inner_add (P : NanotubeSystem2Coeffs) (U₁ U₂ : PhaseSpace2 P) :
    wrongInner2 P U₁ U₂ =
      ⟪U₁, U₂⟫_ℂ + (P.ρ₅ * (P.δ - 1) : ℂ) * ⟪U₁.θ, U₂.θ⟫_ℂ := by
  rw [wrongInner2_apply, PhaseSpace2.inner_eq]
  ring

/-- Refutation of dissipativity under the literal `DWCNTsFredy.tex:682` inner product: for
concrete `P` with `\delta = 2` and `K = 1`, the genuine domain state `U` with `v = -10 e_0`,
`\theta = e_0` (other components zero) satisfies
`\mathrm{Re}\langle \mathbb{B}_2 U, U \rangle_{\mathrm{L682}} = 18 \mu_0 > 0`. -/
theorem wrong_system2_inner_breaks_dissipativity :
    ∃ (P : NanotubeSystem2Coeffs) (U : opB2Domain P),
      0 < RCLike.re (wrongInner2 P (opB2 P U) (U : PhaseSpace2 P)) := by
  let P := mkCoeffs2 1 1 2 (1 / 2) (1 / 2) (1 / 2) zero_lt_one zero_lt_one (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
  let e₀ : L2Interval P.l := sineBasis P.l P.hl 0
  let U : PhaseSpace2 P := ⟨0, 0, 0, (-10 : ℂ) • e₀, 0, 0, 0, 0, e₀⟩
  have he₀_h1 : e₀ ∈ h1ZeroSubmodule P.l := sineBasis_mem_h1ZeroSubmodule P.hl 0
  have he₀_h2 : e₀ ∈ h2DirichletSubmodule P.l := sineBasis_mem_h2DirichletSubmodule P.hl 0
  have hfin := opB2_eq_termwise_of_mem (P := P) (U := U)
    (Submodule.zero_mem _) (Submodule.smul_mem _ _ he₀_h1)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    he₀_h2 (Submodule.smul_mem _ _ he₀_h2)
    (Submodule.zero_mem _) (Submodule.zero_mem _) (Submodule.zero_mem _)
  obtain ⟨hU, _, _, _, _, hθ_op⟩ := hfin
  let Udom : opB2Domain P := ⟨U, hU⟩
  refine ⟨P, Udom, ?_⟩
  rw [wrongInner2_eq_inner_add, map_add, re_inner_opB2_eq]
  have hθ_wd :
      ‖weakDeriv P.l P.hl ⟨(Udom : PhaseSpace2 P).θ, theta_mem_h1Zero_of_mem_opB2Domain Udom.2⟩‖ ^
          2 =
        dirichletEigval P.l 0 :=
    norm_weakDeriv_sineBasis_sq P.hl 0
  have hv_sub : (⟨U.v, Submodule.smul_mem _ _ he₀_h2⟩ : h2DirichletSubmodule P.l) =
      (-10 : ℂ) • ⟨e₀, he₀_h2⟩ := Subtype.ext rfl
  have hAv : dirichletLaplacian P.l P.hl ⟨U.v, Submodule.smul_mem _ _ he₀_h2⟩ =
      (-10 : ℂ) • ((dirichletEigval P.l 0 : ℂ) • e₀) := by
    change dirichletLaplacianLinearMap P.l P.hl ⟨U.v, Submodule.smul_mem _ _ he₀_h2⟩ = _
    rw [hv_sub, map_smul]
    change (-10 : ℂ) • dirichletLaplacian P.l P.hl ⟨e₀, he₀_h2⟩ = _
    rw [dirichletLaplacian_sineBasis P.hl 0]
  have hθ_val : (opB2 P Udom).θ = ((19 : ℝ) * dirichletEigval P.l 0 : ℂ) • e₀ := by
    change (opB2 P ⟨U, hU⟩).θ = _
    rw [hθ_op, dirichletLaplacian_sineBasis P.hl 0, hAv,
      smul_smul, smul_smul, smul_smul, ← sub_smul]
    congr 1
    simp only [P, mkCoeffs2]
    norm_num
    ring
  have hre_extra :
      RCLike.re ((P.ρ₅ * (P.δ - 1) : ℂ) *
          ⟪(opB2 P Udom).θ, (Udom : PhaseSpace2 P).θ⟫_ℂ) =
        19 * dirichletEigval P.l 0 := by
    change RCLike.re ((P.ρ₅ * (P.δ - 1) : ℂ) * ⟪(opB2 P Udom).θ, e₀⟫_ℂ) = _
    rw [hθ_val, inner_smul_left, inner_sineBasis_self P.hl 0, mul_one,
      ← Complex.ofReal_mul, Complex.conj_ofReal]
    have hreal : (P.ρ₅ * (P.δ - 1) : ℂ) * ((19 * dirichletEigval P.l 0 : ℝ) : ℂ) =
        ((P.ρ₅ * (P.δ - 1) * (19 * dirichletEigval P.l 0) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, RCLike.re_to_complex, Complex.ofReal_re]
    simp only [P, mkCoeffs2]
    ring
  rw [hre_extra, fracPowLinear_eq_zero_of_eq P.hl _ rfl,
    fracPowLinear_eq_zero_of_eq P.hl _ rfl, fracPowLinear_eq_zero_of_eq P.hl _ rfl, hθ_wd]
  have hK1 : P.K = 1 := rfl
  rw [hK1]
  simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add]
  linarith [dirichletEigval_pos P.hl 0]

end Erratum1

/-! ### 3. Erratum 2 (`DWCNTsFredy.tex:393–397, 690–694`): Decoupled Domains -/

section Erratum2

/-- Refutation of surjectivity of `-\mathbb{B}_2` under the literal `\eqref{dominioB2}` condition
`\theta \in \mathfrak{D}(A)` (`DWCNTsFredy.tex:691`): for every `P`, there exists
`F \in \mathbb{H}_2` solvable in `opB2Domain P` (by `zero_mem_resolventSet_opB2`) whose unique
solution fails `U.1.\theta \in \mathfrak{D}(A)`. -/
theorem naive_decoupled_domain2_not_surjective (P : NanotubeSystem2Coeffs) :
    ∃ F : PhaseSpace2 P,
      (∃ U : opB2Domain P, -opB2 P U = F) ∧
        ¬ ∃ U : opB2Domain P,
          -opB2 P U = F ∧ (U : PhaseSpace2 P).θ ∈ h2DirichletSubmodule P.l := by
  obtain ⟨f₃, hf₃⟩ := exists_h1Zero_not_h2Dirichlet P.hl
  let F : PhaseSpace2 P := ⟨0, 0, f₃, 0, 0, 0, 0, 0, 0⟩
  refine ⟨F, ?_, ?_⟩
  · have hres := zero_mem_resolventSet_opB2 P
    refine ⟨⟨(opB2 P).resolvent 0 F, LinearPMap.resolvent_mem_domain hres F⟩, ?_⟩
    have hsm := LinearPMap.smul_sub_apply_resolvent hres F
    rwa [zero_smul, zero_sub] at hsm
  · rintro ⟨U, hUF, hθ⟩
    have hv_eq : (U : PhaseSpace2 P).v = -(f₃ : L2Interval P.l) := by
      have hψ := congrArg (fun X : PhaseSpace2 P ↦ (X.ψ : L2Interval P.l)) hUF
      rw [PhaseSpace2.neg_ψ, Submodule.coe_neg, opB2_ψ] at hψ
      exact neg_eq_iff_eq_neg.mp hψ
    have hθ_mem := ((mem_opB2Domain_iff P U.1).mp U.2).theta_coupled_mem
    have hδv : (P.δ : ℂ) • (U : PhaseSpace2 P).v ∈ h2DirichletSubmodule P.l := by
      have hsub : (P.δ : ℂ) • (U : PhaseSpace2 P).v =
          ((P.K : ℂ) • (U : PhaseSpace2 P).θ + (P.δ : ℂ) • (U : PhaseSpace2 P).v) -
            (P.K : ℂ) • (U : PhaseSpace2 P).θ := by abel
      rw [hsub]
      exact Submodule.sub_mem _ hθ_mem (Submodule.smul_mem _ _ hθ)
    have hv2 : (U : PhaseSpace2 P).v ∈ h2DirichletSubmodule P.l := by
      have hδne : (P.δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hδ.ne'
      rw [show (U : PhaseSpace2 P).v = (P.δ : ℂ)⁻¹ • ((P.δ : ℂ) • (U : PhaseSpace2 P).v) by
        rw [smul_smul, inv_mul_cancel₀ hδne, one_smul]]
      exact Submodule.smul_mem _ _ hδv
    rw [hv_eq] at hv2
    exact hf₃ (by simpa only [neg_neg] using Submodule.neg_mem _ hv2)

/-- Refutation of surjectivity of `-\mathbb{B}_1` under the literal `\eqref{dominioB}` condition
`\varphi \in \mathfrak{D}(A)` (`DWCNTsFredy.tex:395`) when `\tau_1 = 1`: there exists
`F \in \mathbb{H}_1` solvable in `opB1Domain P` (by `zero_mem_resolventSet_opB1`) whose unique
solution fails `U.1.\varphi \in \mathfrak{D}(A)`. -/
theorem naive_decoupled_domain1_not_surjective (P : NanotubeSystem1Coeffs) (hτ₁ : P.τ₁ = 1) :
    ∃ F : PhaseSpace1 P,
      (∃ U : opB1Domain P, -opB1 P U = F) ∧
        ¬ ∃ U : opB1Domain P,
          -opB1 P U = F ∧ ((U : PhaseSpace1 P).φ : L2Interval P.l) ∈ h2DirichletSubmodule P.l := by
  obtain ⟨f₁, hf₁⟩ := exists_h1Zero_not_h2Dirichlet P.hl
  let F : PhaseSpace1 P := ⟨f₁, 0, 0, 0, 0, 0, 0, 0, 0⟩
  refine ⟨F, ?_, ?_⟩
  · have hres := zero_mem_resolventSet_opB1 P
    refine ⟨⟨(opB1 P).resolvent 0 F, LinearPMap.resolvent_mem_domain hres F⟩, ?_⟩
    have hsm := LinearPMap.smul_sub_apply_resolvent hres F
    rwa [zero_smul, zero_sub] at hsm
  · rintro ⟨U, hUF, hφ⟩
    have hu_eq : (U : PhaseSpace1 P).u = -(f₁ : L2Interval P.l) := by
      have hφ_comp := congrArg (fun X : PhaseSpace1 P ↦ (X.φ : L2Interval P.l)) hUF
      rw [PhaseSpace1.neg_φ, Submodule.coe_neg, opB1_apply_φ] at hφ_comp
      exact neg_eq_iff_eq_neg.mp hφ_comp
    have hw1 := opB1Domain_w1_mem U.2
    have hfrac_id : fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) (U : PhaseSpace1 P).u =
        (U : PhaseSpace1 P).u := by
      have h0 : P.τ₁ - 1 = 0 := sub_eq_zero.mpr hτ₁
      have hclm : fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) =
          fracNegPowCLM P.l P.hl (le_refl 0) := by
        congr 1
      rw [hclm, fracNegPowCLM_zero P.l P.hl, ContinuousLinearMap.id_apply]
    rw [hfrac_id] at hw1
    have hγu : (P.γ₁ : ℂ) • (U : PhaseSpace1 P).u ∈ h2DirichletSubmodule P.l := by
      have hsub : (P.γ₁ : ℂ) • (U : PhaseSpace1 P).u =
          ((P.κ₁ : ℂ) • ((U : PhaseSpace1 P).φ : L2Interval P.l) +
            (P.γ₁ : ℂ) • (U : PhaseSpace1 P).u) -
            (P.κ₁ : ℂ) • ((U : PhaseSpace1 P).φ : L2Interval P.l) := by abel
      rw [hsub]
      exact Submodule.sub_mem _ hw1 (Submodule.smul_mem _ _ hφ)
    have hu2 : (U : PhaseSpace1 P).u ∈ h2DirichletSubmodule P.l := by
      have hγne : (P.γ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.hγ₁.ne'
      rw [show (U : PhaseSpace1 P).u = (P.γ₁ : ℂ)⁻¹ • ((P.γ₁ : ℂ) • (U : PhaseSpace1 P).u) by
        rw [smul_smul, inv_mul_cancel₀ hγne, one_smul]]
      exact Submodule.smul_mem _ _ hγu
    rw [hu_eq] at hu2
    exact hf₁ (by simpa only [neg_neg] using Submodule.neg_mem _ hu2)

/-- Explicit smooth polynomial witness `\theta(x) = x^2 (1 - x)` on `(0, 1)` belonging to
`C^\infty(\mathbb{R}) \cap H_0^1(0, 1) \subseteq H^3(0, 1) \cap H_0^1(0, 1)` and `\mathfrak{D}(A)`
with nonzero boundary values of `-\theta''(x) = 6x - 2`. -/
def cubicBoundaryFun (x : ℝ) : ℂ :=
  ((x ^ 2 * (1 - x) : ℝ) : ℂ)

/-- Definitional unfolding of `cubicBoundaryFun`. -/
theorem cubicBoundaryFun_def (x : ℝ) :
    cubicBoundaryFun x = ((x ^ 2 * (1 - x) : ℝ) : ℂ) := by rfl

/-- Evaluation rule for `cubicBoundaryFun`. -/
@[simp, grind =]
theorem cubicBoundaryFun_apply (x : ℝ) :
    cubicBoundaryFun x = ((x ^ 2 * (1 - x) : ℝ) : ℂ) := by rfl

/-- `cubicBoundaryFun` is globally `C^\infty` on `\mathbb{R}`. -/
theorem cubicBoundaryFun_contDiff : ContDiff ℝ ⊤ cubicBoundaryFun := by
  have hreal : ContDiff ℝ ⊤ (fun x : ℝ ↦ x ^ 2 * (1 - x)) :=
    (contDiff_id.pow 2).mul (contDiff_const.sub contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp hreal

/-- First derivative formula `(cubicBoundaryFun)'(x) = 2x - 3x^2`. -/
theorem deriv_cubicBoundaryFun (x : ℝ) :
    deriv cubicBoundaryFun x = ((2 * x - 3 * x ^ 2 : ℝ) : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (1 - t)) (2 * x - 3 * x ^ 2) x := by
    have hd := ((hasDerivAt_pow 2 x).mul ((hasDerivAt_id' x).const_sub 1))
    convert hd using 1
    ring
  exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1).deriv

/-- Second derivative formula `(cubicBoundaryFun)''(x) = 2 - 6x`. -/
theorem deriv2_cubicBoundaryFun (x : ℝ) :
    deriv (deriv cubicBoundaryFun) x = ((2 - 6 * x : ℝ) : ℂ) := by
  have hfun : deriv cubicBoundaryFun = fun t : ℝ ↦ ((2 * t - 3 * t ^ 2 : ℝ) : ℂ) :=
    funext deriv_cubicBoundaryFun
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t - 3 * t ^ 2) (2 - 6 * x) x := by
    have hd := ((hasDerivAt_id' x).const_mul 2).sub ((hasDerivAt_pow 2 x).const_mul 3)
    convert hd using 1
    ring
  have hc : HasDerivAt (fun t : ℝ ↦ ((2 * t - 3 * t ^ 2 : ℝ) : ℂ)) ((2 - 6 * x : ℝ) : ℂ) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x h1
  exact hc.deriv

/-- `cubicBoundaryFun` belongs to `H_0^1(0, 1; \mathbb{C})`. -/
theorem cubicBoundaryFun_isInH1Zero : TauCeti.IsInH1ZeroInterval 0 1 cubicBoundaryFun :=
  (TauCeti.isInH1ZeroInterval_iff).mpr
    ⟨TauCeti.isInH1Interval_of_contDiff (cubicBoundaryFun_contDiff.of_le le_top),
      by simp, by simp⟩

/-- First weak/classical derivative of `cubicBoundaryFun` belongs to `H^1(0, 1; \mathbb{C})`. -/
theorem cubicBoundaryFun_deriv_isInH1 :
    TauCeti.IsInH1Interval 0 1 (deriv cubicBoundaryFun) := by
  have hfun : deriv cubicBoundaryFun = fun t : ℝ ↦ ((2 * t - 3 * t ^ 2 : ℝ) : ℂ) :=
    funext deriv_cubicBoundaryFun
  rw [hfun]
  exact TauCeti.isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub (contDiff_const.mul (contDiff_id.pow 2))))

/-- Second weak/classical derivative of `cubicBoundaryFun` belongs to `H^1(0, 1; \mathbb{C})`,
establishing `cubicBoundaryFun \in H^3(0, 1) \cap H_0^1(0, 1)`. -/
theorem cubicBoundaryFun_deriv2_isInH1 :
    TauCeti.IsInH1Interval 0 1 (deriv (deriv cubicBoundaryFun)) := by
  have hfun : deriv (deriv cubicBoundaryFun) = fun t : ℝ ↦ ((2 - 6 * t : ℝ) : ℂ) :=
    funext deriv2_cubicBoundaryFun
  rw [hfun]
  exact TauCeti.isInH1Interval_of_contDiff
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- `L^2(0, 1; \mathbb{C})` class of `cubicBoundaryFun`. -/
def cubicBoundaryL2 : L2Interval 1 :=
  toL2Interval cubicBoundaryFun cubicBoundaryFun_isInH1Zero.isInH1Interval.isInL2Interval

/-- Definitional unfolding of `cubicBoundaryL2`. -/
theorem cubicBoundaryL2_def :
    cubicBoundaryL2 =
      toL2Interval cubicBoundaryFun cubicBoundaryFun_isInH1Zero.isInH1Interval.isInL2Interval :=
  by rfl

/-- `cubicBoundaryL2` belongs to `\mathfrak{D}(A) = H^2(0, 1) \cap H_0^1(0, 1)`. -/
theorem cubicBoundaryL2_mem_h2Dirichlet : cubicBoundaryL2 ∈ h2DirichletSubmodule 1 :=
  (mem_h2DirichletSubmodule_iff 1 cubicBoundaryL2).mpr
    ((memH2Dirichlet_iff 1 cubicBoundaryL2).mpr
      ⟨cubicBoundaryFun, deriv cubicBoundaryFun, cubicBoundaryFun_isInH1Zero,
        cubicBoundaryFun_deriv_isInH1, coeFn_toL2Interval _ _, EventuallyEq.rfl⟩)

/-- **Erratum 2 (`DWCNTsFredy.tex:394`)**: `cubicBoundaryL2` lies in
`H^3(0, 1) \cap H_0^1(0, 1)` and `h2DirichletSubmodule 1`, yet its Dirichlet Laplacian
`-\theta''(x) = 6x - 2` fails to lie in `h1ZeroSubmodule 1` (and hence `\theta \notin
\mathfrak{D}(A^{3/2})`). -/
theorem h3_inter_h1Zero_not_h2_laplacian :
    dirichletLaplacian 1 zero_lt_one ⟨cubicBoundaryL2, cubicBoundaryL2_mem_h2Dirichlet⟩ ∉
      h1ZeroSubmodule 1 := by
  intro hmem
  obtain ⟨f, hf, hfeq⟩ := (memH1Zero_iff 1 _).mp ((mem_h1ZeroSubmodule_iff 1 _).mp hmem)
  have hlap : (dirichletLaplacian 1 zero_lt_one
      ⟨cubicBoundaryL2, cubicBoundaryL2_mem_h2Dirichlet⟩ : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 1)]
      -deriv (deriv cubicBoundaryFun) :=
    coeFn_dirichletLaplacian_ae_eq zero_lt_one ⟨cubicBoundaryL2, cubicBoundaryL2_mem_h2Dirichlet⟩
      cubicBoundaryFun_isInH1Zero cubicBoundaryFun_deriv_isInH1
      (coeFn_toL2Interval _ _) EventuallyEq.rfl
  let g : ℝ → ℂ := fun x ↦ ((6 * x - 2 : ℝ) : ℂ)
  have hg_eq : -deriv (deriv cubicBoundaryFun) = g := by
    ext x
    simp only [Pi.neg_apply, deriv2_cubicBoundaryFun, g, ← Complex.ofReal_neg]
    congr 1
    ring
  rw [hg_eq] at hlap
  have hfg_ae : f =ᵐ[volume.restrict (Ioo 0 1)] g := hfeq.symm.trans hlap
  have hf_cont : ContinuousOn f (Icc 0 1) := hf.isInH1Interval.continuousOn
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (by fun_prop)
  have heq_on : EqOn f g (Ioo 0 1) :=
    Measure.eqOn_open_of_ae_eq hfg_ae isOpen_Ioo (hf_cont.mono Ioo_subset_Icc_self)
      hg_cont.continuousOn
  let seq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hseq_mem : ∀ n : ℕ, seq n ∈ Ioo 0 1 := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    refine ⟨div_pos zero_lt_one hn, ?_⟩
    rw [div_lt_one hn]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hseq_lim : Tendsto seq atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_lim_within : Tendsto seq atTop (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
      (Eventually.of_forall fun n ↦ Ioo_subset_Icc_self (hseq_mem n))
  have hf_lim : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (f 0)) :=
    (hf_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp hseq_lim_within
  have hg_lim : Tendsto (fun n ↦ g (seq n)) atTop (𝓝 (g 0)) :=
    hg_cont.continuousAt.tendsto.comp hseq_lim
  have hf_lim' : Tendsto (fun n ↦ f (seq n)) atTop (𝓝 (g 0)) :=
    hg_lim.congr fun n ↦ (heq_on (hseq_mem n)).symm
  have hf0_eq : f 0 = g 0 := tendsto_nhds_unique hf_lim hf_lim'
  have hg0 : g 0 = (-2 : ℂ) := by simp [g]
  rw [hf.left_eq_zero, hg0] at hf0_eq
  norm_num at hf0_eq

/-- Consequently, `cubicBoundaryL2 \notin \mathfrak{D}(A^{3/2})`, showing `H^3(0, 1) \cap
H_0^1(0, 1)` in `\eqref{dominioB}` (`DWCNTsFredy.tex:394`) is strictly larger than
`\mathfrak{D}(A^{3/2})`. -/
theorem cubicBoundaryL2_not_mem_three_halves :
    cubicBoundaryL2 ∉ fracSubmodule 1 zero_lt_one (3 / 2) := by
  intro h32
  exact h3_inter_h1Zero_not_h2_laplacian
    (sys1_dirichletLaplacian_mem_h1Zero_of_three_halves zero_lt_one h32)

end Erratum2

/-! ### 4. Erratum 3 (`DWCNTsFredy.tex:1315, 1364`): `\|A^{-1/2} \psi_x\| = \|\psi\|` -/

section Erratum3

private lemma integral_congr_ae_Ioo_sub {l t : ℝ} (ht : t ∈ Ioo 0 l)
    {φ₁ φ₂ : ℝ → ℂ} (h : φ₁ =ᵐ[volume.restrict (Ioo 0 l)] φ₂) :
    ∫ s in (l - t)..l, φ₁ s = ∫ s in (l - t)..l, φ₂ s := by
  have hle : l - t ≤ l := by linarith [ht.1]
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  have hsub : Ioo (l - t) l ⊆ Ioo 0 l := Ioo_subset_Ioo (by linarith [ht.2]) le_rfl
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h] with s hs hmem
  exact hs (hsub hmem)

private lemma inner_sineMode0_weakDeriv_sineMode0 {l : ℝ} (hl : 0 < l) :
    ⟪(sineBasis l hl 0 : L2Interval l),
      weakDeriv l hl ⟨sineBasis l hl 0, sineBasis_mem_h1ZeroSubmodule hl 0⟩⟫_ℂ = 0 := by
  let u : L2Interval l := sineBasis l hl 0
  let hu1 : u ∈ h1ZeroSubmodule l := sineBasis_mem_h1ZeroSubmodule hl 0
  let hu2 : u ∈ h2DirichletSubmodule l := sineBasis_mem_h2DirichletSubmodule hl 0
  let u1 : h1ZeroSubmodule l := ⟨u, hu1⟩
  let u2 : h2DirichletSubmodule l := ⟨u, hu2⟩
  obtain ⟨f, g, hf, hg, huf, hdf⟩ :=
    (memH2Dirichlet_iff l u).mp ((mem_h2DirichletSubmodule_iff l u).mp hu2)
  have hAu : (dirichletLaplacian l hl u2 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)]
      (dirichletEigval l 0 : ℂ) • f := by
    have h1 := dirichletLaplacian_sineBasis hl 0
    change dirichletLaplacian l hl u2 = (dirichletEigval l 0 : ℂ) • u at h1
    rw [h1]
    exact (Lp.coeFn_smul (dirichletEigval l 0 : ℂ) u).trans (huf.const_smul _)
  have hdg : deriv g =ᵐ[volume.restrict (Ioo 0 l)] -(dirichletEigval l 0 : ℂ) • f := by
    have hlap := coeFn_dirichletLaplacian_ae_eq hl u2 hf hg huf hdf
    filter_upwards [hlap, hAu] with x hx1 hx2
    have hneg : -deriv g x = (dirichletEigval l 0 : ℂ) • f x := hx1.symm.trans hx2
    simpa [Pi.neg_apply, neg_eq_iff_eq_neg] using hneg
  let f_rev : ℝ → ℂ := fun x ↦ f (l - x)
  let g_rev : ℝ → ℂ := fun x ↦ -g (l - x)
  have hf_cont : ContinuousOn f (Icc 0 l) := hf.isInH1Interval.continuousOn
  have hg_cont : ContinuousOn g (Icc 0 l) := hg.continuousOn
  have hmap : MapsTo (fun x : ℝ ↦ l - x) (Icc 0 l) (Icc 0 l) :=
    fun _ hx ↦ ⟨sub_nonneg.mpr hx.2, sub_le_self l hx.1⟩
  have hf_rev_cont : ContinuousOn f_rev (Icc 0 l) :=
    hf_cont.comp (continuousOn_const.sub continuousOn_id) hmap
  have hg_rev_cont : ContinuousOn g_rev (Icc 0 l) :=
    (hg_cont.comp (continuousOn_const.sub continuousOn_id) hmap).neg
  have hg_rev_l2 : MemLp g_rev 2 (volume.restrict (Ioo 0 l)) :=
    (TauCeti.isInL2Interval_iff).mp (TauCeti.isInL2Interval_of_continuousOn hg_rev_cont)
  have hf_rev_ftc : ∀ t ∈ Ioo 0 l, ∫ s in (0 : ℝ)..t, g_rev s = f_rev t - f_rev 0 := by
    intro t ht
    have h0 : f_rev 0 = 0 := by simp [f_rev, hf.right_eq_zero]
    rw [h0, sub_zero]
    have hcomp : ∫ s in (0 : ℝ)..t, g (l - s) = ∫ y in (l - t)..l, g y := by
      simp [intervalIntegral.integral_comp_sub_left]
    have hcong : ∫ y in (l - t)..l, g y = ∫ y in (l - t)..l, deriv f y :=
      (integral_congr_ae_Ioo_sub ht hdf).symm
    have hsub := hf.isInH1Interval.integral_deriv_eq_sub
      ⟨sub_nonneg.mpr ht.2.le, sub_le_self l ht.1.le⟩ ⟨hl.le, le_rfl⟩
    rw [hf.right_eq_zero, zero_sub] at hsub
    change ∫ s in (0 : ℝ)..t, -g (l - s) = f (l - t)
    rw [intervalIntegral.integral_neg, hcomp, hcong, hsub, neg_neg]
  have hf_rev_h1 : TauCeti.IsInH1ZeroInterval 0 l f_rev :=
    (TauCeti.isInH1ZeroInterval_iff).mpr
      ⟨TauCeti.isInH1Interval_of_integral_eq_sub hf_rev_cont hg_rev_l2 hf_rev_ftc,
        by simp [f_rev, hf.right_eq_zero], by simp [f_rev, hf.left_eq_zero]⟩
  let h_rev : ℝ → ℂ := (-(dirichletEigval l 0 : ℂ)) • f_rev
  have hh_rev_cont : ContinuousOn h_rev (Icc 0 l) := hf_rev_cont.const_smul _
  have hh_rev_l2 : MemLp h_rev 2 (volume.restrict (Ioo 0 l)) :=
    (TauCeti.isInL2Interval_iff).mp (TauCeti.isInL2Interval_of_continuousOn hh_rev_cont)
  have hg_rev_ftc : ∀ t ∈ Ioo 0 l, ∫ s in (0 : ℝ)..t, h_rev s = g_rev t - g_rev 0 := by
    intro t ht
    have hcomp : ∫ s in (0 : ℝ)..t, (dirichletEigval l 0 : ℂ) • f (l - s) =
        ∫ y in (l - t)..l, (dirichletEigval l 0 : ℂ) • f y := by
      simp [intervalIntegral.integral_comp_sub_left]
    have hcong : ∫ y in (l - t)..l, (dirichletEigval l 0 : ℂ) • f y =
        ∫ y in (l - t)..l, -deriv g y := by
      refine integral_congr_ae_Ioo_sub ht ?_
      filter_upwards [hdg] with y hy
      have hy' : deriv g y = -((dirichletEigval l 0 : ℂ) • f y) := by
        simpa [Pi.smul_apply] using hy
      simp [hy']
    have hsub := hg.integral_deriv_eq_sub
      ⟨sub_nonneg.mpr ht.2.le, sub_le_self l ht.1.le⟩ ⟨hl.le, le_rfl⟩
    have hmul : h_rev = fun s : ℝ ↦ -((dirichletEigval l 0 : ℂ) • f (l - s)) := by
      ext s; simp [h_rev, f_rev]
    rw [hmul, intervalIntegral.integral_neg, hcomp, hcong, intervalIntegral.integral_neg,
      neg_neg, hsub]
    simp only [g_rev, sub_zero, sub_neg_eq_add]
    ring
  have hg_rev_h1 : TauCeti.IsInH1Interval 0 l g_rev :=
    TauCeti.isInH1Interval_of_integral_eq_sub hg_rev_cont hh_rev_l2 hg_rev_ftc
  have hdf_rev : deriv f_rev =ᵐ[volume.restrict (Ioo 0 l)] g_rev := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hprim : HasDerivAt (fun x : ℝ ↦ f_rev 0 + ∫ s in (0 : ℝ)..x, g_rev s) (g_rev t) t := by
      have hint : IntervalIntegrable g_rev volume 0 t :=
        ((TauCeti.isInL2Interval_iff.mpr hg_rev_l2).intervalIntegrable hl.le).mono_set
          (by rw [uIcc_of_le ht.1.le, uIcc_of_le hl.le]; exact Icc_subset_Icc_right ht.2.le)
      have hstrong : StronglyMeasurableAtFilter g_rev (𝓝 t) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun x hx ↦ hg_rev_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)) t ht
      have hderiv := intervalIntegral.integral_hasDerivAt_right hint hstrong
        (hg_rev_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact hderiv.const_add (f_rev 0)
    have heq : (fun x : ℝ ↦ f_rev 0 + ∫ s in (0 : ℝ)..x, g_rev s) =ᶠ[𝓝 t] f_rev := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [hf_rev_ftc x hx, add_sub_cancel]
    exact (hprim.congr_of_eventuallyEq heq.symm).deriv
  have hdg_rev : deriv g_rev =ᵐ[volume.restrict (Ioo 0 l)] h_rev := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    have hprim : HasDerivAt (fun x : ℝ ↦ g_rev 0 + ∫ s in (0 : ℝ)..x, h_rev s) (h_rev t) t := by
      have hint : IntervalIntegrable h_rev volume 0 t :=
        ((TauCeti.isInL2Interval_iff.mpr hh_rev_l2).intervalIntegrable hl.le).mono_set
          (by rw [uIcc_of_le ht.1.le, uIcc_of_le hl.le]; exact Icc_subset_Icc_right ht.2.le)
      have hstrong : StronglyMeasurableAtFilter h_rev (𝓝 t) volume :=
        ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
          (fun x hx ↦ hh_rev_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)) t ht
      have hderiv := intervalIntegral.integral_hasDerivAt_right hint hstrong
        (hh_rev_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
      exact hderiv.const_add (g_rev 0)
    have heq : (fun x : ℝ ↦ g_rev 0 + ∫ s in (0 : ℝ)..x, h_rev s) =ᶠ[𝓝 t] g_rev := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
      rw [hg_rev_ftc x hx, add_sub_cancel]
    exact (hprim.congr_of_eventuallyEq heq.symm).deriv
  let u_rev : L2Interval l := toL2Interval f_rev hf_rev_h1.isInH1Interval.isInL2Interval
  have hu_rev_h2 : u_rev ∈ h2DirichletSubmodule l :=
    (mem_h2DirichletSubmodule_iff l u_rev).mpr
      ((memH2Dirichlet_iff l u_rev).mpr
        ⟨f_rev, g_rev, hf_rev_h1, hg_rev_h1, coeFn_toL2Interval _ _, hdf_rev⟩)
  let u_rev2 : h2DirichletSubmodule l := ⟨u_rev, hu_rev_h2⟩
  have hu_rev_lap :
      dirichletLaplacian l hl u_rev2 = (dirichletEigval l 0 : ℂ) • u_rev := by
    rw [dirichletLaplacian_eq_toL2Interval hl u_rev2 hf_rev_h1 hg_rev_h1
        (coeFn_toL2Interval _ _) hdf_rev,
      ← toL2Interval_smul (dirichletEigval l 0 : ℂ) hf_rev_h1.isInH1Interval.isInL2Interval,
      toL2Interval_eq_iff]
    filter_upwards [hdg_rev] with x hx
    simp only [Pi.neg_apply, hx, h_rev, Pi.smul_apply, neg_smul, neg_neg]
  let c : ℂ := (sineBasis l hl).repr u_rev 0
  have hrepr_zero : ∀ k : ℕ, k ≠ 0 → (sineBasis l hl).repr u_rev k = 0 := by
    intro k hk
    have h1 := sineBasis_repr_dirichletLaplacian hl u_rev2 k
    change (sineBasis l hl).repr (dirichletLaplacian l hl u_rev2) k = _ at h1
    rw [hu_rev_lap, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    have hdiff : ((dirichletEigval l k : ℂ) - (dirichletEigval l 0 : ℂ)) *
        (sineBasis l hl).repr u_rev k = 0 := by
      linear_combination -h1
    have hne : (dirichletEigval l k : ℂ) - (dirichletEigval l 0 : ℂ) ≠ 0 := by
      rw [sub_ne_zero, ne_eq, Complex.ofReal_inj]
      have hk1 : (1 : ℝ) < (k : ℝ) + 1 := by
        have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        exact_mod_cast Nat.succ_lt_succ hkpos
      have hfreq : ((0 : ℝ) + 1) * Real.pi / l < ((k : ℝ) + 1) * Real.pi / l :=
        div_lt_div_of_pos_right (by nlinarith [Real.pi_pos]) hl
      have hlt : dirichletEigval l 0 < dirichletEigval l k := by
        rw [dirichletEigval_apply, dirichletEigval_apply, Nat.cast_zero]
        exact (sq_lt_sq₀ (by positivity [Real.pi_pos]) (by positivity [Real.pi_pos])).mpr hfreq
      exact hlt.ne'
    exact (mul_eq_zero.mp hdiff).resolve_left hne
  have hu_rev_eq : u_rev = c • u := by
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self,
      lp.single_apply, Pi.single_apply]
    by_cases hk : k = 0
    · subst hk; simp [c]
    · simp [hk, hrepr_zero k hk]
  have hu_rev_self : ⟪u_rev, u_rev⟫_ℂ = 1 := by
    rw [inner_toL2Interval_eq_pairing hl.le, TauCeti.l2IntervalPairing_apply]
    have hcomp : ∫ s in (0 : ℝ)..l, f_rev s * star (f_rev s) =
        ∫ y in (0 : ℝ)..l, f y * star (f y) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun y ↦ f y * star (f y)) l
        (a := 0) (b := l)
      rw [sub_self, sub_zero] at hc
      exact hc
    rw [hcomp, ← TauCeti.l2IntervalPairing_apply 0 l f f,
      ← inner_eq_l2IntervalPairing_swap hl.le u u huf huf]
    exact inner_sineBasis_self hl 0
  have hcc : star c * c = 1 := by
    have h1 : ⟪c • u, c • u⟫_ℂ = 1 := by simpa only [← hu_rev_eq] using hu_rev_self
    rw [inner_smul_left, inner_smul_right, inner_sineBasis_self hl 0, mul_one,
      ← Complex.star_def] at h1
    exact h1
  let u_rev1 : h1ZeroSubmodule l := ⟨u_rev, h2DirichletSubmodule_le_h1ZeroSubmodule l hu_rev_h2⟩
  have hu_rev1_eq : u_rev1 = c • u1 := Subtype.ext hu_rev_eq
  have h1_way : ⟪u_rev, weakDeriv l hl u_rev1⟫_ℂ = ⟪u, weakDeriv l hl u1⟫_ℂ := by
    rw [hu_rev_eq, hu_rev1_eq, map_smul, inner_smul_left, inner_smul_right,
      ← Complex.star_def, ← mul_assoc, hcc, one_mul]
  have h2_way : ⟪u_rev, weakDeriv l hl u_rev1⟫_ℂ = -⟪u, weakDeriv l hl u1⟫_ℂ := by
    have hdu_rev : (weakDeriv l hl u_rev1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] g_rev :=
      (coeFn_weakDeriv_ae_eq hl u_rev1 hf_rev_h1 (coeFn_toL2Interval _ _)).trans hdf_rev
    have hdu : (weakDeriv l hl u1 : ℝ → ℂ) =ᵐ[volume.restrict (Ioo 0 l)] g :=
      (coeFn_weakDeriv_ae_eq hl u1 hf huf).trans hdf
    rw [inner_eq_l2IntervalPairing_swap hl.le u_rev (weakDeriv l hl u_rev1)
        (coeFn_toL2Interval _ _) hdu_rev,
      inner_eq_l2IntervalPairing_swap hl.le u (weakDeriv l hl u1) huf hdu,
      TauCeti.l2IntervalPairing_apply, TauCeti.l2IntervalPairing_apply]
    have hneg : (fun s : ℝ ↦ g_rev s * star (f_rev s)) =
        fun s : ℝ ↦ -(g (l - s) * star (f (l - s))) := by
      ext s; simp [f_rev, g_rev, neg_mul]
    rw [hneg, intervalIntegral.integral_neg]
    have hcomp : ∫ s in (0 : ℝ)..l, g (l - s) * star (f (l - s)) =
        ∫ y in (0 : ℝ)..l, g y * star (f y) := by
      have hc := intervalIntegral.integral_comp_sub_left (fun y ↦ g y * star (f y)) l
        (a := 0) (b := l)
      rw [sub_self, sub_zero] at hc
      exact hc
    rw [hcomp]
  have heq_neg : ⟪u, weakDeriv l hl u1⟫_ℂ = -⟪u, weakDeriv l hl u1⟫_ℂ :=
    h1_way.symm.trans h2_way
  have hdouble : (2 : ℂ) * ⟪u, weakDeriv l hl u1⟫_ℂ = 0 := by
    rw [two_mul]
    nth_rw 2 [heq_neg]
    rw [add_neg_cancel]
  exact (mul_eq_zero.mp hdouble).resolve_left (by norm_num)

/-- Quantitative Erratum 3 bound: for the first Dirichlet sine mode `\psi = e_0` (`l > 0`),
`\|A^{-1/2} \psi_x\| \le \frac{1}{2} \|\psi\|`, since `\langle e_0, \partial_x e_0 \rangle = 0`
and `\mu_k \ge 4 \mu_0` for all `k \ge 1`. -/
theorem norm_fracNegPow_half_weakDeriv_le_half_of_first_mode {l : ℝ} (hl : 0 < l) :
    ‖fracNegPowCLM l hl (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        (weakDeriv l hl ⟨sineBasis l hl 0, sineBasis_mem_h1ZeroSubmodule hl 0⟩)‖ ≤
      (1 / 2 : ℝ) * ‖sineBasis l hl 0‖ := by
  let ψ : h1ZeroSubmodule l := ⟨sineBasis l hl 0, sineBasis_mem_h1ZeroSubmodule hl 0⟩
  let w : L2Interval l := fracNegPowCLM l hl (by norm_num : (-1 / 2 : ℝ) ≤ 0) (weakDeriv l hl ψ)
  have hrepr0 : (sineBasis l hl).repr (weakDeriv l hl ψ) 0 = 0 := by
    rw [HilbertBasis.repr_apply_apply]
    exact inner_sineMode0_weakDeriv_sineMode0 hl
  have hw_sum : Summable fun k : ℕ ↦ ‖(sineBasis l hl).repr w k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) ((sineBasis l hl).repr w)).summable
  have hwd_sum : Summable fun k : ℕ ↦ ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.hasSum_norm (p := 2) (by norm_num) ((sineBasis l hl).repr (weakDeriv l hl ψ))).summable
  have hsq_le : ‖w‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖sineBasis l hl 0‖) ^ 2 := by
    rw [norm_sq_eq_tsum l hl w]
    have hterm_eq : ∀ k : ℕ, ‖(sineBasis l hl).repr w k‖ ^ 2 =
        (dirichletEigval l k)⁻¹ * ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 := by
      intro k
      have hk_pos : 0 < dirichletEigval l k := dirichletEigval_pos hl k
      rw [sineBasis_repr_fracNegPowCLM, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hk_pos.le _), mul_pow,
        ← Real.rpow_two (dirichletEigval l k ^ (-1 / 2 : ℝ)),
        ← Real.rpow_mul hk_pos.le, show (-1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
    have hterm_le : ∀ k : ℕ,
        (dirichletEigval l k)⁻¹ * ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 ≤
          (4 * dirichletEigval l 0)⁻¹ * ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 := by
      intro k
      by_cases hk : k = 0
      · subst hk; simp [hrepr0]
      · have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by
          have hkpos : 1 ≤ k := Nat.pos_of_ne_zero hk
          exact_mod_cast Nat.succ_le_succ hkpos
        have h4 : 4 * dirichletEigval l 0 ≤ dirichletEigval l k := by
          rw [dirichletEigval_apply, dirichletEigval_apply]
          have hpi : 0 < Real.pi / l := div_pos Real.pi_pos hl
          have hmul : 2 * (Real.pi / l) ≤ ((k : ℝ) + 1) * (Real.pi / l) :=
            mul_le_mul_of_nonneg_right hk1 hpi.le
          have hsq := sq_le_sq₀ (by positivity) (by positivity) |>.mpr hmul
          have h4eq : 4 * (((0 : ℝ) + 1) * Real.pi / l) ^ 2 = (2 * (Real.pi / l)) ^ 2 := by ring
          have hkeq : (((k : ℝ) + 1) * Real.pi / l) ^ 2 =
              (((k : ℝ) + 1) * (Real.pi / l)) ^ 2 := by ring
          linarith
        have hinv : (dirichletEigval l k)⁻¹ ≤ (4 * dirichletEigval l 0)⁻¹ :=
          inv_anti₀ (by positivity [dirichletEigval_pos hl 0]) h4
        exact mul_le_mul_of_nonneg_right hinv (sq_nonneg _)
    calc
      ∑' k : ℕ, ‖(sineBasis l hl).repr w k‖ ^ 2
          = ∑' k : ℕ,
              (dirichletEigval l k)⁻¹ * ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 :=
            tsum_congr hterm_eq
      _ ≤ ∑' k : ℕ,
              (4 * dirichletEigval l 0)⁻¹ *
                ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 := by
            refine Summable.tsum_le_tsum hterm_le ?_ (hwd_sum.mul_left _)
            exact hw_sum.congr hterm_eq
      _ = (4 * dirichletEigval l 0)⁻¹ *
              ∑' k : ℕ, ‖(sineBasis l hl).repr (weakDeriv l hl ψ) k‖ ^ 2 :=
            tsum_mul_left
      _ = (4 * dirichletEigval l 0)⁻¹ * ‖weakDeriv l hl ψ‖ ^ 2 := by
            rw [← norm_sq_eq_tsum l hl (weakDeriv l hl ψ)]
      _ = (4 * dirichletEigval l 0)⁻¹ * dirichletEigval l 0 := by
            rw [norm_weakDeriv_sineBasis_sq hl 0]
      _ = ((1 / 2 : ℝ) * ‖sineBasis l hl 0‖) ^ 2 := by
            rw [norm_sineBasis_eq_one hl 0, mul_one]
            field_simp [(dirichletEigval_pos hl 0).ne']
            norm_num
  exact (sq_le_sq₀ (norm_nonneg w) (by positivity)).mp hsq_le

/-- **Erratum 3 (`DWCNTsFredy.tex:1315, 1364`)**: for every `l > 0`, the first Dirichlet sine
mode `\psi = e_0 \in H_0^1(0, l)` satisfies `\|A^{-1/2} \psi_x\| < \|\psi\|`, refuting the
paper's claimed equality `\|A^{-1/2} \psi_x\| = \|\psi\|`. -/
theorem norm_fracNegPow_half_weakDeriv_lt_of_first_mode {l : ℝ} (hl : 0 < l) :
    ‖fracNegPowCLM l hl (by norm_num : (-1 / 2 : ℝ) ≤ 0)
        (weakDeriv l hl ⟨sineBasis l hl 0, sineBasis_mem_h1ZeroSubmodule hl 0⟩)‖ <
      ‖sineBasis l hl 0‖ := by
  refine (norm_fracNegPow_half_weakDeriv_le_half_of_first_mode hl).trans_lt ?_
  rw [norm_sineBasis_eq_one hl 0]
  norm_num

end Erratum3

/-! ### 5. Erratum 4 (`DWCNTsFredy.tex:1440`): Failure of Literal `\eqref{Eq01ParaA12z}` -/

section Erratum4

/-- Concrete DWCNT System 02 parameter witness with `\beta_1 = 1, \beta_2 = 1, \beta_3 = 0` and all
other positive parameters equal to `1`. -/
def erratum4Coeffs : NanotubeSystem2Coeffs where
  l := 1
  ρ₁ := 1
  ρ₂ := 1
  ρ₃ := 1
  ρ₄ := 1
  ρ₅ := 1
  κ₁ := 1
  κ₂ := 1
  b₁ := 1
  b₂ := 1
  jmath := 1
  γ₁ := 1
  γ₂ := 1
  γ₃ := 1
  K := 1
  δ := 1
  hl := zero_lt_one
  hρ₁ := zero_lt_one
  hρ₂ := zero_lt_one
  hρ₃ := zero_lt_one
  hρ₄ := zero_lt_one
  hρ₅ := zero_lt_one
  hκ₁ := zero_lt_one
  hκ₂ := zero_lt_one
  hb₁ := zero_lt_one
  hb₂ := zero_lt_one
  hjmath := zero_lt_one
  hγ₁ := zero_lt_one
  hγ₂ := zero_lt_one
  hγ₃ := zero_lt_one
  hK := zero_lt_one
  hδ := zero_lt_one
  β₁ := 1
  β₂ := 1
  β₃ := 0
  hβ₁ := ⟨zero_le_one, le_rfl⟩
  hβ₂ := ⟨zero_le_one, le_rfl⟩
  hβ₃ := ⟨le_rfl, zero_le_one⟩

/-- Definitional unfolding of `erratum4Coeffs`. -/
theorem erratum4Coeffs_def :
    erratum4Coeffs =
      { l := 1, ρ₁ := 1, ρ₂ := 1, ρ₃ := 1, ρ₄ := 1, ρ₅ := 1, κ₁ := 1, κ₂ := 1, b₁ := 1,
        b₂ := 1, jmath := 1, γ₁ := 1, γ₂ := 1, γ₃ := 1, K := 1, δ := 1, hl := zero_lt_one,
        hρ₁ := zero_lt_one, hρ₂ := zero_lt_one, hρ₃ := zero_lt_one, hρ₄ := zero_lt_one,
        hρ₅ := zero_lt_one, hκ₁ := zero_lt_one, hκ₂ := zero_lt_one, hb₁ := zero_lt_one,
        hb₂ := zero_lt_one, hjmath := zero_lt_one, hγ₁ := zero_lt_one, hγ₂ := zero_lt_one,
        hγ₃ := zero_lt_one, hK := zero_lt_one, hδ := zero_lt_one, β₁ := 1, β₂ := 1, β₃ := 0,
        hβ₁ := ⟨zero_le_one, le_rfl⟩, hβ₂ := ⟨zero_le_one, le_rfl⟩,
        hβ₃ := ⟨le_rfl, zero_le_one⟩ } := by
  rfl

/-- Parameter accessor `erratum4Coeffs.β₁ = 1`. -/
@[simp]
theorem erratum4Coeffs_β₁ : erratum4Coeffs.β₁ = 1 := by rfl

/-- Parameter accessor `erratum4Coeffs.β₂ = 1`. -/
@[simp]
theorem erratum4Coeffs_β₂ : erratum4Coeffs.β₂ = 1 := by rfl

/-- Parameter accessor `erratum4Coeffs.β₃ = 0`. -/
@[simp]
theorem erratum4Coeffs_β₃ : erratum4Coeffs.β₃ = 0 := by rfl

private lemma fracPowLinear_of_zero {l : ℝ} (hl : 0 < l) {σ : ℝ} (hσ : σ = 0)
    (u : fracSubmodule l hl σ) : fracPowLinear l hl σ u = (u : L2Interval l) := by
  subst hσ
  exact fracPow_zero_apply hl u

/-- General single-mode counterexample to the literal `\eqref{Eq01ParaA12z}` inequality
(`DWCNTsFredy.tex:1440`, written with `\beta_2` in place of `\beta_3`): for any
`P : NanotubeSystem2Coeffs` with `P.β₂ = 1` and `P.β₃ = 0`, no constant `C > 0` makes the literal
estimate hold uniformly for `lam > 1` and `U ∈ opB2Domain P`. -/
theorem paper_eq01ParaA12z_false_of_coeffs (P : NanotubeSystem2Coeffs)
    (hβ₂ : P.β₂ = 1) (hβ₃ : P.β₃ = 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), 1 < lam → ∀ (U : opB2Domain P),
      let F : PhaseSpace2 P := ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 P) - opB2 P U
      |lam| * ‖weakDeriv P.l P.hl U.1.z‖ ^ 2 ≤
        C * |lam| ^ ((1 - 3 * P.β₂) / (1 + P.β₂)) *
          (|lam| ^ (2 * P.β₂ / (1 + P.β₂)) * ‖F‖ * ‖(U : PhaseSpace2 P)‖ + ‖F‖ ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  let c₀ : ℝ := (P.l / Real.pi) ^ 2
  let M₁ : ℝ := 2 * P.b₂ + 2 * P.κ₂ * c₀
  let M₂ : ℝ := P.ρ₃ * (P.κ₂ / P.ρ₃) ^ 2 +
    P.ρ₄ * (P.γ₃ / P.ρ₄) ^ 2 * ((P.b₂ + P.κ₂ * c₀) / P.ρ₄) + 1
  let M_rhs : ℝ := (M₁ + M₂) / 2 + M₂
  let R : ℝ := max 1 (C * M_rhs)
  have hM_rhs : 0 < M_rhs := by
    have hc₀ : 0 < c₀ := by positivity [Real.pi_pos, P.hl]
    have hM₁ : 0 < M₁ := by positivity [P.hb₂, P.hκ₂]
    have hM₂ : 0 < M₂ := by positivity [P.hρ₃, P.hρ₄, P.hb₂, P.hκ₂]
    positivity
  have hR : 1 ≤ R := le_max_left 1 (C * M_rhs)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  obtain ⟨k, hk⟩ := ((tendsto_dirichletEigval P.hl).eventually_gt_atTop
    ((P.ρ₄ / P.b₂) * R ^ 2)).exists
  let μ : ℝ := dirichletEigval P.l k
  have hμ_pos : 0 < μ := dirichletEigval_pos P.hl k
  have hμ_low : 1 ≤ c₀ * μ := by
    have hlow := sq_pi_div_le_dirichletEigval P.hl k
    have h1 : 1 = c₀ * (Real.pi / P.l) ^ 2 := by
      dsimp only [c₀]
      field_simp [Real.pi_pos.ne', P.hl.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  let lam : ℝ := Real.sqrt ((P.b₂ * μ + P.κ₂) / P.ρ₄)
  have hlam_sq : lam ^ 2 = (P.b₂ * μ + P.κ₂) / P.ρ₄ :=
    Real.sq_sqrt (by positivity [P.hb₂, P.hκ₂, P.hρ₄])
  have hlam_gt_R : R < lam := by
    refine Real.lt_sqrt_of_sq_lt ?_
    have hmul : P.ρ₄ * R ^ 2 < P.b₂ * μ := by
      have hk' : (P.ρ₄ / P.b₂) * R ^ 2 < μ := hk
      calc
        P.ρ₄ * R ^ 2 = P.b₂ * ((P.ρ₄ / P.b₂) * R ^ 2) := by
          field_simp [P.hb₂.ne']
        _ < P.b₂ * μ := mul_lt_mul_of_pos_left hk' P.hb₂
    rw [lt_div_iff₀ P.hρ₄]
    linarith only [hmul, P.hκ₂]
  have hlam_gt_1 : 1 < lam := lt_of_le_of_lt hR hlam_gt_R
  have hlam_pos : 0 < lam := lt_trans zero_lt_one hlam_gt_1
  let e : L2Interval P.l := sineBasis P.l P.hl k
  have he_h1 : e ∈ h1ZeroSubmodule P.l := sineBasis_mem_h1ZeroSubmodule P.hl k
  have he_h2 : e ∈ h2DirichletSubmodule P.l := sineBasis_mem_h2DirichletSubmodule P.hl k
  let U : PhaseSpace2 P :=
    ⟨0, 0, 0, 0, 0, 0, ⟨e, he_h1⟩, ((lam : ℂ) * Complex.I) • e, 0⟩
  have hUφ0 : (U.φ : L2Interval P.l) = 0 := rfl
  have hUψ0 : (U.ψ : L2Interval P.l) = 0 := rfl
  have hUy0 : (U.y : L2Interval P.l) = 0 := rfl
  have hUu0 : U.u = 0 := rfl
  have hUv0 : U.v = 0 := rfl
  have hUs0 : U.s = 0 := rfl
  have hUθ0 : U.θ = 0 := rfl
  have hφ2 : (U.φ : L2Interval P.l) ∈ h2DirichletSubmodule P.l := hUφ0 ▸ Submodule.zero_mem _
  have hψ2 : (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l := hUψ0 ▸ Submodule.zero_mem _
  have hy2 : (U.y : L2Interval P.l) ∈ h2DirichletSubmodule P.l := hUy0 ▸ Submodule.zero_mem _
  have hθ2 : U.θ ∈ h2DirichletSubmodule P.l := hUθ0 ▸ Submodule.zero_mem _
  have hv2 : U.v ∈ h2DirichletSubmodule P.l := hUv0 ▸ Submodule.zero_mem _
  have hu_β : U.u ∈ fracSubmodule P.l P.hl P.β₁ := hUu0 ▸ Submodule.zero_mem _
  have hs_β : U.s ∈ fracSubmodule P.l P.hl P.β₂ := hUs0 ▸ Submodule.zero_mem _
  have hfin := opB2_eq_termwise_of_mem (P := P) (U := U)
    (Submodule.zero_mem _) (Submodule.zero_mem _)
    (Submodule.zero_mem _) (Submodule.smul_mem _ _ he_h1)
    hφ2 hψ2 hy2 he_h2 hθ2 hv2 hu_β hs_β
    (Submodule.smul_mem _ _ (sineBasis_mem_fracSubmodule P.l P.hl P.β₃ k))
  obtain ⟨hU, hBu, hBv, hBs, hBw, hBθ⟩ := hfin
  let Udom : opB2Domain P := ⟨U, hU⟩
  let F : PhaseSpace2 P := ((lam : ℂ) * Complex.I) • (Udom : PhaseSpace2 P) - opB2 P Udom
  have hineq := hbound lam hlam_gt_1 Udom
  dsimp only at hineq
  have hU_sq : ‖(Udom : PhaseSpace2 P)‖ ^ 2 = 2 * (P.b₂ * μ + P.κ₂) := by
    change ‖U‖ ^ 2 = _
    rw [PhaseSpace2.norm_sq_eq]
    have hw_norm : ‖((lam : ℂ) * Complex.I) • e‖ ^ 2 = lam ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg hlam_pos.le, norm_sineBasis_eq_one P.hl k, mul_one]
    have hz_wd : ‖weakDeriv P.l P.hl (⟨e, he_h1⟩ : h1ZeroSubmodule P.l)‖ ^ 2 = μ :=
      norm_weakDeriv_sineBasis_sq P.hl k
    have hz_norm : ‖(0 : L2Interval P.l) - e‖ ^ 2 = 1 := by
      rw [zero_sub, norm_neg, norm_sineBasis_eq_one P.hl k, one_pow]
    dsimp only [U]
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    rw [hw_norm, hz_wd, hz_norm, hlam_sq]
    field_simp [P.hρ₄.ne']
    ring
  have hF_φ : F.φ = 0 := by
    ext1
    change ((lam : ℂ) * Complex.I) • (Udom.1.φ : L2Interval P.l) -
      ((opB2 P Udom).φ : L2Interval P.l) = 0
    rw [opB2_φ]
    change ((lam : ℂ) * Complex.I) • (0 : L2Interval P.l) - (0 : L2Interval P.l) = 0
    simp
  have hF_u : F.u = 0 := by
    change ((lam : ℂ) * Complex.I) • U.u - (opB2 P ⟨U, hU⟩).u = 0
    rw [hBu, dirichletLaplacian_eq_zero_of_eq P.hl hφ2 hUφ0,
      fracPowLinear_eq_zero_of_eq P.hl hu_β hUu0]
    simp [U]
  have hF_ψ : F.ψ = 0 := by
    ext1
    change ((lam : ℂ) * Complex.I) • (Udom.1.ψ : L2Interval P.l) -
      ((opB2 P Udom).ψ : L2Interval P.l) = 0
    rw [opB2_ψ]
    change ((lam : ℂ) * Complex.I) • (0 : L2Interval P.l) - (0 : L2Interval P.l) = 0
    simp
  have hF_v : F.v = 0 := by
    change ((lam : ℂ) * Complex.I) • U.v - (opB2 P ⟨U, hU⟩).v = 0
    rw [hBv, dirichletLaplacian_eq_zero_of_eq P.hl hψ2 hUψ0,
      dirichletLaplacian_eq_zero_of_eq P.hl hθ2 hUθ0]
    simp [U]
  have hF_y : F.y = 0 := by
    ext1
    change ((lam : ℂ) * Complex.I) • (Udom.1.y : L2Interval P.l) -
      ((opB2 P Udom).y : L2Interval P.l) = 0
    rw [opB2_y]
    change ((lam : ℂ) * Complex.I) • (0 : L2Interval P.l) - (0 : L2Interval P.l) = 0
    simp
  have hF_z : F.z = 0 := by
    ext1
    change ((lam : ℂ) * Complex.I) • (Udom.1.z : L2Interval P.l) -
      ((opB2 P Udom).z : L2Interval P.l) = 0
    rw [opB2_z]
    change ((lam : ℂ) * Complex.I) • e - ((lam : ℂ) * Complex.I) • e = 0
    exact sub_self _
  have hF_θ : F.θ = 0 := by
    change ((lam : ℂ) * Complex.I) • U.θ - (opB2 P ⟨U, hU⟩).θ = 0
    rw [hBθ, dirichletLaplacian_eq_zero_of_eq P.hl hθ2 hUθ0]
    simp [U]
  have hF_s : F.s = (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl ⟨e, he_h1⟩ := by
    change ((lam : ℂ) * Complex.I) • U.s - (opB2 P ⟨U, hU⟩).s = _
    rw [hBs, dirichletLaplacian_eq_zero_of_eq P.hl hy2 hUy0,
      fracPowLinear_eq_zero_of_eq P.hl hs_β hUs0]
    have hy_sub : (U.y : L2Interval P.l) - (U.φ : L2Interval P.l) = 0 := by simp [U]
    have hUz : U.z = ⟨e, he_h1⟩ := rfl
    rw [hy_sub, hUs0, hUz]
    simp
  have hF_w : F.w = ((P.γ₃ / P.ρ₄ : ℂ) * ((lam : ℂ) * Complex.I)) • e := by
    change ((lam : ℂ) * Complex.I) • U.w - (opB2 P ⟨U, hU⟩).w = _
    rw [hBw]
    have hAz : dirichletLaplacian P.l P.hl ⟨(U.z : L2Interval P.l), he_h2⟩ = (μ : ℂ) • e := by
      change dirichletLaplacian P.l P.hl ⟨e, he_h2⟩ = _
      exact dirichletLaplacian_sineBasis P.hl k
    have hAw : fracPowLinear P.l P.hl P.β₃
        ⟨U.w, Submodule.smul_mem _ _ (sineBasis_mem_fracSubmodule P.l P.hl P.β₃ k)⟩ = U.w :=
      fracPowLinear_of_zero P.hl hβ₃ _
    have hy0 : weakDeriv P.l P.hl U.y = 0 := by
      have hyz : U.y = 0 := rfl
      rw [hyz, map_zero]
    rw [hAz, hAw, hy0]
    have hUz : (U.z : L2Interval P.l) = e := rfl
    have hUw : U.w = ((lam : ℂ) * Complex.I) • e := rfl
    rw [hUz, hUw, zero_sub, smul_neg, smul_smul, smul_smul, smul_smul]
    have hlam_c : ((lam : ℂ) * Complex.I) * ((lam : ℂ) * Complex.I) =
        -(((P.b₂ * μ + P.κ₂) / P.ρ₄ : ℝ) : ℂ) := by
      rw [show ((lam : ℂ) * Complex.I) * ((lam : ℂ) * Complex.I) =
          ((lam ^ 2 : ℝ) : ℂ) * (Complex.I * Complex.I) by push_cast; ring,
        Complex.I_mul_I, hlam_sq]
      ring
    rw [hlam_c]
    simp only [← neg_smul, ← add_smul, ← sub_smul]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr P.hρ₄.ne']
    ring
  have hF_sq : ‖F‖ ^ 2 =
      P.ρ₃ * (P.κ₂ / P.ρ₃) ^ 2 * μ +
        P.ρ₄ * (P.γ₃ / P.ρ₄) ^ 2 * ((P.b₂ * μ + P.κ₂) / P.ρ₄) := by
    rw [PhaseSpace2.norm_sq_eq, hF_φ, hF_u, hF_ψ, hF_v, hF_y, hF_z, hF_θ, hF_s, hF_w]
    have hs_norm : ‖(P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl ⟨e, he_h1⟩‖ ^ 2 =
        (P.κ₂ / P.ρ₃) ^ 2 * μ := by
      rw [norm_smul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg P.hκ₂.le, Real.norm_of_nonneg P.hρ₃.le, mul_pow,
        norm_weakDeriv_sineBasis_sq P.hl k]
    have hw_norm : ‖((P.γ₃ / P.ρ₄ : ℂ) * ((lam : ℂ) * Complex.I)) • e‖ ^ 2 =
        (P.γ₃ / P.ρ₄) ^ 2 * ((P.b₂ * μ + P.κ₂) / P.ρ₄) := by
      rw [norm_smul, norm_mul, norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg P.hγ₃.le,
        Real.norm_of_nonneg P.hρ₄.le, Real.norm_of_nonneg hlam_pos.le,
        norm_sineBasis_eq_one P.hl k, mul_one, mul_pow, hlam_sq]
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
    rw [hs_norm, hw_norm]
    ring
  have hU_le : ‖(Udom : PhaseSpace2 P)‖ ^ 2 ≤ M₁ * μ := by
    rw [hU_sq]
    have h1 : P.κ₂ * 1 ≤ P.κ₂ * (c₀ * μ) := mul_le_mul_of_nonneg_left hμ_low P.hκ₂.le
    calc
      2 * (P.b₂ * μ + P.κ₂) ≤ 2 * (P.b₂ * μ + P.κ₂ * (c₀ * μ)) := by linarith only [h1]
      _ = M₁ * μ := by dsimp only [M₁]; ring
  have hF_le : ‖F‖ ^ 2 ≤ M₂ * μ := by
    rw [hF_sq]
    have h1 : P.κ₂ * 1 ≤ P.κ₂ * (c₀ * μ) := mul_le_mul_of_nonneg_left hμ_low P.hκ₂.le
    have hterm : P.b₂ * μ + P.κ₂ ≤ (P.b₂ + P.κ₂ * c₀) * μ := by linarith only [h1]
    have hterm_div : (P.b₂ * μ + P.κ₂) / P.ρ₄ ≤ (P.b₂ + P.κ₂ * c₀) / P.ρ₄ * μ := by
      calc (P.b₂ * μ + P.κ₂) / P.ρ₄
          ≤ ((P.b₂ + P.κ₂ * c₀) * μ) / P.ρ₄ := div_le_div_of_nonneg_right hterm P.hρ₄.le
        _ = (P.b₂ + P.κ₂ * c₀) / P.ρ₄ * μ := by ring
    have hcoeff : 0 ≤ P.ρ₄ * (P.γ₃ / P.ρ₄) ^ 2 := by positivity [P.hρ₄]
    have hmul := mul_le_mul_of_nonneg_left hterm_div hcoeff
    have hm2 : M₂ * μ = (P.ρ₃ * (P.κ₂ / P.ρ₃) ^ 2 +
        P.ρ₄ * (P.γ₃ / P.ρ₄) ^ 2 * ((P.b₂ + P.κ₂ * c₀) / P.ρ₄)) * μ + μ := by
      dsimp only [M₂]; ring
    linarith only [hmul, hm2, hμ_pos]
  have hFU_le : ‖F‖ * ‖(Udom : PhaseSpace2 P)‖ ≤ (M₁ + M₂) / 2 * μ := by
    have hsq : 2 * (‖F‖ * ‖(Udom : PhaseSpace2 P)‖) ≤ ‖F‖ ^ 2 + ‖(Udom : PhaseSpace2 P)‖ ^ 2 := by
      rw [← mul_assoc]
      exact two_mul_le_add_sq ‖F‖ ‖(Udom : PhaseSpace2 P)‖
    linarith only [hsq, hF_le, hU_le]
  have hrhs_exp1 : (1 - 3 * P.β₂) / (1 + P.β₂) = -1 := by rw [hβ₂]; norm_num
  have hrhs_exp2 : 2 * P.β₂ / (1 + P.β₂) = 1 := by rw [hβ₂]; norm_num
  rw [hrhs_exp1, hrhs_exp2, abs_of_pos hlam_pos, Real.rpow_neg_one, Real.rpow_one] at hineq
  have hlhs_eq : lam * ‖weakDeriv P.l P.hl Udom.1.z‖ ^ 2 = lam * μ := by
    change lam * ‖weakDeriv P.l P.hl ⟨e, he_h1⟩‖ ^ 2 = _
    rw [norm_weakDeriv_sineBasis_sq P.hl k]
  have hrhs_le : C * lam⁻¹ * (lam * ‖F‖ * ‖(Udom : PhaseSpace2 P)‖ + ‖F‖ ^ 2) ≤
      C * M_rhs * μ := by
    have hinner : lam⁻¹ * (lam * ‖F‖ * ‖(Udom : PhaseSpace2 P)‖ + ‖F‖ ^ 2) =
        ‖F‖ * ‖(Udom : PhaseSpace2 P)‖ + lam⁻¹ * ‖F‖ ^ 2 := by
      field_simp [hlam_pos.ne']
    have hlam_inv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_gt_1.le
    have hlam_inv_f : lam⁻¹ * ‖F‖ ^ 2 ≤ ‖F‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) hlam_inv_le
    rw [mul_assoc, hinner]
    have hsum_le : ‖F‖ * ‖(Udom : PhaseSpace2 P)‖ + lam⁻¹ * ‖F‖ ^ 2 ≤ M_rhs * μ := by
      have hmr : M_rhs * μ = (M₁ + M₂) / 2 * μ + M₂ * μ := by dsimp only [M_rhs]; ring
      linarith only [hFU_le, hlam_inv_f, hF_le, hmr]
    exact (mul_le_mul_of_nonneg_left hsum_le hC.le).trans_eq (mul_assoc _ _ _).symm
  have hcontr : lam * μ ≤ C * M_rhs * μ := (hlhs_eq.symm.trans_le hineq).trans hrhs_le
  have hstrict : C * M_rhs * μ < lam * μ :=
    mul_lt_mul_of_pos_right (lt_of_le_of_lt (le_max_right 1 (C * M_rhs)) hlam_gt_R) hμ_pos
  exact not_lt_of_ge hcontr hstrict

/-- **Erratum 4 (`DWCNTsFredy.tex:1440`)**: the literal inequality `\eqref{Eq01ParaA12z}` (written
with `\beta_2` instead of `\beta_3`) fails on `erratum4Coeffs` (`\beta_1 = \beta_2 = 1`,
`\beta_3 = 0`) along the single-mode family `z = e_k`, `w = i \sqrt{\mu_k + 1}\, e_k`. -/
theorem paper_eq01ParaA12z_false :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ (lam : ℝ), 1 < lam → ∀ (U : opB2Domain erratum4Coeffs),
      let F : PhaseSpace2 erratum4Coeffs :=
        ((lam : ℂ) * Complex.I) • (U : PhaseSpace2 erratum4Coeffs) - opB2 erratum4Coeffs U
      |lam| * ‖weakDeriv erratum4Coeffs.l erratum4Coeffs.hl U.1.z‖ ^ 2 ≤
        C * |lam| ^ ((1 - 3 * erratum4Coeffs.β₂) / (1 + erratum4Coeffs.β₂)) *
          (|lam| ^ (2 * erratum4Coeffs.β₂ / (1 + erratum4Coeffs.β₂)) *
            ‖F‖ * ‖(U : PhaseSpace2 erratum4Coeffs)‖ + ‖F‖ ^ 2) :=
  paper_eq01ParaA12z_false_of_coeffs erratum4Coeffs rfl rfl

end Erratum4

end Papers.arxiv_2309_04906
