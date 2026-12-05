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

public import Papers.arxiv_2309_04906.PhaseSpaces
public import Papers.arxiv_2309_04906.SemigroupTools

import TauCeti.Analysis.Normed.Operator.Resolvent.LowerBound

/-!
# Well-Posedness and Higher Regularity of DWCNT System 01

This module defines the coupled maximal dissipative operator $\mathbb{B}_1$ for System 01 of
`arXiv:2309.04906v1` on `PhaseSpace1 P`, establishes density of its domain, its exact dissipation
identity, dissipativity, $0 \in \rho(\mathbb{B}_1)$, contraction $C_0$-semigroup generation, mild
well-posedness, $C^{k-j}([0, +\infty), \mathfrak{D}(\mathbb{B}_1^j))$ regularity, and the
Hille–Yosida characterization under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2309.04906».MemOpB1Domain`, `Papers.«arxiv-2309.04906».opB1Domain`,
  `Papers.«arxiv-2309.04906».opB1`, `Papers.«arxiv-2309.04906».opB1_eq_termwise_of_mem`
* `Papers.«arxiv-2309.04906».dense_opB1_domain`, `Papers.«arxiv-2309.04906».re_inner_opB1_eq`,
  `Papers.«arxiv-2309.04906».dissipative_opB1`,
  `Papers.«arxiv-2309.04906».mechanicalSubspace1`,
  `Papers.«arxiv-2309.04906».zero_mem_resolventSet_opB1`
* `Papers.«arxiv-2309.04906».semigroup1`,
  `Papers.«arxiv-2309.04906».system1_mild_and_classical_regularity`,
  `Papers.«arxiv-2309.04906».system1_hilleYosida`

## Source correspondence

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), Section 2, lines 340–429: operator `\mathbb{B}_1`
  `\eqref{operadorAgamma}`, domain `\eqref{dominioB}`, dissipativity `\eqref{disipative}`,
  Theorem `\ref{TLiuZ}`, mild and higher regularity, and Hille–Yosida Theorem `\ref{THY}`.

## Formalization notes

* `DWCNTsFredy.tex` (`arXiv:2309.04906v1`), lines 393–396 (`\eqref{dominioB}`): the printed
  decoupled domain requires `(\varphi, \psi, y, z) \in \mathfrak{D}(A)^4` and `\theta \in
  \mathfrak{D}(A^{1/2}) \cap H^3(0, l)` separately, which is not invariant under
  `\mathbb{B}_1^{-1}` when `\tau_i > 1/2` (`u, s, w` only lie in `\mathfrak{D}(A^{1/2})`) and
  does not enforce `A\theta \in H_0^1`. `opB1Domain P` formalizes the sharp coupled maximal domain
  (`\kappa_1 \varphi + \gamma_1 A^{\tau_1 - 1} u \in \mathfrak{D}(A)`, etc., and `\theta \in
  \mathfrak{D}(A^{3/2})`), and `opB1_eq_termwise_of_mem` proves agreement with
  `\eqref{operadorAgamma}` on the decoupled regular subspace.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace LinearPMap NNReal Real

namespace Papers.arxiv_2309_04906

open TauCeti.Semigroups

/-! ### 1. Fractional Negative-Power and Weak Regularity Helpers -/

section Helpers

/-- Applying `fracNegPowCLM` of order `σ ≤ 0` raises fractional Sobolev regularity from `α` to
`α - σ`. -/
theorem sys1_fracNegPowCLM_mem_fracSubmodule_of_mem {l : ℝ} (hl : 0 < l) {α σ : ℝ} (hσ : σ ≤ 0)
    {u : L2Interval l} (hu : u ∈ fracSubmodule l hl α) :
    fracNegPowCLM l hl hσ u ∈ fracSubmodule l hl (α - σ) := by
  rw [mem_fracSubmodule_iff, memFracDomain_iff] at hu ⊢
  refine hu.congr fun k ↦ ?_
  rw [sineBasis_repr_fracNegPowCLM, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (dirichletEigval_pos hl k).le _), mul_pow,
    ← Real.rpow_two (dirichletEigval l k ^ σ), ← Real.rpow_mul (dirichletEigval_pos hl k).le,
    mul_comm σ 2, ← mul_assoc, ← Real.rpow_add (dirichletEigval_pos hl k)]
  ring_nf

/-- For `τ ∈ [0, 1]` and `u ∈ H_0^1(0, l)`, `A^{τ - 1} u` belongs to `H_0^1(0, l)`. -/
theorem sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero {l : ℝ} (hl : 0 < l) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) {u : L2Interval l} (hu : u ∈ h1ZeroSubmodule l) :
    fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u ∈ h1ZeroSubmodule l := by
  rw [← fracSubmodule_half_eq_h1Zero l hl] at hu ⊢
  exact fracSubmodule_mono hl (by linarith [hτ.2] : (1 / 2 : ℝ) ≤ 1 / 2 - (τ - 1))
    (sys1_fracNegPowCLM_mem_fracSubmodule_of_mem hl (sub_nonpos.mpr hτ.2) hu)

/-- Elements of `fracSubmodule l hl (3 / 2)` belong to `h2DirichletSubmodule l`. -/
theorem sys1_mem_h2Dirichlet_of_three_halves {l : ℝ} (hl : 0 < l) {θ : L2Interval l}
    (hθ : θ ∈ fracSubmodule l hl (3 / 2)) : θ ∈ h2DirichletSubmodule l := by
  rw [← fracSubmodule_one_eq_h2Dirichlet l hl]; exact fracSubmodule_mono hl (by norm_num) hθ

/-- If `θ ∈ \mathfrak{D}(A^{3/2})`, then `A\theta \in H_0^1(0, l)`. -/
theorem sys1_dirichletLaplacian_mem_h1Zero_of_three_halves {l : ℝ} (hl : 0 < l)
    {θ : L2Interval l} (hθ : θ ∈ fracSubmodule l hl (3 / 2)) :
    dirichletLaplacian l hl ⟨θ, sys1_mem_h2Dirichlet_of_three_halves hl hθ⟩ ∈
      h1ZeroSubmodule l := by
  have hθ1 : θ ∈ fracSubmodule l hl 1 := fracSubmodule_mono hl (by norm_num) hθ
  rw [← fracPow_one_eq_dirichletLaplacian hl hθ1 (sys1_mem_h2Dirichlet_of_three_halves hl hθ),
    ← fracSubmodule_half_eq_h1Zero l hl, fracPowLinear_mem_fracSubmodule_iff hl]
  simpa only [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] using hθ

private lemma dirichletLaplacian_fracNegPowCLM_neg_one_mem {l : ℝ} (hl : 0 < l)
    {g : L2Interval l} (hg : g ∈ h1ZeroSubmodule l) :
    fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) g ∈ fracSubmodule l hl (3 / 2) := by
  rw [← fracSubmodule_half_eq_h1Zero l hl] at hg
  simpa only [show (1 / 2 : ℝ) - (-1 : ℝ) = 3 / 2 by norm_num] using
    sys1_fracNegPowCLM_mem_fracSubmodule_of_mem hl (by norm_num : (-1 : ℝ) ≤ 0) hg

private lemma dirichletLaplacian_fracNegPowCLM_neg_one_eq {l : ℝ} (hl : 0 < l) (g : L2Interval l) :
    dirichletLaplacian l hl
        ⟨fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) g,
          (fracSubmodule_one_eq_h2Dirichlet l hl).symm ▸ fracNegPowCLM_mem_fracSubmodule hl
            (α := 1) (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num) g⟩ = g := by
  have h1 := fracNegPowCLM_mem_fracSubmodule hl (α := 1) (by norm_num : (-1 : ℝ) ≤ 0)
    (by norm_num) g
  have h2 : fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) g ∈ h2DirichletSubmodule l :=
    (fracSubmodule_one_eq_h2Dirichlet l hl).symm ▸ h1
  change dirichletLaplacian l hl ⟨_, h2⟩ = g; rw [← fracPow_one_eq_dirichletLaplacian hl h1 h2]
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [sineBasis_repr_fracPow, sineBasis_repr_fracNegPowCLM, ← mul_assoc, ← Complex.ofReal_mul,
    Real.rpow_one, Real.rpow_neg_one, mul_inv_cancel₀ (dirichletEigval_pos hl k).ne',
    Complex.ofReal_one, one_mul]

private lemma fracPow_half_fracNegPow_sub_one {l : ℝ} (hl : 0 < l) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (u : h1ZeroSubmodule l) :
    fracPowLinear l hl (1 / 2)
        ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l),
          (fracSubmodule_half_eq_h1Zero l hl).ge
            (sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2)⟩ =
      fracPowLinear l hl (τ - 1 / 2)
        ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith [hτ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩ := by
  refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [sineBasis_repr_fracPow, sineBasis_repr_fracNegPowCLM, sineBasis_repr_fracPow,
    ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]; ring_nf

/-- Sesquilinear pairing identity for `A^{τ - 1}` (`τ ∈ [0, 1]`):
`\langle \partial_x (A^{τ - 1} u), \partial_x v \rangle = \langle A^{τ/2} u, A^{τ/2} v \rangle`
for all `u, v ∈ H_0^1(0, l)`. -/
theorem sys1_inner_weakDeriv_fracNegPow_sub_one {l : ℝ} (hl : 0 < l) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (u v : h1ZeroSubmodule l) :
    ⟪weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l),
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2⟩, weakDeriv l hl v⟫_ℂ =
      ⟪fracPowLinear l hl (τ / 2) ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith [hτ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩,
        fracPowLinear l hl (τ / 2) ⟨(v : L2Interval l), fracSubmodule_mono hl (by linarith [hτ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge v.2)⟩⟫_ℂ := by
  have hw_h1 := sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2
  have hu_half := (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have hv_half := (fracSubmodule_half_eq_h1Zero l hl).ge v.2
  rw [← inner_fracPow_half_eq_inner_weakDeriv hl ((fracSubmodule_half_eq_h1Zero l hl).ge hw_h1)
      hv_half hw_h1 v.2, fracPow_half_fracNegPow_sub_one hl hτ u]
  exact inner_fracPow_eq_inner_fracPow_of_add_eq hl (by ring)
    (fracSubmodule_mono hl (by linarith [hτ.2]) hu_half) hv_half
    (fracSubmodule_mono hl (by linarith [hτ.2]) hu_half)
    (fracSubmodule_mono hl (by linarith [hτ.2]) hv_half)

/-- Continuous embedding bound `\|A^{τ/2} u\| \le (\pi^2 / l^2)^{(τ - 1)/2} \|u_x\|` for
`τ ∈ [0, 1]` and `u ∈ H_0^1(0, l)`. -/
theorem sys1_norm_fracPow_half_tau_le {l : ℝ} (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (u : h1ZeroSubmodule l) :
    ‖fracPowLinear l hl (τ / 2) ⟨(u : L2Interval l), fracSubmodule_mono hl (by linarith [hτ.2])
        ((fracSubmodule_half_eq_h1Zero l hl).ge u.2)⟩‖ ≤
      ((Real.pi / l) ^ 2) ^ (τ / 2 - 1 / 2) * ‖weakDeriv l hl u‖ := by
  have hu_half := (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have h := norm_fracPow_le_of_le hl (by linarith [hτ.2] : τ / 2 ≤ 1 / 2) ⟨u.1, hu_half⟩
  rwa [norm_fracPow_half_eq_norm_weakDeriv hl hu_half u.2] at h

/-- Continuous embedding bound `\|u\| \le (\pi^2 / l^2)^{-τ/2} \|A^{τ/2} u\|` for
`τ ∈ [0, 1]` and `u ∈ \mathfrak{D}(A^{τ/2})`. -/
theorem sys1_norm_le_fracPow_half_tau {l : ℝ} (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (u : fracSubmodule l hl (τ / 2)) :
    ‖(u : L2Interval l)‖ ≤
      ((Real.pi / l) ^ 2) ^ (-(τ / 2)) * ‖fracPowLinear l hl (τ / 2) u‖ := by
  have hu0 : (u : L2Interval l) ∈ fracSubmodule l hl 0 :=
    (fracSubmodule_zero_eq_top l hl).symm ▸ Submodule.mem_top
  have h := norm_fracPow_le_of_le hl (by linarith [hτ.1] : (0 : ℝ) ≤ τ / 2) u
  rw [← fracPow_zero_apply hl ⟨u.1, hu0⟩]; simpa only [zero_sub] using h

/-- Norm bound `\|\partial_x (A^{τ - 1} u)\| \le (\pi^2 / l^2)^{τ - 1} \|u_x\|` for
`τ ∈ [0, 1]` and `u ∈ H_0^1(0, l)`. -/
theorem sys1_norm_weakDeriv_fracNegPow_sub_one_le {l : ℝ} (hl : 0 < l) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (u : h1ZeroSubmodule l) :
    ‖weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l),
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2⟩‖ ≤
      ((Real.pi / l) ^ 2) ^ (τ - 1) * ‖weakDeriv l hl u‖ := by
  have hw_h1 := sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2
  have hu_half := (fracSubmodule_half_eq_h1Zero l hl).ge u.2
  have hle := norm_fracPow_le_of_le hl (by linarith [hτ.2] : τ - 1 / 2 ≤ 1 / 2) ⟨u.1, hu_half⟩
  rw [norm_fracPow_half_eq_norm_weakDeriv hl hu_half u.2, show τ - 1 / 2 - 1 / 2 = τ - 1 by ring]
    at hle
  rwa [← norm_fracPow_half_eq_norm_weakDeriv hl ((fracSubmodule_half_eq_h1Zero l hl).ge hw_h1)
    hw_h1, fracPow_half_fracNegPow_sub_one hl hτ u]

private lemma mem_h2Dirichlet_and_dirichletLaplacian_eq_of_weak {l : ℝ} (hl : 0 < l)
    (w : h1ZeroSubmodule l) (g : L2Interval l)
    (hweak : ∀ v : h1ZeroSubmodule l,
      ⟪weakDeriv l hl w, weakDeriv l hl v⟫_ℂ = ⟪g, (v : L2Interval l)⟫_ℂ) :
    ∃ hw2 : (w : L2Interval l) ∈ h2DirichletSubmodule l,
      dirichletLaplacian l hl ⟨(w : L2Interval l), hw2⟩ = g := by
  let w₀ : L2Interval l := fracNegPowCLM l hl (by norm_num : (-1 : ℝ) ≤ 0) g
  have hw₀_h2 : w₀ ∈ h2DirichletSubmodule l := (fracSubmodule_one_eq_h2Dirichlet l hl).symm ▸
    fracNegPowCLM_mem_fracSubmodule hl (α := 1) (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num) g
  have hw₀_lap := dirichletLaplacian_fracNegPowCLM_neg_one_eq hl g
  let w₀_h1 : h1ZeroSubmodule l := ⟨w₀, h2DirichletSubmodule_le_h1ZeroSubmodule l hw₀_h2⟩
  let d : h1ZeroSubmodule l := w - w₀_h1
  have hdiff : ⟪weakDeriv l hl d, weakDeriv l hl d⟫_ℂ = 0 := by
    have hw₀_in : ⟪g, (d : L2Interval l)⟫_ℂ = ⟪weakDeriv l hl w₀_h1, weakDeriv l hl d⟫_ℂ :=
      hw₀_lap ▸ inner_dirichletLaplacian_left hl ⟨w₀, hw₀_h2⟩ d
    have hsub := @inner_sub_left ℂ _ _ _ _ (weakDeriv l hl w) (weakDeriv l hl w₀_h1)
      (weakDeriv l hl d)
    rwa [← (weakDeriv l hl).map_sub w w₀_h1, hweak d, hw₀_in, sub_self] at hsub
  have hd0 : (d : L2Interval l) = 0 := norm_le_zero_iff.mp <|
    (norm_le_poincare hl d).trans_eq (by rw [inner_self_eq_zero.mp hdiff, norm_zero, mul_zero])
  have heq : (w : L2Interval l) = w₀ := sub_eq_zero.mp hd0
  exact ⟨heq ▸ hw₀_h2, (congrArg (dirichletLaplacian l hl) (Subtype.ext heq)).trans hw₀_lap⟩

private lemma star_real_div (a b : ℝ) : (starRingEnd ℂ) ((a : ℂ) / b) = (a : ℂ) / b := by
  rw [← Complex.ofReal_div, Complex.conj_ofReal]
private lemma star_neg_real_div (a b : ℝ) :
    (starRingEnd ℂ) (-((a : ℂ) / b)) = -((a : ℂ) / b) := by rw [map_neg, star_real_div]
private lemma star_neg_real_inv (a : ℝ) : (starRingEnd ℂ) (-(a : ℂ)⁻¹) = -(a : ℂ)⁻¹ := by
  rw [map_neg, ← Complex.ofReal_inv, Complex.conj_ofReal]

private lemma lap_add_of_eq {l : ℝ} (hl : 0 < l) {x₁ x₂ x : L2Interval l}
    (hx₁ : x₁ ∈ h2DirichletSubmodule l) (hx₂ : x₂ ∈ h2DirichletSubmodule l)
    (hx : x ∈ h2DirichletSubmodule l) (heq : x = x₁ + x₂) :
    dirichletLaplacian l hl ⟨x, hx⟩ =
      dirichletLaplacian l hl ⟨x₁, hx₁⟩ + dirichletLaplacian l hl ⟨x₂, hx₂⟩ :=
  (congrArg _ (Subtype.ext heq)).trans ((dirichletLaplacian l hl).map_add _ _)

private lemma lap_smul_of_eq {l : ℝ} (hl : 0 < l) (k : ℂ) {x₁ x : L2Interval l}
    (hx₁ : x₁ ∈ h2DirichletSubmodule l) (hx : x ∈ h2DirichletSubmodule l) (heq : x = k • x₁) :
    dirichletLaplacian l hl ⟨x, hx⟩ = k • dirichletLaplacian l hl ⟨x₁, hx₁⟩ :=
  (congrArg _ (Subtype.ext heq)).trans ((dirichletLaplacian l hl).map_smul _ _)

private lemma lap_eq_of_eq {l : ℝ} (hl : 0 < l) {x y : L2Interval l}
    (hx : x ∈ h2DirichletSubmodule l) (hy : y ∈ h2DirichletSubmodule l) (hxy : x = y) :
    dirichletLaplacian l hl ⟨x, hx⟩ = dirichletLaplacian l hl ⟨y, hy⟩ :=
  congrArg (dirichletLaplacian l hl) (Subtype.ext hxy)

private lemma inner_lap_coupled_neg {l : ℝ} (hl : 0 < l) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (x u f y : h1ZeroSubmodule l)
    (hw : (c : ℂ) • (x : L2Interval l) + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2)
      (u : L2Interval l) ∈ h2DirichletSubmodule l)
    (hu : (u : L2Interval l) = -(f : L2Interval l)) :
    ⟪dirichletLaplacian l hl ⟨(c : ℂ) • (x : L2Interval l) + (d : ℂ) •
        fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l), hw⟩, (y : L2Interval l)⟫_ℂ =
      (c : ℂ) * ⟪weakDeriv l hl x, weakDeriv l hl y⟫_ℂ -
        (d : ℂ) * ⟪weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (f : L2Interval l),
          sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ f.2⟩, weakDeriv l hl y⟫_ℂ := by
  let wf : h1ZeroSubmodule l := ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (f : L2Interval l),
    sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ f.2⟩
  have hW : (⟨(c : ℂ) • (x : L2Interval l) + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2)
      (u : L2Interval l), h2DirichletSubmodule_le_h1ZeroSubmodule l hw⟩ : h1ZeroSubmodule l) =
      (c : ℂ) • x - (d : ℂ) • wf := by
    ext1; simp only [Submodule.coe_sub, Submodule.coe_smul, wf, hu, map_neg, smul_neg]; module
  refine (inner_dirichletLaplacian_left hl ⟨_, hw⟩ y).trans ?_
  rw [hW, map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal]

private lemma fracNegPow_h1_neg {l : ℝ} (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {u : L2Interval l} (hu : u ∈ h1ZeroSubmodule l) (hf : -u ∈ h1ZeroSubmodule l) :
    (⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (-u),
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ hf⟩ : h1ZeroSubmodule l) =
      -⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u,
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ hu⟩ := by ext1; exact map_neg _ _

private lemma sq_norm_le {E : Type*} [NormedAddCommGroup E] {x : E} {c r : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ r) (h : ‖x‖ ≤ c * r) : ‖x‖ ^ 2 ≤ (c * r) ^ 2 :=
  (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hr)).mpr h

end Helpers

/-! ### 2. Coupled Maximal Domain `opB1Domain` and Operator `opB1` -/

section OperatorB1

/-- Coupled maximal domain predicate for `\mathbb{B}_1` on `PhaseSpace1 P`:
velocities `(u, v, s, w) ∈ [H_0^1(0, l)]^4`, coupled combinations
`\kappa_1 \varphi + \gamma_1 A^{\tau_1 - 1} u`, `\kappa_2 y + \gamma_2 A^{\tau_2 - 1} s`,
`b_2 z + \gamma_3 A^{\tau_3 - 1} w`, and `\psi` belong to `\mathfrak{D}(A)`, and
`\theta \in \mathfrak{D}(A^{3/2})`. -/
def MemOpB1Domain (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) : Prop :=
  U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
  U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l ∧
  (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) +
    (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
  (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l ∧
  (P.κ₂ : ℂ) • (U.y : L2Interval P.l) +
    (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.s ∈ h2DirichletSubmodule P.l ∧
  (P.b₂ : ℂ) • (U.z : L2Interval P.l) +
    (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
  (U.θ : L2Interval P.l) ∈ fracSubmodule P.l P.hl (3 / 2)

/-- Unfolding lemma for `MemOpB1Domain`. -/
theorem memOpB1Domain_def (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    MemOpB1Domain P U = (U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
      U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l ∧
      (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
        fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
      (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l ∧ (P.κ₂ : ℂ) • (U.y : L2Interval P.l) +
        (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.s ∈
          h2DirichletSubmodule P.l ∧ (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
        fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
      (U.θ : L2Interval P.l) ∈ fracSubmodule P.l P.hl (3 / 2)) := by rfl

/-- Characterization of `MemOpB1Domain`. -/
@[simp, grind =]
theorem memOpB1Domain_iff (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    MemOpB1Domain P U ↔ U.u ∈ h1ZeroSubmodule P.l ∧ U.v ∈ h1ZeroSubmodule P.l ∧
      U.s ∈ h1ZeroSubmodule P.l ∧ U.w ∈ h1ZeroSubmodule P.l ∧
      (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
        fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.u ∈ h2DirichletSubmodule P.l ∧
      (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l ∧ (P.κ₂ : ℂ) • (U.y : L2Interval P.l) +
        (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.s ∈
          h2DirichletSubmodule P.l ∧ (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
        fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.w ∈ h2DirichletSubmodule P.l ∧
      (U.θ : L2Interval P.l) ∈ fracSubmodule P.l P.hl (3 / 2) := Iff.rfl

private lemma coupled_add_mem {l : ℝ} (hl : 0 < l) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {x₁ x₂ u₁ u₂ : L2Interval l} (h₁ : (c : ℂ) • x₁ + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u₁ ∈ h2DirichletSubmodule l)
    (h₂ : (c : ℂ) • x₂ + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u₂ ∈ h2DirichletSubmodule l) :
    (c : ℂ) • (x₁ + x₂) + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u₁ + u₂) ∈
      h2DirichletSubmodule l := by
  rw [map_add, smul_add, smul_add]; convert Submodule.add_mem _ h₁ h₂ using 1; abel

private lemma coupled_smul_mem {l : ℝ} (hl : 0 < l) (k : ℂ) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {x u : L2Interval l} (h : (c : ℂ) • x + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u ∈ h2DirichletSubmodule l) :
    (c : ℂ) • (k • x) + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (k • u) ∈
      h2DirichletSubmodule l := by
  simpa only [map_smul, smul_add, smul_comm k] using Submodule.smul_mem _ k h

/-- Domain `\mathfrak{D}(\mathbb{B}_1)` as a complex submodule of `PhaseSpace1 P`. -/
def opB1Domain (P : NanotubeSystem1Coeffs) : Submodule ℂ (PhaseSpace1 P) where
  carrier := {U | MemOpB1Domain P U}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, memOpB1Domain_iff]; simp only [PhaseSpace1.zero_u, PhaseSpace1.zero_v,
      PhaseSpace1.zero_s, PhaseSpace1.zero_w, PhaseSpace1.zero_φ, PhaseSpace1.zero_ψ,
      PhaseSpace1.zero_y, PhaseSpace1.zero_z, PhaseSpace1.zero_θ, ZeroMemClass.coe_zero,
      map_zero, smul_zero, add_zero, Submodule.zero_mem, and_self]
  add_mem' {U V} hU hV := ⟨Submodule.add_mem _ hU.1 hV.1, Submodule.add_mem _ hU.2.1 hV.2.1,
    Submodule.add_mem _ hU.2.2.1 hV.2.2.1, Submodule.add_mem _ hU.2.2.2.1 hV.2.2.2.1,
    coupled_add_mem P.hl P.hτ₁ hU.2.2.2.2.1 hV.2.2.2.2.1,
    Submodule.add_mem _ hU.2.2.2.2.2.1 hV.2.2.2.2.2.1,
    coupled_add_mem P.hl P.hτ₂ hU.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.1,
    coupled_add_mem P.hl P.hτ₃ hU.2.2.2.2.2.2.2.1 hV.2.2.2.2.2.2.2.1,
    Submodule.add_mem _ hU.2.2.2.2.2.2.2.2 hV.2.2.2.2.2.2.2.2⟩
  smul_mem' c {U} hU := ⟨Submodule.smul_mem _ c hU.1, Submodule.smul_mem _ c hU.2.1,
    Submodule.smul_mem _ c hU.2.2.1, Submodule.smul_mem _ c hU.2.2.2.1,
    coupled_smul_mem P.hl c P.hτ₁ hU.2.2.2.2.1, Submodule.smul_mem _ c hU.2.2.2.2.2.1,
    coupled_smul_mem P.hl c P.hτ₂ hU.2.2.2.2.2.2.1,
    coupled_smul_mem P.hl c P.hτ₃ hU.2.2.2.2.2.2.2.1,
    Submodule.smul_mem _ c hU.2.2.2.2.2.2.2.2⟩

/-- Carrier set definition of `opB1Domain P`. -/
theorem opB1Domain_def (P : NanotubeSystem1Coeffs) :
    (opB1Domain P : Set (PhaseSpace1 P)) = {U | MemOpB1Domain P U} := by rfl

/-- Membership characterization for `opB1Domain P`. -/
@[simp, grind =]
theorem mem_opB1Domain_iff (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    U ∈ opB1Domain P ↔ MemOpB1Domain P U := Iff.rfl

/-- Velocity `U.u ∈ H_0^1(0, l)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_u_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    U.u ∈ h1ZeroSubmodule P.l := hU.1

/-- Angular velocity `U.v ∈ H_0^1(0, l)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_v_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    U.v ∈ h1ZeroSubmodule P.l := hU.2.1

/-- Second-tube velocity `U.s ∈ H_0^1(0, l)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_s_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    U.s ∈ h1ZeroSubmodule P.l := hU.2.2.1

/-- Second-tube angular velocity `U.w ∈ H_0^1(0, l)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_w_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    U.w ∈ h1ZeroSubmodule P.l := hU.2.2.2.1

/-- Coupled combination `\kappa_1 \varphi + \gamma_1 A^{\tau_1 - 1} u ∈ \mathfrak{D}(A)`. -/
theorem opB1Domain_w1_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    (P.κ₁ : ℂ) • (U.φ : L2Interval P.l) + (P.γ₁ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.u ∈ h2DirichletSubmodule P.l :=
  hU.2.2.2.2.1

/-- Rotation angle `U.ψ ∈ \mathfrak{D}(A)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_psi_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P}
    (hU : U ∈ opB1Domain P) : (U.ψ : L2Interval P.l) ∈ h2DirichletSubmodule P.l :=
  hU.2.2.2.2.2.1

/-- Coupled combination `\kappa_2 y + \gamma_2 A^{\tau_2 - 1} s ∈ \mathfrak{D}(A)`. -/
theorem opB1Domain_w3_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    (P.κ₂ : ℂ) • (U.y : L2Interval P.l) + (P.γ₂ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.s ∈ h2DirichletSubmodule P.l :=
  hU.2.2.2.2.2.2.1

/-- Coupled combination `b_2 z + \gamma_3 A^{\tau_3 - 1} w ∈ \mathfrak{D}(A)`. -/
theorem opB1Domain_w4_mem {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P} (hU : U ∈ opB1Domain P) :
    (P.b₂ : ℂ) • (U.z : L2Interval P.l) + (P.γ₃ : ℂ) •
      fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.w ∈ h2DirichletSubmodule P.l :=
  hU.2.2.2.2.2.2.2.1

/-- Temperature `U.θ ∈ \mathfrak{D}(A^{3/2})` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_theta_mem_three_halves {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P}
    (hU : U ∈ opB1Domain P) : (U.θ : L2Interval P.l) ∈ fracSubmodule P.l P.hl (3 / 2) :=
  hU.2.2.2.2.2.2.2.2

/-- Temperature `U.θ ∈ \mathfrak{D}(A)` for `U ∈ opB1Domain P`. -/
theorem opB1Domain_theta_mem_h2 {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P}
    (hU : U ∈ opB1Domain P) : (U.θ : L2Interval P.l) ∈ h2DirichletSubmodule P.l :=
  sys1_mem_h2Dirichlet_of_three_halves P.hl (opB1Domain_theta_mem_three_halves hU)

/-- Ninth (`\theta`) component of `\mathbb{B}_1 U` lies in `H_0^1(0, l)`. -/
theorem sys1_opB1_theta_mem_h1Zero {P : NanotubeSystem1Coeffs} {U : PhaseSpace1 P}
    (hU : U ∈ opB1Domain P) :
    -(P.K / P.ρ₅ : ℂ) •
        dirichletLaplacian P.l P.hl ⟨(U.θ : L2Interval P.l), opB1Domain_theta_mem_h2 hU⟩ -
      (P.β / P.ρ₅ : ℂ) • U.v ∈ h1ZeroSubmodule P.l :=
  Submodule.sub_mem _
    (Submodule.smul_mem _ _ (sys1_dirichletLaplacian_mem_h1Zero_of_three_halves P.hl
      (opB1Domain_theta_mem_three_halves hU)))
    (Submodule.smul_mem _ _ (opB1Domain_v_mem hU))

private lemma lap_coupled_add {l : ℝ} (hl : 0 < l) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {x₁ x₂ x₁₂ u₁ u₂ u₁₂ : L2Interval l}
    (h₁ : (c : ℂ) • x₁ + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u₁ ∈
      h2DirichletSubmodule l) (h₂ : (c : ℂ) • x₂ + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u₂ ∈ h2DirichletSubmodule l)
    (h₁₂ : (c : ℂ) • x₁₂ + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u₁₂ ∈
      h2DirichletSubmodule l) (hx : x₁₂ = x₁ + x₂) (hu : u₁₂ = u₁ + u₂) :
    dirichletLaplacian l hl ⟨_, h₁₂⟩ =
      dirichletLaplacian l hl ⟨_, h₁⟩ + dirichletLaplacian l hl ⟨_, h₂⟩ :=
  lap_add_of_eq hl h₁ h₂ h₁₂ (by rw [hx, hu, map_add, smul_add, smul_add]; abel)

private lemma lap_coupled_smul {l : ℝ} (hl : 0 < l) (k : ℂ) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    {x x' u u' : L2Interval l}
    (h : (c : ℂ) • x + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u ∈
      h2DirichletSubmodule l) (hk : (c : ℂ) • x' + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u' ∈ h2DirichletSubmodule l)
    (hx : x' = k • x) (hu : u' = k • u) :
    dirichletLaplacian l hl ⟨_, hk⟩ = k • dirichletLaplacian l hl ⟨_, h⟩ :=
  lap_smul_of_eq hl k h hk (by rw [hx, hu, map_smul, smul_add, smul_comm k, smul_comm k])

/-- Underlying `ℂ`-linear map of `\mathbb{B}_1` on `opB1Domain P`. -/
def sys1_opB1LinearMap (P : NanotubeSystem1Coeffs) : opB1Domain P →ₗ[ℂ] PhaseSpace1 P where
  toFun U :=
    { φ := ⟨U.1.u, opB1Domain_u_mem U.2⟩
      u := -(P.ρ₁⁻¹ : ℂ) • dirichletLaplacian P.l P.hl ⟨(P.κ₁ : ℂ) • (U.1.φ : L2Interval P.l) +
          (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.1.u,
          opB1Domain_w1_mem U.2⟩ - (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ +
        (P.jmath / P.ρ₁ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l))
      ψ := ⟨U.1.v, opB1Domain_v_mem U.2⟩
      v := -(P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl ⟨(U.1.ψ : L2Interval P.l),
          opB1Domain_psi_mem U.2⟩ + (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl U.1.φ -
          (U.1.ψ : L2Interval P.l)) + (P.δ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl
          ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩
      y := ⟨U.1.s, opB1Domain_s_mem U.2⟩
      s := -(P.ρ₃⁻¹ : ℂ) • dirichletLaplacian P.l P.hl ⟨(P.κ₂ : ℂ) • (U.1.y : L2Interval P.l) +
          (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.1.s,
          opB1Domain_w3_mem U.2⟩ - (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl U.1.z -
        (P.jmath / P.ρ₃ : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l))
      z := ⟨U.1.w, opB1Domain_w_mem U.2⟩
      w := -(P.ρ₄⁻¹ : ℂ) • dirichletLaplacian P.l P.hl ⟨(P.b₂ : ℂ) • (U.1.z : L2Interval P.l) +
          (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.1.w,
          opB1Domain_w4_mem U.2⟩ +
        (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l))
      θ := ⟨-(P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl ⟨(U.1.θ : L2Interval P.l),
          opB1Domain_theta_mem_h2 U.2⟩ - (P.β / P.ρ₅ : ℂ) • U.1.v,
          sys1_opB1_theta_mem_h1Zero U.2⟩ }
  map_add' U V := by
    have hθ := lap_add_of_eq P.hl (opB1Domain_theta_mem_h2 U.2) (opB1Domain_theta_mem_h2 V.2)
      (opB1Domain_theta_mem_h2 (U + V).2) rfl
    ext : 1 <;> try exact Subtype.ext rfl
    · dsimp only [PhaseSpace1.add_u]; rw [lap_coupled_add P.hl P.hτ₁ (opB1Domain_w1_mem U.2)
        (opB1Domain_w1_mem V.2) (opB1Domain_w1_mem (U + V).2) rfl rfl]
      simp only [Submodule.coe_add, PhaseSpace1.add_ψ, PhaseSpace1.add_y, PhaseSpace1.add_φ,
        map_add, smul_add, smul_sub]; module
    · dsimp only [PhaseSpace1.add_v]; rw [lap_add_of_eq P.hl (opB1Domain_psi_mem U.2)
        (opB1Domain_psi_mem V.2) (opB1Domain_psi_mem (U + V).2) rfl, hθ]
      simp only [Submodule.coe_add, PhaseSpace1.add_φ, PhaseSpace1.add_ψ, map_add, smul_add,
        smul_sub]; module
    · dsimp only [PhaseSpace1.add_s]; rw [lap_coupled_add P.hl P.hτ₂ (opB1Domain_w3_mem U.2)
        (opB1Domain_w3_mem V.2) (opB1Domain_w3_mem (U + V).2) rfl rfl]
      simp only [Submodule.coe_add, PhaseSpace1.add_z, PhaseSpace1.add_y, PhaseSpace1.add_φ,
        map_add, smul_add, smul_sub]; module
    · dsimp only [PhaseSpace1.add_w]; rw [lap_coupled_add P.hl P.hτ₃ (opB1Domain_w4_mem U.2)
        (opB1Domain_w4_mem V.2) (opB1Domain_w4_mem (U + V).2) rfl rfl]
      simp only [Submodule.coe_add, PhaseSpace1.add_y, PhaseSpace1.add_z, map_add, smul_add,
        smul_sub]; module
    · ext1; dsimp only [PhaseSpace1.add_θ, Submodule.coe_add]
      change -(P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl
          ⟨_, opB1Domain_theta_mem_h2 (U + V).2⟩ - (P.β / P.ρ₅ : ℂ) • (U + V).1.v = _
      rw [hθ, Submodule.coe_add, PhaseSpace1.add_v, smul_add, smul_add]; module
  map_smul' c U := by
    have hθ := lap_smul_of_eq P.hl c (opB1Domain_theta_mem_h2 U.2)
      (opB1Domain_theta_mem_h2 (c • U).2) rfl
    simp only [RingHom.id_apply]; ext : 1 <;> try exact Subtype.ext rfl
    · dsimp only [PhaseSpace1.smul_u]; rw [lap_coupled_smul P.hl c P.hτ₁ (opB1Domain_w1_mem U.2)
        (opB1Domain_w1_mem (c • U).2) rfl rfl]
      simp only [Submodule.coe_smul, PhaseSpace1.smul_ψ, PhaseSpace1.smul_y, PhaseSpace1.smul_φ,
        map_smul, smul_add, smul_sub, smul_comm _ c]
    · dsimp only [PhaseSpace1.smul_v]; rw [lap_smul_of_eq P.hl c (opB1Domain_psi_mem U.2)
        (opB1Domain_psi_mem (c • U).2) rfl, hθ]
      simp only [Submodule.coe_smul, PhaseSpace1.smul_φ, PhaseSpace1.smul_ψ, map_smul, smul_add,
        smul_sub, smul_comm _ c]
    · dsimp only [PhaseSpace1.smul_s]; rw [lap_coupled_smul P.hl c P.hτ₂ (opB1Domain_w3_mem U.2)
        (opB1Domain_w3_mem (c • U).2) rfl rfl]
      simp only [Submodule.coe_smul, PhaseSpace1.smul_z, PhaseSpace1.smul_y, PhaseSpace1.smul_φ,
        map_smul, smul_sub, smul_comm _ c]
    · dsimp only [PhaseSpace1.smul_w]; rw [lap_coupled_smul P.hl c P.hτ₃ (opB1Domain_w4_mem U.2)
        (opB1Domain_w4_mem (c • U).2) rfl rfl]
      simp only [Submodule.coe_smul, PhaseSpace1.smul_y, PhaseSpace1.smul_z, map_smul, smul_add,
        smul_sub, smul_comm _ c]
    · ext1; dsimp only [PhaseSpace1.smul_θ, Submodule.coe_smul]
      change -(P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl
          ⟨_, opB1Domain_theta_mem_h2 (c • U).2⟩ - (P.β / P.ρ₅ : ℂ) • (c • U).1.v = _
      rw [hθ, Submodule.coe_smul, PhaseSpace1.smul_v, smul_comm _ c, smul_comm _ c, smul_sub]

/-- Linear unbounded generator `\mathbb{B}_1 : \mathfrak{D}(\mathbb{B}_1) \subset \mathbb{H}_1
\to \mathbb{H}_1` for System 01 (`\eqref{operadorAgamma}`). -/
@[expose] def opB1 (P : NanotubeSystem1Coeffs) : PhaseSpace1 P →ₗ.[ℂ] PhaseSpace1 P where
  domain := opB1Domain P
  toFun := sys1_opB1LinearMap P

/-- Domain of `opB1 P` equals `opB1Domain P`. -/
@[simp] theorem opB1_domain (P : NanotubeSystem1Coeffs) :
    (opB1 P).domain = opB1Domain P := by rfl

/-- First (`\varphi`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_φ {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).φ = ⟨(U : PhaseSpace1 P).u, opB1Domain_u_mem U.2⟩ := by rfl

/-- Second (`u`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_u {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).u = -(P.ρ₁⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨(P.κ₁ : ℂ) • ((U : PhaseSpace1 P).φ : L2Interval P.l) + (P.γ₁ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) (U : PhaseSpace1 P).u,
          opB1Domain_w1_mem U.2⟩ -
      (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).ψ +
      (P.jmath / P.ρ₁ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
        ((U : PhaseSpace1 P).φ : L2Interval P.l)) := by rfl

/-- Third (`\psi`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_ψ {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).ψ = ⟨(U : PhaseSpace1 P).v, opB1Domain_v_mem U.2⟩ := by rfl

/-- Fourth (`v`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_v {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).v = -(P.b₁ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩ +
      (P.κ₁ / P.ρ₂ : ℂ) • (weakDeriv P.l P.hl (U : PhaseSpace1 P).φ -
        ((U : PhaseSpace1 P).ψ : L2Interval P.l)) +
      (P.δ / P.ρ₂ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩ := by rfl

/-- Fifth (`y`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_y {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).y = ⟨(U : PhaseSpace1 P).s, opB1Domain_s_mem U.2⟩ := by rfl

/-- Sixth (`s`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_s {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).s = -(P.ρ₃⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨(P.κ₂ : ℂ) • ((U : PhaseSpace1 P).y : L2Interval P.l) + (P.γ₂ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) (U : PhaseSpace1 P).s,
          opB1Domain_w3_mem U.2⟩ -
      (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).z -
      (P.jmath / P.ρ₃ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
        ((U : PhaseSpace1 P).φ : L2Interval P.l)) := by rfl

/-- Seventh (`z`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_z {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).z = ⟨(U : PhaseSpace1 P).w, opB1Domain_w_mem U.2⟩ := by rfl

/-- Eighth (`w`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_w {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).w = -(P.ρ₄⁻¹ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨(P.b₂ : ℂ) • ((U : PhaseSpace1 P).z : L2Interval P.l) + (P.γ₃ : ℂ) •
          fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) (U : PhaseSpace1 P).w,
          opB1Domain_w4_mem U.2⟩ +
      (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl (U : PhaseSpace1 P).y -
        ((U : PhaseSpace1 P).z : L2Interval P.l)) := by rfl

/-- Ninth (`\theta`) component of `opB1 P U`. -/
@[simp] theorem opB1_apply_θ {P : NanotubeSystem1Coeffs} (U : opB1Domain P) :
    (opB1 P U).θ = ⟨-(P.K / P.ρ₅ : ℂ) • dirichletLaplacian P.l P.hl
        ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩ -
      (P.β / P.ρ₅ : ℂ) • (U : PhaseSpace1 P).v, sys1_opB1_theta_mem_h1Zero U.2⟩ := by rfl

private lemma dirichletLaplacian_coupled_termwise {l : ℝ} (hl : 0 < l) {c d : ℝ} {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) {x v : L2Interval l} (hx : x ∈ h2DirichletSubmodule l)
    (hv : v ∈ fracSubmodule l hl τ) (hw : (c : ℂ) • x + (d : ℂ) •
      fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) v ∈ h2DirichletSubmodule l) :
    dirichletLaplacian l hl ⟨(c : ℂ) • x + (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) v,
        hw⟩ =
      (c : ℂ) • dirichletLaplacian l hl ⟨x, hx⟩ + (d : ℂ) • fracPowLinear l hl τ ⟨v, hv⟩ := by
  have hw_neg : fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) v ∈ h2DirichletSubmodule l := by
    rw [← fracSubmodule_one_eq_h2Dirichlet l hl]
    simpa only [sub_sub_cancel] using
      sys1_fracNegPowCLM_mem_fracSubmodule_of_mem hl (sub_nonpos.mpr hτ.2) hv
  have hlap_neg : dirichletLaplacian l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) v, hw_neg⟩ =
      fracPowLinear l hl τ ⟨v, hv⟩ := by
    rw [← fracPow_one_eq_dirichletLaplacian hl ((fracSubmodule_one_eq_h2Dirichlet l hl).ge hw_neg)
      hw_neg]
    refine (sineBasis l hl).repr.injective (lp.ext (funext fun k ↦ ?_))
    rw [sineBasis_repr_fracPow, sineBasis_repr_fracNegPowCLM, sineBasis_repr_fracPow,
      ← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (dirichletEigval_pos hl k)]; ring_nf
  rw [lap_add_of_eq hl (Submodule.smul_mem _ (c : ℂ) hx) (Submodule.smul_mem _ (d : ℂ) hw_neg)
      hw rfl, lap_smul_of_eq hl (c : ℂ) hx (Submodule.smul_mem _ (c : ℂ) hx) rfl,
    lap_smul_of_eq hl (d : ℂ) hw_neg (Submodule.smul_mem _ (d : ℂ) hw_neg) rfl, hlap_neg]

/-- Termwise agreement of `opB1 P U` with `\eqref{operadorAgamma}` when `\varphi, y, z \in
\mathfrak{D}(A)` and `u \in \mathfrak{D}(A^{\tau_1})`, `s \in \mathfrak{D}(A^{\tau_2})`,
`w \in \mathfrak{D}(A^{\tau_3})`. -/
theorem opB1_eq_termwise_of_mem {P : NanotubeSystem1Coeffs} (U : opB1Domain P)
    (hφ : ((U : PhaseSpace1 P).φ : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hy : ((U : PhaseSpace1 P).y : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hz : ((U : PhaseSpace1 P).z : L2Interval P.l) ∈ h2DirichletSubmodule P.l)
    (hu : (U : PhaseSpace1 P).u ∈ fracSubmodule P.l P.hl P.τ₁)
    (hs : (U : PhaseSpace1 P).s ∈ fracSubmodule P.l P.hl P.τ₂)
    (hw : (U : PhaseSpace1 P).w ∈ fracSubmodule P.l P.hl P.τ₃) :
    (opB1 P U).u =
        -(P.κ₁ / P.ρ₁ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hφ⟩ -
          (P.κ₁ / P.ρ₁ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).ψ +
          (P.jmath / P.ρ₁ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
            ((U : PhaseSpace1 P).φ : L2Interval P.l)) -
          (P.γ₁ / P.ρ₁ : ℂ) • fracPowLinear P.l P.hl P.τ₁ ⟨_, hu⟩ ∧
      (opB1 P U).s =
        -(P.κ₂ / P.ρ₃ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hy⟩ -
          (P.κ₂ / P.ρ₃ : ℂ) • weakDeriv P.l P.hl (U : PhaseSpace1 P).z -
          (P.jmath / P.ρ₃ : ℂ) • (((U : PhaseSpace1 P).y : L2Interval P.l) -
            ((U : PhaseSpace1 P).φ : L2Interval P.l)) -
          (P.γ₂ / P.ρ₃ : ℂ) • fracPowLinear P.l P.hl P.τ₂ ⟨_, hs⟩ ∧
      (opB1 P U).w =
        -(P.b₂ / P.ρ₄ : ℂ) • dirichletLaplacian P.l P.hl ⟨_, hz⟩ +
          (P.κ₂ / P.ρ₄ : ℂ) • (weakDeriv P.l P.hl (U : PhaseSpace1 P).y -
            ((U : PhaseSpace1 P).z : L2Interval P.l)) -
          (P.γ₃ / P.ρ₄ : ℂ) • fracPowLinear P.l P.hl P.τ₃ ⟨_, hw⟩ := by
  refine ⟨?_, ?_, ?_⟩
  · rw [opB1_apply_u, dirichletLaplacian_coupled_termwise P.hl P.hτ₁ hφ hu (opB1Domain_w1_mem U.2),
      smul_add, smul_smul, smul_smul, show -(P.ρ₁⁻¹ : ℂ) * (P.κ₁ : ℂ) = -(P.κ₁ / P.ρ₁ : ℂ) by
      ring, show -(P.ρ₁⁻¹ : ℂ) * (P.γ₁ : ℂ) = -(P.γ₁ / P.ρ₁ : ℂ) by ring, neg_smul, neg_smul]; abel
  · rw [opB1_apply_s, dirichletLaplacian_coupled_termwise P.hl P.hτ₂ hy hs (opB1Domain_w3_mem U.2),
      smul_add, smul_smul, smul_smul, show -(P.ρ₃⁻¹ : ℂ) * (P.κ₂ : ℂ) = -(P.κ₂ / P.ρ₃ : ℂ) by
      ring, show -(P.ρ₃⁻¹ : ℂ) * (P.γ₂ : ℂ) = -(P.γ₂ / P.ρ₃ : ℂ) by ring, neg_smul, neg_smul]; abel
  · rw [opB1_apply_w, dirichletLaplacian_coupled_termwise P.hl P.hτ₃ hz hw (opB1Domain_w4_mem U.2),
      smul_add, smul_smul, smul_smul, show -(P.ρ₄⁻¹ : ℂ) * (P.b₂ : ℂ) = -(P.b₂ / P.ρ₄ : ℂ) by
      ring, show -(P.ρ₄⁻¹ : ℂ) * (P.γ₃ : ℂ) = -(P.γ₃ / P.ρ₄ : ℂ) by ring, neg_smul, neg_smul]; abel

end OperatorB1

/-! ### 3. Density, Dissipativity, `0 ∈ ρ(B₁)`, Semigroup Generation, and Regularity -/

section WellPosedness

private lemma finiteModes_subset_opB1Domain (P : NanotubeSystem1Coeffs) :
    {U : PhaseSpace1 P |
      (U.φ : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.u ∈ finiteSineModes P.l P.hl ∧
      (U.ψ : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.v ∈ finiteSineModes P.l P.hl ∧
      (U.y : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.s ∈ finiteSineModes P.l P.hl ∧
      (U.z : L2Interval P.l) ∈ finiteSineModes P.l P.hl ∧ U.w ∈ finiteSineModes P.l P.hl ∧
      (U.θ : L2Interval P.l) ∈ finiteSineModes P.l P.hl} ⊆
      (opB1Domain P : Set (PhaseSpace1 P)) := by
  rintro U ⟨hφ, hu, hψ, hv, hy, hs, hz, hw, hθ⟩
  have hcomb : ∀ {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1) {x y : L2Interval P.l},
      x ∈ finiteSineModes P.l P.hl → y ∈ finiteSineModes P.l P.hl →
      (c : ℂ) • x + (d : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr hτ.2) y ∈
        h2DirichletSubmodule P.l := fun {c d τ} hτ {x y} hx hy' ↦
    Submodule.add_mem _ (Submodule.smul_mem _ _ (finiteSineModes_le_h2Dirichlet P.l P.hl hx))
      (Submodule.smul_mem _ _ <| (fracSubmodule_one_eq_h2Dirichlet P.l P.hl).symm ▸ by
        simpa only [sub_sub_cancel] using sys1_fracNegPowCLM_mem_fracSubmodule_of_mem P.hl
          (sub_nonpos.mpr hτ.2) (finiteSineModes_le_fracSubmodule P.l P.hl τ hy'))
  exact ⟨finiteSineModes_le_h1Zero P.l P.hl hu, finiteSineModes_le_h1Zero P.l P.hl hv,
    finiteSineModes_le_h1Zero P.l P.hl hs, finiteSineModes_le_h1Zero P.l P.hl hw,
    hcomb P.hτ₁ hφ hu, finiteSineModes_le_h2Dirichlet P.l P.hl hψ,
    hcomb P.hτ₂ hy hs, hcomb P.hτ₃ hz hw, finiteSineModes_le_fracSubmodule P.l P.hl (3 / 2) hθ⟩

/-- Density of `\mathfrak{D}(\mathbb{B}_1)` in `\mathbb{H}_1`. -/
theorem dense_opB1_domain (P : NanotubeSystem1Coeffs) :
    Dense (opB1Domain P : Set (PhaseSpace1 P)) :=
  (PhaseSpace1.dense_phaseSpace1_finiteModes (P := P)).mono (finiteModes_subset_opB1Domain P)

private lemma inner_lap_coupled_self {l : ℝ} (hl : 0 < l) {c d τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (x : h1ZeroSubmodule l) (u : L2Interval l) (hu : u ∈ h1ZeroSubmodule l)
    (hw : (c : ℂ) • (x : L2Interval l) +
      (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u ∈ h2DirichletSubmodule l) :
    ⟪dirichletLaplacian l hl ⟨(c : ℂ) • (x : L2Interval l) +
        (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u, hw⟩, u⟫_ℂ =
      (c : ℂ) * ⟪weakDeriv l hl x, weakDeriv l hl ⟨u, hu⟩⟫_ℂ +
        (d : ℂ) * ((‖fracPowLinear l hl (τ / 2) ⟨u, fracSubmodule_mono hl (by linarith [hτ.2])
          ((fracSubmodule_half_eq_h1Zero l hl).ge hu)⟩‖ ^ 2 : ℝ) : ℂ) := by
  let u₁ : h1ZeroSubmodule l := ⟨u, hu⟩
  let W_h1 : h1ZeroSubmodule l := (c : ℂ) • x + (d : ℂ) •
    ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u, sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ hu⟩
  have hW_eq : (⟨(c : ℂ) • (x : L2Interval l) +
      (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) u,
      h2DirichletSubmodule_le_h1ZeroSubmodule l hw⟩ : h1ZeroSubmodule l) = W_h1 := by ext1; rfl
  refine (inner_dirichletLaplacian_left hl ⟨_, hw⟩ u₁).trans ?_
  rw [hW_eq]; dsimp only [W_h1]
  rw [map_add, map_smul, map_smul, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.conj_ofReal, Complex.conj_ofReal, sys1_inner_weakDeriv_fracNegPow_sub_one hl hτ u₁ u₁,
    @inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (fracPowLinear l hl (τ / 2) _), Complex.ofReal_pow]; rfl

/-- Exact dissipation identity `\eqref{disipative}` for `\mathbb{B}_1`:
`\mathrm{Re}\langle \mathbb{B}_1 U, U \rangle_{\mathbb{H}_1} = -\big(\gamma_1 \|A^{\tau_1/2} u\|^2
+ \gamma_2 \|A^{\tau_2/2} s\|^2 + \gamma_3 \|A^{\tau_3/2} w\|^2 +
\frac{\delta K}{\beta} \|A \theta\|^2\big)`. -/
theorem re_inner_opB1_eq (P : NanotubeSystem1Coeffs) (U : opB1Domain P) :
    RCLike.re ⟪opB1 P U, (U : PhaseSpace1 P)⟫_ℂ =
      -(P.γ₁ * ‖fracPowLinear P.l P.hl (P.τ₁ / 2)
            ⟨(U : PhaseSpace1 P).u, fracSubmodule_mono P.hl (by linarith [P.hτ₁.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_u_mem U.2))⟩‖ ^ 2 +
        P.γ₂ * ‖fracPowLinear P.l P.hl (P.τ₂ / 2)
            ⟨(U : PhaseSpace1 P).s, fracSubmodule_mono P.hl (by linarith [P.hτ₂.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_s_mem U.2))⟩‖ ^ 2 +
        P.γ₃ * ‖fracPowLinear P.l P.hl (P.τ₃ / 2)
            ⟨(U : PhaseSpace1 P).w, fracSubmodule_mono P.hl (by linarith [P.hτ₃.2])
              ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge (opB1Domain_w_mem U.2))⟩‖ ^ 2 +
        (P.δ * P.K / P.β) * ‖dirichletLaplacian P.l P.hl
          ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2) := by
  let u₁ : h1ZeroSubmodule P.l := ⟨U.1.u, opB1Domain_u_mem U.2⟩
  let v₁ : h1ZeroSubmodule P.l := ⟨U.1.v, opB1Domain_v_mem U.2⟩
  let s₁ : h1ZeroSubmodule P.l := ⟨U.1.s, opB1Domain_s_mem U.2⟩
  let w₁ : h1ZeroSubmodule P.l := ⟨U.1.w, opB1Domain_w_mem U.2⟩
  let θ₂ : h2DirichletSubmodule P.l := ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩
  let Aθ₁ : h1ZeroSubmodule P.l := ⟨dirichletLaplacian P.l P.hl θ₂,
    sys1_dirichletLaplacian_mem_h1Zero_of_three_halves P.hl (opB1Domain_theta_mem_three_halves U.2)⟩
  have ht1 : (P.ρ₁ : ℂ) * ⟪(opB1 P U).u, U.1.u⟫_ℂ =
      -((P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ, weakDeriv P.l P.hl u₁⟫_ℂ) -
        (P.γ₁ : ℂ) * ((‖fracPowLinear P.l P.hl (P.τ₁ / 2) ⟨(U : PhaseSpace1 P).u,
          fracSubmodule_mono P.hl (by linarith [P.hτ₁.2]) ((fracSubmodule_half_eq_h1Zero P.l
          P.hl).ge (opB1Domain_u_mem U.2))⟩‖ ^ 2 : ℝ) : ℂ) +
        (P.κ₁ : ℂ) * ⟪(U.1.ψ : L2Interval P.l), weakDeriv P.l P.hl u₁⟫_ℂ +
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.u⟫_ℂ := by
    rw [opB1_apply_u, inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, star_neg_real_inv, star_real_div, star_real_div, inner_lap_coupled_self P.hl
      P.hτ₁ U.1.φ U.1.u (opB1Domain_u_mem U.2) (opB1Domain_w1_mem U.2), inner_weakDeriv_left P.hl
      U.1.ψ u₁]; field_simp [Complex.ofReal_ne_zero.mpr P.hρ₁.ne']; ring
  have ht2 : (P.ρ₂ : ℂ) * ⟪(opB1 P U).v, U.1.v⟫_ℂ =
      -((P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl v₁⟫_ℂ) +
        (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl U.1.φ - (U.1.ψ : L2Interval P.l), U.1.v⟫_ℂ +
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl U.1.θ, weakDeriv P.l P.hl v₁⟫_ℂ := by
    have hψ : ⟪dirichletLaplacian P.l P.hl ⟨(U.1.ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩,
        (v₁ : L2Interval P.l)⟫_ℂ = ⟪weakDeriv P.l P.hl U.1.ψ, weakDeriv P.l P.hl v₁⟫_ℂ :=
      inner_dirichletLaplacian_left P.hl ⟨_, opB1Domain_psi_mem U.2⟩ v₁
    have hθ : ⟪dirichletLaplacian P.l P.hl
          ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩, (v₁ : L2Interval P.l)⟫_ℂ =
        ⟪weakDeriv P.l P.hl U.1.θ, weakDeriv P.l P.hl v₁⟫_ℂ :=
      inner_dirichletLaplacian_left P.hl ⟨_, opB1Domain_theta_mem_h2 U.2⟩ v₁
    rw [opB1_apply_v, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, star_neg_real_div, star_real_div, star_real_div, hψ, hθ]
    field_simp [Complex.ofReal_ne_zero.mpr P.hρ₂.ne']
  have ht3 : (P.ρ₃ : ℂ) * ⟪(opB1 P U).s, U.1.s⟫_ℂ =
      -((P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y, weakDeriv P.l P.hl s₁⟫_ℂ) -
        (P.γ₂ : ℂ) * ((‖fracPowLinear P.l P.hl (P.τ₂ / 2) ⟨(U : PhaseSpace1 P).s,
          fracSubmodule_mono P.hl (by linarith [P.hτ₂.2]) ((fracSubmodule_half_eq_h1Zero P.l
          P.hl).ge (opB1Domain_s_mem U.2))⟩‖ ^ 2 : ℝ) : ℂ) +
        (P.κ₂ : ℂ) * ⟪(U.1.z : L2Interval P.l), weakDeriv P.l P.hl s₁⟫_ℂ -
        (P.jmath : ℂ) * ⟪(U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l), U.1.s⟫_ℂ := by
    rw [opB1_apply_s, inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left,
      inner_smul_left, star_neg_real_inv, star_real_div, star_real_div, inner_lap_coupled_self P.hl
      P.hτ₂ U.1.y U.1.s (opB1Domain_s_mem U.2) (opB1Domain_w3_mem U.2), inner_weakDeriv_left P.hl
      U.1.z s₁]; field_simp [Complex.ofReal_ne_zero.mpr P.hρ₃.ne']; ring
  have ht4 : (P.ρ₄ : ℂ) * ⟪(opB1 P U).w, U.1.w⟫_ℂ =
      -((P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.z, weakDeriv P.l P.hl w₁⟫_ℂ) -
        (P.γ₃ : ℂ) * ((‖fracPowLinear P.l P.hl (P.τ₃ / 2) ⟨(U : PhaseSpace1 P).w,
          fracSubmodule_mono P.hl (by linarith [P.hτ₃.2]) ((fracSubmodule_half_eq_h1Zero P.l
          P.hl).ge (opB1Domain_w_mem U.2))⟩‖ ^ 2 : ℝ) : ℂ) +
        (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl U.1.y - (U.1.z : L2Interval P.l), U.1.w⟫_ℂ := by
    rw [opB1_apply_w, inner_add_left, inner_smul_left, inner_smul_left, star_neg_real_inv,
      star_real_div, inner_lap_coupled_self P.hl P.hτ₃ U.1.z U.1.w (opB1Domain_w_mem U.2)
      (opB1Domain_w4_mem U.2)]; field_simp [Complex.ofReal_ne_zero.mpr P.hρ₄.ne']; ring
  have htθ : (P.thermalWeight : ℂ) *
        ⟪weakDeriv P.l P.hl (opB1 P U).θ, weakDeriv P.l P.hl U.1.θ⟫_ℂ =
      -((P.δ * P.K / P.β : ℝ) : ℂ) * ((‖dirichletLaplacian P.l P.hl
          ⟨((U : PhaseSpace1 P).θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2 : ℝ) : ℂ) -
        (P.δ : ℂ) * ⟪weakDeriv P.l P.hl v₁, weakDeriv P.l P.hl U.1.θ⟫_ℂ := by
    have hθ_split : (opB1 P U).θ = -(P.K / P.ρ₅ : ℂ) • Aθ₁ - (P.β / P.ρ₅ : ℂ) • v₁ := by
      ext1; rw [opB1_apply_θ]; rfl
    have hns : ⟪dirichletLaplacian P.l P.hl θ₂, dirichletLaplacian P.l P.hl θ₂⟫_ℂ =
        ((‖dirichletLaplacian P.l P.hl ⟨_, opB1Domain_theta_mem_h2 U.2⟩‖ ^ 2 : ℝ) : ℂ) := by
      rw [@inner_self_eq_norm_sq_to_K ℂ _ _ _ _ (dirichletLaplacian P.l P.hl θ₂),
        Complex.ofReal_pow]; rfl
    have hAθ := (inner_dirichletLaplacian_right P.hl θ₂ Aθ₁).symm.trans hns
    have htw := P.thermalWeight_def
    rw [hθ_split, map_sub, map_smul, map_smul, inner_sub_left, inner_smul_left, inner_smul_left,
      star_neg_real_div, star_real_div, hAθ, htw, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr P.hρ₅.ne', Complex.ofReal_ne_zero.mpr P.hβ.ne']
  have hsymm : ∀ x y : L2Interval P.l, (⟪x, y⟫_ℂ).re = (⟪y, x⟫_ℂ).re := fun x y ↦ by
    rw [← inner_conj_symm, Complex.conj_re]
  rw [PhaseSpace1.inner_eq, opB1_apply_φ, opB1_apply_ψ, opB1_apply_y, opB1_apply_z,
    ht1, ht2, ht3, ht4, htθ]
  change RCLike.re (_ + _ + _ + _ + _ + _ + _ + _ + _ + _) = _
  simp only [inner_sub_left, inner_sub_right, RCLike.re_to_complex, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hsymm (weakDeriv P.l P.hl U.1.φ) (weakDeriv P.l P.hl u₁),
    hsymm (weakDeriv P.l P.hl U.1.ψ) (weakDeriv P.l P.hl v₁),
    hsymm (weakDeriv P.l P.hl U.1.y) (weakDeriv P.l P.hl s₁),
    hsymm (weakDeriv P.l P.hl U.1.z) (weakDeriv P.l P.hl w₁),
    hsymm (weakDeriv P.l P.hl U.1.θ) (weakDeriv P.l P.hl v₁),
    hsymm (U.1.ψ : L2Interval P.l) (weakDeriv P.l P.hl u₁),
    hsymm (U.1.z : L2Interval P.l) (weakDeriv P.l P.hl s₁),
    hsymm (weakDeriv P.l P.hl U.1.φ) U.1.v, hsymm (U.1.ψ : L2Interval P.l) U.1.v,
    hsymm (weakDeriv P.l P.hl U.1.y) U.1.w, hsymm (U.1.z : L2Interval P.l) U.1.w,
    hsymm (U.1.y : L2Interval P.l) U.1.u, hsymm (U.1.φ : L2Interval P.l) U.1.u,
    hsymm (U.1.y : L2Interval P.l) U.1.s, hsymm (U.1.φ : L2Interval P.l) U.1.s]
  dsimp only [u₁, v₁, s₁, w₁]; ring

/-- Dissipativity of `\mathbb{B}_1` on `PhaseSpace1 P`. -/
theorem dissipative_opB1 (P : NanotubeSystem1Coeffs) (U : (opB1 P).domain) :
    RCLike.re ⟪opB1 P U, (U : PhaseSpace1 P)⟫_ℂ ≤ 0 := by
  rw [re_inner_opB1_eq P U]
  exact neg_nonpos.mpr (by positivity [P.hγ₁, P.hγ₂, P.hγ₃, P.hδ, P.hK, P.hβ])

/-- Closed mechanical displacement/rotation subspace `\{X \in \mathbb{H}_1 : u = v = s = w = 0,
\theta = 0\}` used to solve `(0 - \mathbb{B}_1) U = F` via Lax–Milgram. -/
def mechanicalSubspace1 (P : NanotubeSystem1Coeffs) : Submodule ℂ (PhaseSpace1 P) where
  carrier := {X : PhaseSpace1 P | X.u = 0 ∧ X.v = 0 ∧ X.s = 0 ∧ X.w = 0 ∧ X.θ = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]
  smul_mem' := by rintro c X ⟨_, _, _, _, _⟩; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [*]

/-- Membership characterization for `mechanicalSubspace1 P`. -/
@[simp, grind =]
theorem mem_mechanicalSubspace1_iff (P : NanotubeSystem1Coeffs) (X : PhaseSpace1 P) :
    X ∈ mechanicalSubspace1 P ↔ X.u = 0 ∧ X.v = 0 ∧ X.s = 0 ∧ X.w = 0 ∧ X.θ = 0 := Iff.rfl

/-- `mechanicalSubspace1 P` is closed in `PhaseSpace1 P`. -/
theorem isClosed_mechanicalSubspace1 (P : NanotubeSystem1Coeffs) :
    IsClosed (mechanicalSubspace1 P : Set (PhaseSpace1 P)) := by
  rw [← isSeqClosed_iff_isClosed]; intro X X₀ hXn hlim
  have hlim_zero := tendsto_iff_norm_sub_tendsto_zero.mp hlim
  have hcomp : ∀ (p : PhaseSpace1 P → L2Interval P.l) (C : ℝ),
      (∀ Z : PhaseSpace1 P, ‖p Z‖ ≤ C * ‖Z‖) → (∀ n, p (X n - X₀) = -p X₀) → p X₀ = 0 :=
    fun p C hC hsub ↦ norm_le_zero_iff.mp (le_of_tendsto_of_tendsto tendsto_const_nhds
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hlim_zero)
      (Eventually.of_forall fun n ↦ by simpa only [hsub n, norm_neg] using hC (X n - X₀)))
  exact (mem_mechanicalSubspace1_iff P X₀).mpr
    ⟨hcomp (·.u) _ PhaseSpace1.norm_u_le fun n ↦ by simp [(hXn n).1],
     hcomp (·.v) _ PhaseSpace1.norm_v_le fun n ↦ by simp [(hXn n).2.1],
     hcomp (·.s) _ PhaseSpace1.norm_s_le fun n ↦ by simp [(hXn n).2.2.1],
     hcomp (·.w) _ PhaseSpace1.norm_w_le fun n ↦ by simp [(hXn n).2.2.2.1],
     Subtype.ext (hcomp (·.θ.1) _ PhaseSpace1.norm_theta_le fun n ↦ by simp [(hXn n).2.2.2.2])⟩

private def mechPart (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) : mechanicalSubspace1 P :=
  ⟨⟨U.φ, 0, U.ψ, 0, U.y, 0, U.z, 0, 0⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
private def mechInj (P : NanotubeSystem1Coeffs) (φ' ψ' y' z' : h1ZeroSubmodule P.l) :
    mechanicalSubspace1 P := ⟨⟨φ', 0, ψ', 0, y', 0, z', 0, 0⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩⟩

private def mechRHSFun (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P)
    (Y : mechanicalSubspace1 P) : ℂ :=
  (P.ρ₁ : ℂ) * ⟪F.u, (Y.1.φ : L2Interval P.l)⟫_ℂ +
  (P.γ₁ : ℂ) * ⟪weakDeriv P.l P.hl ⟨fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) F.φ.1,
      sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero P.hl P.hτ₁ F.φ.2⟩, weakDeriv P.l P.hl Y.1.φ⟫_ℂ +
  (P.ρ₂ : ℂ) * ⟪F.v, (Y.1.ψ : L2Interval P.l)⟫_ℂ +
  (P.δ : ℂ) * ⟪(P.ρ₅ / P.K : ℂ) • (F.θ : L2Interval P.l) +
    (P.β / P.K : ℂ) • (F.ψ : L2Interval P.l), (Y.1.ψ : L2Interval P.l)⟫_ℂ +
  (P.ρ₃ : ℂ) * ⟪F.s, (Y.1.y : L2Interval P.l)⟫_ℂ +
  (P.γ₂ : ℂ) * ⟪weakDeriv P.l P.hl ⟨fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) F.y.1,
      sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero P.hl P.hτ₂ F.y.2⟩, weakDeriv P.l P.hl Y.1.y⟫_ℂ +
  (P.ρ₄ : ℂ) * ⟪F.w, (Y.1.z : L2Interval P.l)⟫_ℂ +
  (P.γ₃ : ℂ) * ⟪weakDeriv P.l P.hl ⟨fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) F.z.1,
      sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero P.hl P.hτ₃ F.z.2⟩, weakDeriv P.l P.hl Y.1.z⟫_ℂ

private noncomputable def cPsi (P : NanotubeSystem1Coeffs) : ℝ :=
  (P.l / Real.pi) * (Real.sqrt P.b₁)⁻¹
private noncomputable def cZ (P : NanotubeSystem1Coeffs) : ℝ := (P.l / Real.pi) * (Real.sqrt P.b₂)⁻¹
private noncomputable def cDPhi (P : NanotubeSystem1Coeffs) : ℝ := (Real.sqrt P.κ₁)⁻¹ + cPsi P
private noncomputable def cDY (P : NanotubeSystem1Coeffs) : ℝ := (Real.sqrt P.κ₂)⁻¹ + cZ P
private noncomputable def cPhi (P : NanotubeSystem1Coeffs) : ℝ := (P.l / Real.pi) * cDPhi P
private noncomputable def cY (P : NanotubeSystem1Coeffs) : ℝ := (P.l / Real.pi) * cDY P
private noncomputable def cGTheta (P : NanotubeSystem1Coeffs) : ℝ :=
  (P.ρ₅ / P.K) * ((P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹) + (P.β / P.K) * cPsi P

private noncomputable def mechRHSConst (P : NanotubeSystem1Coeffs) : ℝ :=
  P.ρ₁ * (Real.sqrt P.ρ₁)⁻¹ * cPhi P +
  P.γ₁ * (((Real.pi / P.l) ^ 2) ^ (P.τ₁ - 1) * cDPhi P) * cDPhi P +
  P.ρ₂ * (Real.sqrt P.ρ₂)⁻¹ * cPsi P + P.δ * cGTheta P * cPsi P +
  P.ρ₃ * (Real.sqrt P.ρ₃)⁻¹ * cY P +
  P.γ₂ * (((Real.pi / P.l) ^ 2) ^ (P.τ₂ - 1) * cDY P) * cDY P +
  P.ρ₄ * (Real.sqrt P.ρ₄)⁻¹ * cZ P +
  P.γ₃ * (((Real.pi / P.l) ^ 2) ^ (P.τ₃ - 1) * (Real.sqrt P.b₂)⁻¹) * (Real.sqrt P.b₂)⁻¹

private lemma mechConsts_nonneg (P : NanotubeSystem1Coeffs) :
    0 ≤ cPsi P ∧ 0 ≤ cZ P ∧ 0 ≤ cDPhi P ∧ 0 ≤ cDY P ∧ 0 ≤ cPhi P ∧ 0 ≤ cY P ∧ 0 ≤ cGTheta P := by
  dsimp only [cPhi, cY, cDPhi, cDY, cGTheta, cPsi, cZ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity [P.hl, Real.pi_pos, P.hb₁, P.hb₂, P.hκ₁,
    P.hκ₂, P.hρ₅, P.hK, P.thermalWeight_pos, P.hβ]

private lemma norm_wd_phi_le (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.φ‖ ≤ cDPhi P * ‖U‖ := PhaseSpace1.norm_weakDeriv_phi_le U
private lemma norm_phi_le' (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖(U.φ : L2Interval P.l)‖ ≤ cPhi P * ‖U‖ := PhaseSpace1.norm_phi_le U
private lemma norm_wd_y_le (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖weakDeriv P.l P.hl U.y‖ ≤ cDY P * ‖U‖ := PhaseSpace1.norm_weakDeriv_y_le U
private lemma norm_y_le' (P : NanotubeSystem1Coeffs) (U : PhaseSpace1 P) :
    ‖(U.y : L2Interval P.l)‖ ≤ cY P * ‖U‖ := PhaseSpace1.norm_y_le U

private lemma norm_gθ_le (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P) :
    ‖(P.ρ₅ / P.K : ℂ) • (F.θ : L2Interval P.l) + (P.β / P.K : ℂ) • (F.ψ : L2Interval P.l)‖ ≤
      cGTheta P * ‖F‖ := by
  have hc₁ : 0 ≤ P.ρ₅ / P.K := (div_pos P.hρ₅ P.hK).le
  have hc₂ : 0 ≤ P.β / P.K := (div_pos P.hβ P.hK).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, ← Complex.ofReal_div, ← Complex.ofReal_div, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left (PhaseSpace1.norm_theta_le F) hc₁)
    (mul_le_mul_of_nonneg_left (PhaseSpace1.norm_psi_le F) hc₂)).trans_eq
    (by dsimp only [cGTheta, cPsi]; ring)

private lemma inner_comp_bound {a c₁ c₂ nF nY : ℝ} (ha : 0 ≤ a) {l : ℝ}
    {x y : L2Interval l} (hx : ‖x‖ ≤ c₁ * nF) (hy : ‖y‖ ≤ c₂ * nY) (hnF : 0 ≤ nF) (hc₁ : 0 ≤ c₁) :
    ‖(a : ℂ) * ⟪x, y⟫_ℂ‖ ≤ a * c₁ * c₂ * nF * nY := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha]
  calc a * ‖⟪x, y⟫_ℂ‖ ≤ a * (‖x‖ * ‖y‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) ha
    _ ≤ a * ((c₁ * nF) * (c₂ * nY)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hx hy (norm_nonneg _) (mul_nonneg hc₁ hnF)) ha
    _ = _ := by ring

private lemma norm_weakDeriv_fracNegPow_bound {l : ℝ} (hl : 0 < l) {τ : ℝ}
    (hτ : τ ∈ Set.Icc 0 1) (u : h1ZeroSubmodule l) {c n : ℝ} (hu : ‖weakDeriv l hl u‖ ≤ c * n) :
    ‖weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (u : L2Interval l),
        sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ u.2⟩‖ ≤
      (((Real.pi / l) ^ 2) ^ (τ - 1) * c) * n := by
  refine (sys1_norm_weakDeriv_fracNegPow_sub_one_le hl hτ u).trans ?_
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg (sq_nonneg _) _)

private lemma norm_add8_le {E : Type*} [SeminormedAddCommGroup E] (x₁ x₂ x₃ x₄ x₅ x₆ x₇ x₈ : E) :
    ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇ + x₈‖ ≤
      ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ + ‖x₇‖ + ‖x₈‖ := by
  linarith [norm_add_le x₁ x₂, norm_add_le (x₁ + x₂) x₃, norm_add_le (x₁ + x₂ + x₃) x₄,
    norm_add_le (x₁ + x₂ + x₃ + x₄) x₅, norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅) x₆,
    norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆) x₇, norm_add_le (x₁ + x₂ + x₃ + x₄ + x₅ + x₆ + x₇) x₈]

private lemma mechRHS_bound (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P)
    (Y : mechanicalSubspace1 P) : ‖mechRHSFun P F Y‖ ≤ mechRHSConst P * ‖F‖ * ‖Y‖ := by
  dsimp only [mechRHSFun]; obtain ⟨_, _, hcDPhi, hcDY, _, _, hcGθ⟩ := mechConsts_nonneg P
  have hY : (‖Y.1‖ : ℝ) = ‖Y‖ := rfl; have hnn : 0 ≤ ‖F‖ := norm_nonneg _
  have hs : ∀ r : ℝ, 0 ≤ (Real.sqrt r)⁻¹ := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have h1 := inner_comp_bound P.hρ₁.le (PhaseSpace1.norm_u_le F) (hY ▸ norm_phi_le' P Y.1)
    hnn (hs _)
  have h2 := inner_comp_bound P.hγ₁.le (norm_weakDeriv_fracNegPow_bound P.hl P.hτ₁ F.φ
    (norm_wd_phi_le P F)) (hY ▸ norm_wd_phi_le P Y.1) hnn
    (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hcDPhi)
  have h3 := inner_comp_bound P.hρ₂.le (PhaseSpace1.norm_v_le F)
    (hY ▸ PhaseSpace1.norm_psi_le Y.1) hnn (hs _)
  have h4 := inner_comp_bound P.hδ.le (norm_gθ_le P F) (hY ▸ PhaseSpace1.norm_psi_le Y.1) hnn hcGθ
  have h5 := inner_comp_bound P.hρ₃.le (PhaseSpace1.norm_s_le F) (hY ▸ norm_y_le' P Y.1)
    hnn (hs _)
  have h6 := inner_comp_bound P.hγ₂.le (norm_weakDeriv_fracNegPow_bound P.hl P.hτ₂ F.y
    (norm_wd_y_le P F)) (hY ▸ norm_wd_y_le P Y.1) hnn
    (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hcDY)
  have h7 := inner_comp_bound P.hρ₄.le (PhaseSpace1.norm_w_le F) (hY ▸ PhaseSpace1.norm_z_le Y.1)
    hnn (hs _)
  have h8 := inner_comp_bound P.hγ₃.le (norm_weakDeriv_fracNegPow_bound P.hl P.hτ₃ F.z
    (PhaseSpace1.norm_weakDeriv_z_le F)) (hY ▸ PhaseSpace1.norm_weakDeriv_z_le Y.1) hnn
    (mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hs _))
  refine (norm_add8_le _ _ _ _ _ _ _ _).trans ?_
  dsimp only [mechRHSConst, cPsi, cZ]; simp only [add_mul]; linarith

private def mechRHS (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P) :
    StrongDual ℂ (mechanicalSubspace1 P) :=
  LinearMap.mkContinuous
    { toFun := mechRHSFun P F
      map_add' := fun Y₁ Y₂ ↦ by
        dsimp only [mechRHSFun]; simp only [Submodule.coe_add, PhaseSpace1.add_φ, PhaseSpace1.add_ψ,
          PhaseSpace1.add_y, PhaseSpace1.add_z, map_add, inner_add_right, mul_add]; ring
      map_smul' := fun c Y ↦ by
        dsimp only [mechRHSFun, RingHom.id_apply, smul_eq_mul]; simp only [Submodule.coe_smul,
          PhaseSpace1.smul_φ, PhaseSpace1.smul_ψ, PhaseSpace1.smul_y, PhaseSpace1.smul_z,
          map_smul, inner_smul_right]; ring }
    (mechRHSConst P * ‖F‖) (mechRHS_bound P F)

private lemma mechRHS_apply (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P)
    (Y : mechanicalSubspace1 P) : mechRHS P F Y = mechRHSFun P F Y := rfl

private lemma mechRHSConst_pos (P : NanotubeSystem1Coeffs) : 0 < mechRHSConst P := by
  dsimp only [mechRHSConst, cPhi, cDPhi, cY, cDY, cPsi, cZ, cGTheta]
  positivity [P.hl, Real.pi_pos, P.hρ₁, P.hρ₂, P.hρ₃, P.hρ₄, P.hρ₅, P.hκ₁, P.hκ₂, P.hb₁, P.hb₂,
    P.hγ₁, P.hγ₂, P.hγ₃, P.hδ, P.hK, P.hβ, P.thermalWeight_pos]

private lemma norm_mechRHS_le (P : NanotubeSystem1Coeffs) (F : PhaseSpace1 P) :
    ‖mechRHS P F‖ ≤ mechRHSConst P * ‖F‖ :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (mechRHSConst_pos P).le (norm_nonneg _)) _

private lemma inner_mechanicalSubspace1_eq (P : NanotubeSystem1Coeffs)
    (X Y : mechanicalSubspace1 P) :
    ⟪X, Y⟫_ℂ = (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl X.1.ψ, weakDeriv P.l P.hl Y.1.ψ⟫_ℂ +
      (P.b₂ : ℂ) * ⟪weakDeriv P.l P.hl X.1.z, weakDeriv P.l P.hl Y.1.z⟫_ℂ +
      (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl X.1.φ - (X.1.ψ : L2Interval P.l),
        weakDeriv P.l P.hl Y.1.φ - (Y.1.ψ : L2Interval P.l)⟫_ℂ +
      (P.κ₂ : ℂ) * ⟪weakDeriv P.l P.hl X.1.y - (X.1.z : L2Interval P.l),
        weakDeriv P.l P.hl Y.1.y - (Y.1.z : L2Interval P.l)⟫_ℂ +
      (P.jmath : ℂ) * ⟪(X.1.y : L2Interval P.l) - (X.1.φ : L2Interval P.l),
        (Y.1.y : L2Interval P.l) - (Y.1.φ : L2Interval P.l)⟫_ℂ := by
  change ⟪X.1, Y.1⟫_ℂ = _; have hX := X.2; have hY := Y.2
  rw [PhaseSpace1.inner_eq, hX.1, hX.2.1, hX.2.2.1, hX.2.2.2.1, hX.2.2.2.2,
    hY.1, hY.2.1, hY.2.2.1, hY.2.2.2.1, hY.2.2.2.2]; simp

private lemma isCoerciveSesquilinear_innerSL (P : NanotubeSystem1Coeffs) :
    IsCoerciveSesquilinear (innerSL ℂ : mechanicalSubspace1 P →L⋆[ℂ] mechanicalSubspace1 P →L[ℂ] ℂ)
      1 := by
  rw [isCoerciveSesquilinear_iff]; refine ⟨zero_lt_one, fun X ↦ ?_⟩
  rw [one_mul, innerSL_apply_apply, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]

private lemma opB1_neg_apply_implies_mech (P : NanotubeSystem1Coeffs) (U : opB1Domain P)
    {F : PhaseSpace1 P} (hFU : -opB1 P U = F) :
    U.1.u = -(F.φ : L2Interval P.l) ∧ U.1.v = -(F.ψ : L2Interval P.l) ∧
    U.1.s = -(F.y : L2Interval P.l) ∧ U.1.w = -(F.z : L2Interval P.l) ∧
    dirichletLaplacian P.l P.hl ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩ =
      (P.ρ₅ / P.K : ℂ) • (F.θ : L2Interval P.l) + (P.β / P.K : ℂ) • (F.ψ : L2Interval P.l) ∧
    (∀ Y : mechanicalSubspace1 P, ⟪mechPart P U, Y⟫_ℂ = mechRHS P F Y) := by
  have hUF : opB1 P U = -F := neg_eq_iff_eq_neg.mp hFU
  have hne : ∀ {r : ℝ}, 0 < r → (r : ℂ) ≠ 0 := fun h ↦ Complex.ofReal_ne_zero.mpr h.ne'
  have hu_eq : U.1.u = -(F.φ : L2Interval P.l) := congrArg (·.φ.1) hUF
  have hv_eq : U.1.v = -(F.ψ : L2Interval P.l) := congrArg (·.ψ.1) hUF
  have hs_eq : U.1.s = -(F.y : L2Interval P.l) := congrArg (·.y.1) hUF
  have hw_eq : U.1.w = -(F.z : L2Interval P.l) := congrArg (·.z.1) hUF
  let Lθ := dirichletLaplacian P.l P.hl ⟨(U.1.θ : L2Interval P.l), opB1Domain_theta_mem_h2 U.2⟩
  have hθ_eq : Lθ = (P.ρ₅ / P.K : ℂ) • (F.θ : L2Interval P.l) +
      (P.β / P.K : ℂ) • (F.ψ : L2Interval P.l) := by
    have h := congrArg (·.θ.1) hFU; rw [PhaseSpace1.neg_θ, Submodule.coe_neg, opB1_apply_θ] at h
    change -(-(P.K / P.ρ₅ : ℂ) • Lθ - (P.β / P.ρ₅ : ℂ) • U.1.v) = (F.θ : L2Interval P.l) at h
    rw [hv_eq] at h; rw [← h]; simp only [neg_smul, smul_neg, smul_sub, smul_smul,
      show (P.ρ₅ / P.K : ℂ) * (P.K / P.ρ₅ : ℂ) = 1 by field_simp [hne P.hK, hne P.hρ₅],
      show (P.ρ₅ / P.K : ℂ) * (P.β / P.ρ₅ : ℂ) = (P.β / P.K : ℂ) by
        field_simp [hne P.hK, hne P.hρ₅], one_smul]; module
  refine ⟨hu_eq, hv_eq, hs_eq, hw_eq, hθ_eq, fun Y ↦ ?_⟩
  let L₁ := dirichletLaplacian P.l P.hl ⟨(P.κ₁ : ℂ) • (U.1.φ : L2Interval P.l) +
    (P.γ₁ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₁.2) U.1.u, opB1Domain_w1_mem U.2⟩
  let L₂ := dirichletLaplacian P.l P.hl ⟨(U.1.ψ : L2Interval P.l), opB1Domain_psi_mem U.2⟩
  let L₃ := dirichletLaplacian P.l P.hl ⟨(P.κ₂ : ℂ) • (U.1.y : L2Interval P.l) +
    (P.γ₂ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₂.2) U.1.s, opB1Domain_w3_mem U.2⟩
  let L₄ := dirichletLaplacian P.l P.hl ⟨(P.b₂ : ℂ) • (U.1.z : L2Interval P.l) +
    (P.γ₃ : ℂ) • fracNegPowCLM P.l P.hl (sub_nonpos.mpr P.hτ₃.2) U.1.w, opB1Domain_w4_mem U.2⟩
  have h2_eq : L₁ + (P.κ₁ : ℂ) • weakDeriv P.l P.hl U.1.ψ -
      (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) = (P.ρ₁ : ℂ) • F.u := by
    have h := congrArg (·.u) hFU; rw [PhaseSpace1.neg_u, opB1_apply_u] at h
    change -(-(P.ρ₁ : ℂ)⁻¹ • L₁ - _ + _) = F.u at h; rw [← h]
    simp only [neg_smul, smul_neg, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ (hne P.hρ₁),
      mul_div_cancel₀ _ (hne P.hρ₁), one_smul]; module
  have h4_eq : (P.b₁ : ℂ) • L₂ - (P.κ₁ : ℂ) • (weakDeriv P.l P.hl U.1.φ -
      (U.1.ψ : L2Interval P.l)) - (P.δ : ℂ) • Lθ = (P.ρ₂ : ℂ) • F.v := by
    have h := congrArg (·.v) hFU; rw [PhaseSpace1.neg_v, opB1_apply_v] at h
    change -(-(P.b₁ / P.ρ₂ : ℂ) • L₂ + _ + (P.δ / P.ρ₂ : ℂ) • Lθ) = F.v at h; rw [← h]
    simp only [neg_smul, smul_neg, smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ (hne P.hρ₂)]
    module
  have h6_eq : L₃ + (P.κ₂ : ℂ) • weakDeriv P.l P.hl U.1.z +
      (P.jmath : ℂ) • ((U.1.y : L2Interval P.l) - (U.1.φ : L2Interval P.l)) = (P.ρ₃ : ℂ) • F.s := by
    have h := congrArg (·.s) hFU; rw [PhaseSpace1.neg_s, opB1_apply_s] at h
    change -(-(P.ρ₃ : ℂ)⁻¹ • L₃ - _ - _) = F.s at h; rw [← h]
    simp only [neg_smul, smul_neg, smul_sub, smul_smul, mul_inv_cancel₀ (hne P.hρ₃),
      mul_div_cancel₀ _ (hne P.hρ₃), one_smul]; module
  have h8_eq : L₄ - (P.κ₂ : ℂ) • (weakDeriv P.l P.hl U.1.y -
      (U.1.z : L2Interval P.l)) = (P.ρ₄ : ℂ) • F.w := by
    have h := congrArg (·.w) hFU; rw [PhaseSpace1.neg_w, opB1_apply_w] at h
    change -(-(P.ρ₄ : ℂ)⁻¹ • L₄ + _) = F.w at h; rw [← h]
    simp only [neg_smul, smul_neg, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ (hne P.hρ₄),
      mul_div_cancel₀ _ (hne P.hρ₄), one_smul]; module
  have hpφ := congrArg (fun g : L2Interval P.l ↦ ⟪g, (Y.1.φ : L2Interval P.l)⟫_ℂ) h2_eq
  simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hpφ
  rw [show ⟪L₁, (Y.1.φ : L2Interval P.l)⟫_ℂ = _ from inner_lap_coupled_neg P.hl P.hτ₁ U.1.φ
    ⟨_, opB1Domain_u_mem U.2⟩ F.φ Y.1.φ (opB1Domain_w1_mem U.2) hu_eq,
    inner_weakDeriv_left P.hl U.1.ψ Y.1.φ] at hpφ
  have hpψ := congrArg (fun g : L2Interval P.l ↦ ⟪g, (Y.1.ψ : L2Interval P.l)⟫_ℂ) h4_eq
  simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hpψ
  rw [show ⟪L₂, (Y.1.ψ : L2Interval P.l)⟫_ℂ = _ from
    inner_dirichletLaplacian_left P.hl ⟨_, opB1Domain_psi_mem U.2⟩ Y.1.ψ, hθ_eq] at hpψ
  have hpy := congrArg (fun g : L2Interval P.l ↦ ⟪g, (Y.1.y : L2Interval P.l)⟫_ℂ) h6_eq
  simp only [inner_add_left, inner_smul_left, Complex.conj_ofReal] at hpy
  rw [show ⟪L₃, (Y.1.y : L2Interval P.l)⟫_ℂ = _ from inner_lap_coupled_neg P.hl P.hτ₂ U.1.y
    ⟨_, opB1Domain_s_mem U.2⟩ F.y Y.1.y (opB1Domain_w3_mem U.2) hs_eq,
    inner_weakDeriv_left P.hl U.1.z Y.1.y] at hpy
  have hpz := congrArg (fun g : L2Interval P.l ↦ ⟪g, (Y.1.z : L2Interval P.l)⟫_ℂ) h8_eq
  simp only [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at hpz
  rw [show ⟪L₄, (Y.1.z : L2Interval P.l)⟫_ℂ = _ from inner_lap_coupled_neg P.hl P.hτ₃ U.1.z
    ⟨_, opB1Domain_w_mem U.2⟩ F.z Y.1.z (opB1Domain_w4_mem U.2) hw_eq] at hpz
  rw [inner_mechanicalSubspace1_eq P (mechPart P U) Y, mechRHS_apply]
  dsimp only [mechRHSFun, mechPart]
  simp only [inner_sub_left, inner_sub_right, mul_sub] at hpφ hpψ hpy hpz ⊢
  linear_combination hpφ + hpψ + hpy + hpz

private noncomputable def tailSqConst (P : NanotubeSystem1Coeffs) : ℝ :=
  P.ρ₁ * cPhi P ^ 2 + P.ρ₂ * cPsi P ^ 2 + P.ρ₃ * cY P ^ 2 + P.ρ₄ * cZ P ^ 2 +
  P.thermalWeight * (2 * ((P.l / Real.pi) * (P.ρ₅ / P.K) *
      ((P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹)) ^ 2 +
    2 * ((P.l / Real.pi) * (P.β / P.K) * cPsi P) ^ 2)

private lemma tailSqConst_nonneg (P : NanotubeSystem1Coeffs) : 0 ≤ tailSqConst P := by
  dsimp only [tailSqConst, cPhi, cDPhi, cY, cDY, cPsi, cZ]
  positivity [P.hl, Real.pi_pos, P.hρ₁, P.hρ₂, P.hρ₃, P.hρ₄, P.hρ₅, P.hκ₁, P.hκ₂, P.hb₁, P.hb₂,
    P.hK, P.hβ, P.thermalWeight_pos]

/-- Operator norm bound constant for `\mathbb{B}_1^{-1}` at `0`. -/
noncomputable def sys1_resolventZeroBoundConst (P : NanotubeSystem1Coeffs) : ℝ :=
  mechRHSConst P + Real.sqrt (tailSqConst P)

private lemma resolventZeroBoundConst_pos (P : NanotubeSystem1Coeffs) :
    0 < sys1_resolventZeroBoundConst P := by
  dsimp only [sys1_resolventZeroBoundConst]
  linarith [mechRHSConst_pos P, Real.sqrt_nonneg (tailSqConst P)]

private lemma norm_le_resolventZeroBound_of_neg_opB1_eq (P : NanotubeSystem1Coeffs)
    (U : opB1Domain P) {F : PhaseSpace1 P} (hFU : -opB1 P U = F) :
    ‖(U : PhaseSpace1 P)‖ ≤ sys1_resolventZeroBoundConst P * ‖F‖ := by
  obtain ⟨hu_eq, hv_eq, hs_eq, hw_eq, hθ_eq, hmech⟩ := opB1_neg_apply_implies_mech P U hFU
  have hmech_le : ‖mechPart P U‖ ≤ mechRHSConst P * ‖F‖ := by
    have hnorm := norm_le_of_isCoerciveSesquilinear (isCoerciveSesquilinear_innerSL P)
      (fun Y ↦ by simpa only [innerSL_apply_apply] using hmech Y)
    rw [inv_one, one_mul] at hnorm; exact hnorm.trans (norm_mechRHS_le P F)
  let tail : PhaseSpace1 P := U.1 - (mechPart P U : PhaseSpace1 P)
  have htail_sq : ‖tail‖ ^ 2 =
      P.ρ₁ * ‖(F.φ : L2Interval P.l)‖ ^ 2 + P.ρ₂ * ‖(F.ψ : L2Interval P.l)‖ ^ 2 +
      P.ρ₃ * ‖(F.y : L2Interval P.l)‖ ^ 2 + P.ρ₄ * ‖(F.z : L2Interval P.l)‖ ^ 2 +
      P.thermalWeight * ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 := by
    rw [PhaseSpace1.norm_sq_eq]; simp [tail, mechPart, hu_eq, hv_eq, hs_eq, hw_eq]
  have hθ_wd_sq : ‖weakDeriv P.l P.hl U.1.θ‖ ^ 2 ≤
      (2 * ((P.l / Real.pi) * (P.ρ₅ / P.K) *
          ((P.l / Real.pi) * (Real.sqrt P.thermalWeight)⁻¹)) ^ 2 +
        2 * ((P.l / Real.pi) * (P.β / P.K) * cPsi P) ^ 2) * ‖F‖ ^ 2 := by
    have hθ_one := (fracSubmodule_one_eq_h2Dirichlet P.l P.hl).ge (opB1Domain_theta_mem_h2 U.2)
    have hle := norm_fracPow_le_of_le P.hl (by norm_num : (1 / 2 : ℝ) ≤ 1) ⟨_, hθ_one⟩
    rw [norm_fracPow_half_eq_norm_weakDeriv P.hl ((fracSubmodule_half_eq_h1Zero P.l P.hl).ge
        U.1.θ.2) U.1.θ.2, fracPow_one_eq_dirichletLaplacian P.hl hθ_one
        (opB1Domain_theta_mem_h2 U.2), hθ_eq, show ((Real.pi / P.l) ^ 2) ^ (1 / 2 - 1 : ℝ) =
        P.l / Real.pi by rw [show (1 / 2 - 1 : ℝ) = (1 / 2 : ℝ) * (-1) by norm_num,
          Real.rpow_mul (sq_nonneg _), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq (by positivity [P.hl, Real.pi_pos]), Real.rpow_neg_one, inv_div]] at hle
    have hwd : ‖weakDeriv P.l P.hl U.1.θ‖ ≤ (P.l / Real.pi * cGTheta P) * ‖F‖ := by
      simpa only [mul_assoc] using
        hle.trans (mul_le_mul_of_nonneg_left (norm_gθ_le P F) (div_pos P.hl Real.pi_pos).le)
    refine (sq_norm_le (mul_nonneg (div_pos P.hl Real.pi_pos).le (mechConsts_nonneg P).2.2.2.2.2.2)
      (norm_nonneg _) hwd).trans ((mul_pow _ _ _).le.trans (mul_le_mul_of_nonneg_right ?_
        (sq_nonneg _)))
    simpa only [cGTheta, mul_add, mul_assoc] using
      (by intro a b; nlinarith [sq_nonneg (a - b)] : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2)
        _ _
  have htail_le : ‖tail‖ ≤ Real.sqrt (tailSqConst P) * ‖F‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
    obtain ⟨hcPsi, hcZ, _, _, hcPhi, hcY, _⟩ := mechConsts_nonneg P
    have hsq : ∀ {c : ℝ} {x : L2Interval P.l}, 0 ≤ c → ‖x‖ ≤ c * ‖F‖ → ‖x‖ ^ 2 ≤ (c * ‖F‖) ^ 2 :=
      fun hc hx ↦ sq_norm_le hc (norm_nonneg _) hx
    rw [htail_sq, mul_pow, Real.sq_sqrt (tailSqConst_nonneg P)]
    have h1 := mul_le_mul_of_nonneg_left (hsq hcPhi (norm_phi_le' P F)) P.hρ₁.le
    have h2 := mul_le_mul_of_nonneg_left (hsq hcPsi (PhaseSpace1.norm_psi_le F)) P.hρ₂.le
    have h3 := mul_le_mul_of_nonneg_left (hsq hcY (norm_y_le' P F)) P.hρ₃.le
    have h4 := mul_le_mul_of_nonneg_left (hsq hcZ (PhaseSpace1.norm_z_le F)) P.hρ₄.le
    have h5 := mul_le_mul_of_nonneg_left hθ_wd_sq P.thermalWeight_pos.le
    dsimp only [tailSqConst]; linarith
  calc ‖(U : PhaseSpace1 P)‖ = ‖(mechPart P U : PhaseSpace1 P) + tail‖ := by simp [tail]
    _ ≤ ‖(mechPart P U : PhaseSpace1 P)‖ + ‖tail‖ := norm_add_le _ _
    _ ≤ mechRHSConst P * ‖F‖ + Real.sqrt (tailSqConst P) * ‖F‖ := add_le_add hmech_le htail_le
    _ = _ := by dsimp only [sys1_resolventZeroBoundConst]; ring

private lemma coupled_weak_solve {l : ℝ} (hl : 0 < l) {τ : ℝ} (hτ : τ ∈ Set.Icc 0 1)
    (c d : ℝ) (x f : h1ZeroSubmodule l) (g : L2Interval l)
    (hweak : ∀ v : h1ZeroSubmodule l,
      (c : ℂ) * ⟪weakDeriv l hl x, weakDeriv l hl v⟫_ℂ -
        (d : ℂ) * ⟪weakDeriv l hl ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (f : L2Interval l),
          sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ f.2⟩, weakDeriv l hl v⟫_ℂ =
        ⟪g, (v : L2Interval l)⟫_ℂ) :
    ∃ hw : (c : ℂ) • (x : L2Interval l) +
        (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (-(f : L2Interval l)) ∈
          h2DirichletSubmodule l,
      dirichletLaplacian l hl ⟨(c : ℂ) • (x : L2Interval l) +
        (d : ℂ) • fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (-(f : L2Interval l)), hw⟩ = g := by
  let wf : h1ZeroSubmodule l := ⟨fracNegPowCLM l hl (sub_nonpos.mpr hτ.2) (-(f : L2Interval l)),
    sys1_fracNegPowCLM_mem_h1Zero_of_h1Zero hl hτ (Submodule.neg_mem _ f.2)⟩
  refine mem_h2Dirichlet_and_dirichletLaplacian_eq_of_weak hl ((c : ℂ) • x + (d : ℂ) • wf) g
    fun v ↦ ?_
  rw [map_add, map_smul, map_smul]; dsimp only [wf]
  rw [fracNegPow_h1_neg hl hτ f.2 (Submodule.neg_mem _ f.2), map_neg, inner_add_left,
    inner_smul_left, inner_smul_left, inner_neg_left, Complex.conj_ofReal, Complex.conj_ofReal]
  simpa only [mul_neg, ← sub_eq_add_neg] using hweak v

private lemma surjective_zero_sub_opB1 (P : NanotubeSystem1Coeffs) :
    Function.Surjective fun U : opB1Domain P ↦ (0 : ℂ) • (U : PhaseSpace1 P) - opB1 P U := by
  intro F
  have : CompleteSpace (mechanicalSubspace1 P) := (isClosed_mechanicalSubspace1 P).completeSpace_coe
  obtain ⟨X, ⟨hX, _⟩, _⟩ :=
    existsUnique_of_isCoerciveSesquilinear (isCoerciveSesquilinear_innerSL P) (mechRHS P F)
  have hX_in : ∀ Y : mechanicalSubspace1 P, ⟪X, Y⟫_ℂ = mechRHSFun P F Y := fun Y ↦ by
    simpa only [innerSL_apply_apply, mechRHS_apply] using hX Y
  have hne : ∀ {r : ℝ}, 0 < r → (r : ℂ) ≠ 0 := fun h ↦ Complex.ofReal_ne_zero.mpr h.ne'
  let gθ : L2Interval P.l :=
    (P.ρ₅ / P.K : ℂ) • (F.θ : L2Interval P.l) + (P.β / P.K : ℂ) • (F.ψ : L2Interval P.l)
  let θ₀ : L2Interval P.l := fracNegPowCLM P.l P.hl (by norm_num : (-1 : ℝ) ≤ 0) gθ
  have hθ₀_32 : θ₀ ∈ fracSubmodule P.l P.hl (3 / 2) := dirichletLaplacian_fracNegPowCLM_neg_one_mem
    P.hl (Submodule.add_mem _ (Submodule.smul_mem _ _ F.θ.2) (Submodule.smul_mem _ _ F.ψ.2))
  have hθ₀_lap : dirichletLaplacian P.l P.hl
      ⟨θ₀, sys1_mem_h2Dirichlet_of_three_halves P.hl hθ₀_32⟩ = gθ :=
    dirichletLaplacian_fracNegPowCLM_neg_one_eq P.hl gθ
  obtain ⟨hW₁_h2, hW₁_lap⟩ := coupled_weak_solve P.hl P.hτ₁ P.κ₁ P.γ₁ X.1.φ F.φ
      ((P.ρ₁ : ℂ) • F.u - (P.κ₁ : ℂ) • weakDeriv P.l P.hl X.1.ψ +
        (P.jmath : ℂ) • ((X.1.y : L2Interval P.l) - (X.1.φ : L2Interval P.l))) fun φ' ↦ by
    have hY := hX_in (mechInj P φ' 0 0 0)
    rw [inner_mechanicalSubspace1_eq] at hY; dsimp only [mechInj, mechRHSFun] at hY
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_zero_right, mul_zero,
      add_zero, zero_add, inner_neg_right, mul_neg, inner_sub_left] at hY
    rw [inner_add_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_weakDeriv_left P.hl X.1.ψ φ', inner_sub_left]; linear_combination hY
  obtain ⟨hψ_h2, hψ_lap⟩ := mem_h2Dirichlet_and_dirichletLaplacian_eq_of_weak P.hl X.1.ψ
      ((P.b₁⁻¹ : ℂ) • ((P.ρ₂ : ℂ) • F.v + (P.κ₁ : ℂ) • (weakDeriv P.l P.hl X.1.φ -
        (X.1.ψ : L2Interval P.l)) + (P.δ : ℂ) • gθ)) fun ψ' ↦ by
    have hY := hX_in (mechInj P 0 ψ' 0 0)
    rw [inner_mechanicalSubspace1_eq] at hY; dsimp only [mechInj, mechRHSFun] at hY
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_zero_right, mul_zero,
      add_zero, inner_neg_right, mul_neg] at hY
    rw [inner_smul_left, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left,
      inner_smul_left, ← Complex.ofReal_inv, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.ofReal_inv]
    apply mul_left_cancel₀ (hne P.hb₁)
    calc (P.b₁ : ℂ) * ⟪weakDeriv P.l P.hl X.1.ψ, weakDeriv P.l P.hl ψ'⟫_ℂ
        = (P.ρ₂ : ℂ) * ⟪F.v, (ψ' : L2Interval P.l)⟫_ℂ + (P.δ : ℂ) * ⟪gθ, (ψ' : L2Interval P.l)⟫_ℂ +
            (P.κ₁ : ℂ) * ⟪weakDeriv P.l P.hl X.1.φ - (X.1.ψ : L2Interval P.l),
              (ψ' : L2Interval P.l)⟫_ℂ := by linear_combination hY
      _ = _ := by field_simp [hne P.hb₁]; ring
  obtain ⟨hW₃_h2, hW₃_lap⟩ := coupled_weak_solve P.hl P.hτ₂ P.κ₂ P.γ₂ X.1.y F.y
      ((P.ρ₃ : ℂ) • F.s - (P.κ₂ : ℂ) • weakDeriv P.l P.hl X.1.z -
        (P.jmath : ℂ) • ((X.1.y : L2Interval P.l) - (X.1.φ : L2Interval P.l))) fun y' ↦ by
    have hY := hX_in (mechInj P 0 0 y' 0)
    rw [inner_mechanicalSubspace1_eq] at hY; dsimp only [mechInj, mechRHSFun] at hY
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, inner_zero_right, mul_zero,
      add_zero, zero_add, inner_sub_left] at hY
    rw [inner_sub_left, inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_left,
      Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_weakDeriv_left P.hl X.1.z y', inner_sub_left]; linear_combination hY
  obtain ⟨hW₄_h2, hW₄_lap⟩ := coupled_weak_solve P.hl P.hτ₃ P.b₂ P.γ₃ X.1.z F.z
      ((P.ρ₄ : ℂ) • F.w + (P.κ₂ : ℂ) • (weakDeriv P.l P.hl X.1.y - (X.1.z : L2Interval P.l)))
      fun z' ↦ by
    have hY := hX_in (mechInj P 0 0 0 z')
    rw [inner_mechanicalSubspace1_eq] at hY; dsimp only [mechInj, mechRHSFun] at hY
    simp only [ZeroMemClass.coe_zero, map_zero, sub_zero, zero_sub, inner_zero_right, mul_zero,
      add_zero, zero_add, inner_neg_right, mul_neg, inner_sub_left] at hY
    rw [inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal,
      inner_sub_left]; linear_combination hY
  let U₀ : PhaseSpace1 P := ⟨X.1.φ, -(F.φ : L2Interval P.l), X.1.ψ, -(F.ψ : L2Interval P.l),
    X.1.y, -(F.y : L2Interval P.l), X.1.z, -(F.z : L2Interval P.l),
    ⟨θ₀, h2DirichletSubmodule_le_h1ZeroSubmodule P.l
      (sys1_mem_h2Dirichlet_of_three_halves P.hl hθ₀_32)⟩⟩
  let U₀_dom : opB1Domain P := ⟨U₀, (mem_opB1Domain_iff P U₀).mpr ⟨Submodule.neg_mem _ F.φ.2,
    Submodule.neg_mem _ F.ψ.2, Submodule.neg_mem _ F.y.2, Submodule.neg_mem _ F.z.2,
    hW₁_h2, hψ_h2, hW₃_h2, hW₄_h2, hθ₀_32⟩⟩
  refine ⟨U₀_dom, ?_⟩
  dsimp only; rw [zero_smul, zero_sub, neg_eq_iff_eq_neg]
  ext : 1 <;> try exact Subtype.ext rfl
  · rw [opB1_apply_u, (lap_eq_of_eq P.hl _ hW₁_h2 rfl).trans hW₁_lap, PhaseSpace1.neg_u]
    apply (smul_right_inj (hne P.hρ₁)).mp; dsimp only [U₀_dom, U₀]
    simp only [smul_neg, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
      mul_inv_cancel_left₀ (hne P.hρ₁), mul_div_cancel₀ _ (hne P.hρ₁)]; module
  · rw [opB1_apply_v, (lap_eq_of_eq P.hl _ hψ_h2 rfl).trans hψ_lap, PhaseSpace1.neg_v,
      (lap_eq_of_eq P.hl _ (sys1_mem_h2Dirichlet_of_three_halves P.hl hθ₀_32) rfl).trans hθ₀_lap]
    apply (smul_right_inj (hne P.hρ₂)).mp; dsimp only [U₀_dom, U₀]
    simp only [smul_neg, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
      mul_div_cancel₀ _ (hne P.hρ₂)]
    simp only [← mul_assoc, mul_div_cancel₀ _ (hne P.hρ₂), mul_inv_cancel₀ (hne P.hb₁), one_mul]
    module
  · rw [opB1_apply_s, (lap_eq_of_eq P.hl _ hW₃_h2 rfl).trans hW₃_lap, PhaseSpace1.neg_s]
    apply (smul_right_inj (hne P.hρ₃)).mp; dsimp only [U₀_dom, U₀]
    simp only [smul_neg, smul_sub, smul_smul, neg_mul, mul_neg,
      mul_inv_cancel_left₀ (hne P.hρ₃), mul_div_cancel₀ _ (hne P.hρ₃)]; module
  · rw [opB1_apply_w, (lap_eq_of_eq P.hl _ hW₄_h2 rfl).trans hW₄_lap, PhaseSpace1.neg_w]
    apply (smul_right_inj (hne P.hρ₄)).mp; dsimp only [U₀_dom, U₀]
    simp only [smul_neg, smul_add, smul_sub, smul_smul, neg_mul, mul_neg,
      mul_inv_cancel_left₀ (hne P.hρ₄), mul_div_cancel₀ _ (hne P.hρ₄)]; module
  · ext1; rw [opB1_apply_θ, PhaseSpace1.neg_θ, Submodule.coe_neg]; dsimp only
    rw [(lap_eq_of_eq P.hl _ (sys1_mem_h2Dirichlet_of_three_halves P.hl hθ₀_32) rfl).trans hθ₀_lap]
    dsimp only [U₀_dom, U₀, gθ]; simp only [smul_neg, smul_add, smul_smul,
      show -(P.K / P.ρ₅ : ℂ) * (P.ρ₅ / P.K : ℂ) = -1 by field_simp [hne P.hK, hne P.hρ₅],
      show -(P.K / P.ρ₅ : ℂ) * (P.β / P.K : ℂ) = -(P.β / P.ρ₅ : ℂ) by
        field_simp [hne P.hK, hne P.hρ₅]]; module

private lemma norm_le_inv_resolventZeroBound (P : NanotubeSystem1Coeffs) (U : opB1Domain P) :
    (sys1_resolventZeroBoundConst P)⁻¹ * ‖(U : PhaseSpace1 P)‖ ≤
      ‖(0 : ℂ) • (U : PhaseSpace1 P) - opB1 P U‖ := by
  rw [inv_mul_le_iff₀ (resolventZeroBoundConst_pos P)]
  simpa only [zero_smul, zero_sub, norm_neg] using norm_le_resolventZeroBound_of_neg_opB1_eq P U rfl

/-- `0 ∈ ρ(\mathbb{B}_1)`: zero lies in the resolvent set of `\mathbb{B}_1`. -/
theorem zero_mem_resolventSet_opB1 (P : NanotubeSystem1Coeffs) :
    (0 : ℂ) ∈ (opB1 P).resolventSet :=
  LinearPMap.mem_resolventSet_of_surjective_of_norm_le (surjective_zero_sub_opB1 P)
    (inv_pos.mpr (resolventZeroBoundConst_pos P)) (norm_le_inv_resolventZeroBound P)

/-- Norm bound on `\mathbb{B}_1^{-1}` at `0`. -/
theorem norm_resolvent_zero_opB1_le (P : NanotubeSystem1Coeffs) :
    ‖(opB1 P).resolvent 0‖ ≤ sys1_resolventZeroBoundConst P := by
  have hR := LinearPMap.isResolventAt_resolvent (zero_mem_resolventSet_opB1 P)
  simpa only [inv_inv] using
    hR.norm_le_inv (inv_pos.mpr (resolventZeroBoundConst_pos P)) (norm_le_inv_resolventZeroBound P)

/-- Contraction `C_0`-semigroup `S_1(t) = e^{t \mathbb{B}_1}` on `PhaseSpace1 P` generated by
`opB1 P` via `tLiuZ` (`Theorem \ref{TLiuZ}`). -/
def semigroup1 (P : NanotubeSystem1Coeffs) : ContractionSemigroup (PhaseSpace1 P) :=
  (tLiuZ (opB1 P) (dense_opB1_domain P) (dissipative_opB1 P) (zero_mem_resolventSet_opB1 P)).choose

/-- `semigroup1 P` is complex-linear. -/
theorem semigroup1_isComplexLinear (P : NanotubeSystem1Coeffs) :
    (semigroup1 P).toStronglyContinuousSemigroup.IsComplexLinear :=
  (tLiuZ (opB1 P) (dense_opB1_domain P) (dissipative_opB1 P)
    (zero_mem_resolventSet_opB1 P)).choose_spec.1.1

/-- The complex generator of `semigroup1 P` equals `opB1 P`. -/
theorem semigroup1_complexGenerator (P : NanotubeSystem1Coeffs) :
    (semigroup1 P).toStronglyContinuousSemigroup.complexGenerator (semigroup1_isComplexLinear P) =
      opB1 P :=
  (tLiuZ (opB1 P) (dense_opB1_domain P) (dissipative_opB1 P)
    (zero_mem_resolventSet_opB1 P)).choose_spec.1.2.choose_spec

/-- The real generator of `semigroup1 P` equals `(opB1 P).restrictScalars ℝ`. -/
theorem semigroup1_generator (P : NanotubeSystem1Coeffs) :
    (semigroup1 P).toStronglyContinuousSemigroup.generator = (opB1 P).restrictScalars ℝ :=
  (complexGenerator_eq_iff_generator_eq_restrictScalars
    (semigroup1 P).toStronglyContinuousSemigroup (opB1 P)).mp
    ⟨semigroup1_isComplexLinear P, semigroup1_isComplexLinear P, semigroup1_complexGenerator P⟩

/-- Mild Cauchy well-posedness and higher classical regularity
`U ∈ \bigcap_{j=0}^k C^{k-j}([0, +\infty), \mathfrak{D}(\mathbb{B}_1^j))` for System 01
(`DWCNTsFredy.tex:413-418`). -/
theorem system1_mild_and_classical_regularity (P : NanotubeSystem1Coeffs) :
    (∀ U₀ : PhaseSpace1 P,
      IsMildSolution (semigroup1 P).toStronglyContinuousSemigroup.generator U₀
          (fun t : ℝ ↦ (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀) ∧
        ContinuousOn (fun t : ℝ ↦ (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀)
          (Set.Ici 0) ∧
        ∀ V : ℝ → PhaseSpace1 P,
          IsMildSolution (semigroup1 P).toStronglyContinuousSemigroup.generator U₀ V →
          Set.EqOn V (fun t : ℝ ↦ (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀)
            (Set.Ici 0)) ∧
      (∀ {k : ℕ} {U₀ : PhaseSpace1 P}, U₀ ∈ (opB1 P).domainPow k →
        (∀ t : ℝ, 0 ≤ t → ∀ j ≤ k,
          (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀ ∈
            (opB1 P).domainPow j) ∧
        (∀ j ≤ k, ∀ r ≤ j, ∀ (hmem : ∀ t ∈ Set.Ici (0 : ℝ),
          (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀ ∈
            (opB1 P).domainPow r),
          ContDiffOn ℝ ((k - j : ℕ) : ℕ∞ω)
            (fun t : ℝ ↦ if ht : t ∈ Set.Ici (0 : ℝ) then (opB1 P).pow r
                ⟨(semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀,
                  by rw [LinearPMap.pow_domain]; exact hmem t ht⟩ else 0) (Set.Ici 0)) ∧
        (1 ≤ k → IsClassicalSolution (semigroup1 P).toStronglyContinuousSemigroup.generator U₀
          (fun t : ℝ ↦ (semigroup1 P).toStronglyContinuousSemigroup.realOperator t U₀))) := by
  refine ⟨fun U₀ ↦ cauchyProblem_mild_unique (semigroup1 P).toStronglyContinuousSemigroup U₀,
    fun {k U₀} hU₀ ↦ ?_⟩
  have hreg := cauchyProblem_classical_higher_regularity_complex
    (semigroup1 P).toStronglyContinuousSemigroup (semigroup1_generator P) hU₀
  have hU₀_real : U₀ ∈ (semigroup1 P).toStronglyContinuousSemigroup.generator.domainPow k := by
    rw [semigroup1_generator P]; exact (mem_domainPow_restrictScalars_iff (opB1 P) k U₀).mpr hU₀
  exact ⟨hreg.1, hreg.2, (cauchyProblem_classical_higher_regularity
    (semigroup1 P).toStronglyContinuousSemigroup hU₀_real).2.2⟩

/-- Hille–Yosida characterization (`Theorem \ref{THY}`) for `\mathbb{B}_1`: `\mathbb{B}_1` is
closed, densely defined, `(0, ∞) ⊆ ρ(\mathbb{B}_1)`, and `‖(\lambda I - \mathbb{B}_1)^{-1}‖ ≤
\lambda^{-1}` for all `\lambda > 0`. -/
theorem system1_hilleYosida (P : NanotubeSystem1Coeffs) :
    (opB1 P).IsClosed ∧ Dense ((opB1 P).domain : Set (PhaseSpace1 P)) ∧
      ∀ lam : ℝ, 0 < lam →
        (lam : ℂ) ∈ (opB1 P).resolventSet ∧ ‖(opB1 P).resolvent (lam : ℂ)‖ ≤ lam⁻¹ :=
  (tHY_complex (opB1 P)).mp ⟨semigroup1 P, semigroup1_isComplexLinear P,
    semigroup1_complexGenerator P⟩

end WellPosedness

end Papers.arxiv_2309_04906
