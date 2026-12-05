module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Functional
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle", arXiv:2304.03324 (v2),
   https://arxiv.org/abs/2304.03324v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.PFrame.FiniteOrthonormal
public import Papers.arxiv_2304_03324.Uncertainty

/-!
# Synthesis Uncertainty Principles for Orthonormal and `p`-Orthonormal Bases

Formalizes Section 1 Theorem `\label{APP}` (`DONOHO-STARK.tex`, lines 127–136) and the Section 2
Banach-space synthesis uncertainty principle (`DONOHO-STARK.tex`, lines 242–280) of
`arXiv:2304.03324v2` (*Functional Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty
Principle*, K. Mahesh Krishna) under standard Lean axioms:

1. **Hilbert-space synthesis uncertainty (`Theorem \label{APP}`)**:
   * Disproofs of the verbatim TeX statement (`app_verbatim_false_at_zero`,
     `app_verbatim_false_nonzero`, `not_app_verbatim`, `not_app_verbatim_of_ne_zero`), which omits
     `h ≠ 0` and repeats `θ_τ^*` in place of `θ_ω^*`.
   * Repaired synthesis uncertainty theorems (`elad_bruckstein_synthesis_uncertainty`,
     `elad_bruckstein_synthesis_uncertainty_same_index`,
     `elad_bruckstein_synthesis_uncertainty_fin_fun`) deduced from `elad_bruckstein_uncertainty`
     via `TauCeti.adjoint_analysisMap` and `OrthonormalBasis.synthesisMap_eq_repr_symm`, together
     with the non-vacuity witness `elad_bruckstein_synthesis_uncertainty_witness`.
2. **Banach-space synthesis uncertainty (`Definition \label{PONB}` and lines 252–280)**:
   * Reuse of `NormedSpace.IsFinitePOrthonormalBasis`
     (`PaperLib.Analysis.PFrame.FiniteOrthonormal`), embedding every finite `p`-orthonormal
     basis as a `p`-Schauder frame (`isPSchauderFrame_of_isFinitePOrthonormalBasis`).
   * Linear and continuous `ℓ^p` synthesis operators `synthesisOp` (`θ_τ`) and `synthesisOpLp`,
     with the left-inverse identity `analysisOp_comp_synthesisOpLp_eq_id` (`θ_f θ_τ = I`).
   * Banach-space synthesis uncertainty theorems (`pOrthonormalBasis_synthesis_uncertainty`,
     `pOrthonormalBasis_synthesis_uncertainty_fin`,
     `pOrthonormalBasis_synthesis_uncertainty_conjExponent`,
     `pOrthonormalBasis_synthesis_uncertainty_lp`) and a genuine non-Hilbert (`p = 3`, `q = 3/2`)
     witness `pOrthonormalBasis_synthesis_uncertainty_witness`.

## Main declarations

* `Papers.arxiv_2304_03324.app_verbatim_false_at_zero`,
  `Papers.arxiv_2304_03324.app_verbatim_false_nonzero`,
  `Papers.arxiv_2304_03324.not_app_verbatim`,
  `Papers.arxiv_2304_03324.not_app_verbatim_of_ne_zero`: counterexamples and universal
  refutations of the literal statement of Theorem `\label{APP}`.
* `Papers.arxiv_2304_03324.elad_bruckstein_synthesis_uncertainty`,
  `Papers.arxiv_2304_03324.elad_bruckstein_synthesis_uncertainty_same_index`,
  `Papers.arxiv_2304_03324.elad_bruckstein_synthesis_uncertainty_fin_fun`: repaired
  Elad–Bruckstein synthesis uncertainty theorems.
* `Papers.arxiv_2304_03324.elad_bruckstein_synthesis_uncertainty_witness`: concrete non-vacuity
  witness on `EuclideanSpace ℂ (Fin 2)`.
* `Papers.arxiv_2304_03324.synthesisOp`, `Papers.arxiv_2304_03324.synthesisOpLp`:
  synthesis operators `θ_τ` for finite families in a normed space.
* `Papers.arxiv_2304_03324.isPSchauderFrame_of_isFinitePOrthonormalBasis`,
  `Papers.arxiv_2304_03324.analysisOp_comp_synthesisOpLp_eq_id`,
  `Papers.arxiv_2304_03324.analysisOp_synthesisOp_apply`: `p`-Schauder frame embedding and
  biorthogonal inversion `θ_f θ_τ = I`.
* `Papers.arxiv_2304_03324.pOrthonormalBasis_synthesis_uncertainty`,
  `Papers.arxiv_2304_03324.pOrthonormalBasis_synthesis_uncertainty_fin`,
  `Papers.arxiv_2304_03324.pOrthonormalBasis_synthesis_uncertainty_conjExponent`,
  `Papers.arxiv_2304_03324.pOrthonormalBasis_synthesis_uncertainty_lp`: Banach-space synthesis
  uncertainty principle for finite `p`-orthonormal bases.
* `Papers.arxiv_2304_03324.pOrthonormalBasis_synthesis_uncertainty_witness`: non-Hilbert
  (`p = 3 ≠ 2`) non-vacuity witness on `PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)`.

## Source correspondence

* `DONOHO-STARK.tex`, Section 1, Theorem `\label{APP}` (lines 127–136).
* `DONOHO-STARK.tex`, Section 2, Definition `\label{PONB}` and Theorem (lines 242–280).

## Formalization notes

In `DONOHO-STARK.tex` (lines 127–136), Theorem `\label{APP}` omits `h ≠ 0` and writes
`h = \theta_\tau^* u = \theta_\tau^* v` with `\theta_\tau^*` repeated in the second equality
rather than `\theta_\omega^* v`. Both the zero-vector case and nonzero vectors (`h = τ 0 = u = v`
for the standard and discrete Fourier orthonormal bases of `ℂ²`) refute the literal inequality, so
this module provides formal disproofs under standard Lean axioms together with the sharp repaired
statement (`h ≠ 0`, `h = \theta_\tau^* u = \theta_\omega^* v`). Similarly, the second bound of
the `p`-orthonormal synthesis theorem (`DONOHO-STARK.tex`, line 259) is stated on `Fin n` (and
for general `[Fintype ι] [Fintype κ]`), avoiding the stray index symbol `m` in the display.
-/

public section

namespace Papers.arxiv_2304_03324

section HilbertSynthesisUncertainty

open scoped InnerProductSpace

private lemma repr_eq_of_eq_adjoint_analysisMap
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 H) {h : H} {u : EuclideanSpace 𝕜 ι}
    (hu : h = (TauCeti.analysisMap 𝕜 b).adjoint u) :
    b.repr h = u := by
  rw [TauCeti.adjoint_analysisMap, OrthonormalBasis.synthesisMap_eq_repr_symm] at hu
  calc
    b.repr h = b.repr (b.repr.symm u) := by
      congr 1
    _ = u := b.repr.apply_symm_apply u

private lemma ncard_support_withLp_eq_supportCard
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] [Fintype ι]
    (b : OrthonormalBasis ι 𝕜 H) {h : H} {u : EuclideanSpace 𝕜 ι}
    (hu : h = (TauCeti.analysisMap 𝕜 b).adjoint u) :
    (Function.support (WithLp.ofLp u)).ncard = b.supportCard h := by
  rw [OrthonormalBasis.supportCard_eq_ncard_support, repr_eq_of_eq_adjoint_analysisMap b hu]

/-- Concrete counterexample at `h = 0`, `u = 0`, `v = 0` showing that Theorem `\label{APP}` of
`DONOHO-STARK.tex` (lines 127–136) fails literally without `h ≠ 0`. -/
theorem app_verbatim_false_at_zero :
    let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fourierOrthonormalBasisFin 2
    let h : EuclideanSpace ℂ (Fin 2) := 0
    let u : EuclideanSpace ℂ (Fin 2) := 0
    let v : EuclideanSpace ℂ (Fin 2) := 0
    h = (TauCeti.analysisMap ℂ τ).adjoint u ∧
    h = (TauCeti.analysisMap ℂ τ).adjoint v ∧
    ¬ (1 / (τ.mutualCoherence ω) ^ 2 ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) := by
  let τ := EuclideanSpace.basisFun (Fin 2) ℂ
  let ω := fourierOrthonormalBasisFin 2
  have hcoh : τ.mutualCoherence ω = 1 / Real.sqrt 2 :=
    mutualCoherence_basisFun_fourierOrthonormalBasisFin 2
  refine ⟨by simp, by simp, ?_⟩
  rw [hcoh, one_div_pow, one_div_one_div, Real.sq_sqrt (by norm_num)]
  simp

/-- Concrete nonzero counterexample showing that Theorem `\label{APP}` of `DONOHO-STARK.tex`
(lines 127–136) remains false even with `h ≠ 0` when `θ_τ^*` is repeated instead of `θ_ω^*`:
in `ℂ²` with the standard basis `τ` and DFT basis `ω`, taking `h = u = v = τ 0 ≠ 0` gives
`1 / μ(τ, ω)² = 2` while `‖u‖₀ ‖v‖₀ = 1` and `((‖u‖₀ + ‖v‖₀) / 2)² = 1`. -/
theorem app_verbatim_false_nonzero :
    let τ : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      EuclideanSpace.basisFun (Fin 2) ℂ
    let ω : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
      fourierOrthonormalBasisFin 2
    let h : EuclideanSpace ℂ (Fin 2) := τ 0
    let u : EuclideanSpace ℂ (Fin 2) := τ 0
    let v : EuclideanSpace ℂ (Fin 2) := τ 0
    h ≠ 0 ∧
    h = (TauCeti.analysisMap ℂ τ).adjoint u ∧
    h = (TauCeti.analysisMap ℂ τ).adjoint v ∧
    ¬ (1 / (τ.mutualCoherence ω) ^ 2 ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) ∧
    ¬ (1 / (τ.mutualCoherence ω) ^ 2 ≤
      ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2) := by
  let τ := EuclideanSpace.basisFun (Fin 2) ℂ
  let ω := fourierOrthonormalBasisFin 2
  let h : EuclideanSpace ℂ (Fin 2) := τ 0
  have hh : h ≠ 0 := τ.orthonormal.ne_zero 0
  have hadj : h = (TauCeti.analysisMap ℂ τ).adjoint (τ 0) := by
    rw [TauCeti.adjoint_analysisMap, OrthonormalBasis.synthesisMap_eq_repr_symm]
    change τ 0 = τ.repr.symm (τ 0)
    have hrepr : τ.repr (τ 0) = τ 0 := by
      rw [τ.repr_self, EuclideanSpace.basisFun_apply]
    simpa [hrepr] using (τ.repr.symm_apply_apply (τ 0)).symm
  have hsupp : (Function.support (WithLp.ofLp (τ 0))).ncard = 1 := by
    have hset : Function.support (WithLp.ofLp (τ 0)) = ({0} : Set (Fin 2)) := by
      ext i
      dsimp only [τ]
      rw [Function.mem_support, Set.mem_singleton_iff, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single]
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    rw [hset, Set.ncard_singleton]
  have hcoh : τ.mutualCoherence ω = 1 / Real.sqrt 2 :=
    mutualCoherence_basisFun_fourierOrthonormalBasisFin 2
  have hlhs : 1 / (τ.mutualCoherence ω) ^ 2 = (2 : ℝ) := by
    rw [hcoh, one_div_pow, one_div_one_div, Real.sq_sqrt (by norm_num)]
  refine ⟨hh, hadj, hadj, ?_, ?_⟩
  · rw [hlhs, hsupp]
    norm_num
  · rw [hlhs, hsupp]
    norm_num

/-- Universal refutation of the literal statement of Theorem `\label{APP}` (`DONOHO-STARK.tex`,
lines 127–136). -/
theorem not_app_verbatim :
    ¬ (∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [NeZero n] (H : Type)
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [FiniteDimensional 𝕜 H]
        (τ ω : OrthonormalBasis (Fin n) 𝕜 H) (h : H) (u v : EuclideanSpace 𝕜 (Fin n)),
        h = (TauCeti.analysisMap 𝕜 τ).adjoint u →
        h = (TauCeti.analysisMap 𝕜 τ).adjoint v →
        1 / (τ.mutualCoherence ω) ^ 2 ≤
          ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
            ((Function.support (WithLp.ofLp v)).ncard : ℝ) ∧
        ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
            ((Function.support (WithLp.ofLp v)).ncard : ℝ) ≤
          ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
            ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2) := by
  intro hall
  obtain ⟨hu, hv, hnot⟩ := app_verbatim_false_at_zero
  exact hnot (hall ℂ 2 (EuclideanSpace ℂ (Fin 2))
    (EuclideanSpace.basisFun (Fin 2) ℂ) (fourierOrthonormalBasisFin 2) 0 0 0 hu hv).1

/-- Universal refutation of the literal statement of Theorem `\label{APP}` (`DONOHO-STARK.tex`,
lines 127–136) even after adding `h ≠ 0`, showing that repeating `θ_τ^*` in place of `θ_ω^*`
remains false on nonzero vectors. -/
theorem not_app_verbatim_of_ne_zero :
    ¬ (∀ (𝕜 : Type) [RCLike 𝕜] (n : ℕ) [NeZero n] (H : Type)
        [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] [FiniteDimensional 𝕜 H]
        (τ ω : OrthonormalBasis (Fin n) 𝕜 H) (h : H) (_hh : h ≠ 0)
        (u v : EuclideanSpace 𝕜 (Fin n)),
        h = (TauCeti.analysisMap 𝕜 τ).adjoint u →
        h = (TauCeti.analysisMap 𝕜 τ).adjoint v →
        1 / (τ.mutualCoherence ω) ^ 2 ≤
          ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
            ((Function.support (WithLp.ofLp v)).ncard : ℝ) ∧
        ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
            ((Function.support (WithLp.ofLp v)).ncard : ℝ) ≤
          ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
            ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2) := by
  intro hall
  obtain ⟨hh, hu, hv, hnot, _⟩ := app_verbatim_false_nonzero
  let τ := EuclideanSpace.basisFun (Fin 2) ℂ
  exact hnot (hall ℂ 2 (EuclideanSpace ℂ (Fin 2))
    τ (fourierOrthonormalBasisFin 2) (τ 0) hh (τ 0) (τ 0) hu hv).1

/-- Repaired **Elad–Bruckstein Synthesis Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem
`\label{APP}`, lines 127–136) for arbitrary finite orthonormal bases `b₁ : OrthonormalBasis ι 𝕜 H`
and `b₂ : OrthonormalBasis κ 𝕜 H`: if `h ≠ 0` satisfies `h = (TauCeti.analysisMap 𝕜 b₁).adjoint u`
and `h = (TauCeti.analysisMap 𝕜 b₂).adjoint v`, then
`1 / (frameMutualCoherence 𝕜 b₁ b₂) ^ 2 ≤ ‖u‖₀ * ‖v‖₀ ≤ ((‖u‖₀ + ‖v‖₀) / 2) ^ 2`. -/
theorem elad_bruckstein_synthesis_uncertainty
    {𝕜 H ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] [Fintype ι] [Fintype κ]
    (b₁ : OrthonormalBasis ι 𝕜 H) (b₂ : OrthonormalBasis κ 𝕜 H)
    {h : H} (hh : h ≠ 0) {u : EuclideanSpace 𝕜 ι} {v : EuclideanSpace 𝕜 κ}
    (hu : h = (TauCeti.analysisMap 𝕜 b₁).adjoint u)
    (hv : h = (TauCeti.analysisMap 𝕜 b₂).adjoint v) :
    1 / (frameMutualCoherence 𝕜 b₁ b₂) ^ 2 ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ∧
    ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ≤
      ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2 := by
  have heb := elad_bruckstein_uncertainty b₁ b₂ hh
  rw [← ncard_support_withLp_eq_supportCard b₁ hu,
    ← ncard_support_withLp_eq_supportCard b₂ hv] at heb
  exact heb

/-- Same-index specialization of `elad_bruckstein_synthesis_uncertainty` for two orthonormal bases
`b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H` (`[NeZero n]`) written with
`OrthonormalBasis.mutualCoherence`, matching the repaired statement of Theorem `\label{APP}`
(`DONOHO-STARK.tex`, lines 127–136). -/
theorem elad_bruckstein_synthesis_uncertainty_same_index
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [FiniteDimensional 𝕜 H] {n : ℕ} [NeZero n]
    (b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H)
    {h : H} (hh : h ≠ 0) {u v : EuclideanSpace 𝕜 (Fin n)}
    (hu : h = (TauCeti.analysisMap 𝕜 b₁).adjoint u)
    (hv : h = (TauCeti.analysisMap 𝕜 b₂).adjoint v) :
    1 / (b₁.mutualCoherence b₂) ^ 2 ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ∧
    ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ≤
      ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2 := by
  have hsyn := elad_bruckstein_synthesis_uncertainty b₁ b₂ hh hu hv
  simpa [frameMutualCoherence_orthonormalBasis] using hsyn

/-- Coordinate-function form of the repaired Elad–Bruckstein synthesis uncertainty principle for
`u v : Fin n → 𝕜` satisfying `h = ∑ j, u j • b₁ j` and `h = ∑ k, v k • b₂ k`. -/
theorem elad_bruckstein_synthesis_uncertainty_fin_fun
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {n : ℕ} [NeZero n]
    (b₁ b₂ : OrthonormalBasis (Fin n) 𝕜 H)
    {h : H} (hh : h ≠ 0) {u v : Fin n → 𝕜}
    (hu : h = ∑ j : Fin n, u j • b₁ j) (hv : h = ∑ k : Fin n, v k • b₂ k) :
    1 / (b₁.mutualCoherence b₂) ^ 2 ≤
      ((Function.support u).ncard : ℝ) * ((Function.support v).ncard : ℝ) ∧
    ((Function.support u).ncard : ℝ) * ((Function.support v).ncard : ℝ) ≤
      ((((Function.support u).ncard : ℝ) + ((Function.support v).ncard : ℝ)) / 2) ^ 2 := by
  let _ : FiniteDimensional 𝕜 H := Module.Finite.of_basis b₁.toBasis
  let uLp : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 u
  let vLp : EuclideanSpace 𝕜 (Fin n) := WithLp.toLp 2 v
  have huLp : h = (TauCeti.analysisMap 𝕜 b₁).adjoint uLp := by
    rw [TauCeti.adjoint_analysisMap, TauCeti.synthesisMap_apply]
    exact hu
  have hvLp : h = (TauCeti.analysisMap 𝕜 b₂).adjoint vLp := by
    rw [TauCeti.adjoint_analysisMap, TauCeti.synthesisMap_apply]
    exact hv
  have hsyn := elad_bruckstein_synthesis_uncertainty_same_index b₁ b₂ hh huLp hvLp
  rw [WithLp.ofLp_toLp, WithLp.ofLp_toLp] at hsyn
  exact hsyn

/-- Non-vacuity witness for the repaired Elad–Bruckstein synthesis uncertainty principle on
`EuclideanSpace ℂ (Fin 2)` with the standard basis `τ` and discrete Fourier basis `ω` at
`h = τ 0 ≠ 0`. -/
theorem elad_bruckstein_synthesis_uncertainty_witness :
    let τ := EuclideanSpace.basisFun (Fin 2) ℂ
    let ω := fourierOrthonormalBasisFin 2
    let h := τ 0
    let u := τ 0
    let v := (TauCeti.analysisMap ℂ ω) h
    h ≠ 0 ∧
    h = (TauCeti.analysisMap ℂ τ).adjoint u ∧
    h = (TauCeti.analysisMap ℂ ω).adjoint v ∧
    (Function.support (WithLp.ofLp u)).ncard = 1 ∧
    (Function.support (WithLp.ofLp v)).ncard = 2 ∧
    τ.mutualCoherence ω = 1 / Real.sqrt 2 ∧
    1 / (τ.mutualCoherence ω) ^ 2 ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ∧
    ((Function.support (WithLp.ofLp u)).ncard : ℝ) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ≤
      ((((Function.support (WithLp.ofLp u)).ncard : ℝ) +
        ((Function.support (WithLp.ofLp v)).ncard : ℝ)) / 2) ^ 2 := by
  let τ := EuclideanSpace.basisFun (Fin 2) ℂ
  let ω := fourierOrthonormalBasisFin 2
  let h := τ 0
  let u := τ 0
  let v := (TauCeti.analysisMap ℂ ω) h
  have hh : h ≠ 0 := τ.orthonormal.ne_zero 0
  have hu : h = (TauCeti.analysisMap ℂ τ).adjoint u := by
    rw [TauCeti.adjoint_analysisMap, OrthonormalBasis.synthesisMap_eq_repr_symm]
    change τ 0 = τ.repr.symm (τ 0)
    have hrepr : τ.repr (τ 0) = τ 0 := by
      rw [τ.repr_self, EuclideanSpace.basisFun_apply]
    simpa [hrepr] using (τ.repr.symm_apply_apply (τ 0)).symm
  have hv : h = (TauCeti.analysisMap ℂ ω).adjoint v := by
    dsimp only [v]
    rw [TauCeti.adjoint_analysisMap, OrthonormalBasis.synthesisMap_eq_repr_symm,
      OrthonormalBasis.analysisMap_eq_repr]
    exact (ω.repr.symm_apply_apply h).symm
  have hsu : (Function.support (WithLp.ofLp u)).ncard = 1 := by
    have hset : Function.support (WithLp.ofLp u) = ({0} : Set (Fin 2)) := by
      ext i
      dsimp only [u, τ]
      rw [Function.mem_support, Set.mem_singleton_iff, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single]
      by_cases hi : i = 0
      · subst hi
        simp
      · simp [hi]
    rw [hset, Set.ncard_singleton]
  have hsv : (Function.support (WithLp.ofLp v)).ncard = 2 := by
    have hv_repr : v = ω.repr h := by
      simp [v, OrthonormalBasis.analysisMap_eq_repr]
    have hv_eq : (Function.support (WithLp.ofLp v)).ncard = ω.supportCard h := by
      rw [OrthonormalBasis.supportCard_eq_ncard_support, hv_repr]
    have hsupp_ω : ω.supportCard h = 2 := by
      classical
      rw [OrthonormalBasis.supportCard_def]
      have hall : (Finset.univ.filter fun j : Fin 2 ↦ ω.repr h j ≠ 0) = Finset.univ := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [ω.repr_apply_apply]
        intro h0
        have hnorm0 : ‖⟪ω j, h⟫_ℂ‖ = 0 := by simp [h0]
        rw [norm_inner_symm] at hnorm0
        have hmc : ‖⟪h, ω j⟫_ℂ‖ = 1 / Real.sqrt 2 :=
          norm_inner_basisFun_fourierOrthonormalBasisFin 2 0 j
        linarith [one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      rw [hall, Finset.card_univ, Fintype.card_fin]
    rw [hv_eq, hsupp_ω]
  have hcoh : τ.mutualCoherence ω = 1 / Real.sqrt 2 :=
    mutualCoherence_basisFun_fourierOrthonormalBasisFin 2
  have hunc := elad_bruckstein_synthesis_uncertainty_same_index τ ω hh hu hv
  exact ⟨hh, hu, hv, hsu, hsv, hcoh, hunc.1, hunc.2⟩

end HilbertSynthesisUncertainty

section BanachSynthesisUncertainty

section SynthesisDefinitions

variable (𝕜 : Type*) {X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [Fintype ι]

/-- Linear synthesis operator `θ_τ : (ι → 𝕜) →ₗ[𝕜] X` sending `u` to `∑ j : ι, u j • τ j`
(`DONOHO-STARK.tex`, line 255). -/
def synthesisOp (τ : ι → X) : (ι → 𝕜) →ₗ[𝕜] X where
  toFun u := ∑ j : ι, u j • τ j
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Definitional equation for `synthesisOp`. -/
theorem synthesisOp_def (τ : ι → X) :
    synthesisOp 𝕜 τ =
      { toFun := fun u ↦ ∑ j : ι, u j • τ j
        map_add' := fun u v ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c u ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum,
            smul_smul] } := by
  rfl

/-- Evaluation `synthesisOp 𝕜 τ u = ∑ j : ι, u j • τ j`. -/
@[simp, grind =]
theorem synthesisOp_apply (τ : ι → X) (u : ι → 𝕜) :
    synthesisOp 𝕜 τ u = ∑ j : ι, u j • τ j := by
  rfl

/-- Continuous `ℓ^p` synthesis operator
`θ_τ : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X` sending `u` to `∑ j : ι, u j • τ j`. -/
noncomputable def synthesisOpLp (p : ℝ) (τ : ι → X) :
    PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜) →L[𝕜] X :=
  ∑ j : ι, (coordFunctionalLp (ι := ι) 𝕜 p j).smulRight (τ j)

/-- Definitional equation for `synthesisOpLp`. -/
theorem synthesisOpLp_def (p : ℝ) (τ : ι → X) :
    synthesisOpLp 𝕜 p τ = ∑ j : ι, (coordFunctionalLp (ι := ι) 𝕜 p j).smulRight (τ j) := by
  rfl

/-- Evaluation `synthesisOpLp 𝕜 p τ u = ∑ j : ι, u j • τ j`. -/
@[simp, grind =]
theorem synthesisOpLp_apply (p : ℝ) (τ : ι → X)
    (u : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)) :
    synthesisOpLp 𝕜 p τ u = ∑ j : ι, u j • τ j := by
  rw [synthesisOpLp_def, _root_.sum_apply]
  simp

end SynthesisDefinitions

section POrthonormalSynthesis

open PaperLib

variable {𝕜 X ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Every finite `p`-orthonormal basis `(f, τ)` (`NormedSpace.IsFinitePOrthonormalBasis`)
for `X` over `𝕜` is a `p`-Schauder frame for `X` (`DONOHO-STARK.tex`, Definition `\label{PONB}`
and proof at lines 267–274). -/
theorem isPSchauderFrame_of_isFinitePOrthonormalBasis [Fintype ι] [DecidableEq ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ) :
    IsPSchauderFrame 𝕜 p f τ :=
  ⟨hf.one_lt, hf.norm_rpow_eq_sum, fun x ↦ (hf.sum_repr x).symm⟩

/-- For a finite `p`-orthonormal basis `(f, τ)`, `θ_f ∘ θ_τ = id` on `ℓ^p(ι)`
(`DONOHO-STARK.tex`, line 269). -/
theorem analysisOp_comp_synthesisOpLp_eq_id [Fintype ι] [DecidableEq ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ) :
    (analysisOp 𝕜 p f).comp (synthesisOpLp 𝕜 p τ) = ContinuousLinearMap.id 𝕜 _ := by
  ext u j
  simp only [ContinuousLinearMap.comp_apply, analysisOp_apply, synthesisOpLp_apply,
    ContinuousLinearMap.id_apply]
  exact hf.apply_sum_smul (fun k ↦ u k) j

/-- Coordinatewise biorthogonal recovery `f j (synthesisOp 𝕜 τ u) = u j` for a finite
`p`-orthonormal basis `(f, τ)` (`DONOHO-STARK.tex`, lines 269–273). -/
theorem analysisOp_synthesisOp_apply [Fintype ι] [DecidableEq ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ) (u : ι → 𝕜) (j : ι) :
    f j (synthesisOp 𝕜 τ u) = u j := by
  rw [synthesisOp_apply]
  exact hf.apply_sum_smul u j

private lemma supportCard_eq_ncard_of_eq_synthesisOp [Fintype ι] [DecidableEq ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ) {x : X} {u : ι → 𝕜}
    (hu : x = synthesisOp 𝕜 τ u) :
    supportCard f x = (Function.support u).ncard := by
  rw [supportCard_def]
  congr 1
  ext j
  have hcoord : f j x = u j := by
    rw [hu]
    exact analysisOp_synthesisOp_apply hf u j
  simp [hcoord]

private lemma supportCard_eq_ncard_of_eq_synthesisOpLp [Fintype ι] [DecidableEq ι] {p : ℝ}
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ) {x : X}
    {u : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)}
    (hu : x = synthesisOpLp 𝕜 p τ u) :
    supportCard f x = (Function.support (WithLp.ofLp u)).ncard := by
  rw [supportCard_def]
  congr 1
  ext j
  have hcoord : f j x = u j := by
    rw [hu, synthesisOpLp_apply]
    exact hf.apply_sum_smul (fun k ↦ u k) j
  simp [hcoord]

/-- **Banach-Space Synthesis Uncertainty Principle** (`DONOHO-STARK.tex`, Theorem at lines
252–261): for two finite `p`-orthonormal bases `(f, τ)` and `(g, ω)` (`1 < p`, conjugate exponent
`q`) on a normed space `X` over `𝕜` and any nonzero `x = θ_τ u = θ_ω v`,
`1 / crossCoherence f ω ≤ ‖u‖₀^(1/p) * ‖v‖₀^(1/q)` and
`1 / crossCoherence g τ ≤ ‖v‖₀^(1/p) * ‖u‖₀^(1/q)`. -/
theorem pOrthonormalBasis_synthesis_uncertainty
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hg : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    {x : X} (hx : x ≠ 0) {u : ι → 𝕜} {v : κ → 𝕜}
    (hu : x = synthesisOp 𝕜 τ u) (hv : x = synthesisOp 𝕜 ω v) :
    (1 / crossCoherence f ω ≤
      ((Function.support u).ncard : ℝ) ^ (1 / p) *
        ((Function.support v).ncard : ℝ) ^ (1 / q)) ∧
    (1 / crossCoherence g τ ≤
      ((Function.support v).ncard : ℝ) ^ (1 / p) *
        ((Function.support u).ncard : ℝ) ^ (1 / q)) := by
  have hunc := functional_donoho_stark hpq
    (isPSchauderFrame_of_isFinitePOrthonormalBasis hf)
    (isPSchauderFrame_of_isFinitePOrthonormalBasis hg) hx
  rw [supportCard_eq_ncard_of_eq_synthesisOp hf hu,
    supportCard_eq_ncard_of_eq_synthesisOp hg hv] at hunc
  exact hunc

/-- `Fin n` specialization of `pOrthonormalBasis_synthesis_uncertainty`, matching
`DONOHO-STARK.tex` lines 252–261 cleanly on `Fin n`. -/
theorem pOrthonormalBasis_synthesis_uncertainty_fin
    {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : Fin n → StrongDual 𝕜 X} {τ : Fin n → X}
    {g : Fin n → StrongDual 𝕜 X} {ω : Fin n → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hg : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    {x : X} (hx : x ≠ 0) {u v : Fin n → 𝕜}
    (hu : x = synthesisOp 𝕜 τ u) (hv : x = synthesisOp 𝕜 ω v) :
    (1 / crossCoherence f ω ≤
      ((Function.support u).ncard : ℝ) ^ (1 / p) *
        ((Function.support v).ncard : ℝ) ^ (1 / q)) ∧
    (1 / crossCoherence g τ ≤
      ((Function.support v).ncard : ℝ) ^ (1 / p) *
        ((Function.support u).ncard : ℝ) ^ (1 / q)) :=
  pOrthonormalBasis_synthesis_uncertainty hpq hf hg hx hu hv

/-- Form of `pOrthonormalBasis_synthesis_uncertainty` parameterized solely by `{p : ℝ} (hp : 1 < p)`
with explicit conjugate index `q := p / (p - 1)`. -/
theorem pOrthonormalBasis_synthesis_uncertainty_conjExponent
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {p : ℝ} (hp : 1 < p)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hg : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    {x : X} (hx : x ≠ 0) {u : ι → 𝕜} {v : κ → 𝕜}
    (hu : x = synthesisOp 𝕜 τ u) (hv : x = synthesisOp 𝕜 ω v) :
    (1 / crossCoherence f ω ≤
      ((Function.support u).ncard : ℝ) ^ (1 / p) *
        ((Function.support v).ncard : ℝ) ^ (1 / (p / (p - 1)))) ∧
    (1 / crossCoherence g τ ≤
      ((Function.support v).ncard : ℝ) ^ (1 / p) *
        ((Function.support u).ncard : ℝ) ^ (1 / (p / (p - 1)))) :=
  pOrthonormalBasis_synthesis_uncertainty (Real.HolderConjugate.conjExponent hp) hf hg hx hu hv

/-- Continuous `PiLp` version of `pOrthonormalBasis_synthesis_uncertainty`, stated directly for
`u : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)`, `v : PiLp (ENNReal.ofReal p) (fun _ : κ ↦ 𝕜)`,
and `synthesisOpLp`. -/
theorem pOrthonormalBasis_synthesis_uncertainty_lp
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {p q : ℝ} (hpq : p.HolderConjugate q)
    {f : ι → StrongDual 𝕜 X} {τ : ι → X}
    {g : κ → StrongDual 𝕜 X} {ω : κ → X}
    (hf : NormedSpace.IsFinitePOrthonormalBasis p f τ)
    (hg : NormedSpace.IsFinitePOrthonormalBasis p g ω)
    {x : X} (hx : x ≠ 0)
    {u : PiLp (ENNReal.ofReal p) (fun _ : ι ↦ 𝕜)}
    {v : PiLp (ENNReal.ofReal p) (fun _ : κ ↦ 𝕜)}
    (hu : x = synthesisOpLp 𝕜 p τ u) (hv : x = synthesisOpLp 𝕜 p ω v) :
    (1 / crossCoherence f ω ≤
      ((Function.support (WithLp.ofLp u)).ncard : ℝ) ^ (1 / p) *
        ((Function.support (WithLp.ofLp v)).ncard : ℝ) ^ (1 / q)) ∧
    (1 / crossCoherence g τ ≤
      ((Function.support (WithLp.ofLp v)).ncard : ℝ) ^ (1 / p) *
        ((Function.support (WithLp.ofLp u)).ncard : ℝ) ^ (1 / q)) := by
  have hunc := functional_donoho_stark hpq
    (isPSchauderFrame_of_isFinitePOrthonormalBasis hf)
    (isPSchauderFrame_of_isFinitePOrthonormalBasis hg) hx
  rw [supportCard_eq_ncard_of_eq_synthesisOpLp hf hu,
    supportCard_eq_ncard_of_eq_synthesisOpLp hg hv] at hunc
  exact hunc

/-- Genuine non-Hilbert (`p = 3 ≠ 2`, `q = 3 / 2`) non-vacuity witness for
`pOrthonormalBasis_synthesis_uncertainty` on `PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)`:
pairs the canonical `3`-orthonormal basis `(piLpCoordCLM, piLpBasisFun)` with the distinct
swapped/signed `3`-orthonormal basis obtained via `Equiv.swap (0 : Fin 2) 1` and negation at
`x = τ 0 + τ 1 ≠ 0` (`u = ![1, 1]`, `v = ![-1, 1]`). -/
theorem pOrthonormalBasis_synthesis_uncertainty_witness :
    let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
    let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
    let s : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 else 1
    let f := NormedSpace.piLpCoordCLM 3 ℝ (Fin 2)
    let τ := NormedSpace.piLpBasisFun 3 ℝ (Fin 2)
    let g : Fin 2 → StrongDual ℝ (PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)) :=
      fun k ↦ s k • f (e k)
    let ω : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) :=
      fun k ↦ s k • τ (e k)
    let x := τ 0 + τ 1
    let u : Fin 2 → ℝ := ![1, 1]
    let v : Fin 2 → ℝ := ![-1, 1]
    NormedSpace.IsFinitePOrthonormalBasis 3 f τ ∧
    NormedSpace.IsFinitePOrthonormalBasis 3 g ω ∧
    τ ≠ ω ∧
    x ≠ 0 ∧
    x = synthesisOp ℝ τ u ∧
    x = synthesisOp ℝ ω v ∧
    (1 / crossCoherence f ω ≤
      ((Function.support u).ncard : ℝ) ^ ((1 : ℝ) / 3) *
        ((Function.support v).ncard : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) ∧
    (1 / crossCoherence g τ ≤
      ((Function.support v).ncard : ℝ) ^ ((1 : ℝ) / 3) *
        ((Function.support u).ncard : ℝ) ^ ((1 : ℝ) / (3 / 2 : ℝ))) := by
  let _ : Fact (1 ≤ ENNReal.ofReal 3) := ⟨ENNReal.one_le_ofReal.mpr (by norm_num)⟩
  let e : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let s : Fin 2 → ℝ := fun k ↦ if k = 0 then -1 else 1
  let f := NormedSpace.piLpCoordCLM 3 ℝ (Fin 2)
  let τ := NormedSpace.piLpBasisFun 3 ℝ (Fin 2)
  let g : Fin 2 → StrongDual ℝ (PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ)) :=
    fun k ↦ s k • f (e k)
  let ω : Fin 2 → PiLp (ENNReal.ofReal 3) (fun _ : Fin 2 ↦ ℝ) :=
    fun k ↦ s k • τ (e k)
  let x := τ 0 + τ 1
  let u : Fin 2 → ℝ := ![1, 1]
  let v : Fin 2 → ℝ := ![-1, 1]
  have hf : NormedSpace.IsFinitePOrthonormalBasis 3 f τ :=
    NormedSpace.isFinitePOrthonormalBasis_piLp (by norm_num) ℝ (Fin 2)
  have hs_sq (k : Fin 2) : s k * s k = 1 := by
    fin_cases k <;> norm_num [s]
  have hs_norm (k : Fin 2) : ‖s k‖ = 1 := by
    fin_cases k <;> norm_num [s]
  have hg : NormedSpace.IsFinitePOrthonormalBasis 3 g ω := by
    refine NormedSpace.IsFinitePOrthonormalBasis.mk' (by norm_num) ?_ ?_ ?_
    · rw [eq_top_iff]
      intro y _
      have hy : y = ∑ k : Fin 2, g k y • ω k := by
        calc
          y = ∑ j : Fin 2, f j y • τ j := (hf.sum_repr y).symm
          _ = ∑ k : Fin 2, f (e k) y • τ (e k) := (e.sum_comp fun j ↦ f j y • τ j).symm
          _ = ∑ k : Fin 2, g k y • ω k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [g, ω, _root_.smul_apply, smul_eq_mul, smul_smul]
            rw [show (s k * f (e k) y) * s k = (s k * s k) * f (e k) y by ring, hs_sq, one_mul]
      rw [hy]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · intro j k
      simp only [g, ω, _root_.smul_apply, map_smul, smul_eq_mul, hf.apply_basis (e j) (e k)]
      by_cases hjk : j = k
      · subst hjk
        simp [hs_sq]
      · have he : e j ≠ e k := fun h ↦ hjk (e.injective h)
        simp [hjk, he]
    · intro a
      have hsum : ∑ k : Fin 2, a k • ω k =
          ∑ j : Fin 2, (a (e.symm j) * s (e.symm j)) • τ j := by
        calc
          ∑ k : Fin 2, a k • ω k = ∑ k : Fin 2, (a k * s k) • τ (e k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [ω, smul_smul]
          _ = ∑ j : Fin 2, (a (e.symm j) * s (e.symm j)) • τ j := by
            simpa using (e.symm.sum_comp fun k ↦ (a k * s k) • τ (e k)).symm
      rw [hsum, hf.norm_sum_smul]
      congr 1
      calc
        ∑ j : Fin 2, ‖a (e.symm j) * s (e.symm j)‖ ^ (3 : ℝ)
          = ∑ j : Fin 2, ‖a (e.symm j)‖ ^ (3 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, hs_norm, mul_one]
        _ = ∑ k : Fin 2, ‖a k‖ ^ (3 : ℝ) := e.symm.sum_comp fun k ↦ ‖a k‖ ^ (3 : ℝ)
  have hne : τ ≠ ω := by
    intro heq
    have h00 : τ 0 0 = ω 0 0 := congr_arg (fun phi ↦ phi 0 0) heq
    have h1 : τ 0 0 = (1 : ℝ) := by simp [τ]
    have h2 : ω 0 0 = (0 : ℝ) := by simp [ω, τ, e]
    linarith
  have hx : x ≠ 0 := by
    intro hx0
    have hx00 : x 0 = (0 : ℝ) := congr_arg (fun y ↦ y 0) hx0
    simp [x, τ] at hx00
  have hu : x = synthesisOp ℝ τ u := by
    rw [synthesisOp_apply, Fin.sum_univ_two]
    simp [x, u]
  have hv : x = synthesisOp ℝ ω v := by
    rw [synthesisOp_apply, Fin.sum_univ_two]
    simp [x, ω, v, s, e, add_comm]
  have hconj : (3 : ℝ).HolderConjugate (3 / 2) := ⟨by norm_num, by norm_num, by norm_num⟩
  have hunc := pOrthonormalBasis_synthesis_uncertainty hconj hf hg hx hu hv
  exact ⟨hf, hg, hne, hx, hu, hv, hunc.1, hunc.2⟩

end POrthonormalSynthesis

end BanachSynthesisUncertainty

end Papers.arxiv_2304_03324
