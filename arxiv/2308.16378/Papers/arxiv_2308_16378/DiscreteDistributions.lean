/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Baptista, Gabriel Coutinho, Vitor
   Marques, "Unexpected Averages of Mixing Matrices", arXiv:2308.16378 (v1),
   https://arxiv.org/abs/2308.16378. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.AverageMixing
public import PaperLib.Combinatorics.SpectralGraph.GeneralizedCospectral
public import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
public import PaperLib.Combinatorics.SpectralGraph.UniformMixing
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import «Papers».arxiv_2308_16378.GeneralDensities

/-!
# Uniform Average Mixing Under Discrete Distributions

This module formalizes Section 3 (`\label{discrete}`) of Baptista, Coutinho, and Marques,
"Unexpected Averages of Mixing Matrices" (`arXiv:2308.16378v1`):

1. **Multiplicity and trace obstructions (`\label{LemMultipliInequ}`)**:
   `trace_stdAvgMixingMatrix_le_of_uniform` and
   `trace_stdAvgMixingMatrix_bounds_of_uniform`.
2. **Spectral projector uniqueness and exact complete-graph trace**:
   `spectralProj_eq_of_spectral_decomp`, `spectrumMultiset_toFinset_eq_of_spectral_decomp`, and
   `stdAvgMixingMatrix_trace_top`.
3. **Complete graph classification (`\label{PropComplGrap_Great5}`)**:
   `not_hasUniformAvgMixingWith_completeGraph_of_five_le`,
   `exists_hasUniformAvgMixingWith_completeGraph_of_le_four`, and
   `completeGraph_hasUniformAvgMixingWith_iff`.
4. **Complete bipartite graphs and small positive witnesses**:
   `not_hasUniformAvgMixingWith_completeBipartiteGraph`,
   `hasUniformAvgMixingWith_completeBipartiteGraph_one_one`,
   `hasUniformAvgMixingWith_pathGraph_two`,
   `hasUniformMixingAt_completeBipartiteGraph_one_three`,
   `hasUniformAvgMixingWith_completeBipartiteGraph_one_three`,
   `hasUniformAvgMixingWith_completeBipartiteGraph_two_two`, and
   `hasUniformAvgMixingWith_cycleGraph_four`.
5. **Two-point discrete uniform average mixing on `P₃` (`\label{subsecP3Dirac}`)**:
   `spectralProj_pathGraph_three_sqrt_two`, `spectralProj_pathGraph_three_zero`,
   `spectralProj_pathGraph_three_neg_sqrt_two`, `spectrumMultiset_toFinset_pathGraph_three`,
   `pathGraph_three_hasUniformAvgMixingWith_iff`, `p3DiscreteMeasure`,
   `p3DiscreteMeasure_def`, `instIsProbabilityMeasureP3DiscreteMeasure`,
   `hasUniformAvgMixingWith_pathGraph_three_p3DiscreteMeasure`,
   `exists_hasUniformAvgMixingWith_pathGraph_three`, and
   `hasUniformAvgMixingWith_completeBipartiteGraph_one_two`.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2308_16378

/-! ### 1. Multiplicity and Trace Inequalities for Uniform Average Mixing -/

section MultiplicityInequalities

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If a finite simple graph `G` on a nonempty vertex set admits uniform average mixing with
respect to a probability measure `μ`, then `tr(M̂) ≤ (|V| + 1) / 2`. -/
theorem trace_stdAvgMixingMatrix_le_of_uniform [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : G.HasUniformAvgMixingWith μ) :
    G.stdAvgMixingMatrix.trace ≤ ((Fintype.card V : ℝ) + 1) / 2 := by
  have htr1 := G.trace_avgMixingMatrix_of_hasUniformAvgMixingWith h
  have htr_ge := theoPropertAvgMix_trace G μ
  linarith

/-- Two-sided eigenvalue multiplicity trace inequality for graphs admitting uniform average
mixing: `(∑ θ, m_θ^2) / |V| ≤ tr(M̂) ≤ (|V| + 1) / 2`. -/
theorem trace_stdAvgMixingMatrix_bounds_of_uniform [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : G.HasUniformAvgMixingWith μ) :
    (∑ θ ∈ G.spectrumMultiset.toFinset, (G.eigenvalueMultiplicity θ : ℝ) ^ 2) /
        (Fintype.card V : ℝ) ≤
      G.stdAvgMixingMatrix.trace ∧
    G.stdAvgMixingMatrix.trace ≤ ((Fintype.card V : ℝ) + 1) / 2 := by
  have hlb := G.sum_sq_count_roots_div_card_le_trace_std
  simp only [SimpleGraph.eigenvalueMultiplicity_def, SimpleGraph.spectrumMultiset_def] at hlb ⊢
  exact ⟨hlb, trace_stdAvgMixingMatrix_le_of_uniform G h⟩

end MultiplicityInequalities

/-! ### 2. Spectral Projector Uniqueness and Exact Trace on Complete Graphs -/

section SpectralDecompUniqueness

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma adjMatrix_mul_of_spectral_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset ℝ) (P : ℝ → Matrix V V ℝ)
    (hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0)
    (hadj : ∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ) {ν : ℝ} (hν : ν ∈ S) :
    G.adjMatrix ℝ * P ν = ν • P ν := by
  rw [← hadj, Matrix.sum_mul]
  have hterm : ∀ μ ∈ S, (μ • P μ) * P ν = if μ = ν then ν • P ν else 0 := fun μ hμ ↦ by
    rw [Matrix.smul_mul, hmul μ hμ ν hν]
    split_ifs with h
    · subst h; rfl
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S ν (fun _ ↦ ν • P ν)]
  simp [hν]

private lemma spectralProj_mul_eq_zero_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset ℝ) (P : ℝ → Matrix V V ℝ)
    (hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0)
    (hadj : ∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ) {μ ν : ℝ} (hν : ν ∈ S) (hne : μ ≠ ν) :
    G.spectralProj μ * P ν = 0 := by
  have hzero : (μ - ν) • (G.spectralProj μ * P ν) = 0 := by
    calc
      (μ - ν) • (G.spectralProj μ * P ν)
          = μ • (G.spectralProj μ * P ν) - ν • (G.spectralProj μ * P ν) := sub_smul _ _ _
      _ = (μ • G.spectralProj μ) * P ν - G.spectralProj μ * (ν • P ν) := by
          rw [Matrix.smul_mul, Matrix.mul_smul]
      _ = (G.spectralProj μ * G.adjMatrix ℝ) * P ν -
            G.spectralProj μ * (G.adjMatrix ℝ * P ν) := by
          rw [G.spectralProj_mul_adjMatrix μ,
            adjMatrix_mul_of_spectral_decomp G S P hmul hadj hν]
      _ = 0 := by rw [Matrix.mul_assoc, sub_self]
  exact (smul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)

/-- Uniqueness of orthogonal spectral projections from a finite resolution of the identity:
if `P` is a family of mutually orthogonal idempotents on `S` summing to `1` with
`∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ`, then `G.spectralProj θ = if θ ∈ S then P θ else 0`. -/
theorem spectralProj_eq_of_spectral_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset ℝ) (P : ℝ → Matrix V V ℝ)
    (hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0)
    (hsum : ∑ θ ∈ S, P θ = 1) (hadj : ∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ) (θ : ℝ) :
    G.spectralProj θ = if θ ∈ S then P θ else 0 := by
  have hdiag : ∀ ν ∈ S, G.spectralProj ν * P ν = P ν := fun ν hν ↦ by
    have h1 : P ν = (∑ μ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj μ) * P ν := by
      rw [G.sum_spectralProj_eq_one, Matrix.one_mul]
    rw [Matrix.sum_mul] at h1
    by_cases hmem : ν ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset
    · have hsum_eq :
          (∑ μ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj μ * P ν) =
            G.spectralProj ν * P ν :=
        Finset.sum_eq_single ν
          (fun μ _ hne ↦ spectralProj_mul_eq_zero_of_ne G S P hmul hadj hν hne)
          (fun hnot ↦ absurd hmem hnot)
      exact (h1.trans hsum_eq).symm
    · have hsum_zero :
          (∑ μ ∈ ((G.adjMatrix ℝ).charpoly).roots.toFinset, G.spectralProj μ * P ν) = 0 :=
        Finset.sum_eq_zero fun μ hμ ↦
          spectralProj_mul_eq_zero_of_ne G S P hmul hadj hν (fun h ↦ hmem (h ▸ hμ))
      have hP0 : P ν = 0 := h1.trans hsum_zero
      rw [hP0, Matrix.mul_zero]
  have hprod : ∀ ν ∈ S, G.spectralProj θ * P ν = if θ = ν then P ν else 0 := fun ν hν ↦ by
    by_cases h : θ = ν
    · subst h; simp [hdiag θ hν]
    · simp [h, spectralProj_mul_eq_zero_of_ne G S P hmul hadj hν h]
  calc
    G.spectralProj θ = G.spectralProj θ * ∑ ν ∈ S, P ν := by rw [hsum, Matrix.mul_one]
    _ = ∑ ν ∈ S, G.spectralProj θ * P ν := Matrix.mul_sum _ _ _
    _ = ∑ ν ∈ S, if θ = ν then P ν else 0 := Finset.sum_congr rfl hprod
    _ = if θ ∈ S then P θ else 0 := by
        rw [Finset.sum_ite_eq S θ P]

/-- When every projector `P θ` (`θ ∈ S`) in a spectral decomposition is nonzero, the distinct
real eigenvalues `G.spectrumMultiset.toFinset` equal `S`. -/
theorem spectrumMultiset_toFinset_eq_of_spectral_decomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset ℝ) (P : ℝ → Matrix V V ℝ)
    (hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0)
    (hsum : ∑ θ ∈ S, P θ = 1) (hadj : ∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ)
    (hne : ∀ θ ∈ S, P θ ≠ 0) :
    G.spectrumMultiset.toFinset = S := by
  ext θ
  rw [G.spectrumMultiset_def, ← not_iff_not, ← G.spectralProj_eq_zero_iff,
    spectralProj_eq_of_spectral_decomp G S P hmul hsum hadj θ]
  split_ifs with h
  · exact iff_of_false (hne θ h) (by simpa using h)
  · exact iff_of_true rfl (by simpa using h)

/-- For `1 ≤ n`, the trace of the standard average mixing matrix of the complete graph `K_n`
equals `n - 2 + 2 / n`. -/
theorem stdAvgMixingMatrix_trace_top (n : ℕ) (hn : 1 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).stdAvgMixingMatrix.trace = (n : ℝ) - 2 + 2 / (n : ℝ) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · let S : Finset ℝ := {0}
    let P : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    have hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0 := by
      intro θ₁ h₁ θ₂ h₂
      simp only [S, Finset.mem_singleton] at h₁ h₂
      subst h₁ h₂
      simp [P]
    have hsum : ∑ θ ∈ S, P θ = 1 := by simp [S, P]
    have hadj : ∑ θ ∈ S, θ • P θ = (⊤ : SimpleGraph (Fin 1)).adjMatrix ℝ := by
      ext u v
      cases Subsingleton.elim u v
      simp [S, P]
    have hne : ∀ θ ∈ S, P θ ≠ 0 := by
      intro θ _ h0
      have hent := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h0
      simp [P] at hent
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, SimpleGraph.stdAvgMixingMatrix_apply,
      spectrumMultiset_toFinset_eq_of_spectral_decomp _ S P hmul hsum hadj hne]
    have hsp : (⊤ : SimpleGraph (Fin 1)).spectralProj 0 0 0 = 1 := by
      rw [spectralProj_eq_of_spectral_decomp _ S P hmul hsum hadj 0]
      simp [S, P]
    simp [S, hsp]
  · let nR : ℝ := (n : ℝ)
    have hnR_ne : nR ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hdist : nR - 1 ≠ -1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
      change (2 : ℝ) ≤ nR at this
      linarith
    let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1
    let E₀ : Matrix (Fin n) (Fin n) ℝ := (1 / nR) • J
    let E₁ : Matrix (Fin n) (Fin n) ℝ := 1 - E₀
    let P : ℝ → Matrix (Fin n) (Fin n) ℝ := fun θ ↦ if θ = nR - 1 then E₀ else E₁
    let S : Finset ℝ := {nR - 1, -1}
    have hJJ : J * J = nR • J := by
      ext u v
      simp [J, nR, Matrix.mul_apply]
    have hE00 : E₀ * E₀ = E₀ := by
      dsimp [E₀]
      rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
      congr 1
      field_simp [hnR_ne]
    have hE01 : E₀ * E₁ = 0 := by
      dsimp [E₁]
      rw [Matrix.mul_sub, Matrix.mul_one, hE00, sub_self]
    have hE10 : E₁ * E₀ = 0 := by
      dsimp [E₁]
      rw [Matrix.sub_mul, Matrix.one_mul, hE00, sub_self]
    have hE11 : E₁ * E₁ = E₁ := by
      dsimp [E₁]
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hE00, sub_self, sub_zero]
    have hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0 := by
      intro θ₁ h₁ θ₂ h₂
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      dsimp [P]
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
        split_ifs <;> simp_all
    have hsum : ∑ θ ∈ S, P θ = 1 := by
      rw [Finset.sum_pair hdist]
      simp [P, hdist.symm, E₁]
    have hadj : ∑ θ ∈ S, θ • P θ = (⊤ : SimpleGraph (Fin n)).adjMatrix ℝ := by
      rw [Finset.sum_pair hdist]
      simp only [P, ↓reduceIte, hdist.symm]
      ext u v
      by_cases huv : u = v
      · subst huv
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
          E₁, E₀, J, Matrix.of_apply, smul_eq_mul, mul_one, SimpleGraph.adjMatrix_apply,
          SimpleGraph.top_adj, ne_eq, not_true_eq_false, ↓reduceIte]
        field_simp [hnR_ne]
        ring
      · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_ne huv,
          E₁, E₀, J, Matrix.of_apply, smul_eq_mul, mul_one, SimpleGraph.adjMatrix_apply,
          SimpleGraph.top_adj, ne_eq, huv, not_false_eq_true, ↓reduceIte]
        field_simp [hnR_ne]
        ring
    have hne : ∀ θ ∈ S, P θ ≠ 0 := by
      let u₀ : Fin n := ⟨0, by omega⟩
      intro θ hθ h0
      have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M u₀ u₀) h0
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hθ
      rcases hθ with rfl | rfl
      · exact hnR_ne (by simpa [P, E₀, J] using hent)
      · simp only [P, hdist.symm, ↓reduceIte, E₁, E₀, J, Matrix.sub_apply, Matrix.one_apply_eq,
          Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one, Matrix.zero_apply] at hent
        have hnR2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        change (2 : ℝ) ≤ nR at hnR2
        have hmul0 := congrArg (· * nR) hent
        field_simp [hnR_ne] at hmul0
        linarith
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, SimpleGraph.stdAvgMixingMatrix_apply,
      spectrumMultiset_toFinset_eq_of_spectral_decomp _ S P hmul hsum hadj hne]
    have hsp₁ : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).spectralProj (nR - 1) u u = 1 / nR := by
      intro u
      rw [spectralProj_eq_of_spectral_decomp _ S P hmul hsum hadj (nR - 1)]
      simp [S, P, E₀, J]
    have hsp₂ : ∀ u : Fin n, (⊤ : SimpleGraph (Fin n)).spectralProj (-1) u u = 1 - 1 / nR := by
      intro u
      rw [spectralProj_eq_of_spectral_decomp _ S P hmul hsum hadj (-1)]
      simp [S, P, hdist.symm, E₁, E₀, J]
    have hrow : ∀ u : Fin n,
        (∑ θ ∈ ({nR - 1, -1} : Finset ℝ),
          (⊤ : SimpleGraph (Fin n)).spectralProj θ u u *
            (⊤ : SimpleGraph (Fin n)).spectralProj θ u u) =
        (1 / nR) * (1 / nR) + (1 - 1 / nR) * (1 - 1 / nR) := fun u ↦ by
      rw [Finset.sum_pair hdist, hsp₁ u, hsp₂ u]
    rw [Finset.sum_congr rfl fun u _ ↦ hrow u]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnR_ne]
    ring

end SpectralDecompUniqueness

/-! ### 3. Complete Graphs and Uniform Average Mixing -/

section CompleteGraphs

/-- Instantaneous uniform mixing at time `t` yields uniform average mixing under `Measure.dirac t`.
-/
theorem hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℝ}
    (h : G.HasUniformMixingAt t) :
    G.HasUniformAvgMixingWith (Measure.dirac t) := by
  intro u v
  rw [G.avgMixingMatrix_dirac t, G.mixingMatrix_apply t u v, Complex.normSq_eq_norm_sq,
    h.norm_sq_eq u v, one_div]

/-- No complete graph `K_n` with `n ≥ 5` admits uniform average mixing under any probability
measure. -/
theorem not_hasUniformAvgMixingWith_completeGraph_of_five_le (n : ℕ) (hn : 5 ≤ n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ (⊤ : SimpleGraph (Fin n)).HasUniformAvgMixingWith μ := by
  intro h
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hle := trace_stdAvgMixingMatrix_le_of_uniform (⊤ : SimpleGraph (Fin n)) h
  rw [stdAvgMixingMatrix_trace_top n (by omega), Fintype.card_fin] at hle
  have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hmul := mul_le_mul_of_nonneg_right hle hn_pos.le
  have hleft : ((n : ℝ) - 2 + 2 / (n : ℝ)) * (n : ℝ) = (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2 := by
    field_simp [hn_ne]
  rw [hleft] at hmul
  nlinarith

/-- Every complete graph `K_n` with `n ≤ 4` admits uniform average mixing under a Dirac measure.
-/
theorem exists_hasUniformAvgMixingWith_completeGraph_of_le_four (n : ℕ) (hn4 : n ≤ 4) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (⊤ : SimpleGraph (Fin n)).HasUniformAvgMixingWith μ := by
  interval_cases n
  · exact ⟨Measure.dirac 0, inferInstance, fun u ↦ Fin.elim0 u⟩
  · refine ⟨Measure.dirac 0, inferInstance, hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt ?_⟩
    rw [SimpleGraph.hasUniformMixingAt_top_iff, Fintype.card_fin]
    exact Or.inl rfl
  · exact ⟨Measure.dirac (Real.pi / 4), inferInstance,
      hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt
        SimpleGraph.hasUniformMixingAt_completeGraph_fin_two⟩
  · refine ⟨Measure.dirac (2 * Real.pi / 9), inferInstance,
      hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt ?_⟩
    rw [SimpleGraph.hasUniformMixingAt_top_iff, Fintype.card_fin]
    right
    push_cast
    rw [show (3 : ℝ) * (2 * Real.pi / 9) = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  · refine ⟨Measure.dirac (Real.pi / 4), inferInstance,
      hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt ?_⟩
    rw [SimpleGraph.hasUniformMixingAt_top_iff, Fintype.card_fin]
    right
    push_cast
    rw [show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring, Real.cos_pi]
    norm_num

/-- A complete graph `K_n` admits uniform average mixing under some probability measure if and only
if `n ≤ 4`. -/
theorem completeGraph_hasUniformAvgMixingWith_iff (n : ℕ) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      (⊤ : SimpleGraph (Fin n)).HasUniformAvgMixingWith μ) ↔ n ≤ 4 := by
  refine ⟨fun ⟨μ, _, hμ⟩ ↦ ?_, fun hn4 ↦
    exists_hasUniformAvgMixingWith_completeGraph_of_le_four n hn4⟩
  by_contra hlt
  exact not_hasUniformAvgMixingWith_completeGraph_of_five_le n (by omega) μ hμ

end CompleteGraphs

/-! ### 4. Complete Bipartite Graphs and Small Witnesses -/

section CompleteBipartiteGraphs

private def completeBipartiteIsoMultipartite (m n : ℕ) :
    completeBipartiteGraph (Fin m) (Fin n) ≃g
      SimpleGraph.completeMultipartiteGraphFin ![m, n] where
  toFun
    | Sum.inl i => ⟨0, i⟩
    | Sum.inr j => ⟨1, j⟩
  invFun
    | ⟨⟨0, _⟩, i⟩ => Sum.inl i
    | ⟨⟨1, _⟩, j⟩ => Sum.inr j
  left_inv := by rintro (i | j) <;> rfl
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> rfl
  map_rel_iff' := by rintro (i | j) (i' | j') <;> simp

private def completeBipartiteZeroLeftIsoBot (n : ℕ) :
    completeBipartiteGraph (Fin 0) (Fin n) ≃g (⊥ : SimpleGraph (Fin n)) where
  toFun
    | Sum.inl a => Fin.elim0 a
    | Sum.inr b => b
  invFun := Sum.inr
  left_inv := by
    rintro (a | b)
    · exact Fin.elim0 a
    · rfl
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · exact Fin.elim0 a
    · exact Fin.elim0 a
    · exact Fin.elim0 a'
    · simp

private def completeBipartiteZeroRightIsoBot (m : ℕ) :
    completeBipartiteGraph (Fin m) (Fin 0) ≃g (⊥ : SimpleGraph (Fin m)) where
  toFun
    | Sum.inl a => a
    | Sum.inr b => Fin.elim0 b
  invFun := Sum.inl
  left_inv := by
    rintro (a | b)
    · rfl
    · exact Fin.elim0 b
  right_inv := fun _ ↦ rfl
  map_rel_iff' := by
    rintro (a | b) (a' | b')
    · simp
    · exact Fin.elim0 b'
    · exact Fin.elim0 b
    · exact Fin.elim0 b

private lemma not_hasUniformAvgMixingWith_bot {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : 2 ≤ Fintype.card V) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ (⊥ : SimpleGraph V).HasUniformAvgMixingWith μ := by
  intro h
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle := trace_stdAvgMixingMatrix_le_of_uniform (⊥ : SimpleGraph V) h
  have hlb := (⊥ : SimpleGraph V).sum_sq_count_roots_div_card_le_trace_std
  have hadj : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by
    ext u v
    simp [SimpleGraph.adjMatrix_apply]
  have hspec : (⊥ : SimpleGraph V).spectrumMultiset =
      Multiset.replicate (Fintype.card V) (0 : ℝ) := by
    rw [SimpleGraph.spectrumMultiset_def, hadj, Matrix.charpoly_zero,
      Polynomial.roots_X_pow, Multiset.nsmul_singleton]
  have hfin : (⊥ : SimpleGraph V).spectrumMultiset.toFinset = {0} := by
    rw [hspec, Multiset.toFinset_replicate]
    simp [show Fintype.card V ≠ 0 by omega]
  have hmult : ((⊥ : SimpleGraph V).adjMatrix ℝ).charpoly.roots.count 0 = Fintype.card V := by
    rw [← SimpleGraph.spectrumMultiset_def, hspec, Multiset.count_replicate_self]
  rw [hfin, Finset.sum_singleton, hmult] at hlb
  have hv2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hv_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hcomb : (Fintype.card V : ℝ) ^ 2 / (Fintype.card V : ℝ) ≤
      ((Fintype.card V : ℝ) + 1) / 2 := hlb.trans hle
  rw [sq, mul_div_cancel_right₀ _ hv_pos.ne'] at hcomb
  linarith

/-- No complete bipartite graph `K_{m,n}` with `m + n > 7` admits uniform average mixing under any
probability measure. -/
theorem not_hasUniformAvgMixingWith_completeBipartiteGraph (m n : ℕ) (hmn : 7 < m + n)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ¬ (completeBipartiteGraph (Fin m) (Fin n)).HasUniformAvgMixingWith μ := by
  by_cases hm : m = 0
  · subst hm
    rw [← (completeBipartiteZeroLeftIsoBot n).hasUniformAvgMixingWith_iff]
    exact not_hasUniformAvgMixingWith_bot (by simp; omega) μ
  by_cases hn : n = 0
  · subst hn
    rw [← (completeBipartiteZeroRightIsoBot m).hasUniformAvgMixingWith_iff]
    exact not_hasUniformAvgMixingWith_bot (by simp; omega) μ
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
  intro h
  have : Nonempty (Fin m ⊕ Fin n) := ⟨Sum.inl ⟨0, hm1⟩⟩
  have hle := trace_stdAvgMixingMatrix_le_of_uniform (completeBipartiteGraph (Fin m) (Fin n)) h
  have hlb := (completeBipartiteGraph (Fin m) (Fin n)).sum_sq_count_roots_div_card_le_trace_std
  simp only [← SimpleGraph.eigenvalueMultiplicity_def, ← SimpleGraph.spectrumMultiset_def] at hlb
  let s : ℝ := Real.sqrt ((m : ℝ) * (n : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = (m : ℝ) * (n : ℝ) := Real.sq_sqrt (by positivity)
  have hchar : ((completeBipartiteGraph (Fin m) (Fin n)).adjMatrix ℝ).charpoly =
      Polynomial.X ^ (m + n - 2) *
        ((Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s))) := by
    rw [(completeBipartiteIsoMultipartite m n).charpoly_adjMatrix_eq ℝ,
      SimpleGraph.charpoly_adjMatrix_completeMultipartiteGraphFin_two hm1 hn1]
    congr 1
    simp only [map_neg, ← hs_sq, map_pow]
    ring
  have hne_poly : Polynomial.X ^ (m + n - 2) *
      ((Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C (-s))) ≠ 0 :=
    mul_ne_zero (Polynomial.monic_X_pow _).ne_zero
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero s) (Polynomial.X_sub_C_ne_zero (-s)))
  have hspec : (completeBipartiteGraph (Fin m) (Fin n)).spectrumMultiset =
      Multiset.replicate (m + n - 2) 0 + ({s} + {-s}) := by
    rw [SimpleGraph.spectrumMultiset_def, hchar, Polynomial.roots_mul hne_poly,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero s)
        (Polynomial.X_sub_C_ne_zero (-s))),
      Polynomial.roots_X_pow, Multiset.nsmul_singleton,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hns0 : -s ≠ 0 := by linarith
  have hsns : s ≠ -s := by linarith
  have hsub : (completeBipartiteGraph (Fin m) (Fin n)).spectrumMultiset.toFinset ⊆
      ({0, s, -s} : Finset ℝ) := by
    intro θ hθ
    rw [Multiset.mem_toFinset, hspec, Multiset.mem_add, Multiset.mem_add,
      Multiset.mem_replicate, Multiset.mem_singleton, Multiset.mem_singleton] at hθ
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hθ with ⟨_, rfl⟩ | rfl | rfl <;> tauto
  have hsum_sq :
      ∑ θ ∈ (completeBipartiteGraph (Fin m) (Fin n)).spectrumMultiset.toFinset,
          ((completeBipartiteGraph (Fin m) (Fin n)).eigenvalueMultiplicity θ : ℝ) ^ 2 =
        ((m + n - 2 : ℕ) : ℝ) ^ 2 + 2 := by
    rw [Finset.sum_subset hsub (fun θ _ hnot ↦ by
      rw [Multiset.mem_toFinset] at hnot
      have hpos :=
        (completeBipartiteGraph (Fin m) (Fin n)).mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity
          θ
      rw [hpos, not_lt, Nat.le_zero] at hnot
      simp [hnot])]
    rw [Finset.sum_insert (by simp [hs0.symm, hns0.symm]),
      Finset.sum_insert (by simp [hsns]), Finset.sum_singleton]
    have hm0 : (completeBipartiteGraph (Fin m) (Fin n)).eigenvalueMultiplicity 0 = m + n - 2 := by
      simp [SimpleGraph.eigenvalueMultiplicity_def, hspec, hs0.symm, hns0.symm]
    have hms : (completeBipartiteGraph (Fin m) (Fin n)).eigenvalueMultiplicity s = 1 := by
      simp [SimpleGraph.eigenvalueMultiplicity_def, hspec, Multiset.mem_replicate, hs0, hsns]
    have hmns : (completeBipartiteGraph (Fin m) (Fin n)).eigenvalueMultiplicity (-s) = 1 := by
      simp [SimpleGraph.eigenvalueMultiplicity_def, hspec, Multiset.mem_replicate, hns0, hsns.symm]
    rw [hm0, hms, hmns]
    norm_num
  have hcard : Fintype.card (Fin m ⊕ Fin n) = m + n := by simp
  rw [hsum_sq, hcard] at hlb
  rw [hcard] at hle
  have hcomb : (((m + n - 2 : ℕ) : ℝ) ^ 2 + 2) / ((m + n : ℕ) : ℝ) ≤
      (((m + n : ℕ) : ℝ) + 1) / 2 := hlb.trans hle
  have hv8 : (8 : ℝ) ≤ ((m + n : ℕ) : ℝ) := by exact_mod_cast hmn
  have hv_pos : (0 : ℝ) < ((m + n : ℕ) : ℝ) := by linarith
  have hcast : ((m + n - 2 : ℕ) : ℝ) = ((m + n : ℕ) : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hcast] at hcomb
  have hmul := mul_le_mul_of_nonneg_right hcomb hv_pos.le
  rw [div_mul_cancel₀ _ hv_pos.ne'] at hmul
  nlinarith

private def completeBipartiteOneOneIsoTop :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g (⊤ : SimpleGraph (Fin 2)) where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

private def completeBipartiteOneOneIsoPathTwo :
    completeBipartiteGraph (Fin 1) (Fin 1) ≃g pathGraph 2 where
  toFun
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [pathGraph_adj]

private def completeBipartiteTwoTwoIsoCycleFour :
    completeBipartiteGraph (Fin 2) (Fin 2) ≃g cycleGraph 4 where
  toFun
    | Sum.inl 0 => 0
    | Sum.inl 1 => 2
    | Sum.inr 0 => 1
    | Sum.inr 1 => 3
  invFun
    | 0 => Sum.inl 0
    | 1 => Sum.inr 0
    | 2 => Sum.inl 1
    | 3 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

/-- Positive witness: `K_{1,1}` admits uniform average mixing under `Measure.dirac (π / 4)`. -/
theorem hasUniformAvgMixingWith_completeBipartiteGraph_one_one :
    (completeBipartiteGraph (Fin 1) (Fin 1)).HasUniformAvgMixingWith
      (Measure.dirac (Real.pi / 4)) := by
  rw [← completeBipartiteOneOneIsoTop.hasUniformAvgMixingWith_iff]
  exact hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt
    SimpleGraph.hasUniformMixingAt_completeGraph_fin_two

/-- Positive witness: `P₂` (`pathGraph 2`) admits uniform average mixing under
`Measure.dirac (π / 4)`. -/
theorem hasUniformAvgMixingWith_pathGraph_two :
    (pathGraph 2).HasUniformAvgMixingWith (Measure.dirac (Real.pi / 4)) := by
  rw [completeBipartiteOneOneIsoPathTwo.hasUniformAvgMixingWith_iff]
  exact hasUniformAvgMixingWith_completeBipartiteGraph_one_one

/-- Positive witness: `K_{1,3}` exhibits instantaneous uniform mixing at `2 * π / (3 * √3)`. -/
theorem hasUniformMixingAt_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).HasUniformMixingAt
      (2 * Real.pi / (3 * Real.sqrt 3)) := by
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  let s : ℝ := Real.sqrt 3
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  let Ppos : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.of fun u v ↦ match u, v with
      | Sum.inl _, Sum.inl _ => 1 / 2
      | Sum.inr _, Sum.inr _ => 1 / 6
      | Sum.inl _, Sum.inr _ => s / 6
      | Sum.inr _, Sum.inl _ => s / 6
  let Pneg : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ :=
    Matrix.of fun u v ↦ match u, v with
      | Sum.inl _, Sum.inl _ => 1 / 2
      | Sum.inr _, Sum.inr _ => 1 / 6
      | Sum.inl _, Sum.inr _ => -(s / 6)
      | Sum.inr _, Sum.inl _ => -(s / 6)
  let Pzero : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ := 1 - Ppos - Pneg
  have hPP : Ppos * Ppos = Ppos := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Ppos, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat]
    all_goals ring_nf
    all_goals (rw [hs_sq]; norm_num)
  have hNN : Pneg * Pneg = Pneg := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Pneg, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat]
    all_goals ring_nf
    all_goals (rw [hs_sq]; norm_num)
  have hPN : Ppos * Pneg = 0 := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Ppos, Pneg, Matrix.of_apply, Matrix.zero_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat]
    · ring_nf; rw [hs_sq]; norm_num
    · ring
    · ring
    · ring_nf; rw [hs_sq]; norm_num
  have hNP : Pneg * Ppos = 0 := by
    ext u v
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [Ppos, Pneg, Matrix.of_apply, Matrix.zero_apply, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, Nat.cast_ofNat]
    · ring_nf; rw [hs_sq]; norm_num
    · ring
    · ring
    · ring_nf; rw [hs_sq]; norm_num
  have hPZ : Ppos * Pzero = 0 := by
    dsimp [Pzero]; rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hPP, hPN]; simp
  have hZP : Pzero * Ppos = 0 := by
    dsimp [Pzero]; rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hPP, hNP]; simp
  have hNZ : Pneg * Pzero = 0 := by
    dsimp [Pzero]; rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, hNP, hNN]; simp
  have hZN : Pzero * Pneg = 0 := by
    dsimp [Pzero]; rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hPN, hNN]; simp
  have hZZ : Pzero * Pzero = Pzero := by
    dsimp [Pzero]; rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, hPZ, hNZ, sub_zero, sub_zero]
  let S : Finset ℝ := {s, 0, -s}
  let P : ℝ → Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ := fun θ ↦
    if θ = s then Ppos else if θ = 0 then Pzero else Pneg
  have h0s : (0 : ℝ) ≠ s := hs_pos.ne
  have hns0 : -s ≠ 0 := by linarith
  have hsns : s ≠ -s := by linarith
  have hmul : ∀ θ₁ ∈ S, ∀ θ₂ ∈ S, P θ₁ * P θ₂ = if θ₁ = θ₂ then P θ₁ else 0 := by
    intro θ₁ h₁ θ₂ h₂
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp [P, h0s, hs_ne, hns0, hns0.symm, hsns, hsns.symm,
        hPP, hPZ, hPN, hZP, hZZ, hZN, hNP, hNZ, hNN]
  have hsum : ∑ θ ∈ S, P θ = 1 := by
    rw [Finset.sum_insert (by simp [h0s.symm, hsns]), Finset.sum_insert (by simp [hs_ne]),
      Finset.sum_singleton]
    simp [P, h0s, hns0, hsns.symm, Pzero]
  have hadj : ∑ θ ∈ S, θ • P θ = G.adjMatrix ℝ := by
    rw [Finset.sum_insert (by simp [h0s.symm, hsns]), Finset.sum_insert (by simp [hs_ne]),
      Finset.sum_singleton]
    simp only [P, ↓reduceIte, h0s, hns0, hsns.symm, zero_smul, zero_add]
    ext u v
    rcases u with u | u <;> rcases v with v | v <;>
      simp only [G, Ppos, Pneg, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        SimpleGraph.adjMatrix_apply, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isLeft_inr,
        Sum.isRight_inl, Sum.isRight_inr]
    all_goals simp
    all_goals ring_nf
    all_goals (rw [hs_sq]; norm_num)
  have hne : ∀ θ ∈ S, P θ ≠ 0 := by
    intro θ hθ h0
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl
    · have := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ ↦
        M (Sum.inl 0) (Sum.inl 0)) h0
      simp [P, Ppos] at this
    · have := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ ↦
        M (Sum.inr 0) (Sum.inr 0)) h0
      simp [P, h0s, Pzero, Ppos, Pneg] at this
      norm_num at this
    · have := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ ↦
        M (Sum.inl 0) (Sum.inl 0)) h0
      simp [P, hsns.symm, hns0, Pneg] at this
  have hts : (2 * Real.pi / (3 * s)) * s = 2 * Real.pi / 3 := by
    field_simp [hs_ne]
  have hexp_pos : Complex.exp (Complex.I * ((2 * Real.pi / (3 * s) : ℝ) : ℂ) * (s : ℂ)) =
      (-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * ((2 * Real.pi / (3 * s) : ℝ) : ℂ) * (s : ℂ) =
        (((2 * Real.pi / (3 * s)) * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
      hts, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast [s]
    ring
  have hexp_neg : Complex.exp (Complex.I * ((2 * Real.pi / (3 * s) : ℝ) : ℂ) * ((-s : ℝ) : ℂ)) =
      (-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I := by
    rw [show Complex.I * ((2 * Real.pi / (3 * s) : ℝ) : ℂ) * ((-s : ℝ) : ℂ) =
        ((-((2 * Real.pi / (3 * s)) * s) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      hts, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_sub, Real.sin_pi_div_three]
    push_cast [s]
    ring
  rw [SimpleGraph.hasUniformMixingAt_iff_of_nonempty]
  intro u v
  change ‖G.quantumWalk (2 * Real.pi / (3 * s)) u v‖ ^ 2 =
    1 / (Fintype.card (Fin 1 ⊕ Fin 3) : ℝ)
  rw [G.quantumWalk_apply_eq_sum_spectralProj,
    spectrumMultiset_toFinset_eq_of_spectral_decomp G S P hmul hsum hadj hne,
    Finset.sum_insert (by simp [h0s.symm, hsns]), Finset.sum_insert (by simp [hs_ne]),
    Finset.sum_singleton,
    spectralProj_eq_of_spectral_decomp G S P hmul hsum hadj s,
    spectralProj_eq_of_spectral_decomp G S P hmul hsum hadj 0,
    spectralProj_eq_of_spectral_decomp G S P hmul hsum hadj (-s)]
  simp only [S, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, ↓reduceIte,
    P, h0s, hs_ne, hns0, hsns.symm, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    hexp_pos, hexp_neg]
  have hcard4 : (1 : ℝ) / (Fintype.card (Fin 1 ⊕ Fin 3) : ℝ) = 1 / 4 := by norm_num
  rw [hcard4]
  have hs_sqC : (s : ℂ) ^ 2 = 3 := by exact_mod_cast hs_sq
  rcases u with u | u <;> rcases v with v | v
  · have huv : u = v := Subsingleton.elim u v
    subst huv
    have hpz : Pzero (Sum.inl u) (Sum.inl u) = 0 := by
      simp [Pzero, Ppos, Pneg]
      norm_num
    have hval : ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) * (Ppos (Sum.inl u) (Sum.inl u) : ℂ) +
        ((Pzero (Sum.inl u) (Sum.inl u) : ℂ) +
        ((-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I) * (Pneg (Sum.inl u) (Sum.inl u) : ℂ)) =
        (-1 / 2 : ℂ) := by
      rw [hpz]
      simp [Ppos, Pneg]
      ring
    rw [hval]
    norm_num
  · have hpz : Pzero (Sum.inl u) (Sum.inr v) = 0 := by simp [Pzero, Ppos, Pneg]
    have hval : ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) * (Ppos (Sum.inl u) (Sum.inr v) : ℂ) +
        ((Pzero (Sum.inl u) (Sum.inr v) : ℂ) +
        ((-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I) * (Pneg (Sum.inl u) (Sum.inr v) : ℂ)) =
        (1 / 2 : ℂ) * Complex.I := by
      rw [hpz]
      simp only [Ppos, Pneg, Matrix.of_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      linear_combination (1 / 6 : ℂ) * Complex.I * hs_sqC
    rw [hval]
    norm_num
  · have hpz : Pzero (Sum.inr u) (Sum.inl v) = 0 := by simp [Pzero, Ppos, Pneg]
    have hval : ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) * (Ppos (Sum.inr u) (Sum.inl v) : ℂ) +
        ((Pzero (Sum.inr u) (Sum.inl v) : ℂ) +
        ((-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I) * (Pneg (Sum.inr u) (Sum.inl v) : ℂ)) =
        (1 / 2 : ℂ) * Complex.I := by
      rw [hpz]
      simp only [Ppos, Pneg, Matrix.of_apply, Complex.ofReal_zero, zero_add, Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.ofReal_neg]
      linear_combination (1 / 6 : ℂ) * Complex.I * hs_sqC
    rw [hval]
    norm_num
  · by_cases huv : u = v
    · subst huv
      have hpz : Pzero (Sum.inr u) (Sum.inr u) = 2 / 3 := by
        simp [Pzero, Ppos, Pneg]
        norm_num
      have hval :
          ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) * (Ppos (Sum.inr u) (Sum.inr u) : ℂ) +
            ((Pzero (Sum.inr u) (Sum.inr u) : ℂ) +
            ((-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I) * (Pneg (Sum.inr u) (Sum.inr u) : ℂ)) =
            (1 / 2 : ℂ) := by
        rw [hpz]
        simp [Ppos, Pneg]
        ring
      rw [hval]
      norm_num
    · have hpz : Pzero (Sum.inr u) (Sum.inr v) = -1 / 3 := by
        simp [Pzero, Ppos, Pneg, huv]
        norm_num
      have hval :
          ((-1 / 2 : ℂ) + (s / 2 : ℂ) * Complex.I) * (Ppos (Sum.inr u) (Sum.inr v) : ℂ) +
            ((Pzero (Sum.inr u) (Sum.inr v) : ℂ) +
            ((-1 / 2 : ℂ) - (s / 2 : ℂ) * Complex.I) * (Pneg (Sum.inr u) (Sum.inr v) : ℂ)) =
            (-1 / 2 : ℂ) := by
        rw [hpz]
        simp [Ppos, Pneg]
        ring
      rw [hval]
      norm_num

/-- Positive witness: `K_{1,3}` admits uniform average mixing under
`Measure.dirac (2 * π / (3 * √3))`. -/
theorem hasUniformAvgMixingWith_completeBipartiteGraph_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).HasUniformAvgMixingWith
      (Measure.dirac (2 * Real.pi / (3 * Real.sqrt 3))) :=
  hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt
    hasUniformMixingAt_completeBipartiteGraph_one_three

/-- Positive witness: `K_{2,2}` admits uniform average mixing under `Measure.dirac (π / 4)`. -/
theorem hasUniformAvgMixingWith_completeBipartiteGraph_two_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).HasUniformAvgMixingWith
      (Measure.dirac (Real.pi / 4)) := by
  rw [← completeBipartiteTwoTwoIsoCycleFour.hasUniformAvgMixingWith_iff]
  exact hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt
    SimpleGraph.hasUniformMixingAt_cycleGraph_four

/-- Positive witness: `C₄` (`cycleGraph 4`) admits uniform average mixing under
`Measure.dirac (π / 4)`. -/
theorem hasUniformAvgMixingWith_cycleGraph_four :
    (cycleGraph 4).HasUniformAvgMixingWith (Measure.dirac (Real.pi / 4)) :=
  hasUniformAvgMixingWith_dirac_of_hasUniformMixingAt SimpleGraph.hasUniformMixingAt_cycleGraph_four

end CompleteBipartiteGraphs

/-! ### 5. Two-Point Discrete Uniform Average Mixing on `P₃` -/

section PathGraphThree

private noncomputable def p3ProjPos : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (![1, Real.sqrt 2, 1] i * ![1, Real.sqrt 2, 1] j) / 4

private noncomputable def p3ProjZero : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (![1, 0, -1] i * ![1, 0, -1] j) / 2

private noncomputable def p3ProjNeg : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (![1, -Real.sqrt 2, 1] i * ![1, -Real.sqrt 2, 1] j) / 4

private noncomputable def p3ProjFamily (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if θ = Real.sqrt 2 then p3ProjPos else if θ = 0 then p3ProjZero else p3ProjNeg

private lemma p3_spectral_decomp_hyps :
    let S : Finset ℝ := {Real.sqrt 2, 0, -Real.sqrt 2}
    (∀ θ₁ ∈ S, ∀ θ₂ ∈ S, p3ProjFamily θ₁ * p3ProjFamily θ₂ =
      if θ₁ = θ₂ then p3ProjFamily θ₁ else 0) ∧
      (∑ θ ∈ S, p3ProjFamily θ = 1) ∧
      (∑ θ ∈ S, θ • p3ProjFamily θ = (pathGraph 3).adjMatrix ℝ) ∧
      (∀ θ ∈ S, p3ProjFamily θ ≠ 0) := by
  intro S
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := hs_pos.ne'
  have hs_mul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h0s : (0 : ℝ) ≠ Real.sqrt 2 := hs_pos.ne
  have hns0 : -Real.sqrt 2 ≠ 0 := by linarith
  have hsns : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  have houter : ∀ (u w : Fin 3 → ℝ) (c₁ c₂ : ℝ),
      Matrix.of (fun i j ↦ (u i * u j) / c₁) * Matrix.of (fun i j ↦ (w i * w j) / c₂) =
        ((u 0 * w 0 + u 1 * w 1 + u 2 * w 2) / (c₁ * c₂)) •
          Matrix.of (fun i j ↦ u i * w j) := by
    intro u w c₁ c₂
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hdot_pp : (![1, Real.sqrt 2, 1] 0 * ![1, Real.sqrt 2, 1] 0 +
      ![1, Real.sqrt 2, 1] 1 * ![1, Real.sqrt 2, 1] 1 +
      ![1, Real.sqrt 2, 1] 2 * ![1, Real.sqrt 2, 1] 2) = 4 := by
    simp [hs_mul]
    norm_num
  have hdot_pz : (![1, Real.sqrt 2, 1] 0 * ![(1 : ℝ), 0, -1] 0 +
      ![1, Real.sqrt 2, 1] 1 * ![1, 0, -1] 1 +
      ![1, Real.sqrt 2, 1] 2 * ![1, 0, -1] 2) = 0 := by
    simp
  have hdot_pn : (![1, Real.sqrt 2, 1] 0 * ![1, -Real.sqrt 2, 1] 0 +
      ![1, Real.sqrt 2, 1] 1 * ![1, -Real.sqrt 2, 1] 1 +
      ![1, Real.sqrt 2, 1] 2 * ![1, -Real.sqrt 2, 1] 2) = 0 := by
    simp [hs_mul]
    norm_num
  have hdot_zp : (![(1 : ℝ), 0, -1] 0 * ![1, Real.sqrt 2, 1] 0 +
      ![1, 0, -1] 1 * ![1, Real.sqrt 2, 1] 1 +
      ![1, 0, -1] 2 * ![1, Real.sqrt 2, 1] 2) = 0 := by
    simp
  have hdot_zz : (![(1 : ℝ), 0, -1] 0 * ![(1 : ℝ), 0, -1] 0 +
      ![1, 0, -1] 1 * ![1, 0, -1] 1 +
      ![1, 0, -1] 2 * ![1, 0, -1] 2) = 2 := by
    simp
    norm_num
  have hdot_zn : (![(1 : ℝ), 0, -1] 0 * ![1, -Real.sqrt 2, 1] 0 +
      ![1, 0, -1] 1 * ![1, -Real.sqrt 2, 1] 1 +
      ![1, 0, -1] 2 * ![1, -Real.sqrt 2, 1] 2) = 0 := by
    simp
  have hdot_np : (![1, -Real.sqrt 2, 1] 0 * ![1, Real.sqrt 2, 1] 0 +
      ![1, -Real.sqrt 2, 1] 1 * ![1, Real.sqrt 2, 1] 1 +
      ![1, -Real.sqrt 2, 1] 2 * ![1, Real.sqrt 2, 1] 2) = 0 := by
    simp [hs_mul]
    norm_num
  have hdot_nz : (![1, -Real.sqrt 2, 1] 0 * ![(1 : ℝ), 0, -1] 0 +
      ![1, -Real.sqrt 2, 1] 1 * ![1, 0, -1] 1 +
      ![1, -Real.sqrt 2, 1] 2 * ![1, 0, -1] 2) = 0 := by
    simp
  have hdot_nn : (![1, -Real.sqrt 2, 1] 0 * ![1, -Real.sqrt 2, 1] 0 +
      ![1, -Real.sqrt 2, 1] 1 * ![1, -Real.sqrt 2, 1] 1 +
      ![1, -Real.sqrt 2, 1] 2 * ![1, -Real.sqrt 2, 1] 2) = 4 := by
    simp [hs_mul]
    norm_num
  have hPP : p3ProjPos * p3ProjPos = p3ProjPos := by
    dsimp [p3ProjPos]; rw [houter, hdot_pp]; ext i j; simp [Matrix.of_apply]; ring
  have hPZ : p3ProjPos * p3ProjZero = 0 := by
    dsimp [p3ProjPos, p3ProjZero]; rw [houter, hdot_pz]; simp
  have hPN : p3ProjPos * p3ProjNeg = 0 := by
    dsimp [p3ProjPos, p3ProjNeg]; rw [houter, hdot_pn]; simp
  have hZP : p3ProjZero * p3ProjPos = 0 := by
    dsimp [p3ProjZero, p3ProjPos]; rw [houter, hdot_zp]; simp
  have hZZ : p3ProjZero * p3ProjZero = p3ProjZero := by
    dsimp [p3ProjZero]; rw [houter, hdot_zz]; ext i j; simp [Matrix.of_apply]; ring
  have hZN : p3ProjZero * p3ProjNeg = 0 := by
    dsimp [p3ProjZero, p3ProjNeg]; rw [houter, hdot_zn]; simp
  have hNP : p3ProjNeg * p3ProjPos = 0 := by
    dsimp [p3ProjNeg, p3ProjPos]; rw [houter, hdot_np]; simp
  have hNZ : p3ProjNeg * p3ProjZero = 0 := by
    dsimp [p3ProjNeg, p3ProjZero]; rw [houter, hdot_nz]; simp
  have hNN : p3ProjNeg * p3ProjNeg = p3ProjNeg := by
    dsimp [p3ProjNeg]; rw [houter, hdot_nn]; ext i j; simp [Matrix.of_apply]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ₁ h₁ θ₂ h₂
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl <;>
      simp [p3ProjFamily, h0s, hs_ne, hns0, hns0.symm, hsns, hsns.symm,
        hPP, hPZ, hPN, hZP, hZZ, hZN, hNP, hNZ, hNN]
  · rw [Finset.sum_insert (by simp [h0s.symm, hsns]), Finset.sum_insert (by simp [hs_ne]),
      Finset.sum_singleton]
    simp only [p3ProjFamily, ↓reduceIte, h0s, hns0, hsns.symm]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [p3ProjPos, p3ProjZero, p3ProjNeg]
        ring
  · rw [Finset.sum_insert (by simp [h0s.symm, hsns]), Finset.sum_insert (by simp [hs_ne]),
      Finset.sum_singleton]
    simp only [p3ProjFamily, ↓reduceIte, h0s, hns0, hsns.symm, zero_smul, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [p3ProjPos, p3ProjNeg, neg_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val_zero', Matrix.cons_val_succ',
        SimpleGraph.adjMatrix_apply, SimpleGraph.pathGraph_adj]
    all_goals
      first
      | (rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide))]; ring)
      | (rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by decide) h)];
         ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num)
  · intro θ hθ h0
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hθ
    rcases hθ with rfl | rfl | rfl
    · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
      simp [p3ProjFamily, p3ProjPos] at this
    · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
      simp [p3ProjFamily, h0s, p3ProjZero] at this
    · have := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
      simp [p3ProjFamily, hsns.symm, hns0, p3ProjNeg] at this

/-- Exact orthogonal spectral projector of `pathGraph 3` for eigenvalue `√2`. -/
theorem spectralProj_pathGraph_three_sqrt_two :
    (pathGraph 3).spectralProj (Real.sqrt 2) =
      Matrix.of fun i j ↦ (![1, Real.sqrt 2, 1] i * ![1, Real.sqrt 2, 1] j) / 4 := by
  obtain ⟨hmul, hsum, hadj, _⟩ := p3_spectral_decomp_hyps
  rw [spectralProj_eq_of_spectral_decomp (pathGraph 3) {Real.sqrt 2, 0, -Real.sqrt 2}
    p3ProjFamily hmul hsum hadj (Real.sqrt 2)]
  simp [p3ProjFamily, p3ProjPos]

/-- Exact orthogonal spectral projector of `pathGraph 3` for eigenvalue `0`. -/
theorem spectralProj_pathGraph_three_zero :
    (pathGraph 3).spectralProj 0 =
      Matrix.of fun i j ↦ (![1, 0, -1] i * ![1, 0, -1] j) / 2 := by
  obtain ⟨hmul, hsum, hadj, _⟩ := p3_spectral_decomp_hyps
  have h0s : (0 : ℝ) ≠ Real.sqrt 2 := (Real.sqrt_pos.mpr (by norm_num)).ne
  rw [spectralProj_eq_of_spectral_decomp (pathGraph 3) {Real.sqrt 2, 0, -Real.sqrt 2}
    p3ProjFamily hmul hsum hadj 0]
  simp [p3ProjFamily, h0s, p3ProjZero]

/-- Exact orthogonal spectral projector of `pathGraph 3` for eigenvalue `-√2`. -/
theorem spectralProj_pathGraph_three_neg_sqrt_two :
    (pathGraph 3).spectralProj (-Real.sqrt 2) =
      Matrix.of fun i j ↦ (![1, -Real.sqrt 2, 1] i * ![1, -Real.sqrt 2, 1] j) / 4 := by
  obtain ⟨hmul, hsum, hadj, _⟩ := p3_spectral_decomp_hyps
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hns0 : -Real.sqrt 2 ≠ 0 := by linarith
  have hsns : Real.sqrt 2 ≠ -Real.sqrt 2 := by linarith
  rw [spectralProj_eq_of_spectral_decomp (pathGraph 3) {Real.sqrt 2, 0, -Real.sqrt 2}
    p3ProjFamily hmul hsum hadj (-Real.sqrt 2)]
  simp [p3ProjFamily, hsns.symm, hns0, p3ProjNeg]

/-- The distinct real eigenvalues of `pathGraph 3` are `{√2, 0, -√2}`. -/
theorem spectrumMultiset_toFinset_pathGraph_three :
    (pathGraph 3).spectrumMultiset.toFinset = {Real.sqrt 2, 0, -Real.sqrt 2} := by
  obtain ⟨hmul, hsum, hadj, hne⟩ := p3_spectral_decomp_hyps
  exact spectrumMultiset_toFinset_eq_of_spectral_decomp (pathGraph 3)
    {Real.sqrt 2, 0, -Real.sqrt 2} p3ProjFamily hmul hsum hadj hne

/-- Necessary and sufficient moment condition for `pathGraph 3` to admit uniform average mixing
with respect to a probability measure `μ`:
`E[cos(√2 R)] = 0` and `E[cos(2√2 R)] = -1 / 3`. -/
theorem pathGraph_three_hasUniformAvgMixingWith_iff (μ : Measure ℝ)
    [IsProbabilityMeasure μ] :
    (pathGraph 3).HasUniformAvgMixingWith μ ↔
      (∫ t, Real.cos (Real.sqrt 2 * t) ∂μ = 0 ∧
        ∫ t, Real.cos (2 * Real.sqrt 2 * t) ∂μ = -1 / 3) := by
  let s : ℝ := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hs_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let c₁ : ℝ := ∫ t, Real.cos (s * t) ∂μ
  let c₂ : ℝ := ∫ t, Real.cos (2 * s * t) ∂μ
  let P : Finset (ℝ × ℝ) :=
    (({s, 0, -s} : Finset ℝ) ×ˢ ({s, 0, -s} : Finset ℝ)).filter (fun p ↦ p.2 < p.1)
  have hP_eq : P = {(s, 0), (0, -s), (s, -s)} := by
    ext ⟨a, b⟩
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | rfl | rfl, rfl | rfl | rfl⟩, hab⟩ <;>
        first
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        | linarith
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
        first | tauto | linarith
  have hp1 : ((s, (0 : ℝ)) : ℝ × ℝ) ∉ ({(0, -s), (s, -s)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hp2 : (((0 : ℝ), -s) : ℝ × ℝ) ∉ ({(s, -s)} : Finset (ℝ × ℝ)) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq, not_and]
    intro h _; linarith
  have hs_notMem : s ∉ ({0, -s} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hs_ne, fun h ↦ by linarith⟩
  have havg : ∀ u v : Fin 3, (pathGraph 3).avgMixingMatrix μ u v =
      ((pathGraph 3).spectralProj s u v * (pathGraph 3).spectralProj s u v +
        (pathGraph 3).spectralProj 0 u v * (pathGraph 3).spectralProj 0 u v +
        (pathGraph 3).spectralProj (-s) u v * (pathGraph 3).spectralProj (-s) u v) +
      2 * ((pathGraph 3).spectralProj s u v * (pathGraph 3).spectralProj 0 u v * c₁ +
        (pathGraph 3).spectralProj 0 u v * (pathGraph 3).spectralProj (-s) u v * c₁ +
        (pathGraph 3).spectralProj s u v * (pathGraph 3).spectralProj (-s) u v * c₂) := by
    intro u v
    rw [propDefinAvgMixMat (pathGraph 3) μ u v, SimpleGraph.stdAvgMixingMatrix_apply,
      spectrumMultiset_toFinset_pathGraph_three]
    change (∑ θ ∈ ({s, 0, -s} : Finset ℝ),
        (pathGraph 3).spectralProj θ u v * (pathGraph 3).spectralProj θ u v) +
        2 * ∑ p ∈ P, ((pathGraph 3).spectralProj p.1 u v * (pathGraph 3).spectralProj p.2 u v) *
          ∫ t, Real.cos ((p.1 - p.2) * t) ∂μ = _
    rw [Finset.sum_insert hs_notMem,
      Finset.sum_insert (by simp [hs_ne]), Finset.sum_singleton,
      hP_eq, Finset.sum_insert hp1, Finset.sum_insert hp2, Finset.sum_singleton]
    have hd1 : s - (0 : ℝ) = s := sub_zero s
    have hd2 : (0 : ℝ) - (-s) = s := by ring
    have hd3 : s - (-s) = 2 * s := sub_neg_eq_add s s |>.trans (two_mul s).symm
    rw [hd1, hd2, hd3]
    change _ = _
    dsimp only [c₁, c₂]
    ring
  rw [SimpleGraph.hasUniformAvgMixingWith_def, Fintype.card_fin]
  norm_num only
  constructor
  · intro h
    have h00 := h 0 0
    have h01 := h 0 1
    rw [havg 0 0, spectralProj_pathGraph_three_sqrt_two, spectralProj_pathGraph_three_zero,
      spectralProj_pathGraph_three_neg_sqrt_two] at h00
    rw [havg 0 1, spectralProj_pathGraph_three_sqrt_two, spectralProj_pathGraph_three_zero,
      spectralProj_pathGraph_three_neg_sqrt_two] at h01
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h01
    have hc2 : c₂ = -1 / 3 := by
      have h01' : (1 - c₂) / 4 = 1 / 3 := by
        calc
          (1 - c₂) / 4 = 1 / 4 - 2 * (1 / 8 * (s ^ 2 / 2)) * c₂ := by
              rw [hs_sq]; ring
          _ = 1 / 3 := by linarith [h01]
      linarith
    have hc1 : c₁ = 0 := by
      have h00' : (3 + 4 * c₁ + c₂) / 8 = 1 / 3 := by linarith [h00]
      linarith
    dsimp only [c₁, c₂, s] at hc1 hc2
    rw [neg_div] at hc2
    exact ⟨hc1, hc2⟩
  · rintro ⟨hc1, hc2⟩ u v
    have hc1' : c₁ = 0 := hc1
    have hc2' : c₂ = -1 / 3 := by dsimp only [c₂, s]; rw [hc2, neg_div]
    rw [havg u v, hc1', hc2', spectralProj_pathGraph_three_sqrt_two,
      spectralProj_pathGraph_three_zero, spectralProj_pathGraph_three_neg_sqrt_two]
    fin_cases u <;> fin_cases v <;>
      · simp [Matrix.of_apply]
        nlinarith [hsqrt2_sq]

/-- Explicit two-point discrete probability distribution on `ℝ` realizing uniform average mixing
on `pathGraph 3`:
`f(t) = (1 / 2) (δ_θ(t) + δ_{π / √2 - θ}(t))` with `θ = arccos (-1 / 3) / (2 √2)`. -/
noncomputable def p3DiscreteMeasure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac
      (Real.pi / Real.sqrt 2 - Real.arccos (-1 / 3) / (2 * Real.sqrt 2))

/-- Definitional expansion of `p3DiscreteMeasure`. -/
theorem p3DiscreteMeasure_def :
    p3DiscreteMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac
          (Real.pi / Real.sqrt 2 - Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) := rfl

/-- `p3DiscreteMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureP3DiscreteMeasure : IsProbabilityMeasure p3DiscreteMeasure where
  measure_univ := by
    simpa [p3DiscreteMeasure_def] using ENNReal.inv_two_add_inv_two

private lemma integral_cos_p3DiscreteMeasure (c : ℝ) :
    ∫ t, Real.cos (c * t) ∂p3DiscreteMeasure =
      (1 / 2 : ℝ) *
        (Real.cos (c * (Real.arccos (-1 / 3) / (2 * Real.sqrt 2))) +
          Real.cos (c * (Real.pi / Real.sqrt 2 - Real.arccos (-1 / 3) / (2 * Real.sqrt 2)))) := by
  let a : ℝ := Real.arccos (-1 / 3) / (2 * Real.sqrt 2)
  let b : ℝ := Real.pi / Real.sqrt 2 - a
  have ha_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac a) := ⟨by simp⟩
  have hb_fin : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := ⟨by simp⟩
  have hint : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      Integrable (fun t : ℝ ↦ Real.cos (c * t)) ν := fun ν _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all ν fun t ↦ Real.abs_cos_le_one _)
  rw [p3DiscreteMeasure_def]
  change ∫ t, Real.cos (c * t) ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a +
    (1 / 2 : ℝ≥0∞) • Measure.dirac b) = _
  rw [integral_add_measure (hint _ ha_fin) (hint _ hb_fin), integral_smul_measure,
    integral_smul_measure,
    integral_dirac' _ a (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).stronglyMeasurable,
    integral_dirac' _ b (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (c * t)).stronglyMeasurable,
    smul_eq_mul, smul_eq_mul]
  have hhalf : ((1 / 2 : ℝ≥0∞)).toReal = 1 / 2 := by norm_num
  rw [hhalf]
  ring

/-- `pathGraph 3` admits uniform average mixing with respect to `p3DiscreteMeasure`. -/
theorem hasUniformAvgMixingWith_pathGraph_three_p3DiscreteMeasure :
    (pathGraph 3).HasUniformAvgMixingWith p3DiscreteMeasure := by
  rw [pathGraph_three_hasUniformAvgMixingWith_iff]
  have hs_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · rw [integral_cos_p3DiscreteMeasure]
    have hpi : Real.sqrt 2 *
        (Real.pi / Real.sqrt 2 - Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) =
        Real.pi - Real.sqrt 2 * (Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) := by
      field_simp [hs_ne]
    rw [hpi, Real.cos_pi_sub]
    ring
  · rw [integral_cos_p3DiscreteMeasure]
    have ha : 2 * Real.sqrt 2 * (Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) =
        Real.arccos (-1 / 3) := by
      field_simp [hs_ne]
    have hb : 2 * Real.sqrt 2 *
        (Real.pi / Real.sqrt 2 - Real.arccos (-1 / 3) / (2 * Real.sqrt 2)) =
        2 * Real.pi - Real.arccos (-1 / 3) := by
      field_simp [hs_ne]
    have hcos_two_pi : Real.cos (2 * Real.pi - Real.arccos (-1 / 3)) =
        Real.cos (Real.arccos (-1 / 3)) := by
      rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi, one_mul, zero_mul, add_zero]
    rw [ha, hb, hcos_two_pi, Real.cos_arccos (by norm_num) (by norm_num)]
    norm_num

/-- Positive witness: `P₃` (`pathGraph 3`) admits uniform average mixing under a probability
measure. -/
theorem exists_hasUniformAvgMixingWith_pathGraph_three :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ (pathGraph 3).HasUniformAvgMixingWith μ :=
  ⟨p3DiscreteMeasure, inferInstance, hasUniformAvgMixingWith_pathGraph_three_p3DiscreteMeasure⟩

private def completeBipartiteOneTwoIsoPathThree :
    completeBipartiteGraph (Fin 1) (Fin 2) ≃g pathGraph 3 where
  toFun
    | Sum.inl _ => 1
    | Sum.inr 0 => 0
    | Sum.inr 1 => 2
  invFun
    | 0 => Sum.inr 0
    | 1 => Sum.inl 0
    | 2 => Sum.inr 1
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by intro x; fin_cases x <;> rfl
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide

/-- Positive witness: `K_{1,2}` admits uniform average mixing under `p3DiscreteMeasure`. -/
theorem hasUniformAvgMixingWith_completeBipartiteGraph_one_two :
    (completeBipartiteGraph (Fin 1) (Fin 2)).HasUniformAvgMixingWith p3DiscreteMeasure := by
  rw [← completeBipartiteOneTwoIsoPathThree.hasUniformAvgMixingWith_iff]
  exact hasUniformAvgMixingWith_pathGraph_three_p3DiscreteMeasure

end PathGraphThree

end Papers.arxiv_2308_16378
