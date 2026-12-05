module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian Eamaz, Farhang Yeganegi, Mojtaba
   Soltanalian, "Matrix Completion from One-Bit Dither Samples", arXiv:2310.03224 (v1),
   https://arxiv.org/abs/2310.03224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import Papers.arxiv_2310_03224.UniformConcentration
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Covering Numbers, Unconditional Lemma 2, and Sample-Complexity Rates

Formalization of Appendix A covering entropy, unconditional
uniform concentration (Lemma 2), and Section IV.A sample-complexity and precision
rates of Arian Eamaz, Farhang Yeganegi, and Mojtaba
Soltanalian, *"Matrix Completion from One-Bit Dither Samples"* (`arXiv:2310.03224v1`), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Covering nets and Kolmogorov entropy**: `exists_finset_isCover_lowRankMaxBall`,
  `kolmogorovEntropy_lowRankMaxBall_le`.
- **Unconditional Lemma 2**: `lemma2_uniform_concentration_fixedMask`,
  `lemma2_uniform_concentration_fixedMask_univ`, `lemma2_uniform_concentration_jointSample`.
- **Sample-complexity bounds and Corollary 1**:
  `sampleComplexity_log_le_of_poly`, `corollary1_eps_rate_iff` (algebraic equivalence of the
  paper's `5/2` formula), `corollary1_poly_rate_iff`, `corollary1_poly_rate_lemma2`,
  `sampleComplexity_log_le_sqrt_log`, `corollary1_sqrt_log_rate_lemma2`.
- **Erratum 5 refutation witnesses**: `exists_paper_coveringRadius_trivial_cover`,
  `exists_paper_corollary1_threshold_lt_lemma2_hsample`,
  `forall_samplereq_exists_prob_bound_gt_one`.

## Source correspondence

- `OB-MC-ver02.tex`:
  - Section IV.A (`\label{samplereq}` at lines 795–796; Corollary 1 `\label{col_1}` at lines
    800–808).
  - Appendix A (`\label{Stephania_1}`, covering
    and rate claims at lines 1281–1308 and 1352–1356).

## Formalization Notes

- **Erratum 5 (`OB-MC-ver02.tex:795-808, 1281-1308, 1352-1354`)**:
  1. Equations `\eqref{cov}` and `\eqref{cov23}` (`L1281-1298`) omit a `√r` factor in the
     Frobenius covering bound for `K_r` (`1 + 2 α √(n₁ n₂) / ρ`); positive compact SVD factors
     `X = U Wᵀ` with `‖U‖_F ≤ √r` and `‖W‖_F ≤ α √(n₁ n₂)` give the valid volumetric bound
     `(1 + 8 α √(n₁ n₂) √r / ρ)^((n₁ + n₂) r)` (`exists_finset_isCover_lowRankMaxBall`).
  2. Line `1352` sets the covering radius to the Theorem 1 recovery error `ρ = 4 √(ε α n₁ n₂)`,
     which exceeds `ε` and makes `{0}` a trivial `ρ`-cover of `lowRankMaxBall 1 1` without
     resolving `ε`-deviations (`exists_paper_coveringRadius_trivial_cover`).
  3. Substituting `ρ = 4 √(ε α n₁ n₂)` into the `√r`-missing `L1306` bound produces the invalid
     Corollary 1 (`\label{col_1}`, `L800-808`) threshold `2 α^{5/2} (n₁ + n₂) r / ε^{5/2}` and
     `O((m m')^{-2/5})` rate, falling strictly below the genuine Lemma 2 logarithmic sample
     requirement (`exists_paper_corollary1_threshold_lt_lemma2_hsample`).
  4. The `ε`-independent condition `m m' ≳ √r max(n₁, n₂)` (`\label{samplereq}`, `L795-796,
     1354`) admits positive `(m, m', ε)` triples with `2 exp(-ε² m m' / (4 α²)) > 1`
     (`forall_samplereq_exists_prob_bound_gt_one`).
  5. Repaired Corollary 1 rates wire `corollary1_poly_rate_iff` (`O((m m')^{-1/3})`) and
     `sampleComplexity_log_le_sqrt_log` (`Õ((m m')^{-1/2})`) directly into Lemma 2
     (`corollary1_poly_rate_lemma2`, `corollary1_sqrt_log_rate_lemma2`).
-/

public section

namespace Papers.arxiv_2310_03224

open MeasureTheory ProbabilityTheory
open scoped Matrix ENNReal NNReal

/-! ### Private Helpers -/

section Helpers

private lemma measureReal_biUnion_finset_le {Ω₀ α : Type*} [MeasurableSpace Ω₀]
    (μ : Measure Ω₀) [IsFiniteMeasure μ] (s : Finset α) (f : α → Set Ω₀) :
    μ.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.real (f a) := by
  have hle : μ (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ (f a) := measure_biUnion_finset_le s f
  have hfin : ∀ a ∈ s, μ (f a) ≠ ⊤ := fun a _ ↦ measure_ne_top μ _
  have htoReal := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hle
  simpa [Measure.real, ENNReal.toReal_sum hfin] using htoReal

private lemma sum_fin_castLE {a b : ℕ} (hab : a ≤ b) (f : Fin b → ℝ)
    (hf : ∀ k : Fin b, a ≤ k.1 → f k = 0) :
    ∑ k : Fin b, f k = ∑ l : Fin a, f (Fin.castLE hab l) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hab)))]
  · exact Finset.sum_image fun _ _ _ _ h ↦ Fin.castLE_injective hab h
  · exact fun k _ hk ↦ hf k (by by_contra hlt; exact hk (Finset.mem_image.mpr
      ⟨⟨k.1, Nat.lt_of_not_le hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩))

end Helpers

/-! ### 1. Covering Numbers and Unconditional Lemma 2 -/

section CoveringAndLemma2

open scoped Matrix.Norms.Frobenius

private lemma finrank_matrix_real (I : Type*) [Fintype I] (r : ℕ) :
    Module.finrank ℝ (Matrix I (Fin r) ℝ) = Fintype.card I * r := by
  let e : Matrix I (Fin r) ℝ ≃ₗ[ℝ] (I × Fin r → ℝ) :=
    { toFun := fun M p ↦ M p.1 p.2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun f ↦ Matrix.of fun i k ↦ f (i, k)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin]

private lemma sq_frobeniusNorm_of_compactSVD {I J : Type*} [Fintype I] [Fintype J] {s : ℕ}
    {U : Matrix I (Fin s) ℝ} {V : Matrix J (Fin s) ℝ} {σ : Fin s → ℝ}
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ‖U * Matrix.diagonal σ * Vᵀ‖ ^ 2 = ∑ l : Fin s, (σ l) ^ 2 := by
  rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_eq_trace_transpose_mul]
  calc ((U * Matrix.diagonal σ * Vᵀ)ᵀ * (U * Matrix.diagonal σ * Vᵀ)).trace
      = (V * Matrix.diagonal σ * (Uᵀ * U) * Matrix.diagonal σ * Vᵀ).trace := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (V * (Matrix.diagonal σ * Matrix.diagonal σ) * Vᵀ).trace := by
        rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (Vᵀ * V * (Matrix.diagonal σ * Matrix.diagonal σ)).trace := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = ∑ l : Fin s, (σ l) ^ 2 := by
        rw [hV, Matrix.one_mul, Matrix.diagonal_mul_diagonal]; simp [Matrix.trace, sq]

private lemma exists_svd_factors_lowRankMaxBall {I J : Type*} [Fintype I] [Fintype J]
    {r : ℕ} {α : ℝ} (hα : 0 ≤ α) {X : Matrix I J ℝ} (hX : X ∈ lowRankMaxBall r α) :
    ∃ (U : Matrix I (Fin r) ℝ) (W : Matrix J (Fin r) ℝ),
      X = U * Wᵀ ∧ ‖U‖ ≤ Real.sqrt (r : ℝ) ∧
        ‖W‖ ≤ α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) := by
  obtain ⟨U₀, V₀, σ₀, hU₀, hV₀, _, hSVD⟩ := Matrix.exists_compactSVD_pos X
  have hr_le : X.rank ≤ r := ((mem_lowRankMaxBall_iff r α X).mp hX).1
  let U : Matrix I (Fin r) ℝ := Matrix.of fun i k ↦
    if hk : k.1 < X.rank then U₀ i ⟨k.1, hk⟩ else 0
  let W : Matrix J (Fin r) ℝ := Matrix.of fun j k ↦
    if hk : k.1 < X.rank then V₀ j ⟨k.1, hk⟩ * σ₀ ⟨k.1, hk⟩ else 0
  have hmul : X = U * Wᵀ := by
    ext i j
    have hLHS : (U₀ * Matrix.diagonal σ₀ * V₀ᵀ) i j =
        ∑ l : Fin X.rank, U₀ i l * σ₀ l * V₀ j l := by
      rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [hSVD, hLHS, Matrix.mul_apply]
    rw [sum_fin_castLE hr_le (fun k ↦ U i k * Wᵀ k j) fun k hk ↦ by simp [U, Nat.not_lt.mpr hk]]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlt : (Fin.castLE hr_le l).1 < X.rank := l.isLt
    have hl : (⟨(Fin.castLE hr_le l).1, hlt⟩ : Fin X.rank) = l := Fin.ext rfl
    simp only [Matrix.transpose_apply, U, W, Matrix.of_apply, hlt, ↓reduceDIte, hl]; ring
  have hU_sq : ‖U‖ ^ 2 ≤ (r : ℝ) := by
    rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply, Finset.sum_comm,
      sum_fin_castLE hr_le _ fun k hk ↦ by simp [U, Nat.not_lt.mpr hk]]
    have hcol : ∀ l : Fin X.rank,
        (∑ i : I, U i (Fin.castLE hr_le l) * U i (Fin.castLE hr_le l)) = 1 := fun l ↦ by
      have hlt : (Fin.castLE hr_le l).1 < X.rank := l.isLt
      have hl : (⟨(Fin.castLE hr_le l).1, hlt⟩ : Fin X.rank) = l := Fin.ext rfl
      have h11 := congrFun (congrFun hU₀ l) l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
      simpa [U, hlt, hl] using h11
    simp only [hcol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hr_le
  have hW_sq : ‖W‖ ^ 2 ≤ (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * α ^ 2 := by
    have hW_eq : ‖W‖ ^ 2 = ∑ l : Fin X.rank, (σ₀ l) ^ 2 := by
      rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply, Finset.sum_comm,
        sum_fin_castLE hr_le _ fun k hk ↦ by simp [W, Nat.not_lt.mpr hk]]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlt : (Fin.castLE hr_le l).1 < X.rank := l.isLt
      have hl : (⟨(Fin.castLE hr_le l).1, hlt⟩ : Fin X.rank) = l := Fin.ext rfl
      have h11 := congrFun (congrFun hV₀ l) l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h11
      simp only [W, Matrix.of_apply, hlt, ↓reduceDIte, hl]
      calc ∑ j : J, (V₀ j l * σ₀ l) * (V₀ j l * σ₀ l)
          = (σ₀ l) ^ 2 * ∑ j : J, V₀ j l * V₀ j l := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (σ₀ l) ^ 2 := by rw [h11, mul_one]
    rw [hW_eq, ← sq_frobeniusNorm_of_compactSVD hU₀ hV₀, ← hSVD]
    exact sq_frobeniusNorm_le_of_mem_lowRankMaxBall hX
  refine ⟨U, W, hmul, Real.le_sqrt_of_sq_le hU_sq, ?_⟩
  have hW_le : ‖W‖ ≤ Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * α ^ 2) :=
    Real.le_sqrt_of_sq_le hW_sq
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hα, mul_comm _ α] at hW_le

/-- Genuine internal `ρ`-net for `lowRankMaxBall r α` in the Frobenius metric:
constructed from positive compact SVDs (`Matrix.exists_compactSVD_pos`) and volumetric closed-ball
covers (`TauCeti.exists_finset_isCover_of_subset_closedBall`). -/
theorem exists_finset_isCover_lowRankMaxBall {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    ∃ N : Finset (Matrix I J ℝ),
      (N : Set (Matrix I J ℝ)) ⊆ lowRankMaxBall r α ∧
      Metric.IsCover ρ.toNNReal (lowRankMaxBall (I := I) (J := J) r α) N ∧
      (N.card : ℝ) ≤
        (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ρ) ^ ((Fintype.card I + Fintype.card J) * r) := by
  by_cases hdeg : Fintype.card I = 0 ∨ Fintype.card J = 0 ∨ r = 0
  · refine ⟨{0}, ?_, ?_, ?_⟩
    · intro X hX; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hX
      rw [hX]; exact zero_mem_lowRankMaxBall r hα.le
    · rw [Metric.isCover_iff_subset_iUnion_closedBall]
      intro X hX
      have hX0 : X = 0 := by
        rcases hdeg with hI | hJ | hr
        · have : IsEmpty I := Fintype.card_eq_zero_iff.mp hI; ext i; exact isEmptyElim i
        · have : IsEmpty J := Fintype.card_eq_zero_iff.mp hJ; ext _ j; exact isEmptyElim j
        · subst hr; have hr0 : X.rank = 0 := Nat.le_zero.mp ((mem_lowRankMaxBall_iff 0 α X).mp hX).1
          obtain ⟨U₀, V₀, σ₀, _, _, _, hSVD⟩ := Matrix.exists_compactSVD_pos X
          rw [hSVD]; ext i j; simp [hr0, Matrix.mul_apply]
      rw [hX0]
      simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_singleton, Metric.mem_closedBall,
        exists_prop]
      exact ⟨0, rfl, by simp⟩
    · simp only [Finset.card_singleton, Nat.cast_one]
      refine one_le_pow₀ ?_
      have hnn : 0 ≤ 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ρ := by positivity
      linarith
  have hI_pos : 0 < Fintype.card I := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inl h)
  have hJ_pos : 0 < Fintype.card J := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inr (Or.inl h))
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h ↦ hdeg (Or.inr (Or.inr h))
  let RU : ℝ := Real.sqrt (r : ℝ)
  let RW : ℝ := α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))
  have hRU_pos : 0 < RU := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hr_pos)
  have hRW_pos : 0 < RW := by positivity
  let δ₁ : ℝ≥0 := (ρ / (4 * RW)).toNNReal
  let δ₂ : ℝ≥0 := (ρ / (4 * RU)).toNNReal
  have hδ₁_ne : δ₁ ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hδ₂_ne : δ₂ ≠ 0 := ne_of_gt (Real.toNNReal_pos.mpr (by positivity))
  have hδ₁_coe : (δ₁ : ℝ) = ρ / (4 * RW) := Real.coe_toNNReal _ (by positivity)
  have hδ₂_coe : (δ₂ : ℝ) = ρ / (4 * RU) := Real.coe_toNNReal _ (by positivity)
  obtain ⟨NU, hNU_sub, hNU_cov, hNU_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := Matrix I (Fin r) ℝ) (x := 0) (r := RU.toNNReal) (ε := δ₁) hδ₁_ne (Set.Subset.refl _)
  obtain ⟨NW, hNW_sub, hNW_cov, hNW_card⟩ :=
    TauCeti.exists_finset_isCover_of_subset_closedBall
      (E := Matrix J (Fin r) ℝ) (x := 0) (r := RW.toNNReal) (ε := δ₂) hδ₂_ne (Set.Subset.refl _)
  classical
  let Next : Finset (Matrix I J ℝ) := (NU ×ˢ NW).image fun p ↦ p.1 * p.2ᵀ
  let P : Matrix I J ℝ → Prop :=
    fun Z ↦ ∃ X ∈ lowRankMaxBall (I := I) (J := J) r α, dist Z X ≤ ρ / 2
  let f : Matrix I J ℝ → Matrix I J ℝ := fun Z ↦ if h : P Z then Classical.choose h else 0
  let N : Finset (Matrix I J ℝ) := (Next.filter P).image f
  refine ⟨N, ?_, ?_, ?_⟩
  · intro Y hY
    rcases Finset.mem_image.mp hY with ⟨Z, hZ, rfl⟩
    have hPZ : P Z := (Finset.mem_filter.mp hZ).2
    simp only [f, hPZ, ↓reduceDIte]
    exact (Classical.choose_spec hPZ).1
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro X hX
    obtain ⟨U, W, hX_eq, hU_le, hW_le⟩ := exists_svd_factors_lowRankMaxBall hα.le hX
    have hU_mem : U ∈ Metric.closedBall (0 : Matrix I (Fin r) ℝ) RU.toNNReal := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal _ hRU_pos.le]
      exact hU_le
    have hW_mem : W ∈ Metric.closedBall (0 : Matrix J (Fin r) ℝ) RW.toNNReal := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal _ hRW_pos.le]
      exact hW_le
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hNU_cov hNW_cov
    obtain ⟨U', hU'N, hUU'⟩ := by simpa using hNU_cov hU_mem
    obtain ⟨W', hW'N, hWW'⟩ := by simpa using hNW_cov hW_mem
    have hU'_norm : ‖U'‖ ≤ RU := by
      have h := hNU_sub hU'N
      rwa [Metric.mem_closedBall, dist_zero_right, Real.coe_toNNReal _ hRU_pos.le] at h
    let Z : Matrix I J ℝ := U' * W'ᵀ
    have hZ_mem : Z ∈ Next :=
      Finset.mem_image.mpr ⟨(U', W'), Finset.mem_product.mpr ⟨hU'N, hW'N⟩, rfl⟩
    have hdist_XZ : dist X Z ≤ ρ / 2 := by
      rw [dist_eq_norm, hX_eq]
      have hdecomp : U * Wᵀ - U' * W'ᵀ = (U - U') * Wᵀ + U' * (W - W')ᵀ := by
        rw [Matrix.sub_mul, Matrix.transpose_sub, Matrix.mul_sub]; abel
      have h1 : ‖(U - U') * Wᵀ‖ ≤ ‖U - U'‖ * ‖W‖ := by
        refine (Matrix.frobenius_norm_mul (U - U') Wᵀ).trans_eq ?_
        rw [Matrix.frobenius_norm_transpose]
      have h2 : ‖U' * (W - W')ᵀ‖ ≤ ‖U'‖ * ‖W - W'‖ := by
        refine (Matrix.frobenius_norm_mul U' (W - W')ᵀ).trans_eq ?_
        rw [Matrix.frobenius_norm_transpose]
      have hUU'_le : ‖U - U'‖ ≤ ρ / (4 * RW) := by
        have h : dist U U' ≤ (δ₁ : ℝ) := by simpa [Metric.mem_closedBall] using hUU'
        rwa [dist_eq_norm, hδ₁_coe] at h
      have hWW'_le : ‖W - W'‖ ≤ ρ / (4 * RU) := by
        have h : dist W W' ≤ (δ₂ : ℝ) := by simpa [Metric.mem_closedBall] using hWW'
        rwa [dist_eq_norm, hδ₂_coe] at h
      have ht1 : ‖U - U'‖ * ‖W‖ ≤ ρ / 4 := by
        have hmul := mul_le_mul hUU'_le hW_le (norm_nonneg _) (by positivity)
        refine hmul.trans_eq ?_
        dsimp only [RW]
        field_simp [hRW_pos.ne']
      have ht2 : ‖U'‖ * ‖W - W'‖ ≤ ρ / 4 := by
        have hmul := mul_le_mul hU'_norm hWW'_le (norm_nonneg _) hRU_pos.le
        refine hmul.trans_eq ?_
        dsimp only [RU]
        field_simp [hRU_pos.ne']
      rw [hdecomp]
      exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans (by linarith))
    have hPZ : P Z := ⟨X, hX, by rwa [dist_comm]⟩
    have hY_mem : f Z ∈ N := Finset.mem_image.mpr ⟨Z, Finset.mem_filter.mpr ⟨hZ_mem, hPZ⟩, rfl⟩
    have hdist_ZY : dist Z (f Z) ≤ ρ / 2 := by
      simp only [f, hPZ, ↓reduceDIte]
      exact (Classical.choose_spec hPZ).2
    simp only [Set.mem_iUnion, Finset.mem_coe, Metric.mem_closedBall,
      Real.coe_toNNReal _ hρ.le, exists_prop]
    exact ⟨f Z, hY_mem, (dist_triangle X Z (f Z)).trans (by linarith)⟩
  · have hN1 : N.card ≤ (Next.filter P).card := Finset.card_image_le
    have hN2 : (Next.filter P).card ≤ Next.card := Finset.card_filter_le _ _
    have hN3 : Next.card ≤ (NU ×ˢ NW).card := Finset.card_image_le
    have hN_card : (N.card : ℝ) ≤ (NU.card : ℝ) * (NW.card : ℝ) := by
      have hnat : N.card ≤ NU.card * NW.card :=
        hN1.trans (hN2.trans (hN3.trans_eq (Finset.card_product _ _)))
      exact_mod_cast hnat
    have hNU_eq :
        (1 + 2 * (RU.toNNReal : ℝ) / (δ₁ : ℝ)) ^ Module.finrank ℝ (Matrix I (Fin r) ℝ) =
          (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
            Real.sqrt (r : ℝ) / ρ) ^ (Fintype.card I * r) := by
      rw [Real.coe_toNNReal _ hRU_pos.le, hδ₁_coe, finrank_matrix_real]
      congr 1; dsimp [RU, RW]; field_simp [hρ.ne']; ring
    have hNW_eq :
        (1 + 2 * (RW.toNNReal : ℝ) / (δ₂ : ℝ)) ^ Module.finrank ℝ (Matrix J (Fin r) ℝ) =
          (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
            Real.sqrt (r : ℝ) / ρ) ^ (Fintype.card J * r) := by
      rw [Real.coe_toNNReal _ hRW_pos.le, hδ₂_coe, finrank_matrix_real]
      congr 1; dsimp [RU, RW]; field_simp [hρ.ne']; ring
    rw [hNU_eq] at hNU_card; rw [hNW_eq] at hNW_card
    calc (N.card : ℝ) ≤ (NU.card : ℝ) * (NW.card : ℝ) := hN_card
      _ ≤ _ := mul_le_mul hNU_card hNW_card (Nat.cast_nonneg _) (by positivity)
      _ = _ := by rw [← pow_add, ← add_mul]

/-- Kolmogorov `ρ`-entropy upper bound for `lowRankMaxBall r α`. -/
theorem kolmogorovEntropy_lowRankMaxBall_le {I J : Type*} [Fintype I] [Fintype J]
    (r : ℕ) {α ρ : ℝ} (hα : 0 < α) (hρ : 0 < ρ) :
    Metric.coveringNumber ρ.toNNReal (lowRankMaxBall (I := I) (J := J) r α) ≠ ⊤ ∧
      Real.log ((Metric.coveringNumber ρ.toNNReal
          (lowRankMaxBall (I := I) (J := J) r α)).toNat : ℝ) ≤
        8 * α * ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ) *
          Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * Real.sqrt (r : ℝ) / ρ := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover_lowRankMaxBall (I := I) (J := J)
    r hα hρ
  have hN_ne : N.Nonempty := by
    rw [← Finset.coe_nonempty]; exact hN_cov.nonempty ⟨0, zero_mem_lowRankMaxBall r hα.le⟩
  have hcov_le : Metric.coveringNumber ρ.toNNReal (lowRankMaxBall (I := I) (J := J) r α) ≤
      (N.card : ℕ∞) := by
    rw [Metric.coveringNumber]
    exact iInf_le_of_le (N : Set (Matrix I J ℝ)) <| iInf_le_of_le hN_sub <|
      iInf_le_of_le hN_cov (by simp)
  have hcov_ne_top : Metric.coveringNumber ρ.toNNReal (lowRankMaxBall (I := I) (J := J) r α) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top N.card) hcov_le
  have hcov_pos : 0 < (Metric.coveringNumber ρ.toNNReal
      (lowRankMaxBall (I := I) (J := J) r α)).toNat :=
    ENat.toNat_pos
      (Metric.coveringNumber_pos_iff.mpr ⟨0, zero_mem_lowRankMaxBall r hα.le⟩).ne' hcov_ne_top
  have htoNat_le : ((Metric.coveringNumber ρ.toNNReal
      (lowRankMaxBall (I := I) (J := J) r α)).toNat : ℝ) ≤ (N.card : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le
  have hbase_pos : 0 < 1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
      Real.sqrt (r : ℝ) / ρ := by
    have : 0 ≤ 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
        Real.sqrt (r : ℝ) / ρ := by positivity
    linarith
  have hlog1 := Real.log_le_log (Nat.cast_pos.mpr hcov_pos) htoNat_le
  have hlog2 : Real.log (N.card : ℝ) ≤
      ((Fintype.card I + Fintype.card J) * r : ℝ) *
        Real.log (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ρ) := by
    calc Real.log (N.card : ℝ)
        ≤ Real.log ((1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
            Real.sqrt (r : ℝ) / ρ) ^ ((Fintype.card I + Fintype.card J) * r)) :=
          Real.log_le_log (Nat.cast_pos.mpr hN_ne.card_pos) hN_card
      _ = _ := by rw [Real.log_pow]; push_cast; rfl
  have hlog3 : Real.log (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
      Real.sqrt (r : ℝ) / ρ) ≤
      8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * Real.sqrt (r : ℝ) / ρ :=
    (Real.log_le_sub_one_of_pos hbase_pos).trans (by linarith)
  refine ⟨hcov_ne_top, (hlog1.trans hlog2).trans ?_⟩
  calc ((Fintype.card I + Fintype.card J) * r : ℝ) *
        Real.log (1 + 8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ρ)
      ≤ ((Fintype.card I + Fintype.card J) * r : ℝ) *
          (8 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
            Real.sqrt (r : ℝ) / ρ) :=
        mul_le_mul_of_nonneg_left hlog3 (by positivity)
    _ = _ := by ring

private lemma abs_sq_maskProj_sub_div_le {I J : Type*} [Fintype I] [Fintype J]
    (Ω : Finset (I × J)) (hΩ : Ω.Nonempty) {α : ℝ} (hα : 0 < α)
    {X Y : Matrix I J ℝ} (hX : ∀ ω ∈ Ω, |X ω.1 ω.2| ≤ α) (hY : ∀ ω ∈ Ω, |Y ω.1 ω.2| ≤ α) :
    |‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ)) -
      ‖maskProj (Ω : Set (I × J)) Y‖ ^ 2 / (2 * α * (Ω.card : ℝ))| ≤ ‖X - Y‖ := by
  have hdenom : 0 < 2 * α * (Ω.card : ℝ) := mul_pos (by positivity) (Nat.cast_pos.mpr hΩ.card_pos)
  rw [← sub_div, abs_div, abs_of_pos hdenom, div_le_iff₀ hdenom,
    sq_frobeniusNorm_maskProj_eq_sum, sq_frobeniusNorm_maskProj_eq_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ ω ∈ Ω, |(X ω.1 ω.2) ^ 2 - (Y ω.1 ω.2) ^ 2| ≤ 2 * α * ‖X - Y‖ := fun ω hω ↦ by
    have hsq : (X ω.1 ω.2) ^ 2 - (Y ω.1 ω.2) ^ 2 =
        (X ω.1 ω.2 - Y ω.1 ω.2) * (X ω.1 ω.2 + Y ω.1 ω.2) := by ring
    have hdiff : |X ω.1 ω.2 - Y ω.1 ω.2| ≤ ‖X - Y‖ := by
      simpa only [Real.norm_eq_abs, Matrix.sub_apply] using
        Matrix.norm_apply_le_frobenius_norm (X - Y) ω.1 ω.2
    rw [hsq, abs_mul]
    calc |X ω.1 ω.2 - Y ω.1 ω.2| * |X ω.1 ω.2 + Y ω.1 ω.2|
        ≤ ‖X - Y‖ * (2 * α) :=
          mul_le_mul hdiff ((abs_add_le _ _).trans (by linarith [hX ω hω, hY ω hω]))
            (abs_nonneg _) (norm_nonneg _)
      _ = 2 * α * ‖X - Y‖ := mul_comm _ _
  calc ∑ ω ∈ Ω, |(X ω.1 ω.2) ^ 2 - (Y ω.1 ω.2) ^ 2|
      ≤ ∑ _ω ∈ Ω, 2 * α * ‖X - Y‖ := Finset.sum_le_sum hterm
    _ = ‖X - Y‖ * (2 * α * (Ω.card : ℝ)) := by simp [Finset.sum_const]; ring

private lemma union_bound_covering_exp_le {n₁ n₂ r : ℕ} {α ε N₀ Ncard : ℝ}
    (hα : 0 < α) (hε : 0 < ε)
    (hcard : Ncard ≤
      (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ^ ((n₁ + n₂) * r))
    (hsample :
      32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ≤
        ε ^ 2 * N₀) :
    Ncard * (2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2))) ≤
      2 * Real.exp (-ε ^ 2 * N₀ / (4 * α ^ 2)) := by
  have hbase_pos : 0 < 1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε := by
    have : 0 ≤ 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε := by positivity
    linarith
  have hexp_card : Ncard ≤ Real.exp ((((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
      Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε)) := by
    refine hcard.trans_eq ?_
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos]; congr 1; push_cast; ring
  have h32 : (0 : ℝ) < 32 * α ^ 2 := by positivity
  rw [mul_assoc (32 * α ^ 2)] at hsample
  have hlog_le : (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
      Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ≤
      ε ^ 2 * N₀ / (32 * α ^ 2) :=
    (le_div_iff₀' h32).mpr hsample
  calc Ncard * (2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2)))
      ≤ Real.exp ((((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
          Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε)) *
          (2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2))) :=
        mul_le_mul_of_nonneg_right hexp_card (by positivity)
    _ = 2 * Real.exp ((((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
          Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) +
          (-9 * ε ^ 2 * N₀ / (32 * α ^ 2))) := by rw [mul_left_comm, ← Real.exp_add]
    _ ≤ 2 * Real.exp (-ε ^ 2 * N₀ / (4 * α ^ 2)) := by
        gcongr
        have hid : ε ^ 2 * N₀ / (32 * α ^ 2) + -9 * ε ^ 2 * N₀ / (32 * α ^ 2) =
            -ε ^ 2 * N₀ / (4 * α ^ 2) := by field_simp [hα.ne']; ring
        linarith

private lemma uniform_concentration_of_lipschitz_covering {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    (r : ℕ) {α ε N₀ : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (F : Ω₀ → Matrix I J ℝ → ℝ) (E : Matrix I J ℝ → ℝ)
    (hF_lip : ∀ ω X Y, |F ω X - F ω Y| ≤ ‖X - Y‖)
    (hE_lip : ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      ∀ Y ∈ lowRankMaxBall (I := I) (J := J) r α, |E X - E Y| ≤ ‖X - Y‖)
    (hpt : ∀ Y ∈ lowRankMaxBall (I := I) (J := J) r α,
      μ.real {ω | (3 / 4 : ℝ) * ε ≤ |F ω Y - E Y|} ≤
        2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2)))
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ε) ≤ ε ^ 2 * N₀) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α, |F ω X - E X| ≤ ε} ≤
      2 * Real.exp (-ε ^ 2 * N₀ / (4 * α ^ 2)) := by
  obtain ⟨N, hN_sub, hN_cov, hN_card⟩ := exists_finset_isCover_lowRankMaxBall (I := I) (J := J)
    r hα (by positivity : 0 < ε / 8)
  have hcov : ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α, ∃ Y ∈ N, ‖X - Y‖ ≤ ε / 8 := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall] at hN_cov
    intro X hX
    obtain ⟨Y, hYN, hXY⟩ := by
      simpa [Real.coe_toNNReal _ (by positivity : 0 ≤ ε / 8)] using hN_cov hX
    exact ⟨Y, hYN, by simpa [Metric.mem_closedBall, dist_eq_norm] using hXY⟩
  have hbad_sub :
      {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α, |F ω X - E X| ≤ ε} ⊆
        ⋃ Y ∈ N, {ω | (3 / 4 : ℝ) * ε ≤ |F ω Y - E Y|} := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_ofPred, not_exists, not_le] at hnot
    apply hω; intro X hX
    obtain ⟨Y, hYN, hXY⟩ := hcov X hX
    have htri := abs_add_three (F ω X - F ω Y) (F ω Y - E Y) (E Y - E X)
    have hid : F ω X - F ω Y + (F ω Y - E Y) + (E Y - E X) = F ω X - E X := by ring
    rw [hid, abs_sub_comm (E Y) (E X)] at htri
    linarith [(hF_lip ω X Y).trans hXY, hnot Y hYN, (hE_lip X hX Y (hN_sub hYN)).trans hXY]
  have hN_card' : (N.card : ℝ) ≤
      (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
        Real.sqrt (r : ℝ) / ε) ^ ((Fintype.card I + Fintype.card J) * r) := by
    refine hN_card.trans_eq ?_; congr 2; ring
  calc μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α, |F ω X - E X| ≤ ε}
      ≤ μ.real (⋃ Y ∈ N, {ω | (3 / 4 : ℝ) * ε ≤ |F ω Y - E Y|}) :=
        measureReal_mono hbad_sub (measure_ne_top μ _)
    _ ≤ ∑ Y ∈ N, μ.real {ω | (3 / 4 : ℝ) * ε ≤ |F ω Y - E Y|} :=
        measureReal_biUnion_finset_le μ N _
    _ ≤ ∑ _Y ∈ N, 2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2)) :=
        Finset.sum_le_sum fun Y hYN ↦ hpt Y (hN_sub hYN)
    _ = (N.card : ℝ) * (2 * Real.exp (-9 * ε ^ 2 * N₀ / (32 * α ^ 2))) := by simp
    _ ≤ 2 * Real.exp (-ε ^ 2 * N₀ / (4 * α ^ 2)) :=
        union_bound_covering_exp_le hα hε hN_card' hsample

/-- Unconditional **Lemma 2** for a fixed mask `Ω`: with zero callback
hypotheses, uniform concentration of `avgDitherDist` around its fixed-mask expectation
`α / 2 + ‖maskProj Ω X‖_F² / (2 α |Ω|)` holds over all `X ∈ lowRankMaxBall r α`. -/
theorem lemma2_uniform_concentration_fixedMask {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    {m : ℕ} (hm : 0 < m) (Ω : Finset (I × J)) (hΩ : Ω.Nonempty)
    (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Ω) ω ↦ Γ ω p.1 p.2.1.1 p.2.1.2) μ)
    (hlaw : ∀ (ℓ : Fin m) (ω' : Ω),
      HasLaw (fun ω ↦ Γ ω ℓ ω'.1.1 ω'.1.2) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ε) ≤ ε ^ 2 * ((m : ℝ) * (Ω.card : ℝ))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      |avgDitherDist Ω (Γ ω) X -
        (α / 2 + ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ)))| ≤ ε} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (Ω.card : ℝ)) / (4 * α ^ 2)) := by
  refine uniform_concentration_of_lipschitz_covering r hα hε
    (fun ω X ↦ avgDitherDist Ω (Γ ω) X)
    (fun X ↦ α / 2 + ‖maskProj (Ω : Set (I × J)) X‖ ^ 2 / (2 * α * (Ω.card : ℝ)))
    (fun ω X Y ↦ abs_avgDitherDist_sub_le_frobenius Ω (Γ ω) X Y)
    (fun X hX Y hY ↦ by
      simpa only [add_sub_add_left_eq_sub] using
        abs_sq_maskProj_sub_div_le Ω hΩ hα
          (fun ω _ ↦ ((mem_lowRankMaxBall_iff r α X).mp hX).2 ω.1 ω.2)
          (fun ω _ ↦ ((mem_lowRankMaxBall_iff r α Y).mp hY).2 ω.1 ω.2))
    (fun Y hY ↦ by
      have h0 := hoeffding_avgDitherDist_fixedMask_le hm Ω hΩ hα Γ hindep hlaw Y
        (fun ω _ ↦ ((mem_lowRankMaxBall_iff r α Y).mp hY).2 ω.1 ω.2)
        (by positivity : 0 ≤ (3 / 4 : ℝ) * ε)
      refine h0.trans_eq ?_; congr 2; ring)
    hsample

/-- Full-mask (`Ω = Finset.univ`) specialization of `lemma2_uniform_concentration_fixedMask`. -/
theorem lemma2_uniform_concentration_fixedMask_univ {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {m : ℕ} (hm : 0 < m) (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (Γ : Ω₀ → Fin m → Matrix I J ℝ)
    (hindep : iIndepFun (fun (p : Fin m × (Finset.univ : Finset (I × J))) ω ↦
      Γ ω p.1 p.2.1.1 p.2.1.2) μ)
    (hlaw : ∀ (ℓ : Fin m) (i : I) (j : J),
      HasLaw (fun ω ↦ Γ ω ℓ i j) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ε) ≤
        ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      |avgDitherDist Finset.univ (Γ ω) X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))) /
        (4 * α ^ 2)) := by
  have hcard : ((Finset.univ : Finset (I × J)).card : ℝ) =
      (Fintype.card I : ℝ) * (Fintype.card J : ℝ) := by simp [Fintype.card_prod, Nat.cast_mul]
  have hsample' :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ε) ≤
        ε ^ 2 * ((m : ℝ) * ((Finset.univ : Finset (I × J)).card : ℝ)) := by
    rwa [hcard]
  have h := lemma2_uniform_concentration_fixedMask hm Finset.univ Finset.univ_nonempty r hα hε Γ
    hindep (fun ℓ ω' ↦ hlaw ℓ ω'.1.1 ω'.1.2) hsample'
  simpa [Finset.coe_univ, maskProj_univ, hcard] using h

/-- Unconditional **Lemma 2** in the joint random-sampling model (`loc` uniform
on `I × J`, `τ` uniform on `(-α, α]`, independent pairs across `Fin m × Fin m'`). -/
theorem lemma2_uniform_concentration_jointSample {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hsample :
      32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) *
          Real.sqrt (r : ℝ) / ε) ≤ ε ^ 2 * ((m : ℝ) * (m' : ℝ))) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      |sampleAvgDitherDist (loc ω) (τ ω) X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  have hcard : ((Finset.univ : Finset (I × J)).card : ℝ) =
      (Fintype.card I : ℝ) * (Fintype.card J : ℝ) := by simp [Fintype.card_prod, Nat.cast_mul]
  refine uniform_concentration_of_lipschitz_covering r hα hε
    (fun ω X ↦ sampleAvgDitherDist (loc ω) (τ ω) X)
    (fun X ↦ α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))
    (fun ω X Y ↦ abs_sampleAvgDitherDist_sub_le_frobenius (loc ω) (τ ω) X Y)
    (fun X hX Y hY ↦ by
      have h0 := abs_sq_maskProj_sub_div_le (Finset.univ : Finset (I × J)) Finset.univ_nonempty
        hα (fun p _ ↦ ((mem_lowRankMaxBall_iff r α X).mp hX).2 p.1 p.2)
        (fun p _ ↦ ((mem_lowRankMaxBall_iff r α Y).mp hY).2 p.1 p.2)
      simpa only [Finset.coe_univ, maskProj_univ, hcard, add_sub_add_left_eq_sub] using h0)
    (fun Y hY ↦ by
      have h0 := hoeffding_sampleAvgDitherDist_le hm hm' hα loc τ hindep hloc hτ hindep_pair
        Y ((mem_lowRankMaxBall_iff r α Y).mp hY).2 (by positivity : 0 ≤ (3 / 4 : ℝ) * ε)
      refine h0.trans_eq ?_; congr 2; ring)
    hsample

end CoveringAndLemma2

/-! ### 2. Erratum 5 Counterexamples and Repaired Corollary 1 Rates -/

section RatesAndErratum5

open scoped Matrix.Norms.Frobenius

/-- Polynomial sample-complexity sufficient condition implying the logarithmic threshold of
Lemma 2 via `log (1 + x) ≤ x`. -/
theorem sampleComplexity_log_le_of_poly (n₁ n₂ r : ℕ) {α ε N₀ : ℝ}
    (hα : 0 ≤ α) (hε : 0 < ε)
    (hpoly :
      2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
        Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε ^ 3 ≤ N₀) :
    32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
      Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ≤
      ε ^ 2 * N₀ := by
  have hx_nonneg : 0 ≤ 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε := by
    positivity
  have hlog : Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ≤
      64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hpoly' :
      2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
        Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε ≤ ε ^ 2 * N₀ := by
    have hmul := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ ε ^ 2)
    refine le_trans ?_ hmul; field_simp [hε.ne']; rfl
  calc 32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε)
      ≤ 32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
          (64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = 2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
          Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε := by ring
    _ ≤ ε ^ 2 * N₀ := hpoly'

/-- Algebraic equivalence of the paper's `5/2` sample-complexity formula in Corollary 1
(`\label{col_1}`, `OB-MC-ver02.tex:800-808`): `2 α^{5/2} (n₁ + n₂) r / ε^{5/2} ≤ m m'` holds
iff `(2 α^{5/2} (n₁ + n₂) r / (m m'))^{2/5} ≤ ε`. Note that this is only the algebraic
equivalence of the paper's stated `5/2` formula; see
`exists_paper_corollary1_threshold_lt_lemma2_hsample` for its insufficiency in Lemma 2 and
`corollary1_poly_rate_iff` / `corollary1_sqrt_log_rate_lemma2` for the repaired rates. -/
theorem corollary1_eps_rate_iff {n₁ n₂ r m m' : ℕ} {α ε : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hα : 0 < α) (hε : 0 < ε) :
    2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) / ε ^ ((5 : ℝ) / 2) ≤
      (m : ℝ) * (m' : ℝ) ↔
    (2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) /
      ((m : ℝ) * (m' : ℝ))) ^ ((2 : ℝ) / 5) ≤ ε := by
  have hmm' : (0 : ℝ) < (m : ℝ) * (m' : ℝ) := by positivity
  have hε52_pos : 0 < ε ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos hε _
  have hnum_nonneg : 0 ≤ 2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) := by positivity
  have hswap :
      2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) / ε ^ ((5 : ℝ) / 2) ≤
        (m : ℝ) * (m' : ℝ) ↔
      2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) / ((m : ℝ) * (m' : ℝ)) ≤
        ε ^ ((5 : ℝ) / 2) := by
    rw [div_le_iff₀ hε52_pos, div_le_iff₀ hmm', mul_comm ((m : ℝ) * (m' : ℝ))]
  rw [hswap]
  have hrpow := (Real.rpow_le_rpow_iff
    (div_nonneg hnum_nonneg hmm'.le) hε52_pos.le (by norm_num : (0 : ℝ) < 2 / 5)).symm
  rw [hrpow, ← Real.rpow_mul hε.le]; norm_num

/-- Erratum 5 counterexample (`OB-MC-ver02.tex:1352`): setting the covering radius to the
Theorem 1 recovery error `ρ = 4 √(ε α n₁ n₂)` yields `ε < ρ` and makes `{0}` a trivial
`ρ`-cover of `lowRankMaxBall 1 α` (for `n₁ = n₂ = 2`, `α = 1`, `ε = 1/2`), whereas
`X = E_{0,0} ∈ lowRankMaxBall 1 1` satisfies `‖X - 0‖_F = 1 > ε > ε / 8`. -/
theorem exists_paper_coveringRadius_trivial_cover :
    let α : ℝ := 1
    let ε : ℝ := 1 / 2
    let ρ : ℝ :=
      4 * Real.sqrt (ε * α * ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)))
    ε < ρ ∧
      Metric.IsCover ρ.toNNReal (lowRankMaxBall (I := Fin 2) (J := Fin 2) 1 α)
        ({0} : Finset (Matrix (Fin 2) (Fin 2) ℝ)) ∧
      ∃ X ∈ lowRankMaxBall (I := Fin 2) (J := Fin 2) 1 α,
        ε / 8 < ‖X - 0‖ ∧ ε < ‖X - 0‖ := by
  intro α ε ρ
  have hρ_eq : ρ = 4 * Real.sqrt 2 := by
    dsimp only [ρ, ε, α]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    norm_num
  have hsqrt2_ge : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hρ_ge : (4 : ℝ) ≤ ρ := by linarith
  have hε_lt_ρ : ε < ρ := by dsimp only [ε]; linarith
  refine ⟨hε_lt_ρ, ?_, Matrix.single 0 0 1, ?_, ?_⟩
  · rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro X hX
    have hsq := sq_frobeniusNorm_le_of_mem_lowRankMaxBall hX
    have hnorm_le : ‖X‖ ≤ 2 := by
      have hsq' : ‖X‖ ^ 2 ≤ 4 := by
        have hsq2 : ‖X‖ ^ 2 ≤ 1 * ((2 : ℝ) * 2) := by
          simpa [α, Fintype.card_fin] using hsq
        linarith
      have hrt := Real.sqrt_le_sqrt hsq'
      rw [Real.sqrt_sq (norm_nonneg _), show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] at hrt
      exact hrt
    simp only [Set.mem_iUnion, Finset.mem_coe, Finset.mem_singleton, Metric.mem_closedBall,
      exists_prop]
    refine ⟨0, rfl, ?_⟩
    rw [dist_zero_right, Real.coe_toNNReal _ (by linarith : 0 ≤ ρ)]
    linarith
  · rw [mem_lowRankMaxBall_iff]
    refine ⟨(Matrix.rank_single_one (0 : Fin 2) 0).le, fun i j ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> norm_num [α, Matrix.single]
  · have hnorm1 : ‖(Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) - 0‖ = 1 := by
      rw [sub_zero]
      have hsq : ‖(Matrix.single 0 0 (1 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 1 := by
        rw [← Matrix.frobeniusBilin_self_eq_norm_sq, Matrix.frobeniusBilin_apply]
        simp [Fin.sum_univ_two, Matrix.single]
      have hrt := congrArg Real.sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at hrt
    rw [hnorm1]
    dsimp only [ε]
    norm_num

/-- Erratum 5 counterexample (`\label{col_1}`, `OB-MC-ver02.tex:800-808`): for `n₁ = n₂ = 2`,
`r = 1`, `α = 1`, `ε = 1`, the paper's Corollary 1 sample threshold
`N₀ = 2 α^{5/2} (n₁ + n₂) r / ε^{5/2} = 8` satisfies `ε² N₀ = 8 < 128 log 129`, strictly failing
the logarithmic sample requirement of Lemma 2. -/
theorem exists_paper_corollary1_threshold_lt_lemma2_hsample :
    let n₁ : ℕ := 2
    let n₂ : ℕ := 2
    let r : ℕ := 1
    let α : ℝ := 1
    let ε : ℝ := 1
    let N₀ : ℝ :=
      2 * α ^ ((5 : ℝ) / 2) * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) / ε ^ ((5 : ℝ) / 2)
    ε ^ 2 * N₀ <
      32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) := by
  intro n₁ n₂ r α ε N₀
  have hsqrt4 : Real.sqrt ((2 : ℝ) * 2) = 2 := by
    rw [show (2 : ℝ) * 2 = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hexp4 : Real.exp 4 < 129 := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc (Real.exp 1) ^ 4 < (3 : ℝ) ^ 4 := by gcongr
      _ < 129 := by norm_num
  have hlog4 : (4 : ℝ) < Real.log 129 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp4
  dsimp only [N₀, n₁, n₂, r, α, ε]
  simp only [Nat.cast_ofNat, Nat.cast_one, Real.one_rpow, Real.sqrt_one, hsqrt4, one_pow,
    mul_one, div_one]
  norm_num
  linarith

/-- Erratum 5 counterexample (`\label{samplereq}`, `OB-MC-ver02.tex:795-796, 1354`): for every
constant `C : ℝ` and any `n₁, n₂, r, α > 0`, the `ε`-independent bound `C √r max(n₁, n₂) ≤ m m'`
holds for `m = 1`, `m' = max 1 ⌈C √r max(n₁, n₂)⌉`, yet `ε = α / √(m m') > 0` makes the
failure-probability bound `2 exp(-ε² m m' / (4 α²)) = 2 e^{-1/4} > 1`. -/
theorem forall_samplereq_exists_prob_bound_gt_one (C : ℝ) (n₁ n₂ r : ℕ) {α : ℝ}
    (hα : 0 < α) :
    ∃ m m' : ℕ, 0 < m ∧ 0 < m' ∧
      C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ) ≤ (m : ℝ) * (m' : ℝ) ∧
      ∃ ε : ℝ, 0 < ε ∧ 1 < 2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  let m : ℕ := 1
  let m' : ℕ := max 1 (Nat.ceil (C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ)))
  have hm : 0 < m := Nat.zero_lt_one
  have hm' : 0 < m' := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hmm'_pos : (0 : ℝ) < (m : ℝ) * (m' : ℝ) := by positivity
  have hreq : C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ) ≤ (m : ℝ) * (m' : ℝ) := by
    have hceil : C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ) ≤
        (Nat.ceil (C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ)) : ℝ) := Nat.le_ceil _
    have hle :
        (Nat.ceil (C * Real.sqrt (r : ℝ) * max (n₁ : ℝ) (n₂ : ℝ)) : ℝ) ≤ (m' : ℝ) :=
      Nat.cast_le.mpr (le_max_right 1 _)
    simpa [m] using hceil.trans hle
  let ε : ℝ := α / Real.sqrt ((m : ℝ) * (m' : ℝ))
  have hε_pos : 0 < ε := div_pos hα (Real.sqrt_pos.mpr hmm'_pos)
  have hexp_eq : -ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2) = -(1 / 4 : ℝ) := by
    dsimp only [ε]
    rw [div_pow, Real.sq_sqrt hmm'_pos.le]
    field_simp [hα.ne', hmm'_pos.ne']
  have hexp_quarter_lt : Real.exp (1 / 4 : ℝ) < 2 := by
    have hpow : (Real.exp (1 / 4 : ℝ)) ^ 4 < (2 : ℝ) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
      exact Real.exp_one_lt_d9.trans (by norm_num)
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have hgt1 : 1 < 2 * Real.exp (-(1 / 4 : ℝ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (one_lt_div (Real.exp_pos _)).mpr hexp_quarter_lt
  refine ⟨m, m', hm, hm', hreq, ε, hε_pos, ?_⟩
  rwa [hexp_eq]

/-- Repaired polynomial Corollary 1 equivalence (`O((m m')^{-1/3})`):
`2048 α³ (n₁ + n₂) r √(n₁ n₂) √r / ε³ ≤ m m'` holds iff
`(2048 α³ (n₁ + n₂) r √(n₁ n₂) √r / (m m'))^{1/3} ≤ ε`. -/
theorem corollary1_poly_rate_iff {n₁ n₂ r m m' : ℕ} {α ε : ℝ}
    (hm : 0 < m) (hm' : 0 < m') (hα : 0 ≤ α) (hε : 0 < ε) :
    2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
        Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε ^ 3 ≤ (m : ℝ) * (m' : ℝ) ↔
      (2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
        Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) /
          ((m : ℝ) * (m' : ℝ))) ^ ((1 : ℝ) / 3) ≤ ε := by
  have hmm' : (0 : ℝ) < (m : ℝ) * (m' : ℝ) := by positivity
  have hε3_pos : 0 < ε ^ (3 : ℝ) := Real.rpow_pos_of_pos hε _
  have hnum_nonneg :
      0 ≤ 2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
        Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) := by positivity
  have hswap :
      2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
          Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε ^ 3 ≤ (m : ℝ) * (m' : ℝ) ↔
        2048 * α ^ 3 * ((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ) *
          Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) /
            ((m : ℝ) * (m' : ℝ)) ≤ ε ^ (3 : ℝ) := by
    rw [show ε ^ 3 = ε ^ (3 : ℝ) by norm_cast]
    rw [div_le_iff₀ hε3_pos, div_le_iff₀ hmm', mul_comm ((m : ℝ) * (m' : ℝ))]
  rw [hswap]
  have hrpow := (Real.rpow_le_rpow_iff
    (div_nonneg hnum_nonneg hmm'.le) hε3_pos.le (by norm_num : (0 : ℝ) < 1 / 3)).symm
  rw [hrpow, ← Real.rpow_mul hε.le]
  norm_num

/-- Unconditional Lemma 2 under the repaired `O((m m')^{-1/3})` polynomial
Corollary 1 threshold (`corollary1_poly_rate_iff`). -/
theorem corollary1_poly_rate_lemma2 {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ)
    (hrate :
      (2048 * α ^ 3 * ((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ) *
        Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * Real.sqrt (r : ℝ) /
          ((m : ℝ) * (m' : ℝ))) ^ ((1 : ℝ) / 3) ≤ ε) :
    μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
      |sampleAvgDitherDist (loc ω) (τ ω) X -
        (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε} ≤
      2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) :=
  lemma2_uniform_concentration_jointSample hm hm' r hα hε loc τ hindep hloc hτ hindep_pair
    (sampleComplexity_log_le_of_poly (Fintype.card I) (Fintype.card J) r hα.le hε
      ((corollary1_poly_rate_iff hm hm' hα.le hε).mpr hrate))

/-- Unconditional near-optimal (`Õ((m m')^{-1/2})`) sample-complexity threshold satisfying the
logarithmic condition of Lemma 2 for all positive `n₁, n₂, r, m, m'` and `α > 0`. -/
theorem sampleComplexity_log_le_sqrt_log (n₁ n₂ r m m' : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hr : 0 < r) (hm : 0 < m) (hm' : 0 < m') {α : ℝ} (hα : 0 < α) :
    let A : ℝ := 32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ))
    let K : ℝ := 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ)
    let B : ℝ := max 3 (1 + K / Real.sqrt A)
    let ε : ℝ := Real.sqrt (A * Real.log (B * ((m : ℝ) * (m' : ℝ))) / ((m : ℝ) * (m' : ℝ)))
    0 < ε ∧
      32 * α ^ 2 * (((n₁ : ℝ) + (n₂ : ℝ)) * (r : ℝ)) *
        Real.log (1 + 64 * α * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * Real.sqrt (r : ℝ) / ε) ≤
        ε ^ 2 * ((m : ℝ) * (m' : ℝ)) := by
  intro A K B ε
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hmm'_ge : (1 : ℝ) ≤ (m : ℝ) * (m' : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hm'1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
    nlinarith
  have hmm'_pos : (0 : ℝ) < (m : ℝ) * (m' : ℝ) := by linarith
  have hB_ge3 : (3 : ℝ) ≤ B := le_max_left _ _
  have hB_ge_ratio : 1 + K / Real.sqrt A ≤ B := le_max_right _ _
  have hBmm'_gt_exp1 : Real.exp 1 < B * ((m : ℝ) * (m' : ℝ)) := by
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h3_le : (3 : ℝ) ≤ B * ((m : ℝ) * (m' : ℝ)) := by nlinarith
    linarith
  have hlog_gt1 : 1 < Real.log (B * ((m : ℝ) * (m' : ℝ))) := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hBmm'_gt_exp1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos hA_pos (by linarith)) hmm'_pos)
  have hε_sq : ε ^ 2 = A * Real.log (B * ((m : ℝ) * (m' : ℝ))) / ((m : ℝ) * (m' : ℝ)) := by
    dsimp only [ε]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg hA_pos.le (by linarith)) hmm'_pos.le)
  have hε_ge : Real.sqrt A / Real.sqrt ((m : ℝ) * (m' : ℝ)) ≤ ε := by
    have hsq_le : (Real.sqrt A / Real.sqrt ((m : ℝ) * (m' : ℝ))) ^ 2 ≤ ε ^ 2 := by
      rw [div_pow, Real.sq_sqrt hA_pos.le, Real.sq_sqrt hmm'_pos.le, hε_sq]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hA_pos.le hlog_gt1.le) hmm'_pos.le
    have hrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hε_pos.le] at hrt
  have hsqrt_le : Real.sqrt ((m : ℝ) * (m' : ℝ)) ≤ (m : ℝ) * (m' : ℝ) := by
    have hsq : (m : ℝ) * (m' : ℝ) ≤ ((m : ℝ) * (m' : ℝ)) ^ 2 := by nlinarith
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hmm'_pos.le] at hrt
  have harg_le : 1 + K / ε ≤ B * ((m : ℝ) * (m' : ℝ)) := by
    have hdiv_le : K / ε ≤ K / (Real.sqrt A / Real.sqrt ((m : ℝ) * (m' : ℝ))) := by
      have hden_pos : 0 < Real.sqrt A / Real.sqrt ((m : ℝ) * (m' : ℝ)) := by positivity
      gcongr
    have hK_eq :
        K / (Real.sqrt A / Real.sqrt ((m : ℝ) * (m' : ℝ))) =
          (K / Real.sqrt A) * Real.sqrt ((m : ℝ) * (m' : ℝ)) := by
      rw [div_div_eq_mul_div, div_mul_eq_mul_div]
    calc 1 + K / ε
        ≤ 1 + (K / Real.sqrt A) * Real.sqrt ((m : ℝ) * (m' : ℝ)) := by linarith [hdiv_le, hK_eq]
      _ ≤ (m : ℝ) * (m' : ℝ) + (K / Real.sqrt A) * ((m : ℝ) * (m' : ℝ)) := by gcongr
      _ = (1 + K / Real.sqrt A) * ((m : ℝ) * (m' : ℝ)) := by ring
      _ ≤ B * ((m : ℝ) * (m' : ℝ)) := mul_le_mul_of_nonneg_right hB_ge_ratio hmm'_pos.le
  have hlog_le : Real.log (1 + K / ε) ≤ Real.log (B * ((m : ℝ) * (m' : ℝ))) :=
    Real.log_le_log (by positivity) harg_le
  refine ⟨hε_pos, ?_⟩
  change A * Real.log (1 + K / ε) ≤ ε ^ 2 * ((m : ℝ) * (m' : ℝ))
  calc A * Real.log (1 + K / ε)
      ≤ A * Real.log (B * ((m : ℝ) * (m' : ℝ))) := mul_le_mul_of_nonneg_left hlog_le hA_pos.le
    _ = ε ^ 2 * ((m : ℝ) * (m' : ℝ)) := by rw [hε_sq, div_mul_cancel₀ _ hmm'_pos.ne']

/-- Unconditional Lemma 2 at the sharp near-optimal `Õ((m m')^{-1/2})` rate,
wired directly via `sampleComplexity_log_le_sqrt_log`. -/
theorem corollary1_sqrt_log_rate_lemma2 {Ω₀ I J : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] [Fintype I] [Fintype J]
    [Nonempty I] [Nonempty J] [MeasurableSpace (I × J)] [MeasurableSingletonClass (I × J)]
    {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') (r : ℕ) (hr : 0 < r) {α : ℝ} (hα : 0 < α)
    (loc : Ω₀ → Fin m × Fin m' → I × J) (τ : Ω₀ → Fin m × Fin m' → ℝ)
    (hindep : iIndepFun (fun (p : Fin m × Fin m') ω ↦ (loc ω p, τ ω p)) μ)
    (hloc : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ loc ω p) (ProbabilityTheory.uniformOn (Set.univ : Set (I × J))) μ)
    (hτ : ∀ p : Fin m × Fin m',
      HasLaw (fun ω ↦ τ ω p) (TauCeti.Probability.uniformMeasure (-α) α) μ)
    (hindep_pair : ∀ p : Fin m × Fin m', IndepFun (fun ω ↦ loc ω p) (fun ω ↦ τ ω p) μ) :
    let A : ℝ := 32 * α ^ 2 * (((Fintype.card I : ℝ) + (Fintype.card J : ℝ)) * (r : ℝ))
    let K : ℝ :=
      64 * α * Real.sqrt ((Fintype.card I : ℝ) * (Fintype.card J : ℝ)) * Real.sqrt (r : ℝ)
    let B : ℝ := max 3 (1 + K / Real.sqrt A)
    let ε : ℝ := Real.sqrt (A * Real.log (B * ((m : ℝ) * (m' : ℝ))) / ((m : ℝ) * (m' : ℝ)))
    0 < ε ∧
      μ.real {ω | ¬ ∀ X ∈ lowRankMaxBall (I := I) (J := J) r α,
        |sampleAvgDitherDist (loc ω) (τ ω) X -
          (α / 2 + ‖X‖ ^ 2 / (2 * α * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ))))| ≤ ε} ≤
        2 * Real.exp (-ε ^ 2 * ((m : ℝ) * (m' : ℝ)) / (4 * α ^ 2)) := by
  obtain ⟨hε, hsample⟩ :=
    sampleComplexity_log_le_sqrt_log (Fintype.card I) (Fintype.card J) r m m'
      Fintype.card_pos Fintype.card_pos hr hm hm' hα
  exact ⟨hε, lemma2_uniform_concentration_jointSample hm hm' r hα hε loc τ
    hindep hloc hτ hindep_pair hsample⟩

end RatesAndErratum5

end Papers.arxiv_2310_03224
