module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent P. Baudier, Christian Rosendal,
   "Abstract embeddability ranks", arXiv:2305.13505, https://arxiv.org/abs/2305.13505, DOI:
   https://doi.org/10.1016/j.exmath.2024.125563. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Ordinal.SchreierFamily
public import Mathlib.Analysis.Normed.Module.Bases
public import Papers.arxiv_2305_13505.FunctionalModuli
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basis

import PaperLib.SetTheory.Descriptive.KunenMartin
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Instances.Discrete

/-!
# Embeddability Ranks Based on Schauder Bases

Formalizes Section 2.3 ("Embeddability ranks based on Schauder bases") of Baudier–Rosendal,
*Abstract embeddability ranks* (`arXiv:2305.13505`, `main.tex`
lines 485–562): finitely supported $R$-spans of sequences and `c0SchauderBasis` on `C₀(ℕ, ℝ)`,
rational density and integer coarse density, subsymmetric Schauder bases and bi-Lipschitz
subsequence equivalences, the embeddability spaces $\Theta(R, (e_n), E)$, $\mathcal{Coa}(R, (e_n),
E)$, $\mathcal{Uni}(R, (e_n), E)$, $\mathcal{Lip}(R, (e_n), E)$ with end-extension relation $<$,
ill-foundedness characterizations, countable-rank dichotomies via Kunen–Martin boundedness, and
specializations to rational spans and `C₀(ℕ, ℝ)`.

## Main declarations

- `Papers.arxiv_2305_13505.basisSpanSet`, `Papers.arxiv_2305_13505.basisSpanSet_def`,
  `Papers.arxiv_2305_13505.mem_basisSpanSet_iff`,
  `Papers.arxiv_2305_13505.zero_mem_basisSpanSet`,
  `Papers.arxiv_2305_13505.basisSpanSet_mono`,
  `Papers.arxiv_2305_13505.mem_basisSpanSet_iff_exists_finsupp`,
  `Papers.arxiv_2305_13505.countable_basisSpanSet`,
  `Papers.arxiv_2305_13505.dense_basisSpanSet_rat`,
  `Papers.arxiv_2305_13505.c0SchauderBasis`, `Papers.arxiv_2305_13505.c0SchauderBasis_apply`,
  `Papers.arxiv_2305_13505.c0SchauderBasis_coord`,
  `Papers.arxiv_2305_13505.coarselyDense_basisSpanSet_int_c0`.
- `Papers.arxiv_2305_13505.IsSubsymmetric`, `Papers.arxiv_2305_13505.isSubsymmetric_def`,
  `Papers.arxiv_2305_13505.isSubsymmetric_iff`,
  `Papers.arxiv_2305_13505.isSubsymmetric_c0SchauderBasis`,
  `Papers.arxiv_2305_13505.IsSubsymmetric.exists_biLipschitz_subsequence`.
- `Papers.arxiv_2305_13505.SchauderAmbient`, `Papers.arxiv_2305_13505.schauderTheta`,
  `Papers.arxiv_2305_13505.schauderCoa`, `Papers.arxiv_2305_13505.schauderUni`,
  `Papers.arxiv_2305_13505.schauderLip`, `Papers.arxiv_2305_13505.SchauderRel`,
  `Papers.arxiv_2305_13505.schauderCoaRel`, `Papers.arxiv_2305_13505.schauderUniRel`,
  `Papers.arxiv_2305_13505.schauderLipRel`.
- `Papers.arxiv_2305_13505.not_wellFounded_schauderCoaRel_iff`,
  `Papers.arxiv_2305_13505.not_wellFounded_schauderUniRel_iff`,
  `Papers.arxiv_2305_13505.not_wellFounded_schauderLipRel_iff`.
- `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_basisSpan_or_rank_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isUniformEmbeddingMap_basisSpan_or_rank_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isBiLipschitzEmbeddingMap_basisSpan_or_rank_lt_omega_one`.
- `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_or_rank_schauderCoa_rat_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isUniformEmbeddingMap_or_rank_schauderUni_rat_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isBiLipschitzEmbeddingMap_or_rank_schauderLip_rat_lt_omega_one`,
  `Papers.arxiv_2305_13505.exists_isCoarseEmbeddingMap_c0_or_rank_schauderCoa_int_lt_omega_one`.
- `Papers.arxiv_2305_13505.not_wellFounded_schauderCoaRel_c0_c0`,
  `Papers.arxiv_2305_13505.exists_wellFounded_schauderCoaRel_c0_Icc_zero_one`.

## Source correspondence

- `main.tex` (`arXiv:2305.13505`), Section 2.3 (`lines 485–562`):
  $R$-spans and `C₀(ℕ, ℝ)` (`lines 489–496, 543, 553`), $\Theta(R, (e_n), E)$,
  $\mathcal{Coa}(R, (e_n), E)$, $\mathcal{Uni}(R, (e_n), E)$, $\mathcal{Lip}(R, (e_n), E)$, and $<$
  (`lines 496–515`), `\label{lem:module}` (`lines 518–527`), subsymmetric Schauder bases and
  countable-rank theorem (`lines 529–539`), rational and `c₀` corollaries (`lines 544–560`).

## Formalization Notes

None for Section 2.3 (`lines 485–562`); the countable-rank dichotomy holds for any real normed
space with a subsymmetric Schauder basis without requiring `[CompleteSpace X]`, and rational-span
statements make the compatible `[Module ℚ X]` structure explicit.
-/

@[expose] public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Ordinal Topology ZeroAtInfty

namespace Papers.arxiv_2305_13505

/-! ### Free $R$-Span of a Sequence and the Unit Basis of $c_0$ -/

section BasisSpan

/-- The $R$-submodule span of `{e n | n ∈ S}` as a subset of `X`. -/
def basisSpanSet (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (S : Set ℕ) : Set X :=
  (Submodule.span R (e '' S) : Set X)
/-- Definitional unfolding of `basisSpanSet`. -/
theorem basisSpanSet_def (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (S : Set ℕ) :
    basisSpanSet R e S = (Submodule.span R (e '' S) : Set X) := rfl
theorem mem_basisSpanSet_iff (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (S : Set ℕ) {x : X} :
    x ∈ basisSpanSet R e S ↔ x ∈ Submodule.span R (e '' S) := Iff.rfl
@[simp]
theorem zero_mem_basisSpanSet (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (S : Set ℕ) : (0 : X) ∈ basisSpanSet R e S :=
  (Submodule.span R (e '' S)).zero_mem
/-- Monotonicity of `basisSpanSet` in the index subset `S`. -/
theorem basisSpanSet_mono (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) {S T : Set ℕ} (hST : S ⊆ T) : basisSpanSet R e S ⊆ basisSpanSet R e T :=
  Submodule.span_mono (Set.image_mono hST)
/-- Characterization of `basisSpanSet` membership via finitely supported `R`-linear combinations. -/
theorem mem_basisSpanSet_iff_exists_finsupp (R : Type*) [Ring R] {X : Type*} [AddCommGroup X]
    [Module R X] (e : ℕ → X) (S : Set ℕ) {x : X} :
    x ∈ basisSpanSet R e S ↔
      ∃ a : ℕ →₀ R, (a.support : Set ℕ) ⊆ S ∧ Finsupp.linearCombination R e a = x := by
  simpa [mem_basisSpanSet_iff, Finsupp.mem_supported] using
    (Finsupp.mem_span_image_iff_linearCombination R (v := e) (s := S) (x := x))
/-- When `R` is countable, `basisSpanSet R e S` is countable. -/
theorem countable_basisSpanSet (R : Type*) [Ring R] [Countable R] {X : Type*} [AddCommGroup X]
    [Module R X] (e : ℕ → X) (S : Set ℕ) : (basisSpanSet R e S).Countable := by
  refine (Set.countable_range (Finsupp.linearCombination R e)).mono fun x hx ↦ ?_
  obtain ⟨a, -, rfl⟩ := (mem_basisSpanSet_iff_exists_finsupp R e S).mp hx; exact ⟨a, rfl⟩

/-- The `ℚ`-span of a Schauder basis in a real normed space is dense. -/
theorem dense_basisSpanSet_rat {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℚ X]
    (e : SchauderBasis ℝ X) : Dense (basisSpanSet ℚ (fun n ↦ e n) Set.univ) := by
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (e.tendsto_proj x) (ε / 2) (half_pos hε)
  have hproj : dist x (e.proj N x) < ε / 2 := by simpa [dist_comm] using hN N le_rfl
  have hex : ∀ i : ℕ, ∃ q : ℚ,
      |((q : ℝ) - e.coord i x)| < ε / (2 * ((N : ℝ) + 1) * (‖e i‖ + 1)) := fun i ↦ by
    let δ : ℝ := ε / (2 * ((N : ℝ) + 1) * (‖e i‖ + 1))
    have hδ : 0 < δ := by positivity
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (sub_lt_self (e.coord i x) hδ)
    refine ⟨q, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩ <;> linarith [lt_add_of_pos_right (e.coord i x) hδ]
  choose q hq using hex
  let y : X := ∑ i ∈ Finset.range N, (q i : ℚ) • e i
  have hy_mem : y ∈ basisSpanSet ℚ (fun n ↦ e n) Set.univ := by
    rw [mem_basisSpanSet_iff]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Set.mem_univ i, rfl⟩)
  have hy_close : dist (e.proj N x) y < ε / 2 := by
    rw [dist_eq_norm, e.proj_apply]
    have hsub : (∑ i ∈ Finset.range N, e.coord i x • e i) - y =
        ∑ i ∈ Finset.range N, (e.coord i x - (q i : ℝ)) • e i := by
      simp only [y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Rat.cast_smul_eq_qsmul ℝ (q i) (e i), sub_smul]
    rw [hsub]
    have hterm_lt : ∀ i ∈ Finset.range N,
        ‖(e.coord i x - (q i : ℝ)) • e i‖ < ε / (2 * ((N : ℝ) + 1)) := fun i _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      have hne : ‖e i‖ + 1 ≠ 0 := by positivity
      calc |((q i : ℝ) - e.coord i x)| * ‖e i‖
          < (ε / (2 * ((N : ℝ) + 1) * (‖e i‖ + 1))) * (‖e i‖ + 1) := by
            gcongr; exacts [hq i, lt_add_one _]
        _ = ε / (2 * ((N : ℝ) + 1)) := by field_simp [hne]
    have hlt : ∑ i ∈ Finset.range N, ‖(e.coord i x - (q i : ℝ)) • e i‖ < ε / 2 := by
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · simp [half_pos hε]
      · have hne : (N : ℝ) + 1 ≠ 0 := by positivity
        calc ∑ i ∈ Finset.range N, ‖(e.coord i x - (q i : ℝ)) • e i‖
            < ∑ _i ∈ Finset.range N, ε / (2 * ((N : ℝ) + 1)) :=
              Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hNpos⟩ fun i hi ↦ hterm_lt i hi
          _ = (N : ℝ) * (ε / (2 * ((N : ℝ) + 1))) := by simp
          _ ≤ ((N : ℝ) + 1) * (ε / (2 * ((N : ℝ) + 1))) := by gcongr; linarith
          _ = ε / 2 := by field_simp [hne]
    exact (norm_sum_le _ _).trans_lt hlt
  exact ⟨y, Metric.mem_ball.mpr (by rw [dist_comm]; linarith [dist_triangle x (e.proj N x) y]),
    hy_mem⟩

/-- The canonical unit vector Schauder basis on `C₀(ℕ, ℝ)`, induced by
`ZeroAtInftyContinuousMap.unconditionalBasis`. -/
noncomputable def c0SchauderBasis : SchauderBasis ℝ C₀(ℕ, ℝ) where
  basis := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).basis
  coord := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).coord
  ortho := (ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).ortho
  expansion x :=
    ((ZeroAtInftyContinuousMap.unconditionalBasis (ι := ℕ) (𝕜 := ℝ)).expansion x).mono_left
      (SummationFilter.conditional ℕ).le_atTop

@[simp]
theorem c0SchauderBasis_apply (n : ℕ) :
    c0SchauderBasis n = ZeroAtInftyContinuousMap.single n (1 : ℝ) :=
  ZeroAtInftyContinuousMap.unconditionalBasis_apply n

@[simp]
theorem c0SchauderBasis_coord (n : ℕ) :
    c0SchauderBasis.coord n = ZeroAtInftyContinuousMap.evalCLM ℝ n :=
  ZeroAtInftyContinuousMap.unconditionalBasis_coord n

/-- The `ℤ`-span of `c0SchauderBasis` is `1`-coarsely dense in `C₀(ℕ, ℝ)`. -/
theorem coarselyDense_basisSpanSet_int_c0 (f : C₀(ℕ, ℝ)) :
    ∃ g ∈ basisSpanSet ℤ (fun n ↦ c0SchauderBasis n) Set.univ, dist f g ≤ 1 := by
  have hfin : {n : ℕ | ¬ ‖f n‖ < 1 / 2}.Finite :=
    eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp f.tendsto_cofinite (1 / 2)
      (by norm_num))
  let s : Finset ℕ := hfin.toFinset
  let g : C₀(ℕ, ℝ) := ∑ n ∈ s, (round (f n) : ℤ) • c0SchauderBasis n
  have hg_mem : g ∈ basisSpanSet ℤ (fun n ↦ c0SchauderBasis n) Set.univ := by
    rw [mem_basisSpanSet_iff]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, Set.mem_univ n, rfl⟩)
  have hg_eq : g = ∑ n ∈ s, ZeroAtInftyContinuousMap.single n ((round (f n) : ℤ) : ℝ) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [c0SchauderBasis_apply, ← Int.cast_smul_eq_zsmul ℝ, ZeroAtInftyContinuousMap.smul_single_one]
  have hdist_half : ‖f - g‖ ≤ 1 / 2 := by
    refine (ZeroAtInftyContinuousMap.norm_le (by norm_num)).mpr fun k ↦ ?_
    have hgk : g k = if k ∈ s then ((round (f k) : ℤ) : ℝ) else 0 := by
      rw [hg_eq]
      exact ZeroAtInftyContinuousMap.sum_single_apply (fun n ↦ ((round (f n) : ℤ) : ℝ)) s k
    change ‖f k - g k‖ ≤ 1 / 2
    rw [hgk]; split_ifs with hk
    · simpa [Real.norm_eq_abs] using abs_sub_round (f k)
    · rw [sub_zero]
      exact ((Set.Finite.mem_toFinset hfin).not.mp hk |> not_not.mp).le
  exact ⟨g, hg_mem, (dist_eq_norm f g).symm ▸ hdist_half.trans (by norm_num)⟩

end BasisSpan

/-! ### Subsymmetric Schauder Bases and Subsequence Equivalences -/

section Subsymmetric

/-- A Schauder basis `(e n)` of a real normed space `X` is **subsymmetric** if every expansion
converges unconditionally and `(e n)` is equivalent to every subsequence `(e (n k))`. -/
def IsSubsymmetric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : SchauderBasis ℝ X) : Prop :=
  (∀ x : X, HasSum (fun i ↦ e.coord i x • e i) x) ∧
    ∀ n : ℕ → ℕ, StrictMono n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℕ →₀ ℝ,
      c * ‖Finsupp.linearCombination ℝ e a‖ ≤ ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ∧
        ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ≤ C * ‖Finsupp.linearCombination ℝ e a‖

/-- Definitional unfolding of `IsSubsymmetric`. -/
theorem isSubsymmetric_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : SchauderBasis ℝ X) :
    IsSubsymmetric e =
      ((∀ x : X, HasSum (fun i ↦ e.coord i x • e i) x) ∧
        ∀ n : ℕ → ℕ, StrictMono n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℕ →₀ ℝ,
          c * ‖Finsupp.linearCombination ℝ e a‖ ≤ ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ∧
            ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ≤ C * ‖Finsupp.linearCombination ℝ e a‖) :=
  rfl

theorem isSubsymmetric_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : SchauderBasis ℝ X) :
    IsSubsymmetric e ↔
      (∀ x : X, HasSum (fun i ↦ e.coord i x • e i) x) ∧
        ∀ n : ℕ → ℕ, StrictMono n → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ a : ℕ →₀ ℝ,
          c * ‖Finsupp.linearCombination ℝ e a‖ ≤ ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ∧
            ‖Finsupp.linearCombination ℝ (e ∘ n) a‖ ≤ C * ‖Finsupp.linearCombination ℝ e a‖ :=
  Iff.rfl

/-- The canonical unit vector basis `c0SchauderBasis` of `C₀(ℕ, ℝ)` is subsymmetric
(with isometric constants `c = 1`, `C = 1`). -/
theorem isSubsymmetric_c0SchauderBasis : IsSubsymmetric c0SchauderBasis := by
  refine ⟨fun f ↦ ?_, fun n hn ↦ ⟨1, 1, one_pos, one_pos, fun a ↦ ?_⟩⟩
  · simpa only [c0SchauderBasis_apply, c0SchauderBasis_coord,
      ZeroAtInftyContinuousMap.evalCLM_apply] using
      ZeroAtInftyContinuousMap.hasSum_smul_single_one f
  · let f : C₀(ℕ, ℝ) := Finsupp.linearCombination ℝ c0SchauderBasis a
    let g : C₀(ℕ, ℝ) := Finsupp.linearCombination ℝ (c0SchauderBasis ∘ n) a
    have hf_eq : ∀ k : ℕ, f k = if k ∈ a.support then a k else 0 := fun k ↦ by
      have hsum : f = ∑ i ∈ a.support, ZeroAtInftyContinuousMap.single i (a i) := by
        simp only [f, Finsupp.linearCombination_apply, Finsupp.sum]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [c0SchauderBasis_apply, ZeroAtInftyContinuousMap.smul_single_one]
      rw [hsum]; exact ZeroAtInftyContinuousMap.sum_single_apply (fun i ↦ a i) a.support k
    have hg_eq : ∀ j : ℕ, g (n j) = f j := fun j ↦ by
      have hsum : g = ∑ i ∈ a.support, ZeroAtInftyContinuousMap.single (n i) (a i) := by
        simp only [g, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [c0SchauderBasis_apply, ZeroAtInftyContinuousMap.smul_single_one]
      rw [hsum, ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, hf_eq j]
      have hterm : ∀ i ∈ a.support,
          ZeroAtInftyContinuousMap.single (n i) (a i) (n j) = if i = j then a j else 0 :=
        fun i _ ↦ by
          simp only [ZeroAtInftyContinuousMap.single_apply, hn.injective.eq_iff, eq_comm]
          split_ifs with h <;> [exact h ▸ rfl; rfl]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hg_off : ∀ k : ℕ, k ∉ Set.range n → g k = 0 := fun k hk ↦ by
      simp only [g, Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply,
        c0SchauderBasis_apply, ZeroAtInftyContinuousMap.smul_single_one,
        ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i _ ↦
        ZeroAtInftyContinuousMap.single_eq_of_ne (fun h ↦ hk ⟨i, h.symm⟩) (a i)
    have hle1 : ‖f‖ ≤ ‖g‖ := (ZeroAtInftyContinuousMap.norm_le (norm_nonneg g)).mpr fun j ↦ by
      simpa only [← hg_eq j] using ZeroAtInftyContinuousMap.norm_coe_le_norm g (n j)
    have hle2 : ‖g‖ ≤ ‖f‖ := (ZeroAtInftyContinuousMap.norm_le (norm_nonneg f)).mpr fun k ↦ by
      by_cases hk : k ∈ Set.range n
      · obtain ⟨j, rfl⟩ := hk; rw [hg_eq j]; exact ZeroAtInftyContinuousMap.norm_coe_le_norm f j
      · rw [hg_off k hk, norm_zero]; exact norm_nonneg f
    change 1 * ‖f‖ ≤ ‖g‖ ∧ ‖g‖ ≤ 1 * ‖f‖
    rw [one_mul, le_antisymm hle2 hle1]; exact ⟨le_rfl, le_rfl⟩

private lemma linearCombination_cast_real {R X : Type*} [CommRing R] [Algebra R ℝ]
    [AddCommGroup X] [Module ℝ X] [Module R X] [IsScalarTower R ℝ X]
    (v : ℕ → X) (a : ℕ →₀ R) :
    Finsupp.linearCombination R v a =
      Finsupp.linearCombination ℝ v (a.mapRange (algebraMap R ℝ) (map_zero _)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (fun i ↦ zero_smul ℝ (v i))]
  exact Finset.sum_congr rfl fun i _ ↦ (algebraMap_smul ℝ (a i) (v i)).symm

/-- For a subsymmetric Schauder basis `(e n)` and any strictly increasing subsequence `n`, the
map `e k ↦ e (n k)` extends to a bi-Lipschitz bijection between `basisSpanSet R e Set.univ` and
`basisSpanSet R e (Set.range n)`. -/
theorem IsSubsymmetric.exists_biLipschitz_subsequence {R : Type*} [CommRing R] [Algebra R ℝ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module R X] [IsScalarTower R ℝ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e) {n : ℕ → ℕ} (hn : StrictMono n) :
    ∃ Φ : basisSpanSet R e Set.univ ≃ basisSpanSet R e (Set.range n),
      IsBiLipschitzEmbeddingMap Φ ∧ IsBiLipschitzEmbeddingMap Φ.symm := by
  classical
  obtain ⟨c, C, hc, hC, hbd⟩ := he.2 n hn
  have hineq : ∀ a : ℕ →₀ R,
      c * ‖Finsupp.linearCombination R e a‖ ≤ ‖Finsupp.linearCombination R (e ∘ n) a‖ ∧
        ‖Finsupp.linearCombination R (e ∘ n) a‖ ≤ C * ‖Finsupp.linearCombination R e a‖ := by
    intro a; rw [linearCombination_cast_real (⇑e) a, linearCombination_cast_real (⇑e ∘ n) a]
    exact hbd (a.mapRange (algebraMap R ℝ) (map_zero _))
  have hmem_range : ∀ a : ℕ →₀ R,
      Finsupp.linearCombination R (e ∘ n) a ∈ basisSpanSet R e (Set.range n) := fun a ↦ by
    rw [mem_basisSpanSet_iff, Finsupp.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n i, Set.mem_range_self i, rfl⟩)
  have hwd_fwd : ∀ a₁ a₂ : ℕ →₀ R,
      Finsupp.linearCombination R e a₁ = Finsupp.linearCombination R e a₂ →
        Finsupp.linearCombination R (e ∘ n) a₁ = Finsupp.linearCombination R (e ∘ n) a₂ := by
    intro a₁ a₂ heq
    have h0 : Finsupp.linearCombination R e (a₁ - a₂) = 0 := by simp [heq]
    have hle := (hineq (a₁ - a₂)).2; rw [h0, norm_zero, mul_zero] at hle
    have hnorm0 : ‖Finsupp.linearCombination R (e ∘ n) (a₁ - a₂)‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    rwa [map_sub, norm_eq_zero, sub_eq_zero] at hnorm0
  have hwd_bwd : ∀ a₁ a₂ : ℕ →₀ R,
      Finsupp.linearCombination R (e ∘ n) a₁ = Finsupp.linearCombination R (e ∘ n) a₂ →
        Finsupp.linearCombination R e a₁ = Finsupp.linearCombination R e a₂ := by
    intro a₁ a₂ heq
    have h0 : Finsupp.linearCombination R (e ∘ n) (a₁ - a₂) = 0 := by simp [heq]
    have hle := (hineq (a₁ - a₂)).1; rw [h0, norm_zero] at hle
    have hnorm0 : ‖Finsupp.linearCombination R e (a₁ - a₂)‖ = 0 := by
      by_contra hne
      have hpos : 0 < c * ‖Finsupp.linearCombination R e (a₁ - a₂)‖ :=
        mul_pos hc (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))
      linarith
    rwa [map_sub, norm_eq_zero, sub_eq_zero] at hnorm0
  have hcomap_eq : ∀ b : ℕ →₀ R, (b.support : Set ℕ) ⊆ Set.range n →
      Finsupp.linearCombination R (e ∘ n) (b.comapDomain n hn.injective.injOn) =
        Finsupp.linearCombination R e b := fun b hb ↦ by
    rw [Finsupp.linearCombination_comp (R := R) (v := ⇑e) n, LinearMap.comp_apply,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_comapDomain n hn.injective b hb]
  let chooseUniv (x : basisSpanSet R e Set.univ) : ℕ →₀ R :=
    Classical.choose ((mem_basisSpanSet_iff_exists_finsupp R e Set.univ).mp x.2)
  have hchooseUniv (x : basisSpanSet R e Set.univ) :
      Finsupp.linearCombination R e (chooseUniv x) = x.1 :=
    (Classical.choose_spec ((mem_basisSpanSet_iff_exists_finsupp R e Set.univ).mp x.2)).2
  let chooseRange (y : basisSpanSet R e (Set.range n)) : ℕ →₀ R :=
    Classical.choose ((mem_basisSpanSet_iff_exists_finsupp R e (Set.range n)).mp y.2)
  have hchooseRange (y : basisSpanSet R e (Set.range n)) :=
    Classical.choose_spec ((mem_basisSpanSet_iff_exists_finsupp R e (Set.range n)).mp y.2)
  let toFun : basisSpanSet R e Set.univ → basisSpanSet R e (Set.range n) :=
    fun x ↦ ⟨Finsupp.linearCombination R (e ∘ n) (chooseUniv x), hmem_range _⟩
  let invFun : basisSpanSet R e (Set.range n) → basisSpanSet R e Set.univ := fun y ↦
    ⟨Finsupp.linearCombination R e ((chooseRange y).comapDomain n hn.injective.injOn),
      (mem_basisSpanSet_iff_exists_finsupp R e Set.univ).mpr ⟨_, Set.subset_univ _, rfl⟩⟩
  let Φ : basisSpanSet R e Set.univ ≃ basisSpanSet R e (Set.range n) :=
    { toFun := toFun, invFun := invFun,
      left_inv := fun x ↦ Subtype.ext <| by
        rw [← hchooseUniv x]
        exact hwd_bwd _ _ ((hcomap_eq _ (hchooseRange (toFun x)).1).trans
          (hchooseRange (toFun x)).2)
      right_inv := fun y ↦ Subtype.ext <|
        (hwd_fwd _ _ (hchooseUniv (invFun y))).trans
          ((hcomap_eq _ (hchooseRange y).1).trans (hchooseRange y).2) }
  have hdist : ∀ x₁ x₂ : basisSpanSet R e Set.univ,
      c * dist x₁ x₂ ≤ dist (Φ x₁) (Φ x₂) ∧ dist (Φ x₁) (Φ x₂) ≤ C * dist x₁ x₂ := by
    intro x₁ x₂
    have h1 : dist x₁ x₂ = ‖Finsupp.linearCombination R e (chooseUniv x₁ - chooseUniv x₂)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, map_sub, hchooseUniv x₁, hchooseUniv x₂]
    have h2 : dist (Φ x₁) (Φ x₂) =
        ‖Finsupp.linearCombination R (e ∘ n) (chooseUniv x₁ - chooseUniv x₂)‖ := by
      rw [Subtype.dist_eq, dist_eq_norm, map_sub]; rfl
    rw [h1, h2]; exact hineq (chooseUniv x₁ - chooseUniv x₂)
  let K₁ : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
  let K₂ : ℝ≥0 := ⟨C, hC.le⟩
  have hbi : BiLipschitzWith K₁ K₂ Φ := by
    rw [biLipschitzWith_iff_dist]; intro x₁ x₂; have h := hdist x₁ x₂
    refine ⟨?_, h.2⟩
    change dist x₁ x₂ ≤ c⁻¹ * dist (Φ x₁) (Φ x₂)
    rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h.1
  exact ⟨Φ, isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr ⟨K₁, K₂, hbi⟩,
    isBiLipschitzEmbeddingMap_iff_exists_biLipschitzWith.mpr
      ⟨K₂, K₁, Equiv.biLipschitzWith_symm hbi⟩⟩

end Subsymmetric

/-! ### Schauder-Basis Embeddability Spaces and Relation `<` -/

section SchauderSpaces

/-- Ambient product space of tuples `(κ, ω, A, φ)` over `basisSpanSet R e Set.univ`. -/
abbrev SchauderAmbient (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) :=
  Modulus × Modulus × Finset ℕ × (basisSpanSet R e Set.univ → E)

/-- The space $\Theta(R, (e_n), E)$ of quadruples `(κ, ω, A, φ)` satisfying the two-sided
modulus inequality on distinct vectors in `basisSpanSet R e A`. -/
def schauderTheta (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] : Set (SchauderAmbient R e E) :=
  {q | ∀ (x y : basisSpanSet R e Set.univ),
    x.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) → y.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) →
    ∀ hne : x ≠ y,
      q.1.1 (Scale.floor (dist x y) (dist_pos.mpr hne)) ≤
          ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ∧
        ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ≤
          q.2.1.1 (Scale.ceil (dist x y) (dist_pos.mpr hne))}

/-- Definitional unfolding of `schauderTheta`. -/
theorem schauderTheta_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    schauderTheta R e E =
      {q : SchauderAmbient R e E | ∀ (x y : basisSpanSet R e Set.univ),
        x.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) → y.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) →
        ∀ hne : x ≠ y,
          q.1.1 (Scale.floor (dist x y) (dist_pos.mpr hne)) ≤
              ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ∧
            ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ≤
              q.2.1.1 (Scale.ceil (dist x y) (dist_pos.mpr hne))} := rfl
theorem mem_schauderTheta_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q : SchauderAmbient R e E} :
    q ∈ schauderTheta R e E ↔
      ∀ (x y : basisSpanSet R e Set.univ),
        x.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) → y.1 ∈ basisSpanSet R e (q.2.2.1 : Set ℕ) →
        ∀ hne : x ≠ y,
          q.1.1 (Scale.floor (dist x y) (dist_pos.mpr hne)) ≤
              ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ∧
            ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ≤
              q.2.1.1 (Scale.ceil (dist x y) (dist_pos.mpr hne)) := Iff.rfl

/-- The coarse Schauder-basis embeddability space $\mathcal{Coa}(R, (e_n), E)$. -/
def schauderCoa (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] : Set (SchauderAmbient R e E) :=
  {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ coarseModuli}
/-- Definitional unfolding of `schauderCoa`. -/
theorem schauderCoa_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    schauderCoa R e E = {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ coarseModuli} := rfl
theorem mem_schauderCoa_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q : SchauderAmbient R e E} :
    q ∈ schauderCoa R e E ↔ q ∈ schauderTheta R e E ∧ (q.1, q.2.1) ∈ coarseModuli := Iff.rfl

/-- The uniform Schauder-basis embeddability space $\mathcal{Uni}(R, (e_n), E)$. -/
def schauderUni (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] : Set (SchauderAmbient R e E) :=
  {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ uniformModuli}
/-- Definitional unfolding of `schauderUni`. -/
theorem schauderUni_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    schauderUni R e E = {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ uniformModuli} := rfl
theorem mem_schauderUni_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q : SchauderAmbient R e E} :
    q ∈ schauderUni R e E ↔ q ∈ schauderTheta R e E ∧ (q.1, q.2.1) ∈ uniformModuli := Iff.rfl

/-- The bi-Lipschitz Schauder-basis embeddability space $\mathcal{Lip}(R, (e_n), E)$. -/
def schauderLip (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] : Set (SchauderAmbient R e E) :=
  {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ lipschitzModuli}
/-- Definitional unfolding of `schauderLip`. -/
theorem schauderLip_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    schauderLip R e E = {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ lipschitzModuli} := rfl
theorem mem_schauderLip_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q : SchauderAmbient R e E} :
    q ∈ schauderLip R e E ↔ q ∈ schauderTheta R e E ∧ (q.1, q.2.1) ∈ lipschitzModuli := Iff.rfl

/-- The end-extension relation `<` on `SchauderAmbient R e E`. -/
def SchauderRel (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) (q q' : SchauderAmbient R e E) : Prop :=
  q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ Finset.IsEndExt q.2.2.1 q'.2.2.1 ∧
    ∀ x : basisSpanSet R e Set.univ, x.1 ∈ basisSpanSet R e (q'.2.2.1 : Set ℕ) →
      q.2.2.2 x = q'.2.2.2 x
/-- Definitional unfolding of `SchauderRel`. -/
theorem schauderRel_def (R : Type*) [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) (q q' : SchauderAmbient R e E) :
    SchauderRel R e E q q' =
      (q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ Finset.IsEndExt q.2.2.1 q'.2.2.1 ∧
        ∀ x : basisSpanSet R e Set.univ, x.1 ∈ basisSpanSet R e (q'.2.2.1 : Set ℕ) →
          q.2.2.2 x = q'.2.2.2 x) := rfl
theorem schauderRel_iff {R : Type*} [Ring R] {X : Type*} [AddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} {q q' : SchauderAmbient R e E} :
    SchauderRel R e E q q' ↔
      q.1 = q'.1 ∧ q.2.1 = q'.2.1 ∧ Finset.IsEndExt q.2.2.1 q'.2.2.1 ∧
        ∀ x : basisSpanSet R e Set.univ, x.1 ∈ basisSpanSet R e (q'.2.2.1 : Set ℕ) →
          q.2.2.2 x = q'.2.2.2 x := Iff.rfl

/-- Restriction of `SchauderRel R e E` to `schauderCoa R e E`. -/
def schauderCoaRel (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderCoa R e E) : Prop :=
  SchauderRel R e E q.1 q'.1
/-- Definitional unfolding of `schauderCoaRel`. -/
theorem schauderCoaRel_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderCoa R e E) :
    schauderCoaRel R e E q q' = SchauderRel R e E q.1 q'.1 := rfl
@[simp, grind =]
theorem schauderCoaRel_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q q' : schauderCoa R e E} :
    schauderCoaRel R e E q q' ↔ SchauderRel R e E q.1 q'.1 := Iff.rfl

/-- Restriction of `SchauderRel R e E` to `schauderUni R e E`. -/
def schauderUniRel (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderUni R e E) : Prop :=
  SchauderRel R e E q.1 q'.1
/-- Definitional unfolding of `schauderUniRel`. -/
theorem schauderUniRel_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderUni R e E) :
    schauderUniRel R e E q q' = SchauderRel R e E q.1 q'.1 := rfl
@[simp, grind =]
theorem schauderUniRel_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q q' : schauderUni R e E} :
    schauderUniRel R e E q q' ↔ SchauderRel R e E q.1 q'.1 := Iff.rfl

/-- Restriction of `SchauderRel R e E` to `schauderLip R e E`. -/
def schauderLipRel (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderLip R e E) : Prop :=
  SchauderRel R e E q.1 q'.1
/-- Definitional unfolding of `schauderLipRel`. -/
theorem schauderLipRel_def (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] (q q' : schauderLip R e E) :
    schauderLipRel R e E q q' = SchauderRel R e E q.1 q'.1 := rfl
@[simp, grind =]
theorem schauderLipRel_iff {R : Type*} [Ring R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [PseudoMetricSpace E] {q q' : schauderLip R e E} :
    schauderLipRel R e E q q' ↔ SchauderRel R e E q.1 q'.1 := Iff.rfl

end SchauderSpaces

/-! ### Characterization of Ill-Foundedness -/

section Lemma24

private lemma not_wellFounded_schauderRel_of_exists {R : Type*} [Ring R] {X : Type*}
    [NormedAddCommGroup X] [Module R X] {e : ℕ → X} {E : Type*} [PseudoMetricSpace E]
    (M : Set (Modulus × Modulus)) {n : ℕ → ℕ} (hn : StrictMono n)
    {φ : basisSpanSet R e (Set.range n) → E}
    (hφ : (compressionModulus φ, expansionModulus φ) ∈ M) :
    ¬ WellFounded (fun q q' : {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} ↦
      SchauderRel R e E q.1 q'.1) := by
  classical
  let ψ : basisSpanSet R e Set.univ → E := fun x ↦
    if hx : x.1 ∈ basisSpanSet R e (Set.range n) then φ ⟨x.1, hx⟩
    else φ ⟨0, zero_mem_basisSpanSet R e (Set.range n)⟩
  let A : ℕ → Finset ℕ := fun k ↦ (Finset.range k).image n
  have hA_sub : ∀ k : ℕ, (A k : Set ℕ) ⊆ Set.range n := fun k j hj ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hj)
    exact Set.mem_range_self i
  have hA_ext : ∀ k : ℕ, Finset.IsEndExt (A (k + 1)) (A k) := fun k ↦ by
    refine ⟨n k, fun b hb ↦ ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hb
      exact hn (Finset.mem_range.mp hi)
    · simp [A, Finset.range_add_one]
  have hq_mem : ∀ k : ℕ, (compressionModulus φ, expansionModulus φ, A k, ψ) ∈
      {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} := fun k ↦ by
    refine ⟨?_, hφ⟩
    rw [mem_schauderTheta_iff]
    intro x y hx hy hne
    have hsub := basisSpanSet_mono R e (hA_sub k)
    have hx' : x.1 ∈ basisSpanSet R e (Set.range n) := hsub hx
    have hy' : y.1 ∈ basisSpanSet R e (Set.range n) := hsub hy
    let x' : basisSpanSet R e (Set.range n) := ⟨x.1, hx'⟩
    let y' : basisSpanSet R e (Set.range n) := ⟨y.1, hy'⟩
    have hne' : x' ≠ y' := fun h ↦
      hne (Subtype.ext (congrArg (Subtype.val : basisSpanSet R e (Set.range n) → X) h))
    have hdist : dist x y = dist x' y' := rfl
    have hψx : ψ x = φ x' := dite_eq_left hx'
    have hψy : ψ y = φ y' := dite_eq_left hy'
    simpa only [hdist, hψx, hψy] using compressionModulus_le_dist_le_expansionModulus φ hne'
  let q : ℕ → {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} := fun k ↦ ⟨_, hq_mem k⟩
  rw [wellFounded_iff_isEmpty_descending_chain]
  exact not_isEmpty_iff.mpr ⟨⟨q, fun k ↦ ⟨rfl, rfl, hA_ext k, fun _ _ ↦ rfl⟩⟩⟩

private lemma exists_of_not_wellFounded_schauderRel {R : Type*} [Ring R] {X : Type*}
    [NormedAddCommGroup X] [Module R X] {e : ℕ → X} {E : Type*} [PseudoMetricSpace E]
    (M : Set (Modulus × Modulus))
    (hnwf : ¬ WellFounded (fun q q' : {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} ↦
      SchauderRel R e E q.1 q'.1)) :
    ∃ (n : ℕ → ℕ), StrictMono n ∧ ∃ (φ : basisSpanSet R e (Set.range n) → E)
      (κ ωm : Modulus), (κ, ωm) ∈ M ∧
        (∀ r : Scale, κ.1 r ≤ (compressionModulus φ).1 r) ∧
        (∀ r : Scale, (expansionModulus φ).1 r ≤ ωm.1 r) := by
  classical
  rw [wellFounded_iff_isEmpty_descending_chain, not_isEmpty_iff] at hnwf
  obtain ⟨q, hdesc⟩ := hnwf
  have hrel : ∀ k : ℕ, SchauderRel R e E (q (k + 1)).1 (q k).1 := hdesc
  let κ : Modulus := (q 0).1.1
  let ωm : Modulus := (q 0).1.2.1
  have hmod : (κ, ωm) ∈ M := (q 0).2.2
  have hκ_eq : ∀ k : ℕ, (q k).1.1 = κ := fun k ↦ by
    induction k with | zero => rfl | succ k ih => exact ((schauderRel_iff.mp (hrel k)).1).trans ih
  have hω_eq : ∀ k : ℕ, (q k).1.2.1 = ωm := fun k ↦ by
    induction k with | zero => rfl | succ k ih => exact ((schauderRel_iff.mp (hrel k)).2.1).trans ih
  let A : ℕ → Finset ℕ := fun k ↦ (q k).1.2.2.1
  have hA_ext : ∀ k : ℕ, Finset.IsEndExt (A (k + 1)) (A k) :=
    fun k ↦ (schauderRel_iff.mp (hrel k)).2.2.1
  have hA_mono : Monotone A := monotone_nat_of_le_succ fun k ↦ Finset.subset_of_isEndExt (hA_ext k)
  let S : Set ℕ := ⋃ k : ℕ, (A k : Set ℕ)
  have hS_inf : S.Infinite := by
    let m : ℕ → ℕ := fun k ↦ Classical.choose ((Finset.isEndExt_iff _ _).mp (hA_ext k))
    have hm_spec : ∀ k : ℕ, (∀ b ∈ A k, b < m k) ∧ A (k + 1) = insert (m k) (A k) :=
      fun k ↦ Classical.choose_spec ((Finset.isEndExt_iff _ _).mp (hA_ext k))
    have hm_mem_A : ∀ k : ℕ, m k ∈ A (k + 1) := fun k ↦ by
      rw [(hm_spec k).2]; exact Finset.mem_insert_self _ _
    have hm_mono : StrictMono m := strictMono_nat_of_lt_succ fun k ↦
      (hm_spec (k + 1)).1 (m k) (hm_mem_A k)
    exact (Set.infinite_range_of_injective hm_mono.injective).mono
      (Set.range_subset_iff.mpr fun k ↦ Set.mem_iUnion.mpr ⟨k + 1, hm_mem_A k⟩)
  let n : ℕ → ℕ := Nat.nth (· ∈ S)
  have hn_mono : StrictMono n := Nat.nth_strictMono hS_inf
  have hn_range : Set.range n = S := Nat.range_nth_of_infinite hS_inf
  have hS_union : ∀ x ∈ basisSpanSet R e (Set.range n),
      ∃ k : ℕ, x ∈ basisSpanSet R e (A k : Set ℕ) := by
    intro x hx
    rw [hn_range] at hx
    obtain ⟨a, ha_supp, rfl⟩ := (mem_basisSpanSet_iff_exists_finsupp R e S).mp hx
    have hidx : ∀ i ∈ a.support, ∃ k : ℕ, i ∈ A k := fun i hi ↦
      Set.mem_iUnion.mp (ha_supp (Finset.mem_coe.mpr hi))
    choose k_of hk_of using hidx
    let K : ℕ := a.support.sup (fun i ↦ if hi : i ∈ a.support then k_of i hi else 0)
    refine ⟨K, (mem_basisSpanSet_iff_exists_finsupp R e (A K : Set ℕ)).mpr ⟨a, ?_, rfl⟩⟩
    intro i hi
    have hi' : i ∈ a.support := Finset.mem_coe.mp hi
    have hsup : (if hi : i ∈ a.support then k_of i hi else 0) ≤ K :=
      Finset.le_sup (f := fun j ↦ if hj : j ∈ a.support then k_of j hj else 0) hi'
    rw [dite_eq_left hi'] at hsup
    exact Finset.mem_coe.mpr (hA_mono hsup (hk_of i hi'))
  have hagree : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → ∀ x : basisSpanSet R e Set.univ,
      x.1 ∈ basisSpanSet R e (A k₁ : Set ℕ) →
        (q k₂).1.2.2.2 x = (q k₁).1.2.2.2 x := by
    intro k₁ k₂ hle x hx
    induction hle with
    | refl => rfl
    | @step m hm ih =>
      exact ((schauderRel_iff.mp (hrel m)).2.2.2 x
        (basisSpanSet_mono R e (hA_mono hm) hx)).trans ih
  let φ : basisSpanSet R e (Set.range n) → E := fun x ↦
    let k := Classical.choose (hS_union x.1 x.2)
    (q k).1.2.2.2 ⟨x.1, basisSpanSet_mono R e (Set.subset_univ _) x.2⟩
  have hφ_eq : ∀ (x : basisSpanSet R e (Set.range n)) (k : ℕ),
      x.1 ∈ basisSpanSet R e (A k : Set ℕ) →
        φ x = (q k).1.2.2.2 ⟨x.1, basisSpanSet_mono R e (Set.subset_univ _) x.2⟩ := by
    intro x k hx
    let k₀ := Classical.choose (hS_union x.1 x.2)
    have hk₀ := Classical.choose_spec (hS_union x.1 x.2)
    exact (hagree (le_max_left k₀ k) _ hk₀).symm.trans (hagree (le_max_right k₀ k) _ hx)
  have hpair : ∀ {x y : basisSpanSet R e (Set.range n)} (hne : x ≠ y),
      κ.1 (Scale.floor (dist x y) (dist_pos.mpr hne)) ≤ ENNReal.ofReal (dist (φ x) (φ y)) ∧
        ENNReal.ofReal (dist (φ x) (φ y)) ≤
          ωm.1 (Scale.ceil (dist x y) (dist_pos.mpr hne)) := by
    intro x y hne
    obtain ⟨k₁, hk₁⟩ := hS_union x.1 x.2
    obtain ⟨k₂, hk₂⟩ := hS_union y.1 y.2
    let K := max k₁ k₂
    have hxK := basisSpanSet_mono R e (hA_mono (le_max_left k₁ k₂)) hk₁
    have hyK := basisSpanSet_mono R e (hA_mono (le_max_right k₁ k₂)) hk₂
    let x' : basisSpanSet R e Set.univ := ⟨x.1, basisSpanSet_mono R e (Set.subset_univ _) x.2⟩
    let y' : basisSpanSet R e Set.univ := ⟨y.1, basisSpanSet_mono R e (Set.subset_univ _) y.2⟩
    have hne' : x' ≠ y' := fun h ↦
      hne (Subtype.ext (congrArg (Subtype.val : basisSpanSet R e Set.univ → X) h))
    have htheta := mem_schauderTheta_iff.mp (q K).2.1 x' y' hxK hyK hne'
    rw [hκ_eq K, hω_eq K, ← hφ_eq x K hxK, ← hφ_eq y K hyK] at htheta
    exact htheta
  refine ⟨n, hn_mono, φ, κ, ωm, hmod, fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [le_compressionModulus_iff]; intro x y hxy
    have hne : x ≠ y := dist_pos.mp (r.pos.trans_le hxy)
    exact (κ.mono ((Scale.le_floor_iff _).mpr hxy)).trans (hpair hne).1
  · rw [expansionModulus_le_iff]; intro x y hxy
    by_cases hne : x = y
    · subst hne; simp
    · exact (hpair hne).2.trans (ωm.mono ((Scale.ceil_le_iff _).mpr hxy))

/-- Ill-foundedness of `<` on `schauderCoa R e E` is equivalent to the existence of a subsequence
`(e (n k))` whose `R`-span coarsely embeds into `E`. -/
theorem not_wellFounded_schauderCoaRel_iff (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X]
    [Module R X] (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    ¬ WellFounded (schauderCoaRel R e E) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ φ : basisSpanSet R e (Set.range n) → E,
        IsCoarseEmbeddingMap φ :=
  ⟨fun hnwf ↦ let ⟨n, hn, φ, _, _, hmod, hκ, hω⟩ :=
      exists_of_not_wellFounded_schauderRel coarseModuli hnwf
    ⟨n, hn, φ, isCoarseEmbeddingMap_of_modulus_bounds hmod hκ hω⟩,
  fun ⟨_, hn, _, hφ⟩ ↦ not_wellFounded_schauderRel_of_exists coarseModuli hn hφ⟩

/-- Ill-foundedness of `<` on `schauderUni R e E` is equivalent to the existence of a subsequence
`(e (n k))` whose `R`-span uniformly embeds into `E`. -/
theorem not_wellFounded_schauderUniRel_iff (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X]
    [Module R X] (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    ¬ WellFounded (schauderUniRel R e E) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ φ : basisSpanSet R e (Set.range n) → E,
        IsUniformEmbeddingMap φ :=
  ⟨fun hnwf ↦ let ⟨n, hn, φ, _, _, hmod, hκ, hω⟩ :=
      exists_of_not_wellFounded_schauderRel uniformModuli hnwf
    ⟨n, hn, φ, isUniformEmbeddingMap_of_modulus_bounds hmod hκ hω⟩,
  fun ⟨_, hn, _, hφ⟩ ↦ not_wellFounded_schauderRel_of_exists uniformModuli hn hφ⟩

/-- Ill-foundedness of `<` on `schauderLip R e E` is equivalent to the existence of a subsequence
`(e (n k))` whose `R`-span bi-Lipschitz embeds into `E`. -/
theorem not_wellFounded_schauderLipRel_iff (R : Type*) [Ring R] {X : Type*} [NormedAddCommGroup X]
    [Module R X] (e : ℕ → X) (E : Type*) [PseudoMetricSpace E] :
    ¬ WellFounded (schauderLipRel R e E) ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ φ : basisSpanSet R e (Set.range n) → E,
        IsBiLipschitzEmbeddingMap φ :=
  ⟨fun hnwf ↦ let ⟨n, hn, φ, _, _, hmod, hκ, hω⟩ :=
      exists_of_not_wellFounded_schauderRel lipschitzModuli hnwf
    ⟨n, hn, φ, isBiLipschitzEmbeddingMap_of_modulus_bounds hmod hκ hω⟩,
  fun ⟨_, hn, _, hφ⟩ ↦ not_wellFounded_schauderRel_of_exists lipschitzModuli hn hφ⟩

end Lemma24

/-! ### Countable-Rank Dichotomies for Subsymmetric Schauder Bases -/

section Theorem25

private lemma rank_schauderRel_lt_omega_one_of_measurableSet
    {R : Type*} [Ring R] [Countable R] {X : Type*} [NormedAddCommGroup X] [Module R X]
    {e : ℕ → X} {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E]
    {M : Set (Modulus × Modulus)} (hM : MeasurableSet M)
    (hwf : WellFounded (fun q q' : {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} ↦
      SchauderRel R e E q.1 q'.1)) :
    (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  let : TopologicalSpace (Finset ℕ) := ⊥
  have : DiscreteTopology (Finset ℕ) := ⟨rfl⟩
  let : MeasurableSpace (Finset ℕ) := borel (Finset ℕ)
  have : BorelSpace (Finset ℕ) := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : Countable (basisSpanSet R e Set.univ) :=
    (countable_basisSpanSet R e Set.univ).to_subtype
  have : SecondCountableTopology (Finset ℕ) := inferInstance
  have : SecondCountableTopology (basisSpanSet R e Set.univ → E) := inferInstance
  have : SecondCountableTopology (SchauderAmbient R e E) := inferInstance
  have : BorelSpace (SchauderAmbient R e E) := inferInstance
  have : BorelSpace (SchauderAmbient R e E × SchauderAmbient R e E) := inferInstance
  let evalFn : (basisSpanSet R e Set.univ) → SchauderAmbient R e E → E := fun z q ↦ q.2.2.2 z
  have hevalCont : ∀ z, Continuous (evalFn z) := fun z ↦
    (continuous_apply z).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have htheta_closed : IsClosed (schauderTheta R e E) := by
    have heq : schauderTheta R e E =
        ⋂ (A₀ : Finset ℕ) (x : basisSpanSet R e Set.univ) (y : basisSpanSet R e Set.univ)
          (_ : x.1 ∈ basisSpanSet R e (A₀ : Set ℕ)) (_ : y.1 ∈ basisSpanSet R e (A₀ : Set ℕ))
          (hne : x ≠ y),
          {q : SchauderAmbient R e E | q.2.2.1 ≠ A₀} ∪
            ({q : SchauderAmbient R e E |
                q.1.1 (Scale.floor (dist x y) (dist_pos.mpr hne)) ≤
                  ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y))} ∩
              {q : SchauderAmbient R e E |
                ENNReal.ofReal (dist (q.2.2.2 x) (q.2.2.2 y)) ≤
                  q.2.1.1 (Scale.ceil (dist x y) (dist_pos.mpr hne))}) := by
      ext q
      simp only [mem_schauderTheta_iff, Set.mem_iInter, Set.mem_union, Set.mem_inter_iff,
        Set.mem_ofPred_eq, ne_eq]
      exact ⟨fun hq A₀ x y hx hy hne ↦
          if hA : q.2.2.1 = A₀ then Or.inr (hq x y (hA ▸ hx) (hA ▸ hy) hne) else Or.inl hA,
        fun hq x y hx hy hne ↦ (hq q.2.2.1 x y hx hy hne).resolve_left (not_not.mpr rfl)⟩
    rw [heq]
    refine isClosed_iInter fun A₀ ↦ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun hne ↦ ?_
    refine IsClosed.union
      ((isClosed_discrete ({A₀}ᶜ : Set (Finset ℕ))).preimage
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))
      (IsClosed.inter
        (isClosed_le ((continuous_eval_modulus _).comp continuous_fst)
          (ENNReal.continuous_ofReal.comp ((hevalCont x).dist (hevalCont y))))
        (isClosed_le
          (ENNReal.continuous_ofReal.comp ((hevalCont x).dist (hevalCont y)))
          ((continuous_eval_modulus _).comp (continuous_fst.comp continuous_snd))))
  have hS_eq : {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} =
      schauderTheta R e E ∩ {q : SchauderAmbient R e E | (q.1, q.2.1) ∈ M} := by ext; simp
  have hS_meas : MeasurableSet {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} := by
    rw [hS_eq]
    exact htheta_closed.measurableSet.inter
      (hM.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).measurable)
  have hrel_closed :
      IsClosed {p : SchauderAmbient R e E × SchauderAmbient R e E |
        SchauderRel R e E p.1 p.2} := by
    have heq : {p : SchauderAmbient R e E × SchauderAmbient R e E |
        SchauderRel R e E p.1 p.2} =
        {p | p.1.1 = p.2.1} ∩ {p | p.1.2.1 = p.2.2.1} ∩
          {p | Finset.IsEndExt p.1.2.2.1 p.2.2.2.1} ∩
          ⋂ (A' : Finset ℕ) (x : basisSpanSet R e Set.univ)
            (_ : x.1 ∈ basisSpanSet R e (A' : Set ℕ)),
            {p : SchauderAmbient R e E × SchauderAmbient R e E |
              p.2.2.2.1 ≠ A' ∨ p.1.2.2.2 x = p.2.2.2.2 x} := by
      ext p
      simp only [Set.mem_ofPred_eq, schauderRel_iff, Set.mem_inter_iff, Set.mem_iInter, ne_eq]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨⟨⟨h1, h2⟩, h3⟩, fun A' x hx ↦
          if hA : p.2.2.2.1 = A' then Or.inr (h4 x (hA ▸ hx)) else Or.inl hA⟩,
        fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ ↦
          ⟨h1, h2, h3, fun x hx ↦ (h4 p.2.2.2.1 x hx).resolve_left (not_not.mpr rfl)⟩⟩
    rw [heq]
    refine (((isClosed_eq (continuous_fst.comp continuous_fst)
        (continuous_fst.comp continuous_snd)).inter
      (isClosed_eq (continuous_fst.comp (continuous_snd.comp continuous_fst))
        (continuous_fst.comp (continuous_snd.comp continuous_snd)))).inter
      ((isClosed_discrete {r : Finset ℕ × Finset ℕ | Finset.IsEndExt r.1 r.2}).preimage
        ((continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk
          (continuous_fst.comp
            (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).inter
      (isClosed_iInter fun A' ↦ isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ ?_)
    have h1 : IsClosed {p : SchauderAmbient R e E × SchauderAmbient R e E | p.2.2.2.1 ≠ A'} :=
      (isClosed_discrete ({A'}ᶜ : Set (Finset ℕ))).preimage
        (continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have h2 : IsClosed {p : SchauderAmbient R e E × SchauderAmbient R e E |
        p.1.2.2.2 x = p.2.2.2.2 x} :=
      isClosed_eq ((hevalCont x).comp continuous_fst) ((hevalCont x).comp continuous_snd)
    simpa only [Set.union_def, Set.mem_ofPred_eq] using h1.union h2
  have hS_std : StandardBorelSpace {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} :=
    hS_meas.standardBorel
  have hrel_meas :
      MeasurableSet {p : {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} ×
        {q ∈ schauderTheta R e E | (q.1, q.2.1) ∈ M} | SchauderRel R e E p.1.1 p.2.1} :=
    hrel_closed.measurableSet.preimage (measurable_subtype_coe.prodMap measurable_subtype_coe)
  obtain ⟨γ, hγ, hbound⟩ :=
    StandardBorelSpace.exists_wellFoundedRank_lt_omega_one_of_measurableSet hwf hrel_meas
  exact (Ordinal.iSup_le fun q ↦ Order.succ_le_of_lt (hbound q)).trans_lt hγ

/-- For a subsymmetric Schauder basis `e` of a real normed space `X`, a countable ring `R`
compatible with `ℝ` and `X`, and a Polish metric space `E`, either `basisSpanSet R e Set.univ`
coarsely embeds into `E` or the coarse Schauder rank is countable. -/
theorem exists_isCoarseEmbeddingMap_basisSpan_or_rank_lt_omega_one
    {R : Type*} [CommRing R] [Countable R] [Algebra R ℝ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module R X] [IsScalarTower R ℝ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : basisSpanSet R e Set.univ → E, IsCoarseEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderCoaRel R e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  by_cases hwf : WellFounded (schauderCoaRel R e E)
  · exact Or.inr
      ⟨hwf, rank_schauderRel_lt_omega_one_of_measurableSet measurableSet_coarseModuli hwf⟩
  · obtain ⟨n, hn, φ, hφ⟩ := (not_wellFounded_schauderCoaRel_iff R e E).mp hwf
    obtain ⟨Φ, hΦ, _⟩ := he.exists_biLipschitz_subsequence (R := R) hn
    exact Or.inl ⟨φ ∘ Φ, hφ.comp hΦ.isCoarseEmbeddingMap⟩

/-- For a subsymmetric Schauder basis `e` of a real normed space `X`, a countable ring `R`
compatible with `ℝ` and `X`, and a Polish metric space `E`, either `basisSpanSet R e Set.univ`
uniformly embeds into `E` or the uniform Schauder rank is countable. -/
theorem exists_isUniformEmbeddingMap_basisSpan_or_rank_lt_omega_one
    {R : Type*} [CommRing R] [Countable R] [Algebra R ℝ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module R X] [IsScalarTower R ℝ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : basisSpanSet R e Set.univ → E, IsUniformEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderUniRel R e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  by_cases hwf : WellFounded (schauderUniRel R e E)
  · exact Or.inr
      ⟨hwf, rank_schauderRel_lt_omega_one_of_measurableSet measurableSet_uniformModuli hwf⟩
  · obtain ⟨n, hn, φ, hφ⟩ := (not_wellFounded_schauderUniRel_iff R e E).mp hwf
    obtain ⟨Φ, hΦ, _⟩ := he.exists_biLipschitz_subsequence (R := R) hn
    exact Or.inl ⟨φ ∘ Φ, hφ.comp hΦ.isUniformEmbeddingMap⟩

/-- For a subsymmetric Schauder basis `e` of a real normed space `X`, a countable ring `R`
compatible with `ℝ` and `X`, and a Polish metric space `E`, either `basisSpanSet R e Set.univ`
bi-Lipschitz embeds into `E` or the bi-Lipschitz Schauder rank is countable. -/
theorem exists_isBiLipschitzEmbeddingMap_basisSpan_or_rank_lt_omega_one
    {R : Type*} [CommRing R] [Countable R] [Algebra R ℝ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module R X] [IsScalarTower R ℝ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : basisSpanSet R e Set.univ → E, IsBiLipschitzEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderLipRel R e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  by_cases hwf : WellFounded (schauderLipRel R e E)
  · exact Or.inr
      ⟨hwf, rank_schauderRel_lt_omega_one_of_measurableSet measurableSet_lipschitzModuli hwf⟩
  · obtain ⟨n, hn, φ, hφ⟩ := (not_wellFounded_schauderLipRel_iff R e E).mp hwf
    obtain ⟨Φ, hΦ, _⟩ := he.exists_biLipschitz_subsequence (R := R) hn
    exact Or.inl ⟨φ ∘ Φ, hφ.comp hΦ⟩

end Theorem25

/-! ### Corollaries for Rational Spans and `C₀(ℕ, ℝ)` -/

section Corollaries

/-- If `e` is a subsymmetric Schauder basis of a real normed space `X` and `E` is a Polish metric
space, then either `X` coarsely embeds into `E` or the coarse `ℚ`-Schauder rank is countable. -/
theorem exists_isCoarseEmbeddingMap_or_rank_schauderCoa_rat_lt_omega_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℚ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : X → E, IsCoarseEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderCoaRel ℚ e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  rcases exists_isCoarseEmbeddingMap_basisSpan_or_rank_lt_omega_one (R := ℚ) (E := E) he with
    ⟨φ, hφ⟩ | ⟨hwf, hrank⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_isCoarseEmbeddingMap_of_dense (dense_basisSpanSet_rat e) hφ
    exact Or.inl ⟨ψ, hψ⟩
  · exact Or.inr ⟨hwf, hrank⟩

/-- If `e` is a subsymmetric Schauder basis of a real normed space `X` and `E` is a Polish metric
space, then either `X` uniformly embeds into `E` or the uniform `ℚ`-Schauder rank is countable. -/
theorem exists_isUniformEmbeddingMap_or_rank_schauderUni_rat_lt_omega_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℚ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : X → E, IsUniformEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderUniRel ℚ e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  rcases exists_isUniformEmbeddingMap_basisSpan_or_rank_lt_omega_one (R := ℚ) (E := E) he with
    ⟨φ, hφ⟩ | ⟨hwf, hrank⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_isUniformEmbeddingMap_of_dense (dense_basisSpanSet_rat e) hφ
    exact Or.inl ⟨ψ, hψ⟩
  · exact Or.inr ⟨hwf, hrank⟩

/-- If `e` is a subsymmetric Schauder basis of a real normed space `X` and `E` is a Polish metric
space, then either `X` bi-Lipschitz embeds into `E` or the bi-Lipschitz `ℚ`-Schauder rank is
countable. -/
theorem exists_isBiLipschitzEmbeddingMap_or_rank_schauderLip_rat_lt_omega_one
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Module ℚ X]
    {e : SchauderBasis ℝ X} (he : IsSubsymmetric e)
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : X → E, IsBiLipschitzEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderLipRel ℚ e E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  rcases exists_isBiLipschitzEmbeddingMap_basisSpan_or_rank_lt_omega_one (R := ℚ) (E := E) he with
    ⟨φ, hφ⟩ | ⟨hwf, hrank⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_isBiLipschitzEmbeddingMap_of_dense (dense_basisSpanSet_rat e) hφ
    exact Or.inl ⟨ψ, hψ⟩
  · exact Or.inr ⟨hwf, hrank⟩

/-- For any Polish metric space `E`, either `C₀(ℕ, ℝ)` coarsely embeds into `E` or the coarse
`ℤ`-Schauder rank `schauderCoaRel ℤ c0SchauderBasis E` is countable. -/
theorem exists_isCoarseEmbeddingMap_c0_or_rank_schauderCoa_int_lt_omega_one
    {E : Type*} [MetricSpace E] [SeparableSpace E] [CompleteSpace E] :
    (∃ φ : C₀(ℕ, ℝ) → E, IsCoarseEmbeddingMap φ) ∨
      ∃ hwf : WellFounded (schauderCoaRel ℤ c0SchauderBasis E),
        (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  rcases exists_isCoarseEmbeddingMap_basisSpan_or_rank_lt_omega_one
      (R := ℤ) (E := E) isSubsymmetric_c0SchauderBasis with ⟨φ, hφ⟩ | ⟨hwf, hrank⟩
  · obtain ⟨ψ, -, hψ⟩ := exists_isCoarseEmbeddingMap_of_coarselyDense (R := 1)
      coarselyDense_basisSpanSet_int_c0 hφ
    exact Or.inl ⟨ψ, hψ⟩
  · exact Or.inr ⟨hwf, hrank⟩

end Corollaries

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Positive ill-foundedness witness: `<` on `schauderCoa ℤ c0SchauderBasis C₀(ℕ, ℝ)` is
ill-founded, witnessed by the identity inclusion of `basisSpanSet ℤ c0SchauderBasis Set.univ`. -/
theorem not_wellFounded_schauderCoaRel_c0_c0 :
    ¬ WellFounded (schauderCoaRel ℤ c0SchauderBasis C₀(ℕ, ℝ)) := by
  rw [not_wellFounded_schauderCoaRel_iff]
  exact ⟨id, strictMono_id, Subtype.val, isCoarseEmbeddingMap_subtypeVal _⟩

/-- Non-degenerate bounded Polish witness: `C₀(ℕ, ℝ)` does not coarsely embed into `[0, 1]`, so
`schauderCoaRel ℤ c0SchauderBasis (Set.Icc (0 : ℝ) 1)` is well-founded of countable rank. -/
theorem exists_wellFounded_schauderCoaRel_c0_Icc_zero_one :
    ∃ hwf : WellFounded (schauderCoaRel ℤ c0SchauderBasis (Set.Icc (0 : ℝ) 1)),
      (⨆ q, Order.succ (@WellFounded.rank _ _ hwf q)) < ω₁ := by
  rcases exists_isCoarseEmbeddingMap_c0_or_rank_schauderCoa_int_lt_omega_one
      (E := Set.Icc (0 : ℝ) 1) with ⟨φ, hφ⟩ | ⟨hwf, hrank⟩
  · exfalso
    obtain ⟨_, hφ_top⟩ := (isCoarseEmbeddingMap_iff φ).mp hφ
    rw [ENNReal.tendsto_nhds_top_iff_nat] at hφ_top
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hφ_top 2)
    let x : C₀(ℕ, ℝ) := ZeroAtInftyContinuousMap.single 0 ((N + 1 : ℕ) : ℝ)
    have hdist_x : (Scale.ofNat (N + 1) (Nat.succ_pos N) : ℝ) ≤ dist x 0 := by
      rw [Scale.coe_ofNat, dist_zero_right, ZeroAtInftyContinuousMap.norm_single,
        Real.norm_of_nonneg (by positivity)]
    have hle_two : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (dist (φ x) (φ 0)) :=
      (hN N le_rfl).le.trans (compressionModulus_le_of_le_dist φ hdist_x)
    have hdist_le_one : dist (φ x) (φ 0) ≤ 1 := by
      rw [Subtype.dist_eq]
      simpa only [sub_zero] using Real.dist_le_of_mem_Icc (φ x).2 (φ 0).2
    have hcontr : (2 : ℝ≥0∞) ≤ 1 :=
      hle_two.trans ((ENNReal.ofReal_le_ofReal hdist_le_one).trans (by simp))
    norm_num at hcontr
  · exact ⟨hwf, hrank⟩

end Witnesses

end Papers.arxiv_2305_13505

end
