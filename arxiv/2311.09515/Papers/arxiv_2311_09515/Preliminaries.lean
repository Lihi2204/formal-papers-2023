module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, María
   Antonia Navascués, "On the range of fractal interpolation functions", arXiv:2311.09515,
   https://arxiv.org/abs/2311.09515v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.AttractorLocalization

/-!
# Preliminaries on Metric-Space IFSs, Suprema of Finite Unions, and Attractor Localization

Formalizes Section 2 of Bogdan Anghelina, Radu Miculescu, and María Antonia Navascués,
*On the range of fractal interpolation functions* (`arXiv:2311.09515`):
1. Minimal Lipschitz constants `lipConst` on pseudometric spaces and their supremum-quotient
   characterization.
2. Lemma 2.1 (`unionsup`): supremum of a finite union of nonempty bounded subsets of $\mathbb{R}$.
3. Definition 2.1 (`fractaldef`) and Proposition 2.1 (`2:picard`): iterated function systems, the
   fractal/Hutchinson operator, contractivity with respect to the Hausdorff–Pompeiu metric, unique
   attractor, and Picard iterate convergence.
4. Theorem 2.1: closed-ball localization of the attractor of a finite hyperbolic IFS.

## Main declarations

- `Papers.arxiv_2311_09515.lipConst`, `Papers.arxiv_2311_09515.lipConst_eq_sSup_div`.
- `Papers.arxiv_2311_09515.sSup_iUnion_eq_sup'`.
- `Papers.arxiv_2311_09515.fractalOperator`,
  `Papers.arxiv_2311_09515.contractingWith_fractalOperator`,
  `Papers.arxiv_2311_09515.existsUnique_attractor`,
  `Papers.arxiv_2311_09515.tendsto_iterate_fractalOperator`.
- `Papers.arxiv_2311_09515.attractor_subset_localization`.

## Source correspondence

- `On_the_range_of_fractal_interpolation_functions.tex`:
  - `unionsup`: `Papers.arxiv_2311_09515.sSup_iUnion_eq_sup'`
  - `fractaldef`: `Papers.arxiv_2311_09515.fractalOperator`
  - `2:picard`: `Papers.arxiv_2311_09515.contractingWith_fractalOperator`,
    `Papers.arxiv_2311_09515.existsUnique_attractor`,
    `Papers.arxiv_2311_09515.tendsto_iterate_fractalOperator`
  - Theorem 2.1: `Papers.arxiv_2311_09515.attractor_subset_localization`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09515

section LipschitzConstant

open Set
open scoped NNReal

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- The minimal nonnegative Lipschitz constant $\mathrm{Lip}(f)$ of a map $f : X \to Y$ between
pseudometric spaces. -/
@[expose] noncomputable def lipConst (f : X → Y) : ℝ :=
  sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y}

/-- Definitional equality for `lipConst`. -/
lemma lipConst_def (f : X → Y) :
    lipConst f = sInf {L : ℝ | 0 ≤ L ∧ ∀ x y : X, dist (f x) (f y) ≤ L * dist x y} :=
  rfl

/-- Nonnegativity of `lipConst f`. -/
lemma lipConst_nonneg (f : X → Y) : 0 ≤ lipConst f :=
  Real.sInf_nonneg fun _ hL ↦ hL.1

/-- If $L \ge 0$ satisfies $\mathrm{dist}(f(x), f(y)) \le L\,\mathrm{dist}(x, y)$ for all
$x, y$, then `lipConst f ≤ L`. -/
lemma lipConst_le_of_dist_le {f : X → Y} {L : ℝ} (hL₀ : 0 ≤ L)
    (hL : ∀ x y : X, dist (f x) (f y) ≤ L * dist x y) :
    lipConst f ≤ L :=
  csInf_le ⟨0, fun _ hM ↦ hM.1⟩ ⟨hL₀, hL⟩

/-- Every Lipschitz map $f$ satisfies $\mathrm{dist}(f(x), f(y)) \le \mathrm{Lip}(f)\,
\mathrm{dist}(x, y)$ for all $x, y$. -/
theorem dist_le_lipConst_mul {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) (x y : X) :
    dist (f x) (f y) ≤ lipConst f * dist x y := by
  have hne : {L : ℝ | 0 ≤ L ∧ ∀ a b : X, dist (f a) (f b) ≤ L * dist a b}.Nonempty :=
    ⟨K, K.coe_nonneg, fun a b ↦ hf.dist_le_mul a b⟩
  by_cases hxy : dist x y = 0
  · have hfx : dist (f x) (f y) = 0 := by
      have h0 := hf.dist_le_mul x y
      rw [hxy, mul_zero] at h0
      exact le_antisymm h0 dist_nonneg
    rw [hfx, hxy, mul_zero]
  · have hpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    rw [← div_le_iff₀ hpos]
    refine le_csInf hne fun L hL ↦ ?_
    rw [div_le_iff₀ hpos]
    exact hL.2 x y

/-- A Lipschitz map $f$ is `LipschitzWith ⟨lipConst f, lipConst_nonneg f⟩ f`. -/
theorem lipschitzWith_lipConst {f : X → Y} {K : ℝ≥0} (hf : LipschitzWith K f) :
    LipschitzWith ⟨lipConst f, lipConst_nonneg f⟩ f :=
  LipschitzWith.of_dist_le_mul (dist_le_lipConst_mul hf)

/-- Supremum-of-difference-quotients formula for `lipConst f` on a nontrivial metric space $X$. -/
theorem lipConst_eq_sSup_div {X' : Type*} [MetricSpace X'] [Nontrivial X'] {f : X' → Y}
    {K : ℝ≥0} (hf : LipschitzWith K f) :
    lipConst f = sSup {r : ℝ | ∃ x y : X', x ≠ y ∧ dist (f x) (f y) / dist x y = r} := by
  set S := {r : ℝ | ∃ x y : X', x ≠ y ∧ dist (f x) (f y) / dist x y = r}
  obtain ⟨x₀, y₀, hne₀⟩ := exists_pair_ne X'
  have hS_ne : S.Nonempty := ⟨dist (f x₀) (f y₀) / dist x₀ y₀, x₀, y₀, hne₀, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨K, ?_⟩
    rintro _ ⟨x, y, hxy, rfl⟩
    rw [div_le_iff₀ (dist_pos.mpr hxy)]
    exact hf.dist_le_mul x y
  refine le_antisymm ?_ ?_
  · refine lipConst_le_of_dist_le (le_csSup_of_le hS_bdd
        ⟨x₀, y₀, hne₀, rfl⟩ (div_nonneg dist_nonneg dist_nonneg)) fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [← div_le_iff₀ (dist_pos.mpr hxy)]
      exact le_csSup hS_bdd ⟨x, y, hxy, rfl⟩
  · refine csSup_le hS_ne ?_
    rintro _ ⟨x, y, hxy, rfl⟩
    rw [div_le_iff₀ (dist_pos.mpr hxy)]
    exact dist_le_lipConst_mul hf x y

end LipschitzConstant

section UnionSupremum

open Set

/-- Supremum of a finite nonempty union of nonempty bounded subsets of $\mathbb{R}$ equals the
maximum of their suprema. -/
theorem sSup_iUnion_eq_sup' {ι : Type*} [Fintype ι] [Nonempty ι] (A : ι → Set ℝ)
    (hne : ∀ i : ι, (A i).Nonempty) (hbdd : ∀ i : ι, BddAbove (A i)) :
    sSup (⋃ i : ι, A i) = Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ sSup (A i) := by
  have hbdd_union : BddAbove (⋃ i : ι, A i) := by
    refine ⟨Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ sSup (A i), ?_⟩
    intro x hx
    rw [mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    exact (le_csSup (hbdd i) hxi).trans
      (Finset.le_sup' (fun j : ι ↦ sSup (A j)) (Finset.mem_univ i))
  refine le_antisymm ?_ ?_
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨x₀, hx₀⟩ := hne i₀
    refine csSup_le ⟨x₀, mem_iUnion.mpr ⟨i₀, hx₀⟩⟩ fun x hx ↦ ?_
    rw [mem_iUnion] at hx
    obtain ⟨i, hxi⟩ := hx
    exact (le_csSup (hbdd i) hxi).trans
      (Finset.le_sup' (fun j : ι ↦ sSup (A j)) (Finset.mem_univ i))
  · rw [Finset.sup'_le_iff]
    intro i _
    exact csSup_le_csSup hbdd_union (hne i) (subset_iUnion A i)

end UnionSupremum

section IteratedFunctionSystems

open Set Filter TopologicalSpace Metric
open scoped NNReal Topology

variable {ι X : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]

/-- The fractal (Hutchinson) operator $F_\mathcal{S}(K) = \bigcup_{i \in \iota} f_i(K)$ on
nonempty compact subsets. -/
@[expose] def fractalOperator (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) : NonemptyCompacts X :=
  Dynamics.hutchinsonOp f hf K

/-- Definitional equality for `fractalOperator`. -/
lemma fractalOperator_def (f : ι → X → X) (hf : ∀ i : ι, Continuous (f i))
    (K : NonemptyCompacts X) :
    fractalOperator f hf K = Dynamics.hutchinsonOp f hf K :=
  rfl

/-- Contractivity of the fractal operator $F_\mathcal{S}$ on `NonemptyCompacts X`. -/
theorem contractingWith_fractalOperator {r : ℝ≥0} {f : ι → X → X}
    (hf : Dynamics.IsHyperbolicIFSWith r f) :
    ContractingWith r (fractalOperator f hf.continuous) :=
  Dynamics.contractingWith_hutchinsonOp hf

variable [CompleteSpace X] [Nonempty X]

/-- Existence and uniqueness of the attractor $\mathcal{A}_\mathcal{S}$ as the fixed point of
$F_\mathcal{S}$. -/
theorem existsUnique_attractor {f : ι → X → X} (hf : Dynamics.IsHyperbolicIFS f) :
    ∃! A : NonemptyCompacts X, fractalOperator f hf.continuous A = A :=
  Dynamics.existsUnique_fixedPoint_hutchinsonOp hf

/-- Picard iterate convergence $\lim_{n\to\infty} F_\mathcal{S}^{[n]}(K) = \mathcal{A}_\mathcal{S}$
in the Hausdorff–Pompeiu metric. -/
theorem tendsto_iterate_fractalOperator {f : ι → X → X} (hf : Dynamics.IsHyperbolicIFS f)
    (K : NonemptyCompacts X) :
    Tendsto (fun n ↦ (fractalOperator f hf.continuous)^[n] K) atTop (𝓝 hf.attractor) :=
  Dynamics.tendsto_iterate_hutchinsonOp hf K

/-- Closed-ball localization of the attractor $\mathcal{A}_\mathcal{S}$ for a finite hyperbolic
IFS with sorted Lipschitz constants $s_0 \le \dots \le s_{m+1} < 1$ (Theorem 2.1). -/
theorem attractor_subset_localization {m : ℕ} {f : Fin (m + 2) → X → X}
    (hf : Dynamics.IsHyperbolicIFS f) {γ : Fin (m + 2) → X} (hfix : ∀ i, f i (γ i) = γ i)
    {s : Fin (m + 2) → ℝ} (hs_nonneg : ∀ i, 0 ≤ s i) (hs_lt : ∀ i, s i < 1)
    (hs_mono : Monotone s) (hlip : ∀ i x y, dist (f i x) (f i y) ≤ s i * dist x y) :
    (hf.attractor : Set X) ⊆ Dynamics.localizationCovering γ s :=
  Dynamics.attractor_subset_localizationCovering hf hfix hs_nonneg hs_lt hs_mono hlip

end IteratedFunctionSystems

end Papers.arxiv_2311_09515
