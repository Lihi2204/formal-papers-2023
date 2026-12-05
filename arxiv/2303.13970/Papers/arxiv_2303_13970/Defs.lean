module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal, Nesar Hossain, "Rough ideal
   convergence of double sequences in intuitionistic fuzzy normed spaces", arXiv:2303.13970
   (v1), https://arxiv.org/abs/2303.13970v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.DoubleSequence.StatisticalIdeal
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Intuitionistic

/-!
# Definitions and Preliminaries for Rough Ideal Convergence in IFNS

This module formalizes the foundational definitions and special-case equivalences of Section 2 and
Section 3 of Mondal and Hossain (`arXiv:2303.13970v1`):

1. **Double-sequence convergence in intuitionistic fuzzy normed spaces**: Pringsheim convergence
   `IfnsPringsheimTendsto`, ideal convergence `IfnsIdealTendsto`, rough Pringsheim convergence
   `IfnsRoughTendsto`, rough statistical convergence `IfnsRoughStatTendsto`, and rough
   $\mathcal{I}_2$-convergence `RoughIfnsTendsto` with their topological and filter
   characterizations.
2. **Special-case equivalences (Remark 3.1)**: equivalence of `RoughIfnsTendsto` at $r = 0$ with
   $\mathcal{I}_2$-convergence, at $\mathcal{I}_2 = \mathcal{I}_2^0$ (`Order.Ideal.cofinal (ℕ × ℕ)`)
   with rough Pringsheim convergence, and at $\mathcal{I}_2 = \mathcal{I}_2^\delta$
   (`DoubleSequence.statisticalIdeal`) with rough statistical convergence.
3. **Rough limit sets, $\mathcal{I}_2$-boundedness, and rough cluster points**:
   `roughIdealLimitSet`, `IsRoughIdealConvergent`, `roughPringsheimLimitSet`,
   `IsRoughPringsheimConvergent`, `IsIdealBounded`, `IfnsIdealClusterPoint`,
   `IfnsRoughIdealClusterPoint`, `idealClusterSet`, `roughIdealClusterSet`, and the $r = 0$
   identification (Remark 3.3).

## Main declarations

- `Papers.arxiv_2303_13970.IfnsPringsheimTendsto`,
  `Papers.arxiv_2303_13970.ifnsPringsheimTendsto_iff_pringsheimTendsto`.
- `Papers.arxiv_2303_13970.IfnsIdealTendsto`,
  `Papers.arxiv_2303_13970.ifnsIdealTendsto_iff_tendsto_toFilter`.
- `Papers.arxiv_2303_13970.IfnsRoughTendsto`,
  `Papers.arxiv_2303_13970.IfnsRoughStatTendsto`.
- `Papers.arxiv_2303_13970.RoughIfnsTendsto`,
  `Papers.arxiv_2303_13970.roughIfnsTendsto_zero_iff`,
  `Papers.arxiv_2303_13970.roughIfnsTendsto_cofinal_iff`,
  `Papers.arxiv_2303_13970.roughIfnsTendsto_statisticalIdeal_iff`.
- `Papers.arxiv_2303_13970.roughIdealLimitSet`,
  `Papers.arxiv_2303_13970.IsRoughIdealConvergent`,
  `Papers.arxiv_2303_13970.roughPringsheimLimitSet`,
  `Papers.arxiv_2303_13970.IsRoughPringsheimConvergent`,
  `Papers.arxiv_2303_13970.IsIdealBounded`.
- `Papers.arxiv_2303_13970.IfnsIdealClusterPoint`,
  `Papers.arxiv_2303_13970.IfnsRoughIdealClusterPoint`,
  `Papers.arxiv_2303_13970.idealClusterSet`,
  `Papers.arxiv_2303_13970.roughIdealClusterSet`,
  `Papers.arxiv_2303_13970.roughIdealClusterSet_zero_eq`,
  `Papers.arxiv_2303_13970.roughIdealLimitSet_subset_roughIdealClusterSet`.

## Source correspondence

From `main.tex` (`arXiv:2303.13970v1`):

- Section 2, Definitions 2.13, 2.15–2.16, and 2.19–2.20 (lines 196–227): `IfnsPringsheimTendsto`,
  `IfnsIdealTendsto`, `IfnsRoughTendsto`, `IfnsRoughStatTendsto`,
  `roughPringsheimLimitSet`, `IsRoughPringsheimConvergent`.
- Section 3, Definition 3.1 (, lines 242–244): `RoughIfnsTendsto`.
- Section 3, Remark 3.1 (lines 246–250): `roughIfnsTendsto_zero_iff`,
  `roughIfnsTendsto_cofinal_iff`, `roughIfnsTendsto_statisticalIdeal_iff`.
- Section 3, Note 3.1 & unlabelled rough limit set notation (lines 252–256):
  `roughIdealLimitSet`, `IsRoughIdealConvergent`, `roughPringsheimLimitSet`,
  `IsRoughPringsheimConvergent`.
- Section 3, Definition 3.2 (lines 274–276): `IsIdealBounded`.
- Section 3, Definitions 3.3–3.4 (, lines 342–349): `IfnsIdealClusterPoint`,
  `IfnsRoughIdealClusterPoint`, `idealClusterSet`, `roughIdealClusterSet`.
- Section 3, Remark 3.3 (lines 351–353): `roughIdealClusterSet_zero_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_13970

open PaperLib PaperLib.ProbabilisticNorm PaperLib.DoubleSequence Order.Ideal Filter Topology

/-! ### Double-Sequence Convergence Modes in IFNS -/

section ConvergenceModes

variable {X : Type*} [Sub X]

/-- A double sequence `x : ℕ → ℕ → X` converges in the Pringsheim sense to `ξ` with respect to
the intuitionistic fuzzy norm `(μ, ν)` if for every `ε > 0` and `lam ∈ (0, 1)`, eventually
`1 - lam < μ (x m n - ξ) ε` and `ν (x m n - ξ) ε < lam` for all sufficiently large `m, n`. -/
def IfnsPringsheimTendsto (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → 1 - lam < μ (x m n - ξ) ε ∧ ν (x m n - ξ) ε < lam

/-- Definitional characterization of `IfnsPringsheimTendsto`. -/
@[simp, grind =]
lemma ifnsPringsheimTendsto_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) :
    IfnsPringsheimTendsto μ ν x ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n → 1 - lam < μ (x m n - ξ) ε ∧ ν (x m n - ξ) ε < lam :=
  Iff.rfl

/-- A double sequence `x : ℕ → ℕ → X` is `I₂`-convergent to `ξ` with respect to `(μ, ν)` if for
every `ε > 0` and `lam ∈ (0, 1)`, the set of indices `(m, n)` where `μ (x m n - ξ) ε ≤ 1 - lam` or
`lam ≤ ν (x m n - ξ) ε` belongs to `I₂`. -/
def IfnsIdealTendsto (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) ε ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) ε} ∈ I₂

/-- Definitional characterization of `IfnsIdealTendsto`. -/
@[simp, grind =]
lemma ifnsIdealTendsto_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ξ : X) :
    IfnsIdealTendsto I₂ μ ν x ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) ε ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) ε} ∈ I₂ :=
  Iff.rfl

/-- A double sequence `x : ℕ → ℕ → X` is rough Pringsheim convergent of roughness `r` to `ξ` with
respect to `(μ, ν)` if for every `ε > 0` and `lam ∈ (0, 1)`, eventually
`1 - lam < μ (x m n - ξ) (r + ε)` and `ν (x m n - ξ) (r + ε) < lam` for all large `m, n`. -/
def IfnsRoughTendsto (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
      1 - lam < μ (x m n - ξ) (r + ε) ∧ ν (x m n - ξ) (r + ε) < lam

/-- Definitional characterization of `IfnsRoughTendsto`. -/
@[simp, grind =]
lemma ifnsRoughTendsto_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    IfnsRoughTendsto μ ν x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ N : ℕ, ∀ m n : ℕ, N ≤ m → N ≤ n →
          1 - lam < μ (x m n - ξ) (r + ε) ∧ ν (x m n - ξ) (r + ε) < lam :=
  Iff.rfl

/-- A double sequence `x : ℕ → ℕ → X` is rough statistically convergent of roughness `r` to `ξ`
with respect to `(μ, ν)` if for every `ε > 0` and `lam ∈ (0, 1)`, the set of indices `(m, n)`
failing `1 - lam < μ (x m n - ξ) (r + ε)` and `ν (x m n - ξ) (r + ε) < lam` has double natural
density zero. -/
def IfnsRoughStatTendsto (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    HasDoubleDensity
      {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} 0

/-- Definitional characterization of `IfnsRoughStatTendsto`. -/
@[simp, grind =]
lemma ifnsRoughStatTendsto_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    IfnsRoughStatTendsto μ ν x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        HasDoubleDensity
          {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} 0 :=
  Iff.rfl

/-- A double sequence `x : ℕ → ℕ → X` is rough `I₂`-convergent of roughness `r` to `ξ` with
respect to `(μ, ν)` if for every `ε > 0` and `lam ∈ (0, 1)`, the set of indices `(m, n)` where
`μ (x m n - ξ) (r + ε) ≤ 1 - lam` or `lam ≤ ν (x m n - ξ) (r + ε)` belongs to `I₂`. -/
def RoughIfnsTendsto (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} ∈ I₂

/-- Definitional characterization of `RoughIfnsTendsto`. -/
@[simp, grind =]
lemma roughIfnsTendsto_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    RoughIfnsTendsto I₂ μ ν x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} ∈ I₂ :=
  Iff.rfl

/-- Ball-complement characterization of `RoughIfnsTendsto`. -/
lemma roughIfnsTendsto_iff_notMem_ifnsBall (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    RoughIfnsTendsto I₂ μ ν x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | x p.1 p.2 ∉ ifnsBall μ ν ξ lam (r + ε)} ∈ I₂ := by
  refine forall₂_congr fun ε _ ↦ forall₂_congr fun lam _ ↦ ?_
  have hset :
      {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} =
        {p : ℕ × ℕ | x p.1 p.2 ∉ ifnsBall μ ν ξ lam (r + ε)} := by
    ext p
    simp only [Set.mem_ofPred_eq, mem_ifnsBall_iff, not_and_or, not_lt]
  rw [hset]

/-- Dual-filter ball characterization of `RoughIfnsTendsto`. -/
lemma roughIfnsTendsto_iff_mem_toFilter (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    RoughIfnsTendsto I₂ μ ν x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | x p.1 p.2 ∈ ifnsBall μ ν ξ lam (r + ε)} ∈ I₂.toFilter := by
  rw [roughIfnsTendsto_iff_notMem_ifnsBall]
  refine forall₂_congr fun ε _ ↦ forall₂_congr fun lam _ ↦ ?_
  rw [Order.Ideal.mem_toFilter_iff]
  rfl

/-- Remark 3.1(a): At roughness `r = 0`, rough `I₂`-convergence coincides with `I₂`-convergence. -/
theorem roughIfnsTendsto_zero_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ξ : X) :
    RoughIfnsTendsto I₂ μ ν x 0 ξ ↔ IfnsIdealTendsto I₂ μ ν x ξ := by
  simp [RoughIfnsTendsto, IfnsIdealTendsto]

/-- Remark 3.1(b): For the cofinality ideal `Order.Ideal.cofinal (ℕ × ℕ)`, rough `I₂`-convergence
coincides with rough Pringsheim convergence. -/
theorem roughIfnsTendsto_cofinal_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    RoughIfnsTendsto (Order.Ideal.cofinal (ℕ × ℕ)) μ ν x r ξ ↔ IfnsRoughTendsto μ ν x r ξ := by
  rw [roughIfnsTendsto_iff_mem_toFilter, Order.Ideal.toFilter_cofinal, ifnsRoughTendsto_iff]
  refine forall₂_congr fun ε _ ↦ forall₂_congr fun lam _ ↦ ?_
  rw [Filter.mem_atTop_sets]
  simp only [Prod.forall, Prod.le_def, Set.mem_ofPred_eq, mem_ifnsBall_iff]
  exact ⟨fun ⟨p₀, hp₀⟩ ↦ ⟨max p₀.1 p₀.2, fun m n hm hn ↦
      hp₀ m n ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩⟩,
    fun ⟨N, hN⟩ ↦ ⟨(N, N), fun m n hmn ↦ hN m n hmn.1 hmn.2⟩⟩

/-- Remark 3.1(c): For the double statistical ideal `DoubleSequence.statisticalIdeal`, rough
`I₂`-convergence coincides with rough statistical convergence. -/
theorem roughIfnsTendsto_statisticalIdeal_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    RoughIfnsTendsto statisticalIdeal μ ν x r ξ ↔ IfnsRoughStatTendsto μ ν x r ξ := by
  simp [RoughIfnsTendsto, IfnsRoughStatTendsto, DoubleSequence.mem_statisticalIdeal_iff]

end ConvergenceModes

/-! ### Topological Characterizations of Pringsheim and Ideal IFNS Convergence -/

section TopologicalCharacterizations

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {μ ν : X → ℝ → ℝ} {T : TNorm} {S : SNorm}

/-- `IfnsPringsheimTendsto` coincides with `DoubleSequence.PringsheimTendsto` in
`ifnsTopology μ ν`. -/
theorem ifnsPringsheimTendsto_iff_pringsheimTendsto (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {x : ℕ → ℕ → X} {ξ : X} :
    IfnsPringsheimTendsto μ ν x ξ ↔
      @DoubleSequence.PringsheimTendsto X (ifnsTopology μ ν) x ξ := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  rw [ifnsPringsheimTendsto_iff, DoubleSequence.pringsheimTendsto_iff, Filter.tendsto_def]
  refine ⟨fun hx U hU ↦ ?_, fun hx ε hε lam hlam ↦ ?_⟩
  · rcases (mem_nhds_ifnsTopology_iff h).mp hU with ⟨r, hr, lam, hlam, hsub⟩
    rcases hx r hr lam hlam with ⟨N, hN⟩
    rw [Filter.mem_prod_iff]
    refine ⟨Set.Ici N, Filter.Ici_mem_atTop N, Set.Ici N, Filter.Ici_mem_atTop N, ?_⟩
    rintro ⟨m, n⟩ ⟨hm, hn⟩
    exact hsub ((mem_ifnsBall_iff μ ν ξ (x m n) lam r).mpr (hN m n hm hn))
  · have hmem : ifnsBall μ ν ξ lam ε ∈ @nhds X (ifnsTopology μ ν) ξ :=
      (mem_nhds_ifnsTopology_iff h).mpr ⟨ε, hε, lam, hlam, Set.Subset.rfl⟩
    have hpre := hx (ifnsBall μ ν ξ lam ε) hmem
    rw [Filter.mem_prod_iff] at hpre
    rcases hpre with ⟨A, hA, B, hB, hAB⟩
    rcases Filter.mem_atTop_sets.mp hA with ⟨N₁, hN₁⟩
    rcases Filter.mem_atTop_sets.mp hB with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
    have hm' : m ∈ A := hN₁ m (le_trans (le_max_left _ _) hm)
    have hn' : n ∈ B := hN₂ n (le_trans (le_max_right _ _) hn)
    exact (mem_ifnsBall_iff μ ν ξ (x m n) lam ε).mp (hAB (Set.mk_mem_prod hm' hn'))

/-- `IfnsIdealTendsto` coincides with filter convergence along `I₂.toFilter` in
`ifnsTopology μ ν`. -/
theorem ifnsIdealTendsto_iff_tendsto_toFilter (h : IsIntuitionisticFuzzyNorm μ ν T S)
    {I₂ : Order.Ideal (Set (ℕ × ℕ))} {x : ℕ → ℕ → X} {ξ : X} :
    IfnsIdealTendsto I₂ μ ν x ξ ↔
      Filter.Tendsto (Function.uncurry x) I₂.toFilter (@nhds X (ifnsTopology μ ν) ξ) := by
  let _ : TopologicalSpace X := ifnsTopology μ ν
  rw [← roughIfnsTendsto_zero_iff, roughIfnsTendsto_iff_mem_toFilter, Filter.tendsto_def]
  simp only [zero_add]
  refine ⟨fun hx U hU ↦ ?_, fun hx ε hε lam hlam ↦ ?_⟩
  · rcases (mem_nhds_ifnsTopology_iff h).mp hU with ⟨r, hr, lam, hlam, hsub⟩
    exact Filter.mem_of_superset (hx r hr lam hlam) fun p hp ↦ hsub hp
  · have hmem : ifnsBall μ ν ξ lam ε ∈ @nhds X (ifnsTopology μ ν) ξ :=
      (mem_nhds_ifnsTopology_iff h).mpr ⟨ε, hε, lam, hlam, Set.Subset.rfl⟩
    exact hx (ifnsBall μ ν ξ lam ε) hmem

end TopologicalCharacterizations

/-! ### Rough Limit Sets, `I₂`-Boundedness, and Rough Cluster Points -/

section Boundedness

/-- Definition 3.2: A double sequence `x : ℕ → ℕ → X` is `I₂`-bounded with respect to `(μ, ν)` if
for every `lam ∈ (0, 1)`, there exists `M > 0` such that
`{p : ℕ × ℕ | μ (x p.1 p.2) M ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2) M} ∈ I₂`. -/
def IsIdealBounded {X : Type*} (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) : Prop :=
  ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∃ M > 0, {p : ℕ × ℕ | μ (x p.1 p.2) M ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2) M} ∈ I₂

/-- Definitional characterization of `IsIdealBounded`. -/
@[simp, grind =]
lemma isIdealBounded_iff {X : Type*} (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) :
    IsIdealBounded I₂ μ ν x ↔
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ M > 0, {p : ℕ × ℕ | μ (x p.1 p.2) M ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2) M} ∈ I₂ :=
  Iff.rfl

end Boundedness

section SetsAndPredicates

variable {X : Type*} [Sub X]

/-- The rough `I₂`-limit set of a double sequence `x` at roughness `r`:
`{ξ : X | RoughIfnsTendsto I₂ μ ν x r ξ}`. -/
def roughIdealLimitSet (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {ξ : X | RoughIfnsTendsto I₂ μ ν x r ξ}

/-- Membership characterization for `roughIdealLimitSet`. -/
@[simp, grind =]
lemma mem_roughIdealLimitSet_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    ξ ∈ roughIdealLimitSet I₂ μ ν x r ↔ RoughIfnsTendsto I₂ μ ν x r ξ :=
  Iff.rfl

/-- A double sequence `x` is rough `I₂`-convergent of roughness `r` if its rough `I₂`-limit set
is nonempty. -/
def IsRoughIdealConvergent (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) : Prop :=
  (roughIdealLimitSet I₂ μ ν x r).Nonempty

/-- Membership characterization for `IsRoughIdealConvergent`. -/
@[simp, grind =]
lemma isRoughIdealConvergent_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) :
    IsRoughIdealConvergent I₂ μ ν x r ↔ (roughIdealLimitSet I₂ μ ν x r).Nonempty :=
  Iff.rfl

/-- The rough Pringsheim limit set of a double sequence `x` at roughness `r`:
`{ξ : X | IfnsRoughTendsto μ ν x r ξ}`. -/
def roughPringsheimLimitSet (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {ξ : X | IfnsRoughTendsto μ ν x r ξ}

/-- Membership characterization for `roughPringsheimLimitSet`. -/
@[simp, grind =]
lemma mem_roughPringsheimLimitSet_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    ξ ∈ roughPringsheimLimitSet μ ν x r ↔ IfnsRoughTendsto μ ν x r ξ :=
  Iff.rfl

/-- Identification of `roughPringsheimLimitSet` with `roughIdealLimitSet` for the cofinality
ideal `Order.Ideal.cofinal (ℕ × ℕ)`. -/
theorem roughPringsheimLimitSet_eq_roughIdealLimitSet_cofinal (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) :
    roughPringsheimLimitSet μ ν x r =
      roughIdealLimitSet (Order.Ideal.cofinal (ℕ × ℕ)) μ ν x r := by
  ext ξ
  rw [mem_roughPringsheimLimitSet_iff, mem_roughIdealLimitSet_iff, roughIfnsTendsto_cofinal_iff]

/-- A double sequence `x` is rough Pringsheim convergent of roughness `r` if its rough Pringsheim
limit set is nonempty. -/
def IsRoughPringsheimConvergent (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) : Prop :=
  (roughPringsheimLimitSet μ ν x r).Nonempty

/-- Membership characterization for `IsRoughPringsheimConvergent`. -/
@[simp, grind =]
lemma isRoughPringsheimConvergent_iff (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    IsRoughPringsheimConvergent μ ν x r ↔ (roughPringsheimLimitSet μ ν x r).Nonempty :=
  Iff.rfl

/-- Definition 3.3: A point `ζ ∈ X` is an `I₂`-cluster point of `x` with respect to `(μ, ν)` if
for every `ε > 0` and `lam ∈ (0, 1)`,
`{p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - ζ) ε ∧ ν (x p.1 p.2 - ζ) ε < lam} ∉ I₂`. -/
def IfnsIdealClusterPoint (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ζ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - ζ) ε ∧ ν (x p.1 p.2 - ζ) ε < lam} ∉ I₂

/-- Definitional characterization of `IfnsIdealClusterPoint`. -/
@[simp, grind =]
lemma ifnsIdealClusterPoint_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ζ : X) :
    IfnsIdealClusterPoint I₂ μ ν x ζ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - ζ) ε ∧ ν (x p.1 p.2 - ζ) ε < lam} ∉ I₂ :=
  Iff.rfl

/-- The set of all `I₂`-cluster points of `x` with respect to `(μ, ν)`. -/
def idealClusterSet (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) : Set X :=
  {ζ : X | IfnsIdealClusterPoint I₂ μ ν x ζ}

/-- Membership characterization for `idealClusterSet`. -/
@[simp, grind =]
lemma mem_idealClusterSet_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (ζ : X) :
    ζ ∈ idealClusterSet I₂ μ ν x ↔ IfnsIdealClusterPoint I₂ μ ν x ζ :=
  Iff.rfl

/-- Definition 3.4: A point `β ∈ X` is a rough `I₂`-cluster point of `x` of roughness `r` with
respect to `(μ, ν)` if for every `ε > 0` and `lam ∈ (0, 1)`,
`{p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - β) (r + ε) ∧ ν (x p.1 p.2 - β) (r + ε) < lam} ∉ I₂`. -/
def IfnsRoughIdealClusterPoint (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (β : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - β) (r + ε) ∧ ν (x p.1 p.2 - β) (r + ε) < lam} ∉ I₂

/-- Definitional characterization of `IfnsRoughIdealClusterPoint`. -/
@[simp, grind =]
lemma ifnsRoughIdealClusterPoint_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (β : X) :
    IfnsRoughIdealClusterPoint I₂ μ ν x r β ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - β) (r + ε) ∧ ν (x p.1 p.2 - β) (r + ε) < lam} ∉ I₂ :=
  Iff.rfl

/-- The set of all rough `I₂`-cluster points of `x` of roughness `r` with respect to `(μ, ν)`. -/
def roughIdealClusterSet (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {β : X | IfnsRoughIdealClusterPoint I₂ μ ν x r β}

/-- Membership characterization for `roughIdealClusterSet`. -/
@[simp, grind =]
lemma mem_roughIdealClusterSet_iff (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) (r : ℝ) (β : X) :
    β ∈ roughIdealClusterSet I₂ μ ν x r ↔ IfnsRoughIdealClusterPoint I₂ μ ν x r β :=
  Iff.rfl

/-- Remark 3.3: At roughness `r = 0`, the rough `I₂`-cluster set coincides with the ordinary
`I₂`-cluster set. -/
theorem roughIdealClusterSet_zero_eq (I₂ : Order.Ideal (Set (ℕ × ℕ))) (μ ν : X → ℝ → ℝ)
    (x : ℕ → ℕ → X) :
    roughIdealClusterSet I₂ μ ν x 0 = idealClusterSet I₂ μ ν x := by
  ext β
  simp [IfnsRoughIdealClusterPoint, IfnsIdealClusterPoint]

/-- Whenever `I₂` is proper, every rough `I₂`-limit is a rough `I₂`-cluster point. -/
theorem roughIdealLimitSet_subset_roughIdealClusterSet {I₂ : Order.Ideal (Set (ℕ × ℕ))}
    (hI₂ : I₂.IsProper) (μ ν : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    roughIdealLimitSet I₂ μ ν x r ⊆ roughIdealClusterSet I₂ μ ν x r := by
  intro ξ hξ ε hε lam hlam hmem
  have hcompl :
      {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} ∈ I₂ :=
    hξ ε hε lam hlam
  have huniv :
      {p : ℕ × ℕ | 1 - lam < μ (x p.1 p.2 - ξ) (r + ε) ∧ ν (x p.1 p.2 - ξ) (r + ε) < lam} ∪
        {p : ℕ × ℕ | μ (x p.1 p.2 - ξ) (r + ε) ≤ 1 - lam ∨ lam ≤ ν (x p.1 p.2 - ξ) (r + ε)} =
        (Set.univ : Set (ℕ × ℕ)) := by
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    by_cases h1 : 1 - lam < μ (x p.1 p.2 - ξ) (r + ε)
    · by_cases h2 : ν (x p.1 p.2 - ξ) (r + ε) < lam
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr (Or.inr (not_lt.mp h2))
    · exact Or.inr (Or.inl (not_lt.mp h1))
  have htop : (Set.univ : Set (ℕ × ℕ)) ∈ I₂ := huniv ▸ I₂.sup_mem hmem hcompl
  exact hI₂.top_notMem htop

end SetsAndPredicates

end Papers.arxiv_2303_13970
