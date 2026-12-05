module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Mondal and Nesar Hossain, "Rough
   Statistical Convergence of Double Sequences in Probabilistic Normed Spaces", arXiv:2302.11142
   (2023-02-21), https://arxiv.org/abs/2302.11142. Original paper copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
   Disclaimer of Warranties and Limitation of Liability). Modifications: mathematical statements and
   proofs translated and formalized in Lean 4; no endorsement by the original authors or licensors
   is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Normed
public import PaperLib.Analysis.Normed.ProbabilisticNorm.Topology
public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Basic
public import PaperLib.Analysis.SequenceSpace.DoubleSequence.Density
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

/-!
# Definitions for Rough Statistical Convergence of Double Sequences in Probabilistic Normed Spaces

Core definitions, unfolding lemmas, `r = 0` specializations, monotonicity in the roughness
parameter, and basic structural bridges for Mondal–Hossain, *Rough statistical convergence of
double sequences in probabilistic normed spaces* (`arXiv:2302.11142`):

1. Single-sequence convergence, rough convergence, and rough statistical convergence in
   probabilistic normed spaces (`PnsTendsto`, `PnsRoughTendsto`, `PnsRoughStatTendsto`),
   together with equivalence between `PnsTendsto` and filter convergence in `pnsTopology`.
2. Double-sequence Pringsheim convergence (`PnsDoubleTendsto`) and double statistical convergence
   (`PnsStatDoubleTendsto`), including Hausdorff uniqueness of limits.
3. Rough double convergence (`PnsRoughDoubleTendsto`) and its limit set (`pnsRoughDoubleLimSet`).
4. Rough double statistical convergence (`PnsRoughStatDoubleTendsto`) and its limit set
   (`pnsRoughStatDoubleLimSet`), together with the inclusion of rough double limits into rough
   statistical double limits.
5. Statistical boundedness (`IsPnsStatBounded`) and uniform statistical boundedness
   (`IsPnsUniformStatBounded`).
6. Double statistical and rough statistical cluster point sets (`pnsStatClusterSet`,
   `pnsRoughStatClusterSet`), positive upper double density characterizations, monotonicity in
   `r`, and containment of limit points.

## Main declarations (`namespace Papers.arxiv_2302_11142`)

- `PnsTendsto`, `pnsTendsto_def`, `pnsTendsto_iff`, `pnsTendsto_iff_tendsto`,
  `PnsRoughTendsto`, `pnsRoughTendsto_def`, `pnsRoughTendsto_iff`, `pnsRoughTendsto_zero_iff`,
  `PnsRoughStatTendsto`, `pnsRoughStatTendsto_def`, `pnsRoughStatTendsto_iff`.
- `PnsDoubleTendsto`, `pnsDoubleTendsto_def`, `pnsDoubleTendsto_iff`,
  `pnsDoubleTendsto_iff_pringsheimTendsto`, `PnsDoubleTendsto.unique`.
- `PnsStatDoubleTendsto`, `pnsStatDoubleTendsto_def`, `pnsStatDoubleTendsto_iff`,
  `PnsDoubleTendsto.pnsStatDoubleTendsto`, `PnsStatDoubleTendsto.unique`.
- `PnsRoughDoubleTendsto`, `pnsRoughDoubleLimSet`, `pnsRoughDoubleTendsto_def`,
  `pnsRoughDoubleTendsto_iff`, `pnsRoughDoubleLimSet_def`, `mem_pnsRoughDoubleLimSet_iff`,
  `pnsRoughDoubleTendsto_zero_iff`, `pnsRoughDoubleLimSet_zero`,
  `PnsRoughDoubleTendsto.mono_r`, `pnsRoughDoubleLimSet_mono_r`.
- `PnsRoughStatDoubleTendsto`, `pnsRoughStatDoubleLimSet`, `pnsRoughStatDoubleTendsto_def`,
  `pnsRoughStatDoubleTendsto_iff`, `pnsRoughStatDoubleLimSet_def`,
  `mem_pnsRoughStatDoubleLimSet_iff`, `pnsRoughStatDoubleTendsto_zero_iff`,
  `pnsRoughStatDoubleLimSet_zero`, `PnsRoughStatDoubleTendsto.mono_r`,
  `pnsRoughStatDoubleLimSet_mono_r`, `PnsRoughDoubleTendsto.pnsRoughStatDoubleTendsto`,
  `pnsRoughDoubleLimSet_subset_pnsRoughStatDoubleLimSet`.
- `IsPnsStatBounded`, `isPnsStatBounded_def`, `isPnsStatBounded_iff`, `IsPnsUniformStatBounded`,
  `isPnsUniformStatBounded_def`, `isPnsUniformStatBounded_iff`,
  `IsPnsUniformStatBounded.isPnsStatBounded`.
- `pnsStatClusterSet`, `pnsRoughStatClusterSet`, `pnsStatClusterSet_def`,
  `pnsRoughStatClusterSet_def`, `mem_pnsStatClusterSet_iff`, `mem_pnsRoughStatClusterSet_iff`,
  `mem_pnsStatClusterSet_iff_pos_upperDoubleDensity`,
  `mem_pnsRoughStatClusterSet_iff_pos_upperDoubleDensity`, `pnsRoughStatClusterSet_zero`,
  `pnsStatClusterSet_subset_pnsRoughStatClusterSet`, `pnsRoughStatClusterSet_mono_r`,
  `pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet`,
  `PnsStatDoubleTendsto.mem_pnsStatClusterSet`.

## Source correspondence

From `main.tex` (`arXiv:2302.11142`):

- Section 2 Preliminaries (unlabelled definitions for $\vartheta_2$-convergence, single-sequence
  $r_\vartheta$- and $r\text{-}St_\vartheta$-convergence, and $st_2^\vartheta$-convergence):
  `PnsTendsto`, `PnsRoughTendsto`, `PnsRoughStatTendsto`, `PnsDoubleTendsto`,
  `PnsStatDoubleTendsto`.
-  and Remarks (a), (b): `PnsRoughDoubleTendsto`, `pnsRoughDoubleLimSet`,
  `pnsRoughDoubleTendsto_zero_iff`, `pnsRoughDoubleLimSet_zero`.
- , Remarks (c), (d), and Remark after :
  `PnsRoughStatDoubleTendsto`, `pnsRoughStatDoubleLimSet`, `pnsRoughStatDoubleTendsto_zero_iff`,
  `pnsRoughStatDoubleLimSet_zero`, `pnsRoughDoubleLimSet_subset_pnsRoughStatDoubleLimSet`.
- Section 3 unlabelled definition of statistical boundedness:
  `IsPnsStatBounded`, `IsPnsUniformStatBounded`.
- Section 3 unlabelled definitions of statistical cluster points and rough statistical cluster
  points, and the $r = 0$ Remark: `pnsStatClusterSet`, `pnsRoughStatClusterSet`,
  `pnsRoughStatClusterSet_zero`.

## Formalization notes

- **Remark after  (`main.tex` line 174)**: states
  "$LIM_{x_{mn}}^{r_\vartheta}\neq \emptyset$ always implies
  $LIM_{x_{mn}}^{r_\vartheta}\neq \emptyset$" as a typographical slip for
  "$st_2^\vartheta\text{-}LIM_{x_{mn}}^r \neq \emptyset$" in the consequent; the intended
  inclusion $LIM_{x_{mn}}^{r_\vartheta} \subseteq st_2^\vartheta\text{-}LIM_{x_{mn}}^r$ is
  formalized in `pnsRoughDoubleLimSet_subset_pnsRoughStatDoubleLimSet`.
- **Statistical boundedness (`main.tex` line 199)**: places $\forall \lambda \in (0, 1)$ outside
  $\exists G > 0$ (`IsPnsStatBounded`), whereas the uniform radius condition
  (`IsPnsUniformStatBounded`) reverses these quantifiers and is recorded separately.
- **Statistical cluster points (`main.tex` lines 269, 274)**: writes $\delta_2(K) > 0$ although
  level sets need not admit a double natural density; consistent with standard statistical
  cluster point conventions and the proof in `main.tex` line 320, the definitions use
  `¬ DoubleSequence.HasDoubleDensity K 0`, equivalently `0 < DoubleSequence.upperDoubleDensity K`.
-/

@[expose] public section

namespace Papers.arxiv_2302_11142

open PaperLib
open Filter Set ProbabilisticNorm
open scoped Topology

private lemma hasDoubleDensity_le_zero_of_eventually (P : ℕ → ℕ → ℝ) (c : ℝ)
    (h : ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → c < P m n) :
    DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | P p.1 p.2 ≤ c} 0 := by
  rcases h with ⟨n₀, hn₀⟩
  refine (DoubleSequence.hasDoubleDensity_fst_lt_or_snd_lt_zero n₀).zero_of_subset ?_
  rintro ⟨m, n⟩ hmem
  rw [Set.mem_ofPred_eq] at hmem ⊢
  by_contra! hge
  exact absurd (hn₀ m n hge.1 hge.2) (not_lt.mpr hmem)

private lemma not_hasDoubleDensity_zero_of_compl_zero {K : Set (ℕ × ℕ)}
    (h : DoubleSequence.HasDoubleDensity Kᶜ 0) : ¬ DoubleSequence.HasDoubleDensity K 0 := by
  intro hK
  have hc := h.compl
  rw [compl_compl] at hc
  have h1 : (1 : ℝ) - 0 = 0 := hc.unique hK
  norm_num at h1

/-! ### Single-Sequence Preliminaries -/

section SingleSequence

variable {X : Type*} [Sub X]

/-- Single-sequence convergence with respect to a probabilistic norm functional `ϑ`: for all
`ε > 0` and `lam ∈ (0, 1)`, eventually `1 - lam < ϑ (x n - ξ) ε`. -/
def PnsTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - lam < ϑ (x n - ξ) ε

/-- Definitional unfolding of `PnsTendsto`. -/
lemma pnsTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → X) (ξ : X) :
    PnsTendsto ϑ x ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - lam < ϑ (x n - ξ) ε :=
  rfl

/-- Characterization of `PnsTendsto`. -/
@[simp, grind =]
lemma pnsTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → X} {ξ : X} :
    PnsTendsto ϑ x ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n ≥ n₀, 1 - lam < ϑ (x n - ξ) ε :=
  Iff.rfl

/-- Single-sequence `r`-rough convergence with respect to a probabilistic norm functional `ϑ`:
for all `ε > 0` and `lam ∈ (0, 1)`, there exists `n₀` such that `1 - lam < ϑ (x n - ξ) (r + ε)`
for all `n > n₀`. -/
def PnsRoughTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n > n₀, 1 - lam < ϑ (x n - ξ) (r + ε)

/-- Definitional unfolding of `PnsRoughTendsto`. -/
lemma pnsRoughTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → X) (r : ℝ) (ξ : X) :
    PnsRoughTendsto ϑ x r ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n > n₀, 1 - lam < ϑ (x n - ξ) (r + ε) :=
  rfl

/-- Characterization of `PnsRoughTendsto`. -/
@[simp, grind =]
lemma pnsRoughTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → X} {r : ℝ} {ξ : X} :
    PnsRoughTendsto ϑ x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ n₀ : ℕ, ∀ n > n₀, 1 - lam < ϑ (x n - ξ) (r + ε) :=
  Iff.rfl

/-- At roughness parameter `r = 0`, single-sequence rough convergence coincides with `PnsTendsto`.
-/
theorem pnsRoughTendsto_zero_iff {ϑ : X → ℝ → ℝ} {x : ℕ → X} {ξ : X} :
    PnsRoughTendsto ϑ x 0 ξ ↔ PnsTendsto ϑ x ξ := by
  simp only [pnsRoughTendsto_iff, pnsTendsto_iff, zero_add]
  constructor <;> intro h ε hε lam hlam
  · rcases h ε hε lam hlam with ⟨n₀, hn₀⟩
    exact ⟨n₀ + 1, fun n hn ↦ hn₀ n (by omega)⟩
  · rcases h ε hε lam hlam with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn ↦ hn₀ n (by omega)⟩

/-- Single-sequence `r`-rough statistical convergence with respect to a probabilistic norm
functional `ϑ`: for all `ε > 0` and `lam ∈ (0, 1)`, `{n | ϑ (x n - ξ) (r + ε) ≤ 1 - lam}` has
asymptotic natural density `0`. -/
def PnsRoughStatTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | ϑ (x n - ξ) (r + ε) ≤ 1 - lam} 0

/-- Definitional unfolding of `PnsRoughStatTendsto`. -/
lemma pnsRoughStatTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → X) (r : ℝ) (ξ : X) :
    PnsRoughStatTendsto ϑ x r ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.HasAsymptoticDensity {n : ℕ | ϑ (x n - ξ) (r + ε) ≤ 1 - lam} 0 :=
  rfl

/-- Characterization of `PnsRoughStatTendsto`. -/
@[simp, grind =]
lemma pnsRoughStatTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → X} {r : ℝ} {ξ : X} :
    PnsRoughStatTendsto ϑ x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ProbabilityTheory.HasAsymptoticDensity {n : ℕ | ϑ (x n - ξ) (r + ε) ≤ 1 - lam} 0 :=
  Iff.rfl

end SingleSequence

/-- In a probabilistic normed space, single-sequence `PnsTendsto` is equivalent to topological
convergence along `Filter.atTop` in `pnsTopology ϑ`. -/
theorem pnsTendsto_iff_tendsto {X : Type*} [AddCommGroup X] [Module ℝ X]
    {ϑ : X → ℝ → ℝ} {T : TNorm} (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → X} {ξ : X} :
    PnsTendsto ϑ x ξ ↔ Filter.Tendsto x Filter.atTop (@nhds X (pnsTopology ϑ) ξ) := by
  rw [pnsTendsto_iff, Filter.tendsto_def]
  constructor
  · intro hx U hU
    rcases (mem_nhds_pnsTopology_iff hϑ).mp hU with ⟨ε, hε, lam, hlam, hsub⟩
    rcases hx ε hε lam hlam with ⟨n₀, hn₀⟩
    rw [Filter.mem_atTop_sets]
    exact ⟨n₀, fun n hn ↦ hsub ((mem_pnsBall_iff ϑ ξ (x n) lam ε).mpr (hn₀ n hn))⟩
  · intro hx ε hε lam hlam
    have hmem : pnsBall ϑ ξ lam ε ∈ @nhds X (pnsTopology ϑ) ξ :=
      (mem_nhds_pnsTopology_iff hϑ).mpr ⟨ε, hε, lam, hlam, Set.Subset.rfl⟩
    rcases Filter.mem_atTop_sets.mp (hx _ hmem) with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun n hn ↦ (mem_pnsBall_iff ϑ ξ (x n) lam ε).mp (hn₀ n hn)⟩

/-! ### Double-Sequence Convergence and Double Statistical Convergence -/

section DoubleSequenceConvergence

variable {X : Type*} [Sub X]

/-- Pringsheim convergence of a double sequence `x` to `ξ` with respect to a probabilistic norm
functional `ϑ`. -/
def PnsDoubleTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) ε

/-- Definitional unfolding of `PnsDoubleTendsto`. -/
lemma pnsDoubleTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) :
    PnsDoubleTendsto ϑ x ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) ε :=
  rfl

/-- Characterization of `PnsDoubleTendsto`. -/
@[simp, grind =]
lemma pnsDoubleTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X} :
    PnsDoubleTendsto ϑ x ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) ε :=
  Iff.rfl

/-- Statistical convergence of a double sequence `x` to `ξ` with respect to a probabilistic norm
functional `ϑ`: for all `ε > 0` and `lam ∈ (0, 1)`, `{p | ϑ (x p.1 p.2 - ξ) ε ≤ 1 - lam}` has
double natural density `0`. -/
def PnsStatDoubleTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - ξ) ε ≤ 1 - lam} 0

/-- Definitional unfolding of `PnsStatDoubleTendsto`. -/
lemma pnsStatDoubleTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (ξ : X) :
    PnsStatDoubleTendsto ϑ x ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - ξ) ε ≤ 1 - lam} 0 :=
  rfl

/-- Characterization of `PnsStatDoubleTendsto`. -/
@[simp, grind =]
lemma pnsStatDoubleTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X} :
    PnsStatDoubleTendsto ϑ x ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - ξ) ε ≤ 1 - lam} 0 :=
  Iff.rfl

/-- Pringsheim convergence `PnsDoubleTendsto ϑ x ξ` implies double statistical convergence
`PnsStatDoubleTendsto ϑ x ξ`. -/
theorem PnsDoubleTendsto.pnsStatDoubleTendsto {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X}
    (h : PnsDoubleTendsto ϑ x ξ) : PnsStatDoubleTendsto ϑ x ξ :=
  fun ε hε lam hlam ↦
    hasDoubleDensity_le_zero_of_eventually (fun m n ↦ ϑ (x m n - ξ) ε) (1 - lam)
      (h ε hε lam hlam)

end DoubleSequenceConvergence

section DoubleSequenceUniqueness

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- In a probabilistic normed space, `PnsDoubleTendsto` coincides with Pringsheim convergence in
`pnsTopology ϑ`. -/
theorem pnsDoubleTendsto_iff_pringsheimTendsto (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {ξ : X} :
    PnsDoubleTendsto ϑ x ξ ↔ @DoubleSequence.PringsheimTendsto X (pnsTopology ϑ) x ξ := by
  rw [pnsDoubleTendsto_iff, @DoubleSequence.pringsheimTendsto_iff X (pnsTopology ϑ),
    Filter.tendsto_def]
  constructor
  · intro hx U hU
    rcases (mem_nhds_pnsTopology_iff hϑ).mp hU with ⟨ε, hε, lam, hlam, hsub⟩
    rcases hx ε hε lam hlam with ⟨n₀, hn₀⟩
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.Ici_mem_atTop n₀) (Filter.Ici_mem_atTop n₀)) ?_
    rintro ⟨m, n⟩ ⟨hm, hn⟩
    exact hsub ((mem_pnsBall_iff ϑ ξ (x m n) lam ε).mpr (hn₀ m n hm hn))
  · intro hx ε hε lam hlam
    have hmem : pnsBall ϑ ξ lam ε ∈ @nhds X (pnsTopology ϑ) ξ :=
      (mem_nhds_pnsTopology_iff hϑ).mpr ⟨ε, hε, lam, hlam, Set.Subset.rfl⟩
    have hev : ∀ᶠ p in Filter.atTop ×ˢ Filter.atTop, x p.1 p.2 ∈ pnsBall ϑ ξ lam ε :=
      hx _ hmem
    rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop_prod_self] at hev
    rcases hev with ⟨n₀, hn₀⟩
    exact ⟨n₀, fun m n hm hn ↦ (mem_pnsBall_iff ϑ ξ (x m n) lam ε).mp (hn₀ m n hm hn)⟩

/-- In a probabilistic normed space, the `PnsDoubleTendsto` limit of a double sequence is unique.
-/
theorem PnsDoubleTendsto.unique (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {ξ₁ ξ₂ : X}
    (h₁ : PnsDoubleTendsto ϑ x ξ₁) (h₂ : PnsDoubleTendsto ϑ x ξ₂) : ξ₁ = ξ₂ :=
  @DoubleSequence.PringsheimTendsto.unique X (pnsTopology ϑ) (t2Space_pnsTopology hϑ)
    x ξ₁ ξ₂ ((pnsDoubleTendsto_iff_pringsheimTendsto hϑ).mp h₁)
    ((pnsDoubleTendsto_iff_pringsheimTendsto hϑ).mp h₂)

/-- In a probabilistic normed space, the double statistical limit `PnsStatDoubleTendsto` of a
double sequence is unique. -/
theorem PnsStatDoubleTendsto.unique (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {ξ₁ ξ₂ : X}
    (h₁ : PnsStatDoubleTendsto ϑ x ξ₁) (h₂ : PnsStatDoubleTendsto ϑ x ξ₂) : ξ₁ = ξ₂ := by
  by_contra hne
  rcases hϑ.exists_lt_one_of_ne_zero (sub_ne_zero.mpr hne) with ⟨t₀, ht₀, _⟩
  set lam : ℝ := (1 - ϑ (ξ₁ - ξ₂) t₀) / 2
  have hnonneg : 0 ≤ ϑ (ξ₁ - ξ₂) t₀ := hϑ.nonneg (ξ₁ - ξ₂) t₀
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [lam]
    exact ⟨by linarith, by linarith⟩
  have hlt_lam : ϑ (ξ₁ - ξ₂) t₀ < 1 - lam := by
    dsimp only [lam]
    linarith
  rcases hϑ.triangle_lt hlam with ⟨s, hs, htri⟩
  have ht2 : 0 < t₀ / 2 := half_pos ht₀
  have hk₁ := h₁ (t₀ / 2) ht2 s hs
  have hk₂ := h₂ (t₀ / 2) ht2 s hs
  obtain ⟨⟨m, n⟩, hm₁, hm₂⟩ := hk₁.exists_not_mem_and_not_mem_of_zero hk₂
  rw [Set.mem_ofPred_eq, not_le] at hm₁ hm₂
  have hm₁' : 1 - s < ϑ (ξ₁ - x m n) (t₀ / 2) := by
    rw [hϑ.sub_comm]
    exact hm₁
  have hsum := htri (ξ₁ - x m n) (x m n - ξ₂) ht2.le ht2.le hm₁' hm₂
  have hvec : (ξ₁ - x m n) + (x m n - ξ₂) = ξ₁ - ξ₂ := by abel
  have hrad : t₀ / 2 + t₀ / 2 = t₀ := by ring
  rw [hvec, hrad] at hsum
  exact absurd hsum (not_lt.mpr hlt_lam.le)

end DoubleSequenceUniqueness

/-! ### Rough Double Convergence and Limit Sets -/

section RoughDoubleConvergence

variable {X : Type*} [Sub X]

/-- Rough Pringsheim convergence of a double sequence `x` to `ξ` of degree `r` with respect to
a probabilistic norm functional `ϑ`: for all `ε > 0` and `lam ∈ (0, 1)`, there exists `n₀` such
that `1 - lam < ϑ (x m n - ξ) (r + ε)` for all `m, n ≥ n₀`. -/
def PnsRoughDoubleTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) (r + ε)

/-- The set of all `r`-rough double limits of a double sequence `x` with respect to `ϑ`. -/
def pnsRoughDoubleLimSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {β | PnsRoughDoubleTendsto ϑ x r β}

/-- Definitional unfolding of `PnsRoughDoubleTendsto`. -/
lemma pnsRoughDoubleTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (ξ : X) :
    PnsRoughDoubleTendsto ϑ x r ξ =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) (r + ε) :=
  rfl

/-- Characterization of `PnsRoughDoubleTendsto`. -/
@[simp, grind =]
lemma pnsRoughDoubleTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {ξ : X} :
    PnsRoughDoubleTendsto ϑ x r ξ ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ∃ n₀ : ℕ, ∀ m n : ℕ, n₀ ≤ m → n₀ ≤ n → 1 - lam < ϑ (x m n - ξ) (r + ε) :=
  Iff.rfl

/-- Definitional unfolding of `pnsRoughDoubleLimSet`. -/
lemma pnsRoughDoubleLimSet_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    pnsRoughDoubleLimSet ϑ x r = {β | PnsRoughDoubleTendsto ϑ x r β} :=
  rfl

/-- Membership characterization for `pnsRoughDoubleLimSet`. -/
@[simp, grind =]
lemma mem_pnsRoughDoubleLimSet_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {β : X} :
    β ∈ pnsRoughDoubleLimSet ϑ x r ↔ PnsRoughDoubleTendsto ϑ x r β :=
  Iff.rfl

/-- At `r = 0`, `PnsRoughDoubleTendsto` coincides with `PnsDoubleTendsto`. -/
theorem pnsRoughDoubleTendsto_zero_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X} :
    PnsRoughDoubleTendsto ϑ x 0 ξ ↔ PnsDoubleTendsto ϑ x ξ := by
  simp only [pnsRoughDoubleTendsto_iff, pnsDoubleTendsto_iff, zero_add]

/-- At `r = 0`, the rough double limit set equals `{β | PnsDoubleTendsto ϑ x β}`. -/
theorem pnsRoughDoubleLimSet_zero (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    pnsRoughDoubleLimSet ϑ x 0 = {β | PnsDoubleTendsto ϑ x β} := by
  ext β
  rw [mem_pnsRoughDoubleLimSet_iff, pnsRoughDoubleTendsto_zero_iff, Set.mem_ofPred_eq]

end RoughDoubleConvergence

section RoughDoubleMono

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- Monotonicity of `PnsRoughDoubleTendsto` in the roughness degree `r` in a probabilistic normed
space. -/
theorem PnsRoughDoubleTendsto.mono_r (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r₁ r₂ : ℝ} {ξ : X} (hr : r₁ ≤ r₂)
    (h : PnsRoughDoubleTendsto ϑ x r₁ ξ) : PnsRoughDoubleTendsto ϑ x r₂ ξ := by
  intro ε hε lam hlam
  rcases h ε hε lam hlam with ⟨n₀, hn₀⟩
  exact ⟨n₀, fun m n hm hn ↦
    lt_of_lt_of_le (hn₀ m n hm hn) (hϑ.monotone (x m n - ξ) (by linarith))⟩

/-- Monotonicity of `pnsRoughDoubleLimSet` in the roughness degree `r` in a probabilistic normed
space. -/
theorem pnsRoughDoubleLimSet_mono_r (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    pnsRoughDoubleLimSet ϑ x r₁ ⊆ pnsRoughDoubleLimSet ϑ x r₂ :=
  fun _ hβ ↦ ((mem_pnsRoughDoubleLimSet_iff).mp hβ).mono_r hϑ hr

end RoughDoubleMono

/-! ### Rough Double Statistical Convergence and Limit Sets -/

section RoughStatDoubleConvergence

variable {X : Type*} [Sub X]

/-- Rough statistical convergence of a double sequence `x` to `β` of degree `r` with respect to
a probabilistic norm functional `ϑ`: for all `ε > 0` and `lam ∈ (0, 1)`,
`{p | ϑ (x p.1 p.2 - β) (r + ε) ≤ 1 - lam}` has double natural density `0`. -/
def PnsRoughStatDoubleTendsto (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (β : X) : Prop :=
  ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + ε) ≤ 1 - lam} 0

/-- The set of all `r`-rough statistical double limits of a double sequence `x` with respect to
`ϑ`. -/
def pnsRoughStatDoubleLimSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {β | PnsRoughStatDoubleTendsto ϑ x r β}

/-- Definitional unfolding of `PnsRoughStatDoubleTendsto`. -/
lemma pnsRoughStatDoubleTendsto_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) (β : X) :
    PnsRoughStatDoubleTendsto ϑ x r β =
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + ε) ≤ 1 - lam} 0 :=
  rfl

/-- Characterization of `PnsRoughStatDoubleTendsto`. -/
@[simp, grind =]
lemma pnsRoughStatDoubleTendsto_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {β : X} :
    PnsRoughStatDoubleTendsto ϑ x r β ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + ε) ≤ 1 - lam} 0 :=
  Iff.rfl

/-- Definitional unfolding of `pnsRoughStatDoubleLimSet`. -/
lemma pnsRoughStatDoubleLimSet_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    pnsRoughStatDoubleLimSet ϑ x r = {β | PnsRoughStatDoubleTendsto ϑ x r β} :=
  rfl

/-- Membership characterization for `pnsRoughStatDoubleLimSet`. -/
@[simp, grind =]
lemma mem_pnsRoughStatDoubleLimSet_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {β : X} :
    β ∈ pnsRoughStatDoubleLimSet ϑ x r ↔ PnsRoughStatDoubleTendsto ϑ x r β :=
  Iff.rfl

/-- At `r = 0`, `PnsRoughStatDoubleTendsto` coincides with `PnsStatDoubleTendsto`. -/
theorem pnsRoughStatDoubleTendsto_zero_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {β : X} :
    PnsRoughStatDoubleTendsto ϑ x 0 β ↔ PnsStatDoubleTendsto ϑ x β := by
  simp only [pnsRoughStatDoubleTendsto_iff, pnsStatDoubleTendsto_iff, zero_add]

/-- At `r = 0`, the rough statistical double limit set equals `{β | PnsStatDoubleTendsto ϑ x β}`.
-/
theorem pnsRoughStatDoubleLimSet_zero (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    pnsRoughStatDoubleLimSet ϑ x 0 = {β | PnsStatDoubleTendsto ϑ x β} := by
  ext β
  rw [mem_pnsRoughStatDoubleLimSet_iff, pnsRoughStatDoubleTendsto_zero_iff, Set.mem_ofPred_eq]

/-- Rough double convergence `PnsRoughDoubleTendsto ϑ x r β` implies rough double statistical
convergence `PnsRoughStatDoubleTendsto ϑ x r β`. -/
theorem PnsRoughDoubleTendsto.pnsRoughStatDoubleTendsto {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X}
    {r : ℝ} {β : X} (h : PnsRoughDoubleTendsto ϑ x r β) :
    PnsRoughStatDoubleTendsto ϑ x r β :=
  fun ε hε lam hlam ↦
    hasDoubleDensity_le_zero_of_eventually (fun m n ↦ ϑ (x m n - β) (r + ε)) (1 - lam)
      (h ε hε lam hlam)

/-- Every `r`-rough double limit of `x` is an `r`-rough statistical double limit of `x`. -/
theorem pnsRoughDoubleLimSet_subset_pnsRoughStatDoubleLimSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X)
    (r : ℝ) :
    pnsRoughDoubleLimSet ϑ x r ⊆ pnsRoughStatDoubleLimSet ϑ x r :=
  fun _ hβ ↦ ((mem_pnsRoughDoubleLimSet_iff).mp hβ).pnsRoughStatDoubleTendsto

end RoughStatDoubleConvergence

section RoughStatDoubleMono

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- Monotonicity of `PnsRoughStatDoubleTendsto` in the roughness degree `r` in a probabilistic
normed space. -/
theorem PnsRoughStatDoubleTendsto.mono_r (hϑ : IsProbabilisticNorm ϑ T)
    {x : ℕ → ℕ → X} {r₁ r₂ : ℝ} {β : X} (hr : r₁ ≤ r₂)
    (h : PnsRoughStatDoubleTendsto ϑ x r₁ β) : PnsRoughStatDoubleTendsto ϑ x r₂ β := by
  intro ε hε lam hlam
  refine (h ε hε lam hlam).zero_of_subset fun p hp ↦ ?_
  rw [Set.mem_ofPred_eq] at hp ⊢
  exact (hϑ.monotone (x p.1 p.2 - β) (by linarith)).trans hp

/-- Monotonicity of `pnsRoughStatDoubleLimSet` in the roughness degree `r` in a probabilistic
normed space. -/
theorem pnsRoughStatDoubleLimSet_mono_r (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    pnsRoughStatDoubleLimSet ϑ x r₁ ⊆ pnsRoughStatDoubleLimSet ϑ x r₂ :=
  fun _ hβ ↦ ((mem_pnsRoughStatDoubleLimSet_iff).mp hβ).mono_r hϑ hr

end RoughStatDoubleMono

/-! ### Statistical Boundedness -/

section StatisticalBoundedness

variable {X : Type*}

/-- A double sequence `x` is statistically bounded with respect to `ϑ` if for every
`lam ∈ (0, 1)` there exists `G > 0` such that `{p | ϑ (x p.1 p.2) G ≤ 1 - lam}` has double
natural density `0`. -/
def IsPnsStatBounded (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) : Prop :=
  ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ G > 0,
    DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0

/-- Definitional unfolding of `IsPnsStatBounded`. -/
lemma isPnsStatBounded_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    IsPnsStatBounded ϑ x =
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ G > 0,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0 :=
  rfl

/-- Characterization of `IsPnsStatBounded`. -/
@[simp, grind =]
lemma isPnsStatBounded_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} :
    IsPnsStatBounded ϑ x ↔
      ∀ lam ∈ Set.Ioo (0 : ℝ) 1, ∃ G > 0,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0 :=
  Iff.rfl

/-- A double sequence `x` is uniformly statistically bounded with respect to `ϑ` if there exists
a single `G > 0` such that `{p | ϑ (x p.1 p.2) G ≤ 1 - lam}` has double natural density `0` for
every `lam ∈ (0, 1)`. -/
def IsPnsUniformStatBounded (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) : Prop :=
  ∃ G > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0

/-- Definitional unfolding of `IsPnsUniformStatBounded`. -/
lemma isPnsUniformStatBounded_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    IsPnsUniformStatBounded ϑ x =
      ∃ G > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0 :=
  rfl

/-- Characterization of `IsPnsUniformStatBounded`. -/
@[simp, grind =]
lemma isPnsUniformStatBounded_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} :
    IsPnsUniformStatBounded ϑ x ↔
      ∃ G > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | ϑ (x p.1 p.2) G ≤ 1 - lam} 0 :=
  Iff.rfl

/-- Uniform statistical boundedness implies statistical boundedness. -/
theorem IsPnsUniformStatBounded.isPnsStatBounded {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X}
    (h : IsPnsUniformStatBounded ϑ x) : IsPnsStatBounded ϑ x :=
  fun lam hlam ↦ let ⟨G, hG, hden⟩ := h; ⟨G, hG, hden lam hlam⟩

end StatisticalBoundedness

/-! ### Statistical and Rough Statistical Cluster Points -/

section ClusterPoints

variable {X : Type*} [Sub X]

/-- The set of statistical cluster points of a double sequence `x` with respect to `ϑ`: points `ξ`
such that `{p | 1 - lam < ϑ (x p.1 p.2 - ξ) ε}` fails to have double natural density `0` for all
`ε > 0` and `lam ∈ (0, 1)`. -/
def pnsStatClusterSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) : Set X :=
  {ξ | ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) ε} 0}

/-- The set of `r`-rough statistical cluster points of a double sequence `x` with respect to `ϑ`:
points `ξ` such that `{p | 1 - lam < ϑ (x p.1 p.2 - ξ) (r + ε)}` fails to have double natural
density `0` for all `ε > 0` and `lam ∈ (0, 1)`. -/
def pnsRoughStatClusterSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) : Set X :=
  {ξ | ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
    ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) (r + ε)} 0}

/-- Definitional unfolding of `pnsStatClusterSet`. -/
lemma pnsStatClusterSet_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    pnsStatClusterSet ϑ x =
      {ξ | ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) ε} 0} :=
  rfl

/-- Definitional unfolding of `pnsRoughStatClusterSet`. -/
lemma pnsRoughStatClusterSet_def (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) (r : ℝ) :
    pnsRoughStatClusterSet ϑ x r =
      {ξ | ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) (r + ε)} 0} :=
  rfl

/-- Membership characterization for `pnsStatClusterSet`. -/
@[simp, grind =]
lemma mem_pnsStatClusterSet_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X} :
    ξ ∈ pnsStatClusterSet ϑ x ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) ε} 0 :=
  Iff.rfl

/-- Membership characterization for `pnsRoughStatClusterSet`. -/
@[simp, grind =]
lemma mem_pnsRoughStatClusterSet_iff {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {r : ℝ} {ξ : X} :
    ξ ∈ pnsRoughStatClusterSet ϑ x r ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        ¬ DoubleSequence.HasDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) (r + ε)} 0 :=
  Iff.rfl

/-- Characterization of `pnsStatClusterSet` via strictly positive upper double density. -/
theorem mem_pnsStatClusterSet_iff_pos_upperDoubleDensity {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X} :
    ξ ∈ pnsStatClusterSet ϑ x ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        0 < DoubleSequence.upperDoubleDensity {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) ε} := by
  simp only [mem_pnsStatClusterSet_iff,
    DoubleSequence.not_hasDoubleDensity_zero_iff_pos_upperDoubleDensity]

/-- Characterization of `pnsRoughStatClusterSet` via strictly positive upper double density. -/
theorem mem_pnsRoughStatClusterSet_iff_pos_upperDoubleDensity {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X}
    {r : ℝ} {ξ : X} :
    ξ ∈ pnsRoughStatClusterSet ϑ x r ↔
      ∀ ε > 0, ∀ lam ∈ Set.Ioo (0 : ℝ) 1,
        0 < DoubleSequence.upperDoubleDensity
          {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - ξ) (r + ε)} := by
  simp only [mem_pnsRoughStatClusterSet_iff,
    DoubleSequence.not_hasDoubleDensity_zero_iff_pos_upperDoubleDensity]

/-- At `r = 0`, the rough statistical cluster set coincides with `pnsStatClusterSet`. -/
theorem pnsRoughStatClusterSet_zero (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X) :
    pnsRoughStatClusterSet ϑ x 0 = pnsStatClusterSet ϑ x := by
  ext ξ
  simp only [mem_pnsRoughStatClusterSet_iff, mem_pnsStatClusterSet_iff, zero_add]

/-- Every `r`-rough statistical double limit of `x` belongs to the `r`-rough statistical cluster
point set of `x`. -/
theorem pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet (ϑ : X → ℝ → ℝ) (x : ℕ → ℕ → X)
    (r : ℝ) :
    pnsRoughStatDoubleLimSet ϑ x r ⊆ pnsRoughStatClusterSet ϑ x r := by
  intro β hβ ε hε lam hlam
  refine not_hasDoubleDensity_zero_of_compl_zero ?_
  have hcomp : {p : ℕ × ℕ | 1 - lam < ϑ (x p.1 p.2 - β) (r + ε)}ᶜ =
      {p : ℕ × ℕ | ϑ (x p.1 p.2 - β) (r + ε) ≤ 1 - lam} := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  rw [hcomp]
  exact (mem_pnsRoughStatDoubleLimSet_iff.mp hβ) ε hε lam hlam

/-- Every double statistical limit of `x` is a statistical cluster point of `x`. -/
theorem PnsStatDoubleTendsto.mem_pnsStatClusterSet {ϑ : X → ℝ → ℝ} {x : ℕ → ℕ → X} {ξ : X}
    (h : PnsStatDoubleTendsto ϑ x ξ) : ξ ∈ pnsStatClusterSet ϑ x := by
  rw [← pnsRoughStatClusterSet_zero ϑ x]
  exact pnsRoughStatDoubleLimSet_subset_pnsRoughStatClusterSet ϑ x 0
    (pnsRoughStatDoubleTendsto_zero_iff.mpr h)

end ClusterPoints

section ClusterPointMono

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {ϑ : X → ℝ → ℝ} {T : TNorm}

/-- Monotonicity of `pnsRoughStatClusterSet` in the roughness degree `r` in a probabilistic
normed space. -/
theorem pnsRoughStatClusterSet_mono_r (hϑ : IsProbabilisticNorm ϑ T) (x : ℕ → ℕ → X)
    {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    pnsRoughStatClusterSet ϑ x r₁ ⊆ pnsRoughStatClusterSet ϑ x r₂ := by
  intro ξ hξ ε hε lam hlam hd
  refine (mem_pnsRoughStatClusterSet_iff.mp hξ) ε hε lam hlam (hd.zero_of_subset fun p hp ↦ ?_)
  rw [Set.mem_ofPred_eq] at hp ⊢
  exact lt_of_lt_of_le hp (hϑ.monotone (x p.1 p.2 - ξ) (by linarith))

/-- For `r ≥ 0`, every statistical cluster point is an `r`-rough statistical cluster point in a
probabilistic normed space. -/
theorem pnsStatClusterSet_subset_pnsRoughStatClusterSet (hϑ : IsProbabilisticNorm ϑ T)
    (x : ℕ → ℕ → X) {r : ℝ} (hr : 0 ≤ r) :
    pnsStatClusterSet ϑ x ⊆ pnsRoughStatClusterSet ϑ x r := by
  rw [← pnsRoughStatClusterSet_zero ϑ x]
  exact pnsRoughStatClusterSet_mono_r hϑ x hr

end ClusterPointMono

end Papers.arxiv_2302_11142
